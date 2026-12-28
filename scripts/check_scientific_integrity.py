#!/usr/bin/env python3
"""Validate binding integrity docs and every schema-2 curation audit."""
from __future__ import annotations

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from proof_queue_evidence import (  # noqa: E402
    INTEGRITY_PRINCIPLES,
    integrity_audit_evidence,
    load_curation,
)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def normalized(path: Path) -> str:
    return " ".join(path.read_text(encoding="utf-8").split())


def main() -> int:
    policy = ROOT / "docs/SCIENTIFIC_INTEGRITY.md"
    agents = ROOT / "AGENTS.md"
    template = ROOT / "docs/SCIENTIFIC_INTEGRITY_REVIEW_TEMPLATE.md"
    for path in (policy, agents, template):
        require(path.is_file(), f"missing {path.relative_to(ROOT)}")
    policy_text = normalized(policy)
    agents_text = normalized(agents)
    template_text = normalized(template)
    for cid, principle in INTEGRITY_PRINCIPLES.items():
        require(principle in policy_text, f"policy missing {principle}")
        require(principle in agents_text, f"AGENTS.md missing {principle}")
        require(f"| {cid} | {principle} |" in template_text, f"template missing {cid}")
    require("PENDING" in template_text, "review template must remain explicitly unfilled")
    for relative in ("README.md", "assets/docs/RH_PROOF_CANDIDATE_REVIEW_GUIDE.md"):
        require("SCIENTIFIC_INTEGRITY.md" in (ROOT / relative).read_text(encoding="utf-8"),
                f"policy not linked from {relative}")

    records = load_curation(ROOT)
    schema2 = 0
    legacy = 0
    failures: list[str] = []
    for did, record in sorted(records.items()):
        review = record.get("review") if isinstance(record.get("review"), dict) else {}
        version = review.get("schemaVersion", 1)
        if version == 1 and "integrityAudit" not in record:
            legacy += 1
            continue
        if version != 2:
            failures.append(f"{did}: integrityAudit requires review.schemaVersion 2")
            continue
        scope = record.get("derivationVerifiedScope")
        if not isinstance(scope, str) or not scope.strip():
            failures.append(f"{did}: missing derivationVerifiedScope")
        result = integrity_audit_evidence(ROOT, record)
        if not result["ok"]:
            failures.extend(f"{did}: {error}" for error in result["errors"])
        else:
            schema2 += 1
    require(schema2 >= 1, "no schema-2 integrity audit found; gate would be vacuous")
    require(not failures, "; ".join(failures))
    print(f"SCIENTIFIC_INTEGRITY_OK schema2={schema2} legacy-not-assessed={legacy}")
    return 0


if __name__ == "__main__":
    try:
        import runpy
        runpy.run_path(str(Path(__file__).with_name("check_scale.py")))
        sys.exit(main())
    except Exception as error:
        print(f"SCIENTIFIC_INTEGRITY_FAILED {error}", file=sys.stderr)
        sys.exit(1)
