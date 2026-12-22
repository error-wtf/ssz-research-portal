#!/usr/bin/env python3
"""Reproduce the pinned TotDeriv.a4 minimal-excerpt evidence without network.

The script fails closed on source, toolchain, package, excerpt, exporter, pin,
record, axiom, or log-hash mismatches. It proves only equality of the tested
declaration record; it is not a whole-file build or a general version-independence
proof. All inputs are fixed in reproduction-inputs.json before validation starts.

Example (paths are caller-supplied and never written into the report):
  python3 scripts/reproduce_a4_projekte_excerpt.py \
    --beweise-repo ../beweise-repo --lean /path/to/lean --packages /path/to/packages \
    --out /path/to/new-output-directory
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
EVIDENCE_REL = Path("data/proof-atlas/evidence/a4_projekte_3195a7bc_b5b44c4")
INPUTS_REL = EVIDENCE_REL / "reproduction-inputs.json"
PRIVATE_PATH_RE = re.compile(r"/[h]ome/|/[t]mp/|/[r]oot/")
BAD_CHAR_RE = re.compile(r"[\u00ad\u0400-\u04ff\u3040-\u30ff\u4e00-\u9fff\uac00-\ud7af]")


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(command: list[str], cwd: Path, env: dict[str, str]) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(
        command,
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=900,
        check=False,
    )


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def public_text(data: bytes, label: str) -> str:
    text = data.decode("utf-8", errors="strict")
    require(not PRIVATE_PATH_RE.search(text), f"private path in {label}")
    require(not BAD_CHAR_RE.search(text), f"disallowed character in {label}")
    return text


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--beweise-repo", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--packages", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()

    repo = args.beweise_repo.resolve()
    lean = args.lean.resolve()
    packages = args.packages.resolve()
    out = args.out.resolve()
    require(not out.exists(), "output directory must not already exist")
    require(lean.is_file(), "lean binary not found")
    require(packages.is_dir(), "package directory not found")

    inputs = json.loads((ROOT / INPUTS_REL).read_text(encoding="utf-8"))
    require(inputs["schemaVersion"] == 1, "unsupported reproduction-input schema")
    source_rel = inputs["source"]["path"]
    source = repo / source_rel
    source_bytes = source.read_bytes()
    require(sha256(source) == inputs["source"]["sha256"], "source hash mismatch")
    require(
        (repo / inputs["source"]["byteIdenticalCopy"]).read_bytes() == source_bytes,
        "byte-identical source copy mismatch",
    )
    source_lines = source_bytes.decode("utf-8").splitlines()
    target_line = inputs["source"]["targetLine"]
    require(
        source_lines[target_line - 1] == inputs["source"]["signature"],
        "declaration signature or line mismatch",
    )

    generated_parts: list[str] = []
    for start, end in inputs["source"]["excerptRanges"]:
        generated_parts.extend(source_lines[start - 1:end])
    generated_excerpt = ("\n".join(generated_parts) + "\n").encode("utf-8")
    excerpt = ROOT / inputs["excerpt"]["path"]
    excerpt_bytes = excerpt.read_bytes()
    require(sha256(excerpt) == inputs["excerpt"]["sha256"], "versioned excerpt hash mismatch")
    require(excerpt_bytes == generated_excerpt, "versioned excerpt is not the pinned source regeneration")
    probe = ROOT / inputs["probe"]["path"]
    require(sha256(probe) == inputs["probe"]["sha256"], "axiom probe hash mismatch")
    pin = ROOT / inputs["kernelPin"]["path"]
    require(sha256(pin) == inputs["kernelPin"]["sha256"], "kernel pin hash mismatch")
    exporter = ROOT / inputs["exporter"]["path"]
    require(sha256(exporter) == inputs["exporter"]["sha256"], "exporter hash mismatch")

    version_proc = run([str(lean), "--version"], ROOT, os.environ.copy())
    require(version_proc.returncode == 0, "lean --version failed")
    version_text = public_text(version_proc.stdout, "lean version")
    require(
        inputs["toolchain"]["leanVersion"] in version_text,
        "lean toolchain mismatch",
    )

    caches: list[Path] = []
    cache_names: list[str] = []
    observed_revisions: dict[str, str] = {}
    for name, expected_revision in sorted(inputs["packageRevisions"].items()):
        package = packages / name
        require(package.is_dir(), f"missing package {name}")
        revision_proc = subprocess.run(
            ["git", "-c", f"safe.directory={package}", "-C", str(package), "rev-parse", "HEAD"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            timeout=60,
            check=False,
        )
        require(revision_proc.returncode == 0, f"cannot read package revision {name}")
        revision = revision_proc.stdout.strip()
        require(revision == expected_revision, f"package revision mismatch {name}")
        observed_revisions[name] = revision
        cache = package / ".lake/build/lib/lean"
        if cache.is_dir() and any(cache.rglob("*.olean")):
            caches.append(cache)
            cache_names.append(name)
    require("mathlib" in cache_names, "missing required mathlib package cache")

    out.mkdir(parents=True)
    module = inputs["excerpt"]["module"]
    module_source = out / f"{module}.lean"
    probe_source = out / probe.name
    shutil.copyfile(excerpt, module_source)
    shutil.copyfile(probe, probe_source)

    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(str(path) for path in [out, *caches])
    env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
    env["LEAN_SYSROOT"] = str(lean.parent.parent)

    compile_proc = run(
        [str(lean), "-j1", "-DwarningAsError=true", "-o", f"{module}.olean", module_source.name],
        out,
        env,
    )
    (out / "compile.log").write_bytes(compile_proc.stdout)
    require(compile_proc.returncode == 0, "minimal-excerpt compile failed")
    public_text(compile_proc.stdout, "compile log")
    olean = out / f"{module}.olean"
    require(olean.is_file(), "minimal-excerpt olean was not produced")

    export_proc = run(
        [str(lean), "-DwarningAsError=true", "--run", str(exporter), module],
        out,
        env,
    )
    (out / "export.log").write_bytes(export_proc.stdout)
    require(export_proc.returncode == 0, "kernel export failed")
    export_text = public_text(export_proc.stdout, "kernel export log")
    records = [json.loads(line) for line in export_text.splitlines() if line.startswith("{")]
    require(len(records) == inputs["expected"]["recordCount"], "kernel record count mismatch")
    targets = [record for record in records if record.get("name") == inputs["declaration"]]
    require(len(targets) == 1, "target kernel record is not unique")
    pin_lines = pin.read_text(encoding="utf-8").splitlines()
    pin_records = [json.loads(line) for line in pin_lines if line.startswith("{")]
    require(len(pin_records) == 1, "kernel pin must contain exactly one record")
    record_equals_pin = targets[0] == pin_records[0]
    require(record_equals_pin, "target record differs from pin")

    probe_proc = run(
        [str(lean), "-DwarningAsError=true", probe_source.name],
        out,
        env,
    )
    (out / "probe.log").write_bytes(probe_proc.stdout)
    require(probe_proc.returncode == 0, "axiom probe failed")
    probe_text = public_text(probe_proc.stdout, "axiom probe log")
    require("sorryAx" not in probe_text, "sorryAx in declaration axiom probe")
    match = re.search(r"depends on axioms: \[([^\]]*)\]", probe_text)
    require(match is not None, "axiom probe output not parseable")
    axioms = sorted(
        item.strip().strip("'")
        for item in match.group(1).split(",")
        if item.strip()
    )
    require(axioms == inputs["expected"]["axioms"], "axiom set mismatch")

    observed_hashes = {
        "oleanSha256": sha256(olean),
        "compileLogSha256": sha256(out / "compile.log"),
        "exportLogSha256": sha256(out / "export.log"),
        "probeLogSha256": sha256(out / "probe.log"),
    }
    for key, observed in observed_hashes.items():
        require(observed == inputs["expected"][key], f"reproduced {key} mismatch")

    report = {
        "schemaVersion": 1,
        "unit": inputs["unit"],
        "declaration": inputs["declaration"],
        "ok": True,
        "scope": inputs["scope"],
        "method": "fresh output directory; fixed source/excerpt/probe/pin/exporter hashes; pinned lean and package revisions; no network",
        "leanVersion": version_text.strip(),
        "packageRevisions": observed_revisions,
        "packageCachesUsed": cache_names,
        "sourceSha256": sha256(source),
        "excerptSha256": sha256(excerpt),
        "probeSourceSha256": sha256(probe),
        "exporterSha256": sha256(exporter),
        "kernelPinSha256": sha256(pin),
        "recordCount": len(records),
        "recordEqualsPin": record_equals_pin,
        "exitCodes": {
            "compile": compile_proc.returncode,
            "kernelExport": export_proc.returncode,
            "axiomProbe": probe_proc.returncode,
        },
        "exitEvidenceNote": "Exit codes were captured by this fresh runner. The empty compile log alone is not positive exit evidence.",
        "axioms": axioms,
        "noSorryAx": True,
        **observed_hashes,
        "artifacts": {
            "compileLog": "compile.log",
            "kernelExportLog": "export.log",
            "axiomProbeLog": "probe.log",
        },
        "boundaries": [
            "No whole-file compile success is claimed.",
            "Only the tested TotDeriv.a4 record is compared; no general version independence is claimed.",
            "No empirical prediction, parameter fitting, or physical clock selection is tested.",
            "A clean-room reproduction is not an external third-party review.",
        ],
    }
    report_bytes = (json.dumps(report, indent=2, ensure_ascii=False) + "\n").encode("utf-8")
    public_text(report_bytes, "reproduction report")
    (out / "reproduction.json").write_bytes(report_bytes)
    print("REPRODUCTION_OK recordEqualsPin=true axioms=standard-only")
    print("REPORT", out / "reproduction.json")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as error:
        print(f"REPRODUCTION_FAILED {error}", file=sys.stderr)
        sys.exit(1)
