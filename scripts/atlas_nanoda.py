"""Match named Nanoda outputs to pinned sources, independently of kernel edges."""
import json
import re
from collections import defaultdict


def evidence(repo, receipt):
    by_source = defaultdict(dict)

    def names(log):
        text = log.read_text()
        result = set(re.findall(r"^theorem\s+([^\s:(]+)", text, re.M))
        result = {name.split(".{", 1)[0] for name in result}
        if text.startswith("PASS nanoda_bin\n") and "\nPASS second nanoda_bin\n" in text:
            first, second = text.split("\nPASS second nanoda_bin\n")
            result |= set(first.splitlines()[1:]) & set(second.splitlines())
        return result

    def add(source, digest, targets, log):
        for target in targets:
            private = re.match(r'^_private\..+?\.\d+\.(.+)$', target)
            key = (bool(private), private[1] if private else target)
            by_source[source, digest][key] = log.relative_to(repo).as_posix()

    if receipt.get('status') == 'ABGESCHLOSSEN':
        folder = repo / 'forschung' / receipt['belegverzeichnis'] / 'logs'
        for row in receipt['module']:
            if row['status'] != 'STRENG_NANODA' or not row.get('nanoda'):
                continue
            log = folder / (row['id'].replace('/', '__').replace('.', '_') + '.nano.log')
            if log.is_file():
                add(row['pfad'], row['source_sha256'], names(log), log)

    for report in sorted(repo.glob('docs/*/*NANODA_REPORT.json')):
        data = json.loads(report.read_text())
        if data.get('status') != 'PASS_BOTH_NANODA_BINARIES':
            continue
        for track in data.get('tracks', {'main': data}).values():
            targets = track.get('theorems', [])
            if track.get('nanoda_stdout_identical') is False or len(targets) != track.get('theorem_count'):
                continue
            for file, digest in data.get('modules_sha256', data.get('modules', {})).items():
                add((report.parent / file).relative_to(repo).as_posix(), digest, targets, report)

    for log in sorted(repo.glob('docs/*/nanoda*.txt')):
        inputs = log.with_name('INPUTS.sha256')
        if not inputs.exists():
            continue
        targets = names(log)
        for line in inputs.read_text().splitlines():
            if line.endswith('.lean'):
                digest, file = line.split(maxsplit=1)
                add((log.parent / file).relative_to(repo).as_posix(), digest, targets, log)
    return by_source
