"""Check that BLUEPRINT.md names every node of the skeleton under its file.

Usage: blueprint_check.py LEANDIR. For each library file with a section
`### `File.lean`` in BLUEPRINT.md, every `theorem` of the file that is open
(its proof contains `sorry`) must be named in that section, in backticks,
possibly with a namespace prefix. Also checks the per-file open counts printed
in the section heading line `(N nodes, M open)`. Exits non-zero on any miss.
"""
# Standard Library
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).parent))

# First Party
import stats  # noqa: E402


def main(leandir):
    leandir = Path(leandir)
    text = (leandir / 'BLUEPRINT.md').read_text(encoding='utf-8')
    parts = re.split(r'^### `(\w+)\.lean`(.*)$', text, flags=re.M)
    sections = {parts[i]: (parts[i + 1], parts[i + 2]) for i in range(1, len(parts) - 2, 3)}
    bad = 0
    for name in stats.ORDER:
        if name not in sections:
            print(f'no section for {name}.lean')
            bad += 1
            continue
        heading, body = sections[name]
        body = body.split('\n## ')[0]
        src = (leandir / 'PolyominoOddOrder' / f'{name}.lean').read_text(encoding='utf-8')
        nodes = opened = 0
        for kind, dname, doc, decl in stats.declarations(src):
            if kind != 'theorem':
                continue
            nodes += 1
            if not re.search(r'^\s*sorry\s*$', decl, flags=re.M):
                continue
            opened += 1
            short = dname.split('.')[-1]
            if not re.search(r'`(?:[\w.]+\.)?' + re.escape(short) + r'`', body):
                print(f'{name}.lean: open node not in the blueprint: {dname}')
                bad += 1
        m = re.search(r'\((\d+) nodes, (\d+) open\)', heading)
        if not m or (int(m.group(1)), int(m.group(2))) != (nodes, opened):
            print(f'{name}.lean: heading says {m.groups() if m else None}, files have ({nodes}, {opened})')
            bad += 1
    print(f'blueprint check: {len(sections)} sections, {bad} problems')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
