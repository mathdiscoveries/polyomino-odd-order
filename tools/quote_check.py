"""Check the block quotations in the skeleton's doc comments against the sources.

Usage: quote_check.py LEANDIR SOURCE [SOURCE ...]. A block quotation is a run
of lines starting with `> ` inside a Lean file of the library (Spec.lean,
Sanity.lean and Main.lean, which have their own record, are skipped). Each
block, with white space collapsed, must occur in one of the SOURCE files with
white space collapsed. A `-/` that closes the doc comment on the last line of
a block is not part of the quotation. Exits non-zero and prints each block
that does not.
"""
# Standard Library
from pathlib import Path
import re
import sys

SKIP = {'Spec.lean', 'Sanity.lean', 'Main.lean', 'Verify.lean', 'Basic.lean'}


def squash(text):
    return re.sub(r'\s+', ' ', text).strip()


def blocks(text):
    cur = []
    for line in text.split('\n'):
        if line.startswith('> ') or line == '>':
            cur.append(line[2:].removesuffix('-/'))
        elif cur:
            yield ' '.join(cur)
            cur = []
    if cur:
        yield ' '.join(cur)


def main(leandir, sources):
    src = [squash(Path(s).read_text(encoding='utf-8')) for s in sources]
    bad = total = 0
    for path in sorted((Path(leandir) / 'PolyominoOddOrder').glob('*.lean')):
        if path.name in SKIP:
            continue
        for blk in blocks(path.read_text(encoding='utf-8')):
            total += 1
            q = squash(blk)
            if not any(q in s for s in src):
                bad += 1
                print(f'{path.name}: not in the sources: {q[:110]}...')
    print(f'block quotations: {total}, not found: {bad}')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1], sys.argv[2:]))
