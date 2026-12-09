"""Write Defs.lean: the definitions of Spec.lean, copied character for character.

Usage: gen_defs.py SPEC OUT. The copy runs from the `@[expose] public section`
line to the end of the Spec's namespace and leaves out the frozen statements
(each doc comment with its `theorem ... := by sorry`) and their section
heading, so the kernel terms of the definitions in the two files are the same
and the Stage 3 comparator finds no difference.
"""
# Standard Library
import re
import sys

HEAD = '''module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Logic.Relation

/-!
# Definitions of the proved library (`Defs.lean`)

A character-for-character copy of the definitions of `Spec.lean` (the trusted
surface), made by `tools/gen_defs.py` (see `BLUEPRINT.md`, section "Comparator").
The proved library declares the same names as the Spec, so no module of the
library imports `Spec.lean`; the Stage 3 comparator checks that the two sets of
kernel terms are identical. Never edit this file by hand: change `Spec.lean`
through its own process and regenerate.
-/

'''


def drop_statements(lines):
    """Return the lines without the frozen statements and their heading."""
    out, i = [], 0
    while i < len(lines):
        line = lines[i]
        if line.startswith('/-! ## Frozen statements'):
            while not lines[i].rstrip().endswith('-/'):
                i += 1
            i += 1
            continue
        if line.startswith('/-- '):
            j = i
            while not lines[j].rstrip().endswith('-/'):
                j += 1
            if lines[j + 1].startswith('theorem '):
                while lines[j] != '  sorry':
                    j += 1
                i = j + 1
                continue
        out.append(line)
        i += 1
    return out


def main(spec, out):
    lines = open(spec, encoding='utf-8').read().split('\n')
    start = lines.index('@[expose] public section')
    stop = max(i for i, l in enumerate(lines) if l == 'end PolyominoOddOrder')
    kept = drop_statements(lines[start:stop])
    if any(l.startswith('theorem ') or 'sorry' in l for l in kept):
        sys.exit('a statement or a sorry is left in the copy')
    body = re.sub(r'\n{3,}', '\n\n', '\n'.join(kept)).rstrip('\n')
    text = HEAD + body + '\n\nend PolyominoOddOrder\n'
    open(out, 'w', encoding='utf-8').write(text)
    dropped = stop - start - len(kept)
    print(f'wrote {out}: spec lines {start + 1}-{stop} copied, '
          f'{dropped} lines of statements left out')


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
