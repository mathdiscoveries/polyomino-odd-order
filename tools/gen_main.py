"""Write Main.lean: the frozen statements of Spec.lean, copied character for
character, each with its proof from the internal statements of the library.

Usage: gen_main.py SPEC OUT. The statement text (doc comment, name, binders,
type) is the Spec's; only `:= by\n  sorry` is replaced. A statement in the Spec
that has no proof below stops the script.
"""
# Standard Library
import re
import sys

HEAD = '''module

public import PolyominoOddOrder.SearchBridge
public import PolyominoOddOrder.CaseIOpposite
public import PolyominoOddOrder.CaseIClosure

/-!
# The frozen statements, proved (`Main.lean`)

The frozen statements of `Spec.lean` under the Spec's names, each copied character
for character from the Spec by `tools/gen_main.py` (see `BLUEPRINT.md`, section
"Comparator") and proved from the internal statement of the library that
carries the mathematics. No proof unit edits this file: a unit proves the
internal statements, and the lines below do not change.

This module and `Spec.lean` declare the same names and are never imported
together.
-/

@[expose] public section

-- The statements are the Spec's, binder for binder; a statement may hold without
-- one of its hypotheses, which the linter would report.
set_option linter.unusedVariables false

namespace PolyominoOddOrder

'''

PROOFS = {
    'corollary1a_crossing':
        "  crossing a b ha hb S S' hSR hS hSl hSr hS'R hS' hS'b hS't",
    'lemma2_no_opposite_corners':
        '  no_opposite_corners P hP k hk a b t ht i',
    'lemma3_adjacent_corners_full_row':
        '  adjacent_corners_full_row P hP k hk a b t ht i h0 h1 x hx0 hxa',
    'theorem62_no_three_copy_tiling':
        '  three_copy P hP hnr a b t',
    'theorem21_search_bridge':
        '  search_bridge num hnum n hsearch P hP hnr hn',
    'theoremA18_no_case_one_tiling':
        '  fun h => case_one_absurd P hP hnr a b t h.1 h.2',
    'corollaryA19_no_five_copy_tiling':
        '  no_five_copy P hP hnr a b t',
}


def main(spec, out):
    text = open(spec, encoding='utf-8').read()
    stop = text.rindex('end PolyominoOddOrder')
    blocks = re.findall(r'^/-- (?:(?!^/-- ).)*?^theorem .*?:= by\n  sorry$', text[:stop],
                        flags=re.M | re.S)
    body = '\n\n'.join(blocks)
    if len(blocks) != len(re.findall(r'^theorem ', text, flags=re.M)):
        sys.exit('a theorem of the Spec was not matched with its doc comment')
    names = re.findall(r'^theorem (\w+)', body, flags=re.M)
    missing = [n for n in names if n not in PROOFS]
    extra = [n for n in PROOFS if n not in names]
    if missing or extra:
        sys.exit(f'proof table out of step: missing {missing}, extra {extra}')
    parts = re.split(r'(?=^/-- )', body, flags=re.M)
    done = []
    for part in parts:
        if not part.strip():
            continue
        name = re.search(r'^theorem (\w+)', part, flags=re.M).group(1)
        if part.count(':= by\n  sorry') != 1:
            sys.exit(f'{name}: expected one `:= by sorry`')
        done.append(part.replace(':= by\n  sorry', ':=\n' + PROOFS[name]).rstrip('\n'))
    open(out, 'w', encoding='utf-8').write(
        HEAD + '\n\n'.join(done) + '\n\nend PolyominoOddOrder\n')
    print(f'wrote {out}: {len(done)} statements')


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
