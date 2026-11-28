# No Rectangle Is Tiled by Five Congruent Copies of a Non-Rectangular Polyomino

Pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization of **all 4 of 4 main results** (**5 of 5** abstract claims, **66 of 66** numbered claims across **78** axiom-audited declarations in `PolyominoOddOrder.VerifyMaxLean`, `0 sorry`, `0 native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only).

- **Companion result page and Draft 2 preprint:** https://mathdiscoveries.org/results/polyomino-odd-order
- **Prior registration:** `PALOMAR-2026-11-26-000037` (v1 compared 7 statements; v2 preserves all 7 unchanged and expands Comparator coverage to 22 headline theorems while formalizing all 66 numbered claims of the paper).
- **Author:** Tyler B. Hughes (AI research agents built and directed by Tyler B. Hughes generated and checked this work).
- **Review status:** Unrefereed. No human mathematician has yet refereed the proof.

## Main formalized results (`Challenge.lean` / `Solution.lean`, 22 compared theorems)

1. **Theorem 1 (`corollaryA19_no_five_copy_tiling`):** No rectangle $R(a, b)$ is tiled by exactly five congruent copies of a non-rectangular polyomino (rotations and reflections allowed).
2. **Corollary 67 (`corollary67_no_polyomino_order_five`):** Using formal polyomino order `HasOrder` (with non-vacuity witnesses `monomino_hasOrder_one`, `lTromino_hasOrder_two`, and translated-rectangle equivalence `tilesTranslatedRectangle_iff`), no polyomino has order 5 (and `hasOrder_ne_three` gives order $\neq 3$).
3. **Theorem 2 (`theoremA18_no_case_one_tiling`):** Case (I), in which the four corner cells of $R(a, b)$ lie in four distinct tiles, does not occur for a non-rectangular polyomino.
4. **Theorem 7 (`theorem21_search_bridge`) & Theorem 8 (`theorem8_no_nonrectangular_search_solution`, `theorem8_c5t_le_460`):** Formal bridge from the five search families $I(5), H_1(5), H_2(5), H_1(3), H_2(3)$ to 3- and 5-copy tilings, plus unconditional pure-kernel proof that no tuple of those five families has a proper (connected) non-rectangular solution for any $n \ge 1$ (including $1 \le n \le 460$).
5. **Three-copy theorem (`theorem62_no_three_copy_tiling`):** Independent Lean 4 proof of the polyomino case of Stewart–Wormstein (1992) and Maltby (1994).
6. **Structural results & connectedness witness:** `corollary1a_crossing`, `lemma2_no_opposite_corners`, `lemma3_adjacent_corners_full_row`, `proposition3_corners_in_distinct_tiles`–`proposition6_free_tile_one_side`, and `disconnected_five_copy_witness` (proving connectedness cannot be dropped).

## Building and verifying locally

```sh
lake build Challenge Solution PolyominoOddOrder.VerifyMaxLean
lake env lean PolyominoOddOrder/VerifyMaxLean.lean
```

All 78 declarations in `PolyominoOddOrder/VerifyMaxLean.lean` depend exclusively on subsets of `[propext, Classical.choice, Quot.sound]`.
