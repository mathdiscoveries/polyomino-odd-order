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

## Prior Work and Antecedents

- **I. N. Stewart and A. Wormstein**, *"Polyominoes of order 3 do not exist"* (`https://doi.org/10.1016/0097-3165(92)90058-3`) — Read in full. Its Theorem: if three congruent copies of a connected polyomino tile a rectangle, then the polyomino is itself rectangular (reflections allowed). This contains the statement of Theorem 62. It calls the existence of odd orders greater than one...
- **S. J. Maltby**, *"Trisecting a rectangle"* (Journal of Combinatorial Theory, Series A 66 (1994)) — Read in full by an earlier agent unit of this work. It generalises the three-copy result to all trisections of a rectangle; Theorem 62 is its polyomino case, proved here independently.
- **Andrew Winslow**, *"Some Open Problems in Polyomino Tilings"* (`https://doi.org/10.1007/978-3-319-98654-8_6`) — In Developments in Language Theory (DLT 2018). Read in full in the author's copy, where the question is Open Problem 11: "Is there a polyomino of order 5?". Corollary A19 and corollary67_no_polyomino_order_five of this package answer it using formal...
- **Michael Reid**, *"Tiling Rectangles and Half Strips with Congruent Polyominoes"* (`https://doi.org/10.1006/jcta.1997.2788`) — On rectangles tiled by an odd number of copies of a polyomino. Read in full in the author's preprint, not in the version of record.
- **Alexandre Talon**, *"Intensive use of computing resources for dominations in grids and other combinatorial problems"* (`https://arxiv.org/abs/2002.11615`) — Chapter 4 read. Page 96 says it is not known whether there are polyominoes of order 5.
- **fransys-code (GitHub account)**, *"No polyomino with at most 24 cells tiles a rectangle with exactly 5, 7 or 9 copies"* — README read. An exhaustive computer search: no non-rectangular polyomino with at most 24 cells tiles a rectangle with exactly 5, 7 or 9 copies (its French summary says that size 24 is still running). It calls the general question open and says the search...
- **Zomulgustar (MathOverflow user)**, *"Comment on MathOverflow question 11753, Cutting a rectangle into an odd number of congruent non-rectangular pieces"* (`https://mathoverflow.net/questions/11753#comment587390_12239`) — Read in full. An exhaustive search of the non-rectangular polyominoes with at most 13 cells found no rectangle tiled by 5, 7 or 9 copies, with "a few 13-ominos left".
- **Hui Rao, Lei Ren, and Yang Wang**, *"Dissecting a square into congruent polygons"* (`https://doi.org/10.23638/dmtcs-22-1-21`) — The arXiv version (2001.03289 v3) read. A square cut into an odd number of congruent convex polygons; it reports that Yuan, Zamfirescu and Zamfirescu (2016) prove that for five tiles the convex polygon is a rectangle, and proves the same for convex q-gons...
- **Gerardo L. Maldonado and Edgardo Roldán-Pensado**, *"Dissecting the square into seven or nine congruent parts"* (`https://doi.org/10.1016/j.disc.2022.112800`) — The arXiv version (2104.04940 v4) read; the published version [to check]. It reports that Yuan, Zamfirescu and Zamfirescu verified the convex case for five tiles, and that a conjecture attributed to Danzer, for five congruent polygons that need not be...
