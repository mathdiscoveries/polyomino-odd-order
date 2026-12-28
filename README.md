# No Rectangle Is Tiled by Five Congruent Copies of a Non-Rectangular Polyomino

Pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization of **all 4 of 4 main results** (**5 of 5** abstract claims, **20** compared theorems checked in `Solution.lean` against `Challenge.lean` — which intentionally holds `sorry` placeholders per the Palomar Comparator interface — and **66 of 66** numbered paper claims across **1,072** declarations explicitly listed in `PolyominoOddOrder/Verify.lean`; `0 sorry` in `Solution.lean` and library modules, `0 native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only).

- **Companion result page and preprint (edition `2026-12-07-v4`):** https://mathdiscoveries.org/results/polyomino-odd-order
- **Prior registration:** `PALOMAR-2026-11-26-000037` (version 1 compared 7 statements; version 2 preserves all 7 unchanged and expands Comparator coverage to 20 hypothesis-satisfiability headline theorems while formalizing all 66 numbered claims of the paper).
- **Author / Maintainer:** Tyler B. Hughes
- **Provenance and review status:** Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local checking is the Lean 4 kernel build and `PolyominoOddOrder/Verify.lean` axiom audit recorded in `PolyominoOddOrder/receipt.json`; independent Palomar Comparator checking and automated editorial review take place in the Palomar submission pipeline after submission, and no Palomar run report is pinned in this repository.

## Main formalized results (`Challenge.lean` / `Solution.lean`, 20 compared theorems)

1. **Theorem 1 (`corollaryA19_no_five_copy_tiling`):** No rectangle `R(a, b)` is tiled by exactly five congruent copies of a non-rectangular polyomino (rotations and reflections allowed).
2. **Corollary 66 (`corollary67_no_polyomino_order_five`):** Using formal polyomino order `HasOrder` (with hypothesis-satisfiability witnesses `monomino_hasOrder_one`, `lTromino_hasOrder_two`, order-1 characterization `isRectangular_hasOrder_one` / `isRectangular_of_hasOrder_one`, and translated-rectangle equivalence `tilesTranslatedRectangle_iff`), no polyomino has order 5 (and `hasOrder_ne_three` gives order `≠ 3`).
3. **Theorem 2 (`theoremA18_no_case_one_tiling`) & Proposition 3 (`proposition3_corners_in_distinct_tiles`):** Neither Case (I) (four corner cells in four distinct tiles) nor Case (II) (two corner cells in the same tile) occurs for a 5-copy tiling by a non-rectangular polyomino.
4. **Theorem 7 (`theorem21_search_bridge`) & Theorem 8 (`theorem8_no_nonrectangular_search_solution`, `theorem8_c5t_le_460`, `search_families_empty_small`):** Formal bridge from the five search families `I(5), H1(5), H2(5), H1(3), H2(3)` to 3- and 5-copy tilings, plus unconditional pure-kernel proof that no tuple of those five families has a proper (connected) non-rectangular solution for any `n ≥ 1` (including `1 ≤ n ≤ 460`).
5. **Three-copy theorem (`theorem62_no_three_copy_tiling`):** Independent Lean 4 proof of the polyomino case of Stewart–Wormstein (1992) and Maltby (1994).
6. **Structural results & connectedness witness:** `corollary1a_crossing`, `lemma2_no_opposite_corners`, `lemma3_adjacent_corners_full_row`, `sides_are_intervals` (general hypothesis-satisfiability Proposition 4: for any polyomino and any number of tiles `k`, every tile meets each side of `R(a, b)` in an interval), and `disconnected_five_copy_witness` (proving connectedness cannot be dropped). The 5-copy Case (I) specializations (`proposition4_sides_are_intervals`, `proposition5_corner_tile_sides`, `proposition6_free_tile_one_side`) remain proved and axiom-audited in `PolyominoOddOrder.MaxLeanOrderSearch` and `PolyominoOddOrder.Verify`.

## Building and verifying locally

```sh
lake exe cache get
lake build
lake build PolyominoOddOrder.Sanity PolyominoOddOrder.Verify
```

All 1,072 declarations explicitly listed in `PolyominoOddOrder/Verify.lean` depend exclusively on subsets of `[propext, Classical.choice, Quot.sound]`.

## Prior Work and Antecedents

- **I. N. Stewart and A. Wormstein**, *"Polyominoes of order 3 do not exist"* (`https://doi.org/10.1016/0097-3165(92)90058-3`, J. Combin. Theory Ser. A 61 (1992), 130-136) — Read in full. If three congruent copies of a connected polyomino tile a rectangle, then the polyomino is itself rectangular (reflections allowed). Contains Theorem 62 (proved independently here).
- **S. J. Maltby**, *"Trisecting a rectangle"* (J. Combin. Theory Ser. A 66 (1994), 40-52) — Read in full. Generalizes the three-copy result to all trisections of a rectangle; Theorem 62 is its polyomino case, proved here independently.
- **Andrew Winslow**, *"Some Open Problems in Polyomino Tilings"* (`https://doi.org/10.1007/978-3-319-98654-8_6`, DLT 2018, LNCS 74-82) — Read in full in the 9-page author's copy, where Open Problem 11 asks *"Is there a polyomino of order 5?"* (citations scoped strictly to the author's copy; LNCS published pagination was not consulted).
- **Michael Reid**, *"Tiling Rectangles and Half Strips with Congruent Polyominoes"* (`https://doi.org/10.1006/jcta.1997.2788`, J. Combin. Theory Ser. A 80 (1997), 106-123) — Read in full in the author's preprint, on rectangles tiled by an odd number of copies of a polyomino.
- **Alexandre Talon**, *"Intensive use of computing resources for dominations in grids and other combinatorial problems"* (`arXiv:2002.11615`, 2020) — Chapter 4 read; page 96 notes that whether polyominoes of order 5 exist was unknown.
- **fransys-code (GitHub account)**, *"No polyomino with at most 24 cells tiles a rectangle with exactly 5, 7 or 9 copies"* (`https://github.com/fransys-code/polyomino-odd-rectangles`, 2026-11-22) — README read; reported computer search for non-rectangular polyominoes up to 24 cells (its French summary notes that size 24 was still running and the search has not been third-party verified).
- **Zomulgustar (MathOverflow user)**, *"Comment on MathOverflow question 11753, Cutting a rectangle into an odd number of congruent non-rectangular pieces"* (`https://mathoverflow.net/questions/11753#comment587390_12239`, 2016-04-27) — Read in full; reported search up to 13 cells finding no 5-, 7-, or 9-copy tiling, with "a few 13-ominos left".
- **Hui Rao, Lei Ren, and Yang Wang**, *"Dissecting a square into congruent polygons"* (`https://doi.org/10.23638/dmtcs-22-1-21`, Discrete Math. Theor. Comput. Sci. 22 (2020), `arXiv:2001.03289`) — `arXiv:2001.03289v3` read in full; convex-polygon square dissections (a non-rectangular polyomino is not convex).
- **Gerardo L. Maldonado and Edgardo Roldán-Pensado**, *"Dissecting the square into seven or nine congruent parts"* (`https://doi.org/10.1016/j.disc.2022.112800`, Discrete Math. (2022)) — `arXiv:2104.04940v4` read in full (citations scoped strictly to `arXiv:2104.04940v4`; the Elsevier typeset version was not consulted).
- **Shigeki Akiyama, Jun Luo, Ryotaro Okazaki, Wolfgang Steiner, Jörg Thuswaldner**, *"Similar dissection of sets"* (`https://arxiv.org/abs/1001.4203`, arXiv:1001.4203) — Introduction, p. 1. Credits Maltby with the only dissection of a square into three congruent pieces; nothing on five copies.
- Jed Yang, "Rectangular tileability and complementary tileability are undecidable" ([arXiv:1212.3380](https://arxiv.org/abs/1212.3380)).
- **Robert Dumitru, Quinn Perian, Alexander Nealey, Mohammed Mannan, Eddie Beck, Nick Castro, David Gay, Dipen Mehta, Anish Pandya, Ejay Cho**, *"On Dividing a Rectangle"* (`https://arxiv.org/abs/1808.06481`, arXiv:1808.06481) — Read in full. Proves that no square is trisected into non-rectangular congruent pieces; three copies only.
- **Bushra Basit, Zsolt Lángi**, *"On monohedral tilings of a regular polygon"* (`https://arxiv.org/abs/2109.14264`, arXiv:2109.14264) — Introduction, p. 1. Reports the three-copy theorem of Maltby for a square.
- **Kinga Nagy, Viktor Vigh**, *"Monohedral Tilings of a Convex Disc with a Smooth Boundary"* (`https://arxiv.org/abs/2110.11800`, arXiv:2110.11800) — Introduction, p. 2. Reports the three-copy theorem of Maltby for a rectangle.
- **Angel Ivanov Raychev**, *"Four-arm polyominoes in Golomb's hierarchy: A complete classification with Lean verification"* (`https://arxiv.org/abs/2609.13641`, arXiv:2609.13641) — Abstract, and a text search of the PDF. Classifies which four-arm polyominoes tile rectangles; no statement on odd order.
- **Michael Reid**, *"Tiling a square with eight congruent polyominoes"* (`https://doi.org/10.1006/jcta.1997.2860`, J. Combin. Theory Ser. A (1998)) — ZbMATH review. An infinite family of polyominoes of order eight; nothing on order five.
- **David Gale, Solomon W. Golomb, Robert Haas**, *"Mathematical entertainments: Tiling rectangles with polyominoes"* (`https://doi.org/10.1007/bf03027292`, Math. Intelligencer (1996)) — ZbMATH review; the article itself was not opened. A survey of which polyominoes tile rectangles, from which the paper takes nothing.
- **Michael Reid**, *"Many L-shaped polyominoes have odd rectangular packings"* (`https://doi.org/10.1007/s00026-014-0226-9`, Ann. Comb. (2014)) — Abstract, as quoted in a scholar search; the article itself was not opened. Odd numbers of copies for particular L-shaped polyominoes, not five.
- **Solomon W. Golomb**, *"Polyominoes which tile rectangles"* (`https://doi.org/10.1016/0097-3165(89)90082-4`, J. Combin. Theory Ser. A (1989)) — ZbMATH review. Examples for every order that is a multiple of four; nothing on order five.
- **Karl A. Dahlke**, *"A heptomino of order 76"* (`https://doi.org/10.1016/0097-3165(89)90084-8`, J. Combin. Theory Ser. A (1989)) — ZbMATH review. The even orders 92 and 76 of two particular polyominoes.
- **Liping Yuan, Carol T. Zamfirescu, Tudor I. Zamfirescu**, *"Dissecting the square into five congruent parts"* (`https://doi.org/10.1016/j.disc.2015.08.009`, Discrete Math. 339 (2016), 288-298) — As reported in two papers read in full, by Rao, Ren and Wang and by Maldonado and Roldán-Pensado. Five congruent convex tiles of a square; a non-rectangular polyomino is not convex.
- David A. Klarner, "Packing a rectangle with congruent N-ominoes" ([doi:10.1016/s0021-9800(69)80044-x](https://doi.org/10.1016/s0021-9800(69)80044-x)).
- **Jean-Paul Delahaye**, *"Inépuisables polyominos"* (`https://doi.org/10.3917/pls.582.0070`, Pour la Science 582 (2026)) — Text extracted from the public PDF, searched for the orders three and five. A popular article that states the theorem on three copies and says nothing on five.
- **Olivier Bodini**, *"Tiling a Rectangle with Polyominoes"* (`https://doi.org/10.46298/dmtcs.2313`, Discrete Math. Theor. Comput. Sci. Proc. (2003)) — Abstract. Bricks tiled by a family of polycubes are those tiled by a finite set of bricks; no result on order five.

## License

Apache-2.0 (see `LICENSE`).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
