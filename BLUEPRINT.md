# Blueprint: proving the 7 target statements

This is the plan the proof units followed. It says which file holds which
statement, what each statement rests on, how large each proof was expected to be,
and which unit owned which file. Every statement is now proved: 36 files, 989
nodes, 0 open (`tools/stats.py .`); the first two increments are 20 files and
561 of those nodes. The plan is kept as the record
of the campaign; the sizes in section 6 are the estimates made before the
proofs, about 27,000 lines, against the 15,971 lines (currently 16,008 lines with license headers and later edits) that were written for the
first two increments (with the nine-statement `Main.lean`). For the third, section
11.4 estimated about 9,250 lines for the case units; its 16 files have 11,141 (currently 11,210 with license headers and later edits)
lines in all.

The third increment (case (I) of five copies: Theorem A18 and Corollary A19) is
planned in section 11. Its 16 files are now imported by `Main.lean` through
`CaseIClosure.lean`, and the counts of sections 1 and 5 include them; the
sections 2 to 10 are otherwise the plan of the first two increments.

Sources are the companion working drafts:
R1 = `working-drafts/report.md`, R2 = `report-2.md`, R3 = `report-3.md`,
R4 = `report-4.md`; and A2 = `working-drafts/report-A2.md`.
The target statements quote them through `sources/excerpts.md`.

The Spec is the one of the third increment (history in `SPEC-CHANGES.md`):
seven statements, (a) to (d), (h), and the new
(i) `theoremA18_no_case_one_tiling` and (j) `corollaryA19_no_five_copy_tiling`.
The statements (e), (f), (g) of the second increment were retired; their proofs
stay as internal theorems (section 4).

## 1. Where things stand

| | count | receipt |
|---|---|---|
| library files added | 36 | `tools/stats.py .` |
| nodes (Lean theorems) | 989 | same |
| proved | 989 | same |
| open (`sorry`) | 0 | same; historical (v1): the build of every module printed 7 sorry warnings, all from the stubs of the seven-statement Spec |
| target statements restated and derived from internal nodes | 7 of 7 | `Main.lean` has no `sorry` of its own |
| target statements proved (no `sorryAx` in `Verify.lean`) | 7 of 7 | `Verify.lean`: every line shows `propext`, `Classical.choice`, `Quot.sound` only |
| historical (v1): kernel comparator, `Main` against `Spec` | 7 theorems, 56 constants, 0 mismatches | the Lean verification CLI (section 2), on the seven-statement Spec |
| current: kernel comparator, library root `PolyominoOddOrder` against `Challenge.lean` | 20 theorems, 57 definitions, 0 mismatches | `PolyominoOddOrder/receipt.json` (`kernel_audit`) |
| block quotations checked against the reports | 33 of 33 found | `tools/quote_check.py . R1 R2 R3 R4 A2 sources/excerpts.md` |

"Derived" means: each target statement has a Lean proof from the internal
nodes. A statement is proved when none of the nodes it rests on is open; with
no open node left, every one of the 7 is proved.

Build (Lake 5.0 has no `-j`):

    nice -n 15 env LEAN_NUM_THREADS=1 lake build PolyominoOddOrder.Main

The `lake build` defaults include the library root. Its imports were
`Basic` and `Main` in v1 and now also include `Witness` and the four MaxLean
modules. `Main.lean` and `Challenge.lean` share the seven original theorem
names, so they cannot be imported together (section 2).

## 2. Comparator: the form of the target statements

**Current comparison.** The statement file is `Challenge.lean`. The check compares
it with the library root `PolyominoOddOrder`, and
`PolyominoOddOrder/receipt.json` records 20 theorems, 57 definitions and no
mismatch (`kernel_audit`). The build by name is now:

    lake build PolyominoOddOrder Challenge Solution PolyominoOddOrder.Sanity PolyominoOddOrder.Verify

**Historical comparison (v1).** The statement file was the module
`PolyominoOddOrder.Spec` with 7 statements, all proved in `Main.lean`. That
comparison covered 7 theorems and 56 constants. Below, "the Spec" is that file. It is
no longer in the package, and the same check now takes `Challenge.lean` in its
place.

`the Lean verification CLI` (function `run_kernel_surface_and_comparator` of
Reported external computations (not included in this standalone package)) loads the Spec module and the library root in two separate
environments and compares, by name, the kernel type of every Spec theorem and the
type and value of every project definition those types reach. Equality is
structural equality of kernel terms: binder names and binder kinds count. So:

* The proved library declares the Spec's own names in the Spec's namespace and
  never imports `Challenge.lean`.
* Two files of the library supply the definitions of `Challenge.lean`.
  `PolyominoOddOrder/MaxLeanOrderSearch.lean` declares six of them:
  `TilesRectangle`, `HasOrder`, `monomino`, `lTromino`, `discProto` and
  `discTiles`. `PolyominoOddOrder/Defs.lean` declares all the others.
* `Defs.lean` is the definition part of the v1 Spec, copied character for character by
  `tools/gen_defs.py`. `Main.lean` is the Spec's 7 statements with their doc
  comments, copied by `tools/gen_main.py`, each followed by a one-line proof
  from an internal node. Neither file is edited by hand. In v1 a new definition of
  the Spec meant a rerun of `gen_defs.py`, and at a new statement `gen_main.py`
  stopped until its proof table had an entry for it. Neither script fits the
  present `Challenge.lean`: `gen_defs.py` would also copy the six definitions of
  `MaxLeanOrderSearch.lean`, and `gen_main.py` stops at the 13 statements added
  in v2.
* No proof unit touches `Defs.lean`, `Main.lean`, `Challenge.lean`, `Sanity.lean`,
  `Verify.lean` or the fidelity records.

`tools/comparator_check.py` is a quick local helper, not the comparator: it
checks that every theorem name in `comparator.json` is declared in
`Challenge.lean` and that `Challenge` and `Solution` build. A successful exit
does not show that the theorem types or the definitions they reach agree; that
comparison is the kernel check above, recorded in `PolyominoOddOrder/receipt.json`
(`kernel_fidelity`, spec module `Challenge`):

    python3 tools/comparator_check.py .

**Last step in v1.** The root file imported `PolyominoOddOrder.Basic` and
`PolyominoOddOrder.Main`. `Verify.lean` and `Sanity.lean` imported
`PolyominoOddOrder.Main` directly in v1. Both now import the library root
`PolyominoOddOrder`. In the second increment the `Sanity.lean` receipts for 57(a), 57(b) and 59+60 used Corollary
63's proof, and in the third those three statements and Corollary 63 left the
Spec (`SPEC-CHANGES.md`), so their receipts went with them. The
three changes go together: when `Sanity` imports `Main` while the root still
imports the Spec, the gate's audit of the root fails on the clash of names
between the Spec and `Defs`. In v1 the default target (`lake build`)
was the proved library alone, and `Spec`, `Sanity` and `Verify` were built by name
(historical command; the current one is at the top of this section):

    lake build PolyominoOddOrder PolyominoOddOrder.Spec PolyominoOddOrder.Sanity PolyominoOddOrder.Verify

`check-lean -f` builds the root, the statement file (`Spec` in v1, now
`Challenge.lean`) and Sanity itself, runs `Verify`, and
compares the root against the statement file. Until Theorem A18 and Corollary A19 have
no open node, their lines in `Verify` show `sorryAx` and the gate does not bind
them. Every merge of
a proof changes `sources_sha256` of `fidelity.json`, which covers all `.lean`
files of the library, so it is recomputed after the last merge and before the
final `check-lean -f` (which refuses a stale value).

Palomar's limits: every file has a `module` header after its copyright/license comment (note `tools/stats.py` currently checks `startswith('module\n')` and rejects the 5-line Apache copyright header on the 36 files it checks),
and no file may pass 10,000 lines; the largest estimate below is about 4,400.

## 3. The reports' words in Lean

The reports choose isometries `g_T`, `g_i` and define spines from them. The
skeleton fixes one structure for that setting, `Frame a b d t i₀ κ`
(`Spine.lean`): `t i₀` is the tile `T` on row 0, `box(T) = [0, a) x [0, d)`, and
`t i` is the image of `T` under `κ i` (so `κ i` is `g_i g_T^{-1}`, and `κ i₀` is
the identity). Everything the reports say about a tile is then a statement about
the switches and the shift of `κ i`:

| report | Lean |
|---|---|
| `T_i` is vertical / horizontal | `(κ i).swap = true` / `false` |
| spine column `c_i` of a vertical tile | `(κ i).shift.1` |
| right-type / left-type (box right / left of the spine) | `(κ i).negX = false` / `true` |
| keeps / reverses the order of the columns of `T` | `(κ i).negY = false` / `true` |
| `x_i`, `y_i` (first column, first row of the box) | `(κ i).boxX d`, `(κ i).boxY a` |
| spine row of a horizontal tile; up-type / down-type | `(κ i).shift.2`; `negY = false` / `true` |
| `u[x]`, `v[y]` | `colCount (t i₀) x`, `rowCount (t i₀) y` |
| `u_0`, `u_1`, `t` | `colCount (t i₀) 0`, `colCount (t i₀) (a - 1)`, `rowCount (t i₀) (d - 1)` |
| type H1 (case (II.2) for `k = 5`) | `TypeH1 a b d t i₀ κ` |
| case (II.3); the setting of Proposition 61 for `k = 3` | `TypeH2 a b d t i₀ i₁ κ` |
| `T' = F(T)` / `T' = H(T)` | `(κ i₁).negX = false` / `true` |
| outer / inner tile at the left wall (`boxX = 0`) | `negX = false` / `true` |
| outer / inner tile at the right wall (`boxX = a - d`) | `negX = true` / `false` |
| `s` full bottom rows of `T` | `FullRows (t i₀) a s` |
| exit points in cyclic order (Lemma 1) | positions `bpos a b` of boundary cells, increasing |
| a path `gamma` in a tile and "R minus gamma" (Lemma 56) | the whole tile `T` and `component (R a b \ T) q` |
| the placement `(t, x, y)` of the box that is the map of an isometry `g` (R3 section 1) | `g.toPlacement w h` |

These statements were tested outside Lean on real tilings: `tools/frame_check.py
6 48` enumerates 11,772 tilings by non-rectangular polyominoes of at most 6
cells, takes every tiling with a tile on row 0 and every choice of the `κ i`
(33,932 settings), and checks Lemma 4, Lemma 9, the clean lines and blocks, the
first facts about type H2, and for type H1 Lemma 25 (a), (b), the column blocks,
Lemma 30 (a), (b) and Theorem 22: no failure, and five planted sign errors are
each caught. Only 28 of those settings have one horizontal tile (all with
`d = a`), so the type H1 statements are lightly exercised.

## 4. The graph

File level (an arrow reads "is imported by"):

```mermaid
graph LR
  Defs --> Grid --> Iso --> Box --> Tiling --> Crossing
  Crossing --> Corners --> Spine --> H1 --> H1Top --> ThreeCopy
  Crossing --> CaseI
  H1Top --> CaseII3Square --> CaseII3
  ThreeCopy --> CaseII2Long --> CaseII2
  ThreeCopy --> CaseIOpposite
  CaseI --> CaseIOpposite
  CaseII2 --> CaseII
  CaseII3 --> CaseII
  CaseII --> SearchBridge --> Main
  CaseIOpposite --> Main
  CaseII --> CaseIClosure
  FourCorners --> CaseIClosure
  ThreeN --> CaseIClosure
  ThreeOWide --> CaseIClosure
  AdjacentO --> CaseIClosure
  OppositeO --> CaseIClosure --> Main
```

The 16 files of the third increment and their own graph are in section 11;
`CaseIClosure.lean` imports the five case files that hold its entry statements
and `CaseII.lean`.

Statement level, one line per target statement (`<-` reads "is derived from"):

* (a) `corollary1a_crossing` <- `crossing` <- `interlace` <- `exists_separation`
  <- `walkPot_adj`, `walkPot_boundary` (`Crossing.lean`).
* (b) `lemma2_no_opposite_corners` <- `no_opposite_corners` <- `crossing`,
  `Congruent.dims`, `EdgeConnected.isRectangular_of_thin`.
* (c) `lemma3_adjacent_corners_full_row` <- `adjacent_corners_full_row` <-
  `lemma3_step_i`, `lemma3_step_ii` <- `interlace_bottom`.
* (d) `theorem62_no_three_copy_tiling` <- `three_copy` <- `IsTiling.two_le`,
  `row_tiling_of_two_corners` (Lemmas 2, 3), `theorem6_three` (Lemmas 4, 5),
  `TypeH1.proposition27` (<- `corollary23` <- `theorem10`, `theorem22`; and
  `proposition28` <- `lemma25a` to `lemma25c`), `proposition61`.
* (e), (f), (g) were retired from the Spec in the third increment
  (`SPEC-CHANGES.md`): Corollary A19 says that the 5-copy tiling in
  their hypotheses does not exist. Their proofs stay in the library as internal
  theorems, which the paper cites as steps and `Verify.lean` prints; the lines
  below are those internal theorems.
* (e) Corollary 63, `corners_in_distinct_tiles`
  (`CaseII.lean`) <- `row_tiling_of_two_corners`,
  `theorem6_five`, then `three_copy` for (II.1), `corollary39` for (II.2) (<-
  `corollary35`, `corollary29`, `proposition37`, `proposition38`), `theorem55`
  for (II.3) (<- `theorem41`, `counts_bottom_top`, `proposition53`,
  `proposition54`).
* (f) Proposition 57 (a), `sides_are_intervals` <-
  `bottom_is_interval` <- `enclosure`, `component_boundary`;
  Proposition 57 (b), `corner_tile_sides` <-
  `corner_tile_avoids_far_column` <- `enclosure`, `component_boundary_outer`.
* (g) Corollary 59 and Proposition 60, `free_tile_one_side` <-
  `free_tile_not_adjacent` (Corollary 59, <- `enclosure`) and
  `free_tile_not_opposite` (<- `PatternD.absurd`, Proposition 60, <-
  Proposition 58, which uses `three_copy`). The conclusion is the one of the
  second increment's amended statement: no two different sides are both met.
* (h) `theorem21_search_bridge` <- `search_bridge` <- `three_copy` (3 copies),
  `corners_in_distinct_tiles` and `familyI_of_corners` (5 copies; R3 Lemma
  15 (a)) <- `IsTiling.exists_corner_order`, `IsTiling.exists_placements`,
  `IsTiling.corner_tile_subset_box`, `preimageAt_subset`,
  `card_lt_of_not_isRectangular`, `EdgeConnected.width_add_height_le_card`.
* (i) `theoremA18_no_case_one_tiling` <- `case_one_absurd` (`CaseIClosure.lean`)
  <- `exists_frame`, `frame_absurd` <- the entry statements of the case files
  (section 11.4).
* (j) `corollaryA19_no_five_copy_tiling` <- `no_five_copy` (`CaseIClosure.lean`)
  <- `case_one_absurd`, `corners_in_distinct_tiles`.

The proofs written out in the skeleton are exactly these assembly steps:
`three_copy`, `proposition61` from its three steps, `theorem22`, `corollary23`,
`proposition34` from `Layout31.absurd`, `corollary35`, `corollary39`,
`theorem55`, `free_tile_one_side`, `enclosure_not_congruent`,
`corners_in_distinct_tiles` (Corollary 63), `search_bridge` (Theorem 21). They show that the statements of the nodes fit together.

## 5. Nodes by file

Columns: the node, its source, the idea of the proof, what it uses outside its
own file besides the foundation, and an estimate in lines of Lean. A node marked
**P** is PROVISIONAL (an intermediate statement inside one unit's file; the
owner may restate it), **U** is also UNSURE. Unmarked open nodes are binding:
other files use them, and they change only through the manager.

### `Defs.lean` (0 nodes, 0 open)

The 40 definitions of the Spec, generated. No unit.

### `Grid.lean` (47 nodes, 0 open)

Proved: membership in `R` and its sides, `card_R`, `side_*`, `corner_*`,
`Meets`, `Adj.symm`, `Adj.ne`, the reach relation (`Reach.refl`, `trans`,
`step`, `symm`, `mono`, `mem_right`), `edgeConnected_of_hub`,
`EdgeConnected.union`, `union_of_adj`, `mem_component`, `component_closed`.

| node | source | idea | est. |
|---|---|---|---|
| `Reach.exists_walk` | R1 Lemma 1, the chain `s_0, ..., s_r` | induction on the chain | 30 |
| `EdgeConnected.exists_in_row` | R1 Lemma 4 (c) proof | along a chain the row changes by at most 1 | 60 |
| `EdgeConnected.exists_in_col` | same | the same for columns | 50 |
| `edgeConnected_rowSegment` | R1 Lemma 3 (ii) | hub at the left end, induction on the length | 50 |
| `edgeConnected_rect` | R1 Lemma 3 (ii) | rows joined along one column, `EdgeConnected.union` | 80 |
| `edgeConnected_component` | R4 Lemma 56 | a chain from `q` stays in the component | 30 |
| `EdgeConnected.subset_component` | R4 Lemma 56 proof | `Reach.mono` and `Reach.trans` | 30 |
| `sum_rowCount_of_cover` | R4 Lemma 24, Prop. 61 (2) | a row of `R` is the disjoint union of the tiles' rows | 70 |
| `sum_colCount_of_cover` | same | the same for columns | 50 |

### `Iso.lean` (27 nodes, 0 open)

Proved in full: `one`, `comp`, `inv` and their `apply` lemmas, injectivity,
`mem_image_iff`, `image_comp`, `card_image`, `adj_apply_iff`,
`edgeConnected_image`, `isPolyomino_image`, the named symmetries `translate`,
`flipX`, `flipY` (the reflection `F`), `halfTurn` (`H`), `transpose` with
`image_R_*`, and `Congruent.refl`, `symm`, `trans`, `card_eq`, `isPolyomino`.

### `Box.lean` (29 nodes, 0 open)

Proved: `mem_xSpan`, `mem_ySpan`, `mem_boundingBox`, `subset_boundingBox`,
`exists_hole_of_not_isRectangular`, monotonicity, spans inside `R`,
`boundingBox_subset_R`, `Congruent.dims`, `not_congruent_of_smaller`,
`Congruent.isRectangular_iff` (the last three from the open image lemmas).

| node | source | idea | est. |
|---|---|---|---|
| `xSpan_eq_Icc`, `ySpan_eq_Icc` | R1 Lemma 4 (a) proof, "smallest rectangle" | least and greatest coordinate of a non-empty finite set | 100 |
| `width_le_of_subset_R`, `height_le_of_subset_R` | R1 Lemma 2 proof | `card_le_card` into `Ico 0 a` | 50 |
| `xSpan_eq_of_width_eq`, `ySpan_eq_of_height_eq` | R1 Lemma 2, "hence equal to R" | a subset of `Ico 0 a` with `a` elements is all of it | 80 |
| `isRectangular_iff_card` | "T is its box" | `card_product`, `eq_of_subset_of_card_le` | 70 |
| `xSpan_image`, `ySpan_image` | R1 section 1, Boxes | 8 cases of the switches | 120 |
| `boundingBox_image`, `width_image`, `height_image`, `isRectangular_image_iff` | same | from the two span lemmas | 130 |
| `EdgeConnected.isRectangular_of_thin` | R1 section 1, Thin rectangles | `exists_in_row` / `exists_in_col` in a strip | 70 |

### `Tiling.lean` (21 nodes, 0 open)

Proved: `corner_mem_R`, `corner_injective`, `IsTiling.subset_R`, `exists_tile`,
`tile_unique`, `tile_isPolyomino`, `tiles_congruent`, `tile_not_isRectangular`,
`of_tile`, `dims`, `map` and from it `flipX`, `flipY`, `halfTurn`, `transpose`.

| node | source | idea | est. |
|---|---|---|---|
| `IsTiling.pos` | R1 section 1 | a non-empty tile lies in `R a b` | 30 |
| `IsTiling.card_mul` | R1 (N2), `a b = k n` | `card_biUnion` of disjoint tiles, `Congruent.card_eq` | 60 |
| `IsTiling.two_le` | R1 section 1, Thin rectangles | `isRectangular_of_thin` on one tile | 60 |
| `IsTiling.reindex` | — | the three fields under an equivalence | 30 |
| `IsTiling.lower_part` | R1 Theorem 6 (II.1); R4 Cor. 63 | a cell below the line is in a tile that lies below it | 120 |
| `IsTiling.upper_part` | same | the same, moved down by `c` | 100 |

### `Crossing.lean` (33 nodes, 0 open)

Fact (F) is replaced by a parity count; the file's header explains it.
`tools/parity_check.py 11` checks `walkPot_adj` and `walkPot_boundary` on
2,507,780 chains in rectangles up to 4 by 4: no failure (a planted wrong
correction term is caught).

| node | source | idea | uses | est. |
|---|---|---|---|---|
| `bpos_injective` | R1 Lemma 1, "Exit points ... are distinct" | case split on the four sides, `omega` | | 40 |
| `walkPot_adj` **P** | replaces R1 fact (F) | vertical neighbours: no step of the chain touches the cell; horizontal: steps into and out of the column below pair up, except at an end | | 400 |
| `walkPot_boundary` **P** | R1 Lemma 1 | bottom row: only the end corrections; right, top, left: count the steps across one column line and compare with the ends beyond it | | 350 |
| `exists_separation` | R1 (F) with Lemma 1 | a chain in `S` from `p` to `p'` (`Reach.exists_walk`); `β` is the parity | Grid | 120 |
| `interlace` | R1 Lemma 1 | `β` differs at `q` and `q'` and is constant on `S'` if `S'` avoids `S` | | 60 |
| `crossing` | R1 Corollary 1a | choose the four cells; equal cells meet at once; else `interlace` after ordering the positions | | 100 |
| `crossing_translate` | R4 Theorem 22 Step 1 | `crossing` after a translation | Iso | 60 |
| `interlace_bottom` | R1 Lemma 3 (i), (ii); R4 57 (a) | `interlace` with positions on the bottom row | | 80 |
| `interlace_left` | R4 Lemmas 32, 36, 40, 43 | `interlace` on the left column | | 80 |
| `component_boundary` | R4 Remark after Lemma 56 | `β` is constant on a component of `R` minus `S` | | 50 |
| `component_boundary_outer` | R4 Corollary 59 | the same for the other arc | | 50 |

### `Corners.lean` (15 nodes, 0 open)

| node | source | idea | uses | est. |
|---|---|---|---|---|
| `no_opposite_corners` | R1 Lemma 2 | strips have one tile; else every box is `R` and two tiles cross | `crossing`, `Congruent.dims` | 150 |
| `lemma3_step_i` | R1 Lemma 3 (i) | `interlace_bottom` with `q'` on the left or right column | X | 120 |
| `lemma3_step_ii` | R1 Lemma 3 (ii) | enlarge `T'` by the full rows from `d` up; `interlace_bottom` with `q' = (0, b - 1)` | X, `edgeConnected_rect` | 200 |
| `adjacent_corners_full_row` | R1 Lemma 3 | the box of `T'` is at most `a - 2` wide and `d` high | `Congruent.dims` | 150 |
| `adjacent_corners_full_top`, `adjacent_corners_full_left`, `adjacent_corners_full_right` | R4 Theorem 22 Step 1 | Lemma 3 for the image tiling | `IsTiling.flipY`, `transpose` | 170 |
| `row_tiling_of_two_corners` | R1 Theorem 6 proof | Lemma 2 leaves 4 pairs of adjacent corners; each is carried to the bottom pair | the same | 180 |

### `Spine.lean` (33 nodes, 0 open)

Definitions: `GridIso.boxX`, `boxY`, `Consecutive`, `Frame`, `cleanLines`,
`TypeH1`, `TypeH2`. Proved: `apply_of_swap`, `apply_of_not_swap`,
`Frame.isTiling`, `Frame.mem_tile_iff`, `TypeH2.mirror_form`.

| node | source | idea | est. |
|---|---|---|---|
| `Frame.exists_of_row` | R1 Lemma 4, first paragraph | `κ i = g_i g_{i₀}^{-1}`, the identity at `i₀`; `d` is the height of `T` | 120 |
| `Frame.two_le`, `Frame.cols`, `Frame.two_le_d`, `Frame.exists_in_row` | R1 Lemma 4; R4 Prop. 61 | thin rectangles; `d = 1` makes `T` a row; `exists_in_row` | 150 |
| `Frame.horizontal_spine`, `horizontal_spine_injective`, `horizontal_far_row` | R1 Lemma 4 (a) | the image of row 0 is `a` cells in a row of `R`; tiles are disjoint; the box is tight | 200 |
| `Frame.vertical_spine`, `vertical_bounds` | R1 Lemma 4 (b) | the image of row 0 is a column segment; the box is the image of `box(T)`; the spine avoids row 0 | 210 |
| `Frame.separated_by_spine_row` | R1 Lemma 4 (c) | a connected set without a cell in row `r` is on one side | 60 |
| `Frame.vertical_rowCount`, `vertical_colCount`, `vertical_mem` | R2 Lemma 9; R4 Prop. 61 (1) | the image of a column of `T` is a row of the tile; `card_image` | 140 |
| `Frame.clean_line` | R1 Lemma 5 (a) | Lemma 4 (c) and the side of the spine the tile lies on | 80 |
| `Frame.block` | R1 Lemma 5 (b) | a one-tile block is a rectangle; the tile's own clean line is next to its spine | 300 |
| `Frame.two_mul_blocks_le` | R1 Lemma 5 (c) | every tile lies in one block, every block holds two | 120 |
| `TypeH2.top_mem`, `top_rowCount`, `top_colCount`, `TypeH2.bounds` | R4 Prop. 61 (1); R1 Theorem 6 (II.3) | `mirror_form` and `mem_tile_iff` | 180 |
| `colCount_image_flipX`, `rowCount_image_flipX`, `Frame.mirror`, `TypeH1.mirror`, `TypeH2.mirror` | "mirror image" throughout R4 | conjugate every `κ i` by the mirror image | 290 |
| `theorem6_five` | R1 Theorem 6 | `5 >= 2t`: two blocks hold 2 and 3 tiles (`lower_part`, `upper_part`); one block gives H1 or H2 | 350 |
| `theorem6_three` | R4 Theorem 62 proof | `3 >= 2t` gives one block | 150 |

Not needed for Theorem 62: `theorem6_five`, the mirror lemmas.

### `H1.lean` (11 nodes, 0 open)

Definition: `colMarks`. Proved from their steps: `TypeH1.theorem22`,
`TypeH1.corollary23`.

| node | source | idea | est. |
|---|---|---|---|
| `Frame.column_blocks`, `column_blocks_unique` | R2 Theorem 10 Step 3; R4 Lemma 25 (b) | a tile's own mark is next to its spine column | 330 |
| `TypeH1.bounds` | R1 Lemma 4 | a vertical tile exists | 30 |
| `TypeH1.theorem10_spines` | R2 Theorem 10 Steps 1, 2 | the spine fills its column above row 0 | 150 |
| `TypeH1.theorem10_blocks` | R2 Theorem 10 Steps 4, 5 | a one-tile block has `d >= 2` cells in each row from `d` up, against Lemma 9 at the bare positions | 250 |
| `TypeH1.theorem10` | R2 Theorem 10 Step 6 | every column is a spine column, so `T` is row 0 | 200 |
| `TypeH1.theorem22_top_row` | R4 Theorem 22 Step 1 | the two top corner tiles share the box `[0, a) x [b - a, b)` and cross | 200 |
| `TypeH1.theorem22_full_column` | R4 Theorem 22 Step 2 | pull the top row back to `T` | 120 |
| `Frame.even_of_full_column` | R4 Theorem 22 Step 3; used again by Theorem 41 | every tile has a full row of `R` on one side of its box; blocks of two | 400 |

### `H1Top.lean` (13 nodes, 0 open)

Definitions: `TypeH1.topTiles`, `FullRows`.

| node | source | idea | est. |
|---|---|---|---|
| `TypeH1.lemma25a` | R4 Lemma 25 (a) | `T` stays below row `b - 1`; a top tile lies in the square under the top row | 150 |
| `TypeH1.lemma25b` | R4 Lemma 25 (b) | the cell above a mark is in a top tile of that block | 100 |
| `TypeH1.lemma25c` | R4 Lemma 25 (c) | one top tile covers the top row of its block | 200 |
| `TypeH1.lemma25d` | R4 Lemma 25 (d) | two tiles, at most `d` cells each; `w = d` puts a cell on the other spine | 100 |
| `TypeH1.proposition28_step1` | R4 Prop. 28 (1) | the spine collision | 300 |
| `TypeH1.proposition28` | R4 Prop. 28 (2) | `a = (k - 1) h`, so `T` is the rectangle of its bottom `h` rows | 300 |
| `TypeH1.proposition27` | R4 Prop. 27 | for `k = 3` both vertical tiles are top tiles; Corollary 23 and Proposition 28 | 120 |
| `TypeH1.corollary26`, `corollary29` | R4 Cor. 26, 29 | at most `d` cells of a tile in a row | 240 |
| `Frame.exists_fullRows`, `Frame.thick_spine` | R4 Lemma 30, (b) | the least row not full; the image of the full rows | 120 |
| `TypeH1.lemma30a`, `lemma30cd` | R4 Lemma 30 (a), (c), (d) | box tightness; Lemma 9 | 240 |

Not needed for Theorem 62: Corollaries 26, 29 and Lemma 30.

### `ThreeCopy.lean` (14 nodes, 0 open)

Proved from their inputs: `proposition61`, `three_copy`.

| node | source | idea | est. |
|---|---|---|---|
| `proposition61_rows` | R4 Prop. 61 (2) | `sum_rowCount_of_cover` with `top_rowCount`: the rows of `V` are symmetric | 200 |
| `proposition61_cols` | R4 Prop. 61 (3) | `sum_colCount_of_cover`: the columns of `box(V)` are symmetric, so the far column has `a` cells | 200 |
| `proposition61_end` | R4 Prop. 61 (4) | `V` lies in the rows `[d, b - d)`, so `T` is its box | 200 |

### `CaseII2Long.lean` (117 nodes, 0 open)

Definition: `Layout31`. Proved from their inputs: `proposition34`, `corollary35`.

| node | source | idea | est. |
|---|---|---|---|
| `proposition31` | R4 Prop. 31 (i), (ii) | Corollary 26; two tiles alone cover each row `d <= r < h` | 400 |
| `Layout31.mirror` **P** | "and mirror images" | `TypeH1.mirror` | 100 |
| `Layout31.prop31_iii` **P** | R4 Prop. 31 (iii) | only one box reaches those cells | 150 |
| `Layout31.prop31_vi` **P** | R4 Prop. 31 (vi) | the line `y = h` is clean; `lower_part`, `three_copy` | 150 |
| `Layout31.lemma32a`, `lemma32b` **P** | R4 Lemma 32 (a), (b) | `interlace_left` | 300 |
| `Layout31.lemma32d_A`, `lemma32d_B`, `lemma32d_C`, `lemma32d_D` **P** | R4 Lemma 32 (d) | count column 0: a spine has `a` cells there, a far column `t` | 530 |
| `Layout31.lemma32a_inner` **P** | R4 Lemma 32a | `column_blocks` for the two top tiles | 100 |
| `Layout31.excl_D`, `excl_AA`, `excl_BB`, `excl_AB`, `excl_BC` **P** | R4 Prop. 33, 34 | the counts of Lemma 32 (d) against `a + h <= 5d - 1` or (vi) | 490 |
| `Layout31.excl_CC` **P** | R4 Prop. 33; Prop. 34 steps (1) to (5) | spine collision at `(2e - 1, d - 1)` | 600 |
| `Layout31.excl_AC` **P** | R4 Prop. 34, steps (1) to (4b) | the longest case | 700 |
| `Layout31.absurd` | R4 Prop. 34 | 16 cases of four switches: 7 exclusions and their mirror images | 80 |

### `CaseII2.lean` (66 nodes, 0 open)

Proved from its inputs: `corollary39`.

| node | source | idea | est. |
|---|---|---|---|
| `lemma36a` **P** | R4 Lemma 36 (a) | boxes lie in `R`; Lemma 30 (a) | 120 |
| `lemma36b` **P** | R4 Lemma 36 (b) | `interlace_left` in `[0, a) x [0, d + 1)` with a piece of a chain | 200 |
| `lemma36c` **P** | R4 Lemma 36 (c) | (b) through `vertical_mem` | 80 |
| `lemma36d` **P** | R4 Lemma 36 (d) | count column 0; the fourth state dies by Lemma 25 (b) | 400 |
| `lemma36e`, `lemma36f` **P** | R4 Lemma 36 (e), (f) | from (d); a spine cell in row `d - 1` | 160 |
| `proposition37` | R4 Prop. 37 | three top tiles force `a = 3d` and too many full rows | 450 |
| `proposition38` | R4 Prop. 38 | Steps 1 to 4 and the tail for `h = d` | 1,300 |

### `CaseII3Square.lean` (6 nodes, 0 open)

Proved: `exists_vertical5`.

| node | source | idea | est. |
|---|---|---|---|
| `lemma40a`, `lemma40b` **P** | R4 Lemma 40 (a), (b) | every box spans the width; `interlace_left` | 350 |
| `lemma40c` **P** | R4 Lemma 40 (c) | Lemma 9 | 100 |
| `theorem41` | R4 Theorem 41 | a full end column gives an even number of tiles (`Frame.even_of_full_column`); else count the walls and compare with the reflected tiling | 700 |

### `CaseII3.lean` (17 nodes, 0 open)

Definitions: `bottomTiles`, `upperTiles`. Proved from its inputs: `theorem55`.

| node | source | idea | est. |
|---|---|---|---|
| `corollary42` **P** | R4 Cor. 42 | Theorem 41; rows between `d` and `b - d` | 150 |
| `lemma43a`, `lemma43b` **P** | R4 Lemma 43 (a), (b) | as Lemma 36 (b); box tightness | 350 |
| `lemma43c` **P** | R4 Lemma 43 (c) | `h = 2s` puts three spines in one band; `column_blocks` | 400 |
| `counts_bottom_top` | R4 section 5h, opening | Lemma 43 (b), (c) and three vertical tiles | 80 |
| `proposition44` **P** | R4 Prop. 44 | two stacked tiles; four cases of `G` and the spines | 700 |
| `lemma45a`, `lemma45b` **P U** | R4 Lemma 45 (a), (b) | count column 0 between `T` and `T'` | 600 |
| `lemma48a`, `lemma48b`, `lemma48c` **P** | R4 Lemma 48 | an end row of one box is a spine row of the other | 260 |
| `lemma52a`, `lemma52b`, `lemma52c` **P** | R4 Lemma 52 | `G` maps row `s` outside `T` onto row `b - 1 - s` outside `T'` | 450 |
| `proposition53` | R4 Prop. 53 | row counts of the image tiling under `G` | 700 |
| `proposition54` | R4 Prop. 54 | the two bottom boxes; `G = F` against Lemma 48 (a), `G = H` by the walls | 450 |

### `CaseII.lean` (1 nodes, 0 open)

Proved from its inputs: `corners_in_distinct_tiles`, Corollary 63 in its
internal form (`row_tiling_of_two_corners`, `theorem6_five`, `three_copy`,
`corollary39`, `theorem55`). No unit.

### `SearchBridge.lean` (10 nodes, 0 open)

Definition: `GridIso.toPlacement`. Proved: `GridIso.toPlacement_apply`,
`Placement.apply_injective`, `preimageAt_subset`, and `search_bridge` from its
inputs.

| node | source | idea | uses | est. |
|---|---|---|---|---|
| `card_lt_of_not_isRectangular` | R3 Lemma 15 (a) proof, "P is not B, so w h > n" | `isRectangular_iff_card` and `card_le_card` into the box | Box | 40 |
| `EdgeConnected.width_add_height_le_card` | R3 Lemma 15 (a) proof, "at least w + h - 1 cells" (no proof in the report) | add the cells one at a time, each next to an earlier one: a new cell adds at most one new row or column | Grid, Box | 200 |
| `IsTiling.corner_tile_subset_box` | R3 Lemma 15 (a) proof, "(0, 0) is the lower-left cell of B" | `xSpan_eq_Icc`, `ySpan_eq_Icc`; the least column and row are 0 | Box | 60 |
| `IsTiling.exists_placements` | R3 Remark 1.1 (a) | `toPlacement` of an isometry between two tiles; `boundingBox_image` | Iso, Box | 120 |
| `IsTiling.exists_corner_order` | R3 Lemma 15 (a) proof, "Name the tiles" | the four corner tiles are distinct; extend the injection `Fin 4 -> Fin 5` to a bijection | Tiling | 100 |
| `familyI_of_corners` | R3 Lemma 15 (a) | the 15 clauses of `FamilyI 5`, `IsSolution` from the tiling, `knownI` by `preimageAt_subset` | `card_mul`, `two_le`, `reindex` | 250 |

### `CaseI.lean` (32 nodes, 0 open)

Proved from its input: `enclosure_not_congruent`.

| node | source | idea | uses | est. |
|---|---|---|---|---|
| `exists_right_of_component`, `exists_left_of_component`, `exists_above_of_component`, `exists_below_of_component` | R4 Remark after Lemma 56 | the cells from `c` to the end of the row are neighbours | Grid | 160 |
| `enclosure` | R4 Lemma 56 | `T'` stays in the component; compare extreme columns and rows | Grid, Box | 200 |
| `CornersInDistinctTiles.flipX`, `flipY`, `transpose` | "by symmetry" | each symmetry permutes the four corners | Iso | 150 |
| `bottom_is_interval` | R4 Prop. 57 (a) | cut-off region below the tile | `component_boundary` | 250 |
| `sides_are_intervals` | R4 Prop. 57 (a) | the other sides by `IsTiling.flipY`, `transpose` | Tiling | 120 |
| `corner_tile_avoids_far_column` | R4 Prop. 57 (b) | the tile cuts off the corner `(0, 0)` | `component_boundary_outer` | 300 |
| `corner_tile_sides` | R4 Prop. 57 (b) | 16 pairs (corner, side); 8 by symmetry | Tiling | 250 |
| `free_tile_not_left_and_bottom` | R4 Cor. 59 | the fifth tile cuts off the corner `(0, 0)` | the same | 250 |
| `free_tile_not_adjacent` | R4 Cor. 59 | the other corners by symmetry | Tiling | 150 |

`sides_are_intervals` is stated and should hold for every number of tiles and
without case (I) and "not rectangular"; the target statement (f) has those
hypotheses and does not use them.

### `CaseIOpposite.lean` (60 nodes, 0 open)

Definition: `PatternD`. Proved from its inputs: `free_tile_one_side`.

| node | source | idea | est. |
|---|---|---|---|
| `proposition57d` **P** | R4 Prop. 57 (d) | `corner_tile_sides` bounds the corner boxes | 150 |
| `PatternD.prop58a` **P** | R4 Prop. 58 (a) | `interlace` with the fifth tile | 200 |
| `PatternD.prop58b` **P** | R4 Prop. 58 (b) | the corner tiles are `a` high | 300 |
| `PatternD.prop58c` **P** | R4 Prop. 58 (c) | a full row gives a 3-copy tiling of `[0, a) x [a, b)`; `upper_part`, `three_copy` | 300 |
| `PatternD.prop58d` **P U** | R4 Prop. 58 (d) | four isometries of the box, one per corner | 200 |
| `PatternD.prop58e` **P** | R4 Prop. 58 (e) | the rows below `y_5` belong to two tiles | 120 |
| `PatternD.absurd` | R4 Prop. 60 | corners in use `{BL}`, `{BL, TL}`, `{BL, TR}`; four assignments, two by the half turn | 800 |
| `free_tile_not_opposite` | R4 Prop. 60 | `PatternD.absurd` for the tiling and its transpose | 150 |

### `Main.lean` (7 nodes, 0 open)

The 7 target statements, generated, each with its proof from the nodes above
and, for (i) and (j), from `CaseIClosure.lean` (section 11).

## 6. Proof units

Each unit owns the files in its row and edits no other file. A unit may use any
statement of the skeleton, proved or not. All statements a unit needs are
already in the skeleton, so no unit waits for another to finish; the order
below is the order of value, foundation first and Theorem 62 next.

| unit | files | entry statements (others use them) | uses from other units | est. lines |
|---|---|---|---|---|
| F1 | `Grid.lean` | `exists_in_row`, `exists_in_col`, `edgeConnected_rect`, `subset_component`, `sum_rowCount_of_cover`, `sum_colCount_of_cover`, `Reach.exists_walk` | none | 450 |
| F2 | `Box.lean`, `Tiling.lean` | `Congruent.dims`, the image lemmas, `isRectangular_of_thin`, `IsTiling.two_le`, `lower_part`, `upper_part` | F1 | 1,020 |
| X | `Crossing.lean` | `interlace`, `crossing`, `crossing_translate`, `interlace_bottom`, `interlace_left`, `component_boundary`, `component_boundary_outer` | F1 | 1,400 |
| C | `Corners.lean` | `no_opposite_corners`, `adjacent_corners_full_row`, `adjacent_corners_full_top`, `row_tiling_of_two_corners` | X, F2 | 970 |
| S | `Spine.lean` | every `Frame.*` statement, `TypeH2.*`, the mirror lemmas, `theorem6_three`, `theorem6_five` | F1, F2 | 2,400 |
| HA | `H1.lean` | `Frame.column_blocks`, `Frame.even_of_full_column`, `TypeH1.corollary23`, `TypeH1.bounds` | S, X, C | 1,700 |
| HB | `H1Top.lean` | `TypeH1.proposition27`, `lemma25a` to `lemma25d`, `corollary26`, `corollary29`, `proposition28`, `Frame.exists_fullRows`, `Frame.thick_spine`, Lemma 30 | S, HA | 1,870 |
| T | `ThreeCopy.lean` | `three_copy`, `proposition61` | S, F1 | 600 |
| I1 | `CaseI.lean` | `enclosure`, `sides_are_intervals`, `corner_tile_sides`, `free_tile_not_adjacent` | X, F1, F2 | 1,830 |
| I2 | `CaseIOpposite.lean` | `free_tile_one_side` | I1, T, X | 2,200 |
| II3a | `CaseII3Square.lean` | `theorem41` | S, HA, X | 1,150 |
| II2a | `CaseII2Long.lean` | `proposition34`, `corollary35` | S, HA, HB, T, X | 3,600 |
| II2b | `CaseII2.lean` | `corollary39` | S, HA, HB, II2a, X | 2,700 |
| II3b | `CaseII3.lean` | `theorem55` | S, HA, HB, II3a, X | 4,150 |
| B | `SearchBridge.lean` | `search_bridge` | F1, F2, T, and all of case (II) through `corners_in_distinct_tiles` | 770 |
| total | | | | about 27,000 |

Order when there are fewer seats than units:

1. F1, F2, X: everything rests on them, and X carries the one argument the
   reports take from outside (fact (F)).
2. C, S, HA, HB, T: with step 1 these complete Theorem 62 (target statement
   (d)) and, on the way, (a), (b), (c). About 9,100 lines in all, leaving out
   the nodes marked "not needed for Theorem 62".
3. II3a, II2a, II2b, II3b: Corollary 63, target statement (e) of the second
   increment, an internal theorem since the third.
4. I1, I2: target statements (f) and (g) of the second increment, internal
   theorems since the third (section 4). Their Lean proofs need only X, T and
   the foundation, but their Sanity receipts are conditional on Corollary 63
   (a case (I) tiling is what the open problem asks about), so they come after
   it.
5. B: target statement (h), Theorem 21. Its own six nodes need only the
   foundation and can be proved at any time; the statement closes when
   Theorem 62 and Corollary 63 do.

`CaseII.lean` has no unit: its one statement is proved from the entry
statements of T, II2b and II3b.

The estimates are for proofs in the pure kernel with `omega`, `simp` and case
splits, at 20 to 40 lines of Lean per line of the reports' case analysis. They
are projections, not measurements; nothing of sections 5 to 5h or 7 of R4 has
been formalized yet.

## 7. Risks

**Riskiest node: `proposition38`** (`CaseII2.lean`, R4 Proposition 38). It is the
longest single argument on the path (four steps and a tail, about 1,300 lines
estimated), it rests on the statement of Lemma 36 (d) with three states at each
wall, and the report's own status for it is "proved here by hand; not
machine-checked". If its hand proof has a gap, Corollary 39 falls, and with it
target statement (e). The same holds, in smaller size, for
`Layout31.excl_AC`, `Layout31.excl_CC`, `proposition53` and `PatternD.absurd`
(R4 section 7 is marked "not yet read by any seat").

**Second: `walkPot_adj` and `walkPot_boundary`** (`Crossing.lean`). They replace
the one fact the reports import from topology. The route is mine, not the
reports'. It is checked by exhaustive test (section 5), not proved; the proofs
are list inductions with several cases at the ends of the chain. Its owner may
take another route if the three binding statements stay.

**Statements marked UNSURE** (three): `lemma45a`, `lemma45b` (the wall states of
R4 Lemma 45 written as numeric alternatives; `lemma45b` drops "exactly one box
at each wall") and `PatternD.prop58d` (only the first sentence of 58 (d)). Their
owners are expected to restate them to fit the proofs of Propositions 53, 54
and 60.

**The 47 PROVISIONAL statements** give the numeric parts of the reports'
intermediate lemmas. Parts of a lemma about "Top is an interval" or about which
cells a tile holds are stated only where a later step in the skeleton uses
them; a unit will add more.

**Type H1 is thin in the tests.** No tiling of type H1 with `d < a` is known
for any `k` (R4, after Corollary 23), so sections 5 to 5c reason about
configurations of which there is no example to test a statement on.

**Theorem 21 rests on case (II) here.** The report proves Theorem 21 from
Theorem 6 alone, with all five families. This skeleton proves it from Theorem
62 and Corollary 63 with family `I(5)` only (770 lines in place of about 2,500),
so it closes last and falls with any gap in sections 5 to 5h of R4. The second
route is described in section 8 and needs no change to any statement.

**Target statements.** I found none that cannot be proved as stated. Checked
for each: the degenerate rectangles (`a <= 0`, `a = 1`, `b = 1`) and the
coincidence of corner cells when `a = 1` or `b = 1`. In (b) and (c) the
strips (`a = 1` or `b = 1`) are allowed (two monominoes tile `R 1 2` with
`k = 2`); there `k >= 2` gives a second tile, so no tile contains both end
cells of the strip, which `not_full_strip` in `Corners.lean` proves; in (d) to (g) "not rectangular" gives
`a, b >= 2`. Statement (f) holds without two of its hypotheses (section 5,
`CaseI.lean`); that makes it weaker than it could be, not false. In statement
(h) every clause of `FamilyI 5` and of `IsProperSolution` was checked against
the tile on `(0, 0)`; once Theorem 62 and Corollary 63 are proved, the
hypothesis of (h) is used only through its `I(5)` disjunct and `hnum` not at
all, which is the same kind of slack.

## 8. Lemmas of the reports that are not on the path

Not stated in the skeleton, because no target statement needs them: R1 Corollary
7 and (N1), (N2); R2 Corollary 11 (Theorem 10 is used directly) and Proposition
12; R4 Corollary 16a, Lemma 24, Proposition 33 as a list (its content is the
exclusions of `CaseII2Long.lean`), Lemma 46, Proposition 47, Propositions 49 and
50, Corollary 51 (the second route for `G = H`), Proposition 57 (c).

The goal file also names "Theorem 6" and "Corollary 39", "Theorems 41 and 55",
"Lemma 56", "Propositions 57 to 60" as results to formalize. They are in the
skeleton as internal nodes (`theorem6_five`, `corollary39`, `theorem41`,
`theorem55`, `enclosure`, ...), not as target statements; only the 7 statements
of the Spec are compared by the comparator.

**The second route to Theorem 21** (R3 Lemmas 13, 14, 15 (b), (c)), not stated:
`theorem6_five` and `theorem6_three` give type H1 or the setting of (II.3); a
node `familyH1_of_typeH1` (for `k = 3, 5`) turns a `TypeH1` frame into a tuple
of `FamilyH1` with `g_2`, `g_3` the two top corner tiles (`theorem22_top_row`,
`lemma25a`, `corollary23`) and the rest sorted by `num` (this is where `hnum`
is used); a node `familyH2_of_typeH2` does the same from `TypeH2.bounds`.
About 2,500 lines, independent of sections 5 to 5h of R4. Add it to
`SearchBridge.lean` only if case (II) does not close.

## 9. Rules for a proof unit

* Edit only your files. Add helper lemmas there, in the library's namespace.
* Do not change a binding statement. If one is wrong or too weak, stop on that
  node, write down the statement you need and why, and tell the manager; the
  owner changes it.
* A PROVISIONAL statement in your own file is yours to restate, split or drop,
  as long as the binding statements of the file are proved as they stand.
* No `sorry`, `native_decide`, `axiom`, `unsafe` in finished work; `decide` on
  small finite cases is fine. `autoImplicit` is off.
* Build with `nice -n 15 env LEAN_NUM_THREADS=1 lake build PolyominoOddOrder.<File>`.
  Before reporting, run `python3 tools/stats.py .` and
  `python3 tools/comparator_check.py .` (name and build check only; see section 2).
* Doc comments keep citing the source by report, section and number; a block
  quotation (`> `) must be verbatim (`tools/quote_check.py`).

## 10. Judgment calls made here

1. **Lemma 56 for a whole tile.** The report cuts `R` along a path inside a tile;
   the skeleton cuts along the tile. The region is smaller, the conditions pass
   to it, and no list of cells is needed. Override: restate `enclosure` with a
   path.
2. **Spines as switches of one isometry per tile** (`Frame`), in place of a
   chosen side `s_0` of `box(P)`. Override: none cheap; every unit after S
   depends on it.
3. **The crossing argument by parity** in place of fact (F).
4. **Internal names plus a generated `Main.lean`**, so that no unit edits the
   file the comparator reads.
5. **Fifteen units, one or two files each.** Four clusters were cut in two
   (`H1`, case (II.2), case (II.3), case (I)) so that the long case analyses
   can run side by side.
6. **The root file was unchanged** until the proofs closed; the skeleton was built
   by module name, and the last step of section 2 is now made.
7. **No line naming a person in the new files.** `Challenge.lean` carries an
   attribution line; the new files do not, and whoever packages the library adds
   it where it belongs.
8. **Theorem 21 by the short route**: from Theorem 62 and Corollary 63 with
   family `I(5)` only, not by the report's proof. Override: the second route of
   section 8.
9. **Corollary 63 as an internal statement in `CaseII.lean`**, so that both the
   target statement and the bridge use it; `Main.lean` keeps one line per
   statement.

## 11. Third increment: case (I)

The first two increments leave one case of five copies open: the four corner
cells of the rectangle in four distinct tiles (case (I)). `report-A2.md`
(`working-drafts/report-A2.md`; A2 below) closes it by
hand. This section is the plan for its formalization: 16 new files, a compiled
skeleton in which every step of A2 is a statement, and a cut into proof units.
Sections 1 to 10 are unchanged and section 9 applies to every unit.

The two targets (internal names, in `CaseIClosure.lean`; `Spec`, `Defs`, `Main`,
`Sanity`, `Verify` and the fidelity records are not touched):

    theorem case_one_absurd (P : Finset Cell) (hP : IsPolyomino P) (hnr : ¬ IsRectangular P)
        (a b : ℤ) (t : Fin 5 → Finset Cell) (ht : IsTiling P a b t) :
        ¬ CornersInDistinctTiles a b t                                   -- Theorem A18
    theorem no_five_copy (P : Finset Cell) (hP : IsPolyomino P) (hnr : ¬ IsRectangular P)
        (a b : ℤ) (t : Fin 5 → Finset Cell) : ¬ IsTiling P a b t         -- Corollary A19

Both have a complete Lean proof from the entry statements of the units
(`CaseIClosure.lean` contains no `sorry`); they are theorems once the open nodes
below are closed.

### 11.1 Where things stand

Counts of the architect's branch at the commit of this section
(`python3 tools/stats.py .`, exit 0: every open node has a docstring).

| file | A2 | nodes | proved | open | unit |
|---|---|---|---|---|---|
| `PolyDivisibility.lean` | 7.2, algebra core | 3 | 3 | 0 | none (algebra unit, done) |
| `Frame5.lean` | 1.1 to 1.3, symmetries | 130 | 99 | 31 | A0a |
| `Frame5Sides.lean` | (R), (Full), (1), (T1), frames from a tiling | 31 | 10 | 21 | A0b |
| `Frame5Tools.lean` | (T2) to (T5) | 17 | 0 | 17 | A0c |
| `Frame5Lemmas.lean` | derived forms used by the case files | 51 | 51 | 0 | none |
| `AllEqual.lean` | 3 | 11 | 9 | 2 | C1 |
| `FourCorners.lean` | 4 | 15 | 9 | 6 | C1 |
| `ThreeCorners.lean` | 5, 5.1 | 12 | 10 | 2 | C2 |
| `ThreeN.lean` | 5.2 | 18 | 11 | 7 | C2 |
| `ThreeOTall.lean` | 5.3 (a), (b), (c) | 20 | 12 | 8 | C3 |
| `ThreeOWide.lean` | 5.3 (d), (e) | 19 | 8 | 11 | C4 |
| `AdjacentN.lean` | 6, 6.1, 6.2 | 15 | 10 | 5 | C5 |
| `AdjacentO.lean` | 6.3 | 19 | 5 | 14 | C6 |
| `OppositeN.lean` | 7, 7.1, 7.2 | 32 | 25 | 7 | C7 |
| `OppositeO.lean` | 7.3 | 21 | 13 | 8 | C8 |
| `CaseIClosure.lean` | 8 | 16 | 16 | 0 | none |
| total | | 430 | 291 | 139 | |

The 69 open nodes of the three foundation files are open on the architect's
branch only: the manager reports that the units A0a, A0b and A0c proved them
with unchanged statements and that the result was merged; that
build was not repeated here. The 70 open nodes of the case files are the work
of the units C1 to C8.

Build, one at a time (Lake 5.0 has no `-j`), through the lab's gate script:

    bash <run root>/lean/lean-gate.sh lake build PolyominoOddOrder.CaseIClosure

`Main.lean` and the root do not import the new files. Joining the two targets
to the target statements is a step after the units, and not part of this plan.

### 11.2 The report's words in Lean

| A2 | Lean |
|---|---|
| `box(P) = R p q`, no order between `p` and `q` | `Frame5` (fields `sub`, `left`, `right`, `bottom`, `top`); `q ≤ p` is a hypothesis of the entry statements that need it |
| the tile `T_i` as a copy of `P` | the code `o i : Orient` (`swap`, `negX`, `negY`) and `Frame5.mem`: `c ∈ t i ↔ (o i).back p q (loc a b x5 y5 i c) ∈ P` |
| local coordinates of `T_i` (from its corner of `R`, of `T_5` from `(x5, y5)`) | `loc`, `unloc` |
| `T_i` wide / tall | `(o i).swap = false` / `true` |
| mark of `T_i` | `(o i).back p q (0, 0) = cornerP p q (o i).negX (o i).negY` (`Orient.back_zero`, `Frame5.mark_mem`) |
| `W_i`, `H_i` | `(o i).W p q`, `(o i).H p q` |
| `u_i`, `v_i`, `mu` | `(o i).rowLine p q P 0`, `(o i).colLine p q P 0`, `(o 4).rowLine p q P 0`; as side counts of `P`: `Orient.hrun_eq`, `Orient.vrun_eq` |
| pattern N / O | `FrameN` / `FrameO` (`y5 = 0`) |
| (2), the line counts | `Frame5.col_sum`, `Frame5.row_sum` |
| (R), (Full) | `Frame5.hside`, `vside`, `hrun_eq_iff`, `vrun_eq_iff` |
| (1) | `Frame5.side_bottom` ... `side_right`, `FrameN.side_*`, `FrameO.side_*` |
| (T1) to (T5) | `Frame5.T1_*`, `crossing_T2a`, `crossing_T2b`, `Frame5.T2_*`, `FrameO.T3_*`, `Frame5.T4_*`, `Frame5.T5_*` |
| a symmetry of `R` | `Frame5.flipX`, `flipY`, `halfTurn`, `transpose`: some tiling with permuted codes (`∃ t'`) |
| a symmetry of `P`, new names of the corners | `Frame5.flipPX`, `flipPY`, `transposeP`: the same tiles, codes composed with `pX`, `pY`, `pT` |
| the quarter turn of `R` | `transpose` then `flipX` |
| `|S| = 4`, `3`, `2` adjacent, `2` opposite | `Four`, `Three` (`E`, `A`, `B`; `D` not in `P`), `Adjacent` (`A = (0, 0)`, `C = (p - 1, 0)`), `Opposite` (`A = (0, 0)`, `C = (p - 1, q - 1)`) |
| all marks equal | `SameMarks o` |
| set-up of a long case ("so far we know ...") | a structure: `ThreeFull`, `AdjFull`, `OppFull`, `SetupB`, `SetupC`, `SetupD`, `SigmaD`, `SetupE`, `Setup12`, `SetupV`, `Alt`, `Setup72` |
| `X_j(z)`, `Y_j(z)`, `[s]`, `M(z)` of 7.2 | `profX`, `profY`, `geom`, `M72`; the algebra is `pow_dvd_coeff_of_mulVec`, `det_eval_one` |

Each case file repeats the part of this table it uses in its header.

### 11.3 Nodes by file

Only open nodes are listed with a size; the proved ones are assemblies, mirror
images and the design tests. "est." is lines of Lean.

**`Frame5.lean`, `Frame5Sides.lean`, `Frame5Tools.lean`** (A0a, A0b, A0c). The
statements are fixed: a case file that needs another form proves it as a
derived lemma (`Frame5Lemmas.lean` or its own file).

**`AllEqual.lean`** (A2 section 3). Entries `allEqual_N : SameMarks o → Four P p q`
and `allEqual_O` (a reflection of `P`).

| open node | A2 | idea | est. |
|---|---|---|---|
| `n31_iv_square` | 3.1 (iv), `p = q` | side equations and (T1) in six patterns | 80 |
| `n31_iv_three_ll` | 3.1 (iv), three wide | the cell argument | 200 |

**`FourCorners.lean`** (A2 section 4). Entries `four_N`, `four_O` (under `q ≤ p`).

| open node | A2 | idea | est. |
|---|---|---|---|
| `four_O` | 4.1 | `mu ≥ 1` against full sides | 40 |
| `n42_quadrants` (leaf `n42_quad_Q1`, PROVISIONAL) | 4.2, equal widths | four quadrants, path argument | 250 |
| `n42_three_full` | 4.2 | three full sides | 40 |
| `n42_alt_long` | 4.2, bullets 1 and 2 | both long sides full | 120 |
| `n42_alt_short_wide` | 4.2, bullet 3 | both short sides full | 100 |

**`ThreeCorners.lean`, `ThreeN.lean`** (A2 5, 5.1, 5.2). Entries `Three.full`,
`lemma51_bottom` and its mirror images, `three_N`.

| open node | A2 | idea | est. |
|---|---|---|---|
| `Three.full` | 5, first paragraph | (3), then (Full) | 70 |
| `lemma51_bottom` | Lemma 5.1 | the run is short for one mark only; (T1), (T5) | 150 |
| `n52_sq_H_bottom` | 5.2, `p = q` | one side | 80 |
| `n52_sq_class` | 5.2, `p = q` | classes of codes | 150 |
| `n52_sq_final` | 5.2, `p = q` | the last count | 200 |
| `n52_types` | 5.2, `p > q` | types from Lemma 5.1 | 120 |
| `n52_BEEA`, `n52_BEEA_wide`, `n52_BEEA_cols` | 5.2, marks (B, E, E, A) | line counts | 350 |

**`ThreeOTall.lean`** (A2 5.3 (a) to (c)). Entries `o53_four`, `o53_sq`, `o53_tall`.

| open node | A2 | est. |
|---|---|---|
| `o53_xstar_col` | (T3) at `x*` | 40 |
| `o53_sq` | `p = q` | 30 |
| `o53_b_setup`, `o53_b_A`, `o53_b_E` | (b) | 460 |
| `o53_c_setup`, `o53_c1_A`, `o53_c1_EB` | (c) | 400 |

**`ThreeOWide.lean`** (A2 5.3 (d), (e)). Entry `three_O`.

| open node | A2 | est. |
|---|---|---|
| `o53_d_ww`, `o53_d_setup` | (d) | 150 |
| `o53_d_sigma` | (d), the sums `sigma` | 300 |
| `o53_d_small`, `o53_d_large` | (d) | 320 |
| `o53_e_tt`, `o53_e_setup`, `o53_e_alpha` | (e) | 310 |
| `o53_e_q_setup`, `o53_e_q_lt`, `o53_e_q_eq` | (e) | 380 |

**`AdjacentN.lean`** (A2 6, 6.1, 6.2). Entries `Adjacent.full`, Lemma 6.1 at four
sides, `adj_N`.

| open node | A2 | est. |
|---|---|---|
| `Adjacent.full` | 6, first paragraph | 80 |
| `lemma61_bottom` | Lemma 6.1 | 80 |
| `n62_r` | 6.2 | 100 |
| `n62_low_dims` (PROVISIONAL), `n62_low` | 6.2, the low case | 500 |

**`AdjacentO.lean`** (A2 6.3). Entry `adj_O`.

| open node | A2 | est. |
|---|---|---|
| `o63_eleven` | (11) | 150 |
| `o63_hvhv` | type (h, v, h, v) | 120 |
| `o63_vvhh_12` | (12) | 200 |
| `o63_vvhh_i`, `o63_vvhh_iii` | type (v, v, h, h), (i), (iii) | 230 |
| `o63_vvhh_ii_small`, `o63_vvhh_ii_large` | (ii) | 450 |
| `o63_vvhv_setup`, `o63_vvhv_i`, `o63_vvhv_ii` | type (v, v, h, v) | 380 |
| `o63_vvhv_iii_AA`, `_CC`, `_AC`, `_CA` | (iii) | 570 |

**`OppositeN.lean`** (A2 7, 7.1, 7.2). Entries `OppFull`, `Opposite.full`, `Alt`,
`opp_alt`, `opp_N`. 7.1 and the divisibility step are proved from the nodes.

| open node | A2 | idea | est. |
|---|---|---|---|
| `n72_setup` | 7.2, first paragraph | (14) in 16 mark patterns; half turn by (T4) | 120 |
| `n72_period` | "m_1 = m_3 and m_2 = m_4 is impossible" | new codes for a frame of a `P` with a half turn; (T4) for the quarter turn | 100 |
| `n72_ratio_three`, `n72_ratio_two` | Ratios | line counts for `c < N` | 300 |
| `n72_poly` | the four equations | `col_sum`, `row_sum` as identities of polynomials | 300 |
| `n72_det_odd`, `n72_det_three` | (15) | `det_eval_one`, then 64 integer determinants | 80 |

**`OppositeO.lean`** (A2 7.3). Entry `opp_O`. The steps that are arithmetic on
(1) are proved.

| open node | A2 | est. |
|---|---|---|
| `o73_16` | (16) | 60 |
| `o73_wide_left`, `o73_wide_K1` | `T_5` wide | 220 |
| `o73_wide_c_AC`, `o73_wide_c_CA` | case (c) | 500 |
| `o73_tall_right`, `o73_tall_K2`, `o73_tall_c` | `T_5` tall | 370 |

### 11.4 Proof units

Each unit owns the files of its row and edits no other file. Every statement a
unit needs is in the skeleton, so no unit waits for another. A0a, A0b, A0c are
done (see 11.1).

| unit | files | entry statements (others use them) | uses from other units | est. lines |
|---|---|---|---|---|
| A0a | `Frame5.lean` | all of it | first increments | done |
| A0b | `Frame5Sides.lean` | (R), (Full), (1), (T1), `exists_frame` | A0a | done |
| A0c | `Frame5Tools.lean` | (T2) to (T5) | A0a, A0b | done |
| C1 | `AllEqual.lean`, `FourCorners.lean` | `allEqual_N`, `allEqual_O`, `four_N`, `four_O` | foundation | 830 |
| C2 | `ThreeCorners.lean`, `ThreeN.lean` | `Three.full`, `lemma51_bottom`, `three_N` | C1 (`allEqual_N`, `allEqual_O`) | 1,120 |
| C3 | `ThreeOTall.lean` | `o53_four`, `o53_sq`, `o53_tall`, `o53_a`, `o53_xstar_col` | C2 (`ThreeFull`, Lemma 5.1) | 930 |
| C4 | `ThreeOWide.lean` | `three_O` | C3, C2 | 1,460 |
| C5 | `AdjacentN.lean` | `Adjacent.full`, Lemma 6.1, `adj_N` | C1 (`allEqual_N`) | 760 |
| C6 | `AdjacentO.lean` | `adj_O` | C5, C1 (`allEqual_O`) | 2,100 |
| C7 | `OppositeN.lean` | `Opposite.full`, `opp_alt`, `opp_N` | `PolyDivisibility.lean` | 900 |
| C8 | `OppositeO.lean` | `opp_O` | C7 | 1,150 |
| total, C1 to C8 | | | | about 9,250 |

No unit: `PolyDivisibility.lean`, `Frame5Lemmas.lean`, `CaseIClosure.lean` (all
proved). C6 is the largest; if a ninth seat is free, cut `AdjacentO.lean` at the
heading "Type `(v, v, h, v)`" into a second file that imports the first: the
nodes `o63_vvhv_*` use nothing above the heading, and the entry `adj_O` moves
to the second file.

Order when there are fewer seats than units: C2 and C5 first (their entries
`Three.full`, `lemma51_bottom`, `Adjacent.full`, `lemma61_bottom` feed two units
each), then C7, C1, and the pattern O units C3, C4, C6, C8.

### 11.5 Riskiest nodes

1. `n72_poly`. Four families of line counts as four identities in `ℤ[X]`, with
   exponents in `ℕ` (`Int.toNat`) and coefficients read through `colLine`,
   `rowLine`. The matrix `M72` itself was compared with direct counts outside
   Lean (11.7), so the risk is the bookkeeping, not the statement. Route:
   prove the coefficient of `z^c` of each row for `c < s` from `col_sum` or
   `row_sum`, and that both sides have degree `< s`.
2. `n42_quadrants`. The only argument of A2 that is about a path and regions
   and not about lines or named cells; its leaf is PROVISIONAL.
3. `o53_d_sigma`, `o73_wide_c_CA`, `o63_vvhh_ii_small`, `o63_vvhv_iii_AC`. The
   longest chains of line counts; each depends on a set-up structure, so a
   mistake in a set-up field shows up here first.
4. `n31_iv_three_ll`, `n62_low`. Cell arguments with four tiles in play.
5. `n72_period`. Needs a frame with new codes when `P` has a half turn (same
   tiles, marks renamed); there is no lemma for that yet, C7 writes it.
6. `n72_det_odd`. 64 determinants of size 4; `decide` on `Matrix.det` may not
   finish. Fallback: expand along a row (`Matrix.det_succ_row_zero`,
   `Matrix.det_fin_three`) after `det_eval_one`, or prove (15) once in the
   block form of A2.

### 11.6 Rules for a unit

Section 9 applies as it stands. In addition:

* The statements of `Frame5.lean`, `Frame5Sides.lean`, `Frame5Tools.lean` and
  the entry statements named in a file header are binding.
* No `native_decide`, no axiom, no `unsafe`; `decide` on small finite cases is
  fine. One build at a time through the gate script, never in the background.
* A gap or a false step of A2 that a unit finds is a result: report it first,
  with the place and the evidence, before any repair.

Patterns that were tested in the skeleton and compile (the design tests of the
architect; places in the notes of the run root, `lean/BP3/notes.md`):

* **Marks and side counts.** `Orient.hrun_eq`, `Orient.vrun_eq` turn `u_i`, `v_i`
  into `rowCount P _` or `colCount P _`; then split on the switches and finish
  with `simp [...] at h ⊢ <;> omega`.
* **Finite mark analysis.** `rcases c with ⟨s, x, y⟩`, `subst`, `cases` on every
  switch, `simp [Orient.rowLine, Orient.colLine, ...] at *`, `omega`: 256 cases
  in 10 s (`n52_alt_marks_aux`). The arithmetic steps of 7.3 are of this kind
  (`o73_wide_a`).
* **Cell argument.** Name the cell; `F.cover_cases` (five cases) or
  `(F.mem_of i (d := <cell of box(P)>) (by simp [loc, e, Orient.back]; omega)).2 h`;
  disjointness by `Finset.disjoint_left.1 (F.tiling.disjoint i j (by decide))`
  (`o53_c2`).
* **Line count.** `F.col_sum (x := _) (by omega) (by omega)`, `rw` with the five
  codes, `simp only` with the eight lemmas `Orient.colLine_wide` ...
  `rowLine_tall_neg`, `simp (disch := omega) only [F.rowCount_zero,
  F.colCount_zero, add_zero, zero_add]`, one `have` per surviving term, `omega`
  (`o53_c1_E`).
* **Without loss of generality.** `obtain ⟨t', F'⟩ := F.flipX` and the node for
  `F'`; hypotheses about the new codes by `simpa using`; a code equality by
  `show (o 1).tr = _; rw [e1]; rfl`; marks by `marks_perm`.
* **Mirror images of a side statement.** Three lines through `F.flipY`,
  `F.transpose` (`lemma71_top`, `lemma71_left`, `lemma71_right`).

Three things that cost time:

* Inside `first | exact f (by tac) | ...` a failing nested `by` is only logged
  and the alternative counts as done. Write the alternatives as terms.
* `revert h1 h2` restores the hypotheses in the order of the context, not in
  the order written; name them in context order in the `intro` after a split.
* `rw ... at h` also closes a goal that has become `rfl`; count the remaining
  goals after `cases ... <;> rw ... at h`.

### 11.7 The check outside Lean

`tools/frame5_check.py` re-implements the definitions of `Frame5.lean` from
their Lean text and tests the statements of the three foundation files and the
matrix of 7.2 (`python3 tools/frame5_check.py -h` lists the options, each with
a letter). Receipts of the last runs:

| run | result |
|---|---|
| default | part 1: 300 rounds of random sets and codes, (T4) instances 4653, (T1) instances 975; part 2: 3208 tilings, 12832 corner tiles, 15976 codes, 8270 free sides, 128 five-tile frames; part 3: (15) for 64 choices; part 4: `M72` against direct counts, 1200 rounds; "no failure" |
| `-n 6 -m 36 -r 300` | 384 five-tile frames, 64 of pattern O; "no failure" |
| `-a -r 60 -n 5 -m 30` | "all 9 planted errors caught" |

Part 2 uses real tilings by four or more tiles; no five-tile frame of a
non-rectangular polyomino exists (that is the theorem), so the five-term sums
are tested on rectangles and the rest on random sets.

### 11.8 Gaps in A2

None found. Sections 1 to 7 were read step by step while the statements were
written, and these parts were checked by Lean in the skeleton: 3.2; the mark
analysis of 5.2 for `p > q` (Lean finds the list of A2); (c1), last count, and
(c2) of 5.3; 7.1; every arithmetic step of 7.3; the divisibility step of 7.2
from its three inputs. Three places where the skeleton differs from the wording
of A2 without changing the mathematics:

* 4.2, "W_1 not W_2": the first two bullets are one node (`n42_alt_long`).
* 5.3 (d): "T_4 wide, T_3 tall" and "T_4 tall, T_3 tall" are one node
  (`o53_d_T3tall`); 5.3 (e), "one of them wide", is `o53_a`.
* Section 7, "By (3) both are used", is not a node: all marks equal is excluded
  inside `n72_period` (pattern N) and inside `o73_wide_a`, `o73_tall_b`
  (pattern O, where `d = e = 0` gives `mu = 0`).

### 11.9 Judgment calls made here

1. **Tiles as codes.** A tile is `{c | (o i).back p q (loc c) ∈ P}`; a symmetry
   of `R` returns some tiling with permuted codes (`∃ t'`). Nothing is lost,
   because the codes determine the tiles (`Frame5.mem`). Override: carry the
   image tiles; every case file would change.
2. **Touch fields in `Frame5`** (`left`, `right`, `bottom`, `top`) in place of
   `width P = p`, `height P = q`.
3. **Foundation in three files** (A0a, A0b, A0c) and `Frame5Lemmas.lean` as a
   proved file of the architect, so that no case unit edits the foundation.
4. **`FrameO` keeps `y5`** with the field `y5_eq : y5 = 0`, so that the
   statements of `Frame5` apply unchanged.
5. **`q ≤ p` only where A2 uses it**: entries for four, three and opposite
   corners; none for adjacent corners, where A2 has `L`, `M` without order.
6. **Set-up facts as structures** (11.2), so that the cases after a set-up are
   separate nodes and can be proved side by side.
7. **`alpha`, `beta`, `r_A`, `r_C`, `h_j`, `v_j` as side counts of `P`**, whether
   or not the corner is a mark of some tile.
8. **7.2 against `PolyDivisibility.lean`**: `s = l^k s'`, `M w = C (l^k) * (C s' *
   [s])`, in place of the greatest common divisor `g` of A2; exponents of `M72`
   in `ℕ` through `Int.toNat`.
9. **"Three marks equal" as "exactly one of `m_1 = m_3`, `m_2 = m_4`"**, and
   "two and two, neighbouring" as "both different".
10. **Eight case units**, pattern O of three corners cut in two (tall, wide);
    `AdjacentO.lean` left in one file (2,100 lines estimated).
11. **The architect's branch was not merged with lab main**; it holds the
    statements of the foundation with `sorry`, as at the start of the units.
