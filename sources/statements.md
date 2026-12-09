# Informal Statements for `PolyominoOddOrder` (20 Compared Theorems)

This document collects the verbatim informal definitions and theorem statements formalized
in `Challenge.lean` (`PolyominoOddOrder`), drawn from the companion manuscript
*No Rectangle Is Tiled by Five Congruent Copies of a Non-Rectangular Polyomino* and
`sources/excerpts.md`.

## Standing Conventions and Definitions

- A cell is a unit square of the grid, named by its lower-left corner (x, y) in Z^2.
  Two cells are adjacent if they share an edge. A cell set S is edge-connected if any two
  cells of S are joined by a chain of adjacent cells inside S. A polyomino is a finite
  non-empty edge-connected set of cells.
- A grid isometry is a symmetry of Z^2: one of the 8 rotations and reflections of the
  square followed by a translation. Two cell sets are congruent if a grid isometry carries
  one to the other.
- R = R(a, b) is the rectangle of cells (x, y) with 0 <= x < a and 0 <= y < b. Its four
  corner cells are (0, 0), (a - 1, 0), (a - 1, b - 1), and (0, b - 1).
- A cell set S meets row y in an interval of cells (possibly empty) (`RowInterval S y`)
  if whenever (x1, y) and (x3, y) lie in S with x1 <= x2 <= x3, the cell (x2, y) also lies
  in S; symmetrically, S meets column x in an interval of cells (possibly empty)
  (`ColInterval S x`) if whenever (x, y1) and (x, y3) lie in S with y1 <= y2 <= y3, the
  cell (x, y2) also lies in S.
- For a finite cell set S, box(S) is the smallest rectangle containing S; S is rectangular
  if S = box(S).
- Standing assumptions for sections 2 and 3: P is a polyomino, k >= 2, and T_1, ..., T_k
  is a k-copy tiling of R(a, b) by P (a partition of R(a, b) into k pairwise disjoint sets
  congruent to P). Case (I) is the condition that the four corner cells of R(a, b) lie in
  four distinct tiles (`CornersInDistinctTiles a b t`).
- Order of a polyomino (`TilesRectangle P k`, `HasOrder P k`): P tiles a rectangle with k
  copies if k >= 1 and some R(a, b) admits a k-copy tiling by P. The order of P is the
  least positive integer k such that k congruent copies of P tile some rectangle.
- Concrete sets: `monomino = {(0, 0)}`, `lTromino = {(0, 0), (1, 0), (0, 1)}`, and the
  disconnected 6-cell prototile `discProto = {(0, 0), (0, 1), (0, 3), (3, 0), (3, 1), (3, 3)}`
  with its 5-tile partition `discTiles` of R(5, 6).
- Search families (verbatim from `report-3.md`, section 1):
  Fix k >= 2, n >= 1, a rectangle R = R(a, b) with a b = k n, and a box B = R(w, h).
  The eight symmetries of the square, each followed by the translation that puts the image
  of B back with its lower-left cell at (0, 0), are named s_0, ..., s_7:
  s_0 (x, y) = (x, y), s_1 (x, y) = (w - 1 - x, y), s_2 (x, y) = (x, h - 1 - y),
  s_3 (x, y) = (w - 1 - x, h - 1 - y), s_4 (x, y) = (y, x), s_5 (x, y) = (h - 1 - y, x),
  s_6 (x, y) = (y, w - 1 - x), s_7 (x, y) = (h - 1 - y, w - 1 - x).
  s_t(B) is R(w, h) for t <= 3 and R(h, w) for t >= 4. A placement is a triple (t, x, y)
  with s_t(B) + (x, y) inside R; it stands for the injective map g(u) = s_t(u) + (x, y)
  from B to R. A placement is vertical if t >= 4. A tuple is a list of k placements
  g_1, ..., g_k. A solution of a tuple is a set X of cells of B such that g_1(X), ...,
  g_k(X) partition R. Then |X| = n.
  Remark 1.1(b): if X is a solution of a tuple, the sets g_i(X) are a k-copy tiling of R
  by X whenever X is a polyomino. Here B need not be box(X).
  Each family below comes with a set K of known cells of B. A solution is proper if it is
  connected and contains K. In every family K contains (0, 0).
  Family I(k), k >= 4: rectangles with 2 <= a <= b; boxes with w <= a, h <= b, w h > n,
  w + h - 1 <= n; placements g_1 = (0, 0, 0), g_2, g_3, g_4 any placements whose image of
  B contains (a - 1, 0), (a - 1, b - 1), (0, b - 1) respectively, and g_5, ..., g_k any
  placements in increasing order of a fixed numbering of all placements.
  K = {(0, 0), g_2^{-1}(a - 1, 0), g_3^{-1}(a - 1, b - 1), g_4^{-1}(0, b - 1)}.
  Family H1(k), k >= 2: rectangles with 2 <= a <= b - 1; boxes w = a, h = d with
  2 <= d <= a, a d > n, a + d - 1 <= n; g_1 = (0, 0, 0); every other placement is vertical
  with 0 <= x <= a - d and 1 <= y <= b - a; g_2 = (t, 0, b - a); if d < a, also
  g_3 = (t', a - d, b - a); remaining placements in increasing order. K = the bottom row
  of B, the cell g_2^{-1}(0, b - 1), and, if d < a, the cell g_3^{-1}(a - 1, b - 1).
  Family H2(k), k >= 2: rectangles with a >= 2; boxes w = a, h = d with d >= 2,
  a d > n, a + d - 1 <= n; g_1 = (0, 0, 0) and g_2 = (t, 0, b - d) with t = 2 or 3; for
  k = 2, d <= b and no other placement; for k >= 3, a <= b - 2, d <= a, and g_3, ..., g_k
  vertical with 0 <= x <= a - d and 1 <= y <= b - a - 1 in increasing order. K = the bottom
  row of B.
  Remark: the hypothesis of Theorem 21 is about proper solutions in the given families,
  with every box, not only B = box(P).

---

## Compared Statements (20 Theorems)

### 1. Corollary 1a (`PolyominoOddOrder.corollary1a_crossing`)
Let a, b >= 2. If S is a connected subset of R meeting both the left and the right column, and S' is a connected subset of R meeting both the bottom and the top row, then S and S' share a cell.

### 2. Lemma 2 (`PolyominoOddOrder.lemma2_no_opposite_corners`)
No tile contains two opposite corner cells of R.

### 3. Lemma 3 (`PolyominoOddOrder.lemma3_adjacent_corners_full_row`)
Suppose a tile T contains the two corner cells (0, 0) and (a - 1, 0). Then T contains every cell of row 0.

### 4. Theorem 62 (`PolyominoOddOrder.theorem62_no_three_copy_tiling`)
No rectangle is tiled by exactly three congruent non-rectangular polyominoes (grid isometries, reflections included).

### 5. Theorem 21 (`PolyominoOddOrder.theorem21_search_bridge`)
Fix n. Suppose that, over all rectangles and boxes allowed in section 1, no tuple of I(5), H1(5), H2(5), H1(3), H2(3) has a proper solution that is not a rectangle. Then no rectangle is tiled by exactly 3, and none by exactly 5, congruent copies of a non-rectangular polyomino with n cells.

### 6. Theorem A18 (`PolyominoOddOrder.theoremA18_no_case_one_tiling`)
Let P be a polyomino that is not a rectangle. There is no 5-copy tiling T_1, ..., T_5 of a rectangle R(a, b) by P in which the four corner cells of R lie in four distinct tiles.

### 7. Corollary A19 (`PolyominoOddOrder.corollaryA19_no_five_copy_tiling`)
No rectangle is tiled by exactly five congruent copies of a non-rectangular polyomino.

### 8. Translated Rectangle Tiling Equivalence (`PolyominoOddOrder.tilesTranslatedRectangle_iff`)
Tiling an arbitrary translated grid rectangle [x0, x0 + a) x [y0, y0 + b) with k congruent copies of P is equivalent to tiling R(a, b) with k congruent copies of P.

### 9. Rectangular Polyominoes Have Order 1 (`PolyominoOddOrder.isRectangular_hasOrder_one`)
Every rectangular polyomino has formal polyomino order 1.

### 10. Order 1 Implies Rectangular (`PolyominoOddOrder.isRectangular_of_hasOrder_one`)
Every cell set of formal polyomino order 1 is rectangular.

### 11. No Polyomino Has Order 3 (`PolyominoOddOrder.hasOrder_ne_three`)
No polyomino has formal polyomino order 3.

### 12. Corollary 66 (`PolyominoOddOrder.corollary67_no_polyomino_order_five`)
No polyomino has formal polyomino order 5.

### 13. Monomino Order Witness (`PolyominoOddOrder.monomino_hasOrder_one`)
The 1-cell monomino {(0, 0)} has formal polyomino order 1.

### 14. L-Tromino Order Witness (`PolyominoOddOrder.lTromino_hasOrder_two`)
The 3-cell L-tromino {(0, 0), (1, 0), (0, 1)} has formal polyomino order 2.

### 15. Theorem 8 — General (`PolyominoOddOrder.theorem8_no_nonrectangular_search_solution`)
For every placement numbering num and every n >= 0, no tuple of the five search families I(5), H1(5), H2(5), H1(3), H2(3) has a proper solution that is not a rectangle.

### 16. Theorem 8 — C5-T Range (`PolyominoOddOrder.theorem8_c5t_le_460`)
For every placement numbering num and every n with 1 <= n <= 460, no tuple of the five search families I(5), H1(5), H2(5), H1(3), H2(3) has a proper solution that is not a rectangle.

### 17. Small-n Search-Family Emptiness (`PolyominoOddOrder.search_families_empty_small`)
For every placement numbering num, every n <= 2, and all integers a, b, w, h, all five search families I(5), H1(5), H2(5), H1(3), and H2(3) are empty.

### 18. Proposition 3 (`PolyominoOddOrder.proposition3_corners_in_distinct_tiles`)
Let P be a non-rectangular polyomino and let a, b be integers. There is no 5-copy tiling of R(a, b) by P in which two of the four corner cells of R(a, b) lie in the same tile (equivalently, in every 5-copy tiling of R(a, b) by P, the four corner cells lie in four distinct tiles).

### 19. Disconnected 5-Copy Witness (`PolyominoOddOrder.disconnected_five_copy_witness`)
Connectedness cannot be dropped: five congruent copies (discTiles) of the non-rectangular disconnected 6-cell set discProto tile R(5, 6) with the four corner cells in four distinct tiles.

### 20. Proposition 4 — General (`PolyominoOddOrder.sides_are_intervals`)
Let P be a polyomino, let k >= 0 be a natural number, let a, b be integers, and let T_1, ..., T_k be a k-copy tiling of R(a, b) by P. Then every tile T_i meets each of the four sides of R(a, b) — row 0, row b - 1, column 0, and column a - 1 — in an interval of cells (possibly empty).
