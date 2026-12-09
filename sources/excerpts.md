# Verbatim source excerpts for the `PolyominoOddOrder` Spec

Each block below is a line range of a file at commit `e5ca51d` of the
lab `working-archive-1` (its main), copied byte for byte by a
script that then re-reads this file and compares every block with
`git show`. Nothing here is edited by hand. Whole-file SHA-256 at that
commit:

- `working-drafts/report.md`: `5a92d87300cc0fdd4d49045332ef02b9f1bc3a08112dcfea0e95ff1ab0ce5364`
- `working-drafts/report-3.md`: `4c8ab15f9a9ad62172bd9b975adced4fca7cee1a6ad3e051a4588313ca87b0ec`
- `working-drafts/report-4.md`: `a382d93cbe783f5be442653a4427caa992838e0d1f45c892bfabaeb1238bd972`

## `working-drafts/report.md`, lines 13-17

```text
## 0. Status in one screen

| item | status |
|---|---|
| No rectangle is tiled by exactly 5 congruent non-rectangular polyominoes | **open**; nothing here proves it |
```

## `working-drafts/report.md`, lines 27-48

```text
## 1. Conventions

A *cell* is a unit square of the grid, named by its lower-left corner (x, y) in Z^2.
A *polyomino* is a finite non-empty set of cells that is connected through shared
edges. *Connected* always means edge-connected. An *isometry* is a symmetry of the
grid Z^2: a translation composed with one of the 8 rotations and reflections of the
square. Two cell sets are *congruent* if an isometry carries one to the other.

R = R(a, b) is the rectangle of cells (x, y) with 0 <= x < a and 0 <= y < b: a columns
and b rows. Row 0 is the *bottom* row, row b - 1 the *top* row, column 0 the *left*
column, column a - 1 the *right* column. Its *corner cells* are (0, 0), (a - 1, 0),
(a - 1, b - 1), (0, b - 1).

For a finite cell set S, box(S) is the smallest rectangle of cells containing S. Its
*dimensions* are written (horizontal extent, vertical extent). A polyomino is
*rectangular* if S = box(S).

A *k-copy tiling* of R by a polyomino P is a partition of R into k sets T_1, ..., T_k
(the *tiles*), each of the form g_i(P) for an isometry g_i.

Standing assumptions for sections 2 and 3: P is a polyomino, k >= 2, and T_1, ..., T_k
is a k-copy tiling of R(a, b) by P. Where P is assumed non-rectangular this is said.
```

## `working-drafts/report.md`, lines 115-119

```text
### Corollary 1a (crossing)

Let a, b >= 2. If S is a connected subset of R meeting both the left and the right
column, and S' is a connected subset of R meeting both the bottom and the top row,
then S and S' share a cell.
```

## `working-drafts/report.md`, lines 134-136

```text
### Lemma 2 (no tile holds two opposite corners)

No tile contains two opposite corner cells of R.
```

## `working-drafts/report.md`, lines 145-148

```text
### Lemma 3 (two adjacent corners force the whole side)

Suppose a tile T contains the two corner cells (0, 0) and (a - 1, 0). Then T contains
every cell of row 0.
```

## `working-drafts/report.md`, lines 233-238

```text
### Theorem 6 (shape of a 5-copy tiling)

Let P be a non-rectangular polyomino and let T_1, ..., T_5 be a 5-copy tiling of a
rectangle by P. Then one of the following holds.

**(I)** The four corner cells of the rectangle lie in four distinct tiles.
```

## `working-drafts/report.md`, lines 314-326

```text
## 3. Conditional statement

**Three-copy theorem** (verified from primary texts read in full). No rectangle is tiled by exactly three congruent
non-rectangular polyominoes. Primary sources read in full (logged in Draft 3 `references-checked.md`): I. N. Stewart and A. Wormstein, "Polyominoes of order 3
do not exist", J. Combin. Theory Ser. A 61 (1992), 130-136 (read in full, SHA-256 `a9090e025f844e8845fa1ed1a1e585a15023d1013b9c45b7cd3ec3a073d062d7`); S. J. Maltby,
"Trisecting a rectangle", J. Combin. Theory Ser. A 66 (1994), 40-52 (read in full). Note that
"no polyomino has order 3" is by itself weaker than the statement above, since a
polyomino of order 2 is not excluded from having a 3-copy tiling by that sentence
alone; the statement above is what Maltby's paper is reported to give. Maltby's paper has since been read in full: its Theorem (p. 40) is the statement above, for
all rectangles, reflections allowed, and polyomino tiles meet its conditions on pieces
(`prior-work/three-copy-theorem.md`). Report 4, Theorem 62, proves the polyomino case
independently.
```

## `working-drafts/report-3.md`, lines 28-76

```text
## 1. Tuples, solutions, families

Conventions as in `report.md` section 1. Fix k >= 2, n >= 1, a rectangle
R = R(a, b) with a b = k n, and a *box* B = R(w, h).

The eight symmetries of the square, each followed by the translation that puts the
image of B back with its lower-left cell at (0, 0), are named s_0, ..., s_7:

    s_0 (x, y) = (x, y)                  s_4 (x, y) = (y, x)
    s_1 (x, y) = (w - 1 - x, y)          s_5 (x, y) = (h - 1 - y, x)
    s_2 (x, y) = (x, h - 1 - y)          s_6 (x, y) = (y, w - 1 - x)
    s_3 (x, y) = (w - 1 - x, h - 1 - y)  s_7 (x, y) = (h - 1 - y, w - 1 - x)

s_t(B) is R(w, h) for t <= 3 and R(h, w) for t >= 4. A *placement* is a triple
(t, x, y) with s_t(B) + (x, y) inside R; it stands for the injective map
g(u) = s_t(u) + (x, y) from B to R. A placement is *vertical* if t >= 4. A *tuple* is
a list of k placements g_1, ..., g_k. A *solution* of a tuple is a set X of cells of
B such that g_1(X), ..., g_k(X) partition R. Then |X| = n.

**Remark 1.1.** (a) Let T_1, ..., T_k be a k-copy tiling of R by P, with P translated
so that box(P) has lower-left cell (0, 0), and put B = box(P). Each T_i is f_i(P) for
a grid isometry f_i, f_i(B) = box(T_i) lies in R, and the restriction of f_i to B is
the placement (t_i, x_i, y_i) where s_{t_i} has the linear part of f_i and (x_i, y_i)
is the lower-left cell of box(T_i). So P is a solution of the tuple g_1, ..., g_k.
(b) Conversely, if X is a solution of a tuple, the sets g_i(X) are a k-copy tiling of
R by X whenever X is a polyomino. Here B need not be box(X).

Each family below comes with a set K of *known cells* of B. A solution is *proper* if
it is connected and contains K. In every family K contains (0, 0).

**Family I(k)**, k >= 4. Rectangles with 2 <= a <= b. Boxes with w <= a, h <= b,
w h > n, w + h - 1 <= n. Placements: g_1 = (0, 0, 0); g_2, g_3, g_4 are any
placements whose image of B contains the corner cell (a - 1, 0), (a - 1, b - 1),
(0, b - 1) respectively (for each t this fixes x and y); g_5, ..., g_k are any
placements, listed in increasing order of a fixed numbering of all placements.
K = {(0, 0), g_2^{-1}(a - 1, 0), g_3^{-1}(a - 1, b - 1), g_4^{-1}(0, b - 1)}.

**Family H1(k)**, k >= 2. Rectangles with 2 <= a <= b - 1. Boxes w = a, h = d with
2 <= d <= a, a d > n, a + d - 1 <= n. g_1 = (0, 0, 0). Every other placement is
vertical with 0 <= x <= a - d and 1 <= y <= b - a. g_2 = (t, 0, b - a). If d < a,
also g_3 = (t', a - d, b - a) (so k >= 3 is needed). The remaining placements are in
increasing order. K = the bottom row of B, the cell g_2^{-1}(0, b - 1), and, if
d < a, the cell g_3^{-1}(a - 1, b - 1).

**Family H2(k)**, k >= 2. Rectangles with a >= 2. Boxes w = a, h = d with d >= 2,
a d > n, a + d - 1 <= n. g_1 = (0, 0, 0) and g_2 = (t, 0, b - d) with t = 2 or 3. For
k = 2: d <= b and there is no other placement. For k >= 3: a <= b - 2, d <= a, and
g_3, ..., g_k are vertical with 0 <= x <= a - d and 1 <= y <= b - a - 1, in
increasing order. K = the bottom row of B.
```

## `working-drafts/report-3.md`, lines 162-178

```text
### Theorem 21 (what a search without hits proves)

Fix n. Suppose that, over all rectangles and boxes allowed in section 1, no tuple of
I(5), H1(5), H2(5), H1(3), H2(3) has a proper solution that is not a rectangle. Then
no rectangle is tiled by exactly 3, and none by exactly 5, congruent copies of a
non-rectangular polyomino with n cells.

*Proof.* A 3-copy tiling by a non-rectangular P gives, by Lemmas 13 and 15, a proper
solution of a tuple of H1(3) or H2(3) that is an isometric image of P (the tile on row 0, as in Lemma 15 (b), (c)), not a rectangle. A
5-copy tiling gives by Lemma 14 either such a solution in I(5), H1(5) or H2(5)
(Lemma 15), namely a tile of the tiling (the tile on the corner cell (0, 0) in I(5), the tile on row 0 in H1(5) and H2(5)), congruent to P and so not a rectangle, or a rectangle tiled by three of the tiles, which is a 3-copy tiling by
P and was just excluded. The isometries of the grid used in Lemmas 13 and 14 change R(a, b) into another rectangle with the same area. The families contain every rectangle and box that Lemma 15 produces after that normalization (I: a <= b; H1: a <= b - 1; H2 with k >= 3: a <= b - 2; boxes with w h > n and w + h - 1 <= n); other rectangles and boxes have no tuple and need none. QED

*Remark.* The hypothesis of Theorem 21 is about proper solutions in the given
families, with every box, not only B = box(P). A proper solution of a tuple with a
larger box is still a tiling (Remark 1.1(b)), so the extra boxes can add hits but
cannot hide one. The search prints every proper solution it finds.
```

## `working-drafts/report-4.md`, lines 483-485

```text
## 7. Case (I): the sides (proved by hand here, not yet read by any seat; the case is open)

Case (I) of Theorem 6: the corner cells (0, 0), (a - 1, 0), (a - 1, b - 1), (0, b - 1) of R(a, b) lie in four tiles T_1, T_2, T_3, T_4; T_5 is the fifth. box(P) has sides p >= q.
```

## `working-drafts/report-4.md`, lines 505-508

```text
### Proposition 57 (the sides in case (I))

(a) Every tile meets every side of R in an interval of cells (possibly empty).
(b) A corner tile meets only the two sides at its corner. So each side reads: corner tile, then T_5 or nothing, then corner tile.
```

## `working-drafts/report-4.md`, lines 540-542

```text
### Corollary 59 (which sides T_5 can meet)

In case (I), T_5 meets no side of R, or exactly one, or exactly two opposite sides (the pattern of Proposition 58).
```

## `working-drafts/report-4.md`, lines 551-553

```text
### Proposition 60 (pattern (d) does not occur)

In case (I), T_5 does not meet two opposite sides of R. So T_5 meets no side or exactly one.
```

## `working-drafts/report-4.md`, lines 587-589

```text
### Theorem 62 (three copies)

No rectangle is tiled by exactly three congruent non-rectangular polyominoes (grid isometries, reflections included).
```

## `working-drafts/report-4.md`, lines 595-597

```text
### Corollary 63 (case (II.1))

Case (II.1) of Theorem 6 does not occur. With Corollary 39 for (II.2) and Theorem 55 for (II.3): in a 5-copy tiling of a rectangle by a non-rectangular polyomino no tile holds two corner cells; only case (I) is left, and of it only the patterns "T_5 meets no side" and "T_5 meets exactly one side" (Corollary 59, Proposition 60).
```

# Verbatim source excerpts for statements (i) and (j) of the `PolyominoOddOrder` Spec

Each block below is a line range of a file at commit `076d663` of the lab
`working-archive-2` (its main), copied byte for byte by a script that
then re-reads this file and compares every block with `git show`. Nothing here is
edited by hand. Whole-file SHA-256 at that commit:

- `working-drafts/report-A2.md`: `2279a44a9b8325be7dd808935e6dcf2699c6a28cb035c3b65c38983e0bce1b09`

## `working-drafts/report-A2.md`, lines 9-17

```text
## 0. Statement, status, dependencies

**Theorem A18.** Let P be a polyomino that is not a rectangle. There is no 5-copy tiling
T_1, ..., T_5 of a rectangle R(a, b) by P in which the four corner cells of R lie in four
distinct tiles.

**Corollary A19.** No rectangle is tiled by exactly five congruent copies of a non-rectangular
polyomino (Theorem A18 with Corollary 63 of the parent's report-4: in such a tiling no tile holds
two corner cells).
```

## `working-drafts/report-A2.md`, lines 19-28

```text
| what is used | where from |
|---|---|
| (F1) every tile meets every side of R in an interval of cells, possibly empty | Proposition 57(a) |
| (F2) a corner tile meets only the two sides at its corner | Proposition 57(b) |
| (F3) the tile without a corner cell meets no side of R or exactly one | Corollary 59 with Proposition 60 |
| (F4) no rectangle is tiled by exactly three congruent non-rectangular polyominoes | Theorem 62 (Maltby 1994) |
| (F5) interlacing: two edge-connected sets in a rectangle whose ends interlace on its boundary share a cell | Lemma 1, Corollary 1a |

(F1)-(F4) and Corollary 1a are among the nine statements of the Lean library of this package (receipt
865209d). (F4) is used in exactly two places: Lemma 5.1 and Lemma 6.1, both through (T5).
```

## `working-drafts/report-A2.md`, lines 30-39

```text
| item | status |
|---|---|
| Theorem A18, Corollary A19 | candidate; proved by hand here, unread, not credited |
| section 3 (all marks equal), 4 (four occupied corners) | proved here; after the advisor's sections 2 to 5 |
| 5.1, 5.2 (three occupied corners, pattern N) | proved here; after the advisor's section 8 |
| 5.3 (three occupied corners, pattern O) | proved here; new |
| 6.1, 6.2 (two adjacent, pattern N) | proved here; after the advisor's section 7 and A15 |
| 6.3 (two adjacent, pattern O) | proved here; new |
| 7.1, 7.2 (two opposite, pattern N) | proved here; frame after the advisor's section 6, ratios after A16, the determinant step is new |
| 7.3 (two opposite, pattern O) | proved here; new |
```
