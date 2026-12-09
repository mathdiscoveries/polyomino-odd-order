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
