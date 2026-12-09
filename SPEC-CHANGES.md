# Changes to the target specification (historical v1 archive log)

*Historical note: This file preserves a development checklist from the initial
7-statement v1 phase (`PALOMAR-2026-11-26-000037`), superseded by the current
20-statement package in `Challenge.lean`, `Solution.lean`, `comparator.json`,
and `PolyominoOddOrder/fidelity.json`. Remarks below record historical local
development steps rather than automated review established by this standalone
package (internal audit transcripts are omitted from the standalone export; see
`README.md` and `PolyominoOddOrder/receipt.json` for shipped verification evidence).*

State at v1 assembly: seven statements, all proved. A18 and A19 are proved by
`case_one_absurd` and `no_five_copy` (`CaseIClosure.lean`). The v1 library was
assembled on lab main at 6486f8d with an internal automated statement check
(omitted from the standalone export). The receipt of the seven statements
replaced that of the nine (865209d).

| increment | commits | statements after it |
|---|---|---|
| first | d912332, 38aff87 (module headers) | 8 |
| second | 6cd8efb, 7123a58, 16a60d9 | 9 |
| third | 7420bcf, 46ae53f | 11, then 7 |

## Per statement

| statement | added | amended | retired | internal theorem that proves it |
|---|---|---|---|---|
| (a) `corollary1a_crossing` | d912332 | | | `crossing` (`Crossing.lean`) |
| (b) `lemma2_no_opposite_corners` | d912332 | | | `no_opposite_corners` (`Corners.lean`) |
| (c) `lemma3_adjacent_corners_full_row` | d912332 | | | `adjacent_corners_full_row` (`Corners.lean`) |
| (d) `theorem62_no_three_copy_tiling` | d912332 | | | `three_copy` (`ThreeCopy.lean`) |
| (e) `corollary63_corners_in_distinct_tiles` | d912332 | | 46ae53f | `corners_in_distinct_tiles` (`CaseII.lean`) |
| (f) `proposition57a_sides_are_intervals` | d912332 | | 46ae53f | `sides_are_intervals` (`CaseI.lean`; for every k and any polyomino) |
| (f) `proposition57b_corner_tile_sides` | d912332 | | 46ae53f | `corner_tile_sides` (`CaseI.lean`) |
| (g) `corollary59_proposition60_free_tile_one_side` | d912332 | 6cd8efb | 46ae53f | `free_tile_one_side` (`CaseIOpposite.lean`) |
| (h) `theorem21_search_bridge` | 7123a58 | | | `search_bridge` (`SearchBridge.lean`) |
| (i) `theoremA18_no_case_one_tiling` | 7420bcf | | | `case_one_absurd` (`CaseIClosure.lean`) |
| (j) `corollaryA19_no_five_copy_tiling` | 7420bcf | | | `no_five_copy` (`CaseIClosure.lean`; with `corners_in_distinct_tiles`) |

Definition `FiveCopyConjecture`: added in d912332, corrected docstring in 7420bcf,
removed in 46ae53f.

## Reasons

* **6cd8efb, (g) amended.** The conclusion `s = s'` with two sides as binders became the
  negated existential, so that the hypotheses end where the source's setting ends. The
  two forms were proved equivalent in the kernel (`Sanity.corollary59_amendment_iff`,
  in main's history; the test went with the statement in 46ae53f).
* **16a60d9.** `FamilyI`, `FamilyH1`, `FamilyH2` take the copy count as an explicit
  argument, so that the printed statement of (h) shows it. No statement changed its type.
* **7420bcf, (i) and (j) added.** Theorem A18 and Corollary A19 of `report-A2.md`,
  section 0, at 076d663. In (i) the tiling stands inside the negation, as in the source
  ("There is no 5-copy tiling ... in which"); `Sanity.theoremA18_form_iff` proves this
  equivalent to the form with the tiling as a hypothesis, which could have no
  non-vacuity witness beside (j).
* **46ae53f, (e), (f), (g) retired.** By (j) the 5-copy tiling in their hypotheses does
  not exist. No witness can exist, and the conditional receipts cannot bind: registered,
  the problem is asserted by (j); unregistered, the receipts name no open problem. The
  gate refused all four and the historical internal automated check flagged the same four as blocking (d086f7c).
  Decided by the maintainer. Not restated without non-rectangularity: a change made only
  to find a witness would be artificial. `FiveCopyConjecture` went too: (j) has its content.
* **`RowInterval`, `ColInterval`, `side`** stay in the Spec and in `Defs.lean` because the
  library uses them, outside the trusted surface.

## Assembly checklist

For the unit that assembles the library once `case_one_absurd` and `no_five_copy` have
complete proofs. Rehearsed on a scratch copy with the two names as stubs: build exit 0,
comparator 7 theorems, 56 constants, 0 mismatches, kernel binding without error. Run it
on a branch that holds the proofs and this branch.

1. `tools/gen_main.py`: the proof table is ready. Add `public import PolyominoOddOrder.<file>`
   of the new proofs to `HEAD`. Expected types: `case_one_absurd P hP hnr a b t ht : ¬
   CornersInDistinctTiles a b t` and `no_five_copy P hP hnr a b t : ¬ IsTiling P a b t`; if
   they differ, change the table, not the Spec.
2. `python3 tools/gen_defs.py PolyominoOddOrder/Challenge.lean PolyominoOddOrder/Defs.lean` (no
   change expected), then `python3 tools/gen_main.py PolyominoOddOrder/Challenge.lean
   PolyominoOddOrder/Main.lean` ("7 statements").
3. `Verify.lean`: take out the `#print axioms` lines of the four retired names, add the two
   of (i) and (j), and add the four internal theorems (`corners_in_distinct_tiles`,
   `sides_are_intervals`, `corner_tile_sides`, `free_tile_one_side`), which the paper cites.
4. Root `PolyominoOddOrder.lean`: no change (it imports `Basic` and `Main`).
5. `lake build PolyominoOddOrder PolyominoOddOrder.Spec PolyominoOddOrder.Sanity
   PolyominoOddOrder.Verify` through this package's build gate: only the 7 Spec stubs may warn;
   no `sorryAx` in Verify.
6. `python3 tools/comparator_check.py .`; `tools/stats.py` (add the new files to `ORDER`);
   `tools/quote_check.py . R1 R2 R3 R4 report-A2.md`.
7. `BLUEPRINT.md`: title, the opening paragraphs, sources and Spec commit; section 1 (node
   counts, "9 of 9", comparator counts); section 2 ("the Spec's 9 statements", "receipts for
   57(a), 57(b) and 59+60"); section 3 (none); section 4 (the graph and the lines of (e) to
   (g)); section 5 (`Main.lean`, 9 nodes); sections 6 and 8 where they say nine.
8. `fidelity.json`: `counts_as_lean` true for A18 and A19; rewrite the lines of `open` that
   the assembly closes; `retired.conditional_on` closed. `packet_sha256` and the blind record
   stay if `the fidelity-packet CLI -d . -t PolyominoOddOrder` gives the same file (sha256
   a92e8aea3b6eeb6c81149000f54e083f1df02a1bc750dbed4d36bf950fb7f5ae); otherwise a new seat.
   `sources_sha256` last, after the final `.lean` change.
9. Internal statement-check note (omitted from the standalone export): a refresh for the
   assembled v1 library (seven statements). The earlier draft covered the nine statements
   at 5477693 and noted that `FiveCopyConjecture` is never asserted.
10. `the Lean verification CLI -d . -t PolyominoOddOrder -f -r sources/excerpts.md -o
    PolyominoOddOrder/receipt.json` (exit 0); commit the new receipt.
11. Palomar, `../palomar`: `templates/README.md.in` (line 21, `FiveCopyConjecture` and the
    nine statements), `templates/formalization.yaml.in` (line 105 and the claim list),
Reported external computations (not included in this standalone package) where they count.
12. Paper, `../paper/draft1`: Reported external computations (not included in this standalone package) (the rows of the four retired statements,
    `COND_TXT`, the split, the `FiveCopyConjecture` entries, "nine", add (i) and (j)), then
    regenerate `trust-boundary.*`, `lean/axioms.out`, `fidelity-*.json`, the receipt. The
    paper cites the four as steps, under their internal names.
