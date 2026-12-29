/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import PolyominoOddOrder.Main
public import PolyominoOddOrder.MaxLeanOrderSearch
public import PolyominoOddOrder.MaxLeanSetup
public import PolyominoOddOrder.MaxLeanCaseII
public import PolyominoOddOrder.MaxLeanCaseI

/-!
# Max-Lean Axiom Verification (`VerifyMaxLean.lean`)

Prints the Lean 4 kernel axioms for every single one of the 66 paper claims
(the 7 frozen claims in `Main.lean` plus all 59 newly formalized claims across
`MaxLeanOrderSearch.lean`, `MaxLeanSetup.lean`, `MaxLeanCaseII.lean`, and
`MaxLeanCaseI.lean`), together with supporting order, witness, and search-bridge
theorems.

Draft 2 receipt: `PolyominoOddOrder/receipt-draft2.json`.
Every theorem must depend only on the three standard axioms:
`propext`, `Classical.choice`, `Quot.sound` (zero `sorryAx`, zero `Lean.ofReduceBool`).
-/

/-! ## Frozen main claims (7) -/
#print axioms PolyominoOddOrder.corollaryA19_no_five_copy_tiling
#print axioms PolyominoOddOrder.theoremA18_no_case_one_tiling
#print axioms PolyominoOddOrder.theorem21_search_bridge
#print axioms PolyominoOddOrder.theorem62_no_three_copy_tiling
#print axioms PolyominoOddOrder.corollary1a_crossing
#print axioms PolyominoOddOrder.lemma2_no_opposite_corners
#print axioms PolyominoOddOrder.lemma3_adjacent_corners_full_row

/-! ## Section 1, Section 5, Section 7 & Section 8: Order (Corollary 66), Theorem 8 (all n and 1 ≤ n ≤ 460), Propositions 3–6, Witnesses -/
#print axioms PolyominoOddOrder.corollary67_no_polyomino_order_five
#print axioms PolyominoOddOrder.theorem8_no_nonrectangular_search_solution
#print axioms PolyominoOddOrder.theorem8_c5t_le_460
#print axioms PolyominoOddOrder.proposition3_corners_in_distinct_tiles
#print axioms PolyominoOddOrder.proposition4_sides_are_intervals
#print axioms PolyominoOddOrder.proposition5_corner_tile_sides
#print axioms PolyominoOddOrder.proposition6_free_tile_one_side
#print axioms PolyominoOddOrder.tilesTranslatedRectangle_iff
#print axioms PolyominoOddOrder.isRectangular_hasOrder_one
#print axioms PolyominoOddOrder.isRectangular_of_hasOrder_one
#print axioms PolyominoOddOrder.hasOrder_ne_three
#print axioms PolyominoOddOrder.monomino_hasOrder_one
#print axioms PolyominoOddOrder.lTromino_hasOrder_two
#print axioms PolyominoOddOrder.disconnected_five_copy_witness
#print axioms PolyominoOddOrder.search_families_empty_small
#print axioms PolyominoOddOrder.familyH1_of_typeH1
#print axioms PolyominoOddOrder.familyH2_of_typeH2

/-! ## Section 2 & Section 4: Setup, Shape, Placement, Enclosure, Sides (7) -/
#print axioms PolyominoOddOrder.lemma10_interlacing
#print axioms PolyominoOddOrder.lemma14_spines
#print axioms PolyominoOddOrder.lemma15_blocks
#print axioms PolyominoOddOrder.theorem16_shape
#print axioms PolyominoOddOrder.corollary17_placement
#print axioms PolyominoOddOrder.lemma48_enclosure
#print axioms PolyominoOddOrder.proposition49_sides

/-! ## Section 3: Case (II) & Three Copies (29) -/
#print axioms PolyominoOddOrder.lemma18_travel
#print axioms PolyominoOddOrder.proposition19_square
#print axioms PolyominoOddOrder.lemma20_top
#print axioms PolyominoOddOrder.corollary21_topcount
#print axioms PolyominoOddOrder.proposition22_below
#print axioms PolyominoOddOrder.corollary23_toptwo
#print axioms PolyominoOddOrder.fullRows_unique
#print axioms PolyominoOddOrder.lemma24_bottom
#print axioms PolyominoOddOrder.proposition25_layout
#print axioms PolyominoOddOrder.lemma26_walls
#print axioms PolyominoOddOrder.proposition27_pairs
#print axioms PolyominoOddOrder.lemma28_inner
#print axioms PolyominoOddOrder.proposition29_long
#print axioms PolyominoOddOrder.lemma30_shortwalls
#print axioms PolyominoOddOrder.proposition31_three_top
#print axioms PolyominoOddOrder.proposition32_two_top
#print axioms PolyominoOddOrder.proposition33_ii2
#print axioms PolyominoOddOrder.lemma34_order
#print axioms PolyominoOddOrder.proposition35_ii3square
#print axioms PolyominoOddOrder.corollary36_ii3range
#print axioms PolyominoOddOrder.lemma37_ii3walls
#print axioms PolyominoOddOrder.proposition38_stacked
#print axioms PolyominoOddOrder.lemma39_states
#print axioms PolyominoOddOrder.lemma40_endrows
#print axioms PolyominoOddOrder.lemma41_extreme
#print axioms PolyominoOddOrder.proposition42_oneone
#print axioms PolyominoOddOrder.proposition43_twoone
#print axioms PolyominoOddOrder.proposition44_ii3
#print axioms PolyominoOddOrder.proposition45_three_horizontal
#print axioms PolyominoOddOrder.proposition46_ii1

/-! ## Section 5: Case (I) Closure (17) -/
#print axioms PolyominoOddOrder.lemma50_runs
#print axioms PolyominoOddOrder.lemma51_mirror
#print axioms PolyominoOddOrder.lemma52_roworder
#print axioms PolyominoOddOrder.lemma53_barrier
#print axioms PolyominoOddOrder.lemma54_symmetry
#print axioms PolyominoOddOrder.lemma55_strip
#print axioms PolyominoOddOrder.proposition56_c1_equal
#print axioms PolyominoOddOrder.corollary57_c1_two_used
#print axioms PolyominoOddOrder.proposition58_c1_four
#print axioms PolyominoOddOrder.lemma59_same_orientation
#print axioms PolyominoOddOrder.proposition60_c1_three_n
#print axioms PolyominoOddOrder.proposition61_c1_three_o
#print axioms PolyominoOddOrder.lemma62_adj_free
#print axioms PolyominoOddOrder.proposition63_c1_adj_n
#print axioms PolyominoOddOrder.proposition64_c1_adj_o
#print axioms PolyominoOddOrder.proposition65_c1_opp_n
#print axioms PolyominoOddOrder.proposition66_c1_opp_o
