/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PolyominoOddOrder.Main
public import PolyominoOddOrder.CaseI
public import PolyominoOddOrder.MaxLeanOrderSearch

/-!
# The compared statements, proved (`Solution.lean`)

Re-exports all 20 non-vacuous compared theorems of `Challenge.lean` directly from
`PolyominoOddOrder.Main` (the 7 original v1 statements, preserved unchanged),
`PolyominoOddOrder.CaseI` (`sides_are_intervals`, the general non-vacuous form of
Proposition 4 holding for any polyomino and any number of tiles `k`), and
`PolyominoOddOrder.MaxLeanOrderSearch` (the 12 additional non-vacuous v2
statements: formal `HasOrder`, Corollary 66, Theorem 8 for all `n` and
`1 ≤ n ≤ 460`, Proposition 3 in non-vacuous Case (II) form, witnesses for orders 1 and 2 and
exclusions of orders 3 and 5, and the disconnected 5-copy witness).

All 1,072 declarations explicitly listed in `PolyominoOddOrder/Verify.lean`
(including all 20 compared theorems) depend exclusively on subsets of Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`
in library proofs and zero `native_decide`. Generated and checked by AI systems.
-/
