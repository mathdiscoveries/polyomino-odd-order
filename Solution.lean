module

public import PolyominoOddOrder.Main
public import PolyominoOddOrder.MaxLeanOrderSearch

/-!
# The compared statements, proved (`Solution.lean`)

Re-exports all 22 compared theorems of `Challenge.lean` directly from
`PolyominoOddOrder.Main` (the 7 original v1 statements, preserved unchanged)
and `PolyominoOddOrder.MaxLeanOrderSearch` (the 15 additional v2 statements:
formal `HasOrder`, Corollary 67, Theorem 8 for all `n` and `1 ≤ n ≤ 460`,
Propositions 3–6, order-1/2/3/5 witnesses, and the disconnected 5-copy witness).

All 78 declarations across the 42-file library (`PolyominoOddOrder.VerifyMaxLean`)
depend exclusively on Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry` and zero `native_decide`.
-/
