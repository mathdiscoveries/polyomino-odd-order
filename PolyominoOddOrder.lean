/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

-- The library root re-exports the empty `Basic` module, the definitions from
-- `Defs` and `MaxLeanOrderSearch`, the original compared
-- theorems (`Main`), the closed rectangle witnesses (`Witness`), and the four
-- pure-kernel Max-Lean modules covering all 66 of 66 numbered paper claims
-- (`MaxLeanOrderSearch`, `MaxLeanSetup`, `MaxLeanCaseII`, `MaxLeanCaseI`).
public import PolyominoOddOrder.Basic
public import PolyominoOddOrder.Main
public import PolyominoOddOrder.Witness
public import PolyominoOddOrder.MaxLeanOrderSearch
public import PolyominoOddOrder.MaxLeanSetup
public import PolyominoOddOrder.MaxLeanCaseII
public import PolyominoOddOrder.MaxLeanCaseI
