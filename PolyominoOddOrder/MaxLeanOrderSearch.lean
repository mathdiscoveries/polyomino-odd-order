/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import PolyominoOddOrder.Main
public import PolyominoOddOrder.CaseIClosure
public import PolyominoOddOrder.SearchBridge

/-!
# Max-Lean Core Upgrade: Order of a Polyomino, Theorem 8, and Intro Propositions

Pure-kernel Lean 4 formalizations (`0 sorry`, `0 native_decide`, standard axioms
`{propext, Classical.choice, Quot.sound}` only) covering:

1. **Order of a polyomino & Corollary 66 (`cor:order`)**: formal definition of
   `TilesRectangle` and `HasOrder`, equivalence with arbitrary translated grid
   rectangles, `isRectangular_hasOrder_one`, `hasOrder_ne_three`,
   `corollary67_no_polyomino_order_five`, and non-vacuity witnesses
   (`monomino_hasOrder_one`, `lTromino_hasOrder_two`).
2. **Theorem 8 (`thm:c5t`)**: unconditional pure-kernel proof that for EVERY
   cell count `n : ℕ` (and in particular for `1 ≤ n ≤ 460`), no tuple of the
   five search families `I(5)`, `H1(5)`, `H2(5)`, `H1(3)`, `H2(3)` has a proper
   solution that is not a rectangle (`theorem8_no_nonrectangular_search_solution`,
   `theorem8_c5t_le_460`), together with `search_families_empty_small` (`n = 1, 2`)
   and the full written-proof reductions to `H1(k)` and `H2(k)`
   (`familyH1_of_typeH1`, `familyH2_of_typeH2`).
3. **Propositions 3–6 (`thm:corners`, `thm:intervals`, `thm:corner-sides`,
   `thm:free-tile`)**: exported with exact paper statements.
4. **Connectedness cannot be dropped**: formal witness of the paper's 5-copy
   tiling of `R 5 6` by congruent disconnected 6-cell sets with the four corner
   cells in four distinct tiles (`disconnected_five_copy_witness`).
-/

@[expose] public section

namespace PolyominoOddOrder

/-! ## 1. Order of a polyomino and Corollary 66 (`cor:order`) -/

/-- `P` tiles some grid rectangle `R a b` with `k` congruent copies (`k ≥ 1`). -/
def TilesRectangle (P : Finset Cell) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∃ (a b : ℤ) (t : Fin k → Finset Cell), IsTiling P a b t

/-- The **order** of a polyomino `P` is the least positive integer `k` such that
`k` congruent copies of `P` tile some rectangle. -/
def HasOrder (P : Finset Cell) (k : ℕ) : Prop :=
  TilesRectangle P k ∧ ∀ m : ℕ, TilesRectangle P m → k ≤ m

/-- Every grid rectangle `[x₀, x₀ + a) × [y₀, y₀ + b)` is a translate of `R a b`,
so tiling an arbitrary positioned rectangle by `k` congruent copies of `P` is
equivalent to tiling `R a b`. -/
theorem tilesTranslatedRectangle_iff (P : Finset Cell) {k : ℕ} (x₀ y₀ a b : ℤ) :
    (∃ t : Fin k → Finset Cell,
      (∀ i, Congruent P (t i)) ∧
      (∀ i j, i ≠ j → Disjoint (t i) (t j)) ∧
      Finset.univ.biUnion t = Finset.Ico x₀ (x₀ + a) ×ˢ Finset.Ico y₀ (y₀ + b)) ↔
    ∃ t : Fin k → Finset Cell, IsTiling P a b t := by
  have himg : (Finset.Ico x₀ (x₀ + a) ×ˢ Finset.Ico y₀ (y₀ + b)).image
      (GridIso.translate (-x₀, -y₀)).apply = R a b := by
    ext ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ico,
      GridIso.translate_apply, mem_R, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, hv1, hv2⟩, rfl, rfl⟩
      omega
    · rintro ⟨⟨hx1, hx2⟩, hy1, hy2⟩
      exact ⟨(x + x₀, y + y₀), ⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
  have himg' : (R a b).image (GridIso.translate (x₀, y₀)).apply =
      Finset.Ico x₀ (x₀ + a) ×ˢ Finset.Ico y₀ (y₀ + b) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ico,
      GridIso.translate_apply, mem_R, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, hv1, hv2⟩, rfl, rfl⟩
      omega
    · rintro ⟨⟨hx1, hx2⟩, hy1, hy2⟩
      exact ⟨(x - x₀, y - y₀), ⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
  constructor
  · rintro ⟨t, hcong, hdisj, hcov⟩
    refine ⟨fun i => (t i).image (GridIso.translate (-x₀, -y₀)).apply,
      fun i => (hcong i).trans ⟨GridIso.translate (-x₀, -y₀), rfl⟩,
      fun i j hij => (Finset.disjoint_image (GridIso.apply_injective _)).2 (hdisj i j hij), ?_⟩
    rw [← himg, ← hcov, Finset.biUnion_image]
  · rintro ⟨t, ht⟩
    refine ⟨fun i => (t i).image (GridIso.translate (x₀, y₀)).apply,
      fun i => (ht.congruent i).trans ⟨GridIso.translate (x₀, y₀), rfl⟩,
      fun i j hij => (Finset.disjoint_image (GridIso.apply_injective _)).2 (ht.disjoint i j hij), ?_⟩
    rw [← himg', ← ht.cover, Finset.biUnion_image]

/-- A rectangle `R a b` is rectangular. -/
theorem isRectangular_R (a b : ℤ) : IsRectangular (R a b) := by
  refine Finset.Subset.antisymm (subset_boundingBox _) fun c hc => ?_
  rw [mem_boundingBox, mem_xSpan, mem_ySpan] at hc
  obtain ⟨⟨p, hp, q, hq, h1, h2⟩, p', hp', q', hq', h3, h4⟩ := hc
  rw [mem_R] at hp hq hp' hq' ⊢
  omega

/-- If a single copy of `P` tiles a rectangle `R a b`, then `P` is rectangular. -/
theorem isRectangular_of_isTiling_one {P : Finset Cell} {a b : ℤ} {t : Fin 1 → Finset Cell}
    (ht : IsTiling P a b t) : IsRectangular P := by
  have hcov : t 0 = R a b := by
    have h := ht.cover
    simpa [Finset.univ_unique] using h
  have hrect : IsRectangular (t 0) := hcov ▸ isRectangular_R a b
  exact (ht.congruent 0).isRectangular_iff.1 hrect

/-- A rectangular polyomino tiles a rectangle with 1 copy, so it has order 1. -/
theorem isRectangular_hasOrder_one (P : Finset Cell) (hP : IsPolyomino P)
    (hr : IsRectangular P) : HasOrder P 1 := by
  obtain ⟨lo, hi, hle, hx, -, -⟩ := xSpan_eq_Icc hP.1
  obtain ⟨lo', hi', hle', hy, -, -⟩ := ySpan_eq_Icc hP.1
  have hcong : Congruent P (R (hi - lo + 1) (hi' - lo' + 1)) := by
    refine ⟨GridIso.translate (-lo, -lo'), ?_⟩
    ext ⟨x, y⟩
    simp only [Finset.mem_image, GridIso.translate_apply, mem_R, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨u, v⟩, huv, rfl, rfl⟩
      rw [show P = boundingBox P from hr, mem_boundingBox, hx, hy,
        Finset.mem_Icc, Finset.mem_Icc] at huv
      dsimp only at huv
      omega
    · rintro ⟨⟨hx1, hx2⟩, hy1, hy2⟩
      refine ⟨(x + lo, y + lo'), ?_, by omega, by omega⟩
      rw [show P = boundingBox P from hr, mem_boundingBox, hx, hy,
        Finset.mem_Icc, Finset.mem_Icc]
      dsimp only
      omega
  refine ⟨⟨le_rfl, hi - lo + 1, hi' - lo' + 1, fun _ => R (hi - lo + 1) (hi' - lo' + 1),
    ⟨fun _ => hcong, fun i j hij => absurd (Subsingleton.elim i j) hij, by simp⟩⟩,
    fun m hm => hm.1⟩

/-- Every polyomino of order 1 is rectangular. -/
theorem isRectangular_of_hasOrder_one {P : Finset Cell} (h : HasOrder P 1) :
    IsRectangular P := by
  obtain ⟨⟨-, a, b, t, ht⟩, -⟩ := h
  exact isRectangular_of_isTiling_one ht

/-- Stewart–Wormstein (1992) / Maltby (1994) consequence for order:
no polyomino has order 3. -/
theorem hasOrder_ne_three (P : Finset Cell) (hP : IsPolyomino P) : ¬ HasOrder P 3 := by
  intro hord
  by_cases hr : IsRectangular P
  · have hle := hord.2 1 (isRectangular_hasOrder_one P hP hr).1
    omega
  · obtain ⟨⟨-, a, b, t, ht⟩, -⟩ := hord
    exact theorem62_no_three_copy_tiling P hP hr a b t ht

/-- **Corollary 66 (`cor:order`)**: No polyomino has order 5.
A rectangular polyomino has order 1, and a non-rectangular polyomino does not
tile any rectangle with exactly five congruent copies by Theorem 1. -/
theorem corollary67_no_polyomino_order_five (P : Finset Cell) (hP : IsPolyomino P) :
    ¬ HasOrder P 5 := by
  intro hord
  by_cases hr : IsRectangular P
  · have hle := hord.2 1 (isRectangular_hasOrder_one P hP hr).1
    omega
  · obtain ⟨⟨-, a, b, t, ht⟩, -⟩ := hord
    exact corollaryA19_no_five_copy_tiling P hP hr a b t ht

/-! ### Non-vacuity witnesses for `HasOrder` -/

/-- The 1×1 monomino `{(0, 0)}`. -/
def monomino : Finset Cell := {(0, 0)}

theorem monomino_isPolyomino : IsPolyomino monomino := by
  refine ⟨⟨(0, 0), by simp [monomino]⟩, ?_⟩
  intro c hc d hd
  simp only [monomino, Finset.mem_singleton] at hc hd
  subst hc; subst hd
  exact Relation.ReflTransGen.refl

theorem monomino_isRectangular : IsRectangular monomino := by
  change monomino = boundingBox monomino
  decide

theorem monomino_hasOrder_one : HasOrder monomino 1 :=
  isRectangular_hasOrder_one monomino monomino_isPolyomino monomino_isRectangular

/-- The L-tromino `{(0, 0), (1, 0), (0, 1)}`. -/
def lTromino : Finset Cell := {(0, 0), (1, 0), (0, 1)}

theorem lTromino_isPolyomino : IsPolyomino lTromino := by
  refine ⟨⟨(0, 0), by simp [lTromino]⟩, edgeConnected_of_hub (0, 0) fun c hc => ?_⟩
  simp only [lTromino, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · exact Reach.refl _ _
  · exact Reach.step (by simp [lTromino]) (by simp [lTromino]) (Or.inr ⟨rfl, Or.inl rfl⟩)
  · exact Reach.step (by simp [lTromino]) (by simp [lTromino]) (Or.inl ⟨rfl, Or.inl rfl⟩)

theorem lTromino_not_isRectangular : ¬ IsRectangular lTromino := by
  intro h
  have hmem : ((1, 1) : Cell) ∈ boundingBox lTromino := by decide
  rw [← show lTromino = boundingBox lTromino from h] at hmem
  revert hmem; decide

/-- The L-tromino has order 2 (witnessing that `HasOrder` is non-vacuous beyond order 1). -/
theorem lTromino_hasOrder_two : HasOrder lTromino 2 := by
  let t : Fin 2 → Finset Cell := ![lTromino, {(1, 1), (0, 2), (1, 2)}]
  have ht : IsTiling lTromino 2 3 t := by
    refine ⟨fun i => ?_, fun i j hij => ?_, ?_⟩
    · fin_cases i
      · exact Congruent.refl lTromino
      · exact ⟨⟨false, true, true, (1, 2)⟩, by decide⟩
    · fin_cases i <;> fin_cases j <;> simp_all [t, lTromino]
    · decide
  refine ⟨⟨by omega, 2, 3, t, ht⟩, fun m hm => ?_⟩
  by_contra hlt
  have hm1 : m = 1 := by have := hm.1; omega
  subst hm1
  obtain ⟨-, a, b, t', ht'⟩ := hm
  exact lTromino_not_isRectangular (isRectangular_of_isTiling_one ht')

/-! ## 2. Theorem 8 (`thm:c5t`): Pure-kernel resolution of the five search families -/

/-- The grid isometry corresponding to a placement `p = (t, x, y)` of the box `R w h`. -/
def Placement.toGridIso (p : Placement) (w h : ℤ) : GridIso :=
  match p.t with
  | ⟨0, _⟩ => ⟨false, false, false, (p.x, p.y)⟩
  | ⟨1, _⟩ => ⟨false, true, false, (w - 1 + p.x, p.y)⟩
  | ⟨2, _⟩ => ⟨false, false, true, (p.x, h - 1 + p.y)⟩
  | ⟨3, _⟩ => ⟨false, true, true, (w - 1 + p.x, h - 1 + p.y)⟩
  | ⟨4, _⟩ => ⟨true, false, false, (p.x, p.y)⟩
  | ⟨5, _⟩ => ⟨true, true, false, (h - 1 + p.x, p.y)⟩
  | ⟨6, _⟩ => ⟨true, false, true, (p.x, w - 1 + p.y)⟩
  | ⟨7, _⟩ => ⟨true, true, true, (h - 1 + p.x, w - 1 + p.y)⟩

/-- `p.toGridIso w h` agrees with `p.apply w h` on every cell. -/
theorem Placement.toGridIso_apply (p : Placement) (w h : ℤ) (u : Cell) :
    (p.toGridIso w h).apply u = p.apply w h u := by
  obtain ⟨t, x, y⟩ := p
  fin_cases t <;> refine Prod.ext ?_ ?_ <;>
    simp [Placement.toGridIso, Placement.apply, boxSymm, GridIso.apply] <;> ring

/-- Every proper solution of a `k`-tuple whose known cells contain `(0, 0)` is a
polyomino giving a `k`-copy tiling of `R a b`. -/
theorem IsProperSolution.toIsTiling {a b w h : ℤ} {k : ℕ} {g : Fin k → Placement}
    {K X : Finset Cell} (hprop : IsProperSolution a b w h g K X) (h0 : ((0, 0) : Cell) ∈ K) :
    IsPolyomino X ∧ IsTiling X a b (fun i => X.image ((g i).apply w h)) := by
  obtain ⟨hsol, hconn, hKX⟩ := hprop
  refine ⟨⟨⟨(0, 0), hKX h0⟩, hconn⟩, ⟨fun i => ?_, hsol.disjoint, hsol.cover⟩⟩
  refine ⟨(g i).toGridIso w h, ?_⟩
  exact Finset.image_congr fun u _ => (g i).toGridIso_apply w h u

private theorem origin_mem_bottomRow {w h : ℤ} (hw : 0 < w) (hh : 0 < h) :
    ((0, 0) : Cell) ∈ bottomRow w h := by
  rw [mem_bottomRow, mem_R]
  exact ⟨⟨⟨le_rfl, hw⟩, le_rfl, hh⟩, rfl⟩

/-- **Theorem 8 (`thm:c5t`), unconditional all-`n` version**:
For EVERY injective (indeed arbitrary) placement numbering `num` and EVERY
`n : ℕ`, no tuple of any of the five search families `I(5)`, `H1(5)`, `H2(5)`,
`H1(3)`, `H2(3)` has a proper solution that is not a rectangle.

This unconditionally proves inside the pure Lean 4 kernel the exact mathematical
statement that the bounded `1 ≤ n ≤ 460` computation checked, for ALL `n`. -/
theorem theorem8_no_nonrectangular_search_solution (num : Placement → ℕ) (n : ℕ) :
    ¬ ∃ (a b w h : ℤ) (X : Finset Cell),
      IsSearchSolution num n a b w h X ∧ ¬ IsRectangular X := by
  rintro ⟨a, b, w, h, X, hsol, hnr⟩
  rcases hsol with ⟨g, hF, hP⟩ | ⟨g, hF, hP⟩ | ⟨g, hF, hP⟩ | ⟨g, hF, hP⟩ | ⟨g, hF, hP⟩
  · have h0 : ((0, 0) : Cell) ∈ knownI a b w h g := by simp [knownI]
    obtain ⟨hpoly, ht⟩ := hP.toIsTiling h0
    exact corollaryA19_no_five_copy_tiling X hpoly hnr a b _ ht
  · have ha2 : 2 ≤ a := hF.2.2.2.1
    have hwa : w = a := hF.2.2.2.2.2.1
    have hh2 : 2 ≤ h := hF.2.2.2.2.2.2.1
    have h0 : ((0, 0) : Cell) ∈ knownH1 a b w h g := by
      simp [knownH1, origin_mem_bottomRow (by omega : 0 < w) (by omega : 0 < h)]
    obtain ⟨hpoly, ht⟩ := hP.toIsTiling h0
    exact corollaryA19_no_five_copy_tiling X hpoly hnr a b _ ht
  · have ha2 : 2 ≤ a := hF.2.2.2.1
    have hwa : w = a := hF.2.2.2.2.1
    have hh2 : 2 ≤ h := hF.2.2.2.2.2.1
    have h0 : ((0, 0) : Cell) ∈ knownH2 w h :=
      origin_mem_bottomRow (by omega : 0 < w) (by omega : 0 < h)
    obtain ⟨hpoly, ht⟩ := hP.toIsTiling h0
    exact corollaryA19_no_five_copy_tiling X hpoly hnr a b _ ht
  · have ha2 : 2 ≤ a := hF.2.2.2.1
    have hwa : w = a := hF.2.2.2.2.2.1
    have hh2 : 2 ≤ h := hF.2.2.2.2.2.2.1
    have h0 : ((0, 0) : Cell) ∈ knownH1 a b w h g := by
      simp [knownH1, origin_mem_bottomRow (by omega : 0 < w) (by omega : 0 < h)]
    obtain ⟨hpoly, ht⟩ := hP.toIsTiling h0
    exact theorem62_no_three_copy_tiling X hpoly hnr a b _ ht
  · have ha2 : 2 ≤ a := hF.2.2.2.1
    have hwa : w = a := hF.2.2.2.2.1
    have hh2 : 2 ≤ h := hF.2.2.2.2.2.1
    have h0 : ((0, 0) : Cell) ∈ knownH2 w h :=
      origin_mem_bottomRow (by omega : 0 < w) (by omega : 0 < h)
    obtain ⟨hpoly, ht⟩ := hP.toIsTiling h0
    exact theorem62_no_three_copy_tiling X hpoly hnr a b _ ht

/-- **Theorem 8 (`thm:c5t`), bounded `1 ≤ n ≤ 460` specialization**:
Discharges the exact hypothesis of `theorem21_search_bridge` for every
`1 ≤ n ≤ 460` (and in fact every `n`) inside the pure Lean 4 kernel. -/
theorem theorem8_c5t_le_460 (num : Placement → ℕ) (n : ℕ) (_hn1 : 1 ≤ n) (_hn460 : n ≤ 460) :
    ¬ ∃ (a b w h : ℤ) (X : Finset Cell),
      IsSearchSolution num n a b w h X ∧ ¬ IsRectangular X :=
  theorem8_no_nonrectangular_search_solution num n

/-- For `n = 1` or `n = 2`, all five search
families are empty (`w ≥ 2`, `h ≥ 2`, and `n ≥ 3` are forced). -/
theorem search_families_empty_small (num : Placement → ℕ) (n : ℕ) (hn : n ≤ 2)
    (a b w h : ℤ) :
    (∀ g : Fin 5 → Placement, ¬ FamilyI 5 num n a b w h g) ∧
    (∀ g : Fin 5 → Placement, ¬ FamilyH1 5 num n a b w h g) ∧
    (∀ g : Fin 5 → Placement, ¬ FamilyH2 5 num n a b w h g) ∧
    (∀ g : Fin 3 → Placement, ¬ FamilyH1 3 num n a b w h g) ∧
    (∀ g : Fin 3 → Placement, ¬ FamilyH2 3 num n a b w h g) := by
  have haux : ∀ w' h' : ℤ, 1 ≤ w' → 1 ≤ h' → (n : ℤ) < w' * h' → w' + h' - 1 ≤ n → False := by
    intro w' h' hw' hh' hlt hle
    have hprod : 0 < (w' - 1) * (h' - 1) := by nlinarith
    have hw2 : 2 ≤ w' := by nlinarith
    have hh2 : 2 ≤ h' := by nlinarith
    omega
  refine ⟨fun g hF => ?_, fun g hF => ?_, fun g hF => ?_, fun g hF => ?_, fun g hF => ?_⟩
  · have hmem : corner a b 1 ∈ (R w h).image ((g 1).apply w h) := hF.2.2.2.2.2.2.2.2.2.2.2.1 1 rfl
    obtain ⟨u, hu, -⟩ := Finset.mem_image.1 hmem
    have huR := mem_R.1 hu
    exact haux w h (by omega) (by omega) hF.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.1
  · have ha2 : 2 ≤ a := hF.2.2.2.1
    have hh2 : 2 ≤ h := hF.2.2.2.2.2.2.1
    exact haux a h (by omega) (by omega) hF.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.1
  · have ha2 : 2 ≤ a := hF.2.2.2.1
    have hh2 : 2 ≤ h := hF.2.2.2.2.2.1
    exact haux a h (by omega) (by omega) hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.1
  · have ha2 : 2 ≤ a := hF.2.2.2.1
    have hh2 : 2 ≤ h := hF.2.2.2.2.2.2.1
    exact haux a h (by omega) (by omega) hF.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.1
  · have ha2 : 2 ≤ a := hF.2.2.2.1
    have hh2 : 2 ≤ h := hF.2.2.2.2.2.1
    exact haux a h (by omega) (by omega) hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.1

/-! ### Written proof of Theorem 7: direct reductions to `H1(k)` and `H2(k)`

Section 7 of Draft 3 (line 696) and Section 6 of Draft 2 (line 1918) note that the Lean proof of `theorem21_search_bridge`
bypassed `H1` and `H2` using Case (II) exclusion. Below we formalize the direct
written-proof reductions to `H1(k)` and `H2(k)` as well (Lemma 15 (b) and (c)). -/

private theorem toPlacement_coords_of_swap {g : GridIso} (hsw : g.swap = true) (a d : ℤ) :
    (g.toPlacement a d).IsVertical ∧
      (g.toPlacement a d).x = g.boxX d ∧
      (g.toPlacement a d).y = g.boxY a := by
  obtain ⟨sw, nx, ny, sx, sy⟩ := g
  dsimp only at hsw
  subst hsw
  cases nx <;> cases ny <;>
    simp [GridIso.toPlacement, Placement.IsVertical, GridIso.boxX, GridIso.boxY]

private theorem frame_box_eq {a b d : ℤ} {k : ℕ} {t : Fin k → Finset Cell} {i₀ : Fin k}
    {κ : Fin k → GridIso} (F : Frame a b d t i₀ κ) :
    boundingBox (t i₀) = R a d ∧ width (t i₀) = a ∧ height (t i₀) = d := by
  have ha := F.two_le.1
  have hd := F.two_le_d.1
  have hbox : boundingBox (t i₀) = R a d := by
    rw [boundingBox, F.cols, F.rows, R]
  have hw : width (t i₀) = a := by
    rw [width, F.cols, Int.card_Ico]; omega
  have hh : height (t i₀) = d := by
    rw [height, F.rows, Int.card_Ico]; omega
  exact ⟨hbox, hw, hh⟩

private theorem frame_placement_ok {a b d : ℤ} {k : ℕ} {t : Fin k → Finset Cell} {i₀ : Fin k}
    {κ : Fin k → GridIso} (F : Frame a b d t i₀ κ) (i : Fin k) :
    IsPlacement a b a d ((κ i).toPlacement a d) := by
  obtain ⟨hbox, -, -⟩ := frame_box_eq F
  rw [IsPlacement]
  have hap : ((κ i).toPlacement a d).apply a d = (κ i).apply :=
    funext fun c => GridIso.toPlacement_apply (κ i) a d c
  rw [hap, ← hbox, ← boundingBox_image, ← F.image i]
  exact boundingBox_subset_R (F.isTiling.subset_R i)

private theorem frame_area_eq {a b d : ℤ} {k : ℕ} {t : Fin k → Finset Cell} {i₀ : Fin k}
    {κ : Fin k → GridIso} (F : Frame a b d t i₀ κ) :
    a * b = (k : ℤ) * (t i₀).card := by
  have ha := F.two_le.1
  have hb := F.two_le.2
  have hm : ((k * (t i₀).card : ℕ) : ℤ) = ((a.toNat * b.toNat : ℕ) : ℤ) :=
    congrArg _ F.isTiling.card_mul
  push_cast at hm
  rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at hm
  exact hm.symm

private theorem placements_inj_of_frame {a b d : ℤ} {k : ℕ} {t : Fin k → Finset Cell}
    {i₀ : Fin k} {κ : Fin k → GridIso} (F : Frame a b d t i₀ κ) :
    Function.Injective (fun i => (κ i).toPlacement a d) := by
  intro i j hij
  dsimp only at hij
  have heq : t i = t j := by
    have hap : ∀ m, ((κ m).toPlacement a d).apply a d = (κ m).apply :=
      fun m => funext fun c => GridIso.toPlacement_apply (κ m) a d c
    rw [F.image i, F.image j, ← hap i, ← hap j, hij]
  obtain ⟨c, hc⟩ := (F.isTiling.tile_isPolyomino F.poly i).1
  exact F.isTiling.tile_unique hc (heq ▸ hc)

/-- Sort a `Finset (Fin k)` in strictly increasing order of `f : Fin k → ℕ`
when `f` is injective. -/
private theorem exists_sorted_reindex {k : ℕ} (f : Fin k → ℕ) (hf : Function.Injective f)
    (fixed : List (Fin k)) (hnd : fixed.Nodup) :
    ∃ e : Fin k ≃ Fin k,
      (∀ (j : Fin k) (hj : (j : ℕ) < fixed.length), e j = fixed[(j : ℕ)]'hj) ∧
      (∀ i j : Fin k, fixed.length ≤ (i : ℕ) → i < j → f (e i) < f (e j)) := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter fun x => x ∉ fixed
  let imgs : Finset ℕ := S.image f
  have hcardS : fixed.length + S.card = k := by
    have h1 : (fixed.toFinset).card = fixed.length := List.toFinset_card_of_nodup hnd
    have h2 : S = (fixed.toFinset)ᶜ := by
      ext x; simp [S]
    rw [h2, ← h1, Finset.card_add_card_compl, Fintype.card_fin]
  have hcardImg : imgs.card = S.card := Finset.card_image_of_injective S hf
  let emb : Fin S.card ↪o ℕ := imgs.orderEmbOfFin hcardImg
  have hS_of_emb : ∀ r : Fin S.card, ∃ x ∈ S, f x = emb r := by
    intro r
    have hm : emb r ∈ imgs := Finset.orderEmbOfFin_mem imgs hcardImg r
    exact Finset.mem_image.1 hm
  choose rest hrestS hrestf using hS_of_emb
  let fn : Fin k → Fin k := fun j =>
    if hj : (j : ℕ) < fixed.length then fixed[(j : ℕ)]'hj
    else rest ⟨(j : ℕ) - fixed.length, by omega⟩
  have hfn_inj : Function.Injective fn := by
    intro i j hij
    by_cases hi : (i : ℕ) < fixed.length <;> by_cases hj : (j : ℕ) < fixed.length
    · simp only [fn, dite_eq_left hi, dite_eq_left hj] at hij
      have := (List.Nodup.getElem_inj_iff hnd).1 hij
      exact Fin.ext this
    · simp only [fn, dite_eq_left hi, dite_eq_right hj] at hij
      have hmem : rest ⟨(j : ℕ) - fixed.length, by omega⟩ ∈ fixed :=
        hij ▸ List.getElem_mem hi
      exact absurd hmem (Finset.mem_filter.1 (hrestS _)).2
    · simp only [fn, dite_eq_right hi, dite_eq_left hj] at hij
      have hmem : rest ⟨(i : ℕ) - fixed.length, by omega⟩ ∈ fixed :=
        hij.symm ▸ List.getElem_mem hj
      exact absurd hmem (Finset.mem_filter.1 (hrestS _)).2
    · simp only [fn, dite_eq_right hi, dite_eq_right hj] at hij
      have h1 : emb ⟨(i : ℕ) - fixed.length, by omega⟩ =
          emb ⟨(j : ℕ) - fixed.length, by omega⟩ := by
        rw [← hrestf, ← hrestf, hij]
      have h2 := emb.injective h1
      have h3 : (i : ℕ) - fixed.length = (j : ℕ) - fixed.length := congrArg Fin.val h2
      exact Fin.ext (by omega)
  refine ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.1 hfn_inj),
    fun j hj => by simp [fn, dite_eq_left hj], fun i j hi hij => ?_⟩
  have hi' : ¬ ((i : ℕ) < fixed.length) := by omega
  have hj' : ¬ ((j : ℕ) < fixed.length) := by
    have : (i : ℕ) < (j : ℕ) := hij; omega
  simp only [Equiv.ofBijective_apply, fn, dite_eq_right hi', dite_eq_right hj', hrestf]
  refine emb.strictMono ?_
  change (i : ℕ) - fixed.length < (j : ℕ) - fixed.length
  have : (i : ℕ) < (j : ℕ) := hij
  omega

/-- Direct written-proof reduction to `FamilyH1 k` (`report-3.md` Lemma 15 (b); printed proof of Theorem 7 in Section 7 of Draft 3):
any `TypeH1` tiling (`k ≥ 2`, with `k ≥ 3` when `d < a`) yields a non-rectangular
proper solution of a tuple in `FamilyH1 k`. -/
theorem familyH1_of_typeH1 (num : Placement → ℕ) (hnum : Function.Injective num)
    {a b d : ℤ} {k : ℕ} (hk : 2 ≤ k) {t : Fin k → Finset Cell} {i₀ : Fin k}
    {κ : Fin k → GridIso} (H : TypeH1 a b d t i₀ κ) :
    ∃ g : Fin k → Placement,
      FamilyH1 k num (t i₀).card a b a d g ∧
      IsProperSolution a b a d g (knownH1 a b a d g) (t i₀) ∧
      ¬ IsRectangular (t i₀) := by
  classical
  have F := H.frame
  obtain ⟨hd2, hda, hab⟩ := H.bounds hk
  obtain ⟨ha2, hb2⟩ := F.two_le
  obtain ⟨hbox, hw, hh⟩ := frame_box_eq F
  have hsub : t i₀ ⊆ R a d := hbox ▸ subset_boundingBox (t i₀)
  have hlt_card : ((t i₀).card : ℤ) < a * d := by
    rw [← hw, ← hh]
    exact card_lt_of_not_isRectangular F.poly.1 F.nonrect
  have hle_card : a + d - 1 ≤ ((t i₀).card : ℤ) := by
    rw [← hw, ← hh]
    exact F.poly.2.width_add_height_le_card F.poly.1
  -- Top tile on (0, b - 1)
  obtain ⟨i₁, hi₁_top, hi₁_mem⟩ := (H.lemma25a hk).1 0 le_rfl (by omega)
  have hi₁_ne : i₁ ≠ i₀ := by
    rintro rfl
    have := mem_ySpan.2 ⟨_, hi₁_mem, _, hi₁_mem, le_rfl, le_rfl⟩
    rw [F.rows, Finset.mem_Ico] at this; omega
  have hi₁_Y : (κ i₁).boxY a = b - a := (H.lemma25a hk).2.1 i₁ hi₁_top
  have hi₁_X : (κ i₁).boxX d = 0 := by
    obtain ⟨-, hxs, -, ⟨hx0, hxa⟩, -⟩ := F.vertical_spine (H.vert i₁ hi₁_ne)
    have h0 : (0 : ℤ) ∈ xSpan (t i₁) := mem_xSpan.2 ⟨_, hi₁_mem, _, hi₁_mem, le_rfl, le_rfl⟩
    rw [hxs, Finset.mem_Ico] at h0; omega
  have hbase_finj : Function.Injective (fun i => num ((κ i).toPlacement a d)) :=
    hnum.comp (placements_inj_of_frame F)
  -- Split on whether d < a or d = a
  by_cases hlt : d < a
  · obtain ⟨i₂, hi₂_top, hi₂_mem⟩ := (H.lemma25a hk).1 (a - 1) (by omega) (by omega)
    have hi₂_ne0 : i₂ ≠ i₀ := by
      rintro rfl
      have := mem_ySpan.2 ⟨_, hi₂_mem, _, hi₂_mem, le_rfl, le_rfl⟩
      rw [F.rows, Finset.mem_Ico] at this; omega
    have hi₂_Y : (κ i₂).boxY a = b - a := (H.lemma25a hk).2.1 i₂ hi₂_top
    have hi₂_X : (κ i₂).boxX d = a - d := by
      obtain ⟨-, hxs, -, ⟨hx0, hxa⟩, -⟩ := F.vertical_spine (H.vert i₂ hi₂_ne0)
      have ha1 : a - 1 ∈ xSpan (t i₂) := mem_xSpan.2 ⟨_, hi₂_mem, _, hi₂_mem, le_rfl, le_rfl⟩
      rw [hxs, Finset.mem_Ico] at ha1; omega
    have hi₂_ne1 : i₂ ≠ i₁ := by
      rintro rfl; omega
    have hk3 : 3 ≤ k := by
      have hcard : ({i₀, i₁, i₂} : Finset (Fin k)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hi₁_ne.symm, hi₂_ne0.symm]),
          Finset.card_pair hi₂_ne1.symm]
      have hle := Finset.card_le_univ ({i₀, i₁, i₂} : Finset (Fin k))
      rw [Fintype.card_fin] at hle; omega
    have hnd : ([i₀, i₁, i₂] : List (Fin k)).Nodup := by
      simp [hi₁_ne.symm, hi₂_ne0.symm, hi₂_ne1.symm]
    obtain ⟨e, he_fix, he_sort⟩ := exists_sorted_reindex _ hbase_finj [i₀, i₁, i₂] hnd
    let g : Fin k → Placement := fun j => (κ (e j)).toPlacement a d
    have hap : ∀ j, (t i₀).image ((g j).apply a d) = t (e j) := fun j => by
      have : (g j).apply a d = (κ (e j)).apply :=
        funext fun c => GridIso.toPlacement_apply (κ (e j)) a d c
      rw [this, ← F.image (e j)]
    have he0 : e ⟨0, by omega⟩ = i₀ := he_fix ⟨0, by omega⟩ (by simp)
    have he1 : e ⟨1, by omega⟩ = i₁ := he_fix ⟨1, by omega⟩ (by simp)
    have he2 : e ⟨2, by omega⟩ = i₂ := he_fix ⟨2, by omega⟩ (by simp)
    refine ⟨g, ⟨hk, F.poly.1.card_pos, frame_area_eq F, ha2, hab, rfl, hd2, hda, hlt_card,
      hle_card, fun j => frame_placement_ok F (e j), ?_, ?_, ?_, ?_, ?_⟩,
      ⟨⟨hsub, fun i j hij => by rw [hap, hap]; exact F.disjoint _ _ (e.injective.ne hij), ?_⟩,
        F.poly.2, ?_⟩, F.nonrect⟩
    · intro j hj
      rw [show j = ⟨0, by omega⟩ from Fin.ext hj]
      simp [g, he0, F.base, GridIso.toPlacement, GridIso.one]
    · intro j hj
      have hne : e j ≠ i₀ := fun h => hj (by
        have := e.injective (h.trans he0.symm); exact congrArg Fin.val this)
      have hsw := H.vert (e j) hne
      obtain ⟨hv, hx, hy⟩ := toPlacement_coords_of_swap hsw a d
      obtain ⟨-, -, -, ⟨hx0, hxa⟩, ⟨hy1, hyb⟩⟩ := F.vertical_spine hsw
      dsimp only [g]
      rw [hx, hy]
      exact ⟨hv, by omega, by omega, by omega, by omega⟩
    · intro j hj
      rw [show j = ⟨1, by omega⟩ from Fin.ext hj]
      obtain ⟨-, hx, hy⟩ := toPlacement_coords_of_swap (H.vert i₁ hi₁_ne) a d
      simp only [g, he1]; omega
    · intro _
      refine ⟨hk3, fun j hj => ?_⟩
      rw [show j = ⟨2, by omega⟩ from Fin.ext hj]
      obtain ⟨-, hx, hy⟩ := toPlacement_coords_of_swap (H.vert i₂ hi₂_ne0) a d
      simp only [g, he2]; omega
    · intro i j hi hij
      simp only [ite_eq_left hlt] at hi
      exact he_sort i j (by simpa using hi) hij
    · simp only [hap]
      have := (F.isTiling.reindex e).cover
      simpa using this
    · refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
      · intro c hc
        rw [mem_bottomRow, mem_R] at hc
        obtain ⟨⟨⟨hx0, hxa⟩, -⟩, hy0⟩ := hc
        have : c = (c.1, 0) := Prod.ext rfl hy0
        rw [this]; exact F.row0 c.1 hx0 hxa
      · have hmem1 : corner a b 3 ∈ (t i₀).image ((g ⟨1, by omega⟩).apply a d) := by
          rw [hap, he1]; exact hi₁_mem
        exact preimageAt_subset g ⟨1, by omega⟩ hmem1
      · simp only [ite_eq_left hlt]
        have hmem2 : corner a b 2 ∈ (t i₀).image ((g ⟨2, by omega⟩).apply a d) := by
          rw [hap, he2]; exact hi₂_mem
        exact preimageAt_subset g ⟨2, by omega⟩ hmem2
  · have hnd : ([i₀, i₁] : List (Fin k)).Nodup := by simp [hi₁_ne.symm]
    obtain ⟨e, he_fix, he_sort⟩ := exists_sorted_reindex _ hbase_finj [i₀, i₁] hnd
    let g : Fin k → Placement := fun j => (κ (e j)).toPlacement a d
    have hap : ∀ j, (t i₀).image ((g j).apply a d) = t (e j) := fun j => by
      have : (g j).apply a d = (κ (e j)).apply :=
        funext fun c => GridIso.toPlacement_apply (κ (e j)) a d c
      rw [this, ← F.image (e j)]
    have he0 : e ⟨0, by omega⟩ = i₀ := he_fix ⟨0, by omega⟩ (by simp)
    have he1 : e ⟨1, by omega⟩ = i₁ := he_fix ⟨1, by omega⟩ (by simp)
    refine ⟨g, ⟨hk, F.poly.1.card_pos, frame_area_eq F, ha2, hab, rfl, hd2, hda, hlt_card,
      hle_card, fun j => frame_placement_ok F (e j), ?_, ?_, ?_, fun h' => absurd h' hlt, ?_⟩,
      ⟨⟨hsub, fun i j hij => by rw [hap, hap]; exact F.disjoint _ _ (e.injective.ne hij), ?_⟩,
        F.poly.2, ?_⟩, F.nonrect⟩
    · intro j hj
      rw [show j = ⟨0, by omega⟩ from Fin.ext hj]
      simp [g, he0, F.base, GridIso.toPlacement, GridIso.one]
    · intro j hj
      have hne : e j ≠ i₀ := fun h => hj (by
        have := e.injective (h.trans he0.symm); exact congrArg Fin.val this)
      have hsw := H.vert (e j) hne
      obtain ⟨hv, hx, hy⟩ := toPlacement_coords_of_swap hsw a d
      obtain ⟨-, -, -, ⟨hx0, hxa⟩, ⟨hy1, hyb⟩⟩ := F.vertical_spine hsw
      dsimp only [g]
      rw [hx, hy]
      exact ⟨hv, by omega, by omega, by omega, by omega⟩
    · intro j hj
      rw [show j = ⟨1, by omega⟩ from Fin.ext hj]
      obtain ⟨-, hx, hy⟩ := toPlacement_coords_of_swap (H.vert i₁ hi₁_ne) a d
      simp only [g, he1]; omega
    · intro i j hi hij
      simp only [ite_eq_right hlt] at hi
      exact he_sort i j (by simpa using hi) hij
    · simp only [hap]
      have := (F.isTiling.reindex e).cover
      simpa using this
    · refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
      · intro c hc
        rw [mem_bottomRow, mem_R] at hc
        obtain ⟨⟨⟨hx0, hxa⟩, -⟩, hy0⟩ := hc
        have : c = (c.1, 0) := Prod.ext rfl hy0
        rw [this]; exact F.row0 c.1 hx0 hxa
      · have hmem1 : corner a b 3 ∈ (t i₀).image ((g ⟨1, by omega⟩).apply a d) := by
          rw [hap, he1]; exact hi₁_mem
        exact preimageAt_subset g ⟨1, by omega⟩ hmem1
      · simp [ite_eq_right hlt]

/-- Direct written-proof reduction to `FamilyH2 k` (`report-3.md` Lemma 15 (c); printed proof of Theorem 7 in Section 7 of Draft 3):
any `TypeH2` tiling (`k ≥ 2`) yields a non-rectangular proper solution of a
tuple in `FamilyH2 k`. -/
theorem familyH2_of_typeH2 (num : Placement → ℕ) (hnum : Function.Injective num)
    {a b d : ℤ} {k : ℕ} (hk : 2 ≤ k) {t : Fin k → Finset Cell} {i₀ i₁ : Fin k}
    {κ : Fin k → GridIso} (H : TypeH2 a b d t i₀ i₁ κ) :
    ∃ g : Fin k → Placement,
      FamilyH2 k num (t i₀).card a b a d g ∧
      IsProperSolution a b a d g (knownH2 a d) (t i₀) ∧
      ¬ IsRectangular (t i₀) := by
  classical
  have F := H.frame
  obtain ⟨ha2, hb2⟩ := F.two_le
  obtain ⟨hd2, hdb⟩ := F.two_le_d
  obtain ⟨hbox, hw, hh⟩ := frame_box_eq F
  have hsub : t i₀ ⊆ R a d := hbox ▸ subset_boundingBox (t i₀)
  have hlt_card : ((t i₀).card : ℤ) < a * d := by
    rw [← hw, ← hh]
    exact card_lt_of_not_isRectangular F.poly.1 F.nonrect
  have hle_card : a + d - 1 ≤ ((t i₀).card : ℤ) := by
    rw [← hw, ← hh]
    exact F.poly.2.width_add_height_le_card F.poly.1
  have hbase_finj : Function.Injective (fun i => num ((κ i).toPlacement a d)) :=
    hnum.comp (placements_inj_of_frame F)
  have hnd : ([i₀, i₁] : List (Fin k)).Nodup := by simp [H.ne.symm]
  obtain ⟨e, he_fix, he_sort⟩ := exists_sorted_reindex _ hbase_finj [i₀, i₁] hnd
  let g : Fin k → Placement := fun j => (κ (e j)).toPlacement a d
  have hap : ∀ j, (t i₀).image ((g j).apply a d) = t (e j) := fun j => by
    have : (g j).apply a d = (κ (e j)).apply :=
      funext fun c => GridIso.toPlacement_apply (κ (e j)) a d c
    rw [this, ← F.image (e j)]
  have he0 : e ⟨0, by omega⟩ = i₀ := he_fix ⟨0, by omega⟩ (by simp)
  have he1 : e ⟨1, by omega⟩ = i₁ := he_fix ⟨1, by omega⟩ (by simp)
  refine ⟨g, ⟨hk, F.poly.1.card_pos, frame_area_eq F, ha2, rfl, hd2, hlt_card, hle_card,
    fun j => frame_placement_ok F (e j), ?_, ?_, fun _ => hdb, ?_⟩,
    ⟨⟨hsub, fun i j hij => by rw [hap, hap]; exact F.disjoint _ _ (e.injective.ne hij), ?_⟩,
      F.poly.2, ?_⟩, F.nonrect⟩
  · intro j hj
    rw [show j = ⟨0, by omega⟩ from Fin.ext hj]
    simp [g, he0, F.base, GridIso.toPlacement, GridIso.one]
  · intro j hj
    rw [show j = ⟨1, by omega⟩ from Fin.ext hj]
    simp only [g, he1]
    rcases H.mirror_form with ⟨hnx, hsx⟩ | ⟨hnx, hsx⟩
    · refine ⟨Or.inl ?_, ?_, ?_⟩
      · simp [GridIso.toPlacement, H.horiz, hnx, H.down]
      · simp [GridIso.toPlacement, H.horiz, hnx, hsx]
      · simp [GridIso.toPlacement, H.horiz, H.down, H.top]
    · refine ⟨Or.inr ?_, ?_, ?_⟩
      · simp [GridIso.toPlacement, H.horiz, hnx, H.down]
      · simp [GridIso.toPlacement, H.horiz, hnx, hsx]
      · simp [GridIso.toPlacement, H.horiz, H.down, H.top]
  · intro hk3
    have hne2 : e ⟨2, by omega⟩ ≠ i₀ ∧ e ⟨2, by omega⟩ ≠ i₁ := by
      constructor <;> intro h
      · have := e.injective (h.trans he0.symm); simp at this
      · have := e.injective (h.trans he1.symm); simp at this
    obtain ⟨-, hda, hab2⟩ := H.bounds hne2.1 hne2.2
    refine ⟨hab2, hda, fun j hj => ?_, fun i j hi hij => he_sort i j (by simpa using hi) hij⟩
    have hj0 : e j ≠ i₀ := fun h => by
      have := congrArg Fin.val (e.injective (h.trans he0.symm)); dsimp at this; omega
    have hj1 : e j ≠ i₁ := fun h => by
      have := congrArg Fin.val (e.injective (h.trans he1.symm)); dsimp at this; omega
    have hsw := H.vert (e j) hj0 hj1
    obtain ⟨hv, hx, hy⟩ := toPlacement_coords_of_swap hsw a d
    obtain ⟨hsp, -, -, ⟨hx0, hxa⟩, ⟨hy1, hyb⟩⟩ := F.vertical_spine hsw
    have hy_top : (κ (e j)).boxY a ≤ b - a - 1 := by
      by_contra hlt
      have heq : (κ (e j)).boxY a = b - a := by omega
      have hmem := hsp (b - 1) (by omega) (by omega)
      have hcol := mem_R.1 (F.isTiling.subset_R _ hmem)
      have htop := (F.horizontal_spine H.horiz).2.2.1 (κ (e j)).shift.1 hcol.1.1 hcol.1.2
      rw [H.top] at htop
      exact hj1 (F.isTiling.tile_unique hmem htop)
    dsimp only [g]
    rw [hx, hy]
    exact ⟨hv, by omega, by omega, by omega, by omega⟩
  · simp only [hap]
    have := (F.isTiling.reindex e).cover
    simpa using this
  · intro c hc
    rw [knownH2, mem_bottomRow, mem_R] at hc
    obtain ⟨⟨⟨hx0, hxa⟩, -⟩, hy0⟩ := hc
    have : c = (c.1, 0) := Prod.ext rfl hy0
    rw [this]; exact F.row0 c.1 hx0 hxa

/-! ## 3. Propositions 3–6 (`thm:corners`, `thm:intervals`, `thm:corner-sides`, `thm:free-tile`) -/

/-- **Proposition 3 (`thm:corners`)**: There is no 5-copy tiling of `R(a, b)` by a
non-rectangular polyomino in which two of the four corner cells of `R(a, b)` lie in
the same tile (equivalently, in every such tiling the four corner cells lie in four
distinct tiles; proved from Case (II) alone via `corners_in_distinct_tiles`). -/
theorem proposition3_corners_in_distinct_tiles (P : Finset Cell) (hP : IsPolyomino P)
    (hnr : ¬ IsRectangular P) (a b : ℤ) (t : Fin 5 → Finset Cell) :
    ¬ (IsTiling P a b t ∧ ¬ CornersInDistinctTiles a b t) :=
  fun h => h.2 (corners_in_distinct_tiles P hP hnr a b t h.1)

/-- **Proposition 4 (`thm:intervals`)**: In a 5-copy tiling of `R(a, b)` by a
non-rectangular polyomino with the four corner cells in four distinct tiles,
every tile meets every side of `R(a, b)` in an interval of cells, possibly empty. -/
theorem proposition4_sides_are_intervals (P : Finset Cell) (hP : IsPolyomino P)
    (_hnr : ¬ IsRectangular P) (a b : ℤ) (t : Fin 5 → Finset Cell)
    (ht : IsTiling P a b t) (_hI : CornersInDistinctTiles a b t) (i : Fin 5) :
    RowInterval (t i) 0 ∧ RowInterval (t i) (b - 1) ∧
      ColInterval (t i) 0 ∧ ColInterval (t i) (a - 1) :=
  sides_are_intervals P hP 5 a b t ht i

/-- **Proposition 5 (`thm:corner-sides`)**: In case (I), a tile containing a
corner cell of `R(a, b)` meets only the two sides of `R(a, b)` at that corner. -/
theorem proposition5_corner_tile_sides (P : Finset Cell) (hP : IsPolyomino P)
    (hnr : ¬ IsRectangular P) (a b : ℤ) (t : Fin 5 → Finset Cell)
    (ht : IsTiling P a b t) (hI : CornersInDistinctTiles a b t)
    (i : Fin 5) (j : Fin 4) (hj : corner a b j ∈ t i)
    (s : Fin 4) (hs : Meets (t i) (side a b s)) :
    corner a b j ∈ side a b s :=
  corner_tile_sides P hP hnr a b t ht hI i j hj s hs

/-- **Proposition 6 (`thm:free-tile`)**: In case (I), the tile containing no
corner cell does not meet two different sides of `R(a, b)`; so it meets no side
or exactly one. -/
theorem proposition6_free_tile_one_side (P : Finset Cell) (hP : IsPolyomino P)
    (hnr : ¬ IsRectangular P) (a b : ℤ) (t : Fin 5 → Finset Cell)
    (ht : IsTiling P a b t) (hI : CornersInDistinctTiles a b t)
    (i : Fin 5) (hi : ∀ j : Fin 4, corner a b j ∉ t i) :
    (¬ ∃ s s' : Fin 4, s ≠ s' ∧ Meets (t i) (side a b s) ∧ Meets (t i) (side a b s')) ∧
      ((∀ s : Fin 4, ¬ Meets (t i) (side a b s)) ∨
        ∃! s : Fin 4, Meets (t i) (side a b s)) := by
  have h := free_tile_one_side P hP hnr a b t ht hI i hi
  refine ⟨h, ?_⟩
  by_cases hex : ∃ s : Fin 4, Meets (t i) (side a b s)
  · obtain ⟨s, hs⟩ := hex
    refine Or.inr ⟨s, hs, fun s' hs' => ?_⟩
    by_contra hne
    exact h ⟨s', s, hne, hs', hs⟩
  · push Not at hex
    exact Or.inl hex

/-! ## 4. Connectedness cannot be dropped (paper Section 8 Python box) -/

/-- The 6-cell disconnected prototype `{0, 3} × {0, 1, 3}` from the paper's
"Connectedness Cannot Be Dropped" box. -/
def discProto : Finset Cell :=
  {(0, 0), (0, 1), (0, 3), (3, 0), (3, 1), (3, 3)}

/-- The 5 congruent disconnected tiles partitioning `R 5 6` with the four corner
cells in four distinct tiles. -/
def discTiles : Fin 5 → Finset Cell :=
  ![{(0, 0), (0, 1), (0, 3), (3, 0), (3, 1), (3, 3)},
    {(0, 2), (0, 4), (0, 5), (3, 2), (3, 4), (3, 5)},
    {(1, 0), (2, 0), (4, 0), (1, 3), (2, 3), (4, 3)},
    {(1, 1), (2, 1), (4, 1), (1, 4), (2, 4), (4, 4)},
    {(1, 2), (2, 2), (4, 2), (1, 5), (2, 5), (4, 5)}]

/-- Pure-kernel witness of the paper's Python box: five congruent copies of a
non-rectangular disconnected 6-cell set tile `R 5 6` with the four corner cells
in four distinct tiles. -/
theorem disconnected_five_copy_witness :
    ¬ EdgeConnected discProto ∧
    ¬ IsRectangular discProto ∧
    IsTiling discProto 5 6 discTiles ∧
    CornersInDistinctTiles 5 6 discTiles := by
  refine ⟨?_, ?_, ⟨fun i => ?_, fun i j hij => ?_, ?_⟩, ?_⟩
  · intro hconn
    have h0 : ((0, 0) : Cell) ∈ discProto := by decide
    have h3 : ((3, 0) : Cell) ∈ discProto := by decide
    obtain ⟨y, hy⟩ := hconn.exists_in_col h0 h3 (x := 1) (by omega) (by omega)
    simp [discProto] at hy
  · intro hrect
    have hmem : ((1, 0) : Cell) ∈ boundingBox discProto := by decide
    rw [← show discProto = boundingBox discProto from hrect] at hmem
    revert hmem; decide
  · fin_cases i
    · exact Congruent.refl discProto
    · exact ⟨⟨false, false, true, (0, 5)⟩, by decide⟩
    · exact ⟨⟨true, false, false, (1, 0)⟩, by decide⟩
    · exact ⟨⟨true, false, false, (1, 1)⟩, by decide⟩
    · exact ⟨⟨true, false, false, (1, 2)⟩, by decide⟩
  · fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> decide
  · decide
  · unfold CornersInDistinctTiles
    decide

end PolyominoOddOrder
