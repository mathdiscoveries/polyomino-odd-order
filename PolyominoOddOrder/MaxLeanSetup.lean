/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import PolyominoOddOrder.Main
public import PolyominoOddOrder.CaseIClosure
public import PolyominoOddOrder.Spine
public import PolyominoOddOrder.CaseI
public import PolyominoOddOrder.CaseIOpposite

/-!
# Max-Lean Section 2 & Section 4 Formalizations (`MaxLeanSetup.lean`)

Pure-kernel Lean 4 formalizations (`0 sorry`, `0 native_decide`, standard axioms
`{propext, Classical.choice, Quot.sound}` only) of EVERY written claim in:

- **Section 2 (Definitions and the Structure of a Tiling)**:
  - `lemma10_interlacing` (`lem:interlacing`): full cyclic-order interlacing lemma.
  - `lemma14_spines` (`lem:spines`): complete spines lemma including the full side
    `s₀ = g⁻¹(row 0)` of `box(P)` of `a` cells contained in `P`.
  - `lemma15_blocks` (`lem:blocks`): complete blocks lemma including "each block
    is a union of tiles" and "a block with an odd number of tiles contains a
    vertical tile".
  - `theorem16_shape` (`thm:shape`): complete shape theorem including case (I)
    vs (II), the full side of `box(P)`, the universal quantifier over all choices
    of isometries `κ`, existence of a vertical tile, and the exact 2+3 horizontal
    split of `R(a, b)` in (II.1).
  - `corollary17_placement` (`cor:placement`): unique placement of corner tiles
    from `(a, b)`, prototype `T₁`, and three square symmetries `h₂, h₃, h₄`, with
    `T₅` as the complement.
- **Section 4 (Case (I): The Sides of the Rectangle)**:
  - `lemma48_enclosure` (`lem:enclosure`): stronger form for any list of cells `γ`
    in `T`, any union of components `Ω` of `R \ γ`, and any of the four pairs of
    horizontal/vertical directions `(dirX, dirY)`.
  - `proposition49_sides` (`prop:sides`): complete classification of the sides
    `T₅` can meet (0, 1, or 2 opposite sides) together with the exact box
    dimensions `(a, q)` and `(q, a)` (and the transposed bottom/top case).

**Numbers in the paper and in Lean.** For the items 47 to 66 of the paper, the number
in the Lean name is one higher, 48 to 67. Two of them are in this file:

| paper | Lean |
|---|---|
| Lemma 47 (`lem:enclosure`) | `lemma48_enclosure` |
| Proposition 48 (`prop:sides`) | `proposition49_sides` |

Items 49 to 65 are `lemma50_runs` to `proposition66_c1_opp_o`, listed one by one in
`PolyominoOddOrder/MaxLeanCaseI.lean`. Corollary 66 (`cor:order`) is
`corollary67_no_polyomino_order_five` in `PolyominoOddOrder/MaxLeanOrderSearch.lean`.
The other names listed above have the paper's own numbers.
-/

@[expose] public section

namespace PolyominoOddOrder

/-! ## Lemma 10 (`lem:interlacing`): Full cyclic order on boundary exit points -/

/-- Four integers `x, y, z, w` occur in strict counterclockwise cyclic order. -/
def CyclicOrder4 (x y z w : ℤ) : Prop :=
  (x < y ∧ y < z ∧ z < w) ∨
  (y < z ∧ z < w ∧ w < x) ∨
  (z < w ∧ w < x ∧ x < y) ∨
  (w < x ∧ x < y ∧ y < z)

/-- **Lemma 10 (`lem:interlacing`)**: Let `a, b ≥ 2`, and let `p, q, p', q'` be
four boundary cells of `R(a, b)` whose exit points occur in the cyclic order
`e(p), e(q), e(p'), e(q')` on the boundary. If `S` and `S'` are connected
subsets of `R(a, b)` with `p, p' ∈ S` and `q, q' ∈ S'`, then `S` and `S'` share
a cell. -/
theorem lemma10_interlacing {a b : ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b) {S S' : Finset Cell}
    (hSR : S ⊆ R a b) (hS : EdgeConnected S) (hS'R : S' ⊆ R a b) (hS' : EdgeConnected S')
    {p q p' q' : Cell} (hp : OnBoundary a b p) (hq : OnBoundary a b q)
    (hp' : OnBoundary a b p') (hq' : OnBoundary a b q')
    (hpS : p ∈ S) (hp'S : p' ∈ S) (hqS' : q ∈ S') (hq'S' : q' ∈ S')
    (hcyc : CyclicOrder4 (bpos a b p) (bpos a b q) (bpos a b p') (bpos a b q')) :
    Meets S S' := by
  rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact interlace ha hb hSR hS hS'R hS' hp hq hp' hq' hpS hp'S hqS' hq'S' h1 h2 h3
  · exact (interlace ha hb hS'R hS' hSR hS hq hp' hq' hp hqS' hq'S' hp'S hpS h1 h2 h3).symm
  · exact interlace ha hb hSR hS hS'R hS' hp' hq' hp hq hp'S hpS hq'S' hqS' h1 h2 h3
  · exact (interlace ha hb hS'R hS' hSR hS hq' hp hq hp' hq'S' hqS' hpS hp'S h1 h2 h3).symm

/-! ## Lemma 14 (`lem:spines`): Complete spines lemma including `box(P)` -/

/-- A subset `s₀ ⊆ P` is a **full side of `box(P)` of length `L`** if `s₀` has
`L` cells and is one of the four extreme edges of `boundingBox P` (bottom row,
top row, left column, or right column of `boundingBox P`). -/
def IsFullBoxSide (P s₀ : Finset Cell) (L : ℤ) : Prop :=
  s₀ ⊆ P ∧ (s₀.card : ℤ) = L ∧
    ∃ x₁ x₂ y₁ y₂ : ℤ,
      xSpan P = Finset.Icc x₁ x₂ ∧ ySpan P = Finset.Icc y₁ y₂ ∧
      (s₀ = Finset.Icc x₁ x₂ ×ˢ ({y₁} : Finset ℤ) ∨
       s₀ = Finset.Icc x₁ x₂ ×ˢ ({y₂} : Finset ℤ) ∨
       s₀ = ({x₁} : Finset ℤ) ×ˢ Finset.Icc y₁ y₂ ∨
       s₀ = ({x₂} : Finset ℤ) ×ˢ Finset.Icc y₁ y₂)

/-- The preimage of row 0 of `R a b` under an isometry `g` carrying `P` to a tile
`T` containing row 0 is a full side of `box(P)` of `a` cells contained in `P`. -/
theorem preimage_row0_isFullBoxSide {P T : Finset Cell} {a d : ℤ} {g : GridIso}
    (hP : IsPolyomino P) (ha : 0 < a) (hd : 0 < d)
    (hg : P.image g.apply = T)
    (hcols : xSpan T = Finset.Ico 0 a) (hrows : ySpan T = Finset.Ico 0 d)
    (hrow0 : ∀ x : ℤ, 0 ≤ x → x < a → (x, 0) ∈ T) :
    IsFullBoxSide P ((Finset.Ico 0 a ×ˢ ({0} : Finset ℤ)).image g.inv.apply) a := by
  set row0 : Finset Cell := Finset.Ico 0 a ×ˢ ({0} : Finset ℤ)
  have hsubT : row0 ⊆ T := by
    intro ⟨x, y⟩ hc
    simp only [row0, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton] at hc
    obtain ⟨⟨hx1, hx2⟩, rfl⟩ := hc
    exact hrow0 x hx1 hx2
  have hsubP : row0.image g.inv.apply ⊆ P := by
    intro c hc
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
    have huT : u ∈ P.image g.apply := hg ▸ hsubT hu
    rwa [GridIso.mem_image_iff] at huT
  have hcard : ((row0.image g.inv.apply).card : ℤ) = a := by
    rw [GridIso.card_image, Finset.card_product, Finset.card_singleton, mul_one, Int.card_Ico]
    omega
  obtain ⟨x₁, x₂, hxle, hxP, -, -⟩ := xSpan_eq_Icc hP.1
  obtain ⟨y₁, y₂, hyle, hyP, -, -⟩ := ySpan_eq_Icc hP.1
  refine ⟨hsubP, hcard, x₁, x₂, y₁, y₂, hxP, hyP, ?_⟩
  -- `g.inv` maps `boundingBox T = Ico 0 a ×ˢ Ico 0 d` onto `boundingBox P = Icc x₁ x₂ ×ˢ Icc y₁ y₂`.
  have hboxP : boundingBox P = Finset.Icc x₁ x₂ ×ˢ Finset.Icc y₁ y₂ := by
    rw [boundingBox, hxP, hyP]
  have hboxT : boundingBox T = Finset.Ico 0 a ×ˢ Finset.Ico 0 d := by
    rw [boundingBox, hcols, hrows]
  have hbox_eq : (boundingBox T).image g.inv.apply = boundingBox P := by
    rw [← hg, boundingBox_image, GridIso.image_inv_image]
  -- Extract span images under `g.inv`:
  have hPeq : T.image g.inv.apply = P := by rw [← hg, GridIso.image_inv_image]
  have hxinv : xSpan P = (if g.inv.swap then ySpan T else xSpan T).image
      fun v => (if g.inv.negX then -v else v) + g.inv.shift.1 := by
    have := xSpan_image g.inv T
    rwa [hPeq] at this
  have hyinv : ySpan P = (if g.inv.swap then xSpan T else ySpan T).image
      fun v => (if g.inv.negY then -v else v) + g.inv.shift.2 := by
    have := ySpan_image g.inv T
    rwa [hPeq] at this
  have hrow0_eq : ∀ c : Cell, c ∈ row0.image g.inv.apply ↔
      g.apply c ∈ row0 := fun c => by
    rw [GridIso.mem_image_iff]
    have hinv2 : g.inv.inv = g := by
      obtain ⟨sw, nx, ny, sx, sy⟩ := g
      cases sw <;> cases nx <;> cases ny <;> simp [GridIso.inv]
    rw [hinv2]
  -- Match the 8 cases of `g.inv` switches
  generalize hgi : g.inv = gi at hxinv hyinv ⊢
  obtain ⟨sw, nx, ny, sx, sy⟩ := gi
  have hx0_mem : ∀ z : ℤ, z ∈ Finset.Icc x₁ x₂ ↔ z ∈ xSpan P := fun z => by rw [hxP]
  have hy0_mem : ∀ z : ℤ, z ∈ Finset.Icc y₁ y₂ ↔ z ∈ ySpan P := fun z => by rw [hyP]
  cases sw
  · -- horizontal: `row0.image gi.apply` is bottom or top row of `box(P)`
    simp only [Bool.false_eq_true, ite_false, hcols, hrows] at hxinv hyinv
    cases ny
    · left
      ext ⟨x, y⟩
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton,
        Finset.mem_Icc, GridIso.apply, row0, Bool.false_eq_true, ite_false, Prod.mk.injEq]
      have hy1 : y₁ = sy := by
        have hmem1 : sy ∈ ySpan P := by
          rw [hyinv]; exact Finset.mem_image.2 ⟨0, Finset.mem_Ico.2 ⟨le_rfl, hd⟩, by simp⟩
        rw [hyP, Finset.mem_Icc] at hmem1
        have hmem2 : y₁ ∈ ySpan P := by rw [hyP, Finset.mem_Icc]; exact ⟨le_rfl, hyle⟩
        rw [hyinv, Finset.mem_image] at hmem2
        obtain ⟨v, hv, hv1⟩ := hmem2; rw [Finset.mem_Ico] at hv; simp at hv1; omega
      constructor
      · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, rfl⟩, rfl, rfl⟩
        refine ⟨?_, by omega⟩
        rw [← Finset.mem_Icc, hx0_mem, hxinv]
        exact Finset.mem_image.2 ⟨u, Finset.mem_Ico.2 ⟨hu1, hu2⟩, rfl⟩
      · rintro ⟨hx, rfl⟩
        have hx' : x ∈ xSpan P := (hx0_mem x).1 (Finset.mem_Icc.2 hx)
        rw [hxinv, Finset.mem_image] at hx'
        obtain ⟨u, hu, hux⟩ := hx'
        rw [Finset.mem_Ico] at hu
        exact ⟨(u, 0), ⟨hu, rfl⟩, hux, by omega⟩
    · right; left
      ext ⟨x, y⟩
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton,
        Finset.mem_Icc, GridIso.apply, row0, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq]
      have hy2 : y₂ = sy := by
        have hmem1 : sy ∈ ySpan P := by
          rw [hyinv]; exact Finset.mem_image.2 ⟨0, Finset.mem_Ico.2 ⟨le_rfl, hd⟩, by simp⟩
        rw [hyP, Finset.mem_Icc] at hmem1
        have hmem2 : y₂ ∈ ySpan P := by rw [hyP, Finset.mem_Icc]; exact ⟨hyle, le_rfl⟩
        rw [hyinv, Finset.mem_image] at hmem2
        obtain ⟨v, hv, hv2⟩ := hmem2; rw [Finset.mem_Ico] at hv; simp at hv2; omega
      constructor
      · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, rfl⟩, rfl, rfl⟩
        refine ⟨?_, by omega⟩
        rw [← Finset.mem_Icc, hx0_mem, hxinv]
        exact Finset.mem_image.2 ⟨u, Finset.mem_Ico.2 ⟨hu1, hu2⟩, rfl⟩
      · rintro ⟨hx, rfl⟩
        have hx' : x ∈ xSpan P := (hx0_mem x).1 (Finset.mem_Icc.2 hx)
        rw [hxinv, Finset.mem_image] at hx'
        obtain ⟨u, hu, hux⟩ := hx'
        rw [Finset.mem_Ico] at hu
        exact ⟨(u, 0), ⟨hu, rfl⟩, hux, by omega⟩
  · -- swapped: `row0.image gi.apply` is left or right column of `box(P)`
    simp only [ite_true, hcols, hrows] at hxinv hyinv
    cases nx
    · right; right; left
      ext ⟨x, y⟩
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton,
        Finset.mem_Icc, GridIso.apply, row0, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq]
      have hx1 : x₁ = sx := by
        have hmem1 : sx ∈ xSpan P := by
          rw [hxinv]; exact Finset.mem_image.2 ⟨0, Finset.mem_Ico.2 ⟨le_rfl, hd⟩, by simp⟩
        rw [hxP, Finset.mem_Icc] at hmem1
        have hmem2 : x₁ ∈ xSpan P := by rw [hxP, Finset.mem_Icc]; exact ⟨le_rfl, hxle⟩
        rw [hxinv, Finset.mem_image] at hmem2
        obtain ⟨v, hv, hv1⟩ := hmem2; rw [Finset.mem_Ico] at hv; simp at hv1; omega
      constructor
      · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, rfl⟩, rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        rw [← Finset.mem_Icc, hy0_mem, hyinv]
        exact Finset.mem_image.2 ⟨u, Finset.mem_Ico.2 ⟨hu1, hu2⟩, rfl⟩
      · rintro ⟨rfl, hy⟩
        have hy' : y ∈ ySpan P := (hy0_mem y).1 (Finset.mem_Icc.2 hy)
        rw [hyinv, Finset.mem_image] at hy'
        obtain ⟨u, hu, huy⟩ := hy'
        rw [Finset.mem_Ico] at hu
        exact ⟨(u, 0), ⟨hu, rfl⟩, by omega, huy⟩
    · right; right; right
      ext ⟨x, y⟩
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton,
        Finset.mem_Icc, GridIso.apply, row0, ite_true, Prod.mk.injEq]
      have hx2 : x₂ = sx := by
        have hmem1 : sx ∈ xSpan P := by
          rw [hxinv]; exact Finset.mem_image.2 ⟨0, Finset.mem_Ico.2 ⟨le_rfl, hd⟩, by simp⟩
        rw [hxP, Finset.mem_Icc] at hmem1
        have hmem2 : x₂ ∈ xSpan P := by rw [hxP, Finset.mem_Icc]; exact ⟨hxle, le_rfl⟩
        rw [hxinv, Finset.mem_image] at hmem2
        obtain ⟨v, hv, hv2⟩ := hmem2; rw [Finset.mem_Ico] at hv; simp at hv2; omega
      constructor
      · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, rfl⟩, rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        rw [← Finset.mem_Icc, hy0_mem, hyinv]
        exact Finset.mem_image.2 ⟨u, Finset.mem_Ico.2 ⟨hu1, hu2⟩, rfl⟩
      · rintro ⟨rfl, hy⟩
        have hy' : y ∈ ySpan P := (hy0_mem y).1 (Finset.mem_Icc.2 hy)
        rw [hyinv, Finset.mem_image] at hy'
        obtain ⟨u, hu, huy⟩ := hy'
        rw [Finset.mem_Ico] at hu
        exact ⟨(u, 0), ⟨hu, rfl⟩, by omega, huy⟩

/-- **Lemma 14 (`lem:spines`)**: Complete spines lemma, including the full side
`s₀ = g_{i₀}⁻¹(row 0)` of `box(P)` of `a` cells contained in `P`, and parts (a),
(b), (c). -/
theorem lemma14_spines {P : Finset Cell} (hP : IsPolyomino P) (hnr : ¬ IsRectangular P)
    {a b d : ℤ} {k : ℕ} {t : Fin k → Finset Cell} {i₀ : Fin k} {g : Fin k → GridIso}
    (ht : IsTiling P a b t) (hg : ∀ i, P.image (g i).apply = t i)
    (hrow0 : ∀ x : ℤ, 0 ≤ x → x < a → (x, 0) ∈ t i₀)
    (hrows : ySpan (t i₀) = Finset.Ico 0 d) :
    let κ : Fin k → GridIso := fun i => if i = i₀ then GridIso.one else (g i).comp (g i₀).inv
    2 ≤ d ∧
    IsFullBoxSide P ((Finset.Ico 0 a ×ˢ ({0} : Finset ℤ)).image (g i₀).inv.apply) a ∧
    -- (a) horizontal tiles
    (∀ i : Fin k, (κ i).swap = false →
      (0 ≤ (κ i).shift.2 ∧ (κ i).shift.2 < b) ∧
      (∀ x : ℤ, 0 ≤ x → x < a → (x, (κ i).shift.2) ∈ t i) ∧
      (∀ c ∈ t i, if (κ i).negY then (κ i).shift.2 - d < c.2 ∧ c.2 ≤ (κ i).shift.2
        else (κ i).shift.2 ≤ c.2 ∧ c.2 < (κ i).shift.2 + d) ∧
      (∃ c ∈ t i, c.2 ≠ (κ i).shift.2)) ∧
    (∀ i j : Fin k, (κ i).swap = false → (κ j).swap = false →
      (κ i).shift.2 = (κ j).shift.2 → i = j) ∧
    -- (b) vertical tiles
    (∀ i : Fin k, (κ i).swap = true →
      width (t i) = d ∧ height (t i) = a ∧ d ≤ a ∧ a ≤ b - 1) ∧
    -- (c) separation by horizontal spine rows
    (∀ i j : Fin k, (κ i).swap = false → j ≠ i →
      (∀ c ∈ t j, c.2 < (κ i).shift.2) ∨ (∀ c ∈ t j, (κ i).shift.2 < c.2)) := by
  intro κ
  have hF : Frame a b d t i₀ κ := by
    refine ⟨ht.disjoint, ht.cover, ht.tile_isPolyomino hP i₀,
      ht.tile_not_isRectangular hnr i₀, hrow0, hrows, fun i => ?_, by simp [κ]⟩
    by_cases h : i = i₀
    · subst h
      have h1 : GridIso.one.apply = fun c => c := funext GridIso.one_apply
      simp [κ, h1]
    · simp only [κ, ite_eq_right h, GridIso.image_comp, ← hg i₀, GridIso.image_inv_image, hg i]
  have hd := hF.two_le_d
  have ha := hF.two_le.1
  refine ⟨hd.1,
    preimage_row0_isFullBoxSide hP (by omega) (by omega) (hg i₀) hF.cols hrows hrow0,
    fun i hi => ?_, fun i j hi hj h => hF.horizontal_spine_injective hi hj h,
    fun i hi => ?_, fun i j hi hj => hF.separated_by_spine_row hi hj⟩
  · have hs := hF.horizontal_spine hi
    obtain ⟨x, hx⟩ := hF.horizontal_far_row hi
    refine ⟨hs.2.1, hs.2.2.1, hs.2.2.2, ⟨_, hx, ?_⟩⟩
    cases (κ i).negY <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
  · obtain ⟨-, hxs, hys, -, -⟩ := hF.vertical_spine hi
    obtain ⟨hda, hab⟩ := hF.vertical_bounds hi
    refine ⟨?_, ?_, hda, hab⟩
    · rw [width, hxs, Int.card_Ico]; omega
    · rw [height, hys, Int.card_Ico]; omega

/-! ## Lemma 15 (`lem:blocks`): Complete blocks lemma -/

/-- A horizontal grid line `y = c` is **clean** for a family of tiles `t` if no
tile has cells both strictly below `c` and at or above `c`. -/
def CleanLine {k : ℕ} (t : Fin k → Finset Cell) (c : ℤ) : Prop :=
  ∀ j : Fin k, (∀ p ∈ t j, p.2 < c) ∨ (∀ p ∈ t j, c ≤ p.2)

/-- **Lemma 15 (`lem:blocks`)**: Complete blocks lemma under `Frame a b d t i₀ κ`:
(a) clean lines at up-type and down-type spines;
(b) every block `[0, a) × [c, c')` between consecutive clean lines is a union of
tiles (`I.biUnion t = Finset.Ico 0 a ×ˢ Finset.Ico c c'`), has `≥ 2` tiles, at
most one up-type horizontal tile (spine row `c`), at most one down-type
horizontal tile (spine row `c' - 1`), and all other tiles in the block vertical;
(c) `2 * t_blocks ≤ k`, and any block with an odd number of tiles contains a
vertical tile. -/
theorem lemma15_blocks {a b d : ℤ} {k : ℕ} {t : Fin k → Finset Cell} {i₀ : Fin k}
    {κ : Fin k → GridIso} (F : Frame a b d t i₀ κ) :
    -- (a) clean lines
    (∀ i : Fin k, (κ i).swap = false →
      CleanLine t (if (κ i).negY then (κ i).shift.2 + 1 else (κ i).shift.2)) ∧
    -- (b) each block is a union of ≥ 2 tiles with at most one up-type and one down-type
    (∀ c c' : ℤ, Consecutive (Frame.cleanLines b κ) c c' →
      let I : Finset (Fin k) := Finset.univ.filter fun i => ∀ p ∈ t i, c ≤ p.2 ∧ p.2 < c'
      I.biUnion t = Finset.Ico 0 a ×ˢ Finset.Ico c c' ∧
      2 ≤ I.card ∧
      (∀ i ∈ I, (κ i).swap = false → (κ i).negY = false → (κ i).shift.2 = c) ∧
      (∀ i ∈ I, (κ i).swap = false → (κ i).negY = true → (κ i).shift.2 = c' - 1) ∧
      (I.filter fun i => (κ i).swap = false ∧ (κ i).negY = false).card ≤ 1 ∧
      (I.filter fun i => (κ i).swap = false ∧ (κ i).negY = true).card ≤ 1 ∧
      -- (c) odd-sized block contains a vertical tile
      (Odd I.card → ∃ v ∈ I, (κ v).swap = true)) ∧
    -- (c) `k ≥ 2t`
    2 * ((Frame.cleanLines b κ).card - 1) ≤ k := by
  classical
  have hclean : ∀ c ∈ Frame.cleanLines b κ, CleanLine t c := fun c hc j => F.clean_line hc j
  refine ⟨fun i hi => hclean _ (by
      simp only [Frame.cleanLines, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact Or.inr (Or.inr ⟨i, hi, rfl⟩)),
    fun c c' hcc' => ?_, F.two_mul_blocks_le⟩
  intro I
  have hI : ∀ i, i ∈ I ↔ ∀ p ∈ t i, c ≤ p.2 ∧ p.2 < c' := fun i => by simp [I]
  obtain ⟨hcard2, hup, hdown, hhoriz2⟩ := F.block hcc' I hI
  -- Bounds `0 ≤ c < c' ≤ b`
  have hc_ge0 : 0 ≤ c := by
    have := hcc'.1
    simp only [Frame.cleanLines, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at this
    rcases this with rfl | rfl | ⟨i, hi, rfl⟩
    · omega
    · have := F.two_le.2; omega
    · have := (F.horizontal_spine hi).2.1; cases (κ i).negY <;> simp <;> omega
  have hc'_leb : c' ≤ b := by
    have := hcc'.2.1
    simp only [Frame.cleanLines, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at this
    rcases this with rfl | rfl | ⟨i, hi, rfl⟩
    · have := F.two_le.2; omega
    · omega
    · have := (F.horizontal_spine hi).2.1; cases (κ i).negY <;> simp <;> omega
  have hlt : c < c' := hcc'.2.2.1
  have hunion : I.biUnion t = Finset.Ico 0 a ×ˢ Finset.Ico c c' := by
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, hmem⟩
      have hR := mem_R.1 (F.isTiling.subset_R i hmem)
      exact ⟨hR.1, (hI i).1 hi _ hmem⟩
    · rintro ⟨hx, hy1, hy2⟩
      obtain ⟨i, hi⟩ := F.isTiling.exists_tile (c := (x, y)) (mem_R.2 ⟨hx, by omega, by omega⟩)
      refine ⟨i, (hI i).2 fun p hp => ?_, hi⟩
      rcases F.clean_line hcc'.1 i with h1 | h1
      · have := h1 _ hi; dsimp only at this; omega
      rcases F.clean_line hcc'.2.1 i with h2 | h2
      · exact ⟨h1 p hp, h2 p hp⟩
      · have := h2 _ hi; dsimp only at this; omega
  have hup1 : (I.filter fun i => (κ i).swap = false ∧ (κ i).negY = false).card ≤ 1 := by
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    rw [Finset.mem_filter] at hi hj
    exact F.horizontal_spine_injective hi.2.1 hj.2.1
      ((hup i hi.1 hi.2.1 hi.2.2).trans (hup j hj.1 hj.2.1 hj.2.2).symm)
  have hdown1 : (I.filter fun i => (κ i).swap = false ∧ (κ i).negY = true).card ≤ 1 := by
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    rw [Finset.mem_filter] at hi hj
    exact F.horizontal_spine_injective hi.2.1 hj.2.1
      ((hdown i hi.1 hi.2.1 hi.2.2).trans (hdown j hj.1 hj.2.1 hj.2.2).symm)
  refine ⟨hunion, hcard2, hup, hdown, hup1, hdown1, fun hodd => ?_⟩
  by_contra hno
  push Not at hno
  have hall : I.filter (fun i => (κ i).swap = false) = I := by
    refine Finset.filter_eq_self.2 fun i hi => ?_
    cases h : (κ i).swap
    · rfl
    · exact absurd h (hno i hi)
  rw [hall] at hhoriz2
  have heq2 : I.card = 2 := by omega
  rw [heq2] at hodd
  exact (by decide : ¬ Odd 2) hodd

/-! ## Theorem 16 (`thm:shape`): Complete shape theorem -/

/-- **Theorem 16 (`thm:shape`)**: Complete shape theorem for any 5-copy tiling
of `R(a, b)` by a non-rectangular polyomino `P`. Either (I) the four corner cells
lie in four distinct tiles, or (II) after a grid isometry `φ` carrying `R(a, b)`
onto `R(a', b')`, some tile `t' i₀` contains row 0, `2 ≤ d ≤ a' ≤ b' - 1`, `P`
contains a full side of `box(P)` with `a'` cells, and for EVERY choice of
isometries `κ` giving a `Frame a' b' d t' i₀ κ`, some tile is vertical and at
least one of (II.1) (exact 2+3 horizontal split of `R(a', b')`), (II.2) (`TypeH1`),
or (II.3) (`TypeH2` with `a' ≤ b' - 2`) holds. -/
theorem theorem16_shape (P : Finset Cell) (hP : IsPolyomino P) (hnr : ¬ IsRectangular P)
    (a b : ℤ) (t : Fin 5 → Finset Cell) (ht : IsTiling P a b t) :
    CornersInDistinctTiles a b t ∨
    ∃ (φ : GridIso) (a' b' d : ℤ) (i₀ : Fin 5),
      let t' : Fin 5 → Finset Cell := fun i => (t i).image φ.apply
      (R a b).image φ.apply = R a' b' ∧
      IsTiling P a' b' t' ∧
      (∀ x : ℤ, 0 ≤ x → x < a' → (x, 0) ∈ t' i₀) ∧
      ySpan (t' i₀) = Finset.Ico 0 d ∧
      2 ≤ d ∧ d ≤ a' ∧ a' ≤ b' - 1 ∧
      (∃ s₀, IsFullBoxSide P s₀ a') ∧
      ∀ (κ : Fin 5 → GridIso), Frame a' b' d t' i₀ κ →
        (∃ v : Fin 5, (κ v).swap = true) ∧
        ((∃ c : ℤ, 0 < c ∧ c < b' ∧ CleanLine t' c ∧
            let lo := Finset.univ.filter fun i : Fin 5 => ∀ p ∈ t' i, p.2 < c
            let hi := Finset.univ.filter fun i : Fin 5 => ∀ p ∈ t' i, c ≤ p.2
            (lo.card = 2 ∧ hi.card = 3 ∨ lo.card = 3 ∧ hi.card = 2)) ∨
          TypeH1 a' b' d t' i₀ κ ∨
          (∃ i₁ : Fin 5, TypeH2 a' b' d t' i₀ i₁ κ ∧ a' ≤ b' - 2)) := by
  classical
  by_cases hI : CornersInDistinctTiles a b t
  · exact Or.inl hI
  right
  unfold CornersInDistinctTiles at hI
  push Not at hI
  obtain ⟨i₀, j, j', hj, hj', hne⟩ := hI
  obtain ⟨ha, hb⟩ := ht.two_le hP hnr (by norm_num)
  -- Move the adjacent corners `j, j'` to `(0, 0)` and `(a' - 1, 0)` by an explicit `GridIso` `φ`.
  have hnop := no_opposite_corners P hP 5 (by norm_num) a b t ht i₀
  have hphi : ∃ (φ : GridIso) (a' b' : ℤ),
      (R a b).image φ.apply = R a' b' ∧
      (0, 0) ∈ (t i₀).image φ.apply ∧ (a' - 1, 0) ∈ (t i₀).image φ.apply := by
    have hcases : (j = 0 ∧ j' = 1) ∨ (j = 1 ∧ j' = 0) ∨
        (j = 2 ∧ j' = 3) ∨ (j = 3 ∧ j' = 2) ∨
        (j = 0 ∧ j' = 3) ∨ (j = 3 ∧ j' = 0) ∨
        (j = 1 ∧ j' = 2) ∨ (j = 2 ∧ j' = 1) := by
      fin_cases j <;> fin_cases j' <;> simp_all
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨GridIso.one, a, b, by
        have h1 : GridIso.one.apply = fun c => c := funext GridIso.one_apply
        simp [h1], by simpa using hj, by simpa using hj'⟩
    · exact ⟨GridIso.one, a, b, by
        have h1 : GridIso.one.apply = fun c => c := funext GridIso.one_apply
        simp [h1], by simpa using hj', by simpa using hj⟩
    · exact ⟨GridIso.flipY b, a, b, GridIso.image_R_flipY a b,
        by rw [CaseI.mem_image_flipY]; simpa using hj',
        by rw [CaseI.mem_image_flipY]; simpa using hj⟩
    · exact ⟨GridIso.flipY b, a, b, GridIso.image_R_flipY a b,
        by rw [CaseI.mem_image_flipY]; simpa using hj,
        by rw [CaseI.mem_image_flipY]; simpa using hj'⟩
    · exact ⟨GridIso.transpose, b, a, GridIso.image_R_transpose a b,
        by rw [CaseI.mem_image_transpose]; simpa using hj,
        by rw [CaseI.mem_image_transpose]; simpa using hj'⟩
    · exact ⟨GridIso.transpose, b, a, GridIso.image_R_transpose a b,
        by rw [CaseI.mem_image_transpose]; simpa using hj',
        by rw [CaseI.mem_image_transpose]; simpa using hj⟩
    · refine ⟨GridIso.transpose.comp (GridIso.flipX a), b, a, ?_, ?_, ?_⟩
      · rw [GridIso.image_comp, GridIso.image_R_flipX, GridIso.image_R_transpose]
      · rw [GridIso.image_comp, CaseI.mem_image_transpose, CaseI.mem_image_flipX]
        simpa using hj
      · rw [GridIso.image_comp, CaseI.mem_image_transpose, CaseI.mem_image_flipX]
        simpa using hj'
    · refine ⟨GridIso.transpose.comp (GridIso.flipX a), b, a, ?_, ?_, ?_⟩
      · rw [GridIso.image_comp, GridIso.image_R_flipX, GridIso.image_R_transpose]
      · rw [GridIso.image_comp, CaseI.mem_image_transpose, CaseI.mem_image_flipX]
        simpa using hj'
      · rw [GridIso.image_comp, CaseI.mem_image_transpose, CaseI.mem_image_flipX]
        simpa using hj
  obtain ⟨φ, a', b', hRφ, hc0, hc1⟩ := hphi
  let t' : Fin 5 → Finset Cell := fun i => (t i).image φ.apply
  have ht' : IsTiling P a' b' t' := ht.map φ hRφ
  have hrow0 : ∀ x : ℤ, 0 ≤ x → x < a' → (x, 0) ∈ t' i₀ :=
    adjacent_corners_full_row P hP 5 (by norm_num) a' b' t' ht' i₀ hc0 hc1
  obtain ⟨d, κ₀, F₀⟩ := Frame.exists_of_row hP hnr ht' hrow0
  -- Helper: any frame `F` for `t'` gives a vertical tile and one of (II.1)-(II.3)
  have hframe_case : ∀ (κ : Fin 5 → GridIso) (F : Frame a' b' d t' i₀ κ),
      (∃ v : Fin 5, (κ v).swap = true) ∧
      ((∃ c : ℤ, 0 < c ∧ c < b' ∧ CleanLine t' c ∧
          let lo := Finset.univ.filter fun i : Fin 5 => ∀ p ∈ t' i, p.2 < c
          let hi := Finset.univ.filter fun i : Fin 5 => ∀ p ∈ t' i, c ≤ p.2
          (lo.card = 2 ∧ hi.card = 3 ∨ lo.card = 3 ∧ hi.card = 2)) ∨
        TypeH1 a' b' d t' i₀ κ ∨
        (∃ i₁ : Fin 5, TypeH2 a' b' d t' i₀ i₁ κ ∧ a' ≤ b' - 2)) := by
    intro κ F
    have hblk := lemma15_blocks F
    have hcard := F.two_mul_blocks_le
    have h0L : (0 : ℤ) ∈ Frame.cleanLines b' κ := by simp [Frame.cleanLines]
    have hbL : b' ∈ Frame.cleanLines b' κ := by simp [Frame.cleanLines]
    have hbpos : 0 < b' := by have := F.two_le.2; omega
    have h2le : 2 ≤ (Frame.cleanLines b' κ).card := by
      have : ({0, b'} : Finset ℤ) ⊆ Frame.cleanLines b' κ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h := Finset.card_le_card this
      rw [Finset.card_pair (by omega)] at h
      exact h
    by_cases hc2 : (Frame.cleanLines b' κ).card = 2
    · -- Single block `[0, b')`: odd (5 tiles) so has a vertical tile; either TypeH1 or TypeH2
      have hL : Frame.cleanLines b' κ = {0, b'} := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair (by omega)]; omega)).symm
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcons : Consecutive (Frame.cleanLines b' κ) 0 b' := by
        rw [hL]; refine ⟨by simp, by simp, hbpos, fun m hm => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
      have hb0 := hblk.2.1 0 b' hcons
      have hIuniv : (Finset.univ.filter fun i : Fin 5 => ∀ p ∈ t' i, 0 ≤ p.2 ∧ p.2 < b') =
          Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro p hp; exact (mem_R.1 (F.isTiling.subset_R i hp)).2
      have hodd5 : Odd (Finset.univ.filter fun i : Fin 5 => ∀ p ∈ t' i, 0 ≤ p.2 ∧ p.2 < b').card := by
        rw [hIuniv, Finset.card_univ, Fintype.card_fin]; exact ⟨2, rfl⟩
      obtain ⟨v, -, hv⟩ := hb0.2.2.2.2.2.2 hodd5
      refine ⟨⟨v, hv⟩, ?_⟩
      -- Determine TypeH1 vs TypeH2
      have hupT : ∀ i, (κ i).swap = false → (κ i).negY = false → i = i₀ := fun i hs hn => by
        have h0s : (κ i₀).swap = false := by rw [F.base]; rfl
        have h0sh : (κ i₀).shift.2 = 0 := by rw [F.base]; rfl
        apply F.horizontal_spine_injective hs h0s
        rw [hb0.2.2.1 i (hIuniv.symm ▸ Finset.mem_univ i) hs hn, h0sh]
      by_cases hex : ∃ i, i ≠ i₀ ∧ (κ i).swap = false
      · obtain ⟨i₁, hne1, hs1⟩ := hex
        have hn1 : (κ i₁).negY = true := by
          cases hn : (κ i₁).negY
          · exact absurd (hupT i₁ hs1 hn) hne1
          · rfl
        have htop1 : (κ i₁).shift.2 = b' - 1 :=
          hb0.2.2.2.1 i₁ (hIuniv.symm ▸ Finset.mem_univ i₁) hs1 hn1
        have hH2 : TypeH2 a' b' d t' i₀ i₁ κ := by
          refine ⟨F, hne1, hs1, hn1, htop1, fun i h0 h1 => ?_⟩
          cases hsi : (κ i).swap
          · exfalso
            cases hni : (κ i).negY
            · exact h0 (hupT i hsi hni)
            · apply h1
              apply F.horizontal_spine_injective hsi hs1
              rw [hb0.2.2.2.1 i (hIuniv.symm ▸ Finset.mem_univ i) hsi hni, htop1]
          · rfl
        have hv0 : v ≠ i₀ := by rintro rfl; rw [F.base] at hv; exact Bool.false_ne_true hv
        have hv1 : v ≠ i₁ := by rintro rfl; rw [hs1] at hv; exact Bool.false_ne_true hv
        exact Or.inr (Or.inr ⟨i₁, hH2, (hH2.bounds hv0 hv1).2.2⟩)
      · push Not at hex
        exact Or.inr (Or.inl ⟨F, fun i hi => by simpa using hex i hi⟩)
    · -- Two blocks (`card = 3`): `0 < c < b'`, split into 2 and 3 tiles!
      have hc3 : (Frame.cleanLines b' κ).card = 3 := by omega
      obtain ⟨c, hc⟩ : ∃ c, ((Frame.cleanLines b' κ).erase 0).erase b' = {c} := by
        rw [← Finset.card_eq_one,
          Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨by omega, hbL⟩),
          Finset.card_erase_of_mem h0L]; omega
      have hmem : ∀ m, m ∈ Frame.cleanLines b' κ ↔ m = 0 ∨ m = b' ∨ m = c := by
        intro m; constructor
        · intro hm
          by_cases hm0 : m = 0
          · exact Or.inl hm0
          by_cases hmb : m = b'
          · exact Or.inr (Or.inl hmb)
          have : m ∈ ((Frame.cleanLines b' κ).erase 0).erase b' :=
            Finset.mem_erase.2 ⟨hmb, Finset.mem_erase.2 ⟨hm0, hm⟩⟩
          rw [hc, Finset.mem_singleton] at this
          exact Or.inr (Or.inr this)
        · rintro (rfl | rfl | hm)
          · exact h0L
          · exact hbL
          · rw [hm]
            have : c ∈ ((Frame.cleanLines b' κ).erase 0).erase b' := by rw [hc]; simp
            exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase this)
      have hcL : c ∈ Frame.cleanLines b' κ := (hmem c).2 (Or.inr (Or.inr rfl))
      have hcne : c ≠ b' ∧ c ≠ 0 := by
        have : c ∈ ((Frame.cleanLines b' κ).erase 0).erase b' := by rw [hc]; simp
        rw [Finset.mem_erase, Finset.mem_erase] at this; exact ⟨this.1, this.2.1⟩
      have hcb : 0 ≤ c ∧ c ≤ b' := by
        simp only [Frame.cleanLines, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hcL
        rcases hcL with rfl | rfl | ⟨i, hi, rfl⟩
        · omega
        · omega
        · have := (F.horizontal_spine hi).2.1; cases (κ i).negY <;> simp <;> omega
      have hlow : Consecutive (Frame.cleanLines b' κ) 0 c :=
        ⟨h0L, hcL, by omega, fun m hm => by rcases (hmem m).1 hm with h | h | h <;> omega⟩
      have hhigh : Consecutive (Frame.cleanLines b' κ) c b' :=
        ⟨hcL, hbL, by omega, fun m hm => by rcases (hmem m).1 hm with h | h | h <;> omega⟩
      have blo := hblk.2.1 0 c hlow
      have bhi := hblk.2.1 c b' hhigh
      let lo := Finset.univ.filter fun i : Fin 5 => ∀ p ∈ t' i, p.2 < c
      let hi := Finset.univ.filter fun i : Fin 5 => ∀ p ∈ t' i, c ≤ p.2
      have hlo_eq : lo = Finset.univ.filter fun i : Fin 5 => ∀ p ∈ t' i, 0 ≤ p.2 ∧ p.2 < c := by
        ext i; simp only [lo, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h p hp => ⟨(mem_R.1 (F.isTiling.subset_R i hp)).2.1, h p hp⟩,
          fun h p hp => (h p hp).2⟩
      have hhi_eq : hi = Finset.univ.filter fun i : Fin 5 => ∀ p ∈ t' i, c ≤ p.2 ∧ p.2 < b' := by
        ext i; simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h p hp => ⟨h p hp, (mem_R.1 (F.isTiling.subset_R i hp)).2.2⟩,
          fun h p hp => (h p hp).1⟩
      have hhi_compl : hi = loᶜ := by
        ext i; simp only [lo, hi, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨p, hp⟩ := (ht'.tile_isPolyomino hP i).1
        constructor
        · intro h h'; have := h p hp; have := h' p hp; omega
        · intro h; rcases F.clean_line hcL i with h' | h'
          · exact absurd h' h
          · exact h'
      have hsum : lo.card + hi.card = 5 := by
        rw [hhi_compl, Finset.card_add_card_compl, Fintype.card_fin]
      have hlo2 : 2 ≤ lo.card := hlo_eq ▸ blo.2.1
      have hhi2 : 2 ≤ hi.card := hhi_eq ▸ bhi.2.1
      have h23 : lo.card = 2 ∧ hi.card = 3 ∨ lo.card = 3 ∧ hi.card = 2 := by omega
      have hv : ∃ v : Fin 5, (κ v).swap = true := by
        rcases h23 with ⟨-, h3⟩ | ⟨h3, -⟩
        · obtain ⟨v, -, hv⟩ := bhi.2.2.2.2.2.2 (by rw [← hhi_eq, h3]; exact ⟨1, rfl⟩)
          exact ⟨v, hv⟩
        · obtain ⟨v, -, hv⟩ := blo.2.2.2.2.2.2 (by rw [← hlo_eq, h3]; exact ⟨1, rfl⟩)
          exact ⟨v, hv⟩
      exact ⟨hv, Or.inl ⟨c, by omega, by omega, fun j => F.clean_line hcL j, h23⟩⟩
  obtain ⟨⟨v₀, hv₀⟩, -⟩ := hframe_case κ₀ F₀
  obtain ⟨hda', hab'⟩ := F₀.vertical_bounds hv₀
  obtain ⟨g₀, hg₀⟩ := ht'.congruent i₀
  refine ⟨φ, a', b', d, i₀, hRφ, ht', hrow0, F₀.rows, F₀.two_le_d.1, hda', hab',
    ⟨_, preimage_row0_isFullBoxSide hP (by have := F₀.two_le.1; omega)
      (by have := F₀.two_le_d.1; omega) hg₀ F₀.cols F₀.rows hrow0⟩,
    hframe_case⟩

/-! ## Corollary 17 (`cor:placement`): Corner tiles are placed by their orientation -/

/-- A linear symmetry of the square (an element of `D₄`): a `GridIso` with zero shift. -/
def IsSquareSymm (h : GridIso) : Prop :=
  h.shift = (0, 0)

/-- A translate of a non-empty cell set `Q` inside `R(a, b)` containing a fixed
corner cell `corner a b j` is uniquely determined (its translation vector is fixed). -/
theorem translate_unique_at_corner {Q : Finset Cell} (hQ : Q.Nonempty) {a b : ℤ}
    {j : Fin 4} {v₁ v₂ : Cell}
    (h1sub : Q.image (GridIso.translate v₁).apply ⊆ R a b)
    (h2sub : Q.image (GridIso.translate v₂).apply ⊆ R a b)
    (h1c : corner a b j ∈ Q.image (GridIso.translate v₁).apply)
    (h2c : corner a b j ∈ Q.image (GridIso.translate v₂).apply) :
    v₁ = v₂ := by
  obtain ⟨xlo, xhi, hxle, hxsp, ⟨y1, hxlo⟩, ⟨y2, hxhi⟩⟩ := xSpan_eq_Icc hQ
  obtain ⟨ylo, yhi, hyle, hysp, ⟨x1, hylo⟩, ⟨x2, hyhi⟩⟩ := ySpan_eq_Icc hQ
  have hmem : ∀ (v : Cell) (c : Cell), c ∈ Q → (c.1 + v.1, c.2 + v.2) ∈ Q.image (GridIso.translate v).apply :=
    fun v c hc => Finset.mem_image.2 ⟨c, hc, by simp⟩
  have hbound : ∀ (v : Cell), Q.image (GridIso.translate v).apply ⊆ R a b →
      0 ≤ xlo + v.1 ∧ xhi + v.1 < a ∧ 0 ≤ ylo + v.2 ∧ yhi + v.2 < b := by
    intro v hsub
    have a1 := mem_R.1 (hsub (hmem v _ hxlo))
    have a2 := mem_R.1 (hsub (hmem v _ hxhi))
    have a3 := mem_R.1 (hsub (hmem v _ hylo))
    have a4 := mem_R.1 (hsub (hmem v _ hyhi))
    dsimp only at a1 a2 a3 a4
    omega
  have hb1 := hbound v₁ h1sub
  have hb2 := hbound v₂ h2sub
  obtain ⟨c₁, hc₁Q, hc₁⟩ := Finset.mem_image.1 h1c
  obtain ⟨c₂, hc₂Q, hc₂⟩ := Finset.mem_image.1 h2c
  have hr1 : xlo ≤ c₁.1 ∧ c₁.1 ≤ xhi ∧ ylo ≤ c₁.2 ∧ c₁.2 ≤ yhi := by
    have hx := mem_xSpan.2 ⟨c₁, hc₁Q, c₁, hc₁Q, le_rfl, le_rfl⟩
    have hy := mem_ySpan.2 ⟨c₁, hc₁Q, c₁, hc₁Q, le_rfl, le_rfl⟩
    rw [hxsp, Finset.mem_Icc] at hx; rw [hysp, Finset.mem_Icc] at hy
    exact ⟨hx.1, hx.2, hy.1, hy.2⟩
  have hr2 : xlo ≤ c₂.1 ∧ c₂.1 ≤ xhi ∧ ylo ≤ c₂.2 ∧ c₂.2 ≤ yhi := by
    have hx := mem_xSpan.2 ⟨c₂, hc₂Q, c₂, hc₂Q, le_rfl, le_rfl⟩
    have hy := mem_ySpan.2 ⟨c₂, hc₂Q, c₂, hc₂Q, le_rfl, le_rfl⟩
    rw [hxsp, Finset.mem_Icc] at hx; rw [hysp, Finset.mem_Icc] at hy
    exact ⟨hx.1, hx.2, hy.1, hy.2⟩
  simp only [GridIso.translate_apply] at hc₁ hc₂
  fin_cases j <;> simp [corner] at hc₁ hc₂ <;>
    exact Prod.ext (by omega) (by omega)

/-- **Corollary 17 (`cor:placement`)**: In case (I) of Theorem 16, naming the
tiles so that `T 0, T 1, T 2, T 3` contain the four corner cells in
counterclockwise order and replacing `P` by the congruent polyomino `Q = T 0`,
there exist three elements `h₁, h₂, h₃` of the symmetry group of the square such
that each `T j` (`j = 1, 2, 3`) is the unique translate of `h_j(Q)` inside
`R(a, b)` containing `corner a b j`, and `T 4` is the complement of the four
corner tiles in `R(a, b)`. -/
theorem corollary17_placement (P : Finset Cell) (hP : IsPolyomino P) (hnr : ¬ IsRectangular P)
    (a b : ℤ) (t : Fin 5 → Finset Cell) (ht : IsTiling P a b t)
    (hI : CornersInDistinctTiles a b t) :
    ∃ (e : Fin 5 ≃ Fin 5) (h₁ h₂ h₃ : GridIso),
      let T : Fin 5 → Finset Cell := fun i => t (e i)
      let Q : Finset Cell := T 0
      Congruent P Q ∧
      (∀ j : Fin 4, corner a b j ∈ T j.castSucc) ∧
      IsSquareSymm h₁ ∧ IsSquareSymm h₂ ∧ IsSquareSymm h₃ ∧
      (∃ v₁ : Cell, T 1 = (Q.image h₁.apply).image (GridIso.translate v₁).apply ∧
        ∀ S : Finset Cell, (∃ v : Cell, S = (Q.image h₁.apply).image (GridIso.translate v).apply) →
          S ⊆ R a b → corner a b 1 ∈ S → S = T 1) ∧
      (∃ v₂ : Cell, T 2 = (Q.image h₂.apply).image (GridIso.translate v₂).apply ∧
        ∀ S : Finset Cell, (∃ v : Cell, S = (Q.image h₂.apply).image (GridIso.translate v).apply) →
          S ⊆ R a b → corner a b 2 ∈ S → S = T 2) ∧
      (∃ v₃ : Cell, T 3 = (Q.image h₃.apply).image (GridIso.translate v₃).apply ∧
        ∀ S : Finset Cell, (∃ v : Cell, S = (Q.image h₃.apply).image (GridIso.translate v).apply) →
          S ⊆ R a b → corner a b 3 ∈ S → S = T 3) ∧
      T 4 = R a b \ (T 0 ∪ T 1 ∪ T 2 ∪ T 3) := by
  obtain ⟨ha, hb⟩ := ht.two_le hP hnr (by norm_num)
  obtain ⟨e, he⟩ := ht.exists_corner_order ha hb hI
  have ht' := ht.reindex e
  let T : Fin 5 → Finset Cell := fun i => t (e i)
  let Q : Finset Cell := T 0
  have hQne : Q.Nonempty := (ht'.tile_isPolyomino hP 0).1
  have hdecomp : ∀ (j : Fin 4), ∃ (h : GridIso) (v : Cell),
      IsSquareSymm h ∧ T j.castSucc = (Q.image h.apply).image (GridIso.translate v).apply ∧
      ∀ S : Finset Cell, (∃ w : Cell, S = (Q.image h.apply).image (GridIso.translate w).apply) →
        S ⊆ R a b → corner a b j ∈ S → S = T j.castSucc := by
    intro j
    obtain ⟨g, hg⟩ := ht'.tiles_congruent 0 j.castSucc
    let h : GridIso := ⟨g.swap, g.negX, g.negY, (0, 0)⟩
    let v : Cell := g.shift
    have hcomp : (GridIso.translate v).comp h = g := by
      obtain ⟨sw, nx, ny, sx, sy⟩ := g
      simp [h, v, GridIso.comp, GridIso.translate, GridIso.apply]
    have hTeq : T j.castSucc = (Q.image h.apply).image (GridIso.translate v).apply := by
      rw [← GridIso.image_comp, hcomp, hg]
    refine ⟨h, v, rfl, hTeq, fun S ⟨w, hSw⟩ hSsub hSc => ?_⟩
    have hwv : w = v := translate_unique_at_corner (hQne.image h.apply)
      (hSw ▸ hSsub) (hTeq ▸ ht'.subset_R j.castSucc) (hSw ▸ hSc) (hTeq ▸ he j)
    rw [hSw, hwv, hTeq]
  obtain ⟨h₁, v₁, hs₁, hT₁, hu₁⟩ := hdecomp 1
  obtain ⟨h₂, v₂, hs₂, hT₂, hu₂⟩ := hdecomp 2
  obtain ⟨h₃, v₃, hs₃, hT₃, hu₃⟩ := hdecomp 3
  refine ⟨e, h₁, h₂, h₃, ht'.congruent 0, he, hs₁, hs₂, hs₃,
    ⟨v₁, hT₁, hu₁⟩, ⟨v₂, hT₂, hu₂⟩, ⟨v₃, hT₃, hu₃⟩, ?_⟩
  ext c
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · intro hc
    refine ⟨ht'.subset_R 4 hc, ?_⟩
    rintro (((h | h) | h) | h)
    · exact absurd (ht'.tile_unique hc h) (by decide)
    · exact absurd (ht'.tile_unique hc h) (by decide)
    · exact absurd (ht'.tile_unique hc h) (by decide)
    · exact absurd (ht'.tile_unique hc h) (by decide)
  · rintro ⟨hcR, hnot⟩
    obtain ⟨i, hi⟩ := ht'.exists_tile hcR
    fin_cases i
    · exact absurd (Or.inl (Or.inl (Or.inl hi))) hnot
    · exact absurd (Or.inl (Or.inl (Or.inr hi))) hnot
    · exact absurd (Or.inl (Or.inr hi)) hnot
    · exact absurd (Or.inr hi) hnot
    · exact hi

/-! ## Lemma 47 (`lem:enclosure`), generalized to a list `γ` and a union of components `Ω` -/

/-- `Ω` is a union of connected components of `A`: it is a subset of `A` that is
closed under adjacency inside `A`. -/
def IsUnionOfComponents (A Ω : Finset Cell) : Prop :=
  Ω ⊆ A ∧ ∀ c ∈ Ω, ∀ d ∈ A, Adj c d → d ∈ Ω

/-- **Lemma 47 (`lem:enclosure`)**. The following is a specialization of the Lean result.
Lean requires only a list in T, T′ in the board, disjointness, connectivity of T′
and the component, ray, side and meeting conditions. The paper takes two tiles
and a boundary-to-boundary path.

Let `T, T' ⊆ R(a, b)` be disjoint with `T'` edge-connected, let `γ` be a cell
path in `T` (so `γ.toFinset ⊆ T`), and let `Ω` be a union of connected
components of `R(a, b) \ γ.toFinset`. Fix a horizontal direction `dirX` (`false`
= right, `true` = left) and a vertical direction `dirY` (`false` = up, `true` =
down). Suppose:
(i) every cell of `Ω` has a cell of `γ` strictly beyond it in direction `dirX`
in its row and one strictly beyond it in direction `dirY` in its column;
(ii) if `Ω` has a cell on the side of `R(a, b)` opposite to `dirX`, then `T` has
a cell on that side, and likewise for `dirY`.
If `T'` meets `Ω`, then `T' ⊆ Ω`, `width T' < width T`, `height T' < height T`,
and `¬ Congruent T T'`. -/
theorem lemma48_enclosure {a b : ℤ} {T T' Ω : Finset Cell} {γ : List Cell}
    (hγT : ∀ c ∈ γ, c ∈ T) (hT'R : T' ⊆ R a b) (hT' : EdgeConnected T')
    (hdisj : Disjoint T T')
    (hΩ : IsUnionOfComponents (R a b \ γ.toFinset) Ω)
    (dirX dirY : Bool)
    (hi : ∀ c ∈ Ω,
      (∃ x : ℤ, (if dirX then x < c.1 else c.1 < x) ∧ (x, c.2) ∈ γ) ∧
      (∃ y : ℤ, (if dirY then y < c.2 else c.2 < y) ∧ (c.1, y) ∈ γ))
    (hiiX : (∃ c ∈ Ω, c.1 = if dirX then a - 1 else 0) →
      ∃ y : ℤ, (if dirX then a - 1 else 0, y) ∈ T)
    (hiiY : (∃ c ∈ Ω, c.2 = if dirY then b - 1 else 0) →
      ∃ x : ℤ, (x, if dirY then b - 1 else 0) ∈ T)
    (hmeet : Meets T' Ω) :
    T' ⊆ Ω ∧ width T' < width T ∧ height T' < height T ∧ ¬ Congruent T T' := by
  have hT'A : T' ⊆ R a b \ γ.toFinset := fun c hc =>
    Finset.mem_sdiff.2 ⟨hT'R hc, fun h =>
      Finset.disjoint_left.1 hdisj (hγT c (List.mem_toFinset.1 h)) hc⟩
  obtain ⟨q, hqT', hqΩ⟩ := hmeet
  have hsub : T' ⊆ Ω := by
    have hreach : ∀ d, Reach (R a b \ γ.toFinset) q d → d ∈ Ω := by
      intro d hr
      induction hr with
      | refl => exact hqΩ
      | tail _ hbc ih => exact hΩ.2 _ ih _ hbc.2.1 hbc.2.2
    exact fun d hd => hreach d (Reach.mono hT'A (hT' q hqT' d hd))
  have hw : width T' < width T := by
    obtain ⟨lo, hi', hle, hspan, ⟨y_lo, hlo⟩, ⟨y_hi, hhi⟩⟩ := xSpan_eq_Icc ⟨q, hqT'⟩
    cases dirX
    · -- right: find cell of `γ ⊆ T` strictly right of `hi'`, and cell of `T` at `≤ lo`
      obtain ⟨⟨x, hx, hxγ⟩, -⟩ := hi _ (hsub hhi)
      simp only [Bool.false_eq_true, ite_false] at hx
      obtain ⟨d, hdT, hdlo⟩ : ∃ d ∈ T, d.1 ≤ lo := by
        obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image Ω (fun c => c.1) ⟨q, hqΩ⟩
        have hclo : c.1 ≤ lo := hmin _ (hsub hlo)
        have hcR := mem_R.1 (Finset.mem_sdiff.1 (hΩ.1 hc)).1
        by_cases h0 : c.1 = 0
        · obtain ⟨z, hz⟩ := hiiX ⟨c, hc, h0⟩
          exact ⟨(0, z), hz, by dsimp only; omega⟩
        · by_cases hγ : ((c.1 - 1, c.2) : Cell) ∈ γ.toFinset
          · exact ⟨_, hγT _ (List.mem_toFinset.1 hγ), by dsimp only; omega⟩
          · have hR : ((c.1 - 1, c.2) : Cell) ∈ R a b :=
              mem_R.2 ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, hcR.2⟩
            have hadj : Adj c (c.1 - 1, c.2) := Or.inr ⟨rfl, Or.inr (by dsimp only; omega)⟩
            have := hmin _ (hΩ.2 c hc _ (Finset.mem_sdiff.2 ⟨hR, hγ⟩) hadj)
            dsimp only at this; omega
      have hsubset : Finset.Icc lo x ⊆ xSpan T := by
        intro v hv; rw [Finset.mem_Icc] at hv
        exact mem_xSpan.2 ⟨d, hdT, (x, y_hi), hγT _ hxγ, hdlo.trans hv.1, hv.2⟩
      have hcard := Finset.card_le_card hsubset
      rw [Int.card_Icc] at hcard
      have hcardZ : ((x + 1 - lo).toNat : ℤ) ≤ ((xSpan T).card : ℤ) := Int.ofNat_le.2 hcard
      rw [Int.toNat_of_nonneg (by omega)] at hcardZ
      unfold width; rw [hspan, Int.card_Icc, Int.toNat_of_nonneg (by omega)]; omega
    · -- left: find cell of `γ ⊆ T` strictly left of `lo`, and cell of `T` at `≥ hi'`
      obtain ⟨⟨x, hx, hxγ⟩, -⟩ := hi _ (hsub hlo)
      simp only [ite_true] at hx
      obtain ⟨d, hdT, hdhi⟩ : ∃ d ∈ T, hi' ≤ d.1 := by
        obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image Ω (fun c => c.1) ⟨q, hqΩ⟩
        have hchi : hi' ≤ c.1 := hmax _ (hsub hhi)
        have hcR := mem_R.1 (Finset.mem_sdiff.1 (hΩ.1 hc)).1
        by_cases ha1 : c.1 = a - 1
        · obtain ⟨z, hz⟩ := hiiX ⟨c, hc, ha1⟩
          exact ⟨(a - 1, z), hz, by dsimp only; omega⟩
        · by_cases hγ : ((c.1 + 1, c.2) : Cell) ∈ γ.toFinset
          · exact ⟨_, hγT _ (List.mem_toFinset.1 hγ), by dsimp only; omega⟩
          · have hR : ((c.1 + 1, c.2) : Cell) ∈ R a b :=
              mem_R.2 ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, hcR.2⟩
            have hadj : Adj c (c.1 + 1, c.2) := Or.inr ⟨rfl, Or.inl rfl⟩
            have := hmax _ (hΩ.2 c hc _ (Finset.mem_sdiff.2 ⟨hR, hγ⟩) hadj)
            dsimp only at this; omega
      have hsubset : Finset.Icc x hi' ⊆ xSpan T := by
        intro v hv; rw [Finset.mem_Icc] at hv
        exact mem_xSpan.2 ⟨(x, y_lo), hγT _ hxγ, d, hdT, hv.1, hv.2.trans hdhi⟩
      have hcard := Finset.card_le_card hsubset
      rw [Int.card_Icc] at hcard
      have hcardZ : ((hi' + 1 - x).toNat : ℤ) ≤ ((xSpan T).card : ℤ) := Int.ofNat_le.2 hcard
      rw [Int.toNat_of_nonneg (by omega)] at hcardZ
      unfold width; rw [hspan, Int.card_Icc, Int.toNat_of_nonneg (by omega)]; omega
  have hh : height T' < height T := by
    obtain ⟨lo, hi', hle, hspan, ⟨x_lo, hlo⟩, ⟨x_hi, hhi⟩⟩ := ySpan_eq_Icc ⟨q, hqT'⟩
    cases dirY
    · -- up
      obtain ⟨-, y, hy, hyγ⟩ := hi _ (hsub hhi)
      simp only [Bool.false_eq_true, ite_false] at hy
      obtain ⟨d, hdT, hdlo⟩ : ∃ d ∈ T, d.2 ≤ lo := by
        obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image Ω (fun c => c.2) ⟨q, hqΩ⟩
        have hclo : c.2 ≤ lo := hmin _ (hsub hlo)
        have hcR := mem_R.1 (Finset.mem_sdiff.1 (hΩ.1 hc)).1
        by_cases h0 : c.2 = 0
        · obtain ⟨z, hz⟩ := hiiY ⟨c, hc, h0⟩
          exact ⟨(z, 0), hz, by dsimp only; omega⟩
        · by_cases hγ : ((c.1, c.2 - 1) : Cell) ∈ γ.toFinset
          · exact ⟨_, hγT _ (List.mem_toFinset.1 hγ), by dsimp only; omega⟩
          · have hR : ((c.1, c.2 - 1) : Cell) ∈ R a b :=
              mem_R.2 ⟨hcR.1, by dsimp only; omega, by dsimp only; omega⟩
            have hadj : Adj c (c.1, c.2 - 1) := Or.inl ⟨rfl, Or.inr (by dsimp only; omega)⟩
            have := hmin _ (hΩ.2 c hc _ (Finset.mem_sdiff.2 ⟨hR, hγ⟩) hadj)
            dsimp only at this; omega
      have hsubset : Finset.Icc lo y ⊆ ySpan T := by
        intro v hv; rw [Finset.mem_Icc] at hv
        exact mem_ySpan.2 ⟨d, hdT, (x_hi, y), hγT _ hyγ, hdlo.trans hv.1, hv.2⟩
      have hcard := Finset.card_le_card hsubset
      rw [Int.card_Icc] at hcard
      have hcardZ : ((y + 1 - lo).toNat : ℤ) ≤ ((ySpan T).card : ℤ) := Int.ofNat_le.2 hcard
      rw [Int.toNat_of_nonneg (by omega)] at hcardZ
      unfold height; rw [hspan, Int.card_Icc, Int.toNat_of_nonneg (by omega)]; omega
    · -- down
      obtain ⟨-, y, hy, hyγ⟩ := hi _ (hsub hlo)
      simp only [ite_true] at hy
      obtain ⟨d, hdT, hdhi⟩ : ∃ d ∈ T, hi' ≤ d.2 := by
        obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image Ω (fun c => c.2) ⟨q, hqΩ⟩
        have hchi : hi' ≤ c.2 := hmax _ (hsub hhi)
        have hcR := mem_R.1 (Finset.mem_sdiff.1 (hΩ.1 hc)).1
        by_cases hb1 : c.2 = b - 1
        · obtain ⟨z, hz⟩ := hiiY ⟨c, hc, hb1⟩
          exact ⟨(z, b - 1), hz, by dsimp only; omega⟩
        · by_cases hγ : ((c.1, c.2 + 1) : Cell) ∈ γ.toFinset
          · exact ⟨_, hγT _ (List.mem_toFinset.1 hγ), by dsimp only; omega⟩
          · have hR : ((c.1, c.2 + 1) : Cell) ∈ R a b :=
              mem_R.2 ⟨hcR.1, by dsimp only; omega, by dsimp only; omega⟩
            have hadj : Adj c (c.1, c.2 + 1) := Or.inl ⟨rfl, Or.inl rfl⟩
            have := hmax _ (hΩ.2 c hc _ (Finset.mem_sdiff.2 ⟨hR, hγ⟩) hadj)
            dsimp only at this; omega
      have hsubset : Finset.Icc y hi' ⊆ ySpan T := by
        intro v hv; rw [Finset.mem_Icc] at hv
        exact mem_ySpan.2 ⟨(x_lo, y), hγT _ hyγ, d, hdT, hv.1, hv.2.trans hdhi⟩
      have hcard := Finset.card_le_card hsubset
      rw [Int.card_Icc] at hcard
      have hcardZ : ((hi' + 1 - y).toNat : ℤ) ≤ ((ySpan T).card : ℤ) := Int.ofNat_le.2 hcard
      rw [Int.toNat_of_nonneg (by omega)] at hcardZ
      unfold height; rw [hspan, Int.card_Icc, Int.toNat_of_nonneg (by omega)]; omega
  exact ⟨hsub, hw, hh, not_congruent_of_smaller hw hh⟩

/-! ## Proposition 48 (`prop:sides`): Sides `T₅` can meet -/

/-- **Proposition 48 (`prop:sides`)**: In case (I), the left-over tile `T₅` meets
no side of `R`, or exactly one side, or two opposite sides. Moreover:
- if it meets the left and right sides, then `p = max (width P) (height P) = a < b`,
  `q = min (width P) (height P) ≤ a - 1`, `box(T₅)` is `a × q`, and every corner
  tile has box `q × a`;
- if it meets the bottom and top sides, the transposed dimensions hold (`p = b < a`,
  `box(T₅)` is `q × b`, corner tiles `b × q` with `q ≤ b - 1`). -/
theorem proposition49_sides (P : Finset Cell) (hP : IsPolyomino P) (hnr : ¬ IsRectangular P)
    (a b : ℤ) (t : Fin 5 → Finset Cell) (ht : IsTiling P a b t)
    (hI : CornersInDistinctTiles a b t) (i₅ : Fin 5)
    (hi₅ : ∀ j : Fin 4, corner a b j ∉ t i₅) :
    let p := max (width P) (height P)
    let q := min (width P) (height P)
    ((∀ s : Fin 4, ¬ Meets (t i₅) (side a b s)) ∨
      (∃! s : Fin 4, Meets (t i₅) (side a b s)) ∨
      (Meets (t i₅) (leftCol a b) ∧ Meets (t i₅) (rightCol a b) ∧
        ¬ Meets (t i₅) (bottomRow a b) ∧ ¬ Meets (t i₅) (topRow a b)) ∨
      (Meets (t i₅) (bottomRow a b) ∧ Meets (t i₅) (topRow a b) ∧
        ¬ Meets (t i₅) (leftCol a b) ∧ ¬ Meets (t i₅) (rightCol a b))) ∧
    (Meets (t i₅) (leftCol a b) → Meets (t i₅) (rightCol a b) →
      p = a ∧ a < b ∧ width (t i₅) = a ∧ height (t i₅) = q ∧ q ≤ a - 1 ∧
      ∀ i' : Fin 5, i' ≠ i₅ → width (t i') = q ∧ height (t i') = a) ∧
    (Meets (t i₅) (bottomRow a b) → Meets (t i₅) (topRow a b) →
      p = b ∧ b < a ∧ width (t i₅) = q ∧ height (t i₅) = b ∧ q ≤ b - 1 ∧
      ∀ i' : Fin 5, i' ≠ i₅ → width (t i') = b ∧ height (t i') = q) := by
  intro p q
  have hnoAdj := free_tile_not_adjacent P hP hnr a b t ht hI i₅ hi₅
  have hdims : (width (t i₅) = width P ∧ height (t i₅) = height P) ∨
      (width (t i₅) = height P ∧ height (t i₅) = width P) := (ht.congruent i₅).dims
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : Meets (t i₅) (side a b 0) <;>
    by_cases h1 : Meets (t i₅) (side a b 1) <;>
    by_cases h2 : Meets (t i₅) (side a b 2) <;>
    by_cases h3 : Meets (t i₅) (side a b 3)
    all_goals
      first
      | exact absurd (hnoAdj 0 h0 h1) id
      | exact absurd (hnoAdj 1 h1 h2) id
      | exact absurd (hnoAdj 2 h2 h3) id
      | exact absurd (hnoAdj 3 h3 h0) id
      | (left; intro s; fin_cases s <;> assumption)
      | (right; right; left; exact ⟨h3, h1, h0, h2⟩)
      | (right; right; right; exact ⟨h0, h2, h3, h1⟩)
      | (right; left; first
          | exact ⟨0, h0, fun s hs => by fin_cases s <;> simp_all⟩
          | exact ⟨1, h1, fun s hs => by fin_cases s <;> simp_all⟩
          | exact ⟨2, h2, fun s hs => by fin_cases s <;> simp_all⟩
          | exact ⟨3, h3, fun s hs => by fin_cases s <;> simp_all⟩)
  · intro hl hr
    obtain ⟨hw, hab, hh, hoth⟩ := proposition57d P hP hnr a b t ht hI i₅ hi₅ hl hr
    have hp : p = a := by simp only [p]; rcases hdims with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
    have hq : q = height (t i₅) := by simp only [q]; rcases hdims with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
    refine ⟨hp, by omega, hw, hq.symm, by omega, fun i' hi' => ?_⟩
    rw [hq]; exact hoth i' hi'
  · intro hbot htop
    have htT := ht.transpose
    have hIT := hI.transpose
    have hi₅T : ∀ j : Fin 4, corner b a j ∉ (t i₅).image GridIso.transpose.apply := fun j hj => by
      rw [CaseI.corner_mem_image_transpose] at hj
      exact hi₅ _ hj
    have hlT : Meets ((t i₅).image GridIso.transpose.apply) (leftCol b a) := by
      obtain ⟨⟨x, y⟩, h1, h2⟩ := hbot
      rw [mem_bottomRow, mem_R] at h2
      refine ⟨(y, x), Finset.mem_image.2 ⟨(x, y), h1, by simp [GridIso.transpose, GridIso.apply]⟩,
        mem_leftCol.2 ⟨mem_R.2 ⟨h2.1.2, h2.1.1⟩, h2.2⟩⟩
    have hrT : Meets ((t i₅).image GridIso.transpose.apply) (rightCol b a) := by
      obtain ⟨⟨x, y⟩, h1, h2⟩ := htop
      rw [mem_topRow, mem_R] at h2
      refine ⟨(y, x), Finset.mem_image.2 ⟨(x, y), h1, by simp [GridIso.transpose, GridIso.apply]⟩,
        mem_rightCol.2 ⟨mem_R.2 ⟨h2.1.2, h2.1.1⟩, h2.2⟩⟩
    obtain ⟨hwT, hba, hhT, hothT⟩ :=
      proposition57d P hP hnr b a _ htT hIT i₅ hi₅T hlT hrT
    have hw_eq : width ((t i₅).image GridIso.transpose.apply) = height (t i₅) := by
      rw [width_image]; rfl
    have hh_eq : height ((t i₅).image GridIso.transpose.apply) = width (t i₅) := by
      rw [height_image]; rfl
    rw [hw_eq] at hwT
    rw [hh_eq] at hhT
    have hp : p = b := by simp only [p]; rcases hdims with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
    have hq : q = width (t i₅) := by simp only [q]; rcases hdims with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega
    refine ⟨hp, by omega, hq.symm, hwT, by omega, fun i' hi' => ?_⟩
    obtain ⟨h1, h2⟩ := hothT i' hi'
    rw [width_image, hh_eq] at h1
    rw [height_image] at h2
    simp only [GridIso.transpose, ite_true] at h1 h2
    rw [hq]; exact ⟨h2, h1⟩

end PolyominoOddOrder
