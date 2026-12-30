/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import PolyominoOddOrder.CaseIClosure
public import PolyominoOddOrder.Frame5Tools
public import PolyominoOddOrder.Frame5Sides
public import PolyominoOddOrder.AllEqual
public import PolyominoOddOrder.FourCorners
public import PolyominoOddOrder.ThreeCorners
public import PolyominoOddOrder.ThreeN
public import PolyominoOddOrder.ThreeOWide
public import PolyominoOddOrder.AdjacentN
public import PolyominoOddOrder.AdjacentO
public import PolyominoOddOrder.OppositeN
public import PolyominoOddOrder.OppositeO

/-!
# Max-Lean Section 5 Formalizations: Case (I) Does Not Occur (`MaxLeanCaseI.lean`)

Pure-kernel Lean 4 formalizations (`0 sorry`, `0 native_decide`, standard axioms
`{propext, Classical.choice, Quot.sound}` only) of ALL 17 written claims in
Section 5 (`sec:caseone-end`) of the paper:

1. `lemma50_runs` (`lem:runs`)
2. `lemma51_mirror` (`lem:mirror`)
3. `lemma52_roworder` (`lem:roworder`, without restricting to `R a b`)
4. `lemma53_barrier` (`lem:barrier`)
5. `lemma54_symmetry` (`lem:symmetry`, including general conjugate symmetry and `|S|` parity)
6. `lemma55_strip` (`lem:strip`)
7. `proposition56_c1_equal` (`prop:c1-equal`)
8. `corollary57_c1_two_used` (`cor:c1-two-used`)
9. `proposition58_c1_four` (`prop:c1-four`)
10. `lemma59_same_orientation` (`lem:same-orientation`)
11. `proposition60_c1_three_n` (`prop:c1-three-n`)
12. `proposition61_c1_three_o` (`prop:c1-three-o`)
13. `lemma62_adj_free` (`lem:adj-free`)
14. `proposition63_c1_adj_n` (`prop:c1-adj-n`)
15. `proposition64_c1_adj_o` (`prop:c1-adj-o`)
16. `proposition65_c1_opp_n` (`prop:c1-opp-n`)
17. `proposition66_c1_opp_o` (`prop:c1-opp-o`)

**Numbers in the paper and in Lean.** For the items 47 to 66 of the paper, the number
in the Lean name is one higher, 48 to 67. The 17 items of this file are:

| paper | Lean |
|---|---|
| Lemma 49 (`lem:runs`) | `lemma50_runs` |
| Lemma 50 (`lem:mirror`) | `lemma51_mirror` |
| Lemma 51 (`lem:roworder`) | `lemma52_roworder` |
| Lemma 52 (`lem:barrier`) | `lemma53_barrier` |
| Lemma 53 (`lem:symmetry`) | `lemma54_symmetry` |
| Lemma 54 (`lem:strip`) | `lemma55_strip` |
| Proposition 55 (`prop:c1-equal`) | `proposition56_c1_equal` |
| Corollary 56 (`cor:c1-two-used`) | `corollary57_c1_two_used` |
| Proposition 57 (`prop:c1-four`) | `proposition58_c1_four` |
| Lemma 58 (`lem:same-orientation`) | `lemma59_same_orientation` |
| Proposition 59 (`prop:c1-three-n`) | `proposition60_c1_three_n` |
| Proposition 60 (`prop:c1-three-o`) | `proposition61_c1_three_o` |
| Lemma 61 (`lem:adj-free`) | `lemma62_adj_free` |
| Proposition 62 (`prop:c1-adj-n`) | `proposition63_c1_adj_n` |
| Proposition 63 (`prop:c1-adj-o`) | `proposition64_c1_adj_o` |
| Proposition 64 (`prop:c1-opp-n`) | `proposition65_c1_opp_n` |
| Proposition 65 (`prop:c1-opp-o`) | `proposition66_c1_opp_o` |

The other three are Lemma 47 (`lem:enclosure`), `lemma48_enclosure`, and
Proposition 48 (`prop:sides`), `proposition49_sides`, both in
`PolyominoOddOrder/MaxLeanSetup.lean`, and Corollary 66 (`cor:order`),
`corollary67_no_polyomino_order_five`, in
`PolyominoOddOrder/MaxLeanOrderSearch.lean`.
-/

@[expose] public section

namespace PolyominoOddOrder

open Orient (cornerP)

variable {P : Finset Cell} {p q a b : ℤ} {t : Fin 5 → Finset Cell} {o : Fin 5 → Orient}
  {x5 y5 : ℤ}

/-- The set `S` of occupied corners of `box(P) = R p q`. -/
def occupiedCorners (P : Finset Cell) (p q : ℤ) : Finset Cell :=
  ({(0, 0), (p - 1, 0), (0, q - 1), (p - 1, q - 1)} : Finset Cell).filter fun c => c ∈ P

/-- When `2 ≤ p` and `2 ≤ q`, the four corners of `R p q` are distinct, so
`occupiedCorners P p q` has cardinality equal to the count of occupied Booleans
`(X, Y) ∈ Bool × Bool`. -/
private theorem card_occupiedCorners_eq (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (occupiedCorners P p q).card =
      ((Finset.univ : Finset (Bool × Bool)).filter fun xy => cornerP p q xy.1 xy.2 ∈ P).card := by
  classical
  have hinj : Function.Injective (fun xy : Bool × Bool => cornerP p q xy.1 xy.2) := by
    rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ h <;> simp [cornerP] at h ⊢ <;> omega
  have himg : ((Finset.univ : Finset (Bool × Bool)).filter fun xy =>
      cornerP p q xy.1 xy.2 ∈ P).image (fun xy => cornerP p q xy.1 xy.2) =
      occupiedCorners P p q := by
    ext c
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      occupiedCorners, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_ | _, _ | _⟩, hmem, rfl⟩ <;> simp [cornerP] at hmem ⊢ <;> exact hmem
    · rintro ⟨rfl | rfl | rfl | rfl, hc⟩
      · exact ⟨(false, false), by simpa [cornerP] using hc, by simp [cornerP]⟩
      · exact ⟨(true, false), by simpa [cornerP] using hc, by simp [cornerP]⟩
      · exact ⟨(false, true), by simpa [cornerP] using hc, by simp [cornerP]⟩
      · exact ⟨(true, true), by simpa [cornerP] using hc, by simp [cornerP]⟩
  rw [← himg, Finset.card_image_of_injective _ hinj]

/-! ## Lemma 49 (`lem:runs`): Runs at a used corner -/

/-- **Lemma 49 (`lem:runs`)**: In case (I), for every used corner (mark of a
corner tile `i ≠ 4`), the cells of `P` on each of the two sides of `box(P)` at
that corner form an interval starting at the corner, and the run is the whole
side if and only if the other end of that side is occupied. -/
theorem lemma50_runs (F : Frame5 P p q a b t o x5 y5) {i : Fin 5} (hi : i ≠ 4) :
    (∀ x : ℤ, (o i).back p q (x, 0) ∈ P ↔ 0 ≤ x ∧ x < (o i).rowLine p q P 0) ∧
    (∀ y : ℤ, (o i).back p q (0, y) ∈ P ↔ 0 ≤ y ∧ y < (o i).colLine p q P 0) ∧
    ((o i).rowLine p q P 0 = (o i).W p q ↔ (o i).back p q ((o i).W p q - 1, 0) ∈ P) ∧
    ((o i).colLine p q P 0 = (o i).H p q ↔ (o i).back p q (0, (o i).H p q - 1) ∈ P) :=
  ⟨F.hside hi, F.vside hi, F.hrun_eq_iff hi, F.vrun_eq_iff hi⟩

/-! ## Lemma 50 (`lem:mirror`): Mirror partners at a free side -/

/-- **Lemma 50 (`lem:mirror`)**: At any free side of `R(a, b)`, if the two corner
tiles have the same mark and the same direction of `box(P)` along the side
(`o i = o j`), then the second tile is the mirror image of the first in the
perpendicular bisector of the side, and both runs along the side equal the extent
of the box along it, which is half the side. -/
theorem lemma51_mirror (F : Frame5 P p q a b t o x5 y5) :
    (1 ≤ y5 → o 0 = o 1 →
      (∀ c : Cell, c ∈ t 1 ↔ (a - 1 - c.1, c.2) ∈ t 0) ∧
      (o 0).rowLine p q P 0 = (o 0).W p q ∧
      (o 1).rowLine p q P 0 = (o 1).W p q ∧
      a = 2 * (o 0).W p q) ∧
    (y5 + (o 4).H p q ≤ b - 1 → o 2 = o 3 →
      (∀ c : Cell, c ∈ t 3 ↔ (a - 1 - c.1, c.2) ∈ t 2) ∧
      (o 2).rowLine p q P 0 = (o 2).W p q ∧
      (o 3).rowLine p q P 0 = (o 3).W p q ∧
      a = 2 * (o 2).W p q) ∧
    (1 ≤ x5 → o 0 = o 3 →
      (∀ c : Cell, c ∈ t 3 ↔ (c.1, b - 1 - c.2) ∈ t 0) ∧
      (o 0).colLine p q P 0 = (o 0).H p q ∧
      (o 3).colLine p q P 0 = (o 3).H p q ∧
      b = 2 * (o 0).H p q) ∧
    (x5 + (o 4).W p q ≤ a - 1 → o 1 = o 2 →
      (∀ c : Cell, c ∈ t 2 ↔ (c.1, b - 1 - c.2) ∈ t 1) ∧
      (o 1).colLine p q P 0 = (o 1).H p q ∧
      (o 2).colLine p q P 0 = (o 2).H p q ∧
      b = 2 * (o 1).H p q) := by
  refine ⟨fun hf h => ?_, fun hf h => ?_, fun hf h => ?_, fun hf h => ?_⟩
  · obtain ⟨h1, h2⟩ := F.T1_bottom hf h
    exact ⟨fun c => by rw [F.mem1, F.mem0, h], h1, h ▸ h1, h2⟩
  · obtain ⟨h1, h2⟩ := F.T1_top hf h
    exact ⟨fun c => by rw [F.mem3, F.mem2, h, show a - 1 - (a - 1 - c.1) = c.1 by ring],
      h1, h ▸ h1, h2⟩
  · obtain ⟨h1, h2⟩ := F.T1_left hf h
    exact ⟨fun c => by rw [F.mem3, F.mem0, h], h1, h ▸ h1, h2⟩
  · obtain ⟨h1, h2⟩ := F.T1_right hf h
    exact ⟨fun c => by rw [F.mem2, F.mem1, h], h1, h ▸ h1, h2⟩

/-! ## Lemma 51 (`lem:roworder`): Row order for general disjoint connected sets -/

/-- **Lemma 51 (`lem:roworder`)**: Exact statement of the paper without any
ambient rectangle assumption. Let `T, T'` be disjoint connected finite sets of
cells with no cell below row 0, `T` in the rows `[0, H)` containing `(x₁, 0)`
and `(x₂, H - 1)`, and `T'` containing `(x₁', 0)` with `x₁ < x₁'` and a cell in
some row `≥ H - 1`.
(a) `T'` has a cell `(x', H - 1)` with `x' > x₂`.
(b) If moreover `T'` lies in the rows `[0, H)`, every cell `(x₂', H - 1)` of `T'`
has `x₂' > x₂`. -/
theorem lemma52_roworder {H : ℤ} {T T' : Finset Cell}
    (hT : EdgeConnected T) (hT' : EdgeConnected T') (hd : Disjoint T T')
    (hT0 : ∀ c ∈ T, 0 ≤ c.2 ∧ c.2 < H) (hT'0 : ∀ c ∈ T', 0 ≤ c.2)
    {x₁ x₂ x₁' : ℤ} (h1 : (x₁, 0) ∈ T) (h2 : (x₂, H - 1) ∈ T)
    (h1' : (x₁', 0) ∈ T') (hup : ∃ c ∈ T', H - 1 ≤ c.2) (hlt : x₁ < x₁') :
    (∃ x' : ℤ, x₂ < x' ∧ (x', H - 1) ∈ T') ∧
    ((∀ c ∈ T', c.2 < H) → ∀ x₂' : ℤ, (x₂', H - 1) ∈ T' → x₂ < x₂') := by
  have hne : (T ∪ T').Nonempty := ⟨(x₁, 0), Finset.mem_union_left _ h1⟩
  obtain ⟨xmin, xmax, hxle, hxsp, -, -⟩ := xSpan_eq_Icc hne
  obtain ⟨ymin, ymax, hyle, hysp, -, -⟩ := ySpan_eq_Icc hne
  have hymin : 0 ≤ ymin := by
    have hmem : ymin ∈ ySpan (T ∪ T') := by rw [hysp, Finset.mem_Icc]; exact ⟨le_rfl, hyle⟩
    obtain ⟨c, hc, -, -, hcy, -⟩ := mem_ySpan.1 hmem
    rcases Finset.mem_union.1 hc with hc | hc
    · exact (hT0 c hc).1.trans hcy
    · exact (hT'0 c hc).trans hcy
  set a' : ℤ := xmax - xmin + 1
  set b' : ℤ := ymax + 1
  let sh : GridIso := GridIso.translate (-xmin, 0)
  let Ts : Finset Cell := T.image sh.apply
  let T's : Finset Cell := T'.image sh.apply
  have hsubR : ∀ S : Finset Cell, S ⊆ T ∪ T' → S.image sh.apply ⊆ R a' b' := by
    intro S hS c hc
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
    have huU := hS hu
    have hux : u.1 ∈ Finset.Icc xmin xmax := by
      rw [← hxsp]; exact mem_xSpan.2 ⟨u, huU, u, huU, le_rfl, le_rfl⟩
    have huy : u.2 ∈ Finset.Icc ymin ymax := by
      rw [← hysp]; exact mem_ySpan.2 ⟨u, huU, u, huU, le_rfl, le_rfl⟩
    rw [Finset.mem_Icc] at hux huy
    rw [mem_R]; simp only [sh, GridIso.translate_apply]; omega
  have hTsR : Ts ⊆ R a' b' := hsubR T Finset.subset_union_left
  have hT'sR : T's ⊆ R a' b' := hsubR T' Finset.subset_union_right
  have hTsC : EdgeConnected Ts := GridIso.edgeConnected_image sh hT
  have hT'sC : EdgeConnected T's := GridIso.edgeConnected_image sh hT'
  have hdisjs : Disjoint Ts T's := (Finset.disjoint_image sh.apply_injective).2 hd
  have hH_Ts : ∀ c ∈ Ts, c.2 < H := by
    intro c hc; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
    simpa [sh] using (hT0 u hu).2
  have h1s : (x₁ - xmin, 0) ∈ Ts :=
    Finset.mem_image.2 ⟨(x₁, 0), h1, by simp [sh, sub_eq_add_neg]⟩
  have h2s : (x₂ - xmin, H - 1) ∈ Ts :=
    Finset.mem_image.2 ⟨(x₂, H - 1), h2, by simp [sh, sub_eq_add_neg]⟩
  have h1's : (x₁' - xmin, 0) ∈ T's :=
    Finset.mem_image.2 ⟨(x₁', 0), h1', by simp [sh, sub_eq_add_neg]⟩
  have hups : ∃ c ∈ T's, H - 1 ≤ c.2 := by
    obtain ⟨c, hc, hcH⟩ := hup
    exact ⟨sh.apply c, Finset.mem_image_of_mem _ hc, by simpa [sh] using hcH⟩
  constructor
  · obtain ⟨x', hx', hmem'⟩ := crossing_T2a hTsR hTsC hT'sR hT'sC hdisjs hH_Ts
      h1s h2s h1's hups (by omega)
    obtain ⟨⟨u, v⟩, huv, heq⟩ := Finset.mem_image.1 hmem'
    simp only [sh, GridIso.translate_apply, Prod.mk.injEq] at heq
    obtain ⟨hu, hv⟩ := heq
    exact ⟨u, by omega, by rwa [show v = H - 1 by omega] at huv⟩
  · intro hH' x₂' hx₂'
    have hH_T's : ∀ c ∈ T's, c.2 < H := by
      intro c hc; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
      simpa [sh] using hH' u hu
    have h2's : (x₂' - xmin, H - 1) ∈ T's :=
      Finset.mem_image.2 ⟨(x₂', H - 1), hx₂', by simp [sh, sub_eq_add_neg]⟩
    have hres := crossing_T2b hTsR hTsC hT'sR hT'sC hdisjs hH_Ts hH_T's
      h1s h2s h1's h2's (by omega)
    omega

/-! ## Lemma 52 (`lem:barrier`): Barrier in pattern O -/

/-- **Lemma 52 (`lem:barrier`)**: In pattern O, if `T₅` contains column `x` for
rows `0 ≤ y < h`, then `H₁ ≤ h → W₁ ≤ x` and `H₂ ≤ h → W₂ ≤ a - 1 - x`. -/
theorem lemma53_barrier (F : FrameO P p q a b t o x5 y5) {x h : ℤ}
    (hcol : ∀ y : ℤ, 0 ≤ y → y < h → ((x, y) : Cell) ∈ t 4) :
    ((o 0).H p q ≤ h → (o 0).W p q ≤ x) ∧
    ((o 1).H p q ≤ h → (o 1).W p q ≤ a - 1 - x) :=
  ⟨F.T3_left hcol, F.T3_right hcol⟩

/-! ## Lemma 53 (`lem:symmetry`): Conjugate symmetry and parity of `|S|` -/

private theorem card_even_of_fixed_point_free_involution {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → α) (hinv : ∀ x, f (f x) = x)
    (hmap : ∀ x ∈ S, f x ∈ S) (hfp : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simp at hcard; omega⟩
    · have hfx : f x ∈ S := hmap x hx
      have hne : f x ≠ x := hfp x hx
      let S' : Finset α := (S.erase x).erase (f x)
      have hS'card : S'.card + 2 = S.card := by
        have h1 : f x ∈ S.erase x := Finset.mem_erase.2 ⟨hne, hfx⟩
        rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem hx]
        have h2 : 2 ≤ S.card := by
          have : ({x, f x} : Finset α) ⊆ S := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have := Finset.card_le_card this
          rw [Finset.card_pair hne.symm] at this; exact this
        omega
      have hS'map : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        simp only [S', Finset.mem_erase] at hy ⊢
        refine ⟨fun h => hy.2.1 (by rw [← hinv y, h, hinv x]),
          fun h => hy.1 (by rw [← hinv y, h]), hmap y hy.2.2⟩
      have hS'fp : ∀ y ∈ S', f y ≠ y := fun y hy => hfp y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      obtain ⟨m, hm⟩ := ih S'.card (by omega) S' hS'map hS'fp rfl
      exact ⟨m + 1, by omega⟩

/-- `g` is a reflection in an axis-parallel line (`swap = false`, `negX ≠ negY`). -/
def GridIso.isAxisRefl (g : GridIso) : Prop := g.swap = false ∧ g.negX ≠ g.negY

/-- `g` is a half turn (`swap = false`, `negX = true`, `negY = true`). -/
def GridIso.isHalfTurn (g : GridIso) : Prop := g.swap = false ∧ g.negX = true ∧ g.negY = true

/-- `g` is a quarter turn (`swap = true`, `negX ≠ negY`). -/
def GridIso.isQuarterTurn (g : GridIso) : Prop := g.swap = true ∧ g.negX ≠ g.negY

/-- **Lemma 53 (`lem:symmetry`)**:
(a) General symmetry: if a grid isometry `φ` preserving `R a b` permutes the
four corner tiles `t 0, ..., t 3`, then `φ` fixes `t 4`, and for `g₅` with
`P.image g₅.apply = t 4`, the conjugate `ψ = g₅⁻¹ ∘ φ ∘ g₅` maps `P`,
`box(P) = R p q`, and `occupiedCorners P p q` onto themselves; `ψ` is an
axis-parallel reflection, a half turn, or a quarter turn if and only if `φ` is;
if `φ` is an axis-parallel reflection then `ψ` sends each corner of `box(P)` to
an adjacent corner and `|S|` is even; if `φ` is a half turn then `ψ` sends each
corner of `box(P)` to the opposite corner and `|S|` is even; if `φ` is a quarter
turn then `p = q` and `|S| = 0` or `|S| = 4`.
(b)–(c) Equivalent orientation-code forms on `Frame5`. -/
theorem lemma54_symmetry (F : Frame5 P p q a b t o x5 y5) :
    -- (a) general symmetry of R permuting the four corner tiles
    (∀ (φ : GridIso) (σ : Fin 5 → Fin 5),
      (R a b).image φ.apply = R a b →
      Function.Injective σ → σ 4 = 4 →
      (∀ i : Fin 5, i ≠ 4 → (t i).image φ.apply = t (σ i)) →
      (t 4).image φ.apply = t 4 ∧
      ∀ g₅ : GridIso, P.image g₅.apply = t 4 →
        let ψ := g₅.inv.comp (φ.comp g₅)
        P.image ψ.apply = P ∧
        (boundingBox P).image ψ.apply = boundingBox P ∧
        (occupiedCorners P p q).image ψ.apply = occupiedCorners P p q ∧
        (φ.isAxisRefl ↔ ψ.isAxisRefl) ∧
        (φ.isHalfTurn ↔ ψ.isHalfTurn) ∧
        (φ.isQuarterTurn ↔ ψ.isQuarterTurn) ∧
        (φ.isAxisRefl →
          (∀ c ∈ ({(0, 0), (p - 1, 0), (0, q - 1), (p - 1, q - 1)} : Finset Cell),
            ψ.apply c = (p - 1 - c.1, c.2) ∨ ψ.apply c = (c.1, q - 1 - c.2)) ∧
          Even (occupiedCorners P p q).card) ∧
        (φ.isHalfTurn →
          (∀ c ∈ ({(0, 0), (p - 1, 0), (0, q - 1), (p - 1, q - 1)} : Finset Cell),
            ψ.apply c = (p - 1 - c.1, q - 1 - c.2)) ∧
          Even (occupiedCorners P p q).card) ∧
        (φ.isQuarterTurn →
          p = q ∧ ((occupiedCorners P p q).card = 0 ∨ (occupiedCorners P p q).card = 4))) ∧
    -- (b1) vertical midline reflection => |S| is even
    (o 0 = o 1 → o 2 = o 3 → Even (occupiedCorners P p q).card) ∧
    -- (b2) horizontal midline reflection => |S| is even
    (o 0 = o 3 → o 1 = o 2 → Even (occupiedCorners P p q).card) ∧
    -- (b3) half turn => |S| is even
    (o 0 = o 2 → o 1 = o 3 → Even (occupiedCorners P p q).card) ∧
    -- (c) quarter turn => p = q and |S| is 0 or 4
    (a = b → o 1 = (o 0).tr → o 2 = o 0 → o 3 = o 1 →
      p = q ∧ ((occupiedCorners P p q).card = 0 ∨ (occupiedCorners P p q).card = 4)) := by
  have hp := F.two_le_p
  have hq := F.two_le_q
  have hboxP : boundingBox P = R p q := by
    have hx : xSpan P = Finset.Ico 0 p := xSpan_eq_of_width_eq F.sub (by omega) F.width_eq
    have hy : ySpan P = Finset.Ico 0 q := ySpan_eq_of_height_eq F.sub (by omega) F.height_eq
    rw [boundingBox, hx, hy, R]
  refine ⟨fun φ σ hRφ hσ hσ4 hperm => ?_, fun h01 h23 => ?_, fun h03 h12 => ?_,
    fun h02 h13 => ?_, fun hab h1 h2 h3 => ?_⟩
  · have hsub4 : (t 4).image φ.apply ⊆ t 4 := by
      intro c hc
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
      refine F.T4_sets φ.apply φ.apply_injective
        (fun d hd => by rw [← hRφ]; exact Finset.mem_image_of_mem _ hd)
        σ hσ hσ4 (fun i hi d hd => by rw [← hperm i hi]; exact Finset.mem_image_of_mem _ hd) u hu
    have ht4 : (t 4).image φ.apply = t 4 :=
      Finset.eq_of_subset_of_card_le hsub4 (by rw [GridIso.card_image])
    refine ⟨ht4, fun g₅ hg₅ => ?_⟩
    let ψ := g₅.inv.comp (φ.comp g₅)
    have hPψ : P.image ψ.apply = P := by
      dsimp only [ψ]
      rw [GridIso.image_comp, GridIso.image_comp, hg₅, ht4, ← hg₅, GridIso.image_inv_image]
    have hboxψ : (boundingBox P).image ψ.apply = boundingBox P := by
      rw [← boundingBox_image, hPψ]
    have hRψ : (R p q).image ψ.apply = R p q := by rwa [← hboxP]
    have hmemR : ∀ c : Cell, c ∈ R p q → ψ.apply c ∈ R p q := fun c hc => by
      rw [← hRψ]; exact Finset.mem_image_of_mem _ hc
    have h00 := mem_R.1 (hmemR (0, 0) (mem_R.2 ⟨⟨le_rfl, by omega⟩, le_rfl, by omega⟩))
    have hp0 := mem_R.1 (hmemR (p - 1, 0) (mem_R.2 ⟨⟨by omega, by omega⟩, le_rfl, by omega⟩))
    have h0q := mem_R.1 (hmemR (0, q - 1) (mem_R.2 ⟨⟨le_rfl, by omega⟩, by omega, by omega⟩))
    have hpq := mem_R.1 (hmemR (p - 1, q - 1) (mem_R.2 ⟨⟨by omega, by omega⟩, by omega, by omega⟩))
    have hcornersψ : (occupiedCorners P p q).image ψ.apply = occupiedCorners P p q := by
      have hcorner_map : ∀ c : Cell,
          c ∈ ({(0, 0), (p - 1, 0), (0, q - 1), (p - 1, q - 1)} : Finset Cell) →
          ψ.apply c ∈ ({(0, 0), (p - 1, 0), (0, q - 1), (p - 1, q - 1)} : Finset Cell) := by
        intro c hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
        rcases hc with rfl | rfl | rfl | rfl <;>
          cases hs : ψ.swap <;> cases hx : ψ.negX <;> cases hy : ψ.negY <;>
          simp only [GridIso.apply, hs, hx, hy, Bool.false_eq_true, ite_true, ite_false] at h00 hp0 h0q hpq ⊢ <;>
          simp only [Prod.mk.injEq] <;> omega
      have hsub : (occupiedCorners P p q).image ψ.apply ⊆ occupiedCorners P p q := by
        intro c hc
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc
        rw [occupiedCorners, Finset.mem_filter] at hu ⊢
        refine ⟨hcorner_map u hu.1, ?_⟩
        rw [← hPψ]
        exact Finset.mem_image_of_mem _ hu.2
      exact Finset.eq_of_subset_of_card_le hsub (by rw [GridIso.card_image])
    have hkind_refl : φ.isAxisRefl ↔ ψ.isAxisRefl := by
      dsimp only [ψ, GridIso.isAxisRefl, GridIso.comp, GridIso.inv]
      cases g₅.swap <;> cases g₅.negX <;> cases g₅.negY <;>
        cases φ.swap <;> cases φ.negX <;> cases φ.negY <;> decide
    have hkind_half : φ.isHalfTurn ↔ ψ.isHalfTurn := by
      dsimp only [ψ, GridIso.isHalfTurn, GridIso.comp, GridIso.inv]
      cases g₅.swap <;> cases g₅.negX <;> cases g₅.negY <;>
        cases φ.swap <;> cases φ.negX <;> cases φ.negY <;> decide
    have hkind_qtr : φ.isQuarterTurn ↔ ψ.isQuarterTurn := by
      dsimp only [ψ, GridIso.isQuarterTurn, GridIso.comp, GridIso.inv]
      cases g₅.swap <;> cases g₅.negX <;> cases g₅.negY <;>
        cases φ.swap <;> cases φ.negX <;> cases φ.negY <;> decide
    have hmemP_iff : ∀ c : Cell, c ∈ P → ψ.apply c ∈ P := fun c hc => by
      rw [← hPψ]; exact Finset.mem_image_of_mem _ hc
    refine ⟨hPψ, hboxψ, hcornersψ, hkind_refl, hkind_half, hkind_qtr, ?_, ?_, ?_⟩
    · intro hφ
      have hψ := hkind_refl.1 hφ
      obtain ⟨hs, hne⟩ := hψ
      cases hx : ψ.negX <;> cases hy : ψ.negY
      · exact absurd (hx.trans hy.symm) hne
      · -- ψ.negX = false, ψ.negY = true: vertical reflection (x, q - 1 - y)
        simp only [GridIso.apply, hs, hx, hy, Bool.false_eq_true, ite_true, ite_false] at h00 hp0 h0q hpq
        have hs1 : ψ.shift.1 = 0 := by omega
        have hs2 : ψ.shift.2 = q - 1 := by omega
        have happ : ∀ c : Cell, ψ.apply c = (c.1, q - 1 - c.2) := fun c => by
          simp only [GridIso.apply, hs, hx, hy, hs1, hs2, Bool.false_eq_true, ite_true, ite_false]
          exact Prod.ext (by omega) (by omega)
        refine ⟨fun c _ => Or.inr (happ c), ?_⟩
        exact card_even_of_fixed_point_free_involution (occupiedCorners P p q)
          (fun c => (c.1, q - 1 - c.2)) (fun ⟨x, y⟩ => by simp)
          (fun c hc => by
            simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton] at hc ⊢
            refine ⟨?_, by rw [← happ c]; exact hmemP_iff c hc.2⟩
            rcases hc.1 with rfl | rfl | rfl | rfl <;> simp)
          (fun c hc heq => by
            simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton] at hc
            rcases hc.1 with rfl | rfl | rfl | rfl <;> simp at heq <;> omega)
      · -- ψ.negX = true, ψ.negY = false: horizontal reflection (p - 1 - x, y)
        simp only [GridIso.apply, hs, hx, hy, Bool.false_eq_true, ite_true, ite_false] at h00 hp0 h0q hpq
        have hs1 : ψ.shift.1 = p - 1 := by omega
        have hs2 : ψ.shift.2 = 0 := by omega
        have happ : ∀ c : Cell, ψ.apply c = (p - 1 - c.1, c.2) := fun c => by
          simp only [GridIso.apply, hs, hx, hy, hs1, hs2, Bool.false_eq_true, ite_true, ite_false]
          exact Prod.ext (by omega) (by omega)
        refine ⟨fun c _ => Or.inl (happ c), ?_⟩
        exact card_even_of_fixed_point_free_involution (occupiedCorners P p q)
          (fun c => (p - 1 - c.1, c.2)) (fun ⟨x, y⟩ => by simp)
          (fun c hc => by
            simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton] at hc ⊢
            refine ⟨?_, by rw [← happ c]; exact hmemP_iff c hc.2⟩
            rcases hc.1 with rfl | rfl | rfl | rfl <;> simp)
          (fun c hc heq => by
            simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton] at hc
            rcases hc.1 with rfl | rfl | rfl | rfl <;> simp at heq <;> omega)
      · exact absurd (hx.trans hy.symm) hne
    · intro hφ
      obtain ⟨hs, hx, hy⟩ := hkind_half.1 hφ
      simp only [GridIso.apply, hs, hx, hy, Bool.false_eq_true, ite_true, ite_false] at h00 hp0 h0q hpq
      have hs1 : ψ.shift.1 = p - 1 := by omega
      have hs2 : ψ.shift.2 = q - 1 := by omega
      have happ : ∀ c : Cell, ψ.apply c = (p - 1 - c.1, q - 1 - c.2) := fun c => by
        simp only [GridIso.apply, hs, hx, hy, hs1, hs2, Bool.false_eq_true, ite_true, ite_false]
        exact Prod.ext (by omega) (by omega)
      refine ⟨fun c _ => happ c, ?_⟩
      exact card_even_of_fixed_point_free_involution (occupiedCorners P p q)
        (fun c => (p - 1 - c.1, q - 1 - c.2)) (fun ⟨x, y⟩ => by simp)
        (fun c hc => by
          simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton] at hc ⊢
          refine ⟨?_, by rw [← happ c]; exact hmemP_iff c hc.2⟩
          rcases hc.1 with rfl | rfl | rfl | rfl <;> simp)
        (fun c hc heq => by
          simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton] at hc
          rcases hc.1 with rfl | rfl | rfl | rfl <;> simp at heq <;> omega)
    · intro hφ
      obtain ⟨hs, hne⟩ := hkind_qtr.1 hφ
      have hcycle : p = q ∧
          (((0, 0) ∈ P → (p - 1, 0) ∈ P) ∧ ((p - 1, 0) ∈ P → (p - 1, q - 1) ∈ P) ∧
           ((p - 1, q - 1) ∈ P → (0, q - 1) ∈ P) ∧ ((0, q - 1) ∈ P → (0, 0) ∈ P)) := by
        cases hx : ψ.negX <;> cases hy : ψ.negY
        · exact absurd (hx.trans hy.symm) hne
        · simp only [GridIso.apply, hs, hx, hy, Bool.false_eq_true, ite_true, ite_false] at h00 hp0 h0q hpq
          have hpq_eq : p = q := by omega
          have hs1 : ψ.shift.1 = 0 := by omega
          have hs2 : ψ.shift.2 = p - 1 := by omega
          have happ : ∀ c : Cell, ψ.apply c = (c.2, p - 1 - c.1) := fun c => by
            simp only [GridIso.apply, hs, hx, hy, hs1, hs2, Bool.false_eq_true, ite_true, ite_false]
            exact Prod.ext (by omega) (by omega)
          refine ⟨hpq_eq, ?_, ?_, ?_, ?_⟩
          · intro h0; have h1 := hmemP_iff _ h0; rw [happ] at h1
            have h2 := hmemP_iff _ h1; rw [happ] at h2
            have h3 := hmemP_iff _ h2; rw [happ] at h3
            convert h3 using 1; exact Prod.ext (by omega) (by omega)
          · intro h0; have h1 := hmemP_iff _ h0; rw [happ] at h1
            have h2 := hmemP_iff _ h1; rw [happ] at h2
            have h3 := hmemP_iff _ h2; rw [happ] at h3
            convert h3 using 1; exact Prod.ext (by omega) (by omega)
          · intro h0; have h1 := hmemP_iff _ h0; rw [happ] at h1
            have h2 := hmemP_iff _ h1; rw [happ] at h2
            have h3 := hmemP_iff _ h2; rw [happ] at h3
            convert h3 using 1; exact Prod.ext (by omega) (by omega)
          · intro h0; have h1 := hmemP_iff _ h0; rw [happ] at h1
            have h2 := hmemP_iff _ h1; rw [happ] at h2
            have h3 := hmemP_iff _ h2; rw [happ] at h3
            convert h3 using 1; exact Prod.ext (by omega) (by omega)
        · simp only [GridIso.apply, hs, hx, hy, Bool.false_eq_true, ite_true, ite_false] at h00 hp0 h0q hpq
          have hpq_eq : p = q := by omega
          have hs1 : ψ.shift.1 = p - 1 := by omega
          have hs2 : ψ.shift.2 = 0 := by omega
          have happ : ∀ c : Cell, ψ.apply c = (p - 1 - c.2, c.1) := fun c => by
            simp only [GridIso.apply, hs, hx, hy, hs1, hs2, Bool.false_eq_true, ite_true, ite_false]
            exact Prod.ext (by omega) (by omega)
          refine ⟨hpq_eq, ?_, ?_, ?_, ?_⟩
          · intro h0; have h1 := hmemP_iff _ h0; rw [happ] at h1
            convert h1 using 1; exact Prod.ext (by omega) (by omega)
          · intro h0; have h1 := hmemP_iff _ h0; rw [happ] at h1
            convert h1 using 1; exact Prod.ext (by omega) (by omega)
          · intro h0; have h1 := hmemP_iff _ h0; rw [happ] at h1
            convert h1 using 1; exact Prod.ext (by omega) (by omega)
          · intro h0; have h1 := hmemP_iff _ h0; rw [happ] at h1
            convert h1 using 1; exact Prod.ext (by omega) (by omega)
        · exact absurd (hx.trans hy.symm) hne
      obtain ⟨hpq_eq, hc1, hc2, hc3, hc4⟩ := hcycle
      refine ⟨hpq_eq, ?_⟩
      by_cases h0 : (0, 0) ∈ P
      · right
        have h1 := hc1 h0; have h2 := hc2 h1; have h3 := hc3 h2
        rw [card_occupiedCorners_eq hp hq]
        have hall : ((Finset.univ : Finset (Bool × Bool)).filter fun xy =>
            cornerP p q xy.1 xy.2 ∈ P) = Finset.univ :=
          Finset.filter_eq_self.2 fun xy _ => by
            rcases xy with ⟨_ | _, _ | _⟩ <;> simp [cornerP] <;> assumption
        rw [hall]; decide
      · left
        refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c hc => ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl | rfl
        · exact h0
        · exact fun h => h0 (hc4 (hc3 (hc2 h)))
        · exact fun h => h0 (hc4 h)
        · exact fun h => h0 (hc4 (hc3 h))
  · obtain ⟨-, hX⟩ := F.T4_flipX h01 h23
    cases hs : (o 4).swap
    · simp only [hs, Bool.false_eq_true, ite_false] at hX
      exact card_even_of_fixed_point_free_involution (occupiedCorners P p q)
        (fun c => (p - 1 - c.1, c.2)) (fun ⟨x, y⟩ => by simp)
        (fun c hc => by
          simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton] at hc ⊢
          refine ⟨?_, (hX c).1 hc.2⟩
          rcases hc.1 with rfl | rfl | rfl | rfl <;> simp)
        (fun c hc heq => by
          simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton] at hc
          rcases hc.1 with rfl | rfl | rfl | rfl <;> simp at heq <;> omega)
    · simp only [hs, ite_true] at hX
      exact card_even_of_fixed_point_free_involution (occupiedCorners P p q)
        (fun c => (c.1, q - 1 - c.2)) (fun ⟨x, y⟩ => by simp)
        (fun c hc => by
          simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton] at hc ⊢
          refine ⟨?_, (hX c).1 hc.2⟩
          rcases hc.1 with rfl | rfl | rfl | rfl <;> simp)
        (fun c hc heq => by
          simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton] at hc
          rcases hc.1 with rfl | rfl | rfl | rfl <;> simp at heq <;> omega)
  · obtain ⟨-, hY⟩ := F.T4_flipY h03 h12
    cases hs : (o 4).swap
    · simp only [hs, Bool.false_eq_true, ite_false] at hY
      exact card_even_of_fixed_point_free_involution (occupiedCorners P p q)
        (fun c => (c.1, q - 1 - c.2)) (fun ⟨x, y⟩ => by simp)
        (fun c hc => by
          simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton] at hc ⊢
          refine ⟨?_, (hY c).1 hc.2⟩
          rcases hc.1 with rfl | rfl | rfl | rfl <;> simp)
        (fun c hc heq => by
          simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton] at hc
          rcases hc.1 with rfl | rfl | rfl | rfl <;> simp at heq <;> omega)
    · simp only [hs, ite_true] at hY
      exact card_even_of_fixed_point_free_involution (occupiedCorners P p q)
        (fun c => (p - 1 - c.1, c.2)) (fun ⟨x, y⟩ => by simp)
        (fun c hc => by
          simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton] at hc ⊢
          refine ⟨?_, (hY c).1 hc.2⟩
          rcases hc.1 with rfl | rfl | rfl | rfl <;> simp)
        (fun c hc heq => by
          simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton] at hc
          rcases hc.1 with rfl | rfl | rfl | rfl <;> simp at heq <;> omega)
  · obtain ⟨-, -, hH⟩ := F.T4_halfTurn h02 h13
    exact card_even_of_fixed_point_free_involution (occupiedCorners P p q)
      (fun c => (p - 1 - c.1, q - 1 - c.2)) (fun ⟨x, y⟩ => by simp)
      (fun c hc => by
        simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton] at hc ⊢
        refine ⟨?_, (hH c).1 hc.2⟩
        rcases hc.1 with rfl | rfl | rfl | rfl <;> simp)
      (fun c hc heq => by
        simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton] at hc
        rcases hc.1 with rfl | rfl | rfl | rfl <;> simp at heq <;> omega)
  · obtain ⟨hpq, hQ⟩ := F.T4_quarter hab h1 h2 h3
    refine ⟨hpq, Or.inr ?_⟩
    have hfour := Four.of_quarter hpq (F.mark_mem (i := 0) (by decide)) hQ
    rw [card_occupiedCorners_eq hp hq]
    have hall : ((Finset.univ : Finset (Bool × Bool)).filter fun xy =>
        cornerP p q xy.1 xy.2 ∈ P) = Finset.univ :=
      Finset.filter_eq_self.2 fun xy _ => hfour.corner_mem xy.1 xy.2
    rw [hall]; decide

/-! ## Lemma 54 (`lem:strip`): Strip lemma on all four free sides -/

/-- **Lemma 54 (`lem:strip`)**: At any free side of `R(a, b)`, the two corner
tiles are not half turns of each other in the strip of their common height
perpendicular to that side. -/
theorem lemma55_strip (F : Frame5 P p q a b t o x5 y5) :
    (1 ≤ y5 → o 1 ≠ (o 0).reflY) ∧
    (y5 + (o 4).H p q ≤ b - 1 → o 3 ≠ (o 2).reflY) ∧
    (1 ≤ x5 → o 3 ≠ (o 0).reflX) ∧
    (x5 + (o 4).W p q ≤ a - 1 → o 2 ≠ (o 1).reflX) :=
  ⟨F.T5_bottom, F.T5_top, F.T5_left, F.T5_right⟩

/-! ## Proposition 55 (`prop:c1-equal`): All marks equal -/

/-- **Proposition 55 (`prop:c1-equal`)**: If all four corner tiles have the same
mark, then in pattern N all four corners of `box(P)` are occupied (`|S| = 4`),
and in pattern O `P` has an axis-parallel reflection symmetry (so `|S| = 2` with
adjacent corners, or `|S| = 4`). -/
theorem proposition56_c1_equal :
    (FrameN P p q a b t o x5 y5 → SameMarks o →
      Four P p q ∧ (occupiedCorners P p q).card = 4) ∧
    (FrameO P p q a b t o x5 y5 → SameMarks o →
      ((∀ c : Cell, c ∈ P ↔ (p - 1 - c.1, c.2) ∈ P) ∨
       (∀ c : Cell, c ∈ P ↔ (c.1, q - 1 - c.2) ∈ P)) ∧
      ((occupiedCorners P p q).card = 2 ∨ (occupiedCorners P p q).card = 4)) := by
  constructor
  · intro F hm
    have h4 := allEqual_N F hm
    refine ⟨h4, ?_⟩
    rw [card_occupiedCorners_eq F.toFrame5.two_le_p F.toFrame5.two_le_q]
    have hall : ((Finset.univ : Finset (Bool × Bool)).filter fun xy =>
        cornerP p q xy.1 xy.2 ∈ P) = Finset.univ :=
      Finset.filter_eq_self.2 fun xy _ => h4.corner_mem xy.1 xy.2
    rw [hall]; decide
  · intro F hm
    have hsym := allEqual_O F hm
    refine ⟨hsym, ?_⟩
    have hne : (occupiedCorners P p q).Nonempty := by
      have hm0 := F.toFrame5.mark_mem (i := 0) (by decide)
      refine ⟨cornerP p q (o 0).negX (o 0).negY, Finset.mem_filter.2 ⟨?_, hm0⟩⟩
      cases (o 0).negX <;> cases (o 0).negY <;> simp [cornerP]
    have hev : Even (occupiedCorners P p q).card := by
      have hp := F.toFrame5.two_le_p; have hq := F.toFrame5.two_le_q
      rcases hsym with hX | hY
      · exact card_even_of_fixed_point_free_involution (occupiedCorners P p q)
          (fun c => (p - 1 - c.1, c.2)) (fun ⟨x, y⟩ => by simp)
          (fun c hc => by
            simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton] at hc ⊢
            refine ⟨?_, (hX c).1 hc.2⟩
            rcases hc.1 with rfl | rfl | rfl | rfl <;> simp)
          (fun c hc heq => by
            simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton] at hc
            rcases hc.1 with rfl | rfl | rfl | rfl <;> simp at heq <;> omega)
      · exact card_even_of_fixed_point_free_involution (occupiedCorners P p q)
          (fun c => (c.1, q - 1 - c.2)) (fun ⟨x, y⟩ => by simp)
          (fun c hc => by
            simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton] at hc ⊢
            refine ⟨?_, (hY c).1 hc.2⟩
            rcases hc.1 with rfl | rfl | rfl | rfl <;> simp)
          (fun c hc heq => by
            simp only [occupiedCorners, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton] at hc
            rcases hc.1 with rfl | rfl | rfl | rfl <;> simp at heq <;> omega)
    have hle4 : (occupiedCorners P p q).card ≤ 4 := by
      rw [card_occupiedCorners_eq F.toFrame5.two_le_p F.toFrame5.two_le_q]
      exact (Finset.card_filter_le _ _).trans (by decide)
    have hpos : 0 < (occupiedCorners P p q).card := Finset.card_pos.2 hne
    obtain ⟨m, hm⟩ := hev
    omega

/-! ## Corollary 56 (`cor:c1-two-used`): `|S| = 1` excluded; two corners used -/

/-- **Corollary 56 (`cor:c1-two-used`)**:
- `|S| = 1` does not occur (in pattern N or pattern O).
- With three occupied corners (N or O), two opposite occupied corners (N or O),
  or two adjacent occupied corners in pattern N, two different corners are used
  (`¬ SameMarks o`). -/
theorem corollary57_c1_two_used :
    ((FrameN P p q a b t o x5 y5 ∨ FrameO P p q a b t o x5 y5) →
      (occupiedCorners P p q).card ≠ 1) ∧
    (FrameN P p q a b t o x5 y5 → Three P p q → ¬ SameMarks o) ∧
    (FrameO P p q a b t o x5 y5 → Three P p q → ¬ SameMarks o) ∧
    (FrameN P p q a b t o x5 y5 → Adjacent P p q → ¬ SameMarks o) ∧
    (FrameN P p q a b t o x5 y5 → Opposite P p q → ¬ SameMarks o) ∧
    (FrameO P p q a b t o x5 y5 → Opposite P p q → ¬ SameMarks o) := by
  refine ⟨fun h hcard1 => ?_, fun F S => S.not_sameMarks_N F, fun F S => S.not_sameMarks_O F,
    fun F S => S.not_sameMarks_N F, fun F S hm => S.h10 (allEqual_N F hm).c10, fun F S hm => ?_⟩
  · have F5 := frame_toFrame5 h
    have hm_same : SameMarks o := by
      intro i hi
      have hmi : cornerP p q (o i).negX (o i).negY ∈ occupiedCorners P p q := by
        refine Finset.mem_filter.2 ⟨?_, F5.mark_mem hi⟩
        cases (o i).negX <;> cases (o i).negY <;> simp [cornerP]
      have hm0 : cornerP p q (o 0).negX (o 0).negY ∈ occupiedCorners P p q := by
        refine Finset.mem_filter.2 ⟨?_, F5.mark_mem (i := 0) (by decide)⟩
        cases (o 0).negX <;> cases (o 0).negY <;> simp [cornerP]
      have heq : cornerP p q (o i).negX (o i).negY = cornerP p q (o 0).negX (o 0).negY :=
        Finset.card_le_one.1 (by omega : (occupiedCorners P p q).card ≤ 1) _ hmi _ hm0
      have hp := F5.two_le_p; have hq := F5.two_le_q
      cases hx : (o i).negX <;> cases hy : (o i).negY <;>
        cases hx0 : (o 0).negX <;> cases hy0 : (o 0).negY <;>
        simp [hx, hy, hx0, hy0, cornerP] at heq ⊢ <;> omega
    rcases h with F | F
    · have := (proposition56_c1_equal.1 F hm_same).2; omega
    · rcases (proposition56_c1_equal.2 F hm_same).2 with h2 | h4 <;> omega
  · rcases allEqual_O F hm with hX | hY
    · exact S.h10 (by simpa using (hX (0, 0)).1 S.hA)
    · exact S.h01 (by simpa using (hY (0, 0)).1 S.hA)

/-! ## Propositions 57, 59–60, 62–65 and Lemmas 58, 61: Full Case (I) elimination -/

/-- **Proposition 57 (`prop:c1-four`)**: Four occupied corners do not occur (in
pattern N or pattern O, for any box dimensions `p, q`). -/
theorem proposition58_c1_four (h : FrameN P p q a b t o x5 y5 ∨ FrameO P p q a b t o x5 y5)
    (S : Four P p q) : False :=
  frame_four h S

/-- **Lemma 58 (`lem:same-orientation`)**: With three occupied corners and
`p > q`, if the two corner tiles at a free side have the same orientation, both
their runs along that side are whole sides of their boxes. -/
theorem lemma59_same_orientation (F : Frame5 P p q a b t o x5 y5) (S : ThreeFull P p q)
    (hq : q < p) :
    (1 ≤ y5 → (o 0).swap = (o 1).swap →
      (o 0).rowLine p q P 0 = (o 0).W p q ∧ (o 1).rowLine p q P 0 = (o 1).W p q) ∧
    (y5 + (o 4).H p q ≤ b - 1 → (o 2).swap = (o 3).swap →
      (o 2).rowLine p q P 0 = (o 2).W p q ∧ (o 3).rowLine p q P 0 = (o 3).W p q) ∧
    (1 ≤ x5 → (o 0).swap = (o 3).swap →
      (o 0).colLine p q P 0 = (o 0).H p q ∧ (o 3).colLine p q P 0 = (o 3).H p q) ∧
    (x5 + (o 4).W p q ≤ a - 1 → (o 1).swap = (o 2).swap →
      (o 1).colLine p q P 0 = (o 1).H p q ∧ (o 2).colLine p q P 0 = (o 2).H p q) :=
  ⟨lemma51_bottom F S hq, lemma51_top F S hq, lemma51_left F S hq, lemma51_right F S hq⟩

/-- **Proposition 59 (`prop:c1-three-n`)**: In pattern N, three occupied corners
do not occur (for any box dimensions `p, q`). -/
theorem proposition60_c1_three_n (F : FrameN P p q a b t o x5 y5) (S : Three P p q) : False :=
  frame_three (Or.inl F) S

/-- **Proposition 60 (`prop:c1-three-o`)**: In pattern O, three occupied corners
do not occur (for any box dimensions `p, q`). -/
theorem proposition61_c1_three_o (F : FrameO P p q a b t o x5 y5) (S : Three P p q) : False :=
  frame_three (Or.inr F) S

/-- **Lemma 61 (`lem:adj-free`)**: With two adjacent occupied corners, at every
free side of `R(a, b)`, at least one of the two corner tiles has its full side
`F` along that side. -/
theorem lemma62_adj_free (F : Frame5 P p q a b t o x5 y5) (S : AdjFull P p q) :
    (1 ≤ y5 → (o 0).swap = false ∨ (o 1).swap = false) ∧
    (y5 + (o 4).H p q ≤ b - 1 → (o 2).swap = false ∨ (o 3).swap = false) ∧
    (1 ≤ x5 → (o 0).swap = true ∨ (o 3).swap = true) ∧
    (x5 + (o 4).W p q ≤ a - 1 → (o 1).swap = true ∨ (o 2).swap = true) :=
  ⟨lemma61_bottom F S, lemma61_top F S, lemma61_left F S, lemma61_right F S⟩

/-- **Proposition 62 (`prop:c1-adj-n`)**: In pattern N, two adjacent occupied
corners do not occur. -/
theorem proposition63_c1_adj_n (F : FrameN P p q a b t o x5 y5) (S : Adjacent P p q) : False :=
  adj_N F S

/-- **Proposition 63 (`prop:c1-adj-o`)**: In pattern O, two adjacent occupied
corners do not occur. -/
theorem proposition64_c1_adj_o (F : FrameO P p q a b t o x5 y5) (S : Adjacent P p q) : False :=
  adj_O F S

/-- **Proposition 64 (`prop:c1-opp-n`)**: In pattern N, two opposite occupied
corners do not occur (for any box dimensions `p, q`). -/
theorem proposition65_c1_opp_n (F : FrameN P p q a b t o x5 y5) (S : Opposite P p q) : False :=
  frame_opposite (Or.inl F) S

/-- **Proposition 65 (`prop:c1-opp-o`)**: In pattern O, two opposite occupied
corners do not occur (for any box dimensions `p, q`). -/
theorem proposition66_c1_opp_o (F : FrameO P p q a b t o x5 y5) (S : Opposite P p q) : False :=
  frame_opposite (Or.inr F) S

end PolyominoOddOrder
