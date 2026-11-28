/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import PolyominoOddOrder.CaseII
public import PolyominoOddOrder.MaxLeanSetup

/-!
# Max-Lean Section 3 (Case II & Three Copies) Coverage (`MaxLeanCaseII.lean`)

Formalizes all 29 written-only statements of Section 3 (`sec:casetwo`) of the paper
in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard 3 axioms only), closing
every missing clause identified in `paper/lean/internal-correspondence.md` and
`paper/trust-boundary.json`:

1.  `lemma18_travel` (`lem:travel`)
2.  `proposition19_square` (`prop:square`)
3.  `lemma20_top` (`lem:top`)
4.  `corollary21_topcount` (`cor:topcount`)
5.  `proposition22_below` (`prop:below`)
6.  `corollary23_toptwo` (`cor:toptwo`)
7.  `lemma24_bottom` (`lem:bottom`)
8.  `proposition25_layout` (`prop:layout`)
9.  `lemma26_walls` (`lem:walls`)
10. `proposition27_pairs` (`prop:pairs`)
11. `lemma28_inner` (`lem:inner`)
12. `proposition29_long` (`prop:long`)
13. `lemma30_shortwalls` (`lem:shortwalls`)
14. `proposition31_three_top` (`prop:three-top`)
15. `proposition32_two_top` (`prop:two-top`)
16. `proposition33_ii2` (`prop:ii2`)
17. `lemma34_order` (`lem:order`)
18. `proposition35_ii3square` (`prop:ii3square`)
19. `corollary36_ii3range` (`cor:ii3range`)
20. `lemma37_ii3walls` (`lem:ii3walls`)
21. `proposition38_stacked` (`prop:stacked`)
22. `lemma39_states` (`lem:states`)
23. `lemma40_endrows` (`lem:endrows`)
24. `lemma41_extreme` (`lem:extreme`)
25. `proposition42_oneone` (`prop:oneone`)
26. `proposition43_twoone` (`prop:twoone`)
27. `proposition44_ii3` (`prop:ii3`)
28. `proposition45_three_horizontal` (`prop:three-horizontal`)
29. `proposition46_ii1` (`prop:ii1`)
-/

@[expose] public section

namespace PolyominoOddOrder

open TypeH1

/-! ## Lemma 18 (`lem:travel`): Travel of rows and columns under a vertical tile -/

/-- **Lemma 18 (`lem:travel`)**: For a vertical tile `t i` (`(κ i).swap = true`),
column `x` of `T = t i₀` maps onto row `ρ(x) = (if (κ i).negY then -x else x) + (κ i).shift.2`
of `t i`, and row `j` of `T` maps onto the column at distance `j` from the spine of `t i`;
in particular `rowCount (t i) (ρ x) = colCount (t i₀) x` and
`colCount (t i) ((if (κ i).negX then -j else j) + (κ i).shift.1) = rowCount (t i₀) j`. -/
theorem lemma18_travel {a b d : ℤ} {k : ℕ} {t : Fin k → Finset Cell} {i₀ : Fin k}
    {κ : Fin k → GridIso} (F : Frame a b d t i₀ κ) {i : Fin k} (hi : (κ i).swap = true) :
    (∀ x j : ℤ,
      (((if (κ i).negX then -j else j) + (κ i).shift.1,
        (if (κ i).negY then -x else x) + (κ i).shift.2) ∈ t i ↔ (x, j) ∈ t i₀)) ∧
    (∀ x : ℤ,
      rowCount (t i) ((if (κ i).negY then -x else x) + (κ i).shift.2) = colCount (t i₀) x) ∧
    (∀ j : ℤ,
      colCount (t i) ((if (κ i).negX then -j else j) + (κ i).shift.1) = rowCount (t i₀) j) :=
  ⟨F.vertical_mem hi, F.vertical_rowCount hi, F.vertical_colCount hi⟩

/-! ## Proposition 19 (`prop:square`): Square box forces `k` even -/

/-- **Proposition 19 (`prop:square`)**: In a `k`-copy tiling with `T` containing row 0,
every other tile vertical, and a square box `d = a`, the number of tiles `k` is even. -/
theorem proposition19_square {a b d : ℤ} {k : ℕ} {t : Fin k → Finset Cell} {i₀ : Fin k}
    {κ : Fin k → GridIso} (H : TypeH1 a b d t i₀ κ) (hk : 2 ≤ k) (hd : d = a) :
    Even k :=
  H.theorem22 hk hd

/-! ## Lemma 20 (`lem:top`): The top row and column blocks -/

/-- **Lemma 20 (`lem:top`)**: Full statement including distinct spine columns of top tiles,
the column-block partition, one-tile blocks, and two-tile blocks. -/
theorem lemma20_top {a b d : ℤ} {k : ℕ} {t : Fin k → Finset Cell} {i₀ : Fin k}
    {κ : Fin k → GridIso} (H : TypeH1 a b d t i₀ κ) (hk : 2 ≤ k) :
    -- (a) Row `b - 1` covered by top tiles, boxes `[b - a, b)`, distinct spine columns, separation
    ((∀ x : ℤ, 0 ≤ x → x < a → ∃ i ∈ topTiles b t i₀, (x, b - 1) ∈ t i) ∧
      (∀ i ∈ topTiles b t i₀, (κ i).boxY a = b - a) ∧
      (∀ i ∈ topTiles b t i₀, ∀ j ∈ topTiles b t i₀, i ≠ j →
        (κ i).shift.1 ≠ (κ j).shift.1) ∧
      (∀ i ∈ topTiles b t i₀, ∀ j ∈ topTiles b t i₀, i ≠ j →
        (∀ c ∈ t j, c.1 < (κ i).shift.1) ∨ (∀ c ∈ t j, (κ i).shift.1 < c.1))) ∧
    -- (b) Column blocks: each top tile lies in a block with spine at first (right-type) or last
    -- (left-type) column; at most one of each type per block; every block holds at least one tile
    -- and has width at least `d`.
    ((∀ i ∈ topTiles b t i₀, ∃ e e',
        Consecutive (colMarks a κ (topTiles b t i₀)) e e' ∧
        e ≤ (κ i).boxX d ∧ (κ i).boxX d + d ≤ e' ∧
        ((κ i).negX = false → (κ i).shift.1 = e) ∧
        ((κ i).negX = true → (κ i).shift.1 = e' - 1)) ∧
      (∀ e e', Consecutive (colMarks a κ (topTiles b t i₀)) e e' →
        ∀ i ∈ topTiles b t i₀, ∀ j ∈ topTiles b t i₀,
        e ≤ (κ i).boxX d ∧ (κ i).boxX d + d ≤ e' →
        e ≤ (κ j).boxX d ∧ (κ j).boxX d + d ≤ e' →
        (κ i).negX = (κ j).negX → i = j) ∧
      (∀ e e', Consecutive (colMarks a κ (topTiles b t i₀)) e e' →
        d ≤ e' - e ∧ ∃ i ∈ topTiles b t i₀, e ≤ (κ i).boxX d ∧ (κ i).boxX d + d ≤ e')) ∧
    -- (c) Block with one top tile
    (∀ e e', Consecutive (colMarks a κ (topTiles b t i₀)) e e' →
      ∀ w ∈ topTiles b t i₀,
      (∀ i ∈ topTiles b t i₀, e ≤ (κ i).boxX d ∧ (κ i).boxX d + d ≤ e' → i = w) →
      e' - e = d ∧ (∀ x : ℤ, e ≤ x → x < e' → (x, b - 1) ∈ t w) ∧
        ((∀ y : ℤ, 0 ≤ y → y < d → (0, y) ∈ t i₀) ∨
          (∀ y : ℤ, 0 ≤ y → y < d → (a - 1, y) ∈ t i₀))) ∧
    -- (d) Block with two top tiles
    (∀ e e', Consecutive (colMarks a κ (topTiles b t i₀)) e e' →
      ∀ w ∈ topTiles b t i₀, ∀ w' ∈ topTiles b t i₀, w ≠ w' →
      (e ≤ (κ w).boxX d ∧ (κ w).boxX d + d ≤ e') →
      (e ≤ (κ w').boxX d ∧ (κ w').boxX d + d ≤ e') →
      d + 1 ≤ e' - e ∧ e' - e ≤ 2 * d) := by
  obtain ⟨hcov, hboxY, hsep⟩ := H.lemma25a hk
  have hJ : ∀ i ∈ topTiles b t i₀, (κ i).swap = true := fun i hi => by
    simp only [topTiles, Finset.mem_filter] at hi
    exact H.vert i hi.2.1
  have hdistinct : ∀ i ∈ topTiles b t i₀, ∀ j ∈ topTiles b t i₀, i ≠ j →
      (κ i).shift.1 ≠ (κ j).shift.1 := by
    intro i hi j hj hij hEq
    have ha := H.frame.two_le.1
    have hsp := (H.frame.vertical_spine (hJ j hj)).1 ((κ j).boxY a) le_rfl (by omega)
    rcases hsep i hi j hj hij with h | h
    · have := h _ hsp; simp only at this; omega
    · have := h _ hsp; simp only at this; omega
  refine ⟨⟨hcov, hboxY, hdistinct, hsep⟩,
    ⟨fun i hi => H.frame.column_blocks _ hJ hsep i hi,
      fun e e' hee i hi j hj hie hje hn =>
        H.frame.column_blocks_unique _ hJ hsep hee hi hj hie hje hn,
      fun e e' hee => H.lemma25b hk hee⟩,
    fun e e' hee w hw hone => H.lemma25c hk hee hw hone,
    fun e e' hee w hw w' hw' hww hwe hw'e => H.lemma25d hk hee hw hw' hww hwe hw'e⟩

/-! ## Corollary 21 (`cor:topcount`), Proposition 22 (`prop:below`), Corollary 23 (`cor:toptwo`) -/

/-- **Corollary 21 (`cor:topcount`)**: For `k = 5` in Type H1, `2 ≤ p ≤ 4` and `a ≤ p d`,
and if `b - a > d`, then `p = 2`, `a ≤ 2 d`, and both non-top vertical tiles meet every
row `r` with `d ≤ r < b - a`. -/
theorem corollary21_topcount {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH1 a b d t i₀ κ) :
    d < a ∧
    2 ≤ (topTiles b t i₀).card ∧ (topTiles b t i₀).card ≤ 4 ∧
      a ≤ (topTiles b t i₀).card * d ∧
      (d < b - a → (topTiles b t i₀).card = 2 ∧ a ≤ 2 * d ∧
        ∀ i, i ≠ i₀ → i ∉ topTiles b t i₀ →
          ∀ r : ℤ, d ≤ r → r < b - a → ∃ x : ℤ, (x, r) ∈ t i) :=
  ⟨(H.corollary23 (by norm_num) (by decide)).2.1, H.corollary26⟩

/-- **Proposition 22 (`prop:below`)**: If `d < a`, not every vertical tile is a top tile;
in particular, for `k = 3`, no Type H1 tiling exists. -/
theorem proposition22_below :
    (∀ {a b d : ℤ} {k : ℕ} {t : Fin k → Finset Cell} {i₀ : Fin k} {κ : Fin k → GridIso},
      TypeH1 a b d t i₀ κ → 2 ≤ k → d < a → ∃ i, i ≠ i₀ ∧ i ∉ topTiles b t i₀) ∧
    (∀ {a b d : ℤ} {t : Fin 3 → Finset Cell} {i₀ : Fin 3} {κ : Fin 3 → GridIso},
      TypeH1 a b d t i₀ κ → False) :=
  ⟨fun H hk hda => H.proposition28 hk hda, fun H => H.proposition27⟩

/-- **Corollary 23 (`cor:toptwo`)**: For `k = 5` in Type H1, `d < a` and the number of
top tiles is 2 or 3. -/
theorem corollary23_toptwo {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH1 a b d t i₀ κ) :
    d < a ∧ ((topTiles b t i₀).card = 2 ∨ (topTiles b t i₀).card = 3) :=
  ⟨(H.corollary23 (by norm_num) (by decide)).2.1, H.corollary29⟩

/-! ## Lemma 24 (`lem:bottom`): Bottom tiles and thick spines -/

/-- Uniqueness and bounds of `FullRows (t i₀) a s` for any `Frame`. -/
theorem fullRows_unique {a b d : ℤ} {k : ℕ} {t : Fin k → Finset Cell} {i₀ : Fin k}
    {κ : Fin k → GridIso} (F : Frame a b d t i₀ κ) {s : ℤ} (hs : FullRows (t i₀) a s) :
    1 ≤ s ∧ s ≤ d - 1 ∧ ∀ s', FullRows (t i₀) a s' → s' = s := by
  obtain ⟨s₀, hs₀1, hs₀d, hs₀⟩ := F.exists_fullRows
  have huniq : ∀ s', FullRows (t i₀) a s' → s' = s₀ := by
    intro s' hs'
    rcases lt_trichotomy s' s₀ with h | h | h
    · obtain ⟨hs'1, -, x, hx0, hxa, hx⟩ := hs'
      exact absurd (hs₀.2.1 x s' hx0 hxa hs'1 h) hx
    · exact h
    · obtain ⟨hs₀1, -, x, hx0, hxa, hx⟩ := hs₀
      exact absurd (hs'.2.1 x s₀ hx0 hxa hs₀1 h) hx
  have heq := huniq s hs
  subst heq
  exact ⟨hs₀1, hs₀d, huniq⟩

/-- **Lemma 24 (`lem:bottom`)**: For any `s` with `FullRows (t i₀) a s` (which exists and
is unique), `1 ≤ s ≤ d - 1`, and parts (a), (b), (c), (d) hold, including `colCount (t i₀) c = s`
for every thick-spine column `c` of a bottom tile. -/
theorem lemma24_bottom {a b d : ℤ} {k : ℕ} {t : Fin k → Finset Cell} {i₀ : Fin k}
    {κ : Fin k → GridIso} (H : TypeH1 a b d t i₀ κ) (hk : 2 ≤ k) :
    (∃! s : ℤ, FullRows (t i₀) a s) ∧
    ∀ {s : ℤ}, FullRows (t i₀) a s →
      (1 ≤ s ∧ s ≤ d - 1) ∧
      -- (a)
      ((∀ i, i ≠ i₀ → s ≤ (κ i).boxY a) ∧
        (∀ i, i ≠ i₀ → ((∃ x : ℤ, (x, s) ∈ t i) ↔ (κ i).boxY a = s)) ∧
        ∃ i, i ≠ i₀ ∧ (κ i).boxY a = s) ∧
      -- (b) thick spine
      (∀ i, i ≠ i₀ → ∀ j y : ℤ, 0 ≤ j → j < s →
        (κ i).boxY a ≤ y → y < (κ i).boxY a + a →
        ((if (κ i).negX then -j else j) + (κ i).shift.1, y) ∈ t i) ∧
      -- (c) and (d)
      (∀ i, i ≠ i₀ → (κ i).boxY a = s → ∀ j : ℤ, 0 ≤ j → j < s →
        let c := (if (κ i).negX then -j else j) + (κ i).shift.1
        (∀ y : ℤ, (c, y) ∈ t i₀ ↔ 0 ≤ y ∧ y < s) ∧
        colCount (t i₀) c = s ∧
        ∀ i', i' ≠ i₀ →
          rowCount (t i') ((if (κ i').negY then -c else c) + (κ i').shift.2) = s) := by
  obtain ⟨s₀, -, -, hs₀⟩ := H.frame.exists_fullRows
  refine ⟨⟨s₀, hs₀, fun s' hs' => (fullRows_unique H.frame hs₀).2.2 s' hs'⟩, fun {s} hs => ?_⟩
  obtain ⟨hs1, hsd, -⟩ := fullRows_unique H.frame hs
  refine ⟨⟨hs1, hsd⟩, H.lemma30a hk hs,
    fun i hi j y hj0 hjs hy0 hya => H.frame.thick_spine hs (H.vert i hi) j y hj0 hjs hy0 hya,
    fun i hi hbot j hj0 hjs => ?_⟩
  obtain ⟨hiff, hrc⟩ := H.lemma30cd hk hs hi hbot j hj0 hjs
  refine ⟨hiff, ?_, hrc⟩
  simpa using Layout31.colCount_of_interval (by omega) hiff

/-! ## Proposition 25 (`prop:layout`) through Proposition 29 (`prop:long`): Case (II.2) with `h > d` -/

/-- Helper: column count of column `0` in `Layout31` for all 4 wall cases (Proposition 25(v)). -/
private theorem layout31_col0_formula {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ : Fin 5}
    {κ : Fin 5 → GridIso} {w₁ w₂ z₁ z₂ : Fin 5} (L : Layout31 a b d t i₀ κ w₁ w₂ z₁ z₂) :
    ((κ z₁).negX = false ∧ (κ w₁).negX = false →
      colCount (t i₀) 0 = b - a - a ∧ (κ z₁).boxY a = b - a - a) ∧
    (((κ z₁).negX = false ∧ (κ w₁).negX = true) ∨ ((κ z₁).negX = true ∧ (κ w₁).negX = false) →
      colCount (t i₀) 0 = b - a - rowCount (t i₀) (d - 1)) ∧
    ((κ z₁).negX = true ∧ (κ w₁).negX = true →
      colCount (t i₀) 0 = a + (b - a) - 2 * rowCount (t i₀) (d - 1)) := by
  refine ⟨fun ⟨hz, hw⟩ => by obtain ⟨h1, h2⟩ := L.lemma32d_A hz hw; exact ⟨h1.trans h2, h2⟩, fun h => ?_, fun ⟨hz, hw⟩ => ?_⟩
  · rcases h with ⟨hz, hw⟩ | ⟨hz, hw⟩
    · obtain ⟨h1, h2, -⟩ := L.lemma32d_B hz hw
      omega
    · obtain ⟨h1, -⟩ := L.lemma32d_C hz hw
      omega
  · obtain ⟨-, ht, hu0, -, hh⟩ := L.lemma32d_D hz hw
    omega

/-- **Proposition 25 (`prop:layout`)**: Complete statement including (i)–(vi),
specifically adding the two-tile row sum in (iv) and the wall-column & top-row sums in (v). -/
theorem proposition25_layout {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH1 a b d t i₀ κ) (hlong : d < b - a) :
    -- (i)
    (d < a ∧ a ≤ 2 * d ∧ b ≤ 5 * d - 1) ∧
    -- (ii)–(vi)
    ∃ w₁ w₂ z₁ z₂ : Fin 5,
      Layout31 a b d t i₀ κ w₁ w₂ z₁ z₂ ∧
      -- (ii) exact boxes via xSpan/ySpan, top-tile assignment, and y_i bounds
      (boundingBox (t z₁) = Finset.Ico 0 d ×ˢ Finset.Ico ((κ z₁).boxY a) ((κ z₁).boxY a + a) ∧
       boundingBox (t z₂) = Finset.Ico (a - d) a ×ˢ Finset.Ico ((κ z₂).boxY a) ((κ z₂).boxY a + a) ∧
       boundingBox (t w₁) = Finset.Ico 0 d ×ˢ Finset.Ico (b - a) b ∧
       boundingBox (t w₂) = Finset.Ico (a - d) a ×ˢ Finset.Ico (b - a) b ∧
       (1 ≤ (κ z₁).boxY a ∧ b - a - a ≤ (κ z₁).boxY a ∧ (κ z₁).boxY a ≤ d) ∧
       (1 ≤ (κ z₂).boxY a ∧ b - a - a ≤ (κ z₂).boxY a ∧ (κ z₂).boxY a ≤ d) ∧
       (w₁ ∈ topTiles b t i₀ ∧ w₂ ∈ topTiles b t i₀ ∧
        z₁ ∉ topTiles b t i₀ ∧ z₂ ∉ topTiles b t i₀)) ∧
      -- (iii) forced subrectangles
      ((∀ x y : ℤ, 0 ≤ x → x < a - d → d ≤ y → y < b - a → (x, y) ∈ t z₁) ∧
       (∀ x y : ℤ, d ≤ x → x < a → d ≤ y → y < b - a → (x, y) ∈ t z₂) ∧
       (∀ x y : ℤ, 0 ≤ x → x < a - d → (κ z₁).boxY a + a ≤ y → y < b → (x, y) ∈ t w₁) ∧
       (∀ x y : ℤ, d ≤ x → x < a → (κ z₂).boxY a + a ≤ y → y < b → (x, y) ∈ t w₂)) ∧
      -- (iv) row sum in [d, h)
      (∀ r : ℤ, d ≤ r → r < b - a → rowCount (t z₁) r + rowCount (t z₂) r = a) ∧
      -- (v) wall column formulas (col 0 and col a - 1) and top-row sum
      (((κ z₁).negX = false ∧ (κ w₁).negX = false →
          colCount (t i₀) 0 = b - a - a ∧ (κ z₁).boxY a = b - a - a) ∧
       (((κ z₁).negX = false ∧ (κ w₁).negX = true) ∨ ((κ z₁).negX = true ∧ (κ w₁).negX = false) →
          colCount (t i₀) 0 = b - a - rowCount (t i₀) (d - 1)) ∧
       ((κ z₁).negX = true ∧ (κ w₁).negX = true →
          colCount (t i₀) 0 = a + (b - a) - 2 * rowCount (t i₀) (d - 1)) ∧
       ((κ z₂).negX = true ∧ (κ w₂).negX = true →
          colCount (t i₀) (a - 1) = b - a - a ∧ (κ z₂).boxY a = b - a - a) ∧
       (((κ z₂).negX = true ∧ (κ w₂).negX = false) ∨ ((κ z₂).negX = false ∧ (κ w₂).negX = true) →
          colCount (t i₀) (a - 1) = b - a - rowCount (t i₀) (d - 1)) ∧
       ((κ z₂).negX = false ∧ (κ w₂).negX = false →
          colCount (t i₀) (a - 1) = a + (b - a) - 2 * rowCount (t i₀) (d - 1)) ∧
       (rowCount (t w₁) (b - 1) = colCount (t i₀) 0 ∨
          rowCount (t w₁) (b - 1) = colCount (t i₀) (a - 1)) ∧
       (rowCount (t w₂) (b - 1) = colCount (t i₀) 0 ∨
          rowCount (t w₂) (b - 1) = colCount (t i₀) (a - 1)) ∧
       rowCount (t w₁) (b - 1) + rowCount (t w₂) (b - 1) = a) ∧
      -- (vi)
      ¬ ((κ z₁).boxY a = b - a - a ∧ (κ z₂).boxY a = b - a - a) := by
  obtain ⟨h1, w₁, w₂, z₁, z₂, L⟩ := proposition31 H hlong
  have hn := L.nums
  have F := H.frame
  refine ⟨h1, w₁, w₂, z₁, z₂, L, ?_, L.prop31_iii, ?_, ?_, L.prop31_vi⟩
  · have hbox : ∀ i, (κ i).swap = true →
        boundingBox (t i) = Finset.Ico ((κ i).boxX d) ((κ i).boxX d + d) ×ˢ
          Finset.Ico ((κ i).boxY a) ((κ i).boxY a + a) := fun i hi => by
      obtain ⟨-, hx, hy, -, -⟩ := F.vertical_spine hi
      rw [boundingBox, hx, hy]
    refine ⟨?_, ?_, ?_, ?_, L.z₁box.2, L.z₂box.2, ?_, ?_, ?_, ?_⟩
    · rw [hbox z₁ L.vz₁, L.z₁box.1, zero_add]
    · rw [hbox z₂ L.vz₂, L.z₂box.1, sub_add_cancel]
    · rw [hbox w₁ L.vw₁, L.w₁box.1, L.w₁box.2, zero_add, sub_add_cancel]
    · rw [hbox w₂ L.vw₂, L.w₂box.1, L.w₂box.2, sub_add_cancel, sub_add_cancel]
    · classical
      simp only [topTiles, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨L.ne.1.1.symm, 0, by
        rcases L.top_row 0 le_rfl (by omega) with h | h
        · exact h
        · have := L.bw₂ h; omega⟩
    · classical
      simp only [topTiles, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨L.ne.1.2.1.symm, a - 1, by
        rcases L.top_row (a - 1) (by omega) (by omega) with h | h
        · have := L.bw₁ h; omega
        · exact h⟩
    · classical
      simp only [topTiles, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨_, x, hx⟩
      have := L.bz₁ hx; have := L.z₁box; omega
    · classical
      simp only [topTiles, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨_, x, hx⟩
      have := L.bz₂ hx; have := L.z₂box; omega
  · intro r hr1 hr2
    have hsum := sum_rowCount_of_cover t F.disjoint F.cover (by omega) (y := r) (by omega) (by omega)
    rw [L.sum_eq] at hsum
    have hT0 : rowCount (t i₀) r = 0 := Prop61.rowCount_eq_zero fun c hc h => by
      have := L.bT hc; omega
    have hW1 : rowCount (t w₁) r = 0 := Prop61.rowCount_eq_zero fun c hc h => by
      have := L.bw₁ hc; omega
    have hW2 : rowCount (t w₂) r = 0 := Prop61.rowCount_eq_zero fun c hc h => by
      have := L.bw₂ hc; omega
    omega
  · have hL0 := layout31_col0_formula L
    have hR0 := layout31_col0_formula L.mirror
    simp only [colCount_image_flipX, rowCount_image_flipX, sub_zero,
      Layout31.mir_negX L.vz₂, Layout31.mir_negX L.vw₂, Layout31.mir_boxY L.vz₂] at hR0
    have htopCount : ∀ w, (κ w).swap = true → (κ w).boxY a = b - a →
        rowCount (t w) (b - 1) = colCount (t i₀) 0 ∨
          rowCount (t w) (b - 1) = colCount (t i₀) (a - 1) := by
      intro w hvw hwY
      cases hny : (κ w).negY
      · right
        have h := F.vertical_rowCount hvw (a - 1)
        unfold GridIso.boxY at hwY
        simp only [hny, Bool.false_eq_true, ite_false] at hwY h
        rwa [show a - 1 + (κ w).shift.2 = b - 1 by omega] at h
      · left
        have h := F.vertical_rowCount hvw 0
        unfold GridIso.boxY at hwY
        simp only [hny, ite_true, neg_zero, zero_add] at hwY h
        rwa [show (κ w).shift.2 = b - 1 by omega] at h
    have htopSum : rowCount (t w₁) (b - 1) + rowCount (t w₂) (b - 1) = a := by
      have hsum := sum_rowCount_of_cover t F.disjoint F.cover (by omega)
        (y := b - 1) (by omega) (by omega)
      rw [L.sum_eq] at hsum
      have hT0 : rowCount (t i₀) (b - 1) = 0 := Prop61.rowCount_eq_zero fun c hc h => by
        have := L.bT hc; omega
      have hZ1 : rowCount (t z₁) (b - 1) = 0 := Prop61.rowCount_eq_zero fun c hc h => by
        have := L.bz₁ hc; have := L.z₁box; omega
      have hZ2 : rowCount (t z₂) (b - 1) = 0 := Prop61.rowCount_eq_zero fun c hc h => by
        have := L.bz₂ hc; have := L.z₂box; omega
      omega
    refine ⟨hL0.1, hL0.2.1, hL0.2.2,
      fun ⟨hz, hw⟩ => hR0.1 ⟨by simp [hz], by simp [hw]⟩,
      fun h => hR0.2.1 (by rcases h with ⟨hz, hw⟩ | ⟨hz, hw⟩ <;> simp [hz, hw]),
      fun ⟨hz, hw⟩ => hR0.2.2 ⟨by simp [hz], by simp [hw]⟩,
      htopCount w₁ L.vw₁ L.w₁box.2, htopCount w₂ L.vw₂ L.w₂box.2, htopSum⟩

/-- **Lemma 26 (`lem:walls`)**: Complete statement of parts (a)–(e) in `Layout31`, including
fullness of `[0, d)` in row `b - 1` for inner `W₁` (and `[a - d, a)` for inner `W₂`) with
the matching end column of `T` full in (c), and part (e). -/
theorem lemma26_walls {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ : Fin 5}
    {κ : Fin 5 → GridIso} {w₁ w₂ z₁ z₂ : Fin 5} (L : Layout31 a b d t i₀ κ w₁ w₂ z₁ z₂) :
    -- (a)
    ((∀ y : ℤ, (0, y) ∈ t i₀ ↔ 0 ≤ y ∧ y < colCount (t i₀) 0) ∧
      (∀ y : ℤ, (a - 1, y) ∈ t i₀ ↔ 0 ≤ y ∧ y < colCount (t i₀) (a - 1))) ∧
    -- (b)
    ((κ z₁).boxY a ≤ colCount (t i₀) 0 ∧
      (∃ ρ : ℤ, b - a ≤ ρ ∧ ρ < b ∧
        (∀ y : ℤ, (0, y) ∈ t z₁ ↔ colCount (t i₀) 0 ≤ y ∧ y < ρ) ∧
        (∀ y : ℤ, (0, y) ∈ t w₁ ↔ ρ ≤ y ∧ y < b)) ∧
      (κ z₂).boxY a ≤ colCount (t i₀) (a - 1) ∧
      (∃ ρ : ℤ, b - a ≤ ρ ∧ ρ < b ∧
        (∀ y : ℤ, (a - 1, y) ∈ t z₂ ↔ colCount (t i₀) (a - 1) ≤ y ∧ y < ρ) ∧
        (∀ y : ℤ, (a - 1, y) ∈ t w₂ ↔ ρ ≤ y ∧ y < b))) ∧
    -- (c) end rows of vertical tiles, and W₁/W₂ outer & inner in row b - 1
    ((∀ i, i ≠ i₀ → ∀ j : ℤ,
        (((if (κ i).negX then -j else j) + (κ i).shift.1, (κ i).boxY a + a - 1) ∈ t i ↔
          0 ≤ j ∧ j < (if (κ i).negY then colCount (t i₀) 0 else colCount (t i₀) (a - 1))) ∧
        (((if (κ i).negX then -j else j) + (κ i).shift.1, (κ i).boxY a) ∈ t i ↔
          0 ≤ j ∧ j < (if (κ i).negY then colCount (t i₀) (a - 1) else colCount (t i₀) 0))) ∧
      ((κ w₁).negX = false →
        let u := if (κ w₁).negY then colCount (t i₀) 0 else colCount (t i₀) (a - 1)
        ∀ x : ℤ, (x, b - 1) ∈ t w₁ ↔ 0 ≤ x ∧ x < u) ∧
      ((κ w₁).negX = true →
        (∀ x : ℤ, 0 ≤ x → x < d → (x, b - 1) ∈ t w₁) ∧
        (if (κ w₁).negY then colCount (t i₀) 0 else colCount (t i₀) (a - 1)) = d) ∧
      ((κ w₂).negX = true →
        let u := if (κ w₂).negY then colCount (t i₀) 0 else colCount (t i₀) (a - 1)
        ∀ x : ℤ, (x, b - 1) ∈ t w₂ ↔ a - u ≤ x ∧ x < a) ∧
      ((κ w₂).negX = false →
        (∀ x : ℤ, a - d ≤ x → x < a → (x, b - 1) ∈ t w₂) ∧
        (if (κ w₂).negY then colCount (t i₀) 0 else colCount (t i₀) (a - 1)) = d)) ∧
    -- (d) cases A, B, C, D at column 0 and A', B', C', D' at column a - 1
    (((κ z₁).negX = false → (κ w₁).negX = false →
        colCount (t i₀) 0 = (κ z₁).boxY a ∧ (κ z₁).boxY a = b - a - a) ∧
     ((κ z₁).negX = false → (κ w₁).negX = true →
        colCount (t i₀) 0 = (κ z₁).boxY a ∧
        rowCount (t i₀) (d - 1) = b - a - (κ z₁).boxY a ∧
        ((∀ x : ℤ, (x, d - 1) ∈ t i₀ ↔ 0 ≤ x ∧ x < rowCount (t i₀) (d - 1)) ∨
          ∀ x : ℤ, (x, d - 1) ∈ t i₀ ↔ a - rowCount (t i₀) (d - 1) ≤ x ∧ x < a)) ∧
     ((κ z₁).negX = true → (κ w₁).negX = false →
        rowCount (t i₀) (d - 1) = b - a - colCount (t i₀) 0 ∧
        ∀ x : ℤ, (x, d - 1) ∈ t i₀ ↔
          colCount (t i₀) 0 ≤ (if (κ z₁).negY then -x else x) + (κ z₁).shift.2 ∧
            (if (κ z₁).negY then -x else x) + (κ z₁).shift.2 < b - a) ∧
     ((κ z₁).negX = true → (κ w₁).negX = true →
        (κ z₁).boxY a = b - a - a ∧ rowCount (t i₀) (d - 1) = a ∧
        colCount (t i₀) 0 = d ∧ colCount (t i₀) (a - 1) = d ∧ b - a = a + d) ∧
     ((κ z₂).negX = true → (κ w₂).negX = true →
        colCount (t i₀) (a - 1) = (κ z₂).boxY a ∧ (κ z₂).boxY a = b - a - a) ∧
     ((κ z₂).negX = true → (κ w₂).negX = false →
        colCount (t i₀) (a - 1) = (κ z₂).boxY a ∧
        rowCount (t i₀) (d - 1) = b - a - (κ z₂).boxY a ∧
        ((∀ x : ℤ, (x, d - 1) ∈ t i₀ ↔ 0 ≤ x ∧ x < rowCount (t i₀) (d - 1)) ∨
          ∀ x : ℤ, (x, d - 1) ∈ t i₀ ↔ a - rowCount (t i₀) (d - 1) ≤ x ∧ x < a)) ∧
     ((κ z₂).negX = false → (κ w₂).negX = true →
        rowCount (t i₀) (d - 1) = b - a - colCount (t i₀) (a - 1) ∧
        ∀ x : ℤ, (x, d - 1) ∈ t i₀ ↔
          colCount (t i₀) (a - 1) ≤ (if (κ z₂).negY then -x else x) + (κ z₂).shift.2 ∧
            (if (κ z₂).negY then -x else x) + (κ z₂).shift.2 < b - a) ∧
     ((κ z₂).negX = false → (κ w₂).negX = false →
        (κ z₂).boxY a = b - a - a ∧ rowCount (t i₀) (d - 1) = a ∧
        colCount (t i₀) 0 = d ∧ colCount (t i₀) (a - 1) = d ∧ b - a = a + d)) ∧
    -- (e)
    (((0, d - 1) ∈ t i₀ → colCount (t i₀) 0 = d) ∧
      ((a - 1, d - 1) ∈ t i₀ → colCount (t i₀) (a - 1) = d)) := by
  have hn := L.nums
  have hu0 := L.u₀_bounds
  have hu1 := L.u₁_bounds
  have hW1_outer : (κ w₁).negX = false →
      ∀ x : ℤ, (x, b - 1) ∈ t w₁ ↔
        0 ≤ x ∧ x < (if (κ w₁).negY then colCount (t i₀) 0 else colCount (t i₀) (a - 1)) := by
    intro hw x
    rw [L.w₁_outer hw, Layout31.ord_top _ _ _ L.w₁box.2]
    cases (κ w₁).negY <;> simp [L.col0_T, L.colA_T]
  have hW1_inner : (κ w₁).negX = true →
      (∀ x : ℤ, 0 ≤ x → x < d → (x, b - 1) ∈ t w₁) ∧
      (if (κ w₁).negY then colCount (t i₀) 0 else colCount (t i₀) (a - 1)) = d := by
    intro hw
    have h0 : (0, b - 1) ∈ t w₁ := by
      rcases L.top_row 0 le_rfl (by omega) with h | h
      · exact h
      · have := L.bw₂ h; omega
    rw [L.w₁_inner hw, Layout31.ord_top _ _ _ L.w₁box.2, sub_zero] at h0
    have hmatch : (if (κ w₁).negY then colCount (t i₀) 0 else colCount (t i₀) (a - 1)) = d := by
      cases hny : (κ w₁).negY <;> simp only [hny, Bool.false_eq_true, ite_true, ite_false] at h0 ⊢
      · have := (L.colA_T _).1 h0; omega
      · have := (L.col0_T _).1 h0; omega
    refine ⟨fun x hx0 hxd => ?_, hmatch⟩
    rw [L.w₁_inner hw, Layout31.ord_top _ _ _ L.w₁box.2]
    cases hny : (κ w₁).negY <;> simp only [hny, Bool.false_eq_true, ite_true, ite_false] at hmatch ⊢
    · rw [L.colA_T]; omega
    · rw [L.col0_T]; omega
  have hW2_outer : (κ w₂).negX = true →
      ∀ x : ℤ, (x, b - 1) ∈ t w₂ ↔
        a - (if (κ w₂).negY then colCount (t i₀) 0 else colCount (t i₀) (a - 1)) ≤ x ∧ x < a := by
    intro hw x
    rw [L.w₂_outer hw, Layout31.ord_top _ _ _ L.w₂box.2]
    cases (κ w₂).negY <;> simp [L.col0_T, L.colA_T] <;> omega
  have hW2_inner : (κ w₂).negX = false →
      (∀ x : ℤ, a - d ≤ x → x < a → (x, b - 1) ∈ t w₂) ∧
      (if (κ w₂).negY then colCount (t i₀) 0 else colCount (t i₀) (a - 1)) = d := by
    intro hw
    have h0 : (a - 1, b - 1) ∈ t w₂ := by
      rcases L.top_row (a - 1) (by omega) (by omega) with h | h
      · have := L.bw₁ h; omega
      · exact h
    rw [L.w₂_inner hw, Layout31.ord_top _ _ _ L.w₂box.2,
      show a - 1 - (a - d) = d - 1 by ring] at h0
    have hmatch : (if (κ w₂).negY then colCount (t i₀) 0 else colCount (t i₀) (a - 1)) = d := by
      cases hny : (κ w₂).negY <;> simp only [hny, Bool.false_eq_true, ite_true, ite_false] at h0 ⊢
      · have := (L.colA_T _).1 h0; omega
      · have := (L.col0_T _).1 h0; omega
    refine ⟨fun x hxd hxa => ?_, hmatch⟩
    rw [L.w₂_inner hw, Layout31.ord_top _ _ _ L.w₂box.2]
    cases hny : (κ w₂).negY <;> simp only [hny, Bool.false_eq_true, ite_true, ite_false] at hmatch ⊢
    · rw [L.colA_T]; omega
    · rw [L.col0_T]; omega
  have hA' : (κ z₂).negX = true → (κ w₂).negX = true →
      colCount (t i₀) (a - 1) = (κ z₂).boxY a ∧ (κ z₂).boxY a = b - a - a := by
    intro hz hw
    have h := L.mirror.lemma32d_A (Layout31.mirror_negX L.vz₂ hz) (Layout31.mirror_negX L.vw₂ hw)
    simpa [colCount_image_flipX, Layout31.mir_boxY L.vz₂] using h
  have hB' : (κ z₂).negX = true → (κ w₂).negX = false →
      colCount (t i₀) (a - 1) = (κ z₂).boxY a ∧
      rowCount (t i₀) (d - 1) = b - a - (κ z₂).boxY a ∧
      ((∀ x : ℤ, (x, d - 1) ∈ t i₀ ↔ 0 ≤ x ∧ x < rowCount (t i₀) (d - 1)) ∨
        ∀ x : ℤ, (x, d - 1) ∈ t i₀ ↔ a - rowCount (t i₀) (d - 1) ≤ x ∧ x < a) := by
    intro hz hw
    have h := L.mirror.lemma32d_B (Layout31.mirror_negX L.vz₂ hz) (Layout31.mirror_negX L.vw₂ hw)
    simp only [colCount_image_flipX, rowCount_image_flipX, sub_zero,
      Layout31.mir_boxY L.vz₂] at h
    refine ⟨h.1, h.2.1, ?_⟩
    rcases h.2.2 with hL | hR
    · right; intro x
      have hx := hL (a - 1 - x)
      rw [GridIso.mem_image_iff] at hx
      simp only [GridIso.flipX, GridIso.inv, GridIso.apply, Bool.false_eq_true,
        ite_true, ite_false, neg_zero, add_zero, show -(a - 1 - x) + (a - 1) = x by omega] at hx
      rw [hx]; omega
    · left; intro x
      have hx := hR (a - 1 - x)
      rw [GridIso.mem_image_iff] at hx
      simp only [GridIso.flipX, GridIso.inv, GridIso.apply, Bool.false_eq_true,
        ite_true, ite_false, neg_zero, add_zero, show -(a - 1 - x) + (a - 1) = x by omega] at hx
      rw [hx]; omega
  have hC' : (κ z₂).negX = false → (κ w₂).negX = true →
      rowCount (t i₀) (d - 1) = b - a - colCount (t i₀) (a - 1) ∧
      ∀ x : ℤ, (x, d - 1) ∈ t i₀ ↔
        colCount (t i₀) (a - 1) ≤ (if (κ z₂).negY then -x else x) + (κ z₂).shift.2 ∧
          (if (κ z₂).negY then -x else x) + (κ z₂).shift.2 < b - a := by
    intro hz hw
    have h := L.mirror.lemma32d_C (Layout31.mirror_negX L.vz₂ hz) (Layout31.mirror_negX L.vw₂ hw)
    simp only [colCount_image_flipX, rowCount_image_flipX, sub_zero] at h
    refine ⟨h.1, fun x => ?_⟩
    have hny : ((GridIso.flipX a).comp ((κ z₂).comp (GridIso.flipX a))).negY = !(κ z₂).negY := by
      simp [GridIso.flipX, GridIso.comp, L.vz₂]
    have hsh : ((GridIso.flipX a).comp ((κ z₂).comp (GridIso.flipX a))).shift.2 =
        (if (κ z₂).negY then -(a - 1) else (a - 1)) + (κ z₂).shift.2 := by
      simp [GridIso.flipX, GridIso.comp, GridIso.apply, L.vz₂]
    have hx := h.2 (a - 1 - x)
    rw [hny, hsh, GridIso.mem_image_iff] at hx
    simp only [GridIso.flipX, GridIso.inv, GridIso.apply, Bool.false_eq_true,
      ite_true, ite_false, neg_zero, add_zero, show -(a - 1 - x) + (a - 1) = x by omega] at hx
    rw [hx]
    cases (κ z₂).negY <;> simp <;> constructor <;> intro ⟨h1, h2⟩ <;> omega
  have hD' : (κ z₂).negX = false → (κ w₂).negX = false →
      (κ z₂).boxY a = b - a - a ∧ rowCount (t i₀) (d - 1) = a ∧
      colCount (t i₀) 0 = d ∧ colCount (t i₀) (a - 1) = d ∧ b - a = a + d := by
    intro hz hw
    have h := L.mirror.lemma32d_D (Layout31.mirror_negX L.vz₂ hz) (Layout31.mirror_negX L.vw₂ hw)
    simp only [colCount_image_flipX, rowCount_image_flipX, sub_zero,
      show a - 1 - (a - 1) = 0 by ring, Layout31.mir_boxY L.vz₂] at h
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2⟩
  refine ⟨L.lemma32a, ⟨L.y₁_le, L.col0, L.y₂_le, L.colA⟩,
    ⟨fun i hi j => lemma36c L.h1 hi j, hW1_outer, hW1_inner, hW2_outer, hW2_inner⟩,
    ⟨L.lemma32d_A, L.lemma32d_B, L.lemma32d_C, L.lemma32d_D, hA', hB', hC', hD'⟩,
    ⟨fun h => by have := (L.col0_T (d - 1)).1 h; omega,
      fun h => by have := (L.colA_T (d - 1)).1 h; omega⟩⟩

/-- **Proposition 27 (`prop:pairs`)**: In `Layout31`, the pairs AA', any pair with D or D',
BB', and CC' (in particular when `a - d ≥ d - 1`) do not occur. -/
theorem proposition27_pairs {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ : Fin 5}
    {κ : Fin 5 → GridIso} {w₁ w₂ z₁ z₂ : Fin 5} (L : Layout31 a b d t i₀ κ w₁ w₂ z₁ z₂) :
    ¬ ((κ z₁).negX = false ∧ (κ w₁).negX = false ∧ (κ z₂).negX = true ∧ (κ w₂).negX = true) ∧
    ¬ ((κ z₁).negX = true ∧ (κ w₁).negX = true) ∧
    ¬ ((κ z₂).negX = false ∧ (κ w₂).negX = false) ∧
    ¬ ((κ z₁).negX = false ∧ (κ w₁).negX = true ∧ (κ z₂).negX = true ∧ (κ w₂).negX = false) ∧
    ¬ ((κ z₁).negX = true ∧ (κ w₁).negX = false ∧ (κ z₂).negX = false ∧ (κ w₂).negX = true) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => L.excl_AA h1 h2 h3 h4,
   fun ⟨h1, h2⟩ => L.excl_D h1 h2,
   fun ⟨h1, h2⟩ => L.mirror.excl_D (Layout31.mirror_negX L.vz₂ h1) (Layout31.mirror_negX L.vw₂ h2),
   fun ⟨h1, h2, h3, h4⟩ => L.excl_BB h1 h2 h3 h4,
   fun ⟨h1, h2, h3, h4⟩ => L.excl_CC h1 h2 h3 h4⟩

/-- **Lemma 28 (`lem:inner`)**: In `Layout31`, if `W₁` or `W₂` is inner, then `a = 2 d`. -/
theorem lemma28_inner {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ : Fin 5}
    {κ : Fin 5 → GridIso} {w₁ w₂ z₁ z₂ : Fin 5} (L : Layout31 a b d t i₀ κ w₁ w₂ z₁ z₂)
    (h : (κ w₁).negX = true ∨ (κ w₂).negX = false) : a = 2 * d :=
  L.lemma32a_inner h

/-- **Proposition 29 (`prop:long`)**: `Layout31` does not occur, and in Case (II.2) with
`k = 5`, `2 ≤ d < a` and `a + 2 ≤ b ≤ a + d` (so `b - a ≤ d`). -/
theorem proposition29_long :
    (∀ {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ : Fin 5} {κ : Fin 5 → GridIso}
      {w₁ w₂ z₁ z₂ : Fin 5}, Layout31 a b d t i₀ κ w₁ w₂ z₁ z₂ → False) ∧
    (∀ {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ : Fin 5} {κ : Fin 5 → GridIso},
      TypeH1 a b d t i₀ κ → 2 ≤ d ∧ d < a ∧ a + 2 ≤ b ∧ b ≤ a + d) :=
  ⟨fun L => L.absurd, fun H => corollary35 H⟩

/-! ## Lemma 30 (`lem:shortwalls`) through Proposition 33 (`prop:ii2`): Case (II.2) with `h ≤ d` -/

/-- **Lemma 30 (`lem:shortwalls`)**: Complete statement of parts (a)–(f) for `TypeH1`
with `k = 5`, `d < a`, `b - a ≤ d`, closing every missing clause:
common spine rows (`≥ 2`), disjoint thick spines, exclusive wall states at both walls,
full-row and `γ`/`γ'` implications in (e), and thick-spine exclusion in (f). -/
theorem lemma30_shortwalls {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH1 a b d t i₀ κ) (hda : d < a) (hh : b - a ≤ d)
    {s : ℤ} (hs : FullRows (t i₀) a s) :
    -- (a) ranges, common spine rows (>= 2), distinct spine columns, disjoint thick spines
    ((∀ i, i ≠ i₀ → s ≤ (κ i).boxY a ∧ (κ i).boxY a ≤ b - a) ∧
      (b - a + 2 ≤ a + s) ∧
      (∀ i, i ≠ i₀ → ∀ r : ℤ, b - a ≤ r → r < a + s → ((κ i).shift.1, r) ∈ t i) ∧
      (∀ i j, i ≠ i₀ → j ≠ i₀ → i ≠ j → (κ i).shift.1 ≠ (κ j).shift.1) ∧
      (∀ i j, i ≠ i₀ → j ≠ i₀ → i ≠ j →
        ∀ j₁ j₂ : ℤ, 0 ≤ j₁ → j₁ < s → 0 ≤ j₂ → j₂ < s →
          (if (κ i).negX then -j₁ else j₁) + (κ i).shift.1 ≠
            (if (κ j).negX then -j₂ else j₂) + (κ j).shift.1)) ∧
    -- (b) T on walls
    ((∀ y : ℤ, (0, y) ∈ t i₀ ↔ 0 ≤ y ∧ y < colCount (t i₀) 0) ∧
      (∀ y : ℤ, (a - 1, y) ∈ t i₀ ↔ 0 ≤ y ∧ y < colCount (t i₀) (a - 1))) ∧
    -- (c) end rows of vertical tiles
    (∀ i, i ≠ i₀ → ∀ j : ℤ,
      (((if (κ i).negX then -j else j) + (κ i).shift.1, (κ i).boxY a + a - 1) ∈ t i ↔
        0 ≤ j ∧ j < (if (κ i).negY then colCount (t i₀) 0 else colCount (t i₀) (a - 1))) ∧
      (((if (κ i).negX then -j else j) + (κ i).shift.1, (κ i).boxY a) ∈ t i ↔
        0 ≤ j ∧ j < (if (κ i).negY then colCount (t i₀) (a - 1) else colCount (t i₀) 0))) ∧
    -- (d) exclusive wall states at col 0 and col a - 1 (with t = h - u formula)
    ((let α := CaseII2.WallAlpha a b d t i₀ κ 0 0 false
      let β := CaseII2.WallBeta a b d t i₀ κ 0 0 false
      let γ := CaseII2.WallGamma a b d t i₀ κ 0 0 false
      (α ∨ β ∨ γ) ∧ ¬ (α ∧ β) ∧ ¬ (α ∧ γ) ∧ ¬ (β ∧ γ) ∧
      ((β ∨ γ) → rowCount (t i₀) (d - 1) = b - a - colCount (t i₀) 0)) ∧
     (let α' := CaseII2.WallAlpha a b d t i₀ κ (a - d) (a - 1) true
      let β' := CaseII2.WallBeta a b d t i₀ κ (a - d) (a - 1) true
      let γ' := CaseII2.WallGamma a b d t i₀ κ (a - d) (a - 1) true
      (α' ∨ β' ∨ γ') ∧ ¬ (α' ∧ β') ∧ ¬ (α' ∧ γ') ∧ ¬ (β' ∧ γ') ∧
      ((β' ∨ γ') → rowCount (t i₀) (d - 1) = b - a - colCount (t i₀) (a - 1)))) ∧
    -- (e) u₀, u₁ ≤ h; full top row of a top tile forces h = d and alpha/alpha'; γ → α', γ' → α
    ((colCount (t i₀) 0 ≤ b - a ∧ colCount (t i₀) (a - 1) ≤ b - a) ∧
      (∀ w ∈ topTiles b t i₀, rowCount (t w) (b - 1) = d →
        b - a = d ∧
          ((colCount (t i₀) 0 = d ∧ CaseII2.WallAlpha a b d t i₀ κ 0 0 false) ∨
           (colCount (t i₀) (a - 1) = d ∧ CaseII2.WallAlpha a b d t i₀ κ (a - d) (a - 1) true))) ∧
      (CaseII2.WallGamma a b d t i₀ κ 0 0 false →
        b - a = d ∧ CaseII2.WallAlpha a b d t i₀ κ (a - d) (a - 1) true) ∧
      (CaseII2.WallGamma a b d t i₀ κ (a - d) (a - 1) true →
        b - a = d ∧ CaseII2.WallAlpha a b d t i₀ κ 0 0 false)) ∧
    -- (f) no spine col of non-top tile in Top; if h < d, no thick-spine col of any vertical tile in Top
    ((∀ z, z ≠ i₀ → z ∉ topTiles b t i₀ → ((κ z).shift.1, d - 1) ∉ t i₀) ∧
      (b - a < d → ∀ v, v ≠ i₀ → ∀ j : ℤ, 0 ≤ j → j < s →
        (((if (κ v).negX then -j else j) + (κ v).shift.1, d - 1) ∉ t i₀))) := by
  have F := H.frame
  obtain ⟨hs1, hsd, -⟩ := fullRows_unique F hs
  obtain ⟨hrange, hspne⟩ := lemma36a H hh hs
  have hWL := CaseII2.wall_left H (by norm_num) hda hh
  have hWR := CaseII2.wall_right H (by norm_num) hda hh
  have hle := lemma36e H hh
  have hleft_excl :
      ¬ (CaseII2.WallAlpha a b d t i₀ κ 0 0 false ∧ CaseII2.WallBeta a b d t i₀ κ 0 0 false) ∧
      ¬ (CaseII2.WallAlpha a b d t i₀ κ 0 0 false ∧ CaseII2.WallGamma a b d t i₀ κ 0 0 false) ∧
      ¬ (CaseII2.WallBeta a b d t i₀ κ 0 0 false ∧ CaseII2.WallGamma a b d t i₀ κ 0 0 false) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨⟨w, -, -, -, -, -, hu0⟩, ⟨w', z', -, -, -, -, -, -, -, -, -, hlt, -⟩⟩; omega
    · rintro ⟨⟨w, -, -, -, -, -, hu0⟩, ⟨w', z', -, -, -, -, -, -, -, -, -, hlt, -⟩⟩; omega
    · rintro ⟨⟨w₁, z₁, hw₁, -, hw₁Y, -, hw₁X, -, hw₁n, -, -, -, -⟩,
        ⟨w₂, z₂, -, hz₂, -, hz₂Y, -, hz₂X, -, hz₂n, -, hlt, -⟩⟩
      have hEq : w₁ = z₂ := by
        by_contra hne
        exact hspne w₁ z₂ hw₁ hz₂ hne (by
          rw [CaseII2.shift_eq (κ w₁) d, CaseII2.shift_eq (κ z₂) d, hw₁X, hz₂X, hw₁n, hz₂n])
      subst hEq; omega
  have hright_excl :
      ¬ (CaseII2.WallAlpha a b d t i₀ κ (a - d) (a - 1) true ∧
          CaseII2.WallBeta a b d t i₀ κ (a - d) (a - 1) true) ∧
      ¬ (CaseII2.WallAlpha a b d t i₀ κ (a - d) (a - 1) true ∧
          CaseII2.WallGamma a b d t i₀ κ (a - d) (a - 1) true) ∧
      ¬ (CaseII2.WallBeta a b d t i₀ κ (a - d) (a - 1) true ∧
          CaseII2.WallGamma a b d t i₀ κ (a - d) (a - 1) true) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨⟨w, -, -, -, -, -, hu1⟩, ⟨w', z', -, -, -, -, -, -, -, -, -, hlt, -⟩⟩; omega
    · rintro ⟨⟨w, -, -, -, -, -, hu1⟩, ⟨w', z', -, -, -, -, -, -, -, -, -, hlt, -⟩⟩; omega
    · rintro ⟨⟨w₁, z₁, hw₁, -, hw₁Y, -, hw₁X, -, hw₁n, -, -, -, -⟩,
        ⟨w₂, z₂, -, hz₂, -, hz₂Y, -, hz₂X, -, hz₂n, -, hlt, -⟩⟩
      have hEq : w₁ = z₂ := by
        by_contra hne
        exact hspne w₁ z₂ hw₁ hz₂ hne (by
          rw [CaseII2.shift_eq (κ w₁) d, CaseII2.shift_eq (κ z₂) d, hw₁X, hz₂X, hw₁n, hz₂n])
      subst hEq; omega
  have hleft_t :
      (CaseII2.WallBeta a b d t i₀ κ 0 0 false ∨ CaseII2.WallGamma a b d t i₀ κ 0 0 false) →
        rowCount (t i₀) (d - 1) = b - a - colCount (t i₀) 0 := by
    rintro (⟨w, z, -, hz, -, -, -, hzX, -, hzn, -, hlt, hcol⟩ |
            ⟨w, z, hw, -, -, -, hwX, -, hwn, -, -, hlt, hcol⟩)
    · have h1 := CaseII2.far_count F (H.vert z hz)
      rw [hzn, hzX] at h1
      simp only [Bool.not_false, ite_true] at h1
      rw [← h1, CaseII2.colCount_of_interval hcol hlt.le]
    · have h1 := CaseII2.far_count F (H.vert w hw)
      rw [hwn, hwX] at h1
      simp only [Bool.not_false, ite_true] at h1
      rw [← h1, CaseII2.colCount_of_interval hcol (by omega)]
      omega
  have hright_t :
      (CaseII2.WallBeta a b d t i₀ κ (a - d) (a - 1) true ∨
          CaseII2.WallGamma a b d t i₀ κ (a - d) (a - 1) true) →
        rowCount (t i₀) (d - 1) = b - a - colCount (t i₀) (a - 1) := by
    rintro (⟨w, z, -, hz, -, -, -, hzX, -, hzn, -, hlt, hcol⟩ |
            ⟨w, z, hw, -, -, -, hwX, -, hwn, -, -, hlt, hcol⟩)
    · have h1 := CaseII2.far_count F (H.vert z hz)
      rw [hzn, hzX] at h1
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h1
      rw [show a - d + d - 1 = a - 1 by ring] at h1
      rw [← h1, CaseII2.colCount_of_interval hcol hlt.le]
    · have h1 := CaseII2.far_count F (H.vert w hw)
      rw [hwn, hwX] at h1
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h1
      rw [show a - d + d - 1 = a - 1 by ring] at h1
      rw [← h1, CaseII2.colCount_of_interval hcol (by omega)]
      omega
  have halpha_of_eq_left : colCount (t i₀) 0 = b - a → CaseII2.WallAlpha a b d t i₀ κ 0 0 false := by
    intro hEq
    rcases hWL with hα | ⟨w, z, -, -, -, -, -, -, -, -, -, hlt, -⟩ |
      ⟨w, z, -, -, -, -, -, -, -, -, -, hlt, -⟩
    · exact hα
    · omega
    · omega
  have halpha_of_eq_right : colCount (t i₀) (a - 1) = b - a →
      CaseII2.WallAlpha a b d t i₀ κ (a - d) (a - 1) true := by
    intro hEq
    rcases hWR with hα | ⟨w, z, -, -, -, -, -, -, -, -, -, hlt, -⟩ |
      ⟨w, z, -, -, -, -, -, -, -, -, -, hlt, -⟩
    · exact hα
    · omega
    · omega
  refine ⟨⟨hrange, by omega,
      fun i hi r hr1 hr2 =>
        (F.vertical_spine (H.vert i hi)).1 r (by have := hrange i hi; omega)
          (by have := hrange i hi; omega),
      hspne,
      fun i j hi hj hij j₁ j₂ hj₁0 hj₁s hj₂0 hj₂s hEq => ?_⟩,
    lemma36b H, fun i hi j => lemma36c H hi j,
    ⟨⟨hWL, hleft_excl.1, hleft_excl.2.1, hleft_excl.2.2, hleft_t⟩,
      ⟨hWR, hright_excl.1, hright_excl.2.1, hright_excl.2.2, hright_t⟩⟩,
    ⟨hle, fun w hw hrc => ?_, fun hγ => ?_, fun hγ' => ?_⟩,
    ⟨fun z hz hzt => lemma36f H hh hz hzt, fun hlt v hv j hj0 hjs hc => ?_⟩⟩
  · -- Disjoint thick spines: both contain row `b - a`
    have hri := hrange i hi
    have hrj := hrange j hj
    have c1 := F.thick_spine hs (H.vert i hi) j₁ (b - a) hj₁0 hj₁s (by omega) (by omega)
    have c2 := F.thick_spine hs (H.vert j hj) j₂ (b - a) hj₂0 hj₂s (by omega) (by omega)
    rw [hEq] at c1
    exact hij (F.isTiling.tile_unique c1 c2)
  · -- Top tile with `d` cells in row `b - 1`
    have hw0 : w ≠ i₀ := CaseII2.ne_of_top hw
    have hwY : (κ w).boxY a = b - a := (CaseII2.mem_topTiles H (by norm_num) hw0).1 hw
    have hvw := H.vert w hw0
    cases hny : (κ w).negY
    · have h := F.vertical_rowCount hvw (a - 1)
      unfold GridIso.boxY at hwY
      simp only [hny, Bool.false_eq_true, ite_false] at hwY h
      rw [show a - 1 + (κ w).shift.2 = b - 1 by omega, hrc] at h
      have hbd : b - a = d := by omega
      exact ⟨hbd, Or.inr ⟨h.symm, halpha_of_eq_right (by omega)⟩⟩
    · have h := F.vertical_rowCount hvw 0
      unfold GridIso.boxY at hwY
      simp only [hny, ite_true, neg_zero, zero_add] at hwY h
      rw [show (κ w).shift.2 = b - 1 by omega, hrc] at h
      have hbd : b - a = d := by omega
      exact ⟨hbd, Or.inl ⟨h.symm, halpha_of_eq_left (by omega)⟩⟩
  · -- γ → h = d ∧ α'
    have hlt := hγ.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.1
    rcases CaseII2.gamma_corner H (Or.inl hγ) with h0 | h1
    · have := ((lemma36b H).1 (d - 1)).1 h0; omega
    · have := ((lemma36b H).2 (d - 1)).1 h1
      exact ⟨by omega, halpha_of_eq_right (by omega)⟩
  · -- γ' → h = d ∧ α
    have hlt := hγ'.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.1
    rcases CaseII2.gamma_corner H (Or.inr hγ') with h0 | h1
    · have := ((lemma36b H).1 (d - 1)).1 h0
      exact ⟨by omega, halpha_of_eq_left (by omega)⟩
    · have := ((lemma36b H).2 (d - 1)).1 h1; omega
  · -- If h < d, no thick-spine column of any vertical tile is in Top
    have hrv := hrange v hv
    have hth := F.thick_spine hs (H.vert v hv) j (d - 1) hj0 hjs (by omega) (by omega)
    exact hv (F.isTiling.tile_unique hth hc)

/-- **Proposition 31 (`prop:three-top`)**: In Case (II.2) with `k = 5`, `d < a`, `b - a ≤ d`,
there are not three top tiles. -/
theorem proposition31_three_top {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH1 a b d t i₀ κ) (hda : d < a) (hh : b - a ≤ d) :
    (topTiles b t i₀).card ≠ 3 :=
  proposition37 H hda hh

/-- **Proposition 32 (`prop:two-top`)**: In Case (II.2) with `k = 5`, `d < a`, `b - a ≤ d`,
there are not two top tiles. -/
theorem proposition32_two_top {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH1 a b d t i₀ κ) (hda : d < a) (hh : b - a ≤ d) :
    (topTiles b t i₀).card ≠ 2 :=
  proposition38 H hda hh

/-- **Proposition 33 (`prop:ii2`)**: Case (II.2) does not occur for `k = 5`. -/
theorem proposition33_ii2 {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH1 a b d t i₀ κ) : False :=
  corollary39 H

/-! ## Lemma 34 (`lem:order`) and Proposition 35 (`prop:ii3square`): Case (II.3) with `d = a` -/

/-- **Lemma 34 (`lem:order`)**: Complete statement including that `T = t i₀` comes first
and `T' = t i₁` comes last on both walls. -/
theorem lemma34_order {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ i₁ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH2 a b d t i₀ i₁ κ) (hd : d = a) :
    -- (a)
    (∀ i : Fin 5, (∃ y, (0, y) ∈ t i) ∧ (∃ y, (a - 1, y) ∈ t i) ∧
      ColInterval (t i) 0 ∧ ColInterval (t i) (a - 1)) ∧
    -- (b) same order on both walls, with T first and T' last
    ((∀ i j : Fin 5, i ≠ j →
        ((∀ y y' : ℤ, (0, y) ∈ t i → (0, y') ∈ t j → y < y') ↔
         (∀ y y' : ℤ, (a - 1, y) ∈ t i → (a - 1, y') ∈ t j → y < y'))) ∧
      (∀ j : Fin 5, j ≠ i₀ →
        (∀ y y' : ℤ, (0, y) ∈ t i₀ → (0, y') ∈ t j → y < y') ∧
        (∀ y y' : ℤ, (a - 1, y) ∈ t i₀ → (a - 1, y') ∈ t j → y < y')) ∧
      (∀ j : Fin 5, j ≠ i₁ →
        (∀ y y' : ℤ, (0, y) ∈ t j → (0, y') ∈ t i₁ → y < y') ∧
        (∀ y y' : ℤ, (a - 1, y) ∈ t j → (a - 1, y') ∈ t i₁ → y < y'))) ∧
    -- (c) T' = F(T) or H(T), and column counts of vertical tiles
    ((t i₁ = (t i₀).image (GridIso.flipY b).apply ∨
        t i₁ = (t i₀).image (GridIso.halfTurn a b).apply) ∧
      ∀ v, v ≠ i₀ → v ≠ i₁ →
        (κ v).boxX d = 0 ∧
        colCount (t v) 0 = (if (κ v).negX then rowCount (t i₀) (d - 1) else a) ∧
        colCount (t v) (a - 1) = (if (κ v).negX then a else rowCount (t i₀) (d - 1))) := by
  have F := H.frame
  have ha := F.two_le.1
  have hb := F.two_le.2
  have hT_below : ∀ x : ℤ, x = 0 ∨ x = a - 1 → ∀ j : Fin 5, j ≠ i₀ →
      ∀ y y' : ℤ, (x, y) ∈ t i₀ → (x, y') ∈ t j → y < y' := by
    intro x hx j hj y y' hy hy'
    have hI : ColInterval (t i₀) x := by
      rcases hx with rfl | rfl
      · exact (lemma40a H hd i₀).2.2.1
      · exact (lemma40a H hd i₀).2.2.2
    have h0 : (x, 0) ∈ t i₀ := F.row0 x (by rcases hx with rfl | rfl <;> omega)
      (by rcases hx with rfl | rfl <;> omega)
    have hby' := mem_R.1 (F.isTiling.subset_R j hy')
    by_contra hge
    have hne : y ≠ y' := fun h => hj (F.isTiling.tile_unique hy (h ▸ hy')).symm
    exact hj (F.isTiling.tile_unique (hI 0 y' y hby'.2.1 (by omega) h0 hy) hy').symm
  have hT'_above : ∀ x : ℤ, x = 0 ∨ x = a - 1 → ∀ j : Fin 5, j ≠ i₁ →
      ∀ y y' : ℤ, (x, y) ∈ t j → (x, y') ∈ t i₁ → y < y' := by
    intro x hx j hj y y' hy hy'
    have hI : ColInterval (t i₁) x := by
      rcases hx with rfl | rfl
      · exact (lemma40a H hd i₁).2.2.1
      · exact (lemma40a H hd i₁).2.2.2
    have htop : (x, b - 1) ∈ t i₁ := by
      rw [H.top_mem, show b - 1 - (b - 1) = 0 by ring]
      apply F.row0 <;> rcases hx with rfl | rfl <;> split <;> omega
    have hby := mem_R.1 (F.isTiling.subset_R j hy)
    by_contra hge
    have hne : y ≠ y' := fun h => hj (F.isTiling.tile_unique hy (h ▸ hy'))
    exact hj (F.isTiling.tile_unique hy (hI y' y (b - 1) (by omega) (by omega) hy' htop))
  have hGform : t i₁ = (t i₀).image (GridIso.flipY b).apply ∨
      t i₁ = (t i₀).image (GridIso.halfTurn a b).apply := by
    cases hn : (κ i₁).negX
    · left
      ext ⟨x, y⟩
      rw [H.top_mem, hn, ite_eq_right Bool.false_ne_true, GridIso.mem_image_iff]
      simp [GridIso.flipY, GridIso.inv, GridIso.apply, show -y + (b - 1) = b - 1 - y by ring]
    · right
      ext ⟨x, y⟩
      rw [H.top_mem, hn, ite_eq_left rfl, GridIso.mem_image_iff]
      simp [GridIso.halfTurn, GridIso.inv, GridIso.apply,
        show -x + (a - 1) = a - 1 - x by ring, show -y + (b - 1) = b - 1 - y by ring]
  refine ⟨fun i => lemma40a H hd i,
    ⟨fun i j hij => lemma40b H hd i j hij,
      fun j hj => ⟨hT_below 0 (Or.inl rfl) j hj, hT_below (a - 1) (Or.inr rfl) j hj⟩,
      fun j hj => ⟨hT'_above 0 (Or.inl rfl) j hj, hT'_above (a - 1) (Or.inr rfl) j hj⟩⟩,
    ⟨hGform, fun v hv0 hv1 => lemma40c H hd hv0 hv1⟩⟩

/-- **Proposition 35 (`prop:ii3square`)**: Case (II.3) with `d = a` does not occur. -/
theorem proposition35_ii3square {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ i₁ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH2 a b d t i₀ i₁ κ) (hd : d = a) : False :=
  theorem41 H hd

/-! ## Corollary 36 (`cor:ii3range`) through Proposition 44 (`prop:ii3`): Case (II.3) with `d < a` -/

/-- **Corollary 36 (`cor:ii3range`)**: In Case (II.3), `2 ≤ d < a ≤ min (3 d) (b - 2)`,
every vertical tile has `s ≤ y_i ≤ h - s`, and `2 s ≤ h`. -/
theorem corollary36_ii3range {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ i₁ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH2 a b d t i₀ i₁ κ) {s : ℤ} (hs : FullRows (t i₀) a s) :
    (2 ≤ d ∧ d < a ∧ a ≤ min (3 * d) (b - 2)) ∧
      (∀ v, v ≠ i₀ → v ≠ i₁ → s ≤ (κ v).boxY a ∧ (κ v).boxY a ≤ b - a - s) ∧
      2 * s ≤ b - a := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := corollary42 H hs
  obtain ⟨v, hv0, hv1⟩ := exists_vertical5 i₀ i₁
  have hv := h5 v hv0 hv1
  exact ⟨⟨h1, h2, le_min h3 h4⟩, h5, by omega⟩

/-- **Lemma 37 (`lem:ii3walls`)**: Complete statement including both `T` and `T'` on the walls
in (a), (b), and `2 s + 1 ≤ h` plus `Disjoint bottomTiles upperTiles` in (c). -/
theorem lemma37_ii3walls {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ i₁ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH2 a b d t i₀ i₁ κ) (hda : d < a) {s : ℤ}
    (hs : FullRows (t i₀) a s) :
    -- (a) T and T' on columns 0 and a - 1
    ((∀ y : ℤ, (0, y) ∈ t i₀ ↔ 0 ≤ y ∧ y < colCount (t i₀) 0) ∧
      (∀ y : ℤ, (a - 1, y) ∈ t i₀ ↔ 0 ≤ y ∧ y < colCount (t i₀) (a - 1)) ∧
      (∀ y : ℤ, (0, y) ∈ t i₁ ↔
        b - (if (κ i₁).negX then colCount (t i₀) (a - 1) else colCount (t i₀) 0) ≤ y ∧ y < b) ∧
      (∀ y : ℤ, (a - 1, y) ∈ t i₁ ↔
        b - (if (κ i₁).negX then colCount (t i₀) 0 else colCount (t i₀) (a - 1)) ≤ y ∧ y < b)) ∧
    -- (b)
    ((∀ x : ℤ, (x, s) ∉ t i₁) ∧ (∀ x : ℤ, (x, b - 1 - s) ∉ t i₀) ∧
      (bottomTiles a s κ i₀ i₁).Nonempty ∧ (upperTiles a b s κ i₀ i₁).Nonempty) ∧
    -- (c)
    (2 * s + 1 ≤ b - a ∧ Disjoint (bottomTiles a s κ i₀ i₁) (upperTiles a b s κ i₀ i₁)) := by
  obtain ⟨h0, h1⟩ := lemma43a H hda
  have h43c := lemma43c H hda hs
  refine ⟨⟨h0, h1, fun y => ?_, fun y => ?_⟩, lemma43b H hda hs, h43c, ?_⟩
  · rw [H.top_mem]
    cases (κ i₁).negX <;> simp only [Bool.false_eq_true, ite_true, ite_false, sub_zero]
    · rw [h0]; omega
    · rw [h1]; omega
  · rw [H.top_mem]
    cases (κ i₁).negX <;> simp only [Bool.false_eq_true, ite_true, ite_false, sub_self]
    · rw [h1]; omega
    · rw [h0]; omega
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    have e1 := (Finset.mem_filter.1 hv1).2.2.2
    have e2 := (Finset.mem_filter.1 hv2).2.2.2
    omega

/-- **Proposition 38 (`prop:stacked`)**: In Case (II.3) with `d < a`, any two vertical tiles
have overlapping row ranges, `2 s + 1 ≤ h ≤ a + 2 s - 1`, and each of the three spines meets
every row `r` with `h - s ≤ r < s + a`. -/
theorem proposition38_stacked {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ i₁ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH2 a b d t i₀ i₁ κ) (hda : d < a) {s : ℤ}
    (hs : FullRows (t i₀) a s) :
    (∀ v w, v ≠ i₀ → v ≠ i₁ → w ≠ i₀ → w ≠ i₁ → (κ w).boxY a < (κ v).boxY a + a) ∧
    (2 * s + 1 ≤ b - a ∧ b - a ≤ a + 2 * s - 1) ∧
    (∀ v, v ≠ i₀ → v ≠ i₁ → ∀ r : ℤ, b - a - s ≤ r → r < s + a → ((κ v).shift.1, r) ∈ t v) := by
  obtain ⟨hov, hhi⟩ := proposition44 H hda hs
  have hlo := lemma43c H hda hs
  have hrange := (corollary42 H hs).2
  refine ⟨hov, ⟨hlo, hhi⟩, fun v hv0 hv1 r hr1 hr2 => ?_⟩
  have hrv := hrange v hv0 hv1
  exact (H.frame.vertical_spine (H.vert v hv0 hv1)).1 r (by omega) (by omega)

/-- The four wall states `o, α, β, γ` at column `0` (for `c = 0, x₀ = 0, o = false`)
and column `a - 1` (for `c = a - 1, x₀ = a - d, o = true`) in Case (II.3) (Lemma 39). -/
def StateH2_o (_a b d : ℤ) (t : Fin 5 → Finset Cell) (i₀ i₁ : Fin 5) (κ : Fin 5 → GridIso)
    (x₀ c : ℤ) : Prop :=
  (∀ v, v ≠ i₀ → v ≠ i₁ → (κ v).boxX d ≠ x₀) ∧
    colCount (t i₀) c + colCount (t i₁) c = b ∧ b ≤ 2 * d

def StateH2_alpha (a b d : ℤ) (t : Fin 5 → Finset Cell) (i₀ i₁ : Fin 5) (κ : Fin 5 → GridIso)
    (x₀ c : ℤ) (o : Bool) : Prop :=
  ∃ v, v ≠ i₀ ∧ v ≠ i₁ ∧ (κ v).boxX d = x₀ ∧ (κ v).negX = o ∧
    (∀ w, w ≠ i₀ → w ≠ i₁ → (κ w).boxX d = x₀ → w = v) ∧
    (κ v).boxY a = colCount (t i₀) c ∧ colCount (t i₀) c + colCount (t i₁) c = b - a

def StateH2_beta (_a b d : ℤ) (t : Fin 5 → Finset Cell) (i₀ i₁ : Fin 5) (κ : Fin 5 → GridIso)
    (x₀ c : ℤ) (o : Bool) : Prop :=
  ∃ v, v ≠ i₀ ∧ v ≠ i₁ ∧ (κ v).boxX d = x₀ ∧ (κ v).negX = !o ∧
    (∀ w, w ≠ i₀ → w ≠ i₁ → (κ w).boxX d = x₀ → w = v) ∧
    (∀ y : ℤ, (c, y) ∈ t v ↔ colCount (t i₀) c ≤ y ∧ y < b - colCount (t i₁) c) ∧
    rowCount (t i₀) (d - 1) = b - colCount (t i₀) c - colCount (t i₁) c ∧
    ∃ lo hi : ℤ, ∀ x : ℤ, (x, d - 1) ∈ t i₀ ↔ lo ≤ x ∧ x < hi

def StateH2_gamma (a b d : ℤ) (t : Fin 5 → Finset Cell) (i₀ i₁ : Fin 5) (κ : Fin 5 → GridIso)
    (x₀ c : ℤ) (o : Bool) : Prop :=
  ∃ v v', v ≠ i₀ ∧ v ≠ i₁ ∧ v' ≠ i₀ ∧ v' ≠ i₁ ∧
    (κ v).boxX d = x₀ ∧ (κ v').boxX d = x₀ ∧ (κ v).negX = o ∧ (κ v').negX = !o ∧
    (∀ w, w ≠ i₀ → w ≠ i₁ → (κ w).boxX d = x₀ → w = v ∨ w = v') ∧
    rowCount (t i₀) (d - 1) = (b - a) - colCount (t i₀) c - colCount (t i₁) c

/-- Helper: complete wall-state classification at column `0` in `TypeH2`. -/
private theorem states_left {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ i₁ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH2 a b d t i₀ i₁ κ) (hda : d < a) {s : ℤ}
    (hs : FullRows (t i₀) a s) :
    let o := StateH2_o a b d t i₀ i₁ κ 0 0
    let α := StateH2_alpha a b d t i₀ i₁ κ 0 0 false
    let β := StateH2_beta a b d t i₀ i₁ κ 0 0 false
    let γ := StateH2_gamma a b d t i₀ i₁ κ 0 0 false
    (o ∨ α ∨ β ∨ γ) ∧
    ¬ (o ∧ α) ∧ ¬ (o ∧ β) ∧ ¬ (o ∧ γ) ∧ ¬ (α ∧ β) ∧ ¬ (α ∧ γ) ∧ ¬ (β ∧ γ) := by
  have F := H.frame
  obtain ⟨hT0, hT1, hT'0, hT'1⟩ := (lemma37_ii3walls H hda hs).1
  have hcol_T'_0 : colCount (t i₁) 0 =
      if (κ i₁).negX then colCount (t i₀) (a - 1) else colCount (t i₀) 0 := by
    rw [H.top_colCount]; cases (κ i₁).negX <;> simp
  have hu0_le : colCount (t i₀) 0 ≤ d := by
    have h0 := (hT0 0).1 (F.row0 0 le_rfl (by have := F.two_le.1; omega))
    have hc := (hT0 (colCount (t i₀) 0 - 1)).2 ⟨by omega, by omega⟩
    have hy : colCount (t i₀) 0 - 1 ∈ ySpan (t i₀) := mem_ySpan.2 ⟨_, hc, _, hc, le_rfl, le_rfl⟩
    rw [F.rows, Finset.mem_Ico] at hy; omega
  have hu1_le : colCount (t i₀) (a - 1) ≤ d := by
    have ha := F.two_le.1
    have h0 := (hT1 0).1 (F.row0 (a - 1) (by omega) (by omega))
    have hc := (hT1 (colCount (t i₀) (a - 1) - 1)).2 ⟨by omega, by omega⟩
    have hy : colCount (t i₀) (a - 1) - 1 ∈ ySpan (t i₀) := mem_ySpan.2 ⟨_, hc, _, hc, le_rfl, le_rfl⟩
    rw [F.rows, Finset.mem_Ico] at hy; omega
  have hu'0_le : colCount (t i₁) 0 ≤ d := by
    rw [hcol_T'_0]; split <;> assumption
  have h45 := lemma45a H hda hs
  have hsp_inj : ∀ v w, v ≠ i₀ → v ≠ i₁ → w ≠ i₀ → w ≠ i₁ →
      (κ v).shift.1 = (κ w).shift.1 → v = w := by
    intro v w hv0 hv1 hw0 hw1 hEq
    obtain ⟨-, -, hcomm⟩ := proposition38_stacked H hda hs
    have c1 := hcomm v hv0 hv1 (b - a - s) le_rfl
      (by have := (proposition38_stacked H hda hs).2.1; omega)
    have c2 := hcomm w hw0 hw1 (b - a - s) le_rfl
      (by have := (proposition38_stacked H hda hs).2.1; omega)
    rw [hEq] at c1
    exact F.isTiling.tile_unique c1 c2
  have hdisj : StateH2_o a b d t i₀ i₁ κ 0 0 ∨ StateH2_alpha a b d t i₀ i₁ κ 0 0 false ∨
      StateH2_beta a b d t i₀ i₁ κ 0 0 false ∨ StateH2_gamma a b d t i₀ i₁ κ 0 0 false := by
    rcases h45 with ⟨hno, hsum⟩ | ⟨v, hv0, hv1, hx, hn, huniq, hy, hsum⟩ |
      ⟨v, hv0, hv1, hx, hn, huniq, ht⟩ |
      ⟨v, v', hv0, hv1, hv'0, hv'1, hx, hx', hn, hn', ht⟩
    · exact Or.inl ⟨hno, hsum, by omega⟩
    · exact Or.inr (Or.inl ⟨v, hv0, hv1, hx, hn, huniq, hy, hsum⟩)
    · -- State β: derive exact wall interval and Top interval
      have hwall : ∀ y : ℤ, (0, y) ∈ t v ↔ colCount (t i₀) 0 ≤ y ∧ y < b - colCount (t i₁) 0 := by
        intro y
        constructor
        · intro hc
          have hb := mem_R.1 (F.isTiling.subset_R v hc)
          have n0 : (0, y) ∉ t i₀ := fun h => hv0 (F.isTiling.tile_unique hc h)
          have n1 : (0, y) ∉ t i₁ := fun h => hv1 (F.isTiling.tile_unique hc h)
          rw [hT0] at n0
          rw [hT'0, ← hcol_T'_0] at n1
          omega
        · rintro ⟨hy1, hy2⟩
          have ha := F.two_le.1
          have hu0_nn : 0 ≤ colCount (t i₀) 0 := by unfold colCount; omega
          have hu'0_nn : 0 ≤ colCount (t i₁) 0 := by unfold colCount; omega
          obtain ⟨j, hj⟩ := F.isTiling.exists_tile (c := (0, y))
            (mem_R.2 ⟨⟨le_rfl, by omega⟩, by omega, by omega⟩)
          by_cases hj0 : j = i₀
          · subst hj0; have := (hT0 y).1 hj; omega
          by_cases hj1 : j = i₁
          · subst hj1; rw [hT'0, ← hcol_T'_0] at hj; omega
          have hjb := (F.vertical_spine (H.vert j hj0 hj1)).2.2.2.1
          have hjx : (0 : ℤ) ∈ xSpan (t j) := mem_xSpan.2 ⟨_, hj, _, hj, le_rfl, le_rfl⟩
          rw [(F.vertical_spine (H.vert j hj0 hj1)).2.1, Finset.mem_Ico] at hjx
          rwa [huniq j hj0 hj1 (by omega)] at hj
      have htop_int : ∃ lo hi : ℤ, ∀ x : ℤ, (x, d - 1) ∈ t i₀ ↔ lo ≤ x ∧ x < hi := by
        have hmem : ∀ x : ℤ, (x, d - 1) ∈ t i₀ ↔
            colCount (t i₀) 0 ≤ (if (κ v).negY then -x else x) + (κ v).shift.2 ∧
            (if (κ v).negY then -x else x) + (κ v).shift.2 < b - colCount (t i₁) 0 := by
          intro x
          rw [← hwall]
          have hvm := F.vertical_mem (H.vert v hv0 hv1) x (d - 1)
          have hx0 : (if (κ v).negX then -(d - 1) else d - 1) + (κ v).shift.1 = 0 := by
            simp only [GridIso.boxX, hn, ite_true] at hx ⊢; omega
          rw [hx0] at hvm
          exact hvm.symm
        cases hny : (κ v).negY
        · refine ⟨colCount (t i₀) 0 - (κ v).shift.2, b - colCount (t i₁) 0 - (κ v).shift.2,
            fun x => ?_⟩
          rw [hmem x]; simp only [hny, Bool.false_eq_true, ite_false]; omega
        · refine ⟨(κ v).shift.2 - (b - colCount (t i₁) 0) + 1,
            (κ v).shift.2 - colCount (t i₀) 0 + 1, fun x => ?_⟩
          rw [hmem x]; simp only [hny, ite_true]; omega
      exact Or.inr (Or.inr (Or.inl ⟨v, hv0, hv1, hx, by simpa using hn, huniq, hwall,
        by omega, htop_int⟩))
    · -- State γ: show v and v' are the ONLY vertical tiles at boxX = 0
      refine Or.inr (Or.inr (Or.inr ⟨v, v', hv0, hv1, hv'0, hv'1, hx, hx', hn,
        by simpa using hn', fun w hw0 hw1 hwx => ?_, ht⟩))
      cases hwn : (κ w).negX
      · left
        refine hsp_inj w v hw0 hw1 hv0 hv1 ?_
        simp only [GridIso.boxX, hwn, hn, Bool.false_eq_true, ite_false] at hwx hx
        omega
      · right
        refine hsp_inj w v' hw0 hw1 hv'0 hv'1 ?_
        simp only [GridIso.boxX, hwn, hn', ite_true] at hwx hx'
        omega
  refine ⟨hdisj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨hno, -⟩, ⟨v, hv0, hv1, hx, -⟩⟩; exact hno v hv0 hv1 hx
  · rintro ⟨⟨hno, -⟩, ⟨v, hv0, hv1, hx, -⟩⟩; exact hno v hv0 hv1 hx
  · rintro ⟨⟨hno, -⟩, ⟨v, -, hv0, hv1, -, -, hx, -⟩⟩; exact hno v hv0 hv1 hx
  · rintro ⟨⟨v, hv0, hv1, hx, hn, huniq, -⟩, ⟨w, hw0, hw1, hwx, hwn, -⟩⟩
    have := huniq w hw0 hw1 hwx; subst this; simp [hn] at hwn
  · rintro ⟨⟨v, hv0, hv1, hx, hn, huniq, -⟩, ⟨u, u', hu0, hu1, hu'0, hu'1, hux, hu'x, hun, hu'n, -⟩⟩
    have := huniq u' hu'0 hu'1 hu'x; subst this; simp [hn] at hu'n
  · rintro ⟨⟨v, hv0, hv1, hx, hn, huniq, -⟩, ⟨u, u', hu0, hu1, hu'0, hu'1, hux, hu'x, hun, hu'n, -⟩⟩
    have := huniq u hu0 hu1 hux; subst this; simp [hn] at hun

/-- Helper: transport `states_left` across `H.mirror` to column `a - 1`. -/
private theorem states_right {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ i₁ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH2 a b d t i₀ i₁ κ) (hda : d < a) {s : ℤ}
    (_hs : FullRows (t i₀) a s) :
    let o' := StateH2_o a b d t i₀ i₁ κ (a - d) (a - 1)
    let α' := StateH2_alpha a b d t i₀ i₁ κ (a - d) (a - 1) true
    let β' := StateH2_beta a b d t i₀ i₁ κ (a - d) (a - 1) true
    let γ' := StateH2_gamma a b d t i₀ i₁ κ (a - d) (a - 1) true
    (o' ∨ α' ∨ β' ∨ γ') ∧
    ¬ (o' ∧ α') ∧ ¬ (o' ∧ β') ∧ ¬ (o' ∧ γ') ∧ ¬ (α' ∧ β') ∧ ¬ (α' ∧ γ') ∧ ¬ (β' ∧ γ') := by
  obtain ⟨s', -, -, hs'⟩ := H.mirror.frame.exists_fullRows
  have hM := states_left H.mirror hda hs'
  have hm : ∀ v, v ≠ i₀ → v ≠ i₁ →
      ((GridIso.flipX a).comp ((κ v).comp (GridIso.flipX a))).negX = !(κ v).negX ∧
      ((GridIso.flipX a).comp ((κ v).comp (GridIso.flipX a))).boxX d = a - d - (κ v).boxX d ∧
      ((GridIso.flipX a).comp ((κ v).comp (GridIso.flipX a))).boxY a = (κ v).boxY a := by
    intro v hv0 hv1
    have hsw := H.vert v hv0 hv1
    refine ⟨Layout31.mir_negX hsw a, Layout31.mir_boxX hsw a d, Layout31.mir_boxY hsw a⟩
  have hbox0 : ∀ v, v ≠ i₀ → v ≠ i₁ →
      (((GridIso.flipX a).comp ((κ v).comp (GridIso.flipX a))).boxX d = 0 ↔
        (κ v).boxX d = a - d) := fun v hv0 hv1 => by
    rw [(hm v hv0 hv1).2.1]; omega
  have heq_o : StateH2_o a b d (fun i => (t i).image (GridIso.flipX a).apply) i₀ i₁
      (fun i => (GridIso.flipX a).comp ((κ i).comp (GridIso.flipX a))) 0 0 ↔
      StateH2_o a b d t i₀ i₁ κ (a - d) (a - 1) := by
    unfold StateH2_o
    simp only [colCount_image_flipX, sub_zero]
    exact and_congr (forall_congr' fun v => forall_congr' fun hv0 => forall_congr' fun hv1 =>
      not_congr (hbox0 v hv0 hv1)) Iff.rfl
  have heq_α : StateH2_alpha a b d (fun i => (t i).image (GridIso.flipX a).apply) i₀ i₁
      (fun i => (GridIso.flipX a).comp ((κ i).comp (GridIso.flipX a))) 0 0 false ↔
      StateH2_alpha a b d t i₀ i₁ κ (a - d) (a - 1) true := by
    unfold StateH2_alpha
    simp only [colCount_image_flipX, sub_zero]
    refine exists_congr fun v => and_congr_right fun hv0 => and_congr_right fun hv1 => ?_
    rw [hbox0 v hv0 hv1, (hm v hv0 hv1).1, (hm v hv0 hv1).2.2, Bool.not_eq_false']
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
    exact forall_congr' fun w => forall_congr' fun hw0 => forall_congr' fun hw1 =>
      imp_congr_left (hbox0 w hw0 hw1)
  have heq_β : StateH2_beta a b d (fun i => (t i).image (GridIso.flipX a).apply) i₀ i₁
      (fun i => (GridIso.flipX a).comp ((κ i).comp (GridIso.flipX a))) 0 0 false ↔
      StateH2_beta a b d t i₀ i₁ κ (a - d) (a - 1) true := by
    unfold StateH2_beta
    simp only [colCount_image_flipX, rowCount_image_flipX, sub_zero]
    refine exists_congr fun v => and_congr_right fun hv0 => and_congr_right fun hv1 => ?_
    rw [hbox0 v hv0 hv1, (hm v hv0 hv1).1, Bool.not_false, Bool.not_true, Bool.not_eq_true']
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ (and_congr ?_ (and_congr Iff.rfl ?_))
    · exact forall_congr' fun w => forall_congr' fun hw0 => forall_congr' fun hw1 =>
        imp_congr_left (hbox0 w hw0 hw1)
    · exact forall_congr' fun y => by
        rw [Layout31.mem_flip, sub_zero]
    · constructor
      · rintro ⟨lo, hi, h⟩
        refine ⟨a - hi, a - lo, fun x => ?_⟩
        have hx := h (a - 1 - x)
        rw [Layout31.mem_flip, show a - 1 - (a - 1 - x) = x by ring] at hx
        rw [hx]; omega
      · rintro ⟨lo, hi, h⟩
        refine ⟨a - hi, a - lo, fun x => ?_⟩
        rw [Layout31.mem_flip, h]; omega
  have heq_γ : StateH2_gamma a b d (fun i => (t i).image (GridIso.flipX a).apply) i₀ i₁
      (fun i => (GridIso.flipX a).comp ((κ i).comp (GridIso.flipX a))) 0 0 false ↔
      StateH2_gamma a b d t i₀ i₁ κ (a - d) (a - 1) true := by
    unfold StateH2_gamma
    simp only [colCount_image_flipX, rowCount_image_flipX, sub_zero]
    refine exists_congr fun v => exists_congr fun v' =>
      and_congr_right fun hv0 => and_congr_right fun hv1 =>
      and_congr_right fun hv'0 => and_congr_right fun hv'1 => ?_
    rw [hbox0 v hv0 hv1, hbox0 v' hv'0 hv'1, (hm v hv0 hv1).1, (hm v' hv'0 hv'1).1,
      Bool.not_false, Bool.not_true, Bool.not_eq_false', Bool.not_eq_true']
    refine and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => ?_
    exact forall_congr' fun w => forall_congr' fun hw0 => forall_congr' fun hw1 =>
      imp_congr_left (hbox0 w hw0 hw1)
  rw [heq_o, heq_α, heq_β, heq_γ] at hM
  exact hM

/-- **Lemma 39 (`lem:states`)**: Complete statement of parts (a) and (b) for Case (II.3),
including `1 ≤ f ≤ a - 1`, `b ≤ 2 d` in state `o`, wall and `Top` intervals in `β`, exact
exclusivity of the four states at both walls, and exact same-state pairs under `G = H`. -/
theorem lemma39_states {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ i₁ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH2 a b d t i₀ i₁ κ) (hda : d < a) {s : ℤ}
    (hs : FullRows (t i₀) a s) :
    -- f = h - 2s satisfies 1 ≤ f ≤ a - 1
    (1 ≤ b - a - 2 * s ∧ b - a - 2 * s ≤ a - 1) ∧
    -- (a) at column 0 and column a - 1
    ((let o := StateH2_o a b d t i₀ i₁ κ 0 0
      let α := StateH2_alpha a b d t i₀ i₁ κ 0 0 false
      let β := StateH2_beta a b d t i₀ i₁ κ 0 0 false
      let γ := StateH2_gamma a b d t i₀ i₁ κ 0 0 false
      (o ∨ α ∨ β ∨ γ) ∧
      ¬ (o ∧ α) ∧ ¬ (o ∧ β) ∧ ¬ (o ∧ γ) ∧ ¬ (α ∧ β) ∧ ¬ (α ∧ γ) ∧ ¬ (β ∧ γ)) ∧
     (let o' := StateH2_o a b d t i₀ i₁ κ (a - d) (a - 1)
      let α' := StateH2_alpha a b d t i₀ i₁ κ (a - d) (a - 1) true
      let β' := StateH2_beta a b d t i₀ i₁ κ (a - d) (a - 1) true
      let γ' := StateH2_gamma a b d t i₀ i₁ κ (a - d) (a - 1) true
      (o' ∨ α' ∨ β' ∨ γ') ∧
      ¬ (o' ∧ α') ∧ ¬ (o' ∧ β') ∧ ¬ (o' ∧ γ') ∧ ¬ (α' ∧ β') ∧ ¬ (α' ∧ γ') ∧ ¬ (β' ∧ γ'))) ∧
    -- (b) when G = H, both walls are in the same state: (o, o), (α, α), or (β, β)
    ((κ i₁).negX = true →
      (StateH2_o a b d t i₀ i₁ κ 0 0 ∧ StateH2_o a b d t i₀ i₁ κ (a - d) (a - 1) ∧
          colCount (t i₀) 0 + colCount (t i₀) (a - 1) = b) ∨
      (StateH2_alpha a b d t i₀ i₁ κ 0 0 false ∧ StateH2_alpha a b d t i₀ i₁ κ (a - d) (a - 1) true ∧
          colCount (t i₀) 0 + colCount (t i₀) (a - 1) = b - a) ∨
      (StateH2_beta a b d t i₀ i₁ κ 0 0 false ∧ StateH2_beta a b d t i₀ i₁ κ (a - d) (a - 1) true ∧
          rowCount (t i₀) (d - 1) = b - colCount (t i₀) 0 - colCount (t i₀) (a - 1))) := by
  have hst := (proposition38_stacked H hda hs).2.1
  have hL := states_left H hda hs
  have hR := states_right H hda hs
  refine ⟨⟨by omega, by omega⟩, ⟨hL, hR⟩, fun hG => ?_⟩
  have h45b := lemma45b H hda hs hG
  rcases h45b with ⟨hno, hK⟩ | ⟨v, w, hv0, hv1, hw0, hw1, hvc, hwc, hvy, hwy, hK⟩ |
      ⟨v, w, hv0, hv1, hw0, hw1, hvx, hvc, hwx, hwc, ht⟩
  · left
    have hoL : StateH2_o a b d t i₀ i₁ κ 0 0 := by
      rcases hL.1 with h | ⟨u, hu0, hu1, hux, -⟩ | ⟨u, hu0, hu1, hux, -⟩ |
        ⟨u, -, hu0, hu1, -, -, hux, -⟩
      · exact h
      · exact absurd hux (hno u hu0 hu1).1
      · exact absurd hux (hno u hu0 hu1).1
      · exact absurd hux (hno u hu0 hu1).1
    have hoR : StateH2_o a b d t i₀ i₁ κ (a - d) (a - 1) := by
      rcases hR.1 with h | ⟨u, hu0, hu1, hux, -⟩ | ⟨u, hu0, hu1, hux, -⟩ |
        ⟨u, -, hu0, hu1, -, -, hux, -⟩
      · exact h
      · exact absurd hux (hno u hu0 hu1).2
      · exact absurd hux (hno u hu0 hu1).2
      · exact absurd hux (hno u hu0 hu1).2
    exact ⟨hoL, hoR, hK⟩
  · right; left
    have hd2 := H.frame.two_le_d.1
    have hvn : (κ v).negX = false ∧ (κ v).boxX d = 0 := by
      have hbv := (H.frame.vertical_spine (H.vert v hv0 hv1)).2.2.2.1
      unfold GridIso.boxX at hbv ⊢
      cases h : (κ v).negX <;> simp only [h, Bool.false_eq_true, ite_true, ite_false] at hbv ⊢
      · exact ⟨trivial, hvc⟩
      · omega
    have hwn : (κ w).negX = true ∧ (κ w).boxX d = a - d := by
      have hbw := (H.frame.vertical_spine (H.vert w hw0 hw1)).2.2.2.1
      unfold GridIso.boxX at hbw ⊢
      cases h : (κ w).negX <;> simp only [h, Bool.false_eq_true, ite_true, ite_false] at hbw ⊢
      · omega
      · exact ⟨trivial, by omega⟩
    have he0 : colCount (t i₁) 0 = colCount (t i₀) (a - 1) := by
      rw [H.top_colCount, hG, ite_eq_left rfl, sub_zero]
    have he1 : colCount (t i₁) (a - 1) = colCount (t i₀) 0 := by
      rw [H.top_colCount, hG, ite_eq_left rfl, sub_self]
    have hαL : StateH2_alpha a b d t i₀ i₁ κ 0 0 false := by
      rcases hL.1 with ⟨hno, -⟩ | h | ⟨u, hu0, hu1, hux, hun, huniq, -⟩ |
        ⟨u, u', hu0, hu1, hu'0, hu'1, hux, hu'x, hun, hu'n, -, htg⟩
      · exact absurd hvn.2 (hno v hv0 hv1)
      · exact h
      · have := huniq v hv0 hv1 hvn.2; subst this; simp [hvn.1] at hun
      · have := (lemma45a H hda hs)
        -- In state γ, t = (b - a) - (u₀ + u'₀) = 0, contradicting row `d - 1` nonempty
        rw [he0] at htg
        obtain ⟨x, hx⟩ := H.frame.exists_in_row (y := d - 1) (by have := H.frame.two_le_d; omega)
          (by have := H.frame.two_le_d; omega)
        have hpos : 0 < rowCount (t i₀) (d - 1) := Prop61.rowCount_pos_iff.2 ⟨x, hx⟩
        omega
    have hαR : StateH2_alpha a b d t i₀ i₁ κ (a - d) (a - 1) true := by
      rcases hR.1 with ⟨hno, -⟩ | h | ⟨u, hu0, hu1, hux, hun, huniq, -⟩ |
        ⟨u, u', hu0, hu1, hu'0, hu'1, hux, hu'x, hun, hu'n, -, htg⟩
      · exact absurd hwn.2 (hno w hw0 hw1)
      · exact h
      · have := huniq w hw0 hw1 hwn.2; subst this; simp [hwn.1] at hun
      · rw [he1] at htg
        obtain ⟨x, hx⟩ := H.frame.exists_in_row (y := d - 1) (by have := H.frame.two_le_d; omega)
          (by have := H.frame.two_le_d; omega)
        have hpos : 0 < rowCount (t i₀) (d - 1) := Prop61.rowCount_pos_iff.2 ⟨x, hx⟩
        omega
    exact ⟨hαL, hαR, hK⟩
  · right; right
    have hd2 := H.frame.two_le_d.1
    have hvn : (κ v).negX = true := by
      unfold GridIso.boxX at hvx
      cases h : (κ v).negX <;> simp only [h, Bool.false_eq_true, ite_true, ite_false] at hvx
      · omega
      · rfl
    have hwn : (κ w).negX = false := by
      unfold GridIso.boxX at hwx
      cases h : (κ w).negX <;> simp only [h, Bool.false_eq_true, ite_true, ite_false] at hwx
      · rfl
      · omega
    have he0 : colCount (t i₁) 0 = colCount (t i₀) (a - 1) := by
      rw [H.top_colCount, hG, ite_eq_left rfl, sub_zero]
    have he1 : colCount (t i₁) (a - 1) = colCount (t i₀) 0 := by
      rw [H.top_colCount, hG, ite_eq_left rfl, sub_self]
    have hβL : StateH2_beta a b d t i₀ i₁ κ 0 0 false := by
      rcases hL.1 with ⟨hno, -⟩ | ⟨u, hu0, hu1, hux, hun, huniq, -⟩ | h |
        ⟨u, u', hu0, hu1, hu'0, hu'1, hux, hu'x, hun, hu'n, -, htg⟩
      · exact absurd hvx (hno v hv0 hv1)
      · have := huniq v hv0 hv1 hvx; subst this; simp [hvn] at hun
      · exact h
      · rw [he0] at htg; have := H.frame.two_le.1; omega
    have hβR : StateH2_beta a b d t i₀ i₁ κ (a - d) (a - 1) true := by
      rcases hR.1 with ⟨hno, -⟩ | ⟨u, hu0, hu1, hux, hun, huniq, -⟩ | h |
        ⟨u, u', hu0, hu1, hu'0, hu'1, hux, hu'x, hun, hu'n, -, htg⟩
      · exact absurd hwx (hno w hw0 hw1)
      · have := huniq w hw0 hw1 hwx; subst this; simp [hwn] at hun
      · exact h
      · rw [he1] at htg; have := H.frame.two_le.1; omega
    exact ⟨hβL, hβR, by omega⟩

/-- **Lemma 40 (`lem:endrows`)**: End rows against spines in Case (II.3) with `d < a`. -/
theorem lemma40_endrows {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ i₁ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH2 a b d t i₀ i₁ κ) (hda : d < a) :
    -- (a)
    (∀ v w, v ≠ i₀ → v ≠ i₁ → w ≠ i₀ → w ≠ i₁ → v ≠ w →
      (κ v).boxY a ≤ (κ w).boxY a →
      ((κ w).boxY a ≤ (κ v).boxY a + a - 1 ∧ (κ v).boxY a + a - 1 < (κ w).boxY a + a) ∧
      ((κ v).boxY a ≤ (κ w).boxY a ∧ (κ w).boxY a < (κ v).boxY a + a) ∧
      ((κ w).shift.1, (κ v).boxY a + a - 1) ∉ t v ∧
      ((κ v).shift.1, (κ w).boxY a) ∉ t w) ∧
    -- (b)
    (∀ v w, v ≠ i₀ → v ≠ i₁ → w ≠ i₀ → w ≠ i₁ → v ≠ w →
      (κ v).negX = (κ w).negX →
      min (colCount (t i₀) 0) (colCount (t i₀) (a - 1)) ≤ |(κ v).shift.1 - (κ w).shift.1|) ∧
    -- (c)
    (min (colCount (t i₀) 0) (colCount (t i₀) (a - 1)) ≤ a - d) := by
  obtain ⟨s, -, -, hs⟩ := H.frame.exists_fullRows
  have hov := (proposition44 H hda hs).1
  refine ⟨fun v w hv0 hv1 hw0 hw1 hvw hy => ?_,
    fun v w hv0 hv1 hw0 hw1 hvw hside => lemma48b H hda hv0 hv1 hw0 hw1 hvw hside,
    lemma48c H hda⟩
  have h48 := lemma48a H hda hv0 hv1 hw0 hw1 hvw hy
  have h1 := hov v w hv0 hv1 hw0 hw1
  have ha := H.frame.two_le.1
  exact ⟨⟨by omega, by omega⟩, ⟨hy, h1⟩, h48.1, h48.2⟩

/-- Helper: end-row interval description for a vertical tile in `TypeH2`. -/
private theorem typeH2_end_rows {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ i₁ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH2 a b d t i₀ i₁ κ) (hda : d < a) {v : Fin 5}
    (hv0 : v ≠ i₀) (hv1 : v ≠ i₁) :
    let uBot := if (κ v).negY then colCount (t i₀) (a - 1) else colCount (t i₀) 0
    let uTop := if (κ v).negY then colCount (t i₀) 0 else colCount (t i₀) (a - 1)
    rowCount (t v) ((κ v).boxY a) = uBot ∧
    rowCount (t v) ((κ v).boxY a + a - 1) = uTop ∧
    (∃ p : ℤ, ∀ x : ℤ, (x, (κ v).boxY a) ∈ t v ↔ p ≤ x ∧ x < p + uBot) ∧
    (∃ q : ℤ, ∀ x : ℤ, (x, (κ v).boxY a + a - 1) ∈ t v ↔ q ≤ x ∧ x < q + uTop) := by
  have F := H.frame
  have hvv := H.vert v hv0 hv1
  obtain ⟨h0, h1⟩ := lemma43a H hda
  have hbot_mem : ∀ x : ℤ, (x, (κ v).boxY a) ∈ t v ↔
      0 ≤ (if (κ v).negX then (κ v).shift.1 - x else x - (κ v).shift.1) ∧
      (if (κ v).negX then (κ v).shift.1 - x else x - (κ v).shift.1) <
        (if (κ v).negY then colCount (t i₀) (a - 1) else colCount (t i₀) 0) := by
    intro x
    have hvm := F.vertical_mem hvv
      (if (κ v).negY then a - 1 else 0)
      (if (κ v).negX then (κ v).shift.1 - x else x - (κ v).shift.1)
    have ex : (if (κ v).negX then -(if (κ v).negX then (κ v).shift.1 - x else x - (κ v).shift.1)
        else (if (κ v).negX then (κ v).shift.1 - x else x - (κ v).shift.1)) + (κ v).shift.1 = x := by
      cases (κ v).negX <;> simp
    have ey : (if (κ v).negY then -(if (κ v).negY then a - 1 else 0)
        else (if (κ v).negY then a - 1 else 0)) + (κ v).shift.2 = (κ v).boxY a := by
      cases hny : (κ v).negY <;>
        simp only [GridIso.boxY, hny, Bool.false_eq_true, ite_true, ite_false] <;> ring
    rw [ex, ey] at hvm
    rw [hvm]
    cases (κ v).negY <;> simp only [Bool.false_eq_true, ite_true, ite_false]
    · exact h0 _
    · exact h1 _
  have htop_mem : ∀ x : ℤ, (x, (κ v).boxY a + a - 1) ∈ t v ↔
      0 ≤ (if (κ v).negX then (κ v).shift.1 - x else x - (κ v).shift.1) ∧
      (if (κ v).negX then (κ v).shift.1 - x else x - (κ v).shift.1) <
        (if (κ v).negY then colCount (t i₀) 0 else colCount (t i₀) (a - 1)) := by
    intro x
    have hvm := F.vertical_mem hvv
      (if (κ v).negY then 0 else a - 1)
      (if (κ v).negX then (κ v).shift.1 - x else x - (κ v).shift.1)
    have ex : (if (κ v).negX then -(if (κ v).negX then (κ v).shift.1 - x else x - (κ v).shift.1)
        else (if (κ v).negX then (κ v).shift.1 - x else x - (κ v).shift.1)) + (κ v).shift.1 = x := by
      cases (κ v).negX <;> simp
    have ey : (if (κ v).negY then -(if (κ v).negY then 0 else a - 1)
        else (if (κ v).negY then 0 else a - 1)) + (κ v).shift.2 = (κ v).boxY a + a - 1 := by
      unfold GridIso.boxY; cases (κ v).negY <;> simp <;> omega
    rw [ex, ey] at hvm
    rw [hvm]
    cases (κ v).negY <;> simp only [Bool.false_eq_true, ite_true, ite_false]
    · exact h1 _
    · exact h0 _
  have hrcB : rowCount (t v) ((κ v).boxY a) =
      if (κ v).negY then colCount (t i₀) (a - 1) else colCount (t i₀) 0 := by
    have h := F.vertical_rowCount hvv (if (κ v).negY then a - 1 else 0)
    have ey : (if (κ v).negY then -(if (κ v).negY then a - 1 else 0)
        else (if (κ v).negY then a - 1 else 0)) + (κ v).shift.2 = (κ v).boxY a := by
      cases hny : (κ v).negY <;>
        simp only [GridIso.boxY, hny, Bool.false_eq_true, ite_true, ite_false] <;> ring
    rw [ey] at h
    cases hny : (κ v).negY <;> simp only [hny, Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;>
      exact h
  have hrcT : rowCount (t v) ((κ v).boxY a + a - 1) =
      if (κ v).negY then colCount (t i₀) 0 else colCount (t i₀) (a - 1) := by
    have h := F.vertical_rowCount hvv (if (κ v).negY then 0 else a - 1)
    have ey : (if (κ v).negY then -(if (κ v).negY then 0 else a - 1)
        else (if (κ v).negY then 0 else a - 1)) + (κ v).shift.2 = (κ v).boxY a + a - 1 := by
      unfold GridIso.boxY; cases (κ v).negY <;> simp <;> omega
    rw [ey] at h
    cases hny : (κ v).negY <;> simp only [hny, Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;>
      exact h
  refine ⟨hrcB, hrcT, ?_, ?_⟩
  · cases hnx : (κ v).negX
    · refine ⟨(κ v).shift.1, fun x => ?_⟩
      rw [hbot_mem x]; simp only [hnx, Bool.false_eq_true, ite_false]; omega
    · refine ⟨(κ v).shift.1 + 1 -
          (if (κ v).negY then colCount (t i₀) (a - 1) else colCount (t i₀) 0), fun x => ?_⟩
      rw [hbot_mem x]; simp only [hnx, ite_true]; omega
  · cases hnx : (κ v).negX
    · refine ⟨(κ v).shift.1, fun x => ?_⟩
      rw [htop_mem x]; simp only [hnx, Bool.false_eq_true, ite_false]; omega
    · refine ⟨(κ v).shift.1 + 1 -
          (if (κ v).negY then colCount (t i₀) 0 else colCount (t i₀) (a - 1)), fun x => ?_⟩
      rw [htop_mem x]; simp only [hnx, ite_true]; omega

/-- Two disjoint intervals of length `m ≥ 1` whose union is `[lo, lo + 2m)` are its two
halves `[lo, lo + m)` and `[lo + m, lo + 2m)`. -/
private theorem two_intervals_halves {p₁ p₂ lo m : ℤ} (hm : 1 ≤ m)
    (hdisj : ∀ x, ¬ ((p₁ ≤ x ∧ x < p₁ + m) ∧ (p₂ ≤ x ∧ x < p₂ + m)))
    (hunion : ∀ x, ((p₁ ≤ x ∧ x < p₁ + m) ∨ (p₂ ≤ x ∧ x < p₂ + m)) ↔
      (lo ≤ x ∧ x < lo + 2 * m)) :
    (p₁ = lo ∧ p₂ = lo + m) ∨ (p₂ = lo ∧ p₁ = lo + m) := by
  have hlo := (hunion lo).2 ⟨le_rfl, by omega⟩
  have hp1_lo : lo ≤ p₁ := ((hunion p₁).1 (Or.inl ⟨le_rfl, by omega⟩)).1
  have hp2_lo : lo ≤ p₂ := ((hunion p₂).1 (Or.inr ⟨le_rfl, by omega⟩)).1
  have hp1_hi : p₁ + m - 1 < lo + 2 * m := ((hunion (p₁ + m - 1)).1 (Or.inl ⟨by omega, by omega⟩)).2
  have hp2_hi : p₂ + m - 1 < lo + 2 * m := ((hunion (p₂ + m - 1)).1 (Or.inr ⟨by omega, by omega⟩)).2
  rcases hlo with h1 | h2
  · left
    have ep1 : p₁ = lo := by omega
    have hdisj_p2 : ¬ (p₂ < lo + m) := fun hlt =>
      hdisj p₂ ⟨⟨by omega, by omega⟩, ⟨le_rfl, by omega⟩⟩
    have hm_in := (hunion (lo + m)).2 ⟨by omega, by omega⟩
    omega
  · right
    have ep2 : p₂ = lo := by omega
    have hdisj_p1 : ¬ (p₁ < lo + m) := fun hlt =>
      hdisj p₁ ⟨⟨le_rfl, by omega⟩, ⟨by omega, by omega⟩⟩
    have hm_in := (hunion (lo + m)).2 ⟨by omega, by omega⟩
    omega

/-- **Lemma 41 (`lem:extreme`)**: Complete statement of parts (a), (b), (c) for the extreme
rows in Case (II.3), including exact outside-`T` / outside-`T'` equalities, the explicit
image tiling under `G` (`flipY b` or `halfTurn a b`), the 2-to-1 halves `[c - m, c)` and
`[c, c + m)` in (b), and distinctness in (c). -/
theorem lemma41_extreme {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ i₁ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH2 a b d t i₀ i₁ κ) (hda : d < a) {s : ℤ}
    (hs : FullRows (t i₀) a s) :
    -- Counts and disjointness
    (1 ≤ (bottomTiles a s κ i₀ i₁).card ∧ 1 ≤ (upperTiles a b s κ i₀ i₁).card ∧
      (bottomTiles a s κ i₀ i₁).card + (upperTiles a b s κ i₀ i₁).card ≤ 3 ∧
      Disjoint (bottomTiles a s κ i₀ i₁) (upperTiles a b s κ i₀ i₁)) ∧
    -- (a) exact outside-T / outside-T' equalities, G-correspondence, and explicit G-image tiling
    (let G : GridIso := if (κ i₁).negX then GridIso.halfTurn a b else GridIso.flipY b;
      (∀ x : ℤ, 0 ≤ x → x < a →
        ((x, s) ∉ t i₀ ↔ ∃ v ∈ bottomTiles a s κ i₀ i₁, (x, s) ∈ t v)) ∧
      (∀ x : ℤ, 0 ≤ x → x < a →
        ((x, b - 1 - s) ∉ t i₁ ↔ ∃ w ∈ upperTiles a b s κ i₀ i₁, (x, b - 1 - s) ∈ t w)) ∧
      (∀ x : ℤ, 0 ≤ x → x < a →
        ((∃ v ∈ bottomTiles a s κ i₀ i₁, (x, s) ∈ t v) ↔
         (∃ w ∈ upperTiles a b s κ i₀ i₁, G.apply (x, s) ∈ t w))) ∧
      ((t i₁).image G.apply = t i₀ ∧ (t i₀).image G.apply = t i₁ ∧
        TypeH2 a b d (fun i => (t (Equiv.swap i₀ i₁ i)).image G.apply) i₀ i₁
          (fun i => G.comp (κ (Equiv.swap i₀ i₁ i))) ∧
        bottomTiles a s (fun i => G.comp (κ (Equiv.swap i₀ i₁ i))) i₀ i₁ =
          upperTiles a b s κ i₀ i₁ ∧
        upperTiles a b s (fun i => G.comp (κ (Equiv.swap i₀ i₁ i))) i₀ i₁ =
          bottomTiles a s κ i₀ i₁)) ∧
    -- (b) u₀ = u₁ => P = Q = 1; P = 2 ∧ Q = 1 => m, c and the two halves [c - m, c), [c, c + m)
    ((colCount (t i₀) 0 = colCount (t i₀) (a - 1) →
        (bottomTiles a s κ i₀ i₁).card = 1 ∧ (upperTiles a b s κ i₀ i₁).card = 1) ∧
      ((bottomTiles a s κ i₀ i₁).card = 2 → (upperTiles a b s κ i₀ i₁).card = 1 →
        ∃ (m c : ℤ) (B₁ B₂ W : Fin 5),
          1 ≤ m ∧
          min (colCount (t i₀) 0) (colCount (t i₀) (a - 1)) = m ∧
          max (colCount (t i₀) 0) (colCount (t i₀) (a - 1)) = 2 * m ∧
          B₁ ≠ B₂ ∧ bottomTiles a s κ i₀ i₁ = {B₁, B₂} ∧ upperTiles a b s κ i₀ i₁ = {W} ∧
          (∀ x : ℤ, (x, s) ∈ t B₁ ↔ c - m ≤ x ∧ x < c) ∧
          (∀ x : ℤ, (x, s) ∈ t B₂ ↔ c ≤ x ∧ x < c + m) ∧
          (∀ x : ℤ, (x, b - 1 - s) ∈ t W ↔
            c - m ≤ (if (κ i₁).negX then a - 1 - x else x) ∧
            (if (κ i₁).negX then a - 1 - x else x) < c + m) ∧
          rowCount (t W) (b - 1 - s) = 2 * m ∧
          rowCount (t W) (b - a - s) = m)) ∧
    -- (c)
    (∀ v w, v ≠ i₀ → v ≠ i₁ → w ≠ i₀ → w ≠ i₁ → v ≠ w →
      (κ v).boxY a = (κ w).boxY a →
      ¬ ((κ v).boxX d ≤ (κ w).shift.1 ∧ (κ w).shift.1 < (κ v).boxX d + d)) := by
  have F := H.frame
  have ha := F.two_le.1
  have hsd := (fullRows_unique F hs).2.1
  have hcounts := counts_bottom_top H hda hs
  have hdisj := (lemma37_ii3walls H hda hs).2.2.2
  obtain ⟨hT', hT, -, -⟩ := lemma43b H hda hs
  obtain ⟨hbot, htop, hsum⟩ := lemma52a H hda hs
  have hL_out : ∀ x : ℤ, 0 ≤ x → x < a →
      ((x, s) ∉ t i₀ ↔ ∃ v ∈ bottomTiles a s κ i₀ i₁, (x, s) ∈ t v) := by
    intro x hx0 hxa
    constructor
    · intro hxT
      obtain ⟨j, hj⟩ := F.isTiling.exists_tile (c := (x, s))
        (mem_R.2 ⟨⟨hx0, hxa⟩, by have := (fullRows_unique F hs).1; omega,
          by have := (corollary42 H hs).1.2.2.2; omega⟩)
      have hj0 : j ≠ i₀ := fun e => hxT (e ▸ hj)
      have hj1 : j ≠ i₁ := fun e => hT' x (e ▸ hj)
      exact ⟨j, (hbot j hj0 hj1).1 ⟨x, hj⟩, hj⟩
    · rintro ⟨v, hv, hc⟩ hxT
      have hv0 := (Finset.mem_filter.1 hv).2.1
      exact hv0 (F.isTiling.tile_unique hc hxT)
  have hR_out : ∀ x : ℤ, 0 ≤ x → x < a →
      ((x, b - 1 - s) ∉ t i₁ ↔ ∃ w ∈ upperTiles a b s κ i₀ i₁, (x, b - 1 - s) ∈ t w) := by
    intro x hx0 hxa
    constructor
    · intro hxT'
      obtain ⟨j, hj⟩ := F.isTiling.exists_tile (c := (x, b - 1 - s))
        (mem_R.2 ⟨⟨hx0, hxa⟩,
          by have := (corollary42 H hs).1.2.2.2; have := (fullRows_unique F hs).2.1; omega,
          by have := (fullRows_unique F hs).1; omega⟩)
      have hj1 : j ≠ i₁ := fun e => hxT' (e ▸ hj)
      have hj0 : j ≠ i₀ := fun e => hT x (e ▸ hj)
      exact ⟨j, (htop j hj0 hj1).1 ⟨x, hj⟩, hj⟩
    · rintro ⟨w, hw, hc⟩ hxT'
      have hw1 := (Finset.mem_filter.1 hw).2.2.1
      exact hw1 (F.isTiling.tile_unique hc hxT')
  have hG_apply : ∀ x y : ℤ,
      (if (κ i₁).negX then GridIso.halfTurn a b else GridIso.flipY b).apply (x, y) =
      ((if (κ i₁).negX then a - 1 - x else x), b - 1 - y) := by
    intro x y
    cases (κ i₁).negX <;> simp [GridIso.flipY_apply, GridIso.halfTurn_apply]
  have hG_corresp : ∀ x : ℤ, 0 ≤ x → x < a →
      ((∃ v ∈ bottomTiles a s κ i₀ i₁, (x, s) ∈ t v) ↔
       (∃ w ∈ upperTiles a b s κ i₀ i₁,
         (if (κ i₁).negX then GridIso.halfTurn a b else GridIso.flipY b).apply (x, s) ∈ t w)) := by
    intro x hx0 hxa
    rw [hG_apply, ← hL_out x hx0 hxa, ← hR_out _ (by split <;> omega) (by split <;> omega),
      H.top_mem, show b - 1 - (b - 1 - s) = s by ring]
    cases (κ i₁).negX <;> simp [show a - 1 - (a - 1 - x) = x by ring]
  have hG_img :
      let G : GridIso := if (κ i₁).negX then GridIso.halfTurn a b else GridIso.flipY b
      (t i₁).image G.apply = t i₀ ∧ (t i₀).image G.apply = t i₁ ∧
      TypeH2 a b d (fun i => (t (Equiv.swap i₀ i₁ i)).image G.apply) i₀ i₁
        (fun i => G.comp (κ (Equiv.swap i₀ i₁ i))) ∧
      bottomTiles a s (fun i => G.comp (κ (Equiv.swap i₀ i₁ i))) i₀ i₁ =
        upperTiles a b s κ i₀ i₁ ∧
      upperTiles a b s (fun i => G.comp (κ (Equiv.swap i₀ i₁ i))) i₀ i₁ =
        bottomTiles a s κ i₀ i₁ := by
    have hsets : ∀ G : GridIso,
        (∀ i, i ≠ i₀ → i ≠ i₁ → (G.comp (κ i)).boxY a = b - a - (κ i).boxY a) →
        bottomTiles a s (fun i => G.comp (κ (Equiv.swap i₀ i₁ i))) i₀ i₁ =
          upperTiles a b s κ i₀ i₁ ∧
        upperTiles a b s (fun i => G.comp (κ (Equiv.swap i₀ i₁ i))) i₀ i₁ =
          bottomTiles a s κ i₀ i₁ := by
      intro G hG
      constructor <;> ext i <;>
        simp only [bottomTiles, upperTiles, Finset.mem_filter, Finset.mem_univ, true_and] <;>
        constructor <;> rintro ⟨h0, h1, h2⟩ <;>
        rw [Equiv.swap_apply_of_ne_of_ne h0 h1] at * <;>
        have := hG i h0 h1 <;> exact ⟨h0, h1, by omega⟩
    cases hG : (κ i₁).negX
    · simp only [Bool.false_eq_true, ite_false]
      obtain ⟨hT10, H'⟩ := square_reflect H hG
      have hT01 : (t i₀).image (GridIso.flipY b).apply = t i₁ := by
        rw [← hT10, ← GridIso.image_comp]
        have : (GridIso.flipY b).comp (GridIso.flipY b) = GridIso.one := by
          simp [GridIso.comp, GridIso.one, GridIso.flipY, GridIso.apply]
        have h1 : GridIso.one.apply = id := funext GridIso.one_apply
        rw [this, h1, Finset.image_id]
      refine ⟨hT10, hT01, H', hsets (GridIso.flipY b) fun i h0 h1 => ?_⟩
      generalize κ i = g; obtain ⟨sw, n, m, u, v⟩ := g
      cases m <;> simp [GridIso.comp, GridIso.boxY, GridIso.flipY, GridIso.apply] <;> omega
    · simp only [ite_true]
      -- Directly construct the halfTurn image tiling (same proof as private lemma54_half_turn)
      have hT10 : (t i₁).image (GridIso.halfTurn a b).apply = t i₀ := by
        ext ⟨x, y⟩
        rw [GridIso.mem_image_iff]
        simp only [GridIso.halfTurn, GridIso.inv, GridIso.apply, ite_true, Bool.false_eq_true,
          ite_false, show -x + (a - 1) = a - 1 - x by ring,
          show -y + (b - 1) = b - 1 - y by ring]
        rw [H.top_mem, hG, ite_eq_left rfl, show a - 1 - (a - 1 - x) = x by ring,
          show b - 1 - (b - 1 - y) = y by ring]
      have hinv : (GridIso.halfTurn a b).comp (GridIso.halfTurn a b) = GridIso.one := by
        simp [GridIso.comp, GridIso.one, GridIso.halfTurn, GridIso.apply]
      have hT01 : (t i₀).image (GridIso.halfTurn a b).apply = t i₁ := by
        have h1 : GridIso.one.apply = id := funext GridIso.one_apply
        rw [← hT10, ← GridIso.image_comp, hinv, h1, Finset.image_id]
      have hκ1 : κ i₁ = GridIso.halfTurn a b := by
        rcases H.mirror_form with h | h
        · rw [hG] at h; exact absurd h.1.symm Bool.false_ne_true
        · have h1 : (κ i₁).swap = false := H.horiz
          have h2 : (κ i₁).negX = true := hG
          have h3 : (κ i₁).negY = true := H.down
          have h4 : (κ i₁).shift.1 = a - 1 := h.2
          have h5 : (κ i₁).shift.2 = b - 1 := H.top
          cases hg : κ i₁ with
          | mk sw nx ny sh =>
            cases sh with
            | mk sx sy =>
              simp only [hg] at h1 h2 h3 h4 h5
              subst h1 h2 h3 h4 h5
              rfl
      have ht := F.isTiling.halfTurn.reindex (Equiv.swap i₀ i₁)
      have H' : TypeH2 a b d
          (fun i => (t (Equiv.swap i₀ i₁ i)).image (GridIso.halfTurn a b).apply) i₀ i₁
          (fun i => (GridIso.halfTurn a b).comp (κ (Equiv.swap i₀ i₁ i))) := by
        refine ⟨⟨ht.disjoint, ht.cover, ?_, ?_, ?_, ?_, ?_, ?_⟩, H.ne, ?_, ?_, ?_, ?_⟩
        · simpa only [Equiv.swap_apply_left, hT10] using F.poly
        · simpa only [Equiv.swap_apply_left, hT10] using F.nonrect
        · simpa only [Equiv.swap_apply_left, hT10] using F.row0
        · simpa only [Equiv.swap_apply_left, hT10] using F.rows
        · intro i; rw [Equiv.swap_apply_left, hT10, GridIso.image_comp, ← F.image]
        · rw [Equiv.swap_apply_left, hκ1, hinv]
        · simp [F.base, GridIso.comp, GridIso.one, GridIso.halfTurn]
        · simp [F.base, GridIso.comp, GridIso.one, GridIso.halfTurn]
        · simp [F.base, GridIso.comp, GridIso.one, GridIso.halfTurn, GridIso.apply]
        · intro i h0 h1
          simp [Equiv.swap_apply_of_ne_of_ne h0 h1, GridIso.comp, GridIso.halfTurn, H.vert i h0 h1]
      refine ⟨hT10, hT01, H', hsets (GridIso.halfTurn a b) fun i h0 h1 => ?_⟩
      generalize κ i = g; obtain ⟨sw, n, m, u, v⟩ := g
      cases m <;> simp [GridIso.comp, GridIso.boxY, GridIso.halfTurn, GridIso.apply] <;> omega
  refine ⟨⟨hcounts.1, hcounts.2.1, hcounts.2.2, hdisj⟩,
    ⟨hL_out, hR_out, hG_corresp, hG_img⟩,
    ⟨fun hu => lemma52b H hda hs hu, fun hP2 hQ1 => ?_⟩,
    fun v w hv0 hv1 hw0 hw1 hvw hy => lemma52c H hda hv0 hv1 hw0 hw1 hvw hy⟩
  -- Part (b) second half: P = 2, Q = 1
  obtain ⟨B₁, B₂, hBne, hBset⟩ := Finset.card_eq_two.1 hP2
  obtain ⟨W, hWset⟩ := Finset.card_eq_one.1 hQ1
  have mB1 : B₁ ∈ bottomTiles a s κ i₀ i₁ := by simp [hBset]
  have mB2 : B₂ ∈ bottomTiles a s κ i₀ i₁ := by simp [hBset]
  have mW : W ∈ upperTiles a b s κ i₀ i₁ := by simp [hWset]
  have kB1 := Finset.mem_filter.1 mB1
  have kB2 := Finset.mem_filter.1 mB2
  have kW := Finset.mem_filter.1 mW
  obtain ⟨-, hB1_0, hB1_1, yB1⟩ := kB1
  obtain ⟨-, hB2_0, hB2_1, yB2⟩ := kB2
  obtain ⟨-, hW_0, hW_1, yW⟩ := kW
  obtain ⟨rcB1, -, ⟨p₁, hp₁⟩, -⟩ := typeH2_end_rows H hda hB1_0 hB1_1
  obtain ⟨rcB2, -, ⟨p₂, hp₂⟩, -⟩ := typeH2_end_rows H hda hB2_0 hB2_1
  obtain ⟨rcWb, rcWt, -, ⟨qW, hqW⟩⟩ := typeH2_end_rows H hda hW_0 hW_1
  rw [yB1] at rcB1 hp₁
  rw [yB2] at rcB2 hp₂
  rw [yW] at rcWb
  rw [yW, show b - a - s + a - 1 = b - 1 - s by ring] at rcWt hqW
  rw [hBset, Finset.sum_pair hBne, hWset, Finset.sum_singleton] at hsum
  have hu0_pos : 1 ≤ colCount (t i₀) 0 := by
    have := ((lemma43a H hda).1 0).1 (F.row0 0 le_rfl (by omega)); omega
  have hu1_pos : 1 ≤ colCount (t i₀) (a - 1) := by
    have := ((lemma43a H hda).2 0).1 (F.row0 (a - 1) (by omega) (by omega)); omega
  let m := min (colCount (t i₀) 0) (colCount (t i₀) (a - 1))
  have hm_eq : m = min (colCount (t i₀) 0) (colCount (t i₀) (a - 1)) := rfl
  have hm1 : 1 ≤ m := le_min hu0_pos hu1_pos
  have hvals : max (colCount (t i₀) 0) (colCount (t i₀) (a - 1)) = 2 * m ∧
      (if (κ B₁).negY then colCount (t i₀) (a - 1) else colCount (t i₀) 0) = m ∧
      (if (κ B₂).negY then colCount (t i₀) (a - 1) else colCount (t i₀) 0) = m ∧
      (if (κ W).negY then colCount (t i₀) 0 else colCount (t i₀) (a - 1)) = 2 * m ∧
      (if (κ W).negY then colCount (t i₀) (a - 1) else colCount (t i₀) 0) = m := by
    cases h1 : (κ B₁).negY <;> cases h2 : (κ B₂).negY <;> cases h3 : (κ W).negY <;>
      simp only [h1, h2, h3, Bool.false_eq_true, ite_true, ite_false] at rcB1 rcB2 rcWb rcWt ⊢ <;>
      simp only [m, min_def, max_def] <;> split_ifs <;> omega
  obtain ⟨hmax, hlen1, hlen2, hlenWt, hlenWb⟩ := hvals
  rw [hlen1] at hp₁
  rw [hlen2] at hp₂
  rw [hlenWt] at hqW rcWt
  rw [hlenWb] at rcWb
  -- Image of top row of W under G_x is an interval `[lo, lo + 2 * m)`
  let lo : ℤ := if (κ i₁).negX then a - (qW + 2 * m) else qW
  have hI : ∀ x : ℤ, ((x, s) ∈ t B₁ ∨ (x, s) ∈ t B₂) ↔ (lo ≤ x ∧ x < lo + 2 * m) := by
    intro x
    by_cases hx : 0 ≤ x ∧ x < a
    · have hc := hG_corresp x hx.1 hx.2
      rw [hG_apply, hBset, hWset] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at hc
      rw [hc, hqW]
      simp only [lo]
      cases (κ i₁).negX <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
    · constructor
      · rintro (h | h)
        · exact absurd (mem_R.1 (F.isTiling.subset_R B₁ h)).1 hx
        · exact absurd (mem_R.1 (F.isTiling.subset_R B₂ h)).1 hx
      · rintro ⟨h1, h2⟩
        exfalso
        have hmem : (if (κ i₁).negX then a - 1 - x else x, b - 1 - s) ∈ t W := by
          rw [hqW]; simp only [lo] at h1 h2
          cases hG : (κ i₁).negX <;>
            simp only [hG, Bool.false_eq_true, ite_true, ite_false] at h1 h2 ⊢ <;> omega
        have hWbd := (mem_R.1 (F.isTiling.subset_R W hmem)).1
        cases hG : (κ i₁).negX <;> simp only [hG, Bool.false_eq_true, ite_true, ite_false] at hWbd <;>
          exact hx (by omega)
  have hdisj_int : ∀ x, ¬ ((p₁ ≤ x ∧ x < p₁ + m) ∧ (p₂ ≤ x ∧ x < p₂ + m)) := fun x ⟨h1, h2⟩ =>
    hBne (F.isTiling.tile_unique ((hp₁ x).2 h1) ((hp₂ x).2 h2))
  have hunion_int : ∀ x, ((p₁ ≤ x ∧ x < p₁ + m) ∨ (p₂ ≤ x ∧ x < p₂ + m)) ↔
      (lo ≤ x ∧ x < lo + 2 * m) := fun x => by
    rw [← hp₁ x, ← hp₂ x]; exact hI x
  have hW_iff : ∀ x : ℤ, (x, b - 1 - s) ∈ t W ↔
      lo + m - m ≤ (if (κ i₁).negX then a - 1 - x else x) ∧
      (if (κ i₁).negX then a - 1 - x else x) < lo + m + m := by
    intro x
    rw [hqW]; simp only [lo]
    cases (κ i₁).negX <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega
  rcases two_intervals_halves hm1 hdisj_int hunion_int with ⟨hp1_eq, hp2_eq⟩ | ⟨hp2_eq, hp1_eq⟩
  · refine ⟨m, lo + m, B₁, B₂, W, hm1, rfl, hmax, hBne, hBset, hWset,
      fun x => by rw [hp₁ x]; omega, fun x => by rw [hp₂ x]; omega, hW_iff, rcWt, rcWb⟩
  · refine ⟨m, lo + m, B₂, B₁, W, hm1, rfl, hmax, hBne.symm,
      by rw [hBset, Finset.pair_comm], hWset,
      fun x => by rw [hp₂ x]; omega, fun x => by rw [hp₁ x]; omega, hW_iff, rcWt, rcWb⟩

/-- **Proposition 42 (`prop:oneone`)**: `P_b = Q_t = 1` does not occur. -/
theorem proposition42_oneone {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ i₁ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH2 a b d t i₀ i₁ κ) (hda : d < a) {s : ℤ}
    (hs : FullRows (t i₀) a s) (hP : (bottomTiles a s κ i₀ i₁).card = 1)
    (hQ : (upperTiles a b s κ i₀ i₁).card = 1) : False :=
  proposition53 H hda hs hP hQ

/-- **Proposition 43 (`prop:twoone`)**: `P_b = Q_t`. -/
theorem proposition43_twoone {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ i₁ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH2 a b d t i₀ i₁ κ) (hda : d < a) {s : ℤ}
    (hs : FullRows (t i₀) a s) :
    (bottomTiles a s κ i₀ i₁).card = (upperTiles a b s κ i₀ i₁).card :=
  proposition54 H hda hs

/-- **Proposition 44 (`prop:ii3`)**: Case (II.3) does not occur for `k = 5`. -/
theorem proposition44_ii3 {a b d : ℤ} {t : Fin 5 → Finset Cell} {i₀ i₁ : Fin 5}
    {κ : Fin 5 → GridIso} (H : TypeH2 a b d t i₀ i₁ κ) : False :=
  theorem55 H

/-! ## Proposition 45 (`prop:three-horizontal`) and Proposition 46 (`prop:ii1`): Three copies & Case (II.1) -/

/-- **Proposition 45 (`prop:three-horizontal`)**: No rectangle `R(a, b)` has a 3-copy tiling
by a non-rectangular polyomino in which `T = t i₀` contains row 0, a second tile `T' = t i₁`
is horizontal with spine row `b - 1` (not assuming down-type; deduced from `ySpan ⊆ [0, b)`),
and the third tile `V` is vertical. -/
theorem proposition45_three_horizontal {a b d : ℤ} {t : Fin 3 → Finset Cell} {i₀ i₁ v : Fin 3}
    {κ : Fin 3 → GridIso} (F : Frame a b d t i₀ κ) (h10 : i₁ ≠ i₀) (hv0 : v ≠ i₀) (hv1 : v ≠ i₁)
    (hhoriz : (κ i₁).swap = false) (htop : (κ i₁).shift.2 = b - 1) (hvert : (κ v).swap = true) :
    False := by
  have hd := F.two_le_d
  have hdown : (κ i₁).negY = true := by
    by_contra hup
    rw [Bool.not_eq_true] at hup
    obtain ⟨x, hx⟩ := F.horizontal_far_row hhoriz
    simp only [hup, Bool.false_eq_true, ite_false, htop] at hx
    have hR := mem_R.1 (F.isTiling.subset_R i₁ hx)
    dsimp only at hR
    omega
  have H2 : TypeH2 a b d t i₀ i₁ κ :=
    { frame := F
      ne := h10
      horiz := hhoriz
      down := hdown
      top := htop
      vert := fun i hi0 hi1 => by
        have : i = v := by omega
        rwa [this] }
  exact proposition61 H2

/-- **Proposition 46 (`prop:ii1`)**: Case (II.1) of Theorem 16 (`thm:shape`) does not occur:
in a 5-copy tiling of `R(a, b)` by a non-rectangular polyomino `P`, no clean horizontal line
`y = c` (`0 < c < b`) cuts `R(a, b)` into a 2-tile part and a 3-tile part (in either order). -/
theorem proposition46_ii1 {P : Finset Cell} (hP : IsPolyomino P) (hnr : ¬ IsRectangular P)
    {a b : ℤ} {t : Fin 5 → Finset Cell} (ht : IsTiling P a b t)
    {c : ℤ} (hc0 : 0 < c) (hcb : c < b) (hclean : CleanLine t c)
    (hsplit : (Finset.univ.filter fun i : Fin 5 => ∀ p ∈ t i, p.2 < c).card = 2 ∨
              (Finset.univ.filter fun i : Fin 5 => ∀ p ∈ t i, p.2 < c).card = 3) : False := by
  have hlower_compl : ∀ i : Fin 5,
      i ∉ (Finset.univ.filter fun i : Fin 5 => ∀ p ∈ t i, p.2 < c) →
      ∀ p ∈ t i, c ≤ p.2 := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rcases hclean i with h | h
    · exact absurd ⟨Finset.mem_univ i, h⟩ hi
    · exact h
  rcases hsplit with h2 | h3
  · -- Upper part has 3 tiles
    let U := Finset.univ.filter fun i : Fin 5 => ¬ ∀ p ∈ t i, p.2 < c
    have hUcard : U.card = 3 := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 5))) (p := fun i : Fin 5 => ∀ p ∈ t i, p.2 < c)
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      dsimp only [U]; omega
    let e : Fin 3 ≃ {x // x ∈ U} := (Fintype.equivFinOfCardEq (by simp [hUcard])).symm
    let f : Fin 3 → Fin 5 := fun j => (e j).1
    have hf_inj : Function.Injective f := fun i j hij => e.injective (Subtype.ext hij)
    have hlow : ∀ i : Fin 5, (∀ j : Fin 3, f j ≠ i) → ∀ p ∈ t i, p.2 < c := by
      intro i hi
      by_contra hnot
      have hmem : i ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ i, hnot⟩
      exact hi (e.symm ⟨i, hmem⟩) (by simp [f])
    have hup : ∀ j : Fin 3, ∀ p ∈ t (f j), c ≤ p.2 := fun j => by
      have hmem := Finset.mem_filter.1 (e j).2
      rcases hclean (f j) with h | h
      · exact absurd h hmem.2
      · exact h
    exact three_copy P hP hnr a (b - c) _ (ht.upper_part f hf_inj hc0.le hcb.le hup hlow)
  · -- Lower part has 3 tiles
    let L := Finset.univ.filter fun i : Fin 5 => ∀ p ∈ t i, p.2 < c
    let e : Fin 3 ≃ {x // x ∈ L} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact h3)).symm
    let f : Fin 3 → Fin 5 := fun j => (e j).1
    have hf_inj : Function.Injective f := fun i j hij => e.injective (Subtype.ext hij)
    have hlow : ∀ j : Fin 3, ∀ p ∈ t (f j), p.2 < c := fun j =>
      (Finset.mem_filter.1 (e j).2).2
    have hup : ∀ i : Fin 5, (∀ j : Fin 3, f j ≠ i) → ∀ p ∈ t i, c ≤ p.2 := by
      intro i hi
      apply hlower_compl i
      intro hmem
      exact hi (e.symm ⟨i, hmem⟩) (by simp [f])
    exact three_copy P hP hnr a c _ (ht.lower_part f hf_inj hc0.le hcb.le hlow hup)

end PolyominoOddOrder
