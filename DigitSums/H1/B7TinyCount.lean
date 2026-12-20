import DigitSums.H1.B7LowHeightSplit

/-!
# Counting low-height frequencies and the trivial progression bound (E, 20 Dec)

* `card_lowHeight_le`: `#{h < P : h_P(h/P) < T} ≤ 2 (T+1)^3` for `T ≥ 1`.
* `sum_maxAPMod_trivial`: for `1`-bounded `χ` and `θ ≤ 1`,
  `∑_{q ≤ N^θ, (q,W)=1} max_y max_a |Δ_{f,χ}| ≤ 2 N (1 + log N)(2 + log N)`.
No `sorry`, no `axiom`, no `native_decide`.
-/

namespace B7TinyCount

open Real Finset
open SpecB7LargeBase B7WireCore B7FourierSplit B7LargeBaseWire B7LowHeightSplit
open DigitSums.H1.Spec (heightAtLeast dnint)
open scoped Classical

set_option linter.unusedVariables false

/-- The integers `h` with `|j h - m P| < T` lie in an interval of length `2T/j`. -/
lemma card_strip_le {P j m : ℕ} (hj : 1 ≤ j) {T : ℝ} (hT : 0 ≤ T) :
    (((Finset.range P).filter
      (fun h : ℕ => |(j : ℝ) * (h : ℝ) - (m : ℝ) * (P : ℝ)| < T)).card : ℝ) ≤ 2 * T + 1 := by
  have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < (j : ℝ) := by linarith
  set lo : ℕ := Nat.ceil (((m : ℝ) * (P : ℝ) - T) / (j : ℝ))
  set hi : ℕ := Nat.floor (((m : ℝ) * (P : ℝ) + T) / (j : ℝ))
  have hsub : (Finset.range P).filter
      (fun h : ℕ => |(j : ℝ) * (h : ℝ) - (m : ℝ) * (P : ℝ)| < T) ⊆ Finset.Icc lo hi := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_range] at hh
    obtain ⟨_, habs⟩ := hh
    rw [abs_lt] at habs
    rw [Finset.mem_Icc]
    constructor
    · rw [Nat.ceil_le, div_le_iff₀ hj0]; linarith
    · apply Nat.le_floor
      rw [le_div_iff₀ hj0]; linarith
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) ?_
  rw [Nat.card_Icc]
  have hlo : ((m : ℝ) * (P : ℝ) - T) / (j : ℝ) ≤ (lo : ℝ) := Nat.le_ceil _
  have hhi : (hi : ℝ) ≤ ((m : ℝ) * (P : ℝ) + T) / (j : ℝ) :=
    Nat.floor_le (div_nonneg (by positivity) hj0.le)
  have hdiff : ((m : ℝ) * (P : ℝ) + T) / (j : ℝ) - ((m : ℝ) * (P : ℝ) - T) / (j : ℝ) ≤ 2 * T := by
    rw [← sub_div, div_le_iff₀ hj0]; nlinarith
  rcases le_or_gt lo (hi + 1) with hle | hlt
  · rw [Nat.cast_sub hle]; push_cast; linarith
  · rw [Nat.sub_eq_zero_of_le hlt.le]; simp; linarith

/-- **Count of low-height frequencies.** `#{h < P : ¬ h_P(h/P) ≥ T} ≤ 2 (T+1)^3`. -/
theorem card_lowHeight_le {P : ℕ} (hP : 1 ≤ P) {T : ℝ} (hT : 1 ≤ T) :
    (((Finset.range P).filter
      (fun h : ℕ => ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) T)).card : ℝ) ≤
        2 * (T + 1) ^ 3 := by
  have hPr : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  set J : ℕ := Nat.floor T
  have hJ : (J : ℝ) ≤ T := Nat.floor_le (by linarith)
  set strip : ℕ × ℕ → Finset ℕ := fun p => (Finset.range P).filter
    (fun h : ℕ => |(p.1 : ℝ) * (h : ℝ) - (p.2 : ℝ) * (P : ℝ)| < T)
  have hsub : (Finset.range P).filter
      (fun h : ℕ => ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) T) ⊆
      ((Finset.Icc 1 J) ×ˢ (Finset.range (J + 1))).biUnion strip := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_range] at hh
    obtain ⟨hhP, hnot⟩ := hh
    unfold heightAtLeast at hnot
    push Not at hnot
    obtain ⟨j, hj1, hjlt⟩ := hnot
    set x : ℝ := (j : ℝ) * ((h : ℝ) / (P : ℝ))
    have hd0 : 0 ≤ (P : ℝ) * dnint x := mul_nonneg hPr.le (abs_nonneg _)
    have hjT : (j : ℝ) < T := by linarith
    have hjJ : j ≤ J := Nat.le_floor hjT.le
    have hx0 : 0 ≤ x := by positivity
    have hxj : x < (j : ℝ) := by
      have : (h : ℝ) / (P : ℝ) < 1 := by
        rw [div_lt_one hPr]; exact_mod_cast hhP
      have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      calc x = (j : ℝ) * ((h : ℝ) / (P : ℝ)) := rfl
        _ < (j : ℝ) * 1 := mul_lt_mul_of_pos_left this hj0
        _ = (j : ℝ) := mul_one _
    have hr0 : 0 ≤ round x := by
      rw [round_eq]; exact Int.floor_nonneg.mpr (by linarith)
    have hrj : round x ≤ (j : ℤ) := by
      have h1 := round_le_add_half x
      have h2 : ((round x : ℤ) : ℝ) < (j : ℝ) + 1 := by linarith
      have h3 : round x < (j : ℤ) + 1 := by exact_mod_cast h2
      omega
    set m : ℕ := (round x).toNat
    have hm : ((m : ℤ)) = round x := Int.toNat_of_nonneg hr0
    have hmr : (m : ℝ) = ((round x : ℤ) : ℝ) := by
      rw [← hm]; rfl
    have hmJ : m ≤ J := by omega
    rw [Finset.mem_biUnion]
    refine ⟨(j, m), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjJ⟩,
      Finset.mem_range.mpr (by omega)⟩, ?_⟩
    simp only [strip, Finset.mem_filter, Finset.mem_range]
    refine ⟨hhP, ?_⟩
    have hkey : |(j : ℝ) * (h : ℝ) - (m : ℝ) * (P : ℝ)| = (P : ℝ) * dnint x := by
      unfold dnint
      rw [hmr, ← abs_of_pos hPr, ← abs_mul, abs_of_pos hPr]
      congr 1
      simp only [x]
      field_simp
    rw [hkey]; linarith
  have hcard := Finset.card_le_card hsub
  have hbu := Finset.card_biUnion_le (s := (Finset.Icc 1 J) ×ˢ (Finset.range (J + 1))) (t := strip)
  have hstrip : ∀ p ∈ (Finset.Icc 1 J) ×ˢ (Finset.range (J + 1)),
      ((strip p).card : ℝ) ≤ 2 * T + 1 := by
    intro p hp
    have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
    exact card_strip_le hp1 (by linarith)
  have hprod : (((Finset.Icc 1 J) ×ˢ (Finset.range (J + 1))).card : ℝ) ≤ T * (T + 1) := by
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range]
    push_cast
    have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg _
    nlinarith
  calc (((Finset.range P).filter
        (fun h : ℕ => ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) T)).card : ℝ)
      ≤ ∑ p ∈ (Finset.Icc 1 J) ×ˢ (Finset.range (J + 1)), ((strip p).card : ℝ) := by
        exact_mod_cast hcard.trans hbu
    _ ≤ ∑ p ∈ (Finset.Icc 1 J) ×ˢ (Finset.range (J + 1)), (2 * T + 1) :=
        Finset.sum_le_sum hstrip
    _ = (((Finset.Icc 1 J) ×ˢ (Finset.range (J + 1))).card : ℝ) * (2 * T + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ T * (T + 1) * (2 * T + 1) :=
        mul_le_mul_of_nonneg_right hprod (by linarith)
    _ ≤ 2 * (T + 1) ^ 3 := by nlinarith

/-! ### Trivial progression bound -/

lemma card_ap_le {y q c : ℕ} (hq : 1 ≤ q) :
    ((Finset.Icc 1 y).filter (fun m => m % q = c)).card ≤ y / q + 1 := by
  have h := Finset.card_le_card_of_injOn (fun m => m / q)
    (s := (Finset.Icc 1 y).filter (fun m => m % q = c)) (t := Finset.range (y / q + 1)) ?_ ?_
  · simpa using h
  · intro m hm
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hm
    simp only [Finset.coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2)
  · intro m₁ hm₁ m₂ hm₂ heq
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hm₁ hm₂
    have h1 := Nat.div_add_mod m₁ q
    have h2 := Nat.div_add_mod m₂ q
    simp only at heq
    rw [hm₁.2] at h1; rw [hm₂.2] at h2
    rw [heq] at h1
    omega

lemma maxAPMod_sumAP_triv (f : ArithWeight) (χ : ℕ → ℂ) (hχ : ∀ n, ‖χ n‖ ≤ 1) {N q : ℕ}
    (hq : 1 ≤ q) :
    maxAPMod N q (sumAP (stdWeightVal f) χ) ≤
      ((N : ℝ) / (q : ℝ) + 1) * (1 + Real.log (N : ℝ)) := by
  have hqr : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hB0 : 0 ≤ ((N : ℝ) / (q : ℝ) + 1) * (1 + Real.log (N : ℝ)) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp
    · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpos
      have := Real.log_nonneg this
      positivity
  unfold maxAPMod
  rw [Finset.fold_max_le]
  refine ⟨hB0, fun y hy => ?_⟩
  rw [Finset.fold_max_le]
  refine ⟨hB0, fun a _ => ?_⟩
  have hyN : y ≤ N := (Finset.mem_Icc.mp hy).2
  unfold sumAP
  calc ‖∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q), (stdWeightVal f m : ℂ) * χ m‖
      ≤ ∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q),
          ‖(stdWeightVal f m : ℂ) * χ m‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q), (1 + Real.log (N : ℝ)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' := (Finset.mem_filter.mp hm).1
        rw [Finset.mem_Icc] at hm'
        rw [norm_mul]
        calc ‖(stdWeightVal f m : ℂ)‖ * ‖χ m‖ ≤ (1 + Real.log (N : ℝ)) * 1 :=
              mul_le_mul (norm_stdWeightVal_le f hm'.1 (le_trans hm'.2 hyN)) (hχ m)
                (norm_nonneg _) (by
                  have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans hm'.1 (le_trans hm'.2 hyN)
                  have := Real.log_nonneg this; linarith)
          _ = 1 + Real.log (N : ℝ) := mul_one _
    _ = (((Finset.Icc 1 y).filter (fun m => m % q = a % q)).card : ℝ) * (1 + Real.log (N : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N : ℝ) / (q : ℝ) + 1) * (1 + Real.log (N : ℝ)) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast le_trans (Finset.mem_Icc.mp hy).1 hyN
        refine mul_le_mul_of_nonneg_right ?_ (by have := Real.log_nonneg hN1; linarith)
        have hc := card_ap_le (y := y) (c := a % q) hq
        have h1 : (((Finset.Icc 1 y).filter (fun m => m % q = a % q)).card : ℝ) ≤
            ((y / q : ℕ) : ℝ) + 1 := by exact_mod_cast hc
        have h2 : ((y / q : ℕ) : ℝ) ≤ (y : ℝ) / (q : ℝ) := Nat.cast_div_le
        have h3 : (y : ℝ) / (q : ℝ) ≤ (N : ℝ) / (q : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hyN) hqr.le
        linarith

/-- **Trivial bound** over `q ≤ N^θ` (`θ ≤ 1`) for a `1`-bounded twist:
`∑_q max_y max_a |Δ_{f,χ}| ≤ 2 N (1 + log N)(2 + log N)`. -/
theorem sum_maxAPMod_trivial (f : ArithWeight) (χ : ℕ → ℂ) (hχ : ∀ n, ‖χ n‖ ≤ 1) {N : ℕ}
    (hN : 2 ≤ N) {θ : ℝ} (hθ : θ ≤ 1) (W : ℕ) :
    ∑ q ∈ modSet N θ W, maxAPMod N q (deltaAP (stdWeightVal f) χ) ≤
      2 * (N : ℝ) * (1 + Real.log (N : ℝ)) * (2 + Real.log (N : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hsub : modSet N θ W ⊆ Finset.Icc 1 N := by
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).1
    rw [Finset.mem_Icc] at hq' ⊢
    refine ⟨hq'.1, le_trans hq'.2 ?_⟩
    apply Nat.floor_le_of_le
    calc (N : ℝ) ^ θ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hθ
      _ = (N : ℝ) := Real.rpow_one _
  have hharm : ∑ q ∈ Finset.Icc 1 N, ((q : ℝ))⁻¹ ≤ 1 + Real.log (N : ℝ) := by
    have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h
  calc ∑ q ∈ modSet N θ W, maxAPMod N q (deltaAP (stdWeightVal f) χ)
      ≤ ∑ q ∈ Finset.Icc 1 N, maxAPMod N q (deltaAP (stdWeightVal f) χ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => maxAPMod_nonneg N q _
    _ ≤ ∑ q ∈ Finset.Icc 1 N, 2 * (((N : ℝ) / (q : ℝ) + 1) * (1 + Real.log (N : ℝ))) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        exact le_trans (maxAPMod_deltaAP_le_two_sumAP N q hq1 _ χ)
          (mul_le_mul_of_nonneg_left (maxAPMod_sumAP_triv f χ hχ hq1) (by norm_num))
    _ = 2 * (1 + Real.log (N : ℝ)) * ((N : ℝ) * ∑ q ∈ Finset.Icc 1 N, ((q : ℝ))⁻¹ + (N : ℝ)) := by
        have hq : ∀ q : ℕ, 2 * (((N : ℝ) / (q : ℝ) + 1) * (1 + Real.log (N : ℝ))) =
            (2 * (1 + Real.log (N : ℝ)) * (N : ℝ)) * ((q : ℝ))⁻¹ + 2 * (1 + Real.log (N : ℝ)) := by
          intro q; rw [div_eq_mul_inv]; ring
        rw [Finset.sum_congr rfl (fun q _ => hq q), Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        ring
    _ ≤ 2 * (1 + Real.log (N : ℝ)) * ((N : ℝ) * (1 + Real.log (N : ℝ)) + (N : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have := mul_le_mul_of_nonneg_left hharm (by linarith : (0 : ℝ) ≤ (N : ℝ))
        linarith
    _ = 2 * (N : ℝ) * (1 + Real.log (N : ℝ)) * (2 + Real.log (N : ℝ)) := by ring

end B7TinyCount

#print axioms B7TinyCount.card_lowHeight_le
#print axioms B7TinyCount.sum_maxAPMod_trivial
