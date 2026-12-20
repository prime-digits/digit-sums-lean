import DigitSums.H1.D1220.B3Nodes

/-!
# D1220 / (b3): assembly `(b3) ⇐ Node_Tail ∧ Node_DecompHigh ∧ Node_Terminal`

Paper 1 v4.3, proof of Theorem 1.2 (b3) (l.1769-2003): low tail, shells
`[b^{j-1}, b^j)` with `n - ⌊εn/4⌋ < j ≤ n` (at most `n` of them, each with
`U_0 Q_0 ≤ (b^j)^{1-ε/2}`), and on each shell `F = (F - T) + T`.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

theorem norm_ePhase (t : ℝ) : ‖ePhase t‖ = 1 := by
  unfold ePhase; exact Complex.norm_exp_ofReal_mul_I _

theorem norm_polyCellTest_le (b r n t : ℕ) (Q : MvPolynomial (Fin n) ℤ)
    (Qs : Fin t → MvPolynomial (Fin n) ℤ) (vs : Fin t → ℤ) (m : ℕ) :
    ‖polyCellTest b r n t Q Qs vs m‖ ≤ 1 := by
  unfold polyCellTest
  split_ifs
  · rw [norm_ePhase]
  · simp

/-- The shell exponent bound: `N^{1-ε} ≤ (b^j)^{1-ε/2}` for `j ≥ n - εn/4`. -/
theorem shell_level {b n j : ℕ} {ε : ℝ} (hb : 2 ≤ b) (hε : 0 < ε) (hε1 : ε < 1 / 100)
    (hj : (n : ℝ) - ε * n / 4 ≤ j) :
    ((b ^ n : ℕ) : ℝ) ^ (1 - ε) ≤ ((b ^ j : ℕ) : ℝ) ^ (1 - ε / 2) := by
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast_mul hb0, ← Real.rpow_natCast_mul hb0]
  apply Real.rpow_le_rpow_of_exponent_le hb1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (0 : ℝ) ≤ 1 - ε / 2 := by linarith
  have := mul_le_mul_of_nonneg_right hj h2
  nlinarith [mul_nonneg hn hε.le, mul_nonneg (mul_nonneg hn hε.le) hε.le]

/-- **Assembly.** `(b3)` (the frozen spec `SpecB1B5.SpecB3_typeI`, which matches the v4.3
text) follows from the three named nodes. -/
theorem specB3_of_nodes (b r d C0 : ℕ) (ε A : ℝ)
    (hTail : Node_Tail b r C0) (hDec : Node_DecompHigh b r d C0) (hTerm : Node_Terminal b r C0) :
    SpecB3_typeI b r d C0 ε A := by
  intro hb hr hd hC0 hε hε1 hA
  obtain ⟨C1, hC1, htail⟩ := hTail hb hr hC0 ε A hε hε1 hA
  have hε2 : 0 < ε / 2 := by linarith
  have hε21 : ε / 2 < 1 / 100 := by linarith
  have hA1 : 0 < A + 1 := by linarith
  obtain ⟨Kc, cT, C2, hC2, hdec⟩ := hDec hb hr hd hC0 (ε / 2) (A + 1) hε2 hε21 hA1
  obtain ⟨C3, hC3, hterm⟩ := hTerm hb hr hC0 (ε / 2) (A + 1) Kc cT hε2 hε21 hA1
  set K2 : ℝ := (1 / 2 : ℝ) ^ (-(A + 1)) with hK2
  have hK2pos : 0 < K2 := by positivity
  refine ⟨C1 + (C2 + C3) * K2, by positivity, ?_⟩
  intro n hn t Q Qs vs hQ hQs L R hL hLR hR U0 Q0 α hUQ hα
  have hb1 : 1 < b := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set W := radNat (b * r)
  set F : ℕ → ℂ := polyCellTest b r n t Q Qs vs
  set s : ℕ := ⌊ε * n / 4⌋₊ with hs
  have hs_le : (s : ℝ) ≤ ε * n / 4 := Nat.floor_le (by positivity)
  have hsn : s ≤ n := by
    have : (s : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  -- split `I` into the tail and the shells `j ∈ (n - s, n]`
  have hkey : ∀ m ∈ Finset.Ico L R, ¬ (m < b ^ (n - s)) → Nat.log b m + 1 ∈ Finset.Ioc (n - s) n := by
    intro m hm hX
    rw [Finset.mem_Ico] at hm
    simp only [not_lt] at hX
    have hm0 : m ≠ 0 := by omega
    have h1 : n - s ≤ Nat.log b m := Nat.le_log_of_pow_le hb1 hX
    have h2 : Nat.log b m < n := Nat.log_lt_of_lt_pow hm0 (by omega)
    rw [Finset.mem_Ioc]; omega
  have hsplit := typeISum_split W F (Finset.Ico L R) U0 Q0 α (fun m => m < b ^ (n - s))
    (fun m => Nat.log b m + 1) (Finset.Ioc (n - s) n) hkey
  -- the tail
  have hT := htail n hn F (norm_polyCellTest_le b r n t Q Qs vs) L R hL hLR hR U0 Q0 α hUQ hα
  -- each shell
  have hshell : ∀ j ∈ Finset.Ioc (n - s) n,
      typeISum W F (((Finset.Ico L R).filter (fun m => ¬ (m < b ^ (n - s)))).filter
          (fun m => Nat.log b m + 1 = j)) U0 Q0 α
        ≤ (C2 + C3) * ((b ^ n : ℕ) : ℝ) * ((n : ℝ) / 2) ^ (-(A + 1)) := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    have hj1 : 1 ≤ j := by omega
    have hjn : j ≤ n := hj.2
    -- the shell piece is an interval inside `[b^{j-1}, b^j)`
    have hPQ : b ^ (j - 1) ≤ b ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    have hXP : b ^ (n - s) ≤ b ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hP1 : 1 ≤ b ^ (j - 1) := Nat.one_le_pow _ _ (by omega)
    have key_iff : ∀ m, m ≠ 0 → (Nat.log b m + 1 = j ↔ b ^ (j - 1) ≤ m ∧ m < b ^ j) := by
      intro m hm
      have h := Nat.log_eq_iff (b := b) (m := j - 1) (n := m) (Or.inr ⟨hb1, hm⟩)
      rw [Nat.sub_add_cancel hj1] at h
      constructor
      · intro hlog; exact h.1 (by omega)
      · intro hm'; have := h.2 hm'; omega
    set L' := min (max L (b ^ (j - 1))) (b ^ j) with hL'
    set R' := max L' (min R (b ^ j)) with hR'
    have hpiece : ((Finset.Ico L R).filter (fun m => ¬ (m < b ^ (n - s)))).filter
        (fun m => Nat.log b m + 1 = j) = Finset.Ico L' R' := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Ico]
      generalize hPv : b ^ (j - 1) = P at *
      generalize hQv : b ^ j = Qv at *
      generalize hXv : b ^ (n - s) = X at *
      constructor
      · rintro ⟨⟨⟨hLm, hmR⟩, hXm⟩, hk⟩
        have hm0 : m ≠ 0 := by omega
        rw [key_iff m hm0] at hk
        omega
      · rintro ⟨h1, h2⟩
        have hm0 : m ≠ 0 := by omega
        rw [key_iff m hm0]
        omega
    rw [hpiece]
    have hL'1 : b ^ (j - 1) ≤ L' := by
      simp only [hL']; exact le_min (le_max_right _ _) hPQ
    have hL'R' : L' ≤ R' := le_max_left _ _
    have hR'2 : R' ≤ b ^ j := by
      simp only [hR', hL']; exact max_le (min_le_right _ _) (min_le_right _ _)
    have hjR : (n : ℝ) - ε * n / 4 ≤ j := by
      have : ((n - s : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast hj.1
      rw [Nat.cast_sub hsn] at this
      linarith
    have hUQj := hUQ.trans (shell_level (j := j) hb hε hε1 hjR)
    obtain ⟨T, hTwf, hbd⟩ := hdec j hj1 n hjn t Q Qs vs hQ hQs L' R' (by
      have : j - 1 = j - 1 := rfl; exact hL'1) hL'R' hR'2 U0 Q0 α hUQj hα
    have hbd2 := hterm j hj1 L' R' hL'1 hL'R' hR'2 U0 Q0 α hUQj hα T hTwf
    have hsub := typeISum_le_sub_add W F (termEval b j (collar b (ε / 2) j) T)
      (Finset.Ico L' R') U0 Q0 α
    -- compare `b^j j^{-(A+1)}` with `b^n (n/2)^{-(A+1)}`
    have hbj : ((b ^ j : ℕ) : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) hjn
    have hjhalf : (n : ℝ) / 2 ≤ j := by nlinarith
    have hrp : (j : ℝ) ^ (-(A + 1)) ≤ ((n : ℝ) / 2) ^ (-(A + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hjhalf (by linarith)
    have hjpos : (0 : ℝ) ≤ (j : ℝ) ^ (-(A + 1)) := by positivity
    have hbjnn : (0 : ℝ) ≤ ((b ^ j : ℕ) : ℝ) := by positivity
    have e1 : C2 * ((b ^ j : ℕ) : ℝ) * (j : ℝ) ^ (-(A + 1)) ≤
        C2 * ((b ^ n : ℕ) : ℝ) * ((n : ℝ) / 2) ^ (-(A + 1)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hbj hC2.le) hrp hjpos
      positivity
    have e2 : C3 * ((b ^ j : ℕ) : ℝ) * (j : ℝ) ^ (-(A + 1)) ≤
        C3 * ((b ^ n : ℕ) : ℝ) * ((n : ℝ) / 2) ^ (-(A + 1)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hbj hC3.le) hrp hjpos
      positivity
    linarith
  -- sum the shells
  have hsum : ∑ j ∈ Finset.Ioc (n - s) n,
      typeISum W F (((Finset.Ico L R).filter (fun m => ¬ (m < b ^ (n - s)))).filter
          (fun m => Nat.log b m + 1 = j)) U0 Q0 α
        ≤ (n : ℝ) * ((C2 + C3) * ((b ^ n : ℕ) : ℝ) * ((n : ℝ) / 2) ^ (-(A + 1))) := by
    refine (Finset.sum_le_sum hshell).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.sub_le n (n - s)
  -- arithmetic: `n (n/2)^{-(A+1)} = K2 n^{-A}`
  have harith : (n : ℝ) * ((n : ℝ) / 2) ^ (-(A + 1)) = K2 * (n : ℝ) ^ (-A) := by
    rw [div_eq_mul_one_div, Real.mul_rpow hnR.le (by norm_num), hK2]
    have : (n : ℝ) ^ (-A) = (n : ℝ) * (n : ℝ) ^ (-(A + 1)) := by
      rw [show (-A) = 1 + (-(A + 1)) by ring, Real.rpow_add hnR, Real.rpow_one]
    rw [this]; ring
  have hfinal : typeISum W F (Finset.Ico L R) U0 Q0 α ≤
      (C1 + (C2 + C3) * K2) * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) := by
    have h3 : (n : ℝ) * ((C2 + C3) * ((b ^ n : ℕ) : ℝ) * ((n : ℝ) / 2) ^ (-(A + 1))) =
        (C2 + C3) * K2 * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) := by
      calc (n : ℝ) * ((C2 + C3) * ((b ^ n : ℕ) : ℝ) * ((n : ℝ) / 2) ^ (-(A + 1)))
          = (C2 + C3) * ((b ^ n : ℕ) : ℝ) * ((n : ℝ) * ((n : ℝ) / 2) ^ (-(A + 1))) := by ring
        _ = (C2 + C3) * K2 * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) := by rw [harith]; ring
    rw [show (C1 + (C2 + C3) * K2) * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) =
      C1 * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) +
        (C2 + C3) * K2 * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) by ring, ← h3]
    have hT' : typeISum W F ((Finset.Ico L R).filter (fun m => m < b ^ (n - s))) U0 Q0 α ≤
        C1 * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A) := hT
    beta_reduce at hsplit
    have h4 := add_le_add hT' hsum
    linarith
  exact hfinal

end D1220.B3
