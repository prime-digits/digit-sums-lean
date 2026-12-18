import DigitSums.H4P.HL.D.R15_Contradiction

/-!
# Node H0d.5b (Duet E seat `h0d`): elementary lemmas for the per-scale minor arcs

Used by `H0d5_Minor.lean`. No Input.

* `ico_cover`, `arc_cover` — an arc of length `a` lies in `⌊aV₀⌋ + 1` consecutive arcs of length
  `1/V₀`, so its mass is `≤ (aV₀ + 1) M` if every arc of length `1/V₀` has mass `≤ M`.
* `scale_le_L0` — `L₀ ≥ 1 ⇒ H^k ≤ 2 W^{k+e} L₀`, `e = (2D_* + k)/κ`.
* `final_arith2` — the arithmetic of the three terms of the minor-arc bound.
-/

open Finset MeasureTheory Filter Topology Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3

namespace H4P.HL.E.H0d5

/-! ## Covering an arc by shorter arcs -/

/-- Mass on the half-open window `[t, t + n/V₀)` is at most `n M`. -/
theorem ico_cover {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {E : Set ℝ}
    (hE : MeasurableSet E) {V₀ M : ℝ} (hV₀ : 0 < V₀)
    (hM : ∀ s : ℝ, ∫ x in Set.Icc s (s + 1 / V₀) ∩ E, f x ≤ M) (t : ℝ) (n : ℕ) :
    ∫ x in Set.Ico t (t + n / V₀) ∩ E, f x ≤ n * M := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : t + (n : ℝ) / V₀ ≤ t + ((n + 1 : ℕ) : ℝ) / V₀ := by
      push_cast; gcongr; linarith
    have hle0 : t ≤ t + (n : ℝ) / V₀ := le_add_of_nonneg_right (by positivity)
    have hU : Set.Ico t (t + ((n + 1 : ℕ) : ℝ) / V₀) ∩ E =
        (Set.Ico t (t + n / V₀) ∩ E) ∪ (Set.Ico (t + n / V₀) (t + ((n + 1 : ℕ) : ℝ) / V₀) ∩ E) := by
      rw [← Set.union_inter_distrib_right, Set.Ico_union_Ico_eq_Ico hle0 hle]
    have hdisj : Disjoint (Set.Ico t (t + n / V₀) ∩ E)
        (Set.Ico (t + n / V₀) (t + ((n + 1 : ℕ) : ℝ) / V₀) ∩ E) := by
      refine Set.disjoint_left.2 fun x hx1 hx2 => ?_
      exact absurd hx2.1.1 (not_le.2 hx1.1.2)
    have hint : ∀ a b : ℝ, IntegrableOn f (Set.Ico a b ∩ E) :=
      fun a b => (hf.integrableOn_Icc (a := a) (b := b)).mono_set
        (Set.inter_subset_left.trans Set.Ico_subset_Icc_self)
    have hlast : ∫ x in Set.Ico (t + n / V₀) (t + ((n + 1 : ℕ) : ℝ) / V₀) ∩ E, f x ≤ M := by
      have heq : t + ((n + 1 : ℕ) : ℝ) / V₀ = (t + n / V₀) + 1 / V₀ := by push_cast; ring
      rw [heq]
      refine le_trans ?_ (hM (t + n / V₀))
      refine setIntegral_mono_set ?_ (ae_of_all _ fun x => hf0 x) ?_
      · exact (hf.integrableOn_Icc).mono_set Set.inter_subset_left
      · exact Filter.Eventually.of_forall fun x hx => (Set.inter_subset_inter_left _ Set.Ico_subset_Icc_self) hx
    rw [hU, setIntegral_union hdisj (measurableSet_Ico.inter hE) (hint _ _) (hint _ _)]
    push_cast at hlast ⊢
    rw [add_mul, one_mul]
    linarith

/-- **Arc covering.** If every arc of length `1/V₀` carries `f`-mass `≤ M` on `E`, then an arc of
length `a ≥ 0` carries mass `≤ (aV₀ + 1) M` (it lies in `⌊aV₀⌋ + 1` consecutive arcs). -/
theorem arc_cover {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) {E : Set ℝ}
    (hE : MeasurableSet E) {a V₀ M : ℝ} (ha : 0 ≤ a) (hV₀ : 0 < V₀) (hM0 : 0 ≤ M)
    (hM : ∀ s : ℝ, ∫ x in Set.Icc s (s + 1 / V₀) ∩ E, f x ≤ M) (t : ℝ) :
    ∫ x in Set.Icc t (t + a) ∩ E, f x ≤ (a * V₀ + 1) * M := by
  set n : ℕ := ⌊a * V₀⌋₊ + 1 with hn
  have hnlt : a * V₀ < n := by rw [hn]; push_cast; exact Nat.lt_floor_add_one _
  have hnle : (n : ℝ) ≤ a * V₀ + 1 := by
    rw [hn]; push_cast; linarith [Nat.floor_le (mul_nonneg ha hV₀.le)]
  have hsub : Set.Icc t (t + a) ∩ E ⊆ Set.Ico t (t + n / V₀) ∩ E := by
    refine Set.inter_subset_inter_left _ fun x hx => ⟨hx.1, ?_⟩
    have : a < n / V₀ := by rw [lt_div_iff₀ hV₀]; exact hnlt
    linarith [hx.2]
  calc ∫ x in Set.Icc t (t + a) ∩ E, f x ≤ ∫ x in Set.Ico t (t + n / V₀) ∩ E, f x := by
        refine setIntegral_mono_set ?_ (ae_of_all _ fun x => hf0 x) (Filter.Eventually.of_forall fun x hx => hsub hx)
        exact (hf.integrableOn_Icc).mono_set
          (Set.inter_subset_left.trans Set.Ico_subset_Icc_self)
    _ ≤ n * M := ico_cover hf hf0 hE hV₀ hM t n
    _ ≤ (a * V₀ + 1) * M := mul_le_mul_of_nonneg_right hnle hM0

/-! ## `H^k` against `L₀` -/

/-- If `L₀ ≥ 1` then `H^k ≤ 2 W^{k+e} L₀` with `e = (2D_* + k)/κ ≥ 0`. -/
theorem scale_le_L0 (K : KappaData) (κ : ℝ) (k w H : ℕ) (hk : 1 ≤ k)
    (he : 0 ≤ (2 * (K.Dstar : ℝ) + k) / κ)
    (hL : 1 ≤ H4P.HL.D.R15.L0 K κ k w H) :
    (H : ℝ) ^ k ≤ 2 * (primorial w : ℝ) ^ ((k : ℝ) + (2 * (K.Dstar : ℝ) + k) / κ) *
      (H4P.HL.D.R15.L0 K κ k w H : ℝ) := by
  set e : ℝ := (2 * (K.Dstar : ℝ) + k) / κ with hedef
  set W : ℝ := (primorial w : ℝ) with hWdef
  have hW0 : 0 < W := by rw [hWdef]; exact_mod_cast HL2a.primorial_pos w
  set Hp : ℕ := H4P.HL.D.R15.Hp w H with hHpdef
  set y : ℝ := W ^ (-e) * (2 * (Hp : ℝ)) ^ k with hydef
  have hL0eq : H4P.HL.D.R15.L0 K κ k w H = ⌊y⌋₊ := by
    unfold H4P.HL.D.R15.L0; rfl
  rw [hL0eq] at hL ⊢
  have hy1 : 1 ≤ y := by
    have := Nat.floor_pos.1 (by omega : 0 < ⌊y⌋₊)
    exact this
  have hy2 : y ≤ 2 * (⌊y⌋₊ : ℝ) := by
    have h1 := Nat.lt_floor_add_one y
    have h2 : (1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hL
    linarith
  have hHp1 : 1 ≤ Hp := by
    by_contra hc
    have h0 : Hp = 0 := by omega
    have : y = 0 := by
      rw [hydef, h0]; simp [zero_pow (by omega : k ≠ 0)]
    linarith
  have hHW : (H : ℝ) ≤ W * (2 * (Hp : ℝ)) := by
    have h1 := Nat.lt_floor_add_one ((H : ℝ) / W)
    have h2 : (1 : ℝ) ≤ (Hp : ℝ) := by exact_mod_cast hHp1
    have h3 : (H : ℝ) / W < 2 * (Hp : ℝ) := by
      have : (Hp : ℝ) = (⌊(H : ℝ) / W⌋₊ : ℝ) := rfl
      linarith
    rw [div_lt_iff₀ hW0] at h3
    linarith
  have hpow : (2 * (Hp : ℝ)) ^ k = W ^ e * y := by
    rw [hydef, ← mul_assoc, ← Real.rpow_add hW0, add_neg_cancel, Real.rpow_zero, one_mul]
  calc (H : ℝ) ^ k ≤ (W * (2 * (Hp : ℝ))) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hHW k
    _ = W ^ (k : ℝ) * (W ^ e * y) := by rw [mul_pow, hpow, Real.rpow_natCast]
    _ = W ^ ((k : ℝ) + e) * y := by rw [Real.rpow_add hW0]; ring
    _ ≤ W ^ ((k : ℝ) + e) * (2 * (⌊y⌋₊ : ℝ)) :=
        mul_le_mul_of_nonneg_left hy2 (Real.rpow_nonneg hW0.le _)
    _ = 2 * W ^ ((k : ℝ) + e) * (⌊y⌋₊ : ℝ) := by ring

/-! ## The final arithmetic -/

/-- The three terms of the minor-arc bound, each `≤ X'/(3L^A)`. Here `L = log X`, `1 ≤ W ≤ L`,
`X = W X'`, `1 ≤ q ≤ Q L^B`, `M = (2L^N/(Wq) + 1) · K₁ X / L^{A+B+N+3}`,
`ρ⁻¹ = X'/L^{D₁+1}` with `D₁ ≥ A + B + 2`. -/
theorem final_arith2 {C₀ Q c₁ K₁ q W L X X' X34 X14 D₁ : ℝ} (A B N : ℕ)
    (hC₀ : 0 ≤ C₀) (hQ : 0 ≤ Q) (hc₁ : 0 ≤ c₁) (hK₁ : 0 ≤ K₁) (hq1 : 1 ≤ q)
    (hL1 : 1 ≤ L) (hW1 : 1 ≤ W) (hWL : W ≤ L) (hX'0 : 0 ≤ X') (hX : X = W * X')
    (hqR : q ≤ Q * L ^ B) (hD₁ : ((A + B + 2 : ℕ) : ℝ) ≤ D₁)
    (hX3414 : X34 * X14 = X) (hX34 : 0 ≤ X34)
    (h1 : 3 * (C₀ * c₁ * K₁ * (2 + Q)) ≤ L) (h2 : 6 * (C₀ * Q) ≤ L)
    (h3 : 3 * (C₀ * Q) * L ^ (A + B + 2) ≤ X14) :
    C₀ * q * (c₁ * W * ((2 * L ^ N / (W * q) + 1) * (K₁ * X / L ^ (A + B + N + 3))) +
        W * X34 + 2 * (X' / L ^ (D₁ + 1))) ≤ X' / L ^ A := by
  have hL0 : 0 < L := by linarith
  have hW0 : 0 < W := by linarith
  have hq0 : 0 < q := by linarith
  have hLA : 0 < L ^ A := pow_pos hL0 A
  -- term 1
  have hT1 : C₀ * q * (c₁ * W * ((2 * L ^ N / (W * q) + 1) * (K₁ * X / L ^ (A + B + N + 3)))) ≤
      X' / L ^ A / 3 := by
    have e1 : C₀ * q * (c₁ * W * ((2 * L ^ N / (W * q) + 1) * (K₁ * X / L ^ (A + B + N + 3)))) =
        C₀ * c₁ * K₁ * (2 * L ^ N + q * W) * W * X' / L ^ (A + B + N + 3) := by
      rw [hX]; field_simp
    have hqW : q * W ≤ Q * L ^ (B + 1) := by
      rw [pow_succ]
      calc q * W ≤ (Q * L ^ B) * L := mul_le_mul hqR hWL hW0.le (by positivity)
        _ = Q * (L ^ B * L) := by ring
    have hN1 : L ^ N ≤ L ^ (N + B + 1) := pow_le_pow_right₀ hL1 (by omega)
    have hB1 : L ^ (B + 1) ≤ L ^ (N + B + 1) := pow_le_pow_right₀ hL1 (by omega)
    have hs : 2 * L ^ N + q * W ≤ (2 + Q) * L ^ (N + B + 1) := by nlinarith
    have hK : 0 ≤ C₀ * c₁ * K₁ := mul_nonneg (mul_nonneg hC₀ hc₁) hK₁
    have hpow : L ^ (A + B + N + 3) = L ^ (N + B + 1) * L * L * L ^ A := by
      rw [show A + B + N + 3 = (N + B + 1) + 1 + 1 + A by omega, pow_add, pow_add, pow_add,
        pow_one]
    rw [e1, hpow]
    have hP0 : 0 < L ^ (N + B + 1) := pow_pos hL0 _
    rw [div_le_iff₀ (by positivity)]
    have step1 : C₀ * c₁ * K₁ * (2 * L ^ N + q * W) * W * X' ≤
        C₀ * c₁ * K₁ * ((2 + Q) * L ^ (N + B + 1)) * L * X' :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hs hK) hWL hW0.le
        (mul_nonneg hK (by positivity))) hX'0
    have step2 : C₀ * c₁ * K₁ * ((2 + Q) * L ^ (N + B + 1)) * L * X' * 3 ≤
        X' / L ^ A / 3 * (L ^ (N + B + 1) * L * L * L ^ A) * 3 := by
      have e2 : X' / L ^ A / 3 * (L ^ (N + B + 1) * L * L * L ^ A) * 3 =
          L * (L ^ (N + B + 1) * L * X') := by field_simp
      rw [e2]
      have e3 : C₀ * c₁ * K₁ * ((2 + Q) * L ^ (N + B + 1)) * L * X' * 3 =
          (3 * (C₀ * c₁ * K₁ * (2 + Q))) * (L ^ (N + B + 1) * L * X') := by ring
      rw [e3]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith
  -- term 2
  have hT2 : C₀ * q * (W * X34) ≤ X' / L ^ A / 3 := by
    have hqW : q * W ≤ Q * L ^ (B + 1) := by
      rw [pow_succ]
      calc q * W ≤ (Q * L ^ B) * L := mul_le_mul hqR hWL hW0.le (by positivity)
        _ = Q * (L ^ B * L) := by ring
    have s1 : C₀ * q * (W * X34) ≤ C₀ * Q * L ^ (B + 1) * X34 := by
      calc C₀ * q * (W * X34) = C₀ * (q * W) * X34 := by ring
        _ ≤ C₀ * (Q * L ^ (B + 1)) * X34 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqW hC₀) hX34
        _ = C₀ * Q * L ^ (B + 1) * X34 := by ring
    have s2 : 3 * L ^ A * (C₀ * Q * L ^ (B + 1) * X34) * W ≤ W * X' := by
      have e : 3 * L ^ A * (C₀ * Q * L ^ (B + 1) * X34) * W =
          (3 * (C₀ * Q) * L ^ (A + B + 1)) * W * X34 := by
        rw [show A + B + 1 = A + (B + 1) by omega, pow_add]; ring
      rw [e]
      have hW' : (3 * (C₀ * Q) * L ^ (A + B + 1)) * W ≤ 3 * (C₀ * Q) * L ^ (A + B + 2) := by
        have h0 : 0 ≤ 3 * (C₀ * Q) * L ^ (A + B + 1) := by positivity
        calc (3 * (C₀ * Q) * L ^ (A + B + 1)) * W ≤ (3 * (C₀ * Q) * L ^ (A + B + 1)) * L :=
              mul_le_mul_of_nonneg_left hWL h0
          _ = 3 * (C₀ * Q) * L ^ (A + B + 2) := by
              rw [show A + B + 2 = (A + B + 1) + 1 by omega, pow_succ]; ring
      calc (3 * (C₀ * Q) * L ^ (A + B + 1)) * W * X34 ≤ 3 * (C₀ * Q) * L ^ (A + B + 2) * X34 :=
            mul_le_mul_of_nonneg_right hW' hX34
        _ ≤ X14 * X34 := mul_le_mul_of_nonneg_right h3 hX34
        _ = W * X' := by rw [mul_comm, hX3414, hX]
    have s3 : 3 * L ^ A * (C₀ * Q * L ^ (B + 1) * X34) ≤ X' := by
      have := s2
      rw [mul_comm (W) X'] at this
      exact le_of_mul_le_mul_right this hW0
    rw [div_div, le_div_iff₀ (by positivity)]
    nlinarith
  -- term 3
  have hT3 : C₀ * q * (2 * (X' / L ^ (D₁ + 1))) ≤ X' / L ^ A / 3 := by
    have hDp : L ^ ((A + B + 3 : ℕ) : ℝ) ≤ L ^ (D₁ + 1) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast at hD₁ ⊢; linarith)
    rw [Real.rpow_natCast] at hDp
    have hX'D : X' / L ^ (D₁ + 1) ≤ X' / L ^ (A + B + 3) :=
      div_le_div_of_nonneg_left hX'0 (pow_pos hL0 _) hDp
    have s1 : C₀ * q * (2 * (X' / L ^ (D₁ + 1))) ≤ C₀ * (Q * L ^ B) * (2 * (X' / L ^ (A + B + 3))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hqR hC₀) (by linarith) (by positivity)
        (by positivity)
    have e : C₀ * (Q * L ^ B) * (2 * (X' / L ^ (A + B + 3))) =
        (2 * (C₀ * Q)) * X' / (L ^ A * L ^ 3) := by
      rw [show A + B + 3 = B + (A + 3) by omega, pow_add, pow_add]; field_simp
    have hL3 : L ≤ L ^ 3 := le_self_pow₀ hL1 (by norm_num)
    have s2 : (2 * (C₀ * Q)) * X' / (L ^ A * L ^ 3) ≤ X' / L ^ A / 3 := by
      rw [div_le_iff₀ (by positivity)]
      have e2 : X' / L ^ A / 3 * (L ^ A * L ^ 3) = X' * L ^ 3 / 3 := by field_simp
      rw [e2]
      have : 2 * (C₀ * Q) * 3 ≤ L ^ 3 := by linarith
      nlinarith
    linarith
  have e : C₀ * q * (c₁ * W * ((2 * L ^ N / (W * q) + 1) * (K₁ * X / L ^ (A + B + N + 3))) +
        W * X34 + 2 * (X' / L ^ (D₁ + 1))) =
      C₀ * q * (c₁ * W * ((2 * L ^ N / (W * q) + 1) * (K₁ * X / L ^ (A + B + N + 3)))) +
        C₀ * q * (W * X34) + C₀ * q * (2 * (X' / L ^ (D₁ + 1))) := by ring
  rw [e]
  linarith

end H4P.HL.E.H0d5
