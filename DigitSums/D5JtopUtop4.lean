import DigitSums.D5JtopUtop3

/-!
# D5, Theorem `thm:jtop-Utop`, part 4: Proposition 2* of MU26 with (7) on a window

Copies (suffix `_w`) of `UstarTypeII.rangeA`, `rangeC_fourth`, `prop2`: Proposition 5.1 of MU26
(Proposition 2*) for `μ = Mexp M ≤ ν = Mexp N` with (7) only at the pairs `(κ, λ)` with
`κ ≤ 10λ` and `30(κ + λ) ≤ 31μ`, i.e. `κ + λ ≤ (31/30) μ` — the pairs `(0, 2ρ)` of (26) and the
pairs `(μ₀, λ₀ + ρ₃)` of Lemma 11*, `μ₀ + λ₀ + ρ₃ = μ + ρ₃ ≤ μ + ρ/2 ≤ 31μ/30` (D5, proof of
Theorem `thm:jtop-Utop`, "Type II").

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.D5JtopUtop

open Finset Real DigitSums DigitSums.UstarDefs DigitSums.UstarTools DigitSums.UstarTypeIIa
open DigitSums.UstarTypeII

/-- (E1)(A) with (26) at `2⌊μ/15⌋` as hypothesis (copy of `UstarTypeII.rangeA`). -/
theorem rangeA_w {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1)
    {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) (h690 : Mexp M < 690) (h26 : γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) ≤ ((Mexp M / 15 : ℕ) : ℝ))
    {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) :
    ‖SII f M N a b ϑ‖ ≤ (2 : ℝ) ^ ((9 : ℝ) / 4) * Real.sqrt C *
      ((Mexp M + Mexp N : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
      (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) / 20) := by
  have hρ : Mexp M / 15 ≤ 45 := by omega
  have hρr : ((Mexp M / 15 : ℕ) : ℝ) ≤ 45 := by exact_mod_cast hρ
  have hg : γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) ≤ 45 := by
    linarith
  exact range_trivial hC1 hf hM hMN ha hb ϑ hg (le_of_eq (by norm_num))

/-- (86*), (90*) in range (C) with (7) on the window `30(κ+λ) ≤ 31μ`, `κ ≤ 10λ`
(copy of `UstarTypeII.rangeC_fourth`). -/
theorem rangeC_fourth_w {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hcarry : CarryConst C f) 
    {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) (hμν : Mexp M ≤ Mexp N)
    (hFw : ∀ κ lam : ℕ, κ ≤ 10 * lam → 30 * (κ + lam) ≤ 31 * Mexp M → Fpair γ f κ lam) (h690 : 690 ≤ Mexp M)
    (hg10 : 10 ≤ γ (2 * ((Mexp M / 15 : ℕ) : ℝ)))
    {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) :
    ‖SII f M N a b ϑ‖ ^ 4 ≤ K86 * C ^ 2 * ((Mexp M + Mexp N : ℕ) : ℝ) ^ 3 *
      (2 : ℝ) ^ (4 * ((Mexp M + Mexp N : ℕ) : ℝ) - γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) / 5) := by
  have hN : 1 ≤ N := le_trans hM hMN
  set μ := Mexp M with hμdef
  set ν := Mexp N with hνdef
  set ρ := μ / 15 with hρdef
  set g := γ (2 * ((ρ : ℕ) : ℝ)) with hgdef
  set ρ' := ⌊g / 10⌋₊ with hρ'def
  -- (E2)
  have hρ2 : 2 ≤ ρ := by omega
  have hF1 : 15 * ρ ≤ μ := by omega
  have hF1' : μ ≤ 15 * ρ + 14 := by omega
  have h26 : γ (2 * ((ρ : ℕ) : ℝ)) ≤ ρ := by
    have := gamma_le_half_pair hf (hFw 0 (2 * ρ) (by omega) (by omega))
    push_cast at this ⊢; linarith
  have h10 : 10 * ρ' ≤ ρ := UstarLemma9.rho'_le h26
  have hrc := rem_choice (μ := μ) (by omega) rfl h10
  have h48 : 1 ≤ ρ ∧ 7 * ρ ≤ μ := hrc.1
  have h59 : ρ' ≤ ρ := hrc.2.1
  have hH : 6 * ρ + 2 * ρ' ≤ μ := hrc.2.2
  have hgρ : g ≤ ρ := by
    simp only [hgdef]; exact h26
  have hfl1 : (ρ' : ℝ) ≤ g / 10 := Nat.floor_le (by linarith)
  have hfl2 : g / 10 < (ρ' : ℝ) + 1 := Nat.lt_floor_add_one _
  -- the Vaaler pair
  set D := (μ + 2 * ρ) - (μ - 2 * ρ - 2 * ρ') with hDdef
  have hD : D = 4 * ρ + 2 * ρ' := by omega
  have hD1 : 1 ≤ D := by omega
  obtain ⟨A, B, hV, hA0, -, hA, -⟩ := exists_VPair (α := ((2 : ℝ) ^ D)⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (by omega))) (H := 2 ^ (D + 2 * ρ))
    Nat.one_le_two_pow
  -- (I1)
  have hprop := propA_num hC1 hf hcarry hM hMN hμν ha hb ϑ h48 h59 hH hV
  -- (I2)+(I3)
  have hW : WinL10 γ f (μ - 2 * ρ - 2 * ρ') ρ ρ' :=
    ⟨hFw _ _ (by omega) (by omega), fun r _ h => hFw _ _ (by omega) (by omega), h26⟩
  have hP4b := P4b_main_IIa_w (μ := μ) (ν := ν) (μ₀ := μ - 2 * ρ - 2 * ρ')
    (μ₁ := μ - 2 * ρ) (μ₂ := μ + 2 * ρ) (a := A) hC1 hmono hf hcarry hA0 hA hρ2 h59 hW rfl
    (by omega) (by omega) hF1' hF1 hμν (by linarith) (Mexp_spec hM).2 (by linarith)
    (Mexp_spec hN).2
  rw [← pow_add (2 : ℕ) (μ + 2 * ρ - (μ - 2 * ρ - 2 * ρ')) (2 * ρ)] at hP4b
  set S4s := ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
    ‖S4 f (μ - 2 * ρ - 2 * ρ') (μ - 2 * ρ) (μ + 2 * ρ) M N A
      (2 ^ (μ + 2 * ρ - (μ - 2 * ρ - 2 * ρ') + 2 * ρ)) r s‖ with hS4s
  -- real-valued facts
  set L : ℝ := ((μ + ν : ℕ) : ℝ) with hLdef
  have hLc : L = (μ : ℝ) + ν := by simp only [L]; push_cast; ring
  have hL1 : (1 : ℝ) ≤ L := by
    have := one_le_Mexp M; simp only [L]; exact_mod_cast (by omega : 1 ≤ μ + ν)
  have hμr : (15 : ℝ) * ρ ≤ μ := by exact_mod_cast hF1
  have hμνr : (μ : ℝ) ≤ ν := by exact_mod_cast hμν
  have h10r : (10 : ℝ) * ρ' ≤ ρ := by exact_mod_cast h10
  have hρ0 : (0 : ℝ) ≤ ρ := by positivity
  have hC0 : 0 ≤ C := by linarith
  set Q : ℝ := (2 : ℝ) ^ (4 * L - g / 5) with hQdef
  have hQ0 : 0 ≤ Q := by positivity
  -- U₁
  have hU1 : (2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ) ≤ Q := by
    apply tp_div_le; push_cast; rw [hLc]; linarith
  -- U₂ (the floor in M1b costs 2²)
  have hU2 : (2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ') ≤ 4 * Q := by
    have e : 4 * Q = (2 : ℝ) ^ (4 * L - g / 5 + 2) := by
      rw [Real.rpow_add (by norm_num), hQdef]; norm_num; ring
    rw [e]; apply tp_div_le; push_cast; rw [hLc]; linarith
  -- the last term of (I1) through (I2)+(I3)
  have hDinv : 0 < (2 : ℝ) ^ ρ * 2 ^ (2 * ρ) := by positivity
  have hthird : 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) / ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ)) * S4s =
      40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * (((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * S4s) := by
    rw [div_eq_mul_inv]; ring
  have e1 : ((μ - 2 * ρ : ℕ) : ℝ) = μ - 2 * ρ := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e0 : ((μ - 2 * ρ - 2 * ρ' : ℕ) : ℝ) = μ - 2 * ρ - 2 * ρ' := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  -- U₃
  have hU3 : 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * ((UstarTypeIIb.K84 : ℝ) * C * (ρ : ℝ) ^ 3 *
      (2 : ℝ) ^ ((μ : ℝ) + ν + 3 / 2 * (((μ - 2 * ρ : ℕ) : ℝ) - ((μ - 2 * ρ - 2 * ρ' : ℕ) : ℝ)) -
        γ (2 * (ρ : ℝ)) / 2)) ≤ 40 * 3480 / 27000 * C * L ^ 3 * Q := by
    rw [e1, e0, UstarTypeIIb.K84_eq]
    have hx : (2 : ℝ) ^ (3 * μ + 3 * ν) * (2 : ℝ) ^ ((μ : ℝ) + ν +
        3 / 2 * (((μ : ℝ) - 2 * ρ) - (μ - 2 * ρ - 2 * ρ')) - γ (2 * (ρ : ℝ)) / 2) ≤ Q := by
      apply tp_mul_le; push_cast; rw [hLc]; simp only [hgdef] at hfl1 ⊢; push_cast at hfl1 ⊢
      linarith
    have hρ3 : (ρ : ℝ) ^ 3 ≤ L ^ 3 / 27000 := by
      have h30 : 30 * (ρ : ℝ) ≤ L := by rw [hLc]; linarith
      have := pow_le_pow_left₀ (by positivity) h30 3
      linarith [show (30 * (ρ : ℝ)) ^ 3 = 27000 * ρ ^ 3 by ring]
    have hpos : 0 ≤ (2 : ℝ) ^ (3 * μ + 3 * ν) * (2 : ℝ) ^ ((μ : ℝ) + ν +
        3 / 2 * (((μ : ℝ) - 2 * ρ) - (μ - 2 * ρ - 2 * ρ')) - γ (2 * (ρ : ℝ)) / 2) := by positivity
    calc 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * (((3480 : ℕ) : ℝ) * C * (ρ : ℝ) ^ 3 *
          (2 : ℝ) ^ ((μ : ℝ) + ν + 3 / 2 * (((μ : ℝ) - 2 * ρ) - (μ - 2 * ρ - 2 * ρ')) -
            γ (2 * (ρ : ℝ)) / 2))
        = 40 * 3480 * C * (ρ : ℝ) ^ 3 * ((2 : ℝ) ^ (3 * μ + 3 * ν) * (2 : ℝ) ^ ((μ : ℝ) + ν +
            3 / 2 * (((μ : ℝ) - 2 * ρ) - (μ - 2 * ρ - 2 * ρ')) - γ (2 * (ρ : ℝ)) / 2)) := by
          push_cast; ring
      _ ≤ 40 * 3480 * C * (L ^ 3 / 27000) * Q := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hρ3 (by positivity)) hx hpos
            (by positivity)
      _ = 40 * 3480 / 27000 * C * L ^ 3 * Q := by ring
  -- U₄
  have hU4 : 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * (((μ + ν : ℕ) : ℝ) ^ 3 *
      2 ^ (μ + ν + 3 * (μ + 2 * ρ - (μ - 2 * ρ - 2 * ρ')) + 2 * ρ) *
        (((2 : ℝ) ^ (μ + 2 * ρ))⁻¹ + ((2 : ℝ) ^ ν)⁻¹)) ≤ 80 * L ^ 3 * Q := by
    rw [← hDdef, hD]
    have i1 : ((2 : ℝ) ^ (μ + 2 * ρ))⁻¹ ≤ ((2 : ℝ) ^ μ)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have i2 : ((2 : ℝ) ^ ν)⁻¹ ≤ ((2 : ℝ) ^ μ)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hμν)
    have hx : (2 : ℝ) ^ (3 * μ + 3 * ν + (μ + ν + 3 * (4 * ρ + 2 * ρ') + 2 * ρ)) / 2 ^ μ ≤ Q := by
      apply tp_div_le; push_cast; rw [hLc]; linarith
    have hpos : 0 ≤ (2 : ℝ) ^ (3 * μ + 3 * ν) * 2 ^ (μ + ν + 3 * (4 * ρ + 2 * ρ') + 2 * ρ) := by
      positivity
    calc 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * (((μ + ν : ℕ) : ℝ) ^ 3 *
          2 ^ (μ + ν + 3 * (4 * ρ + 2 * ρ') + 2 * ρ) *
            (((2 : ℝ) ^ (μ + 2 * ρ))⁻¹ + ((2 : ℝ) ^ ν)⁻¹))
        ≤ 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) * (L ^ 3 *
          2 ^ (μ + ν + 3 * (4 * ρ + 2 * ρ') + 2 * ρ) * (2 * ((2 : ℝ) ^ μ)⁻¹)) := by
          gcongr; linarith
      _ = 80 * L ^ 3 * ((2 : ℝ) ^ (3 * μ + 3 * ν + (μ + ν + 3 * (4 * ρ + 2 * ρ') + 2 * ρ)) /
          2 ^ μ) := by rw [pow_add, div_eq_mul_inv]; ring
      _ ≤ 80 * L ^ 3 * Q := mul_le_mul_of_nonneg_left hx (by positivity)
  -- assembling (86*)
  have h40 : 0 ≤ 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) := by positivity
  have hthird_le : 40 * (2 : ℝ) ^ (3 * μ + 3 * ν) / ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ)) * S4s ≤
      40 * 3480 / 27000 * C * L ^ 3 * Q + 80 * L ^ 3 * Q := by
    rw [hthird]
    refine (mul_le_mul_of_nonneg_left hP4b h40).trans ?_
    rw [mul_add]
    exact add_le_add hU3 hU4
  -- (90*)
  have hL3 : L ≤ L ^ 3 := by
    rw [pow_succ']; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ hL1)
  have hCL1 : C ^ 2 * L ≤ C ^ 2 * L ^ 3 := mul_le_mul_of_nonneg_left hL3 (by positivity)
  have hC2 : C ≤ C ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hC0 hC1
  have hCL2 : C * L ≤ C ^ 2 * L ^ 3 := by
    calc C * L ≤ C ^ 2 * L := mul_le_mul_of_nonneg_right hC2 (by linarith)
      _ ≤ _ := hCL1
  have hCL3 : C * L ^ 3 ≤ C ^ 2 * L ^ 3 := mul_le_mul_of_nonneg_right hC2 (by positivity)
  have hCL4 : L ^ 3 ≤ C ^ 2 * L ^ 3 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC1)
  have t1 : 1060 * C ^ 2 * L * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ)) ≤
      1060 * (C ^ 2 * L ^ 3 * Q) := by
    calc 1060 * C ^ 2 * L * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ)) ≤ 1060 * C ^ 2 * L * Q :=
          mul_le_mul_of_nonneg_left hU1 (by positivity)
      _ = 1060 * (C ^ 2 * L * Q) := by ring
      _ ≤ 1060 * (C ^ 2 * L ^ 3 * Q) := by gcongr
  have t2 : 12160 * C * L * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ')) ≤
      4 * 12160 * (C ^ 2 * L ^ 3 * Q) := by
    calc 12160 * C * L * ((2 : ℝ) ^ (4 * μ + 4 * ν) / 2 ^ (2 * ρ')) ≤ 12160 * C * L * (4 * Q) :=
          mul_le_mul_of_nonneg_left hU2 (by positivity)
      _ = 4 * 12160 * (C * L * Q) := by ring
      _ ≤ 4 * 12160 * (C ^ 2 * L ^ 3 * Q) := by gcongr
  have t3 : 40 * 3480 / 27000 * C * L ^ 3 * Q ≤ 40 * 3480 / 27000 * (C ^ 2 * L ^ 3 * Q) := by
    calc 40 * 3480 / 27000 * C * L ^ 3 * Q = 40 * 3480 / 27000 * (C * L ^ 3 * Q) := by ring
      _ ≤ _ := by gcongr
  have t4 : 80 * L ^ 3 * Q ≤ 80 * (C ^ 2 * L ^ 3 * Q) := by
    calc 80 * L ^ 3 * Q = 80 * (L ^ 3 * Q) := by ring
      _ ≤ _ := by gcongr
  have hgoal : K86 * C ^ 2 * L ^ 3 * Q = (1060 + 4 * 12160 + 40 * 3480 / 27000 + 80) *
      (C ^ 2 * L ^ 3 * Q) := by unfold K86; ring
  rw [hgoal]
  linarith

/-- **Proposition 2* (Proposition 5.1 of MU26) with (7) only on a window** (D5, proof of
Theorem `thm:jtop-Utop`, "Type II"). For `C ≥ 1`, `γ` non-decreasing, unimodular `f` with the
carry property, real `1 ≤ M ≤ N` with `μ = Mexp M ≤ ν = Mexp N`, `|a_m|, |b_n| ≤ 1`, and (7) at
every pair `(κ, λ)` with `κ ≤ 10λ` and `30(κ+λ) ≤ 31μ`:
`|S_II(ϑ)| ≤ K_II C^{1/2} (μ+ν)^{3/4} 2^{μ+ν-γ(2⌊μ/15⌋)/20}`, with the same `K_II < 14.938`. -/
theorem prop2_w {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hcarry : CarryConst C f) 
    {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) (hμν : Mexp M ≤ Mexp N)
    (hFw : ∀ κ lam : ℕ, κ ≤ 10 * lam → 30 * (κ + lam) ≤ 31 * Mexp M → Fpair γ f κ lam)
    {a b : ℕ → ℂ} (ha : ∀ m, ‖a m‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1) (ϑ : ℝ) :
    ‖SII f M N a b ϑ‖ ≤ KII * Real.sqrt C * ((Mexp M + Mexp N : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
      (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) / 20) := by
  by_cases hA : Mexp M < 690
  · -- range (A)
    have h26 : γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) ≤ ((Mexp M / 15 : ℕ) : ℝ) := by
      have := gamma_le_half_pair hf (hFw 0 (2 * (Mexp M / 15)) (by omega) (by omega))
      push_cast at this ⊢; linarith
    have h := rangeA_w hC1 hf hM hMN hA h26 ha hb ϑ
    refine h.trans ?_
    have : 0 ≤ Real.sqrt C * ((Mexp M + Mexp N : ℕ) : ℝ) ^ (3 / 4 : ℝ) *
        (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) / 20) := by
      positivity
    have := mul_le_mul_of_nonneg_right two94_le_KII this
    simpa only [mul_assoc] using this
  by_cases hB : γ (2 * ((Mexp M / 15 : ℕ) : ℝ)) < 10
  · -- range (B)
    have hK : (2 : ℝ) ^ ((10 : ℝ) / 20) ≤ KII :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)) two94_le_KII
    exact range_trivial hC1 hf hM hMN ha hb ϑ hB.le hK
  · -- range (C)
    push Not at hA hB
    have h4 := rangeC_fourth_w hC1 hmono hf hcarry hM hMN hμν hFw hA hB ha hb ϑ
    have hL : (0 : ℝ) ≤ ((Mexp M + Mexp N : ℕ) : ℝ) := by positivity
    exact fourth_root (norm_nonneg _) (by linarith) hL h4

end DigitSums.D5JtopUtop

#print axioms DigitSums.D5JtopUtop.rangeA_w
#print axioms DigitSums.D5JtopUtop.rangeC_fourth_w
#print axioms DigitSums.D5JtopUtop.prop2_w
