import DigitSums.D5JtopUtop2

/-!
# D5, Theorem `thm:jtop-Utop`, part 3: Part P4b of MU26 with (7) at the pairs it uses

Copies (suffix `_w`) of `UstarTypeIIb.S8p_le80`, `avg_S8`, `bound84`, `P4b_main`, `P4b_main_IIa`
with the global `InF γ 10 f` replaced by `WinL10 γ f μ₀ ρ ρ'`: (7) at `(μ₀, λ₀)` and
`(μ₀, λ₀ + r)` (`λ₀ = 2ρ + 2ρ'`, `1 ≤ r`, `4r + 4ρ' ≤ λ₀`), which is what Lemma 10* uses
(`lemma10_lam0_w`), and (26) at `2ρ`, `γ(2ρ) ≤ ρ`, which `bound84` uses.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.D5JtopUtop

open Finset Real DigitSums DigitSums.UstarDefs DigitSums.UstarTools ComplexConjugate
open DigitSums.UstarTypeIIb

/-- The (7)-input of Part P4b at the parameters `(μ₀, ρ, ρ')`: (7) at `(μ₀, λ₀)` and at
`(μ₀, λ₀ + r)` for `1 ≤ r`, `4r + 4ρ' ≤ λ₀`, `λ₀ = 2ρ + 2ρ'`; and `γ(2ρ) ≤ ρ` ((26) of MR15). -/
def WinL10 (γ : ℝ → ℝ) (f : ℕ → ℂ) (μ₀ ρ ρ' : ℕ) : Prop :=
  Fpair γ f μ₀ (2 * ρ + 2 * ρ') ∧
    (∀ r : ℕ, 1 ≤ r → 4 * r + 4 * ρ' ≤ 2 * ρ + 2 * ρ' → Fpair γ f μ₀ (2 * ρ + 2 * ρ' + r)) ∧
    γ (2 * (ρ : ℝ)) ≤ ρ

section P4b

variable {f : ℕ → ℂ} {μ ν μ₀ μ₁ μ₂ : ℕ} {a : ℤ → ℂ} {H : ℕ}

/-- `(80)` with `WinL10` (copy of `UstarTypeIIb.S8p_le80`). -/
theorem S8p_le80_w {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) (hf : ∀ n, ‖f n‖ = 1)
    (hcarry : CarryConst C f)
    (ha : ∀ h, ‖a h‖ ≤ ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹) {ρ ρ' : ℕ} (hρ : 2 ≤ ρ) (hρ' : ρ' ≤ ρ) (hW : WinL10 γ f μ₀ ρ ρ')
    (hμ₂ : μ₂ = μ + 2 * ρ) (hμ₁ : μ₁ + 2 * ρ = μ) (hμ₀ : μ₀ + 2 * ρ' = μ₁)
    (hS2 : μ ≤ 15 * ρ + 14) (r : ℕ) :
    S8p f μ μ₀ μ₁ μ₂ a ρ r ≤ 2 ^ (μ + 1) * (36 * C *
        (2 : ℝ) ^ (-((γ ((2 * ρ + 2 * ρ' : ℕ) : ℝ) - μ₁ + μ₀) / 2)) *
        Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) ^ 2) ∧
      2 ^ (μ + 1) * (36 * C * (2 : ℝ) ^ (-((γ ((2 * ρ + 2 * ρ' : ℕ) : ℝ) - μ₁ + μ₀) / 2)) *
        Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) ^ 2) ≤
      576 * C * (ρ : ℝ) ^ 2 * 2 ^ μ * (2 : ℝ) ^ (((μ₁ : ℝ) - μ₀ - γ (2 * ρ)) / 2) := by
  have hL10 := lemma10_lam0_w hC hmono hf hcarry hρ hρ' hμ₂ hμ₁ hμ₀ hS2 hW.1 hW.2.1
  rw [← sum_S7_eq_L10] at hL10
  refine ⟨(S8p_le (μ₁ := μ₁) ha ρ r).trans (mul_le_mul_of_nonneg_left hL10 (by positivity)), ?_⟩
  have hg : γ (2 * ρ) ≤ γ ((2 * ρ + 2 * ρ' : ℕ) : ℝ) := hmono (by push_cast; linarith [
    (Nat.cast_nonneg ρ' : (0 : ℝ) ≤ ρ')])
  have hexp : (2 : ℝ) ^ (-((γ ((2 * ρ + 2 * ρ' : ℕ) : ℝ) - μ₁ + μ₀) / 2)) ≤
      (2 : ℝ) ^ (((μ₁ : ℝ) - μ₀ - γ (2 * ρ)) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlog : Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) ^ 2 ≤ 8 * (ρ : ℝ) ^ 2 := by
    rw [Real.log_pow, show μ₂ - μ₁ = 4 * ρ by omega]
    have h1 := Real.log_two_lt_d9
    have h2 := Real.log_two_gt_d9
    have hl2 : Real.log 2 ^ 2 ≤ 1 / 2 := by nlinarith
    push_cast
    calc ((4 : ℝ) * ρ * Real.log 2) ^ 2 = 16 * (ρ : ℝ) ^ 2 * Real.log 2 ^ 2 := by ring
      _ ≤ 16 * (ρ : ℝ) ^ 2 * (1 / 2) := by gcongr
      _ = _ := by ring
  have hC0 : 0 ≤ C := by linarith
  have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((γ ((2 * ρ + 2 * ρ' : ℕ) : ℝ) - μ₁ + μ₀) / 2)) := by positivity
  have h2 : (0 : ℝ) ≤ Real.log ((2 : ℝ) ^ (μ₂ - μ₁)) ^ 2 := by positivity
  calc _ ≤ (2 : ℝ) ^ (μ + 1) * (36 * C * (2 : ℝ) ^ (((μ₁ : ℝ) - μ₀ - γ (2 * ρ)) / 2) *
        (8 * (ρ : ℝ) ^ 2)) := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-- Averaged `(82)+(83)` with `WinL10` (copy of `UstarTypeIIb.avg_S8`). -/
theorem avg_S8_w {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) (hf : ∀ n, ‖f n‖ = 1)
    (hcarry : CarryConst C f)
    (ha : ∀ h, ‖a h‖ ≤ ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹)
    (hb : ∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ 1 / (π * |(h : ℝ)|)) {ρ ρ' : ℕ} (hρ : 2 ≤ ρ) (hρ' : ρ' ≤ ρ) (hW : WinL10 γ f μ₀ ρ ρ')
    (hμ₂ : μ₂ = μ + 2 * ρ) (hμ₁ : μ₁ + 2 * ρ = μ) (hμ₀ : μ₀ + 2 * ρ' = μ₁)
    (hS2 : μ ≤ 15 * ρ + 14) (hH : H = 2 ^ (μ₂ - μ₀) * 2 ^ (2 * ρ)) :
    ((2 : ℝ) ^ ρ)⁻¹ * ∑ r ∈ Ico 1 (2 ^ ρ), S8 f μ μ₀ μ₁ μ₂ a H r ≤
      576 * C * (ρ : ℝ) ^ 2 * 2 ^ μ * (2 : ℝ) ^ (((μ₁ : ℝ) - μ₀ - γ (2 * ρ)) / 2) +
        4 * ρ * 2 ^ μ / 2 ^ ρ := by
  set B := 576 * C * (ρ : ℝ) ^ 2 * 2 ^ μ * (2 : ℝ) ^ (((μ₁ : ℝ) - μ₀ - γ (2 * ρ)) / 2) with hB
  have h02 : μ₀ ≤ μ₂ := by omega
  have hQP : 2 ^ (2 * ρ) ≤ 2 ^ (μ₂ - μ₀) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPH : 2 ^ (μ₂ - μ₀) ≤ H := by rw [hH]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hμ0 : (2 : ℝ) ^ μ₀ * 4 ≤ 2 ^ μ := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hc := const83_lt
  have hterm : ∀ r ∈ Ico 1 (2 ^ ρ), S8 f μ μ₀ μ₁ μ₂ a H r ≤ B + (2.0625 * 2 ^ μ) * (1 / (r : ℝ)) := by
    intro r hr
    rw [mem_Ico] at hr
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr.1
    rw [S8_split ρ r hQP hPH]
    have e1 := (S8p_le80_w hC hmono hf hcarry ha hρ hρ' hW hμ₂ hμ₁ hμ₀ hS2 r)
    have e2 := S8pp_le (μ₁ := μ₁) hf ha hr.1 hμ₂
    have e3 := S8ppp_le (μ := μ) (μ₁ := μ₁) hf hb (ρ := ρ) hr.1 h02 hH
    have e4 : 2 * (29 / 24) / π ^ 2 * (2 ^ μ₀ / r) ≤ (1 / 4) * (2 ^ μ₀ / r) :=
      mul_le_mul_of_nonneg_right hc.le (by positivity)
    have e5 : (2 : ℝ) ^ (μ + 1) / r + 1 / 4 * (2 ^ μ₀ / r) ≤ 2.0625 * 2 ^ μ * (1 / r) := by
      rw [pow_succ]
      have : (2 : ℝ) ^ μ₀ / r ≤ 2 ^ μ / 4 / r := by
        apply div_le_div_of_nonneg_right _ hrR.le; linarith
      have e : (2 : ℝ) ^ μ * 2 / r + 1 / 4 * (2 ^ μ / 4 / r) = 2.0625 * 2 ^ μ * (1 / r) := by
        field_simp; ring
      nlinarith
    linarith [e1.1, e1.2]
  have hR1 : 1 ≤ 2 ^ ρ := Nat.one_le_two_pow
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, sum_const, ← mul_sum, Nat.card_Ico, nsmul_eq_mul] at hsum
  have hharm := harm_Ico (2 ^ ρ) hR1
  have hlog : 1 + Real.log ((2 ^ ρ : ℕ) : ℝ) ≤ 1.7 * ρ := by
    push_cast; rw [Real.log_pow]
    have := Real.log_two_lt_d9
    have : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
    nlinarith
  have hB0 : 0 ≤ B := by rw [hB]; have : (0 : ℝ) ≤ C := by linarith
                         positivity
  have hRpos : (0 : ℝ) < 2 ^ ρ := by positivity
  have hcast : (((2 ^ ρ - 1 : ℕ)) : ℝ) ≤ 2 ^ ρ := by
    have : 2 ^ ρ - 1 ≤ 2 ^ ρ := Nat.sub_le _ _
    exact_mod_cast this
  have hmu : (0 : ℝ) ≤ 2.0625 * 2 ^ μ := by positivity
  calc ((2 : ℝ) ^ ρ)⁻¹ * ∑ r ∈ Ico 1 (2 ^ ρ), S8 f μ μ₀ μ₁ μ₂ a H r
      ≤ ((2 : ℝ) ^ ρ)⁻¹ * (((2 ^ ρ - 1 : ℕ) : ℝ) * B + 2.0625 * 2 ^ μ * (1.7 * ρ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine hsum.trans ?_
        gcongr
        exact hharm.trans hlog
    _ ≤ ((2 : ℝ) ^ ρ)⁻¹ * ((2 : ℝ) ^ ρ * B + 2.0625 * 2 ^ μ * (1.7 * ρ)) := by gcongr
    _ = B + 3.50625 * ρ * 2 ^ μ / 2 ^ ρ := by field_simp; ring
    _ ≤ B + 4 * ρ * 2 ^ μ / 2 ^ ρ := by
        gcongr
        norm_num

/-- `(84)` with `WinL10` (copy of `UstarTypeIIb.bound84`). -/
theorem bound84_w {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) (hf : ∀ n, ‖f n‖ = 1)
    (hcarry : CarryConst C f)
    (ha : ∀ h, ‖a h‖ ≤ ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹)
    (hb : ∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ 1 / (π * |(h : ℝ)|)) {ρ ρ' : ℕ} (hρ : 2 ≤ ρ) (hρ' : ρ' ≤ ρ) (hW : WinL10 γ f μ₀ ρ ρ')
    (hμ₂ : μ₂ = μ + 2 * ρ) (hμ₁ : μ₁ + 2 * ρ = μ) (hμ₀ : μ₀ + 2 * ρ' = μ₁)
    (hS2 : μ ≤ 15 * ρ + 14) (hμρ : 15 * ρ ≤ μ) (hμν : μ ≤ ν)
    (hH : H = 2 ^ (μ₂ - μ₀) * 2 ^ (2 * ρ)) (m₀ : ℕ → ℤ) (Mc : ℕ → ℕ) (hMc : ∀ s, Mc s ≤ 2 ^ μ)
    (n₀ : ℤ) {Nc : ℕ} (hNc : Nc ≤ 2 ^ ν) :
    ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
        ‖S4d f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖ ≤
      (K84 : ℝ) * C * (ρ : ℝ) ^ 3 *
        (2 : ℝ) ^ ((μ : ℝ) + ν + 3 / 2 * ((μ₁ : ℝ) - μ₀) - γ (2 * ρ) / 2) := by
  have h01 : μ₀ ≤ μ₁ := by omega
  have h12 : μ₁ ≤ μ₂ := by omega
  -- the diagonal bound for each `(r, s)`
  have hdiag : ∀ r ∈ Ico 1 (2 ^ ρ), ∀ s ∈ Ico 1 (2 ^ (2 * ρ)),
      ‖S4d f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖ ≤
        S8 f μ μ₀ μ₁ μ₂ a H r * VS μ₀ μ₁ μ₂ ν s := by
    intro r hr s _
    rw [mem_Ico] at hr
    have hHr : 2 * H * r ≤ 2 ^ μ₂ := by
      calc 2 * H * r ≤ 2 * H * 2 ^ ρ := Nat.mul_le_mul_left _ hr.2.le
        _ = 2 ^ (1 + (μ₂ - μ₀) + 2 * ρ + ρ) := by rw [hH, pow_add, pow_add, pow_add]; ring
        _ ≤ 2 ^ μ₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact diag_bound h01 h12 hr.1 hHr (m₀ s) n₀ (hMc s) hNc s
  have hsum := sum_le_sum (fun r hr => sum_le_sum (fun s hs => hdiag r hr s hs))
  rw [← sum_mul_sum] at hsum
  -- the two averages
  have hS8 := avg_S8_w hC hmono hf hcarry ha hb hρ hρ' hW hμ₂ hμ₁ hμ₀ hS2 hH
  have hVS := VS_sum (ν := ν) h01 h12 (2 ^ (2 * ρ)) Nat.one_le_two_pow
  rw [show μ₂ - μ₁ = 4 * ρ by omega] at hVS
  have hA := A_rho_le (by omega : 1 ≤ ρ) (show 15 * ρ ≤ ν by omega)
  have hS1 : (((2 ^ (2 * ρ) - 1 : ℕ)) : ℝ) ≤ 2 ^ (2 * ρ) := by
    have : 2 ^ (2 * ρ) - 1 ≤ 2 ^ (2 * ρ) := Nat.sub_le _ _
    exact_mod_cast this
  have hVSavg : ((2 : ℝ) ^ (2 * ρ))⁻¹ * ∑ s ∈ Ico 1 (2 ^ (2 * ρ)), VS μ₀ μ₁ μ₂ ν s ≤
      2 ^ (μ₁ - μ₀) * (6 * ρ * 2 ^ ν) := by
    have hpos : (0 : ℝ) < 2 ^ (2 * ρ) := by positivity
    rw [inv_mul_le_iff₀ hpos]
    refine hVS.trans ?_
    have : (0 : ℝ) ≤ 2 ^ (μ₁ - μ₀) := by positivity
    calc _ ≤ ((2 : ℝ) ^ (2 * ρ)) * 2 ^ (μ₁ - μ₀) *
          (((4 * ρ : ℕ) + 1 : ℝ) * 2 ^ ν + 2 ^ (4 * ρ) * (1 + (4 * ρ : ℕ) * Real.log 2)) := by
          gcongr
      _ ≤ ((2 : ℝ) ^ (2 * ρ)) * 2 ^ (μ₁ - μ₀) * (6 * ρ * 2 ^ ν) := by gcongr
      _ = _ := by ring
  -- γ(2ρ) ≤ ρ ((26))
  have hγ : γ (2 * ρ) ≤ ρ := hW.2.2
  set Eb : ℝ := (2 : ℝ) ^ (((μ₁ : ℝ) - μ₀ - γ (2 * ρ)) / 2) with hEb
  have hRinv : ((2 : ℝ) ^ ρ)⁻¹ ≤ Eb := by
    rw [hEb, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (μ₀ : ℝ) ≤ μ₁ := by exact_mod_cast h01
    linarith
  have hS8sum0 : 0 ≤ ∑ r ∈ Ico 1 (2 ^ ρ), S8 f μ μ₀ μ₁ μ₂ a H r :=
    sum_nonneg (fun r _ => S8_nonneg r)
  have hVSsum0 : 0 ≤ ∑ s ∈ Ico 1 (2 ^ (2 * ρ)), VS μ₀ μ₁ μ₂ ν s :=
    sum_nonneg (fun s _ => VS_nonneg s)
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (by omega : 1 ≤ ρ)
  have hC0 : (0 : ℝ) ≤ C := by linarith
  have hEb0 : 0 ≤ Eb := by positivity
  rw [rpow_split84 h01, ← hEb]
  calc ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
        ‖S4d f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖
      ≤ ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * ((∑ r ∈ Ico 1 (2 ^ ρ), S8 f μ μ₀ μ₁ μ₂ a H r) *
          ∑ s ∈ Ico 1 (2 ^ (2 * ρ)), VS μ₀ μ₁ μ₂ ν s) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (((2 : ℝ) ^ ρ)⁻¹ * ∑ r ∈ Ico 1 (2 ^ ρ), S8 f μ μ₀ μ₁ μ₂ a H r) *
          (((2 : ℝ) ^ (2 * ρ))⁻¹ * ∑ s ∈ Ico 1 (2 ^ (2 * ρ)), VS μ₀ μ₁ μ₂ ν s) := by
        rw [mul_inv]; ring
    _ ≤ (576 * C * (ρ : ℝ) ^ 2 * 2 ^ μ * Eb + 4 * ρ * 2 ^ μ / 2 ^ ρ) *
          (2 ^ (μ₁ - μ₀) * (6 * ρ * 2 ^ ν)) :=
        mul_le_mul hS8 hVSavg (by positivity) (by positivity)
    _ = 3456 * C * (ρ : ℝ) ^ 3 * (2 ^ μ * 2 ^ ν * 2 ^ (μ₁ - μ₀) * Eb) +
          24 * (ρ : ℝ) ^ 2 * (2 ^ μ * 2 ^ ν * 2 ^ (μ₁ - μ₀) * ((2 : ℝ) ^ ρ)⁻¹) := by
        field_simp; ring
    _ ≤ 3456 * C * (ρ : ℝ) ^ 3 * (2 ^ μ * 2 ^ ν * 2 ^ (μ₁ - μ₀) * Eb) +
          24 * (C * (ρ : ℝ) ^ 3) * (2 ^ μ * 2 ^ ν * 2 ^ (μ₁ - μ₀) * Eb) := by
        have hρ23 : (ρ : ℝ) ^ 2 ≤ C * (ρ : ℝ) ^ 3 := by
          have e1 : (ρ : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 3 := by
            rw [pow_succ (ρ : ℝ) 2]; nlinarith [sq_nonneg (ρ : ℝ)]
          have e2 : (ρ : ℝ) ^ 3 ≤ C * (ρ : ℝ) ^ 3 := le_mul_of_one_le_left (by positivity) hC
          linarith
        gcongr
    _ = _ := by rw [K84]; push_cast; ring

/-- Lemma P4b:main with `WinL10` (copy of `UstarTypeIIb.P4b_main`). -/
theorem P4b_main_w {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) (hf : ∀ n, ‖f n‖ = 1)
    (hcarry : CarryConst C f)
    (ha : ∀ h, ‖a h‖ ≤ ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹)
    (hb : ∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ 1 / (π * |(h : ℝ)|))
    (hsum : ∑ h ∈ Icc (-(H : ℤ)) H, ‖a h‖ ≤
      4 + 2 / π * max 0 (Real.log (((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ * H)))
    {ρ ρ' : ℕ} (hρ : 2 ≤ ρ) (hρ' : ρ' ≤ ρ) (hW : WinL10 γ f μ₀ ρ ρ')
    (hμ₂ : μ₂ = μ + 2 * ρ) (hμ₁ : μ₁ + 2 * ρ = μ) (hμ₀ : μ₀ + 2 * ρ' = μ₁)
    (hS2 : μ ≤ 15 * ρ + 14) (hμρ : 15 * ρ ≤ μ) (hμν : μ ≤ ν)
    (hH : H = 2 ^ (μ₂ - μ₀) * 2 ^ (2 * ρ)) (m₀ : ℕ → ℤ) (Mc : ℕ → ℕ) (hMc : ∀ s, Mc s ≤ 2 ^ μ)
    (n₀ : ℤ) {Nc : ℕ} (hNc : Nc ≤ 2 ^ ν) :
    ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
        ‖S4 f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖ ≤
      (K84 : ℝ) * C * (ρ : ℝ) ^ 3 *
          (2 : ℝ) ^ ((μ : ℝ) + ν + 3 / 2 * ((μ₁ : ℝ) - μ₀) - γ (2 * ρ) / 2) +
        ((μ + ν : ℕ) : ℝ) ^ 3 * 2 ^ (μ + ν + 3 * (μ₂ - μ₀) + 2 * ρ) *
          (((2 : ℝ) ^ μ₂)⁻¹ + ((2 : ℝ) ^ ν)⁻¹) := by
  have h02 : μ₀ ≤ μ₂ := by omega
  have h12 : μ₁ ≤ μ₂ := by omega
  set B85 : ℝ := ((μ + ν : ℕ) : ℝ) ^ 3 * 2 ^ (μ + ν + 3 * (μ₂ - μ₀) + 2 * ρ) *
    (((2 : ℝ) ^ μ₂)⁻¹ + ((2 : ℝ) ^ ν)⁻¹) with hB85
  have hd := bound84_w hC hmono hf hcarry ha hb hρ hρ' hW hμ₂ hμ₁ hμ₀ hS2 hμρ hμν hH m₀ Mc hMc n₀ hNc
  have hsplit : ∀ r ∈ Ico 1 (2 ^ ρ), ∀ s ∈ Ico 1 (2 ^ (2 * ρ)),
      ‖S4 f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖ ≤
        ‖S4d f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖ + B85 := by
    intro r _ s _
    rw [split72 h02 h12]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    obtain ⟨h1, h2⟩ := bound85 hf hsum (by omega : 1 ≤ ρ) hρ' hμ₂ hμ₁ hμ₀ hμρ hμν hH (m₀ s) n₀
      (hMc s) hNc r s
    exact h1.trans h2
  have hsum2 := sum_le_sum (fun r hr => sum_le_sum (fun s hs => hsplit r hr s hs))
  simp only [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum2
  have hB0 : 0 ≤ B85 := by rw [hB85]; positivity
  have hR : (((2 ^ ρ - 1 : ℕ)) : ℝ) ≤ 2 ^ ρ := by
    have : 2 ^ ρ - 1 ≤ 2 ^ ρ := Nat.sub_le _ _
    exact_mod_cast this
  have hS : (((2 ^ (2 * ρ) - 1 : ℕ)) : ℝ) ≤ 2 ^ (2 * ρ) := by
    have : 2 ^ (2 * ρ) - 1 ≤ 2 ^ (2 * ρ) := Nat.sub_le _ _
    exact_mod_cast this
  have hRS : (((2 ^ ρ - 1 : ℕ)) : ℝ) * ((((2 ^ (2 * ρ) - 1 : ℕ)) : ℝ) * B85) ≤
      (2 ^ ρ * 2 ^ (2 * ρ)) * B85 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hR hS (by positivity) (by positivity)) hB0
  have hpos : (0 : ℝ) < 2 ^ ρ * 2 ^ (2 * ρ) := by positivity
  calc ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
        ‖S4 f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖
      ≤ ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * (∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
          ‖S4d f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖ +
          (2 ^ ρ * 2 ^ (2 * ρ)) * B85) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine hsum2.trans ?_
        have := hRS
        linarith
    _ = ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
          ‖S4d f μ₀ μ₁ μ₂ a H (Ico (m₀ s) (m₀ s + Mc s)) (Ico n₀ (n₀ + Nc)) r s‖ + B85 := by
        field_simp
    _ ≤ _ := by linarith

end P4b

open UstarTypeIIa in
/-- Part P4b for P4a's `S₄` with `WinL10` (copy of `UstarTypeIIb.P4b_main_IIa`). -/
theorem P4b_main_IIa_w {f : ℕ → ℂ} {μ ν μ₀ μ₁ μ₂ : ℕ} {a : ℤ → ℂ} {C : ℝ} (hC : 1 ≤ C)
    {γ : ℝ → ℝ} (hmono : Monotone γ) (hf : ∀ n, ‖f n‖ = 1) (hcarry : CarryConst C f)
    (ha0 : a 0 = (((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ : ℝ))
    (ha : ∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ min ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ (1 / (π * |(h : ℝ)|)))
    {ρ ρ' : ℕ} (hρ : 2 ≤ ρ) (hρ' : ρ' ≤ ρ) (hW : WinL10 γ f μ₀ ρ ρ')
    (hμ₂ : μ₂ = μ + 2 * ρ) (hμ₁ : μ₁ + 2 * ρ = μ) (hμ₀ : μ₀ + 2 * ρ' = μ₁)
    (hS2 : μ ≤ 15 * ρ + 14) (hμρ : 15 * ρ ≤ μ) (hμν : μ ≤ ν)
    {M N : ℝ} (hM0 : 0 ≤ M) (hM : M < 2 ^ μ) (hN0 : 0 ≤ N) (hN : N < 2 ^ ν) :
    ((2 : ℝ) ^ ρ * 2 ^ (2 * ρ))⁻¹ * ∑ r ∈ Ico 1 (2 ^ ρ), ∑ s ∈ Ico 1 (2 ^ (2 * ρ)),
        ‖UstarTypeIIa.S4 f μ₀ μ₁ μ₂ M N a (2 ^ (μ₂ - μ₀) * 2 ^ (2 * ρ)) r s‖ ≤
      (K84 : ℝ) * C * (ρ : ℝ) ^ 3 *
          (2 : ℝ) ^ ((μ : ℝ) + ν + 3 / 2 * ((μ₁ : ℝ) - μ₀) - γ (2 * ρ) / 2) +
        ((μ + ν : ℕ) : ℝ) ^ 3 * 2 ^ (μ + ν + 3 * (μ₂ - μ₀) + 2 * ρ) *
          (((2 : ℝ) ^ μ₂)⁻¹ + ((2 : ℝ) ^ ν)⁻¹) := by
  have hα0 : (0 : ℝ) ≤ ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ := by positivity
  have ha' : ∀ h, ‖a h‖ ≤ ((2 : ℝ) ^ (μ₂ - μ₀))⁻¹ := by
    intro h
    by_cases hh : h = 0
    · subst hh; rw [ha0, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα0]
    · exact (ha h hh).trans (min_le_left _ _)
  have hb : ∀ h : ℤ, h ≠ 0 → ‖a h‖ ≤ 1 / (π * |(h : ℝ)|) :=
    fun h hh => (ha h hh).trans (min_le_right _ _)
  have hsum := coef_sum_of_bounds (ρ := ρ) ha' hb
  have hcardM : ∀ s, (IM M μ₁ s).card ≤ 2 ^ μ := by
    intro s
    have h1 : (IM M μ₁ s).card ≤ (dyad M).card := card_le_card (filter_subset _ _)
    have h2 : (dyad M).card ≤ ⌊M⌋₊ := by rw [card_dyad_eq hM0]; omega
    have h3 : ⌊M⌋₊ < 2 ^ μ := by
      rw [Nat.floor_lt hM0]; exact_mod_cast hM
    omega
  have hcardN : (dyad N).card ≤ 2 ^ ν := by
    have h2 : (dyad N).card ≤ ⌊N⌋₊ := by rw [card_dyad_eq hN0]; omega
    have h3 : ⌊N⌋₊ < 2 ^ ν := by
      rw [Nat.floor_lt hN0]; exact_mod_cast hN
    omega
  have hmain := P4b_main_w hC hmono hf hcarry ha' hb hsum hρ hρ' hW hμ₂ hμ₁ hμ₀ hS2 hμρ hμν rfl
    (fun _ => lo M) (fun s => (IM M μ₁ s).card) hcardM (lo N) hcardN
  have e : ∀ r s, UstarTypeIIa.S4 f μ₀ μ₁ μ₂ M N a (2 ^ (μ₂ - μ₀) * 2 ^ (2 * ρ)) r s =
      UstarTypeIIb.S4 f μ₀ μ₁ μ₂ a (2 ^ (μ₂ - μ₀) * 2 ^ (2 * ρ)) (Ico (lo M) (lo M + (IM M μ₁ s).card))
        (Ico (lo N) (lo N + (dyad N).card)) r s := fun r s => S4_IIa_eq hN0 a _ r s
  simp only [e]
  exact hmain

end DigitSums.D5JtopUtop

#print axioms DigitSums.D5JtopUtop.S8p_le80_w
#print axioms DigitSums.D5JtopUtop.avg_S8_w
#print axioms DigitSums.D5JtopUtop.bound84_w
#print axioms DigitSums.D5JtopUtop.P4b_main_w
#print axioms DigitSums.D5JtopUtop.P4b_main_IIa_w
