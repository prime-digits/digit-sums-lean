import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.SpecHeadline
import DigitSums.H1.MiddleBlock
import DigitSums.H1.HeadlineB6

/-!
# Paper 1 v3.6a, Item 2 (Q10952 Theorem 2): Generalized Middle-Block Digit Functions at Level `4/9 - ε`

This module formalizes Q10952 Theorem 2 (arbitrary-position middle-block digit functions
at positions `[⌊β L⌋, ⌊β L⌋ + ⌊ρ L⌋)` for any `β > 0, γ > 0, β + γ < 1`) directly inside
the `DigitSums.H1` tree, importing `DigitSums.H1.Spec`, `DigitSums.H1.SpecHeadline`,
`DigitSums.H1.MiddleBlock`, and `DigitSums.H1.HeadlineB6`.

**No new hypothesis structure is introduced.** The main theorem
`q10952_thm2_middle_block_of_weil` is proved completely in Lean from `RedM.WeilKloosterman`
alone (Weil 1948 / Iwaniec–Kowalski Cor. 11.12, the sole literature input of
`DigitSums.H1.headlineB6_of_weil`).
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.V36aItem2

open DigitSums.H1.Spec DigitSums.H1.SpecHeadline DigitSums.H1.MiddleBlock

/-! ## 1. Structural lemmas (unconditional) -/

/-- Low-height Fourier vanishing for middle-block digit functions: every frequency `h`
with `b ^ m ∣ h` and `1 ≤ h < b ^ j1 * b ^ m` has zero Fourier coefficient. -/
theorem middle_block_low_height_vanishing (b j1 m : ℕ) (Ψ : (Fin m → ℕ) → ℂ) (hb : 1 ≤ b)
    (h : ℕ) (hd : b ^ m ∣ h) (hh1 : 1 ≤ h) (hhP : h < b ^ j1 * b ^ m) :
    coef (b ^ j1 * b ^ m) (blockFn b j1 m Ψ) h = 0 :=
  coef_eq_zero_of_dvd b j1 m Ψ hb h hd hh1 hhP

/-- Algebraic optimality of the middle-block position `a2 = (1 + cm * ρ) / (1 + cm)`:
the lower and upper height exponents `cm * (a2 - ρ)` and `1 - a2` coincide and equal
`cm * (1 - ρ) / (1 + cm)`. -/
theorem middle_block_optimal_position (cm ρ : ℝ) (hcm : 0 < cm) :
    let a2 := (1 + cm * ρ) / (1 + cm)
    cm * (a2 - ρ) = cm * (1 - ρ) / (1 + cm) ∧
    1 - a2 = cm * (1 - ρ) / (1 + cm) := by
  intro a2
  have hcm1 : (1 + cm : ℝ) ≠ 0 := by linarith
  constructor <;> { simp only [a2]; field_simp; ring }

/-! ## 2. Generalized arbitrary-position middle-block bound (Q10952 Theorem 2) -/

set_option maxHeartbeats 1000000 in
private lemma large_case_general (b : ℕ) (hb : 2 ≤ b) (cm : ℝ) (hcm : IsCmin b cm) (hcm0 : 0 < cm)
    (θ θ' β γ σ2 c K η0 δ0 ρ : ℝ) (hIB : IntBound θ' (σ2 / 2) c K) (hcle : c ≤ 1 / 2)
    (hK : 0 ≤ K) (hθ0 : 0 < θ) (hθ : θ < 4 / 9) (hθ'0 : 0 ≤ θ')
    (hβ0 : 0 < β) (hγ0 : 0 < γ) (hβγ : β + γ < 1)
    (hσ0 : 0 < σ2) (hσcmβ : σ2 < cm * β) (hσγ : σ2 ≤ γ / 2)
    (hη0pos : 0 < η0) (hη0σ : η0 ≤ σ2 / 4) (hη0θ : θ ≤ (1 - η0) * θ')
    (hδ0 : 0 < δ0) (hδc : δ0 ≤ c / 4) (hδη : δ0 ≤ η0 / 4)
    (hρ0 : 0 < ρ) (hρ : ρ < 2 * δ0) (hβρ : β + ρ ≤ 1 - γ)
    (N : ℕ) (hN2 : 2 ≤ N)
    (hA : 2 ≤ (N : ℝ) ^ (1 - η0)) (hB : (b : ℝ) ≤ (N : ℝ) ^ (σ2 / 4))
    (hC : (b : ℝ) ^ cm ≤ (N : ℝ) ^ (σ2 / 2))
    (Ψ : (Fin ⌊ρ * (Nat.clog b N : ℝ)⌋₊ → ℕ) → ℂ) (hΨ : ∀ t, ‖Ψ t‖ ≤ 1)
    (f : ℕ → ℂ) (hf : f ∈ ({vonMangoldtC, moebiusC, liouville} : Set (ℕ → ℂ)))
    (a : ℕ → ℕ) (ha : ∀ q, Nat.Coprime (a q) q) (y : ℕ → ℕ) (hy : ∀ q, y q ≤ N) :
    middleBlockSum f N θ b
        ⌊β * (Nat.clog b N : ℝ)⌋₊
        ⌊ρ * (Nat.clog b N : ℝ)⌋₊ Ψ a y
      ≤ (b * (3 + Real.log b) * (1 + 1 / (δ0 / 6)) ^ 3 * (3 + 8 * K)) * (N : ℝ) ^ (1 - δ0) := by
  generalize hm' : ⌊ρ * (Nat.clog b N : ℝ)⌋₊ = m at Ψ hΨ ⊢
  set L := Nat.clog b N with hL
  set j1 := ⌊β * (L : ℝ)⌋₊ with hj1
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ L := Nat.clog_pos (by omega) (by omega)
  have hNbL : (N : ℝ) ≤ (b : ℝ) ^ L := by exact_mod_cast Nat.le_pow_clog (by omega) N
  have hbLN : (b : ℝ) ^ L ≤ b * N := by
    have h1 := Nat.pow_pred_clog_lt_self b (show 1 < N by omega)
    rw [Nat.pred_eq_sub_one] at h1
    have h2 : b ^ L = b * b ^ (L - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h3 : b ^ L ≤ b * N := by rw [h2]; exact Nat.mul_le_mul_left b h1.le
    exact_mod_cast h3
  have hLr0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hmL : (m : ℝ) ≤ ρ * L := by rw [← hm']; exact Nat.floor_le (by positivity)
  have hj1L_real : (j1 : ℝ) ≤ β * L := Nat.floor_le (by positivity)
  have hj1lo : β * L - 1 ≤ (j1 : ℝ) := (Nat.sub_one_lt_floor _).le
  have hj1L : j1 ≤ L := by
    have h1 : (j1 : ℝ) ≤ L := by nlinarith
    exact_mod_cast h1
  have hβρle1 : β + ρ ≤ 1 := by linarith
  have hβρ0 : 0 ≤ β + ρ := by linarith
  have hbpow : ∀ x : ℝ, (b : ℝ) ^ (x * L) = ((b : ℝ) ^ L) ^ x := by
    intro x; rw [mul_comm, Real.rpow_mul hb0.le, Real.rpow_natCast]
  have hbN0 : (0 : ℝ) ≤ b * N := by positivity
  have hP : (((b ^ j1 * b ^ m : ℕ)) : ℝ) ≤ b * (N : ℝ) ^ (β + ρ) := by
    rw [← pow_add]; push_cast
    have hjm : ((j1 + m : ℕ) : ℝ) ≤ (β + ρ) * L := by push_cast; linarith
    calc (b : ℝ) ^ (j1 + m) = (b : ℝ) ^ ((j1 + m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (b : ℝ) ^ ((β + ρ) * L) := Real.rpow_le_rpow_of_exponent_le hb1 hjm
      _ = ((b : ℝ) ^ L) ^ (β + ρ) := hbpow (β + ρ)
      _ ≤ ((b : ℝ) * N) ^ (β + ρ) := Real.rpow_le_rpow (by positivity) hbLN hβρ0
      _ = (b : ℝ) ^ (β + ρ) * (N : ℝ) ^ (β + ρ) := Real.mul_rpow hb0.le hNpos.le
      _ ≤ b * (N : ℝ) ^ (β + ρ) := by
          have : (b : ℝ) ^ (β + ρ) ≤ (b : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hb1 hβρle1
          rw [Real.rpow_one] at this
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hNpos.le _)
  set X0 := (N : ℝ) ^ (1 - η0) with hX0
  have hPM : ∀ M : ℝ, X0 ≤ M → (((b ^ j1 * b ^ m : ℕ)) : ℝ) ≤ M ^ (1 - σ2 / 2) := by
    intro M hM
    have e1 : X0 ^ (1 - σ2 / 2) = (N : ℝ) ^ ((1 - η0) * (1 - σ2 / 2)) := by
      rw [hX0, ← Real.rpow_mul hNpos.le]
    have hexp : (β + ρ) + σ2 / 4 ≤ (1 - η0) * (1 - σ2 / 2) := by
      nlinarith [mul_pos hη0pos hσ0]
    calc _ ≤ b * (N : ℝ) ^ (β + ρ) := hP
      _ ≤ (N : ℝ) ^ (σ2 / 4) * (N : ℝ) ^ (β + ρ) :=
          mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ ((β + ρ) + σ2 / 4) := by rw [← Real.rpow_add hNpos, add_comm]
      _ ≤ (N : ℝ) ^ ((1 - η0) * (1 - σ2 / 2)) := Real.rpow_le_rpow_of_exponent_le hN1 hexp
      _ = X0 ^ (1 - σ2 / 2) := e1.symm
      _ ≤ M ^ (1 - σ2 / 2) := Real.rpow_le_rpow (by positivity) hM (by linarith)
  have hMcm : ∀ M : ℝ, 0 ≤ M → M ≤ N → M ^ (σ2 / 2) ≤ (b : ℝ) ^ (cm * j1) := by
    intro M hM0 hMN
    set s := cm * β with hs
    have hs0 : 0 ≤ s := by positivity
    have h1 : s * L - cm ≤ cm * j1 := by
      have := mul_le_mul_of_nonneg_left hj1lo hcm0.le
      calc s * L - cm = cm * (β * L - 1) := by rw [hs]; ring
        _ ≤ cm * j1 := this
    have h2 : (b : ℝ) ^ (s * L - cm) ≤ (b : ℝ) ^ (cm * j1) :=
      Real.rpow_le_rpow_of_exponent_le hb1 h1
    have h3 : (b : ℝ) ^ (s * L - cm) = ((b : ℝ) ^ L) ^ s / (b : ℝ) ^ cm := by
      rw [Real.rpow_sub hb0, hbpow]
    have h4 : (N : ℝ) ^ s ≤ ((b : ℝ) ^ L) ^ s := Real.rpow_le_rpow hNpos.le hNbL hs0
    have h5 : (N : ℝ) ^ σ2 ≤ (N : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le hN1 hσcmβ.le
    have h6 : (N : ℝ) ^ σ2 = (N : ℝ) ^ (σ2 / 2) * (N : ℝ) ^ (σ2 / 2) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    have h7 : M ^ (σ2 / 2) ≤ (N : ℝ) ^ (σ2 / 2) := Real.rpow_le_rpow hM0 hMN (by linarith)
    have hbc : 0 < (b : ℝ) ^ cm := Real.rpow_pos_of_pos hb0 _
    have h8 : (N : ℝ) ^ (σ2 / 2) ≤ ((b : ℝ) ^ L) ^ s / (b : ℝ) ^ cm := by
      rw [le_div_iff₀ hbc]
      calc (N : ℝ) ^ (σ2 / 2) * (b : ℝ) ^ cm ≤ (N : ℝ) ^ (σ2 / 2) * (N : ℝ) ^ (σ2 / 2) :=
            mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) ^ σ2 := h6.symm
        _ ≤ _ := h5.trans h4
    calc M ^ (σ2 / 2) ≤ (N : ℝ) ^ (σ2 / 2) := h7
      _ ≤ _ := h8
      _ = (b : ℝ) ^ (s * L - cm) := h3.symm
      _ ≤ _ := h2
  have hX0N : X0 ≤ N := by
    rw [hX0]
    calc (N : ℝ) ^ (1 - η0) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one _
  have hθX : (N : ℝ) ^ θ ≤ X0 ^ θ' := by
    rw [hX0, ← Real.rpow_mul hNpos.le]; exact Real.rpow_le_rpow_of_exponent_le hN1 hη0θ
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  set ℓ := 1 + Real.log N with hℓ
  have hℓ1 : 1 ≤ ℓ := by linarith
  set Bnd := ℓ * (2 * X0 * ℓ + (N : ℝ) ^ θ)
    + (Real.log N / Real.log 2) * ((2 + Real.log N / Real.log 2) * (K * (N : ℝ) ^ (1 - c)))
    with hBnd
  have hu0 : 0 ≤ Real.log N / Real.log 2 := div_nonneg hlN (by linarith)
  have hKN : 0 ≤ K * (N : ℝ) ^ (1 - c) := mul_nonneg hK (Real.rpow_nonneg hNpos.le _)
  have hθ0' : 0 ≤ (N : ℝ) ^ θ := Real.rpow_nonneg hNpos.le _
  have hX00 : 0 ≤ X0 := (by norm_num : (0 : ℝ) ≤ 2).trans hA
  have hBnd0 : 0 ≤ Bnd := by
    rw [hBnd]
    have : 0 ≤ ℓ * (2 * X0 * ℓ + (N : ℝ) ^ θ) := by positivity
    have : 0 ≤ (Real.log N / Real.log 2) * ((2 + Real.log N / Real.log 2) * (K * (N : ℝ) ^ (1 - c))) :=
      mul_nonneg hu0 (mul_nonneg (by linarith) hKN)
    linarith
  have hmid := middle_le b j1 m hb Ψ hΨ f N θ a y Bnd hBnd0 (fun h hh1 hhP hnd =>
    prog_bound θ θ' (σ2 / 2) c K hIB (by linarith) hK hθ0.le (by linarith) hθ'0 N X0 hA hX0N hθX _
      (fun M hM1 hM2 => height_ok b j1 m h hb cm hcm hh1 hhP hnd M (σ2 / 2) (by linarith)
        (hMcm M (by linarith) hM2) (hPM M hM1)) f hf a ha y hy)
  have hsq : Real.sqrt ((b ^ m : ℕ) : ℝ) ≤ b * (N : ℝ) ^ δ0 := by
    have h1 : ((b ^ m : ℕ) : ℝ) ≤ ((b : ℝ) * N) ^ ρ := by
      push_cast
      calc (b : ℝ) ^ m = (b : ℝ) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (b : ℝ) ^ (ρ * L) := Real.rpow_le_rpow_of_exponent_le hb1 hmL
        _ = ((b : ℝ) ^ L) ^ ρ := hbpow ρ
        _ ≤ ((b : ℝ) * N) ^ ρ := Real.rpow_le_rpow (by positivity) hbLN hρ0.le
    have hbN1 : (1 : ℝ) ≤ b * N := by nlinarith
    rw [Real.sqrt_eq_rpow]
    calc ((b ^ m : ℕ) : ℝ) ^ (1 / (2 : ℝ)) ≤ (((b : ℝ) * N) ^ ρ) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = ((b : ℝ) * N) ^ (ρ / 2) := by rw [← Real.rpow_mul hbN0]; ring_nf
      _ ≤ ((b : ℝ) * N) ^ δ0 := Real.rpow_le_rpow_of_exponent_le hbN1 (by linarith)
      _ = (b : ℝ) ^ δ0 * (N : ℝ) ^ δ0 := Real.mul_rpow hb0.le hNpos.le
      _ ≤ b * (N : ℝ) ^ δ0 := by
          have : (b : ℝ) ^ δ0 ≤ (b : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
          rw [Real.rpow_one] at this
          exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hNpos.le _)
  have hlb : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hlogj : 3 + Real.log ((b ^ j1 : ℕ) : ℝ) ≤ (3 + Real.log b) * ℓ := by
    have h1 : ((b ^ j1 : ℕ) : ℝ) ≤ b * N := by
      have : b ^ j1 ≤ b ^ L := Nat.pow_le_pow_right (by omega) hj1L
      calc ((b ^ j1 : ℕ) : ℝ) ≤ ((b ^ L : ℕ) : ℝ) := by exact_mod_cast this
        _ = (b : ℝ) ^ L := by push_cast; rfl
        _ ≤ _ := hbLN
    have h2 : Real.log ((b ^ j1 : ℕ) : ℝ) ≤ Real.log b + Real.log N := by
      rw [← Real.log_mul hb0.ne' hNpos.ne']
      exact Real.log_le_log (by positivity) h1
    rw [hℓ]; nlinarith
  have hlogj0 : 0 ≤ 3 + Real.log ((b ^ j1 : ℕ) : ℝ) := by
    have : 0 ≤ Real.log ((b ^ j1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_pow _ _ (by omega))
    linarith
  set W := 2 * X0 + (N : ℝ) ^ θ + 8 * (K * (N : ℝ) ^ (1 - c)) with hW
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hBnd_le : Bnd ≤ ℓ ^ 2 * W := by
    have hu : Real.log N / Real.log 2 ≤ 2 * ℓ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h1 : (Real.log N / Real.log 2) * (2 + Real.log N / Real.log 2) ≤ 8 * ℓ ^ 2 := by nlinarith
    have h2 : ℓ * (N : ℝ) ^ θ ≤ ℓ ^ 2 * (N : ℝ) ^ θ :=
      mul_le_mul_of_nonneg_right (by nlinarith) hθ0'
    have h3 := mul_le_mul_of_nonneg_right h1 hKN
    rw [hBnd, hW]
    linarith
  set ε := δ0 / 6 with hε
  have hℓ3 : ℓ ^ 3 ≤ (1 + 1 / ε) ^ 3 * (N : ℝ) ^ (δ0 / 2) := by
    have h1 := one_add_log_le N ε hN1 (by positivity)
    have h0 : 0 ≤ ℓ := by linarith
    have h2 := pow_le_pow_left₀ h0 h1 3
    have h3 : ((N : ℝ) ^ ε) ^ 3 = (N : ℝ) ^ (δ0 / 2) := by
      rw [← Real.rpow_mul_natCast hNpos.le]; congr 1; rw [hε]; push_cast; ring
    rw [mul_pow, h3] at h2
    exact h2
  have hNd : 0 ≤ (N : ℝ) ^ δ0 := Real.rpow_nonneg hNpos.le _
  have hkey : (N : ℝ) ^ (δ0 / 2) * (N : ℝ) ^ δ0 * W ≤ (3 + 8 * K) * (N : ℝ) ^ (1 - δ0) := by
    have hE : (N : ℝ) ^ (δ0 / 2) * (N : ℝ) ^ δ0 = (N : ℝ) ^ (3 * δ0 / 2) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    rw [hE, hW]
    have e1 : (N : ℝ) ^ (3 * δ0 / 2) * X0 ≤ (N : ℝ) ^ (1 - δ0) := by
      rw [hX0, ← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have e2 : (N : ℝ) ^ (3 * δ0 / 2) * (N : ℝ) ^ θ ≤ (N : ℝ) ^ (1 - δ0) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have e3 : (N : ℝ) ^ (3 * δ0 / 2) * (N : ℝ) ^ (1 - c) ≤ (N : ℝ) ^ (1 - δ0) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have e4 := mul_le_mul_of_nonneg_left e3 hK
    linarith
  have hpos1 : 0 ≤ (b : ℝ) * (3 + Real.log b) := by positivity
  calc middleBlockSum f N θ b j1 m Ψ a y
      ≤ Real.sqrt ((b ^ m : ℕ) : ℝ) * (3 + Real.log ((b ^ j1 : ℕ) : ℝ)) * Bnd := hmid
    _ ≤ (b * (N : ℝ) ^ δ0) * ((3 + Real.log b) * ℓ) * (ℓ ^ 2 * W) := by
        apply mul_le_mul _ hBnd_le hBnd0 (by positivity)
        exact mul_le_mul hsq hlogj hlogj0 (by positivity)
    _ = ((b : ℝ) * (3 + Real.log b)) * ℓ ^ 3 * ((N : ℝ) ^ δ0 * W) := by ring
    _ ≤ ((b : ℝ) * (3 + Real.log b)) * ((1 + 1 / ε) ^ 3 * (N : ℝ) ^ (δ0 / 2)) * ((N : ℝ) ^ δ0 * W) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hNd hW0)
        exact mul_le_mul_of_nonneg_left hℓ3 hpos1
    _ = ((b : ℝ) * (3 + Real.log b) * (1 + 1 / ε) ^ 3) * ((N : ℝ) ^ (δ0 / 2) * (N : ℝ) ^ δ0 * W) := by
        ring
    _ ≤ ((b : ℝ) * (3 + Real.log b) * (1 + 1 / ε) ^ 3) * ((3 + 8 * K) * (N : ℝ) ^ (1 - δ0)) := by
        apply mul_le_mul_of_nonneg_left hkey
        have : 0 ≤ 1 + 1 / ε := by positivity
        positivity
    _ = _ := by ring

/-- **Q10952 Theorem 2 (from `headlineInterior`)**:
For every base `b ≥ 2`, every level `θ ∈ (1/3, 4/9)`, and every interior position
`β > 0, γ > 0` with `β + γ < 1`, there exists a block width threshold `ρ0 > 0`
such that for every `ρ ∈ (0, ρ0)`, every `1`-bounded function `Ψ` of the `⌊ρ L⌋`
digits starting at position `⌊β L⌋`, and every `f ∈ {Λ, μ, λ}`, the centered
Bombieri–Vinogradov sum up to `N ^ θ` (all moduli, prime moduli included) saves
a power `N ^ (1 - c)`. -/
theorem q10952_thm2_middle_block_of_interior (hI : headlineInterior) :
    ∀ (b : ℕ), 2 ≤ b → ∀ (cm : ℝ), IsCmin b cm →
    ∀ (θ β γ : ℝ), 1 / 3 < θ → θ < 4 / 9 → 0 < β → 0 < γ → β + γ < 1 →
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ ρ, 0 < ρ → ρ < ρ0 →
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ (N : ℕ), 2 ≤ N →
      ∀ (Ψ : (Fin ⌊ρ * (Nat.clog b N : ℝ)⌋₊ → ℕ) → ℂ), (∀ t, ‖Ψ t‖ ≤ 1) →
      ∀ f ∈ ({vonMangoldtC, moebiusC, liouville} : Set (ℕ → ℂ)),
      ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∀ (y : ℕ → ℕ), (∀ q, y q ≤ N) →
        middleBlockSum f N θ b
          ⌊β * (Nat.clog b N : ℝ)⌋₊
          ⌊ρ * (Nat.clog b N : ℝ)⌋₊ Ψ a y ≤ C * (N : ℝ) ^ (1 - c) := by
  intro b hb cm hcm θ β γ hθ1 hθ2 hβ0 hγ0 hβγ
  have hcm0 : 0 < cm := cm_pos b hb cm hcm
  set σ2 := min (min (cm * β / 2) (γ / 2)) (1 / 4) with hσ2
  have hσ0 : 0 < σ2 := by
    rw [hσ2]; refine lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hσcmβ : σ2 < cm * β := by
    have h1 : σ2 ≤ cm * β / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith [mul_pos hcm0 hβ0]
  have hσγ : σ2 ≤ γ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hσhalf : σ2 / 2 < 1 / 2 := by
    have : σ2 ≤ 1 / 4 := min_le_right _ _
    linarith
  set θ' := (θ + 4 / 9) / 2 with hθ'
  have hθ'0 : 0 < θ' := by rw [hθ']; linarith
  obtain ⟨c0, hc0, K0, hK0⟩ := hI θ' hθ'0 (by rw [hθ']; linarith) (σ2 / 2) (by linarith) hσhalf
  have hIB := intBound_of θ' (σ2 / 2) c0 K0 hK0
  set c := min c0 (1 / 2) with hc
  set K := max K0 0 with hK
  have hcpos : 0 < c := lt_min hc0 (by norm_num)
  have hcle : c ≤ 1 / 2 := min_le_right _ _
  have hK0' : 0 ≤ K := le_max_right _ _
  set η0 := min (σ2 / 4) ((θ' - θ) / θ') with hη0
  have hη0pos : 0 < η0 := lt_min (by linarith) (div_pos (by rw [hθ']; linarith) hθ'0)
  have hη0σ : η0 ≤ σ2 / 4 := min_le_left _ _
  have hη0θ : θ ≤ (1 - η0) * θ' := by
    have h1 : η0 ≤ (θ' - θ) / θ' := min_le_right _ _
    have h2 : η0 * θ' ≤ θ' - θ := by rwa [le_div_iff₀ hθ'0] at h1
    nlinarith
  set δ0 := min c η0 / 4 with hδ0
  have hδ0pos : 0 < δ0 := by rw [hδ0]; have := lt_min hcpos hη0pos; linarith
  have hδc : δ0 ≤ c / 4 := by rw [hδ0]; have := min_le_left c η0; linarith
  have hδη : δ0 ≤ η0 / 4 := by rw [hδ0]; have := min_le_right c η0; linarith
  set ρ0 := min (2 * δ0) (1 - β - γ) with hρ0def
  have hρ0pos : 0 < ρ0 := lt_min (by linarith) (by linarith)
  refine ⟨ρ0, hρ0pos, ?_⟩
  intro ρ hρ0 hρlt
  have hρ : ρ < 2 * δ0 := lt_of_lt_of_le hρlt (min_le_left _ _)
  have hβρ : β + ρ ≤ 1 - γ := by
    have : ρ < 1 - β - γ := lt_of_lt_of_le hρlt (min_le_right _ _)
    linarith
  set N0 : ℝ := max (max ((2 : ℝ) ^ (1 / (1 - η0))) ((b : ℝ) ^ (1 / (σ2 / 4))))
    (((b : ℝ) ^ cm) ^ (1 / (σ2 / 2))) with hN0
  set Kbig : ℝ := b * (3 + Real.log b) * (1 + 1 / (δ0 / 6)) ^ 3 * (3 + 8 * K) with hKbig
  refine ⟨δ0, hδ0pos, max (2 * N0 ^ 3) Kbig, ?_⟩
  intro N hN2 Ψ hΨ f hf a ha y hy
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hNd1 : 1 ≤ (N : ℝ) ^ (1 - δ0) := Real.one_le_rpow hN1 (by linarith)
  rcases lt_or_ge (N : ℝ) N0 with hlt | hge
  · have h1 := middle_trivial b
      ⌊β * (Nat.clog b N : ℝ)⌋₊
      ⌊ρ * (Nat.clog b N : ℝ)⌋₊ hb Ψ hΨ f hf N (by omega) θ (by linarith) a y hy
    have h2 : (N : ℝ) ^ 3 ≤ N0 ^ 3 := pow_le_pow_left₀ (by linarith) hlt.le 3
    have h3 : 2 * (N : ℝ) ^ 3 ≤ max (2 * N0 ^ 3) Kbig := le_trans (by linarith) (le_max_left _ _)
    have h4 : 0 ≤ max (2 * N0 ^ 3) Kbig := le_trans (by positivity) h3
    calc _ ≤ 2 * (N : ℝ) ^ 3 := h1
      _ ≤ max (2 * N0 ^ 3) Kbig := h3
      _ = max (2 * N0 ^ 3) Kbig * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hNd1 h4
  · have hA : 2 ≤ (N : ℝ) ^ (1 - η0) :=
      le_rpow_of_root _ _ _ (by linarith) (by norm_num)
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hge)
    have hB : (b : ℝ) ≤ (N : ℝ) ^ (σ2 / 4) :=
      le_rpow_of_root _ _ _ (by linarith) hb0
        (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hge)
    have hC : (b : ℝ) ^ cm ≤ (N : ℝ) ^ (σ2 / 2) :=
      le_rpow_of_root _ _ _ (by linarith) (Real.rpow_nonneg hb0 _)
        (le_trans (le_max_right _ _) hge)
    have h1 := large_case_general b hb cm hcm hcm0 θ θ' β γ σ2 c K η0 δ0 ρ hIB hcle hK0'
      (by linarith) hθ2 hθ'0.le hβ0 hγ0 hβγ hσ0 hσcmβ hσγ hη0pos hη0σ hη0θ hδ0pos hδc hδη
      hρ0 hρ hβρ N hN2 hA hB hC Ψ hΨ f hf a ha y hy
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ)) _)

/-- **Q10952 Theorem 2 (from Weil's Kloosterman bound alone)**:
Assuming only `RedM.WeilKloosterman` (Weil 1948 / Iwaniec–Kowalski Cor. 11.12),
arbitrary-position middle-block digit functions achieve level `4/9 - ε` over all
moduli (prime moduli included) with a power saving. -/
theorem q10952_thm2_middle_block_of_weil (hW : RedM.WeilKloosterman) :
    ∀ (b : ℕ), 2 ≤ b → ∀ (cm : ℝ), IsCmin b cm →
    ∀ (θ β γ : ℝ), 1 / 3 < θ → θ < 4 / 9 → 0 < β → 0 < γ → β + γ < 1 →
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ ρ, 0 < ρ → ρ < ρ0 →
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ (N : ℕ), 2 ≤ N →
      ∀ (Ψ : (Fin ⌊ρ * (Nat.clog b N : ℝ)⌋₊ → ℕ) → ℂ), (∀ t, ‖Ψ t‖ ≤ 1) →
      ∀ f ∈ ({vonMangoldtC, moebiusC, liouville} : Set (ℕ → ℂ)),
      ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∀ (y : ℕ → ℕ), (∀ q, y q ≤ N) →
        middleBlockSum f N θ b
          ⌊β * (Nat.clog b N : ℝ)⌋₊
          ⌊ρ * (Nat.clog b N : ℝ)⌋₊ Ψ a y ≤ C * (N : ℝ) ^ (1 - c) :=
  q10952_thm2_middle_block_of_interior (headlineB6_of_weil hW).1

end DigitSums.H1.V36aItem2

#print axioms DigitSums.H1.V36aItem2.q10952_thm2_middle_block_of_weil
