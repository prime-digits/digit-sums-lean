import Mathlib
import DigitSums.D8RowResidual5
import DigitSums.D8Analytic4
import DigitSums.UstarTools

/-!
# D8-RES6: Regime 2 analytic & character inputs (`add_contract` bridge, Lemma `lem:wg15-Q`, character orthogonality)

Provides all analytic and multiplicative-character ingredients for Regime 2 of Proposition
`pvcc-prop:hbot` (`D8RowResidual5.HbotRegime2 κ`):
* `Hbot_add_contract`, `Hbot_add_contract_odd`: bridges `D8Analytic4.inner_bound` (from
  `D8Analytic3.add_contract`) to `Hbot n t u` and `Tj n L 0 ((t : ℝ) - 1)`.
* `lemma_wg15_Q`: **Lemma `lem:wg15-Q`** (Postnikov with a cut), proved from
  `D8Analytic4.postnikov`, `D8Analytic4.chi_split`, and discrete Parseval (`UstarTools.parseval`).
* `Hbot_cut_factorization`: verifies the cut factorization of `H(u) = Hbot n t u * e(c₁ u / 2^e)`
  at every `1 ≤ j ≤ t`.
* `char_fourier_expansion`, `char_orth_sq_bound`: character expansion and orthogonality on
  `(ℤ / 2^e ℤ)^×` via `DirichletCharacter.sum_char_inv_mul_char_eq` and `changeLevel`.
* `Fhat_zero_of_e_gt_t`, `Fhat_bound_small_k`, `Fhat_bound_large_k`: the three conductor regimes
  for `F̂(χ)`.
-/

set_option autoImplicit false

namespace DigitSums.D8RowResidual9

open Finset Real DigitSums DigitSums.D8Coverage DigitSums.ClassicalIneq
open DigitSums.D8RowResidual DigitSums.D8RowResidual5
open DigitSums.D8Analytic2 DigitSums.D8Analytic4

/-! ## Part 1: Bridge from `D8Analytic4.inner_bound` to `Hbot` and `Tj` -/

private lemma eC_half : eC (1 / 2 : ℝ) = -1 := by
  unfold eC
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(1 / 2 : ℝ) = ↑Real.pi * Complex.I := by push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

private lemma eC_nat (k : ℕ) : eC (k : ℝ) = 1 := by
  simpa using ClassicalIneq.eC_intCast (k : ℤ)

private lemma changeLevel_natCast {n m : ℕ} (hm : n ∣ m) (ψ : DirichletCharacter ℂ n)
    {w : ℕ} (hw : Nat.Coprime w m) :
    DirichletCharacter.changeLevel hm ψ (w : ZMod m) = ψ (w : ZMod n) := by
  have hcop : IsCoprime (w : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.2 hw
  simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hm hcop

lemma bs_eq_s (n : ℕ) : D8Analytic2.bs n = DigitSums.s n := by
  rfl

lemma Tj_le_Tbits (n L t : ℕ) (htL : t ≤ L) :
    Tj n L 0 ((t : ℝ) - 1) ≤ Tbits (n % 2 ^ t) t := by
  unfold Tj Tbits Tcnt D8Analytic2.trans
  rw [← Finset.card_filter]
  refine card_le_card fun j hj => ?_
  simp only [mem_filter, mem_range, zero_add] at hj ⊢
  obtain ⟨hjL, _, hj_lt, hbit⟩ := hj
  have hjt : j + 1 < t := by
    have : (j : ℝ) + 1 < (t : ℝ) - 1 := hj_lt
    have : (j : ℝ) + 2 < (t : ℝ) := by linarith
    have : j + 2 < t := by exact_mod_cast this
    omega
  refine ⟨by omega, ?_⟩
  have h1 : (n % 2 ^ t).testBit j = n.testBit j := by
    rw [Nat.testBit_mod_two_pow]; simp [show j < t by omega]
  have h2 : (n % 2 ^ t).testBit (j + 1) = n.testBit (j + 1) := by
    rw [Nat.testBit_mod_two_pow]; simp [hjt]
  rw [h1, h2]
  intro heq
  apply hbit
  simp only [bit, Nat.testBit_eq_decide_div_mod_eq] at heq ⊢
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ j) with h0 | h1' <;>
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ (j + 1)) with h0' | h1''
  · rw [h0, h0']
  · rw [h0, h1''] at heq; simp at heq
  · rw [h1', h0'] at heq; simp at heq
  · rw [h1', h1'']

/-- Additive contraction (`pvmb-lem:add_contract`) for `Hbot n t` over all `u < 2^t`. -/
theorem Hbot_add_contract {n L t : ℕ} (htL : t ≤ L) (θ : ℝ) :
    ‖∑ u ∈ range (2 ^ t), ((Hbot n t u : ℤ) : ℂ) * eC (θ * u)‖ ≤
      (2 : ℝ) ^ t * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3) := by
  have hN : n % 2 ^ t < 2 ^ t := Nat.mod_lt n (by positivity)
  have hinner := D8Analytic4.inner_bound t (n % 2 ^ t) hN false θ
  have heq : ∑ u ∈ range (2 ^ t), ((Hbot n t u : ℤ) : ℂ) * eC (θ * u) =
      ∑ u ∈ range (2 ^ t), (-1 : ℂ) ^ (bs u + bs ((n % 2 ^ t + 2 ^ t - u - false.toNat) % 2 ^ t)) *
        eC (θ * u) := by
    apply sum_congr rfl; intro u hu
    have hu_lt : u < 2 ^ t := mem_range.1 hu
    unfold Hbot
    rw [Nat.mod_eq_of_lt hu_lt, bs_eq_s, bs_eq_s]
    simp
  rw [heq]
  refine hinner.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_le_div_right (Tj_le_Tbits n L t htL))

/-- Additive contraction for `Hbot n t` restricted to odd `u < 2^t` (using `1_odd(u) = (1 - e(u/2))/2`). -/
theorem Hbot_add_contract_odd {n L t : ℕ} (htL : t ≤ L) (θ : ℝ) :
    ‖∑ u ∈ (range (2 ^ t)).filter Odd, ((Hbot n t u : ℤ) : ℂ) * eC (θ * u)‖ ≤
      (2 : ℝ) ^ t * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3) := by
  have hind : ∀ u : ℕ, (if Odd u then (1 : ℂ) else 0) = (1 / 2 : ℂ) * (1 - eC ((1 / 2 : ℝ) * u)) := by
    intro u
    have he : eC ((1 / 2 : ℝ) * u) = (-1 : ℂ) ^ u := by
      rw [mul_comm, eC_natMul, eC_half]
    rw [he]
    by_cases hu : Odd u
    · rw [if_pos hu, hu.neg_one_pow]; ring
    · rw [if_neg hu, (Nat.not_odd_iff_even.1 hu).neg_one_pow]; ring
  have hsplit : ∑ u ∈ (range (2 ^ t)).filter Odd, ((Hbot n t u : ℤ) : ℂ) * eC (θ * u) =
      (1 / 2 : ℂ) * (∑ u ∈ range (2 ^ t), ((Hbot n t u : ℤ) : ℂ) * eC (θ * u)) -
      (1 / 2 : ℂ) * (∑ u ∈ range (2 ^ t), ((Hbot n t u : ℤ) : ℂ) * eC ((θ + 1 / 2) * u)) := by
    rw [sum_filter, ← mul_sub, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl; intro u _
    have h1 : (if Odd u then ((Hbot n t u : ℤ) : ℂ) * eC (θ * u) else 0) =
        (if Odd u then (1 : ℂ) else 0) * (((Hbot n t u : ℤ) : ℂ) * eC (θ * u)) := by
      split_ifs <;> simp
    rw [h1, hind u]
    have h2 : eC ((θ + 1 / 2) * u) = eC (θ * u) * eC ((1 / 2 : ℝ) * u) := by
      rw [← eC_add]; congr 1; ring
    rw [h2]; ring
  rw [hsplit]
  have hA := Hbot_add_contract (n := n) htL θ
  have hB := Hbot_add_contract (n := n) htL (θ + 1 / 2)
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  calc ‖(1 / 2 : ℂ) * _ - (1 / 2 : ℂ) * _‖
      ≤ ‖(1 / 2 : ℂ) * ∑ u ∈ range (2 ^ t), ((Hbot n t u : ℤ) : ℂ) * eC (θ * u)‖ +
        ‖(1 / 2 : ℂ) * ∑ u ∈ range (2 ^ t), ((Hbot n t u : ℤ) : ℂ) * eC ((θ + 1 / 2) * u)‖ := norm_sub_le _ _
    _ = (1 / 2 : ℝ) * ‖∑ u ∈ range (2 ^ t), ((Hbot n t u : ℤ) : ℂ) * eC (θ * u)‖ +
        (1 / 2 : ℝ) * ‖∑ u ∈ range (2 ^ t), ((Hbot n t u : ℤ) : ℂ) * eC ((θ + 1 / 2) * u)‖ := by
        rw [norm_mul, norm_mul, h12]
    _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ t * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3)) +
        (1 / 2 : ℝ) * ((2 : ℝ) ^ t * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3)) := by linarith
    _ = (2 : ℝ) ^ t * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3) := by ring

/-! ## Part 2: Lemma `lem:wg15-Q` (Postnikov with a cut) -/

/-- Discrete Parseval inequality on `range N`: `∑_{h < N} ‖∑_{y < N} G y * e(-h y / N)‖^2 ≤ N^2`
whenever `∀ y < N, ‖G y‖ ≤ 1`. -/
private lemma parseval_range_le {N : ℕ} (hN : 1 ≤ N) (G : ℕ → ℂ) (hG : ∀ y ∈ range N, ‖G y‖ ≤ 1) :
    ∑ h ∈ range N, ‖∑ y ∈ range N, G y * eC (-((h : ℝ) * y / N))‖ ^ 2 ≤ ((N : ℝ)) ^ 2 := by
  have hP := UstarTools.sum_norm_dft_sq (by omega : 0 < N) G
  have hsum : ∀ h : ℕ, ∑ y ∈ range N, G y * eC (-((h : ℝ) * y / N)) =
      ∑ y ∈ range N, G y * ee (-((y : ℝ) * h / N)) := fun h =>
    sum_congr rfl fun y _ => congrArg (G y * ·) (by show eC _ = eC _; congr 1; ring)
  simp_rw [hsum]
  rw [hP]
  have hsumG : ∑ y ∈ range N, ‖G y‖ ^ 2 ≤ (N : ℝ) := by
    calc ∑ y ∈ range N, ‖G y‖ ^ 2 ≤ ∑ _y ∈ range N, (1 : ℝ) := sum_le_sum fun y hy => by
          have := hG y hy; nlinarith [norm_nonneg (G y)]
      _ = (N : ℝ) := by simp
  calc (N : ℝ) * ∑ y ∈ range N, ‖G y‖ ^ 2 ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hsumG (Nat.cast_nonneg N)
    _ = ((N : ℝ)) ^ 2 := (sq (N : ℝ)).symm

private lemma wg15_Q_per_bool {e k j d c : ℕ} (hk3 : 3 ≤ k) (hd1 : 1 ≤ d) (hdj : d ≤ j) (hjk : j ≤ k)
    (hke : k ≤ e) (hdk : d = k - j) (hc_odd : Odd c) (G : ℕ → ℂ) (hG1 : ∀ y, ‖G y‖ ≤ 1) :
    ∑ w₁ ∈ (range (2 ^ j)).filter Odd,
      ‖∑ y ∈ range (2 ^ (e - j)), G y * eC (-((((c * ((w₁ : ZMod (2 ^ k))⁻¹).val) % 2 ^ d : ℕ) : ℝ) * y / (2 : ℝ) ^ d))‖ ≤
      Real.sqrt 2 * (2 : ℝ) ^ (e - 1) * (2 : ℝ) ^ (-(d : ℝ) / 2) := by
  have hje : j ≤ e := le_trans hjk hke
  let Fg : ℕ → ℂ := fun r => ∑ y ∈ range (2 ^ (e - j)), G y * eC (-((r : ℝ) * y / (2 : ℝ) ^ d))
  change ∑ w₁ ∈ (range (2 ^ j)).filter Odd, ‖Fg ((c * ((w₁ : ZMod (2 ^ k))⁻¹).val) % 2 ^ d)‖ ≤ _
  let f : ℕ → ℕ := fun w₁ => (c * ((w₁ : ZMod (2 ^ k))⁻¹).val) % 2 ^ d
  have hf_maps : ∀ w₁ ∈ (range (2 ^ j)).filter Odd, f w₁ ∈ (range (2 ^ d)).filter Odd := by
    intro w₁ hw₁
    have hw1_odd : Odd w₁ := (mem_filter.1 hw₁).2
    haveI : NeZero (2 ^ k) := ⟨by positivity⟩
    have hcop : Nat.Coprime w₁ (2 ^ k) := Nat.Coprime.pow_right k (Nat.coprime_two_right.2 hw1_odd)
    have hinv_eq : (w₁ : ZMod (2 ^ k)) * (((w₁ : ZMod (2 ^ k))⁻¹).val : ZMod (2 ^ k)) = 1 := by
      rw [ZMod.natCast_zmod_val]; exact ZMod.coe_mul_inv_eq_one w₁ hcop
    have hinv_odd : Odd (((w₁ : ZMod (2 ^ k))⁻¹).val) := by
      rw [Nat.odd_iff]
      by_contra hev
      have h2 : 2 ∣ (((w₁ : ZMod (2 ^ k))⁻¹).val) := Nat.dvd_of_mod_eq_zero (by omega)
      have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      have h0 : ((w₁ * (((w₁ : ZMod (2 ^ k))⁻¹).val) : ℕ) % 2) = 1 % 2 := by
        have hmod : (w₁ * (((w₁ : ZMod (2 ^ k))⁻¹).val)) % 2 ^ k = 1 % 2 ^ k := by
          have h1lt : 1 < 2 ^ k := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hk3)
          haveI : Fact (1 < 2 ^ k) := ⟨h1lt⟩
          have hmul : ((w₁ * ((w₁ : ZMod (2 ^ k))⁻¹).val : ℕ) : ZMod (2 ^ k)) = 1 := by
            rw [Nat.cast_mul]; exact hinv_eq
          have := congrArg ZMod.val hmul
          rw [ZMod.val_natCast, ZMod.val_one] at this
          rw [Nat.mod_eq_of_lt h1lt]; exact this
        rw [← Nat.mod_mod_of_dvd _ h2k, hmod, Nat.mod_mod_of_dvd _ h2k]
      obtain ⟨m, hm⟩ := h2
      rw [hm] at h0
      have : (w₁ * (2 * m)) % 2 = 0 := by rw [show w₁ * (2 * m) = 2 * (w₁ * m) by ring]; simp
      omega
    have hmod_odd : Odd (f w₁) := by
      have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
      rw [Nat.odd_iff]; simp only [f]; rw [Nat.mod_mod_of_dvd _ h2d, ← Nat.odd_iff]
      exact hc_odd.mul hinv_odd
    exact mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (by positivity)), hmod_odd⟩
  have hfiber_card : ∀ r ∈ (range (2 ^ d)).filter Odd,
      (((range (2 ^ j)).filter Odd).filter (fun w₁ => f w₁ = r)).card ≤ 2 ^ (j - d) := by
    intro r _
    have hmod_eq : ∀ w₁ ∈ ((range (2 ^ j)).filter Odd).filter (fun w₁ => f w₁ = r),
        ∀ w₂ ∈ ((range (2 ^ j)).filter Odd).filter (fun w₁ => f w₁ = r),
        w₁ % 2 ^ d = w₂ % 2 ^ d := by
      intro w₁ hw₁ w₂ hw₂
      have hw1_odd : Odd w₁ := (mem_filter.1 (mem_filter.1 hw₁).1).2
      have hw2_odd : Odd w₂ := (mem_filter.1 (mem_filter.1 hw₂).1).2
      have hf12 : f w₁ = f w₂ := (mem_filter.1 hw₁).2.trans (mem_filter.1 hw₂).2.symm
      haveI : NeZero (2 ^ k) := ⟨by positivity⟩
      haveI : NeZero (2 ^ d) := ⟨by positivity⟩
      have hdvd : 2 ^ d ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
      have hz_eq : ((c * (((w₁ : ZMod (2 ^ k))⁻¹).val) : ℕ) : ZMod (2 ^ d)) =
          ((c * (((w₂ : ZMod (2 ^ k))⁻¹).val) : ℕ) : ZMod (2 ^ d)) := by
        rw [ZMod.natCast_eq_natCast_iff']; exact hf12
      have hinv_d : ∀ w : ℕ, Odd w → (w : ZMod (2 ^ d)) * ((((w : ZMod (2 ^ k))⁻¹).val : ℕ) : ZMod (2 ^ d)) = 1 := by
        intro w hw
        have hcop : Nat.Coprime w (2 ^ k) := Nat.Coprime.pow_right k (Nat.coprime_two_right.2 hw)
        have h1 : (w : ZMod (2 ^ k)) * (((w : ZMod (2 ^ k))⁻¹).val : ZMod (2 ^ k)) = 1 := by
          rw [ZMod.natCast_zmod_val]; exact ZMod.coe_mul_inv_eq_one w hcop
        have hcast := congrArg (ZMod.castHom hdvd (ZMod (2 ^ d))) h1
        simpa [map_mul, map_one, map_natCast] using hcast
      have hcop_c : Nat.Coprime c (2 ^ d) := Nat.Coprime.pow_right d (Nat.coprime_two_right.2 hc_odd)
      have hc_inv : (c : ZMod (2 ^ d)) * (c : ZMod (2 ^ d))⁻¹ = 1 := ZMod.coe_mul_inv_eq_one c hcop_c
      have hw_zmod : (w₁ : ZMod (2 ^ d)) = (w₂ : ZMod (2 ^ d)) := by
        have h1 := hinv_d w₁ hw1_odd
        have h2 := hinv_d w₂ hw2_odd
        push_cast at hz_eq
        have h3 : (w₁ : ZMod (2 ^ d)) * (w₂ : ZMod (2 ^ d)) * (c : ZMod (2 ^ d))⁻¹ *
            ((c : ZMod (2 ^ d)) * (((w₁ : ZMod (2 ^ k))⁻¹).val : ZMod (2 ^ d))) =
            (w₁ : ZMod (2 ^ d)) * (w₂ : ZMod (2 ^ d)) * (c : ZMod (2 ^ d))⁻¹ *
            ((c : ZMod (2 ^ d)) * (((w₂ : ZMod (2 ^ k))⁻¹).val : ZMod (2 ^ d))) := by rw [hz_eq]
        have hL : (w₁ : ZMod (2 ^ d)) * (w₂ : ZMod (2 ^ d)) * (c : ZMod (2 ^ d))⁻¹ *
            ((c : ZMod (2 ^ d)) * (((w₁ : ZMod (2 ^ k))⁻¹).val : ZMod (2 ^ d))) = (w₂ : ZMod (2 ^ d)) := by
          linear_combination (w₂ : ZMod (2 ^ d)) * (w₁ : ZMod (2 ^ d)) * (((w₁ : ZMod (2 ^ k))⁻¹).val : ZMod (2 ^ d)) * hc_inv +
            (w₂ : ZMod (2 ^ d)) * h1
        have hR : (w₁ : ZMod (2 ^ d)) * (w₂ : ZMod (2 ^ d)) * (c : ZMod (2 ^ d))⁻¹ *
            ((c : ZMod (2 ^ d)) * (((w₂ : ZMod (2 ^ k))⁻¹).val : ZMod (2 ^ d))) = (w₁ : ZMod (2 ^ d)) := by
          linear_combination (w₁ : ZMod (2 ^ d)) * (w₂ : ZMod (2 ^ d)) * (((w₂ : ZMod (2 ^ k))⁻¹).val : ZMod (2 ^ d)) * hc_inv +
            (w₁ : ZMod (2 ^ d)) * h2
        rw [hL, hR] at h3; exact h3.symm
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 hw_zmod
    let Fib := ((range (2 ^ j)).filter Odd).filter (fun w₁ => f w₁ = r)
    have hinj : Set.InjOn (fun w₁ => w₁ / 2 ^ d) Fib := by
      intro w₁ hw₁ w₂ hw₂ hdiv
      dsimp only at hdiv
      have hm := hmod_eq w₁ hw₁ w₂ hw₂
      rw [← Nat.mod_add_div w₁ (2 ^ d), ← Nat.mod_add_div w₂ (2 ^ d), hm, hdiv]
    have hsub : Fib.image (fun w₁ => w₁ / 2 ^ d) ⊆ range (2 ^ (j - d)) := by
      intro q hq; obtain ⟨w₁, hw₁, rfl⟩ := mem_image.1 hq
      have hw1_lt : w₁ < 2 ^ j := mem_range.1 (mem_filter.1 (mem_filter.1 hw₁).1).1
      rw [mem_range, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hdj]
      exact hw1_lt
    calc Fib.card = (Fib.image (fun w₁ => w₁ / 2 ^ d)).card := (card_image_of_injOn hinj).symm
      _ ≤ (range (2 ^ (j - d))).card := card_le_card hsub
      _ = 2 ^ (j - d) := card_range _
  have hfib_sum : ∑ w₁ ∈ (range (2 ^ j)).filter Odd, ‖Fg (f w₁)‖ ≤
      (2 : ℝ) ^ (j - d) * ∑ r ∈ (range (2 ^ d)).filter Odd, ‖Fg r‖ := by
    rw [← sum_fiberwise_of_maps_to hf_maps, mul_sum]
    apply sum_le_sum; intro r hr
    have hcongr : ∑ w₁ ∈ ((range (2 ^ j)).filter Odd).filter (fun w₁ => f w₁ = r), ‖Fg (f w₁)‖ =
        ((((range (2 ^ j)).filter Odd).filter (fun w₁ => f w₁ = r)).card : ℝ) * ‖Fg r‖ := by
      have h1 : ∀ w₁ ∈ ((range (2 ^ j)).filter Odd).filter (fun w₁ => f w₁ = r), ‖Fg (f w₁)‖ = ‖Fg r‖ :=
        fun w₁ hw₁ => by rw [(mem_filter.1 hw₁).2]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]
    rw [hcongr]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber_card r hr) (norm_nonneg _)
  have hcard_d : (((range (2 ^ d)).filter Odd).card : ℝ) = (2 : ℝ) ^ (d - 1) := by
    have h1 : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', show d - 1 + 1 = d by omega]
    rw [h1, D8Analytic4.odd_count]; push_cast; rfl
  have hCS_sq : (∑ r ∈ (range (2 ^ d)).filter Odd, ‖Fg r‖) ^ 2 ≤
      (2 : ℝ) ^ (d - 1) * ∑ r ∈ (range (2 ^ d)).filter Odd, ‖Fg r‖ ^ 2 := by
    have h1 := sum_mul_sq_le_sq_mul_sq ((range (2 ^ d)).filter Odd) (fun _ => (1 : ℝ)) (fun r => ‖Fg r‖)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h1
    rw [hcard_d] at h1; exact h1
  have hPars : ∑ r ∈ (range (2 ^ d)).filter Odd, ‖Fg r‖ ^ 2 ≤ ((2 : ℝ) ^ (e - j)) ^ 2 := by
    have hsub : ((range (2 ^ d)).filter Odd).image (fun r : ℕ => r * 2 ^ (e - k)) ⊆ range (2 ^ (e - j)) := by
      intro h hh; obtain ⟨r, hr, rfl⟩ := mem_image.1 hh
      have hr_lt : r < 2 ^ d := mem_range.1 (mem_filter.1 hr).1
      rw [mem_range]
      calc r * 2 ^ (e - k) < 2 ^ d * 2 ^ (e - k) := Nat.mul_lt_mul_of_pos_right hr_lt (by positivity)
        _ = 2 ^ (e - j) := by rw [← pow_add]; congr 1; omega
    have hinj : Set.InjOn (fun r : ℕ => r * 2 ^ (e - k)) ((range (2 ^ d)).filter Odd) :=
      fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (by positivity) h
    have heq_img : ∑ r ∈ (range (2 ^ d)).filter Odd, ‖Fg r‖ ^ 2 =
        ∑ h ∈ ((range (2 ^ d)).filter Odd).image (fun r : ℕ => r * 2 ^ (e - k)),
          ‖∑ y ∈ range (2 ^ (e - j)), G y * eC (-((h : ℝ) * (y : ℝ) / ((2 ^ (e - j) : ℕ) : ℝ)))‖ ^ 2 := by
      symm
      rw [sum_image (fun a ha b hb h => hinj ha hb h)]
      apply sum_congr rfl; intro r _
      refine congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_
      apply sum_congr rfl; intro y _
      refine congrArg (G y * ·) ?_; congr 1
      have hpow : ((2 ^ (e - j) : ℕ) : ℝ) = (2 : ℝ) ^ d * (2 : ℝ) ^ (e - k) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]; congr 1; omega
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow]
      have h2ne : (2 : ℝ) ^ (e - k) ≠ 0 := by positivity
      field_simp
    rw [heq_img]
    calc _ ≤ ∑ h ∈ range (2 ^ (e - j)), ‖∑ y ∈ range (2 ^ (e - j)), G y * eC (-((h : ℝ) * y / (2 ^ (e - j) : ℕ)))‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ ≤ (((2 ^ (e - j) : ℕ) : ℝ)) ^ 2 := parseval_range_le (Nat.one_le_pow _ _ (by norm_num)) G (fun y _ => hG1 y)
      _ = ((2 : ℝ) ^ (e - j)) ^ 2 := by push_cast; rfl
  have hsum_r : ∑ r ∈ (range (2 ^ d)).filter Odd, ‖Fg r‖ ≤ Real.sqrt ((2 : ℝ) ^ (d - 1)) * (2 : ℝ) ^ (e - j) := by
    have hsq : (∑ r ∈ (range (2 ^ d)).filter Odd, ‖Fg r‖) ^ 2 ≤ (Real.sqrt ((2 : ℝ) ^ (d - 1)) * (2 : ℝ) ^ (e - j)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hCS_sq.trans (mul_le_mul_of_nonneg_left hPars (by positivity))
    nlinarith [sum_nonneg (s := (range (2 ^ d)).filter Odd) (f := fun r => ‖Fg r‖) fun _ _ => norm_nonneg _,
               show (0 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ (d - 1)) * (2 : ℝ) ^ (e - j) by positivity]
  refine hfib_sum.trans ((mul_le_mul_of_nonneg_left hsum_r (by positivity)).trans_eq ?_)
  have hsqrt_eq : Real.sqrt ((2 : ℝ) ^ (d - 1)) = (2 : ℝ) ^ (((d - 1 : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hsqrt2 : Real.sqrt 2 = (2 : ℝ) ^ ((1 / 2 : ℝ)) := Real.sqrt_eq_rpow 2
  rw [hsqrt_eq, hsqrt2]
  rw [← Real.rpow_natCast 2 (j - d), ← Real.rpow_natCast 2 (e - j), ← Real.rpow_natCast 2 (e - 1)]
  rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1
  rw [Nat.cast_sub hdj, Nat.cast_sub hd1, Nat.cast_sub hje, Nat.cast_sub (show 1 ≤ e by omega)]
  push_cast; ring

set_option maxHeartbeats 2000000 in
/-- **Lemma `lem:wg15-Q`** (Postnikov with a cut):
Let `1 ≤ t ≤ e`, `3 ≤ k ≤ min e (2 * t)`, `j := (k + 1) / 2` (so `1 ≤ j ≤ t` and `k ≤ 2 * j`).
Suppose `H` has a cut factorization at `j`: `H (w₁ + 2^j * y₁) = a w₁ * b (β w₁) y₁` for `w₁ < 2^j`,
`y₁ < 2^(t - j)`, with `‖a w₁‖ ≤ 1`, `‖b β y₁‖ ≤ 1`, and `‖ψ z‖ ≤ 1`.
Put `F w := H (w % 2^t) * ψ (w / 2^t)`.
For any `χ₀ : DirichletCharacter ℂ (2^k)` that does not factor through `2^(k - 1)` (i.e.
`χ₀ (1 + 2^(k - 1)) ≠ 1`), we have
`‖∑_{w odd < 2^e} F w * conj (χ₀ w)‖ ≤ 2 * √2 * 2^(e - 1) * 2^(-(k / 2 : ℝ) / 2)`. -/
theorem lemma_wg15_Q {t e k : ℕ} (ht1 : 1 ≤ t) (hte : t ≤ e) (hk3 : 3 ≤ k)
    (hke : k ≤ e) (hk2t : k ≤ 2 * t)
    (H ψ : ℕ → ℂ) (a : ℕ → ℂ) (b : Bool → ℕ → ℂ) (β : ℕ → Bool)
    (ha : ∀ w₁, ‖a w₁‖ ≤ 1) (hb : ∀ c y₁, ‖b c y₁‖ ≤ 1) (hψ : ∀ z, ‖ψ z‖ ≤ 1)
    (hcut : ∀ w₁ y₁, w₁ < 2 ^ ((k + 1) / 2) → y₁ < 2 ^ (t - (k + 1) / 2) →
      H (w₁ + 2 ^ ((k + 1) / 2) * y₁) = a w₁ * b (β w₁) y₁)
    (χ₀ : DirichletCharacter ℂ (2 ^ k))
    (hprim : χ₀ ((1 + 2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) ≠ 1) :
    ‖∑ w ∈ (range (2 ^ e)).filter Odd,
      (H (w % 2 ^ t) * ψ (w / 2 ^ t)) * starRingEnd ℂ (χ₀ (w : ZMod (2 ^ k)))‖ ≤
      2 * Real.sqrt 2 * (2 : ℝ) ^ (e - 1) * (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2) := by
  set j := (k + 1) / 2
  set d := k - j -- `d = k / 2 ≥ 1`, `j ≤ t`, `k ≤ 2 * j`, `d ≤ j`
  have hj1 : 1 ≤ j := by omega
  have hjt : j ≤ t := by omega
  have hjk : j ≤ k := by omega
  have hk2j : k ≤ 2 * j := by omega
  have hd_eq : d = k / 2 := by omega
  have hd1 : 1 ≤ d := by omega
  have hdj : d ≤ j := by omega
  have hje : j ≤ e := le_trans hjk hke
  -- Postnikov linearization of `χ₀` on `1 + 2^j ℤ/2^k`
  obtain ⟨c, hc⟩ := D8Analytic4.postnikov k j hjk hk2j χ₀
  -- Show `c` is odd from `χ₀ (1 + 2^(k-1)) ≠ 1`
  have hc_odd : Odd c := by
    rw [Nat.odd_iff]
    by_contra hne
    have hc_even : c % 2 = 0 := by omega
    have hv := hc (2 ^ (d - 1))
    have hpow : 2 ^ j * 2 ^ (d - 1) = 2 ^ (k - 1) := by rw [← pow_add]; congr 1; omega
    rw [hpow] at hv
    have he1 : eC ((c * (2 ^ (d - 1) : ℕ) : ℝ) / 2 ^ d) = 1 := by
      have hdiv : ((c * (2 ^ (d - 1) : ℕ) : ℝ) / (2 : ℝ) ^ d) = ((c / 2 : ℕ) : ℝ) := by
        have hc2 : c = 2 * (c / 2) := by omega
        have hd_pow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
          rw [← pow_succ', show d - 1 + 1 = d by omega]
        have hc2R : (c : ℝ) = 2 * ((c / 2 : ℕ) : ℝ) := by exact_mod_cast hc2
        rw [Nat.cast_pow, Nat.cast_ofNat, hd_pow, hc2R]; field_simp
      rw [hdiv, eC_nat]
    exact hprim (hv.trans he1)
  -- Define `G c' y := b c' (y % 2^(t - j)) * ψ (y / 2^(t - j))`
  set G : Bool → ℕ → ℂ := fun c' y => b c' (y % 2 ^ (t - j)) * ψ (y / 2 ^ (t - j))
  have hG1 : ∀ c' y, ‖G c' y‖ ≤ 1 := fun c' y => by
    simp only [G, norm_mul]; exact (mul_le_mul (hb c' _) (hψ _) (norm_nonneg _) zero_le_one).trans (by norm_num)
  -- Bijection `w ∈ (range (2^e)).filter Odd` ↔ `(w₁, y) ∈ (range (2^j)).filter Odd × range (2^(e - j))`
  have hsplit_sum :
      ∑ w ∈ (range (2 ^ e)).filter Odd,
        (H (w % 2 ^ t) * ψ (w / 2 ^ t)) * starRingEnd ℂ (χ₀ (w : ZMod (2 ^ k))) =
      ∑ w₁ ∈ (range (2 ^ j)).filter Odd,
        (a w₁ * starRingEnd ℂ (χ₀ (w₁ : ZMod (2 ^ k)))) *
          ∑ y ∈ range (2 ^ (e - j)),
            G (β w₁) y * eC (-((((c * (((w₁ : ZMod (2 ^ k))⁻¹).val)) : ℕ) : ℝ) * y / (2 : ℝ) ^ d)) := by
    have hbij : ∑ w ∈ (range (2 ^ e)).filter Odd,
          (H (w % 2 ^ t) * ψ (w / 2 ^ t)) * starRingEnd ℂ (χ₀ (w : ZMod (2 ^ k))) =
        ∑ w₁ ∈ (range (2 ^ j)).filter Odd, ∑ y ∈ range (2 ^ (e - j)),
          (H ((w₁ + 2 ^ j * y) % 2 ^ t) * ψ ((w₁ + 2 ^ j * y) / 2 ^ t)) *
            starRingEnd ℂ (χ₀ ((w₁ + 2 ^ j * y : ℕ) : ZMod (2 ^ k))) := by
      rw [← sum_product']
      refine sum_bij (fun w _ => (w % 2 ^ j, w / 2 ^ j)) ?_ ?_ ?_ ?_
      · intro w hw
        have hw' := mem_filter.1 hw
        have hw_lt : w < 2 ^ e := mem_range.1 hw'.1
        have hodd1 : Odd (w % 2 ^ j) := by
          have h2 : (2 : ℕ) ∣ 2 ^ j := dvd_pow_self 2 (by omega)
          rw [Nat.odd_iff, Nat.mod_mod_of_dvd w h2, ← Nat.odd_iff]; exact hw'.2
        have hdiv_lt : w / 2 ^ j < 2 ^ (e - j) := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hje]; exact hw_lt
        exact mem_product.2 ⟨mem_filter.2 ⟨mem_range.2 (Nat.mod_lt w (by positivity)), hodd1⟩, mem_range.2 hdiv_lt⟩
      · intro w₁ _ w₂ _ heq
        have h1 : w₁ % 2 ^ j = w₂ % 2 ^ j := congrArg Prod.fst heq
        have h2 : w₁ / 2 ^ j = w₂ / 2 ^ j := congrArg Prod.snd heq
        rw [← Nat.mod_add_div w₁ (2 ^ j), ← Nat.mod_add_div w₂ (2 ^ j), h1, h2]
      · rintro ⟨w₁, y⟩ hmem
        simp only [mem_product, mem_filter, mem_range] at hmem
        obtain ⟨⟨hw1_lt, hw1_odd⟩, hy_lt⟩ := hmem
        have hlt : w₁ + 2 ^ j * y < 2 ^ e := by
          have h1 : 2 ^ j * y + 2 ^ j ≤ 2 ^ j * 2 ^ (e - j) := by
            rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hy_lt
          rw [← pow_add, Nat.add_sub_cancel' hje] at h1; omega
        have hev : Even (2 ^ j * y) := (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right y
        refine ⟨w₁ + 2 ^ j * y, mem_filter.2 ⟨mem_range.2 hlt, hw1_odd.add_even hev⟩, ?_⟩
        ext
        · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw1_lt]
        · simp [Nat.add_mul_div_left _ _ (show 0 < 2 ^ j by positivity), Nat.div_eq_of_lt hw1_lt]
      · intro w _; rw [Nat.mod_add_div]
    rw [hbij]
    apply sum_congr rfl; intro w₁ hw₁
    have hw1_lt : w₁ < 2 ^ j := mem_range.1 (mem_filter.1 hw₁).1
    have hw1_odd : Odd w₁ := (mem_filter.1 hw₁).2
    rw [mul_sum]
    apply sum_congr rfl; intro y _
    -- Simplify `(w₁ + 2^j * y) % 2^t` and `/ 2^t`
    have hpow_t : 2 ^ t = 2 ^ j * 2 ^ (t - j) := by rw [← pow_add, Nat.add_sub_cancel' hjt]
    have hmod_t : (w₁ + 2 ^ j * y) % 2 ^ t = w₁ + 2 ^ j * (y % 2 ^ (t - j)) := by
      have h1 : w₁ + 2 ^ j * y = (w₁ + 2 ^ j * (y % 2 ^ (t - j))) + 2 ^ t * (y / 2 ^ (t - j)) := by
        rw [hpow_t]; have := Nat.mod_add_div y (2 ^ (t - j)); nlinarith
      have h2 : w₁ + 2 ^ j * (y % 2 ^ (t - j)) < 2 ^ t := by
        have hym : y % 2 ^ (t - j) < 2 ^ (t - j) := Nat.mod_lt y (by positivity)
        have h3 : 2 ^ j * (y % 2 ^ (t - j)) + 2 ^ j ≤ 2 ^ j * 2 ^ (t - j) := by
          rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hym
        rw [← hpow_t] at h3; omega
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    have hdiv_t : (w₁ + 2 ^ j * y) / 2 ^ t = y / 2 ^ (t - j) := by
      have h1 : w₁ + 2 ^ j * y = (w₁ + 2 ^ j * (y % 2 ^ (t - j))) + 2 ^ t * (y / 2 ^ (t - j)) := by
        rw [hpow_t]; have := Nat.mod_add_div y (2 ^ (t - j)); nlinarith
      have h2 : w₁ + 2 ^ j * (y % 2 ^ (t - j)) < 2 ^ t := by
        have hym : y % 2 ^ (t - j) < 2 ^ (t - j) := Nat.mod_lt y (by positivity)
        have h3 : 2 ^ j * (y % 2 ^ (t - j)) + 2 ^ j ≤ 2 ^ j * 2 ^ (t - j) := by
          rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hym
        rw [← hpow_t] at h3; omega
      rw [h1, Nat.add_mul_div_left _ _ (show 0 < 2 ^ t by positivity), Nat.div_eq_of_lt h2, zero_add]
    rw [hmod_t, hdiv_t, hcut w₁ (y % 2 ^ (t - j)) hw1_lt (Nat.mod_lt y (by positivity))]
    -- Simplify `conj (χ₀ (w₁ + 2^j * y))` using `chi_split` and `postnikov`
    rw [D8Analytic4.chi_split k j w₁ y hw1_odd χ₀, hc, map_mul]
    have hconj_e : starRingEnd ℂ (eC (((c : ℝ) * (((((w₁ : ZMod (2 ^ k))⁻¹).val * y : ℕ) : ℝ))) / 2 ^ d)) =
        eC (-((((c * (((w₁ : ZMod (2 ^ k))⁻¹).val)) : ℕ) : ℝ) * y / (2 : ℝ) ^ d)) := by
      rw [ClassicalIneq.conj_eC]; congr 1; push_cast; ring
    rw [hconj_e]; simp only [G]; ring
  rw [hsplit_sum]
  -- Triangle inequality over `w₁`, split by `β w₁ ∈ {false, true}`
  set Fg : Bool → ℕ → ℂ := fun c' r =>
    ∑ y ∈ range (2 ^ (e - j)), G c' y * eC (-((r : ℝ) * y / (2 : ℝ) ^ d))
  have hFg_mod : ∀ c' r, Fg c' r = Fg c' (r % 2 ^ d) := by
    intro c' r; simp only [Fg]
    apply sum_congr rfl; intro y _
    refine congrArg (G c' y * ·) ?_
    have h1 : -((r : ℝ) * y / (2 : ℝ) ^ d) = -(((r % 2 ^ d : ℕ) : ℝ) * y / (2 : ℝ) ^ d) + ((-( (r / 2 ^ d * y : ℕ) : ℤ) : ℤ) : ℝ) := by
      have hr := Nat.mod_add_div r (2 ^ d)
      have hrR : (r : ℝ) = ((r % 2 ^ d : ℕ) : ℝ) + (2 : ℝ) ^ d * ((r / 2 ^ d : ℕ) : ℝ) := by exact_mod_cast hr.symm
      have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
      rw [hrR, Int.cast_neg, Int.cast_natCast, Nat.cast_mul]; field_simp; ring
    rw [h1, eC_add, ClassicalIneq.eC_intCast, mul_one]
  have hnorm_sum : ‖∑ w₁ ∈ (range (2 ^ j)).filter Odd,
      (a w₁ * starRingEnd ℂ (χ₀ (w₁ : ZMod (2 ^ k)))) *
        Fg (β w₁) (c * ((w₁ : ZMod (2 ^ k))⁻¹).val)‖ ≤
      ∑ c' : Bool, ∑ w₁ ∈ (range (2 ^ j)).filter Odd, ‖Fg c' ((c * ((w₁ : ZMod (2 ^ k))⁻¹).val) % 2 ^ d)‖ := by
    have h1 : ‖∑ w₁ ∈ (range (2 ^ j)).filter Odd,
          (a w₁ * starRingEnd ℂ (χ₀ (w₁ : ZMod (2 ^ k)))) *
            Fg (β w₁) (c * ((w₁ : ZMod (2 ^ k))⁻¹).val)‖ ≤
        ∑ w₁ ∈ (range (2 ^ j)).filter Odd, ‖Fg (β w₁) ((c * ((w₁ : ZMod (2 ^ k))⁻¹).val) % 2 ^ d)‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun w₁ _ => ?_)
      rw [norm_mul, norm_mul, RCLike.norm_conj, ← hFg_mod]
      have hχ1 : ‖χ₀ (w₁ : ZMod (2 ^ k))‖ ≤ 1 := DirichletCharacter.norm_le_one χ₀ _
      have ha1 : ‖a w₁‖ ≤ 1 := ha w₁
      have hprod : ‖a w₁‖ * ‖χ₀ (w₁ : ZMod (2 ^ k))‖ ≤ 1 :=
        (mul_le_mul ha1 hχ1 (norm_nonneg _) zero_le_one).trans (by norm_num)
      exact mul_le_of_le_one_left (norm_nonneg _) hprod
    refine h1.trans ?_
    rw [Fintype.sum_bool, ← sum_add_distrib]
    apply sum_le_sum; intro w₁ _
    cases β w₁ <;> linarith [norm_nonneg (Fg false ((c * ((w₁ : ZMod (2 ^ k))⁻¹).val) % 2 ^ d)),
                              norm_nonneg (Fg true ((c * ((w₁ : ZMod (2 ^ k))⁻¹).val) % 2 ^ d))]
  have hper_bool : ∀ c' : Bool,
      ∑ w₁ ∈ (range (2 ^ j)).filter Odd, ‖Fg c' ((c * ((w₁ : ZMod (2 ^ k))⁻¹).val) % 2 ^ d)‖ ≤
        Real.sqrt 2 * (2 : ℝ) ^ (e - 1) * (2 : ℝ) ^ (-(d : ℝ) / 2) :=
    fun c' => wg15_Q_per_bool hk3 hd1 hdj hjk hke rfl hc_odd (G c') (hG1 c')
  refine hnorm_sum.trans ?_
  rw [Fintype.sum_bool]
  have h1 := hper_bool true
  have h2 := hper_bool false
  have h12 : Real.sqrt 2 * (2 : ℝ) ^ (e - 1) * (2 : ℝ) ^ (-(d : ℝ) / 2) +
      Real.sqrt 2 * (2 : ℝ) ^ (e - 1) * (2 : ℝ) ^ (-(d : ℝ) / 2) =
      2 * Real.sqrt 2 * (2 : ℝ) ^ (e - 1) * (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2) := by
    rw [hd_eq]; ring
  linarith [h1, h2, h12]

/-! ## Part 3: Cut factorization of `H(u) = Hbot n t u * eC (c₁ * u / 2^e)` -/

theorem Hbot_cut_factorization (n t e j : ℕ) (c₁ : ℤ) (hj1 : 1 ≤ j) (hjt : j ≤ t) (hte : t ≤ e) :
    ∃ (a : ℕ → ℂ) (b : Bool → ℕ → ℂ) (β : ℕ → Bool),
      (∀ w₁, ‖a w₁‖ ≤ 1) ∧ (∀ c y₁, ‖b c y₁‖ ≤ 1) ∧
      ∀ w₁ y₁, w₁ < 2 ^ j → y₁ < 2 ^ (t - j) →
        ((Hbot n t (w₁ + 2 ^ j * y₁) : ℤ) : ℂ) * eC ((c₁ : ℝ) * ((w₁ + 2 ^ j * y₁ : ℕ) : ℝ) / 2 ^ e) =
          a w₁ * b (β w₁) y₁ := by
  set nbot := n % 2 ^ t
  set n0 := nbot % 2 ^ j
  set n1 := nbot / 2 ^ j
  refine ⟨fun w₁ => (-1 : ℂ) ^ (s w₁ + s ((n0 + 2 ^ j - w₁) % 2 ^ j)) * eC ((c₁ : ℝ) * w₁ / 2 ^ e),
    fun c y₁ => (-1 : ℂ) ^ (s y₁ + s ((n1 + 2 ^ (t - j) - c.toNat - y₁) % 2 ^ (t - j))) *
      eC ((c₁ : ℝ) * y₁ / 2 ^ (e - j)),
    fun w₁ => decide (n0 < w₁), ?_, ?_, ?_⟩
  · intro w₁; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_eC]
  · intro c y₁; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_eC]
  · intro w₁ y₁ hw₁ hy₁
    have hpow_t : 2 ^ t = 2 ^ j * 2 ^ (t - j) := by rw [← pow_add, Nat.add_sub_cancel' hjt]
    have hpow_e : (2 : ℝ) ^ e = (2 : ℝ) ^ j * (2 : ℝ) ^ (e - j) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_trans hjt hte)]
    have hu_lt : w₁ + 2 ^ j * y₁ < 2 ^ t := by
      have h1 : 2 ^ j * y₁ + 2 ^ j ≤ 2 ^ j * 2 ^ (t - j) := by rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hy₁
      rw [← hpow_t] at h1; omega
    have hnbot : nbot = n0 + 2 ^ j * n1 := (Nat.mod_add_div nbot (2 ^ j)).symm
    have hn0_lt : n0 < 2 ^ j := Nat.mod_lt nbot (by positivity)
    have hn1_lt : n1 < 2 ^ (t - j) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hpow_t]; exact Nat.mod_lt n (by positivity)
    -- Split `((nbot + 2^t - (w₁ + 2^j * y₁)) % 2^t)` into low `j` bits and high `t - j` bits
    set βw := decide (n0 < w₁)
    have hsub_split : (nbot + 2 ^ t - (w₁ + 2 ^ j * y₁)) % 2 ^ t =
        (n0 + 2 ^ j - w₁) % 2 ^ j + 2 ^ j * ((n1 + 2 ^ (t - j) - βw.toNat - y₁) % 2 ^ (t - j)) := by
      have hlow_lt : (n0 + 2 ^ j - w₁) % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
      have hhi_lt : (n1 + 2 ^ (t - j) - βw.toNat - y₁) % 2 ^ (t - j) < 2 ^ (t - j) := Nat.mod_lt _ (by positivity)
      have hRHS_lt : (n0 + 2 ^ j - w₁) % 2 ^ j + 2 ^ j * ((n1 + 2 ^ (t - j) - βw.toNat - y₁) % 2 ^ (t - j)) < 2 ^ t := by
        have h1 : 2 ^ j * ((n1 + 2 ^ (t - j) - βw.toNat - y₁) % 2 ^ (t - j)) + 2 ^ j ≤ 2 ^ j * 2 ^ (t - j) := by
          rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hhi_lt
        rw [← hpow_t] at h1; omega
      -- Compare mod `2^t` via `ZMod (2^t)` or direct `Nat.ModEq`!
      have hcong : (nbot + 2 ^ t - (w₁ + 2 ^ j * y₁)) ≡
          ((n0 + 2 ^ j - w₁) % 2 ^ j + 2 ^ j * ((n1 + 2 ^ (t - j) - βw.toNat - y₁) % 2 ^ (t - j))) [MOD 2 ^ t] := by
        -- Prove LHS + (w₁ + 2^j * y₁) ≡ RHS + (w₁ + 2^j * y₁) [MOD 2^t], then cancel!
        have hLHS_add : (nbot + 2 ^ t - (w₁ + 2 ^ j * y₁)) + (w₁ + 2 ^ j * y₁) = nbot + 2 ^ t := by omega
        have hlow_eq : (n0 + 2 ^ j - w₁) % 2 ^ j + w₁ = n0 + 2 ^ j * βw.toNat := by
          by_cases hgt : n0 < w₁
          · have hβ : βw = true := decide_eq_true hgt
            rw [hβ, Bool.toNat_true, mul_one]
            have hlt : n0 + 2 ^ j - w₁ < 2 ^ j := by omega
            rw [Nat.mod_eq_of_lt hlt]; omega
          · have hβ : βw = false := decide_eq_false hgt
            rw [hβ, Bool.toNat_false, mul_zero, add_zero]
            have hge : n0 + 2 ^ j - w₁ = (n0 - w₁) + 2 ^ j := by omega
            rw [hge, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        have hhi_mod : ((n1 + 2 ^ (t - j) - βw.toNat - y₁) % 2 ^ (t - j) + βw.toNat + y₁) % 2 ^ (t - j) =
            n1 % 2 ^ (t - j) := by
          have h1 : (n1 + 2 ^ (t - j) - βw.toNat - y₁) + βw.toNat + y₁ = n1 + 2 ^ (t - j) := by
            have hβ1 : βw.toNat ≤ 1 := by cases βw <;> decide
            have hle : βw.toNat + y₁ ≤ n1 + 2 ^ (t - j) := by linarith [hβ1, hy₁]
            omega
          calc ((n1 + 2 ^ (t - j) - βw.toNat - y₁) % 2 ^ (t - j) + βw.toNat + y₁) % 2 ^ (t - j)
              = ((n1 + 2 ^ (t - j) - βw.toNat - y₁) + (βw.toNat + y₁)) % 2 ^ (t - j) := by
                  rw [add_assoc, Nat.mod_add_mod]
            _ = (n1 + 2 ^ (t - j)) % 2 ^ (t - j) := by rw [← add_assoc, h1]
            _ = n1 % 2 ^ (t - j) := Nat.add_mod_right _ _
        have hRHS_add : ((n0 + 2 ^ j - w₁) % 2 ^ j + 2 ^ j * ((n1 + 2 ^ (t - j) - βw.toNat - y₁) % 2 ^ (t - j))) +
            (w₁ + 2 ^ j * y₁) =
            n0 + 2 ^ j * ((n1 + 2 ^ (t - j) - βw.toNat - y₁) % 2 ^ (t - j) + βw.toNat + y₁) := by
          linarith [hlow_eq]
        have htot : ((n0 + 2 ^ j - w₁) % 2 ^ j + 2 ^ j * ((n1 + 2 ^ (t - j) - βw.toNat - y₁) % 2 ^ (t - j)) +
            (w₁ + 2 ^ j * y₁)) % 2 ^ t = nbot % 2 ^ t := by
          rw [hRHS_add, hnbot, hpow_t]
          have hq : ∃ q, ((n1 + 2 ^ (t - j) - βw.toNat - y₁) % 2 ^ (t - j) + βw.toNat + y₁) =
              n1 + 2 ^ (t - j) * q := by
            have hdiv := (Nat.mod_add_div ((n1 + 2 ^ (t - j) - βw.toNat - y₁) % 2 ^ (t - j) + βw.toNat + y₁) (2 ^ (t - j))).symm
            rw [hhi_mod, Nat.mod_eq_of_lt hn1_lt] at hdiv
            exact ⟨_, hdiv⟩
          obtain ⟨q, hq⟩ := hq
          rw [hq, mul_add, ← add_assoc, ← mul_assoc, Nat.add_mul_mod_self_left]
        have hmod_eq : ((nbot + 2 ^ t - (w₁ + 2 ^ j * y₁)) + (w₁ + 2 ^ j * y₁)) % 2 ^ t =
            (((n0 + 2 ^ j - w₁) % 2 ^ j + 2 ^ j * ((n1 + 2 ^ (t - j) - βw.toNat - y₁) % 2 ^ (t - j))) +
              (w₁ + 2 ^ j * y₁)) % 2 ^ t := by
          rw [hLHS_add, Nat.add_mod_right, htot]
        exact Nat.ModEq.add_right_cancel' (w₁ + 2 ^ j * y₁) hmod_eq
      exact Eq.trans hcong (Nat.mod_eq_of_lt hRHS_lt)
    -- Now combine digit sums via `bs_add_two_pow_mul` and exponential via `eC_add`
    unfold Hbot
    rw [Nat.mod_eq_of_lt hu_lt, hsub_split]
    have hs1 : s (w₁ + 2 ^ j * y₁) = s w₁ + s y₁ := by
      rw [← bs_eq_s, ← bs_eq_s, ← bs_eq_s]; exact bs_add_two_pow_mul j w₁ y₁ hw₁
    have hs2 : s ((n0 + 2 ^ j - w₁) % 2 ^ j + 2 ^ j * ((n1 + 2 ^ (t - j) - βw.toNat - y₁) % 2 ^ (t - j))) =
        s ((n0 + 2 ^ j - w₁) % 2 ^ j) + s ((n1 + 2 ^ (t - j) - βw.toNat - y₁) % 2 ^ (t - j)) := by
      rw [← bs_eq_s, ← bs_eq_s, ← bs_eq_s]
      exact bs_add_two_pow_mul j _ _ (Nat.mod_lt _ (by positivity))
    rw [hs1, hs2]
    have he_split : eC ((c₁ : ℝ) * ((w₁ + 2 ^ j * y₁ : ℕ) : ℝ) / 2 ^ e) =
        eC ((c₁ : ℝ) * w₁ / 2 ^ e) * eC ((c₁ : ℝ) * y₁ / 2 ^ (e - j)) := by
      rw [← eC_add]; congr 1; rw [hpow_e]; push_cast; field_simp
    rw [he_split]
    have hpow_neg : (((-1 : ℤ) ^ (s w₁ + s y₁ + (s ((n0 + 2 ^ j - w₁) % 2 ^ j) +
        s ((n1 + 2 ^ (t - j) - βw.toNat - y₁) % 2 ^ (t - j)))) : ℤ) : ℂ) =
        (-1 : ℂ) ^ (s w₁ + s ((n0 + 2 ^ j - w₁) % 2 ^ j)) *
        (-1 : ℂ) ^ (s y₁ + s ((n1 + 2 ^ (t - j) - βw.toNat - y₁) % 2 ^ (t - j))) := by
      push_cast; rw [← pow_add]; congr 1; ring
    rw [hpow_neg]; ring

/-! ## Part 4: Character expansion, orthogonality, and conductor bounds on `(ℤ / 2^e ℤ)^×` -/

/-- Character Fourier coefficient `F̂(χ) = (1 / 2^(e - 1)) * ∑_{w odd < 2^e} F w * conj (χ w)`. -/
noncomputable def Fhat (e : ℕ) (F : ℕ → ℂ) (χ : DirichletCharacter ℂ (2 ^ e)) : ℂ :=
  (1 / (2 : ℂ) ^ (e - 1)) * ∑ w ∈ (range (2 ^ e)).filter Odd, F w * starRingEnd ℂ (χ (w : ZMod (2 ^ e)))

/-- `Nat.totient (2 ^ e) = 2 ^ (e - 1)` for `1 ≤ e`. -/
lemma totient_two_pow {e : ℕ} (he : 1 ≤ e) : Nat.totient (2 ^ e) = 2 ^ (e - 1) := by
  have : 2 ^ e = 2 ^ ((e - 1) + 1) := by congr 1; omega
  rw [this, Nat.totient_prime_pow Nat.prime_two (by omega)]; simp

/-- Character Fourier expansion on odd integers `x`:
`F (x % 2^e) = ∑ χ : DirichletCharacter ℂ (2^e), Fhat e F χ * χ x`. -/
theorem char_fourier_expansion {e : ℕ} (he : 1 ≤ e) (F : ℕ → ℂ) {x : ℕ} (hx : Odd x) :
    F (x % 2 ^ e) = ∑ χ : DirichletCharacter ℂ (2 ^ e), Fhat e F χ * χ (x : ZMod (2 ^ e)) := by
  haveI : NeZero (2 ^ e) := ⟨by positivity⟩
  simp only [Fhat, mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm]
  have hterm : ∀ w ∈ (range (2 ^ e)).filter Odd,
      ∑ χ : DirichletCharacter ℂ (2 ^ e), F w * (starRingEnd ℂ (χ (w : ZMod (2 ^ e))) * χ (x : ZMod (2 ^ e))) =
        if w = x % 2 ^ e then (2 : ℂ) ^ (e - 1) * F w else 0 := by
    intro w hw
    have hw_odd : Odd w := (mem_filter.1 hw).2
    have hw_lt : w < 2 ^ e := mem_range.1 (mem_filter.1 hw).1
    rw [← mul_sum]
    have hu : IsUnit (w : ZMod (2 ^ e)) := by
      rw [ZMod.isUnit_iff_coprime]; exact Nat.Coprime.pow_right e (Nat.coprime_two_right.2 hw_odd)
    have hconj : ∀ χ : DirichletCharacter ℂ (2 ^ e),
        starRingEnd ℂ (χ (w : ZMod (2 ^ e))) = χ ((w : ZMod (2 ^ e))⁻¹) := by
      intro χ
      have h1 : χ (w : ZMod (2 ^ e)) * χ ((w : ZMod (2 ^ e))⁻¹) = 1 := by
        rw [← map_mul, ZMod.coe_mul_inv_eq_one w (Nat.Coprime.pow_right e (Nat.coprime_two_right.2 hw_odd)), map_one]
      have hnorm : ‖χ (w : ZMod (2 ^ e))‖ = 1 := by
        have hle := DirichletCharacter.norm_le_one χ (w : ZMod (2 ^ e))
        have hle' := DirichletCharacter.norm_le_one χ ((w : ZMod (2 ^ e))⁻¹)
        have hmul : ‖χ (w : ZMod (2 ^ e))‖ * ‖χ ((w : ZMod (2 ^ e))⁻¹)‖ = 1 := by rw [← norm_mul, h1, norm_one]
        nlinarith [norm_nonneg (χ (w : ZMod (2 ^ e))), norm_nonneg (χ ((w : ZMod (2 ^ e))⁻¹))]
      have hcs : χ (w : ZMod (2 ^ e)) * starRingEnd ℂ (χ (w : ZMod (2 ^ e))) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
      have hne : χ (w : ZMod (2 ^ e)) ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; norm_num at h1
      exact mul_left_cancel₀ hne (hcs.trans h1.symm)
    simp_rw [hconj]
    have horth := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (x : ZMod (2 ^ e))
    rw [horth, totient_two_pow he]
    have heq_iff : (w : ZMod (2 ^ e)) = (x : ZMod (2 ^ e)) ↔ w = x % 2 ^ e := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hw_lt]
    by_cases hwx : w = x % 2 ^ e
    · rw [if_pos (heq_iff.2 hwx), if_pos hwx]; push_cast; ring
    · rw [if_neg (fun h => hwx (heq_iff.1 h)), if_neg hwx, mul_zero]
  rw [sum_congr rfl hterm]
  have hmem : x % 2 ^ e ∈ (range (2 ^ e)).filter Odd := by
    have h2 : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
    exact mem_filter.2 ⟨mem_range.2 (Nat.mod_lt x (by positivity)), by
      rw [Nat.odd_iff, Nat.mod_mod_of_dvd x h2, ← Nat.odd_iff]; exact hx⟩
  rw [sum_ite_eq' _ (x % 2 ^ e), if_pos hmem]
  have hne : (2 : ℂ) ^ (e - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- Character orthogonality / large-sieve bound on an interval `Ioc A (2*A)` for characters
of conductor dividing `2^k` (`0 ≤ k ≤ e`):
`∑_{χ, χ.conductor ∣ 2^k} ‖∑_{m ∈ Ioc A (2*A)} a m * χ m‖² ≤ (A + 2^k) * ∑_{m ∈ Ioc A (2*A)} ‖a m‖²`. -/
theorem char_orth_sq_bound {e k A : ℕ} (he : 1 ≤ e) (hke : k ≤ e) (a : ℕ → ℂ) :
    ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (2 ^ e) => χ.conductor ∣ 2 ^ k),
      ‖∑ m ∈ Ioc A (2 * A), a m * χ (m : ZMod (2 ^ e))‖ ^ 2 ≤
      ((A : ℝ) + (2 : ℝ) ^ k) * ∑ m ∈ Ioc A (2 * A), ‖a m‖ ^ 2 := by
  haveI : NeZero (2 ^ e) := ⟨by positivity⟩
  haveI : NeZero (2 ^ k) := ⟨by positivity⟩
  have hdvd : 2 ^ k ∣ 2 ^ e := Nat.pow_dvd_pow 2 hke
  -- Every `χ` with `χ.conductor ∣ 2^k` is `changeLevel hdvd ψ` for some `ψ : DirichletCharacter ℂ (2^k)`!
  have hsub : univ.filter (fun χ : DirichletCharacter ℂ (2 ^ e) => χ.conductor ∣ 2 ^ k) ⊆
      univ.image (DirichletCharacter.changeLevel hdvd) := by
    intro χ hχ
    have hcond : χ.conductor ∣ 2 ^ k := (mem_filter.1 hχ).2
    refine mem_image.2 ⟨DirichletCharacter.changeLevel hcond χ.primitiveCharacter, mem_univ _, ?_⟩
    rw [← DirichletCharacter.changeLevel_trans, DirichletCharacter.changeLevel_primitiveCharacter]
  -- Sum over all `ψ : DirichletCharacter ℂ (2^k)` (using `changeLevel` preserves values on odd `m`)
  have hle_k : ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (2 ^ e) => χ.conductor ∣ 2 ^ k),
        ‖∑ m ∈ Ioc A (2 * A), a m * χ (m : ZMod (2 ^ e))‖ ^ 2 ≤
      ∑ ψ : DirichletCharacter ℂ (2 ^ k),
        ‖∑ m ∈ (Ioc A (2 * A)).filter Odd, a m * ψ (m : ZMod (2 ^ k))‖ ^ 2 := by
    calc _ ≤ ∑ χ ∈ univ.image (DirichletCharacter.changeLevel hdvd),
            ‖∑ m ∈ Ioc A (2 * A), a m * χ (m : ZMod (2 ^ e))‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ ≤ ∑ ψ : DirichletCharacter ℂ (2 ^ k),
            ‖∑ m ∈ Ioc A (2 * A), a m * (DirichletCharacter.changeLevel hdvd ψ) (m : ZMod (2 ^ e))‖ ^ 2 :=
          sum_image_le_of_nonneg fun _ _ => sq_nonneg _
      _ = ∑ ψ : DirichletCharacter ℂ (2 ^ k),
            ‖∑ m ∈ (Ioc A (2 * A)).filter Odd, a m * ψ (m : ZMod (2 ^ k))‖ ^ 2 := by
          apply sum_congr rfl; intro ψ _
          congr 2; rw [sum_filter]
          apply sum_congr rfl; intro m _
          by_cases hm : Odd m
          · rw [if_pos hm]
            have hcop : Nat.Coprime m (2 ^ e) := Nat.Coprime.pow_right e (Nat.coprime_two_right.2 hm)
            rw [changeLevel_natCast hdvd ψ hcop]
          · rw [if_neg hm]
            have hnu : ¬ IsUnit (m : ZMod (2 ^ e)) := by
              rw [ZMod.isUnit_iff_coprime]
              have h2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by rw [Nat.not_odd_iff_even, Nat.even_iff] at hm; exact hm)
              have h2e : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
              intro hcop; have := Nat.dvd_gcd h2 h2e; rw [hcop] at this; omega
            rw [MulChar.map_nonunit _ hnu, mul_zero]
  refine hle_k.trans ?_
  -- Orthogonality on `ZMod (2^k)`: `∑_ψ ‖∑_{m odd} a m ψ m‖² = φ(2^k) * ∑_{c odd < 2^k} ‖∑_{m ≡ c} a m‖²`
  set S_odd := (Ioc A (2 * A)).filter Odd
  have hexp : ∑ ψ : DirichletCharacter ℂ (2 ^ k), ‖∑ m ∈ S_odd, a m * ψ (m : ZMod (2 ^ k))‖ ^ 2 =
      ((Nat.totient (2 ^ k) : ℕ) : ℝ) * ∑ c ∈ range (2 ^ k),
        ‖∑ m ∈ S_odd.filter (fun m => m % 2 ^ k = c), a m‖ ^ 2 := by
    have hLHS : ∑ ψ : DirichletCharacter ℂ (2 ^ k), ‖∑ m ∈ S_odd, a m * ψ (m : ZMod (2 ^ k))‖ ^ 2 =
        (∑ m₁ ∈ S_odd, ∑ m₂ ∈ S_odd, (a m₁ * starRingEnd ℂ (a m₂)) *
          ∑ ψ : DirichletCharacter ℂ (2 ^ k), ψ (m₁ : ZMod (2 ^ k)) * starRingEnd ℂ (ψ (m₂ : ZMod (2 ^ k)))).re := by
      have hterm : ∀ ψ : DirichletCharacter ℂ (2 ^ k),
          ‖∑ m ∈ S_odd, a m * ψ (m : ZMod (2 ^ k))‖ ^ 2 =
          (∑ m₁ ∈ S_odd, ∑ m₂ ∈ S_odd, (a m₁ * starRingEnd ℂ (a m₂)) *
            (ψ (m₁ : ZMod (2 ^ k)) * starRingEnd ℂ (ψ (m₂ : ZMod (2 ^ k))))).re := by
        intro ψ
        rw [← Complex.ofReal_re (‖_‖ ^ 2), ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        congr 1; rw [map_sum, sum_mul]
        apply sum_congr rfl; intro m₁ _; rw [mul_sum]
        apply sum_congr rfl; intro m₂ _; rw [map_mul]; ring
      rw [sum_congr rfl (fun ψ _ => hterm ψ), ← Complex.re_sum]
      congr 1; rw [sum_comm]; apply sum_congr rfl; intro m₁ _
      rw [sum_comm]; apply sum_congr rfl; intro m₂ _; rw [mul_sum]
    have horth_m : ∀ m₁ ∈ S_odd, ∀ m₂ ∈ S_odd,
        ∑ ψ : DirichletCharacter ℂ (2 ^ k), ψ (m₁ : ZMod (2 ^ k)) * starRingEnd ℂ (ψ (m₂ : ZMod (2 ^ k))) =
          if m₁ % 2 ^ k = m₂ % 2 ^ k then ((Nat.totient (2 ^ k) : ℕ) : ℂ) else 0 := by
      intro m₁ _ m₂ hm₂
      have hm2_odd : Odd m₂ := (mem_filter.1 hm₂).2
      have hu : IsUnit (m₂ : ZMod (2 ^ k)) :=
        (ZMod.isUnit_iff_coprime m₂ (2 ^ k)).2 (Nat.Coprime.pow_right k (Nat.coprime_two_right.2 hm2_odd))
      have hconj : ∀ ψ : DirichletCharacter ℂ (2 ^ k),
          ψ (m₁ : ZMod (2 ^ k)) * starRingEnd ℂ (ψ (m₂ : ZMod (2 ^ k))) =
            ψ ((m₂ : ZMod (2 ^ k))⁻¹) * ψ (m₁ : ZMod (2 ^ k)) := by
        intro ψ
        have h1 : ψ (m₂ : ZMod (2 ^ k)) * ψ ((m₂ : ZMod (2 ^ k))⁻¹) = 1 := by
          rw [← map_mul, ZMod.coe_mul_inv_eq_one m₂ (Nat.Coprime.pow_right k (Nat.coprime_two_right.2 hm2_odd)), map_one]
        have hnorm : ‖ψ (m₂ : ZMod (2 ^ k))‖ = 1 := by
          have hle := DirichletCharacter.norm_le_one ψ (m₂ : ZMod (2 ^ k))
          have hle' := DirichletCharacter.norm_le_one ψ ((m₂ : ZMod (2 ^ k))⁻¹)
          have hmul : ‖ψ (m₂ : ZMod (2 ^ k))‖ * ‖ψ ((m₂ : ZMod (2 ^ k))⁻¹)‖ = 1 := by rw [← norm_mul, h1, norm_one]
          nlinarith [norm_nonneg (ψ (m₂ : ZMod (2 ^ k))), norm_nonneg (ψ ((m₂ : ZMod (2 ^ k))⁻¹))]
        have hcs : ψ (m₂ : ZMod (2 ^ k)) * starRingEnd ℂ (ψ (m₂ : ZMod (2 ^ k))) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
        have hne : ψ (m₂ : ZMod (2 ^ k)) ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; norm_num at h1
        rw [mul_left_cancel₀ hne (hcs.trans h1.symm), mul_comm]
      simp_rw [hconj]
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (m₁ : ZMod (2 ^ k))]
      have heq : (m₂ : ZMod (2 ^ k)) = (m₁ : ZMod (2 ^ k)) ↔ m₁ % 2 ^ k = m₂ % 2 ^ k := by
        rw [ZMod.natCast_eq_natCast_iff', eq_comm]
      by_cases h : m₁ % 2 ^ k = m₂ % 2 ^ k
      · rw [if_pos (heq.2 h), if_pos h]
      · rw [if_neg (fun h' => h (heq.1 h')), if_neg h]
    have hRHS : ((Nat.totient (2 ^ k) : ℕ) : ℝ) * ∑ c ∈ range (2 ^ k),
          ‖∑ m ∈ S_odd.filter (fun m => m % 2 ^ k = c), a m‖ ^ 2 =
        (((Nat.totient (2 ^ k) : ℕ) : ℂ) * ∑ m₁ ∈ S_odd, ∑ m₂ ∈ S_odd,
          if m₁ % 2 ^ k = m₂ % 2 ^ k then a m₁ * starRingEnd ℂ (a m₂) else 0).re := by
      have hper : ∀ c ∈ range (2 ^ k),
          ‖∑ m ∈ S_odd.filter (fun m => m % 2 ^ k = c), a m‖ ^ 2 =
            (∑ m₁ ∈ S_odd.filter (fun m => m % 2 ^ k = c),
              ∑ m₂ ∈ S_odd.filter (fun m => m % 2 ^ k = c), a m₁ * starRingEnd ℂ (a m₂)).re := by
        intro c _
        rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
        congr 1; rw [map_sum, sum_mul]; apply sum_congr rfl; intro m₁ _; rw [mul_sum]
      rw [sum_congr rfl hper, ← Complex.re_sum]
      have hmul_re : ∀ z : ℂ, ((Nat.totient (2 ^ k) : ℕ) : ℝ) * z.re = (((Nat.totient (2 ^ k) : ℕ) : ℂ) * z).re := fun z => by simp
      rw [hmul_re]; congr 2
      have hmaps : ∀ m ∈ S_odd, m % 2 ^ k ∈ range (2 ^ k) := fun m _ => mem_range.2 (Nat.mod_lt m (by positivity))
      rw [← sum_fiberwise_of_maps_to hmaps]
      apply sum_congr rfl; intro c _
      apply sum_congr rfl; intro m₁ hm₁
      rw [sum_filter]
      apply sum_congr rfl; intro m₂ _
      rw [(mem_filter.1 hm₁).2]; simp [eq_comm]
    rw [hLHS, hRHS]
    congr 1
    rw [mul_sum]; apply sum_congr rfl; intro m₁ hm₁
    rw [mul_sum]; apply sum_congr rfl; intro m₂ hm₂
    rw [horth_m m₁ hm₁ m₂ hm₂]
    split_ifs <;> ring
  rw [hexp]
  -- Each residue class `c mod 2^k` in `Ioc A (2*A)` has `≤ A / 2^k + 1` elements, so Cauchy–Schwarz gives:
  have hclass_card : ∀ c ∈ range (2 ^ k),
      ((S_odd.filter (fun m => m % 2 ^ k = c)).card : ℝ) ≤ (A : ℝ) / (2 : ℝ) ^ k + 1 := by
    intro c _
    set Fc := S_odd.filter (fun m => m % 2 ^ k = c)
    have hinj : Set.InjOn (fun m => (m - (A + 1)) / 2 ^ k) Fc := by
      intro m₁ hm₁ m₂ hm₂ hdiv
      have h1 : A < m₁ := (mem_Ioc.1 (mem_filter.1 (mem_filter.1 hm₁).1).1).1
      have h2 : A < m₂ := (mem_Ioc.1 (mem_filter.1 (mem_filter.1 hm₂).1).1).1
      have hmod : m₁ % 2 ^ k = m₂ % 2 ^ k := (mem_filter.1 hm₁).2.trans (mem_filter.1 hm₂).2.symm
      have hsub_mod : (m₁ - (A + 1)) % 2 ^ k = (m₂ - (A + 1)) % 2 ^ k := by
        haveI : NeZero (2 ^ k) := ⟨by positivity⟩
        rw [← ZMod.natCast_eq_natCast_iff']
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        congr 1; exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 hmod
      have heq_sub : m₁ - (A + 1) = m₂ - (A + 1) := by
        dsimp only at hdiv
        rw [← Nat.mod_add_div (m₁ - (A + 1)) (2 ^ k), ← Nat.mod_add_div (m₂ - (A + 1)) (2 ^ k), hsub_mod, hdiv]
      omega
    have hsub : Fc.image (fun m => (m - (A + 1)) / 2 ^ k) ⊆ range (A / 2 ^ k + 1) := by
      intro q hq; obtain ⟨m, hm, rfl⟩ := mem_image.1 hq
      have hm2 : m ≤ 2 * A := (mem_Ioc.1 (mem_filter.1 (mem_filter.1 hm).1).1).2
      rw [mem_range]
      have : (m - (A + 1)) / 2 ^ k ≤ A / 2 ^ k := Nat.div_le_div_right (by omega)
      omega
    have hcard_nat : Fc.card ≤ A / 2 ^ k + 1 := by
      calc Fc.card = (Fc.image (fun m => (m - (A + 1)) / 2 ^ k)).card := (card_image_of_injOn hinj).symm
        _ ≤ (range (A / 2 ^ k + 1)).card := card_le_card hsub
        _ = A / 2 ^ k + 1 := card_range _
    have h1 : (Fc.card : ℝ) ≤ ((A / 2 ^ k : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
    have h2 : ((A / 2 ^ k : ℕ) : ℝ) ≤ (A : ℝ) / (2 : ℝ) ^ k := by
      have := Nat.cast_div_le (α := ℝ) (m := A) (n := 2 ^ k); push_cast at this; exact this
    linarith
  have hCS_c : ∀ c ∈ range (2 ^ k),
      ‖∑ m ∈ S_odd.filter (fun m => m % 2 ^ k = c), a m‖ ^ 2 ≤
        ((A : ℝ) / (2 : ℝ) ^ k + 1) * ∑ m ∈ S_odd.filter (fun m => m % 2 ^ k = c), ‖a m‖ ^ 2 := by
    intro c hc
    set Fc := S_odd.filter (fun m => m % 2 ^ k = c)
    have h1 : ‖∑ m ∈ Fc, a m‖ ^ 2 ≤ (∑ m ∈ Fc, ‖a m‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have h2 := sum_mul_sq_le_sq_mul_sq Fc (fun _ => (1 : ℝ)) (fun m => ‖a m‖)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h2
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (hclass_card c hc) (sum_nonneg fun _ _ => sq_nonneg _)))
  have htot_le : ((Nat.totient (2 ^ k) : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.totient_le (2 ^ k)
  have hmaps : ∀ m ∈ S_odd, m % 2 ^ k ∈ range (2 ^ k) := fun m _ => mem_range.2 (Nat.mod_lt m (by positivity))
  calc ((Nat.totient (2 ^ k) : ℕ) : ℝ) * ∑ c ∈ range (2 ^ k), ‖∑ m ∈ S_odd.filter (fun m => m % 2 ^ k = c), a m‖ ^ 2
      ≤ (2 : ℝ) ^ k * ∑ c ∈ range (2 ^ k), (((A : ℝ) / (2 : ℝ) ^ k + 1) *
          ∑ m ∈ S_odd.filter (fun m => m % 2 ^ k = c), ‖a m‖ ^ 2) :=
        mul_le_mul htot_le (sum_le_sum hCS_c) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = ((2 : ℝ) ^ k * ((A : ℝ) / (2 : ℝ) ^ k + 1)) *
          ∑ c ∈ range (2 ^ k), ∑ m ∈ S_odd.filter (fun m => m % 2 ^ k = c), ‖a m‖ ^ 2 := by rw [← mul_sum]; ring
    _ = ((A : ℝ) + (2 : ℝ) ^ k) * ∑ m ∈ S_odd, ‖a m‖ ^ 2 := by
        rw [sum_fiberwise_of_maps_to hmaps]; congr 1; field_simp
    _ ≤ ((A : ℝ) + (2 : ℝ) ^ k) * ∑ m ∈ Ioc A (2 * A), ‖a m‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _) (by positivity)

/-! ## Part 5: The three conductor bounds for `Fhat` of `F w = Hbot n t w * eC (c₁ * w / 2^e)` -/

set_option maxHeartbeats 800000 in
/-- Case 1: If `t < e`, `c₁` is odd, and `χ.conductor ∣ 2^t`, then `Fhat e F χ = 0`. -/
theorem Fhat_zero_of_e_gt_t {n t e : ℕ} {c₁ : ℤ} (ht1 : 1 ≤ t) (hte : t < e)
    (hc₁ : Odd c₁) (χ : DirichletCharacter ℂ (2 ^ e)) (hcond : χ.conductor ∣ 2 ^ t) :
    Fhat e (fun w => ((Hbot n t w : ℤ) : ℂ) * eC ((c₁ : ℝ) * w / 2 ^ e)) χ = 0 := by
  -- Shifting `w ↦ (w + 2^(e - 1)) % 2^e` preserves `w % 2^t` and `χ w`, and negates `eC (c₁ * w / 2^e)`!
  unfold Fhat
  suffices hsum : ∑ w ∈ (range (2 ^ e)).filter Odd,
      (((Hbot n t w : ℤ) : ℂ) * eC ((c₁ : ℝ) * w / 2 ^ e)) * starRingEnd ℂ (χ (w : ZMod (2 ^ e))) = 0 by
    rw [hsum, mul_zero]
  set f : ℕ → ℂ := fun w => (((Hbot n t w : ℤ) : ℂ) * eC ((c₁ : ℝ) * w / 2 ^ e)) * starRingEnd ℂ (χ (w : ZMod (2 ^ e)))
  -- Involution `σ w = (w + 2^(e - 1)) % 2^e` satisfies `f (σ w) = - f w`!
  have hshift : ∀ w ∈ (range (2 ^ e)).filter Odd, f ((w + 2 ^ (e - 1)) % 2 ^ e) = - f w := by
    intro w hw
    have hw_odd : Odd w := (mem_filter.1 hw).2
    have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ', show e - 1 + 1 = e by omega]
    have h2t_dvd : 2 ^ t ∣ 2 ^ (e - 1) := Nat.pow_dvd_pow 2 (by omega)
    have h2t_dvd_e : 2 ^ t ∣ 2 ^ e := Nat.pow_dvd_pow 2 (by omega)
    have hmod_t : ((w + 2 ^ (e - 1)) % 2 ^ e) % 2 ^ t = w % 2 ^ t := by
      rw [Nat.mod_mod_of_dvd _ h2t_dvd_e]
      obtain ⟨m, hm⟩ := h2t_dvd
      rw [hm, Nat.add_mul_mod_self_left]
    have hHbot : Hbot n t ((w + 2 ^ (e - 1)) % 2 ^ e) = Hbot n t w := by unfold Hbot; rw [hmod_t]
    have hχ : χ (((w + 2 ^ (e - 1)) % 2 ^ e : ℕ) : ZMod (2 ^ e)) = χ (w : ZMod (2 ^ e)) := by
      haveI : NeZero (2 ^ e) := ⟨by positivity⟩
      have hdvd_te : 2 ^ t ∣ 2 ^ e := h2t_dvd_e
      have hfac := χ.factorsThrough_conductor
      have hχ_eq : χ = DirichletCharacter.changeLevel hdvd_te (DirichletCharacter.changeLevel hcond χ.primitiveCharacter) := by
        rw [← DirichletCharacter.changeLevel_trans, DirichletCharacter.changeLevel_primitiveCharacter]
      have hw_odd' : Odd ((w + 2 ^ (e - 1)) % 2 ^ e) := by
        have h2d : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
        have h2d' : 2 ∣ 2 ^ (e - 1) := dvd_pow_self 2 (by omega)
        rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ h2d]
        obtain ⟨m, hm⟩ := h2d'; rw [hm, Nat.add_mul_mod_self_left, ← Nat.odd_iff]; exact hw_odd
      have hcop1 : Nat.Coprime ((w + 2 ^ (e - 1)) % 2 ^ e) (2 ^ e) :=
        Nat.Coprime.pow_right e (Nat.coprime_two_right.2 hw_odd')
      have hcop2 : Nat.Coprime w (2 ^ e) :=
        Nat.Coprime.pow_right e (Nat.coprime_two_right.2 hw_odd)
      rw [hχ_eq, changeLevel_natCast hdvd_te _ hcop1, changeLevel_natCast hdvd_te _ hcop2]
      congr 1
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 hmod_t
    have heC : eC ((c₁ : ℝ) * (((w + 2 ^ (e - 1)) % 2 ^ e : ℕ) : ℝ) / 2 ^ e) =
        - eC ((c₁ : ℝ) * w / 2 ^ e) := by
      have hmod_e : ∃ q : ℕ, w + 2 ^ (e - 1) = (w + 2 ^ (e - 1)) % 2 ^ e + 2 ^ e * q :=
        ⟨(w + 2 ^ (e - 1)) / 2 ^ e, (Nat.mod_add_div _ _).symm⟩
      obtain ⟨q, hq⟩ := hmod_e
      have harg : (c₁ : ℝ) * (((w + 2 ^ (e - 1)) % 2 ^ e : ℕ) : ℝ) / 2 ^ e =
          (c₁ : ℝ) * w / 2 ^ e + (c₁ : ℝ) * (1 / 2) + (((-(c₁ * (q : ℤ)) : ℤ) : ℝ)) := by
        have hqR : (((w + 2 ^ (e - 1)) % 2 ^ e : ℕ) : ℝ) = (w : ℝ) + (2 : ℝ) ^ (e - 1) - (2 : ℝ) ^ e * (q : ℝ) := by
          have : ((w + 2 ^ (e - 1) : ℕ) : ℝ) = (((w + 2 ^ (e - 1)) % 2 ^ e : ℕ) : ℝ) + (2 : ℝ) ^ e * (q : ℝ) := by
            exact_mod_cast hq
          push_cast at this; linarith
        have h2eR : (2 : ℝ) ^ e = 2 * (2 : ℝ) ^ (e - 1) := by rw [← pow_succ', show e - 1 + 1 = e by omega]
        rw [hqR, h2eR]; push_cast; field_simp; ring
      rw [harg, eC_add, eC_add, ClassicalIneq.eC_intCast, mul_one]
      have hc1_half : eC ((c₁ : ℝ) * (1 / 2)) = -1 := by
        obtain ⟨m, hm⟩ := hc₁
        rw [hm]; push_cast
        have : ((2 * (m : ℝ) + 1) * (1 / 2)) = (m : ℝ) + 1 / 2 := by ring
        rw [this, eC_add, ClassicalIneq.eC_intCast, one_mul, eC_half]
      rw [hc1_half]; ring
    simp only [f, hHbot, hχ, heC]; ring
  have hbij : ∑ w ∈ (range (2 ^ e)).filter Odd, f w =
      ∑ w ∈ (range (2 ^ e)).filter Odd, f ((w + 2 ^ (e - 1)) % 2 ^ e) := by
    refine sum_bij (fun w _ => (w + 2 ^ (e - 1)) % 2 ^ e) ?_ ?_ ?_ ?_
    · intro w hw
      have hw_odd : Odd w := (mem_filter.1 hw).2
      have h2d : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
      have h2d' : 2 ∣ 2 ^ (e - 1) := dvd_pow_self 2 (by omega)
      refine mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (by positivity)), ?_⟩
      rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ h2d]
      obtain ⟨m, hm⟩ := h2d'; rw [hm, Nat.add_mul_mod_self_left, ← Nat.odd_iff]; exact hw_odd
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 : w₁ < 2 ^ e := mem_range.1 (mem_filter.1 hw₁).1
      have h2 : w₂ < 2 ^ e := mem_range.1 (mem_filter.1 hw₂).1
      have hmod : w₁ % 2 ^ e = w₂ % 2 ^ e := Nat.ModEq.add_right_cancel' (2 ^ (e - 1)) heq
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; exact hmod
    · intro u hu
      have hu_lt : u < 2 ^ e := mem_range.1 (mem_filter.1 hu).1
      have hu_odd : Odd u := (mem_filter.1 hu).2
      have h2d : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
      have h2d' : 2 ∣ 2 ^ (e - 1) := dvd_pow_self 2 (by omega)
      refine ⟨(u + 2 ^ (e - 1)) % 2 ^ e, mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (by positivity)), ?_⟩, ?_⟩
      · rw [Nat.odd_iff, Nat.mod_mod_of_dvd _ h2d]
        obtain ⟨m, hm⟩ := h2d'; rw [hm, Nat.add_mul_mod_self_left, ← Nat.odd_iff]; exact hu_odd
      · rw [Nat.mod_add_mod, add_assoc, show 2 ^ (e - 1) + 2 ^ (e - 1) = 2 ^ e by
              rw [← two_mul, ← pow_succ', show e - 1 + 1 = e by omega],
            Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
    · intro w hw
      have hw_lt : w < 2 ^ e := mem_range.1 (mem_filter.1 hw).1
      congr 1; symm
      rw [Nat.mod_add_mod, add_assoc, show 2 ^ (e - 1) + 2 ^ (e - 1) = 2 ^ e by
            rw [← two_mul, ← pow_succ', show e - 1 + 1 = e by omega],
          Nat.add_mod_right, Nat.mod_eq_of_lt hw_lt]
  have hneg : ∑ w ∈ (range (2 ^ e)).filter Odd, f w = - ∑ w ∈ (range (2 ^ e)).filter Odd, f w := by
    calc ∑ w ∈ (range (2 ^ e)).filter Odd, f w
        = ∑ w ∈ (range (2 ^ e)).filter Odd, f ((w + 2 ^ (e - 1)) % 2 ^ e) := hbij
      _ = ∑ w ∈ (range (2 ^ e)).filter Odd, (- f w) := sum_congr rfl hshift
      _ = - ∑ w ∈ (range (2 ^ e)).filter Odd, f w := Finset.sum_neg_distrib f
  have h2z : (2 : ℂ) * ∑ w ∈ (range (2 ^ e)).filter Odd, f w = 0 := by linear_combination hneg
  exact (mul_eq_zero.1 h2z).resolve_left (by norm_num)

/-- Case 2: If `e = t` and `χ.conductor ∣ 2^k` (`k ≤ t`), then
`‖Fhat t F χ‖ ≤ 2^((k + 2)/2) * (3 / 4)^(Tj n L 0 (t - 1) / 3)`. -/
theorem Fhat_bound_small_k {n L t k : ℕ} {c₁ : ℤ} (ht1 : 1 ≤ t) (htL : t ≤ L) (hkt : k ≤ t)
    (χ : DirichletCharacter ℂ (2 ^ t)) (hcond : χ.conductor ∣ 2 ^ k) :
    ‖Fhat t (fun w => ((Hbot n t w : ℤ) : ℂ) * eC ((c₁ : ℝ) * w / 2 ^ t)) χ‖ ≤
      (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3) := by
  -- Expand `g(w) = 1_odd(w) * conj(χ w)` (periodic mod `q = 2^(max k 1)`) in additive characters mod `q`
  set q := 2 ^ max k 1
  have hq1 : 1 ≤ q := Nat.one_le_pow _ _ (by norm_num)
  have hqt : q ∣ 2 ^ t := Nat.pow_dvd_pow 2 (max_le hkt ht1)
  haveI : NeZero (2 ^ t) := ⟨by positivity⟩
  haveI : NeZero q := ⟨by positivity⟩
  set ψ : DirichletCharacter ℂ q :=
    DirichletCharacter.changeLevel (Nat.pow_dvd_pow 2 (le_max_left k 1))
      (DirichletCharacter.changeLevel hcond χ.primitiveCharacter)
  set g : ℕ → ℂ := fun w => if Odd w then starRingEnd ℂ (ψ (w : ZMod q)) else 0
  have hg_per : ∀ w, g w = g (w % q) := by
    intro w
    have h2q : 2 ∣ q := dvd_pow_self 2 (by positivity)
    have hodd_iff : Odd w ↔ Odd (w % q) := by rw [Nat.odd_iff, Nat.odd_iff, Nat.mod_mod_of_dvd w h2q]
    simp only [g]
    by_cases hw : Odd w
    · rw [if_pos hw, if_pos (hodd_iff.1 hw)]; congr 2; exact (ZMod.natCast_mod w q).symm
    · rw [if_neg hw, if_neg (fun h => hw (hodd_iff.2 h))]
  have hg_eq_χ : ∀ w ∈ (range (2 ^ t)).filter Odd,
      starRingEnd ℂ (χ (w : ZMod (2 ^ t))) = g w := by
    intro w hw
    have hw_odd : Odd w := (mem_filter.1 hw).2
    simp only [g, if_pos hw_odd]; congr 1
    have hχ_eq : χ = DirichletCharacter.changeLevel hqt ψ := by
      simp only [ψ, ← DirichletCharacter.changeLevel_trans, DirichletCharacter.changeLevel_primitiveCharacter]
    have hcop : Nat.Coprime w (2 ^ t) := Nat.Coprime.pow_right t (Nat.coprime_two_right.2 hw_odd)
    rw [hχ_eq, changeLevel_natCast hqt ψ hcop]
  -- Discrete Fourier inversion for `g` on `range q`: `g w = (1/q) * ∑_{h < q} ghat h * eC (h * w / q)`
  set ghat : ℕ → ℂ := fun h => ∑ u ∈ range q, g u * eC (-((h : ℝ) * u / q))
  have hinv : ∀ w : ℕ, g w = (1 / (q : ℂ)) * ∑ h ∈ range q, ghat h * eC ((h : ℝ) * w / q) := by
    intro w
    rw [hg_per w]
    have hw_eC : ∀ h : ℕ, eC ((h : ℝ) * (w : ℝ) / (q : ℝ)) = eC ((h : ℝ) * ((w % q : ℕ) : ℝ) / (q : ℝ)) := by
      intro h
      have hdiv : (w : ℝ) = ((w % q : ℕ) : ℝ) + (q : ℝ) * ((w / q : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mod_add_div w q).symm
      have harg : (h : ℝ) * (w : ℝ) / (q : ℝ) = (h : ℝ) * ((w % q : ℕ) : ℝ) / (q : ℝ) + ((h * (w / q) : ℕ) : ℝ) := by
        have hqne : (q : ℝ) ≠ 0 := by positivity
        rw [hdiv, Nat.cast_mul]; field_simp
      rw [harg, eC_add, eC_nat, mul_one]
    simp_rw [hw_eC]
    simp only [ghat, sum_mul]
    rw [sum_comm]
    have hinner : ∀ u ∈ range q,
        ∑ h ∈ range q, g u * eC (-((h : ℝ) * (u : ℝ) / (q : ℝ))) * eC ((h : ℝ) * ((w % q : ℕ) : ℝ) / (q : ℝ)) =
          if u = w % q then (q : ℂ) * g u else 0 := by
      intro u hu
      have h1 : ∀ h ∈ range q, g u * eC (-((h : ℝ) * (u : ℝ) / (q : ℝ))) * eC ((h : ℝ) * ((w % q : ℕ) : ℝ) / (q : ℝ)) =
          g u * ee ((h : ℝ) * ((((w % q : ℕ) : ℤ) - (u : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by
        intro h _; rw [mul_assoc, ← eC_add]
        refine congrArg (g u * ·) ?_
        change eC _ = eC _
        congr 1; rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; ring
      rw [sum_congr rfl h1, ← mul_sum]
      have hu_lt : u < q := mem_range.1 hu
      have hw_lt : w % q < q := Nat.mod_lt w (by positivity)
      rw [UstarTools.orth_range (by omega : 0 < q) hu_lt hw_lt]
      by_cases huw : u = w % q
      · rw [if_pos huw, if_pos huw]; ring
      · rw [if_neg huw, if_neg huw, mul_zero]
    rw [sum_congr rfl hinner, sum_ite_eq' _ (w % q), if_pos (mem_range.2 (Nat.mod_lt w (by positivity)))]
    have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    field_simp
  -- Plug Fourier inversion of `g` into `Fhat`
  have hFhat_eq : Fhat t (fun w => ((Hbot n t w : ℤ) : ℂ) * eC ((c₁ : ℝ) * w / 2 ^ t)) χ =
      (2 / (2 : ℂ) ^ t) * ((1 / (q : ℂ)) * ∑ h ∈ range q, ghat h *
        ∑ w ∈ range (2 ^ t), ((Hbot n t w : ℤ) : ℂ) * eC (((c₁ : ℝ) / 2 ^ t + (h : ℝ) / q) * w)) := by
    unfold Fhat
    have h2t : (1 / (2 : ℂ) ^ (t - 1)) = 2 / (2 : ℂ) ^ t := by
      have : (2 : ℂ) ^ t = 2 * (2 : ℂ) ^ (t - 1) := by rw [← pow_succ', show t - 1 + 1 = t by omega]
      rw [this]; field_simp
    rw [h2t]; refine congrArg ((2 / (2 : ℂ) ^ t) * ·) ?_
    have h1 : ∑ w ∈ (range (2 ^ t)).filter Odd,
          (((Hbot n t w : ℤ) : ℂ) * eC ((c₁ : ℝ) * w / 2 ^ t)) * starRingEnd ℂ (χ (w : ZMod (2 ^ t))) =
        ∑ w ∈ range (2 ^ t), (((Hbot n t w : ℤ) : ℂ) * eC ((c₁ : ℝ) * w / 2 ^ t)) * g w := by
      rw [sum_filter]; apply sum_congr rfl; intro w hw
      by_cases hodd : Odd w
      · rw [if_pos hodd, hg_eq_χ w (mem_filter.2 ⟨hw, hodd⟩)]
      · rw [if_neg hodd]; simp [g, hodd]
    rw [h1]
    have h2 : ∑ w ∈ range (2 ^ t), (((Hbot n t w : ℤ) : ℂ) * eC ((c₁ : ℝ) * w / 2 ^ t)) * g w =
        (1 / (q : ℂ)) * ∑ w ∈ range (2 ^ t),
          (∑ h ∈ range q, ghat h * eC ((h : ℝ) * w / q)) * (((Hbot n t w : ℤ) : ℂ) * eC ((c₁ : ℝ) * w / 2 ^ t)) := by
      rw [mul_sum]; apply sum_congr rfl; intro w _; rw [hinv w]; ring
    rw [h2]
    refine congrArg ((1 / (q : ℂ)) * ·) ?_
    simp_rw [sum_mul]; rw [sum_comm]
    apply sum_congr rfl; intro h _; rw [mul_sum]
    apply sum_congr rfl; intro w _
    have he : eC ((h : ℝ) * w / q) * eC ((c₁ : ℝ) * w / 2 ^ t) =
        eC (((c₁ : ℝ) / 2 ^ t + (h : ℝ) / q) * w) := by rw [← eC_add]; congr 1; ring
    calc ghat h * eC ((h : ℝ) * w / q) * (((Hbot n t w : ℤ) : ℂ) * eC ((c₁ : ℝ) * w / 2 ^ t))
        = ghat h * (((Hbot n t w : ℤ) : ℂ) * (eC ((h : ℝ) * w / q) * eC ((c₁ : ℝ) * w / 2 ^ t))) := by ring
      _ = _ := by rw [he]
  rw [hFhat_eq]
  -- Bound `∑_{h < q} ‖ghat h‖ ≤ q * √(q / 2)` by Cauchy–Schwarz + Parseval (`‖g‖₂² = q / 2`)
  have hghat_sum : ∑ h ∈ range q, ‖ghat h‖ ≤ (q : ℝ) * Real.sqrt (q : ℝ) := by
    have hCS := sum_mul_sq_le_sq_mul_sq (range q) (fun _ => (1 : ℝ)) (fun h => ‖ghat h‖)
    simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hCS
    have hPars : ∑ h ∈ range q, ‖ghat h‖ ^ 2 ≤ ((q : ℝ)) ^ 2 :=
      parseval_range_le hq1 g (fun u _ => by
        simp only [g]; split_ifs
        · rw [RCLike.norm_conj]; exact DirichletCharacter.norm_le_one ψ _
        · simp)
    have hsq : (∑ h ∈ range q, ‖ghat h‖) ^ 2 ≤ ((q : ℝ) * Real.sqrt (q : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
      calc (∑ h ∈ range q, ‖ghat h‖) ^ 2 ≤ (q : ℝ) * ∑ h ∈ range q, ‖ghat h‖ ^ 2 := hCS
        _ ≤ (q : ℝ) * ((q : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hPars (Nat.cast_nonneg q)
        _ = (q : ℝ) ^ 2 * (q : ℝ) := by ring
    nlinarith [sum_nonneg (s := range q) (f := fun h => ‖ghat h‖) fun _ _ => norm_nonneg _,
               show (0 : ℝ) ≤ (q : ℝ) * Real.sqrt (q : ℝ) by positivity]
  have hsqrt_q : 2 * Real.sqrt (q : ℝ) ≤ (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) := by
    have hq_le : (q : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      simp only [q]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) (max_le (by omega) (by omega))
    have h1 : Real.sqrt (q : ℝ) ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
      calc Real.sqrt (q : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ (k + 1)) := Real.sqrt_le_sqrt hq_le
        _ = (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    calc 2 * Real.sqrt (q : ℝ) ≤ 2 * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (2 : ℝ) ^ (1 + ((k + 1 : ℕ) : ℝ) / 2) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
      _ = (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) := by
          congr 1; push_cast; ring
  have hinner_bd : ∀ h ∈ range q,
      ‖∑ w ∈ range (2 ^ t), ((Hbot n t w : ℤ) : ℂ) * eC (((c₁ : ℝ) / 2 ^ t + (h : ℝ) / q) * w)‖ ≤
        (2 : ℝ) ^ t * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3) :=
    fun h _ => Hbot_add_contract htL ((c₁ : ℝ) / 2 ^ t + (h : ℝ) / q)
  rw [norm_mul, norm_mul, norm_div, norm_div, Complex.norm_ofNat, norm_one,
      norm_pow, Complex.norm_ofNat, Complex.norm_natCast]
  have hsum_bd : ‖∑ h ∈ range q, ghat h *
      ∑ w ∈ range (2 ^ t), ((Hbot n t w : ℤ) : ℂ) * eC (((c₁ : ℝ) / 2 ^ t + (h : ℝ) / q) * w)‖ ≤
      ((q : ℝ) * Real.sqrt (q : ℝ)) * ((2 : ℝ) ^ t * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3)) := by
    calc ‖∑ h ∈ range q, ghat h *
            ∑ w ∈ range (2 ^ t), ((Hbot n t w : ℤ) : ℂ) * eC (((c₁ : ℝ) / 2 ^ t + (h : ℝ) / q) * w)‖
        ≤ ∑ h ∈ range q, ‖ghat h‖ *
            ‖∑ w ∈ range (2 ^ t), ((Hbot n t w : ℤ) : ℂ) * eC (((c₁ : ℝ) / 2 ^ t + (h : ℝ) / q) * w)‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_); rw [norm_mul]
      _ ≤ ∑ h ∈ range q, ‖ghat h‖ * ((2 : ℝ) ^ t * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3)) :=
          sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hinner_bd h hh) (norm_nonneg _)
      _ = (∑ h ∈ range q, ‖ghat h‖) * ((2 : ℝ) ^ t * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3)) := (sum_mul _ _ _).symm
      _ ≤ ((q : ℝ) * Real.sqrt (q : ℝ)) * ((2 : ℝ) ^ t * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3)) :=
          mul_le_mul_of_nonneg_right hghat_sum (by positivity)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by positivity)
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  calc (2 / (2 : ℝ) ^ t) * ((1 / (q : ℝ)) * ‖∑ h ∈ range q, ghat h *
          ∑ w ∈ range (2 ^ t), ((Hbot n t w : ℤ) : ℂ) * eC (((c₁ : ℝ) / 2 ^ t + (h : ℝ) / q) * w)‖)
      ≤ (2 / (2 : ℝ) ^ t) * ((1 / (q : ℝ)) * (((q : ℝ) * Real.sqrt (q : ℝ)) * ((2 : ℝ) ^ t * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_bd (by positivity)) (by positivity)
    _ = (2 * Real.sqrt (q : ℝ)) * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3) := by field_simp
    _ ≤ (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ) / 2) * (3 / 4 : ℝ) ^ (Tj n L 0 ((t : ℝ) - 1) / 3) :=
        mul_le_mul_of_nonneg_right hsqrt_q (by positivity)


/-! ## Part 6: Case 3 (`3 ≤ k ≤ min e (2*t)`, `χ.conductor = 2^k`) via `lemma_wg15_Q` -/

/-- If `χ : DirichletCharacter ℂ (2^e)` has `χ.conductor = 2^k` (`3 ≤ k ≤ e`), then its
primitive character `χ₀` at level `2^k` satisfies `χ₀ (1 + 2^(k - 1)) ≠ 1` and
`χ w = χ₀ w` for all odd `w`. -/
private lemma primitive_at_two_pow {e k : ℕ} (hk3 : 3 ≤ k) (hke : k ≤ e)
    (χ : DirichletCharacter ℂ (2 ^ e)) (hcond : χ.conductor = 2 ^ k) :
    ∃ χ₀ : DirichletCharacter ℂ (2 ^ k),
      χ₀ ((1 + 2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) ≠ 1 ∧
      ∀ w : ℕ, Odd w → χ (w : ZMod (2 ^ e)) = χ₀ (w : ZMod (2 ^ k)) := by
  haveI : NeZero (2 ^ e) := ⟨by positivity⟩
  haveI : NeZero (2 ^ k) := ⟨by positivity⟩
  haveI : NeZero (2 ^ (k - 1)) := ⟨by positivity⟩
  have hcond_dvd : χ.conductor ∣ 2 ^ k := by rw [hcond]
  have hke_dvd : 2 ^ k ∣ 2 ^ e := Nat.pow_dvd_pow 2 hke
  set χ₀ : DirichletCharacter ℂ (2 ^ k) := DirichletCharacter.changeLevel hcond_dvd χ.primitiveCharacter
  have hχ_eq : χ = DirichletCharacter.changeLevel hke_dvd χ₀ := by
    simp only [χ₀, ← DirichletCharacter.changeLevel_trans, DirichletCharacter.changeLevel_primitiveCharacter]
  refine ⟨χ₀, ?_, ?_⟩
  · intro h1
    -- Show `χ₀` factors through `2^(k - 1)` via `factorsThrough_iff_ker_unitsMap`
    have hdvd_km1 : 2 ^ (k - 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    have hfac0 : χ₀.FactorsThrough (2 ^ (k - 1)) := by
      rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hdvd_km1]
      intro u hu
      rw [MonoidHom.mem_ker] at hu ⊢
      have hcast_eq : ZMod.castHom hdvd_km1 (ZMod (2 ^ (k - 1))) (u : ZMod (2 ^ k)) = 1 := by
        have := congrArg Units.val hu
        simpa [ZMod.unitsMap_val] using this
      have hval_lt : (u : ZMod (2 ^ k)).val < 2 ^ k := ZMod.val_lt _
      have hmod1 : (u : ZMod (2 ^ k)).val % 2 ^ (k - 1) = 1 := by
        have h1lt : 1 < 2 ^ (k - 1) := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
        haveI : Fact (1 < 2 ^ (k - 1)) := ⟨h1lt⟩
        have hcast_nat : ((u : ZMod (2 ^ k)).val : ZMod (2 ^ (k - 1))) = 1 := by
          have := hcast_eq
          rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ k)), map_natCast] at this
          exact this
        have := congrArg ZMod.val hcast_nat
        rw [ZMod.val_natCast, ZMod.val_one] at this
        exact this
      have hpow2 : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
      have hval_cases : (u : ZMod (2 ^ k)).val = 1 ∨ (u : ZMod (2 ^ k)).val = 1 + 2 ^ (k - 1) := by
        have hdiv := Nat.mod_add_div (u : ZMod (2 ^ k)).val (2 ^ (k - 1))
        have hq_lt : (u : ZMod (2 ^ k)).val / 2 ^ (k - 1) < 2 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpow2]; exact hval_lt
        have hq01 : (u : ZMod (2 ^ k)).val / 2 ^ (k - 1) = 0 ∨ (u : ZMod (2 ^ k)).val / 2 ^ (k - 1) = 1 := by
          generalize (u : ZMod (2 ^ k)).val / 2 ^ (k - 1) = q at hq_lt
          omega
        rcases hq01 with hq | hq
        · left; rw [hq, mul_zero, add_zero, hmod1] at hdiv; exact hdiv.symm
        · right; rw [hq, mul_one, hmod1] at hdiv; exact hdiv.symm
      have hu_eq : (u : ZMod (2 ^ k)) = 1 ∨ (u : ZMod (2 ^ k)) = ((1 + 2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) := by
        rcases hval_cases with hv | hv
        · left; rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ k)), hv]; simp
        · right; rw [← ZMod.natCast_zmod_val (u : ZMod (2 ^ k)), hv]
      apply Units.ext
      change χ₀ (u : ZMod (2 ^ k)) = 1
      rcases hu_eq with heq | heq
      · rw [heq, map_one]
      · rw [heq, h1]
    -- Hence `χ` factors through `2^(k - 1)`, contradicting `χ.conductor = 2^k`
    rcases hfac0 with ⟨_, ψ, hψ⟩
    have hfacχ : χ.FactorsThrough (2 ^ (k - 1)) :=
      ⟨dvd_trans hdvd_km1 hke_dvd, ψ, by rw [hχ_eq, hψ, ← DirichletCharacter.changeLevel_trans]⟩
    have hdvd_cond : χ.conductor ∣ 2 ^ (k - 1) := DirichletCharacter.conductor_dvd_of_mem_conductorSet χ hfacχ
    rw [hcond] at hdvd_cond
    have hle : 2 ^ k ≤ 2 ^ (k - 1) := Nat.le_of_dvd (by positivity) hdvd_cond
    have hlt : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  · intro w hw
    have hcop : Nat.Coprime w (2 ^ e) := Nat.Coprime.pow_right e (Nat.coprime_two_right.2 hw)
    rw [hχ_eq, changeLevel_natCast hke_dvd χ₀ hcop]

/-- Case 3 (`3 ≤ k ≤ min e (2*t)`, `χ.conductor = 2^k`):
`‖Fhat e (fun w => Hbot n t w * eC (c₁ * w / 2^e)) χ‖ ≤ 2 * √2 * 2^(-(k / 2 : ℝ) / 2)`. -/
theorem Fhat_bound_large_k {n t e k : ℕ} {c₁ : ℤ} (ht1 : 1 ≤ t) (hte : t ≤ e)
    (hk3 : 3 ≤ k) (hke : k ≤ e) (hk2t : k ≤ 2 * t)
    (χ : DirichletCharacter ℂ (2 ^ e)) (hcond : χ.conductor = 2 ^ k) :
    ‖Fhat e (fun w => ((Hbot n t w : ℤ) : ℂ) * eC ((c₁ : ℝ) * w / 2 ^ e)) χ‖ ≤
      2 * Real.sqrt 2 * (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2) := by
  obtain ⟨χ₀, hprim, hχ_eq⟩ := primitive_at_two_pow hk3 hke χ hcond
  set j := (k + 1) / 2
  have hj1 : 1 ≤ j := by omega
  have hjt : j ≤ t := by omega
  obtain ⟨a, b, β, ha, hb, hcut⟩ := Hbot_cut_factorization n t e j c₁ hj1 hjt hte
  set H : ℕ → ℂ := fun u => ((Hbot n t u : ℤ) : ℂ) * eC ((c₁ : ℝ) * u / 2 ^ e)
  set ψ : ℕ → ℂ := fun z => eC ((c₁ : ℝ) * z / 2 ^ (e - t))
  have hψ : ∀ z, ‖ψ z‖ ≤ 1 := fun z => by simp [ψ, norm_eC]
  have hsum_eq :
      ∑ w ∈ (range (2 ^ e)).filter Odd,
        (((Hbot n t w : ℤ) : ℂ) * eC ((c₁ : ℝ) * w / 2 ^ e)) * starRingEnd ℂ (χ (w : ZMod (2 ^ e))) =
      ∑ w ∈ (range (2 ^ e)).filter Odd,
        (H (w % 2 ^ t) * ψ (w / 2 ^ t)) * starRingEnd ℂ (χ₀ (w : ZMod (2 ^ k))) := by
    apply sum_congr rfl; intro w hw
    have hw_odd : Odd w := (mem_filter.1 hw).2
    rw [hχ_eq w hw_odd]
    congr 1
    simp only [H, ψ]
    have hHbot : Hbot n t (w % 2 ^ t) = Hbot n t w := by unfold Hbot; rw [Nat.mod_mod]
    rw [hHbot, mul_assoc, ← eC_add]
    congr 2
    have hdiv : (w : ℝ) = ((w % 2 ^ t : ℕ) : ℝ) + (2 : ℝ) ^ t * ((w / 2 ^ t : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div w (2 ^ t)).symm
    have hpow : (2 : ℝ) ^ e = (2 : ℝ) ^ t * (2 : ℝ) ^ (e - t) := by
      rw [← pow_add, Nat.add_sub_cancel' hte]
    rw [hdiv, hpow]; field_simp
  have hwg := lemma_wg15_Q ht1 hte hk3 hke hk2t H ψ a b β ha hb hψ hcut χ₀ hprim
  unfold Fhat
  rw [hsum_eq, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_ofNat]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (e - 1) := by positivity
  calc (1 / (2 : ℝ) ^ (e - 1)) * ‖∑ w ∈ (range (2 ^ e)).filter Odd,
          (H (w % 2 ^ t) * ψ (w / 2 ^ t)) * starRingEnd ℂ (χ₀ (w : ZMod (2 ^ k)))‖
      ≤ (1 / (2 : ℝ) ^ (e - 1)) * (2 * Real.sqrt 2 * (2 : ℝ) ^ (e - 1) * (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hwg (by positivity)
    _ = 2 * Real.sqrt 2 * (2 : ℝ) ^ (-((k / 2 : ℕ) : ℝ) / 2) := by field_simp

end DigitSums.D8RowResidual9
