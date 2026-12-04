import Mathlib
import DigitSums.D2BrunUpper

/-!
# Paper D2, Section `sec:gem3a-level` — Core Lemmas for `thm:gem3a-level` (L014 Follow-Up)

Formalizes the foundational lemmas of `two_summands_elementary.tex` §`sec:gem3a-level`:
1. `eq:gem3a-fourier` (`E_beta_eq_fourier`, `abs_E_beta_le_gamma_sum`) &
   `eq:gem3a-integral` (`allOnesErr_eq_integral`, `abs_allOnesErr_le_integral`):
   Fourier expansion and integral representation of `allOnesErr L k q a`.
2. `lem:gem3a-gallagher` (`gallagher_sobolev`):
   Gallagher's Sobolev inequality `‖f y‖ ≤ δ⁻¹ ∫_J ‖f‖ + (1/2) ∫_J ‖f'‖`.
3. `lem:gem3a2-vdc` (`vdc_ineq`):
   Weyl–van der Corput inequality with step `K` and shift length `R`.
4. `lem:gem3a2-farey` (`farey_exceptional_count`, `farey_exceptional_interval_count`):
   Farey-fraction bound on odd residues `d mod 2^λ` without an odd `K ∈ [1, Q]` having
   `‖K d / 2^λ‖ < 2^σ / Q`.
5. `lem:gem3a2-pairing` (`binary_carry_isolation_pairing`):
   Binary carry-isolation pairing bound `(1 - 2^{-2r} ‖β‖²)^{K(h)}` for `B = 2r + 2`, `B ≤ ρ ≤ Λ`.
6. `lem:gem3a-anorm` (a) (`anorm_mul_le`):
   Submultiplicativity `‖g₁ g₂‖_ψ ≤ ‖g₁‖_0 ‖g₂‖_ψ` of the shifted discrete Fourier `L¹` norm.

All theorems are proved unconditionally with standard Mathlib axioms only.
-/

namespace DigitSums.D2Gem3aCore

open scoped BigOperators
open Complex Real Finset MeasureTheory

/-! ## Basic definitions: `distInt`, `ee`, `sBin`, `S_L`, `Γ_L`, `E_β` -/

/-- Distance from a real number to the nearest integer: `‖x‖ = |x - round x|`. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- Additive character `e(t) = exp(2π i t)`. -/
noncomputable def ee (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

/-- Sum of the lowest `M` binary digits of `n` (equals `s(n mod 2^M)`). -/
def sBinM (M n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range M, (n / 2 ^ i) % 2

/-- Exponential sum `S_L(β, φ) = ∑_{x < 2^L} e(β s(x) + φ x)`. -/
noncomputable def SL (L : ℕ) (β φ : ℝ) : ℂ :=
  ∑ x ∈ Finset.range (2 ^ L), ee (β * (s x : ℝ) + φ * (x : ℝ))

/-- Product of cosines `Γ_L(β; φ) = ∏_{i < L} |cos(π(β + 2^i φ))|`. -/
noncomputable def GammaL (L : ℕ) (β φ : ℝ) : ℝ :=
  ∏ i ∈ Finset.range L, |Real.cos (Real.pi * (β + (2 : ℝ) ^ i * φ))|

/-- Mod-`q` discrepancy `E_β(L, q, a) = ∑_{x < 2^L, x ≡ a (mod q)} e(β s(x)) - (1/q) S_L(β, 0)`. -/
noncomputable def Ebeta (L : ℕ) (β : ℝ) (q a : ℕ) : ℂ :=
  (∑ x ∈ (Finset.range (2 ^ L)).filter (fun x => x % q = a % q), ee (β * (s x : ℝ))) -
    ((q : ℂ)⁻¹ * SL L β 0)

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := abs_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := abs_sub_round x

lemma distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - (k : ℝ)| := by
  unfold distInt
  by_cases hk : round x = k
  · rw [hk]
  · have hne : round x - k ≠ 0 := sub_ne_zero.mpr hk
    have hge1 : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      have heq : (round x : ℝ) - (k : ℝ) = (x - (k : ℝ)) - (x - (round x : ℝ)) := by ring
      rw [heq]; linarith [abs_sub (x - (k : ℝ)) (x - (round x : ℝ))]
    linarith [abs_sub_round x]

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · have h := distInt_le_abs_sub_int (-x) (-(round x))
    rw [Int.cast_neg] at h
    have heq : -x - -(round x : ℝ) = -(x - (round x : ℝ)) := by ring
    rw [heq, abs_neg] at h; exact h
  · have h := distInt_le_abs_sub_int x (-(round (-x)))
    rw [Int.cast_neg] at h
    have heq : x - -(round (-x) : ℝ) = -(-x - (round (-x) : ℝ)) := by ring
    rw [heq, abs_neg] at h; exact h

lemma distInt_add_int (x : ℝ) (k : ℤ) : distInt (x + k) = distInt x := by
  unfold distInt
  rw [round_add_intCast, Int.cast_add]
  ring_nf

lemma norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  have heq : 2 * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

lemma ee_add (u v : ℝ) : ee (u + v) = ee u * ee v := by
  unfold ee; rw [Complex.ofReal_add, mul_add, Complex.exp_add]

lemma ee_zero : ee 0 = 1 := by unfold ee; simp

lemma ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  have heq : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [heq, Complex.exp_int_mul_two_pi_mul_I]

lemma ee_nat_mul_div_eq_one {q m : ℕ} (hq : 0 < q) (hdvd : q ∣ m) :
    ee ((m : ℝ) / (q : ℝ)) = 1 := by
  obtain ⟨c, rfl⟩ := hdvd
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdiv : ((q * c : ℕ) : ℝ) / (q : ℝ) = ((c : ℤ) : ℝ) := by
    push_cast; field_simp [hqR]
  rw [hdiv, ee_int]

lemma norm_one_add_ee (t : ℝ) : ‖(1 : ℂ) + ee t‖ = 2 * |Real.cos (Real.pi * t)| := by
  unfold ee
  have hfactor : (1 : ℂ) + Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) =
      Complex.exp (Real.pi * Complex.I * (t : ℂ)) *
        (Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) +
         Complex.exp (Real.pi * Complex.I * (t : ℂ))) := by
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
    have h0 : Real.pi * Complex.I * (t : ℂ) + -(Real.pi * Complex.I * (t : ℂ)) = 0 := by ring
    have h2 : Real.pi * Complex.I * (t : ℂ) + Real.pi * Complex.I * (t : ℂ) =
        2 * Real.pi * Complex.I * (t : ℂ) := by ring
    rw [h0, Complex.exp_zero, h2]
  rw [hfactor, norm_mul]
  have hunit : ‖Complex.exp (Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
    have heq : Real.pi * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hcos : Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) +
      Complex.exp (Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.cos (Real.pi * t) : ℝ) : ℂ) := by
    have h1 : Real.pi * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I, show -(((Real.pi * t : ℝ) : ℂ) * Complex.I) =
      ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  rw [hunit, one_mul, hcos, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma abs_cos_pi_eq_cos_pi_distInt (t : ℝ) :
    |Real.cos (Real.pi * t)| = Real.cos (Real.pi * distInt t) := by
  unfold distInt
  have h1 : Real.pi * t = Real.pi * (t - round t) + (round t : ℤ) * Real.pi := by ring
  rw [h1, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hle : |t - round t| ≤ 1 / 2 := abs_sub_round t
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi * |t - round t|) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by nlinarith [Real.pi_pos, abs_nonneg (t - round t)],
       by nlinarith [Real.pi_pos, hle]⟩
  cases abs_cases (t - (round t : ℝ)) with
  | inl hpos => rw [← hpos.1, abs_of_nonneg hcos_nonneg, abs_abs]
  | inr hneg =>
    have h3 : Real.pi * (t - round t) = -(Real.pi * |t - round t|) := by rw [hneg.1]; ring
    rw [h3, Real.cos_neg, abs_of_nonneg hcos_nonneg]

lemma norm_one_add_ee_le (t : ℝ) :
    ‖(1 : ℂ) + ee t‖ ≤ 2 * (1 - 2 * (distInt t) ^ 2) := by
  rw [norm_one_add_ee, abs_cos_pi_eq_cos_pi_distInt]
  set u := distInt t
  have hu0 : 0 ≤ u := distInt_nonneg t
  have hu_half : u ≤ 1 / 2 := distInt_le_half t
  have hsin : u ≤ Real.sin (Real.pi * u / 2) := by
    have h0 : 0 ≤ Real.pi * u / 2 := by nlinarith [Real.pi_pos]
    have h1 : Real.pi * u / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hjordan := Real.mul_le_sin h0 h1
    have hsimp : 2 / Real.pi * (Real.pi * u / 2) = u := by field_simp [Real.pi_pos.ne']
    rwa [hsimp] at hjordan
  have hdouble : 1 - Real.cos (Real.pi * u) = 2 * Real.sin (Real.pi * u / 2) ^ 2 := by
    have h := Real.cos_two_mul (Real.pi * u / 2)
    rw [show 2 * (Real.pi * u / 2) = Real.pi * u by ring] at h
    linarith [Real.sin_sq_add_cos_sq (Real.pi * u / 2)]
  nlinarith [sq_le_sq' (by linarith) hsin]

/-! ## Section 1: `eq:gem3a-fourier` & `eq:gem3a-integral` -/

/-- `S_L(β, φ) = ∏_{i < L} (1 + e(β + 2^i φ))`. -/
lemma SL_eq_prod (L : ℕ) (β φ : ℝ) :
    SL L β φ = ∏ i ∈ Finset.range L, (1 + ee (β + (2 : ℝ) ^ i * φ)) := by
  induction L generalizing φ with
  | zero => simp [SL, ee_zero, s]
  | succ m ih =>
    unfold SL
    rw [pow_succ', Finset.prod_range_succ']
    -- Split x ∈ range (2 * 2^m) into even (2*y) and odd (2*y + 1)
    have hsplit :
        (∑ x ∈ Finset.range (2 * 2 ^ m), ee (β * (s x : ℝ) + φ * (x : ℝ))) =
        (∑ y ∈ Finset.range (2 ^ m), ee (β * (s (2 * y) : ℝ) + φ * ((2 * y : ℕ) : ℝ))) +
        (∑ y ∈ Finset.range (2 ^ m), ee (β * (s (2 * y + 1) : ℝ) + φ * ((2 * y + 1 : ℕ) : ℝ))) := by
      have hbi :
          (∑ x ∈ Finset.range (2 * 2 ^ m), ee (β * (s x : ℝ) + φ * (x : ℝ))) =
          ∑ p ∈ Finset.range (2 ^ m) ×ˢ Finset.range 2,
            ee (β * (s (2 * p.1 + p.2) : ℝ) + φ * ((2 * p.1 + p.2 : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun x _ => (x / 2, x % 2)) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_range] at hx
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨by omega, by omega⟩
        · intro a _ b _ hab
          have h1 : a / 2 = b / 2 := congrArg Prod.fst hab
          have h2 : a % 2 = b % 2 := congrArg Prod.snd hab
          omega
        · intro ⟨y, r⟩ hmem
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem
          refine ⟨2 * y + r, Finset.mem_range.mpr (by omega), ?_⟩
          ext <;> dsimp only <;> omega
        · intro x _
          have hrem : 2 * (x / 2) + x % 2 = x := Nat.div_add_mod x 2
          rw [hrem]
      rw [hbi, Finset.sum_product, Finset.sum_comm]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp only [add_zero]
    rw [hsplit]
    have hs_even : ∀ y : ℕ, s (2 * y) = s y := by
      intro y
      unfold s
      by_cases hy : y = 0
      · subst hy; simp
      · rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * y)]
        simp [Nat.mul_mod_right, Nat.mul_div_cancel_left y (by norm_num : 0 < 2)]
    have hs_odd : ∀ y : ℕ, s (2 * y + 1) = s y + 1 := by
      intro y
      unfold s
      rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * y + 1)]
      have hmod : (2 * y + 1) % 2 = 1 := by omega
      have hdiv : (2 * y + 1) / 2 = y := by omega
      rw [hmod, hdiv]
      simp [add_comm]
    have hsum_even :
        (∑ y ∈ Finset.range (2 ^ m), ee (β * (s (2 * y) : ℝ) + φ * ((2 * y : ℕ) : ℝ))) =
        SL m β (2 * φ) := by
      unfold SL
      apply Finset.sum_congr rfl
      intro y _
      rw [hs_even y]
      congr 1; push_cast; ring
    have hsum_odd :
        (∑ y ∈ Finset.range (2 ^ m), ee (β * (s (2 * y + 1) : ℝ) + φ * ((2 * y + 1 : ℕ) : ℝ))) =
        ee (β + φ) * SL m β (2 * φ) := by
      unfold SL
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [hs_odd y, ← ee_add]
      congr 1; push_cast; ring
    rw [hsum_even, hsum_odd, show SL m β (2 * φ) + ee (β + φ) * SL m β (2 * φ) =
      SL m β (2 * φ) * (1 + ee (β + φ)) by ring, ih (2 * φ)]
    have h0 : (2 : ℝ) ^ 0 * φ = φ := by simp
    have hprod : ∏ i ∈ Finset.range m, (1 + ee (β + (2 : ℝ) ^ i * (2 * φ))) =
        ∏ i ∈ Finset.range m, (1 + ee (β + (2 : ℝ) ^ (i + 1) * φ)) := by
      apply Finset.prod_congr rfl
      intro i _
      congr 2; rw [pow_succ']; ring
    rw [hprod, h0]

lemma norm_SL_eq (L : ℕ) (β φ : ℝ) : ‖SL L β φ‖ = (2 : ℝ) ^ L * GammaL L β φ := by
  rw [SL_eq_prod, norm_prod]
  simp_rw [norm_one_add_ee]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rfl

/-- Orthogonality of additive characters mod `q`:
`(1/q) ∑_{h < q} e(h (x - a) / q) = 1` if `x ≡ a (mod q)` else `0`. -/
lemma char_orthogonality_mod (q : ℕ) (hq : 0 < q) (x a : ℕ) :
    ((q : ℂ)⁻¹ * ∑ h ∈ Finset.range q, ee ((h : ℝ) * ((x : ℝ) - (a : ℝ)) / (q : ℝ))) =
    if x % q = a % q then 1 else 0 := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  set ζ : ℂ := ee (((x : ℝ) - (a : ℝ)) / (q : ℝ))
  have hpow : ∀ h : ℕ, ee ((h : ℝ) * ((x : ℝ) - (a : ℝ)) / (q : ℝ)) = ζ ^ h := by
    intro h
    unfold ζ ee
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hpow]
  by_cases hmod : x % q = a % q
  · rw [if_pos hmod]
    have hζ1 : ζ = 1 := by
      unfold ζ
      have hdvd : (q : ℤ) ∣ ((x : ℤ) - (a : ℤ)) := by
        rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
        have : (x : ℤ) % (q : ℤ) = (a : ℤ) % (q : ℤ) := by exact_mod_cast hmod
        rw [this, sub_self, Int.zero_emod]
      obtain ⟨c, hc⟩ := hdvd
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hdiv : ((x : ℝ) - (a : ℝ)) / (q : ℝ) = (c : ℝ) := by
        have hcR : (x : ℝ) - (a : ℝ) = (q : ℝ) * (c : ℝ) := by exact_mod_cast hc
        rw [hcR]; field_simp [hqR]
      rw [hdiv, ee_int]
    simp [hζ1, hqC]
  · rw [if_neg hmod]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      unfold ζ ee at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨c, hc⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hcast : ((((x : ℝ) - (a : ℝ)) / (q : ℝ) : ℝ) : ℂ) = (c : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc 2 * Real.pi * Complex.I * ((((x : ℝ) - (a : ℝ)) / (q : ℝ) : ℝ) : ℂ)
            = (c : ℂ) * (2 * Real.pi * Complex.I) := hc
          _ = 2 * Real.pi * Complex.I * (c : ℂ) := mul_comm _ _
      have hR : ((x : ℝ) - (a : ℝ)) / (q : ℝ) = (c : ℝ) := by exact_mod_cast hcast
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have hsub : (x : ℝ) - (a : ℝ) = (c : ℝ) * (q : ℝ) := (div_eq_iff hqR).mp hR
      have hsubZ : (x : ℤ) - (a : ℤ) = c * (q : ℤ) := by exact_mod_cast hsub
      have hmodZ : (x : ℤ) % (q : ℤ) = (a : ℤ) % (q : ℤ) := by
        have : (x : ℤ) = (a : ℤ) + c * (q : ℤ) := by linarith
        rw [this, Int.add_mul_emod_self_right]
      exact hmod (by exact_mod_cast hmodZ)
    have hζq : ζ ^ q = 1 := by
      rw [← hpow q]
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have heq : (q : ℝ) * ((x : ℝ) - (a : ℝ)) / (q : ℝ) = (((x : ℤ) - (a : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp [hqR]
      rw [heq, ee_int ((x : ℤ) - (a : ℤ))]
    rw [geom_sum_eq hζ_ne1, hζq, sub_self, zero_div, mul_zero]

/-- **D2 `eq:gem3a-fourier`**:
`E_β(L, q, a) = (1/q) ∑_{h=1}^{q-1} e(-h a / q) S_L(β, h / q)`, whence
`‖E_β(L, q, a)‖ ≤ (2^L / q) ∑_{h=1}^{q-1} Γ_L(β; h / q)`. -/
theorem E_beta_eq_fourier (L : ℕ) (β : ℝ) {q : ℕ} (hq : 1 ≤ q) (a : ℕ) :
    Ebeta L β q a =
      (q : ℂ)⁻¹ * ∑ h ∈ Finset.Ico 1 q,
        ee (-((h : ℝ) * (a : ℝ) / (q : ℝ))) * SL L β ((h : ℝ) / (q : ℝ)) := by
  unfold Ebeta
  have hfilter :
      (∑ x ∈ (Finset.range (2 ^ L)).filter (fun x => x % q = a % q), ee (β * (s x : ℝ))) =
      ∑ x ∈ Finset.range (2 ^ L),
        ((q : ℂ)⁻¹ * ∑ h ∈ Finset.range q, ee ((h : ℝ) * ((x : ℝ) - (a : ℝ)) / (q : ℝ))) *
          ee (β * (s x : ℝ)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    rw [char_orthogonality_mod q (by omega) x a]
    split_ifs <;> simp
  rw [hfilter]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hswap :
      (∑ x ∈ Finset.range (2 ^ L),
        (∑ h ∈ Finset.range q, ee ((h : ℝ) * ((x : ℝ) - (a : ℝ)) / (q : ℝ))) *
          ee (β * (s x : ℝ))) =
      ∑ h ∈ Finset.range q,
        ee (-((h : ℝ) * (a : ℝ) / (q : ℝ))) * SL L β ((h : ℝ) / (q : ℝ)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    unfold SL
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← ee_add, ← ee_add]
    congr 1; ring
  rw [hswap]
  have hsplit0 : Finset.range q = insert 0 (Finset.Ico 1 q) := by
    ext h; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit0, Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, ee_zero, one_mul]
  ring

theorem abs_E_beta_le_gamma_sum (L : ℕ) (β : ℝ) {q : ℕ} (hq : 1 ≤ q) (a : ℕ) :
    ‖Ebeta L β q a‖ ≤ ((2 : ℝ) ^ L / (q : ℝ)) * ∑ h ∈ Finset.Ico 1 q, GammaL L β ((h : ℝ) / (q : ℝ)) := by
  rw [E_beta_eq_fourier L β hq a, norm_mul, norm_inv, Complex.norm_natCast]
  calc ((q : ℝ))⁻¹ * ‖∑ h ∈ Finset.Ico 1 q,
          ee (-((h : ℝ) * (a : ℝ) / (q : ℝ))) * SL L β ((h : ℝ) / (q : ℝ))‖
      ≤ ((q : ℝ))⁻¹ * ∑ h ∈ Finset.Ico 1 q,
          ‖ee (-((h : ℝ) * (a : ℝ) / (q : ℝ))) * SL L β ((h : ℝ) / (q : ℝ))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ((q : ℝ))⁻¹ * ∑ h ∈ Finset.Ico 1 q, ((2 : ℝ) ^ L * GammaL L β ((h : ℝ) / (q : ℝ))) := by
        congr 1
        apply Finset.sum_congr rfl
        intro h _
        rw [norm_mul, norm_ee, one_mul, norm_SL_eq]
    _ = ((2 : ℝ) ^ L / (q : ℝ)) * ∑ h ∈ Finset.Ico 1 q, GammaL L β ((h : ℝ) / (q : ℝ)) := by
        rw [← Finset.mul_sum]; ring

/-- Integral orthogonality of `e(β m)` on `[-1/2, 1/2]`:
`∫_{-1/2}^{1/2} e(β m) dβ = 1` if `m = 0` else `0`. -/
lemma integral_ee_int (m : ℤ) :
    (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ee (β * (m : ℝ))) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [ee_zero]
    norm_num
  · rw [if_neg hm]
    let c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hm]
    have hderiv : ∀ β ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
        HasDerivAt (fun t : ℝ => c⁻¹ * Complex.exp (c * (t : ℂ))) (ee (β * (m : ℝ))) β := by
      intro β _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c β := by
        have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 β := Complex.ofRealCLM.hasDerivAt
        simpa using hof.const_mul c
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (Complex.exp (c * (β : ℂ)) * c) β :=
        h1.cexp
      have h3 := h2.const_mul c⁻¹
      convert h3 using 1
      unfold ee c
      rw [mul_comm (Complex.exp _) _, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      congr 1; push_cast; ring
    have hcont : Continuous (fun β : ℝ => ee (β * (m : ℝ))) := by
      unfold ee
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (-1 / 2) (1 / 2))]
    have hdiff : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = Complex.exp (c * ((-1 / 2 : ℝ) : ℂ)) := by
      have h1 : c * ((1 / 2 : ℝ) : ℂ) - c * ((-1 / 2 : ℝ) : ℂ) = (m : ℤ) * (2 * Real.pi * Complex.I) := by
        simp only [c]; push_cast; ring
      have h2 : c * ((1 / 2 : ℝ) : ℂ) = c * ((-1 / 2 : ℝ) : ℂ) + (m : ℤ) * (2 * Real.pi * Complex.I) := by
        linear_combination h1
      rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hdiff, sub_self]

lemma intervalIntegral_finset_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) {a b : ℝ}
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ S, f i t) = ∑ i ∈ S, ∫ t in a..b, f i t := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hx_int : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self x s)
    have hs_int : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
      have : (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by ext t; simp
      rw [this]
      exact IntervalIntegrable.sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add hx_int hs_int,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- **D2 `eq:gem3a-integral`**:
`allOnesErr L k q a = ∫_{-1/2}^{1/2} E_β(L, q, a) e(-β k) dβ`, whence
`|allOnesErr L k q a| ≤ ∫_{-1/2}^{1/2} ‖E_β(L, q, a)‖ dβ`. -/
theorem allOnesErr_eq_integral (L k : ℕ) {q : ℕ} (hq : 1 ≤ q) (a : ℕ) :
    ((D2BrunUpper.allOnesErr L k q a : ℝ) : ℂ) =
      ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Ebeta L β q a * ee (-β * (k : ℝ)) := by
  have hS_int :
      (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), SL L β 0 * ee (-β * (k : ℝ))) = (L.choose k : ℂ) := by
    unfold SL
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral_finset_sum]
    · have hterm : ∀ x ∈ Finset.range (2 ^ L),
          (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ee (β * (s x : ℝ) + 0 * (x : ℝ)) * ee (-β * (k : ℝ))) =
          if s x = k then (1 : ℂ) else 0 := by
        intro x _
        have heq : ∀ β : ℝ, ee (β * (s x : ℝ) + 0 * (x : ℝ)) * ee (-β * (k : ℝ)) =
            ee (β * ((((s x : ℤ) - (k : ℤ) : ℤ) : ℝ))) := by
          intro β; rw [← ee_add]; congr 1; push_cast; ring
        simp_rw [heq]
        rw [integral_ee_int ((s x : ℤ) - (k : ℤ))]
        by_cases hsk : s x = k
        · rw [if_pos (by omega), if_pos hsk]
        · rw [if_neg (by omega), if_neg hsk]
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
      -- Count of x < 2^L with s(x) = k equals L.choose k
      have hcnt : ((Finset.range (2 ^ L)).filter (fun x => s x = k)).card = L.choose k := by
        clear hterm
        induction L generalizing k with
        | zero =>
          cases k with
          | zero => decide
          | succ k => simp [s]
        | succ m ih =>
          -- Split range (2 * 2^m) into even (2*y) and odd (2*y + 1)
          have hev : ∀ y : ℕ, s (2 * y) = s y := by
            intro y; unfold s
            by_cases hy : y = 0
            · subst hy; simp
            · rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * y)]
              simp [Nat.mul_mod_right, Nat.mul_div_cancel_left y (by norm_num : 0 < 2)]
          have hodd : ∀ y : ℕ, s (2 * y + 1) = s y + 1 := by
            intro y; unfold s
            rw [Nat.digits_def' (by norm_num) (by omega : 0 < 2 * y + 1)]
            rw [show (2 * y + 1) % 2 = 1 by omega, show (2 * y + 1) / 2 = y by omega]
            simp [add_comm]
          have hpart :
              ((Finset.range (2 ^ (m + 1))).filter (fun x => s x = k)).card =
              ((Finset.range (2 ^ m)).filter (fun y => s y = k)).card +
              ((Finset.range (2 ^ m)).filter (fun y => s y + 1 = k)).card := by
            have hdisj : Disjoint
                (((Finset.range (2 ^ m)).filter (fun y => s y = k)).image (fun y => 2 * y))
                (((Finset.range (2 ^ m)).filter (fun y => s y + 1 = k)).image (fun y => 2 * y + 1)) := by
              rw [Finset.disjoint_left]
              intro z hz1 hz2
              rw [Finset.mem_image] at hz1 hz2
              obtain ⟨y₁, _, rfl⟩ := hz1
              obtain ⟨y₂, _, h2⟩ := hz2
              omega
            have hunion :
                (Finset.range (2 ^ (m + 1))).filter (fun x => s x = k) =
                (((Finset.range (2 ^ m)).filter (fun y => s y = k)).image (fun y => 2 * y)) ∪
                (((Finset.range (2 ^ m)).filter (fun y => s y + 1 = k)).image (fun y => 2 * y + 1)) := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
              constructor
              · intro ⟨hx, hsx⟩
                rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
                · left; exact ⟨y, ⟨by rw [pow_succ'] at hx; omega, by rw [← hev y]; exact hsx⟩, rfl⟩
                · right; exact ⟨y, ⟨by rw [pow_succ'] at hx; omega, by rw [← hodd y]; exact hsx⟩, rfl⟩
              · rintro (⟨y, ⟨hy, hsy⟩, rfl⟩ | ⟨y, ⟨hy, hsy⟩, rfl⟩)
                · exact ⟨by rw [pow_succ']; omega, by rw [hev y]; exact hsy⟩
                · exact ⟨by rw [pow_succ']; omega, by rw [hodd y]; exact hsy⟩
            rw [hunion, Finset.card_union_of_disjoint hdisj,
              Finset.card_image_of_injective _ (fun _ _ h => by omega),
              Finset.card_image_of_injective _ (fun _ _ h => by omega)]
          rw [hpart, ih k]
          cases k with
          | zero => simp
          | succ k' =>
            have : (Finset.range (2 ^ m)).filter (fun y => s y + 1 = k' + 1) =
                (Finset.range (2 ^ m)).filter (fun y => s y = k') := by
              ext y; simp
            rw [this, ih k', Nat.choose_succ_succ, add_comm]
      rw [hcnt]
    · intro x _
      have hcont : Continuous (fun β : ℝ => ee (β * (s x : ℝ) + 0 * (x : ℝ)) * ee (-β * (k : ℝ))) := by
        unfold ee; fun_prop
      exact hcont.intervalIntegrable _ _
  unfold D2BrunUpper.allOnesErr Ebeta
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub]
  · simp_rw [Finset.sum_mul, mul_assoc]
    rw [intervalIntegral_finset_sum, intervalIntegral.integral_const_mul, hS_int]
    · have hterm : ∀ x ∈ (Finset.range (2 ^ L)).filter (fun x => x % q = a % q),
          (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ee (β * (s x : ℝ)) * ee (-β * (k : ℝ))) =
          if s x = k then (1 : ℂ) else 0 := by
        intro x _
        have heq : ∀ β : ℝ, ee (β * (s x : ℝ)) * ee (-β * (k : ℝ)) =
            ee (β * ((((s x : ℤ) - (k : ℤ) : ℤ) : ℝ))) := by
          intro β; rw [← ee_add]; congr 1; push_cast; ring
        simp_rw [heq]
        rw [integral_ee_int ((s x : ℤ) - (k : ℤ))]
        by_cases hsk : s x = k
        · rw [if_pos (by omega), if_pos hsk]
        · rw [if_neg (by omega), if_neg hsk]
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Finset.filter_filter]
      push_cast; ring
    · intro x _
      have hcont : Continuous (fun β : ℝ => ee (β * (s x : ℝ)) * ee (-β * (k : ℝ))) := by
        unfold ee; fun_prop
      exact hcont.intervalIntegrable _ _
  · have hcont : Continuous (fun β : ℝ =>
        (∑ x ∈ (Finset.range (2 ^ L)).filter (fun x => x % q = a % q), ee (β * (s x : ℝ))) *
          ee (-β * (k : ℝ))) := by
      unfold ee; fun_prop
    exact hcont.intervalIntegrable _ _
  · have hcont : Continuous (fun β : ℝ => (q : ℂ)⁻¹ * SL L β 0 * ee (-β * (k : ℝ))) := by
      unfold SL ee; fun_prop
    exact hcont.intervalIntegrable _ _

theorem abs_allOnesErr_le_integral (L k : ℕ) {q : ℕ} (hq : 1 ≤ q) (a : ℕ) :
    |D2BrunUpper.allOnesErr L k q a| ≤ ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖Ebeta L β q a‖ := by
  have h1 : |D2BrunUpper.allOnesErr L k q a| = ‖((D2BrunUpper.allOnesErr L k q a : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [h1, allOnesErr_eq_integral L k hq a]
  calc ‖∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Ebeta L β q a * ee (-β * (k : ℝ))‖
      ≤ ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖Ebeta L β q a * ee (-β * (k : ℝ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ = ∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖Ebeta L β q a‖ := by
        apply intervalIntegral.integral_congr
        intro β _
        dsimp only
        rw [norm_mul, norm_ee, mul_one]

/-! ## Section 2: `lem:gem3a-gallagher` — Gallagher's Sobolev inequality -/

/-- **D2 Lemma `lem:gem3a-gallagher`**:
For `δ > 0`, `y ∈ ℝ`, and `f : ℝ → ℂ` with continuous derivative `f'` on `[y - δ/2, y + δ/2]`,
`‖f y‖ ≤ δ⁻¹ ∫_{y - δ/2}^{y + δ/2} ‖f t‖ dt + (1/2) ∫_{y - δ/2}^{y + δ/2} ‖f' t‖ dt`. -/
theorem gallagher_sobolev {δ y : ℝ} (hδ : 0 < δ) {f f' : ℝ → ℂ}
    (hderiv : ∀ t ∈ Set.Icc (y - δ / 2) (y + δ / 2), HasDerivAt f (f' t) t)
    (hcont' : ContinuousOn f' (Set.Icc (y - δ / 2) (y + δ / 2))) :
    ‖f y‖ ≤ δ⁻¹ * (∫ t in (y - δ / 2)..(y + δ / 2), ‖f t‖) +
      (1 / 2 : ℝ) * (∫ t in (y - δ / 2)..(y + δ / 2), ‖f' t‖) := by
  have hcont_f : ContinuousOn f (Set.Icc (y - δ / 2) (y + δ / 2)) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  -- Clean two-half proof (no Fubini needed!):
  have hleft : (δ / 2) * ‖f y‖ ≤
      (∫ t in (y - δ / 2)..y, ‖f t‖) + (δ / 2) * (∫ s in (y - δ / 2)..y, ‖f' s‖) := by
    have hconst : (∫ _t in (y - δ / 2)..y, ‖f y‖) = (δ / 2) * ‖f y‖ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hconst2 : (∫ _t in (y - δ / 2)..y, ∫ s in (y - δ / 2)..y, ‖f' s‖) =
        (δ / 2) * (∫ s in (y - δ / 2)..y, ‖f' s‖) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst, ← hconst2, ← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_mono_on (by linarith)
      · exact intervalIntegrable_const
      · exact (hcont_f.norm.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
          (by linarith) |>.add intervalIntegrable_const
      · intro t ht
        have hsub : Set.uIcc t y ⊆ Set.Icc (y - δ / 2) (y + δ / 2) := by
          rw [Set.uIcc_of_le ht.2]
          exact Set.Icc_subset_Icc ht.1 (by linarith)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs => hderiv s (hsub hs))
          ((hcont'.mono hsub).intervalIntegrable)
        have hfy : f y = f t + ∫ s in t..y, f' s := by linear_combination -hftc
        have hnorm1 : ‖f y‖ ≤ ‖f t‖ + ‖∫ s in t..y, f' s‖ := by rw [hfy]; exact norm_add_le _ _
        have hnorm2 : ‖∫ s in t..y, f' s‖ ≤ ∫ s in t..y, ‖f' s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.2
        have hnorm3 : (∫ s in t..y, ‖f' s‖) ≤ ∫ s in (y - δ / 2)..y, ‖f' s‖ := by
          have hint1 : IntervalIntegrable (fun s => ‖f' s‖) volume (y - δ / 2) t :=
            (hcont'.norm.mono (Set.Icc_subset_Icc le_rfl (by linarith [ht.2]))).intervalIntegrable_of_Icc ht.1
          have hint2 : IntervalIntegrable (fun s => ‖f' s‖) volume t y :=
            (hcont'.norm.mono (Set.Icc_subset_Icc ht.1 (by linarith))).intervalIntegrable_of_Icc ht.2
          have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
          have hnn : 0 ≤ ∫ s in (y - δ / 2)..t, ‖f' s‖ :=
            intervalIntegral.integral_nonneg ht.1 (fun _ _ => norm_nonneg _)
          linarith
        linarith
    · exact (hcont_f.norm.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
        (by linarith)
    · exact intervalIntegrable_const
  have hright : (δ / 2) * ‖f y‖ ≤
      (∫ t in y..(y + δ / 2), ‖f t‖) + (δ / 2) * (∫ s in y..(y + δ / 2), ‖f' s‖) := by
    have hconst : (∫ _t in y..(y + δ / 2), ‖f y‖) = (δ / 2) * ‖f y‖ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hconst2 : (∫ _t in y..(y + δ / 2), ∫ s in y..(y + δ / 2), ‖f' s‖) =
        (δ / 2) * (∫ s in y..(y + δ / 2), ‖f' s‖) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst, ← hconst2, ← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_mono_on (by linarith)
      · exact intervalIntegrable_const
      · exact (hcont_f.norm.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
          (by linarith) |>.add intervalIntegrable_const
      · intro t ht
        have hsub : Set.uIcc y t ⊆ Set.Icc (y - δ / 2) (y + δ / 2) := by
          rw [Set.uIcc_of_le ht.1]
          exact Set.Icc_subset_Icc (by linarith) ht.2
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs => hderiv s (hsub hs))
          ((hcont'.mono hsub).intervalIntegrable)
        have hfy : f y = f t - ∫ s in y..t, f' s := by linear_combination hftc
        have hnorm1 : ‖f y‖ ≤ ‖f t‖ + ‖∫ s in y..t, f' s‖ := by rw [hfy]; exact norm_sub_le _ _
        have hnorm2 : ‖∫ s in y..t, f' s‖ ≤ ∫ s in y..t, ‖f' s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
        have hnorm3 : (∫ s in y..t, ‖f' s‖) ≤ ∫ s in y..(y + δ / 2), ‖f' s‖ := by
          have hint1 : IntervalIntegrable (fun s => ‖f' s‖) volume y t :=
            (hcont'.norm.mono (Set.Icc_subset_Icc (by linarith) ht.2)).intervalIntegrable_of_Icc ht.1
          have hint2 : IntervalIntegrable (fun s => ‖f' s‖) volume t (y + δ / 2) :=
            (hcont'.norm.mono (Set.Icc_subset_Icc (by linarith [ht.1]) le_rfl)).intervalIntegrable_of_Icc ht.2
          have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
          have hnn : 0 ≤ ∫ s in t..(y + δ / 2), ‖f' s‖ :=
            intervalIntegral.integral_nonneg ht.2 (fun _ _ => norm_nonneg _)
          linarith
        linarith
    · exact (hcont_f.norm.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
        (by linarith)
    · exact intervalIntegrable_const
  have hif1 : IntervalIntegrable (fun t => ‖f t‖) volume (y - δ / 2) y :=
    (hcont_f.norm.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hif2 : IntervalIntegrable (fun t => ‖f t‖) volume y (y + δ / 2) :=
    (hcont_f.norm.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hcomb_f := intervalIntegral.integral_add_adjacent_intervals hif1 hif2
  have hif1' : IntervalIntegrable (fun t => ‖f' t‖) volume (y - δ / 2) y :=
    (hcont'.norm.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hif2' : IntervalIntegrable (fun t => ‖f' t‖) volume y (y + δ / 2) :=
    (hcont'.norm.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hcomb_f' := intervalIntegral.integral_add_adjacent_intervals hif1' hif2'
  have hsum : δ * ‖f y‖ ≤ (∫ t in (y - δ / 2)..(y + δ / 2), ‖f t‖) +
      (δ / 2) * (∫ s in (y - δ / 2)..(y + δ / 2), ‖f' s‖) := by nlinarith
  have hdiv := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hδ.le)
  rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul, mul_add] at hdiv
  have hhalf : δ⁻¹ * ((δ / 2) * ∫ s in (y - δ / 2)..(y + δ / 2), ‖f' s‖) =
      (1 / 2 : ℝ) * ∫ s in (y - δ / 2)..(y + δ / 2), ‖f' s‖ := by
    field_simp [hδ.ne']
  linarith

/-! ## Section 3: `lem:gem3a2-vdc` — Weyl–van der Corput inequality -/

lemma sum_vdc_weight (R : ℕ) (hR : 1 ≤ R) :
    ∑ r ∈ Finset.Ico 1 R, (1 - (r : ℝ) / (R : ℝ)) * (r : ℝ) = ((R : ℝ) ^ 2 - 1) / 6 := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 : ∀ n : ℕ, 2 * ∑ r ∈ Finset.range n, (r : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    intro n; induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have h2 : ∀ n : ℕ, 6 * ∑ r ∈ Finset.range n, (r : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
    intro n; induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hIco : Finset.range R = insert 0 (Finset.Ico 1 R) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hsum_eq : ∑ r ∈ Finset.Ico 1 R, (1 - (r : ℝ) / (R : ℝ)) * (r : ℝ) =
      ∑ r ∈ Finset.range R, (1 - (r : ℝ) / (R : ℝ)) * (r : ℝ) := by
    rw [hIco, Finset.sum_insert (by simp)]; simp
  rw [hsum_eq]
  have hsplit : ∑ r ∈ Finset.range R, (1 - (r : ℝ) / (R : ℝ)) * (r : ℝ) =
      (∑ r ∈ Finset.range R, (r : ℝ)) - (R : ℝ)⁻¹ * ∑ r ∈ Finset.range R, (r : ℝ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  rw [hsplit]
  have s1 := h1 R
  have s2 := h2 R
  field_simp [hRpos.ne']
  nlinarith

/-- **D2 Lemma `lem:gem3a2-vdc` (Weyl–van der Corput inequality)**:
For `N₁ ≤ M₁`, `K, R ≥ 1` with `R * K ≤ M₁`, and `G : ℤ → ℂ` with `‖G m‖ ≤ 1` for
`0 ≤ m < N₁ + R * K`,
`‖∑_{0 ≤ m < N₁} G m‖² ≤ (4 M₁ / R) ∑_{0 ≤ r < R} ‖∑_{0 ≤ m < N₁} G (m + r K) * conj (G m)‖ + (2/3) M₁ R K`. -/
theorem vdc_ineq {N₁ M₁ K R : ℕ} (hNM : N₁ ≤ M₁) (hK : 1 ≤ K) (hR : 1 ≤ R) (hRKM : R * K ≤ M₁)
    (G : ℤ → ℂ) (hG : ∀ m : ℕ, m < N₁ + R * K → ‖G (m : ℤ)‖ ≤ 1) :
    ‖∑ m ∈ Finset.range N₁, G (m : ℤ)‖ ^ 2 ≤
      (4 * (M₁ : ℝ) / (R : ℝ)) *
        ∑ r ∈ Finset.range R,
          ‖∑ m ∈ Finset.range N₁, G ((m + r * K : ℕ) : ℤ) * starRingEnd ℂ (G (m : ℤ))‖ +
      (2 / 3 : ℝ) * (M₁ : ℝ) * (R : ℝ) * (K : ℝ) := by
  let g : ℤ → ℂ := fun m => if 0 ≤ m ∧ m < (N₁ : ℤ) then G m else 0
  let I : Finset ℤ := Finset.Ico (-(((R - 1) * K : ℕ) : ℤ)) (N₁ : ℤ)
  have hI_card : (I.card : ℝ) ≤ 2 * (M₁ : ℝ) := by
    have hcard : I.card = (N₁ : ℕ) + (R - 1) * K := by
      simp only [I, Int.card_Ico]
      omega
    have hle : N₁ + (R - 1) * K ≤ 2 * M₁ := by
      have : (R - 1) * K ≤ R * K := Nat.mul_le_mul_right K (by omega)
      omega
    exact_mod_cast hcard.symm ▸ hle
  -- Shift identity: R * ∑_{m < N₁} G m = ∑_{m ∈ I} ∑_{t < R} g (m + t K)
  have hshift : ((R : ℂ) * ∑ m ∈ Finset.range N₁, G (m : ℤ)) =
      ∑ m ∈ I, ∑ t ∈ Finset.range R, g (m + (t * K : ℕ)) := by
    rw [Finset.sum_comm]
    have hinner : ∀ t ∈ Finset.range R,
        (∑ m ∈ I, g (m + (t * K : ℕ))) = ∑ m ∈ Finset.range N₁, G (m : ℤ) := by
      intro t ht
      have htR : t < R := Finset.mem_range.mp ht
      have hbij :
          (∑ m ∈ I, g (m + (t * K : ℕ))) =
          ∑ m ∈ I.filter (fun m => 0 ≤ m + ((t * K : ℕ) : ℤ) ∧ m + ((t * K : ℕ) : ℤ) < (N₁ : ℤ)),
            G (m + (t * K : ℕ)) := by
        rw [Finset.sum_filter]
      rw [hbij]
      refine Finset.sum_bij (fun m _ => Int.toNat (m + (t * K : ℕ))) ?_ ?_ ?_ ?_
      · intro m hm
        have hmf := (Finset.mem_filter.mp hm).2
        rw [Finset.mem_range]; omega
      · intro m₁ hm₁ m₂ hm₂ heq
        have h1 := (Finset.mem_filter.mp hm₁).2
        have h2 := (Finset.mem_filter.mp hm₂).2
        omega
      · intro n hn
        have hnlt : n < N₁ := Finset.mem_range.mp hn
        refine ⟨(n : ℤ) - ((t * K : ℕ) : ℤ), Finset.mem_filter.mpr ⟨?_, by omega, by omega⟩, by omega⟩
        simp only [I, Finset.mem_Ico]
        have : t * K ≤ (R - 1) * K := Nat.mul_le_mul_right K (by omega)
        omega
      · intro m hm
        have h1 := (Finset.mem_filter.mp hm).2
        congr 1; omega
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Cauchy–Schwarz on ∑_{m ∈ I} (∑_{t < R} g(m + t K))
  have hCS :
      (R : ℝ) ^ 2 * ‖∑ m ∈ Finset.range N₁, G (m : ℤ)‖ ^ 2 ≤
      (I.card : ℝ) * ∑ m ∈ I, ‖∑ t ∈ Finset.range R, g (m + (t * K : ℕ))‖ ^ 2 := by
    have hnorm_eq : (R : ℝ) * ‖∑ m ∈ Finset.range N₁, G (m : ℤ)‖ =
        ‖∑ m ∈ I, ∑ t ∈ Finset.range R, g (m + (t * K : ℕ))‖ := by
      rw [← hshift, norm_mul, Complex.norm_natCast]
    have hle1 : ‖∑ m ∈ I, ∑ t ∈ Finset.range R, g (m + (t * K : ℕ))‖ ≤
        ∑ m ∈ I, ‖∑ t ∈ Finset.range R, g (m + (t * K : ℕ))‖ := norm_sum_le _ _
    have hsq := sq_sum_le_card_mul_sum_sq (s := I)
      (f := fun m => ‖∑ t ∈ Finset.range R, g (m + (t * K : ℕ))‖)
    nlinarith [norm_nonneg (∑ m ∈ Finset.range N₁, G (m : ℤ)),
      norm_nonneg (∑ m ∈ I, ∑ t ∈ Finset.range R, g (m + (t * K : ℕ)))]
  -- Expand ∑_{m ∈ I} ‖∑_{t < R} g(m + t K)‖² into pairs (t₁, t₂)
  have hexpand :
      (∑ m ∈ I, ‖∑ t ∈ Finset.range R, g (m + (t * K : ℕ))‖ ^ 2) =
      (∑ t₁ ∈ Finset.range R, ∑ t₂ ∈ Finset.range R,
        (∑ m ∈ I, g (m + (t₁ * K : ℕ)) * starRingEnd ℂ (g (m + (t₂ * K : ℕ)))).re) := by
    have hsq_re : ∀ z : ℂ, ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
      intro z
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hsq_re, map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t₁ _
    rw [Finset.sum_comm]
  -- Bound each pair (t₁, t₂) by the corresponding un-truncated correlation sum
  let corr : ℕ → ℂ := fun r =>
    ∑ m ∈ Finset.range N₁, G ((m + r * K : ℕ) : ℤ) * starRingEnd ℂ (G (m : ℤ))
  have hpair_bound : ∀ t₁ ∈ Finset.range R, ∀ t₂ ∈ Finset.range R,
      (∑ m ∈ I, g (m + (t₁ * K : ℕ)) * starRingEnd ℂ (g (m + (t₂ * K : ℕ)))).re ≤
        ‖corr (if t₂ ≤ t₁ then t₁ - t₂ else t₂ - t₁)‖ +
          ((if t₂ ≤ t₁ then t₁ - t₂ else t₂ - t₁) * K : ℝ) := by
    intro t₁ ht₁ t₂ ht₂
    have ht₁R : t₁ < R := Finset.mem_range.mp ht₁
    have ht₂R : t₂ < R := Finset.mem_range.mp ht₂
    -- Helper for the case t₂ ≤ t₁
    have hle_case : ∀ a b : ℕ, a < R → b < R → b ≤ a →
        ‖∑ m ∈ I, g (m + (a * K : ℕ)) * starRingEnd ℂ (g (m + (b * K : ℕ)))‖ ≤
          ‖corr (a - b)‖ + (((a - b) * K : ℕ) : ℝ) := by
      intro a b ha hb hba
      set r := a - b
      -- Shift m' = m + b * K; the nonzero terms have 0 ≤ m' < N₁ and m' + r * K < N₁
      have hsum_eq :
          (∑ m ∈ I, g (m + (a * K : ℕ)) * starRingEnd ℂ (g (m + (b * K : ℕ)))) =
          ∑ n ∈ (Finset.range N₁).filter (fun n => n + r * K < N₁),
            G ((n + r * K : ℕ) : ℤ) * starRingEnd ℂ (G (n : ℤ)) := by
        have hfilt :
            (∑ m ∈ I, g (m + (a * K : ℕ)) * starRingEnd ℂ (g (m + (b * K : ℕ)))) =
            ∑ m ∈ I.filter (fun m =>
                (0 ≤ m + ((b * K : ℕ) : ℤ) ∧ m + ((b * K : ℕ) : ℤ) < (N₁ : ℤ)) ∧
                (0 ≤ m + ((a * K : ℕ) : ℤ) ∧ m + ((a * K : ℕ) : ℤ) < (N₁ : ℤ))),
              G (m + (a * K : ℕ)) * starRingEnd ℂ (G (m + (b * K : ℕ))) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro m _
          simp only [g]
          by_cases ha_ok : 0 ≤ m + ((a * K : ℕ) : ℤ) ∧ m + ((a * K : ℕ) : ℤ) < (N₁ : ℤ) <;>
          by_cases hb_ok : 0 ≤ m + ((b * K : ℕ) : ℤ) ∧ m + ((b * K : ℕ) : ℤ) < (N₁ : ℤ)
          · simp only [ha_ok, hb_ok, and_self, ite_true]
          · simp only [ha_ok, hb_ok, and_true, true_and, false_and, and_false, ite_true, ite_false, map_zero, mul_zero]
          · simp only [ha_ok, hb_ok, and_true, true_and, false_and, and_false, ite_true, ite_false, zero_mul]
          · simp only [ha_ok, hb_ok, and_self, ite_false, map_zero, mul_zero]
        rw [hfilt]
        have hbaK : b * K + r * K = a * K := by
          rw [← add_mul, show b + r = a by omega]
        have hbaKZ : ((b * K : ℕ) : ℤ) + ((r * K : ℕ) : ℤ) = ((a * K : ℕ) : ℤ) := by
          exact_mod_cast hbaK
        refine Finset.sum_bij (fun m _ => Int.toNat (m + (b * K : ℕ))) ?_ ?_ ?_ ?_
        · intro m hm
          have hmf := (Finset.mem_filter.mp hm).2
          rw [Finset.mem_filter, Finset.mem_range]
          omega
        · intro m₁ hm₁ m₂ hm₂ heq
          have h1 := (Finset.mem_filter.mp hm₁).2.1
          have h2 := (Finset.mem_filter.mp hm₂).2.1
          omega
        · intro n hn
          rw [Finset.mem_filter, Finset.mem_range] at hn
          have hbRK : b * K ≤ (R - 1) * K := Nat.mul_le_mul_right K (by omega)
          refine ⟨(n : ℤ) - ((b * K : ℕ) : ℤ), Finset.mem_filter.mpr ⟨?_, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
          simp only [I, Finset.mem_Ico]; omega
        · intro m hm
          have hmf := (Finset.mem_filter.mp hm).2
          congr 2
          · push_cast; omega
          · congr 1; omega
      rw [hsum_eq]
      -- Difference from corr r is over n ∈ range N₁ with ¬ (n + r * K < N₁), which has card ≤ r * K
      have hdiff :
          corr r - (∑ n ∈ (Finset.range N₁).filter (fun n => n + r * K < N₁),
            G ((n + r * K : ℕ) : ℤ) * starRingEnd ℂ (G (n : ℤ))) =
          ∑ n ∈ (Finset.range N₁).filter (fun n => ¬ (n + r * K < N₁)),
            G ((n + r * K : ℕ) : ℤ) * starRingEnd ℂ (G (n : ℤ)) := by
        unfold corr
        have hadd := Finset.sum_filter_add_sum_filter_not (Finset.range N₁)
          (fun n => n + r * K < N₁)
          (fun n => G ((n + r * K : ℕ) : ℤ) * starRingEnd ℂ (G (n : ℤ)))
        linear_combination -hadd
      have htail_card : ((Finset.range N₁).filter (fun n => ¬ (n + r * K < N₁))).card ≤ r * K := by
        have hsub : (Finset.range N₁).filter (fun n => ¬ (n + r * K < N₁)) ⊆
            Finset.Ico (N₁ - r * K) N₁ := by
          intro n hn
          rw [Finset.mem_filter, Finset.mem_range] at hn
          rw [Finset.mem_Ico]; omega
        calc ((Finset.range N₁).filter (fun n => ¬ (n + r * K < N₁))).card
            ≤ (Finset.Ico (N₁ - r * K) N₁).card := Finset.card_le_card hsub
          _ = N₁ - (N₁ - r * K) := Nat.card_Ico _ _
          _ ≤ r * K := by omega
      have htail_norm :
          ‖∑ n ∈ (Finset.range N₁).filter (fun n => ¬ (n + r * K < N₁)),
            G ((n + r * K : ℕ) : ℤ) * starRingEnd ℂ (G (n : ℤ))‖ ≤ ((r * K : ℕ) : ℝ) := by
        calc ‖∑ n ∈ (Finset.range N₁).filter (fun n => ¬ (n + r * K < N₁)),
                G ((n + r * K : ℕ) : ℤ) * starRingEnd ℂ (G (n : ℤ))‖
            ≤ ∑ n ∈ (Finset.range N₁).filter (fun n => ¬ (n + r * K < N₁)),
                ‖G ((n + r * K : ℕ) : ℤ) * starRingEnd ℂ (G (n : ℤ))‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ (Finset.range N₁).filter (fun n => ¬ (n + r * K < N₁)), (1 : ℝ) := by
              apply Finset.sum_le_sum; intro n hn
              have hnlt : n < N₁ := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
              have hrR : r * K ≤ R * K := Nat.mul_le_mul_right K (by omega)
              rw [norm_mul, Complex.norm_conj]
              exact mul_le_one₀ (hG (n + r * K) (by omega)) (norm_nonneg _) (hG n (by omega))
          _ = (((Finset.range N₁).filter (fun n => ¬ (n + r * K < N₁))).card : ℝ) := by simp
          _ ≤ ((r * K : ℕ) : ℝ) := by exact_mod_cast htail_card
      have htri : ‖∑ n ∈ (Finset.range N₁).filter (fun n => n + r * K < N₁),
          G ((n + r * K : ℕ) : ℤ) * starRingEnd ℂ (G (n : ℤ))‖ ≤
          ‖corr r‖ + ‖corr r - ∑ n ∈ (Finset.range N₁).filter (fun n => n + r * K < N₁),
            G ((n + r * K : ℕ) : ℤ) * starRingEnd ℂ (G (n : ℤ))‖ := by
        have := norm_sub_le (corr r) (corr r - ∑ n ∈ (Finset.range N₁).filter (fun n => n + r * K < N₁),
            G ((n + r * K : ℕ) : ℤ) * starRingEnd ℂ (G (n : ℤ)))
        simpa using this
      rw [hdiff] at htri
      linarith
    by_cases hle : t₂ ≤ t₁
    · rw [if_pos hle, ← Nat.cast_mul (t₁ - t₂) K]
      have h1 := Complex.re_le_norm (∑ m ∈ I, g (m + (t₁ * K : ℕ)) * starRingEnd ℂ (g (m + (t₂ * K : ℕ))))
      have h2 := hle_case t₁ t₂ ht₁R ht₂R hle
      exact h1.trans h2
    · rw [if_neg hle, ← Nat.cast_mul (t₂ - t₁) K]
      have hconj :
          (∑ m ∈ I, g (m + (t₁ * K : ℕ)) * starRingEnd ℂ (g (m + (t₂ * K : ℕ)))).re =
          (∑ m ∈ I, g (m + (t₂ * K : ℕ)) * starRingEnd ℂ (g (m + (t₁ * K : ℕ)))).re := by
        have h : starRingEnd ℂ (∑ m ∈ I, g (m + (t₁ * K : ℕ)) * starRingEnd ℂ (g (m + (t₂ * K : ℕ)))) =
            ∑ m ∈ I, g (m + (t₂ * K : ℕ)) * starRingEnd ℂ (g (m + (t₁ * K : ℕ))) := by
          rw [map_sum]; apply Finset.sum_congr rfl; intro m _; simp [mul_comm]
        rw [← h, Complex.conj_re]
      rw [hconj]
      have h1 := Complex.re_le_norm (∑ m ∈ I, g (m + (t₂ * K : ℕ)) * starRingEnd ℂ (g (m + (t₁ * K : ℕ))))
      have h2 := hle_case t₂ t₁ ht₂R ht₁R (by omega)
      exact h1.trans h2
  -- Sum the pair bounds over (t₁, t₂) ∈ (range R)² by grouping by r = |t₁ - t₂|
  have hsum_pairs :
      (∑ t₁ ∈ Finset.range R, ∑ t₂ ∈ Finset.range R,
        (‖corr (if t₂ ≤ t₁ then t₁ - t₂ else t₂ - t₁)‖ +
          ((if t₂ ≤ t₁ then t₁ - t₂ else t₂ - t₁) * K : ℝ))) =
      (R : ℝ) * ‖corr 0‖ +
        2 * ∑ r ∈ Finset.Ico 1 R, ((R - r : ℕ) : ℝ) * (‖corr r‖ + ((r * K : ℕ) : ℝ)) := by
    let F : ℕ → ℝ := fun r => ‖corr r‖ + (r : ℝ) * (K : ℝ)
    have hRHS_F : ∑ r ∈ Finset.Ico 1 R, ((R - r : ℕ) : ℝ) * (‖corr r‖ + ((r * K : ℕ) : ℝ)) =
        ∑ r ∈ Finset.Ico 1 R, ((R - r : ℕ) : ℝ) * F r := by
      apply Finset.sum_congr rfl; intro r _; simp only [F, Nat.cast_mul]
    rw [hRHS_F]
    change (∑ t₁ ∈ Finset.range R, ∑ t₂ ∈ Finset.range R,
        F (if t₂ ≤ t₁ then t₁ - t₂ else t₂ - t₁)) =
      (R : ℝ) * ‖corr 0‖ + 2 * ∑ r ∈ Finset.Ico 1 R, ((R - r : ℕ) : ℝ) * F r
    have hF0 : F 0 = ‖corr 0‖ := by simp [F]
    rw [← hF0]
    -- Group pairs (t₁, t₂) into diagonal (t₁ = t₂), upper (t₂ < t₁), and lower (t₁ < t₂)
    rw [← Finset.sum_product']
    have hsplit_prod :
        ∑ p ∈ Finset.range R ×ˢ Finset.range R, F (if p.2 ≤ p.1 then p.1 - p.2 else p.2 - p.1) =
        (∑ p ∈ (Finset.range R ×ˢ Finset.range R).filter (fun p => p.1 = p.2), F 0) +
        (∑ p ∈ (Finset.range R ×ˢ Finset.range R).filter (fun p => p.2 < p.1), F (p.1 - p.2)) +
        (∑ p ∈ (Finset.range R ×ˢ Finset.range R).filter (fun p => p.1 < p.2), F (p.2 - p.1)) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.range R ×ˢ Finset.range R)
        (fun p => p.1 = p.2) (fun p => F (if p.2 ≤ p.1 then p.1 - p.2 else p.2 - p.1))).symm
      rw [h1]
      have hdiag :
          ∑ p ∈ (Finset.range R ×ˢ Finset.range R).filter (fun p => p.1 = p.2),
            F (if p.2 ≤ p.1 then p.1 - p.2 else p.2 - p.1) =
          ∑ p ∈ (Finset.range R ×ˢ Finset.range R).filter (fun p => p.1 = p.2), F 0 := by
        apply Finset.sum_congr rfl; intro p hp
        have heq := (Finset.mem_filter.mp hp).2
        rw [heq]; simp
      rw [hdiag, add_assoc]
      congr 1
      have h2 := (Finset.sum_filter_add_sum_filter_not
        ((Finset.range R ×ˢ Finset.range R).filter (fun p => ¬ p.1 = p.2))
        (fun p => p.2 < p.1) (fun p => F (if p.2 ≤ p.1 then p.1 - p.2 else p.2 - p.1))).symm
      rw [h2, Finset.filter_filter, Finset.filter_filter]
      congr 1
      · refine Finset.sum_congr ?_ ?_
        · ext p; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
        · intro p hp; rw [if_pos (by have := (Finset.mem_filter.mp hp).2; omega)]
      · refine Finset.sum_congr ?_ ?_
        · ext p; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
        · intro p hp; rw [if_neg (by have := (Finset.mem_filter.mp hp).2; omega)]
    rw [hsplit_prod]
    have hdiag_val :
        (∑ _p ∈ (Finset.range R ×ˢ Finset.range R).filter (fun p => p.1 = p.2), F 0) = (R : ℝ) * F 0 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : ((Finset.range R ×ˢ Finset.range R).filter (fun p => p.1 = p.2)).card = (Finset.range R).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · intro p₁ hp₁ p₂ hp₂ h
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          ext <;> omega
        · intro t ht; exact ⟨(t, t), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht, ht⟩, rfl⟩, rfl⟩
      rw [Finset.card_range] at hcard
      exact_mod_cast hcard
    have hupper_val :
        (∑ p ∈ (Finset.range R ×ˢ Finset.range R).filter (fun p => p.2 < p.1), F (p.1 - p.2)) =
        ∑ r ∈ Finset.Ico 1 R, ((R - r : ℕ) : ℝ) * F r := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 - p.2) (t := Finset.Ico 1 R)]
      · apply Finset.sum_congr rfl; intro r hr
        have hrI := Finset.mem_Ico.mp hr
        have hcongr : ∑ p ∈ ((Finset.range R ×ˢ Finset.range R).filter (fun p => p.2 < p.1)).filter
            (fun p => p.1 - p.2 = r), F (p.1 - p.2) =
            ∑ _p ∈ ((Finset.range R ×ˢ Finset.range R).filter (fun p => p.2 < p.1)).filter
            (fun p => p.1 - p.2 = r), F r :=
          Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (((Finset.range R ×ˢ Finset.range R).filter (fun p => p.2 < p.1)).filter
            (fun p => p.1 - p.2 = r)).card = (Finset.range (R - r)).card := by
          refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
          · intro p hp
            have h1 := Finset.mem_filter.mp hp
            have h2 := Finset.mem_filter.mp h1.1
            have h3 := Finset.mem_product.mp h2.1
            rw [Finset.mem_range] at h3 ⊢; omega
          · intro p₁ hp₁ p₂ hp₂ h
            have h1 := (Finset.mem_filter.mp hp₁).2
            have h2 := (Finset.mem_filter.mp hp₂).2
            have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
            have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
            ext <;> omega
          · intro t ht
            rw [Finset.mem_range] at ht
            refine ⟨(t + r, t), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
                by omega⟩, by omega⟩, rfl⟩
        rw [Finset.card_range] at hcard
        exact_mod_cast hcard
      · intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_product.mp h1.1
        rw [Finset.mem_range] at h2
        rw [Finset.mem_Ico]; omega
    have hlower_eq :
        (∑ p ∈ (Finset.range R ×ˢ Finset.range R).filter (fun p => p.1 < p.2), F (p.2 - p.1)) =
        (∑ p ∈ (Finset.range R ×ˢ Finset.range R).filter (fun p => p.2 < p.1), F (p.1 - p.2)) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_product.mp h1.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2.2, h2.1⟩, h1.2⟩
      · intro p₁ _ p₂ _ h
        ext
        · exact congrArg Prod.snd h
        · exact congrArg Prod.fst h
      · intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_product.mp h1.1
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2.2, h2.1⟩, h1.2⟩, rfl⟩
      · intro _ _; rfl
    rw [hdiag_val, hlower_eq, hupper_val]; ring
  -- Combine everything
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hbound_sum :
      (∑ m ∈ I, ‖∑ t ∈ Finset.range R, g (m + (t * K : ℕ))‖ ^ 2) ≤
      (R : ℝ) * ‖corr 0‖ +
        2 * ∑ r ∈ Finset.Ico 1 R, ((R - r : ℕ) : ℝ) * (‖corr r‖ + ((r * K : ℕ) : ℝ)) := by
    rw [hexpand, ← hsum_pairs]
    exact Finset.sum_le_sum (fun t₁ ht₁ => Finset.sum_le_sum (fun t₂ ht₂ => hpair_bound t₁ ht₁ t₂ ht₂))
  have hbound_corr :
      (R : ℝ) * ‖corr 0‖ +
        2 * ∑ r ∈ Finset.Ico 1 R, ((R - r : ℕ) : ℝ) * (‖corr r‖ + ((r * K : ℕ) : ℝ)) ≤
      2 * (R : ℝ) * ∑ r ∈ Finset.range R, ‖corr r‖ +
        (1 / 3 : ℝ) * (R : ℝ) ^ 3 * (K : ℝ) := by
    have hsplit_r :
        ∑ r ∈ Finset.Ico 1 R, ((R - r : ℕ) : ℝ) * (‖corr r‖ + ((r * K : ℕ) : ℝ)) =
        (∑ r ∈ Finset.Ico 1 R, ((R - r : ℕ) : ℝ) * ‖corr r‖) +
        (∑ r ∈ Finset.Ico 1 R, ((R - r : ℕ) : ℝ) * ((r * K : ℕ) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _; ring
    rw [hsplit_r]
    have hpart1 : (∑ r ∈ Finset.Ico 1 R, ((R - r : ℕ) : ℝ) * ‖corr r‖) ≤
        (R : ℝ) * ∑ r ∈ Finset.Ico 1 R, ‖corr r‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro r hr
      have hle : ((R - r : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.sub_le R r
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    have hpart2 : (∑ r ∈ Finset.Ico 1 R, ((R - r : ℕ) : ℝ) * ((r * K : ℕ) : ℝ)) =
        (R : ℝ) * (K : ℝ) * (((R : ℝ) ^ 2 - 1) / 6) := by
      rw [← sum_vdc_weight R hR, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r hr
      have hrlt : r ≤ R := le_of_lt (Finset.mem_Ico.mp hr).2
      rw [Nat.cast_sub hrlt, Nat.cast_mul]
      field_simp [hRpos.ne']
    have hrange_split : Finset.range R = insert 0 (Finset.Ico 1 R) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hcorr_split : ∑ r ∈ Finset.range R, ‖corr r‖ = ‖corr 0‖ + ∑ r ∈ Finset.Ico 1 R, ‖corr r‖ := by
      rw [hrange_split, Finset.sum_insert (by simp)]
    rw [hpart2, hcorr_split]
    have hKnn : (0 : ℝ) ≤ (K : ℝ) := by positivity
    have hcorr0_nn : 0 ≤ ‖corr 0‖ := norm_nonneg _
    nlinarith
  have hfinal : (R : ℝ) ^ 2 * ‖∑ m ∈ Finset.range N₁, G (m : ℤ)‖ ^ 2 ≤
      (2 * (M₁ : ℝ)) * (2 * (R : ℝ) * ∑ r ∈ Finset.range R, ‖corr r‖ +
        (1 / 3 : ℝ) * (R : ℝ) ^ 3 * (K : ℝ)) := by
    calc (R : ℝ) ^ 2 * ‖∑ m ∈ Finset.range N₁, G (m : ℤ)‖ ^ 2
        ≤ (I.card : ℝ) * ∑ m ∈ I, ‖∑ t ∈ Finset.range R, g (m + (t * K : ℕ))‖ ^ 2 := hCS
      _ ≤ (2 * (M₁ : ℝ)) * ∑ m ∈ I, ‖∑ t ∈ Finset.range R, g (m + (t * K : ℕ))‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hI_card (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      _ ≤ (2 * (M₁ : ℝ)) * (2 * (R : ℝ) * ∑ r ∈ Finset.range R, ‖corr r‖ +
            (1 / 3 : ℝ) * (R : ℝ) ^ 3 * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (hbound_sum.trans hbound_corr) (by positivity)
  have hR2pos : (0 : ℝ) < (R : ℝ) ^ 2 := by positivity
  rw [show (4 * (M₁ : ℝ) / (R : ℝ)) * ∑ r ∈ Finset.range R, ‖corr r‖ +
      (2 / 3 : ℝ) * (M₁ : ℝ) * (R : ℝ) * (K : ℝ) =
      ((2 * (M₁ : ℝ)) * (2 * (R : ℝ) * ∑ r ∈ Finset.range R, ‖corr r‖ +
        (1 / 3 : ℝ) * (R : ℝ) ^ 3 * (K : ℝ))) / (R : ℝ) ^ 2 by field_simp [hRpos.ne']; ring]
  rw [le_div_iff₀ hR2pos]
  linarith

/-! ## Section 4: `lem:gem3a-anorm` (a) — Submultiplicativity of the shifted Fourier `L¹` norm -/

/-- Shifted discrete Fourier `L¹` norm `‖g‖_ψ` on `{0, ..., 2^{B₀} - 1}`. -/
noncomputable def anorm (B₀ : ℕ) (ψ : ℝ) (g : ℕ → ℂ) : ℝ :=
  ∑ c ∈ Finset.range (2 ^ B₀),
    ‖((2 : ℂ) ^ B₀)⁻¹ *
      ∑ x ∈ Finset.range (2 ^ B₀), g x * ee ((x : ℝ) * ((c : ℝ) + ψ) / (2 : ℝ) ^ B₀)‖

private lemma sum_range_cyclic_shift (N₀ : ℕ) (hN₀_pos : 0 < N₀) (c' : ℕ) (hc'lt : c' < N₀)
    (F : ℕ → ℝ) :
    ∑ c ∈ Finset.range N₀, F ((c + N₀ - c') % N₀) = ∑ c ∈ Finset.range N₀, F c := by
  refine Finset.sum_bij (fun c _ => (c + N₀ - c') % N₀) ?_ ?_ ?_ ?_
  · intro c _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN₀_pos)
  · intro c₁ hc₁ c₂ hc₂ heq
    have h1 : c₁ < N₀ := Finset.mem_range.mp hc₁
    have h2 : c₂ < N₀ := Finset.mem_range.mp hc₂
    by_cases hle1 : c' ≤ c₁ <;> by_cases hle2 : c' ≤ c₂
    · have e1 : (c₁ + N₀ - c') % N₀ = c₁ - c' := by
        rw [show c₁ + N₀ - c' = (c₁ - c') + N₀ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have e2 : (c₂ + N₀ - c') % N₀ = c₂ - c' := by
        rw [show c₂ + N₀ - c' = (c₂ - c') + N₀ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
    · have e1 : (c₁ + N₀ - c') % N₀ = c₁ - c' := by
        rw [show c₁ + N₀ - c' = (c₁ - c') + N₀ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have e2 : (c₂ + N₀ - c') % N₀ = c₂ + N₀ - c' := Nat.mod_eq_of_lt (by omega)
      omega
    · have e1 : (c₁ + N₀ - c') % N₀ = c₁ + N₀ - c' := Nat.mod_eq_of_lt (by omega)
      have e2 : (c₂ + N₀ - c') % N₀ = c₂ - c' := by
        rw [show c₂ + N₀ - c' = (c₂ - c') + N₀ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
    · have e1 : (c₁ + N₀ - c') % N₀ = c₁ + N₀ - c' := Nat.mod_eq_of_lt (by omega)
      have e2 : (c₂ + N₀ - c') % N₀ = c₂ + N₀ - c' := Nat.mod_eq_of_lt (by omega)
      omega
  · intro d hd
    have hdlt : d < N₀ := Finset.mem_range.mp hd
    refine ⟨(d + c') % N₀, Finset.mem_range.mpr (Nat.mod_lt _ hN₀_pos), ?_⟩
    by_cases hsum : d + c' < N₀
    · rw [Nat.mod_eq_of_lt hsum, show d + c' + N₀ - c' = d + N₀ by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hdlt]
    · have hmod : (d + c') % N₀ = d + c' - N₀ := by
        have h1 : d + c' = (d + c' - N₀) + N₀ := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show d + c' - N₀ + N₀ - c' = d by omega, Nat.mod_eq_of_lt hdlt]
  · intro _ _; rfl

private lemma dft_inv_range (N₀ : ℕ) (hN₀_pos : 0 < N₀) (g₁ : ℕ → ℂ)
    {x : ℕ} (hx : x ∈ Finset.range N₀) :
    g₁ x = ∑ c' ∈ Finset.range N₀,
      (((N₀ : ℂ))⁻¹ * ∑ y ∈ Finset.range N₀, g₁ y * ee ((y : ℝ) * (c' : ℝ) / (N₀ : ℝ))) *
        ee (-((x : ℝ) * (c' : ℝ) / (N₀ : ℝ))) := by
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  have hterm : ∀ y ∈ Finset.range N₀,
      (∑ c' ∈ Finset.range N₀,
        (N₀ : ℂ)⁻¹ * (g₁ y * (ee ((y : ℝ) * (c' : ℝ) / (N₀ : ℝ)) *
          ee (-((x : ℝ) * (c' : ℝ) / (N₀ : ℝ)))))) =
      if y = x then g₁ x else 0 := by
    intro y hy
    have hpull :
        (∑ c' ∈ Finset.range N₀,
          (N₀ : ℂ)⁻¹ * (g₁ y * (ee ((y : ℝ) * (c' : ℝ) / (N₀ : ℝ)) *
            ee (-((x : ℝ) * (c' : ℝ) / (N₀ : ℝ)))))) =
        g₁ y * ((N₀ : ℂ)⁻¹ * ∑ c' ∈ Finset.range N₀,
          ee ((c' : ℝ) * ((y : ℝ) - (x : ℝ)) / (N₀ : ℝ))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c' _
      rw [← ee_add]
      have harg : (y : ℝ) * (c' : ℝ) / (N₀ : ℝ) + -((x : ℝ) * (c' : ℝ) / (N₀ : ℝ)) =
          (c' : ℝ) * ((y : ℝ) - (x : ℝ)) / (N₀ : ℝ) := by ring
      rw [harg]; ring
    rw [hpull, char_orthogonality_mod N₀ hN₀_pos y x]
    have hylt : y < N₀ := Finset.mem_range.mp hy
    have hxlt : x < N₀ := Finset.mem_range.mp hx
    rw [Nat.mod_eq_of_lt hylt, Nat.mod_eq_of_lt hxlt]
    split_ifs with hxy
    · subst hxy; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hx]

private lemma dft_conv_range (N₀ : ℕ) (hN₀_pos : 0 < N₀) (ψ : ℝ) (g₁ g₂ : ℕ → ℂ)
    {c : ℕ} (hc : c ∈ Finset.range N₀) :
    ((N₀ : ℂ))⁻¹ * ∑ x ∈ Finset.range N₀,
      (g₁ x * g₂ x) * ee ((x : ℝ) * ((c : ℝ) + ψ) / (N₀ : ℝ)) =
    ∑ c' ∈ Finset.range N₀,
      (((N₀ : ℂ))⁻¹ * ∑ y ∈ Finset.range N₀, g₁ y * ee ((y : ℝ) * (c' : ℝ) / (N₀ : ℝ))) *
      (((N₀ : ℂ))⁻¹ * ∑ x ∈ Finset.range N₀,
        g₂ x * ee ((x : ℝ) * (((((c + N₀ - c') % N₀ : ℕ) : ℝ) + ψ)) / (N₀ : ℝ))) := by
  have hclt : c < N₀ := Finset.mem_range.mp hc
  have hrew : ∀ x ∈ Finset.range N₀,
      (g₁ x * g₂ x) * ee ((x : ℝ) * ((c : ℝ) + ψ) / (N₀ : ℝ)) =
      ∑ c' ∈ Finset.range N₀,
        (((N₀ : ℂ))⁻¹ * ∑ y ∈ Finset.range N₀, g₁ y * ee ((y : ℝ) * (c' : ℝ) / (N₀ : ℝ))) *
        (g₂ x * ee ((x : ℝ) * (((((c + N₀ - c') % N₀ : ℕ) : ℝ) + ψ)) / (N₀ : ℝ))) := by
    intro x hx
    rw [dft_inv_range N₀ hN₀_pos g₁ hx, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro c' hc'
    have hc'lt : c' < N₀ := Finset.mem_range.mp hc'
    have heq_ee :
        ee (-((x : ℝ) * (c' : ℝ) / (N₀ : ℝ))) * ee ((x : ℝ) * ((c : ℝ) + ψ) / (N₀ : ℝ)) =
        ee ((x : ℝ) * (((((c + N₀ - c') % N₀ : ℕ) : ℝ) + ψ)) / (N₀ : ℝ)) := by
      have hdvd : ∃ k : ℤ, (((c + N₀ - c') % N₀ : ℕ) : ℤ) - ((c : ℤ) - (c' : ℤ)) = (N₀ : ℤ) * k := by
        refine ⟨1 - (((c + N₀ - c') / N₀ : ℕ) : ℤ), ?_⟩
        have hrem : ((c + N₀ - c') % N₀ : ℕ) + (c + N₀ - c') / N₀ * N₀ = c + N₀ - c' :=
          Nat.mod_add_div' (c + N₀ - c') N₀
        have hremZ : (((c + N₀ - c') % N₀ : ℕ) : ℤ) + (((c + N₀ - c') / N₀ : ℕ) : ℤ) * (N₀ : ℤ) =
            (c : ℤ) + (N₀ : ℤ) - (c' : ℤ) := by omega
        linarith
      obtain ⟨k, hk⟩ := hdvd
      have hN₀R : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN₀_pos.ne'
      have hkR : ((((c + N₀ - c') % N₀ : ℕ) : ℝ)) - ((c : ℝ) - (c' : ℝ)) = (N₀ : ℝ) * (k : ℝ) := by
        have h := congrArg (Int.cast (R := ℝ)) hk
        push_cast at h; exact h
      have harg : (x : ℝ) * (((((c + N₀ - c') % N₀ : ℕ) : ℝ) + ψ)) / (N₀ : ℝ) =
          (-((x : ℝ) * (c' : ℝ) / (N₀ : ℝ)) + (x : ℝ) * ((c : ℝ) + ψ) / (N₀ : ℝ)) +
            (((x : ℤ) * k : ℤ) : ℝ) := by
        push_cast
        field_simp [hN₀R]
        linear_combination (x : ℝ) * hkR
      rw [harg, ee_add, ee_int ((x : ℤ) * k), mul_one, ← ee_add]
    calc (((N₀ : ℂ))⁻¹ * ∑ y ∈ Finset.range N₀, g₁ y * ee ((y : ℝ) * (c' : ℝ) / (N₀ : ℝ))) *
            ee (-((x : ℝ) * (c' : ℝ) / (N₀ : ℝ))) * g₂ x *
            ee ((x : ℝ) * ((c : ℝ) + ψ) / (N₀ : ℝ))
        = (((N₀ : ℂ))⁻¹ * ∑ y ∈ Finset.range N₀, g₁ y * ee ((y : ℝ) * (c' : ℝ) / (N₀ : ℝ))) *
            (g₂ x * (ee (-((x : ℝ) * (c' : ℝ) / (N₀ : ℝ))) *
              ee ((x : ℝ) * ((c : ℝ) + ψ) / (N₀ : ℝ)))) := by ring
      _ = (((N₀ : ℂ))⁻¹ * ∑ y ∈ Finset.range N₀, g₁ y * ee ((y : ℝ) * (c' : ℝ) / (N₀ : ℝ))) *
            (g₂ x * ee ((x : ℝ) * (((((c + N₀ - c') % N₀ : ℕ) : ℝ) + ψ)) / (N₀ : ℝ))) := by
          rw [heq_ee]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c' _
  rw [← Finset.mul_sum, mul_left_comm]

private lemma anorm_mul_le_gen (N₀ : ℕ) (hN₀_pos : 0 < N₀) (ψ : ℝ) (g₁ g₂ : ℕ → ℂ) :
    (∑ c ∈ Finset.range N₀,
      ‖((N₀ : ℂ))⁻¹ * ∑ x ∈ Finset.range N₀,
        (g₁ x * g₂ x) * ee ((x : ℝ) * ((c : ℝ) + ψ) / (N₀ : ℝ))‖) ≤
    (∑ c ∈ Finset.range N₀,
      ‖((N₀ : ℂ))⁻¹ * ∑ x ∈ Finset.range N₀, g₁ x * ee ((x : ℝ) * (c : ℝ) / (N₀ : ℝ))‖) *
    (∑ c ∈ Finset.range N₀,
      ‖((N₀ : ℂ))⁻¹ * ∑ x ∈ Finset.range N₀, g₂ x * ee ((x : ℝ) * ((c : ℝ) + ψ) / (N₀ : ℝ))‖) := by
  let gh1 : ℕ → ℂ := fun c =>
    ((N₀ : ℂ))⁻¹ * ∑ x ∈ Finset.range N₀, g₁ x * ee ((x : ℝ) * (c : ℝ) / (N₀ : ℝ))
  let G2 : ℕ → ℂ := fun c =>
    ((N₀ : ℂ))⁻¹ * ∑ x ∈ Finset.range N₀, g₂ x * ee ((x : ℝ) * ((c : ℝ) + ψ) / (N₀ : ℝ))
  calc ∑ c ∈ Finset.range N₀,
        ‖((N₀ : ℂ))⁻¹ * ∑ x ∈ Finset.range N₀,
          (g₁ x * g₂ x) * ee ((x : ℝ) * ((c : ℝ) + ψ) / (N₀ : ℝ))‖
      ≤ ∑ c ∈ Finset.range N₀, ∑ c' ∈ Finset.range N₀, ‖gh1 c'‖ * ‖G2 ((c + N₀ - c') % N₀)‖ := by
        apply Finset.sum_le_sum; intro c hc
        rw [dft_conv_range N₀ hN₀_pos ψ g₁ g₂ hc]
        calc ‖∑ c' ∈ Finset.range N₀, gh1 c' * G2 ((c + N₀ - c') % N₀)‖
            ≤ ∑ c' ∈ Finset.range N₀, ‖gh1 c' * G2 ((c + N₀ - c') % N₀)‖ := norm_sum_le _ _
          _ = ∑ c' ∈ Finset.range N₀, ‖gh1 c'‖ * ‖G2 ((c + N₀ - c') % N₀)‖ := by
              simp_rw [norm_mul]
    _ = ∑ c' ∈ Finset.range N₀, ‖gh1 c'‖ * ∑ c ∈ Finset.range N₀, ‖G2 ((c + N₀ - c') % N₀)‖ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro c' _; rw [← Finset.mul_sum]
    _ = (∑ c' ∈ Finset.range N₀, ‖gh1 c'‖) * (∑ c ∈ Finset.range N₀, ‖G2 c‖) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro c' hc'
        have hshift : (∑ c ∈ Finset.range N₀, ‖G2 ((c + N₀ - c') % N₀)‖) = ∑ c ∈ Finset.range N₀, ‖G2 c‖ :=
          sum_range_cyclic_shift N₀ hN₀_pos c' (Finset.mem_range.mp hc') (fun d => ‖G2 d‖)
        rw [hshift]

/-- **D2 Lemma `lem:gem3a-anorm` (a)**: `‖g₁ g₂‖_ψ ≤ ‖g₁‖_0 ‖g₂‖_ψ`. -/
theorem anorm_mul_le (B₀ : ℕ) (ψ : ℝ) (g₁ g₂ : ℕ → ℂ) :
    anorm B₀ ψ (fun x => g₁ x * g₂ x) ≤ anorm B₀ 0 g₁ * anorm B₀ ψ g₂ := by
  have h := anorm_mul_le_gen (2 ^ B₀) (by positivity) ψ g₁ g₂
  simpa only [anorm, add_zero, Nat.cast_pow, Nat.cast_ofNat] using h

/-! ## Axiom audit -/

#print axioms E_beta_eq_fourier
#print axioms abs_E_beta_le_gamma_sum
#print axioms allOnesErr_eq_integral
#print axioms abs_allOnesErr_le_integral
#print axioms gallagher_sobolev
#print axioms vdc_ineq
#print axioms anorm_mul_le

end DigitSums.D2Gem3aCore
