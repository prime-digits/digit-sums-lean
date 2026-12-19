import Mathlib
import DigitSums.H1A.GapLetterZFR
import DigitSums.H1A.GapLetterStrip
/-!
# Major arcs: primes in short intervals for all characters modulo `2^k`

`major_arc`: from the published inputs (`GapLetter.Inputs`), there are `c > 0`, `C`, `D` with
`Σ_{χ mod 2^k} ‖ψ(x+y, χ) − ψ(x, χ) − E₀(χ) y‖ ≤ C y (log x)^D (x^{−1/50} + e^{−c log x / X(log x)})`
for `x ≥ 3^{100}`, `2^k ≤ x^{1/100}`, `x^{99/100} ≤ y ≤ x`, where `X(ℓ) = (ℓ log 2ℓ)^{3/4}`.
With `x ≍ 2^n` the saving is `exp(−c' n^{1/4}/(log 2n)^{3/4}) = exp(−c' Z_*)`.

This is v4.3 ll. 966–1004 ("One denominator small": truncated explicit formula at `T = x^{1/25}`,
zeros left of `1/2` by the local count, zeros right of `1/2` by Montgomery's all-conductor
density summed over width-`1/log x` strips, and the zero-free region `zfr_two_power`).
The sum over *all* characters mod `2^k` (not each character separately) is what the
expansion of a periodic weight into characters needs (coefficients `≤ 1`).
-/

namespace GapLetter

open Complex H4P.HL.D.Inputs.MV07
open scoped Classical

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

theorem card_dc_le (k : ℕ) :
    (Fintype.card (DirichletCharacter ℂ (2 ^ k)) : ℝ) ≤ (2 : ℝ) ^ k := by
  haveI : NeZero (2 ^ k) := ⟨by positivity⟩
  rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  exact_mod_cast Nat.totient_le _

/-- The explicit-formula decomposition of a short-interval character sum. -/
theorem decomp {q : ℕ} (χ : DirichletCharacter ℂ q) (E₁ : ℝ → ℂ) (E₂ : ℝ → ℝ → ℂ) (x y T : ℝ)
    (h1 : psiChi χ (x + y) = E0 χ * ((x + y : ℝ) : ℂ) - zeroTerm χ (x + y) T + E₁ (x + y) +
      E₂ (x + y) T)
    (h2 : psiChi χ x = E0 χ * (x : ℂ) - zeroTerm χ x T + E₁ x + E₂ x T) :
    ‖psiChi χ (x + y) - psiChi χ x - E0 χ * (y : ℂ)‖ ≤
      ‖zeroTerm χ (x + y) T - zeroTerm χ x T‖ + ‖E₁ (x + y) - E₁ x‖ + ‖E₂ (x + y) T‖ +
        ‖E₂ x T‖ := by
  rw [h1, h2]
  have e : E0 χ * ((x + y : ℝ) : ℂ) - zeroTerm χ (x + y) T + E₁ (x + y) + E₂ (x + y) T -
      (E0 χ * (x : ℂ) - zeroTerm χ x T + E₁ x + E₂ x T) - E0 χ * (y : ℂ) =
      -(zeroTerm χ (x + y) T - zeroTerm χ x T) + (E₁ (x + y) - E₁ x) + E₂ (x + y) T -
        E₂ x T := by push_cast; ring
  rw [e]
  refine le_trans (norm_sub_le _ _) ?_
  refine add_le_add (le_trans (norm_add_le _ _) (add_le_add (le_trans (norm_add_le _ _)
    (add_le_add (by rw [norm_neg]) le_rfl)) le_rfl)) le_rfl

theorem E1_diff_le (E₁ : ℝ → ℂ) {a b c V : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hV : 0 ≤ V)
    (h : eVariationOn E₁ (Set.Icc c b) ≤ ENNReal.ofReal V) : ‖E₁ b - E₁ a‖ ≤ V := by
  have h1 := eVariationOn.edist_le E₁ (s := Set.Icc c b) (x := a) (y := b)
    ⟨hca, hab⟩ ⟨hca.trans hab, le_rfl⟩
  have h2 : edist (E₁ a) (E₁ b) ≤ ENNReal.ofReal V := h1.trans h
  rw [edist_le_ofReal hV, dist_eq_norm, norm_sub_rev] at h2
  exact h2

/-! ## Numerical facts for `x ≥ 3^100` -/

theorem rpow_le_self_of {x a : ℝ} (hx : 1 ≤ x) (ha : a ≤ 1) : x ^ a ≤ x := by
  simpa using Real.rpow_le_rpow_of_exponent_le hx ha

theorem rpow_eq_exp {x a : ℝ} (hx : 0 < x) : x ^ a = Real.exp (a * Real.log x) := by
  rw [Real.rpow_def_of_pos hx, mul_comm]

theorem one_add_le_rpow {x a : ℝ} (hx : 0 < x) : 1 + a * Real.log x ≤ x ^ a := by
  rw [rpow_eq_exp hx]; linarith [Real.add_one_le_exp (a * Real.log x)]

theorem log_le_mul_log {x z : ℝ} (hx : 1 ≤ x) (hz : 0 < z) (m : ℕ) (h : z ≤ x ^ m) :
    Real.log z ≤ m * Real.log x := by
  rw [← Real.log_pow]; exact Real.log_le_log hz h

set_option maxHeartbeats 4000000 in
/-- **Major-arc theorem** (short intervals, all characters modulo `2^k`). -/
theorem major_arc (hin : Inputs) :
    ∃ c > (0 : ℝ), ∃ (C : ℝ) (D : ℕ), ∀ (k : ℕ) (x y : ℝ), Real.exp 200 ≤ x →
      (2 : ℝ) ^ k ≤ x ^ (1 / 100 : ℝ) → x ^ (99 / 100 : ℝ) ≤ y → y ≤ x →
      ∑ χ : DirichletCharacter ℂ (2 ^ k), ‖psiChi χ (x + y) - psiChi χ x - E0 χ * (y : ℂ)‖ ≤
        C * y * Real.log x ^ D *
          (x ^ (-(1 / 50) : ℝ) + Real.exp (-(c * Real.log x / Xz (Real.log x)))) := by
  obtain ⟨A, hA, hMV⟩ := hin.mv1212 2 (by norm_num)
  obtain ⟨CR, hCR, hcnt⟩ := zbox_count hin.rvm
  obtain ⟨B, Cm, hB, hstrip⟩ := strip_bound hin.mont
  obtain ⟨cZ, hcZ, hzfr⟩ := zfr_two_power hin.iwa hin.ford
  set D : ℕ := ⌈max Cm 0⌉₊ + 2 with hD
  refine ⟨cZ / 2, by positivity, (77 * A + 3 * CR) + Real.exp 1 * B, D, ?_⟩
  intro k x y hx hq hy hyx
  haveI : NeZero (2 ^ k) := ⟨by positivity⟩
  -- basic sizes
  set L := Real.log x with hL
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 200) hx
  have hL100 : 200 ≤ L := by rw [hL, Real.le_log_iff_exp_le hx0]; exact hx
  have hx1 : 1 ≤ x := by
    have := one_add_le_rpow (a := 1) hx0; rw [Real.rpow_one] at this; linarith
  have hx2 : 2 ≤ x := by
    have := one_add_le_rpow (a := 1) hx0; rw [Real.rpow_one] at this; linarith
  set T := x ^ (1 / 25 : ℝ) with hT
  have hT81 : 9 ≤ T := by have := one_add_le_rpow (a := 1 / 25) hx0; rw [← hL] at this; linarith
  have hTx : T ≤ x := rpow_le_self_of hx1 (by norm_num)
  set q : ℝ := (2 : ℝ) ^ k with hqdef
  have hq1 : 1 ≤ q := one_le_pow₀ (by norm_num)
  have hqx : q ≤ x := le_trans hq (rpow_le_self_of hx1 (by norm_num))
  have hy0 : 0 ≤ y := le_trans (Real.rpow_nonneg hx0.le _) hy
  have hxy2 : x + y ≤ 2 * x := by linarith
  have h2x : 2 * x ≤ x ^ 2 := by nlinarith
  have hpowx : ∀ a b : ℝ, a ≤ b → x ^ a ≤ x ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hx1 h
  have hmulx : ∀ a b : ℝ, x ^ a * x ^ b = x ^ (a + b) := fun a b => (Real.rpow_add hx0 a b).symm
  have hL1 : 1 ≤ L := by linarith
  -- logs
  have hlogE1 : Real.log ((x + y) * q) ≤ 3 * L := by
    have := log_le_mul_log hx1 (mul_pos (by linarith) (by linarith)) 3 (show (x + y) * q ≤ x ^ 3 by
      calc (x + y) * q ≤ (2 * x) * x := mul_le_mul hxy2 hqx (by linarith) (by linarith)
        _ ≤ x ^ 2 * x := mul_le_mul_of_nonneg_right h2x hx0.le
        _ = x ^ 3 := by ring)
    push_cast at this; linarith
  have hlogz : ∀ z, x ≤ z → z ≤ x + y → Real.log z ≤ 2 * L := by
    intro z hz1 hz2
    have := log_le_mul_log hx1 (by linarith) 2 (by linarith)
    push_cast at this; linarith
  have hlogzTq : ∀ z, x ≤ z → z ≤ x + y → Real.log (z * T * q) ≤ 4 * L := by
    intro z hz1 hz2
    have := log_le_mul_log hx1 (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) 4
      (show z * T * q ≤ x ^ 4 by
      calc z * T * q ≤ (x ^ 2 * x) * x := by
            apply mul_le_mul (mul_le_mul (by linarith) hTx (by positivity) (by positivity)) hqx
              (by positivity) (by positivity)
        _ = x ^ 4 := by ring)
    push_cast at this; linarith
  have hzT : ∀ z, z ≤ x + y → z / T ≤ 2 * x ^ (24 / 25 : ℝ) := by
    intro z hz
    have hxT : x / T = x ^ (24 / 25 : ℝ) := by
      rw [hT, div_eq_iff (by positivity), hmulx]; norm_num
    calc z / T ≤ (2 * x) / T := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * x ^ (24 / 25 : ℝ) := by rw [mul_div_assoc, hxT]
  -- per-character data
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hT3 : (3 : ℝ) ≤ T := by linarith
  have hfinχ : ∀ χ : DirichletCharacter ℂ (2 ^ k), (zbox χ.primitiveCharacter T).Finite := by
    intro χ
    haveI : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
    exact (hcnt χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive T
      (by linarith)).fst
  have hcntχ : ∀ χ : DirichletCharacter ℂ (2 ^ k),
      ∑ ρ ∈ (hfinχ χ).toFinset, (zmult χ.primitiveCharacter ρ : ℝ) ≤ 3 * T * CR * L := by
    intro χ
    haveI : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
    have h := (hcnt χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive T
      (by linarith)).snd
    have hd : (χ.conductor : ℝ) ≤ q := by
      have := Nat.le_of_dvd (by positivity) χ.conductor_dvd_level
      rw [hqdef]; exact_mod_cast this
    have hlog : Real.log (χ.conductor * (T + 2)) ≤ L := by
      have := log_le_mul_log hx1 (by
        have : (1 : ℝ) ≤ χ.conductor := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (DirichletCharacter.conductor_ne_zero χ)
        positivity) 1 (show (χ.conductor : ℝ) * (T + 2) ≤ x ^ 1 by
        have h1 : (χ.conductor : ℝ) * (T + 2) ≤ x ^ (1 / 100 : ℝ) * (2 * x ^ (1 / 25 : ℝ)) :=
          mul_le_mul (le_trans hd hq) (by linarith) (by positivity) (by positivity)
        have h2 : x ^ (1 / 100 : ℝ) * (2 * x ^ (1 / 25 : ℝ)) = 2 * x ^ (1 / 20 : ℝ) := by
          rw [mul_left_comm, hmulx]; norm_num
        have h3 : 2 * x ^ (1 / 20 : ℝ) ≤ x ^ 1 := by
          have h4 : x ^ (1 / 20 : ℝ) * x ^ (19 / 20 : ℝ) = x ^ (1 : ℝ) := by
            rw [hmulx]; norm_num
          have h5 : 2 ≤ x ^ (19 / 20 : ℝ) := by
            have := one_add_le_rpow (a := 19 / 20) hx0; rw [← hL] at this; linarith
          rw [Real.rpow_one] at h4
          rw [pow_one]
          nlinarith [Real.rpow_nonneg hx0.le (1 / 20 : ℝ)]
        linarith)
      simpa using this
    calc ∑ ρ ∈ (hfinχ χ).toFinset, (zmult χ.primitiveCharacter ρ : ℝ)
        ≤ (2 * T + 1) * CR * Real.log (χ.conductor * (T + 2)) := h
      _ ≤ (3 * T) * CR * L := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hCR) hlog
          · apply Real.log_nonneg
            have : (1 : ℝ) ≤ χ.conductor := by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr (DirichletCharacter.conductor_ne_zero χ)
            nlinarith
          · positivity
  -- the key small-power comparisons, `u = x^{-1/50}`
  set u := x ^ (-(1 / 50) : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hx0.le _
  have hP1 : x ^ (1 / 100 : ℝ) ≤ y * u := by
    have : x ^ (1 / 100 : ℝ) = x ^ (3 / 100 : ℝ) * u := by rw [hu, hmulx]; norm_num
    rw [this]
    apply mul_le_mul_of_nonneg_right _ hu0
    exact le_trans (hpowx _ _ (by norm_num)) hy
  have hP2 : x ^ (1 / 100 : ℝ) * x ^ (24 / 25 : ℝ) ≤ y * u := by
    rw [hmulx, show (1 / 100 : ℝ) + 24 / 25 = 99 / 100 + (-(1 / 50)) by norm_num, ← hmulx]
    exact mul_le_mul_of_nonneg_right hy hu0
  have hP3 : x ^ (1 / 100 : ℝ) * (x ^ (-(1 / 2) : ℝ) * T) ≤ u := by
    rw [hT, hmulx, hmulx]; exact hpowx _ _ (by norm_num)
  have hsmall : x ^ (1 / 100 : ℝ) * (2 * x ^ (1 / 25 : ℝ)) ≤ x := by
    have h2 : x ^ (1 / 100 : ℝ) * (2 * x ^ (1 / 25 : ℝ)) = 2 * x ^ (1 / 20 : ℝ) := by
      rw [mul_left_comm, hmulx]; norm_num
    have h4 : x ^ (1 / 20 : ℝ) * x ^ (19 / 20 : ℝ) = x := by
      rw [hmulx]; norm_num
    have h5 : 2 ≤ x ^ (19 / 20 : ℝ) := by
      have := one_add_le_rpow (a := 19 / 20) hx0; rw [← hL] at this; linarith
    rw [h2]; nlinarith [Real.rpow_nonneg hx0.le (1 / 20 : ℝ)]
  -- per-character bound
  have hper : ∀ χ : DirichletCharacter ℂ (2 ^ k),
      ‖psiChi χ (x + y) - psiChi χ x - E0 χ * (y : ℂ)‖ ≤
        y * ∑ ρ ∈ (hfinχ χ).toFinset.filter (fun ρ => 1 / 2 ≤ ρ.re),
            (zmult χ.primitiveCharacter ρ : ℝ) * x ^ (ρ.re - 1) +
          (y * (x ^ (-(1 / 2) : ℝ) * T) * (3 * CR * L) + 9 * A * L ^ 2 +
            2 * (A * (2 * L + 32 * x ^ (24 / 25 : ℝ) * L ^ 2))) := by
    intro χ
    obtain ⟨E₁, E₂, heq, hvar, hE2, -⟩ := hMV (2 ^ k) Nat.one_le_two_pow χ
    have hqc : (((2 ^ k : ℕ)) : ℝ) = q := by rw [hqdef]; push_cast; ring
    have hdec := decomp χ E₁ E₂ x y T (heq (x + y) T (by linarith) hT2) (heq x T (by linarith) hT2)
    -- zeros
    have hz := zeroTerm_diff_le χ hx1 hy0 (hfinχ χ)
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun ρ => 1 / 2 ≤ ρ.re)] at hz
    have hlow : ∑ ρ ∈ (hfinχ χ).toFinset.filter (fun ρ => ¬ 1 / 2 ≤ ρ.re),
        (zmult χ.primitiveCharacter ρ : ℝ) * x ^ (ρ.re - 1) ≤
          x ^ (-(1 / 2) : ℝ) * (3 * T * CR * L) := by
      calc ∑ ρ ∈ (hfinχ χ).toFinset.filter (fun ρ => ¬ 1 / 2 ≤ ρ.re),
            (zmult χ.primitiveCharacter ρ : ℝ) * x ^ (ρ.re - 1)
          ≤ ∑ ρ ∈ (hfinχ χ).toFinset.filter (fun ρ => ¬ 1 / 2 ≤ ρ.re),
            (zmult χ.primitiveCharacter ρ : ℝ) * x ^ (-(1 / 2) : ℝ) := by
            refine Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Finset.mem_filter] at hρ
            exact hpowx _ _ (by linarith [hρ.2])
        _ ≤ ∑ ρ ∈ (hfinχ χ).toFinset, (zmult χ.primitiveCharacter ρ : ℝ) * x ^ (-(1 / 2) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ = x ^ (-(1 / 2) : ℝ) * ∑ ρ ∈ (hfinχ χ).toFinset, (zmult χ.primitiveCharacter ρ : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ x ^ (-(1 / 2) : ℝ) * (3 * T * CR * L) :=
            mul_le_mul_of_nonneg_left (hcntχ χ) (by positivity)
    -- E₁
    have hE1 : ‖E₁ (x + y) - E₁ x‖ ≤ 9 * A * L ^ 2 := by
      have hv := hvar (x + y) (by linarith)
      have hlogq : Real.log ((x + y) * ((2 ^ k : ℕ) : ℝ)) ^ 2 ≤ (3 * L) ^ 2 := by
        rw [hqc]
        have h0 : 0 ≤ Real.log ((x + y) * q) := Real.log_nonneg (by nlinarith)
        exact pow_le_pow_left₀ h0 hlogE1 2
      have := E1_diff_le E₁ (a := x) (b := x + y) (c := 2) (by linarith) (by linarith) (by positivity) hv
      nlinarith
    -- E₂
    have hE2b : ∀ z, x ≤ z → z ≤ x + y → ‖E₂ z T‖ ≤ A * (2 * L + 32 * x ^ (24 / 25 : ℝ) * L ^ 2) := by
      intro z hz1 hz2
      refine le_trans (hE2 z T (by linarith) hT2) ?_
      rw [hqc]
      apply mul_le_mul_of_nonneg_left _ hA.le
      have h1 := hlogz z hz1 hz2
      have h2 := hlogzTq z hz1 hz2
      have h3 := hzT z hz2
      have h0 : 0 ≤ Real.log (z * T * q) := Real.log_nonneg (by
        have : 1 ≤ z * T := by nlinarith
        nlinarith)
      have h4 : Real.log (z * T * q) ^ 2 ≤ (4 * L) ^ 2 := pow_le_pow_left₀ h0 h2 2
      have h5 : z / T * Real.log (z * T * q) ^ 2 ≤ (2 * x ^ (24 / 25 : ℝ)) * (4 * L) ^ 2 :=
        mul_le_mul h3 h4 (by positivity) (by positivity)
      nlinarith
    have hE2x := hE2b x le_rfl (by linarith)
    have hE2xy := hE2b (x + y) (by linarith) le_rfl
    have hzlow : y * ∑ ρ ∈ (hfinχ χ).toFinset.filter (fun ρ => ¬ 1 / 2 ≤ ρ.re),
        (zmult χ.primitiveCharacter ρ : ℝ) * x ^ (ρ.re - 1) ≤
          y * (x ^ (-(1 / 2) : ℝ) * T) * (3 * CR * L) := by
      calc _ ≤ y * (x ^ (-(1 / 2) : ℝ) * (3 * T * CR * L)) := mul_le_mul_of_nonneg_left hlow hy0
        _ = _ := by ring
    rw [mul_add] at hz
    linarith
  -- strip bound for the zeros right of `1/2`
  set η := cZ / Xz (Lz k T) with hη
  have hLz := Lz_ge (k := k) hT3
  have hLzL : Lz k T ≤ L := by
    unfold Lz; rw [hL]
    apply Real.log_le_log (by positivity)
    calc (2 : ℝ) ^ k * (T + 3) ≤ x ^ (1 / 100 : ℝ) * (2 * x ^ (1 / 25 : ℝ)) :=
          mul_le_mul hq (by rw [← hT]; linarith) (by positivity) (by positivity)
      _ ≤ x := hsmall
  have hηpos : 0 < η := div_pos hcZ (Xz_pos hLz)
  have hQT : (((2 : ℝ) ^ k) ^ 2 * T) ^ (3 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
    have h1 : ((2 : ℝ) ^ k) ^ 2 * T ≤ x ^ (3 / 50 : ℝ) := by
      calc ((2 : ℝ) ^ k) ^ 2 * T ≤ (x ^ (1 / 100 : ℝ)) ^ 2 * x ^ (1 / 25 : ℝ) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hq 2) le_rfl (by positivity)
              (by positivity)
        _ = x ^ (3 / 50 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, hmulx]; norm_num
    calc (((2 : ℝ) ^ k) ^ 2 * T) ^ (3 : ℝ) ≤ (x ^ (3 / 50 : ℝ)) ^ (3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = x ^ (9 / 50 : ℝ) := by rw [← Real.rpow_mul hx0.le]; norm_num
      _ ≤ x ^ (1 / 2 : ℝ) := hpowx _ _ (by norm_num)
  have hzf : ∀ χ : DirichletCharacter ℂ (2 ^ k), ∀ ρ ∈ zbox χ.primitiveCharacter T,
      η ≤ 1 - ρ.re := fun χ ρ hρ => hzfr k χ T hT3 ρ hρ.2.2.2 hρ.2.1 hρ.2.2.1
  have hex : Real.exp 1 ≤ x := le_trans (Real.exp_le_exp.mpr (by norm_num)) hx
  have hS := hstrip k T x η hT2 hex hηpos hQT hfinχ hzf
  -- the strip bound in final form
  have hlogQT1 : 1 ≤ Real.log ((2 : ℝ) ^ k * T) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : (9 : ℝ) ≤ (2 : ℝ) ^ k * T := by nlinarith
    linarith [Real.exp_one_lt_d9]
  have hlogQTL : Real.log ((2 : ℝ) ^ k * T) ≤ L := by
    rw [hL]; apply Real.log_le_log (by positivity)
    calc (2 : ℝ) ^ k * T ≤ x ^ (1 / 100 : ℝ) * (2 * x ^ (1 / 25 : ℝ)) :=
          mul_le_mul hq (by rw [← hT]; linarith) (by positivity) (by positivity)
      _ ≤ x := hsmall
  have hpowCm : Real.log ((2 : ℝ) ^ k * T) ^ Cm ≤ L ^ (⌈max Cm 0⌉₊) := by
    calc Real.log ((2 : ℝ) ^ k * T) ^ Cm ≤ Real.log ((2 : ℝ) ^ k * T) ^ (max Cm 0) :=
          Real.rpow_le_rpow_of_exponent_le hlogQT1 (le_max_left _ _)
      _ ≤ L ^ (max Cm 0) := Real.rpow_le_rpow (by linarith) hlogQTL (le_max_right _ _)
      _ ≤ L ^ ((⌈max Cm 0⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil _)
      _ = L ^ (⌈max Cm 0⌉₊) := Real.rpow_natCast _ _
  have hLD : L ^ (⌈max Cm 0⌉₊) * (L / 2 + 1) ≤ L ^ D := by
    rw [hD, pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  have hL2D : L ^ 2 ≤ L ^ D := pow_le_pow_right₀ hL1 (by omega)
  set E := Real.exp (-(cZ / 2 * L / Xz L)) with hE
  have hxη : x ^ (-(η / 2)) ≤ E := by
    rw [rpow_eq_exp hx0, hE, ← hL]
    apply Real.exp_le_exp.mpr
    have hX : Xz (Lz k T) ≤ Xz L := Xz_mono hLz hLzL
    have hXp := Xz_pos hLz
    have : cZ / Xz L ≤ η := div_le_div_of_nonneg_left hcZ.le hXp hX
    have : cZ / 2 * L / Xz L = (cZ / Xz L) / 2 * L := by ring
    rw [this]
    nlinarith
  have hzeroBig : ∑ χ : DirichletCharacter ℂ (2 ^ k),
      ∑ ρ ∈ (hfinχ χ).toFinset.filter (fun ρ => 1 / 2 ≤ ρ.re),
        (zmult χ.primitiveCharacter ρ : ℝ) * x ^ (ρ.re - 1) ≤
      Real.exp 1 * B * L ^ D * E := by
    refine le_trans hS ?_
    have h1 : Real.exp 1 * (B * Real.log ((2 : ℝ) ^ k * T) ^ Cm) * (L / 2 + 1) ≤
        Real.exp 1 * B * L ^ D := by
      have := mul_le_mul_of_nonneg_right hpowCm (show 0 ≤ L / 2 + 1 by linarith)
      have h2 := le_trans this hLD
      calc Real.exp 1 * (B * Real.log ((2 : ℝ) ^ k * T) ^ Cm) * (L / 2 + 1)
          = Real.exp 1 * B * (Real.log ((2 : ℝ) ^ k * T) ^ Cm * (L / 2 + 1)) := by ring
        _ ≤ Real.exp 1 * B * L ^ D :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    exact mul_le_mul h1 hxη (Real.rpow_nonneg hx0.le _) (by positivity)
  -- sum over characters
  have hcard := card_dc_le k
  set S := y * (x ^ (-(1 / 2) : ℝ) * T) * (3 * CR * L) + 9 * A * L ^ 2 +
    2 * (A * (2 * L + 32 * x ^ (24 / 25 : ℝ) * L ^ 2)) with hSdef
  have hS0 : 0 ≤ S := by positivity
  have hcardS : (Fintype.card (DirichletCharacter ℂ (2 ^ k)) : ℝ) * S ≤
      (77 * A + 3 * CR) * L ^ 2 * (y * u) := by
    have hc1 : (Fintype.card (DirichletCharacter ℂ (2 ^ k)) : ℝ) ≤ x ^ (1 / 100 : ℝ) :=
      le_trans hcard hq
    refine le_trans (mul_le_mul_of_nonneg_right hc1 hS0) ?_
    rw [hSdef]
    have e1 : x ^ (1 / 100 : ℝ) * (y * (x ^ (-(1 / 2) : ℝ) * T) * (3 * CR * L)) =
        y * (x ^ (1 / 100 : ℝ) * (x ^ (-(1 / 2) : ℝ) * T)) * (3 * CR * L) := by ring
    have e2 : x ^ (1 / 100 : ℝ) * (2 * (A * (2 * L + 32 * x ^ (24 / 25 : ℝ) * L ^ 2))) =
        4 * A * L * x ^ (1 / 100 : ℝ) +
          64 * A * L ^ 2 * (x ^ (1 / 100 : ℝ) * x ^ (24 / 25 : ℝ)) := by ring
    rw [mul_add, mul_add, e1, e2]
    have hyP3 : y * (x ^ (1 / 100 : ℝ) * (x ^ (-(1 / 2) : ℝ) * T)) ≤ y * u :=
      mul_le_mul_of_nonneg_left hP3 hy0
    have hyu : 0 ≤ y * u := mul_nonneg hy0 hu0
    have hLL : L ≤ L ^ 2 := by nlinarith
    have t1 : y * (x ^ (1 / 100 : ℝ) * (x ^ (-(1 / 2) : ℝ) * T)) * (3 * CR * L) ≤
        3 * CR * L ^ 2 * (y * u) := by
      calc _ ≤ (y * u) * (3 * CR * L) := mul_le_mul_of_nonneg_right hyP3 (by positivity)
        _ ≤ (y * u) * (3 * CR * L ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) hyu
        _ = _ := by ring
    have t2 : x ^ (1 / 100 : ℝ) * (9 * A * L ^ 2) ≤ 9 * A * L ^ 2 * (y * u) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hP1 (by positivity)
    have t3 : 4 * A * L * x ^ (1 / 100 : ℝ) ≤ 4 * A * L ^ 2 * (y * u) := by
      calc 4 * A * L * x ^ (1 / 100 : ℝ) ≤ 4 * A * L ^ 2 * x ^ (1 / 100 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hP1 (by positivity)
    have t4 : 64 * A * L ^ 2 * (x ^ (1 / 100 : ℝ) * x ^ (24 / 25 : ℝ)) ≤
        64 * A * L ^ 2 * (y * u) := mul_le_mul_of_nonneg_left hP2 (by positivity)
    nlinarith
  calc ∑ χ : DirichletCharacter ℂ (2 ^ k), ‖psiChi χ (x + y) - psiChi χ x - E0 χ * (y : ℂ)‖
      ≤ ∑ χ : DirichletCharacter ℂ (2 ^ k),
          (y * ∑ ρ ∈ (hfinχ χ).toFinset.filter (fun ρ => 1 / 2 ≤ ρ.re),
            (zmult χ.primitiveCharacter ρ : ℝ) * x ^ (ρ.re - 1) + S) :=
        Finset.sum_le_sum fun χ _ => hper χ
    _ = y * ∑ χ : DirichletCharacter ℂ (2 ^ k),
          ∑ ρ ∈ (hfinχ χ).toFinset.filter (fun ρ => 1 / 2 ≤ ρ.re),
            (zmult χ.primitiveCharacter ρ : ℝ) * x ^ (ρ.re - 1) +
          (Fintype.card (DirichletCharacter ℂ (2 ^ k)) : ℝ) * S := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ ≤ y * (Real.exp 1 * B * L ^ D * E) + (77 * A + 3 * CR) * L ^ 2 * (y * u) :=
        add_le_add (mul_le_mul_of_nonneg_left hzeroBig hy0) hcardS
    _ ≤ ((77 * A + 3 * CR) + Real.exp 1 * B) * y * L ^ D * (u + E) := by
        have hE0 : 0 ≤ E := (Real.exp_pos _).le
        have hLD0 : 0 ≤ L ^ D := by positivity
        have h1 : (77 * A + 3 * CR) * L ^ 2 * (y * u) ≤ (77 * A + 3 * CR) * L ^ D * (y * u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2D (by positivity))
            (mul_nonneg hy0 hu0)
        have hK : 0 ≤ 77 * A + 3 * CR := by positivity
        have h2 : 0 ≤ (77 * A + 3 * CR) * (y * L ^ D * E) := by positivity
        have h3 : 0 ≤ Real.exp 1 * B * (y * L ^ D * u) := by positivity
        have e : ((77 * A + 3 * CR) + Real.exp 1 * B) * y * L ^ D * (u + E) =
            y * (Real.exp 1 * B * L ^ D * E) + (77 * A + 3 * CR) * L ^ D * (y * u) +
              ((77 * A + 3 * CR) * (y * L ^ D * E) + Real.exp 1 * B * (y * L ^ D * u)) := by ring
        rw [e]; linarith

end

end GapLetter

#print axioms GapLetter.zfr_two_power
#print axioms GapLetter.strip_bound
#print axioms GapLetter.major_arc
