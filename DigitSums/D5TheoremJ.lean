import DigitSums.D5TheoremG

/-!
# D5, Theorem J (exact, no long run), from Proposition F and Propositions B, B′ (package B3)

Paper: `papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex`, Theorem J (statement in
Section `sec:res-main`), Section `sec:J` ("Proof of Theorem J"), with the parameters, Proposition F
and Lemma `lem:small` of Section `sec:small`.

* `RunsAtMost n T`: every block of equal consecutive binary digits among the `L(n)` digits of `n`
  has length at most `T` (equivalently, every run of `n` has length at most `T`).
* `TheoremJ`: the printed statement, with `L = Nat.size n`.
* `theoremJ_of_PropFAt`, `theoremJ`: Theorem J from `PropFAt C₂ 210` (resp. `PropF C₂`) of
  `D5TheoremG`, Proposition B (`UstarFinal.propB`) and Proposition B′ (`UstarFinal.propBp`); both
  rest on Theorem U*, which is a theorem (`UstarFinal.thmUstar`).
* `corEffective_a`, `corEffective_b`: Corollary `cor:effective` (a), (b), from Propositions B, B′
  and the Rosser–Schoenfeld bound `ψ(x) - θ(x) < 1.43√x` (`RSpsiTheta`, a named hypothesis).

All definitions of the parameters, of `Φ_n`, of `S_n` and of Proposition F are those of
`DigitSums.D5TheoremG`, reused verbatim.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.D5TheoremJ

open Finset Real ArithmeticFunction DigitSums Chebyshev DigitSums.D5TheoremG

/-! ### Runs -/

/-- Every block of `k` equal consecutive binary digits of `n` among its `L(n)` digits (positions
`p, …, p + k - 1` with `p + k ≤ L(n)`) has `k ≤ T`. Since every such block lies in a run and every
run is such a block, this says that all runs of `n` have length at most `T`. -/
def RunsAtMost (n : ℕ) (T : ℝ) : Prop :=
  ∀ p k : ℕ, p + k ≤ n.size → (∀ i < k, bit n (p + i) = bit n p) → (k : ℝ) ≤ T

/-- From `RunsAtMost n T`: no `⌊T⌋ + 1` consecutive equal digits below `L(n)`. -/
theorem noRun_of_runsAtMost {n : ℕ} {T : ℝ} (h : RunsAtMost n T) :
    NoRun n n.size ⌊T⌋₊ := by
  intro p hp
  by_contra hcon
  push Not at hcon
  have hall : ∀ i ≤ ⌊T⌋₊, bit n (p + i) = bit n p := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← ih (by omega), show p + (i + 1) = p + i + 1 by ring]
      exact (hcon (p + i) (by omega) (by omega)).symm
  have := h p (⌊T⌋₊ + 1) (by omega) (fun i hi => hall i (by omega))
  push_cast at this
  linarith [Nat.lt_floor_add_one T]

/-- A block of length `1` exists, so `RunsAtMost n T` with `L(n) ≥ 1` forces `T ≥ 1`. -/
theorem one_le_of_runsAtMost {n : ℕ} {T : ℝ} (h : RunsAtMost n T) (hn : 1 ≤ n.size) :
    1 ≤ T := by
  have := h 0 1 (by omega) (fun i hi => by rw [show i = 0 by omega])
  simpa using this

/-! ### The indicator of `D(u) = 0` as an integral -/

/-- `Σ_{u ≤ n-1} Λ(u) 1[D(u) = 0]`. -/
noncomputable def Jsum (n : ℕ) : ℝ := ∑ u ∈ range n, Λ u * (if Dz n u = 0 then 1 else 0)

theorem Jsum_eq_integral (n : ℕ) :
    ∫ α in (-1 / 2 : ℝ)..(1 / 2), (Sn n α).re = Jsum n := by
  simp_rw [Sn_re]
  rw [intervalIntegral.integral_finsetSum (fun u _ =>
    (by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine sum_congr rfl fun u _ => ?_
  rw [intervalIntegral.integral_const_mul]
  have hf : (fun α : ℝ => Real.cos (2 * π * α * (Dz n u : ℝ))) =
      fun α => Real.cos (2 * π * (Dz n u : ℤ) * α) := by
    funext α; ring_nf
  rw [hf, integral_cos_int]

/-- The prime powers: `Jsum ≤ Σ_{p < n prime, D(p) = 0} log p + (ψ(n-1) - θ(n-1))`. -/
theorem Jsum_le (n : ℕ) :
    Jsum n ≤ ∑ u ∈ range n with u.Prime ∧ Dz n u = 0, Real.log u +
      (ψ ((n : ℝ) - 1) - θ ((n : ℝ) - 1)) := by
  have hpt : ∀ u ∈ range n, Λ u * (if Dz n u = 0 then 1 else 0) ≤
      (if u.Prime ∧ Dz n u = 0 then Real.log u else 0) + (Λ u - if u.Prime then Real.log u else 0)
      := by
    intro u _
    have hΛ : 0 ≤ Λ u := vonMangoldt_nonneg
    by_cases hp : u.Prime
    · rw [vonMangoldt_apply_prime hp] at hΛ ⊢
      by_cases hd : Dz n u = 0 <;> simp [hp, hd]
    · by_cases hd : Dz n u = 0 <;> simp [hp, hd, hΛ]
  calc Jsum n ≤ ∑ u ∈ range n, ((if u.Prime ∧ Dz n u = 0 then Real.log u else 0) +
        (Λ u - if u.Prime then Real.log u else 0)) := sum_le_sum hpt
    _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← sum_filter, ← sum_filter, psi_eq_range,
          theta_eq_range]

/-! ### Near `0`, without the weight -/

/-- **Near `0`** (Section `sec:J`, "Near 0"): `∫_{-η}^{η} Re S_n ≥ ψ(n-1)/(2π√L) - ψ(n-1)/(100√L)
- X/(200√L)`, from (F1)–(F4) (Lemma `lem:small`). -/
theorem near_zero_J {C₂ : ℝ} {L n : ℕ} (hF1 : F1 210 L) (hF2 : F2 210 L) (hF3 : F3 C₂ 210 L)
    (hF4 : F4 C₂ 210 L) (hn : n ≤ 2 ^ L) (hell : 1 ≤ ell L) :
    ψ ((n : ℝ) - 1) / (2 * π * Real.sqrt L) - ψ ((n : ℝ) - 1) / (100 * Real.sqrt L) -
        (2 : ℝ) ^ L / (200 * Real.sqrt L) ≤
      ∫ α in (-eta 210 L)..(eta 210 L), (Sn n α).re := by
  set η := eta 210 L with hηdef
  set ψ₀ := ψ ((n : ℝ) - 1) with hψ₀
  set A' := 4 * ((L : ℝ) ^ 3)⁻¹ + 12 * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) *
    (2 : ℝ) ^ (-(mu L : ℝ) / 4) with hA'
  set B' := 12 * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) * B1 C₂ L with hB'
  set e := 8 * π * η * mu L * ψ₀ + (A' * ψ₀ + B') with he
  have hη0 : 0 ≤ η := eta_nonneg L
  have hψ0 : 0 ≤ ψ₀ := Chebyshev.psi_nonneg _
  have hpt : ∀ α ∈ Set.Icc (-η) η, ψ₀ * (Phi L n α).re - e ≤ (Sn n α).re := by
    intro α hα
    have hαη : |α| ≤ η := abs_le.mpr hα
    have h2 := hF2 α hαη n hn
    rw [NN_eq_Sn] at h2
    have h3 := hF3 α hαη n hn
    have hE : ‖Sn n α - (ψ₀ : ℂ) * Phi L n α‖ ≤ e := by
      calc ‖Sn n α - (ψ₀ : ℂ) * Phi L n α‖
          = ‖(Sn n α - NI L n α) + (NI L n α - (ψ₀ : ℂ) * Phi L n α)‖ := by ring_nf
        _ ≤ ‖Sn n α - NI L n α‖ + ‖NI L n α - (ψ₀ : ℂ) * Phi L n α‖ := norm_add_le _ _
        _ ≤ e := add_le_add h2 h3
    have hre : (Sn n α).re = ψ₀ * (Phi L n α).re + (Sn n α - (ψ₀ : ℂ) * Phi L n α).re := by
      rw [Complex.sub_re, Complex.re_ofReal_mul]; ring
    have hEre : -e ≤ (Sn n α - (ψ₀ : ℂ) * Phi L n α).re := by
      linarith [neg_abs_le (Sn n α - (ψ₀ : ℂ) * Phi L n α).re,
        Complex.abs_re_le_norm (Sn n α - (ψ₀ : ℂ) * Phi L n α)]
    rw [hre]; linarith
  have hc1 : Continuous fun α => ψ₀ * (Phi L n α).re := (continuous_Phi_re L n).const_mul ψ₀
  have hc2 : Continuous fun α => ψ₀ * (Phi L n α).re - e := hc1.sub continuous_const
  have hcS : Continuous fun α => (Sn n α).re := Complex.continuous_re.comp (continuous_Sn n)
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (by linarith : -η ≤ η) (hc2.intervalIntegrable (-η) η) (hcS.intervalIntegrable (-η) η) hpt
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable (-η) η) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hF1i := (hF1 n).2.2
  have hLpos : (1 : ℝ) ≤ L := by
    have : 1 ≤ L := le_trans hell (Nat.sub_le _ _); exact_mod_cast this
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have hellr : (1 : ℝ) ≤ ell L := by exact_mod_cast hell
  have hellL : Real.sqrt (ell L) ≤ Real.sqrt L :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le L (2 * mu L))
  have hsqell : 0 < Real.sqrt (ell L) := Real.sqrt_pos.mpr (by linarith)
  have hmain : ψ₀ / (2 * π * Real.sqrt L) ≤ ψ₀ * ∫ γ in (-η)..η, (Phi L n γ).re := by
    have : 1 / (2 * π * Real.sqrt L) ≤ 1 / (2 * π * Real.sqrt (ell L)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.pi_pos])
    calc ψ₀ / (2 * π * Real.sqrt L) = ψ₀ * (1 / (2 * π * Real.sqrt L)) := by ring
      _ ≤ ψ₀ * ∫ γ in (-η)..η, (Phi L n γ).re :=
        mul_le_mul_of_nonneg_left (this.trans hF1i) hψ0
  obtain ⟨hE1, hE4, -⟩ := hF4
  have herr : (η - -η) * e ≤ ψ₀ / (100 * Real.sqrt L) + (2 : ℝ) ^ L / (200 * Real.sqrt L) := by
    have k1 : (16 * π * η ^ 2 * mu L + 2 * η * A') * ψ₀ ≤ ψ₀ / (100 * Real.sqrt L) := by
      calc (16 * π * η ^ 2 * mu L + 2 * η * A') * ψ₀ ≤ 1 / (100 * Real.sqrt L) * ψ₀ :=
            mul_le_mul_of_nonneg_right hE1 hψ0
        _ = ψ₀ / (100 * Real.sqrt L) := by ring
    have k2 : 2 * η * B' ≤ (2 : ℝ) ^ L / (200 * Real.sqrt L) := by
      have : 2 * η * B' = (72 * C₂ * η * (Kpar 210 L : ℝ) ^ 2 * Zpar 210 L ^ (2 * Kpar 210 L) *
          (L : ℝ) ^ 4 * (2 : ℝ) ^ (-(mu L : ℝ) / 8)) * 2 ^ L := by
        rw [hB']; unfold B1; ring
      rw [this]
      calc _ ≤ 1 / (200 * Real.sqrt L) * 2 ^ L := mul_le_mul_of_nonneg_right hE4 (by positivity)
        _ = (2 : ℝ) ^ L / (200 * Real.sqrt L) := by ring
    have : (η - -η) * e = (16 * π * η ^ 2 * mu L + 2 * η * A') * ψ₀ + 2 * η * B' := by
      rw [he]; ring
    rw [this]
    linarith
  linarith

/-! ### Near `±1/2`: Proposition B′ -/

/-- `K_B′ = 1.002·4000√3 ≤ K_B`. -/
theorem KBp_le_KB : 1.002 * (4000 * Real.sqrt 3) ≤ KB := by
  unfold KB
  refine le_trans ?_ (le_max_left _ _)
  have : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

/-- For `0.46 ≤ |α| ≤ 1/2`: `‖α - 1/2‖ ≤ 0.04`. -/
theorem dnorm_near_half {α : ℝ} (h1 : 0.46 ≤ |α|) (h2 : |α| ≤ 1 / 2) :
    dnorm (α - 1 / 2) ≤ 0.04 := by
  unfold dnorm
  rcases le_total 0 α with hα | hα
  · rw [abs_of_nonneg hα] at h1 h2
    refine (round_le _ 0).trans ?_
    rw [Int.cast_zero, sub_zero, abs_le]; constructor <;> linarith
  · rw [abs_of_nonpos hα] at h1 h2
    refine (round_le _ (-1)).trans ?_
    rw [abs_le]; push_cast; constructor <;> linarith

/-- **Near `±1/2`** (Section `sec:J`, "`0.46 ≤ |α| ≤ 1/2`"): for `n` with no `R+1` equal consecutive
digits below `L`, `R + 5 ≤ L/(770000 ln L)` and `L ≥ 200`, Proposition B′ with `Q = L`,
`x = n - 1`, `ϑ = 0` gives `|S_n(α)| ≤ K_B n L^{-2}` (the paper's `0.25 K_B′ n L^{-2}`). -/
theorem norm_Sn_half {n R : ℕ} (hL : 1200 ≤ n.size) (hR : 1 ≤ R) (hrun : NoRun n n.size R)
    (hRL : ((R : ℝ) + 5) * (770000 * Real.log n.size) ≤ n.size) {α : ℝ}
    (h1 : 0.46 ≤ |α|) (h2 : |α| ≤ 1 / 2) :
    ‖Sn n α‖ ≤ KB * n / (n.size : ℝ) ^ 2 := by
  set L := n.size with hLdef
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hnlt : n < 2 ^ L := Nat.lt_size_self n
  have hLr : (1200 : ℝ) ≤ L := by exact_mod_cast hL
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have hnltr : (n : ℝ) < 2 ^ L := by exact_mod_cast hnlt
  have h22 : (2 : ℝ) ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    rw [← pow_succ']; congr 1; omega
  have h2ge' : (4 : ℝ) ≤ 2 ^ (L - 2) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (L - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  set x : ℝ := (n : ℝ) - 1 with hxdef
  have hxlow : (2 : ℝ) ^ (L - 2) ≤ x := by rw [hxdef]; linarith
  have hx2 : 2 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hxn : x ≤ n := by rw [hxdef]; linarith
  -- Proposition B′
  have hB := UstarFinal.propBp hnlt hR hrun hx2 0 (dnorm_near_half h1 h2)
  rw [← Sn_eq_sum (le_trans Nat.one_le_two_pow hpow) α] at hB
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hlogx_up : Real.log x ≤ L := by
    have : Real.log x ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log hxpos (by linarith)
    rw [Real.log_pow] at this
    nlinarith
  have hlogx_low : ((L : ℝ) - 2) * Real.log 2 ≤ Real.log x := by
    have := Real.log_le_log (by positivity) hxlow
    rw [Real.log_pow] at this
    have hc : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hc] at this; exact this
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  -- the exponent
  set c : ℝ := 1 / (88800 * ((R : ℝ) + 5)) with hc
  have hR5 : (0 : ℝ) < (R : ℝ) + 5 := by positivity
  have hkey : 6 * Real.log L ≤ c * Real.log x := by
    -- `c ≥ 770000 ln L / (88800 L)` and `ln x ≥ (L - 2) ln 2`
    have hc' : 770000 * Real.log L / (88800 * L) ≤ c := by
      rw [hc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hq : 6 * (88800 * (L : ℝ)) ≤ 770000 * (((L : ℝ) - 2) * Real.log 2) := by nlinarith
    have hLpos : (0 : ℝ) < L := by linarith
    calc 6 * Real.log L = Real.log L * (6 * (88800 * L)) / (88800 * L) := by field_simp
      _ ≤ Real.log L * (770000 * (((L : ℝ) - 2) * Real.log 2)) / (88800 * L) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hq hlogL0
      _ = 770000 * Real.log L / (88800 * L) * (((L : ℝ) - 2) * Real.log 2) := by ring
      _ ≤ c * Real.log x := by
          apply mul_le_mul hc' hlogx_low (by nlinarith) (by positivity)
  have hrp : x ^ (1 - c) = x * x ^ (-c) := by
    rw [sub_eq_add_neg, Real.rpow_add hxpos, Real.rpow_one]
  have hsave : x ^ (-c) ≤ ((L : ℝ) ^ 6)⁻¹ := by
    rw [Real.rpow_def_of_pos hxpos]
    have hL6 : ((L : ℝ) ^ 6)⁻¹ = Real.exp (-(6 * Real.log L)) := by
      rw [Real.exp_neg, show 6 * Real.log L = Real.log ((L : ℝ) ^ 6) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
    rw [hL6, Real.exp_le_exp]
    linarith
  have hL6pos : (0 : ℝ) < (L : ℝ) ^ 6 := by positivity
  have hKB0 := KB_pos
  have hKp : 0 ≤ 1.002 * (4000 * Real.sqrt 3) := by positivity
  calc ‖Sn n α‖ ≤ 1.002 * (4000 * Real.sqrt 3) * Real.log x ^ 4 * x ^ (1 - c) := hB
    _ ≤ KB * (L : ℝ) ^ 4 * (n * ((L : ℝ) ^ 6)⁻¹) := by
        apply mul_le_mul (mul_le_mul KBp_le_KB
          (pow_le_pow_left₀ hlogx0 hlogx_up 4) (by positivity) hKB0.le) _
          (Real.rpow_nonneg hxpos.le _) (by positivity)
        rw [hrp]
        exact mul_le_mul hxn hsave (Real.rpow_nonneg hxpos.le _) (Nat.cast_nonneg n)
    _ = KB * n / (L : ℝ) ^ 2 := by field_simp

/-! ### The sum (Section `sec:J`, "Sum") -/

/-- `|Re S_n(α)| ≤ K_B n L^{-2}` for `η ≤ |α| ≤ 1/2`, under the run hypothesis. -/
theorem abs_re_Sn_outer {n R : ℕ} (hL : 1200 ≤ n.size) (hR : 1 ≤ R) (hrun : NoRun n n.size R)
    (hRL : ((R : ℝ) + 5) * (770000 * Real.log n.size) ≤ n.size) (hη : eta 210 n.size ≤ 0.04)
    {α : ℝ} (h1 : eta 210 n.size ≤ |α|) (h2 : |α| ≤ 1 / 2) :
    |(Sn n α).re| ≤ KB * n / (n.size : ℝ) ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rcases le_total |α| 0.46 with h | h
  · exact norm_Sn_middle (by omega) h1 (by linarith)
  · exact norm_Sn_half hL hR hrun hRL h h2

/-- **The assembly for one `n`** (Section `sec:J`): under (F1)–(F4) at `L = L(n)`, the run
hypothesis `R + 5 ≤ L/(770000 ln L)` with `n` having no `R + 1` equal consecutive digits, and the
"large `L`" conditions of the proof stated explicitly,
`Σ_{p < n prime, s(p) = s(n-p)} log p ≥ n/(10√L)`. -/
theorem coreJ {C₂ : ℝ} {n R : ℕ}
    (hF1 : F1 210 n.size) (hF2 : F2 210 n.size) (hF3 : F3 C₂ 210 n.size) (hF4 : F4 C₂ 210 n.size)
    (hL : 1200 ≤ n.size) (hR : 1 ≤ R) (hrun : NoRun n n.size R)
    (hRL : ((R : ℝ) + 5) * (770000 * Real.log n.size) ≤ n.size)
    (hη : eta 210 n.size ≤ 0.04) (hell : 1 ≤ ell n.size)
    (hM : 2 * KB / (n.size : ℝ) ^ 2 ≤ 0.001 / Real.sqrt n.size)
    (hpp : 2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) ≤ 0.001 * n / Real.sqrt n.size) :
    (n : ℝ) / (10 * Real.sqrt n.size) ≤
      ∑ u ∈ range n with u.Prime ∧ Dz n u = 0, Real.log u := by
  set L := n.size with hLdef
  set η := eta 210 L with hηdef
  set ψ₀ := ψ ((n : ℝ) - 1) with hψ₀
  have hη0 : 0 ≤ η := eta_nonneg L
  have hψ0 : 0 ≤ ψ₀ := Chebyshev.psi_nonneg _
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hnlt : n < 2 ^ L := Nat.lt_size_self n
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have h2L : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have hn900 : (900 : ℝ) ≤ n := by
    have : (900 : ℝ) ≤ 2 ^ (L - 1) :=
      calc (900 : ℝ) ≤ 2 ^ 10 := by norm_num
        _ ≤ 2 ^ (L - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hψlow : 0.899 * (n : ℝ) ≤ ψ₀ := by
    have := hF4.2.2 ((n : ℝ) - 1) (by linarith)
    linarith
  have hJ : ∫ α in (-1 / 2 : ℝ)..(1 / 2), (Sn n α).re = Jsum n := Jsum_eq_integral n
  have hcS : Continuous fun α => (Sn n α).re := Complex.continuous_re.comp (continuous_Sn n)
  have i := fun a b => hcS.intervalIntegrable (μ := MeasureTheory.volume) a b
  have s1 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) (-η)) (i (-η) η)
  have s2 := intervalIntegral.integral_add_adjacent_intervals (i (-1 / 2) η) (i η (1 / 2))
  set C := KB * n / (L : ℝ) ^ 2 with hC
  have hC0 : 0 ≤ C := by have := KB_pos; positivity
  have o1 := neg_le_integral (f := fun α => (Sn n α).re) (C := C)
    (by linarith : (-1 / 2 : ℝ) ≤ -η) (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact abs_re_Sn_outer hL hR hrun hRL hη
        (by rw [abs_of_nonpos (by linarith : α ≤ 0)]; linarith)
        (by rw [abs_of_nonpos (by linarith : α ≤ 0)]; linarith))
  have o2 := neg_le_integral (f := fun α => (Sn n α).re) (C := C)
    (by linarith : (η : ℝ) ≤ 1 / 2) (fun α hα => by
      obtain ⟨ha, hb⟩ := hα
      exact abs_re_Sn_outer hL hR hrun hRL hη
        (by rw [abs_of_nonneg (by linarith : 0 ≤ α)]; linarith)
        (by rw [abs_of_nonneg (by linarith : 0 ≤ α)]; linarith))
  have z := near_zero_J hF1 hF2 hF3 hF4 hnlt.le hell
  have hJle := Jsum_le n
  have hpt := Chebyshev.psi_sub_theta_le (x := (n : ℝ) - 1) (by linarith)
  have hLr : (1200 : ℝ) ≤ L := by exact_mod_cast hL
  set r := Real.sqrt L with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  set q := 1 / r with hq
  have hq0 : 0 < q := by positivity
  have t1 : ψ₀ / (2 * π * r) ≥ ψ₀ * q / (63 / 10) := by
    rw [hq, ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]
    have := Real.pi_lt_d2
    have : ψ₀ * (1 / r) * (2 * π * r) = ψ₀ * (2 * π) := by field_simp
    rw [this]; nlinarith
  have t2 : ψ₀ / (100 * r) = ψ₀ * q / 100 := by rw [hq]; field_simp
  have t3 : (2 : ℝ) ^ L / (200 * r) = 2 ^ L * q / 200 := by rw [hq]; field_simp
  have t5 : C * (-η - -1 / 2) + C * (1 / 2 - η) ≤ 0.0005 * (n * q) := by
    have : C * (-η - -1 / 2) + C * (1 / 2 - η) = C * (1 - 2 * η) := by ring
    rw [this]
    have h' : C ≤ 0.0005 * (n * q) := by
      have : C = KB / (L : ℝ) ^ 2 * n := by rw [hC]; ring
      rw [this]
      have h'' : KB / (L : ℝ) ^ 2 ≤ 0.0005 * q := by
        rw [hq]
        have : KB / (L : ℝ) ^ 2 = (2 * KB / (L : ℝ) ^ 2) / 2 := by ring
        have e : (0.001 : ℝ) / r = 2 * (0.0005 * (1 / r)) := by ring
        rw [this]; linarith [hM, e]
      calc KB / (L : ℝ) ^ 2 * n ≤ 0.0005 * q * n := mul_le_mul_of_nonneg_right h'' (by positivity)
        _ = 0.0005 * (n * q) := by ring
    calc C * (1 - 2 * η) ≤ C * 1 := mul_le_mul_of_nonneg_left (by linarith) hC0
      _ ≤ _ := by rw [mul_one]; exact h'
  have t6 : 2 * Real.sqrt ((n : ℝ) - 1) * Real.log ((n : ℝ) - 1) ≤ 0.001 * (n * q) := by
    rw [hq]; convert hpp using 1; ring
  have t7 : (n : ℝ) / (10 * r) = n * q / 10 := by rw [hq]; field_simp
  rw [t7]
  have hψq : 0.899 * ((n : ℝ) * q) ≤ ψ₀ * q := by nlinarith
  have h2q : (2 : ℝ) ^ L * q ≤ 2 * ((n : ℝ) * q) := by
    have : (2 : ℝ) ^ L ≤ 2 * n := by rw [h2L]; linarith
    nlinarith
  rw [t2, t3] at z
  rw [← hηdef] at z
  rw [← hψ₀] at hpt hJle
  have hA : Jsum n ≥ ψ₀ / (2 * π * r) - ψ₀ * q / 100 - 2 ^ L * q / 200 - 0.0005 * (n * q) := by
    linarith
  have hnq : 0 ≤ (n : ℝ) * q := by positivity
  linarith

/-! ### Theorem J -/

/-- `η ≤ 0.04` for large `L`. -/
theorem eta_le {L : ℕ} (h3 : 3 ≤ L) (hA : Real.log L ^ 2 / L < 1e-13) : eta 210 L ≤ 0.04 := by
  have hLr : (3 : ℝ) ≤ L := by exact_mod_cast h3
  have hLpos : (0 : ℝ) < L := by linarith
  have hlog1 : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have := Real.exp_one_lt_d9; linarith
  have ht : Real.log L / L ≤ Real.log L ^ 2 / L :=
    div_le_div_of_nonneg_right (by nlinarith) hLpos.le
  have h2 := eta_sq L
  have hη0 := eta_nonneg L
  nlinarith

/-- **Theorem J** (D5, Section `sec:res-main`), with `L = L(n) = Nat.size n`: there is `L₀` such
that for every `n` with `L ≥ L₀` whose runs all have length at most `L/(770000 ln L) - 5`,
`Σ_{p ≤ n prime, s(p) = s(n-p)} log p ≥ n/(10√L)`; in particular `n = p + m` with `p` prime,
`m ≥ 1` and `s(p) = s(m)`, and there are at least `n/(7 L^{3/2})` such primes. -/
def TheoremJ : Prop :=
  ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size →
    RunsAtMost n ((n.size : ℝ) / (770000 * Real.log n.size) - 5) →
    (n : ℝ) / (10 * Real.sqrt n.size) ≤
        ∑ p ∈ (range (n + 1)).filter (fun p => p.Prime ∧ s p = s (n - p)), Real.log p ∧
      (∃ p m : ℕ, p.Prime ∧ 1 ≤ m ∧ p + m = n ∧ s p = s m) ∧
      (n : ℝ) / (7 * (n.size : ℝ) ^ ((3 : ℝ) / 2)) ≤
        (((range (n + 1)).filter (fun p => p.Prime ∧ s p = s (n - p))).card : ℝ)

/-- **Theorem J from Proposition F at `K₂ = 210`.** Paper: D5 §7 (`sec:J`, "Proof of Theorem J"),
Theorem J. Hypothesis: `PropFAt C₂ 210` (Proposition F, (F1)–(F4), for `K₂ = 210`, any `C₂`).
Propositions B and B′ enter through `UstarFinal.propB`, `UstarFinal.propBp` (Theorem U*, proved).
Covered: the full statement of Theorem J, both "in particular" clauses included; `L₀` is not
explicit, as in the paper. -/
theorem theoremJ_of_PropFAt {C₂ : ℝ} (hF : PropFAt C₂ 210) : TheoremJ := by
  obtain ⟨L₁, hL₁⟩ := hF
  have ev : ∀ᶠ L : ℕ in Filter.atTop, L₁ ≤ L ∧ 14136000 ≤ L ∧
      Real.log L ^ 2 / L < 1e-13 ∧ Real.log L ^ 3 / L < 1 / 16 ∧
      (L : ℝ) ^ 3 / 2 ^ L < 1 / 8000000 :=
    (Filter.eventually_ge_atTop L₁).and ((Filter.eventually_ge_atTop 14136000).and
      ((eventually_log_pow_div 2 (by norm_num)).and ((eventually_log_pow_div 3 (by norm_num)).and
        (eventually_pow_div_two_pow (by norm_num)))))
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨L₀, fun n hn hruns => ?_⟩
  obtain ⟨h1, hbig, hA, hB, hC⟩ := hL₀ _ hn
  set L := n.size with hLdef
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hL₁ L h1
  obtain ⟨-, hell, -, hM⟩ := large_L (by omega) hA hB hbig
  have hη := eta_le (by omega) hA
  -- the run hypothesis, as `NoRun n L R` with `R + 5 ≤ L/(770000 ln L)`
  set T : ℝ := (L : ℝ) / (770000 * Real.log L) - 5 with hT
  set R := ⌊T⌋₊ with hRdef
  have hrun : NoRun n L R := noRun_of_runsAtMost hruns
  have hT1 : 1 ≤ T := one_le_of_runsAtMost hruns (by omega)
  have hR : 1 ≤ R := Nat.one_le_floor_iff _ |>.mpr hT1
  have hLr : (14136000 : ℝ) ≤ L := by exact_mod_cast hbig
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hRL : ((R : ℝ) + 5) * (770000 * Real.log L) ≤ L := by
    have hRT : (R : ℝ) ≤ T := Nat.floor_le (by linarith)
    have : (R : ℝ) + 5 ≤ (L : ℝ) / (770000 * Real.log L) := by linarith
    rwa [le_div_iff₀ (by positivity)] at this
  have hpow : 2 ^ (L - 1) ≤ n := two_pow_pred_le_size (by omega)
  have hpowr : (2 : ℝ) ^ (L - 1) ≤ n := by exact_mod_cast hpow
  have h2L : (2 : ℝ) ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
  have hcube : 4000000 * (L : ℝ) ^ 3 ≤ n := by
    rw [div_lt_iff₀ (by positivity)] at hC
    linarith
  have h900 : 900 ≤ n := by
    have : 2 ^ 10 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmain := coreJ hF1 hF2 hF3 hF4 (by omega) hR hrun hRL hη hell hM (pp_bound h900 hcube)
  have hLr1 : (1 : ℝ) ≤ L := by linarith
  have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have hnpos : (0 : ℝ) < n := by have : (900 : ℝ) ≤ n := by exact_mod_cast h900
                                 linarith
  have hsub : (range n).filter (fun u => u.Prime ∧ Dz n u = 0) ⊆
      (range (n + 1)).filter (fun p => p.Prime ∧ s p = s (n - p)) := by
    intro u hu
    simp only [mem_filter, mem_range] at hu ⊢
    refine ⟨by omega, hu.2.1, ?_⟩
    have := hu.2.2; unfold Dz at this; omega
  have hsum := hmain.trans (sum_le_sum_of_subset_of_nonneg hsub
    (fun u _ _ => Real.log_natCast_nonneg u))
  refine ⟨hsum, ?_, ?_⟩
  · -- a prime `p < n`
    have hpos : 0 < ∑ u ∈ range n with u.Prime ∧ Dz n u = 0, Real.log u :=
      lt_of_lt_of_le (by positivity) hmain
    obtain ⟨p, hp⟩ := Finset.nonempty_of_sum_ne_zero hpos.ne'
    simp only [mem_filter, mem_range] at hp
    refine ⟨p, n - p, hp.2.1, by omega, by omega, ?_⟩
    have := hp.2.2; unfold Dz at this; omega
  · -- the number of primes
    set S := (range (n + 1)).filter (fun p => p.Prime ∧ s p = s (n - p))
    have hle : ∑ p ∈ S, Real.log p ≤ S.card • Real.log n := by
      apply sum_le_card_nsmul
      intro p hp
      simp only [S, mem_filter, mem_range] at hp
      exact Real.log_le_log (by exact_mod_cast hp.2.1.pos) (by exact_mod_cast (by omega : p ≤ n))
    rw [nsmul_eq_mul] at hle
    have hlogn : Real.log n ≤ 0.7 * L := by
      have hnlt : (n : ℝ) < 2 ^ L := by exact_mod_cast Nat.lt_size_self n
      have := Real.log_le_log hnpos hnlt.le
      rw [Real.log_pow] at this
      have := Real.log_two_lt_d9
      nlinarith
    have h32 : (L : ℝ) ^ ((3 : ℝ) / 2) = L * Real.sqrt L := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
        Real.rpow_add (by linarith), Real.rpow_one]
    rw [h32, div_le_iff₀ (by positivity)]
    have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have key : (n : ℝ) / (10 * Real.sqrt L) ≤ S.card * (0.7 * L) :=
      hsum.trans (hle.trans (mul_le_mul_of_nonneg_left hlogn hc0))
    rw [div_le_iff₀ (by positivity)] at key
    nlinarith

/-- **Theorem J** (D5, §7), from Proposition F as printed (`PropF C₂`: every `K₂ > 0`); only
`K₂ = 210` is used. -/
theorem theoremJ {C₂ : ℝ} (hF : PropF C₂) : TheoremJ :=
  theoremJ_of_PropFAt (hF 210 (by norm_num))

/-! ### Corollary `cor:effective` -/

/-- **Rosser–Schoenfeld** (J. B. Rosser, L. Schoenfeld, *Approximate formulas for some functions of
prime numbers*, Illinois J. Math. 6 (1962), 64–94, Theorem 13): `ψ(x) - θ(x) < 1.42620 √x` for
`x > 0` (statement from memory of the source; not re-checked for this module). The paper [RS]
uses it in the rounded form `ψ(n-1) - θ(n-1) < 1.43 √n`; we state that rounded form (for every
`x > 0`), which follows from Theorem 13. `ψ`, `θ` are Mathlib's `Chebyshev.psi`, `Chebyshev.theta`. -/
def RSpsiTheta : Prop := ∀ x : ℝ, 0 < x → ψ x - θ x < 1.43 * Real.sqrt x

/-- Prime powers, for any condition `P`:
`0 ≤ Σ_{u<n} Λ(u) 1[P u] - Σ_{p<n prime, P p} log p ≤ ψ(n-1) - θ(n-1)`. -/
theorem lam_sub_log (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    0 ≤ ∑ u ∈ range n, Λ u * (if P u then 1 else 0) -
        ∑ u ∈ range n with u.Prime ∧ P u, Real.log u ∧
      ∑ u ∈ range n, Λ u * (if P u then 1 else 0) -
        ∑ u ∈ range n with u.Prime ∧ P u, Real.log u ≤ ψ ((n : ℝ) - 1) - θ ((n : ℝ) - 1) := by
  rw [psi_eq_range, theta_eq_range, sum_filter, sum_filter, ← sum_sub_distrib, ← sum_sub_distrib]
  have hpt : ∀ u ∈ range n, 0 ≤ Λ u * (if P u then 1 else 0) -
        (if u.Prime ∧ P u then Real.log u else 0) ∧
      Λ u * (if P u then 1 else 0) - (if u.Prime ∧ P u then Real.log u else 0) ≤
        Λ u - (if u.Prime then Real.log u else 0) := by
    intro u _
    have hΛ : 0 ≤ Λ u := vonMangoldt_nonneg
    by_cases hp : u.Prime
    · rw [vonMangoldt_apply_prime hp] at hΛ ⊢
      by_cases hd : P u <;> simp [hp, hd]
    · by_cases hd : P u <;> simp [hp, hd]
  exact ⟨sum_nonneg fun u hu => (hpt u hu).1, sum_le_sum fun u hu => (hpt u hu).2⟩

/-- Monotonicity in `x` of the bounds of Propositions B and B′. -/
theorem bound_mono {K e : ℝ} (hK : 0 ≤ K) (he : 0 ≤ e) {n : ℕ} (hn : 3 ≤ n) :
    K * Real.log ((n : ℝ) - 1) ^ 4 * ((n : ℝ) - 1) ^ e ≤ K * Real.log n ^ 4 * (n : ℝ) ^ e := by
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hl0 : 0 ≤ Real.log ((n : ℝ) - 1) := Real.log_nonneg (by linarith)
  have hl : Real.log ((n : ℝ) - 1) ≤ Real.log n := Real.log_le_log (by linarith) (by linarith)
  apply mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl 4) hK)
    (Real.rpow_le_rpow (by linarith) (by linarith) he) (Real.rpow_nonneg (by linarith) _)
    (by have := hl0.trans hl; positivity)

/-- `Sn` at `x = n - 1` through `UstarFinal`'s sums, for `n ≥ 3`. -/
theorem Sn_eq_sum' {n : ℕ} (hn : 3 ≤ n) (α : ℝ) :
    Sn n α = ∑ u ∈ Icc 1 ⌊(n : ℝ) - 1⌋₊,
      (Λ u : ℂ) * ee (α * ((s u : ℝ) - s (RQ n.size n u)) + 0 * u) :=
  Sn_eq_sum (by omega) α

/-- `|S_n(α)| ≤ K_B (log n)^4 n^{1 - ‖2α‖²/20000}` for `n ≥ 3` (Proposition B, `x = n - 1`). -/
theorem norm_Sn_propB {n : ℕ} (hn : 3 ≤ n) (α : ℝ) :
    ‖Sn n α‖ ≤ KB * Real.log n ^ 4 * (n : ℝ) ^ (1 - dnorm (2 * α) ^ 2 / 20000) := by
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hB := UstarFinal.propB (x := (n : ℝ) - 1) (by linarith) α 0 (Nat.lt_size_self n)
  rw [← Sn_eq_sum' hn α] at hB
  refine hB.trans (bound_mono KB_pos.le ?_ hn)
  have h1 : dnorm (2 * α) ≤ 1 / 2 := by
    unfold dnorm; exact abs_sub_round _
  have h0 : 0 ≤ dnorm (2 * α) := by unfold dnorm; exact abs_nonneg _
  nlinarith

/-- For odd `m` and `0 < j < m`: `‖2j/m‖ ≥ 1/m`. -/
theorem dnorm_two_j_div {m j : ℕ} (hm : Odd m) (hj0 : 0 < j) (hjm : j < m) :
    1 / (m : ℝ) ≤ dnorm (2 * ((j : ℝ) / m)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  unfold dnorm
  set k := round (2 * ((j : ℝ) / m))
  have hne : (2 * j : ℤ) - m * k ≠ 0 := by
    intro h
    have h' : (2 * j : ℤ) = m * k := by linarith
    obtain ⟨t, ht⟩ := hm
    rcases lt_trichotomy k 1 with hk | hk | hk
    · have : (m : ℤ) * k ≤ 0 := by nlinarith
      omega
    · rw [hk, mul_one] at h'; omega
    · have : (m : ℤ) * 2 ≤ m * k := by nlinarith
      omega
  have h1 : (1 : ℝ) ≤ |((((2 * j : ℤ) - m * k : ℤ)) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  have : 2 * ((j : ℝ) / m) - k = ((2 * j : ℤ) - m * k : ℤ) / m := by
    push_cast; field_simp
  rw [this, abs_div, abs_of_pos hm0]
  exact div_le_div_of_nonneg_right h1 hm0.le

/-- The finite Fourier identity of the proof of part (a):
`m Σ_{u<n} Λ(u) 1[m ∣ D(u) - r] = Σ_{j<m} e(-jr/m) S_n(j/m)`. -/
theorem fourier_residue (n : ℕ) {m : ℕ} (hm : 0 < m) (r : ℤ) :
    (m : ℂ) * ((∑ u ∈ range n, Λ u * (if (m : ℤ) ∣ Dz n u - r then 1 else 0) : ℝ) : ℂ) =
      ∑ j ∈ range m, ee (-((j : ℝ) * r / m)) * Sn n ((j : ℝ) / m) := by
  have hmR : (m : ℝ) ≠ 0 := by positivity
  unfold Sn
  simp_rw [mul_sum]
  rw [sum_comm]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have hD : ((s u : ℝ) - s (n - u)) = ((Dz n u : ℤ) : ℝ) := by unfold Dz; push_cast; ring
  have e1 : ∀ j ∈ range m, ee (-((j : ℝ) * r / m)) * ((Λ u : ℂ) * ee ((j : ℝ) / m *
      ((s u : ℝ) - s (n - u)))) = (Λ u : ℂ) * ee ((j : ℝ) * ((Dz n u - r : ℤ) : ℝ) / m) := by
    intro j _
    rw [hD, mul_left_comm, ← ee_add]
    congr 2; push_cast; ring
  rw [sum_congr rfl e1, ← mul_sum, sum_ee_div hm]
  split_ifs <;> simp [mul_comm]

/-- **Corollary `cor:effective` (a)** (D5 §7): for `n ≥ 3`, odd `m ≥ 3` and `r ∈ ℤ`,
`|Σ_{p<n prime, s(p)-s(n-p) ≡ r (mod m)} log p - θ(n-1)/m| ≤ K_B (log n)^4 n^{1-1/(20000m²)} + 3√n`,
with `K_B = max(1.02·4000√3, 5)` (the constant of Proposition B). Hypothesis: the
Rosser–Schoenfeld bound `RSpsiTheta`, as in the paper's proof. -/
theorem corEffective_a (hRS : RSpsiTheta) {n m : ℕ} (hn : 3 ≤ n) (hm : Odd m) (hm3 : 3 ≤ m)
    (r : ℤ) :
    |∑ p ∈ range n with p.Prime ∧ ((s p : ℤ) - s (n - p)) ≡ r [ZMOD m], Real.log p -
        θ ((n : ℝ) - 1) / m| ≤
      KB * Real.log n ^ 4 * (n : ℝ) ^ (1 - 1 / (20000 * (m : ℝ) ^ 2)) + 3 * Real.sqrt n := by
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hmr : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm0 : (0 : ℝ) < m := by linarith
  set Bnd := KB * Real.log n ^ 4 * (n : ℝ) ^ (1 - 1 / (20000 * (m : ℝ) ^ 2)) with hBnd
  have hBnd0 : 0 ≤ Bnd := by
    have := KB_pos; have : 0 ≤ Real.log n := Real.log_nonneg (by linarith); positivity
  -- the condition, as divisibility
  have hcond : ∀ p : ℕ, (((s p : ℤ) - s (n - p)) ≡ r [ZMOD m]) ↔ (m : ℤ) ∣ Dz n p - r := by
    intro p
    rw [Int.modEq_iff_dvd, Dz, ← dvd_neg, neg_sub]
  have hfilt : (range n).filter (fun p => p.Prime ∧ ((s p : ℤ) - s (n - p)) ≡ r [ZMOD m]) =
      (range n).filter (fun p => p.Prime ∧ (m : ℤ) ∣ Dz n p - r) :=
    filter_congr fun p _ => by rw [hcond]
  rw [hfilt]
  set A := ∑ u ∈ range n, Λ u * (if (m : ℤ) ∣ Dz n u - r then 1 else 0) with hA
  set Pp := ∑ u ∈ range n with u.Prime ∧ (m : ℤ) ∣ Dz n u - r, Real.log u with hPp
  set ψ₀ := ψ ((n : ℝ) - 1)
  set θ₀ := θ ((n : ℝ) - 1)
  obtain ⟨hl1, hl2⟩ := lam_sub_log n (fun u => (m : ℤ) ∣ Dz n u - r)
  have hRS' := hRS ((n : ℝ) - 1) (by linarith)
  have hsq : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  -- the main identity
  have hF := fourier_residue n (by omega : 0 < m) r
  rw [← hA, show range m = insert 0 (Ico 1 m) by
    ext j; simp only [mem_range, mem_insert, mem_Ico]; omega, sum_insert (by simp)] at hF
  have hS0 : Sn n ((0 : ℕ) / (m : ℝ)) = (ψ₀ : ℂ) := by
    simp only [Nat.cast_zero, zero_div]
    unfold Sn; simp only [zero_mul, ee_zero, mul_one]
    rw [show ψ₀ = ∑ u ∈ range n, Λ u from psi_eq_range n]; push_cast; rfl
  rw [hS0] at hF
  simp only [Nat.cast_zero, zero_mul, zero_div, neg_zero, ee_zero, one_mul] at hF
  -- `|m A - ψ₀| ≤ (m - 1) Bnd`
  have hj : ∀ j ∈ Ico 1 m, ‖ee (-((j : ℝ) * r / m)) * Sn n ((j : ℝ) / m)‖ ≤ Bnd := by
    intro j hj
    rw [mem_Ico] at hj
    rw [norm_mul, norm_ee, one_mul]
    refine (norm_Sn_propB hn _).trans ?_
    have hd := dnorm_two_j_div hm (by omega) hj.2
    have hd2 : 1 / (m : ℝ) ^ 2 ≤ dnorm (2 * ((j : ℝ) / m)) ^ 2 := by
      have : (1 / (m : ℝ)) ^ 2 ≤ dnorm (2 * ((j : ℝ) / m)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hd 2
      rwa [div_pow, one_pow] at this
    have hl : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    rw [hBnd]
    apply mul_le_mul_of_nonneg_left _ (by have := KB_pos; positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have : 1 / (20000 * (m : ℝ) ^ 2) = 1 / (m : ℝ) ^ 2 / 20000 := by field_simp
    rw [this]; linarith
  have hnorm : ‖(m : ℂ) * (A : ℂ) - ψ₀‖ ≤ (m - 1 : ℝ) * Bnd := by
    rw [hF, add_sub_cancel_left]
    refine (norm_sum_le _ _).trans ((sum_le_sum hj).trans ?_)
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    push_cast [show 1 ≤ m by omega]; exact le_refl _
  have hreal : |(m : ℝ) * A - ψ₀| ≤ (m - 1 : ℝ) * Bnd := by
    have : ((m : ℂ) * (A : ℂ) - ψ₀) = (((m : ℝ) * A - ψ₀ : ℝ) : ℂ) := by push_cast; ring
    rwa [this, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hAm : |A - ψ₀ / m| ≤ Bnd := by
    have : A - ψ₀ / m = ((m : ℝ) * A - ψ₀) / m := by field_simp
    rw [this, abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
    nlinarith
  -- assemble
  have hpt0 : 0 ≤ ψ₀ - θ₀ := by linarith
  have hdec : Pp - θ₀ / m = (A - ψ₀ / m) - (A - Pp) + (ψ₀ - θ₀) / m := by ring
  rw [hdec]
  have hq : (ψ₀ - θ₀) / m ≤ ψ₀ - θ₀ := div_le_self hpt0 (by linarith)
  have hq0 : 0 ≤ (ψ₀ - θ₀) / m := div_nonneg hpt0 hm0.le
  rw [abs_le] at hAm ⊢
  constructor <;> nlinarith [Real.sqrt_nonneg (n : ℝ)]

/-- **Corollary `cor:effective` (b)** (D5 §7): if `n ≥ 3` has no run longer than `R`, then
`|Σ_{p<n prime, s(p)-s(n-p) even} log p - θ(n-1)/2| ≤ K_B′ (log n)^4 n^{1-1/(88800(R+5))} + 3√n`,
with `K_B′ = 1.002·4000√3` (the constant of Proposition B′). Hypothesis: `RSpsiTheta`. -/
theorem corEffective_b (hRS : RSpsiTheta) {n R : ℕ} (hn : 3 ≤ n) (hruns : RunsAtMost n R) :
    |∑ p ∈ range n with p.Prime ∧ Even ((s p : ℤ) - s (n - p)), Real.log p -
        θ ((n : ℝ) - 1) / 2| ≤
      1.002 * (4000 * Real.sqrt 3) * Real.log n ^ 4 * (n : ℝ) ^ (1 - 1 / (88800 * ((R : ℝ) + 5)))
        + 3 * Real.sqrt n := by
  have hnr : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hsize : 1 ≤ n.size := Nat.size_pos.mpr (by omega)
  have hR1 : (1 : ℝ) ≤ R := one_le_of_runsAtMost hruns hsize
  have hR : 1 ≤ R := by exact_mod_cast hR1
  have hrun : NoRun n n.size R := by
    have := noRun_of_runsAtMost hruns; rwa [Nat.floor_natCast] at this
  set c : ℝ := 1 / (88800 * ((R : ℝ) + 5))
  have hc1 : c ≤ 1 := by
    have : (1 : ℝ) ≤ 88800 * ((R : ℝ) + 5) := by nlinarith
    exact (div_le_one (by linarith)).mpr this
  -- Proposition B′ at `α = 1/2`
  have hB := UstarFinal.propBp (Nat.lt_size_self n) hR hrun (x := (n : ℝ) - 1) (by linarith) 0
    (α := 1 / 2) (by unfold dnorm; norm_num)
  rw [← Sn_eq_sum' hn] at hB
  have hS := hB.trans (bound_mono (by positivity) (by linarith) hn)
  set Bnd := 1.002 * (4000 * Real.sqrt 3) * Real.log n ^ 4 * (n : ℝ) ^ (1 - c)
  -- `2 A = ψ₀ + Re S_n(1/2)`
  set A := ∑ u ∈ range n, Λ u * (if Even (Dz n u) then 1 else 0) with hA
  have h2A : 2 * A = ψ ((n : ℝ) - 1) + (Sn n (1 / 2)).re := by
    rw [psi_eq_range, Sn_re, hA, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    have hc : Real.cos (2 * π * (1 / 2) * (Dz n u : ℝ)) = if Even (Dz n u) then 1 else -1 := by
      rw [show 2 * π * (1 / 2) * (Dz n u : ℝ) = (Dz n u : ℝ) * π by ring, Real.cos_int_mul_pi]
      split_ifs with he
      · exact he.neg_one_zpow
      · exact (Int.not_even_iff_odd.mp he).neg_one_zpow
    rw [hc]; split_ifs <;> ring
  have hfilt : (range n).filter (fun p => p.Prime ∧ Even ((s p : ℤ) - s (n - p))) =
      (range n).filter (fun p => p.Prime ∧ Even (Dz n p)) := rfl
  rw [hfilt]
  set Pp := ∑ u ∈ range n with u.Prime ∧ Even (Dz n u), Real.log u
  set ψ₀ := ψ ((n : ℝ) - 1)
  set θ₀ := θ ((n : ℝ) - 1)
  obtain ⟨hl1, hl2⟩ := lam_sub_log n (fun u => Even (Dz n u))
  have hRS' := hRS ((n : ℝ) - 1) (by linarith)
  have hsq : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
  have hre : |(Sn n (1 / 2)).re| ≤ Bnd := (Complex.abs_re_le_norm _).trans hS
  have hdec : Pp - θ₀ / 2 = (Sn n (1 / 2)).re / 2 - (A - Pp) + (ψ₀ - θ₀) / 2 := by
    linarith
  rw [hdec]
  rw [abs_le] at hre ⊢
  constructor <;> nlinarith [Real.sqrt_nonneg (n : ℝ)]

end DigitSums.D5TheoremJ

#print axioms DigitSums.D5TheoremJ.theoremJ
#print axioms DigitSums.D5TheoremJ.theoremJ_of_PropFAt
#print axioms DigitSums.D5TheoremJ.coreJ
#print axioms DigitSums.D5TheoremJ.Jsum_eq_integral
#print axioms DigitSums.D5TheoremJ.corEffective_a
#print axioms DigitSums.D5TheoremJ.corEffective_b
