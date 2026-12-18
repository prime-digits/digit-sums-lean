import DigitSums.H4P.HL.E.R8c_Expand
import DigitSums.H4P.HL.E.R8b_Chain

/-!
# Seat r8c: the Goldston–Yıldırım main term and upper bound (R8.6, R8.6u)

Paper: `h4v73.tex` l.325–329 (main term on vertical Mellin lines) and l.384 (the upper bound
with an exceptional set). The earlier NEW INPUT REQUEST for the GY asymptotic is WITHDRAWN;
both statements are proved here in-house, with no Input.

Route (crude bounds suffice, as the brief allows):
* `gySum_eq_integral` (R8c_Expand): `GYSum = ∫ N^k ∏_a θθ' ∏_{w<p<Y} E_p`.
* pointwise, `N^k ∏θθ' ∏ E_p = ∏_a Φ(x_a) · G(x)` with `Φ` the one-coordinate model integrand
  (R8c_Phi) and `G = ∏_p E_p / ∏_a Z_p` (R8c_Local).
* `phi_main`: `∫ Φ → ∫₀¹ χ'² = 1`, `∫ |Φ| ≤ C₁`; `G_bounds`: `|G - 1| ≤ e^B - 1`, `|G| ≤ e^B`
  with `B = 16k/w + 8^k(|K|/w + 2∑_{p∈E} 1/p)`.
Hence `|GYSum - (∫Φ)^k| ≤ (e^B - 1) C₁^k` and `|GYSum| ≤ e^B C₁^k`.

Note (paper finding, not an error): l.329's bound `|ζ(1+σ+it)|^{-1} ≪ log(…)` and the
cell-count are not needed for the main term; the elementary estimates of R8c_Zeta suffice.
-/

open Real Complex MeasureTheory Set Filter Topology Finset
open H4P.HL.E.R8 H4P.HL.D.R8

namespace H4P.HL.E.R8c

/-! ## `φ(W)/W = ∏_{p ≤ w} (1 - 1/p)` -/

theorem totient_ratio (w : ℕ) :
    (Nat.totient (primorial w) : ℝ) / primorial w =
      ∏ p ∈ (w + 1).primesBelow, (1 - 1 / (p : ℝ)) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors (primorial w))
  push_cast at h
  rw [_root_.primeFactors_primorial] at h
  have hP : (primorial w : ℝ) ≠ 0 := by exact_mod_cast primorial_ne_zero w
  rw [h, mul_div_cancel_left₀ _ hP]
  refine prod_congr rfl fun p _ => ?_
  rw [one_div]

theorem Nc_eq (w : ℕ) (R : ℝ) : Nc w R = Nf w (Real.log R) := by
  unfold Nc Nf; rw [totient_ratio]

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Continuity of `G` -/

theorem continuous_bf_ppow {X : Type*} [TopologicalSpace X] {p : ℕ} (hp : p.Prime) (b : Bool)
    {f : X → ℂ} (hf : Continuous f) : Continuous fun x => bf b (-(p : ℂ) ^ (-f x)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  cases b
  · simp only [bf]; exact continuous_const
  · simp only [bf, ite_true]
    exact (hf.neg.const_cpow (Or.inl hp0)).neg

theorem continuous_zv (L : ℝ) (a : ι) : Continuous fun x : ι → ℝ × ℝ => zv L x a :=
  (continuous_zz L).comp (continuous_fst.comp (continuous_apply a))

theorem continuous_zv' (L : ℝ) (a : ι) : Continuous fun x : ι → ℝ × ℝ => zv' L x a :=
  (continuous_zz L).comp (continuous_snd.comp (continuous_apply a))

theorem prodZ_ne_zero {p : ℕ} (hp : p.Prime) {L : ℝ} (hL : 0 < L) (x : ι → ℝ × ℝ) :
    ∏ a, Zp p (zv L x a) (zv' L x a) ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => Zp_ne_zero hp (zz_re_nonneg hL _) (zz_re_nonneg hL _)

theorem continuous_Gf (ω : ℕ → Finset ι → ℝ) (w Y : ℕ) {L : ℝ} (hL : 0 < L) :
    Continuous (Gf ω w Y L) := by
  unfold Gf
  refine continuous_multiset_prod _ fun p hp => ?_
  have hpp : p.Prime := PS_prime hp
  refine Continuous.div ?_ ?_ fun x => prodZ_ne_zero hpp hL x
  · unfold Ep
    refine continuous_multiset_sum _ fun U _ => continuous_multiset_sum _ fun U' _ => ?_
    refine continuous_const.mul ?_
    unfold mono
    refine continuous_multiset_prod _ fun a _ => ?_
    exact (continuous_bf_ppow hpp _ (continuous_zv L a)).mul
      (continuous_bf_ppow hpp _ (continuous_zv' L a))
  · refine continuous_multiset_prod _ fun a _ => ?_
    exact (continuous_Zp hpp hL).comp (continuous_apply a)

/-! ## The pointwise factorisation -/

theorem integrand_eq (χ : ℝ → ℝ) (ω : ℕ → Finset ι → ℝ) (w Y : ℕ) {L : ℝ} (hL : 0 < L)
    (x : ι → ℝ × ℝ) :
    (Nf w L : ℂ) ^ Fintype.card ι * ((∏ a, theta χ (x a).1 * theta χ (x a).2) *
        ∏ p ∈ PS w Y, Ep ω p (zv L x) (zv' L x)) =
      (∏ a, Phi χ w Y L (x a)) * Gf ω w Y L x := by
  have h1 : ∏ a, Phi χ w Y L (x a) = (Nf w L : ℂ) ^ Fintype.card ι *
      (∏ a, theta χ (x a).1 * theta χ (x a).2) *
        ∏ p ∈ PS w Y, ∏ a, Zp p (zv L x a) (zv' L x a) := by
    calc ∏ a, Phi χ w Y L (x a)
        = ∏ a, ((Nf w L : ℂ) * (theta χ (x a).1 * theta χ (x a).2) *
            ∏ p ∈ PS w Y, Zp p (zv L x a) (zv' L x a)) :=
          prod_congr rfl fun a _ => by unfold Phi zv zv'; ring
      _ = (Nf w L : ℂ) ^ Fintype.card ι * (∏ a, theta χ (x a).1 * theta χ (x a).2) *
            ∏ a, ∏ p ∈ PS w Y, Zp p (zv L x a) (zv' L x a) := by
          rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ]
      _ = _ := by rw [Finset.prod_comm]
  have h2 : (∏ p ∈ PS w Y, ∏ a, Zp p (zv L x a) (zv' L x a)) * Gf ω w Y L x =
      ∏ p ∈ PS w Y, Ep ω p (zv L x) (zv' L x) := by
    unfold Gf
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun p hp => mul_div_cancel₀ _ (prodZ_ne_zero (PS_prime hp) hL x)
  rw [h1, mul_assoc, h2, mul_assoc]

theorem gySum_eq_Phi {χ : ℝ → ℝ} (hχ : ChiHyp χ) {R : ℝ} (hR : 1 < R) {w Y : ℕ}
    (hRY : R < Y) (ω : ℕ → Finset ι → ℝ) :
    ((GYSum χ R w ω : ℝ) : ℂ) =
      ∫ x : ι → ℝ × ℝ, (∏ a, Phi χ w Y (Real.log R) (x a)) * Gf ω w Y (Real.log R) x := by
  rw [gySum_eq_integral hχ hR hRY ω, Nc_eq]
  congr 1; ext x
  exact integrand_eq χ ω w Y (Real.log_pos hR) x

/-! ## The main estimate -/

theorem integral_prod_Phi (χ : ℝ → ℝ) (w Y : ℕ) (L : ℝ) :
    ∫ x : ι → ℝ × ℝ, ∏ a, Phi χ w Y L (x a) = (∫ y, Phi χ w Y L y) ^ Fintype.card ι := by
  rw [volume_pi, integral_fintype_prod_eq_prod (fun _ : ι => Phi χ w Y L), prod_const, card_univ]

theorem integral_prod_norm_Phi (χ : ℝ → ℝ) (w Y : ℕ) (L : ℝ) :
    ∫ x : ι → ℝ × ℝ, ∏ a, ‖Phi χ w Y L (x a)‖ =
      (∫ y, ‖Phi χ w Y L y‖) ^ Fintype.card ι := by
  rw [volume_pi,
    integral_fintype_prod_eq_prod (fun _ : ι => fun y => ‖Phi χ w Y L y‖), prod_const, card_univ]

theorem gy_est {χ : ℝ → ℝ} (hχ : ChiHyp χ) {R : ℝ} (hR : 1 < R) {w Y : ℕ} (hRY : R < Y)
    (ω : ℕ → Finset ι → ℝ) {B : ℝ}
    (hG : ∀ x, ‖Gf ω w Y (Real.log R) x - 1‖ ≤ Real.exp B - 1 ∧
      ‖Gf ω w Y (Real.log R) x‖ ≤ Real.exp B)
    (hPi : Integrable (Phi χ w Y (Real.log R))) :
    ‖((GYSum χ R w ω : ℝ) : ℂ) - (∫ y, Phi χ w Y (Real.log R) y) ^ Fintype.card ι‖ ≤
        (Real.exp B - 1) * (∫ y, ‖Phi χ w Y (Real.log R) y‖) ^ Fintype.card ι ∧
      ‖((GYSum χ R w ω : ℝ) : ℂ)‖ ≤
        Real.exp B * (∫ y, ‖Phi χ w Y (Real.log R) y‖) ^ Fintype.card ι := by
  set L := Real.log R
  have hL : 0 < L := Real.log_pos hR
  set P : (ι → ℝ × ℝ) → ℂ := fun x => ∏ a, Phi χ w Y L (x a) with hPdef
  have hPint : Integrable P := by
    rw [hPdef, volume_pi]; exact Integrable.fintype_prod fun _ => hPi
  have hNint : Integrable fun x : ι → ℝ × ℝ => ∏ a, ‖Phi χ w Y L (x a)‖ := by
    rw [volume_pi]; exact Integrable.fintype_prod (f := fun _ : ι => fun y => ‖Phi χ w Y L y‖)
      fun _ => hPi.norm
  have hGm : AEStronglyMeasurable (Gf ω w Y L) volume :=
    (continuous_Gf ω w Y hL).aestronglyMeasurable
  have hPG : Integrable fun x => P x * Gf ω w Y L x :=
    hPint.mul_bdd hGm (Eventually.of_forall fun x => (hG x).2)
  have hnP : ∀ x, ‖P x‖ = ∏ a, ‖Phi χ w Y L (x a)‖ := fun x => by rw [hPdef]; exact norm_prod _ _
  rw [gySum_eq_Phi hχ hR hRY ω, ← integral_prod_Phi, ← integral_prod_norm_Phi]
  constructor
  · rw [← integral_sub hPG hPint, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hNint.const_mul _) (Eventually.of_forall fun x => ?_)
    rw [show P x * Gf ω w Y L x - P x = P x * (Gf ω w Y L x - 1) by ring, norm_mul, hnP x,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (hG x).1 (prod_nonneg fun _ _ => norm_nonneg _)
  · rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hNint.const_mul _) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, hnP x, mul_comm]
    exact mul_le_mul_of_nonneg_right (hG x).2 (prod_nonneg fun _ _ => norm_nonneg _)

end

/-! ## Elementary bounds -/

theorem exp_sub_one_le_two_mul {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : Real.exp u - 1 ≤ 2 * u := by
  have := Real.abs_exp_sub_one_le (x := u) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at this
  exact (le_abs_self _).trans this

theorem norm_pow_sub_one_le {z : ℂ} {e : ℝ} (hz : ‖z - 1‖ ≤ e) (k : ℕ) :
    ‖z ^ k - 1‖ ≤ Real.exp (k * e) - 1 := by
  have := norm_prod_sub_one_le_exp (Finset.range k) (fun _ => z) (fun _ => e)
    fun _ _ => hz
  simpa [prod_const, sum_const, card_range, nsmul_eq_mul] using this

theorem chiAdm_toHyp {χ : ℝ → ℝ} (h : ChiAdm χ) : ChiHyp χ := ⟨h.smooth, h.supp⟩

/-- Choice of `Y` and the size conditions. -/
theorem Y_choice {L : ℝ} (hL : 1 ≤ L) :
    Real.exp (2 * L ^ 2) ≤ (⌈Real.exp (2 * L ^ 2)⌉₊ : ℝ) ∧
      Real.exp L < (⌈Real.exp (2 * L ^ 2)⌉₊ : ℝ) := by
  refine ⟨Nat.le_ceil _, lt_of_lt_of_le ?_ (Nat.le_ceil _)⟩
  exact Real.exp_lt_exp.mpr (by nlinarith)

/-- `log R ≥ M` for `R ≥ exp M`. -/
theorem log_ge_of_ge_exp {M R : ℝ} (h : Real.exp M ≤ R) : M ≤ Real.log R := by
  have hR : 0 < R := (Real.exp_pos M).trans_le h
  rw [← Real.log_exp M]; exact Real.log_le_log (Real.exp_pos M) h

/-- The common size estimate behind both theorems. -/
theorem gy_core {χ : ℝ → ℝ} (hχ : ChiAdm χ) {C₁ ε' L₀ : ℝ}
    (hC₁ : ∀ L : ℝ, L₀ ≤ L → ∀ w : ℕ, (w : ℝ) ≤ Real.log L → ∀ Y : ℕ,
      Real.exp (2 * L ^ 2) ≤ Y → Integrable (Phi χ w Y L) ∧
        ‖(∫ x, Phi χ w Y L x) - ((∫ t in (0 : ℝ)..1, (deriv χ t) ^ 2 : ℝ) : ℂ)‖ ≤ ε' ∧
          ∫ x, ‖Phi χ w Y L x‖ ≤ C₁)
    {w : ℕ} (hw : 6 ≤ w) {R : ℝ} (hR : Real.exp (max L₀ 1) ≤ R)
    (hwR : (w : ℝ) ≤ Real.log (Real.log R))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℝ} {E : Finset ℕ} {ω : ℕ → Finset ι → ℝ}
    (hω : LocHyp w K E ω) :
    let B := 16 * Fintype.card ι / w + 8 ^ Fintype.card ι * (|K| / w + 2 * ∑ p ∈ E, (1 : ℝ) / p)
    |GYSum χ R w ω - 1| ≤
        (Real.exp B - 1) * (max C₁ 1) ^ Fintype.card ι +
          (Real.exp (Fintype.card ι * ε') - 1) ∧
      |GYSum χ R w ω| ≤ Real.exp B * (max C₁ 1) ^ Fintype.card ι := by
  intro B
  set L := Real.log R with hLdef
  have hL1 : max L₀ 1 ≤ L := log_ge_of_ge_exp hR
  have hL1' : 1 ≤ L := (le_max_right _ _).trans hL1
  have hL0 : L₀ ≤ L := (le_max_left _ _).trans hL1
  have hR1 : 1 < R := by
    have : (1 : ℝ) < Real.exp (max L₀ 1) := Real.one_lt_exp_iff.mpr (by positivity)
    linarith
  set Y := ⌈Real.exp (2 * L ^ 2)⌉₊
  obtain ⟨hY1, hY2⟩ := Y_choice hL1'
  have hRY : R < (Y : ℝ) := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < R)]; exact hY2
  obtain ⟨hPi, hint, hnorm⟩ := hC₁ L hL0 w hwR Y hY1
  rw [hχ.norm, Complex.ofReal_one] at hint
  have hG := fun x => G_bounds hw hω (Real.log_pos hR1) Y x
  obtain ⟨e1, e2⟩ := gy_est (chiAdm_toHyp hχ) hR1 hRY ω hG hPi
  have hn0 : 0 ≤ ∫ y, ‖Phi χ w Y L y‖ := integral_nonneg fun _ => norm_nonneg _
  have hpow : (∫ y, ‖Phi χ w Y L y‖) ^ Fintype.card ι ≤ (max C₁ 1) ^ Fintype.card ι :=
    pow_le_pow_left₀ hn0 (hnorm.trans (le_max_left _ _)) _
  have hB0 : 0 ≤ B := by positivity
  have hreal : ∀ r : ℝ, |r - 1| = ‖(r : ℂ) - 1‖ := fun r => by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · rw [hreal]
    calc ‖((GYSum χ R w ω : ℝ) : ℂ) - 1‖
        ≤ ‖((GYSum χ R w ω : ℝ) : ℂ) - (∫ y, Phi χ w Y L y) ^ Fintype.card ι‖ +
            ‖(∫ y, Phi χ w Y L y) ^ Fintype.card ι - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        gcongr
        · exact e1.trans (mul_le_mul_of_nonneg_left hpow
            (by linarith [Real.add_one_le_exp B]))
        · exact norm_pow_sub_one_le hint _
  · rw [← Real.norm_eq_abs, ← Complex.norm_real]
    exact e2.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_pos B).le)

/-! ## R8.6: the GY main term -/

/-- **`Requested.GYMainTerm` (R8.6, paper l.325–329).** PROVED in-house; no Input. -/
theorem gyMainTerm : Requested.GYMainTerm := by
  intro ρ χ hχA K ε₀ hε₀
  set ε := min ε₀ 1 with hεdef
  have hε : 0 < ε := lt_min hε₀ one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  obtain ⟨C₁, hC₁⟩ := phi_main (chiAdm_toHyp hχA)
  set M := (max C₁ 1) ^ ρ with hMdef
  have hM1 : 1 ≤ M := one_le_pow₀ (le_max_right _ _)
  set ε' := ε / (4 * (ρ + 1)) with hε'def
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨L₀, hL₀⟩ := hC₁ ε' hε'0
  set β := ε / (4 * M) with hβdef
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by
    rw [hβdef, div_le_one (by positivity)]; nlinarith
  have h8 : (0 : ℝ) < 8 ^ ρ := by positivity
  refine ⟨β / (4 * 8 ^ ρ), by positivity, ⌈(64 * ρ + 4 * 8 ^ ρ * |K|) / β⌉₊ + 6,
    Real.exp (max L₀ 1), ?_⟩
  intro w hw R hR hwR ι _ _ hk ω hω
  obtain ⟨E, _, hEsum, hoff⟩ := hω.exc
  have hloc : LocHyp w K E ω := ⟨hω.nonneg, hω.anti, hω.single, hoff⟩
  have hw6 : 6 ≤ w := le_trans (Nat.le_add_left _ _) hw
  obtain ⟨hmain, -⟩ := gy_core hχA hL₀ hw6 hR hwR hloc
  set k := Fintype.card ι
  have hkρ : (k : ℝ) ≤ ρ := by exact_mod_cast hk
  have hwpos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hwge : (64 * ρ + 4 * 8 ^ ρ * |K|) / β ≤ w := by
    have := Nat.le_ceil ((64 * ρ + 4 * 8 ^ ρ * |K|) / β)
    have h2 : ((⌈(64 * ρ + 4 * 8 ^ ρ * |K|) / β⌉₊ + 6 : ℕ) : ℝ) ≤ w := by exact_mod_cast hw
    push_cast at h2; linarith
  have hwge' : 64 * ρ + 4 * 8 ^ ρ * |K| ≤ β * w := by
    rw [div_le_iff₀ hβ0] at hwge; linarith
  have h8k : (8 : ℝ) ^ k ≤ 8 ^ ρ := pow_le_pow_right₀ (by norm_num) hk
  have hE0 : 0 ≤ ∑ p ∈ E, (1 : ℝ) / p := sum_nonneg fun _ _ => by positivity
  -- the size of `B`
  have hB : 16 * (k : ℝ) / w + 8 ^ k * (|K| / w + 2 * ∑ p ∈ E, (1 : ℝ) / p) ≤ β := by
    have t1 : 16 * (k : ℝ) / w ≤ β / 4 := by
      rw [div_le_iff₀ hwpos]; nlinarith [abs_nonneg K]
    have t2 : (8 : ℝ) ^ k * (|K| / w) ≤ β / 4 := by
      calc (8 : ℝ) ^ k * (|K| / w) ≤ 8 ^ ρ * (|K| / w) :=
            mul_le_mul_of_nonneg_right h8k (by positivity)
        _ = 8 ^ ρ * |K| / w := by ring
        _ ≤ β / 4 := by rw [div_le_iff₀ hwpos]; nlinarith
    have t3 : (8 : ℝ) ^ k * (2 * ∑ p ∈ E, (1 : ℝ) / p) ≤ β / 2 := by
      calc (8 : ℝ) ^ k * (2 * ∑ p ∈ E, (1 : ℝ) / p) ≤ 8 ^ ρ * (2 * (β / (4 * 8 ^ ρ))) := by
            gcongr
        _ = β / 2 := by field_simp; ring
    nlinarith
  have hB0 : 0 ≤ 16 * (k : ℝ) / w + 8 ^ k * (|K| / w + 2 * ∑ p ∈ E, (1 : ℝ) / p) := by
    positivity
  have eB := exp_sub_one_le_two_mul hB0 (hB.trans hβ1)
  have hMk : (max C₁ 1) ^ k ≤ M := pow_le_pow_right₀ (le_max_right _ _) hk
  have hke : (k : ℝ) * ε' ≤ 1 := by
    have : (k : ℝ) * ε' ≤ ρ * (ε / (4 * (ρ + 1))) := by gcongr
    have h2 : (ρ : ℝ) * (ε / (4 * (ρ + 1))) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have eK := exp_sub_one_le_two_mul (by positivity) hke
  have hfin : |GYSum χ R w ω - 1| ≤ ε := by
    refine hmain.trans ?_
    have a1 : (Real.exp (16 * (k : ℝ) / w + 8 ^ k * (|K| / w + 2 * ∑ p ∈ E, (1 : ℝ) / p)) - 1) *
        (max C₁ 1) ^ k ≤ 2 * β * M := by
      have hpos : 0 ≤ Real.exp (16 * (k : ℝ) / w +
          8 ^ k * (|K| / w + 2 * ∑ p ∈ E, (1 : ℝ) / p)) - 1 := by
        linarith [Real.add_one_le_exp (16 * (k : ℝ) / w +
          8 ^ k * (|K| / w + 2 * ∑ p ∈ E, (1 : ℝ) / p))]
      calc _ ≤ (2 * β) * M := by
            gcongr
            linarith
        _ = 2 * β * M := rfl
    have a2 : 2 * β * M = ε / 2 := by rw [hβdef]; field_simp; ring
    have a3 : 2 * ((k : ℝ) * ε') ≤ ε / 2 := by
      have : (k : ℝ) * ε' ≤ ρ * (ε / (4 * (ρ + 1))) := by gcongr
      have h2 : (ρ : ℝ) * (ε / (4 * (ρ + 1))) ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    linarith
  exact hfin.trans (min_le_left _ _)

/-! ## R8.6u: the GY upper bound with an exceptional set -/

/-- **`R8b.GYUpperLocal` (R8.6u, paper l.384 with l.325–329).** PROVED in-house; no Input. -/
theorem gyUpperLocal : R8b.GYUpperLocal := by
  intro ρ χ hχA K
  obtain ⟨C₁, hC₁⟩ := phi_main (chiAdm_toHyp hχA)
  obtain ⟨L₀, hL₀⟩ := hC₁ 1 one_pos
  refine ⟨(max C₁ 1) ^ ρ * Real.exp (16 * ρ / 6 + 8 ^ ρ * (|K| / 6)), 2 * 8 ^ ρ, 6,
    Real.exp (max L₀ 1), ?_⟩
  intro w hw R hR hwR ι _ _ hk ω E hω
  have hloc : LocHyp w K E ω := ⟨hω.nonneg, hω.anti, hω.single, hω.off⟩
  obtain ⟨-, hup⟩ := gy_core hχA hL₀ hw hR hwR hloc
  set k := Fintype.card ι
  have hw6 : (6 : ℝ) ≤ w := by exact_mod_cast hw
  have hwpos : (0 : ℝ) < w := by linarith
  have hkρ : (k : ℝ) ≤ ρ := by exact_mod_cast hk
  have h8k : (8 : ℝ) ^ k ≤ 8 ^ ρ := pow_le_pow_right₀ (by norm_num) hk
  have hE0 : 0 ≤ ∑ p ∈ E, (1 : ℝ) / p := sum_nonneg fun _ _ => by positivity
  have hMk : (max C₁ 1) ^ k ≤ (max C₁ 1) ^ ρ := pow_le_pow_right₀ (le_max_right _ _) hk
  have hB : 16 * (k : ℝ) / w + 8 ^ k * (|K| / w + 2 * ∑ p ∈ E, (1 : ℝ) / p) ≤
      (16 * ρ / 6 + 8 ^ ρ * (|K| / 6)) + 2 * 8 ^ ρ * ∑ p ∈ E, (1 : ℝ) / p := by
    have t1 : 16 * (k : ℝ) / w ≤ 16 * ρ / 6 := by
      rw [div_le_div_iff₀ hwpos (by norm_num)]; nlinarith
    have t2 : |K| / (w : ℝ) ≤ |K| / 6 := div_le_div_of_nonneg_left (abs_nonneg K) (by norm_num) hw6
    have t3 : (8 : ℝ) ^ k * (|K| / w + 2 * ∑ p ∈ E, (1 : ℝ) / p) ≤
        8 ^ ρ * (|K| / 6 + 2 * ∑ p ∈ E, (1 : ℝ) / p) := by gcongr
    nlinarith
  calc GYSum χ R w ω ≤ |GYSum χ R w ω| := le_abs_self _
    _ ≤ _ := hup
    _ ≤ Real.exp ((16 * ρ / 6 + 8 ^ ρ * (|K| / 6)) + 2 * 8 ^ ρ * ∑ p ∈ E, (1 : ℝ) / p) *
          (max C₁ 1) ^ ρ := by
        gcongr
    _ = _ := by rw [Real.exp_add]; ring

end H4P.HL.E.R8c
