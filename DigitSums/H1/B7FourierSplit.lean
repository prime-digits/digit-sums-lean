import Mathlib
import DigitSums.H1.HeadlineB6
import DigitSums.H1.SpecB7LargeBase
import DigitSums.H1.B7WireCore

/-!
# Fourier Split Infrastructure for Large-Base & Shifted Thue–Morse Wiring

Proves (with zero `sorry`, zero `axiom`, zero `native_decide`):
1. Analytic linearity & subadditivity for `sumAP`, `deltaAP`, `maxAPMod`, including
   `maxAPMod_deltaAP_le_two_sumAP` (converting any uncentered `sumAP` bound to a centered
   `deltaAP` bound).
2. `prog_bound_from_interior`: lifts `DigitSums.H1.headlineB6_of_weil` (`RedM.WeilKloosterman`)
   to a uniform power-saving AP bound for any additive character `n ↦ e(h n / P)` with
   `N ≤ P ≤ C_P N` and `heightAtLeast P (h / P) (P^σ)`.
3. `parseval_subset_l2`: `∑_{n ∈ Icc 1 N} ‖∑_{h ∈ S} c_h e(h n / P)‖^2 ≤ P ∑_{h ∈ S} ‖c_h‖^2`
   for `N ≤ P`, `S ⊆ range P`.
4. `dft_high_freq_ap_bound`: universal high-frequency AP bound combining `prog_bound_from_interior`,
   `B7WireCore.crt_l2_ap_bound`, and `parseval_subset_l2` for any threshold `τ ≥ 0`.
5. `parseval_phi_unit`: exact Parseval identity `∑_{d < b} phi b ((t + d) / b)^2 = 1`.
6. `chernoff_M_two_sub_lambda`: for `b ≥ 2` and `γ > Cstar b / log b`, there exist
   `λ ∈ (0, 1/2)` and `η > 0` such that `∀ t : ℝ, MpSum b (2 - λ) t ≤ b^(λ * γ - η)`.
-/

namespace B7FourierSplit

open Real Complex Finset
open SpecB7LargeBase B7WireCore
open DigitSums.H1.Spec DigitSums.H1.SpecHeadline
open scoped Classical

set_option linter.unusedVariables false

/-! ### 1. Character Bridge & Linearity of `sumAP`, `deltaAP`, `maxAPMod` -/

/-- `SpecB7LargeBase.e` and `DigitSums.H1.Spec.e` are identical. -/
lemma spec_e_eq_H1_e (t : ℝ) : SpecB7LargeBase.e t = DigitSums.H1.Spec.e t := rfl

lemma norm_spec_e (t : ℝ) : ‖SpecB7LargeBase.e t‖ = 1 :=
  DigitSums.H1.MiddleBlock.norm_e' t

lemma spec_e_add (x y : ℝ) : SpecB7LargeBase.e (x + y) = SpecB7LargeBase.e x * SpecB7LargeBase.e y :=
  DigitSums.H1.MiddleBlock.e_add' x y

lemma spec_e_int (z : ℤ) : SpecB7LargeBase.e (z : ℝ) = 1 :=
  DigitSums.H1.MiddleBlock.e_int z

lemma maxAPMod_nonneg (N q : ℕ) (term : ℕ → ℕ → ℕ → ℂ) :
    0 ≤ maxAPMod N q term := by
  unfold maxAPMod
  exact (Finset.le_fold_max (b := (0 : ℝ)) (c := (0 : ℝ))).mpr (Or.inl le_rfl)

lemma norm_le_maxAPMod {N q y a : ℕ} (term : ℕ → ℕ → ℕ → ℂ)
    (hy : y ∈ Finset.Icc 1 N) (ha : a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q)) :
    ‖term y q a‖ ≤ maxAPMod N q term := by
  unfold maxAPMod
  have h1 : ‖term y q a‖ ≤
      ((Finset.range q).filter (fun a => Nat.Coprime a q)).fold max (0 : ℝ)
        (fun a => ‖term y q a‖) :=
    (Finset.le_fold_max (b := (0 : ℝ)) (c := ‖term y q a‖)).mpr (Or.inr ⟨a, ha, le_rfl⟩)
  exact le_trans h1 ((Finset.le_fold_max (b := (0 : ℝ)) (c := _)).mpr (Or.inr ⟨y, hy, le_rfl⟩))

lemma maxAPMod_add_le (N q : ℕ) (t₁ t₂ : ℕ → ℕ → ℕ → ℂ) :
    maxAPMod N q (fun y q a => t₁ y q a + t₂ y q a) ≤
      maxAPMod N q t₁ + maxAPMod N q t₂ := by
  unfold maxAPMod
  rw [Finset.fold_max_le]
  refine ⟨add_nonneg (maxAPMod_nonneg N q t₁) (maxAPMod_nonneg N q t₂), ?_⟩
  intro y hy
  rw [Finset.fold_max_le]
  refine ⟨add_nonneg (maxAPMod_nonneg N q t₁) (maxAPMod_nonneg N q t₂), ?_⟩
  intro a ha
  exact le_trans (norm_add_le _ _)
    (add_le_add (norm_le_maxAPMod t₁ hy ha) (norm_le_maxAPMod t₂ hy ha))

lemma maxAPMod_smul_le (N q : ℕ) (c : ℂ) (t : ℕ → ℕ → ℕ → ℂ) :
    maxAPMod N q (fun y q a => c * t y q a) ≤ ‖c‖ * maxAPMod N q t := by
  unfold maxAPMod
  rw [Finset.fold_max_le]
  refine ⟨mul_nonneg (norm_nonneg c) (maxAPMod_nonneg N q t), ?_⟩
  intro y hy
  rw [Finset.fold_max_le]
  refine ⟨mul_nonneg (norm_nonneg c) (maxAPMod_nonneg N q t), ?_⟩
  intro a ha
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_maxAPMod t hy ha) (norm_nonneg c)

lemma maxAPMod_sum_le {ι : Type*} (s : Finset ι) (N q : ℕ) (t : ι → ℕ → ℕ → ℕ → ℂ) :
    maxAPMod N q (fun y q a => ∑ i ∈ s, t i y q a) ≤ ∑ i ∈ s, maxAPMod N q (t i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold maxAPMod
    rw [Finset.fold_max_le]
    refine ⟨le_rfl, fun y _ => ?_⟩
    rw [Finset.fold_max_le]
    exact ⟨le_rfl, fun a _ => by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact le_trans (maxAPMod_add_le N q (t i) (fun y q a => ∑ j ∈ s, t j y q a))
      (add_le_add le_rfl ih)

lemma sumAP_add (f : ℕ → ℝ) (F₁ F₂ : ℕ → ℂ) (y q a : ℕ) :
    sumAP f (fun n => F₁ n + F₂ n) y q a = sumAP f F₁ y q a + sumAP f F₂ y q a := by
  unfold sumAP
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => by ring

lemma deltaAP_add (f : ℕ → ℝ) (F₁ F₂ : ℕ → ℂ) (y q a : ℕ) :
    deltaAP f (fun n => F₁ n + F₂ n) y q a = deltaAP f F₁ y q a + deltaAP f F₂ y q a := by
  unfold deltaAP
  have h1 :
      ∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q), (f m : ℂ) * (F₁ m + F₂ m) =
      (∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q), (f m : ℂ) * F₁ m) +
      (∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q), (f m : ℂ) * F₂ m) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => mul_add _ _ _
  have h2 :
      ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q), (f m : ℂ) * (F₁ m + F₂ m) =
      (∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q), (f m : ℂ) * F₁ m) +
      (∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q), (f m : ℂ) * F₂ m) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => mul_add _ _ _
  rw [h1, h2]; ring

lemma sumAP_sum {ι : Type*} (s : Finset ι) (f : ℕ → ℝ) (c : ι → ℂ) (χ : ι → ℕ → ℂ)
    (y q a : ℕ) :
    sumAP f (fun n => ∑ i ∈ s, c i * χ i n) y q a =
      ∑ i ∈ s, c i * sumAP f (χ i) y q a := by
  unfold sumAP
  calc ∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q),
        (f m : ℂ) * ∑ i ∈ s, c i * χ i m
      = ∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q),
        ∑ i ∈ s, c i * ((f m : ℂ) * χ i m) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i ∈ s, ∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q),
        c i * ((f m : ℂ) * χ i m) := Finset.sum_comm
    _ = ∑ i ∈ s, c i * ∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q),
        (f m : ℂ) * χ i m := by
          refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]

lemma sum_maxAPMod_fourier_le {ι : Type*} (s : Finset ι) (Q : Finset ℕ) (N : ℕ)
    (f : ℕ → ℝ) (F : ℕ → ℂ) (c : ι → ℂ) (χ : ι → ℕ → ℂ)
    (hF : ∀ n ∈ Finset.Icc 1 N, F n = ∑ i ∈ s, c i * χ i n) :
    ∑ q ∈ Q, maxAPMod N q (sumAP f F) ≤
      ∑ i ∈ s, ‖c i‖ * ∑ q ∈ Q, maxAPMod N q (sumAP f (χ i)) := by
  have hEq : ∀ q ∈ Q, maxAPMod N q (sumAP f F) =
      maxAPMod N q (fun y q a => ∑ i ∈ s, c i * sumAP f (χ i) y q a) := by
    intro q _
    unfold maxAPMod
    refine Finset.fold_congr fun y hy => ?_
    refine Finset.fold_congr fun a _ => ?_
    congr 1; dsimp only
    rw [← sumAP_sum]
    unfold sumAP
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmN : m ∈ Finset.Icc 1 N := by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm hy ⊢
      exact ⟨hm.1.1, le_trans hm.1.2 hy.2⟩
    rw [hF m hmN]
  calc ∑ q ∈ Q, maxAPMod N q (sumAP f F)
      = ∑ q ∈ Q, maxAPMod N q (fun y q a => ∑ i ∈ s, c i * sumAP f (χ i) y q a) :=
        Finset.sum_congr rfl hEq
    _ ≤ ∑ q ∈ Q, ∑ i ∈ s, maxAPMod N q (fun y q a => c i * sumAP f (χ i) y q a) :=
        Finset.sum_le_sum fun q _ => maxAPMod_sum_le s N q (fun i y q a => c i * sumAP f (χ i) y q a)
    _ ≤ ∑ q ∈ Q, ∑ i ∈ s, ‖c i‖ * maxAPMod N q (sumAP f (χ i)) :=
        Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun i _ =>
          maxAPMod_smul_le N q (c i) (sumAP f (χ i))
    _ = ∑ i ∈ s, ∑ q ∈ Q, ‖c i‖ * maxAPMod N q (sumAP f (χ i)) := Finset.sum_comm
    _ = ∑ i ∈ s, ‖c i‖ * ∑ q ∈ Q, maxAPMod N q (sumAP f (χ i)) := by
        refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]

/-- Centered AP discrepancy is bounded by twice the uncentered AP maximum:
`maxAPMod N q (deltaAP f F) ≤ 2 * maxAPMod N q (sumAP f F)` for every `q ≥ 1`. -/
theorem maxAPMod_deltaAP_le_two_sumAP (N q : ℕ) (hq : 1 ≤ q) (f : ℕ → ℝ) (F : ℕ → ℂ) :
    maxAPMod N q (deltaAP f F) ≤ 2 * maxAPMod N q (sumAP f F) := by
  have hphi_pos : 0 < Nat.totient q := Nat.totient_pos.mpr (by omega)
  have hphi_card : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
    rw [Nat.totient_eq_card_coprime]
    congr 1; ext a; simp [Nat.coprime_comm]
  have hcop_mod : ∀ m : ℕ, (m % q).Coprime q ↔ m.Coprime q := fun m => by
    unfold Nat.Coprime; rw [← Nat.gcd_rec, Nat.gcd_comm]
  have hMnn : 0 ≤ maxAPMod N q (sumAP f F) := maxAPMod_nonneg N q (sumAP f F)
  change ((Finset.Icc 1 N).fold max (0 : ℝ) (fun y =>
    ((Finset.range q).filter (fun a => Nat.Coprime a q)).fold max (0 : ℝ)
      (fun a => ‖deltaAP f F y q a‖))) ≤ 2 * maxAPMod N q (sumAP f F)
  rw [Finset.fold_max_le]
  refine ⟨by linarith, fun y hy => ?_⟩
  rw [Finset.fold_max_le]
  refine ⟨by linarith, fun a ha => ?_⟩
  have hcop_split :
      ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q), (f m : ℂ) * F m =
      ∑ a' ∈ (Finset.range q).filter (fun a' => Nat.Coprime a' q), sumAP f F y q a' := by
    have hmaps : ∀ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q),
        m % q ∈ (Finset.range q).filter (fun a' => Nat.Coprime a' q) := by
      intro m hm
      rw [Finset.mem_filter] at hm ⊢
      exact ⟨Finset.mem_range.mpr (Nat.mod_lt m (by omega)), (hcop_mod m).mpr hm.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun a' ha' => ?_
    unfold sumAP
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter] at ha' ⊢
    constructor
    · rintro ⟨⟨hm1, _⟩, hmod⟩
      exact ⟨hm1, by rw [hmod, Nat.mod_eq_of_lt (Finset.mem_range.mp ha'.1)]⟩
    · rintro ⟨hm1, hmod⟩
      have hmod' : m % q = a' := by rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp ha'.1)] at hmod
      exact ⟨⟨hm1, (hcop_mod m).mp (hmod'.symm ▸ ha'.2)⟩, hmod'⟩
  have hmain : ‖sumAP f F y q a‖ ≤ maxAPMod N q (sumAP f F) :=
    norm_le_maxAPMod (sumAP f F) hy ha
  have havg : ‖((Nat.totient q : ℂ)⁻¹) *
      ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q), (f m : ℂ) * F m‖ ≤
      maxAPMod N q (sumAP f F) := by
    rw [hcop_split, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ a' ∈ (Finset.range q).filter (fun a' => Nat.Coprime a' q), sumAP f F y q a'‖ ≤
        (Nat.totient q : ℝ) * maxAPMod N q (sumAP f F) := by
      calc ‖∑ a' ∈ (Finset.range q).filter (fun a' => Nat.Coprime a' q), sumAP f F y q a'‖
          ≤ ∑ a' ∈ (Finset.range q).filter (fun a' => Nat.Coprime a' q), ‖sumAP f F y q a'‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _a' ∈ (Finset.range q).filter (fun a' => Nat.Coprime a' q),
              maxAPMod N q (sumAP f F) :=
            Finset.sum_le_sum fun a' ha' => norm_le_maxAPMod (sumAP f F) hy ha'
        _ = (Nat.totient q : ℝ) * maxAPMod N q (sumAP f F) := by
            rw [Finset.sum_const, hphi_card, nsmul_eq_mul]
    have hphiR : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr hphi_pos
    calc ((Nat.totient q : ℝ)⁻¹) *
          ‖∑ a' ∈ (Finset.range q).filter (fun a' => Nat.Coprime a' q), sumAP f F y q a'‖
        ≤ ((Nat.totient q : ℝ)⁻¹) * ((Nat.totient q : ℝ) * maxAPMod N q (sumAP f F)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = maxAPMod N q (sumAP f F) := by field_simp
  have htri : ‖deltaAP f F y q a‖ ≤ ‖sumAP f F y q a‖ +
      ‖((Nat.totient q : ℂ)⁻¹) *
        ∑ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q), (f m : ℂ) * F m‖ :=
    norm_sub_le _ _
  linarith

lemma combine_power_savings {C₁ C₂ c₁ c₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {N : ℕ} (hN : 2 ≤ N) :
    C₁ * (N : ℝ) ^ (1 - c₁) + C₂ * (N : ℝ) ^ (1 - c₂) ≤
      (C₁ + C₂) * (N : ℝ) ^ (1 - min c₁ c₂) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have h1 : (N : ℝ) ^ (1 - c₁) ≤ (N : ℝ) ^ (1 - min c₁ c₂) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_left c₁ c₂])
  have h2 : (N : ℝ) ^ (1 - c₂) ≤ (N : ℝ) ^ (1 - min c₁ c₂) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_right c₁ c₂])
  calc C₁ * (N : ℝ) ^ (1 - c₁) + C₂ * (N : ℝ) ^ (1 - c₂)
      ≤ C₁ * (N : ℝ) ^ (1 - min c₁ c₂) + C₂ * (N : ℝ) ^ (1 - min c₁ c₂) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hC₁) (mul_le_mul_of_nonneg_left h2 hC₂)
    _ = (C₁ + C₂) * (N : ℝ) ^ (1 - min c₁ c₂) := by ring

lemma power_saving_le_log_power {c A₀ : ℝ} (hc : 0 < c) (hA₀ : 0 < A₀)
    {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ (1 - c) ≤ (A₀ / c) ^ A₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by
  have hx_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hx_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hx_gt1
  set a : ℝ := c / A₀
  have ha_pos : 0 < a := div_pos hc hA₀
  have h1 : a * Real.log (N : ℝ) ≤ (N : ℝ) ^ a := by
    have hlog_xa : Real.log ((N : ℝ) ^ a) = a * Real.log (N : ℝ) := Real.log_rpow hx_pos a
    have hle : Real.log ((N : ℝ) ^ a) ≤ (N : ℝ) ^ a - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos a)
    linarith
  have h2 : Real.log (N : ℝ) ≤ (A₀ / c) * (N : ℝ) ^ a := by
    have hdiv := (le_div_iff₀' ha_pos).mpr h1
    have hinv : (1 / a) * (N : ℝ) ^ a = (A₀ / c) * (N : ℝ) ^ a := by
      simp only [a]; field_simp
    linarith [show (N : ℝ) ^ a / a = (1 / a) * (N : ℝ) ^ a by ring]
  have h3 : (Real.log (N : ℝ)) ^ A₀ ≤ (A₀ / c) ^ A₀ * (N : ℝ) ^ c := by
    have hpow := Real.rpow_le_rpow (le_of_lt hlog_pos) h2 (le_of_lt hA₀)
    rw [Real.mul_rpow (le_of_lt (div_pos hA₀ hc)) (le_of_lt (Real.rpow_pos_of_pos hx_pos a))] at hpow
    rw [← Real.rpow_mul (le_of_lt hx_pos)] at hpow
    have haA : a * A₀ = c := by simp only [a]; field_simp
    rwa [haA] at hpow
  have hfac_pos : 0 < (N : ℝ) ^ (1 - c) * (Real.log (N : ℝ)) ^ (-A₀) :=
    mul_pos (Real.rpow_pos_of_pos hx_pos _) (Real.rpow_pos_of_pos hlog_pos _)
  have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hfac_pos)
  have hL : (N : ℝ) ^ (1 - c) * (Real.log (N : ℝ)) ^ (-A₀) * (Real.log (N : ℝ)) ^ A₀ =
      (N : ℝ) ^ (1 - c) := by
    rw [mul_assoc, ← Real.rpow_add hlog_pos]; simp
  have hR : (N : ℝ) ^ (1 - c) * (Real.log (N : ℝ)) ^ (-A₀) * ((A₀ / c) ^ A₀ * (N : ℝ) ^ c) =
      (A₀ / c) ^ A₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by
    have hNc : (N : ℝ) ^ (1 - c) * (N : ℝ) ^ c = (N : ℝ) := by
      rw [← Real.rpow_add hx_pos]; simp
    calc (N : ℝ) ^ (1 - c) * (Real.log (N : ℝ)) ^ (-A₀) * ((A₀ / c) ^ A₀ * (N : ℝ) ^ c)
        = (A₀ / c) ^ A₀ * ((N : ℝ) ^ (1 - c) * (N : ℝ) ^ c) * (Real.log (N : ℝ)) ^ (-A₀) := by ring
      _ = (A₀ / c) ^ A₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by rw [hNc]
  linarith

/-! ### 2. Lifting `DigitSums.H1.headlineB6_of_weil` to High-Height Additive Twists -/

/-- Scale transfer for `heightAtLeast`: if `heightAtLeast P ξ (P^σ)` and `M ∈ [N^(1 - η0), N]`
with `N ≤ P ≤ C_P * N`, `η0 ≤ σ / 4`, and `C_P ≤ N^(σ / 4)`, then `heightAtLeast M ξ (M^(σ / 2))`. -/
lemma heightAtLeast_scale_transfer {N P : ℕ} {M C_P σ η0 ξ : ℝ}
    (hN : 2 ≤ N) (hNP : N ≤ P) (hPC : (P : ℝ) ≤ C_P * (N : ℝ))
    (hσ0 : 0 < σ) (hη0 : 0 < η0) (hησ : η0 ≤ σ / 4) (hCP : C_P ≤ (N : ℝ) ^ (σ / 4))
    (hMlo : (N : ℝ) ^ (1 - η0) ≤ M) (hMhi : M ≤ (N : ℝ))
    (hH : heightAtLeast (P : ℝ) ξ ((P : ℝ) ^ σ)) :
    heightAtLeast M ξ (M ^ (σ / 2)) := by
  intro j hj
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hMlo
  have hMP : M ≤ (P : ℝ) := hMhi.trans (by exact_mod_cast hNP)
  have hratio_ge1 : (1 : ℝ) ≤ (P : ℝ) / M := (one_le_div hMpos).mpr hMP
  have hratio_pos : 0 < (P : ℝ) / M := by linarith
  have hHj := hH j hj
  -- j + P * dnint(j * ξ) ≤ (P / M) * (j + M * dnint(j * ξ))
  have hscale : (j : ℝ) + (P : ℝ) * dnint ((j : ℝ) * ξ) ≤
      ((P : ℝ) / M) * ((j : ℝ) + M * dnint ((j : ℝ) * ξ)) := by
    have h1 : (j : ℝ) ≤ ((P : ℝ) / M) * (j : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg j) hratio_ge1
    have h2 : (P : ℝ) * dnint ((j : ℝ) * ξ) = ((P : ℝ) / M) * (M * dnint ((j : ℝ) * ξ)) := by
      field_simp
    linarith
  -- P / M ≤ C_P * N^η0 ≤ N^(σ/4 + η0)
  have hratio_le : (P : ℝ) / M ≤ (N : ℝ) ^ (σ / 4 + η0) := by
    have h1 : (P : ℝ) / M ≤ C_P * (N : ℝ) / (N : ℝ) ^ (1 - η0) :=
      div_le_div₀ (le_trans (Nat.cast_nonneg P) hPC) hPC (Real.rpow_pos_of_pos hNpos _) hMlo
    have h2 : (N : ℝ) / (N : ℝ) ^ (1 - η0) = (N : ℝ) ^ η0 := by
      rw [div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos hNpos _))]
      rw [← Real.rpow_add hNpos]; ring_nf; exact (Real.rpow_one _).symm
    have h3 : C_P * (N : ℝ) / (N : ℝ) ^ (1 - η0) = C_P * (N : ℝ) ^ η0 := by
      rw [mul_div_assoc, h2]
    rw [h3] at h1
    calc (P : ℝ) / M ≤ C_P * (N : ℝ) ^ η0 := h1
      _ ≤ (N : ℝ) ^ (σ / 4) * (N : ℝ) ^ η0 :=
          mul_le_mul_of_nonneg_right hCP (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ (σ / 4 + η0) := (Real.rpow_add hNpos _ _).symm
  -- M^(σ/2) * (P/M) ≤ N^(σ/2) * N^(σ/4 + η0) ≤ N^σ ≤ P^σ
  have hprod_le : M ^ (σ / 2) * ((P : ℝ) / M) ≤ (P : ℝ) ^ σ := by
    have hMσ : M ^ (σ / 2) ≤ (N : ℝ) ^ (σ / 2) :=
      Real.rpow_le_rpow hMpos.le hMhi (by linarith)
    have hNPσ : (N : ℝ) ^ σ ≤ (P : ℝ) ^ σ :=
      Real.rpow_le_rpow hNpos.le (by exact_mod_cast hNP) hσ0.le
    calc M ^ (σ / 2) * ((P : ℝ) / M)
        ≤ (N : ℝ) ^ (σ / 2) * (N : ℝ) ^ (σ / 4 + η0) :=
          mul_le_mul hMσ hratio_le hratio_pos.le (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ (σ / 2 + (σ / 4 + η0)) := (Real.rpow_add hNpos _ _).symm
      _ ≤ (N : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ ≤ (P : ℝ) ^ σ := hNPσ
  have hfinal : ((P : ℝ) / M) * M ^ (σ / 2) ≤ ((P : ℝ) / M) * ((j : ℝ) + M * dnint ((j : ℝ) * ξ)) := by
    linarith
  exact le_of_mul_le_mul_left hfinal hratio_pos

/-- **Interior AP Bound for High-Height Additive Twists** (from `RedM.WeilKloosterman` alone):
For any `θ ∈ (0, 4/9)`, `σ ∈ (0, 1/2)`, and `C_P ≥ 1`, there exist `δ_int > 0` and `K_int > 0`
(independent of `f, N, P, h`) such that whenever `N ≥ 2`, `N ≤ P ≤ C_P * N`, and
`heightAtLeast P (h / P) (P^σ)`,
`∑_{q ≤ N^θ} maxAPMod N q (sumAP (stdWeightVal f) (fun n => e(h n / P))) ≤ K_int * N^(1 - δ_int)`. -/
theorem prog_bound_from_interior
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (θ σ : ℝ) (hθ0 : 0 < θ) (hθ : θ < 4 / 9) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ (δ_int : ℝ), 0 < δ_int ∧ ∀ (C_P : ℝ), 1 ≤ C_P → ∃ (K_int : ℝ), 0 < K_int ∧
      ∀ (f : ArithWeight) (N P h : ℕ), 2 ≤ N → N ≤ P → (P : ℝ) ≤ C_P * (N : ℝ) →
        heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ) →
        ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
          maxAPMod N q (sumAP (stdWeightVal f)
            (fun n => SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ)))) ≤
          K_int * (N : ℝ) ^ (1 - δ_int) := by
  have hI := (DigitSums.H1.headlineB6_of_weil hW).1
  set θ' : ℝ := (θ + 4 / 9) / 2 with hθ'_def
  have hθ'0 : 0 < θ' := by linarith
  have hθ'lt : θ' < 4 / 9 := by linarith
  have hθlt' : θ < θ' := by linarith
  obtain ⟨c0, hc0, K0, hK0⟩ := hI θ' hθ'0 hθ'lt (σ / 2) (by linarith) (by linarith)
  have hIB := DigitSums.H1.MiddleBlock.intBound_of θ' (σ / 2) c0 K0 hK0
  set c : ℝ := min c0 (1 / 2)
  set K : ℝ := max K0 0
  have hc_pos : 0 < c := lt_min hc0 (by norm_num)
  have hc_le : c ≤ 1 / 2 := min_le_right _ _
  have hK_nn : 0 ≤ K := le_max_right _ _
  set η0 : ℝ := min (σ / 4) ((θ' - θ) / θ')
  have hη0_pos : 0 < η0 := lt_min (by linarith) (div_pos (by linarith) hθ'0)
  have hη0_σ : η0 ≤ σ / 4 := min_le_left _ _
  have hη0_θ : θ ≤ (1 - η0) * θ' := by
    have h1 : η0 ≤ (θ' - θ) / θ' := min_le_right _ _
    have h2 : η0 * θ' ≤ θ' - θ := (le_div_iff₀ hθ'0).mp h1
    nlinarith
  set δ_int : ℝ := min c η0 / 4 with hδ_def
  have hδ_pos : 0 < δ_int := by have := lt_min hc_pos hη0_pos; linarith
  have hδ_c : δ_int ≤ c / 4 := by have := min_le_left c η0; linarith
  have hδ_η : δ_int ≤ η0 / 4 := by have := min_le_right c η0; linarith
  refine ⟨δ_int, hδ_pos, fun C_P hCP1 => ?_⟩
  set N0 : ℝ := max ((2 : ℝ) ^ (1 / (1 - η0))) (C_P ^ (1 / (σ / 4)))
  set Kbig : ℝ := (1 + 1 / (δ_int / 4)) ^ 2 * (3 + 8 * K)
  set K_int : ℝ := max (max (2 * N0 ^ 3) Kbig) 1
  have hK_int_pos : 0 < K_int := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨K_int, hK_int_pos, ?_⟩
  intro f N P h hN hNP hPC hH
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rcases maxAPMod_exists_choice (by omega : 1 ≤ N)
    (sumAP (stdWeightVal f) (fun n => SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ)))) with
    ⟨a, y, ha, hy, hmax⟩
  have hsum_eq :
      ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
        maxAPMod N q (sumAP (stdWeightVal f)
          (fun n => SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ)))) =
      ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
        ‖DigitSums.H1.MiddleBlock.progSum (fun n => (stdWeightVal f n : ℂ))
          ((h : ℝ) / (P : ℝ)) y a q‖ := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hmax q (Finset.mem_Icc.mp hq).1]
    unfold sumAP DigitSums.H1.MiddleBlock.progSum
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hmod : (n % q = a q % q) ↔ (n ≡ a q [MOD q]) := Iff.rfl
    have heq_arg : (h : ℝ) * (n : ℝ) / (P : ℝ) = (h : ℝ) / (P : ℝ) * (n : ℝ) := by ring
    simp only [hmod, heq_arg, spec_e_eq_H1_e]
  rw [hsum_eq]
  rcases lt_or_ge (N : ℝ) N0 with hlt | hge
  · -- Small N: trivial bound ≤ 2 * N^3 ≤ K_int * N^(1 - δ_int)
    have hlogN : 1 + Real.log (N : ℝ) ≤ (N : ℝ) := by
      have := Real.log_le_sub_one_of_pos hNpos; linarith
    have htriv : ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
        ‖DigitSums.H1.MiddleBlock.progSum (fun n => (stdWeightVal f n : ℂ))
          ((h : ℝ) / (P : ℝ)) y a q‖ ≤ 2 * (N : ℝ) ^ 3 := by
      have hQ0 : ((Nat.floor ((N : ℝ) ^ θ) : ℕ) : ℝ) ≤ (N : ℝ) := by
        refine le_trans (Nat.floor_le (by positivity)) ?_
        calc (N : ℝ) ^ θ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
          _ = (N : ℝ) := Real.rpow_one _
      calc ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
            ‖DigitSums.H1.MiddleBlock.progSum (fun n => (stdWeightVal f n : ℂ))
              ((h : ℝ) / (P : ℝ)) y a q‖
          ≤ ∑ _q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)), (N : ℝ) * (N : ℝ) := by
            refine Finset.sum_le_sum fun q _ => ?_
            unfold DigitSums.H1.MiddleBlock.progSum
            refine (norm_sum_le _ _).trans ?_
            calc ∑ n ∈ Finset.Icc 1 (y q),
                  ‖if n ≡ a q [MOD q] then (stdWeightVal f n : ℂ) * DigitSums.H1.Spec.e ((h : ℝ) / (P : ℝ) * (n : ℝ)) else 0‖
                ≤ ∑ _n ∈ Finset.Icc 1 (y q), (N : ℝ) := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  split_ifs
                  · rw [norm_mul, DigitSums.H1.MiddleBlock.norm_e', mul_one]
                    exact (norm_stdWeightVal_le f (Finset.mem_Icc.mp hn).1
                      (le_trans (Finset.mem_Icc.mp hn).2 (hy q))).trans hlogN
                  · simp
              _ ≤ (N : ℝ) * (N : ℝ) := by
                  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                  have hyN : ((y q + 1 - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by simp; exact_mod_cast hy q
                  exact mul_le_mul_of_nonneg_right hyN hNpos.le
        _ ≤ 2 * (N : ℝ) ^ 3 := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hcard : ((Nat.floor ((N : ℝ) ^ θ) + 1 - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by simpa using hQ0
            nlinarith
    have hNd1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - δ_int) := Real.one_le_rpow hN1 (by linarith)
    have hN3 : 2 * (N : ℝ) ^ 3 ≤ K_int := by
      have : (N : ℝ) ^ 3 ≤ N0 ^ 3 := pow_le_pow_left₀ hNpos.le hlt.le 3
      exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
    calc _ ≤ 2 * (N : ℝ) ^ 3 := htriv
      _ ≤ K_int := hN3
      _ = K_int * 1 := (mul_one _).symm
      _ ≤ K_int * (N : ℝ) ^ (1 - δ_int) := mul_le_mul_of_nonneg_left hNd1 (by positivity)
  · -- Large N ≥ N0: apply MiddleBlock.prog_bound directly
    have hA : 2 ≤ (N : ℝ) ^ (1 - η0) :=
      DigitSums.H1.MiddleBlock.le_rpow_of_root (1 - η0) 2 (N : ℝ) (by linarith) (by norm_num)
        (le_trans (le_max_left _ _) hge)
    have hCP_le : C_P ≤ (N : ℝ) ^ (σ / 4) :=
      DigitSums.H1.MiddleBlock.le_rpow_of_root (σ / 4) C_P (N : ℝ) (by linarith) (by linarith)
        (le_trans (le_max_right _ _) hge)
    set X0 := (N : ℝ) ^ (1 - η0)
    have hX0N : X0 ≤ (N : ℝ) := by
      calc (N : ℝ) ^ (1 - η0) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = (N : ℝ) := Real.rpow_one _
    have hθX : (N : ℝ) ^ θ ≤ X0 ^ θ' := by
      rw [← Real.rpow_mul hNpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1 hη0_θ
    have hprog := DigitSums.H1.MiddleBlock.prog_bound θ θ' (σ / 2) c K hIB (by linarith) hK_nn
      hθ0.le (by linarith) hθ'0.le N X0 hA hX0N hθX ((h : ℝ) / (P : ℝ))
      (fun M hMlo hMhi => heightAtLeast_scale_transfer hN hNP hPC hσ0 hη0_pos hη0_σ hCP_le hMlo hMhi hH)
      (fun n => (stdWeightVal f n : ℂ)) (stdWeightVal_mem_H1 f) a ha y hy
    -- Simplify prog_bound RHS ≤ Kbig * N^(1 - δ_int)
    set ℓ := 1 + Real.log (N : ℝ)
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hℓ1 : 1 ≤ ℓ := by linarith
    have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hu : Real.log (N : ℝ) / Real.log 2 ≤ 2 * ℓ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    set W := 2 * X0 + (N : ℝ) ^ θ + 8 * (K * (N : ℝ) ^ (1 - c))
    have hW_nn : 0 ≤ W := by positivity
    have hRHS1 : ℓ * (2 * X0 * ℓ + (N : ℝ) ^ θ) +
        (Real.log (N : ℝ) / Real.log 2) *
          ((2 + Real.log (N : ℝ) / Real.log 2) * (K * (N : ℝ) ^ (1 - c))) ≤ ℓ ^ 2 * W := by
      have h1 : (Real.log (N : ℝ) / Real.log 2) * (2 + Real.log (N : ℝ) / Real.log 2) ≤ 8 * ℓ ^ 2 := by
        nlinarith [div_nonneg hlogN (by linarith : (0 : ℝ) ≤ Real.log 2)]
      have h2 : ℓ * (N : ℝ) ^ θ ≤ ℓ ^ 2 * (N : ℝ) ^ θ :=
        mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg hNpos.le _)
      have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hK_nn (Real.rpow_nonneg hNpos.le (1 - c)))
      dsimp only [W]; linarith
    have hℓ2 : ℓ ^ 2 ≤ (1 + 1 / (δ_int / 4)) ^ 2 * (N : ℝ) ^ (δ_int / 2) := by
      have h1 := DigitSums.H1.MiddleBlock.one_add_log_le (N : ℝ) (δ_int / 4) hN1 (by positivity)
      have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ ℓ) h1 2
      have h3 : ((N : ℝ) ^ (δ_int / 4)) ^ 2 = (N : ℝ) ^ (δ_int / 2) := by
        rw [← Real.rpow_mul_natCast hNpos.le]; congr 1; push_cast; ring
      rwa [mul_pow, h3] at h2
    have hW_bound : (N : ℝ) ^ (δ_int / 2) * W ≤ (3 + 8 * K) * (N : ℝ) ^ (1 - δ_int) := by
      dsimp only [W]
      have e1 : (N : ℝ) ^ (δ_int / 2) * X0 ≤ (N : ℝ) ^ (1 - δ_int) := by
        dsimp only [X0]; rw [← Real.rpow_add hNpos]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have e2 : (N : ℝ) ^ (δ_int / 2) * (N : ℝ) ^ θ ≤ (N : ℝ) ^ (1 - δ_int) := by
        rw [← Real.rpow_add hNpos]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have e3 : (N : ℝ) ^ (δ_int / 2) * (N : ℝ) ^ (1 - c) ≤ (N : ℝ) ^ (1 - δ_int) := by
        rw [← Real.rpow_add hNpos]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have e4 := mul_le_mul_of_nonneg_left e3 hK_nn
      linarith
    have hKbig_le : Kbig ≤ K_int := le_trans (le_max_right _ _) (le_max_left _ _)
    calc _ ≤ ℓ ^ 2 * W := hprog.trans hRHS1
      _ ≤ ((1 + 1 / (δ_int / 4)) ^ 2 * (N : ℝ) ^ (δ_int / 2)) * W :=
          mul_le_mul_of_nonneg_right hℓ2 hW_nn
      _ = (1 + 1 / (δ_int / 4)) ^ 2 * ((N : ℝ) ^ (δ_int / 2) * W) := by ring
      _ ≤ (1 + 1 / (δ_int / 4)) ^ 2 * ((3 + 8 * K) * (N : ℝ) ^ (1 - δ_int)) :=
          mul_le_mul_of_nonneg_left hW_bound (by positivity)
      _ = Kbig * (N : ℝ) ^ (1 - δ_int) := by dsimp only [Kbig]; ring
      _ ≤ K_int * (N : ℝ) ^ (1 - δ_int) :=
          mul_le_mul_of_nonneg_right hKbig_le (Real.rpow_nonneg hNpos.le _)

/-! ### 3. Parseval `L²` Bound for Fourier Subsets on `[1, N]` -/

/-- For `N ≤ P`, `P ≥ 1`, and any subset `S ⊆ range P`:
`∑_{n ∈ Icc 1 N} ‖∑_{h ∈ S} c h * e(h n / P)‖^2 ≤ P * ∑_{h ∈ S} ‖c h‖^2`. -/
theorem parseval_subset_l2 {N P : ℕ} (hP : 1 ≤ P) (hNP : N ≤ P)
    (S : Finset ℕ) (hS : S ⊆ Finset.range P) (c : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 N, ‖∑ h ∈ S, c h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))‖ ^ 2 ≤
      (P : ℝ) * ∑ h ∈ S, ‖c h‖ ^ 2 := by
  let g : ℕ → ℝ := fun n => ‖∑ h ∈ S, c h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))‖ ^ 2
  have hg_per : ∀ n : ℕ, g n = g (n % P) := by
    intro n
    dsimp only [g]
    have hsum : ∑ h ∈ S, c h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ)) =
        ∑ h ∈ S, c h * SpecB7LargeBase.e ((h : ℝ) * ((n % P : ℕ) : ℝ) / (P : ℝ)) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      have hdiv : n = P * (n / P) + n % P := (Nat.div_add_mod n P).symm
      have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdivR : (n : ℝ) = (P : ℝ) * ((n / P : ℕ) : ℝ) + ((n % P : ℕ) : ℝ) := by
        exact_mod_cast hdiv
      have harg : (h : ℝ) * (n : ℝ) / (P : ℝ) =
          (((h * (n / P) : ℕ) : ℤ) : ℝ) + (h : ℝ) * ((n % P : ℕ) : ℝ) / (P : ℝ) := by
        rw [hdivR, Int.cast_natCast, Nat.cast_mul]; field_simp
      rw [harg, spec_e_add, spec_e_int, one_mul]
    rw [hsum]
  -- n ↦ n % P is injective on Icc 1 N into range P
  have hinj : Set.InjOn (fun n => n % P) ((Finset.Icc 1 N : Finset ℕ) : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
    by_cases h1 : n₁ < P
    · by_cases h2 : n₂ < P
      · rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq
      · have hn2P : n₂ = P := by omega
        rw [hn2P, Nat.mod_eq_of_lt h1, Nat.mod_self] at heq
        omega
    · have hn1P : n₁ = P := by omega
      by_cases h2 : n₂ < P
      · rw [hn1P, Nat.mod_self, Nat.mod_eq_of_lt h2] at heq; omega
      · omega
  have hmaps : ∀ n ∈ Finset.Icc 1 N, n % P ∈ Finset.range P := fun n _ =>
    Finset.mem_range.mpr (Nat.mod_lt n (by omega))
  have hle_full : ∑ n ∈ Finset.Icc 1 N, g n ≤ ∑ n ∈ Finset.range P, g n := by
    calc ∑ n ∈ Finset.Icc 1 N, g n
        = ∑ n ∈ Finset.Icc 1 N, g (n % P) := Finset.sum_congr rfl fun n _ => hg_per n
      _ = ∑ m ∈ (Finset.Icc 1 N).image (fun n => n % P), g m := (Finset.sum_image hinj).symm
      _ ≤ ∑ m ∈ Finset.range P, g m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            fun _ _ _ => sq_nonneg _
  -- Exact Parseval on range P
  have hfull : ∑ n ∈ Finset.range P, g n = (P : ℝ) * ∑ h ∈ S, ‖c h‖ ^ 2 := by
    apply Complex.ofReal_injective
    have hnsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
      intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hLHS : ((∑ n ∈ Finset.range P, g n : ℝ) : ℂ) =
        ∑ h₁ ∈ S, ∑ h₂ ∈ S, c h₁ * starRingEnd ℂ (c h₂) *
          ∑ n ∈ Finset.range P, SpecB7LargeBase.e ((n : ℝ) * (((h₁ : ℤ) - (h₂ : ℤ) : ℤ) : ℝ) / (P : ℝ)) := by
      rw [Complex.ofReal_sum]
      dsimp only [g]
      simp_rw [hnsq]
      have hexp : ∀ n : ℕ,
          (∑ h ∈ S, c h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))) *
          starRingEnd ℂ (∑ h ∈ S, c h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))) =
          ∑ h₁ ∈ S, ∑ h₂ ∈ S, c h₁ * starRingEnd ℂ (c h₂) *
            SpecB7LargeBase.e ((n : ℝ) * (((h₁ : ℤ) - (h₂ : ℤ) : ℤ) : ℝ) / (P : ℝ)) := by
        intro n
        rw [map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
        rw [map_mul]
        simp_rw [spec_e_eq_H1_e]
        rw [DigitSums.H1.MiddleBlock.conj_e]
        have hmul : DigitSums.H1.Spec.e ((h₁ : ℝ) * (n : ℝ) / (P : ℝ)) *
              DigitSums.H1.Spec.e (-((h₂ : ℝ) * (n : ℝ) / (P : ℝ))) =
            DigitSums.H1.Spec.e ((n : ℝ) * (((h₁ : ℤ) - (h₂ : ℤ) : ℤ) : ℝ) / (P : ℝ)) := by
          rw [← DigitSums.H1.MiddleBlock.e_add']
          congr 1; push_cast; ring
        linear_combination (c h₁ * starRingEnd ℂ (c h₂)) * hmul
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [← Finset.mul_sum]
    have hdiag : ∑ h₁ ∈ S, ∑ h₂ ∈ S, c h₁ * starRingEnd ℂ (c h₂) *
          ∑ n ∈ Finset.range P, SpecB7LargeBase.e ((n : ℝ) * (((h₁ : ℤ) - (h₂ : ℤ) : ℤ) : ℝ) / (P : ℝ)) =
        (P : ℂ) * ∑ h₁ ∈ S, ((‖c h₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₁ hh₁ => ?_
      rw [Finset.sum_eq_single h₁]
      · simp_rw [spec_e_eq_H1_e]
        rw [DigitSums.H1.MiddleBlock.orth P hP, sub_self, ite_eq_left_iff.mpr (fun h => absurd (dvd_zero _) h), hnsq]
        ring
      · intro h₂ hh₂ hne
        simp_rw [spec_e_eq_H1_e]
        rw [DigitSums.H1.MiddleBlock.orth P hP, ite_eq_right_iff.mpr]
        · simp
        · intro hdvd
          have h1lt : h₁ < P := Finset.mem_range.mp (hS hh₁)
          have h2lt : h₂ < P := Finset.mem_range.mp (hS hh₂)
          have hmod : h₁ ≡ h₂ [MOD P] := Nat.modEq_iff_dvd.mpr (Int.dvd_neg.mp (by
            have : -((h₂ : ℤ) - (h₁ : ℤ)) = (h₁ : ℤ) - (h₂ : ℤ) := by ring
            rwa [this]))
          unfold Nat.ModEq at hmod
          rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod
          exact absurd hmod.symm hne
      · intro hnot; exact absurd hh₁ hnot
    rw [hLHS, hdiag, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  exact hle_full.trans hfull.le

/-! ### 4. Universal High-Frequency AP Bound -/

/-- **Universal High-Frequency AP Bound** (from `RedM.WeilKloosterman` alone):
Splits `H_high = {h < P : heightAtLeast P (h/P) (P^σ)}` at any threshold `τ ≥ 0`:
- `H_big` (`‖c h‖ ≥ τ`) is bounded via `prog_bound_from_interior` (`L¹` DFT norm × `K_int N^{1 - δ_int}`).
- `H_small` (`‖c h‖ < τ`) is bounded via `crt_l2_ap_bound` + `parseval_subset_l2`. -/
theorem dft_high_freq_ap_bound
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (θ σ : ℝ) (hθ0 : 0 < θ) (hθ : θ < 4 / 9) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    ∃ (δ_int : ℝ), 0 < δ_int ∧ ∀ (C_P : ℝ), 1 ≤ C_P → ∃ (K_int : ℝ), 0 < K_int ∧
      ∀ (f : ArithWeight) (N P : ℕ) (c : ℕ → ℂ) (τ : ℝ),
        2 ≤ N → N ≤ P → (P : ℝ) ≤ C_P * (N : ℝ) →
        let H_high : Finset ℕ := (Finset.range P).filter (fun (h : ℕ) => heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ))
        let H_big : Finset ℕ := H_high.filter (fun (h : ℕ) => τ ≤ ‖c h‖)
        let H_small : Finset ℕ := H_high.filter (fun (h : ℕ) => ‖c h‖ < τ)
        let F_high : ℕ → ℂ := fun n => ∑ h ∈ H_high, c h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
        ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
          maxAPMod N q (sumAP (stdWeightVal f) F_high) ≤
        (∑ h ∈ H_big, ‖c h‖) * (K_int * (N : ℝ) ^ (1 - δ_int)) +
        2 * (1 + Real.log (N : ℝ)) ^ 3 * Real.sqrt ((N : ℝ) * (P : ℝ)) *
          Real.sqrt (∑ h ∈ H_small, ‖c h‖ ^ 2) := by
  rcases prog_bound_from_interior hW θ σ hθ0 hθ hσ0 hσ1 with ⟨δ_int, hδ_pos, hProgAll⟩
  refine ⟨δ_int, hδ_pos, fun C_P hCP1 => ?_⟩
  rcases hProgAll C_P hCP1 with ⟨K_int, hK_pos, hProg⟩
  refine ⟨K_int, hK_pos, ?_⟩
  intro f N P c τ hN hNP hPC H_high H_big H_small F_high
  set Q := Nat.floor ((N : ℝ) ^ θ)
  let F_big : ℕ → ℂ := fun n => ∑ h ∈ H_big, c h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
  let F_small : ℕ → ℂ := fun n => ∑ h ∈ H_small, c h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
  have hsplit : ∀ n, F_high n = F_big n + F_small n := by
    intro n
    dsimp only [F_high, F_big, F_small, H_big, H_small]
    rw [← Finset.sum_union]
    · congr 1; ext h; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hh
        rcases le_or_gt τ ‖c h‖ with hle | hlt
        · exact Or.inl ⟨hh, hle⟩
        · exact Or.inr ⟨hh, hlt⟩
      · rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> exact hh
    · rw [Finset.disjoint_left]
      intro h h1 h2
      simp only [Finset.mem_filter] at h1 h2
      linarith
  -- Triangle inequality for F_high = F_big + F_small
  have htri : ∑ q ∈ Finset.Icc 1 Q, maxAPMod N q (sumAP (stdWeightVal f) F_high) ≤
      (∑ q ∈ Finset.Icc 1 Q, maxAPMod N q (sumAP (stdWeightVal f) F_big)) +
      (∑ q ∈ Finset.Icc 1 Q, maxAPMod N q (sumAP (stdWeightVal f) F_small)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have hfun : sumAP (stdWeightVal f) F_high =
        fun y q a => sumAP (stdWeightVal f) F_big y q a + sumAP (stdWeightVal f) F_small y q a := by
      funext y q' a
      have : F_high = fun n => F_big n + F_small n := funext hsplit
      rw [this, sumAP_add]
    rw [hfun]
    exact maxAPMod_add_le N q _ _
  -- Bound F_big via sum_maxAPMod_fourier_le + prog_bound_from_interior
  have hbig : ∑ q ∈ Finset.Icc 1 Q, maxAPMod N q (sumAP (stdWeightVal f) F_big) ≤
      (∑ h ∈ H_big, ‖c h‖) * (K_int * (N : ℝ) ^ (1 - δ_int)) := by
    have h1 := sum_maxAPMod_fourier_le H_big (Finset.Icc 1 Q) N (stdWeightVal f) F_big c
      (fun h n => SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))) (fun _ _ => rfl)
    refine h1.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun h hh => ?_
    have hhH : heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2
    exact mul_le_mul_of_nonneg_left (hProg f N P h hN hNP hPC hhH) (norm_nonneg _)
  -- Bound F_small via crt_l2_ap_bound + parseval_subset_l2
  have hQ_le_sqrt : (Q : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    rw [Real.sqrt_eq_rpow]
    calc (Q : ℝ) ≤ (N : ℝ) ^ θ := Nat.floor_le (by positivity)
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hsmall : ∑ q ∈ Finset.Icc 1 Q, maxAPMod N q (sumAP (stdWeightVal f) F_small) ≤
      2 * (1 + Real.log (N : ℝ)) ^ 3 * Real.sqrt ((N : ℝ) * (P : ℝ)) *
        Real.sqrt (∑ h ∈ H_small, ‖c h‖ ^ 2) := by
    have h1 := crt_l2_ap_bound f F_small hN hQ_le_sqrt
    have hSsub : H_small ⊆ Finset.range P :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have h2 := parseval_subset_l2 (by omega : 1 ≤ P) hNP H_small hSsub c
    have hsqrt : Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖F_small n‖ ^ 2) ≤
        Real.sqrt (P : ℝ) * Real.sqrt (∑ h ∈ H_small, ‖c h‖ ^ 2) := by
      calc Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖F_small n‖ ^ 2)
          ≤ Real.sqrt ((P : ℝ) * ∑ h ∈ H_small, ‖c h‖ ^ 2) := Real.sqrt_le_sqrt h2
        _ = Real.sqrt (P : ℝ) * Real.sqrt (∑ h ∈ H_small, ‖c h‖ ^ 2) :=
            Real.sqrt_mul (Nat.cast_nonneg P) _
    have hNP_sqrt : Real.sqrt (N : ℝ) * Real.sqrt (P : ℝ) = Real.sqrt ((N : ℝ) * (P : ℝ)) :=
      (Real.sqrt_mul (Nat.cast_nonneg N) (P : ℝ)).symm
    have hfac_nn : 0 ≤ 2 * (1 + Real.log (N : ℝ)) ^ 3 * Real.sqrt (N : ℝ) := by
      have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      positivity
    calc ∑ q ∈ Finset.Icc 1 Q, maxAPMod N q (sumAP (stdWeightVal f) F_small)
        ≤ 2 * (1 + Real.log (N : ℝ)) ^ 3 * Real.sqrt (N : ℝ) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖F_small n‖ ^ 2) := h1
      _ ≤ 2 * (1 + Real.log (N : ℝ)) ^ 3 * Real.sqrt (N : ℝ) *
            (Real.sqrt (P : ℝ) * Real.sqrt (∑ h ∈ H_small, ‖c h‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsqrt hfac_nn
      _ = 2 * (1 + Real.log (N : ℝ)) ^ 3 * (Real.sqrt (N : ℝ) * Real.sqrt (P : ℝ)) *
            Real.sqrt (∑ h ∈ H_small, ‖c h‖ ^ 2) := by ring
      _ = 2 * (1 + Real.log (N : ℝ)) ^ 3 * Real.sqrt ((N : ℝ) * (P : ℝ)) *
            Real.sqrt (∑ h ∈ H_small, ‖c h‖ ^ 2) := by rw [hNP_sqrt]
  linarith

/-! ### 5. Exact Parseval for `φ_b` and Chernoff Tilt `M_{2-λ}(b)` -/

/-- Exact Parseval identity: `∑_{d < b} phi b ((t + d) / b)^2 = 1` for every `b ≥ 1`, `t : ℝ`. -/
theorem parseval_phi_unit {b : ℕ} (hb : 1 ≤ b) (t : ℝ) :
    ∑ d ∈ Finset.range b, (phi b ((t + (d : ℝ)) / (b : ℝ))) ^ 2 = 1 := by
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  have hnsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hterm : ∀ d : ℕ, ((phi b ((t + (d : ℝ)) / (b : ℝ)) ^ 2 : ℝ) : ℂ) =
      ((b : ℂ)⁻¹) ^ 2 * ∑ z₁ ∈ Finset.range b, ∑ z₂ ∈ Finset.range b,
        DigitSums.H1.Spec.e ((((z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ) * t / (b : ℝ)) *
          DigitSums.H1.Spec.e ((d : ℝ) * (((z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ) / (b : ℝ)) := by
    intro d
    unfold phi Phi
    rw [hnsq, map_mul, map_inv₀, map_natCast, map_sum]
    have h1 : (((b : ℂ)⁻¹) * ∑ z ∈ Finset.range b, SpecB7LargeBase.e ((z : ℝ) * ((t + (d : ℝ)) / (b : ℝ)))) *
        (((b : ℂ)⁻¹) * ∑ z ∈ Finset.range b,
          starRingEnd ℂ (SpecB7LargeBase.e ((z : ℝ) * ((t + (d : ℝ)) / (b : ℝ))))) =
        ((b : ℂ)⁻¹) ^ 2 *
          ((∑ z ∈ Finset.range b, SpecB7LargeBase.e ((z : ℝ) * ((t + (d : ℝ)) / (b : ℝ)))) *
           (∑ z ∈ Finset.range b,
             starRingEnd ℂ (SpecB7LargeBase.e ((z : ℝ) * ((t + (d : ℝ)) / (b : ℝ)))))) := by ring
    rw [h1, Finset.sum_mul_sum]
    apply congrArg (((b : ℂ)⁻¹) ^ 2 * ·)
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
    have harg : (z₁ : ℝ) * ((t + (d : ℝ)) / (b : ℝ)) + -((z₂ : ℝ) * ((t + (d : ℝ)) / (b : ℝ))) =
        (((z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ) * t / (b : ℝ) +
          (d : ℝ) * (((z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ) / (b : ℝ) := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; ring
    simp_rw [spec_e_eq_H1_e]
    rw [DigitSums.H1.MiddleBlock.conj_e, ← DigitSums.H1.MiddleBlock.e_add', harg,
      DigitSums.H1.MiddleBlock.e_add']
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hswap : (∑ z₁ ∈ Finset.range b, ∑ d ∈ Finset.range b, ∑ z₂ ∈ Finset.range b,
        DigitSums.H1.Spec.e ((((z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ) * t / (b : ℝ)) *
          DigitSums.H1.Spec.e ((d : ℝ) * (((z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ) / (b : ℝ))) =
      ∑ z₁ ∈ Finset.range b, ∑ z₂ ∈ Finset.range b,
        DigitSums.H1.Spec.e ((((z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ) * t / (b : ℝ)) *
          ∑ d ∈ Finset.range b,
            DigitSums.H1.Spec.e ((d : ℝ) * (((z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ) / (b : ℝ)) := by
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₂ _ => by rw [← Finset.mul_sum]
  rw [hswap]
  have hdiag : (∑ z₁ ∈ Finset.range b, ∑ z₂ ∈ Finset.range b,
        DigitSums.H1.Spec.e ((((z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ) * t / (b : ℝ)) *
          ∑ d ∈ Finset.range b,
            DigitSums.H1.Spec.e ((d : ℝ) * (((z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ) / (b : ℝ))) =
      (b : ℂ) * (b : ℂ) := by
    have hinner : ∀ z₁ ∈ Finset.range b,
        (∑ z₂ ∈ Finset.range b,
          DigitSums.H1.Spec.e ((((z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ) * t / (b : ℝ)) *
            ∑ d ∈ Finset.range b,
              DigitSums.H1.Spec.e ((d : ℝ) * (((z₁ : ℤ) - (z₂ : ℤ) : ℤ) : ℝ) / (b : ℝ))) =
        (b : ℂ) := by
      intro z₁ hz₁
      rw [Finset.sum_eq_single z₁]
      · rw [DigitSums.H1.MiddleBlock.orth b hb, sub_self, ite_eq_left_iff.mpr (fun h => absurd (dvd_zero _) h)]
        simp [DigitSums.H1.Spec.e]
      · intro z₂ hz₂ hne
        rw [DigitSums.H1.MiddleBlock.orth b hb, ite_eq_right_iff.mpr]
        · simp
        · intro hdvd
          have h1lt : z₁ < b := Finset.mem_range.mp hz₁
          have h2lt : z₂ < b := Finset.mem_range.mp hz₂
          have hmod : z₁ ≡ z₂ [MOD b] := Nat.modEq_iff_dvd.mpr (Int.dvd_neg.mp (by
            have : -((z₂ : ℤ) - (z₁ : ℤ)) = (z₁ : ℤ) - (z₂ : ℤ) := by ring
            rwa [this]))
          unfold Nat.ModEq at hmod
          rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod
          exact absurd hmod.symm hne
      · intro hnot; exact absurd hz₁ hnot
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hdiag]; field_simp

/-- Periodicity of `MpSum b p` and `CstarSum b` in `t` with period `1`. -/
lemma phi_add_int (b : ℕ) (t : ℝ) (k : ℤ) : phi b (t + (k : ℝ)) = phi b t := by
  unfold phi Phi
  congr 2
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_add, spec_e_add]
  have : SpecB7LargeBase.e ((z : ℝ) * (k : ℝ)) = 1 := by
    convert spec_e_int ((z : ℤ) * k) using 1; push_cast; ring
  rw [this, mul_one]

lemma MpSum_periodic (b : ℕ) (p t : ℝ) : MpSum b p (t + 1) = MpSum b p t := by
  by_cases hb : b = 0
  · subst hb; simp [MpSum]
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  unfold MpSum
  have hsplit : ∀ f : ℕ → ℝ, ∑ d ∈ Finset.range b, f d =
      f (b - 1) + ∑ d ∈ Finset.range (b - 1), f d := by
    intro f
    have : b = (b - 1) + 1 := by omega
    conv_lhs => rw [this, Finset.sum_range_succ, add_comm]
  have hsplit' : ∀ f : ℕ → ℝ, ∑ d ∈ Finset.range b, f d =
      f 0 + ∑ d ∈ Finset.range (b - 1), f (d + 1) := by
    intro f
    have : b = (b - 1) + 1 := by omega
    conv_lhs => rw [this, Finset.sum_range_succ', add_comm]
  conv_lhs => rw [hsplit]
  conv_rhs => rw [hsplit']
  refine congrArg₂ (· + ·) ?_ ?_
  · have harg : (t + 1 + ((b - 1 : ℕ) : ℝ)) / (b : ℝ) = (t + (0 : ℕ)) / (b : ℝ) + ((1 : ℤ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ b)]
      push_cast
      have : (t + 1 + ((b : ℝ) - 1)) = t + (b : ℝ) := by ring
      rw [this, add_div, div_self hb0]; simp
    rw [harg, phi_add_int]
  · refine Finset.sum_congr rfl fun d _ => ?_
    have harg : (t + 1 + (d : ℝ)) / (b : ℝ) = (t + ((d + 1 : ℕ) : ℝ)) / (b : ℝ) := by
      push_cast; ring
    rw [harg]

lemma MpSum_eq_fract (b : ℕ) (p t : ℝ) : MpSum b p t = MpSum b p (Int.fract t) := by
  have hadd_nat : ∀ n : ℕ, ∀ x : ℝ, MpSum b p (x + (n : ℝ)) = MpSum b p x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have : x + ((n + 1 : ℕ) : ℝ) = (x + (n : ℝ)) + 1 := by push_cast; ring
      rw [this, MpSum_periodic, ih]
  have hsub_nat : ∀ n : ℕ, ∀ x : ℝ, MpSum b p (x - (n : ℝ)) = MpSum b p x := by
    intro n x
    have h := hadd_nat n (x - (n : ℝ))
    rw [sub_add_cancel] at h
    exact h.symm
  have hadd_z : ∀ k : ℤ, ∀ x : ℝ, MpSum b p (x + (k : ℝ)) = MpSum b p x := by
    intro k x
    cases k with
    | ofNat n => simpa using hadd_nat n x
    | negSucc n =>
      have : x + ((Int.negSucc n : ℤ) : ℝ) = x - ((n + 1 : ℕ) : ℝ) := by
        rw [Int.cast_negSucc]; push_cast; ring
      rw [this, hsub_nat (n + 1) x]
  have hfract : t = Int.fract t + (⌊t⌋ : ℝ) := by rw [Int.fract]; ring
  conv_lhs => rw [hfract]
  exact hadd_z ⌊t⌋ (Int.fract t)

/-- Elementary exponential bound: `exp x ≤ 1 + x + x^2` for `0 ≤ x ≤ 1`. -/
lemma exp_le_one_add_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; exact hx1) (by norm_num)
  rw [abs_le] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have hle : x ^ 2 * 3 / 4 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  linarith [h.2]

/-- Elementary tail bound: `exp(-1 / √λ) ≤ 6 * λ^(3/2)` for `0 < λ`. -/
lemma exp_neg_inv_sqrt_le {lam : ℝ} (hlam : 0 < lam) :
    Real.exp (-(1 / Real.sqrt lam)) ≤ 6 * lam * Real.sqrt lam := by
  set y : ℝ := 1 / Real.sqrt lam
  have hy_pos : 0 < y := by positivity
  have hexp : y ^ 3 / 6 ≤ Real.exp y := by
    have h := Real.sum_le_exp_of_nonneg hy_pos.le 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    have h0 : 0 ≤ 1 + y + y ^ 2 / 2 := by positivity
    linarith
  rw [Real.exp_neg]
  have hy3 : (y ^ 3 / 6)⁻¹ = 6 * lam * Real.sqrt lam := by
    dsimp only [y]
    have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hlam)]
    exact hsq
  rw [← hy3]
  exact inv_anti₀ (by positivity) hexp

/-- Pointwise Chernoff tilt inequality on `[0, 1]`: for `λ ∈ (0, 1/4]` and `u ∈ [0, 1]`,
`u^(2 - λ) ≤ u^2 + λ * (1 + √λ) * (u^2 * (-log u)) + 6 * λ * √λ`. -/
lemma rpow_two_sub_le {u lam : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 4) :
    u ^ (2 - lam) ≤ u ^ 2 + lam * (1 + Real.sqrt lam) * (u ^ 2 * (-Real.log u)) +
      6 * lam * Real.sqrt lam := by
  have hsqrt_le : Real.sqrt lam ≤ 1 / 2 := by
    calc Real.sqrt lam ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hlam1
      _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  by_cases hsmall : u ≤ Real.exp (-(1 / Real.sqrt lam))
  · have h1 : u ^ (2 - lam) ≤ u := by
      by_cases hu : u = 0
      · subst hu; rw [Real.zero_rpow (by linarith)]
      · calc u ^ (2 - lam) ≤ u ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hu0 (Ne.symm hu)) hu1 (by linarith)
          _ = u := Real.rpow_one u
    have h2 : u ≤ 6 * lam * Real.sqrt lam := hsmall.trans (exp_neg_inv_sqrt_le hlam0)
    have hent_nn : 0 ≤ u ^ 2 * (-Real.log u) := by
      by_cases hu : u = 0
      · subst hu; simp
      · exact mul_nonneg (sq_nonneg u)
          (neg_nonneg.mpr (Real.log_nonpos (lt_of_le_of_ne hu0 (Ne.symm hu)).le hu1))
    nlinarith [sq_nonneg u, Real.sqrt_nonneg lam]
  · push Not at hsmall
    have hu_pos : 0 < u := lt_trans (Real.exp_pos _) hsmall
    set x : ℝ := lam * (-Real.log u)
    have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu_pos.le hu1
    have hx0 : 0 ≤ x := by dsimp only [x]; nlinarith
    have hlog_gt : -(1 / Real.sqrt lam) < Real.log u := by
      have := Real.log_lt_log (Real.exp_pos _) hsmall
      rwa [Real.log_exp] at this
    have hx_le : x ≤ Real.sqrt lam := by
      dsimp only [x]
      have h1 : -Real.log u < 1 / Real.sqrt lam := by linarith
      have h2 : lam * (-Real.log u) < lam * (1 / Real.sqrt lam) :=
        mul_lt_mul_of_pos_left h1 hlam0
      have h3 : lam * (1 / Real.sqrt lam) = Real.sqrt lam := by
        have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam0.le
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hlam0)]
        linarith
      linarith
    have hpow : u ^ (2 - lam) = u ^ 2 * Real.exp x := by
      have h1 : u ^ (2 - lam) = u ^ (2 : ℝ) * u ^ (-lam) := by
        rw [sub_eq_add_neg, Real.rpow_add hu_pos]
      rw [h1, Real.rpow_two, Real.rpow_def_of_pos hu_pos]
      congr 1; dsimp only [x]; ring
    have hexp : Real.exp x ≤ 1 + x + x ^ 2 := exp_le_one_add_add_sq hx0 (hx_le.trans (by linarith))
    have hx2 : x ^ 2 ≤ Real.sqrt lam * x := by nlinarith
    have hexp2 : Real.exp x ≤ 1 + (1 + Real.sqrt lam) * x := by linarith
    have hmul := mul_le_mul_of_nonneg_left hexp2 (sq_nonneg u)
    rw [hpow]
    have hrearr : u ^ 2 * (1 + (1 + Real.sqrt lam) * x) =
        u ^ 2 + lam * (1 + Real.sqrt lam) * (u ^ 2 * (-Real.log u)) := by
      dsimp only [x]; ring
    nlinarith [Real.sqrt_nonneg lam]

/-- **Chernoff Tilt Theorem for `M_{2-λ}(b)`**:
For any `b ≥ 2` and `γ > Cstar b / log b`, there exist `λ ∈ (0, 1/4]` and `η > 0` such that
`∀ t : ℝ, MpSum b (2 - λ) t ≤ (b : ℝ) ^ (λ * γ - η)`. -/
theorem chernoff_M_two_sub_lambda {b : ℕ} (hb : 2 ≤ b) {γ : ℝ}
    (hγ : Cstar b / Real.log (b : ℝ) < γ) :
    ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 / 4 ∧ ∃ η : ℝ, 0 < η ∧
      ∀ t : ℝ, MpSum b (2 - lam) t ≤ (b : ℝ) ^ (lam * γ - η) := by
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hCstar_lt : Cstar b < γ * Real.log (b : ℝ) := (div_lt_iff₀ hlogb_pos).mp hγ
  have hCstar_nn : 0 ≤ Cstar b := by
    have h0 : 0 ≤ CstarSum b 0 := by
      unfold CstarSum
      refine Finset.sum_nonneg fun d _ => ?_
      have hu0 : 0 ≤ phi b ((0 + (d : ℝ)) / (b : ℝ)) := norm_nonneg _
      have hu1 : phi b ((0 + (d : ℝ)) / (b : ℝ)) ≤ 1 := by
        unfold phi Phi
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have hsum : ‖∑ z ∈ Finset.range b, SpecB7LargeBase.e ((z : ℝ) * ((0 + (d : ℝ)) / (b : ℝ)))‖ ≤ (b : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          simp [norm_spec_e]
        calc (b : ℝ)⁻¹ * _ ≤ (b : ℝ)⁻¹ * (b : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hb_pos)
      by_cases h0' : phi b ((0 + (d : ℝ)) / (b : ℝ)) = 0
      · rw [h0']; simp
      · exact mul_nonneg (sq_nonneg _)
          (neg_nonneg.mpr (Real.log_nonpos (lt_of_le_of_ne hu0 (Ne.symm h0')).le hu1))
    -- CstarSum is bounded above on [0, 1) by b
    have hbdd : BddAbove (Set.image (CstarSum b) (Set.Ico (0 : ℝ) 1)) := by
      refine ⟨(b : ℝ), ?_⟩
      rintro _ ⟨t, _, rfl⟩
      unfold CstarSum
      calc ∑ d ∈ Finset.range b, _ ≤ ∑ _d ∈ Finset.range b, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d _ => ?_
            set u := phi b ((t + (d : ℝ)) / (b : ℝ))
            have hu0 : 0 ≤ u := norm_nonneg _
            by_cases hu : u = 0
            · rw [hu]; simp
            · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
              have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (sq_pos_of_pos hu_pos))
              rw [Real.log_inv, Real.log_pow] at hlog
              have h1 : -Real.log u ≤ (2 * u ^ 2)⁻¹ := by
                have : -2 * Real.log u ≤ (u ^ 2)⁻¹ := by linarith
                have : (2 * u ^ 2)⁻¹ = (u ^ 2)⁻¹ / 2 := by ring
                linarith
              have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
              have h3 : u ^ 2 * (2 * u ^ 2)⁻¹ = 1 / 2 := by
                have : u ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hu_pos)
                field_simp
              linarith
        _ = (b : ℝ) := by simp
    exact h0.trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩)
  set gap : ℝ := γ * Real.log (b : ℝ) - Cstar b
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  set A : ℝ := Cstar b + 6 * (b : ℝ)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  set s : ℝ := min (1 / 2) (gap / (2 * A))
  have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hgap_pos (by positivity))
  have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
  set lam : ℝ := s ^ 2
  have hlam_pos : 0 < lam := sq_pos_of_pos hs_pos
  have hlam_le : lam ≤ 1 / 4 := by
    have := pow_le_pow_left₀ hs_pos.le hs_le_half 2
    norm_num at this; exact this
  have hsqrt_lam : Real.sqrt lam = s := Real.sqrt_sq hs_pos.le
  set η : ℝ := lam * gap / (2 * Real.log (b : ℝ))
  have hη_pos : 0 < η := by positivity
  refine ⟨lam, hlam_pos, hlam_le, η, hη_pos, ?_⟩
  intro t
  rw [MpSum_eq_fract b (2 - lam) t]
  set t0 := Int.fract t
  have ht0_mem : t0 ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  -- Bound CstarSum b t0 ≤ Cstar b
  have hCstar_le : CstarSum b t0 ≤ Cstar b := by
    have hbdd : BddAbove (Set.image (CstarSum b) (Set.Ico (0 : ℝ) 1)) := by
      refine ⟨(b : ℝ), ?_⟩
      rintro _ ⟨x, _, rfl⟩
      unfold CstarSum
      calc ∑ d ∈ Finset.range b, _ ≤ ∑ _d ∈ Finset.range b, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d _ => ?_
            set u := phi b ((x + (d : ℝ)) / (b : ℝ))
            have hu0 : 0 ≤ u := norm_nonneg _
            by_cases hu : u = 0
            · rw [hu]; simp
            · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
              have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (sq_pos_of_pos hu_pos))
              rw [Real.log_inv, Real.log_pow] at hlog
              have h1 : -Real.log u ≤ (2 * u ^ 2)⁻¹ := by
                have : -2 * Real.log u ≤ (u ^ 2)⁻¹ := by linarith
                have : (2 * u ^ 2)⁻¹ = (u ^ 2)⁻¹ / 2 := by ring
                linarith
              have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
              have h3 : u ^ 2 * (2 * u ^ 2)⁻¹ = 1 / 2 := by
                have : u ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hu_pos)
                field_simp
              linarith
        _ = (b : ℝ) := by simp
    exact le_csSup hbdd ⟨t0, ht0_mem, rfl⟩
  -- Pointwise bound on MpSum b (2 - lam) t0
  have hsum_le : MpSum b (2 - lam) t0 ≤ 1 + lam * (Cstar b + s * A) := by
    unfold MpSum
    calc ∑ d ∈ Finset.range b, (phi b ((t0 + (d : ℝ)) / (b : ℝ))) ^ (2 - lam)
        ≤ ∑ d ∈ Finset.range b,
            ((phi b ((t0 + (d : ℝ)) / (b : ℝ))) ^ 2 +
              lam * (1 + Real.sqrt lam) *
                ((phi b ((t0 + (d : ℝ)) / (b : ℝ))) ^ 2 * (-Real.log (phi b ((t0 + (d : ℝ)) / (b : ℝ))))) +
              6 * lam * Real.sqrt lam) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have hu1 : phi b ((t0 + (d : ℝ)) / (b : ℝ)) ≤ 1 := by
            unfold phi Phi
            rw [norm_mul, norm_inv, Complex.norm_natCast]
            have hsum : ‖∑ z ∈ Finset.range b, SpecB7LargeBase.e ((z : ℝ) * ((t0 + (d : ℝ)) / (b : ℝ)))‖ ≤ (b : ℝ) := by
              refine (norm_sum_le _ _).trans ?_; simp [norm_spec_e]
            calc (b : ℝ)⁻¹ * _ ≤ (b : ℝ)⁻¹ * (b : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
              _ = 1 := inv_mul_cancel₀ (ne_of_gt hb_pos)
          exact rpow_two_sub_le (norm_nonneg _) hu1 hlam_pos hlam_le
      _ = (∑ d ∈ Finset.range b, (phi b ((t0 + (d : ℝ)) / (b : ℝ))) ^ 2) +
          lam * (1 + Real.sqrt lam) * CstarSum b t0 +
          (b : ℝ) * (6 * lam * Real.sqrt lam) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          unfold CstarSum; ring
      _ = 1 + lam * (1 + s) * CstarSum b t0 + 6 * (b : ℝ) * lam * s := by
          rw [parseval_phi_unit (by omega : 1 ≤ b) t0, hsqrt_lam]; ring
      _ ≤ 1 + lam * (1 + s) * Cstar b + 6 * (b : ℝ) * lam * s := by
          have : 0 ≤ lam * (1 + s) := by positivity
          linarith [mul_le_mul_of_nonneg_left hCstar_le this]
      _ = 1 + lam * (Cstar b + s * A) := by dsimp only [A]; ring
  -- s * A ≤ gap / 2, so 1 + lam * (Cstar b + s * A) ≤ exp(lam * (γ log b - gap / 2)) = b^(lam * γ - η)
  have hsA : s * A ≤ gap / 2 := by
    have h1 : s ≤ gap / (2 * A) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hA_pos.le
    have h3 : gap / (2 * A) * A = gap / 2 := by field_simp
    linarith
  have hexp_arg : lam * (Cstar b + s * A) ≤ (lam * γ - η) * Real.log (b : ℝ) := by
    have h1 : (lam * γ - η) * Real.log (b : ℝ) = lam * (γ * Real.log (b : ℝ) - gap / 2) := by
      dsimp only [η]; field_simp
    rw [h1]
    have h2 : Cstar b + s * A ≤ γ * Real.log (b : ℝ) - gap / 2 := by
      dsimp only [gap]; linarith
    exact mul_le_mul_of_nonneg_left h2 hlam_pos.le
  calc MpSum b (2 - lam) t0
      ≤ 1 + lam * (Cstar b + s * A) := hsum_le
    _ ≤ Real.exp (lam * (Cstar b + s * A)) := by linarith [Real.add_one_le_exp (lam * (Cstar b + s * A))]
    _ ≤ Real.exp ((lam * γ - η) * Real.log (b : ℝ)) := Real.exp_le_exp.mpr hexp_arg
    _ = (b : ℝ) ^ (lam * γ - η) := by
        rw [Real.rpow_def_of_pos hb_pos, mul_comm]

end B7FourierSplit

#print axioms B7FourierSplit.maxAPMod_deltaAP_le_two_sumAP
#print axioms B7FourierSplit.prog_bound_from_interior
#print axioms B7FourierSplit.parseval_subset_l2
#print axioms B7FourierSplit.dft_high_freq_ap_bound
#print axioms B7FourierSplit.parseval_phi_unit
#print axioms B7FourierSplit.chernoff_M_two_sub_lambda
