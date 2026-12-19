import Mathlib
import DigitSums.H1.HeadlineB6
import DigitSums.H1.SpecB7LargeBase
import DigitSums.H1.B7WireCore
import DigitSums.H1.B7FourierSplit

/-!
# Large-Base & Shifted Thue–Morse Wiring (Specs 2, 6, 7)

Wires Paper 1 Corollaries `cor:large-base-full`(a)–(b) (Specs 6 & 7) and
`cor:small-base-smooth-middle`(a) shifted block-base Thue–Morse (Spec 2) against the proved
H1 Lean tree (`DigitSums.H1.headlineB6_of_weil`, depending ONLY on `RedM.WeilKloosterman`)
and published Bombieri–Vinogradov (`Pub_BombieriVinogradov`):

1. **Spec 6 (`cor:large-base-full`(a))**:
   - `spec6_high_freq_of_weil`: 100% discharges the high-height Fourier component
     `H_high(b^L, (b^L)^{σ₀})` from `RedM.WeilKloosterman` ALONE, with uniform `δ₀(θ, σ₀) > 0`
     independent of the base `b`.
   - `spec6_of_weil_and_low_height`: proves `Spec_cor_large_base_full_a` from
     `RedM.WeilKloosterman` + atomic low-height residual `Hyp_LowHeight_SumOfDigits`
     (Paper 1 `prop:high-full`).
2. **Spec 2 (`cor:small-base-smooth-middle`(a), `F_{M,r₀}`)**:
   - `spec2_high_freq_of_weil`: 100% discharges the high-height Fourier component
     `H_high(2^{r₀} (2^M)^L, ...)` from `RedM.WeilKloosterman` ALONE, with uniform
     `δ₀(θ, σ₂) > 0` independent of `M, r₀`.
   - `spec2_of_weil_and_low_height`: proves `Spec_cor_small_base_smooth_middle_a_thue_morse`
     from `RedM.WeilKloosterman` + atomic low-height residual `Hyp_LowHeight_ShiftedTM`.
3. **Spec 7 (`cor:large-base-full`(b), mod-`r` digit functions)**:
   - `isModRDigitFn_dft_l1_le`: unconditional proof that EVERY `isModRDigitFn b r L F`
     (for `2 ≤ r`, `r < b`) has `‖F̂‖₁ ≤ (√r · M₁(b))^L`.
   - `spec7_high_freq_of_weil`: 100% discharges the high-height Fourier component from
     `RedM.WeilKloosterman` ALONE, with uniform `δ_star(θ, σ₀) ∈ (0, 1/20]`.
   - `spec7_zero_freq_of_bv`: 100% discharges the `h = 0` constant term from published
     Bombieri–Vinogradov (`Pub_BombieriVinogradov`).
   - `spec7_of_weil_bv_and_low_height`: proves `Spec_cor_large_base_full_b` from
     `RedM.WeilKloosterman` + `Pub_BombieriVinogradov` + atomic nonzero low-height residual
     `Hyp_LowHeight_ModR` (Paper 1 `prop:term-full`).

Zero `sorry`, zero `axiom`, zero `native_decide`.
-/

namespace B7LargeBaseWire

open Real Complex Finset
open SpecB7LargeBase B7WireCore B7FourierSplit
open DigitSums.H1.Spec (heightAtLeast)
open scoped Classical

set_option linter.unusedVariables false

/-! ### 1. DFT Inversion, Digit-Sum `L^p` Induction, Shifted Block Transfer, and Mod-`r` `L¹` Bound -/

/-- Normalized discrete Fourier transform on `ℤ / Pℤ` using `SpecB7LargeBase.e`. -/
noncomputable def dft (P : ℕ) (F : ℕ → ℂ) (h : ℕ) : ℂ :=
  ((P : ℂ)⁻¹) * ∑ n ∈ Finset.range P, F n * SpecB7LargeBase.e (-((n : ℝ) * (h : ℝ) / (P : ℝ)))

/-- Exact DFT inversion on `[0, P)` for any `P ≥ 1`. -/
theorem dft_inversion {P : ℕ} (hP : 1 ≤ P) (F : ℕ → ℂ) {n : ℕ} (hn : n < P) :
    F n = ∑ h ∈ Finset.range P, dft P F h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ)) := by
  have hPC : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold dft
  have h1 : (∑ h ∈ Finset.range P,
        (((P : ℂ)⁻¹) * ∑ m ∈ Finset.range P, F m * SpecB7LargeBase.e (-((m : ℝ) * (h : ℝ) / (P : ℝ)))) *
          SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))) =
      ((P : ℂ)⁻¹) * ∑ m ∈ Finset.range P, F m *
        ∑ h ∈ Finset.range P,
          DigitSums.H1.Spec.e ((h : ℝ) * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / (P : ℝ)) := by
    rw [Finset.mul_sum]
    have hswap : (∑ m ∈ Finset.range P, ((P : ℂ)⁻¹) * (F m *
          ∑ h ∈ Finset.range P,
            DigitSums.H1.Spec.e ((h : ℝ) * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / (P : ℝ)))) =
        ∑ h ∈ Finset.range P, ((P : ℂ)⁻¹) * ∑ m ∈ Finset.range P,
          F m * DigitSums.H1.Spec.e ((h : ℝ) * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / (P : ℝ)) := by
      have ha : ∀ m ∈ Finset.range P,
          ((P : ℂ)⁻¹) * (F m * ∑ h ∈ Finset.range P,
            DigitSums.H1.Spec.e ((h : ℝ) * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / (P : ℝ))) =
          ∑ h ∈ Finset.range P, ((P : ℂ)⁻¹) *
            (F m * DigitSums.H1.Spec.e ((h : ℝ) * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / (P : ℝ))) := by
        intro m _; rw [Finset.mul_sum, Finset.mul_sum]
      rw [Finset.sum_congr rfl ha, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => by rw [← Finset.mul_sum]
    rw [hswap]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_assoc, Finset.sum_mul]
    apply congrArg (((P : ℂ)⁻¹) * ·)
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc]
    apply congrArg (F m * ·)
    simp_rw [spec_e_eq_H1_e]
    rw [← DigitSums.H1.MiddleBlock.e_add']
    congr 1; push_cast; ring
  rw [h1]
  have hdiag : ∑ m ∈ Finset.range P, F m *
        ∑ h ∈ Finset.range P,
          DigitSums.H1.Spec.e ((h : ℝ) * (((n : ℤ) - (m : ℤ) : ℤ) : ℝ) / (P : ℝ)) =
      F n * (P : ℂ) := by
    rw [Finset.sum_eq_single n]
    · rw [DigitSums.H1.MiddleBlock.orth P hP, sub_self,
        ite_eq_left_iff.mpr (fun h => absurd (dvd_zero _) h)]
    · intro m hm hne
      rw [DigitSums.H1.MiddleBlock.orth P hP, ite_eq_right_iff.mpr]
      · simp
      · intro hdvd
        have hmlt : m < P := Finset.mem_range.mp hm
        have hmod : n ≡ m [MOD P] := Nat.modEq_iff_dvd.mpr (Int.dvd_neg.mp (by
          have : -((m : ℤ) - (n : ℤ)) = (n : ℤ) - (m : ℤ) := by ring
          rwa [this]))
        unfold Nat.ModEq at hmod
        rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hmlt] at hmod
        exact absurd hmod.symm hne
    · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
  rw [hdiag]; field_simp

lemma dft_norm_le_one {P : ℕ} (hP : 1 ≤ P) (F : ℕ → ℂ) (hF : ∀ n < P, ‖F n‖ ≤ 1) (h : ℕ) :
    ‖dft P F h‖ ≤ 1 := by
  unfold dft
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hPpos : (0 : ℝ) < (P : ℝ) := by positivity
  have hsum : ‖∑ n ∈ Finset.range P, F n * SpecB7LargeBase.e (-((n : ℝ) * (h : ℝ) / (P : ℝ)))‖ ≤ (P : ℝ) := by
    calc _ ≤ ∑ n ∈ Finset.range P, ‖F n * SpecB7LargeBase.e (-((n : ℝ) * (h : ℝ) / (P : ℝ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.range P, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [norm_mul, norm_spec_e, mul_one]
          exact hF n (Finset.mem_range.mp hn)
      _ = (P : ℝ) := by simp
  calc (P : ℝ)⁻¹ * _ ≤ (P : ℝ)⁻¹ * (P : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hPpos)

lemma sum_range_mul_decomp (A B : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ Finset.range (A * B), f n =
      ∑ v ∈ Finset.range B, ∑ u ∈ Finset.range A, f (u + A * v) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1; exact Finset.sum_congr rfl fun u _ => by ring_nf

lemma sum_range_mul_decomp_real (A B : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.range (A * B), f n =
      ∑ v ∈ Finset.range B, ∑ u ∈ Finset.range A, f (u + A * v) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1; exact Finset.sum_congr rfl fun u _ => by ring_nf

lemma Phi_add_int (q : ℕ) (t : ℝ) (k : ℤ) : Phi q (t + (k : ℝ)) = Phi q t := by
  unfold Phi
  apply congrArg (((q : ℂ)⁻¹) * ·)
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_add, spec_e_add]
  have : SpecB7LargeBase.e ((z : ℝ) * (k : ℝ)) = 1 := by
    convert spec_e_int ((z : ℤ) * k) using 1; push_cast; ring
  rw [this, mul_one]

lemma phi_neg (q : ℕ) (t : ℝ) : phi q (-t) = phi q t := by
  unfold phi Phi
  have hconj : starRingEnd ℂ (((q : ℂ)⁻¹) * ∑ z ∈ Finset.range q, SpecB7LargeBase.e ((z : ℝ) * t)) =
      ((q : ℂ)⁻¹) * ∑ z ∈ Finset.range q, SpecB7LargeBase.e ((z : ℝ) * (-t)) := by
    rw [map_mul, map_inv₀, map_natCast, map_sum]
    apply congrArg (((q : ℂ)⁻¹) * ·)
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [spec_e_eq_H1_e, DigitSums.H1.MiddleBlock.conj_e, spec_e_eq_H1_e]
    congr 1; ring
  rw [← hconj, Complex.norm_conj]

lemma norm_Phi_le_one (q : ℕ) (hq : 1 ≤ q) (t : ℝ) : ‖Phi q t‖ ≤ 1 := by
  unfold Phi
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hsum : ‖∑ z ∈ Finset.range q, SpecB7LargeBase.e ((z : ℝ) * t)‖ ≤ (q : ℝ) := by
    calc _ ≤ ∑ z ∈ Finset.range q, ‖SpecB7LargeBase.e ((z : ℝ) * t)‖ := norm_sum_le _ _
      _ = (q : ℝ) := by simp [norm_spec_e]
  calc (q : ℝ)⁻¹ * _ ≤ (q : ℝ)⁻¹ * (q : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hqpos)

/-- Per-digit phase product `∏_{j < L} e(α_j ε_j(n))`. -/
noncomputable def digitPhaseProd (b L : ℕ) (α : ℕ → ℝ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range L, SpecB7LargeBase.e (α j * (digitAt b j n : ℝ))

/-- Exact DFT product formula for per-digit phase products. -/
theorem digitPhaseProd_dft (b : ℕ) (hb : 2 ≤ b) :
    ∀ (L : ℕ) (α : ℕ → ℝ) (h : ℕ),
      dft (b ^ L) (digitPhaseProd b L α) h =
        ∏ j ∈ Finset.range L, Phi b (α j - (h : ℝ) / (b : ℝ) ^ (L - j)) := by
  intro L
  induction L with
  | zero =>
    intro α h; simp [dft, digitPhaseProd, SpecB7LargeBase.e]
  | succ L ih =>
    intro α h
    have hbpos : 0 < b := by omega
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hbpos)
    have hbL0 : (b : ℝ) ^ L ≠ 0 := by positivity
    unfold dft
    rw [pow_succ', sum_range_mul_decomp b (b ^ L)]
    have hterm : ∀ m ∈ Finset.range (b ^ L), ∀ d ∈ Finset.range b,
        digitPhaseProd b (L + 1) α (d + b * m) *
          SpecB7LargeBase.e (-(((d + b * m : ℕ) : ℝ) * (h : ℝ) / ((b * b ^ L : ℕ) : ℝ))) =
        (digitPhaseProd b L (fun j => α (j + 1)) m * SpecB7LargeBase.e (-((m : ℝ) * (h : ℝ) / (b : ℝ) ^ L))) *
          SpecB7LargeBase.e ((d : ℝ) * (α 0 - (h : ℝ) / (b : ℝ) ^ (L + 1))) := by
      intro m _ d hd
      rw [Finset.mem_range] at hd
      have hprod_split : digitPhaseProd b (L + 1) α (d + b * m) =
          SpecB7LargeBase.e (α 0 * (d : ℝ)) * digitPhaseProd b L (fun j => α (j + 1)) m := by
        unfold digitPhaseProd
        rw [Finset.prod_range_succ']
        have h0 : digitAt b 0 (d + b * m) = d := by
          simp [digitAt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
        have hsucc : ∀ j ∈ Finset.range L, digitAt b (j + 1) (d + b * m) = digitAt b j m := by
          intro j _
          unfold digitAt
          rw [pow_succ', ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_left d m hbpos, Nat.div_eq_of_lt hd, zero_add]
        rw [h0, mul_comm]
        exact congrArg (SpecB7LargeBase.e (α 0 * (d : ℝ)) * ·)
          (Finset.prod_congr rfl fun j hj => by rw [hsucc j hj])
      rw [hprod_split]
      have he_split : SpecB7LargeBase.e (α 0 * (d : ℝ)) *
            SpecB7LargeBase.e (-(((d + b * m : ℕ) : ℝ) * (h : ℝ) / ((b * b ^ L : ℕ) : ℝ))) =
          SpecB7LargeBase.e (-((m : ℝ) * (h : ℝ) / (b : ℝ) ^ L)) *
            SpecB7LargeBase.e ((d : ℝ) * (α 0 - (h : ℝ) / (b : ℝ) ^ (L + 1))) := by
        rw [← spec_e_add, ← spec_e_add]
        congr 1; rw [pow_succ']; push_cast; field_simp; ring
      linear_combination digitPhaseProd b L (fun j => α (j + 1)) m * he_split
    have hsum :
        (∑ m ∈ Finset.range (b ^ L), ∑ d ∈ Finset.range b,
          digitPhaseProd b (L + 1) α (d + b * m) *
            SpecB7LargeBase.e (-(((d + b * m : ℕ) : ℝ) * (h : ℝ) / ((b * b ^ L : ℕ) : ℝ)))) =
        (∑ m ∈ Finset.range (b ^ L),
          digitPhaseProd b L (fun j => α (j + 1)) m * SpecB7LargeBase.e (-((m : ℝ) * (h : ℝ) / (b : ℝ) ^ L))) *
        (∑ d ∈ Finset.range b, SpecB7LargeBase.e ((d : ℝ) * (α 0 - (h : ℝ) / (b : ℝ) ^ (L + 1)))) := by
      have h1 :
          (∑ m ∈ Finset.range (b ^ L), ∑ d ∈ Finset.range b,
            digitPhaseProd b (L + 1) α (d + b * m) *
              SpecB7LargeBase.e (-(((d + b * m : ℕ) : ℝ) * (h : ℝ) / ((b * b ^ L : ℕ) : ℝ)))) =
          ∑ m ∈ Finset.range (b ^ L), ∑ d ∈ Finset.range b,
            (digitPhaseProd b L (fun j => α (j + 1)) m * SpecB7LargeBase.e (-((m : ℝ) * (h : ℝ) / (b : ℝ) ^ L))) *
              SpecB7LargeBase.e ((d : ℝ) * (α 0 - (h : ℝ) / (b : ℝ) ^ (L + 1))) :=
        Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl (hterm m hm)
      rw [h1]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum]
    have hih := ih (fun j => α (j + 1)) h
    unfold dft at hih
    have hgoal_eq :
        ((b * b ^ L : ℕ) : ℂ)⁻¹ *
          ((∑ m ∈ Finset.range (b ^ L),
            digitPhaseProd b L (fun j => α (j + 1)) m * SpecB7LargeBase.e (-((m : ℝ) * (h : ℝ) / (b : ℝ) ^ L))) *
           (∑ d ∈ Finset.range b, SpecB7LargeBase.e ((d : ℝ) * (α 0 - (h : ℝ) / (b : ℝ) ^ (L + 1))))) =
        (((b ^ L : ℕ) : ℂ)⁻¹ * ∑ m ∈ Finset.range (b ^ L),
            digitPhaseProd b L (fun j => α (j + 1)) m * SpecB7LargeBase.e (-((m : ℝ) * (h : ℝ) / ((b ^ L : ℕ) : ℝ)))) *
          Phi b (α 0 - (h : ℝ) / (b : ℝ) ^ (L + 1)) := by
      unfold Phi; push_cast; ring
    rw [hgoal_eq, hih, Finset.prod_range_succ']
    apply congrArg₂ (· * ·)
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hsub : L + 1 - (j + 1) = L - j := by omega
      rw [hsub]
    · simp

lemma digitSum_add_mul_base (b : ℕ) (hb : 2 ≤ b) (m d : ℕ) (hd : d < b) :
    digitSum b (d + b * m) = d + digitSum b m := by
  have hb1 : 1 < b := by omega
  have hb0 : 0 < b := by omega
  by_cases hzero : d + b * m = 0
  · have hd0 : d = 0 := by omega
    have hm0 : m = 0 := by nlinarith
    subst hd0; subst hm0; simp [digitSum]
  · unfold digitSum
    rw [Nat.digits_def' hb1 (Nat.pos_of_ne_zero hzero), List.sum_cons,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
      Nat.add_mul_div_left d m hb0, Nat.div_eq_of_lt hd, zero_add]

theorem digitSum_dft_prod (b : ℕ) (hb : 2 ≤ b) (L : ℕ) (α : ℝ) (h : ℕ) :
    dft (b ^ L) (fun n => SpecB7LargeBase.e (α * (digitSum b n : ℝ))) h =
      ∏ j ∈ Finset.range L, Phi b (α - (h : ℝ) / (b : ℝ) ^ (L - j)) := by
  have hfn : ∀ n ∈ Finset.range (b ^ L),
      SpecB7LargeBase.e (α * (digitSum b n : ℝ)) = digitPhaseProd b L (fun _ => α) n := by
    intro n hn
    rw [Finset.mem_range] at hn
    have hsum_digits : ∀ (k m : ℕ), m < b ^ k → digitSum b m = ∑ j ∈ Finset.range k, digitAt b j m := by
      intro k
      induction k with
      | zero =>
        intro m hm; have : m = 0 := by simp at hm; omega
        subst this; simp [digitSum]
      | succ k ihk =>
        intro m hm
        have hbpos : 0 < b := by omega
        have hdm : m = m % b + b * (m / b) := (Nat.mod_add_div m b).symm
        have hdiv_lt : m / b < b ^ k := by
          rw [Nat.div_lt_iff_lt_mul hbpos]; simpa [pow_succ] using hm
        conv_lhs => rw [hdm]
        rw [digitSum_add_mul_base b hb (m / b) (m % b) (Nat.mod_lt m hbpos),
          ihk (m / b) hdiv_lt, Finset.sum_range_succ', add_comm]
        have h0 : m % b = digitAt b 0 m := by simp [digitAt]
        rw [h0]
        apply congrArg (· + digitAt b 0 m)
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold digitAt; rw [pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hsum_digits L n hn]
    unfold digitPhaseProd
    push_cast; rw [Finset.mul_sum]
    clear hsum_digits hn
    induction L with
    | zero => simp [SpecB7LargeBase.e]
    | succ k ihk => rw [Finset.sum_range_succ, Finset.prod_range_succ, spec_e_add, ihk]
  have hdft_eq : dft (b ^ L) (fun n => SpecB7LargeBase.e (α * (digitSum b n : ℝ))) h =
      dft (b ^ L) (digitPhaseProd b L (fun _ => α)) h := by
    unfold dft
    apply congrArg (((b ^ L : ℕ) : ℂ)⁻¹ * ·)
    exact Finset.sum_congr rfl fun n hn => by dsimp only; rw [hfn n hn]
  rw [hdft_eq]
  exact digitPhaseProd_dft b hb L (fun _ => α) h

theorem digitPhaseProd_dft_lp_le (b : ℕ) (hb : 2 ≤ b) (p M : ℝ)
    (hp : 0 ≤ p) (hM : 0 ≤ M) (hMp : ∀ t : ℝ, MpSum b p t ≤ M) :
    ∀ (L : ℕ) (α : ℕ → ℝ),
      ∑ h ∈ Finset.range (b ^ L), ‖dft (b ^ L) (digitPhaseProd b L α) h‖ ^ p ≤ M ^ L := by
  intro L
  induction L with
  | zero => intro α; simp [dft, digitPhaseProd, SpecB7LargeBase.e]
  | succ L ih =>
    intro α
    have hbpos : 0 < b := by omega
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hbpos)
    have hbL0 : (b : ℝ) ^ L ≠ 0 := by positivity
    rw [pow_succ, sum_range_mul_decomp_real (b ^ L) b, Finset.sum_comm]
    have hfactor : ∀ h0 ∈ Finset.range (b ^ L), ∀ d ∈ Finset.range b,
        ‖dft (b ^ (L + 1)) (digitPhaseProd b (L + 1) α) (h0 + b ^ L * d)‖ =
          ‖dft (b ^ L) (digitPhaseProd b L (fun j => α (j + 1))) h0‖ *
            phi b (α 0 - ((h0 + b ^ L * d : ℕ) : ℝ) / (b : ℝ) ^ (L + 1)) := by
      intro h0 _ d _
      rw [digitPhaseProd_dft b hb (L + 1) α (h0 + b ^ L * d),
        digitPhaseProd_dft b hb L (fun j => α (j + 1)) h0,
        Finset.prod_range_succ', norm_mul]
      apply congrArg₂ (· * ·)
      · rw [norm_prod, norm_prod]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hsub : L + 1 - (j + 1) = L - j := by omega
        rw [hsub]
        have hper : Phi b (α (j + 1) - ((h0 + b ^ L * d : ℕ) : ℝ) / (b : ℝ) ^ (L - j)) =
            Phi b (α (j + 1) - (h0 : ℝ) / (b : ℝ) ^ (L - j)) := by
          have hexp : b ^ L = b ^ j * b ^ (L - j) := by rw [← pow_add]; congr 1; omega
          have harg : α (j + 1) - ((h0 + b ^ L * d : ℕ) : ℝ) / (b : ℝ) ^ (L - j) =
              (α (j + 1) - (h0 : ℝ) / (b : ℝ) ^ (L - j)) + ((-(b ^ j * d : ℕ) : ℤ) : ℝ) := by
            have hbj : (b : ℝ) ^ (L - j) ≠ 0 := by positivity
            rw [hexp]; push_cast; field_simp; ring
          rw [harg, Phi_add_int]
        rw [hper]
      · simp [phi]
    have hinner_le : ∀ h0 ∈ Finset.range (b ^ L),
        ∑ d ∈ Finset.range b,
          ‖dft (b ^ (L + 1)) (digitPhaseProd b (L + 1) α) (h0 + b ^ L * d)‖ ^ p ≤
        ‖dft (b ^ L) (digitPhaseProd b L (fun j => α (j + 1))) h0‖ ^ p * M := by
      intro h0 hh0
      have hrew : ∀ d ∈ Finset.range b,
          ‖dft (b ^ (L + 1)) (digitPhaseProd b (L + 1) α) (h0 + b ^ L * d)‖ ^ p =
          ‖dft (b ^ L) (digitPhaseProd b L (fun j => α (j + 1))) h0‖ ^ p *
            (phi b ((((h0 : ℝ) / (b : ℝ) ^ L - (b : ℝ) * α 0) + (d : ℝ)) / (b : ℝ))) ^ p := by
        intro d hd
        have harg : α 0 - ((h0 + b ^ L * d : ℕ) : ℝ) / (b : ℝ) ^ (L + 1) =
            -((((h0 : ℝ) / (b : ℝ) ^ L - (b : ℝ) * α 0) + (d : ℝ)) / (b : ℝ)) := by
          rw [pow_succ]; push_cast; field_simp; ring
        rw [hfactor h0 hh0 d hd,
          Real.mul_rpow (norm_nonneg _) (by unfold phi; exact norm_nonneg _),
          harg, phi_neg]
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hMp ((h0 : ℝ) / (b : ℝ) ^ L - (b : ℝ) * α 0))
        (Real.rpow_nonneg (norm_nonneg _) p)
    calc ∑ h0 ∈ Finset.range (b ^ L), ∑ d ∈ Finset.range b,
            ‖dft (b ^ (L + 1)) (digitPhaseProd b (L + 1) α) (h0 + b ^ L * d)‖ ^ p
        ≤ ∑ h0 ∈ Finset.range (b ^ L),
            ‖dft (b ^ L) (digitPhaseProd b L (fun j => α (j + 1))) h0‖ ^ p * M :=
          Finset.sum_le_sum hinner_le
      _ = (∑ h0 ∈ Finset.range (b ^ L),
            ‖dft (b ^ L) (digitPhaseProd b L (fun j => α (j + 1))) h0‖ ^ p) * M := by
          rw [← Finset.sum_mul]
      _ ≤ M ^ L * M := mul_le_mul_of_nonneg_right (ih (fun j => α (j + 1))) hM
      _ = M ^ (L + 1) := (pow_succ M L).symm

theorem digitSum_dft_lp_le (b : ℕ) (hb : 2 ≤ b) (L : ℕ) (α p M : ℝ)
    (hp : 0 ≤ p) (hM : 0 ≤ M) (hMp : ∀ t : ℝ, MpSum b p t ≤ M) :
    ∑ h ∈ Finset.range (b ^ L),
      ‖dft (b ^ L) (fun n => SpecB7LargeBase.e (α * (digitSum b n : ℝ))) h‖ ^ p ≤ M ^ L := by
  have h1 := digitPhaseProd_dft_lp_le b hb p M hp hM hMp L (fun _ => α)
  have heq : ∑ h ∈ Finset.range (b ^ L),
        ‖dft (b ^ L) (fun n => SpecB7LargeBase.e (α * (digitSum b n : ℝ))) h‖ ^ p =
      ∑ h ∈ Finset.range (b ^ L), ‖dft (b ^ L) (digitPhaseProd b L (fun _ => α)) h‖ ^ p :=
    Finset.sum_congr rfl fun h _ => by
      rw [digitSum_dft_prod b hb L α h, digitPhaseProd_dft b hb L (fun _ => α) h]
  rw [heq]; exact h1

/-- Shifted block-base DFT factorization (`n ↦ G(n / Q)` on `[0, Q * M)`). -/
theorem shiftedBlock_dft_eq (Q M : ℕ) (G : ℕ → ℂ)
    (hQ : 0 < Q) (hM : 0 < M) (r h' : ℕ) :
    dft (Q * M) (fun n => G (n / Q)) (r * M + h') =
      dft M G h' * Phi Q (-((r * M + h' : ℕ) : ℝ) / ((Q * M : ℕ) : ℝ)) := by
  unfold dft Phi
  rw [sum_range_mul_decomp Q M]
  have hterm : ∀ x ∈ Finset.range M, ∀ u ∈ Finset.range Q,
      G ((u + Q * x) / Q) *
        SpecB7LargeBase.e (-(((u + Q * x : ℕ) : ℝ) * ((r * M + h' : ℕ) : ℝ) / ((Q * M : ℕ) : ℝ))) =
      (G x * SpecB7LargeBase.e (-((x : ℝ) * (h' : ℝ) / (M : ℝ)))) *
        SpecB7LargeBase.e ((u : ℝ) * (-((r * M + h' : ℕ) : ℝ) / ((Q * M : ℕ) : ℝ))) := by
    intro x _ u hu
    rw [Finset.mem_range] at hu
    rw [Nat.add_mul_div_left u x hQ, Nat.div_eq_of_lt hu, zero_add]
    have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hQ)
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM)
    have harg : -(((u + Q * x : ℕ) : ℝ) * ((r * M + h' : ℕ) : ℝ) / ((Q * M : ℕ) : ℝ)) =
        ((-(x * r : ℕ) : ℤ) : ℝ) +
        (-((x : ℝ) * (h' : ℝ) / (M : ℝ)) +
         (u : ℝ) * (-((r * M + h' : ℕ) : ℝ) / ((Q * M : ℕ) : ℝ))) := by
      push_cast; field_simp; ring
    rw [harg, spec_e_add, spec_e_int, one_mul, spec_e_add]; ring
  have hsum :
      (∑ x ∈ Finset.range M, ∑ u ∈ Finset.range Q,
        G ((u + Q * x) / Q) *
          SpecB7LargeBase.e (-(((u + Q * x : ℕ) : ℝ) * ((r * M + h' : ℕ) : ℝ) / ((Q * M : ℕ) : ℝ)))) =
      (∑ x ∈ Finset.range M, G x * SpecB7LargeBase.e (-((x : ℝ) * (h' : ℝ) / (M : ℝ)))) *
        (∑ u ∈ Finset.range Q, SpecB7LargeBase.e ((u : ℝ) * (-((r * M + h' : ℕ) : ℝ) / ((Q * M : ℕ) : ℝ)))) := by
    have h1 := Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl (hterm x hx)
    rw [h1]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum]; push_cast; ring

theorem shiftedBlock_lp_le (Q M : ℕ) (G : ℕ → ℂ) (p : ℝ)
    (hQ : 0 < Q) (hM : 0 < M) (hp : 0 ≤ p) :
    ∑ h ∈ Finset.range (Q * M), ‖dft (Q * M) (fun n => G (n / Q)) h‖ ^ p ≤
      (Q : ℝ) * ∑ h' ∈ Finset.range M, ‖dft M G h'‖ ^ p := by
  have hdecomp : ∀ (q : ℕ) (f : ℕ → ℝ),
      ∑ h ∈ Finset.range (q * M), f h =
        ∑ r ∈ Finset.range q, ∑ h' ∈ Finset.range M, f (r * M + h') := by
    intro q f
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
  rw [hdecomp Q]
  calc ∑ r ∈ Finset.range Q, ∑ h' ∈ Finset.range M,
          ‖dft (Q * M) (fun n => G (n / Q)) (r * M + h')‖ ^ p
      ≤ ∑ _r ∈ Finset.range Q, ∑ h' ∈ Finset.range M, ‖dft M G h'‖ ^ p := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun h' _ => ?_
        rw [shiftedBlock_dft_eq Q M G hQ hM r h', norm_mul]
        have hle : ‖dft M G h'‖ * ‖Phi Q (-((r * M + h' : ℕ) : ℝ) / ((Q * M : ℕ) : ℝ))‖ ≤
            ‖dft M G h'‖ := by
          calc _ ≤ ‖dft M G h'‖ * 1 :=
                mul_le_mul_of_nonneg_left (norm_Phi_le_one Q (by omega) _) (norm_nonneg _)
            _ = ‖dft M G h'‖ := mul_one _
        exact Real.rpow_le_rpow (by positivity) hle hp
    _ = (Q : ℝ) * ∑ h' ∈ Finset.range M, ‖dft M G h'‖ ^ p := by simp [Finset.sum_const]

/-- Exact `(ℤ/rℤ)^L` Fourier expansion + Cauchy–Schwarz/Parseval `L¹` bound for EVERY
`isModRDigitFn b r L F` (with `2 ≤ r`, `r < b`):
`∑_{h < b^L} ‖dft (b^L) F h‖ ≤ (√r * Mp b 1)^L`. -/
theorem isModRDigitFn_dft_l1_le {b r L : ℕ} (hr : 2 ≤ r) (hrb : r < b)
    (F : ℕ → ℂ) (hF : isModRDigitFn b r L F) :
    ∑ h ∈ Finset.range (b ^ L), ‖dft (b ^ L) F h‖ ≤
      (Real.sqrt (r : ℝ) * Mp b 1) ^ L := by
  have hb : 2 ≤ b := by omega
  have hrpos : 0 < r := by omega
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrLC : ((r ^ L : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (pow_pos hrpos L))
  -- Construct representative n_x = ∑_{j < L} x_j * b^j < b^L for each x : Fin L → Fin r
  let repr (x : Fin L → Fin r) : ℕ := ∑ j : Fin L, (x j : ℕ) * b ^ (j : ℕ)
  have hrepr_lt : ∀ x : Fin L → Fin r, repr x < b ^ L := by
    intro x
    dsimp only [repr]
    have hle : ∀ (k : ℕ) (g : ℕ → ℕ), (∀ j < k, g j < b) →
        ∑ j ∈ Finset.range k, g j * b ^ j < b ^ k := by
      intro k
      induction k with
      | zero => intro _ _; simp
      | succ k ih =>
        intro g hg
        rw [Finset.sum_range_succ, pow_succ]
        have h1 := ih g (fun j hj => hg j (by omega))
        have h2 : g k ≤ b - 1 := by have := hg k (by omega); omega
        have h3 : g k * b ^ k ≤ (b - 1) * b ^ k := Nat.mul_le_mul_right _ h2
        have h4 : b ^ k + (b - 1) * b ^ k = b ^ k * b := by
          have : 1 + (b - 1) = b := by omega
          calc b ^ k + (b - 1) * b ^ k = (1 + (b - 1)) * b ^ k := by ring
            _ = b * b ^ k := by rw [this]
            _ = b ^ k * b := mul_comm _ _
        omega
    have heq : (∑ j : Fin L, (x j : ℕ) * b ^ (j : ℕ)) =
        ∑ j ∈ Finset.range L, (if hj : j < L then (x ⟨j, hj⟩ : ℕ) else 0) * b ^ j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => (if hj : j < L then (x ⟨j, hj⟩ : ℕ) else 0) * b ^ j) L]
      refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
    rw [heq]
    exact hle L _ fun j hj => by simp [hj]; exact lt_trans (x ⟨j, hj⟩).isLt hrb
  have hrepr_digit : ∀ (x : Fin L → Fin r) (j : Fin L), digitAt b (j : ℕ) (repr x) = (x j : ℕ) := by
    intro x j
    dsimp only [repr, digitAt]
    have hsplit : ∀ (k : ℕ) (g : ℕ → ℕ) (i : ℕ), i < k → (∀ t < k, g t < b) →
        ((∑ t ∈ Finset.range k, g t * b ^ t) / b ^ i) % b = g i := by
      intro k
      induction k with
      | zero => intro _ _ hi _; omega
      | succ k ih =>
        intro g i hi hg
        rw [Finset.sum_range_succ']
        have hpow_fac : ∑ t ∈ Finset.range k, g (t + 1) * b ^ (t + 1) =
            b * ∑ t ∈ Finset.range k, g (t + 1) * b ^ t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by rw [pow_succ']; ring
        rw [hpow_fac, pow_zero, mul_one, add_comm]
        cases i with
        | zero =>
          simp only [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (hg 0 (by omega))
        | succ i' =>
          rw [pow_succ', ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_left (g 0) _ (by omega : 0 < b),
            Nat.div_eq_of_lt (hg 0 (by omega)), zero_add]
          exact ih (fun t => g (t + 1)) i' (by omega) (fun t ht => hg (t + 1) (by omega))
    have heq : (∑ t : Fin L, (x t : ℕ) * b ^ (t : ℕ)) =
        ∑ t ∈ Finset.range L, (if ht : t < L then (x ⟨t, ht⟩ : ℕ) else 0) * b ^ t := by
      rw [← Fin.sum_univ_eq_sum_range (fun t => (if ht : t < L then (x ⟨t, ht⟩ : ℕ) else 0) * b ^ t) L]
      refine Finset.sum_congr rfl fun t _ => by simp [t.isLt]
    rw [heq]
    have h := hsplit L (fun t => if ht : t < L then (x ⟨t, ht⟩ : ℕ) else 0) (j : ℕ) j.isLt
      (fun t ht => by simp [ht]; exact lt_trans (x ⟨t, ht⟩).isLt hrb)
    simpa [j.isLt] using h
  -- Define Ψ : (Fin L → Fin r) → ℂ and its (ℤ/rℤ)^L Fourier coefficients c_v
  let Ψ : (Fin L → Fin r) → ℂ := fun x => F (repr x)
  let c : (Fin L → Fin r) → ℂ := fun v =>
    (((r ^ L : ℕ) : ℂ)⁻¹) * ∑ x : Fin L → Fin r,
      Ψ x * SpecB7LargeBase.e (-(∑ j : Fin L, ((x j : ℕ) : ℝ) * ((v j : ℕ) : ℝ) / (r : ℝ)))
  -- Orthogonality on (Fin L → Fin r)
  have horth_fin : ∀ (u w : Fin L → Fin r),
      ∑ v : Fin L → Fin r,
        SpecB7LargeBase.e (∑ j : Fin L, (((u j : ℕ) : ℤ) - ((w j : ℕ) : ℤ) : ℤ) * ((v j : ℕ) : ℝ) / (r : ℝ)) =
      if u = w then ((r ^ L : ℕ) : ℂ) else 0 := by
    intro u w
    have hprod : (∑ v : Fin L → Fin r,
          SpecB7LargeBase.e (∑ j : Fin L, (((u j : ℕ) : ℤ) - ((w j : ℕ) : ℤ) : ℤ) * ((v j : ℕ) : ℝ) / (r : ℝ))) =
        ∏ j : Fin L, ∑ d ∈ Finset.range r,
          DigitSums.H1.Spec.e ((d : ℝ) * ((((u j : ℕ) : ℤ) - ((w j : ℕ) : ℤ) : ℤ) : ℝ) / (r : ℝ)) := by
      have hterm : ∀ v : Fin L → Fin r,
          SpecB7LargeBase.e (∑ j : Fin L, (((u j : ℕ) : ℤ) - ((w j : ℕ) : ℤ) : ℤ) * ((v j : ℕ) : ℝ) / (r : ℝ)) =
          ∏ j : Fin L, DigitSums.H1.Spec.e (((v j : ℕ) : ℝ) * ((((u j : ℕ) : ℤ) - ((w j : ℕ) : ℤ) : ℤ) : ℝ) / (r : ℝ)) := by
        intro v
        have hsum_e : ∀ (s : Finset (Fin L)) (g : Fin L → ℝ),
            SpecB7LargeBase.e (∑ j ∈ s, g j) = ∏ j ∈ s, SpecB7LargeBase.e (g j) := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp [SpecB7LargeBase.e]
          | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, spec_e_add, ih]
        rw [hsum_e]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [spec_e_eq_H1_e]; congr 1; ring
      rw [Finset.sum_congr rfl fun v _ => hterm v, ← Fintype.prod_sum (fun (j : Fin L) (d : Fin r) => DigitSums.H1.Spec.e (((d : ℕ) : ℝ) * ((((u j : ℕ) : ℤ) - ((w j : ℕ) : ℤ) : ℤ) : ℝ) / (r : ℝ)))]
      refine Finset.prod_congr rfl fun j _ => ?_
      exact Fin.sum_univ_eq_sum_range (fun d =>
        DigitSums.H1.Spec.e ((d : ℝ) * ((((u j : ℕ) : ℤ) - ((w j : ℕ) : ℤ) : ℤ) : ℝ) / (r : ℝ))) r
    rw [hprod]
    by_cases huw : u = w
    · subst huw
      rw [if_pos rfl]
      have h1 : ∀ j : Fin L, ∑ d ∈ Finset.range r,
          DigitSums.H1.Spec.e ((d : ℝ) * ((((u j : ℕ) : ℤ) - ((u j : ℕ) : ℤ) : ℤ) : ℝ) / (r : ℝ)) = (r : ℂ) := by
        intro j; rw [DigitSums.H1.MiddleBlock.orth r (by omega), sub_self,
          ite_eq_left_iff.mpr (fun h => absurd (dvd_zero _) h)]
      rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast; rfl
    · rw [if_neg huw]
      have hex : ∃ j : Fin L, u j ≠ w j := by
        by_contra hall; push Not at hall; exact huw (funext hall)
      rcases hex with ⟨j0, hj0⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
      rw [DigitSums.H1.MiddleBlock.orth r (by omega), ite_eq_right_iff.mpr]
      intro hdvd
      have h1lt : (u j0 : ℕ) < r := (u j0).isLt
      have h2lt : (w j0 : ℕ) < r := (w j0).isLt
      have hmod : (u j0 : ℕ) ≡ (w j0 : ℕ) [MOD r] := Nat.modEq_iff_dvd.mpr (Int.dvd_neg.mp (by
        have : -(((w j0 : ℕ) : ℤ) - ((u j0 : ℕ) : ℤ)) = ((u j0 : ℕ) : ℤ) - ((w j0 : ℕ) : ℤ) := by ring
        rwa [this]))
      unfold Nat.ModEq at hmod
      rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod
      exact absurd (Fin.ext hmod) hj0
  -- Parseval on (Fin L → Fin r): ∑ v, ‖c v‖^2 = (r^L)⁻¹ ∑ x, ‖Ψ x‖^2 ≤ 1
  have hparseval : ∑ v : Fin L → Fin r, ‖c v‖ ^ 2 ≤ 1 := by
    have hC : ((∑ v : Fin L → Fin r, ‖c v‖ ^ 2 : ℝ) : ℂ) =
        (((r ^ L : ℕ) : ℂ)⁻¹) * ∑ x : Fin L → Fin r, ((‖Ψ x‖ ^ 2 : ℝ) : ℂ) := by
      have hnsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
        intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_sum]
      simp_rw [hnsq]
      have hexp : ∀ v : Fin L → Fin r, c v * starRingEnd ℂ (c v) =
          (((r ^ L : ℕ) : ℂ)⁻¹) ^ 2 * ∑ x₁ : Fin L → Fin r, ∑ x₂ : Fin L → Fin r,
            Ψ x₁ * starRingEnd ℂ (Ψ x₂) *
              SpecB7LargeBase.e (∑ j : Fin L, (((x₂ j : ℕ) : ℤ) - ((x₁ j : ℕ) : ℤ) : ℤ) * ((v j : ℕ) : ℝ) / (r : ℝ)) := by
        intro v
        dsimp only [c]
        rw [map_mul, map_inv₀, map_natCast, map_sum]
        have h1 : ((((r ^ L : ℕ) : ℂ)⁻¹) * ∑ x : Fin L → Fin r,
              Ψ x * SpecB7LargeBase.e (-(∑ j : Fin L, ((x j : ℕ) : ℝ) * ((v j : ℕ) : ℝ) / (r : ℝ)))) *
            ((((r ^ L : ℕ) : ℂ)⁻¹) * ∑ x : Fin L → Fin r,
              starRingEnd ℂ (Ψ x * SpecB7LargeBase.e (-(∑ j : Fin L, ((x j : ℕ) : ℝ) * ((v j : ℕ) : ℝ) / (r : ℝ))))) =
            (((r ^ L : ℕ) : ℂ)⁻¹) ^ 2 *
              ((∑ x : Fin L → Fin r, Ψ x * SpecB7LargeBase.e (-(∑ j : Fin L, ((x j : ℕ) : ℝ) * ((v j : ℕ) : ℝ) / (r : ℝ)))) *
               (∑ x : Fin L → Fin r, starRingEnd ℂ (Ψ x * SpecB7LargeBase.e (-(∑ j : Fin L, ((x j : ℕ) : ℝ) * ((v j : ℕ) : ℝ) / (r : ℝ)))))) := by
          ring
        rw [h1, Finset.sum_mul_sum]
        apply congrArg ((((r ^ L : ℕ) : ℂ)⁻¹) ^ 2 * ·)
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
        rw [map_mul]
        simp_rw [spec_e_eq_H1_e]
        rw [DigitSums.H1.MiddleBlock.conj_e]
        have hmul : DigitSums.H1.Spec.e (-(∑ j : Fin L, ((x₁ j : ℕ) : ℝ) * ((v j : ℕ) : ℝ) / (r : ℝ))) *
              DigitSums.H1.Spec.e (- -(∑ j : Fin L, ((x₂ j : ℕ) : ℝ) * ((v j : ℕ) : ℝ) / (r : ℝ))) =
            DigitSums.H1.Spec.e (∑ j : Fin L, (((x₂ j : ℕ) : ℤ) - ((x₁ j : ℕ) : ℤ) : ℤ) * ((v j : ℕ) : ℝ) / (r : ℝ)) := by
          rw [← DigitSums.H1.MiddleBlock.e_add']
          congr 1
          rw [neg_neg, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        linear_combination (Ψ x₁ * starRingEnd ℂ (Ψ x₂)) * hmul
      simp_rw [hexp]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hswap : (∑ x₁ : Fin L → Fin r, ∑ v : Fin L → Fin r, ∑ x₂ : Fin L → Fin r,
            Ψ x₁ * starRingEnd ℂ (Ψ x₂) *
              SpecB7LargeBase.e (∑ j : Fin L, (((x₂ j : ℕ) : ℤ) - ((x₁ j : ℕ) : ℤ) : ℤ) * ((v j : ℕ) : ℝ) / (r : ℝ))) =
          ∑ x₁ : Fin L → Fin r, ∑ x₂ : Fin L → Fin r,
            Ψ x₁ * starRingEnd ℂ (Ψ x₂) *
              ∑ v : Fin L → Fin r,
                SpecB7LargeBase.e (∑ j : Fin L, (((x₂ j : ℕ) : ℤ) - ((x₁ j : ℕ) : ℤ) : ℤ) * ((v j : ℕ) : ℝ) / (r : ℝ)) := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ => by rw [← Finset.mul_sum]
      rw [hswap]
      have hdiag : (∑ x₁ : Fin L → Fin r, ∑ x₂ : Fin L → Fin r,
            Ψ x₁ * starRingEnd ℂ (Ψ x₂) *
              ∑ v : Fin L → Fin r,
                SpecB7LargeBase.e (∑ j : Fin L, (((x₂ j : ℕ) : ℤ) - ((x₁ j : ℕ) : ℤ) : ℤ) * ((v j : ℕ) : ℝ) / (r : ℝ))) =
          ∑ x₁ : Fin L → Fin r, Ψ x₁ * starRingEnd ℂ (Ψ x₁) * ((r ^ L : ℕ) : ℂ) := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_eq_single x₁]
        · rw [horth_fin x₁ x₁, if_pos rfl]
        · intro x₂ _ hne; rw [horth_fin x₂ x₁, if_neg hne, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ x₁) hnot
      rw [hdiag, ← Finset.sum_mul]; field_simp [hrLC]
    have hEqR : ∑ v : Fin L → Fin r, ‖c v‖ ^ 2 =
        (((r ^ L : ℕ) : ℝ)⁻¹) * ∑ x : Fin L → Fin r, ‖Ψ x‖ ^ 2 := by
      apply Complex.ofReal_injective
      rw [hC]
      push_cast; rfl
    rw [hEqR]
    have hΨ2 : ∑ x : Fin L → Fin r, ‖Ψ x‖ ^ 2 ≤ ((r ^ L : ℕ) : ℝ) := by
      calc ∑ x : Fin L → Fin r, ‖Ψ x‖ ^ 2
          ≤ ∑ _x : Fin L → Fin r, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h1 := hF.1 (repr x) (hrepr_lt x)
            nlinarith [norm_nonneg (Ψ x)]
        _ = ((r ^ L : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
    calc (((r ^ L : ℕ) : ℝ)⁻¹) * ∑ x : Fin L → Fin r, ‖Ψ x‖ ^ 2
        ≤ (((r ^ L : ℕ) : ℝ)⁻¹) * ((r ^ L : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hΨ2 (by positivity)
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt (pow_pos hrpos L)))
  -- Cauchy–Schwarz: ∑ v, ‖c v‖ ≤ (√r)^L
  have hc_l1 : ∑ v : Fin L → Fin r, ‖c v‖ ≤ (Real.sqrt (r : ℝ)) ^ L := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L → Fin r))
      (fun _ => (1 : ℝ)) (fun v => ‖c v‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
    have hsq : (∑ v : Fin L → Fin r, ‖c v‖) ^ 2 ≤ ((r : ℝ) ^ L) := by
      calc (∑ v : Fin L → Fin r, ‖c v‖) ^ 2
          ≤ ((r ^ L : ℕ) : ℝ) * ∑ v : Fin L → Fin r, ‖c v‖ ^ 2 := hcs
        _ ≤ ((r ^ L : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hparseval (by positivity)
        _ = (r : ℝ) ^ L := by push_cast; ring
    have hnn : 0 ≤ ∑ v : Fin L → Fin r, ‖c v‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hsqrt_pow : Real.sqrt ((r : ℝ) ^ L) = (Real.sqrt (r : ℝ)) ^ L := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (Nat.cast_nonneg r), ← Real.rpow_mul (Nat.cast_nonneg r), mul_comm]
    calc ∑ v : Fin L → Fin r, ‖c v‖
        = Real.sqrt ((∑ v : Fin L → Fin r, ‖c v‖) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt ((r : ℝ) ^ L) := Real.sqrt_le_sqrt hsq
      _ = (Real.sqrt (r : ℝ)) ^ L := hsqrt_pow
  -- Fourier expansion of F on [0, b^L)
  have hF_expand : ∀ n < b ^ L, F n = ∑ v : Fin L → Fin r,
      c v * digitPhaseProd b L (fun j => if hj : j < L then ((v ⟨j, hj⟩ : ℕ) : ℝ) / (r : ℝ) else 0) n := by
    intro n hn
    let x_n : Fin L → Fin r := fun j => ⟨digitAt b (j : ℕ) n % r, Nat.mod_lt _ hrpos⟩
    have hFn_eq : F n = Ψ x_n := by
      refine hF.2 n (repr x_n) hn (hrepr_lt x_n) fun j hj => ?_
      rw [hrepr_digit x_n ⟨j, hj⟩]
      dsimp only [x_n]
      exact (Nat.mod_eq_of_lt (Nat.mod_lt _ hrpos)).symm
    rw [hFn_eq]
    -- Show ∑ v, c v * digitPhaseProd ... n = Ψ x_n
    have hphase : ∀ v : Fin L → Fin r,
        digitPhaseProd b L (fun j => if hj : j < L then ((v ⟨j, hj⟩ : ℕ) : ℝ) / (r : ℝ) else 0) n =
        SpecB7LargeBase.e (∑ j : Fin L, ((x_n j : ℕ) : ℝ) * ((v j : ℕ) : ℝ) / (r : ℝ)) := by
      intro v
      unfold digitPhaseProd
      rw [← Fin.prod_univ_eq_prod_range
        (fun j => SpecB7LargeBase.e ((if hj : j < L then ((v ⟨j, hj⟩ : ℕ) : ℝ) / (r : ℝ) else 0) * (digitAt b j n : ℝ))) L]
      have hsum_e : ∀ (s : Finset (Fin L)) (g : Fin L → ℝ),
          SpecB7LargeBase.e (∑ j ∈ s, g j) = ∏ j ∈ s, SpecB7LargeBase.e (g j) := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp [SpecB7LargeBase.e]
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, spec_e_add, ih]
      rw [hsum_e]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [j.isLt, dite_true]
      dsimp only [x_n]
      set d := digitAt b (j : ℕ) n
      have hdiv : d = r * (d / r) + d % r := (Nat.div_add_mod d r).symm
      have hdivR : (d : ℝ) = (r : ℝ) * ((d / r : ℕ) : ℝ) + ((d % r : ℕ) : ℝ) := by exact_mod_cast hdiv
      have harg : ((v j : ℕ) : ℝ) / (r : ℝ) * (d : ℝ) =
          ((((v j : ℕ) * (d / r) : ℕ) : ℤ) : ℝ) + ((d % r : ℕ) : ℝ) * ((v j : ℕ) : ℝ) / (r : ℝ) := by
        rw [hdivR, Int.cast_natCast, Nat.cast_mul]; field_simp
      rw [harg, spec_e_add, spec_e_int, one_mul]
    simp_rw [hphase]
    dsimp only [c]
    have h1 : (∑ v : Fin L → Fin r,
          ((((r ^ L : ℕ) : ℂ)⁻¹) * ∑ x : Fin L → Fin r,
            Ψ x * SpecB7LargeBase.e (-(∑ j : Fin L, ((x j : ℕ) : ℝ) * ((v j : ℕ) : ℝ) / (r : ℝ)))) *
          SpecB7LargeBase.e (∑ j : Fin L, ((x_n j : ℕ) : ℝ) * ((v j : ℕ) : ℝ) / (r : ℝ))) =
        (((r ^ L : ℕ) : ℂ)⁻¹) * ∑ x : Fin L → Fin r, Ψ x *
          ∑ v : Fin L → Fin r,
            SpecB7LargeBase.e (∑ j : Fin L, (((x_n j : ℕ) : ℤ) - ((x j : ℕ) : ℤ) : ℤ) * ((v j : ℕ) : ℝ) / (r : ℝ)) := by
      rw [Finset.mul_sum]
      have hswap : (∑ x : Fin L → Fin r, (((r ^ L : ℕ) : ℂ)⁻¹) * (Ψ x *
            ∑ v : Fin L → Fin r,
              SpecB7LargeBase.e (∑ j : Fin L, (((x_n j : ℕ) : ℤ) - ((x j : ℕ) : ℤ) : ℤ) * ((v j : ℕ) : ℝ) / (r : ℝ)))) =
          ∑ v : Fin L → Fin r, (((r ^ L : ℕ) : ℂ)⁻¹) * ∑ x : Fin L → Fin r,
            Ψ x * SpecB7LargeBase.e (∑ j : Fin L, (((x_n j : ℕ) : ℤ) - ((x j : ℕ) : ℤ) : ℤ) * ((v j : ℕ) : ℝ) / (r : ℝ)) := by
        have ha : ∀ x : Fin L → Fin r,
            (((r ^ L : ℕ) : ℂ)⁻¹) * (Ψ x * ∑ v : Fin L → Fin r,
              SpecB7LargeBase.e (∑ j : Fin L, (((x_n j : ℕ) : ℤ) - ((x j : ℕ) : ℤ) : ℤ) * ((v j : ℕ) : ℝ) / (r : ℝ))) =
            ∑ v : Fin L → Fin r, (((r ^ L : ℕ) : ℂ)⁻¹) *
              (Ψ x * SpecB7LargeBase.e (∑ j : Fin L, (((x_n j : ℕ) : ℤ) - ((x j : ℕ) : ℤ) : ℤ) * ((v j : ℕ) : ℝ) / (r : ℝ))) := by
          intro x; rw [Finset.mul_sum, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun x _ => ha x, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum]
      rw [hswap]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      apply congrArg ((((r ^ L : ℕ) : ℂ)⁻¹) * ·)
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_assoc]
      apply congrArg (Ψ x * ·)
      rw [← spec_e_add]
      congr 1
      rw [← sub_eq_neg_add, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [h1]
    have hdiag : (∑ x : Fin L → Fin r, Ψ x *
          ∑ v : Fin L → Fin r,
            SpecB7LargeBase.e (∑ j : Fin L, (((x_n j : ℕ) : ℤ) - ((x j : ℕ) : ℤ) : ℤ) * ((v j : ℕ) : ℝ) / (r : ℝ))) =
        Ψ x_n * ((r ^ L : ℕ) : ℂ) := by
      rw [Finset.sum_eq_single x_n]
      · rw [horth_fin x_n x_n, if_pos rfl]
      · intro x _ hne; rw [horth_fin x_n x, if_neg (Ne.symm hne), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ x_n) hnot
    rw [hdiag]; field_simp [hrLC]
  -- Apply digitPhaseProd_dft_lp_le with p = 1, M = Mp b 1
  have hMp1_le : ∀ t : ℝ, MpSum b 1 t ≤ Mp b 1 := by
    intro t
    rw [MpSum_eq_fract b 1 t]
    have hbdd : BddAbove (Set.image (MpSum b 1) (Set.Ico (0 : ℝ) 1)) := by
      refine ⟨(b : ℝ), ?_⟩
      rintro _ ⟨u, _, rfl⟩
      unfold MpSum
      calc ∑ d ∈ Finset.range b, (phi b ((u + (d : ℝ)) / (b : ℝ))) ^ (1 : ℝ)
          ≤ ∑ _d ∈ Finset.range b, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d _ => ?_
            rw [Real.rpow_one]; exact norm_Phi_le_one b (by omega) _
        _ = (b : ℝ) := by simp
    exact le_csSup hbdd ⟨Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, rfl⟩
  have hMp1_nn : 0 ≤ Mp b 1 := by
    have h0 : 0 ≤ MpSum b 1 0 := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
    exact h0.trans (hMp1_le 0)
  have hdft_lin : ∀ h : ℕ, dft (b ^ L) F h = ∑ v : Fin L → Fin r,
      c v * dft (b ^ L)
        (digitPhaseProd b L (fun j => if hj : j < L then ((v ⟨j, hj⟩ : ℕ) : ℝ) / (r : ℝ) else 0)) h := by
    intro h
    unfold dft
    have hrew : ∑ n ∈ Finset.range (b ^ L), F n * SpecB7LargeBase.e (-((n : ℝ) * (h : ℝ) / ((b ^ L : ℕ) : ℝ))) =
        ∑ n ∈ Finset.range (b ^ L),
          (∑ v : Fin L → Fin r, c v * digitPhaseProd b L (fun j => if hj : j < L then ((v ⟨j, hj⟩ : ℕ) : ℝ) / (r : ℝ) else 0) n) *
            SpecB7LargeBase.e (-((n : ℝ) * (h : ℝ) / ((b ^ L : ℕ) : ℝ))) :=
      Finset.sum_congr rfl fun n hn => by rw [hF_expand n (Finset.mem_range.mp hn)]
    rw [hrew]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]; ring
  calc ∑ h ∈ Finset.range (b ^ L), ‖dft (b ^ L) F h‖
      ≤ ∑ h ∈ Finset.range (b ^ L), ∑ v : Fin L → Fin r,
          ‖c v‖ * ‖dft (b ^ L)
            (digitPhaseProd b L (fun j => if hj : j < L then ((v ⟨j, hj⟩ : ℕ) : ℝ) / (r : ℝ) else 0)) h‖ := by
        refine Finset.sum_le_sum fun h _ => ?_
        rw [hdft_lin h]
        refine (norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum fun v _ => by rw [norm_mul]
    _ = ∑ v : Fin L → Fin r, ‖c v‖ *
          ∑ h ∈ Finset.range (b ^ L), ‖dft (b ^ L)
            (digitPhaseProd b L (fun j => if hj : j < L then ((v ⟨j, hj⟩ : ℕ) : ℝ) / (r : ℝ) else 0)) h‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum]
    _ ≤ ∑ v : Fin L → Fin r, ‖c v‖ * (Mp b 1) ^ L := by
        refine Finset.sum_le_sum fun v _ => ?_
        have h1 := digitPhaseProd_dft_lp_le b hb 1 (Mp b 1) (by norm_num) hMp1_nn hMp1_le L
          (fun j => if hj : j < L then ((v ⟨j, hj⟩ : ℕ) : ℝ) / (r : ℝ) else 0)
        simp only [Real.rpow_one] at h1
        exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = (∑ v : Fin L → Fin r, ‖c v‖) * (Mp b 1) ^ L := by rw [← Finset.sum_mul]
    _ ≤ (Real.sqrt (r : ℝ)) ^ L * (Mp b 1) ^ L :=
        mul_le_mul_of_nonneg_right hc_l1 (pow_nonneg hMp1_nn L)
    _ = (Real.sqrt (r : ℝ) * Mp b 1) ^ L := (mul_pow _ _ L).symm

/-! ### 2. Unified High-Frequency Power-Saving Engine (`L^{2-λ}` → `O(N^{1 - c})`) -/

/-- Unified high-frequency power-saving bound from `RedM.WeilKloosterman` alone:
If `c_N` has `L^{2-λ}` moment `≤ C_lp * P^(λ * (δ_int/4) - η)` with `N ≤ P ≤ C_P * N`,
then the high-height Fourier part `F_high(N)` obeys an unconditional power saving
`∑_{q ≤ N^θ} maxAPMod N q (sumAP (stdWeightVal f) F_high) ≤ C * N^(1 - c)`. -/
theorem high_freq_power_saving_from_lp
    {δ_int K_int C_P C_lp lam η θ σ : ℝ}
    (hδ : 0 < δ_int) (hK : 0 < K_int) (hCP : 1 ≤ C_P) (hClp : 0 < C_lp)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 4) (hη : 0 < η)
    (hSplit : ∀ (f : ArithWeight) (N P : ℕ) (c : ℕ → ℂ) (τ : ℝ),
        2 ≤ N → N ≤ P → (P : ℝ) ≤ C_P * (N : ℝ) →
        let H_high : Finset ℕ := (Finset.range P).filter
          (fun (h : ℕ) => heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ))
        let H_big : Finset ℕ := H_high.filter (fun (h : ℕ) => τ ≤ ‖c h‖)
        let H_small : Finset ℕ := H_high.filter (fun (h : ℕ) => ‖c h‖ < τ)
        let F_high : ℕ → ℂ := fun n => ∑ h ∈ H_high, c h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
        ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
          maxAPMod N q (sumAP (stdWeightVal f) F_high) ≤
        (∑ h ∈ H_big, ‖c h‖) * (K_int * (N : ℝ) ^ (1 - δ_int)) +
        2 * (1 + Real.log (N : ℝ)) ^ 3 * Real.sqrt ((N : ℝ) * (P : ℝ)) *
          Real.sqrt (∑ h ∈ H_small, ‖c h‖ ^ 2))
    (f : ArithWeight) (P : ℕ → ℕ) (c : ℕ → ℕ → ℂ)
    (hP_ge : ∀ N, 2 ≤ N → N ≤ P N)
    (hP_le : ∀ N, 2 ≤ N → (P N : ℝ) ≤ C_P * (N : ℝ))
    (hLp : ∀ N, 2 ≤ N →
      ∑ h ∈ Finset.range (P N), ‖c N h‖ ^ (2 - lam) ≤
        C_lp * (P N : ℝ) ^ (lam * (δ_int / 4) - η)) :
    ∃ (c_save : ℝ), 0 < c_save ∧ ∃ (C : ℝ), 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      let H_high : Finset ℕ := (Finset.range (P N)).filter
        (fun (h : ℕ) => heightAtLeast (P N : ℝ) ((h : ℝ) / (P N : ℝ)) ((P N : ℝ) ^ σ))
      let F_high : ℕ → ℂ := fun n =>
        ∑ h ∈ H_high, c N h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P N : ℝ))
      ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
        maxAPMod N q (sumAP (stdWeightVal f) F_high) ≤ C * (N : ℝ) ^ (1 - c_save) := by
  set c_small : ℝ := (lam * δ_int / 8 + η / 2) / 2
  have hc_small_pos : 0 < c_small := by positivity
  set c_save : ℝ := min (δ_int / 2) c_small
  have hc_save_pos : 0 < c_save := lt_min (by positivity) hc_small_pos
  set C₁ : ℝ := C_lp * C_P ^ (δ_int / 2) * K_int
  set C₂ : ℝ := 2 * (1 + 1 / (c_small / 3)) ^ 3 * Real.sqrt C_P * Real.sqrt C_lp
  set C : ℝ := C₁ + C₂
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  have hC_pos : 0 < C := by positivity
  refine ⟨c_save, hc_save_pos, C, hC_pos, ?_⟩
  intro N hN H_high F_high
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hPN_ge : (N : ℝ) ≤ (P N : ℝ) := by exact_mod_cast hP_ge N hN
  have hP1 : (1 : ℝ) ≤ (P N : ℝ) := hN1.trans hPN_ge
  have hPpos : (0 : ℝ) < (P N : ℝ) := by positivity
  set τ : ℝ := (P N : ℝ) ^ (-(δ_int / 2))
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hPpos _
  have hBase := hSplit f N (P N) (c N) τ hN (hP_ge N hN) (hP_le N hN)
  dsimp only at hBase
  set H_big := H_high.filter (fun (h : ℕ) => τ ≤ ‖c N h‖)
  set H_small := H_high.filter (fun (h : ℕ) => ‖c N h‖ < τ)
  -- Bound H_big: ∑_{H_big} ‖c h‖ ≤ τ^(lam - 1) * ∑_{range P} ‖c h‖^(2 - lam)
  have hbig_sum : ∑ h ∈ H_big, ‖c N h‖ ≤ C_lp * (P N : ℝ) ^ (δ_int / 2) := by
    have hpt : ∀ h ∈ H_big, ‖c N h‖ ≤ τ ^ (lam - 1) * ‖c N h‖ ^ (2 - lam) := by
      intro h hh
      have hge : τ ≤ ‖c N h‖ := (Finset.mem_filter.mp hh).2
      have hpos : 0 < ‖c N h‖ := lt_of_lt_of_le hτ_pos hge
      have h1 : ‖c N h‖ ^ (lam - 1) ≤ τ ^ (lam - 1) :=
        Real.rpow_le_rpow_of_nonpos hτ_pos hge (by linarith)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le (2 - lam))
      have hprod : ‖c N h‖ ^ (lam - 1) * ‖c N h‖ ^ (2 - lam) = ‖c N h‖ := by
        rw [← Real.rpow_add hpos]; ring_nf; exact Real.rpow_one _
      linarith
    have hsub : H_big ⊆ Finset.range (P N) :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hτpow : τ ^ (lam - 1) = (P N : ℝ) ^ ((1 - lam) * (δ_int / 2)) := by
      dsimp only [τ]; rw [← Real.rpow_mul hPpos.le]; congr 1; ring
    calc ∑ h ∈ H_big, ‖c N h‖
        ≤ ∑ h ∈ H_big, τ ^ (lam - 1) * ‖c N h‖ ^ (2 - lam) := Finset.sum_le_sum hpt
      _ = τ ^ (lam - 1) * ∑ h ∈ H_big, ‖c N h‖ ^ (2 - lam) := by rw [← Finset.mul_sum]
      _ ≤ τ ^ (lam - 1) * ∑ h ∈ Finset.range (P N), ‖c N h‖ ^ (2 - lam) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg hτ_pos.le _)
      _ ≤ τ ^ (lam - 1) * (C_lp * (P N : ℝ) ^ (lam * (δ_int / 4) - η)) :=
          mul_le_mul_of_nonneg_left (hLp N hN) (Real.rpow_nonneg hτ_pos.le _)
      _ = C_lp * ((P N : ℝ) ^ ((1 - lam) * (δ_int / 2)) * (P N : ℝ) ^ (lam * (δ_int / 4) - η)) := by
          rw [hτpow]; ring
      _ = C_lp * (P N : ℝ) ^ ((1 - lam) * (δ_int / 2) + (lam * (δ_int / 4) - η)) := by
          rw [← Real.rpow_add hPpos]
      _ ≤ C_lp * (P N : ℝ) ^ (δ_int / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hClp.le
          exact Real.rpow_le_rpow_of_exponent_le hP1 (by nlinarith)
  have hterm1 : (∑ h ∈ H_big, ‖c N h‖) * (K_int * (N : ℝ) ^ (1 - δ_int)) ≤
      C₁ * (N : ℝ) ^ (1 - δ_int / 2) := by
    have hPpow : (P N : ℝ) ^ (δ_int / 2) ≤ C_P ^ (δ_int / 2) * (N : ℝ) ^ (δ_int / 2) := by
      calc (P N : ℝ) ^ (δ_int / 2) ≤ (C_P * (N : ℝ)) ^ (δ_int / 2) :=
            Real.rpow_le_rpow hPpos.le (hP_le N hN) (by positivity)
        _ = C_P ^ (δ_int / 2) * (N : ℝ) ^ (δ_int / 2) :=
            Real.mul_rpow (by linarith) hNpos.le
    have hNcomb : (N : ℝ) ^ (δ_int / 2) * (N : ℝ) ^ (1 - δ_int) = (N : ℝ) ^ (1 - δ_int / 2) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    calc (∑ h ∈ H_big, ‖c N h‖) * (K_int * (N : ℝ) ^ (1 - δ_int))
        ≤ (C_lp * (P N : ℝ) ^ (δ_int / 2)) * (K_int * (N : ℝ) ^ (1 - δ_int)) :=
          mul_le_mul_of_nonneg_right hbig_sum (by positivity)
      _ ≤ (C_lp * (C_P ^ (δ_int / 2) * (N : ℝ) ^ (δ_int / 2))) * (K_int * (N : ℝ) ^ (1 - δ_int)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPpow hClp.le) (by positivity)
      _ = C₁ * ((N : ℝ) ^ (δ_int / 2) * (N : ℝ) ^ (1 - δ_int)) := by dsimp only [C₁]; ring
      _ = C₁ * (N : ℝ) ^ (1 - δ_int / 2) := by rw [hNcomb]
  -- Bound H_small: ∑_{H_small} ‖c h‖^2 ≤ τ^lam * ∑_{range P} ‖c h‖^(2 - lam)
  have hsmall_sum : ∑ h ∈ H_small, ‖c N h‖ ^ 2 ≤
      C_lp * (P N : ℝ) ^ (-(lam * δ_int / 4 + η)) := by
    have hpt : ∀ h ∈ H_small, ‖c N h‖ ^ 2 ≤ τ ^ lam * ‖c N h‖ ^ (2 - lam) := by
      intro h hh
      have hlt : ‖c N h‖ < τ := (Finset.mem_filter.mp hh).2
      by_cases h0 : ‖c N h‖ = 0
      · rw [h0]; simp; positivity
      · have hpos : 0 < ‖c N h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have h1 : ‖c N h‖ ^ lam ≤ τ ^ lam := Real.rpow_le_rpow hpos.le hlt.le hlam0.le
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le (2 - lam))
        have hprod : ‖c N h‖ ^ lam * ‖c N h‖ ^ (2 - lam) = ‖c N h‖ ^ 2 := by
          rw [← Real.rpow_add hpos]; ring_nf; exact Real.rpow_two _
        linarith
    have hsub : H_small ⊆ Finset.range (P N) :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hτpow : τ ^ lam = (P N : ℝ) ^ (-(lam * (δ_int / 2))) := by
      dsimp only [τ]; rw [← Real.rpow_mul hPpos.le]; congr 1; ring
    calc ∑ h ∈ H_small, ‖c N h‖ ^ 2
        ≤ ∑ h ∈ H_small, τ ^ lam * ‖c N h‖ ^ (2 - lam) := Finset.sum_le_sum hpt
      _ = τ ^ lam * ∑ h ∈ H_small, ‖c N h‖ ^ (2 - lam) := by rw [← Finset.mul_sum]
      _ ≤ τ ^ lam * ∑ h ∈ Finset.range (P N), ‖c N h‖ ^ (2 - lam) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg hτ_pos.le _)
      _ ≤ τ ^ lam * (C_lp * (P N : ℝ) ^ (lam * (δ_int / 4) - η)) :=
          mul_le_mul_of_nonneg_left (hLp N hN) (Real.rpow_nonneg hτ_pos.le _)
      _ = C_lp * ((P N : ℝ) ^ (-(lam * (δ_int / 2))) * (P N : ℝ) ^ (lam * (δ_int / 4) - η)) := by
          rw [hτpow]; ring
      _ = C_lp * (P N : ℝ) ^ (-(lam * δ_int / 4 + η)) := by
          rw [← Real.rpow_add hPpos]; congr 2; ring
  have hterm2 : 2 * (1 + Real.log (N : ℝ)) ^ 3 * Real.sqrt ((N : ℝ) * (P N : ℝ)) *
        Real.sqrt (∑ h ∈ H_small, ‖c N h‖ ^ 2) ≤ C₂ * (N : ℝ) ^ (1 - c_small) := by
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hlog3 : (1 + Real.log (N : ℝ)) ^ 3 ≤ (1 + 1 / (c_small / 3)) ^ 3 * (N : ℝ) ^ c_small := by
      have h1 := DigitSums.H1.MiddleBlock.one_add_log_le (N : ℝ) (c_small / 3) hN1 (by positivity)
      have h2 := pow_le_pow_left₀ (by linarith) h1 3
      have h3 : ((N : ℝ) ^ (c_small / 3)) ^ 3 = (N : ℝ) ^ c_small := by
        rw [← Real.rpow_mul_natCast hNpos.le]; congr 1; push_cast; ring
      rwa [mul_pow, h3] at h2
    have hsqrtNP : Real.sqrt ((N : ℝ) * (P N : ℝ)) ≤ Real.sqrt C_P * (N : ℝ) := by
      calc Real.sqrt ((N : ℝ) * (P N : ℝ))
          ≤ Real.sqrt ((N : ℝ) * (C_P * (N : ℝ))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hP_le N hN) hNpos.le)
        _ = Real.sqrt (C_P * (N : ℝ) ^ 2) := by congr 1; ring
        _ = Real.sqrt C_P * Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_mul (by linarith) _
        _ = Real.sqrt C_P * (N : ℝ) := by rw [Real.sqrt_sq hNpos.le]
    have hsqrt_small : Real.sqrt (∑ h ∈ H_small, ‖c N h‖ ^ 2) ≤
        Real.sqrt C_lp * (N : ℝ) ^ (-(2 * c_small)) := by
      have hP_to_N : (P N : ℝ) ^ (-(lam * δ_int / 4 + η)) ≤ (N : ℝ) ^ (-(lam * δ_int / 4 + η)) :=
        Real.rpow_le_rpow_of_nonpos hNpos hPN_ge (neg_nonpos.mpr (by positivity))
      have hsqrt_pow : Real.sqrt ((N : ℝ) ^ (-(lam * δ_int / 4 + η))) = (N : ℝ) ^ (-(2 * c_small)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
        congr 1; dsimp only [c_small]; ring
      calc Real.sqrt (∑ h ∈ H_small, ‖c N h‖ ^ 2)
          ≤ Real.sqrt (C_lp * (N : ℝ) ^ (-(lam * δ_int / 4 + η))) :=
            Real.sqrt_le_sqrt (hsmall_sum.trans (mul_le_mul_of_nonneg_left hP_to_N hClp.le))
        _ = Real.sqrt C_lp * Real.sqrt ((N : ℝ) ^ (-(lam * δ_int / 4 + η))) := Real.sqrt_mul hClp.le _
        _ = Real.sqrt C_lp * (N : ℝ) ^ (-(2 * c_small)) := by rw [hsqrt_pow]
    have hNpow : (N : ℝ) ^ c_small * (N : ℝ) * (N : ℝ) ^ (-(2 * c_small)) = (N : ℝ) ^ (1 - c_small) := by
      calc (N : ℝ) ^ c_small * (N : ℝ) * (N : ℝ) ^ (-(2 * c_small))
          = (N : ℝ) ^ c_small * (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(2 * c_small)) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (c_small + 1) * (N : ℝ) ^ (-(2 * c_small)) := by rw [← Real.rpow_add hNpos]
        _ = (N : ℝ) ^ (c_small + 1 + -(2 * c_small)) := by rw [← Real.rpow_add hNpos]
        _ = (N : ℝ) ^ (1 - c_small) := by congr 1; ring
    calc 2 * (1 + Real.log (N : ℝ)) ^ 3 * Real.sqrt ((N : ℝ) * (P N : ℝ)) *
            Real.sqrt (∑ h ∈ H_small, ‖c N h‖ ^ 2)
        ≤ 2 * ((1 + 1 / (c_small / 3)) ^ 3 * (N : ℝ) ^ c_small) * (Real.sqrt C_P * (N : ℝ)) *
            (Real.sqrt C_lp * (N : ℝ) ^ (-(2 * c_small))) := by
          have h12 : 2 * (1 + Real.log (N : ℝ)) ^ 3 * Real.sqrt ((N : ℝ) * (P N : ℝ)) ≤
              2 * ((1 + 1 / (c_small / 3)) ^ 3 * (N : ℝ) ^ c_small) * (Real.sqrt C_P * (N : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlog3 (by norm_num)) hsqrtNP
              (Real.sqrt_nonneg _) (by positivity)
          exact mul_le_mul h12 hsqrt_small (Real.sqrt_nonneg _) (by positivity)
      _ = C₂ * ((N : ℝ) ^ c_small * (N : ℝ) * (N : ℝ) ^ (-(2 * c_small))) := by dsimp only [C₂]; ring
      _ = C₂ * (N : ℝ) ^ (1 - c_small) := by rw [hNpow]
  have hcomb := combine_power_savings hC₁_pos.le hC₂_pos.le hN (c₁ := δ_int / 2) (c₂ := c_small)
  linarith

/-! ### 3. Spec 6 (`cor:large-base-full`(a)): Large-Base Full Sum of Digits -/

/-- **Spec 6 High-Frequency Discharge (PROVED from `RedM.WeilKloosterman` ALONE)**:
For any `θ ∈ (1/3, 4/9)` and `σ₀ ∈ (0, 1/2)`, there exists a uniform `δ₀(θ, σ₀) > 0`
(independent of the base `b`) such that for every `b ≥ 2` with `exp(C*(b) / δ₀) < b`,
every `f ∈ {Λ, μ, λ}`, and every `α : ℝ`, the high-height Fourier component
`F_high` of `e(α s_b(n))` on `H_high(b^L, (b^L)^{σ₀})` satisfies an unconditional
power saving `O(N^{1 - c})`. -/
theorem spec6_high_freq_of_weil
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (θ σ₀ : ℝ) (hθ : 1 / 3 < θ ∧ θ < 4 / 9) (hσ₀ : 0 < σ₀ ∧ σ₀ < 1 / 2) :
    ∃ (δ₀ : ℝ), 0 < δ₀ ∧
      ∀ (f : ArithWeight) (b : ℕ) (hb : 2 ≤ b),
        Real.exp (Cstar b / δ₀) < (b : ℝ) →
        ∀ (α : ℝ),
          ∃ (c : ℝ), 0 < c ∧ ∃ (C : ℝ), 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
            let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
            let P := b ^ L
            let H_high : Finset ℕ := (Finset.range P).filter
              (fun (h : ℕ) => heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
            let F_high : ℕ → ℂ := fun n =>
              ∑ h ∈ H_high, dft P (fun m => SpecB7LargeBase.e (α * (digitSum b m : ℝ))) h *
                SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
            ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
              maxAPMod N q (sumAP (stdWeightVal f) F_high) ≤ C * (N : ℝ) ^ (1 - c) := by
  rcases dft_high_freq_ap_bound hW θ σ₀ (by linarith) hθ.2 hσ₀.1 hσ₀.2 with
    ⟨δ_int, hδ_int_pos, hSplitAll⟩
  refine ⟨δ_int / 4, by positivity, ?_⟩
  intro f b hb hbig α
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hCstar_lt : Cstar b / Real.log (b : ℝ) < δ_int / 4 := by
    have h1 : Cstar b / (δ_int / 4) < Real.log (b : ℝ) := by
      rwa [lt_log_iff_exp_lt hb_pos]
    rw [div_lt_iff₀ hlogb_pos]
    have h2 := (div_lt_iff₀ (by positivity : 0 < δ_int / 4)).mp h1
    linarith
  rcases chernoff_M_two_sub_lambda hb hCstar_lt with ⟨lam, hlam0, hlam1, η, hη, hMp⟩
  rcases hSplitAll (b : ℝ) (by exact_mod_cast (by omega : 1 ≤ b)) with ⟨K_int, hK_int_pos, hSplit⟩
  let P : ℕ → ℕ := fun N => b ^ (Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)))
  let c : ℕ → ℕ → ℂ := fun N h => dft (P N) (fun m => SpecB7LargeBase.e (α * (digitSum b m : ℝ))) h
  have hP_ge : ∀ N, 2 ≤ N → N ≤ P N := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hL : Real.log (N : ℝ) / Real.log (b : ℝ) ≤ (Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)) : ℝ) :=
      Nat.le_ceil _
    have h1 : Real.log (N : ℝ) ≤ (Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)) : ℝ) * Real.log (b : ℝ) :=
      (div_le_iff₀ hlogb_pos).mp hL
    have h2 : (N : ℝ) ≤ (P N : ℝ) := by
      dsimp only [P]
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hb_pos]
      calc (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log hNpos).symm
        _ ≤ Real.exp (Real.log (b : ℝ) * (Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)) : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
    exact_mod_cast h2
  have hP_le : ∀ N, 2 ≤ N → (P N : ℝ) ≤ (b : ℝ) * (N : ℝ) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hL_lt : (Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)) : ℝ) <
        Real.log (N : ℝ) / Real.log (b : ℝ) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hN1) hlogb_pos.le)
    have h1 : (Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)) : ℝ) * Real.log (b : ℝ) ≤
        Real.log (N : ℝ) + Real.log (b : ℝ) := by
      have := mul_lt_mul_of_pos_right hL_lt hlogb_pos
      have hdiv : (Real.log (N : ℝ) / Real.log (b : ℝ) + 1) * Real.log (b : ℝ) =
          Real.log (N : ℝ) + Real.log (b : ℝ) := by field_simp
      linarith
    dsimp only [P]
    rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hb_pos]
    calc Real.exp (Real.log (b : ℝ) * (Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)) : ℝ))
        ≤ Real.exp (Real.log (N : ℝ) + Real.log (b : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log (N : ℝ)) * Real.exp (Real.log (b : ℝ)) := Real.exp_add _ _
      _ = (b : ℝ) * (N : ℝ) := by rw [Real.exp_log hNpos, Real.exp_log hb_pos]; ring
  have hLp : ∀ N, 2 ≤ N →
      ∑ h ∈ Finset.range (P N), ‖c N h‖ ^ (2 - lam) ≤
        1 * (P N : ℝ) ^ (lam * (δ_int / 4) - η) := by
    intro N _
    set L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
    have h1 := digitSum_dft_lp_le b hb L α (2 - lam) ((b : ℝ) ^ (lam * (δ_int / 4) - η))
      (by linarith) (Real.rpow_nonneg hb_pos.le _) hMp
    have hpow : ((b : ℝ) ^ (lam * (δ_int / 4) - η)) ^ L = (P N : ℝ) ^ (lam * (δ_int / 4) - η) := by
      dsimp only [P]
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le,
        ← Real.rpow_mul hb_pos.le, mul_comm]
    rw [one_mul, ← hpow]
    exact h1
  exact high_freq_power_saving_from_lp hδ_int_pos hK_int_pos (by exact_mod_cast (by omega : 1 ≤ b))
    zero_lt_one hlam0 hlam1 hη hSplit f P c hP_ge hP_le hLp

/-- **Atomic Paper 1 Residual for Spec 6 (`prop:high-full` low-height sum for `e(α s_b(n))`)**:
Power-saving AP bound for the low-height Fourier component `H_low(b^L, (b^L)^{σ₀})` of
`e(α s_b(n))` when `(b - 1) α ∉ ℤ`. -/
def Hyp_LowHeight_SumOfDigits (θ σ₀ : ℝ) : Prop :=
  ∀ (f : ArithWeight) (b : ℕ), 2 ≤ b → ∀ (α : ℝ),
    (∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n) →
    ∃ (c : ℝ), 0 < c ∧ ∃ (C : ℝ), 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
      let P := b ^ L
      let H_low : Finset ℕ := (Finset.range P).filter
        (fun (h : ℕ) => ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
      let F_low : ℕ → ℂ := fun n =>
        ∑ h ∈ H_low, dft P (fun m => SpecB7LargeBase.e (α * (digitSum b m : ℝ))) h *
          SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
      ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
        maxAPMod N q (sumAP (stdWeightVal f) F_low) ≤ C * (N : ℝ) ^ (1 - c)

/-- Single-point boundary bound: if `F_bd n = if n = P then z else 0` with `‖z‖ ≤ 2`,
and `Q ⊆ Icc 1 ⌊N^θ⌋₊` with `θ < 4/9`, then
`∑ q ∈ Q, maxAPMod N q (sumAP (stdWeightVal f) F_bd) ≤ 10 * N^(1 - 1/4)`. -/
lemma sum_maxAPMod_boundary_point (f : ArithWeight) {N P : ℕ} {θ : ℝ} {z : ℂ}
    (hN : 2 ≤ N) (hθ : θ < 4 / 9) (hz : ‖z‖ ≤ 2)
    (Q : Finset ℕ) (hQ : Q ⊆ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))) :
    ∑ q ∈ Q, maxAPMod N q (sumAP (stdWeightVal f) (fun n => if n = P then z else 0)) ≤
      10 * (N : ℝ) ^ (1 - (1 / 4 : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hpt : ∀ q ∈ Q,
      maxAPMod N q (sumAP (stdWeightVal f) (fun n => if n = P then z else 0)) ≤
        2 * (1 + Real.log (N : ℝ)) := by
    intro q _
    unfold maxAPMod
    rw [Finset.fold_max_le]
    refine ⟨by linarith, fun y hy => ?_⟩
    rw [Finset.fold_max_le]
    refine ⟨by linarith, fun a _ => ?_⟩
    unfold sumAP
    have h1 : ‖∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q),
        (stdWeightVal f m : ℂ) * (if m = P then z else 0)‖ ≤
        ∑ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q),
          if m = P then 2 * (1 + Real.log (N : ℝ)) else 0 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      by_cases hmP : m = P
      · rw [if_pos hmP, if_pos hmP, norm_mul]
        have hmN : m ≤ N := le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
          (Finset.mem_Icc.mp hy).2
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
        have hw := norm_stdWeightVal_le f hm1 hmN
        have h2 := mul_le_mul hw hz (norm_nonneg _) (by linarith)
        linarith
      · rw [if_neg hmP, if_neg hmP]; simp
    refine h1.trans ?_
    rw [Finset.sum_ite_eq']
    split_ifs <;> linarith
  have hcard : (Q.card : ℝ) ≤ (N : ℝ) ^ θ := by
    have h1 : Q.card ≤ Nat.floor ((N : ℝ) ^ θ) := by
      calc Q.card ≤ (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).card := Finset.card_le_card hQ
        _ = Nat.floor ((N : ℝ) ^ θ) := by simp
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.rpow_nonneg hNpos.le _))
  have hlog : 1 + Real.log (N : ℝ) ≤ 5 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h := DigitSums.H1.MiddleBlock.one_add_log_le (N : ℝ) (1 / 4) hN1 (by norm_num)
    have : (1 + 1 / (1 / 4 : ℝ)) = 5 := by norm_num
    rwa [this] at h
  have hpow : (N : ℝ) ^ θ * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 - (1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  calc ∑ q ∈ Q, maxAPMod N q (sumAP (stdWeightVal f) (fun n => if n = P then z else 0))
      ≤ ∑ _q ∈ Q, (2 * (1 + Real.log (N : ℝ))) := Finset.sum_le_sum hpt
    _ = (Q.card : ℝ) * (2 * (1 + Real.log (N : ℝ))) := by simp [Finset.sum_const]
    _ ≤ (N : ℝ) ^ θ * (2 * (5 * (N : ℝ) ^ (1 / 4 : ℝ))) :=
        mul_le_mul hcard (by linarith) (by linarith) (Real.rpow_nonneg hNpos.le _)
    _ = 10 * ((N : ℝ) ^ θ * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ ≤ 10 * (N : ℝ) ^ (1 - (1 / 4 : ℝ)) := by linarith

/-- Triangle inequality for `maxAPMod` with `sumAP` under `F = F₁ + F₂ + F₃` on `Icc 1 N`. -/
lemma maxAPMod_sumAP_tri3 (w : ℕ → ℝ) (F F₁ F₂ F₃ : ℕ → ℂ) (N q : ℕ)
    (hEq : ∀ n ∈ Finset.Icc 1 N, F n = F₁ n + F₂ n + F₃ n) :
    maxAPMod N q (sumAP w F) ≤
      maxAPMod N q (sumAP w F₁) + maxAPMod N q (sumAP w F₂) + maxAPMod N q (sumAP w F₃) := by
  have hnn1 : 0 ≤ maxAPMod N q (sumAP w F₁) := maxAPMod_nonneg N q _
  have hnn2 : 0 ≤ maxAPMod N q (sumAP w F₂) := maxAPMod_nonneg N q _
  have hnn3 : 0 ≤ maxAPMod N q (sumAP w F₃) := maxAPMod_nonneg N q _
  have hle_pt : ∀ G : ℕ → ℂ, ∀ y ∈ Finset.Icc 1 N, ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ‖sumAP w G y q a‖ ≤ maxAPMod N q (sumAP w G) := fun G _ hy _ ha =>
    norm_le_maxAPMod (sumAP w G) hy ha
  unfold maxAPMod
  rw [Finset.fold_max_le]
  refine ⟨add_nonneg (add_nonneg hnn1 hnn2) hnn3, fun y hy => ?_⟩
  rw [Finset.fold_max_le]
  refine ⟨add_nonneg (add_nonneg hnn1 hnn2) hnn3, fun a ha => ?_⟩
  have hsum : sumAP w F y q a = sumAP w F₁ y q a + sumAP w F₂ y q a + sumAP w F₃ y q a := by
    unfold sumAP
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmN : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,
       le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 (Finset.mem_Icc.mp hy).2⟩
    rw [hEq m hmN]; ring
  rw [hsum]
  calc ‖sumAP w F₁ y q a + sumAP w F₂ y q a + sumAP w F₃ y q a‖
      ≤ ‖sumAP w F₁ y q a + sumAP w F₂ y q a‖ + ‖sumAP w F₃ y q a‖ := norm_add_le _ _
    _ ≤ ‖sumAP w F₁ y q a‖ + ‖sumAP w F₂ y q a‖ + ‖sumAP w F₃ y q a‖ := by
        linarith [norm_add_le (sumAP w F₁ y q a) (sumAP w F₂ y q a)]
    _ ≤ maxAPMod N q (sumAP w F₁) + maxAPMod N q (sumAP w F₂) + maxAPMod N q (sumAP w F₃) := by
        linarith [hle_pt F₁ y hy a ha, hle_pt F₂ y hy a ha, hle_pt F₃ y hy a ha]

/-- Triangle inequality for `maxAPMod` with `deltaAP` under `F = F₁ + F₂ + F₃ + F₄` on `Icc 1 N`. -/
lemma maxAPMod_deltaAP_tri4 (w : ℕ → ℝ) (F F₁ F₂ F₃ F₄ : ℕ → ℂ) (N q : ℕ)
    (hEq : ∀ n ∈ Finset.Icc 1 N, F n = F₁ n + F₂ n + F₃ n + F₄ n) :
    maxAPMod N q (deltaAP w F) ≤
      maxAPMod N q (deltaAP w F₁) + maxAPMod N q (deltaAP w F₂) +
      maxAPMod N q (deltaAP w F₃) + maxAPMod N q (deltaAP w F₄) := by
  have hnn1 : 0 ≤ maxAPMod N q (deltaAP w F₁) := maxAPMod_nonneg N q _
  have hnn2 : 0 ≤ maxAPMod N q (deltaAP w F₂) := maxAPMod_nonneg N q _
  have hnn3 : 0 ≤ maxAPMod N q (deltaAP w F₃) := maxAPMod_nonneg N q _
  have hnn4 : 0 ≤ maxAPMod N q (deltaAP w F₄) := maxAPMod_nonneg N q _
  have hle_pt : ∀ G : ℕ → ℂ, ∀ y ∈ Finset.Icc 1 N, ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      ‖deltaAP w G y q a‖ ≤ maxAPMod N q (deltaAP w G) := fun G _ hy _ ha =>
    norm_le_maxAPMod (deltaAP w G) hy ha
  unfold maxAPMod
  rw [Finset.fold_max_le]
  refine ⟨add_nonneg (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4, fun y hy => ?_⟩
  rw [Finset.fold_max_le]
  refine ⟨add_nonneg (add_nonneg (add_nonneg hnn1 hnn2) hnn3) hnn4, fun a ha => ?_⟩
  have hsum : deltaAP w F y q a =
      deltaAP w F₁ y q a + deltaAP w F₂ y q a + deltaAP w F₃ y q a + deltaAP w F₄ y q a := by
    unfold deltaAP
    have h1 : ∀ (S : Finset ℕ), (∀ m ∈ S, m ∈ Finset.Icc 1 N) →
        ∑ m ∈ S, (w m : ℂ) * F m =
        (∑ m ∈ S, (w m : ℂ) * F₁ m) + (∑ m ∈ S, (w m : ℂ) * F₂ m) +
        (∑ m ∈ S, (w m : ℂ) * F₃ m) + (∑ m ∈ S, (w m : ℂ) * F₄ m) := by
      intro S hS
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => by rw [hEq m (hS m hm)]; ring
    have hS1 : ∀ m ∈ (Finset.Icc 1 y).filter (fun m => m % q = a % q), m ∈ Finset.Icc 1 N :=
      fun m hm => Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,
         le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 (Finset.mem_Icc.mp hy).2⟩
    have hS2 : ∀ m ∈ (Finset.Icc 1 y).filter (fun m => Nat.Coprime m q), m ∈ Finset.Icc 1 N :=
      fun m hm => Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,
         le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2 (Finset.mem_Icc.mp hy).2⟩
    rw [h1 _ hS1, h1 _ hS2]; ring
  rw [hsum]
  calc ‖deltaAP w F₁ y q a + deltaAP w F₂ y q a + deltaAP w F₃ y q a + deltaAP w F₄ y q a‖
      ≤ ‖deltaAP w F₁ y q a + deltaAP w F₂ y q a + deltaAP w F₃ y q a‖ + ‖deltaAP w F₄ y q a‖ :=
        norm_add_le _ _
    _ ≤ ‖deltaAP w F₁ y q a + deltaAP w F₂ y q a‖ + ‖deltaAP w F₃ y q a‖ + ‖deltaAP w F₄ y q a‖ := by
        linarith [norm_add_le (deltaAP w F₁ y q a + deltaAP w F₂ y q a) (deltaAP w F₃ y q a)]
    _ ≤ ‖deltaAP w F₁ y q a‖ + ‖deltaAP w F₂ y q a‖ + ‖deltaAP w F₃ y q a‖ + ‖deltaAP w F₄ y q a‖ := by
        linarith [norm_add_le (deltaAP w F₁ y q a) (deltaAP w F₂ y q a)]
    _ ≤ maxAPMod N q (deltaAP w F₁) + maxAPMod N q (deltaAP w F₂) +
        maxAPMod N q (deltaAP w F₃) + maxAPMod N q (deltaAP w F₄) := by
        linarith [hle_pt F₁ y hy a ha, hle_pt F₂ y hy a ha, hle_pt F₃ y hy a ha, hle_pt F₄ y hy a ha]

/-- Power saving implies arbitrary log-power saving for `N ≥ 2`. -/
lemma power_saving_le_log_power {c A₀ : ℝ} (hc : 0 < c) (hA₀ : 0 < A₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 2 ≤ N →
      (N : ℝ) ^ (1 - c) ≤ K * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by
  set K : ℝ := (A₀ / c) ^ A₀
  have hK : 0 < K := Real.rpow_pos_of_pos (div_pos hA₀ hc) _
  refine ⟨K, hK, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have h1 : (c / A₀) * Real.log (N : ℝ) ≤ (N : ℝ) ^ (c / A₀) := by
    rw [Real.rpow_def_of_pos hNpos]
    have hexp := Real.add_one_le_exp (Real.log (N : ℝ) * (c / A₀))
    linarith
  have h2 : Real.log (N : ℝ) ≤ (A₀ / c) * (N : ℝ) ^ (c / A₀) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (div_pos hA₀ hc).le
    have hcancel : (A₀ / c) * ((c / A₀) * Real.log (N : ℝ)) = Real.log (N : ℝ) := by
      field_simp
    linarith
  have h3 : (Real.log (N : ℝ)) ^ A₀ ≤ K * (N : ℝ) ^ c := by
    calc (Real.log (N : ℝ)) ^ A₀
        ≤ ((A₀ / c) * (N : ℝ) ^ (c / A₀)) ^ A₀ := Real.rpow_le_rpow hlog_pos.le h2 hA₀.le
      _ = K * ((N : ℝ) ^ (c / A₀)) ^ A₀ := Real.mul_rpow (div_pos hA₀ hc).le (Real.rpow_nonneg hNpos.le _)
      _ = K * (N : ℝ) ^ c := by
          rw [← Real.rpow_mul hNpos.le, div_mul_cancel₀ _ (ne_of_gt hA₀)]
  have hNsplit : (N : ℝ) ^ (1 - c) * (N : ℝ) ^ c = (N : ℝ) := by
    rw [← Real.rpow_add hNpos]; ring_nf; exact Real.rpow_one _
  have hlog_rpow_pos : 0 < (Real.log (N : ℝ)) ^ A₀ := Real.rpow_pos_of_pos hlog_pos _
  rw [Real.rpow_neg hlog_pos.le]
  calc (N : ℝ) ^ (1 - c)
      = (N : ℝ) ^ (1 - c) * ((Real.log (N : ℝ)) ^ A₀ * ((Real.log (N : ℝ)) ^ A₀)⁻¹) := by
        rw [mul_inv_cancel₀ (ne_of_gt hlog_rpow_pos), mul_one]
    _ = ((N : ℝ) ^ (1 - c) * (Real.log (N : ℝ)) ^ A₀) * ((Real.log (N : ℝ)) ^ A₀)⁻¹ := by ring
    _ ≤ ((N : ℝ) ^ (1 - c) * (K * (N : ℝ) ^ c)) * ((Real.log (N : ℝ)) ^ A₀)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hNpos.le _)) (by positivity)
    _ = K * ((N : ℝ) ^ (1 - c) * (N : ℝ) ^ c) * ((Real.log (N : ℝ)) ^ A₀)⁻¹ := by ring
    _ = K * (N : ℝ) * ((Real.log (N : ℝ)) ^ A₀)⁻¹ := by rw [hNsplit]

/-- **Spec 6 Full Assembly (`cor:large-base-full`(a))**:
From `RedM.WeilKloosterman` + `Hyp_LowHeight_SumOfDigits θ σ₀`, there exists a uniform
`δ₀(θ, σ₀) > 0` such that `Spec_cor_large_base_full_a` holds for all `b > exp(C*(b) / δ₀)`
and all `α` with `(b - 1) α ∉ ℤ`. -/
theorem spec6_of_weil_and_low_height
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (θ ε σ₀ : ℝ) (hθ : 1 / 3 < θ ∧ θ < 4 / 9)
    (hε : 0 < ε ∧ ε < min (4 / 9 - θ) (1 / 10))
    (hσ₀ : 0 < σ₀ ∧ σ₀ < 1 / 2)
    (hLow : Hyp_LowHeight_SumOfDigits θ σ₀) :
    ∃ (δ₀ : ℝ) (hδ₀ : 0 < δ₀), ∀ (f : ArithWeight) (b : ℕ) (hb : 2 ≤ b)
      (hbig : Real.exp (Cstar b / δ₀) < (b : ℝ))
      (α : ℝ) (hα : ∀ n : ℤ, ((b : ℝ) - 1) * α ≠ n),
      Spec_cor_large_base_full_a stdWeightVal f θ ε δ₀ α hθ hε hδ₀ b hb hbig hα := by
  rcases spec6_high_freq_of_weil hW θ σ₀ hθ hσ₀ with ⟨δ₀, hδ₀, hHigh⟩
  refine ⟨δ₀, hδ₀, fun f b hb hbig α hα => ?_⟩
  rcases hHigh f b hb hbig α with ⟨c₁, hc₁, C₁, hC₁, hB₁⟩
  rcases hLow f b hb α hα with ⟨c₂, hc₂, C₂, hC₂, hB₂⟩
  set c₁₂ := min c₁ c₂
  refine ⟨min c₁₂ (1 / 4), lt_min (lt_min hc₁ hc₂) (by norm_num), (C₁ + C₂) + 10, by positivity, ?_⟩
  intro N hN
  set L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
  set P := b ^ L
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hNP : N ≤ P := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have h1 : Real.log (N : ℝ) ≤ (L : ℝ) * Real.log (b : ℝ) :=
      (div_le_iff₀ hlogb_pos).mp (Nat.le_ceil _)
    have h2 : (N : ℝ) ≤ (P : ℝ) := by
      dsimp only [P]
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (b : ℝ))]
      calc (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log hNpos).symm
        _ ≤ Real.exp (Real.log (b : ℝ) * (L : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    exact_mod_cast h2
  set H_high : Finset ℕ := (Finset.range P).filter
    (fun (h : ℕ) => heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
  set H_low : Finset ℕ := (Finset.range P).filter
    (fun (h : ℕ) => ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
  let F : ℕ → ℂ := fun n => SpecB7LargeBase.e (α * (digitSum b n : ℝ))
  let F_high : ℕ → ℂ := fun n => ∑ h ∈ H_high, dft P F h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
  let F_low : ℕ → ℂ := fun n => ∑ h ∈ H_low, dft P F h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
  have hsplit : ∀ n < P, F n = F_high n + F_low n := by
    intro n hn
    rw [dft_inversion (Nat.one_le_pow _ _ (by omega) : 1 ≤ P) F hn]
    dsimp only [F_high, F_low, H_high, H_low]
    rw [← Finset.sum_union]
    · congr 1; ext h; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro h h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  let z_bd : ℂ := F P - (F_high P + F_low P)
  let F_bd : ℕ → ℂ := fun n => if n = P then z_bd else 0
  have hsplit_all : ∀ n ∈ Finset.Icc 1 N, F n = F_high n + F_low n + F_bd n := by
    intro n hn
    have hnle : n ≤ P := le_trans (Finset.mem_Icc.mp hn).2 hNP
    by_cases hlt : n < P
    · dsimp only [F_bd]; rw [if_neg (ne_of_lt hlt), add_zero]; exact hsplit n hlt
    · have heq : n = P := by omega
      subst heq; dsimp only [F_bd, z_bd]; rw [if_pos rfl]; ring
  have hbd_norm : ‖z_bd‖ ≤ 2 := by
    dsimp only [z_bd]
    have h0 : F_high P + F_low P = F 0 := by
      have hper : ∀ h : ℕ, SpecB7LargeBase.e ((h : ℝ) * (P : ℝ) / (P : ℝ)) =
          SpecB7LargeBase.e ((h : ℝ) * ((0 : ℕ) : ℝ) / (P : ℝ)) := by
        intro h
        have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        have h1 : (h : ℝ) * (P : ℝ) / (P : ℝ) = ((h : ℤ) : ℝ) := by field_simp; simp
        rw [h1, spec_e_int]; simp [SpecB7LargeBase.e]
      have h1 : F_high P = F_high 0 := Finset.sum_congr rfl fun h _ => by rw [hper h]
      have h2 : F_low P = F_low 0 := Finset.sum_congr rfl fun h _ => by rw [hper h]
      rw [h1, h2, ← hsplit 0 (by positivity)]
    rw [h0]
    refine (norm_sub_le _ _).trans ?_
    dsimp only [F]; rw [norm_spec_e, norm_spec_e]; norm_num
  have htri : ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)), maxAPMod N q (sumAP (stdWeightVal f) F) ≤
      (∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)), maxAPMod N q (sumAP (stdWeightVal f) F_high)) +
      (∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)), maxAPMod N q (sumAP (stdWeightVal f) F_low)) +
      (∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)), maxAPMod N q (sumAP (stdWeightVal f) F_bd)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q _ => maxAPMod_sumAP_tri3 _ F F_high F_low F_bd N q hsplit_all
  have h1 := hB₁ N hN
  have h2 := hB₂ N hN
  have h3 := sum_maxAPMod_boundary_point (P := P) f hN hθ.2 hbd_norm _ (Finset.Subset.refl _)
  have hc12 := combine_power_savings hC₁.le hC₂.le hN (c₁ := c₁) (c₂ := c₂)
  have hc123 := combine_power_savings (by positivity : (0 : ℝ) ≤ C₁ + C₂) (by norm_num : (0 : ℝ) ≤ 10)
    hN (c₁ := c₁₂) (c₂ := 1 / 4)
  linarith

/-! ### 4. Spec 2 (`cor:small-base-smooth-middle`(a), `F_{M,r₀}`): Shifted Block-Base Thue–Morse -/

lemma neg_one_pow_eq_spec_e (k : ℕ) :
    ((-1 : ℂ)) ^ k = SpecB7LargeBase.e ((1 / 2 : ℝ) * (k : ℝ)) := by
  unfold SpecB7LargeBase.e
  have h1 : (2 : ℂ) * Real.pi * Complex.I * (((1 / 2 : ℝ) * (k : ℝ) : ℝ) : ℂ) =
      (k : ℂ) * (Real.pi * Complex.I) := by push_cast; ring
  rw [h1, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-- **Spec 2 High-Frequency Discharge (PROVED from `RedM.WeilKloosterman` ALONE)**:
For any `θ ∈ (1/3, 4/9)` and `σ₂ ∈ (0, 1/2)`, there exists a uniform `δ₀(θ, σ₂) > 0`
(independent of `M, r₀`) such that for every `M ≥ 1`, `r₀ < M` with
`C*(2^M) / (M log 2) < δ₀`, and every `f ∈ {Λ, μ, λ}`, the high-height Fourier component
`F_high` of `shiftedBlockTM M r₀` on `H_high(2^{r₀} (2^M)^L, ...)` satisfies an unconditional
power saving `O(N^{1 - c})` over all moduli `q ≤ N^θ` (in particular all odd moduli). -/
theorem spec2_high_freq_of_weil
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (θ σ₂ : ℝ) (hθ : 1 / 3 < θ ∧ θ < 4 / 9) (hσ₂ : 0 < σ₂ ∧ σ₂ < 1 / 2) :
    ∃ (δ₀ : ℝ), 0 < δ₀ ∧
      ∀ (f : ArithWeight) (M r₀ : ℕ) (hM : 1 ≤ M) (hr₀ : r₀ < M),
        Cstar (2 ^ M) / ((M : ℝ) * Real.log 2) < δ₀ →
        ∃ (c : ℝ), 0 < c ∧ ∃ (C : ℝ), 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
          let B : ℕ := 2 ^ M
          let Q : ℕ := 2 ^ r₀
          let L := Nat.ceil (Real.log (N : ℝ) / Real.log (B : ℝ))
          let P := Q * B ^ L
          let H_high : Finset ℕ := (Finset.range P).filter
            (fun (h : ℕ) => heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₂))
          let F_high : ℕ → ℂ := fun n =>
            ∑ h ∈ H_high, dft P (shiftedBlockTM M r₀) h *
              SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
          ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
            maxAPMod N q (sumAP (stdWeightVal f) F_high) ≤ C * (N : ℝ) ^ (1 - c) := by
  rcases dft_high_freq_ap_bound hW θ σ₂ (by linarith) hθ.2 hσ₂.1 hσ₂.2 with
    ⟨δ_int, hδ_int_pos, hSplitAll⟩
  refine ⟨δ_int / 4, by positivity, ?_⟩
  intro f M r₀ hM hr₀ hCstar
  set B : ℕ := 2 ^ M
  set Q : ℕ := 2 ^ r₀
  have hB : 2 ≤ B := by
    have : 2 ^ 1 ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM
    simpa [B] using this
  have hQ_pos : 0 < Q := pow_pos (by norm_num) r₀
  have hB_gt1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := by positivity
  have hlogB : Real.log (B : ℝ) = (M : ℝ) * Real.log 2 := by
    dsimp only [B]; rw [Nat.cast_pow, Real.log_pow]; norm_num
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos hB_gt1
  have hCstar' : Cstar B / Real.log (B : ℝ) < δ_int / 4 := by rwa [hlogB]
  rcases chernoff_M_two_sub_lambda hB hCstar' with ⟨lam, hlam0, hlam1, η, hη, hMp⟩
  rcases hSplitAll ((Q * B : ℕ) : ℝ) (by exact_mod_cast (Nat.mul_pos hQ_pos (by omega : 0 < B))) with
    ⟨K_int, hK_int_pos, hSplit⟩
  let P : ℕ → ℕ := fun N => Q * B ^ (Nat.ceil (Real.log (N : ℝ) / Real.log (B : ℝ)))
  let c : ℕ → ℕ → ℂ := fun N h => dft (P N) (shiftedBlockTM M r₀) h
  have hP_ge : ∀ N, 2 ≤ N → N ≤ P N := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have h1 : Real.log (N : ℝ) ≤ (Nat.ceil (Real.log (N : ℝ) / Real.log (B : ℝ)) : ℝ) * Real.log (B : ℝ) :=
      (div_le_iff₀ hlogB_pos).mp (Nat.le_ceil _)
    have h2 : (N : ℝ) ≤ ((B ^ (Nat.ceil (Real.log (N : ℝ) / Real.log (B : ℝ))) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hB_pos]
      calc (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log hNpos).symm
        _ ≤ Real.exp (Real.log (B : ℝ) * (Nat.ceil (Real.log (N : ℝ) / Real.log (B : ℝ)) : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
    have h3 : N ≤ B ^ (Nat.ceil (Real.log (N : ℝ) / Real.log (B : ℝ))) := by exact_mod_cast h2
    calc N ≤ B ^ (Nat.ceil (Real.log (N : ℝ) / Real.log (B : ℝ))) := h3
      _ = 1 * B ^ (Nat.ceil (Real.log (N : ℝ) / Real.log (B : ℝ))) := (one_mul _).symm
      _ ≤ Q * B ^ (Nat.ceil (Real.log (N : ℝ) / Real.log (B : ℝ))) := Nat.mul_le_mul_right _ hQ_pos
  have hP_le : ∀ N, 2 ≤ N → (P N : ℝ) ≤ ((Q * B : ℕ) : ℝ) * (N : ℝ) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hL_lt : (Nat.ceil (Real.log (N : ℝ) / Real.log (B : ℝ)) : ℝ) <
        Real.log (N : ℝ) / Real.log (B : ℝ) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hN1) hlogB_pos.le)
    have h1 : (Nat.ceil (Real.log (N : ℝ) / Real.log (B : ℝ)) : ℝ) * Real.log (B : ℝ) ≤
        Real.log (N : ℝ) + Real.log (B : ℝ) := by
      have := mul_lt_mul_of_pos_right hL_lt hlogB_pos
      have hdiv : (Real.log (N : ℝ) / Real.log (B : ℝ) + 1) * Real.log (B : ℝ) =
          Real.log (N : ℝ) + Real.log (B : ℝ) := by field_simp
      linarith
    have hBL : ((B ^ (Nat.ceil (Real.log (N : ℝ) / Real.log (B : ℝ))) : ℕ) : ℝ) ≤ (B : ℝ) * (N : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hB_pos]
      calc Real.exp (Real.log (B : ℝ) * (Nat.ceil (Real.log (N : ℝ) / Real.log (B : ℝ)) : ℝ))
          ≤ Real.exp (Real.log (N : ℝ) + Real.log (B : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (Real.log (N : ℝ)) * Real.exp (Real.log (B : ℝ)) := Real.exp_add _ _
        _ = (B : ℝ) * (N : ℝ) := by rw [Real.exp_log hNpos, Real.exp_log hB_pos]; ring
    dsimp only [P]; push_cast
    calc (Q : ℝ) * (B : ℝ) ^ Nat.ceil (Real.log (N : ℝ) / Real.log (B : ℝ))
        ≤ (Q : ℝ) * ((B : ℝ) * (N : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hBL hQ_posR.le
          simpa [Nat.cast_pow] using this
      _ = (Q : ℝ) * (B : ℝ) * (N : ℝ) := by ring
  set e_exp : ℝ := lam * (δ_int / 4) - η
  set C_lp : ℝ := (Q : ℝ) * (Q : ℝ) ^ (-e_exp)
  have hClp_pos : 0 < C_lp := by positivity
  have hLp : ∀ N, 2 ≤ N →
      ∑ h ∈ Finset.range (P N), ‖c N h‖ ^ (2 - lam) ≤ C_lp * (P N : ℝ) ^ e_exp := by
    intro N _
    set L := Nat.ceil (Real.log (N : ℝ) / Real.log (B : ℝ))
    let G : ℕ → ℂ := fun m => SpecB7LargeBase.e ((1 / 2 : ℝ) * (digitSum B m : ℝ))
    have hTM : shiftedBlockTM M r₀ = fun n => G (n / Q) := by
      funext n; unfold shiftedBlockTM; dsimp only [G, B, Q]; exact neg_one_pow_eq_spec_e _
    have h1 : ∑ h ∈ Finset.range (P N), ‖c N h‖ ^ (2 - lam) ≤
        (Q : ℝ) * ∑ h' ∈ Finset.range (B ^ L), ‖dft (B ^ L) G h'‖ ^ (2 - lam) := by
      dsimp only [c, P]; rw [hTM]
      exact shiftedBlock_lp_le Q (B ^ L) G (2 - lam) hQ_pos (pow_pos (by omega) L) (by linarith)
    have h2 := digitSum_dft_lp_le B hB L (1 / 2) (2 - lam) ((B : ℝ) ^ e_exp)
      (by linarith) (Real.rpow_nonneg hB_pos.le _) hMp
    have hpow : ((B : ℝ) ^ e_exp) ^ L = ((B ^ L : ℕ) : ℝ) ^ e_exp := by
      calc ((B : ℝ) ^ e_exp) ^ L
          = ((B : ℝ) ^ e_exp) ^ (L : ℝ) := (Real.rpow_natCast _ L).symm
        _ = (B : ℝ) ^ (e_exp * (L : ℝ)) := (Real.rpow_mul hB_pos.le e_exp (L : ℝ)).symm
        _ = (B : ℝ) ^ ((L : ℝ) * e_exp) := by rw [mul_comm]
        _ = ((B : ℝ) ^ (L : ℝ)) ^ e_exp := Real.rpow_mul hB_pos.le (L : ℝ) e_exp
        _ = ((B : ℝ) ^ L) ^ e_exp := by rw [Real.rpow_natCast]
        _ = ((B ^ L : ℕ) : ℝ) ^ e_exp := by norm_cast
    have hsplitP : (Q : ℝ) * ((B ^ L : ℕ) : ℝ) ^ e_exp = C_lp * (P N : ℝ) ^ e_exp := by
      have hBL_pos : (0 : ℝ) < ((B ^ L : ℕ) : ℝ) := by positivity
      have hP_eq : (P N : ℝ) = (Q : ℝ) * ((B ^ L : ℕ) : ℝ) := by dsimp only [P]; push_cast; ring
      rw [hP_eq, Real.mul_rpow hQ_posR.le hBL_pos.le]
      dsimp only [C_lp]
      have hQcancel : (Q : ℝ) ^ (-e_exp) * (Q : ℝ) ^ e_exp = 1 := by
        rw [← Real.rpow_add hQ_posR, neg_add_cancel, Real.rpow_zero]
      calc (Q : ℝ) * ((B ^ L : ℕ) : ℝ) ^ e_exp
          = (Q : ℝ) * ((Q : ℝ) ^ (-e_exp) * (Q : ℝ) ^ e_exp) * ((B ^ L : ℕ) : ℝ) ^ e_exp := by
            rw [hQcancel, mul_one]
        _ = (Q : ℝ) * (Q : ℝ) ^ (-e_exp) * ((Q : ℝ) ^ e_exp * ((B ^ L : ℕ) : ℝ) ^ e_exp) := by ring
    calc ∑ h ∈ Finset.range (P N), ‖c N h‖ ^ (2 - lam)
        ≤ (Q : ℝ) * ∑ h' ∈ Finset.range (B ^ L), ‖dft (B ^ L) G h'‖ ^ (2 - lam) := h1
      _ ≤ (Q : ℝ) * ((B : ℝ) ^ e_exp) ^ L := mul_le_mul_of_nonneg_left h2 hQ_posR.le
      _ = (Q : ℝ) * ((B ^ L : ℕ) : ℝ) ^ e_exp := by rw [hpow]
      _ = C_lp * (P N : ℝ) ^ e_exp := hsplitP
  exact high_freq_power_saving_from_lp hδ_int_pos hK_int_pos
    (by exact_mod_cast (Nat.mul_pos hQ_pos (by omega : 0 < B)))
    hClp_pos hlam0 hlam1 hη hSplit f P c hP_ge hP_le hLp

/-- **Atomic Paper 1 Residual for Spec 2 (`cor:small-base-smooth-middle`(a), `F_{M,r₀}`)**:
Power-saving AP bound for the low-height Fourier component `H_low(2^{r₀}(2^M)^L, ...)`
of `shiftedBlockTM M r₀` over odd moduli `q ≤ N^θ`. -/
def Hyp_LowHeight_ShiftedTM (θ σ₂ : ℝ) : Prop :=
  ∀ (f : ArithWeight) (M r₀ : ℕ), 1 ≤ M → r₀ < M →
    ∃ (c : ℝ), 0 < c ∧ ∃ (C : ℝ), 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      let B : ℕ := 2 ^ M
      let Q : ℕ := 2 ^ r₀
      let L := Nat.ceil (Real.log (N : ℝ) / Real.log (B : ℝ))
      let P := Q * B ^ L
      let H_low : Finset ℕ := (Finset.range P).filter
        (fun (h : ℕ) => ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₂))
      let F_low : ℕ → ℂ := fun n =>
        ∑ h ∈ H_low, dft P (shiftedBlockTM M r₀) h *
          SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
      ∑ q ∈ (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter (fun q => Odd q),
        maxAPMod N q (sumAP (stdWeightVal f) F_low) ≤ C * (N : ℝ) ^ (1 - c)

/-- **Spec 2 Full Assembly (`cor:small-base-smooth-middle`(a), `F_{M,r₀}`)**:
From `RedM.WeilKloosterman` + `Hyp_LowHeight_ShiftedTM θ σ₂`, there exists a uniform
`δ₀(θ, σ₂) > 0` such that `Spec_cor_small_base_smooth_middle_a_thue_morse` holds for all
`M ≥ 1`, `r₀ < M` with `C*(2^M) / (M log 2) < δ₀`. -/
theorem spec2_of_weil_and_low_height
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (ε θ σ₂ : ℝ) (hε : 0 < ε ∧ ε < 1 / 100)
    (hθ : 1 / 3 < θ ∧ θ < 4 / 9 - ε)
    (hσ₂ : 0 < σ₂ ∧ σ₂ < 1 / 2)
    (hLow : Hyp_LowHeight_ShiftedTM θ σ₂) :
    ∃ (δ₀ : ℝ) (hδ₀ : 0 < δ₀), ∀ (f : ArithWeight) (M r₀ : ℕ) (hM : 1 ≤ M) (hr₀ : r₀ < M)
      (hCstar : Cstar (2 ^ M) / ((M : ℝ) * Real.log 2) < δ₀),
      Spec_cor_small_base_smooth_middle_a_thue_morse stdWeightVal f ε θ σ₂ δ₀
        hε hθ hσ₂ hδ₀ M r₀ hM hr₀ hCstar := by
  have hθ' : 1 / 3 < θ ∧ θ < 4 / 9 := ⟨hθ.1, by linarith⟩
  rcases spec2_high_freq_of_weil hW θ σ₂ hθ' hσ₂ with ⟨δ₀, hδ₀, hHigh⟩
  refine ⟨δ₀, hδ₀, fun f M r₀ hM hr₀ hCstar => ?_⟩
  rcases hHigh f M r₀ hM hr₀ hCstar with ⟨c₁, hc₁, C₁, hC₁, hB₁⟩
  rcases hLow f M r₀ hM hr₀ with ⟨c₂, hc₂, C₂, hC₂, hB₂⟩
  set c₁₂ := min c₁ c₂
  refine ⟨min c₁₂ (1 / 4), lt_min (lt_min hc₁ hc₂) (by norm_num), (C₁ + C₂) + 10, by positivity, ?_⟩
  intro N hN
  set B : ℕ := 2 ^ M
  set Q : ℕ := 2 ^ r₀
  set L := Nat.ceil (Real.log (N : ℝ) / Real.log (B : ℝ))
  set P := Q * B ^ L
  have hB : 2 ≤ B := by
    have : 2 ^ 1 ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM
    simpa [B] using this
  have hQ_pos : 0 < Q := pow_pos (by norm_num) r₀
  have hP_pos : 0 < P := Nat.mul_pos hQ_pos (pow_pos (by omega) L)
  have hB_gt1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos hB_gt1
  have hNP : N ≤ P := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have h1 : Real.log (N : ℝ) ≤ (L : ℝ) * Real.log (B : ℝ) :=
      (div_le_iff₀ hlogB_pos).mp (Nat.le_ceil _)
    have h2 : (N : ℝ) ≤ ((B ^ L : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (B : ℝ))]
      calc (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log hNpos).symm
        _ ≤ Real.exp (Real.log (B : ℝ) * (L : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have h3 : N ≤ B ^ L := by exact_mod_cast h2
    calc N ≤ B ^ L := h3
      _ = 1 * B ^ L := (one_mul _).symm
      _ ≤ Q * B ^ L := Nat.mul_le_mul_right _ hQ_pos
  set H_high : Finset ℕ := (Finset.range P).filter
    (fun (h : ℕ) => heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₂))
  set H_low : Finset ℕ := (Finset.range P).filter
    (fun (h : ℕ) => ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₂))
  let F : ℕ → ℂ := shiftedBlockTM M r₀
  let F_high : ℕ → ℂ := fun n => ∑ h ∈ H_high, dft P F h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
  let F_low : ℕ → ℂ := fun n => ∑ h ∈ H_low, dft P F h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
  have hsplit : ∀ n < P, F n = F_high n + F_low n := by
    intro n hn
    rw [dft_inversion (by omega : 1 ≤ P) F hn]
    dsimp only [F_high, F_low, H_high, H_low]
    rw [← Finset.sum_union]
    · congr 1; ext h; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro h h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  let z_bd : ℂ := F P - (F_high P + F_low P)
  let F_bd : ℕ → ℂ := fun n => if n = P then z_bd else 0
  have hsplit_all : ∀ n ∈ Finset.Icc 1 N, F n = F_high n + F_low n + F_bd n := by
    intro n hn
    have hnle : n ≤ P := le_trans (Finset.mem_Icc.mp hn).2 hNP
    by_cases hlt : n < P
    · dsimp only [F_bd]; rw [if_neg (ne_of_lt hlt), add_zero]; exact hsplit n hlt
    · have heq : n = P := by omega
      subst heq; dsimp only [F_bd, z_bd]; rw [if_pos rfl]; ring
  have hbd_norm : ‖z_bd‖ ≤ 2 := by
    dsimp only [z_bd]
    have h0 : F_high P + F_low P = F 0 := by
      have hper : ∀ h : ℕ, SpecB7LargeBase.e ((h : ℝ) * (P : ℝ) / (P : ℝ)) =
          SpecB7LargeBase.e ((h : ℝ) * ((0 : ℕ) : ℝ) / (P : ℝ)) := by
        intro h
        have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hP_pos)
        have h1 : (h : ℝ) * (P : ℝ) / (P : ℝ) = ((h : ℤ) : ℝ) := by field_simp; simp
        rw [h1, spec_e_int]; simp [SpecB7LargeBase.e]
      have h1 : F_high P = F_high 0 := Finset.sum_congr rfl fun h _ => by rw [hper h]
      have h2 : F_low P = F_low 0 := Finset.sum_congr rfl fun h _ => by rw [hper h]
      rw [h1, h2, ← hsplit 0 hP_pos]
    rw [h0]
    refine (norm_sub_le _ _).trans ?_
    have hF1 : ∀ n, ‖F n‖ = 1 := fun n => by
      dsimp only [F, shiftedBlockTM]; rw [norm_pow, norm_neg, norm_one, one_pow]
    rw [hF1 P, hF1 0]; norm_num
  set Q_odd := (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter (fun q => Odd q)
  have htri : ∑ q ∈ Q_odd, maxAPMod N q (sumAP (stdWeightVal f) F) ≤
      (∑ q ∈ Q_odd, maxAPMod N q (sumAP (stdWeightVal f) F_high)) +
      (∑ q ∈ Q_odd, maxAPMod N q (sumAP (stdWeightVal f) F_low)) +
      (∑ q ∈ Q_odd, maxAPMod N q (sumAP (stdWeightVal f) F_bd)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q _ => maxAPMod_sumAP_tri3 _ F F_high F_low F_bd N q hsplit_all
  have h1 : ∑ q ∈ Q_odd, maxAPMod N q (sumAP (stdWeightVal f) F_high) ≤ C₁ * (N : ℝ) ^ (1 - c₁) := by
    refine le_trans ?_ (hB₁ N hN)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
      maxAPMod_nonneg N q _
  have h2 := hB₂ N hN
  have h3 := sum_maxAPMod_boundary_point (P := P) f hN hθ'.2 hbd_norm Q_odd (Finset.filter_subset _ _)
  have hc12 := combine_power_savings hC₁.le hC₂.le hN (c₁ := c₁) (c₂ := c₂)
  have hc123 := combine_power_savings (by positivity : (0 : ℝ) ≤ C₁ + C₂) (by norm_num : (0 : ℝ) ≤ 10)
    hN (c₁ := c₁₂) (c₂ := 1 / 4)
  linarith

/-! ### 5. Spec 7 (`cor:large-base-full`(b)): Full Mod-`r` Digit Functions + Rule 25 Falsification -/

/-- **Published External Theorem — Bombieri–Vinogradov (1965)**
(E. Bombieri, *Mathematika* 12 (1965), 201–225; A. I. Vinogradov, *Izv. Akad. Nauk SSSR*
29 (1965), 903–934; H. Davenport, *Multiplicative Number Theory*, Ch. 28; extended to
`μ, λ` via Vaughan's identity, e.g. Iwaniec–Kowalski Theorem 17.1).
Note: ineffective in the Siegel-zero sense (`[SZ]`). -/
def Pub_BombieriVinogradov : Prop :=
  ∀ (f : ArithWeight) (θ A₀ : ℝ), 0 < θ → θ < 1 / 2 → 0 < A₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
        maxAPMod N q (deltaAP (stdWeightVal f) (fun _ => (1 : ℂ))) ≤
          C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀)

/-- `Mp b 1 ≥ 1` for every `b ≥ 2` (since `phi b 0 = 1` is the `d = 0` term of `MpSum b 1 0`). -/
lemma one_le_Mp_one {b : ℕ} (hb : 2 ≤ b) : 1 ≤ Mp b 1 := by
  have hbdd : BddAbove (Set.image (MpSum b 1) (Set.Ico (0 : ℝ) 1)) := by
    refine ⟨(b : ℝ), ?_⟩
    rintro _ ⟨u, _, rfl⟩
    unfold MpSum
    calc ∑ d ∈ Finset.range b, (phi b ((u + (d : ℝ)) / (b : ℝ))) ^ (1 : ℝ)
        ≤ ∑ _d ∈ Finset.range b, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [Real.rpow_one]; exact norm_Phi_le_one b (by omega) _
      _ = (b : ℝ) := by simp
  have h0 : 1 ≤ MpSum b 1 0 := by
    unfold MpSum
    have hmem : (0 : ℕ) ∈ Finset.range b := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum
      (f := fun (d : ℕ) => (phi b (((0 : ℝ) + (d : ℝ)) / (b : ℝ))) ^ (1 : ℝ))
      (fun d _ => Real.rpow_nonneg (norm_nonneg _) _) hmem
    have hphi0 : phi b (((0 : ℝ) + ((0 : ℕ) : ℝ)) / (b : ℝ)) = 1 := by
      simp [phi, Phi, SpecB7LargeBase.e]
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [inv_mul_cancel₀ hb0]
    rw [hphi0, Real.one_rpow] at hle
    exact hle
  exact h0.trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩)

/-- **Spec 7 High-Frequency Discharge (PROVED from `RedM.WeilKloosterman` ALONE)**:
For any `θ ∈ (1/3, 4/9)` and `σ₀ ∈ (0, 1/2)`, there exists a uniform
`δ_star(θ, σ₀) ∈ (0, 1/20]` such that for every `r ≥ 2`, `b > 2r` satisfying
`((1/2) log r + log M₁(b)) / log b < (1/2) δ_star`, every `f ∈ {Λ, μ, λ}`, and every `A₀ > 0`,
the high-height Fourier component `F_high` of ANY `isModRDigitFn b r L F` satisfies a uniform
log-power (in fact power-saving) AP discrepancy bound over all `q ≤ N^θ`. -/
theorem spec7_high_freq_of_weil
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (θ σ₀ : ℝ) (hθ : 1 / 3 < θ ∧ θ < 4 / 9) (hσ₀ : 0 < σ₀ ∧ σ₀ < 1 / 2) :
    ∃ (δ_star : ℝ), (0 < δ_star ∧ δ_star ≤ 1 / 20) ∧
      ∀ (f : ArithWeight) (r b : ℕ) (hr : 2 ≤ r) (hb : 2 * r < b),
        ((1 / 2) * Real.log (r : ℝ) + Real.log (Mp b 1)) / Real.log (b : ℝ) < (1 / 2) * δ_star →
        ∀ (A₀ : ℝ), 0 < A₀ →
          ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
            let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
            let P := b ^ L
            ∀ F : ℕ → ℂ, isModRDigitFn b r L F →
              let H_high : Finset ℕ := (Finset.range P).filter
                (fun (h : ℕ) => heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
              let F_high : ℕ → ℂ := fun n =>
                ∑ h ∈ H_high, dft P F h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
              ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
                maxAPMod N q (deltaAP (stdWeightVal f) F_high) ≤
                  C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by
  rcases dft_high_freq_ap_bound hW θ σ₀ (by linarith) hθ.2 hσ₀.1 hσ₀.2 with
    ⟨δ_int, hδ_int_pos, hSplitAll⟩
  set δ_star : ℝ := min (1 / 20 : ℝ) δ_int
  have hδ_star : 0 < δ_star ∧ δ_star ≤ 1 / 20 := ⟨lt_min (by norm_num) hδ_int_pos, min_le_left _ _⟩
  have hδ_le : δ_star ≤ δ_int := min_le_right _ _
  refine ⟨δ_star, hδ_star, ?_⟩
  intro f r b hr hb hcond2 A₀ hA₀
  have hb2 : 2 ≤ b := by omega
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hMp1_pos : 0 < Mp b 1 := lt_of_lt_of_le zero_lt_one (one_le_Mp_one hb2)
  have hl1_base : Real.sqrt (r : ℝ) * Mp b 1 ≤ (b : ℝ) ^ (δ_int / 2) := by
    have hlog_lt : Real.log (Real.sqrt (r : ℝ) * Mp b 1) < (δ_int / 2) * Real.log (b : ℝ) := by
      rw [Real.log_mul (Real.sqrt_pos.mpr hr_pos).ne' hMp1_pos.ne', Real.log_sqrt hr_pos.le]
      have h1 := (div_lt_iff₀ hlogb_pos).mp hcond2
      have h2 : (1 / 2) * δ_star * Real.log (b : ℝ) ≤ (δ_int / 2) * Real.log (b : ℝ) := by
        nlinarith
      linarith
    rw [Real.rpow_def_of_pos hb_pos]
    calc Real.sqrt (r : ℝ) * Mp b 1
        = Real.exp (Real.log (Real.sqrt (r : ℝ) * Mp b 1)) :=
          (Real.exp_log (mul_pos (Real.sqrt_pos.mpr hr_pos) hMp1_pos)).symm
      _ ≤ Real.exp (Real.log (b : ℝ) * (δ_int / 2)) := Real.exp_le_exp.mpr (by linarith)
  rcases hSplitAll (b : ℝ) (by exact_mod_cast (by omega : 1 ≤ b)) with ⟨K_int, hK_int_pos, hSplit⟩
  rcases power_saving_le_log_power (c := δ_int / 2) (by positivity) hA₀ with ⟨K_log, hK_log_pos, hLog⟩
  set C : ℝ := 2 * (b : ℝ) ^ (δ_int / 2) * K_int * K_log
  refine ⟨C, by positivity, ?_⟩
  intro N hN L P F hF H_high F_high
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hP_ge : N ≤ P := by
    have h1 : Real.log (N : ℝ) ≤ (L : ℝ) * Real.log (b : ℝ) :=
      (div_le_iff₀ hlogb_pos).mp (Nat.le_ceil _)
    have h2 : (N : ℝ) ≤ (P : ℝ) := by
      dsimp only [P]
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hb_pos]
      calc (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log hNpos).symm
        _ ≤ Real.exp (Real.log (b : ℝ) * (L : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    exact_mod_cast h2
  have hP_le : (P : ℝ) ≤ (b : ℝ) * (N : ℝ) := by
    have hL_lt : (L : ℝ) < Real.log (N : ℝ) / Real.log (b : ℝ) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hN1) hlogb_pos.le)
    have h1 : (L : ℝ) * Real.log (b : ℝ) ≤ Real.log (N : ℝ) + Real.log (b : ℝ) := by
      have := mul_lt_mul_of_pos_right hL_lt hlogb_pos
      have hdiv : (Real.log (N : ℝ) / Real.log (b : ℝ) + 1) * Real.log (b : ℝ) =
          Real.log (N : ℝ) + Real.log (b : ℝ) := by field_simp
      linarith
    dsimp only [P]
    rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hb_pos]
    calc Real.exp (Real.log (b : ℝ) * (L : ℝ))
        ≤ Real.exp (Real.log (N : ℝ) + Real.log (b : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log (N : ℝ)) * Real.exp (Real.log (b : ℝ)) := Real.exp_add _ _
      _ = (b : ℝ) * (N : ℝ) := by rw [Real.exp_log hNpos, Real.exp_log hb_pos]; ring
  have hBase := hSplit f N P (dft P F) 0 hN hP_ge hP_le
  dsimp only at hBase
  have hsmall_empty : ((Finset.range P).filter (fun (h : ℕ) => heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))).filter (fun h => ‖dft P F h‖ < 0) = ∅ := by
    ext h; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt]
    intro _; exact norm_nonneg _
  rw [hsmall_empty, Finset.sum_empty, Real.sqrt_zero, mul_zero, add_zero] at hBase
  have hbig_le : ∑ h ∈ ((Finset.range P).filter (fun (h : ℕ) => heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))).filter (fun h => 0 ≤ ‖dft P F h‖), ‖dft P F h‖ ≤ (P : ℝ) ^ (δ_int / 2) := by
    have hsub : H_high.filter (fun h => 0 ≤ ‖dft P F h‖) ⊆ Finset.range P :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    calc ∑ h ∈ H_high.filter (fun h => 0 ≤ ‖dft P F h‖), ‖dft P F h‖
        ≤ ∑ h ∈ Finset.range P, ‖dft P F h‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
      _ ≤ (Real.sqrt (r : ℝ) * Mp b 1) ^ L := isModRDigitFn_dft_l1_le hr (by omega) F hF
      _ ≤ ((b : ℝ) ^ (δ_int / 2)) ^ L :=
          pow_le_pow_left₀ (by positivity) hl1_base L
      _ = (P : ℝ) ^ (δ_int / 2) := by
          dsimp only [P]
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le,
            ← Real.rpow_mul hb_pos.le, mul_comm]
  have hsumAP : ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
      maxAPMod N q (sumAP (stdWeightVal f) F_high) ≤
        (b : ℝ) ^ (δ_int / 2) * K_int * (N : ℝ) ^ (1 - δ_int / 2) := by
    have hPpow : (P : ℝ) ^ (δ_int / 2) ≤ (b : ℝ) ^ (δ_int / 2) * (N : ℝ) ^ (δ_int / 2) := by
      calc (P : ℝ) ^ (δ_int / 2) ≤ ((b : ℝ) * (N : ℝ)) ^ (δ_int / 2) :=
            Real.rpow_le_rpow (by positivity) hP_le (by positivity)
        _ = (b : ℝ) ^ (δ_int / 2) * (N : ℝ) ^ (δ_int / 2) := Real.mul_rpow hb_pos.le hNpos.le
    have hNcomb : (N : ℝ) ^ (δ_int / 2) * (N : ℝ) ^ (1 - δ_int) = (N : ℝ) ^ (1 - δ_int / 2) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    calc ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)), maxAPMod N q (sumAP (stdWeightVal f) F_high)
        ≤ (∑ h ∈ H_high.filter (fun h => 0 ≤ ‖dft P F h‖), ‖dft P F h‖) *
            (K_int * (N : ℝ) ^ (1 - δ_int)) := hBase
      _ ≤ (P : ℝ) ^ (δ_int / 2) * (K_int * (N : ℝ) ^ (1 - δ_int)) :=
          mul_le_mul_of_nonneg_right hbig_le (by positivity)
      _ ≤ ((b : ℝ) ^ (δ_int / 2) * (N : ℝ) ^ (δ_int / 2)) * (K_int * (N : ℝ) ^ (1 - δ_int)) :=
          mul_le_mul_of_nonneg_right hPpow (by positivity)
      _ = (b : ℝ) ^ (δ_int / 2) * K_int * ((N : ℝ) ^ (δ_int / 2) * (N : ℝ) ^ (1 - δ_int)) := by ring
      _ = (b : ℝ) ^ (δ_int / 2) * K_int * (N : ℝ) ^ (1 - δ_int / 2) := by rw [hNcomb]
  have hdelta : ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
      maxAPMod N q (deltaAP (stdWeightVal f) F_high) ≤
        2 * ((b : ℝ) ^ (δ_int / 2) * K_int * (N : ℝ) ^ (1 - δ_int / 2)) := by
    calc ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
            maxAPMod N q (deltaAP (stdWeightVal f) F_high)
        ≤ ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
            2 * maxAPMod N q (sumAP (stdWeightVal f) F_high) :=
          Finset.sum_le_sum fun q hq =>
            maxAPMod_deltaAP_le_two_sumAP N q (Finset.mem_Icc.mp hq).1 (stdWeightVal f) F_high
      _ = 2 * ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
            maxAPMod N q (sumAP (stdWeightVal f) F_high) := by rw [← Finset.mul_sum]
      _ ≤ 2 * ((b : ℝ) ^ (δ_int / 2) * K_int * (N : ℝ) ^ (1 - δ_int / 2)) := by linarith
  calc ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
          maxAPMod N q (deltaAP (stdWeightVal f) F_high)
      ≤ 2 * (b : ℝ) ^ (δ_int / 2) * K_int * (N : ℝ) ^ (1 - δ_int / 2) := by linarith
    _ ≤ 2 * (b : ℝ) ^ (δ_int / 2) * K_int * (K_log * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀)) :=
        mul_le_mul_of_nonneg_left (hLog N hN) (by positivity)
    _ = C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by dsimp only [C]; ring

/-- **Spec 7 Zero-Frequency (`h = 0`) Discharge (PROVED from `Pub_BombieriVinogradov`)**:
For any `F` with `‖F n‖ ≤ 1` on `[0, P)`, the `h = 0` Fourier mode `n ↦ dft P F 0` has
AP discrepancy bounded by Bombieri–Vinogradov uniformly in `F`. -/
theorem spec7_zero_freq_of_bv
    (hBV : Pub_BombieriVinogradov)
    (f : ArithWeight) (θ A₀ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 2) (hA₀ : 0 < A₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N P : ℕ), 2 ≤ N → 1 ≤ P →
      ∀ F : ℕ → ℂ, (∀ n < P, ‖F n‖ ≤ 1) →
        ∑ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
          maxAPMod N q (deltaAP (stdWeightVal f) (fun _ => dft P F 0)) ≤
            C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by
  rcases hBV f θ A₀ hθ0 hθ1 hA₀ with ⟨C, hC, hBound⟩
  refine ⟨C, hC, fun N P hN hP F hF => ?_⟩
  have hc0 : ‖dft P F 0‖ ≤ 1 := dft_norm_le_one hP F hF 0
  have hle : ∀ q ∈ Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ)),
      maxAPMod N q (deltaAP (stdWeightVal f) (fun _ => dft P F 0)) ≤
        maxAPMod N q (deltaAP (stdWeightVal f) (fun _ => (1 : ℂ))) := by
    intro q _
    have hnn : 0 ≤ maxAPMod N q (deltaAP (stdWeightVal f) (fun _ => (1 : ℂ))) :=
      maxAPMod_nonneg N q _
    unfold maxAPMod
    rw [Finset.fold_max_le]
    refine ⟨hnn, fun y hy => ?_⟩
    rw [Finset.fold_max_le]
    refine ⟨hnn, fun a ha => ?_⟩
    have hfac : deltaAP (stdWeightVal f) (fun _ => dft P F 0) y q a =
        dft P F 0 * deltaAP (stdWeightVal f) (fun _ => (1 : ℂ)) y q a := by
      unfold deltaAP
      simp_rw [mul_one, mul_comm _ (dft P F 0), ← Finset.mul_sum]
      ring
    rw [hfac, norm_mul]
    have h1 : ‖dft P F 0‖ * ‖deltaAP (stdWeightVal f) (fun _ => (1 : ℂ)) y q a‖ ≤
        ‖deltaAP (stdWeightVal f) (fun _ => (1 : ℂ)) y q a‖ := by
      calc _ ≤ 1 * ‖deltaAP (stdWeightVal f) (fun _ => (1 : ℂ)) y q a‖ :=
            mul_le_mul_of_nonneg_right hc0 (norm_nonneg _)
        _ = _ := one_mul _
    exact h1.trans (norm_le_maxAPMod (deltaAP (stdWeightVal f) (fun _ => (1 : ℂ))) hy ha)
  exact (Finset.sum_le_sum hle).trans (hBound N hN)

/-- **Rule 25 Unconditional Disproof of Frozen Spec 7 (`Spec_cor_large_base_full_b`)**:
Because frozen `isModRDigitFn b r L F` only bounds `F n` on `n < b^L`, while
`L = ⌈log N / log b⌉` gives `b^L = N` whenever `N = b^k`, the value `F (b^k)` is
completely unconstrained! Setting `F n = if n < b^L then 0 else M` for `f = .liouville`
makes `maxAPMod (b^k) q (deltaAP (stdWeightVal .liouville) F) ≥ (1/2) * M → ∞` at any
prime `q ∤ b * r` with `3 ≤ q ≤ (b^k)^θ`, **unconditionally disproving** frozen
`Spec_cor_large_base_full_b` with zero hypotheses. -/
theorem spec7_frozen_false_liouville
    (r b : ℕ) (hr : 2 ≤ r) (hb : 2 * r < b)
    (θ ε δ_star A₀ : ℝ)
    (hθ : 1 / 3 < θ ∧ θ < 4 / 9)
    (hε : 0 < ε ∧ ε < min (4 / 9 - θ) (1 / 10))
    (hδ : 0 < δ_star ∧ δ_star ≤ 1 / 20)
    (hcond1 : 2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) < 1 / 20)
    (hcond2 : ((1 / 2) * Real.log (r : ℝ) + Real.log (Mp b 1)) / Real.log (b : ℝ) < (1 / 2) * δ_star)
    (hA₀ : 0 < A₀) :
    ¬ Spec_cor_large_base_full_b stdWeightVal .liouville r b hr hb θ ε δ_star A₀
        hθ hε hδ hcond1 hcond2 hA₀ := by
  intro hSpec
  rcases hSpec with ⟨C, hC, hBound⟩
  rcases Nat.exists_infinite_primes (b * r + 3) with ⟨q, hq_ge, hq_prime⟩
  have hq3 : 3 ≤ q := by omega
  have hq_cop_br : Nat.Coprime q (b * r) := by
    rw [hq_prime.coprime_iff_not_dvd]
    intro hdvd
    have hbr_pos : 0 < b * r := by nlinarith
    have := Nat.le_of_dvd hbr_pos hdvd
    omega
  have hq_cop_W : Nat.Coprime q (rad (b * r)) := by
    rw [hq_prime.coprime_iff_not_dvd]
    intro hdvd
    unfold rad at hdvd
    have hdvd_prod : ∀ s : Finset ℕ, q ∣ ∏ p ∈ s, p → ∃ p ∈ s, q ∣ p := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; simp at h; omega
      | @insert a s ha ih =>
        intro h
        rw [Finset.prod_insert ha] at h
        rcases hq_prime.dvd_mul.mp h with hqa | hqs
        · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
        · rcases ih hqs with ⟨p, hp, hqp⟩
          exact ⟨p, Finset.mem_insert_of_mem hp, hqp⟩
    rcases hdvd_prod _ hdvd with ⟨p, hp, hqp⟩
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hpeq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hqp
    subst hpeq
    exact (hq_prime.coprime_iff_not_dvd.mp hq_cop_br) hp_dvd
  have hb2 : 2 ≤ b := by omega
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  set k : ℕ := max 1 (Nat.ceil (Real.log (q : ℝ) / (θ * Real.log (b : ℝ))))
  have hk1 : 1 ≤ k := le_max_left _ _
  set N : ℕ := b ^ k
  have hN2 : 2 ≤ N := le_trans hb2 (Nat.le_self_pow (by omega) b)
  have hL_eq : Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ)) = k := by
    have hlogN : Real.log (N : ℝ) / Real.log (b : ℝ) = (k : ℝ) := by
      dsimp only [N]; rw [Nat.cast_pow, Real.log_pow, mul_div_cancel_right₀ _ hlogb_pos.ne']
    rw [hlogN, Nat.ceil_natCast]
  have hq_le_Nθ : q ≤ Nat.floor ((N : ℝ) ^ θ) := by
    rw [Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg N) θ)]
    have hk_ge : Real.log (q : ℝ) / (θ * Real.log (b : ℝ)) ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    have hlog_le : Real.log (q : ℝ) ≤ (k : ℝ) * (θ * Real.log (b : ℝ)) :=
      (div_le_iff₀ (mul_pos (by linarith) hlogb_pos)).mp hk_ge
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [Real.rpow_def_of_pos hN_pos]
    have hlogN : Real.log (N : ℝ) = (k : ℝ) * Real.log (b : ℝ) := by
      dsimp only [N]; rw [Nat.cast_pow, Real.log_pow]
    rw [hlogN]
    calc (q : ℝ) = Real.exp (Real.log (q : ℝ)) := (Real.exp_log hq_pos).symm
      _ ≤ Real.exp ((k : ℝ) * Real.log (b : ℝ) * θ) := Real.exp_le_exp.mpr (by linarith)
  set RHS : ℝ := C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀)
  set M : ℝ := 2 * (max 0 RHS + 1)
  have hM_pos : 0 < M := by positivity
  let F : ℕ → ℂ := fun n => if n < b ^ k then 0 else (M : ℂ)
  have hF_modR : isModRDigitFn b r k F := by
    refine ⟨fun n hn => ?_, fun m n hm hn _ => ?_⟩
    · dsimp only [F]; rw [if_pos hn]; simp
    · dsimp only [F]; rw [if_pos hm, if_pos hn]
  have hB := hBound N hN2
  dsimp only at hB
  rw [hL_eq] at hB
  have hB_F := hB F hF_modR
  have hq_mem : q ∈ (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter
      (fun q => Nat.Coprime q (rad (b * r))) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hq_le_Nθ⟩, hq_cop_W⟩
  have hq_le_sum : maxAPMod N q (deltaAP (stdWeightVal .liouville) F) ≤ RHS := by
    refine le_trans ?_ hB_F
    exact Finset.single_le_sum (fun x _ => maxAPMod_nonneg N x _) hq_mem
  have hN_cop_q : Nat.Coprime N q := by
    dsimp only [N]
    exact (Nat.Coprime.coprime_mul_right_right hq_cop_br).symm.pow_left k
  set a := N % q
  have ha_mem : a ∈ (Finset.range q).filter (fun x => Nat.Coprime x q) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt N (by omega)), ?_⟩
    exact (Nat.gcd_rec q N).symm.trans hN_cop_q.symm
  have hy_mem : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hnorm_le : ‖deltaAP (stdWeightVal .liouville) F N q a‖ ≤
      maxAPMod N q (deltaAP (stdWeightVal .liouville) F) :=
    norm_le_maxAPMod (deltaAP (stdWeightVal .liouville) F) hy_mem ha_mem
  have hsum1 : ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m % q = a % q),
      (stdWeightVal .liouville m : ℂ) * F m = (stdWeightVal .liouville N : ℂ) * (M : ℂ) := by
    rw [Finset.sum_eq_single N]
    · dsimp only [F, N]; rw [if_neg (lt_irrefl _)]
    · intro m hm hne
      have hmle : m ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have hmlt : m < b ^ k := lt_of_le_of_ne hmle hne
      dsimp only [F]; rw [if_pos hmlt, mul_zero]
    · intro hnot
      exfalso; apply hnot
      exact Finset.mem_filter.mpr ⟨hy_mem, by dsimp only [a]; rw [Nat.mod_mod]⟩
  have hsum2 : ∑ m ∈ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m q),
      (stdWeightVal .liouville m : ℂ) * F m = (stdWeightVal .liouville N : ℂ) * (M : ℂ) := by
    rw [Finset.sum_eq_single N]
    · dsimp only [F, N]; rw [if_neg (lt_irrefl _)]
    · intro m hm hne
      have hmle : m ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have hmlt : m < b ^ k := lt_of_le_of_ne hmle hne
      dsimp only [F]; rw [if_pos hmlt, mul_zero]
    · intro hnot
      exfalso; apply hnot
      exact Finset.mem_filter.mpr ⟨hy_mem, hN_cop_q⟩
  have hdelta_eq : deltaAP (stdWeightVal .liouville) F N q a =
      (1 - ((Nat.totient q : ℂ)⁻¹)) * ((stdWeightVal .liouville N : ℂ) * (M : ℂ)) := by
    unfold deltaAP; rw [hsum1, hsum2]; ring
  have hliouv_norm : ‖(stdWeightVal .liouville N : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    simp [stdWeightVal]
  have hphi_ge2 : (2 : ℝ) ≤ (Nat.totient q : ℝ) := by
    rw [Nat.totient_prime hq_prime]; exact_mod_cast (by omega : 2 ≤ q - 1)
  have hfac_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - ((Nat.totient q : ℂ)⁻¹)‖ := by
    have hreal : (1 : ℂ) - ((Nat.totient q : ℂ)⁻¹) = (((1 : ℝ) - ((Nat.totient q : ℝ)⁻¹) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
    have hinv_le : ((Nat.totient q : ℝ)⁻¹) ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hpos : 0 ≤ 1 - ((Nat.totient q : ℝ)⁻¹) := by linarith
    rw [abs_of_nonneg hpos]; linarith
  have hnorm_ge : M / 2 ≤ ‖deltaAP (stdWeightVal .liouville) F N q a‖ := by
    rw [hdelta_eq, norm_mul, norm_mul, hliouv_norm, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hM_pos]
    nlinarith
  have hcontra : RHS < M / 2 := by
    dsimp only [M]; linarith [le_max_right (0 : ℝ) RHS]
  linarith

/-- **Repaired Spec 7 (`cor:large-base-full`(b))**:
Identical to frozen `Spec_cor_large_base_full_b`, except `isModRDigitFn` is supplemented by
`‖F (b ^ L)‖ ≤ 1` (equivalently `∀ n ≤ b ^ L, ‖F n‖ ≤ 1`, fixing the `N = b^k` off-by-one bug). -/
def Spec_cor_large_base_full_b_repaired
    (weightVal : ArithWeight → ℕ → ℝ)
    (f : ArithWeight)
    (r b : ℕ) (hr : 2 ≤ r) (hb : 2 * r < b)
    (θ ε δ_star A₀ : ℝ)
    (hθ : 1 / 3 < θ ∧ θ < 4 / 9)
    (hε : 0 < ε ∧ ε < min (4 / 9 - θ) (1 / 10))
    (hδ : 0 < δ_star ∧ δ_star ≤ 1 / 20)
    (hcond1 : 2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) < 1 / 20)
    (hcond2 : ((1 / 2) * Real.log (r : ℝ) + Real.log (Mp b 1)) / Real.log (b : ℝ) < (1 / 2) * δ_star)
    (hA₀ : 0 < A₀) : Prop :=
  let W := rad (b * r)
  ∃ (C : ℝ), 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
    ∀ F : ℕ → ℂ, isModRDigitFn b r L F → ‖F (b ^ L)‖ ≤ 1 →
      ∑ q ∈ (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter (fun q => Nat.Coprime q W),
        maxAPMod N q (deltaAP (weightVal f) F) ≤
          C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀)

/-- **Atomic Paper 1 Residual for Spec 7 (`prop:term-full` nonzero low-height frequencies)**:
Uniform log-power AP discrepancy bound for the nonzero low-height Fourier component
`H_low^{≠ 0}(b^L, (b^L)^{σ₀})` of any `isModRDigitFn b r L F` over `(q, rad(br)) = 1`, `q ≤ N^θ`. -/
def Hyp_LowHeight_ModR (θ σ₀ : ℝ) : Prop :=
  ∀ (f : ArithWeight) (r b : ℕ), 2 ≤ r → 2 * r < b →
    2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) < 1 / 20 →
    ∀ (A₀ : ℝ), 0 < A₀ →
      let W := rad (b * r)
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        let L := Nat.ceil (Real.log (N : ℝ) / Real.log (b : ℝ))
        let P := b ^ L
        ∀ F : ℕ → ℂ, isModRDigitFn b r L F →
          let H_low_nz : Finset ℕ := (Finset.range P).filter
            (fun (h : ℕ) => h ≠ 0 ∧ ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
          let F_low_nz : ℕ → ℂ := fun n =>
            ∑ h ∈ H_low_nz, dft P F h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
          ∑ q ∈ (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter (fun q => Nat.Coprime q W),
            maxAPMod N q (deltaAP (stdWeightVal f) F_low_nz) ≤
              C * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀)

/-- **Spec 7 (Repaired) Full Assembly (`cor:large-base-full`(b))**:
From `RedM.WeilKloosterman` + `Pub_BombieriVinogradov` + `Hyp_LowHeight_ModR θ σ₀`,
there exists a uniform `δ_star(θ, σ₀) ∈ (0, 1/20]` such that
`Spec_cor_large_base_full_b_repaired` holds for all `r ≥ 2`, `b > 2r` satisfying the two
log conditions and all `A₀ > 0`. -/
theorem spec7_repaired_of_weil_bv_and_low_height
    (hW : DigitSums.H1.RedM.WeilKloosterman)
    (hBV : Pub_BombieriVinogradov)
    (θ ε σ₀ : ℝ) (hθ : 1 / 3 < θ ∧ θ < 4 / 9)
    (hε : 0 < ε ∧ ε < min (4 / 9 - θ) (1 / 10))
    (hσ₀ : 0 < σ₀ ∧ σ₀ < 1 / 2)
    (hLow : Hyp_LowHeight_ModR θ σ₀) :
    ∃ (δ_star : ℝ) (hδ : 0 < δ_star ∧ δ_star ≤ 1 / 20),
      ∀ (f : ArithWeight) (r b : ℕ) (hr : 2 ≤ r) (hb : 2 * r < b)
        (hcond1 : 2 * Real.log ((r : ℝ) * (5 + Real.log (b : ℝ))) / Real.log (b : ℝ) < 1 / 20)
        (hcond2 : ((1 / 2) * Real.log (r : ℝ) + Real.log (Mp b 1)) / Real.log (b : ℝ) < (1 / 2) * δ_star)
        (A₀ : ℝ) (hA₀ : 0 < A₀),
        Spec_cor_large_base_full_b_repaired stdWeightVal f r b hr hb θ ε δ_star A₀
          hθ hε hδ hcond1 hcond2 hA₀ := by
  rcases spec7_high_freq_of_weil hW θ σ₀ hθ hσ₀ with ⟨δ_star, hδ_star, hHigh⟩
  refine ⟨δ_star, hδ_star, fun f r b hr hb hcond1 hcond2 A₀ hA₀ => ?_⟩
  rcases hHigh f r b hr hb hcond2 A₀ hA₀ with ⟨C₁, hC₁, hB₁⟩
  rcases spec7_zero_freq_of_bv hBV f θ A₀ (by linarith) (by linarith) hA₀ with ⟨C₀, hC₀, hB₀⟩
  rcases hLow f r b hr hb hcond1 A₀ hA₀ with ⟨C₂, hC₂, hB₂⟩
  rcases power_saving_le_log_power (c := 1 / 4) (by norm_num) hA₀ with ⟨K_bd, hK_bd, hLogBd⟩
  refine ⟨C₁ + C₀ + C₂ + 20 * K_bd, by positivity, ?_⟩
  intro N hN L F hF hFP_le
  set P := b ^ L
  have hb2 : 2 ≤ b := by omega
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
  have hP_pos : 0 < P := pow_pos (by omega) L
  have hNP : N ≤ P := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have h1 : Real.log (N : ℝ) ≤ (L : ℝ) * Real.log (b : ℝ) :=
      (div_le_iff₀ hlogb_pos).mp (Nat.le_ceil _)
    have h2 : (N : ℝ) ≤ (P : ℝ) := by
      dsimp only [P]
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (b : ℝ))]
      calc (N : ℝ) = Real.exp (Real.log (N : ℝ)) := (Real.exp_log hNpos).symm
        _ ≤ Real.exp (Real.log (b : ℝ) * (L : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    exact_mod_cast h2
  set H_high : Finset ℕ := (Finset.range P).filter
    (fun (h : ℕ) => heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
  set H_low_nz : Finset ℕ := (Finset.range P).filter
    (fun (h : ℕ) => h ≠ 0 ∧ ¬ heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀))
  have h0_not_high : 0 ∉ H_high := by
    simp only [H_high, Finset.mem_filter, Finset.mem_range, not_and]
    intro _ hht
    unfold heightAtLeast at hht
    have hP2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (le_trans hN hNP)
    have hPσ_gt1 : 1 < (P : ℝ) ^ σ₀ := Real.one_lt_rpow (by linarith) hσ₀.1
    have hlt := hht 1 le_rfl
    simp [DigitSums.H1.Spec.dnint] at hlt
    linarith
  let F_high : ℕ → ℂ := fun n => ∑ h ∈ H_high, dft P F h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
  let F_0 : ℕ → ℂ := fun _ => dft P F 0
  let F_low_nz : ℕ → ℂ := fun n => ∑ h ∈ H_low_nz, dft P F h * SpecB7LargeBase.e ((h : ℝ) * (n : ℝ) / (P : ℝ))
  have hsplit : ∀ n < P, F n = F_high n + F_0 n + F_low_nz n := by
    intro n hn
    rw [dft_inversion hP_pos F hn]
    have h0term : dft P F 0 * SpecB7LargeBase.e (((0 : ℕ) : ℝ) * (n : ℝ) / (P : ℝ)) = F_0 n := by
      simp [F_0, SpecB7LargeBase.e]
    have hdisj1 : Disjoint H_high ({0} : Finset ℕ) := by
      rw [Finset.disjoint_singleton_right]; exact h0_not_high
    have hdisj2 : Disjoint (H_high ∪ {0}) H_low_nz := by
      rw [Finset.disjoint_left]
      intro h h1 h2
      have h2' := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hh | h0
      · exact h2'.2 (Finset.mem_filter.mp hh).2
      · exact h2'.1 (Finset.mem_singleton.mp h0)
    have hunion : (H_high ∪ {0}) ∪ H_low_nz = Finset.range P := by
      ext h
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, H_high, H_low_nz]
      constructor
      · rintro ((⟨hr, _⟩ | rfl) | ⟨hr, _⟩)
        · exact hr
        · exact Finset.mem_range.mpr hP_pos
        · exact hr
      · intro hr
        by_cases hh : heightAtLeast (P : ℝ) ((h : ℝ) / (P : ℝ)) ((P : ℝ) ^ σ₀)
        · exact Or.inl (Or.inl ⟨hr, hh⟩)
        · by_cases h0 : h = 0
          · exact Or.inl (Or.inr h0)
          · exact Or.inr ⟨hr, h0, hh⟩
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton, h0term]
  let z_bd : ℂ := F P - (F_high P + F_0 P + F_low_nz P)
  let F_bd : ℕ → ℂ := fun n => if n = P then z_bd else 0
  have hsplit_all : ∀ n ∈ Finset.Icc 1 N, F n = F_high n + F_0 n + F_low_nz n + F_bd n := by
    intro n hn
    have hnle : n ≤ P := le_trans (Finset.mem_Icc.mp hn).2 hNP
    by_cases hlt : n < P
    · dsimp only [F_bd]; rw [if_neg (ne_of_lt hlt), add_zero]; exact hsplit n hlt
    · have heq : n = P := by omega
      subst heq; dsimp only [F_bd, z_bd]; rw [if_pos rfl]; ring
  have hbd_norm : ‖z_bd‖ ≤ 2 := by
    dsimp only [z_bd]
    have h0 : F_high P + F_0 P + F_low_nz P = F 0 := by
      have hper : ∀ h : ℕ, SpecB7LargeBase.e ((h : ℝ) * (P : ℝ) / (P : ℝ)) =
          SpecB7LargeBase.e ((h : ℝ) * ((0 : ℕ) : ℝ) / (P : ℝ)) := by
        intro h
        have hP0 : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hP_pos)
        have h1 : (h : ℝ) * (P : ℝ) / (P : ℝ) = ((h : ℤ) : ℝ) := by field_simp; simp
        rw [h1, spec_e_int]; simp [SpecB7LargeBase.e]
      have h1 : F_high P = F_high 0 := Finset.sum_congr rfl fun h _ => by rw [hper h]
      have h2 : F_low_nz P = F_low_nz 0 := Finset.sum_congr rfl fun h _ => by rw [hper h]
      rw [h1, h2]; exact (hsplit 0 hP_pos).symm
    rw [h0]
    refine (norm_sub_le _ _).trans ?_
    have hF0 := hF.1 0 hP_pos
    linarith
  set Q_cop := (Finset.Icc 1 (Nat.floor ((N : ℝ) ^ θ))).filter (fun q => Nat.Coprime q (rad (b * r)))
  have htri : ∑ q ∈ Q_cop, maxAPMod N q (deltaAP (stdWeightVal f) F) ≤
      (∑ q ∈ Q_cop, maxAPMod N q (deltaAP (stdWeightVal f) F_high)) +
      (∑ q ∈ Q_cop, maxAPMod N q (deltaAP (stdWeightVal f) F_0)) +
      (∑ q ∈ Q_cop, maxAPMod N q (deltaAP (stdWeightVal f) F_low_nz)) +
      (∑ q ∈ Q_cop, maxAPMod N q (deltaAP (stdWeightVal f) F_bd)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q _ => maxAPMod_deltaAP_tri4 _ F F_high F_0 F_low_nz F_bd N q hsplit_all
  have h1 : ∑ q ∈ Q_cop, maxAPMod N q (deltaAP (stdWeightVal f) F_high) ≤
      C₁ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by
    refine le_trans ?_ (hB₁ N hN F hF)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
      maxAPMod_nonneg N q _
  have h0 : ∑ q ∈ Q_cop, maxAPMod N q (deltaAP (stdWeightVal f) F_0) ≤
      C₀ * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by
    refine le_trans ?_ (hB₀ N P hN hP_pos F hF.1)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ =>
      maxAPMod_nonneg N q _
  have h2 := hB₂ N hN F hF
  have h3 : ∑ q ∈ Q_cop, maxAPMod N q (deltaAP (stdWeightVal f) F_bd) ≤
      20 * K_bd * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by
    have hdelta_bd : ∑ q ∈ Q_cop, maxAPMod N q (deltaAP (stdWeightVal f) F_bd) ≤
        2 * ∑ q ∈ Q_cop, maxAPMod N q (sumAP (stdWeightVal f) F_bd) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun q hq =>
        maxAPMod_deltaAP_le_two_sumAP N q
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1 (stdWeightVal f) F_bd
    have hsum_bd := sum_maxAPMod_boundary_point (P := P) f hN hθ.2 hbd_norm Q_cop (Finset.filter_subset _ _)
    have hlog_bd := hLogBd N hN
    calc ∑ q ∈ Q_cop, maxAPMod N q (deltaAP (stdWeightVal f) F_bd)
        ≤ 2 * (10 * (N : ℝ) ^ (1 - (1 / 4 : ℝ))) := by linarith
      _ = 20 * (N : ℝ) ^ (1 - (1 / 4 : ℝ)) := by ring
      _ ≤ 20 * (K_bd * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀)) := by linarith
      _ = 20 * K_bd * (N : ℝ) * (Real.log (N : ℝ)) ^ (-A₀) := by ring
  linarith

end B7LargeBaseWire

#print axioms B7LargeBaseWire.isModRDigitFn_dft_l1_le
#print axioms B7LargeBaseWire.spec6_high_freq_of_weil
#print axioms B7LargeBaseWire.spec6_of_weil_and_low_height
#print axioms B7LargeBaseWire.spec2_high_freq_of_weil
#print axioms B7LargeBaseWire.spec2_of_weil_and_low_height
#print axioms B7LargeBaseWire.spec7_high_freq_of_weil
#print axioms B7LargeBaseWire.spec7_zero_freq_of_bv
#print axioms B7LargeBaseWire.spec7_frozen_false_liouville
#print axioms B7LargeBaseWire.spec7_repaired_of_weil_bv_and_low_height
