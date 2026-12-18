import Mathlib
import DigitSums.H1A.Spec
import DigitSums.H1A.InternalSpecs
import DigitSums.H1A.Walsh
import DigitSums.H1A.PrefixBridge

/-!
# H1 §2 Descent: Deduction of `D40Bridge.independentPrefixes` and `DigitSums.H1A.Spec.thm_main`

Implements task T-H1b: proves `independentPrefixes_of_estimates` from the
frozen `Spec.D40d` (`prop_box`, `lem_restriction`, `prop_sampler`, `prop_gap`)
and `Spec.D40c` (`lem_mass`, `lem_walsh`) specifications, and chains with
`D40Bridge.thm_main_part_prefix` to prove `DigitSums.H1A.Spec.thm_main`.

Includes an explicit primitive-recursive (hence `Computable`) scale function
`k : ℕ → ℕ` constructed from the effective witnesses of `prop_box` and
`prop_sampler`, the unconditional effective `D40cWalsh.lem_walsh_effective`,
and the absolute constants of `prop_gap`.
-/


namespace H1Descent

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40cWalsh
open scoped BigOperators Classical

/-- Sign multiplicativity on `ZMod 2` (repair added in Q9117 for the current Mathlib). -/
theorem zmod2_sign_mul (s1 s2 : ZMod 2) :
    ((if s1 = 0 then (1 : ℂ) else -1) * (if s2 = 0 then 1 else -1)) = if s1 + s2 = 0 then 1 else -1 := by
  have h01 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  by_cases h1 : s1 = 0 <;> by_cases h2 : s2 = 0
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]
  · rw [h01 s1 h1, h01 s2 h2]; simp [show (1 : ZMod 2) + 1 = 0 by decide]

/-- `x ≤ e^{x/4}` for `x ≥ 64` (repair helper added in Q9117). -/
theorem q_le_exp_quarter {x : ℝ} (hx : 64 ≤ x) : x ≤ Real.exp (x / 4) := by
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x / 4 by linarith)
  nlinarith

/-- `e^{n/2} ≤ 2^n` (repair helper added in Q9117). -/
theorem q_exp_half_le_two_pow (n : ℕ) : Real.exp ((n : ℝ) / 2) ≤ (2 : ℝ) ^ n := by
  rw [show (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) by
    rw [← Real.log_pow, Real.exp_log (by positivity)]]
  apply Real.exp_le_exp.mpr
  have := Real.log_two_gt_d9
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith

/-- Walsh characters are multiplicative in the mask (repair added in Q9117). -/
theorem walshChar_add_q {n : ℕ} (S T x : Word n) :
    walshChar (S + T) x = walshChar S x * walshChar T x := by
  unfold walshChar dotF2
  have h : (∑ i : Fin n, (S + T) i * x i) = (∑ i, S i * x i) + ∑ i, T i * x i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp [add_mul]
  rw [h]; exact (zmod2_sign_mul _ _).symm

noncomputable section

/-! ## Section 1: Elementary analytic & arithmetic bounds -/

lemma Z_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Z n := by
  unfold Z
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  positivity

lemma Z_mul_log {n : ℕ} (hn : 1 ≤ n) : Z n * Real.log (2 * (n : ℝ)) = gapY n := by
  unfold Z gapY
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hsplit : Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) =
      Real.log (2 * (n : ℝ)) ^ (3 / 4 : ℝ) * Real.log (2 * (n : ℝ)) := by
    conv_rhs => arg 2; rw [← Real.rpow_one (Real.log (2 * (n : ℝ)))]
    rw [← Real.rpow_add hlog]
    norm_num
  rw [hsplit]
  have hne : Real.log (2 * (n : ℝ)) ≠ 0 := ne_of_gt hlog
  field_simp [hne]

lemma Z_shell_lower {n m : ℕ} (hn : 4 ≤ n) (hm : n / 2 ≤ m) (hmn : m ≤ n) :
    Z n / 2 ≤ Z m := by
  unfold Z
  have hm1 : 1 ≤ m := by omega
  have hn' : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hhalf : (n : ℝ) / 3 ≤ (m : ℝ) := by
    have : n ≤ 3 * m := by omega
    have hcast : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast this
    linarith
  have hlog_m : 0 < Real.log (2 * (m : ℝ)) := Real.log_pos (by linarith)
  have hlog_le : Real.log (2 * (m : ℝ)) ≤ Real.log (2 * (n : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hden_le : Real.log (2 * (m : ℝ)) ^ (7 / 4 : ℝ) ≤ Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) :=
    Real.rpow_le_rpow hlog_m.le hlog_le (by norm_num)
  have hnum_ge : (n : ℝ) ^ (1 / 4 : ℝ) / 2 ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h2 : (1 / 2 : ℝ) ^ (4 : ℕ) ≤ 1 / 3 := by norm_num
    have h1 : ((n : ℝ) ^ (1 / 4 : ℝ) / 2) ^ (4 : ℕ) ≤ ((m : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_natCast ((m : ℝ) ^ _),
          ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith)]
      norm_num
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0)).mp h1
  have hlog_n : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  calc (n : ℝ) ^ (1 / 4 : ℝ) / Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) / 2
      = ((n : ℝ) ^ (1 / 4 : ℝ) / 2) / Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) := by ring
    _ ≤ (m : ℝ) ^ (1 / 4 : ℝ) / Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) :=
        div_le_div_of_nonneg_right hnum_ge (by positivity)
    _ ≤ (m : ℝ) ^ (1 / 4 : ℝ) / Real.log (2 * (m : ℝ)) ^ (7 / 4 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le

lemma weightDn_abs_le {n m : ℕ} (hm : m < 2 ^ n) : |weightDn m| ≤ (n : ℝ) + 2 := by
  unfold weightDn
  have hv_nn : 0 ≤ ArithmeticFunction.vonMangoldt m :=
    ArithmeticFunction.vonMangoldt_nonneg
  have hv_le : ArithmeticFunction.vonMangoldt m ≤ (n : ℝ) := by
    by_cases hm0 : m = 0
    · subst hm0; norm_num [weightDn]
    · calc ArithmeticFunction.vonMangoldt m
          ≤ Real.log (m : ℝ) := ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log ((2 : ℝ) ^ n) := by
            apply Real.log_le_log (by positivity)
            exact_mod_cast le_of_lt hm
        _ = (n : ℝ) * Real.log 2 := Real.log_pow 2 n
        _ ≤ (n : ℝ) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
            linarith [Real.log_two_lt_d9]
        _ = (n : ℝ) := mul_one _
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma norm_phaseVal {n : ℕ} (P : Phase n) (x : Word n) : ‖phaseVal P x‖ = 1 := by
  unfold phaseVal
  exact Circle.norm_coe _

lemma trivial_cellSum_bound {n : ℕ} (l : ℕ) (P : Label → Phase n) (T : Label → ℕ) :
    ∑ z ∈ cells n l, ‖cellSum l z (P z) 0 (T z)‖ ≤ (n : ℝ) + 2 := by
  have h1 : ∀ z ∈ cells n l,
      ‖cellSum l z (P z) 0 (T z)‖ ≤
        ∑ m ∈ (range (2 ^ n)).filter (fun m => label n l m = z),
          ((n : ℝ) + 2) / (2 : ℝ) ^ n := by
    intro z _
    unfold cellSum
    calc ‖∑ m ∈ (range (2 ^ n)).filter (fun m => label n l m = z), inInterval (P z) 0 (T z) m‖
        ≤ ∑ m ∈ (range (2 ^ n)).filter (fun m => label n l m = z), ‖inInterval (P z) 0 (T z) m‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ (range (2 ^ n)).filter (fun m => label n l m = z), ((n : ℝ) + 2) / (2 : ℝ) ^ n := by
          apply Finset.sum_le_sum; intro m hm
          have hm_lt : m < 2 ^ n := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
          unfold inInterval
          split_ifs
          · unfold term
            rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_eq_abs, Circle.norm_coe, mul_one]
            exact div_le_div_of_nonneg_right (weightDn_abs_le hm_lt) (by positivity)
          · rw [norm_zero]; positivity
  calc ∑ z ∈ cells n l, ‖cellSum l z (P z) 0 (T z)‖
      ≤ ∑ z ∈ cells n l, ∑ m ∈ (range (2 ^ n)).filter (fun m => label n l m = z),
          ((n : ℝ) + 2) / (2 : ℝ) ^ n := Finset.sum_le_sum h1
    _ = ∑ m ∈ range (2 ^ n), ((n : ℝ) + 2) / (2 : ℝ) ^ n :=
        Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem (label n l) hm) _
    _ = (n : ℝ) + 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp

/-- Complex rotation trick: `∑ z ∈ S, ‖v z‖ = ‖∑ z ∈ S, rot z * v z‖` with `‖rot z‖ ≤ 1`. -/
lemma sum_norm_eq_norm_sum_rot {ι : Type*} (S : Finset ι) (v : ι → ℂ) :
    ∃ rot : ι → ℂ, (∀ z ∈ S, ‖rot z‖ ≤ 1) ∧
      ∑ z ∈ S, ‖v z‖ = ‖∑ z ∈ S, rot z * v z‖ := by
  let rot : ι → ℂ := fun z => if v z = 0 then 0 else starRingEnd ℂ (v z) / ((‖v z‖ : ℝ) : ℂ)
  refine ⟨rot, ?_, ?_⟩
  · intro z _
    dsimp only [rot]
    split_ifs with hz
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hz)]
  · have hterm : ∀ z ∈ S, rot z * v z = ((‖v z‖ : ℝ) : ℂ) := by
      intro z _
      dsimp only [rot]
      split_ifs with hz
      · simp [hz]
      · rw [div_mul_eq_mul_div, Complex.conj_mul']
        have hnz : ((‖v z‖ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        field_simp [hnz]
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg (fun z _ => norm_nonneg _))]

/-- Even prime powers in `[0, 2^n)` contribute at most `n / 2^n` after normalization. -/
lemma even_part_bound {n : ℕ} (L U : ℕ) (f : ℕ → ℂ) (hf : ∀ m, ‖f m‖ ≤ 1) :
    ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
        ((weightDn m : ℝ) : ℂ) * f m) / (2 : ℂ) ^ n‖ ≤ (n : ℝ) / (2 : ℝ) ^ n := by
  rw [norm_div, norm_pow, Complex.norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : ‖∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
      ((weightDn m : ℝ) : ℂ) * f m‖ ≤
      ∑ m ∈ (range (2 ^ n)).filter (fun m => m % 2 = 0), |weightDn m| := by
    calc _ ≤ ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
            ‖((weightDn m : ℝ) : ℂ) * f m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0), |weightDn m| := by
          apply Finset.sum_le_sum; intro m _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (hf m)
      _ ≤ ∑ m ∈ (range (2 ^ n)).filter (fun m => m % 2 = 0), |weightDn m| := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm; simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.2.2⟩
          · intro _ _ _; exact abs_nonneg _
  -- Every even `m < 2^n` with `weightDn m ≠ 0` is `2^r` for some `1 ≤ r < n`, with `|weightDn (2^r)| = log 2 ≤ 1`.
  have h2 : ∑ m ∈ (range (2 ^ n)).filter (fun m => m % 2 = 0), |weightDn m| ≤ (n : ℝ) := by
    have hsub : ((range (2 ^ n)).filter (fun m => m % 2 = 0)).filter (fun m => weightDn m ≠ 0) ⊆
        (range n).image (fun r => 2 ^ r) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      obtain ⟨⟨hm_lt, hm_even⟩, hm_nz⟩ := hm
      have hvm : ArithmeticFunction.vonMangoldt m ≠ 0 := by
        unfold weightDn at hm_nz
        have : m % 2 ≠ 1 := by omega
        simp [this] at hm_nz
        exact hm_nz
      have hpp : IsPrimePow m := by
        by_contra h
        exact hvm (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h)
      rcases hpp with ⟨p, k, hp, hk, hpk⟩
      have hp2 : p = 2 := by
        have h2dvd : 2 ∣ m := Nat.dvd_of_mod_eq_zero hm_even
        rw [← hpk] at h2dvd
        have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
        have hp_prime : Nat.Prime p := hp.nat_prime
        rcases hp_prime.eq_one_or_self_of_dvd 2 h2p with h1 | h2
        · omega
        · exact h2.symm
      rw [hp2] at hpk
      have hk_lt : k < n := by
        by_contra hge
        have : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, hpk⟩
    have hsum_eq : ∑ m ∈ (range (2 ^ n)).filter (fun m => m % 2 = 0), |weightDn m| =
        ∑ m ∈ ((range (2 ^ n)).filter (fun m => m % 2 = 0)).filter (fun m => weightDn m ≠ 0),
          |weightDn m| := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro m hm hnot
      simp only [Finset.mem_filter, not_and, not_not] at hnot
      have hm' := Finset.mem_filter.mp hm
      simp [hnot hm']
    rw [hsum_eq]
    calc _ ≤ ∑ m ∈ (range n).image (fun r => 2 ^ r), (1 : ℝ) := by
          calc _ ≤ ∑ m ∈ ((range (2 ^ n)).filter (fun m => m % 2 = 0)).filter
                  (fun m => weightDn m ≠ 0), (1 : ℝ) := by
                apply Finset.sum_le_sum; intro m hm
                have hmem := hsub hm
                rcases Finset.mem_image.mp hmem with ⟨r, hr, rfl⟩
                have hm_even : (2 ^ r) % 2 = 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
                unfold weightDn
                have : (2 ^ r) % 2 ≠ 1 := by omega
                simp only [this, ↓reduceIte, sub_zero]
                rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                by_cases hr0 : r = 0
                · subst hr0; simp at hm_even
                · rw [ArithmeticFunction.vonMangoldt_apply_pow hr0,
                      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
                  norm_num; linarith [Real.log_two_lt_d9]
            _ ≤ ∑ _m ∈ (range n).image (fun r => 2 ^ r), (1 : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by norm_num)
      _ ≤ (n : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_range n))
  exact le_trans h1 h2

/-- Effective lower bound `n^{1/8} ≤ 1024 * Z n` for all `n ≥ 1`. -/
lemma Z_ge_rpow_eighth {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / 8 : ℝ) ≤ 1024 * Z n := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hbase := Real.log_le_rpow_div (x := 2 * (n : ℝ)) (by positivity) (show (0 : ℝ) < 1 / 14 by norm_num)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn0.le] at hbase
  have h2pow : (2 : ℝ) ^ (1 / 14 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 14 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hlog_le : Real.log (2 * (n : ℝ)) ≤ 28 * (n : ℝ) ^ (1 / 14 : ℝ) := by
    have h1 : (2 : ℝ) ^ (1 / 14 : ℝ) * (n : ℝ) ^ (1 / 14 : ℝ) / (1 / 14) =
        14 * (2 : ℝ) ^ (1 / 14 : ℝ) * (n : ℝ) ^ (1 / 14 : ℝ) := by ring
    have h2 : 14 * (2 : ℝ) ^ (1 / 14 : ℝ) ≤ 28 := by linarith
    nlinarith [Real.rpow_nonneg hn0.le (1 / 14 : ℝ)]
  have h28 : (28 : ℝ) ^ (7 / 4 : ℝ) ≤ 1024 := by
    have h1 : (28 : ℝ) ^ (7 / 4 : ℝ) ≤ (32 : ℝ) ^ (7 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have h2 : (32 : ℝ) ^ (7 / 4 : ℝ) ≤ (32 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (32 : ℝ) ^ (2 : ℝ) = 1024 := by norm_num
    linarith
  have hden : Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) ≤ 1024 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    calc Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ)
        ≤ (28 * (n : ℝ) ^ (1 / 14 : ℝ)) ^ (7 / 4 : ℝ) :=
          Real.rpow_le_rpow hlog.le hlog_le (by norm_num)
      _ = (28 : ℝ) ^ (7 / 4 : ℝ) * ((n : ℝ) ^ (1 / 14 : ℝ)) ^ (7 / 4 : ℝ) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = (28 : ℝ) ^ (7 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_mul hn0.le]; norm_num
      _ ≤ 1024 * (n : ℝ) ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right h28 (by positivity)
  unfold Z
  rw [← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hlog _)]
  calc (n : ℝ) ^ (1 / 8 : ℝ) * Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ)
      ≤ (n : ℝ) ^ (1 / 8 : ℝ) * (1024 * (n : ℝ) ^ (1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
    _ = 1024 * ((n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) := by ring
    _ = 1024 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hn0]; norm_num

/-- Effective upper bound `log (2 n) ≤ 32 * n^{1/16}` for all `n ≥ 1`. -/
lemma log_le_rpow_sixteenth {n : ℕ} (hn : 1 ≤ n) :
    Real.log (2 * (n : ℝ)) ≤ 32 * (n : ℝ) ^ (1 / 16 : ℝ) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hbase := Real.log_le_rpow_div (x := 2 * (n : ℝ)) (by positivity) (show (0 : ℝ) < 1 / 16 by norm_num)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn0.le] at hbase
  have h2pow : (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 16 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h1 : (2 : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) / (1 / 16) =
      16 * (2 : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := by ring
  nlinarith [Real.rpow_nonneg hn0.le (1 / 16 : ℝ)]

/-- Finite product-probability lifting of a uniform bound over `‖sc z‖ ≤ 1` to arbitrary
per-cell `ℓ¹`-combinations of total mass `≤ M`. -/
lemma norm_sum_l1_le_of_uniform {Z_set : Finset Label} {ι : Label → Finset ℕ}
    {c : Label → ℕ → ℂ} {A : Label → ℕ → ℂ} {M ε : ℝ}
    (hM : 0 < M) (hε : 0 ≤ ε)
    (hmass : ∀ z ∈ Z_set, ∑ α ∈ ι z, ‖c z α‖ ≤ M)
    (hunif : ∀ (sc : Label → ℂ) (pick : Label → ℕ),
      (∀ z ∈ Z_set, ‖sc z‖ ≤ 1) →
      (∀ z ∈ Z_set, sc z ≠ 0 → pick z ∈ ι z) →
      ‖∑ z ∈ Z_set, sc z * A z (pick z)‖ ≤ ε) :
    ‖∑ z ∈ Z_set, ∑ α ∈ ι z, c z α * A z α‖ ≤ M * ε := by
  -- For each `z ∈ Z_set`, define a finite probability distribution `w z` on `K z := (ι z).image some ∪ {none}`.
  let K : Label → Finset (Option ℕ) := fun z => (ι z).image some ∪ {none}
  let w : Label → Option ℕ → ℝ := fun z x =>
    match x with
    | some α => ‖c z α‖ / M
    | none => 1 - (∑ α ∈ ι z, ‖c z α‖) / M
  let u : Label → Option ℕ → ℂ := fun z x =>
    match x with
    | some α => if c z α = 0 then 0 else c z α / ((‖c z α‖ : ℝ) : ℂ)
    | none => 0
  let A' : Label → Option ℕ → ℂ := fun z x =>
    match x with
    | some α => A z α
    | none => 0
  have hw_nn : ∀ z ∈ Z_set, ∀ x ∈ K z, 0 ≤ w z x := by
    intro z hz x _
    cases x with
    | none =>
      dsimp only [w]
      have hle : (∑ α ∈ ι z, ‖c z α‖) / M ≤ 1 := (div_le_one hM).mpr (hmass z hz)
      linarith
    | some α => dsimp only [w]; positivity
  have hw_sum : ∀ z ∈ Z_set, ∑ x ∈ K z, w z x = 1 := by
    intro z _
    have hdisj : Disjoint ((ι z).image some) ({none} : Finset (Option ℕ)) := by
      rw [Finset.disjoint_singleton_right]; simp
    dsimp only [K]
    rw [Finset.sum_union hdisj, Finset.sum_singleton, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    dsimp only [w]
    rw [← Finset.sum_div]; ring
  have hcell_id : ∀ z ∈ Z_set,
      ∑ x ∈ K z, ((w z x : ℝ) : ℂ) * (u z x * A' z x) =
        ((1 / M : ℝ) : ℂ) * ∑ α ∈ ι z, c z α * A z α := by
    intro z _
    have hdisj : Disjoint ((ι z).image some) ({none} : Finset (Option ℕ)) := by
      rw [Finset.disjoint_singleton_right]; simp
    dsimp only [K]
    rw [Finset.sum_union hdisj, Finset.sum_singleton, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    dsimp only [w, u, A']
    simp only [zero_mul, mul_zero, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro α _
    by_cases hc0 : c z α = 0
    · simp [hc0]
    · simp only [hc0, ↓reduceIte]
      have hnz : ((‖c z α‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc0)
      have hMnz : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hM)
      push_cast; field_simp [hnz, hMnz]
  -- Finite product space `Ω = ∀ z : Z_set, K z`
  let Ω : Finset (∀ z : {z // z ∈ Z_set}, Option ℕ) := Fintype.piFinset (fun z => K z.1)
  let P : (∀ z : {z // z ∈ Z_set}, Option ℕ) → ℝ := fun ω => ∏ z : {z // z ∈ Z_set}, w z.1 (ω z)
  have hP_nn : ∀ ω ∈ Ω, 0 ≤ P ω := fun ω hω =>
    Finset.prod_nonneg (fun z _ => hw_nn z.1 z.2 (ω z) (Fintype.mem_piFinset.mp hω z))
  have hP_sum : ∑ ω ∈ Ω, P ω = 1 := by
    dsimp only [Ω, P]
    rw [← Finset.prod_univ_sum]
    exact Finset.prod_eq_one (fun z _ => hw_sum z.1 z.2)
  -- Marginal identity for each `z₀ : {z // z ∈ Z_set}`
  have hmarg : ∀ z₀ : {z // z ∈ Z_set},
      ∑ ω ∈ Ω, ((P ω : ℝ) : ℂ) * (u z₀.1 (ω z₀) * A' z₀.1 (ω z₀)) =
        ((1 / M : ℝ) : ℂ) * ∑ α ∈ ι z₀.1, c z₀.1 α * A z₀.1 α := by
    intro z₀
    have hfactor : ∀ ω : (∀ z : {z // z ∈ Z_set}, Option ℕ),
        ((P ω : ℝ) : ℂ) * (u z₀.1 (ω z₀) * A' z₀.1 (ω z₀)) =
          ∏ z : {z // z ∈ Z_set},
            if z = z₀ then ((w z.1 (ω z) : ℝ) : ℂ) * (u z.1 (ω z) * A' z.1 (ω z))
            else ((w z.1 (ω z) : ℝ) : ℂ) := by
      intro ω
      dsimp only [P]
      rw [Complex.ofReal_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ z₀)]
      conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z₀)]
      simp only [↓reduceIte]
      have hprod_rest : ∏ z ∈ Finset.univ.erase z₀, ((w z.1 (ω z) : ℝ) : ℂ) =
          ∏ z ∈ Finset.univ.erase z₀,
            if z = z₀ then ((w z.1 (ω z) : ℝ) : ℂ) * (u z.1 (ω z) * A' z.1 (ω z))
            else ((w z.1 (ω z) : ℝ) : ℂ) := by
        apply Finset.prod_congr rfl; intro z hz
        simp [(Finset.mem_erase.mp hz).1]
      rw [← hprod_rest]; ring
    simp_rw [hfactor]
    dsimp only [Ω]
    rw [← Finset.prod_univ_sum (fun z => K z.1) (fun z a =>
      if z = z₀ then ((w z.1 a : ℝ) : ℂ) * (u z.1 a * A' z.1 a) else ((w z.1 a : ℝ) : ℂ)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ z₀)]
    simp only [↓reduceIte]
    have hrest : ∏ z ∈ Finset.univ.erase z₀, ∑ x ∈ K z.1,
        (if z = z₀ then ((w z.1 x : ℝ) : ℂ) * (u z.1 x * A' z.1 x) else ((w z.1 x : ℝ) : ℂ)) = 1 := by
      apply Finset.prod_eq_one; intro z hz
      have hne : z ≠ z₀ := (Finset.mem_erase.mp hz).1
      simp only [hne, ↓reduceIte, ← Complex.ofReal_sum, hw_sum z.1 z.2, Complex.ofReal_one]
    rw [hrest, mul_one]
    exact hcell_id z₀.1 z₀.2
  -- Sum the marginal identity over `z₀` and apply `hunif` to each `ω ∈ Ω`
  have htotal : ∑ z ∈ Z_set, ∑ α ∈ ι z, c z α * A z α =
      (M : ℂ) * ∑ ω ∈ Ω, ((P ω : ℝ) : ℂ) *
        ∑ z : {z // z ∈ Z_set}, u z.1 (ω z) * A' z.1 (ω z) := by
    have hsum1 : ∑ z : {z // z ∈ Z_set}, ∑ α ∈ ι z.1, c z.1 α * A z.1 α =
        (M : ℂ) * ∑ z : {z // z ∈ Z_set},
          ∑ ω ∈ Ω, ((P ω : ℝ) : ℂ) * (u z.1 (ω z) * A' z.1 (ω z)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro z _
      rw [hmarg z, ← mul_assoc]
      have hMnz : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hM)
      push_cast; field_simp [hMnz]
    rw [← Finset.sum_coe_sort Z_set (fun z => ∑ α ∈ ι z, c z α * A z α), hsum1]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ω _
    rw [← Finset.mul_sum]
  rw [htotal, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM.le]
  apply mul_le_mul_of_nonneg_left _ hM.le
  calc ‖∑ ω ∈ Ω, ((P ω : ℝ) : ℂ) * ∑ z : {z // z ∈ Z_set}, u z.1 (ω z) * A' z.1 (ω z)‖
      ≤ ∑ ω ∈ Ω, ‖((P ω : ℝ) : ℂ) * ∑ z : {z // z ∈ Z_set}, u z.1 (ω z) * A' z.1 (ω z)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ω ∈ Ω, P ω * ε := by
        apply Finset.sum_le_sum; intro ω hω
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP_nn ω hω)]
        apply mul_le_mul_of_nonneg_left _ (hP_nn ω hω)
        let sc : Label → ℂ := fun z => if hz : z ∈ Z_set then u z (ω ⟨z, hz⟩) else 0
        let pick : Label → ℕ := fun z =>
          if hz : z ∈ Z_set then (ω ⟨z, hz⟩).getD 0 else 0
        have heq_sum : ∑ z : {z // z ∈ Z_set}, u z.1 (ω z) * A' z.1 (ω z) =
            ∑ z ∈ Z_set, sc z * A z (pick z) := by
          rw [← Finset.sum_attach Z_set (fun z => sc z * A z (pick z))]
          apply Finset.sum_congr rfl; intro z _
          dsimp only [sc, pick]
          rw [dif_pos z.2, dif_pos z.2]
          cases hωz : ω z with
          | none => simp [u, A']
          | some α => simp [A']
        rw [heq_sum]
        apply hunif sc pick
        · intro z hz
          dsimp only [sc]; rw [dif_pos hz]
          cases hωz : ω ⟨z, hz⟩ with
          | none => simp [u]
          | some α =>
            dsimp only [u]
            split_ifs with hc0
            · simp
            · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
                  div_self (norm_ne_zero_iff.mpr hc0)]
        · intro z hz hne
          dsimp only [sc, pick] at hne ⊢
          rw [dif_pos hz] at hne ⊢
          have hmemK : ω ⟨z, hz⟩ ∈ K z := Fintype.mem_piFinset.mp hω ⟨z, hz⟩
          cases hωz : ω ⟨z, hz⟩ with
          | none => simp [hωz, u] at hne
          | some α =>
            simp only [Option.getD_some]
            rw [hωz] at hmemK
            simp only [K, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
              reduceCtorEq, or_false] at hmemK
            rcases hmemK with ⟨β, hβ, hEq⟩
            exact (Option.some.inj hEq) ▸ hβ
    _ = ε := by rw [← Finset.sum_mul, hP_sum, one_mul]

/-! ## Section 2: Degree-`d` phases & Block-component decomposition -/

lemma degreeLE_succ {n : ℕ} {j : ℕ} {P : Phase n} (hP : degreeLE j P) :
    degreeLE (j + 1) P := by
  induction j generalizing P with
  | zero =>
    intro h x y
    have h1 := hP (x + h) x
    have h2 := hP (y + h) y
    simp [h1, h2]
  | succ j ih =>
    intro h
    exact ih (hP h)

lemma degreeLE_le {n : ℕ} {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) {P : Phase n}
    (hP : degreeLE j₁ P) : degreeLE j₂ P := by
  induction h with
  | refl => exact hP
  | step _ ih => exact degreeLE_succ ih

lemma degreeLE_zero_of_const {n : ℕ} (c : AddCircle (1 : ℝ)) :
    degreeLE 0 (fun _ : Word n => c) := fun _ _ => rfl

lemma degreeLE_add {n j : ℕ} {P Q : Phase n} (hP : degreeLE j P) (hQ : degreeLE j Q) :
    degreeLE j (fun x => P x + Q x) := by
  induction j generalizing P Q with
  | zero =>
    intro x y; dsimp only; rw [hP x y, hQ x y]
  | succ j ih =>
    intro h
    have : (fun x => P (x + h) + Q (x + h) - (P x + Q x)) =
        fun x => (P (x + h) - P x) + (Q (x + h) - Q x) := by
      ext x; abel
    rw [this]
    exact ih (hP h) (hQ h)

lemma degreeLE_neg {n j : ℕ} {P : Phase n} (hP : degreeLE j P) :
    degreeLE j (fun x => -P x) := by
  induction j generalizing P with
  | zero => intro x y; dsimp only; rw [hP x y]
  | succ j ih =>
    intro h
    have : (fun x => -P (x + h) - -P x) = fun x => -(P (x + h) - P x) := by
      ext x; abel
    rw [this]
    exact ih (hP h)

lemma degreeLE_sub {n j : ℕ} {P Q : Phase n} (hP : degreeLE j P) (hQ : degreeLE j Q) :
    degreeLE j (fun x => P x - Q x) := by
  have : (fun x => P x - Q x) = fun x => P x + (-Q x) := by ext x; abel
  rw [this]
  exact degreeLE_add hP (degreeLE_neg hQ)

lemma degreeLE_zsmul {n j : ℕ} (k : ℤ) {P : Phase n} (hP : degreeLE j P) :
    degreeLE j (fun x => k • P x) := by
  induction k using Int.induction_on with
  | zero =>
    have : (fun x : Word n => (0 : ℤ) • P x) = fun _ => 0 := by funext x; simp
    exact degreeLE_le (Nat.zero_le j) (fun _ _ => by simp)
  | succ m ih =>
    have : (fun x => ((m : ℤ) + 1) • P x) = fun x => (m : ℤ) • P x + P x := by
      ext x; rw [add_zsmul, one_zsmul]
    rw [this]
    exact degreeLE_add ih hP
  | pred m ih =>
    have : (fun x => (-(m : ℤ) - 1 : ℤ) • P x) = fun x => (-(m : ℤ)) • P x - P x := by
      funext x; rw [sub_zsmul, one_zsmul]; abel
    rw [this]
    exact degreeLE_sub ih hP

lemma degreeLE_sum {n j : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Phase n)
    (hf : ∀ i ∈ s, degreeLE j (f i)) :
    degreeLE j (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact degreeLE_le (Nat.zero_le j) (degreeLE_zero_of_const 0)
  | insert a s ha ih =>
    have : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [this]
    exact degreeLE_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma degreeLE_affine {m n j : ℕ} (T : Word m →ₗ[ZMod 2] Word n) (v : Word n)
    {P : Phase n} (hP : degreeLE j P) :
    degreeLE j (fun y => P (T y + v)) := by
  induction j generalizing P with
  | zero => intro x y; exact hP _ _
  | succ j ih =>
    intro h
    have : (fun y => P (T (y + h) + v) - P (T y + v)) =
        fun y => (fun z => P (z + T h) - P z) (T y + v) := by
      ext y; rw [map_add]; congr 2; abel
    rw [this]
    exact ih (hP (T h))

/-- Every degree-1 phase on `Word n` is a constant times a Walsh character (H1 l.482). -/
lemma degreeLE_one_eq_const_mul_walsh {n : ℕ} (P : Phase n) (hP : degreeLE 1 P) :
    ∃ S : Word n, ∀ x : Word n, phaseVal P x = phaseVal P 0 * walshChar S x := by
  -- For each `h`, `x ↦ P(x + h) - P(x)` is constant, hence equals `P(h) - P(0)`.
  -- Moreover `h + h = 0` in `Word n`, so `2 • (P h - P 0) = 0` in `AddCircle 1`.
  have hdiff : ∀ x h : Word n, P (x + h) - P x = P h - P 0 := by
    intro x h
    have := hP h x 0
    simpa using this
  have hlin : ∀ x y : Word n, P (x + y) - P 0 = (P x - P 0) + (P y - P 0) := by
    intro x y
    have h1 := hdiff x y
    calc P (x + y) - P 0 = (P (x + y) - P x) + (P x - P 0) := by abel
      _ = (P y - P 0) + (P x - P 0) := by rw [h1]
      _ = (P x - P 0) + (P y - P 0) := by abel
  have htors : ∀ h : Word n, (P h - P 0) + (P h - P 0) = 0 := by
    intro h
    have h2 : h + h = 0 := by
      ext i; simp only [Pi.add_apply, Pi.zero_apply]
      have : ∀ a : ZMod 2, a + a = 0 := by decide
      exact this (h i)
    have := hlin h h
    rw [h2, sub_self] at this
    exact this.symm
  -- Basis vectors `e_i`
  let e : Fin n → Word n := fun i j => if j = i then 1 else 0
  let S : Word n := fun i => if P (e i) - P 0 = 0 then 0 else 1
  -- On `AddCircle 1`, `toCircle` is a homomorphism to `Circle` (`‖·‖ = 1`),
  -- and any 2-torsion element satisfies `toCircle a ∈ {1, -1}` (`toCircle a = 1 ↔ a = 0`).
  have htor_val : ∀ a : AddCircle (1 : ℝ), a + a = 0 →
      (AddCircle.toCircle a : ℂ) = if a = 0 then 1 else -1 := by
    intro a ha
    have hsq : (AddCircle.toCircle a : ℂ) * (AddCircle.toCircle a : ℂ) = 1 := by
      have := congrArg (fun z : AddCircle (1 : ℝ) => (AddCircle.toCircle z : ℂ)) ha
      rw [AddCircle.toCircle_add, Circle.coe_mul] at this
      simpa using this
    by_cases hz : a = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      have hne1 : (AddCircle.toCircle a : ℂ) ≠ 1 := by
        intro h1
        have h1' : AddCircle.toCircle a = 1 := Subtype.ext h1
        have hz0 : (AddCircle.toCircle (0 : AddCircle (1 : ℝ))) = 1 := by simp
        have := AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0) (h1'.trans hz0.symm)
        exact hz this
      have hfac : ((AddCircle.toCircle a : ℂ) - 1) * ((AddCircle.toCircle a : ℂ) + 1) = 0 := by
        linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact absurd (sub_eq_zero.mp h1) hne1
      · exact eq_neg_of_add_eq_zero_left h2
  refine ⟨S, fun x => ?_⟩
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  -- Expand `x = ∑ i, (x i) • e i`
  have hx_eq : x = ∑ i : Fin n, if x i = 0 then 0 else e i := by
    ext j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · rcases hcases (x j) with h | h <;> simp [e, h]
    · intro i _ hne
      split_ifs <;> simp [e, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hP_sum : P x - P 0 = ∑ i : Fin n, if x i = 0 then 0 else P (e i) - P 0 := by
    have haux : ∀ (s : Finset (Fin n)),
        P (∑ i ∈ s, if x i = 0 then 0 else e i) - P 0 =
          ∑ i ∈ s, if x i = 0 then 0 else P (e i) - P 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hlin, ih]
        split_ifs <;> simp
    conv_lhs => rw [hx_eq]
    exact haux Finset.univ
  have hPx : P x = P 0 + ∑ i : Fin n, if x i = 0 then 0 else P (e i) - P 0 := by
    rw [← hP_sum]; abel
  have htoCircle_sum : ∀ (s : Finset (Fin n)) (f : Fin n → AddCircle (1 : ℝ)),
      (AddCircle.toCircle (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (AddCircle.toCircle (f i) : ℂ) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, AddCircle.toCircle_zero, Circle.coe_one]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, AddCircle.toCircle_add, Circle.coe_mul, ih]
  unfold phaseVal
  rw [hPx, AddCircle.toCircle_add, Circle.coe_mul, htoCircle_sum]
  -- Evaluate `∏ i, toCircle (if x i = 0 then 0 else P (e i) - P 0) = walshChar S x`
  congr 1
  have hprod : (∏ i : Fin n, (AddCircle.toCircle (if x i = 0 then 0 else P (e i) - P 0) : ℂ)) =
      ∏ i : Fin n, if S i * x i = 0 then (1 : ℂ) else -1 := by
    apply Finset.prod_congr rfl; intro i _
    by_cases hxi : x i = 0
    · simp [hxi]
    · simp only [hxi, ↓reduceIte]
      rw [htor_val (P (e i) - P 0) (htors (e i))]
      have hxi1 : x i = 1 := by
        rcases hcases (x i) with h | h
        · exact absurd h hxi
        · exact h
      simp only [S, hxi1, mul_one]
      by_cases h0 : P (e i) - P 0 = 0
      · rw [if_pos h0, if_pos h0, if_pos rfl]
      · rw [if_neg h0, if_neg h0, if_neg (by decide : (1 : ZMod 2) ≠ 0)]
  rw [hprod]
  -- `∏ i, (if S i * x i = 0 then 1 else -1) = walshChar S x`
  unfold walshChar dotF2
  have hmul_char : ∀ (s : Finset (Fin n)),
      (∏ i ∈ s, if S i * x i = 0 then (1 : ℂ) else -1) =
        if (∑ i ∈ s, S i * x i) = 0 then (1 : ℂ) else -1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
      generalize S a * x a = u
      generalize ∑ i ∈ s, S i * x i = v
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      rcases hcases u with rfl | rfl <;>
        rcases hcases v with rfl | rfl <;>
        simp [h11, h10] <;> norm_num
  exact hmul_char Finset.univ

/-! ### Block-component (Möbius) decomposition on a partition `(lo, hi)` -/

/-- Keep only coordinates in blocks `j ∈ V`, zeroing all other blocks. -/
def keepBlockSet {n b : ℕ} (lo hi : Fin b → ℕ) (V : Finset (Fin b))
    (w : Word n) : Word n :=
  fun i => if ∃ j ∈ V, lo j ≤ i.val ∧ i.val < hi j then w i else 0

/-- Linear map version of `keepBlockSet`. -/
def keepBlockSetLin {n b : ℕ} (lo hi : Fin b → ℕ) (V : Finset (Fin b)) :
    Word n →ₗ[ZMod 2] Word n where
  toFun := keepBlockSet lo hi V
  map_add' x y := by funext i; simp only [keepBlockSet, Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := by funext i; simp only [keepBlockSet, Pi.smul_apply]; split_ifs <;> simp

/-- Block component `P_V` of `P : Phase n` on subset `V ⊆ Fin b` (H1 l.454–459). -/
def blockComp {n b : ℕ} (lo hi : Fin b → ℕ) (V : Finset (Fin b))
    (P : Phase n) : Phase n :=
  fun w => ∑ W ∈ V.powerset, (((-1 : ℤ) ^ (V.card - W.card) : ℤ) • P (keepBlockSet lo hi W w))

lemma blockComp_degreeLE {n b j : ℕ} (lo hi : Fin b → ℕ) (V : Finset (Fin b))
    {P : Phase n} (hP : degreeLE j P) :
    degreeLE j (blockComp lo hi V P) := by
  unfold blockComp
  apply degreeLE_sum
  intro W _
  apply degreeLE_zsmul
  have h1 := degreeLE_affine (keepBlockSetLin lo hi W) 0 hP
  simpa [keepBlockSetLin] using h1

/-- Möbius inversion: the block components sum to `P` (H1 l.459). -/
lemma blockComp_sum {n b : ℕ} (lo hi : Fin b → ℕ)
    (hpart : ∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j)
    (P : Phase n) (w : Word n) :
    ∑ V : Finset (Fin b), blockComp lo hi V P w = P w := by
  unfold blockComp
  -- Exchange sums: `∑_V ∑_{W ⊆ V} (-1)^{|V|-|W|} P(keep W w) = ∑_W (∑_{V ⊇ W} (-1)^{|V|-|W|}) P(keep W w)`
  -- The inner alternating sum over `V ⊇ W` is `1` if `W = univ` and `0` otherwise!
  have hkeep_univ : keepBlockSet lo hi Finset.univ w = w := by
    funext i; unfold keepBlockSet
    obtain ⟨j, hj, _⟩ := hpart i
    have hex : ∃ j ∈ (Finset.univ : Finset (Fin b)), lo j ≤ i.val ∧ i.val < hi j :=
      ⟨j, Finset.mem_univ j, hj⟩
    simp only [hex, ↓reduceIte]
  have hswap : ∑ V : Finset (Fin b), ∑ W ∈ V.powerset,
        (((-1 : ℤ) ^ (V.card - W.card) : ℤ) • P (keepBlockSet lo hi W w)) =
      ∑ W : Finset (Fin b),
        (∑ V ∈ (Finset.univ : Finset (Finset (Fin b))).filter (fun V => W ⊆ V),
          ((-1 : ℤ) ^ (V.card - W.card) : ℤ)) • P (keepBlockSet lo hi W w) := by
    simp_rw [Finset.sum_smul]
    -- Reindex via indicator
    have h1 : ∀ V : Finset (Fin b),
        ∑ W ∈ V.powerset, (((-1 : ℤ) ^ (V.card - W.card) : ℤ) • P (keepBlockSet lo hi W w)) =
        ∑ W : Finset (Fin b),
          if W ⊆ V then (((-1 : ℤ) ^ (V.card - W.card) : ℤ) • P (keepBlockSet lo hi W w)) else 0 := by
      intro V
      rw [← Finset.sum_filter]
      congr 1; ext W; simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro W _
    rw [← Finset.sum_filter]
  rw [hswap, Finset.sum_eq_single Finset.univ]
  · have hfilt : (Finset.univ : Finset (Finset (Fin b))).filter (fun V => Finset.univ ⊆ V) =
        {Finset.univ} := by
      ext V; simp [Finset.univ_subset_iff]
    rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, one_zsmul, hkeep_univ]
  · intro W _ hne
    -- For `W ≠ univ`, `univ \ W` is nonempty, so toggling a fixed `j₀ ∉ W` cancels the sum!
    have hne_sdiff : (Finset.univ \ W).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hne (Finset.univ_subset_iff.mp h)
    obtain ⟨j₀, hj₀⟩ := hne_sdiff
    have hj₀_notin : j₀ ∉ W := (Finset.mem_sdiff.mp hj₀).2
    have hzero : ∑ V ∈ (Finset.univ : Finset (Finset (Fin b))).filter (fun V => W ⊆ V),
        ((-1 : ℤ) ^ (V.card - W.card) : ℤ) = 0 := by
      apply Finset.sum_involution (fun V _ => if j₀ ∈ V then V.erase j₀ else insert j₀ V)
      · intro V hV
        have hWV : W ⊆ V := (Finset.mem_filter.mp hV).2
        have hcardW : W.card ≤ V.card := Finset.card_le_card hWV
        split_ifs with hmem
        · have hpos : 1 ≤ V.card - W.card := by
            have : W.card < V.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨hWV, fun heq => hj₀_notin (heq ▸ hmem)⟩)
            omega
          rw [Finset.card_erase_of_mem hmem]
          have : V.card - 1 - W.card + 1 = V.card - W.card := by omega
          rw [← this, pow_succ]; ring
        · rw [Finset.card_insert_eq_ite, if_neg hmem]
          have : V.card + 1 - W.card = (V.card - W.card) + 1 := by omega
          rw [this, pow_succ]; ring
      · intro V _ _ heq
        by_cases hmem : j₀ ∈ V
        · simp only [if_pos hmem] at heq
          have h := Finset.notMem_erase j₀ V
          rw [heq] at h; exact h hmem
        · simp only [if_neg hmem] at heq
          have h := Finset.mem_insert_self j₀ V
          rw [heq] at h; exact hmem h
      · intro V _
        by_cases hmem : j₀ ∈ V
        · rw [if_pos hmem]; split_ifs with h1
          · exact absurd h1 (Finset.notMem_erase j₀ V)
          · exact Finset.insert_erase hmem
        · rw [if_neg hmem]; split_ifs with h1
          · exact Finset.erase_insert hmem
          · exact absurd (Finset.mem_insert_self j₀ V) h1
      · intro V hV
        have hWV : W ⊆ V := (Finset.mem_filter.mp hV).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hmem
        · intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hj₀_notin (h ▸ hx), hWV hx⟩
        · exact hWV.trans (Finset.subset_insert j₀ V)
    rw [hzero, zero_zsmul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `blockComp V P` vanishes whenever any block `j ∈ V` is identically zero in `w` (H1 l.456). -/
lemma blockComp_vanish_zero_block {n b : ℕ} (lo hi : Fin b → ℕ)
    (V : Finset (Fin b)) (P : Phase n) (w : Word n)
    (j₀ : Fin b) (hj₀ : j₀ ∈ V)
    (hzero : ∀ i : Fin n, lo j₀ ≤ i.val → i.val < hi j₀ → w i = 0) :
    blockComp lo hi V P w = 0 := by
  unfold blockComp
  apply Finset.sum_involution (fun W _ => if j₀ ∈ W then W.erase j₀ else insert j₀ W)
  · intro W hW
    have hWV : W ⊆ V := Finset.mem_powerset.mp hW
    have hkeep_eq : keepBlockSet lo hi (if j₀ ∈ W then W.erase j₀ else insert j₀ W) w =
        keepBlockSet lo hi W w := by
      ext i; unfold keepBlockSet
      by_cases hmem : j₀ ∈ W
      · simp only [if_pos hmem]
        by_cases h1 : ∃ j ∈ W.erase j₀, lo j ≤ i.val ∧ i.val < hi j <;>
        by_cases h2 : ∃ j ∈ W, lo j ≤ i.val ∧ i.val < hi j
        · rw [if_pos h1, if_pos h2]
        · exfalso; rcases h1 with ⟨j, hj, hlo, hhi⟩
          exact h2 ⟨j, Finset.mem_of_mem_erase hj, hlo, hhi⟩
        · simp only [h1, h2, ↓reduceIte]
          rcases h2 with ⟨j, hj, hlo, hhi⟩
          have hjeq : j = j₀ := by
            by_contra hne
            exact h1 ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, hlo, hhi⟩
          rw [hjeq] at hlo hhi; exact (hzero i hlo hhi).symm
        · rw [if_neg h1, if_neg h2]
      · simp only [if_neg hmem]
        by_cases h3 : ∃ j ∈ insert j₀ W, lo j ≤ i.val ∧ i.val < hi j <;>
        by_cases h4 : ∃ j ∈ W, lo j ≤ i.val ∧ i.val < hi j
        · rw [if_pos h3, if_pos h4]
        · simp only [h3, h4, ↓reduceIte]
          rcases h3 with ⟨j, hj, hlo, hhi⟩
          rcases Finset.mem_insert.mp hj with rfl | hjW
          · exact hzero i hlo hhi
          · exfalso; exact h4 ⟨j, hjW, hlo, hhi⟩
        · exfalso; rcases h4 with ⟨j, hj, hlo, hhi⟩
          exact h3 ⟨j, Finset.mem_insert_of_mem hj, hlo, hhi⟩
        · rw [if_neg h3, if_neg h4]
    rw [hkeep_eq, ← add_zsmul, add_comm ((-1 : ℤ) ^ (V.card - W.card))]
    have hcard : W.card ≤ V.card := Finset.card_le_card hWV
    have hsign : (-1 : ℤ) ^ (V.card - (if j₀ ∈ W then W.erase j₀ else insert j₀ W).card) +
        (-1 : ℤ) ^ (V.card - W.card) = 0 := by
      split_ifs with hmem
      · rw [Finset.card_erase_of_mem hmem]
        have h1 : 1 ≤ W.card := Finset.one_le_card.mpr ⟨j₀, hmem⟩
        have h2 : V.card - (W.card - 1) = (V.card - W.card) + 1 := by omega
        rw [h2, pow_succ]; ring
      · rw [Finset.card_insert_eq_ite, if_neg hmem]
        have hlt : W.card < V.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hWV, fun heq => hmem (heq ▸ hj₀)⟩)
        have h2 : V.card - (W.card + 1) + 1 = V.card - W.card := by omega
        rw [← h2, pow_succ]; ring
    rw [hsign, zero_zsmul]
  · intro W _ _ heq
    by_cases hmem : j₀ ∈ W
    · simp only [if_pos hmem] at heq
      have h := Finset.notMem_erase j₀ W
      rw [heq] at h; exact h hmem
    · simp only [if_neg hmem] at heq
      have h := Finset.mem_insert_self j₀ W
      rw [heq] at h; exact hmem h
  · intro W _
    by_cases hmem : j₀ ∈ W
    · rw [if_pos hmem]; split_ifs with h1
      · exact absurd h1 (Finset.notMem_erase j₀ W)
      · exact Finset.insert_erase hmem
    · rw [if_neg hmem]; split_ifs with h1
      · exact Finset.erase_insert hmem
      · exact absurd (Finset.mem_insert_self j₀ W) h1
  · intro W hW
    have hWV : W ⊆ V := Finset.mem_powerset.mp hW
    rw [Finset.mem_powerset]
    split_ifs with hmem
    · exact (Finset.erase_subset j₀ W).trans hWV
    · exact Finset.insert_subset hj₀ hWV

/-- Disjoint difference identity: `blockComp V P = 0` whenever `|V| > d` and `degreeLE d P` (H1 l.457). -/
lemma blockComp_vanish_of_gt_deg {n b d : ℕ} (lo hi : Fin b → ℕ)
    (hpart : ∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j)
    (V : Finset (Fin b)) (P : Phase n) (hP : degreeLE d P) (hcard : d < V.card) :
    ∀ w : Word n, blockComp lo hi V P w = 0 := by
  induction d generalizing V P with
  | zero =>
    intro w
    have hne : V.Nonempty := Finset.card_pos.mp hcard
    obtain ⟨j₀, hj₀⟩ := hne
    -- Every `P (keepBlockSet W w)` equals `P 0`, so the alternating sum vanishes since `V ≠ ∅`
    unfold blockComp
    have hconst : ∀ W ∈ V.powerset,
        (((-1 : ℤ) ^ (V.card - W.card) : ℤ) • P (keepBlockSet lo hi W w)) =
        (((-1 : ℤ) ^ (V.card - W.card) : ℤ) • P 0) := by
      intro W _; rw [hP (keepBlockSet lo hi W w) 0]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_smul]
    have hzero : ∑ W ∈ V.powerset, ((-1 : ℤ) ^ (V.card - W.card) : ℤ) = 0 := by
      apply Finset.sum_involution (fun W _ => if j₀ ∈ W then W.erase j₀ else insert j₀ W)
      · intro W hW
        have hWV := Finset.mem_powerset.mp hW
        have hle := Finset.card_le_card hWV
        split_ifs with hmem
        · rw [Finset.card_erase_of_mem hmem]
          have h1 : 1 ≤ W.card := Finset.one_le_card.mpr ⟨j₀, hmem⟩
          have : V.card - (W.card - 1) = (V.card - W.card) + 1 := by omega
          rw [this, pow_succ]; ring
        · rw [Finset.card_insert_eq_ite, if_neg hmem]
          have hlt : W.card < V.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hWV, fun heq => hmem (heq ▸ hj₀)⟩)
          have : V.card - (W.card + 1) + 1 = V.card - W.card := by omega
          rw [← this, pow_succ]; ring
      · intro W _ _ heq
        by_cases hmem : j₀ ∈ W
        · simp only [if_pos hmem] at heq
          have h := Finset.notMem_erase j₀ W
          rw [heq] at h; exact h hmem
        · simp only [if_neg hmem] at heq
          have h := Finset.mem_insert_self j₀ W
          rw [heq] at h; exact hmem h
      · intro W _
        by_cases hmem : j₀ ∈ W
        · rw [if_pos hmem]; split_ifs with h1
          · exact absurd h1 (Finset.notMem_erase j₀ W)
          · exact Finset.insert_erase hmem
        · rw [if_neg hmem]; split_ifs with h1
          · exact Finset.erase_insert hmem
          · exact absurd (Finset.mem_insert_self j₀ W) h1
      · intro W hW
        have hWV := Finset.mem_powerset.mp hW
        rw [Finset.mem_powerset]
        split_ifs with hmem
        · exact (Finset.erase_subset j₀ W).trans hWV
        · exact Finset.insert_subset hj₀ hWV
    rw [hzero, zero_zsmul]
  | succ d ih =>
    intro w
    have hne : V.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j₀, hj₀⟩ := hne
    let V' := V.erase j₀
    let h₀ : Word n := keepBlockSet lo hi {j₀} w
    let ΔP : Phase n := fun x => P (x + h₀) - P x
    have hΔP : degreeLE d ΔP := hP h₀
    have hcard' : d < V'.card := by rw [Finset.card_erase_of_mem hj₀]; omega
    -- Show `blockComp V P w = blockComp V' ΔP w`!
    have hsplit : blockComp lo hi V P w = blockComp lo hi V' ΔP w := by
      unfold blockComp
      have hpow_disj : Disjoint (V'.powerset) (V'.powerset.image (insert j₀)) := by
        rw [Finset.disjoint_left]; intro W h1 h2
        rcases Finset.mem_image.mp h2 with ⟨W', _, rfl⟩
        have hsub : insert j₀ W' ⊆ V' := Finset.mem_powerset.mp h1
        exact Finset.notMem_erase j₀ V (hsub (Finset.mem_insert_self j₀ W'))
      have hpow_union : V.powerset = V'.powerset ∪ V'.powerset.image (insert j₀) := by
        ext W; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hWV
          by_cases hmem : j₀ ∈ W
          · right; refine ⟨W.erase j₀, ?_, Finset.insert_erase hmem⟩
            exact Finset.erase_subset_erase j₀ hWV
          · left; intro x hx
            exact Finset.mem_erase.mpr ⟨fun heq => hmem (heq ▸ hx), hWV hx⟩
        · rintro (h | ⟨W', hW', rfl⟩)
          · exact h.trans (Finset.erase_subset j₀ V)
          · exact Finset.insert_subset hj₀ (hW'.trans (Finset.erase_subset j₀ V))
      rw [hpow_union, Finset.sum_union hpow_disj, Finset.sum_image]
      · rw [add_comm, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro W hW
        have hWV' : W ⊆ V' := Finset.mem_powerset.mp hW
        have hj₀_notW : j₀ ∉ W := fun h => Finset.notMem_erase j₀ V (hWV' h)
        have hcardV : V.card = V'.card + 1 := by
          rw [Finset.card_erase_of_mem hj₀]; exact (Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨j₀, hj₀⟩)).symm
        have hcard_ins : (insert j₀ W).card = W.card + 1 := by rw [Finset.card_insert_eq_ite, if_neg hj₀_notW]
        have hle : W.card ≤ V'.card := Finset.card_le_card hWV'
        have hexp1 : V.card - (insert j₀ W).card = V'.card - W.card := by omega
        have hexp2 : V.card - W.card = (V'.card - W.card) + 1 := by omega
        have hkeep_add : keepBlockSet lo hi (insert j₀ W) w = keepBlockSet lo hi W w + h₀ := by
          ext i; simp only [Pi.add_apply, keepBlockSet, h₀]
          obtain ⟨j, hj_in, hj_uniq⟩ := hpart i
          by_cases hjeq : j = j₀
          · rw [hjeq] at hj_in hj_uniq
            have h1 : ∃ k ∈ insert j₀ W, lo k ≤ i.val ∧ i.val < hi k :=
              ⟨j₀, Finset.mem_insert_self _ _, hj_in⟩
            have h2 : ¬ ∃ k ∈ W, lo k ≤ i.val ∧ i.val < hi k := by
              rintro ⟨k, hkW, hk_in⟩
              have hk_eq := hj_uniq k hk_in; rw [hk_eq] at hkW; exact hj₀_notW hkW
            have h3 : ∃ k ∈ ({j₀} : Finset (Fin b)), lo k ≤ i.val ∧ i.val < hi k :=
              ⟨j₀, Finset.mem_singleton_self _, hj_in⟩
            simp [h1, h2, h3]
          · have h3 : ¬ ∃ k ∈ ({j₀} : Finset (Fin b)), lo k ≤ i.val ∧ i.val < hi k := by
              rintro ⟨k, hk, hk_in⟩
              rw [Finset.mem_singleton] at hk; rw [hk] at hk_in
              exact hjeq (hj_uniq j₀ hk_in).symm
            by_cases hjW : j ∈ W
            · have h1 : ∃ k ∈ insert j₀ W, lo k ≤ i.val ∧ i.val < hi k :=
                ⟨j, Finset.mem_insert_of_mem hjW, hj_in⟩
              have h2 : ∃ k ∈ W, lo k ≤ i.val ∧ i.val < hi k := ⟨j, hjW, hj_in⟩
              rw [if_pos h1, if_pos h2, if_neg h3]; simp
            · have h1 : ¬ ∃ k ∈ insert j₀ W, lo k ≤ i.val ∧ i.val < hi k := by
                rintro ⟨k, hk, hk_in⟩
                have hk_eq := hj_uniq k hk_in; rw [hk_eq] at hk
                rcases Finset.mem_insert.mp hk with rfl | h
                · exact hjeq rfl
                · exact hjW h
              have h2 : ¬ ∃ k ∈ W, lo k ≤ i.val ∧ i.val < hi k := by
                rintro ⟨k, hk, hk_in⟩
                have hk_eq := hj_uniq k hk_in; rw [hk_eq] at hk; exact hjW hk
              rw [if_neg h1, if_neg h2, if_neg h3]; simp
        rw [hkeep_add, hexp1, hexp2, pow_succ, mul_neg_one, neg_zsmul]
        dsimp only [ΔP]
        rw [zsmul_sub]; abel
      · intro W₁ hW₁ W₂ hW₂ heq
        have h1 : j₀ ∉ W₁ := fun h => Finset.notMem_erase j₀ V (Finset.mem_powerset.mp hW₁ h)
        have h2 : j₀ ∉ W₂ := fun h => Finset.notMem_erase j₀ V (Finset.mem_powerset.mp hW₂ h)
        have := congrArg (fun s => s.erase j₀) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [hsplit]
    exact ih V' ΔP hΔP hcard' w

/-! ## Section 3: Single-bit and middle-mask additive Fourier expansion (H1 l.508–514) -/

/-- Additive Fourier coefficient of `(-1)^{x.testBit r}` on `Z / 2^{u₀} Z`. -/
def bitHat (u₀ r j : ℕ) : ℂ :=
  (∑ x ∈ range (2 ^ u₀),
      (if x.testBit r then (-1 : ℂ) else 1) *
        eC (-((j : ℝ) * (x : ℝ)) / (2 : ℝ) ^ u₀)) /
    (2 : ℂ) ^ u₀

lemma bit_fourier_inversion {u₀ r : ℕ} (m : ℕ) :
    (if (m % 2 ^ u₀).testBit r then (-1 : ℂ) else 1) =
      ∑ j ∈ range (2 ^ u₀), bitHat u₀ r j * eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀) := by
  unfold bitHat
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ x ∈ range (2 ^ u₀),
      ∑ j ∈ range (2 ^ u₀),
        (if x.testBit r then (-1 : ℂ) else 1) *
          eC (-((j : ℝ) * (x : ℝ)) / (2 : ℝ) ^ u₀) *
          eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀) =
      if x = m % 2 ^ u₀ then (2 : ℂ) ^ u₀ * (if x.testBit r then (-1 : ℂ) else 1) else 0 := by
    intro x hx
    have hx_lt : x < 2 ^ u₀ := Finset.mem_range.mp hx
    have hfac : ∀ j : ℕ,
        (if x.testBit r then (-1 : ℂ) else 1) *
          eC (-((j : ℝ) * (x : ℝ)) / (2 : ℝ) ^ u₀) *
          eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀) =
        (if x.testBit r then (-1 : ℂ) else 1) *
          (eC ((((m : ℝ) - (x : ℝ)) / (2 : ℝ) ^ u₀))) ^ j := by
      intro j
      rw [mul_assoc]; congr 1
      unfold eC
      rw [← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hfac, ← Finset.mul_sum]
    set ζ : ℂ := eC (((m : ℝ) - (x : ℝ)) / (2 : ℝ) ^ u₀)
    by_cases heq : x = m % 2 ^ u₀
    · simp only [heq, ↓reduceIte]
      have hζ : ζ = 1 := by
        unfold ζ eC
        have hreal : ((m : ℝ) - (x : ℝ)) / (2 : ℝ) ^ u₀ = ((m / 2 ^ u₀ : ℕ) : ℝ) := by
          have hmd := Nat.div_add_mod m (2 ^ u₀)
          rw [← heq] at hmd
          have hcast_md : ((2 ^ u₀ * (m / 2 ^ u₀) + x : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hmd
          push_cast at hcast_md
          have hcast : (m : ℝ) - (x : ℝ) = ((m / 2 ^ u₀ : ℕ) : ℝ) * (2 : ℝ) ^ u₀ := by linarith
          rw [hcast, mul_div_cancel_right₀ _ (by positivity)]
        rw [hreal]
        have : (2 * Real.pi * Complex.I * (((m / 2 ^ u₀ : ℕ) : ℝ) : ℂ)) =
            ((m / 2 ^ u₀ : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      rw [hζ]
      simp [mul_comm]
    · simp only [heq, ↓reduceIte]
      have hζ_ne : ζ ≠ 1 := by
        intro h1
        unfold ζ eC at h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨k, hk⟩
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hreal_c : ((((m : ℝ) - (x : ℝ)) / (2 : ℝ) ^ u₀ : ℝ) : ℂ) = (k : ℂ) := by
          apply mul_left_cancel₀ hpi
          linear_combination hk
        have hreal : ((m : ℝ) - (x : ℝ)) / (2 : ℝ) ^ u₀ = (k : ℝ) := by
          exact_mod_cast hreal_c
        have hint : (m : ℤ) - (x : ℤ) = k * (2 ^ u₀ : ℤ) := by
          have : (m : ℝ) - (x : ℝ) = (k : ℝ) * (2 : ℝ) ^ u₀ := by
            exact (div_eq_iff (by positivity)).mp hreal
          exact_mod_cast this
        have hmod : m % 2 ^ u₀ = x % 2 ^ u₀ := by
          have h1 : ((m : ℤ) % (2 ^ u₀ : ℤ)) = ((x : ℤ) % (2 ^ u₀ : ℤ)) := by
            have : (m : ℤ) = (x : ℤ) + (2 ^ u₀ : ℤ) * k := by linarith
            rw [this, Int.add_mul_emod_self_left]
          exact_mod_cast h1
        rw [Nat.mod_eq_of_lt hx_lt] at hmod
        exact heq hmod.symm
      have hζ_pow : ζ ^ (2 ^ u₀) = 1 := by
        unfold ζ eC
        rw [← Complex.exp_nat_mul]
        have : ((2 ^ u₀ : ℕ) : ℂ) * (2 * Real.pi * Complex.I *
            ((((m : ℝ) - (x : ℝ)) / (2 : ℝ) ^ u₀ : ℝ) : ℂ)) =
            (((m : ℤ) - (x : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [pow_ne_zero u₀ (by norm_num : (2 : ℂ) ≠ 0)]
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hmem : m % 2 ^ u₀ ∈ range (2 ^ u₀) := Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
  simp only [hmem, ↓reduceIte, mul_div_cancel_left₀ _ (pow_ne_zero u₀ (by norm_num : (2 : ℂ) ≠ 0))]

/-- `ℓ¹` Fourier mass bound for a single bit sign on `Z / 2^{u₀} Z` (H1 l.511–513). -/
lemma bitHat_l1_le {u₀ r : ℕ} (hr : r < u₀) :
    ∑ j ∈ range (2 ^ u₀), ‖bitHat u₀ r j‖ ≤ 2 * ((r : ℝ) + 1) := by
  -- For `r < u₀`, `(-1)^{x.testBit r}` is `2^{r+1}`-periodic: `+1` on `[0, 2^r)` and `-1` on `[2^r, 2^{r+1})`.
  -- So `bitHat u₀ r j = 0` unless `j = t * 2^{u₀ - r - 1}` with `t` odd, `0 ≤ t < 2^{r+1}`,
  -- where `bitHat = (2 / 2^{r+1}) * ∑_{y < 2^r} e(-t y / 2^{r+1}) = (1 / 2^r) * 2 / (1 - e(-t / 2^{r+1}))`.
  -- Hence `‖bitHat‖ = 1 / (2^r * |sin(π t / 2^{r+1})|)`.
  -- Using `|sin(π θ)| ≥ 2 * min(θ, 1 - θ)` on `[0, 1]`, summing over odd `t < 2^{r+1}` gives
  -- `≤ 2 * ∑_{q < 2^r, 2q+1 ≤ 2^r} 1 / (2q+1) ≤ 2 * (r + 1)`.
  set s := u₀ - (r + 1)
  have hu₀ : u₀ = (r + 1) + s := by omega
  -- First compute `bitHat u₀ r j` explicitly
  have hhat_zero : ∀ j ∈ range (2 ^ u₀), ¬ (2 ^ s ∣ j) → bitHat u₀ r j = 0 := by
    intro j _ hndvd
    unfold bitHat
    rw [div_eq_zero_iff]; left
    -- Split `x ∈ [0, 2^{u₀})` as `x = y + q * 2^{r+1}` with `y < 2^{r+1}`, `q < 2^s`
    have hsplit : ∑ x ∈ range (2 ^ u₀),
        (if x.testBit r then (-1 : ℂ) else 1) * eC (-((j : ℝ) * (x : ℝ)) / (2 : ℝ) ^ u₀) =
        (∑ y ∈ range (2 ^ (r + 1)),
          (if y.testBit r then (-1 : ℂ) else 1) * eC (-((j : ℝ) * (y : ℝ)) / (2 : ℝ) ^ u₀)) *
        (∑ q ∈ range (2 ^ s), (eC (-((j : ℝ) / (2 : ℝ) ^ s))) ^ q) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      apply Finset.sum_bij (fun x _ => (x % 2 ^ (r + 1), x / 2 ^ (r + 1)))
      · intro x hx
        have hx' := Finset.mem_range.mp hx
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),
          Finset.mem_range.mpr ?_⟩
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm s (r + 1), ← hu₀]; exact hx'
      · intro x₁ _ x₂ _ h
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        dsimp only at h1 h2
        have hm1 := Nat.mod_add_div x₁ (2 ^ (r + 1))
        have hm2 := Nat.mod_add_div x₂ (2 ^ (r + 1))
        rw [← hm1, ← hm2, h1, h2]
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        have h1' := Finset.mem_range.mp h1; have h2' := Finset.mem_range.mp h2
        refine ⟨p.1 + 2 ^ (r + 1) * p.2, Finset.mem_range.mpr ?_, ?_⟩
        · calc p.1 + 2 ^ (r + 1) * p.2 < 2 ^ (r + 1) + 2 ^ (r + 1) * p.2 := Nat.add_lt_add_right h1' _
            _ = 2 ^ (r + 1) * (p.2 + 1) := by ring
            _ ≤ 2 ^ (r + 1) * 2 ^ s := Nat.mul_le_mul_left _ (h2' : p.2 + 1 ≤ 2 ^ s)
            _ = 2 ^ (r + 1 + s) := (pow_add 2 (r + 1) s).symm
            _ = 2 ^ u₀ := by rw [hu₀]
        · refine Prod.ext ?_ ?_
          · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1']
          · simp [Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num : 0 < 2)), Nat.div_eq_of_lt h1']
      · intro x _
        have htb : x.testBit r = (x % 2 ^ (r + 1)).testBit r := by
          rw [Nat.testBit_mod_two_pow]; simp [Nat.lt_succ_self r]
        rw [htb, mul_assoc]; congr 1
        unfold eC
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        have hx_eq : (x : ℝ) = ((x % 2 ^ (r + 1) : ℕ) : ℝ) + (2 : ℝ) ^ (r + 1) * ((x / 2 ^ (r + 1) : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mod_add_div x (2 ^ (r + 1))).symm
        rw [hx_eq, hu₀, pow_add]
        push_cast
        field_simp [pow_ne_zero (r + 1) (by norm_num : (2 : ℂ) ≠ 0), pow_ne_zero s (by norm_num : (2 : ℂ) ≠ 0)]
        ring
    rw [hsplit]
    have hζ_ne : eC (-((j : ℝ) / (2 : ℝ) ^ s)) ≠ 1 := by
      intro h1
      unfold eC at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrc : ((-((j : ℝ) / (2 : ℝ) ^ s) : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi; linear_combination hk
      have hr' : -((j : ℝ) / (2 : ℝ) ^ s) = (k : ℝ) := by exact_mod_cast hrc
      have hint : -(j : ℤ) = k * (2 ^ s : ℤ) := by
        have : -(j : ℝ) = (k : ℝ) * (2 : ℝ) ^ s := by
          have := (div_eq_iff (show (2 : ℝ) ^ s ≠ 0 by positivity)).mp (neg_eq_iff_eq_neg.mp hr')
          linarith
        exact_mod_cast this
      have hdvd : (2 ^ s : ℤ) ∣ (j : ℤ) := ⟨-k, by linarith⟩
      exact hndvd (Int.natCast_dvd_natCast.mp hdvd)
    have hζ_pow : (eC (-((j : ℝ) / (2 : ℝ) ^ s))) ^ (2 ^ s) = 1 := by
      unfold eC; rw [← Complex.exp_nat_mul]
      have : ((2 ^ s : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((-((j : ℝ) / (2 : ℝ) ^ s) : ℝ) : ℂ)) =
          ((-(j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [pow_ne_zero s (by norm_num : (2 : ℂ) ≠ 0)]
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, mul_zero]
  -- On `j = t * 2^s` (`t < 2^{r+1}`):
  have hhat_mult : ∀ t : ℕ, t < 2 ^ (r + 1) →
      ‖bitHat u₀ r (t * 2 ^ s)‖ ≤
        if t % 2 = 0 then 0
        else 1 / ((2 : ℝ) ^ r * |Real.sin (Real.pi * (t : ℝ) / (2 : ℝ) ^ (r + 1))|) := by
    intro t ht
    -- Simplify `bitHat u₀ r (t * 2^s)` to `(1 / 2^{r+1}) * (1 - (-1)^t) * ∑_{y < 2^r} e(-t y / 2^{r+1})`
    have hsum_val : bitHat u₀ r (t * 2 ^ s) =
        ((1 - (-1 : ℂ) ^ t) * ∑ y ∈ range (2 ^ r), (eC (-((t : ℝ) / (2 : ℝ) ^ (r + 1)))) ^ y) /
          (2 : ℂ) ^ (r + 1) := by
      unfold bitHat
      have h2u : (2 : ℂ) ^ u₀ = (2 : ℂ) ^ (r + 1) * (2 : ℂ) ^ s := by rw [hu₀, pow_add]
      -- Split `x = y + q * 2^{r+1}`: every `q < 2^s` gives the exact same term!
      have hrep : ∑ x ∈ range (2 ^ u₀),
          (if x.testBit r then (-1 : ℂ) else 1) *
            eC (-(((t * 2 ^ s : ℕ) : ℝ) * (x : ℝ)) / (2 : ℝ) ^ u₀) =
          (2 : ℂ) ^ s * ∑ y ∈ range (2 ^ (r + 1)),
            (if y.testBit r then (-1 : ℂ) else 1) *
              eC (-((t : ℝ) * (y : ℝ)) / (2 : ℝ) ^ (r + 1)) := by
        have h1 : (2 : ℂ) ^ s * ∑ y ∈ range (2 ^ (r + 1)),
              (if y.testBit r then (-1 : ℂ) else 1) *
                eC (-((t : ℝ) * (y : ℝ)) / (2 : ℝ) ^ (r + 1)) =
            ∑ p ∈ range (2 ^ (r + 1)) ×ˢ range (2 ^ s),
              (if p.1.testBit r then (-1 : ℂ) else 1) *
                eC (-((t : ℝ) * (p.1 : ℝ)) / (2 : ℝ) ^ (r + 1)) := by
          rw [Finset.mul_sum, Finset.sum_product]
          apply Finset.sum_congr rfl; intro y _
          dsimp only
          have hconst : ∑ _z ∈ range (2 ^ s),
              ((if y.testBit r then (-1 : ℂ) else 1) *
                eC (-((t : ℝ) * (y : ℝ)) / (2 : ℝ) ^ (r + 1))) =
              (2 : ℂ) ^ s * ((if y.testBit r then (-1 : ℂ) else 1) *
                eC (-((t : ℝ) * (y : ℝ)) / (2 : ℝ) ^ (r + 1))) := by
            simp [Finset.sum_const]
          exact hconst.symm
        rw [h1]
        apply Finset.sum_bij (fun x _ => (x % 2 ^ (r + 1), x / 2 ^ (r + 1)))
        · intro x hx
          have hx' := Finset.mem_range.mp hx
          refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),
            Finset.mem_range.mpr ?_⟩
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm s (r + 1), ← hu₀]; exact hx'
        · intro x₁ _ x₂ _ h
          have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
          dsimp only at h1 h2
          have hm1 := Nat.mod_add_div x₁ (2 ^ (r + 1))
          have hm2 := Nat.mod_add_div x₂ (2 ^ (r + 1))
          rw [← hm1, ← hm2, h1, h2]
        · intro p hp
          rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
          have h1' := Finset.mem_range.mp h1; have h2' := Finset.mem_range.mp h2
          refine ⟨p.1 + 2 ^ (r + 1) * p.2, Finset.mem_range.mpr ?_, ?_⟩
          · calc p.1 + 2 ^ (r + 1) * p.2 < 2 ^ (r + 1) + 2 ^ (r + 1) * p.2 := Nat.add_lt_add_right h1' _
              _ = 2 ^ (r + 1) * (p.2 + 1) := by ring
              _ ≤ 2 ^ (r + 1) * 2 ^ s := Nat.mul_le_mul_left _ (h2' : p.2 + 1 ≤ 2 ^ s)
              _ = 2 ^ (r + 1 + s) := (pow_add 2 (r + 1) s).symm
              _ = 2 ^ u₀ := by rw [hu₀]
          · refine Prod.ext ?_ ?_
            · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1']
            · simp [Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num : 0 < 2)), Nat.div_eq_of_lt h1']
        · intro x _
          have htb : x.testBit r = (x % 2 ^ (r + 1)).testBit r := by
            rw [Nat.testBit_mod_two_pow]; simp [Nat.lt_succ_self r]
          rw [htb]; congr 1
          unfold eC
          have hx_eq : (x : ℝ) = ((x % 2 ^ (r + 1) : ℕ) : ℝ) +
              (2 : ℝ) ^ (r + 1) * ((x / 2 ^ (r + 1) : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mod_add_div x (2 ^ (r + 1))).symm
          have hexp : -(((t * 2 ^ s : ℕ) : ℝ) * (x : ℝ)) / (2 : ℝ) ^ u₀ =
              -((t : ℝ) * ((x % 2 ^ (r + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ (r + 1) +
              ((-(t * (x / 2 ^ (r + 1)) : ℕ) : ℤ) : ℝ) := by
            have h_int : (((-(t * (x / 2 ^ (r + 1)) : ℕ) : ℤ) : ℝ)) =
                -((t : ℝ) * ((x / 2 ^ (r + 1) : ℕ) : ℝ)) := by
              rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
            rw [h_int, hx_eq, hu₀, pow_add]; push_cast
            field_simp [show (2 : ℝ) ^ (r + 1) ≠ 0 by positivity, show (2 : ℝ) ^ s ≠ 0 by positivity]
            ring
          rw [hexp]
          have hadd : (2 * Real.pi * Complex.I *
              ((-((t : ℝ) * ((x % 2 ^ (r + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ (r + 1) +
                ((-(t * (x / 2 ^ (r + 1)) : ℕ) : ℤ) : ℝ) : ℝ) : ℂ)) =
              2 * Real.pi * Complex.I * ((-((t : ℝ) * ((x % 2 ^ (r + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ (r + 1) : ℝ) : ℂ) +
              ((-(t * (x / 2 ^ (r + 1)) : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; ring
          rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hrep, h2u, mul_comm ((2 : ℂ) ^ (r + 1)) ((2 : ℂ) ^ s),
        mul_div_mul_left _ _ (pow_ne_zero s (by norm_num : (2 : ℂ) ≠ 0))]
      refine congrArg (· / (2 : ℂ) ^ (r + 1)) ?_
      -- Split `y ∈ [0, 2^{r+1})` into `[0, 2^r)` (bit `r` = false, sign `+1`) and `[2^r, 2^{r+1})` (bit `r` = true, sign `-1`)
      have hrange : range (2 ^ (r + 1)) = range (2 ^ r) ∪ (range (2 ^ r)).image (fun y => y + 2 ^ r) := by
        ext y; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
        have h2r : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
        constructor
        · intro hy
          by_cases h : y < 2 ^ r
          · exact Or.inl h
          · right; exact ⟨y - 2 ^ r, by omega, by omega⟩
        · rintro (h | ⟨z, hz, rfl⟩) <;> omega
      have hdisj : Disjoint (range (2 ^ r)) ((range (2 ^ r)).image (fun y => y + 2 ^ r)) := by
        rw [Finset.disjoint_left]; intro y h1 h2
        rcases Finset.mem_image.mp h2 with ⟨z, _, rfl⟩
        have := Finset.mem_range.mp h1; omega
      rw [hrange, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
      have hlo : ∑ y ∈ range (2 ^ r),
          (if y.testBit r then (-1 : ℂ) else 1) * eC (-((t : ℝ) * (y : ℝ)) / (2 : ℝ) ^ (r + 1)) =
          ∑ y ∈ range (2 ^ r), (eC (-((t : ℝ) / (2 : ℝ) ^ (r + 1)))) ^ y := by
        apply Finset.sum_congr rfl; intro y hy
        have htb : y.testBit r = false := Nat.testBit_lt_two_pow (Finset.mem_range.mp hy)
        simp only [htb, Bool.false_eq_true, ↓reduceIte, one_mul]
        unfold eC; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hhi : ∑ y ∈ range (2 ^ r),
          (if (y + 2 ^ r).testBit r then (-1 : ℂ) else 1) *
            eC (-((t : ℝ) * ((y + 2 ^ r : ℕ) : ℝ)) / (2 : ℝ) ^ (r + 1)) =
          -((-1 : ℂ) ^ t) * ∑ y ∈ range (2 ^ r), (eC (-((t : ℝ) / (2 : ℝ) ^ (r + 1)))) ^ y := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y hy
        have hy' := Finset.mem_range.mp hy
        have htb : (y + 2 ^ r).testBit r = true := by
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.add_div_right _ (Nat.pow_pos (by norm_num : 0 < 2)),
            Nat.div_eq_of_lt hy', zero_add]; decide
        simp only [htb, ↓reduceIte]
        unfold eC
        have h2r : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by rw [pow_succ]; ring
        have hexp : 2 * Real.pi * Complex.I *
            ((-((t : ℝ) * ((y + 2 ^ r : ℕ) : ℝ)) / (2 : ℝ) ^ (r + 1) : ℝ) : ℂ) =
            (t : ℂ) * (-(Real.pi * Complex.I)) +
            (y : ℂ) * (2 * Real.pi * Complex.I * ((-((t : ℝ) / (2 : ℝ) ^ (r + 1)) : ℝ) : ℂ)) := by
          rw [h2r]; push_cast
          field_simp [pow_ne_zero r (by norm_num : (2 : ℂ) ≠ 0)]; ring
        rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul]
        have hneg1 : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
          rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
        rw [hneg1]; ring
      rw [hlo, hhi]; ring
    rw [hsum_val]
    by_cases heven : t % 2 = 0
    · simp only [heven, ↓reduceIte]
      have : (-1 : ℂ) ^ t = 1 := (Nat.even_iff.mpr heven).neg_one_pow
      rw [this, sub_self, zero_mul, zero_div, norm_zero]
    · simp only [heven, ↓reduceIte]
      have hodd : Odd t := Nat.odd_iff.mpr (by omega)
      have hneg : (-1 : ℂ) ^ t = -1 := hodd.neg_one_pow
      have hζ_ne : eC (-((t : ℝ) / (2 : ℝ) ^ (r + 1))) ≠ 1 := by
        intro h1; unfold eC at h1; rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨k, hk⟩
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hr' : -((t : ℝ) / (2 : ℝ) ^ (r + 1)) = (k : ℝ) := by
          have : ((-((t : ℝ) / (2 : ℝ) ^ (r + 1)) : ℝ) : ℂ) = (k : ℂ) := by
            apply mul_left_cancel₀ hpi; linear_combination hk
          exact_mod_cast this
        have hint : -(t : ℤ) = k * (2 ^ (r + 1) : ℤ) := by
          have := (div_eq_iff (show (2 : ℝ) ^ (r + 1) ≠ 0 by positivity)).mp (neg_eq_iff_eq_neg.mp hr')
          exact_mod_cast (show -(t : ℝ) = (k : ℝ) * (2 : ℝ) ^ (r + 1) by linarith)
        have hlt_t : (t : ℤ) < (2 ^ (r + 1) : ℤ) := by exact_mod_cast ht
        have hpos_t : (0 : ℤ) < (t : ℤ) := by omega
        have : k ≤ -1 ∨ 0 ≤ k := by omega
        rcases this with hk1 | hk0
        · nlinarith
        · nlinarith
      rw [geom_sum_eq hζ_ne]
      have hζ_pow : (eC (-((t : ℝ) / (2 : ℝ) ^ (r + 1)))) ^ (2 ^ r) = -1 := by
        unfold eC; rw [← Complex.exp_nat_mul]
        have h2r : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by rw [pow_succ]; ring
        have : ((2 ^ r : ℕ) : ℂ) * (2 * Real.pi * Complex.I *
            ((-((t : ℝ) / (2 : ℝ) ^ (r + 1)) : ℝ) : ℂ)) =
            (t : ℂ) * (-(Real.pi * Complex.I)) := by
          rw [h2r]; push_cast; field_simp [pow_ne_zero r (by norm_num : (2 : ℂ) ≠ 0)]
        rw [this, Complex.exp_nat_mul]
        have hneg1 : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
          rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
        rw [hneg1, hneg]
      rw [hneg, hζ_pow]
      -- `((1 - (-1)) * ((-1 - 1) / (ζ - 1))) / 2^{r+1} = -2 / (2^r * (ζ - 1))`
      -- and `‖ζ - 1‖ = 2 * |sin(π t / 2^{r+1})|`!
      have hnorm_denom : ‖eC (-((t : ℝ) / (2 : ℝ) ^ (r + 1))) - 1‖ =
          2 * |Real.sin (Real.pi * (t : ℝ) / (2 : ℝ) ^ (r + 1))| := by
        set θ : ℝ := Real.pi * (t : ℝ) / (2 : ℝ) ^ (r + 1)
        have hfac : eC (-((t : ℝ) / (2 : ℝ) ^ (r + 1))) - 1 =
            Complex.exp (-(θ : ℂ) * Complex.I) * (-2 * Complex.I * (Real.sin θ : ℂ)) := by
          unfold eC
          have h1 : 2 * Real.pi * Complex.I * ((-((t : ℝ) / (2 : ℝ) ^ (r + 1)) : ℝ) : ℂ) =
              -(2 * (θ : ℂ) * Complex.I) := by simp [θ]; ring
          rw [h1]
          have h2 : Complex.exp (-(2 * (θ : ℂ) * Complex.I)) =
              Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 1; ring
          have h3 : Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
            rw [← Complex.exp_add]; simp
          have hsin_c : -2 * Complex.I * (Real.sin θ : ℂ) =
              Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I) := by
            rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
            ring
          rw [h2, hsin_c, mul_sub, h3]
        rw [hfac, norm_mul, norm_mul, norm_mul,
            show -(θ : ℂ) * Complex.I = ((-(θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul, norm_neg, Complex.norm_ofNat,
            Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [norm_div, norm_mul, norm_div, norm_pow, Complex.norm_ofNat, hnorm_denom]
      have h2a : ‖(1 - (-1 : ℂ))‖ = 2 := by norm_num
      have h2b : ‖(-1 - (1 : ℂ))‖ = 2 := by norm_num
      rw [h2a, h2b, show (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r by rw [pow_succ]; ring]
      have hsin_nn : 0 ≤ |Real.sin (Real.pi * (t : ℝ) / (2 : ℝ) ^ (r + 1))| := abs_nonneg _
      by_cases hsin0 : |Real.sin (Real.pi * (t : ℝ) / (2 * (2 : ℝ) ^ r))| = 0
      · simp [hsin0]
      · field_simp [hsin0, show (2 : ℝ) ^ r ≠ 0 by positivity]
        norm_num
  -- Sum over `j ∈ range (2^u₀)` by restricting to multiples `t * 2^s` (`t < 2^{r+1}`)
  have hsum_mult : ∑ j ∈ range (2 ^ u₀), ‖bitHat u₀ r j‖ =
      ∑ t ∈ range (2 ^ (r + 1)), ‖bitHat u₀ r (t * 2 ^ s)‖ := by
    have hsub : (range (2 ^ (r + 1))).image (fun t => t * 2 ^ s) ⊆ range (2 ^ u₀) := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨t, ht, rfl⟩
      rw [Finset.mem_range, hu₀, pow_add]
      exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp ht) (by positivity)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_right (by positivity) h
    · intro j hj hnot
      have hndvd : ¬ (2 ^ s ∣ j) := by
        rintro ⟨t, rfl⟩
        apply hnot
        rw [Finset.mem_image]
        refine ⟨t, Finset.mem_range.mpr ?_, mul_comm t (2 ^ s)⟩
        have hj' := Finset.mem_range.mp hj
        rw [hu₀, pow_add, mul_comm (2 ^ (r + 1)) (2 ^ s)] at hj'
        exact Nat.lt_of_mul_lt_mul_left hj'
      rw [hhat_zero j hj hndvd, norm_zero]
  rw [hsum_mult]
  -- Bound `∑_{t < 2^{r+1}, t odd} 1 / (2^r * |sin(π t / 2^{r+1})|)` using `|sin(π x)| ≥ 2 * min(x, 1 - x)`
  have hsin_lower : ∀ t : ℕ, t < 2 ^ (r + 1) → t % 2 = 1 →
      1 / ((2 : ℝ) ^ r * |Real.sin (Real.pi * (t : ℝ) / (2 : ℝ) ^ (r + 1))|) ≤
        1 / (min (t : ℝ) ((2 : ℝ) ^ (r + 1) - (t : ℝ))) := by
    intro t ht hodd
    have ht_pos : (0 : ℝ) < (t : ℝ) := by
      have : 1 ≤ t := by omega
      exact_mod_cast this
    have ht_lt : (t : ℝ) < (2 : ℝ) ^ (r + 1) := by exact_mod_cast ht
    set x : ℝ := (t : ℝ) / (2 : ℝ) ^ (r + 1)
    have hx0 : 0 < x := by positivity
    have hx1 : x < 1 := (div_lt_one (by positivity)).mpr ht_lt
    -- Jordan's inequality: `sin(π x) ≥ 2 * min(x, 1 - x)` for `x ∈ [0, 1]`
    have hjordan : 2 * min x (1 - x) ≤ |Real.sin (Real.pi * x)| := by
      have hsin_nn : 0 ≤ Real.sin (Real.pi * x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      rw [abs_of_nonneg hsin_nn]
      by_cases hhalf : x ≤ 1 / 2
      · rw [min_eq_left (by linarith)]
        have h1 : 2 / Real.pi * (Real.pi * x) ≤ Real.sin (Real.pi * x) :=
          Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
        have h2 : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp [Real.pi_ne_zero]
        linarith
      · rw [min_eq_right (by linarith)]
        have hsym : Real.sin (Real.pi * x) = Real.sin (Real.pi * (1 - x)) := by
          rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
        rw [hsym]
        have h1 : 2 / Real.pi * (Real.pi * (1 - x)) ≤ Real.sin (Real.pi * (1 - x)) :=
          Real.mul_le_sin (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        have h2 : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp [Real.pi_ne_zero]
        linarith
    have hmin_pos : 0 < min (t : ℝ) ((2 : ℝ) ^ (r + 1) - (t : ℝ)) :=
      lt_min ht_pos (by linarith)
    have hmul_min : (2 : ℝ) ^ r * (2 * min x (1 - x)) =
        min (t : ℝ) ((2 : ℝ) ^ (r + 1) - (t : ℝ)) := by
      have h2r : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by rw [pow_succ]; ring
      rw [← mul_assoc, mul_comm ((2 : ℝ) ^ r) 2, ← h2r, mul_min_of_nonneg _ _ (by positivity)]
      congr 1
      · simp only [x]; field_simp [show (2 : ℝ) ^ (r + 1) ≠ 0 by positivity]
      · simp only [x]; field_simp [show (2 : ℝ) ^ (r + 1) ≠ 0 by positivity]
    rw [show Real.pi * (t : ℝ) / (2 : ℝ) ^ (r + 1) = Real.pi * x by simp only [x]; ring]
    apply one_div_le_one_div_of_le hmin_pos
    calc min (t : ℝ) ((2 : ℝ) ^ (r + 1) - (t : ℝ))
        = (2 : ℝ) ^ r * (2 * min x (1 - x)) := hmul_min.symm
      _ ≤ (2 : ℝ) ^ r * |Real.sin (Real.pi * x)| :=
          mul_le_mul_of_nonneg_left hjordan (by positivity)
  -- Bound the symmetric odd harmonic sum `∑_{t < 2^{r+1}, t odd} 1 / min(t, 2^{r+1} - t) ≤ 2 * (r + 1)`
  have hharm : ∀ m : ℕ, ∑ k ∈ range (2 ^ m), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ihm =>
      have hsplit : range (2 ^ (m + 1)) =
          range (2 ^ m) ∪ (range (2 ^ m)).image (fun k => k + 2 ^ m) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
        have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
        constructor
        · intro hk; by_cases h : k < 2 ^ m
          · exact Or.inl h
          · right; exact ⟨k - 2 ^ m, by omega, by omega⟩
        · rintro (h | ⟨q, hq, rfl⟩) <;> omega
      have hdisj : Disjoint (range (2 ^ m)) ((range (2 ^ m)).image (fun k => k + 2 ^ m)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        rcases Finset.mem_image.mp h2 with ⟨q, _, rfl⟩
        have := Finset.mem_range.mp h1; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
      have htop : ∑ k ∈ range (2 ^ m), (1 : ℝ) / ((2 * (k + 2 ^ m) + 1 : ℕ) : ℝ) ≤ 1 := by
        calc ∑ k ∈ range (2 ^ m), (1 : ℝ) / ((2 * (k + 2 ^ m) + 1 : ℕ) : ℝ)
            ≤ ∑ _k ∈ range (2 ^ m), (1 : ℝ) / (2 : ℝ) ^ m := by
              apply Finset.sum_le_sum; intro k _
              apply one_div_le_one_div_of_le (by positivity)
              have : 2 ^ m ≤ 2 * (k + 2 ^ m) + 1 := by omega
              exact_mod_cast this
          _ = 1 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
              field_simp
      push_cast at ihm htop ⊢; linarith
  calc ∑ t ∈ range (2 ^ (r + 1)), ‖bitHat u₀ r (t * 2 ^ s)‖
      ≤ ∑ t ∈ range (2 ^ (r + 1)),
          if t % 2 = 0 then (0 : ℝ) else 1 / (min (t : ℝ) ((2 : ℝ) ^ (r + 1) - (t : ℝ))) := by
        apply Finset.sum_le_sum; intro t ht
        have h1 := hhat_mult t (Finset.mem_range.mp ht)
        split_ifs at h1 ⊢ with heven
        · exact h1
        · exact le_trans h1 (hsin_lower t (Finset.mem_range.mp ht) (by omega))
    _ ≤ 2 * ∑ k ∈ range (2 ^ r), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
        by_cases hr0 : r = 0
        · subst hr0; norm_num [Finset.sum_range_succ]
        · -- Pair `t` and `2^{r+1} - t`: each odd `t < 2^r` has `min = t = 2k + 1` and each odd `t > 2^r` has `min = 2^{r+1} - t = 2k + 1`
          have hsub : ∑ t ∈ range (2 ^ (r + 1)),
                (if t % 2 = 0 then (0 : ℝ) else 1 / (min (t : ℝ) ((2 : ℝ) ^ (r + 1) - (t : ℝ)))) =
              (∑ t ∈ (range (2 ^ r)).filter (fun t => t % 2 = 1),
                (1 : ℝ) / (t : ℝ)) +
              (∑ t ∈ (range (2 ^ r)).filter (fun t => t % 2 = 1),
                (1 : ℝ) / (t : ℝ)) := by
            -- Split `range (2^{r+1})` into `< 2^r` and `≥ 2^r`
            have hrange : range (2 ^ (r + 1)) =
                range (2 ^ r) ∪ (range (2 ^ r)).image (fun y => 2 ^ (r + 1) - 1 - y) := by
              ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
              have h2r : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
              constructor
              · intro ht
                by_cases h : t < 2 ^ r
                · exact Or.inl h
                · right; exact ⟨2 ^ (r + 1) - 1 - t, by omega, by omega⟩
              · rintro (h | ⟨y, hy, rfl⟩) <;> omega
            have hdisj : Disjoint (range (2 ^ r)) ((range (2 ^ r)).image (fun y => 2 ^ (r + 1) - 1 - y)) := by
              rw [Finset.disjoint_left]; intro t h1 h2
              rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩
              have := Finset.mem_range.mp h1; have := Finset.mem_range.mp hy
              have : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
              omega
            rw [hrange, Finset.sum_union hdisj, Finset.sum_image]
            · congr 1
              · rw [Finset.sum_filter]
                apply Finset.sum_congr rfl; intro t ht
                have ht' := Finset.mem_range.mp ht
                have h2r : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by rw [pow_succ]; ring
                have hle : (t : ℝ) ≤ (2 : ℝ) ^ (r + 1) - (t : ℝ) := by
                  have : (t : ℝ) < (2 : ℝ) ^ r := by exact_mod_cast ht'
                  linarith
                by_cases he : t % 2 = 0
                · simp [he]
                · have ho : t % 2 = 1 := by omega
                  simp [he, ho, min_eq_left hle]
              · -- On `t = 2^{r+1} - 1 - y`, `t` is odd iff `y` is even, and `2^{r+1} - t = y + 1`!
                have hpair : ∑ y ∈ range (2 ^ r),
                    (if (2 ^ (r + 1) - 1 - y) % 2 = 0 then (0 : ℝ)
                     else 1 / min ((2 ^ (r + 1) - 1 - y : ℕ) : ℝ)
                       ((2 : ℝ) ^ (r + 1) - ((2 ^ (r + 1) - 1 - y : ℕ) : ℝ))) =
                    ∑ u ∈ (range (2 ^ r)).filter (fun u => u % 2 = 1), (1 : ℝ) / (u : ℝ) := by
                  have hite_flip : ∀ y : ℕ,
                      (if (2 ^ (r + 1) - 1 - y) % 2 = 0 then (0 : ℝ)
                       else 1 / min ((2 ^ (r + 1) - 1 - y : ℕ) : ℝ)
                         ((2 : ℝ) ^ (r + 1) - ((2 ^ (r + 1) - 1 - y : ℕ) : ℝ))) =
                      (if (2 ^ (r + 1) - 1 - y) % 2 ≠ 0 then
                        1 / min ((2 ^ (r + 1) - 1 - y : ℕ) : ℝ)
                          ((2 : ℝ) ^ (r + 1) - ((2 ^ (r + 1) - 1 - y : ℕ) : ℝ))
                       else 0) := fun y => by
                    by_cases h : (2 ^ (r + 1) - 1 - y) % 2 = 0 <;> simp [h]
                  simp_rw [hite_flip]
                  rw [← Finset.sum_filter]
                  apply Finset.sum_bij (fun y _ => y + 1)
                  · intro y hy
                    rcases Finset.mem_filter.mp hy with ⟨hy1, hy2⟩
                    have hy' := Finset.mem_range.mp hy1
                    have h2r : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
                    have hy_even : y % 2 = 0 := by omega
                    have hlt : y + 1 < 2 ^ r := by
                      have h2even : 2 ^ r % 2 = 0 := by
                        rw [← Nat.sub_add_cancel (show 1 ≤ r by omega), pow_succ]; omega
                      omega
                    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by omega⟩
                  · intro _ _ _ _ h; omega
                  · intro u hu
                    rcases Finset.mem_filter.mp hu with ⟨hu1, hu2⟩
                    have hu' := Finset.mem_range.mp hu1
                    have h2r : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
                    refine ⟨u - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
                  · intro y hy
                    have hy' := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
                    have h2r : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
                    have hle_n : 1 + y ≤ 2 ^ (r + 1) := by omega
                    have hcast : ((2 ^ (r + 1) - 1 - y : ℕ) : ℝ) =
                        (2 : ℝ) ^ (r + 1) - ((y + 1 : ℕ) : ℝ) := by
                      have : 2 ^ (r + 1) - 1 - y + (y + 1) = 2 ^ (r + 1) := by omega
                      have hc : ((2 ^ (r + 1) - 1 - y : ℕ) : ℝ) + ((y + 1 : ℕ) : ℝ) = (2 : ℝ) ^ (r + 1) := by
                        exact_mod_cast this
                      linarith
                    rw [hcast]
                    have hsub2 : (2 : ℝ) ^ (r + 1) - ((2 : ℝ) ^ (r + 1) - ((y + 1 : ℕ) : ℝ)) =
                        ((y + 1 : ℕ) : ℝ) := by ring
                    rw [hsub2, min_eq_right]
                    have : ((y + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast (show y + 1 ≤ 2 ^ r by omega)
                    have h2r' : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by rw [pow_succ]; ring
                    linarith
                exact hpair
            · intro y₁ hy₁ y₂ hy₂ heq
              dsimp only at heq
              have h1 := Finset.mem_range.mp hy₁; have h2 := Finset.mem_range.mp hy₂
              have h2r : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [pow_succ]; ring
              rw [h2r] at heq
              omega
          rw [hsub, ← two_mul]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          -- Every odd `t < 2^r` is `2*k + 1` for some `k < 2^r`
          have hinj : ∑ t ∈ (range (2 ^ r)).filter (fun t => t % 2 = 1), (1 : ℝ) / (t : ℝ) ≤
              ∑ k ∈ range (2 ^ r), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
            have hsub_img : (range (2 ^ r)).filter (fun t => t % 2 = 1) ⊆
                (range (2 ^ r)).image (fun k : ℕ => 2 * k + 1) := by
              intro t ht
              rcases Finset.mem_filter.mp ht with ⟨ht1, ht2⟩
              have ht' := Finset.mem_range.mp ht1
              exact Finset.mem_image.mpr ⟨t / 2, Finset.mem_range.mpr (by omega), by omega⟩
            calc ∑ t ∈ (range (2 ^ r)).filter (fun t => t % 2 = 1), (1 : ℝ) / (t : ℝ)
                ≤ ∑ t ∈ (range (2 ^ r)).image (fun k : ℕ => 2 * k + 1), (1 : ℝ) / (t : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by positivity)
              _ = ∑ k ∈ range (2 ^ r), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
                  rw [Finset.sum_image (fun a _ b _ h => by omega)]
          exact hinj
    _ ≤ 2 * ((r : ℝ) + 1) := mul_le_mul_of_nonneg_left (hharm r) (by norm_num)

/-- Additive Fourier expansion of a middle Walsh sign `midWalsh S' m` on `Z / 2^{u₀} Z`
with `ℓ¹` Fourier mass at most `(2 * u₀)^|S'|` (H1 l.511–514). -/
lemma midWalsh_fourier_expansion {u₀ : ℕ} (S' : Finset ℕ) (hS' : ∀ r ∈ S', r < u₀) :
    ∃ c : ℕ → ℂ,
      (∑ j ∈ range (2 ^ u₀), ‖c j‖ ≤ (2 * (u₀ : ℝ)) ^ S'.card) ∧
      (∀ m : ℕ, midWalsh S' m =
        ∑ j ∈ range (2 ^ u₀), c j * eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) := by
  induction S' using Finset.induction_on with
  | empty =>
    refine ⟨fun j => if j = 0 then 1 else 0, ?_, ?_⟩
    · rw [Finset.card_empty, pow_zero]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by positivity)) h
    · intro m
      unfold midWalsh
      rw [Finset.sum_eq_single 0]
      · simp [eC]
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by positivity)) h
  | insert r T hr ih =>
    have hr_lt : r < u₀ := hS' r (Finset.mem_insert_self r T)
    obtain ⟨cT, hcT_l1, hcT_eq⟩ := ih (fun x hx => hS' x (Finset.mem_insert_of_mem hx))
    -- Cyclic convolution on `Z / 2^{u₀} Z` of `cT` and `bitHat u₀ r`
    let c : ℕ → ℂ := fun j =>
      ∑ a ∈ range (2 ^ u₀),
        bitHat u₀ r a * cT ((j + 2 ^ u₀ - a) % 2 ^ u₀)
    refine ⟨c, ?_, ?_⟩
    · rw [Finset.card_insert_eq_ite, if_neg hr, pow_succ']
      calc ∑ j ∈ range (2 ^ u₀), ‖c j‖
          ≤ ∑ j ∈ range (2 ^ u₀), ∑ a ∈ range (2 ^ u₀),
              ‖bitHat u₀ r a‖ * ‖cT ((j + 2 ^ u₀ - a) % 2 ^ u₀)‖ := by
            apply Finset.sum_le_sum; intro j _
            calc ‖c j‖ ≤ ∑ a ∈ range (2 ^ u₀),
                    ‖bitHat u₀ r a * cT ((j + 2 ^ u₀ - a) % 2 ^ u₀)‖ := norm_sum_le _ _
              _ = _ := by simp_rw [norm_mul]
        _ = ∑ a ∈ range (2 ^ u₀), ‖bitHat u₀ r a‖ *
              ∑ j ∈ range (2 ^ u₀), ‖cT ((j + 2 ^ u₀ - a) % 2 ^ u₀)‖ := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a _
            rw [← Finset.mul_sum]
        _ = (∑ a ∈ range (2 ^ u₀), ‖bitHat u₀ r a‖) * (∑ k ∈ range (2 ^ u₀), ‖cT k‖) := by
            have hinner : ∀ a ∈ range (2 ^ u₀),
                ∑ j ∈ range (2 ^ u₀), ‖cT ((j + 2 ^ u₀ - a) % 2 ^ u₀)‖ =
                  ∑ k ∈ range (2 ^ u₀), ‖cT k‖ := by
              intro a ha
              have ha' := Finset.mem_range.mp ha
              apply Finset.sum_bij (fun j _ => (j + 2 ^ u₀ - a) % 2 ^ u₀)
              · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
              · intro j₁ hj₁ j₂ hj₂ h
                have h1 := Finset.mem_range.mp hj₁; have h2 := Finset.mem_range.mp hj₂
                have hmod_cases : ∀ x < 2 ^ u₀, (x + 2 ^ u₀ - a) % 2 ^ u₀ =
                    if x < a then x + 2 ^ u₀ - a else x - a := by
                  intro x hx
                  split_ifs with hlt
                  · exact Nat.mod_eq_of_lt (by omega)
                  · rw [show x + 2 ^ u₀ - a = (x - a) + 2 ^ u₀ by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hmod_cases j₁ h1, hmod_cases j₂ h2] at h
                split_ifs at h <;> omega
              · intro k hk
                have hk' := Finset.mem_range.mp hk
                refine ⟨(k + a) % 2 ^ u₀, Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
                by_cases hka : k + a < 2 ^ u₀
                · rw [Nat.mod_eq_of_lt hka]
                  have : k + a + 2 ^ u₀ - a = k + 2 ^ u₀ := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk']
                · have hmod_sub : (k + a) % 2 ^ u₀ = k + a - 2 ^ u₀ := by
                    have h1 : k + a = (k + a - 2 ^ u₀) + 2 ^ u₀ := by omega
                    calc (k + a) % 2 ^ u₀ = ((k + a - 2 ^ u₀) + 2 ^ u₀) % 2 ^ u₀ := by conv_lhs => rw [h1]
                      _ = (k + a - 2 ^ u₀) % 2 ^ u₀ := Nat.add_mod_right _ _
                      _ = k + a - 2 ^ u₀ := Nat.mod_eq_of_lt (by omega)
                  rw [hmod_sub]
                  have : k + a - 2 ^ u₀ + 2 ^ u₀ - a = k := by omega
                  rw [this, Nat.mod_eq_of_lt hk']
              · intro _ _; rfl
            rw [Finset.sum_congr rfl (fun a ha => by rw [hinner a ha]), ← Finset.sum_mul]
        _ ≤ (2 * ((r : ℝ) + 1)) * (2 * (u₀ : ℝ)) ^ T.card := by
            apply mul_le_mul (bitHat_l1_le hr_lt) hcT_l1
              (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
        _ ≤ (2 * (u₀ : ℝ)) * (2 * (u₀ : ℝ)) ^ T.card := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have : (r : ℝ) + 1 ≤ (u₀ : ℝ) := by exact_mod_cast hr_lt
            linarith
    · intro m
      have hmid : midWalsh (insert r T) m =
          (if (m % 2 ^ u₀).testBit r then (-1 : ℂ) else 1) * midWalsh T m := by
        unfold midWalsh
        have htb : (m % 2 ^ u₀).testBit r = m.testBit r := by
          rw [Nat.testBit_mod_two_pow]; simp [hr_lt]
        rw [htb, Finset.filter_insert]
        by_cases h : m.testBit r = true
        · have hr' : r ∉ T.filter (fun r => m.testBit r = true) := fun hm => hr (Finset.mem_filter.mp hm).1
          simp only [h, ↓reduceIte, Finset.card_insert_eq_ite, if_neg hr', pow_succ']
        · simp only [h, Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [hmid, bit_fourier_inversion (u₀ := u₀) (r := r) m, hcT_eq m]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      -- Group by `j = (a + b) % 2^u₀`
      have hgrp : ∀ j ∈ range (2 ^ u₀),
          c j * eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀) =
          ∑ a ∈ range (2 ^ u₀),
            bitHat u₀ r a * eC (((a : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀) *
            (cT ((j + 2 ^ u₀ - a) % 2 ^ u₀) *
              eC (((((j + 2 ^ u₀ - a) % 2 ^ u₀ : ℕ) : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) := by
        intro j hj
        dsimp only [c]; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a ha
        have ha' := Finset.mem_range.mp ha; have hj' := Finset.mem_range.mp hj
        have hmod : (a + (j + 2 ^ u₀ - a) % 2 ^ u₀) % 2 ^ u₀ = j := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : a + (j + 2 ^ u₀ - a) = j + 2 ^ u₀ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj']
        have heC : eC (((a : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀) *
            eC (((((j + 2 ^ u₀ - a) % 2 ^ u₀ : ℕ) : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀) =
            eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀) := by
          unfold eC; rw [← Complex.exp_add]
          have hdiv := Nat.mod_add_div (a + (j + 2 ^ u₀ - a) % 2 ^ u₀) (2 ^ u₀)
          rw [hmod] at hdiv
          have hreal : ((a : ℝ) + (((j + 2 ^ u₀ - a) % 2 ^ u₀ : ℕ) : ℝ)) =
              (j : ℝ) + (2 : ℝ) ^ u₀ * (((a + (j + 2 ^ u₀ - a) % 2 ^ u₀) / 2 ^ u₀ : ℕ) : ℝ) := by
            exact_mod_cast hdiv.symm
          have h1_nat : a * m + (j + 2 ^ u₀ - a) % 2 ^ u₀ * m =
              j * m + 2 ^ u₀ * ((a + (j + 2 ^ u₀ - a) % 2 ^ u₀) / 2 ^ u₀ * m) := by
            nlinarith [Nat.mod_add_div (a + (j + 2 ^ u₀ - a) % 2 ^ u₀) (2 ^ u₀), hmod]
          have h1c : (a : ℂ) * (m : ℂ) + (((j + 2 ^ u₀ - a) % 2 ^ u₀ : ℕ) : ℂ) * (m : ℂ) =
              (j : ℂ) * (m : ℂ) +
                (2 : ℂ) ^ u₀ * (((a + (j + 2 ^ u₀ - a) % 2 ^ u₀) / 2 ^ u₀ * m : ℕ) : ℂ) := by
            exact_mod_cast h1_nat
          have h2c : (2 : ℂ) ^ u₀ ≠ 0 := pow_ne_zero u₀ (by norm_num)
          have hdiv_c : ((a : ℂ) * (m : ℂ) / (2 : ℂ) ^ u₀) +
              ((((j + 2 ^ u₀ - a) % 2 ^ u₀ : ℕ) : ℂ) * (m : ℂ) / (2 : ℂ) ^ u₀) =
              ((j : ℂ) * (m : ℂ) / (2 : ℂ) ^ u₀) +
              (((a + (j + 2 ^ u₀ - a) % 2 ^ u₀) / 2 ^ u₀ * m : ℕ) : ℂ) := by
            field_simp [h2c]; linear_combination h1c
          have hexp : 2 * Real.pi * Complex.I * (((a : ℝ) * (m : ℝ) / (2 : ℝ) ^ u₀ : ℝ) : ℂ) +
              2 * Real.pi * Complex.I *
                ((((((j + 2 ^ u₀ - a) % 2 ^ u₀ : ℕ) : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀ : ℝ) : ℂ) =
              2 * Real.pi * Complex.I * (((j : ℝ) * (m : ℝ) / (2 : ℝ) ^ u₀ : ℝ) : ℂ) +
              (((a + (j + 2 ^ u₀ - a) % 2 ^ u₀) / 2 ^ u₀ * m : ℕ) : ℂ) *
                (2 * Real.pi * Complex.I) := by
            push_cast
            calc 2 * Real.pi * Complex.I * ((a : ℂ) * (m : ℂ) / (2 : ℂ) ^ u₀) +
                  2 * Real.pi * Complex.I * ((((j + 2 ^ u₀ - a) % 2 ^ u₀ : ℕ) : ℂ) * (m : ℂ) / (2 : ℂ) ^ u₀)
                = (2 * Real.pi * Complex.I) * (((a : ℂ) * (m : ℂ) / (2 : ℂ) ^ u₀) +
                    ((((j + 2 ^ u₀ - a) % 2 ^ u₀ : ℕ) : ℂ) * (m : ℂ) / (2 : ℂ) ^ u₀)) := by ring
              _ = (2 * Real.pi * Complex.I) * (((j : ℂ) * (m : ℂ) / (2 : ℂ) ^ u₀) +
                    (((a + (j + 2 ^ u₀ - a) % 2 ^ u₀) / 2 ^ u₀ * m : ℕ) : ℂ)) := by rw [hdiv_c]
              _ = _ := by rw [Nat.cast_mul]; ring
          rw [hexp, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
        calc bitHat u₀ r a * cT ((j + 2 ^ u₀ - a) % 2 ^ u₀) *
                eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)
            = bitHat u₀ r a * cT ((j + 2 ^ u₀ - a) % 2 ^ u₀) *
                (eC (((a : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀) *
                  eC (((((j + 2 ^ u₀ - a) % 2 ^ u₀ : ℕ) : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) := by
              rw [heC]
          _ = _ := by ring
      conv_rhs => rw [Finset.sum_congr rfl hgrp, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a ha
      have ha' := Finset.mem_range.mp ha
      have hmod_cases : ∀ x < 2 ^ u₀, (a + x) % 2 ^ u₀ =
          if a + x < 2 ^ u₀ then a + x else a + x - 2 ^ u₀ := by
        intro x hx
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · calc (a + x) % 2 ^ u₀ = ((a + x - 2 ^ u₀) + 2 ^ u₀) % 2 ^ u₀ := by
                conv_lhs => rw [show a + x = (a + x - 2 ^ u₀) + 2 ^ u₀ by omega]
            _ = (a + x - 2 ^ u₀) % 2 ^ u₀ := Nat.add_mod_right _ _
            _ = a + x - 2 ^ u₀ := Nat.mod_eq_of_lt (by omega)
      apply Finset.sum_bij (fun b _ => (a + b) % 2 ^ u₀)
      · intro b _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
      · intro b₁ hb₁ b₂ hb₂ h
        have h1 := Finset.mem_range.mp hb₁; have h2 := Finset.mem_range.mp hb₂
        rw [hmod_cases b₁ h1, hmod_cases b₂ h2] at h
        split_ifs at h <;> omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        refine ⟨(j + 2 ^ u₀ - a) % 2 ^ u₀, Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : a + (j + 2 ^ u₀ - a) = j + 2 ^ u₀ := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj']
      · intro b hb
        have hb' := Finset.mem_range.mp hb
        have hback : ((a + b) % 2 ^ u₀ + 2 ^ u₀ - a) % 2 ^ u₀ = b := by
          rw [hmod_cases b hb']
          split_ifs with hlt
          · rw [show a + b + 2 ^ u₀ - a = b + 2 ^ u₀ by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb']
          · rw [show a + b - 2 ^ u₀ + 2 ^ u₀ - a = b by omega, Nat.mod_eq_of_lt hb']
        rw [hback]

/-! ## Section 4: Explicit computable scale function `k(d)` -/

/-- Primitive-recursive collar reciprocal sequence `A_col(d, i)` for `i = 0, ..., d`. -/
def collarRecip (W_samp : ℕ → ℕ) (A_gap : ℕ) (d : ℕ) : ℕ → ℕ
  | 0 => max 10 (2 * A_gap + 1)
  | i + 1 =>
    let prev := collarRecip W_samp A_gap d i
    let D := max d 2
    let wi := W_samp (Nat.pair D (2 * prev)) + 1
    4 * max wi prev + 1

/-- Maximum sampler width reciprocal over `i < d`. -/
def maxWidthRecip (W_samp : ℕ → ℕ) (A_gap : ℕ) (d : ℕ) : ℕ :=
  (range d).fold max 1 (fun i =>
    W_samp (Nat.pair (max d 2) (2 * collarRecip W_samp A_gap d i)) + 1)

/-- Block count upper bound `b(d)`. -/
def blockCountBound (W_samp : ℕ → ℕ) (A_gap : ℕ) (d : ℕ) : ℕ :=
  maxWidthRecip W_samp A_gap d + 2 * d + 8

/-- Table-count parameter `S(d) = 2^{b(d) + 1}`. -/
def samplerS (W_samp : ℕ → ℕ) (A_gap : ℕ) (d : ℕ) : ℕ :=
  2 ^ (blockCountBound W_samp A_gap d + 1)

/-- Total number of descent test positions `T_tot(d)`. -/
def totalTests (W_samp : ℕ → ℕ) (A_gap : ℕ) (d : ℕ) : ℕ :=
  (d + 1) * (d + 2) * 2 ^ (blockCountBound W_samp A_gap d)

/-- Effective integer bound covering both `prop_box` and `D40cWalsh.lem_walsh_effective`
at orders `≤ S(d) + 2 * max(d, 2)`. -/
def boxScaleBound (K_box W_samp : ℕ → ℕ) (A_gap : ℕ) (d : ℕ) : ℕ :=
  let smax := samplerS W_samp A_gap d + 2 * max d 2
  let walshInv := 2 * walshB smax * 2 ^ (walshB smax * (smax + 1) + smax)
  let boxMax := (range (d + 1)).fold max 1 (fun j =>
    (range (d + 1)).fold max 1 (fun t =>
      K_box (Nat.pair j (Nat.pair t smax)) + 1))
  max (max boxMax walshInv) 4

/-- Effective integer bound for `prop_sampler` across all stages `i < d`. -/
def sampScaleBound (W_samp K_samp : ℕ → ℕ) (A_gap : ℕ) (d : ℕ) : ℕ :=
  let D := max d 2
  let b0 := blockCountBound W_samp A_gap d
  let S := samplerS W_samp A_gap d
  (range d).fold max 1 (fun i =>
    K_samp (Nat.pair D (Nat.pair (2 * collarRecip W_samp A_gap d i) (Nat.pair b0 S))) + 1)

/-- Mass budget `m_i` at test position `i` (`m_0 = 0`, `K_i = 2 M_box (m_i + 4) + 1`, `m_{i+1} = m_i + K_i`). -/
def massBudget (M_box : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let m := massBudget M_box i
    m + (2 * M_box * (m + 4) + 1)

/-- Threshold multiplier `K_i` at test position `i`. -/
def threshMult (M_box i : ℕ) : ℕ :=
  2 * M_box * (massBudget M_box i + 4) + 1

/-- Base integer `R(d)` for the asymptotic threshold `descentN0 = R(d)^16`. -/
def descentBase (K_box W_samp K_samp : ℕ → ℕ) (A_gap C_gap_nat c_gap_inv : ℕ) (d : ℕ) : ℕ :=
  let Ad1 := collarRecip W_samp A_gap d d
  let b0 := blockCountBound W_samp A_gap d
  let Ttot := totalTests W_samp A_gap d
  let Mbox := boxScaleBound K_box W_samp A_gap d
  let Msamp := sampScaleBound W_samp K_samp A_gap d
  let Mterm := massBudget Mbox Ttot
  let Wterm := b0 * threshMult Mbox Ttot
  let C_mid := Mterm + 4 * Wterm + 8
  let E_eta := 4 * c_gap_inv * (C_mid + 1) + 4
  2 ^ 18 * E_eta * (Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16)

/-- Asymptotic threshold `N₀(d) = descentBase(d)^16`. -/
def descentN0 (K_box W_samp K_samp : ℕ → ℕ) (A_gap C_gap_nat c_gap_inv : ℕ) (d : ℕ) : ℕ :=
  (descentBase K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d) ^ 16

/-- Explicit computable scale `k(d)` for `D40Bridge.independentPrefixes`. -/
def descentK (K_box W_samp K_samp : ℕ → ℕ) (A_gap C_gap_nat c_gap_inv : ℕ) (d : ℕ) : ℕ :=
  let Ad1 := collarRecip W_samp A_gap d d
  let b0 := blockCountBound W_samp A_gap d
  let Ttot := totalTests W_samp A_gap d
  let Mbox := boxScaleBound K_box W_samp A_gap d
  let Mterm := massBudget Mbox Ttot
  let Wterm := b0 * threshMult Mbox Ttot
  let C_mid := Mterm + 4 * Wterm + 8
  let E_eta := 4 * c_gap_inv * (C_mid + 1) + 4
  let N0 := descentN0 K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d
  max (8 * Ad1 + 2) (max (8 * E_eta * c_gap_inv + 8 * C_gap_nat + 32) (8 * N0))

/-- `descentK` is `Computable` whenever `K_box`, `W_samp`, `K_samp` are `Computable`. -/
lemma computable_descentK {K_box W_samp K_samp : ℕ → ℕ}
    (hKb : Computable K_box) (hWs : Computable W_samp) (hKs : Computable K_samp)
    (A_gap C_gap_nat c_gap_inv : ℕ) :
    Computable (descentK K_box W_samp K_samp A_gap C_gap_nat c_gap_inv) := by
  -- Every helper (`collarRecip`, `maxWidthRecip`, `blockCountBound`, `samplerS`,
  -- `totalTests`, `boxScaleBound`, `sampScaleBound`, `massBudget`, `threshMult`)
  -- is built from `K_box`, `W_samp`, `K_samp` by primitive recursion, `Nat.pair`,
  -- `+`, `*`, `^`, `max`, and bounded `Finset.fold max` (bounded recursion).
  have hcomp_max : Computable₂ (max : ℕ → ℕ → ℕ) := by
    have : (fun p : ℕ × ℕ => max p.1 p.2) = fun p => if p.1 ≤ p.2 then p.2 else p.1 := by
      ext ⟨a, b⟩; simp [max_def]
    exact Primrec₂.to_comp (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd)
      Primrec.snd Primrec.fst)
  have hcomp_fold : ∀ {f : ℕ → ℕ → ℕ}, Computable₂ f → ∀ {g : ℕ → ℕ}, Computable g →
      Computable (fun d => (range (g d)).fold max 1 (fun i => f d i)) := by
    intro f hf g hg
    -- Define `F (d, k) = (range k).fold max 1 (f d)` by recursion on `k`
    have hrec : Computable (fun p : ℕ × ℕ => (range p.2).fold max 1 (fun i => f p.1 i)) := by
      have hstep : ∀ d k, (range (k + 1)).fold max 1 (fun i => f d i) =
          max (f d k) ((range k).fold max 1 (fun i => f d i)) := by
        intro d k; rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]
      have hbase : ∀ d, (range 0).fold max 1 (fun i => f d i) = 1 := fun _ => rfl
      refine (Computable.nat_rec (α := ℕ × ℕ) (σ := ℕ) (f := fun p => p.2) (g := fun _ => 1)
        (h := fun p q => max (f p.1 q.1) q.2) Computable.snd (Computable.const 1) ?_).of_eq ?_
      · exact (hcomp_max.comp
            (hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
            (Computable.snd.comp Computable.snd)).to₂
      · rintro ⟨d, k⟩
        induction k with
        | zero => simp [hbase]
        | succ k ih => dsimp only at *; rw [hstep, ih]
    exact hrec.comp (Computable.id.pair hg)
  have hcol : Computable₂ (collarRecip W_samp A_gap) := by
    refine (Computable.nat_rec (α := ℕ × ℕ) (σ := ℕ) (f := fun p => p.2)
      (g := fun _ => max 10 (2 * A_gap + 1))
      (h := fun p q => 4 * max (W_samp (Nat.pair (max p.1 2) (2 * q.2)) + 1) q.2 + 1)
      Computable.snd (Computable.const _) ?_).to₂.of_eq ?_
    · have hD : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => max p.1.1 2) :=
        hcomp_max.comp (Computable.fst.comp Computable.fst) (Computable.const 2)
      have hprev : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) :=
        Computable.snd.comp Computable.snd
      have hwi : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
          W_samp (Nat.pair (max p.1.1 2) (2 * p.2.2)) + 1) :=
        (Primrec.succ.to_comp).comp (hWs.comp (Primrec₂.natPair.to_comp.comp hD
          ((Primrec.nat_mul.to_comp).comp (Computable.const 2) hprev)))
      exact ((Primrec.succ.to_comp).comp ((Primrec.nat_mul.to_comp).comp (Computable.const 4)
        (hcomp_max.comp hwi hprev))).to₂
    · rintro ⟨d, i⟩
      induction i with
      | zero => rfl
      | succ i ih => rw [collarRecip]; dsimp only at *; rw [ih]
  have hmwr : Computable (maxWidthRecip W_samp A_gap) := by
    apply hcomp_fold _ Computable.id
    have hD : Computable (fun p : ℕ × ℕ => max p.1 2) :=
      hcomp_max.comp Computable.fst (Computable.const 2)
    have h2c : Computable (fun p : ℕ × ℕ => 2 * collarRecip W_samp A_gap p.1 p.2) :=
      (Primrec.nat_mul.to_comp).comp (Computable.const 2) hcol
    exact (Primrec.succ.to_comp).comp (hWs.comp (Primrec₂.natPair.to_comp.comp hD h2c))
  have hb : Computable (blockCountBound W_samp A_gap) :=
    (Primrec.nat_add.to_comp).comp
      ((Primrec.nat_add.to_comp).comp hmwr
        ((Primrec.nat_mul.to_comp).comp (Computable.const 2) Computable.id))
      (Computable.const 8)
  have hpow2 : Computable (fun n : ℕ => 2 ^ n) :=
    ((Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp).comp (Computable.const 2) Computable.id
  have hS : Computable (samplerS W_samp A_gap) :=
    hpow2.comp ((Primrec.succ.to_comp).comp hb)
  have hTtot : Computable (totalTests W_samp A_gap) :=
    (Primrec.nat_mul.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp
        ((Primrec.succ.to_comp).comp Computable.id)
        ((Primrec.nat_add.to_comp).comp Computable.id (Computable.const 2)))
      (hpow2.comp hb)
  have hMbox : Computable (boxScaleBound K_box W_samp A_gap) := by
    have hsmax : Computable (fun d => samplerS W_samp A_gap d + 2 * max d 2) :=
      (Primrec.nat_add.to_comp).comp hS
        ((Primrec.nat_mul.to_comp).comp (Computable.const 2)
          (hcomp_max.comp Computable.id (Computable.const 2)))
    have hwb : Computable walshB :=
      (Primrec.nat_add.to_comp).comp
        ((Primrec.nat_mul.to_comp).comp (Computable.const 2) Computable.id)
        (Computable.const 5)
    have hwinv : Computable (fun d =>
        2 * walshB (samplerS W_samp A_gap d + 2 * max d 2) *
          2 ^ (walshB (samplerS W_samp A_gap d + 2 * max d 2) *
            (samplerS W_samp A_gap d + 2 * max d 2 + 1) +
            (samplerS W_samp A_gap d + 2 * max d 2))) := by
      have hwbs := hwb.comp hsmax
      exact (Primrec.nat_mul.to_comp).comp
        ((Primrec.nat_mul.to_comp).comp (Computable.const 2) hwbs)
        (hpow2.comp ((Primrec.nat_add.to_comp).comp
          ((Primrec.nat_mul.to_comp).comp hwbs ((Primrec.succ.to_comp).comp hsmax))
          hsmax))
    have hinner : Computable₂ (fun d j =>
        (range (d + 1)).fold max 1 (fun t =>
          K_box (Nat.pair j (Nat.pair t (samplerS W_samp A_gap d + 2 * max d 2))) + 1)) := by
      have hf : Computable₂ (fun p : ℕ × ℕ => fun t : ℕ =>
          K_box (Nat.pair p.2 (Nat.pair t (samplerS W_samp A_gap p.1 + 2 * max p.1 2))) + 1) := by
        have h1 : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.2) :=
          Computable.snd.comp Computable.fst
        have h2 : Computable (fun q : (ℕ × ℕ) × ℕ => q.2) := Computable.snd
        have h3 : Computable (fun q : (ℕ × ℕ) × ℕ =>
            samplerS W_samp A_gap q.1.1 + 2 * max q.1.1 2) :=
          hsmax.comp (Computable.fst.comp Computable.fst)
        exact (Primrec.succ.to_comp).comp (hKb.comp (Primrec₂.natPair.to_comp.comp h1
          (Primrec₂.natPair.to_comp.comp h2 h3)))
      have hg : Computable (fun p : ℕ × ℕ => p.1 + 1) :=
        (Primrec.succ.to_comp).comp Computable.fst
      -- Apply bounded fold on `ℕ × ℕ`
      have hrec : Computable (fun p : (ℕ × ℕ) × ℕ =>
          (range p.2).fold max 1 (fun t =>
            K_box (Nat.pair p.1.2 (Nat.pair t (samplerS W_samp A_gap p.1.1 + 2 * max p.1.1 2))) + 1)) := by
        refine (Computable.nat_rec (α := (ℕ × ℕ) × ℕ) (σ := ℕ) (f := fun q => q.2) (g := fun _ => 1)
          (h := fun p r => max (K_box (Nat.pair p.1.2 (Nat.pair r.1 (samplerS W_samp A_gap p.1.1 + 2 * max p.1.1 2))) + 1) r.2)
          Computable.snd (Computable.const 1) ?_).of_eq ?_
        · exact (hcomp_max.comp
            (hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
            (Computable.snd.comp Computable.snd)).to₂
        · rintro ⟨⟨d, j⟩, k⟩
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]
            dsimp only at *; rw [ih]
      exact (hrec.comp (Computable.id.pair hg)).to₂
    have houter : Computable (fun d =>
        (range (d + 1)).fold max 1 (fun j =>
          (range (d + 1)).fold max 1 (fun t =>
            K_box (Nat.pair j (Nat.pair t (samplerS W_samp A_gap d + 2 * max d 2))) + 1))) :=
      hcomp_fold hinner ((Primrec.succ.to_comp).comp Computable.id)
    exact hcomp_max.comp (hcomp_max.comp houter hwinv) (Computable.const 4)
  have hMsamp : Computable (sampScaleBound W_samp K_samp A_gap) := by
    apply hcomp_fold _ Computable.id
    have hD : Computable (fun p : ℕ × ℕ => max p.1 2) :=
      hcomp_max.comp Computable.fst (Computable.const 2)
    have h2c : Computable (fun p : ℕ × ℕ => 2 * collarRecip W_samp A_gap p.1 p.2) :=
      (Primrec.nat_mul.to_comp).comp (Computable.const 2) hcol
    have hb1 : Computable (fun p : ℕ × ℕ => blockCountBound W_samp A_gap p.1) :=
      hb.comp Computable.fst
    have hS1 : Computable (fun p : ℕ × ℕ => samplerS W_samp A_gap p.1) :=
      hS.comp Computable.fst
    exact (Primrec.succ.to_comp).comp (hKs.comp
      (Primrec₂.natPair.to_comp.comp hD
        (Primrec₂.natPair.to_comp.comp h2c
          (Primrec₂.natPair.to_comp.comp hb1 hS1))))
  have hmassB : Computable₂ massBudget := by
    refine (Computable.nat_rec (α := ℕ × ℕ) (σ := ℕ) (f := fun p => p.2) (g := fun _ => 0)
      (h := fun p q => q.2 + (2 * p.1 * (q.2 + 4) + 1))
      Computable.snd (Computable.const 0) ?_).to₂.of_eq ?_
    · have hM : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) := Computable.fst.comp Computable.fst
      have hm : Computable (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) := Computable.snd.comp Computable.snd
      exact ((Primrec.nat_add.to_comp).comp hm
        ((Primrec.succ.to_comp).comp ((Primrec.nat_mul.to_comp).comp
          ((Primrec.nat_mul.to_comp).comp (Computable.const 2) hM)
          ((Primrec.nat_add.to_comp).comp hm (Computable.const 4))))).to₂
    · rintro ⟨M, i⟩
      induction i with
      | zero => rfl
      | succ i ih => rw [massBudget]; dsimp only at *; rw [ih]
  have hthresh : Computable₂ threshMult := by
    have h1 : Computable (fun p : ℕ × ℕ => massBudget p.1 p.2) := hmassB
    exact (Primrec.succ.to_comp).comp ((Primrec.nat_mul.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp (Computable.const 2) Computable.fst)
      ((Primrec.nat_add.to_comp).comp h1 (Computable.const 4)))
  -- Compose the final arithmetic formula of `descentK`
  have hAd1 : Computable (fun d => collarRecip W_samp A_gap d d) :=
    hcol.comp Computable.id Computable.id
  have hMterm : Computable (fun d => massBudget (boxScaleBound K_box W_samp A_gap d)
      (totalTests W_samp A_gap d)) :=
    hmassB.comp hMbox hTtot
  have hWterm : Computable (fun d => blockCountBound W_samp A_gap d *
      threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) :=
    (Primrec.nat_mul.to_comp).comp hb (hthresh.comp hMbox hTtot)
  have hCmid : Computable (fun d => massBudget (boxScaleBound K_box W_samp A_gap d)
      (totalTests W_samp A_gap d) + 4 * (blockCountBound W_samp A_gap d *
      threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 8) :=
    (Primrec.nat_add.to_comp).comp
      ((Primrec.nat_add.to_comp).comp hMterm
        ((Primrec.nat_mul.to_comp).comp (Computable.const 4) hWterm))
      (Computable.const 8)
  have hEeta : Computable (fun d => 4 * c_gap_inv *
      (massBudget (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d) +
        4 * (blockCountBound W_samp A_gap d *
          threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 8 + 1) + 4) :=
    (Primrec.nat_add.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp (Computable.const (4 * c_gap_inv))
        ((Primrec.succ.to_comp).comp hCmid))
      (Computable.const 4)
  have hBase : Computable (descentBase K_box W_samp K_samp A_gap C_gap_nat c_gap_inv) := by
    unfold descentBase
    have hsum : Computable (fun d =>
        collarRecip W_samp A_gap d d + sampScaleBound W_samp K_samp A_gap d +
          totalTests W_samp A_gap d + boxScaleBound K_box W_samp A_gap d +
          massBudget (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d) +
          C_gap_nat + c_gap_inv + 16) :=
      (Primrec.nat_add.to_comp).comp
        ((Primrec.nat_add.to_comp).comp
          ((Primrec.nat_add.to_comp).comp
            ((Primrec.nat_add.to_comp).comp
              ((Primrec.nat_add.to_comp).comp
                ((Primrec.nat_add.to_comp).comp
                  ((Primrec.nat_add.to_comp).comp hAd1 hMsamp) hTtot) hMbox)
              hMterm)
            (Computable.const C_gap_nat))
          (Computable.const c_gap_inv))
        (Computable.const 16)
    exact (Primrec.nat_mul.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp (Computable.const (2 ^ 18)) hEeta) hsum
  have hN0 : Computable (descentN0 K_box W_samp K_samp A_gap C_gap_nat c_gap_inv) := by
    unfold descentN0
    exact ((Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp).comp hBase (Computable.const 16)
  unfold descentK
  exact hcomp_max.comp
    ((Primrec.nat_add.to_comp).comp
      ((Primrec.nat_mul.to_comp).comp (Computable.const 8) hAd1)
      (Computable.const 2))
    (hcomp_max.comp
      ((Primrec.nat_add.to_comp).comp
        ((Primrec.nat_add.to_comp).comp
          ((Primrec.nat_mul.to_comp).comp
            ((Primrec.nat_mul.to_comp).comp (Computable.const 8) hEeta)
            (Computable.const c_gap_inv))
          (Computable.const (8 * C_gap_nat)))
        (Computable.const 32))
      ((Primrec.nat_mul.to_comp).comp (Computable.const 8) hN0))

/-! ## Section 5: Explicit block partition & Shell descent (H1 l.439–525) -/

/-- A product of block-anchored phases on a `b`-block partition of `Fin n`. -/
structure ProdTerm (n b : ℕ) where
  coeff : ℂ
  phase : Finset (Fin b) → Phase n

/-- Evaluate a `ProdTerm` on a binary word `x : Word n`. -/
def evalProdTerm {n b : ℕ} (T : ProdTerm n b) (x : Word n) : ℂ :=
  T.coeff * ∏ V : Finset (Fin b), phaseVal (T.phase V) x

/-- A `ProdTerm` is valid at stage `k` (with degree bound `d`) if:
- `T.phase V = 0` for `V = ∅` or `V.card > k`,
- every `T.phase V` has `degreeLE d` and depends only on bits in `V`,
- every `T.phase V` vanishes whenever any block `j ∈ V` is zero. -/
def ProdTermValid {n b : ℕ} (lo hi : Fin b → ℕ) (d k : ℕ) (T : ProdTerm n b) : Prop :=
  (∀ V : Finset (Fin b), degreeLE d (T.phase V)) ∧
  (∀ V : Finset (Fin b), ∀ x, T.phase V x = T.phase V (keepBlockSet lo hi V x)) ∧
  (∀ V : Finset (Fin b), ∀ j ∈ V, ∀ x,
    (∀ i : Fin n, lo j ≤ i.val → i.val < hi j → x i = 0) → T.phase V x = 0) ∧
  (∀ V : Finset (Fin b), (V = ∅ ∨ k < V.card) → ∀ x, T.phase V x = 0)

/-- Construct the explicit block partition refining all collar boundaries and `[k₀, u₀)`. -/
lemma exists_block_partition (n d W_min : ℕ) (e : Fin (d + 1) → ℕ)
    (hn : 1 ≤ n) (hW : 1 ≤ W_min)
    (he : ∀ i : Fin (d + 1), 2 * e i ≤ n) :
    ∃ (b : ℕ) (lo hi : Fin b → ℕ),
      b ≤ W_min + 2 * d + 8 ∧
      (∀ j : Fin b, lo j < hi j ∧ hi j ≤ n ∧ hi j - lo j ≤ n / W_min + 1) ∧
      (∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j) ∧
      (∀ r : Fin (d + 1), ∀ j : Fin b,
        (hi j ≤ e r ∨ e r ≤ lo j) ∧ (hi j ≤ n - e r ∨ n - e r ≤ lo j)) ∧
      (∀ j : Fin b,
        (hi j ≤ 8 * n / 25 ∨ 8 * n / 25 ≤ lo j) ∧
        (hi j ≤ 17 * n / 25 ∨ 17 * n / 25 ≤ lo j)) := by
  -- Collect all cut points in `[0, n]`:
  -- `0`, `n`, `8*n/25`, `17*n/25`, `e r`, `n - e r`, and `q * (n / W_min + 1)` for `q ≤ W_min`.
  let step : ℕ := n / W_min + 1
  let gridPts : Finset ℕ := (range (W_min + 1)).image (fun q => min (q * step) n)
  let colPts : Finset ℕ :=
    (Finset.univ : Finset (Fin (d + 1))).image e ∪
    (Finset.univ : Finset (Fin (d + 1))).image (fun r => n - e r)
  let cuts : Finset ℕ := ({0, n, 8 * n / 25, 17 * n / 25} : Finset ℕ) ∪ colPts ∪ gridPts
  have h0_mem : 0 ∈ cuts := by simp [cuts]
  have hn_mem : n ∈ cuts := by simp [cuts]
  have hcuts_le : ∀ x ∈ cuts, x ≤ n := by
    intro x hx
    simp only [cuts, colPts, gridPts, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range] at hx
    rcases hx with (((rfl | rfl | rfl | rfl) | (⟨r, rfl⟩ | ⟨r, rfl⟩)) | ⟨q, _, rfl⟩)
    · exact Nat.zero_le n
    · exact le_rfl
    · omega
    · omega
    · have := he r; omega
    · exact Nat.sub_le n (e r)
    · exact min_le_right _ _
  -- Sort `cuts` into a strictly increasing list `L` of length `cuts.card ≥ 2`
  let L : List ℕ := cuts.sort (· ≤ ·)
  have hL_len : L.length = cuts.card := Finset.length_sort _
  have hL_ge2 : 2 ≤ L.length := by
    rw [hL_len]
    have hpair : ({0, n} : Finset ℕ) ⊆ cuts := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h0_mem
      · rw [Finset.mem_singleton.mp hx']; exact hn_mem
    have hne0 : (0 : ℕ) ≠ n := by omega
    calc 2 = ({0, n} : Finset ℕ).card := (Finset.card_pair hne0).symm
      _ ≤ cuts.card := Finset.card_le_card hpair
  have hL_sorted : L.Pairwise (· < ·) :=
    ((Finset.pairwise_sort (s := cuts) (r := (· ≤ ·))).and
      (Finset.sort_nodup (s := cuts) (r := (· ≤ ·)))).imp fun h => lt_of_le_of_ne h.1 h.2
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ cuts := fun x => Finset.mem_sort _
  have hL_card_le : cuts.card ≤ W_min + 2 * d + 9 := by
    have h1 : ({0, n, 8 * n / 25, 17 * n / 25} : Finset ℕ).card ≤ 4 := by
      have c1 := Finset.card_insert_le 0 ({n, 8 * n / 25, 17 * n / 25} : Finset ℕ)
      have c2 := Finset.card_insert_le n ({8 * n / 25, 17 * n / 25} : Finset ℕ)
      have c3 := Finset.card_insert_le (8 * n / 25) ({17 * n / 25} : Finset ℕ)
      have c4 : ({17 * n / 25} : Finset ℕ).card = 1 := Finset.card_singleton _
      omega
    have h2 : colPts.card ≤ 2 * (d + 1) := by
      calc colPts.card ≤ ((Finset.univ : Finset (Fin (d + 1))).image e).card +
            ((Finset.univ : Finset (Fin (d + 1))).image (fun r => n - e r)).card := Finset.card_union_le _ _
        _ ≤ (d + 1) + (d + 1) := by
            have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (d + 1)))) (f := e)
            have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (d + 1)))) (f := fun r => n - e r)
            simp at *
            omega
        _ = 2 * (d + 1) := by ring
    have h3 : gridPts.card ≤ W_min + 1 := by
      calc gridPts.card ≤ (range (W_min + 1)).card := Finset.card_image_le
        _ = W_min + 1 := Finset.card_range _
    -- Note `0 ∈ gridPts` AND `0 ∈ {0, n, ...}`, so union loses at least 1 overlap (actually `0` is in both!)
    have h0_grid : 0 ∈ gridPts := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    have h0_left : 0 ∈ ({0, n, 8 * n / 25, 17 * n / 25} : Finset ℕ) ∪ colPts := by simp
    have hinter : 1 ≤ ((({0, n, 8 * n / 25, 17 * n / 25} : Finset ℕ) ∪ colPts) ∩ gridPts).card :=
      Finset.one_le_card.mpr ⟨0, Finset.mem_inter.mpr ⟨h0_left, h0_grid⟩⟩
    have hunion := Finset.card_union_add_card_inter (({0, n, 8 * n / 25, 17 * n / 25} : Finset ℕ) ∪ colPts) gridPts
    have hunion1 := Finset.card_union_le ({0, n, 8 * n / 25, 17 * n / 25} : Finset ℕ) colPts
    dsimp only [cuts] at *
    omega
  -- Consecutive elements of `L` form the `b = L.length - 1` blocks!
  let b : ℕ := L.length - 1
  let lo : Fin b → ℕ := fun j => L[j.val]'(by omega)
  let hi : Fin b → ℕ := fun j => L[j.val + 1]'(by omega)
  have hlo_lt_hi : ∀ j : Fin b, lo j < hi j := fun j =>
    List.pairwise_iff_getElem.mp hL_sorted j.val (j.val + 1) (by omega) (by omega) (by omega)
  have hL_first : L[0]'(by omega) = 0 := by
    have hmem0 : 0 ∈ L := (hL_mem 0).mpr h0_mem
    obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hmem0
    by_cases hk0 : k = 0
    · subst hk0; exact hEq
    · have := List.pairwise_iff_getElem.mp hL_sorted 0 k (by omega) hk (by omega)
      omega
  have hL_last : L[b]'(by omega) = n := by
    have hmemn : n ∈ L := (hL_mem n).mpr hn_mem
    obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hmemn
    by_cases hkb : k = b
    · subst hkb; exact hEq
    · have hlt := List.pairwise_iff_getElem.mp hL_sorted k b hk (by omega) (by omega)
      have hle := hcuts_le (L[b]'(by omega)) ((hL_mem _).mp (List.getElem_mem _))
      omega
  have hno_cut_inside : ∀ (j : Fin b) (c : ℕ), c ∈ cuts → hi j ≤ c ∨ c ≤ lo j := by
    intro j c hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hL_mem c).mpr hc)
    by_cases hle : k ≤ j.val
    · right
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hL_sorted k j.val hk (by omega) hlt)
    · left
      have hge : j.val + 1 ≤ k := by omega
      rcases eq_or_lt_of_le hge with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hL_sorted (j.val + 1) k (by omega) hk hlt)
  refine ⟨b, lo, hi, by omega, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨hlo_lt_hi j, hcuts_le (hi j) ((hL_mem _).mp (List.getElem_mem _)), ?_⟩
    -- Width `hi j - lo j ≤ step`: there is a grid point `q * step` in `(lo j, lo j + step]`
    let q : ℕ := lo j / step + 1
    have hq_le : q ≤ W_min := by
      have hlo_lt_n : lo j < n := lt_of_lt_of_le (hlo_lt_hi j) (hcuts_le (hi j) ((hL_mem _).mp (List.getElem_mem _)))
      have hmul : W_min * step > n := by
        have := Nat.div_add_mod n W_min
        have := Nat.mod_lt n (by omega : 0 < W_min)
        dsimp only [step]
        nlinarith
      have hdiv_lt : lo j / step < W_min := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        omega
      omega
    have hpt_mem : min (q * step) n ∈ cuts :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr (by omega), rfl⟩)
    have hgt : lo j < min (q * step) n := by
      have hlo_lt_n : lo j < n := lt_of_lt_of_le (hlo_lt_hi j) (hcuts_le (hi j) ((hL_mem _).mp (List.getElem_mem _)))
      have hq_gt : lo j < q * step := by
        have := Nat.lt_div_mul_add (a := lo j) (b := step) (by positivity)
        dsimp only [q]; nlinarith
      exact lt_min hq_gt hlo_lt_n
    rcases hno_cut_inside j (min (q * step) n) hpt_mem with hhi_le | hle_lo
    · have : q * step ≤ lo j + step := by
        have := Nat.div_mul_le_self (lo j) step
        dsimp only [q]; nlinarith
      have : hi j ≤ q * step := le_trans hhi_le (min_le_left _ _)
      omega
    · omega
  · intro i
    -- Unique index `j : Fin b` with `L[j] ≤ i.val < L[j+1]`
    have hex : ∃ j : Fin b, lo j ≤ i.val ∧ i.val < hi j := by
      let S_le : Finset (Fin b) := Finset.univ.filter (fun j : Fin b => lo j ≤ i.val)
      have h0_in : (⟨0, by omega⟩ : Fin b) ∈ S_le := by
        simp [S_le, lo, hL_first]
      let jmax := S_le.max' ⟨⟨0, by omega⟩, h0_in⟩
      have hjmax_le : lo jmax ≤ i.val := (Finset.mem_filter.mp (Finset.max'_mem S_le _)).2
      refine ⟨jmax, hjmax_le, ?_⟩
      by_contra hnot
      push_neg at hnot
      by_cases hlast : jmax.val + 1 = b
      · have : hi jmax = n := by
          dsimp [hi]
          have hget : ∀ a (ha : a < L.length), a = b → L[a] = n := fun a _ h => by subst h; exact hL_last
          exact hget _ _ hlast
        have := i.isLt; omega
      · let jnext : Fin b := ⟨jmax.val + 1, by omega⟩
        have hjnext_in : jnext ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        have := Finset.le_max' S_le jnext hjnext_in
        have : jnext.val ≤ jmax.val := this
        dsimp [jnext] at this; omega
    rcases hex with ⟨j, hj⟩
    refine ⟨j, hj, fun j' hj' => ?_⟩
    by_contra hne
    have hlt_or : j'.val < j.val ∨ j.val < j'.val := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
    rcases hlt_or with hlt | hlt
    · have hle : hi j' ≤ lo j := by
        by_cases heq : j'.val + 1 = j.val
        · dsimp [hi, lo]
          have hget : ∀ a c (ha : a < L.length) (hc : c < L.length), a = c → L[a] = L[c] :=
            fun a c _ _ h => by subst h; rfl
          exact le_of_eq (hget _ _ _ _ heq)
        · exact le_of_lt (List.pairwise_iff_getElem.mp hL_sorted (j'.val + 1) j.val (by omega) (by omega) (by omega))
      omega
    · have hle : hi j ≤ lo j' := by
        by_cases heq : j.val + 1 = j'.val
        · dsimp [hi, lo]
          have hget : ∀ a c (ha : a < L.length) (hc : c < L.length), a = c → L[a] = L[c] :=
            fun a c _ _ h => by subst h; rfl
          exact le_of_eq (hget _ _ _ _ heq)
        · exact le_of_lt (List.pairwise_iff_getElem.mp hL_sorted (j.val + 1) j'.val (by omega) (by omega) (by omega))
      omega
  · intro r j
    refine ⟨hno_cut_inside j (e r) ?_, hno_cut_inside j (n - e r) ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)))
  · intro j
    refine ⟨hno_cut_inside j (8 * n / 25) (by simp [cuts]),
            hno_cut_inside j (17 * n / 25) (by simp [cuts])⟩

/-! ### Helper lemmas for block tables, `t = 1` box norm, powerset bound, and asymptotics -/

/-- For a single block (`t = 1`), `cartesianBoxNorm` equals `cyclicGowersNorm`. -/
lemma cartesianBoxNorm_one_eq_cyclicGowersNorm (m : Fin 1 → ℕ) (s : Fin 1 → ℕ)
    (f : (∀ b : Fin 1, ZMod (2 ^ (m b))) → ℂ) :
    cartesianBoxNorm m s f =
      cyclicGowersNorm (m 0) (s 0)
        (fun x => f (fun b => cast (congrArg (fun b => ZMod (2 ^ (m b))) (Fin.eq_zero b).symm) x)) := by
  unfold cartesianBoxNorm cyclicGowersNorm
  dsimp only
  have hsum_s : (∑ b : Fin 1, s b) = s 0 := by simp
  have hsum_ms : (∑ b : Fin 1, m b * (s b + 1)) = m 0 * (s 0 + 1) := by simp
  rw [hsum_s, hsum_ms]
  refine congrArg (· ^ ((1 : ℝ) / (2 : ℝ) ^ s 0)) (congrArg norm (congrArg (· / (2 : ℂ) ^ (m 0 * (s 0 + 1))) ?_))
  let ex : (∀ b : Fin 1, ZMod (2 ^ (m b))) ≃ ZMod (2 ^ (m 0)) :=
    { toFun := fun x => x 0
      invFun := fun x₀ b => cast (congrArg (fun b => ZMod (2 ^ (m b))) (Fin.eq_zero b).symm) x₀
      left_inv := fun x => by ext b; cases Fin.eq_zero b; rfl
      right_inv := fun _ => rfl }
  let eh : (∀ b : Fin 1, Fin (s b) → ZMod (2 ^ (m b))) ≃ (Fin (s 0) → ZMod (2 ^ (m 0))) :=
    { toFun := fun h => h 0
      invFun := fun h₀ b => cast (congrArg (fun b => Fin (s b) → ZMod (2 ^ (m b))) (Fin.eq_zero b).symm) h₀
      left_inv := fun h => by ext b i; cases Fin.eq_zero b; rfl
      right_inv := fun _ => rfl }
  let eω : (∀ b : Fin 1, Fin (s b) → Bool) ≃ (Fin (s 0) → Bool) :=
    { toFun := fun ω => ω 0
      invFun := fun ω₀ b => cast (congrArg (fun b => Fin (s b) → Bool) (Fin.eq_zero b).symm) ω₀
      left_inv := fun ω => by ext b i; cases Fin.eq_zero b; rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv (M := ℂ) ex _ _ fun x => ?_
  refine Fintype.sum_equiv (M := ℂ) eh _ _ fun h => ?_
  refine Fintype.prod_equiv (M := ℂ) eω _ _ fun ω => ?_
  have hpar : (∑ b : Fin 1, (Finset.univ.filter (fun l : Fin (s b) => ω b l = true)).card) =
      (Finset.univ.filter (fun i : Fin (s 0) => ω 0 i = true)).card := by simp
  have harg : (fun b : Fin 1 => x b + ∑ l : Fin (s b), if ω b l then h b l else 0) =
      (fun b : Fin 1 => cast (congrArg (fun b => ZMod (2 ^ (m b))) (Fin.eq_zero b).symm)
        (x 0 + ∑ i : Fin (s 0), if ω 0 i then h 0 i else 0)) := by
    ext b; cases Fin.eq_zero b; rfl
  simp only [ex, eh, eω, Equiv.coe_fn_mk, hpar, harg]

lemma cartesianBoxNorm_card_one_eq_cyclicGowersNorm {t : ℕ} (ht : t = 1)
    (m : Fin t → ℕ) (s : Fin t → ℕ) (f : (∀ b : Fin t, ZMod (2 ^ (m b))) → ℂ) :
    cartesianBoxNorm m s f =
      cyclicGowersNorm (m ⟨0, by omega⟩) (s ⟨0, by omega⟩)
        (fun x => f (fun b => cast (congrArg (fun b => ZMod (2 ^ (m b)))
          (Fin.ext (by omega) : (⟨0, by omega⟩ : Fin t) = b)) x)) := by
  subst ht; simpa using cartesianBoxNorm_one_eq_cyclicGowersNorm m s f

/-- Multiplying `f` by a unit-modulus scalar `c` leaves `cyclicGowersNorm` unchanged for `s ≥ 1`. -/
lemma cyclicGowersNorm_const_mul {m s : ℕ} (hs : 1 ≤ s) (c : ℂ) (hc : ‖c‖ = 1)
    (f : ZMod (2 ^ m) → ℂ) :
    cyclicGowersNorm m s (fun x => c * f x) = cyclicGowersNorm m s f := by
  unfold cyclicGowersNorm
  have hsum_eq : (∑ x : ZMod (2 ^ m), ∑ h : Fin s → ZMod (2 ^ m), ∏ ω : Fin s → Bool,
      conjBy (Finset.univ.filter (fun i : Fin s => ω i = true)).card
        (c * f (x + ∑ i : Fin s, if ω i then h i else 0))) =
      ∑ x : ZMod (2 ^ m), ∑ h : Fin s → ZMod (2 ^ m), ∏ ω : Fin s → Bool,
      conjBy (Finset.univ.filter (fun i : Fin s => ω i = true)).card
        (f (x + ∑ i : Fin s, if ω i then h i else 0)) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => ?_
    have hprod_c : (∏ ω : Fin s → Bool,
        conjBy (Finset.univ.filter (fun i : Fin s => ω i = true)).card c) = 1 := by
      let i0 : Fin s := ⟨0, hs⟩
      let flip0 : (Fin s → Bool) → (Fin s → Bool) := fun ω i => if i = i0 then !(ω i) else ω i
      have hinv : Function.Involutive flip0 := by
        intro ω; ext i; by_cases hi : i = i0 <;> simp [flip0, hi]
      have hpar_flip : ∀ ω,
          ((Finset.univ.filter (fun i : Fin s => flip0 ω i = true)).card % 2 = 0) ↔
          ¬ ((Finset.univ.filter (fun i : Fin s => ω i = true)).card % 2 = 0) := by
        intro ω
        by_cases h0 : ω i0 = true
        · have hcard : (Finset.univ.filter (fun i : Fin s => ω i = true)) =
              insert i0 (Finset.univ.filter (fun i : Fin s => flip0 ω i = true)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flip0]
            by_cases hi : i = i0
            · subst hi; simp [h0]
            · simp [hi]
          have hnotmem : i0 ∉ Finset.univ.filter (fun i : Fin s => flip0 ω i = true) := by simp [flip0, h0]
          rw [hcard, Finset.card_insert_eq_ite, if_neg hnotmem]; omega
        · have h0' : ω i0 = false := Bool.eq_false_iff.mpr h0
          have hcard : (Finset.univ.filter (fun i : Fin s => flip0 ω i = true)) =
              insert i0 (Finset.univ.filter (fun i : Fin s => ω i = true)) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flip0]
            by_cases hi : i = i0
            · subst hi; simp [h0']
            · simp [hi]
          have hnotmem : i0 ∉ Finset.univ.filter (fun i : Fin s => ω i = true) := by simp [h0']
          rw [hcard, Finset.card_insert_eq_ite, if_neg hnotmem]; omega
      let E0 := Finset.univ.filter (fun ω : Fin s → Bool => ω i0 = false)
      let E1 := Finset.univ.filter (fun ω : Fin s → Bool => ω i0 = true)
      have hunion : (Finset.univ : Finset (Fin s → Bool)) = E0 ∪ E1 := by
        ext ω; simp [E0, E1]
      have hdisj : Disjoint E0 E1 := by
        rw [Finset.disjoint_left]; intro ω h0 h1
        simp only [E0, E1, Finset.mem_filter] at h0 h1; rw [h0.2] at h1; exact Bool.false_ne_true h1.2
      rw [hunion, Finset.prod_union hdisj]
      have hbij : ∏ ω ∈ E1, conjBy (Finset.univ.filter (fun i : Fin s => ω i = true)).card c =
          ∏ ω ∈ E0, conjBy (Finset.univ.filter (fun i : Fin s => flip0 ω i = true)).card c := by
        refine Finset.prod_bij (fun ω _ => flip0 ω) ?_ ?_ ?_ ?_
        · intro ω hω; simp only [E0, E1, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
          simp [flip0, hω]
        · intro ω₁ _ ω₂ _ heq; exact hinv.injective heq
        · intro ω hω
          refine ⟨flip0 ω, ?_, hinv ω⟩
          simp only [E0, E1, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
          simp [flip0, hω]
        · intro ω _; rw [hinv ω]
      rw [hbij, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun ω _ => ?_
      have hcc : c * starRingEnd ℂ c = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
      unfold conjBy
      by_cases hp : (Finset.univ.filter (fun i : Fin s => ω i = true)).card % 2 = 0
      · have hp' : ¬ ((Finset.univ.filter (fun i : Fin s => flip0 ω i = true)).card % 2 = 0) := by
          rw [hpar_flip]; exact not_not.mpr hp
        simp [hp, hp', hcc]
      · have hp' : (Finset.univ.filter (fun i : Fin s => flip0 ω i = true)).card % 2 = 0 :=
          (hpar_flip ω).mpr hp
        simp [hp, hp', mul_comm, hcc]
    have hsplit : (∏ ω : Fin s → Bool,
        conjBy (Finset.univ.filter (fun i : Fin s => ω i = true)).card
          (c * f (x + ∑ i : Fin s, if ω i then h i else 0))) =
        (∏ ω : Fin s → Bool,
          conjBy (Finset.univ.filter (fun i : Fin s => ω i = true)).card c) *
        (∏ ω : Fin s → Bool,
          conjBy (Finset.univ.filter (fun i : Fin s => ω i = true)).card
            (f (x + ∑ i : Fin s, if ω i then h i else 0))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ω _ => ?_
      unfold conjBy; split_ifs <;> simp [map_mul]
    rw [hsplit, hprod_c, one_mul]
  rw [hsum_eq]

/-- Any `1`-bounded function on `ZMod (2 ^ m)` has `cyclicGowersNorm ≤ 1`. -/
lemma cyclicGowersNorm_le_one {m s : ℕ} (f : ZMod (2 ^ m) → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) : cyclicGowersNorm m s f ≤ 1 := by
  unfold cyclicGowersNorm
  have hden : (0 : ℝ) < (2 : ℝ) ^ (m * (s + 1)) := by positivity
  have hsum_le : ‖∑ x : ZMod (2 ^ m), ∑ h : Fin s → ZMod (2 ^ m),
      ∏ ω : Fin s → Bool,
        conjBy (Finset.univ.filter (fun i : Fin s => ω i = true)).card
          (f (x + ∑ i : Fin s, if ω i then h i else 0))‖ ≤
      (2 : ℝ) ^ (m * (s + 1)) := by
    calc ‖∑ x : ZMod (2 ^ m), ∑ h : Fin s → ZMod (2 ^ m),
            ∏ ω : Fin s → Bool,
              conjBy (Finset.univ.filter (fun i : Fin s => ω i = true)).card
                (f (x + ∑ i : Fin s, if ω i then h i else 0))‖
        ≤ ∑ x : ZMod (2 ^ m), ‖∑ h : Fin s → ZMod (2 ^ m),
            ∏ ω : Fin s → Bool,
              conjBy (Finset.univ.filter (fun i : Fin s => ω i = true)).card
                (f (x + ∑ i : Fin s, if ω i then h i else 0))‖ := norm_sum_le _ _
      _ ≤ ∑ _x : ZMod (2 ^ m), ∑ _h : Fin s → ZMod (2 ^ m), (1 : ℝ) := by
          refine Finset.sum_le_sum fun x _ => le_trans (norm_sum_le _ _) ?_
          refine Finset.sum_le_sum fun h _ => ?_
          rw [norm_prod]
          have hple : ∀ S : Finset (Fin s → Bool),
              ∏ ω ∈ S, ‖conjBy (Finset.univ.filter (fun i : Fin s => ω i = true)).card
                (f (x + ∑ i : Fin s, if ω i then h i else 0))‖ ≤ 1 := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | insert ω S hω ih =>
              rw [Finset.prod_insert hω]
              refine mul_le_one₀ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) ih
              unfold conjBy; split_ifs
              · exact hf _
              · simpa using hf _
          exact hple Finset.univ
      _ = (2 : ℝ) ^ (m * (s + 1)) := by
          simp [ZMod.card]; ring
  have hratio : ‖(∑ x : ZMod (2 ^ m), ∑ h : Fin s → ZMod (2 ^ m),
      ∏ ω : Fin s → Bool,
        conjBy (Finset.univ.filter (fun i : Fin s => ω i = true)).card
          (f (x + ∑ i : Fin s, if ω i then h i else 0))) / (2 : ℂ) ^ (m * (s + 1))‖ ≤ 1 := by
    rw [norm_div, norm_pow, Complex.norm_ofNat, div_le_one hden]
    exact hsum_le
  exact Real.rpow_le_one (norm_nonneg _) hratio (by positivity)

/-- Linear embedding of concatenated block bits `Word (totalLen mV)` into `Word n`
at bit positions specified by `lo, hi` and `idx : Fin t → Fin b`. -/
noncomputable def embedBlockTupleLin {n b t : ℕ} (lo hi : Fin b → ℕ)
    (idx : Fin t → Fin b)
    (hidx_inj : Function.Injective idx)
    (hblk : ∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n)
    (hpart : ∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j) :
    Word (totalLen (fun r => hi (idx r) - lo (idx r))) →ₗ[ZMod 2] Word n where
  toFun y i :=
    let mV := fun r => hi (idx r) - lo (idx r)
    if h : ∃ r : Fin t, lo (idx r) ≤ i.val ∧ i.val < hi (idx r) then
      let r := Classical.choose h
      have hr : lo (idx r) ≤ i.val ∧ i.val < hi (idx r) := Classical.choose_spec h
      have hlt : blockOffset mV r + (i.val - lo (idx r)) < totalLen mV := by
        have hle : blockOffset mV r + mV r ≤ totalLen mV := by
          unfold blockOffset totalLen
          have hsub : Finset.univ.filter (fun c : Fin t => c.val < r.val) ∪ {r} ⊆ Finset.univ :=
            Finset.subset_univ _
          have hdisj : Disjoint (Finset.univ.filter (fun c : Fin t => c.val < r.val)) {r} := by
            simp
          have := Finset.sum_le_sum_of_subset_of_nonneg (f := mV) hsub (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_union hdisj, Finset.sum_singleton] at this
          exact this
        have : i.val - lo (idx r) < mV r := by dsimp only [mV]; omega
        omega
      y ⟨blockOffset mV r + (i.val - lo (idx r)), hlt⟩
    else 0
  map_add' y₁ y₂ := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp [Pi.add_apply]
  map_smul' a y := by funext i; simp only [Pi.smul_apply]; split_ifs <;> simp [Pi.smul_apply, smul_zero]

/-- Linear projection from `Word n` onto the concatenated block bits `Word (totalLen mV)`. -/
noncomputable def projBlockTupleLin {n b t : ℕ} (lo hi : Fin b → ℕ)
    (idx : Fin t → Fin b)
    (hblk : ∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n) :
    Word n →ₗ[ZMod 2] Word (totalLen (fun r => hi (idx r) - lo (idx r))) where
  toFun x i :=
    let mV := fun r => hi (idx r) - lo (idx r)
    if h : ∃ r : Fin t, blockOffset mV r ≤ i.val ∧ i.val < blockOffset mV r + mV r then
      let r := Classical.choose h
      let hr := Classical.choose_spec h
      have hlt : lo (idx r) + (i.val - blockOffset mV r) < n := by
        have ⟨hlo, hhi⟩ := hblk (idx r)
        dsimp only [mV, r] at hr hlo hhi ⊢
        omega
      x ⟨lo (idx r) + (i.val - blockOffset mV r), hlt⟩
    else 0
  map_add' x₁ x₂ := by
    ext i; dsimp only
    by_cases h : ∃ r : Fin t,
        blockOffset (fun r => hi (idx r) - lo (idx r)) r ≤ i.val ∧
          i.val < blockOffset (fun r => hi (idx r) - lo (idx r)) r + (hi (idx r) - lo (idx r))
    · simp only [Pi.add_apply]; rw [dif_pos h, dif_pos h, dif_pos h]
    · simp only [Pi.add_apply]; rw [dif_neg h, dif_neg h, dif_neg h]; simp
  map_smul' a x := by
    ext i; dsimp only
    by_cases h : ∃ r : Fin t,
        blockOffset (fun r => hi (idx r) - lo (idx r)) r ≤ i.val ∧
          i.val < blockOffset (fun r => hi (idx r) - lo (idx r)) r + (hi (idx r) - lo (idx r))
    · simp only [Pi.smul_apply, RingHom.id_apply]; rw [dif_pos h, dif_pos h]
    · simp only [Pi.smul_apply]; rw [dif_neg h, dif_neg h]; simp

/-- Helper: `blockOffset m` partitions `[0, totalLen m)` into disjoint intervals
`[blockOffset m r, blockOffset m r + m r)`. -/
lemma blockOffset_unique {t : ℕ} (m : Fin t → ℕ) (i : Fin (totalLen m)) :
    ∃! r : Fin t, blockOffset m r ≤ i.val ∧ i.val < blockOffset m r + m r := by
  have hex : ∃ r : Fin t, blockOffset m r ≤ i.val ∧ i.val < blockOffset m r + m r := by
    by_contra hnone
    push_neg at hnone
    have hsum : ∀ k ≤ t, (Finset.univ.filter (fun c : Fin t => c.val < k)).sum m ≤ i.val := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < t := hk
        let r : Fin t := ⟨k, hk'⟩
        have hsplit : Finset.univ.filter (fun c : Fin t => c.val < k + 1) =
            Finset.univ.filter (fun c : Fin t => c.val < k) ∪ {r} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton, Fin.ext_iff, r]; omega
        have hdisj : Disjoint (Finset.univ.filter (fun c : Fin t => c.val < k)) {r} := by
          simp [r]
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
        have hle := ih (Nat.le_of_succ_le hk)
        have hbo : blockOffset m r = (Finset.univ.filter (fun c : Fin t => c.val < k)).sum m := rfl
        rw [← hbo] at hle ⊢
        exact hnone r hle
    have hfull := hsum t le_rfl
    have heq : Finset.univ.filter (fun c : Fin t => c.val < t) = Finset.univ := by
      ext c; simp [c.isLt]
    rw [heq] at hfull
    exact absurd hfull (not_le.mpr i.isLt)
  obtain ⟨r, hr1, hr2⟩ := hex
  refine ⟨r, ⟨hr1, hr2⟩, fun r' ⟨hr'1, hr'2⟩ => ?_⟩
  by_contra hne
  have hlt_or : r.val < r'.val ∨ r'.val < r.val := Nat.lt_or_gt.mp (Fin.val_ne_of_ne (Ne.symm hne))
  have hstep : ∀ a b : Fin t, a.val < b.val → blockOffset m a + m a ≤ blockOffset m b := by
    intro a b hab
    unfold blockOffset
    have hsub : Finset.univ.filter (fun c : Fin t => c.val < a.val) ∪ {a} ⊆
        Finset.univ.filter (fun c : Fin t => c.val < b.val) := by
      intro c hc; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hc ⊢
      rcases hc with hc | rfl <;> omega
    have hdisj : Disjoint (Finset.univ.filter (fun c : Fin t => c.val < a.val)) {a} := by simp
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := m) hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_union hdisj, Finset.sum_singleton] at this
    exact this
  rcases hlt_or with hlt | hgt
  · have := hstep r r' hlt; omega
  · have := hstep r' r hgt; omega

/-- `embedBlockTupleLin (projBlockTupleLin x) = keepBlockSet lo hi V x` when `idx` enumerates `V`. -/
lemma embed_proj_eq_keepBlockSet {n b : ℕ} (lo hi : Fin b → ℕ) (V : Finset (Fin b))
    (hblk : ∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n)
    (hpart : ∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j) (x : Word n) :
    let eV := V.orderIsoOfFin rfl
    let idx := fun r : Fin V.card => (eV r).val
    have hidx_inj : Function.Injective idx := fun r₁ r₂ h => eV.injective (Subtype.ext h)
    embedBlockTupleLin lo hi idx hidx_inj hblk hpart (projBlockTupleLin lo hi idx hblk x) =
      keepBlockSet lo hi V x := by
  intro eV idx hidx_inj
  ext i
  unfold embedBlockTupleLin projBlockTupleLin keepBlockSet
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  let mV := fun r => hi (idx r) - lo (idx r)
  by_cases h : ∃ r : Fin V.card, lo (idx r) ≤ i.val ∧ i.val < hi (idx r)
  · rw [dif_pos h]
    set r := Classical.choose h
    have hch : Classical.choose h = r := rfl
    have hr : lo (idx r) ≤ i.val ∧ i.val < hi (idx r) := Classical.choose_spec h
    have hVmem : ∃ j ∈ V, lo j ≤ i.val ∧ i.val < hi j := ⟨idx r, (eV r).property, hr⟩
    rw [if_pos hVmem]
    have hpos : ∃ r' : Fin V.card, blockOffset mV r' ≤ blockOffset mV r + (i.val - lo (idx r)) ∧
        blockOffset mV r + (i.val - lo (idx r)) < blockOffset mV r' + mV r' :=
      ⟨r, Nat.le_add_right _ _, by dsimp only [mV]; omega⟩
    rw [dif_pos hpos]
    set r' := Classical.choose hpos
    have hch' : Classical.choose hpos = r' := rfl
    have hr' := Classical.choose_spec hpos
    have hlt_tot : blockOffset mV r + (i.val - lo (idx r)) < totalLen mV := by
      have hle : blockOffset mV r + mV r ≤ totalLen mV := by
        unfold blockOffset totalLen
        have hsub : Finset.univ.filter (fun c : Fin V.card => c.val < r.val) ∪ {r} ⊆ Finset.univ :=
          Finset.subset_univ _
        have hdisj : Disjoint (Finset.univ.filter (fun c : Fin V.card => c.val < r.val)) {r} := by simp
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := mV) hsub (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_union hdisj, Finset.sum_singleton] at this
        exact this
      have : i.val - lo (idx r) < mV r := by dsimp only [mV]; omega
      omega
    have huniq := blockOffset_unique mV ⟨blockOffset mV r + (i.val - lo (idx r)), hlt_tot⟩
    have hreq : r' = r := huniq.unique hr' ⟨Nat.le_add_right _ _, by dsimp only [mV]; omega⟩
    have hlo : lo (idx r) ≤ hi (idx r) := (hblk (idx r)).1
    congr 1; apply Fin.ext
    simp only [hch, hch', hreq]
    omega
  · rw [dif_neg h]
    have hVnot : ¬ ∃ j ∈ V, lo j ≤ i.val ∧ i.val < hi j := by
      rintro ⟨j, hjV, h1, h2⟩
      exact h ⟨eV.symm ⟨j, hjV⟩, by simp [idx, h1, h2]⟩
    rw [if_neg hVnot]

/-- `embedBlockTupleLin` on `concatCyclic` of `blockWord`s equals `keepBlockSet lo hi V (bits n m)`. -/
lemma embed_concatCyclic_blockWord {n b : ℕ} (lo hi : Fin b → ℕ) (V : Finset (Fin b))
    (hblk : ∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n)
    (hpart : ∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j)
    (m : ℕ) :
    let eV := V.orderIsoOfFin rfl
    let idx := fun r : Fin V.card => (eV r).val
    let mV := fun r => hi (idx r) - lo (idx r)
    have hidx_inj : Function.Injective idx := fun r₁ r₂ h => eV.injective (Subtype.ext h)
    embedBlockTupleLin lo hi idx hidx_inj hblk hpart
      (concatCyclic mV (fun r => blockWord lo hi (idx r) m)) =
      keepBlockSet lo hi V (bits n m) := by
  intro eV idx mV hidx_inj
  ext i
  unfold embedBlockTupleLin keepBlockSet
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : ∃ r : Fin V.card, lo (idx r) ≤ i.val ∧ i.val < hi (idx r)
  · rw [dif_pos h]
    set r := Classical.choose h
    have hch : Classical.choose h = r := rfl
    have hr : lo (idx r) ≤ i.val ∧ i.val < hi (idx r) := Classical.choose_spec h
    have hVmem : ∃ j ∈ V, lo j ≤ i.val ∧ i.val < hi j := ⟨idx r, (eV r).property, hr⟩
    rw [if_pos hVmem]
    unfold concatCyclic
    have hlt_tot : blockOffset mV r + (i.val - lo (idx r)) < totalLen mV := by
      have hle : blockOffset mV r + mV r ≤ totalLen mV := by
        unfold blockOffset totalLen
        have hsub : Finset.univ.filter (fun c : Fin V.card => c.val < r.val) ∪ {r} ⊆ Finset.univ :=
          Finset.subset_univ _
        have hdisj : Disjoint (Finset.univ.filter (fun c : Fin V.card => c.val < r.val)) {r} := by simp
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := mV) hsub (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_union hdisj, Finset.sum_singleton] at this
        exact this
      have : i.val - lo (idx r) < mV r := by dsimp only [mV]; omega
      omega
    have huniq := blockOffset_unique mV ⟨blockOffset mV r + (i.val - lo (idx r)), hlt_tot⟩
    have hr_in : blockOffset mV r ≤ blockOffset mV r + (i.val - lo (idx r)) ∧
        blockOffset mV r + (i.val - lo (idx r)) < blockOffset mV r + mV r :=
      ⟨Nat.le_add_right _ _, by dsimp only [mV]; omega⟩
    dsimp only [mV] at *
    simp only [hch]
    rw [Finset.sum_eq_single r]
    · simp only [hr_in, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
      unfold blockWord bits
      haveI : NeZero (2 ^ (hi (idx r) - lo (idx r))) := ⟨by positivity⟩
      have hval : ((((m / 2 ^ lo (idx r)) % 2 ^ (hi (idx r) - lo (idx r)) : ℕ) :
          ZMod (2 ^ (hi (idx r) - lo (idx r)))).val) =
          (m / 2 ^ lo (idx r)) % 2 ^ (hi (idx r) - lo (idx r)) := by
        rw [ZMod.val_natCast, Nat.mod_mod]
      rw [hval, Nat.testBit_mod_two_pow]
      have hlt_mV : i.val - lo (idx r) < hi (idx r) - lo (idx r) := by omega
      simp only [hlt_mV, decide_true, Bool.true_and, Nat.testBit_div_two_pow, Nat.sub_add_cancel hr.1]
    · intro r' _ hr'ne
      have hnot : ¬ (blockOffset mV r' ≤ blockOffset mV r + (i.val - lo (idx r)) ∧
          blockOffset mV r + (i.val - lo (idx r)) < blockOffset mV r' + mV r') := fun h' =>
        hr'ne (huniq.unique h' hr_in)
      simp only [mV] at hnot
      simp [hnot]
    · intro habs; exact absurd (Finset.mem_univ r) habs
  · rw [dif_neg h]
    have hVnot : ¬ ∃ j ∈ V, lo j ≤ i.val ∧ i.val < hi j := by
      rintro ⟨j, hjV, h1, h2⟩
      exact h ⟨eV.symm ⟨j, hjV⟩, by simp [idx, h1, h2]⟩
    rw [if_neg hVnot]

/-- Construct a `BlockTable lo hi` for a subset `V` and phase `P : Phase n`. -/
noncomputable def mkBlockTable {n b : ℕ} (lo hi : Fin b → ℕ) (V : Finset (Fin b))
    (hblk : ∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n)
    (hpart : ∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j)
    (P : Phase n) : BlockTable lo hi :=
  let eV := V.orderIsoOfFin rfl
  let idx := fun r : Fin V.card => (eV r).val
  have hidx_inj : Function.Injective idx := fun r₁ r₂ h => eV.injective (Subtype.ext h)
  { t := V.card
    idx := idx
    val := fun x => phaseVal P (embedBlockTupleLin lo hi idx hidx_inj hblk hpart (concatCyclic _ x)) }

lemma evalBlockTable_mkBlockTable {n b : ℕ} (lo hi : Fin b → ℕ) (V : Finset (Fin b))
    (hblk : ∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n)
    (hpart : ∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j)
    (P : Phase n) (hsupp : ∀ x, P (keepBlockSet lo hi V x) = P x) (m : ℕ) :
    evalBlockTable (mkBlockTable lo hi V hblk hpart P) m = phaseVal P (bits n m) := by
  unfold evalBlockTable mkBlockTable
  dsimp only
  rw [embed_concatCyclic_blockWord lo hi V hblk hpart m]
  unfold phaseVal
  rw [hsupp]

lemma blockTableValid_mkBlockTable {n b D : ℕ} (lo hi : Fin b → ℕ) (V : Finset (Fin b))
    (hblk : ∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n)
    (hpart : ∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j)
    (P : Phase n) (hcard : V.card ≤ D) :
    BlockTableValid D (mkBlockTable lo hi V hblk hpart P) := by
  unfold BlockTableValid mkBlockTable
  dsimp only
  set eV := V.orderIsoOfFin rfl
  set idx := fun r : Fin V.card => (eV r).val
  have hidx_inj : Function.Injective idx := fun r₁ r₂ h => eV.injective (Subtype.ext h)
  refine ⟨hcard, hidx_inj, fun x => ?_⟩
  rw [norm_phaseVal]

/-- Number of subsets of a set `A` (with `A.card ≤ n`) of size `≤ K` is at most `(n + 1) ^ K`. -/
lemma card_powerset_le {α : Type*} [DecidableEq α] (A : Finset α) (n K : ℕ)
    (hA : A.card ≤ n) :
    (A.powerset.filter (fun S => S.card ≤ K)).card ≤ (n + 1) ^ K := by
  induction K with
  | zero =>
    have hsub : A.powerset.filter (fun S => S.card ≤ 0) ⊆ {∅} := by
      intro S hS; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton] at hS ⊢
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS.2)
    calc (A.powerset.filter (fun S => S.card ≤ 0)).card ≤ ({∅} : Finset (Finset α)).card :=
          Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ = (n + 1) ^ 0 := by simp
  | succ K ih =>
    let F := A.powerset.filter (fun S => S.card ≤ K)
    have hsub : A.powerset.filter (fun S => S.card ≤ K + 1) ⊆
        F ∪ (A ×ˢ F).image (fun p => insert p.1 p.2) := by
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      by_cases hle : S.card ≤ K
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS.1, hle⟩)
      · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨a, haS⟩ := hne
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, S.erase a), ?_, Finset.insert_erase haS⟩)
        refine Finset.mem_product.mpr ⟨hS.1 haS, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset a S) hS.1)
        · rw [Finset.card_erase_of_mem haS]; omega
    calc (A.powerset.filter (fun S => S.card ≤ K + 1)).card
        ≤ (F ∪ (A ×ˢ F).image (fun p => insert p.1 p.2)).card := Finset.card_le_card hsub
      _ ≤ F.card + ((A ×ˢ F).image (fun p => insert p.1 p.2)).card := Finset.card_union_le _ _
      _ ≤ F.card + (A ×ˢ F).card := Nat.add_le_add_left Finset.card_image_le _
      _ = F.card + A.card * F.card := by rw [Finset.card_product]
      _ = (A.card + 1) * F.card := by ring
      _ ≤ (n + 1) * (n + 1) ^ K := Nat.mul_le_mul (Nat.add_le_add_right hA 1) ih
      _ = (n + 1) ^ (K + 1) := by rw [pow_succ, mul_comm]

/-- Asymptotic growth bound for `B = Z n / E_eta` whenever `n ≥ descentN0`. -/
lemma descent_asymp_B_ge {K_box W_samp K_samp : ℕ → ℕ} {A_gap C_gap_nat c_gap_inv d n : ℕ}
    (hn : descentN0 K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d ≤ n) :
    let Ad1 := collarRecip W_samp A_gap d d
    let b0 := blockCountBound W_samp A_gap d
    let Ttot := totalTests W_samp A_gap d
    let Mbox := boxScaleBound K_box W_samp A_gap d
    let Msamp := sampScaleBound W_samp K_samp A_gap d
    let Mterm := massBudget Mbox Ttot
    let Wterm := b0 * threshMult Mbox Ttot
    let E_eta := 4 * c_gap_inv * (Mterm + 4 * Wterm + 8 + 1) + 4
    let R := descentBase K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d
    (R : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) ∧
    8 * ((Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16 : ℕ) : ℝ) *
      Real.log (2 * (n : ℝ)) ≤ Z n / (E_eta : ℝ) := by
  intro Ad1 b0 Ttot Mbox Msamp Mterm Wterm E_eta R
  have hR_ge : 2 ^ 18 ≤ R := by
    have hE : 1 ≤ E_eta := by dsimp only [E_eta]; omega
    have hs : 1 ≤ Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16 := by omega
    dsimp only [R, descentBase]
    calc 2 ^ 18 = 2 ^ 18 * 1 * 1 := by ring
      _ ≤ 2 ^ 18 * E_eta * (Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hE) hs
  have hn1 : 1 ≤ n := by
    have : 2 ^ 18 ≤ R ^ 16 := le_trans hR_ge (Nat.le_self_pow (by norm_num) R)
    exact le_trans (by norm_num) (le_trans this hn)
  have hR16 : ((R : ℝ) ^ (16 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn
  have hR_le_n16 : (R : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    calc (R : ℝ) = ((R : ℝ) ^ (16 : ℝ)) ^ (1 / 16 : ℝ) := by
          rw [← Real.rpow_mul hR0]; norm_num
      _ = ((R : ℝ) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) := by
          rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ (n : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) hR16 (by norm_num)
  refine ⟨hR_le_n16, ?_⟩
  have hZ := Z_ge_rpow_eighth hn1
  have hlog := log_le_rpow_sixteenth hn1
  have hn18 : (n : ℝ) ^ (1 / 8 : ℝ) = (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hR_def : (R : ℝ) = (2 ^ 18 : ℝ) * (E_eta : ℝ) *
      ((Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16 : ℕ) : ℝ) := by
    dsimp only [R, descentBase, Ad1, b0, Ttot, Mbox, Msamp, Mterm, Wterm, E_eta]
    push_cast; ring
  have hE_pos : (0 : ℝ) < (E_eta : ℝ) := by positivity
  rw [le_div_iff₀ hE_pos]
  have h1 : (R : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [hn18]; exact mul_le_mul_of_nonneg_right hR_le_n16 (by positivity)
  have h2 : (R : ℝ) * Real.log (2 * (n : ℝ)) ≤ 32 * 1024 * Z n := by
    calc (R : ℝ) * Real.log (2 * (n : ℝ))
        ≤ (R : ℝ) * (32 * (n : ℝ) ^ (1 / 16 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 32 * ((R : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) := by ring
      _ ≤ 32 * (n : ℝ) ^ (1 / 8 : ℝ) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 32 * (1024 * Z n) := mul_le_mul_of_nonneg_left hZ (by norm_num)
      _ = 32 * 1024 * Z n := by ring
  calc 8 * ((Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16 : ℕ) : ℝ) *
        Real.log (2 * (n : ℝ)) * (E_eta : ℝ)
      = ((R : ℝ) * Real.log (2 * (n : ℝ))) / (32 * 1024) := by rw [hR_def]; ring
    _ ≤ (32 * 1024 * Z n) / (32 * 1024) := div_le_div_of_nonneg_right h2 (by norm_num)
    _ = Z n := by ring

/-! ### Shell estimate via descent + `prop_sampler` + `prop_box` + `D40cWalsh` + `prop_gap` -/

/-- If `P` is supported on `V` and vanishes whenever any block `j ∈ V` is zero,
then `anchoredPhase` of its `embedBlockTupleLin` pullback equals itself. -/
lemma anchoredPhase_embed_eq_self {n b : ℕ} (lo hi : Fin b → ℕ) (V : Finset (Fin b))
    (hblk : ∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n)
    (hpart : ∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j)
    (P : Phase n)
    (hvan : ∀ j ∈ V, ∀ x : Word n, (∀ i : Fin n, lo j ≤ i.val → i.val < hi j → x i = 0) → P x = 0) :
    let eV := V.orderIsoOfFin rfl
    let idx := fun r : Fin V.card => (eV r).val
    let mV := fun r => hi (idx r) - lo (idx r)
    have hidx_inj : Function.Injective idx := fun r₁ r₂ h => eV.injective (Subtype.ext h)
    anchoredPhase mV (fun y => P (embedBlockTupleLin lo hi idx hidx_inj hblk hpart y)) =
      (fun y => P (embedBlockTupleLin lo hi idx hidx_inj hblk hpart y)) := by
  intro eV idx mV hidx_inj
  ext y
  unfold anchoredPhase
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin V.card))]
  · have hkeep : keepBlocks mV Finset.univ y = y := by
      ext i
      unfold keepBlocks
      obtain ⟨r, hr, _⟩ := blockOffset_unique mV i
      simp only [Finset.mem_univ, true_and]
      rw [if_pos ⟨r, hr⟩]
    simp [hkeep]
  · intro S _ hSne
    have hex : ∃ r : Fin V.card, r ∉ S := by
      by_contra hall
      push_neg at hall
      exact hSne (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨r, hrS⟩ := hex
    have hzero : P (embedBlockTupleLin lo hi idx hidx_inj hblk hpart (keepBlocks mV S y)) = 0 := by
      apply hvan (idx r) (eV r).property
      intro i hlo hhi
      unfold embedBlockTupleLin
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hex_r : ∃ r' : Fin V.card, lo (idx r') ≤ i.val ∧ i.val < hi (idx r') := ⟨r, hlo, hhi⟩
      rw [dif_pos hex_r]
      set r' := Classical.choose hex_r
      have hr' := Classical.choose_spec hex_r
      have hreq : r' = r := by
        have huniq := hpart i
        exact hidx_inj (huniq.unique hr' ⟨hlo, hhi⟩)
      subst hreq
      unfold keepBlocks
      have hnot : ¬ ∃ c : Fin V.card, c ∈ S ∧
          blockOffset mV c ≤ blockOffset mV r' + (i.val - lo (idx r')) ∧
          blockOffset mV r' + (i.val - lo (idx r')) < blockOffset mV c + mV c := by
        rintro ⟨c, hcS, hc1, hc2⟩
        have hlt_tot : blockOffset mV r' + (i.val - lo (idx r')) < totalLen mV := by
          have hle : blockOffset mV r' + mV r' ≤ totalLen mV := by
            unfold blockOffset totalLen
            have hsub : Finset.univ.filter (fun c' : Fin V.card => c'.val < r'.val) ∪ {r'} ⊆ Finset.univ :=
              Finset.subset_univ _
            have hdisj : Disjoint (Finset.univ.filter (fun c' : Fin V.card => c'.val < r'.val)) {r'} := by simp
            have := Finset.sum_le_sum_of_subset_of_nonneg (f := mV) hsub (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_union hdisj, Finset.sum_singleton] at this
            exact this
          have : i.val - lo (idx r') < mV r' := by dsimp only [mV]; omega
          omega
        have huniq := blockOffset_unique mV ⟨blockOffset mV r' + (i.val - lo (idx r')), hlt_tot⟩
        have hce : c = r' := huniq.unique ⟨hc1, hc2⟩ ⟨Nat.le_add_right _ _, by dsimp only [mV]; omega⟩
        exact hrS (hce ▸ hcS)
      rw [if_neg hnot]
    simp [hzero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `Lcost j` is preserved under pulling back a `V`-supported phase `P` along `embedBlockTupleLin`. -/
lemma Lcost_embed_eq {n b j : ℕ} (hj : 2 ≤ j) (hmass : DigitSums.H1A.InternalSpecs.lem_mass)
    (lo hi : Fin b → ℕ) (V : Finset (Fin b))
    (hblk : ∀ r : Fin b, lo r ≤ hi r ∧ hi r ≤ n)
    (hpart : ∀ i : Fin n, ∃! r : Fin b, lo r ≤ i.val ∧ i.val < hi r)
    (P : Phase n) (hP : degreeLE j P) (hsupp : ∀ x, P (keepBlockSet lo hi V x) = P x) :
    let eV := V.orderIsoOfFin rfl
    let idx := fun r : Fin V.card => (eV r).val
    have hidx_inj : Function.Injective idx := fun r₁ r₂ h => eV.injective (Subtype.ext h)
    Lcost j (fun y => P (embedBlockTupleLin lo hi idx hidx_inj hblk hpart y)) = Lcost j P := by
  intro eV idx hidx_inj
  have hle1 : Lcost j (fun y => P (embedBlockTupleLin lo hi idx hidx_inj hblk hpart y)) ≤ Lcost j P := by
    have haff := (hmass.2 n j hj).2.2.2.1 (totalLen (fun r => hi (idx r) - lo (idx r)))
      P (embedBlockTupleLin lo hi idx hidx_inj hblk hpart) 0 hP
    simpa using haff
  have hle2 : Lcost j P ≤ Lcost j (fun y => P (embedBlockTupleLin lo hi idx hidx_inj hblk hpart y)) := by
    have hP_emb : degreeLE j (fun y => P (embedBlockTupleLin lo hi idx hidx_inj hblk hpart y)) := by
      simpa using degreeLE_affine (embedBlockTupleLin lo hi idx hidx_inj hblk hpart) 0 hP
    have haff := (hmass.2 (totalLen (fun r => hi (idx r) - lo (idx r))) j hj).2.2.2.1 n
      (fun y => P (embedBlockTupleLin lo hi idx hidx_inj hblk hpart y))
      (projBlockTupleLin lo hi idx hblk) 0 hP_emb
    have heq : (fun x => P (embedBlockTupleLin lo hi idx hidx_inj hblk hpart
        (projBlockTupleLin lo hi idx hblk x + 0))) = P := by
      ext x
      rw [add_zero, embed_proj_eq_keepBlockSet lo hi V hblk hpart x, hsupp x]
    rw [heq] at haff
    exact haff
  exact le_antisymm hle1 hle2

/-- Helper: numeric high-part bound from `hsamp_spec` at any test position `pos < Ttot`
when `n ≥ descentN0`. -/
lemma high_sampler_numeric_bound
    {K_box W_samp K_samp : ℕ → ℕ} {A_gap C_gap_nat c_gap_inv d n pos : ℕ}
    (hn : descentN0 K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d ≤ n)
    (hpos : pos < totalTests W_samp A_gap d) :
    let b0 := blockCountBound W_samp A_gap d
    let Ttot := totalTests W_samp A_gap d
    let Mbox := boxScaleBound K_box W_samp A_gap d
    let Msamp := sampScaleBound W_samp K_samp A_gap d
    let Mterm := massBudget Mbox Ttot
    let Wterm := b0 * threshMult Mbox Ttot
    let E_eta := 4 * c_gap_inv * (Mterm + 4 * Wterm + 8 + 1) + 4
    let B : ℝ := Z n / (E_eta : ℝ)
    let m_pos := massBudget Mbox pos
    let K_pos := threshMult Mbox pos
    let M : ℝ := Real.exp ((m_pos : ℝ) * B)
    let u : ℝ := min 1 ((Mbox : ℝ) * Real.exp (-((K_pos : ℝ) * B / (Mbox : ℝ))))
    3 * (Msamp : ℝ) * (n : ℝ) ^ (Msamp : ℝ) *
      (M * Real.sqrt u + (M + M) * (2 : ℝ) ^ (-(n : ℝ) / (Msamp : ℝ))) ≤
      Real.exp (-B) / ((Ttot : ℝ) + 1) := by
  intro b0 Ttot Mbox Msamp Mterm Wterm E_eta B m_pos K_pos M u
  set Ad1 := collarRecip W_samp A_gap d d
  set R := descentBase K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d
  obtain ⟨hR_le_n16, hB_ge⟩ := descent_asymp_B_ge hn
  have hR_ge : 2 ^ 18 ≤ R := by
    have hE : 1 ≤ E_eta := by dsimp only [E_eta]; omega
    have hs : 1 ≤ Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16 := by omega
    dsimp only [R, descentBase]
    calc 2 ^ 18 = 2 ^ 18 * 1 * 1 := by ring
      _ ≤ 2 ^ 18 * E_eta * (Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hE) hs
  have hn_ge : 2 ^ 18 ≤ n := le_trans (le_trans hR_ge (Nat.le_self_pow (by norm_num) R)) hn
  have hn1 : 1 ≤ n := by omega
  have hlog_ge1 : 1 ≤ Real.log (2 * (n : ℝ)) := by
    have : Real.exp 1 ≤ 2 * (n : ℝ) := by
      have hn' : (2 ^ 18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr this
  have hB_pos : 0 < B := div_pos (Z_pos hn1) (by positivity)
  have hm_mono : ∀ i j, i ≤ j → massBudget Mbox i ≤ massBudget Mbox j := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step k _ ih => dsimp only [massBudget]; omega
  have hm_le : m_pos ≤ Mterm := hm_mono pos Ttot (le_of_lt hpos)
  have hMsamp_pos : 1 ≤ Msamp := by
    unfold Msamp sampScaleBound
    have : ∀ s : Finset ℕ, 1 ≤ s.fold max 1 (fun i =>
        K_samp (Nat.pair (max d 2) (Nat.pair (2 * collarRecip W_samp A_gap d i)
          (Nat.pair (blockCountBound W_samp A_gap d) (samplerS W_samp A_gap d)))) + 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
    exact this _
  have hMbox_ge4 : 4 ≤ Mbox := le_max_right _ _
  have hEeta_pos : 0 < 2 ^ 18 * E_eta := by dsimp only [E_eta]; positivity
  have hMsamp_le_R : (Msamp : ℝ) ≤ (R : ℝ) := by
    have : Msamp ≤ R := by
      dsimp only [R, descentBase]
      exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hEeta_pos)
    exact_mod_cast this
  have hMbox_le_R : (Mbox : ℝ) ≤ (R : ℝ) := by
    have : Mbox ≤ R := by
      dsimp only [R, descentBase]
      exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hEeta_pos)
    exact_mod_cast this
  have hTtot1_le_R : ((Ttot : ℝ) + 1) ≤ (R : ℝ) := by
    have : Ttot + 1 ≤ R := by
      dsimp only [R, descentBase]
      exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hEeta_pos)
    exact_mod_cast this
  have hMterm_le_R : (Mterm : ℝ) ≤ (R : ℝ) := by
    have : Mterm ≤ R := by
      dsimp only [R, descentBase, Mterm, Mbox, Ttot]
      exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hEeta_pos)
    exact_mod_cast this
  have hR_le_n : 6 * (R : ℝ) ^ 3 ≤ (n : ℝ) := by
    have hR16 : (R : ℝ) ^ 16 ≤ (n : ℝ) := by exact_mod_cast hn
    have hR4 : (6 : ℝ) ≤ (R : ℝ) := by
      have : (2 ^ 18 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge
      linarith
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by linarith
    calc 6 * (R : ℝ) ^ 3 ≤ (R : ℝ) * (R : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hR4 (by positivity)
      _ = (R : ℝ) ^ 4 := by ring
      _ ≤ (R : ℝ) ^ 16 := pow_le_pow_right₀ hR1 (by norm_num)
      _ ≤ (n : ℝ) := hR16
  have hpref : 6 * (Msamp : ℝ) * (Mbox : ℝ) * ((Ttot : ℝ) + 1) * (n : ℝ) ^ (Msamp : ℝ) ≤ Real.exp B := by
    have h1 : 6 * (Msamp : ℝ) * (Mbox : ℝ) * ((Ttot : ℝ) + 1) ≤ (n : ℝ) := by
      calc 6 * (Msamp : ℝ) * (Mbox : ℝ) * ((Ttot : ℝ) + 1)
          ≤ 6 * (R : ℝ) * (R : ℝ) * (R : ℝ) := by gcongr
        _ = 6 * (R : ℝ) ^ 3 := by ring
        _ ≤ (n : ℝ) := hR_le_n
    have h2 : (n : ℝ) * (n : ℝ) ^ (Msamp : ℝ) = Real.exp (((Msamp : ℝ) + 1) * Real.log (n : ℝ)) := by
      rw [← Real.rpow_one_add' (by positivity) (by positivity), Real.rpow_def_of_pos (by positivity)]
      congr 1; ring
    have h3 : ((Msamp : ℝ) + 1) * Real.log (n : ℝ) ≤ B := by
      have hlog_le : Real.log (n : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
      have hM1 : ((Msamp : ℝ) + 1) ≤
          8 * ((Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16 : ℕ) : ℝ) := by
        exact_mod_cast (show Msamp + 1 ≤
          8 * (Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16) by omega)
      calc ((Msamp : ℝ) + 1) * Real.log (n : ℝ)
          ≤ 8 * ((Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16 : ℕ) : ℝ) *
              Real.log (2 * (n : ℝ)) :=
            mul_le_mul hM1 hlog_le (Real.log_nonneg (by exact_mod_cast hn1)) (by positivity)
        _ ≤ B := hB_ge
    calc 6 * (Msamp : ℝ) * (Mbox : ℝ) * ((Ttot : ℝ) + 1) * (n : ℝ) ^ (Msamp : ℝ)
        ≤ (n : ℝ) * (n : ℝ) ^ (Msamp : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Real.exp (((Msamp : ℝ) + 1) * Real.log (n : ℝ)) := h2
      _ ≤ Real.exp B := Real.exp_le_exp.mpr h3
  have hterm1 : 3 * (Msamp : ℝ) * (n : ℝ) ^ (Msamp : ℝ) * (M * Real.sqrt u) * ((Ttot : ℝ) + 1) ≤
      (1 / 2 : ℝ) * Real.exp (-B) := by
    have hu_le : Real.sqrt u ≤ (Mbox : ℝ) * Real.exp (-((K_pos : ℝ) * B / (2 * (Mbox : ℝ)))) := by
      have h1 : u ≤ (Mbox : ℝ) * Real.exp (-((K_pos : ℝ) * B / (Mbox : ℝ))) := min_le_right _ _
      calc Real.sqrt u ≤ Real.sqrt ((Mbox : ℝ) * Real.exp (-((K_pos : ℝ) * B / (Mbox : ℝ)))) :=
            Real.sqrt_le_sqrt h1
        _ = Real.sqrt (Mbox : ℝ) * Real.sqrt (Real.exp (-((K_pos : ℝ) * B / (Mbox : ℝ)))) :=
            Real.sqrt_mul (by positivity) _
        _ ≤ (Mbox : ℝ) * Real.exp (-((K_pos : ℝ) * B / (2 * (Mbox : ℝ)))) := by
            have hsq : Real.sqrt (Mbox : ℝ) ≤ (Mbox : ℝ) := by
              have hM1 : (1 : ℝ) ≤ (Mbox : ℝ) := by exact_mod_cast (show 1 ≤ Mbox by omega)
              exact Real.sqrt_le_iff.mpr ⟨by positivity,
                calc (Mbox : ℝ) = (Mbox : ℝ) * 1 := (mul_one _).symm
                  _ ≤ (Mbox : ℝ) * (Mbox : ℝ) := mul_le_mul_of_nonneg_left hM1 (by positivity)
                  _ = (Mbox : ℝ) ^ 2 := (sq _).symm⟩
            have hexp : Real.sqrt (Real.exp (-((K_pos : ℝ) * B / (Mbox : ℝ)))) =
                Real.exp (-((K_pos : ℝ) * B / (2 * (Mbox : ℝ)))) := by
              rw [← Real.exp_half]; congr 1; ring
            rw [hexp]; exact mul_le_mul_of_nonneg_right hsq (le_of_lt (Real.exp_pos _))
    have hexp_comb : M * Real.exp (-((K_pos : ℝ) * B / (2 * (Mbox : ℝ)))) ≤ Real.exp (-4 * B) := by
      rw [show M = Real.exp ((m_pos : ℝ) * B) from rfl, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hK : (K_pos : ℝ) = 2 * (Mbox : ℝ) * ((m_pos : ℝ) + 4) + 1 := by
        dsimp only [K_pos, threshMult, m_pos]; push_cast; ring
      rw [hK]
      have hMb_pos : (0 : ℝ) < (Mbox : ℝ) := by positivity
      have hdiv : (2 * (Mbox : ℝ) * ((m_pos : ℝ) + 4) + 1) * B / (2 * (Mbox : ℝ)) =
          ((m_pos : ℝ) + 4) * B + B / (2 * (Mbox : ℝ)) := by field_simp
      rw [hdiv]
      have : 0 ≤ B / (2 * (Mbox : ℝ)) := by positivity
      linarith
    calc 3 * (Msamp : ℝ) * (n : ℝ) ^ (Msamp : ℝ) * (M * Real.sqrt u) * ((Ttot : ℝ) + 1)
        ≤ 3 * (Msamp : ℝ) * (n : ℝ) ^ (Msamp : ℝ) *
            (M * ((Mbox : ℝ) * Real.exp (-((K_pos : ℝ) * B / (2 * (Mbox : ℝ)))))) * ((Ttot : ℝ) + 1) := by
          gcongr
      _ = (1 / 2 : ℝ) * (6 * (Msamp : ℝ) * (Mbox : ℝ) * ((Ttot : ℝ) + 1) * (n : ℝ) ^ (Msamp : ℝ)) *
            (M * Real.exp (-((K_pos : ℝ) * B / (2 * (Mbox : ℝ))))) := by ring
      _ ≤ (1 / 2 : ℝ) * Real.exp B * Real.exp (-4 * B) := by gcongr
      _ = (1 / 2 : ℝ) * Real.exp (-3 * B) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-B) := by gcongr; linarith
  have hterm2 : 3 * (Msamp : ℝ) * (n : ℝ) ^ (Msamp : ℝ) *
      ((M + M) * (2 : ℝ) ^ (-(n : ℝ) / (Msamp : ℝ))) * ((Ttot : ℝ) + 1) ≤
      (1 / 2 : ℝ) * Real.exp (-B) := by
    have h2pow : (2 : ℝ) ^ (-(n : ℝ) / (Msamp : ℝ)) ≤ Real.exp (-(n : ℝ) / (2 * (Msamp : ℝ))) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have : (n : ℝ) / (2 * (Msamp : ℝ)) ≤ Real.log 2 * ((n : ℝ) / (Msamp : ℝ)) := by
        calc (n : ℝ) / (2 * (Msamp : ℝ)) = (1 / 2 : ℝ) * ((n : ℝ) / (Msamp : ℝ)) := by ring
          _ ≤ Real.log 2 * ((n : ℝ) / (Msamp : ℝ)) := mul_le_mul_of_nonneg_right hlog2 (by positivity)
      have h2n : -(n : ℝ) / (2 * (Msamp : ℝ)) = -((n : ℝ) / (2 * (Msamp : ℝ))) := by ring
      rw [h2n, show Real.log 2 * (-(n : ℝ) / (Msamp : ℝ)) = -(Real.log 2 * ((n : ℝ) / (Msamp : ℝ))) by ring]
      linarith
    have hZ_le_n14 : Z n ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      unfold Z
      exact div_le_self (by positivity) (Real.one_le_rpow hlog_ge1 (by norm_num))
    have hB_le_n14 : B ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      le_trans (div_le_self (le_of_lt (Z_pos hn1)) (by exact_mod_cast (show 1 ≤ E_eta by omega))) hZ_le_n14
    have hexp_dom : ((m_pos : ℝ) + 2) * B ≤ (n : ℝ) / (2 * (Msamp : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hm2_le : ((m_pos : ℝ) + 2) ≤ 2 * (R : ℝ) := by
        have hm' : (m_pos : ℝ) ≤ (Mterm : ℝ) := by exact_mod_cast hm_le
        have hR1 : (2 : ℝ) ≤ (R : ℝ) := by
          have : (2 ^ 18 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge
          linarith
        linarith
      have hprod_le : ((m_pos : ℝ) + 2) * (2 * (Msamp : ℝ)) ≤ 4 * (R : ℝ) ^ 2 := by
        calc ((m_pos : ℝ) + 2) * (2 * (Msamp : ℝ))
            ≤ (2 * (R : ℝ)) * (2 * (R : ℝ)) := mul_le_mul hm2_le (by linarith) (by positivity) (by positivity)
          _ = 4 * (R : ℝ) ^ 2 := by ring
      have h4R2_le : 4 * (R : ℝ) ^ 2 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
        have hR16 : (R : ℝ) ^ 16 ≤ (n : ℝ) := by exact_mod_cast hn
        have hR12 : (R : ℝ) ^ 12 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
          calc (R : ℝ) ^ (12 : ℕ) = (R : ℝ) ^ ((12 : ℕ) : ℝ) := (Real.rpow_natCast (R : ℝ) 12).symm
            _ = ((R : ℝ) ^ ((16 : ℕ) : ℝ)) ^ (3 / 4 : ℝ) := by
                rw [← Real.rpow_mul (by positivity)]; norm_num
            _ = ((R : ℝ) ^ (16 : ℕ)) ^ (3 / 4 : ℝ) := by rw [Real.rpow_natCast]
            _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hR16 (by norm_num)
        have hR4 : (4 : ℝ) ≤ (R : ℝ) := by
          have : (2 ^ 18 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge
          linarith
        have hR1 : (1 : ℝ) ≤ (R : ℝ) := by linarith
        calc 4 * (R : ℝ) ^ 2 ≤ (R : ℝ) * (R : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hR4 (by positivity)
          _ = (R : ℝ) ^ 3 := by ring
          _ ≤ (R : ℝ) ^ 12 := pow_le_pow_right₀ hR1 (by norm_num)
          _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) := hR12
      calc ((m_pos : ℝ) + 2) * B * (2 * (Msamp : ℝ))
          = ((m_pos : ℝ) + 2) * (2 * (Msamp : ℝ)) * B := by ring
        _ ≤ (4 * (R : ℝ) ^ 2) * (n : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul hprod_le hB_le_n14 (le_of_lt hB_pos) (by positivity)
        _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right h4R2_le (by positivity)
        _ = (n : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
    have hMbox_ge2 : (2 : ℝ) ≤ (Mbox : ℝ) := by exact_mod_cast (show 2 ≤ Mbox by omega)
    calc 3 * (Msamp : ℝ) * (n : ℝ) ^ (Msamp : ℝ) *
          ((M + M) * (2 : ℝ) ^ (-(n : ℝ) / (Msamp : ℝ))) * ((Ttot : ℝ) + 1)
        = (6 * (Msamp : ℝ) * ((Ttot : ℝ) + 1) * (n : ℝ) ^ (Msamp : ℝ)) *
            (M * (2 : ℝ) ^ (-(n : ℝ) / (Msamp : ℝ))) := by ring
      _ ≤ ((1 / 2 : ℝ) * (6 * (Msamp : ℝ) * (Mbox : ℝ) * ((Ttot : ℝ) + 1) * (n : ℝ) ^ (Msamp : ℝ))) *
            (M * Real.exp (-(n : ℝ) / (2 * (Msamp : ℝ)))) := by
          have h1 : 6 * (Msamp : ℝ) * ((Ttot : ℝ) + 1) * (n : ℝ) ^ (Msamp : ℝ) ≤
              (1 / 2 : ℝ) * (6 * (Msamp : ℝ) * (Mbox : ℝ) * ((Ttot : ℝ) + 1) * (n : ℝ) ^ (Msamp : ℝ)) := by
            have hnn : 0 ≤ 6 * (Msamp : ℝ) * ((Ttot : ℝ) + 1) * (n : ℝ) ^ (Msamp : ℝ) := by positivity
            calc 6 * (Msamp : ℝ) * ((Ttot : ℝ) + 1) * (n : ℝ) ^ (Msamp : ℝ)
                = 1 * (6 * (Msamp : ℝ) * ((Ttot : ℝ) + 1) * (n : ℝ) ^ (Msamp : ℝ)) := (one_mul _).symm
              _ ≤ ((1 / 2 : ℝ) * (Mbox : ℝ)) * (6 * (Msamp : ℝ) * ((Ttot : ℝ) + 1) * (n : ℝ) ^ (Msamp : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by linarith) hnn
              _ = (1 / 2 : ℝ) * (6 * (Msamp : ℝ) * (Mbox : ℝ) * ((Ttot : ℝ) + 1) * (n : ℝ) ^ (Msamp : ℝ)) := by ring
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2pow (by positivity))
            (by positivity) (by positivity)
      _ ≤ ((1 / 2 : ℝ) * Real.exp B) * (Real.exp ((m_pos : ℝ) * B) * Real.exp (-(n : ℝ) / (2 * (Msamp : ℝ)))) := by
          gcongr
      _ = (1 / 2 : ℝ) * Real.exp (((m_pos : ℝ) + 1) * B - (n : ℝ) / (2 * (Msamp : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-B) := by gcongr; linarith
  rw [le_div_iff₀ (by positivity)]
  have hsum : 3 * (Msamp : ℝ) * (n : ℝ) ^ (Msamp : ℝ) *
      (M * Real.sqrt u + (M + M) * (2 : ℝ) ^ (-(n : ℝ) / (Msamp : ℝ))) * ((Ttot : ℝ) + 1) =
      3 * (Msamp : ℝ) * (n : ℝ) ^ (Msamp : ℝ) * (M * Real.sqrt u) * ((Ttot : ℝ) + 1) +
      3 * (Msamp : ℝ) * (n : ℝ) ^ (Msamp : ℝ) *
        ((M + M) * (2 : ℝ) ^ (-(n : ℝ) / (Msamp : ℝ))) * ((Ttot : ℝ) + 1) := by ring
  rw [hsum]
  linarith

set_option maxHeartbeats 4000000 in
/-- Core shell estimate (H1 §2, lines 439–525): on `[2^{n-1}, 2^n)` for all `n ≥ descentN0`,
with arbitrary scalar rotations `|v_z| ≤ 1` and degree-`d` phases `P_z` on `E_{d+1}`-cells. -/
lemma shell_estimate
    {K_box W_samp K_samp : ℕ → ℕ}
    (hbox_spec : ∀ (j t smax : ℕ), 2 ≤ j → 1 ≤ t → t ≤ j → 2 ≤ smax →
      let M : ℝ := (K_box (Nat.pair j (Nat.pair t smax)) : ℝ) + 1
      ∀ (m s : Fin t → ℕ), (∀ b, 1 ≤ m b) → (∀ b, 2 ≤ s b ∧ s b ≤ smax) →
        ∀ P : Phase (totalLen m), degreeLE j P →
          cartesianBoxNorm m s (fun x => phaseVal P (concatCyclic m x)) ≤
            M * Real.exp (-(Lcost j (anchoredPhase m P) / M)))
    (hsamp_spec : ∀ (D mκ b₀ S : ℕ), 2 ≤ D →
      let κ : ℝ := 1 / ((mκ : ℝ) + 5)
      let w : ℝ := 1 / ((W_samp (Nat.pair D mκ) : ℝ) + 1)
      let M_const : ℝ := (K_samp (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1
      ∀ (n b l : ℕ) (lo hi : Fin b → ℕ),
        1 ≤ n → b ≤ b₀ → 1 ≤ l → (l : ℝ) ≤ w * (n : ℝ) + 1 → 2 * l ≤ n →
        (∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n ∧ ((hi j - lo j : ℕ) : ℝ) ≤ w * (n : ℝ) + 1) →
        (∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j) →
        ∀ (E : ℕ → ℂ) (M₀ M u : ℝ),
          0 ≤ M₀ → 0 ≤ M → 0 ≤ u → u ≤ 1 →
          (∀ m ∈ range (2 ^ n), m % 2 = 1 → ‖E m‖ ≤ M₀) →
          (∀ z ∈ cells n l,
            ∃ (ι : Finset ℕ) (coeff : ℕ → ℂ)
              (distT : ℕ → BlockTable lo hi)
              (numOther : ℕ → ℕ)
              (otherT : ∀ α : ℕ, Fin (numOther α) → BlockTable lo hi),
              (∑ α ∈ ι, ‖coeff α‖ ≤ M) ∧
              (∀ α ∈ ι,
                1 ≤ (distT α).t ∧
                BlockTableValid D (distT α) ∧
                (1 + numOther α ≤ S / 2) ∧
                (∀ r : Fin (distT α).t,
                  let j := (distT α).idx r
                  lo j < hi j ∧
                  κ * (n : ℝ) ≤ (lo j : ℝ) ∧
                  (hi j : ℝ) ≤ (1 - κ) * (n : ℝ)) ∧
                (∀ q : Fin (numOther α),
                  BlockTableValid D (otherT α q) ∧
                  ∃ r : Fin (distT α).t,
                    ∀ r' : Fin (otherT α q).t, (otherT α q).idx r' ≠ (distT α).idx r) ∧
                (∀ s : Fin (distT α).t → ℕ,
                  (∀ r, 2 ≤ s r ∧ s r ≤ S + 2 * D) →
                  cartesianBoxNorm (fun r => hi ((distT α).idx r) - lo ((distT α).idx r))
                    s (distT α).val ≤ u)) ∧
              (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n l m = z →
                E m = ∑ α ∈ ι, coeff α * evalBlockTable (distT α) m *
                  ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m)) →
          ∀ (L U : ℕ), 1 ≤ L → L ≤ U → U ≤ 2 ^ n →
            ∀ (W_fn : ℕ → ℝ),
              (W_fn = ArithmeticFunction.vonMangoldt ∨ W_fn = fun _ => (1 : ℝ)) →
              ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                  ((W_fn m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n‖ ≤
                M_const * (n : ℝ) ^ M_const *
                  (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const)))
    {a_gap c_gap C_gap : ℝ} (ha_gap : 0 < a_gap) (hc_gap : 0 < c_gap) (hC_gap : 0 < C_gap) {Kw : ℝ}
    (hgap_spec : ∀ n : ℕ, 1 ≤ n →
      let k := 8 * n / 25
      let u := 17 * n / 25
      let H : ℝ := (2 : ℝ) ^ u
      ∀ l : ℕ, (l : ℝ) ≤ a_gap * (n : ℝ) → 2 * l ≤ n →
        ∀ (sc : Label → ℂ) (mask : Label → Word n),
          (∀ z ∈ cells n l, ‖sc z‖ ≤ 1) →
          (∀ z ∈ cells n l, ∀ i : Fin n, k ≤ i.val → i.val < u → mask z i = 0) →
          (∀ z ∈ cells n l, ((Finset.univ.filter (fun i : Fin n => mask z i ≠ 0)).card : ℝ) ≤ Kw * Z n) →
          ∀ (L U : ℕ) (j : ℤ), 2 ^ (n - 1) ≤ L → L ≤ U → U ≤ 2 ^ n →
            ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) *
                  (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
                  eC (((j : ℝ) * (m : ℝ)) / H)) / (2 : ℂ) ^ n‖ ≤
              C_gap * Real.exp (-c_gap * gapY n))
    (hmass : DigitSums.H1A.InternalSpecs.lem_mass)
    {A_gap C_gap_nat c_gap_inv : ℕ}
    (hAg : (2 : ℝ) / a_gap ≤ (A_gap : ℝ))
    (hCg : C_gap ≤ (C_gap_nat : ℝ))
    (hcg : 1 / c_gap ≤ (c_gap_inv : ℝ))
    (d : ℕ) (hd : 1 ≤ d)
    (hKw : ((blockCountBound W_samp A_gap d * threshMult (boxScaleBound K_box W_samp A_gap d)
      (totalTests W_samp A_gap d) : ℕ) : ℝ) ≤ Kw)
    (n : ℕ)
    (hn_large : descentN0 K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d ≤ n)
    (v : Label → ℂ) (P : Label → Phase n)
    (hv : ∀ z ∈ cells n (n / collarRecip W_samp A_gap d d), ‖v z‖ ≤ 1)
    (hP : ∀ z ∈ cells n (n / collarRecip W_samp A_gap d d), degreeLE d (P z))
    (L U : ℕ) (hL : 2 ^ (n - 1) ≤ L) (hLU : L ≤ U) (hU : U ≤ 2 ^ n) :
    let E_eta := 4 * c_gap_inv * (massBudget (boxScaleBound K_box W_samp A_gap d)
      (totalTests W_samp A_gap d) + 4 * (blockCountBound W_samp A_gap d *
      threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 8 + 1) + 4
    let e_init := n / collarRecip W_samp A_gap d d
    ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
        ((weightDn m : ℝ) : ℂ) * v (label n e_init m) * phaseAt (P (label n e_init m)) m) /
      (2 : ℂ) ^ n‖ ≤
      ((C_gap_nat : ℝ) + 4) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
  intro E_eta e_init
  set Ad1 := collarRecip W_samp A_gap d d
  set b0 := blockCountBound W_samp A_gap d
  set Ttot := totalTests W_samp A_gap d
  set Mbox := boxScaleBound K_box W_samp A_gap d
  set Msamp := sampScaleBound W_samp K_samp A_gap d
  set Mterm := massBudget Mbox Ttot
  set Wterm := b0 * threshMult Mbox Ttot
  set Wmin := maxWidthRecip W_samp A_gap d
  set B : ℝ := Z n / (E_eta : ℝ)
  set R := descentBase K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d
  obtain ⟨hR_le_n16, hB_ge_log⟩ := descent_asymp_B_ge hn_large
  have hR_ge : 2 ^ 18 ≤ R := by
    have hE : 1 ≤ E_eta := by dsimp only [E_eta]; omega
    have hs : 1 ≤ Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16 := by omega
    dsimp only [R, descentBase]
    calc 2 ^ 18 = 2 ^ 18 * 1 * 1 := by ring
      _ ≤ 2 ^ 18 * E_eta * (Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hE) hs
  have hn_ge218 : 2 ^ 18 ≤ n := le_trans (le_trans hR_ge (Nat.le_self_pow (by norm_num) R)) hn_large
  have hn1 : 1 ≤ n := by omega
  have hL1 : 1 ≤ L := le_trans (Nat.one_le_pow _ _ (by norm_num)) hL
  have hB_pos : 0 < B := div_pos (Z_pos hn1) (by positivity)
  have hlog_ge1 : 1 ≤ Real.log (2 * (n : ℝ)) := by
    have : Real.exp 1 ≤ 2 * (n : ℝ) := by
      have hn' : (2 ^ 18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge218
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr this
  let eCol : Fin (d + 1) → ℕ := fun r => n / collarRecip W_samp A_gap d r.val
  have hcol_mono : ∀ i j, i ≤ j → collarRecip W_samp A_gap d i ≤ collarRecip W_samp A_gap d j := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step k _ ih =>
      simp only [collarRecip]
      have hmr := le_max_right (W_samp (Nat.pair (max d 2) (2 * collarRecip W_samp A_gap d k)) + 1)
        (collarRecip W_samp A_gap d k)
      omega
  have hcol_ge10 : ∀ i, 10 ≤ collarRecip W_samp A_gap d i := by
    intro i
    induction i with
    | zero => unfold collarRecip; exact le_max_left _ _
    | succ k ih =>
      simp only [collarRecip]
      have hmr := le_max_right (W_samp (Nat.pair (max d 2) (2 * collarRecip W_samp A_gap d k)) + 1)
        (collarRecip W_samp A_gap d k)
      omega
  have hAd_le_n : 32 * Ad1 ≤ n := by
    have hAd_le_R : Ad1 ≤ R :=
      le_trans (by omega) (le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 ^ 18 * E_eta)) le_rfl)
    have hR16 : R ^ 16 ≤ n := hn_large
    have : 32 * R ≤ R ^ 16 := by
      calc 32 * R ≤ R * R := Nat.mul_le_mul_right R (by omega)
        _ = R ^ 2 := by ring
        _ ≤ R ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have heCol_ge1 : ∀ r : Fin (d + 1), 1 ≤ eCol r := by
    intro r
    have hle := hcol_mono r.val d (Nat.le_of_lt_succ r.isLt)
    have hpos : 0 < collarRecip W_samp A_gap d r.val := by have := hcol_ge10 r.val; omega
    exact Nat.div_pos (by omega) hpos
  have heCol_half : ∀ r : Fin (d + 1), 2 * eCol r ≤ n := by
    intro r
    have hge10 := hcol_ge10 r.val
    calc 2 * eCol r ≤ 10 * eCol r := Nat.mul_le_mul_right _ (by omega)
      _ ≤ collarRecip W_samp A_gap d r.val * eCol r := Nat.mul_le_mul_right _ hge10
      _ = eCol r * collarRecip W_samp A_gap d r.val := mul_comm _ _
      _ ≤ n := Nat.div_mul_le_self n (collarRecip W_samp A_gap d r.val)
  have hWmin_pos : 1 ≤ Wmin := by
    unfold Wmin maxWidthRecip
    have : ∀ s : Finset ℕ, 1 ≤ s.fold max 1 (fun i =>
        W_samp (Nat.pair (max d 2) (2 * collarRecip W_samp A_gap d i)) + 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
    exact this _
  obtain ⟨b, lo, hi, hb_le, hblk_props, hpart, hcol_align, hmid_align⟩ :=
    exists_block_partition n d Wmin eCol hn1 hWmin_pos heCol_half
  have hblk_basic : ∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n := fun j =>
    ⟨le_of_lt (hblk_props j).1, (hblk_props j).2.1⟩
  let f_orig : ℕ → ℂ := fun m =>
    if m < 2 ^ n then v (label n e_init m) * phaseAt (P (label n e_init m)) m else 0
  have hf_orig_norm : ∀ m, ‖f_orig m‖ ≤ 1 := by
    intro m; dsimp only [f_orig]
    split_ifs with hm
    · have hz : label n e_init m ∈ cells n e_init :=
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm)
      rw [norm_mul, phaseAt, norm_phaseVal, mul_one]
      exact hv _ hz
    · simp
  have heven_le' :
      ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
          ((weightDn m : ℝ) : ℂ) * v (label n e_init m) * phaseAt (P (label n e_init m)) m) /
        (2 : ℂ) ^ n‖ ≤ (n : ℝ) / (2 : ℝ) ^ n := by
    have hrew : (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
          ((weightDn m : ℝ) : ℂ) * v (label n e_init m) * phaseAt (P (label n e_init m)) m) =
        (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
          ((weightDn m : ℝ) : ℂ) * f_orig m) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m < 2 ^ n := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      simp [f_orig, hm', mul_assoc]
    rw [hrew]
    exact even_part_bound L U f_orig hf_orig_norm
  have hodd_from_samp : ∀ (stage : Fin d) (pos : ℕ) (hpos : pos < Ttot)
      (E_hi : ℕ → ℂ),
      let l_st := eCol ⟨stage.val + 1, Nat.succ_lt_succ stage.isLt⟩
      let mκ := 2 * collarRecip W_samp A_gap d stage.val
      let κ : ℝ := 1 / ((mκ : ℝ) + 5)
      let D := max d 2
      let S := samplerS W_samp A_gap d
      let M : ℝ := Real.exp ((massBudget Mbox pos : ℝ) * B)
      let u : ℝ := min 1 ((Mbox : ℝ) * Real.exp (-((threshMult Mbox pos : ℝ) * B / (Mbox : ℝ))))
      (∀ m ∈ range (2 ^ n), m % 2 = 1 → ‖E_hi m‖ ≤ M) →
      (∀ z ∈ cells n l_st,
        ∃ (ι : Finset ℕ) (coeff : ℕ → ℂ)
          (distT : ℕ → BlockTable lo hi)
          (numOther : ℕ → ℕ)
          (otherT : ∀ α : ℕ, Fin (numOther α) → BlockTable lo hi),
          (∑ α ∈ ι, ‖coeff α‖ ≤ M) ∧
          (∀ α ∈ ι,
            1 ≤ (distT α).t ∧
            BlockTableValid D (distT α) ∧
            (1 + numOther α ≤ S / 2) ∧
            (∀ r : Fin (distT α).t,
              let j := (distT α).idx r
              lo j < hi j ∧
              κ * (n : ℝ) ≤ (lo j : ℝ) ∧
              (hi j : ℝ) ≤ (1 - κ) * (n : ℝ)) ∧
            (∀ q : Fin (numOther α),
              BlockTableValid D (otherT α q) ∧
              ∃ r : Fin (distT α).t,
                ∀ r' : Fin (otherT α q).t, (otherT α q).idx r' ≠ (distT α).idx r) ∧
            (∀ s : Fin (distT α).t → ℕ,
              (∀ r, 2 ≤ s r ∧ s r ≤ S + 2 * D) →
              cartesianBoxNorm (fun r => hi ((distT α).idx r) - lo ((distT α).idx r))
                s (distT α).val ≤ u)) ∧
          (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n l_st m = z →
            E_hi m = ∑ α ∈ ι, coeff α * evalBlockTable (distT α) m *
              ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m)) →
      ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((weightDn m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n‖ ≤
        Real.exp (-B) / ((Ttot : ℝ) + 1) := by
    intro stage pos hpos E_hi l_st mκ κ D S M u hE_bound hE_rep
    have hD2 : 2 ≤ D := le_max_right _ _
    set w : ℝ := 1 / ((W_samp (Nat.pair D mκ) : ℝ) + 1)
    set M_const : ℝ := (K_samp (Nat.pair D (Nat.pair mκ (Nat.pair b0 S))) : ℝ) + 1
    have hwi_le_Wmin : W_samp (Nat.pair D mκ) + 1 ≤ Wmin := by
      unfold Wmin maxWidthRecip
      have hmem : stage.val ∈ range d := Finset.mem_range.mpr stage.isLt
      have hfold : ∀ (s : Finset ℕ) (a : ℕ), a ∈ s →
          W_samp (Nat.pair (max d 2) (2 * collarRecip W_samp A_gap d a)) + 1 ≤
          s.fold max 1 (fun i => W_samp (Nat.pair (max d 2) (2 * collarRecip W_samp A_gap d i)) + 1) := by
        intro s a ha
        induction s using Finset.induction_on with
        | empty => exact absurd ha (Finset.notMem_empty _)
        | insert x s hx ih =>
          rw [Finset.fold_insert hx]
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · exact le_max_left _ _
          · exact le_max_of_le_right (ih ha')
      exact hfold (range d) stage.val hmem
    have hMconst_le : M_const ≤ (Msamp : ℝ) := by
      have hnat : K_samp (Nat.pair D (Nat.pair mκ (Nat.pair b0 S))) + 1 ≤ Msamp := by
        unfold Msamp sampScaleBound
        have hmem : stage.val ∈ range d := Finset.mem_range.mpr stage.isLt
        have hfold : ∀ (s : Finset ℕ) (a : ℕ), a ∈ s →
            K_samp (Nat.pair (max d 2) (Nat.pair (2 * collarRecip W_samp A_gap d a) (Nat.pair b0 S))) + 1 ≤
            s.fold max 1 (fun i =>
              K_samp (Nat.pair (max d 2) (Nat.pair (2 * collarRecip W_samp A_gap d i) (Nat.pair b0 S))) + 1) := by
          intro s a ha
          induction s using Finset.induction_on with
          | empty => exact absurd ha (Finset.notMem_empty _)
          | insert x s hx ih =>
            rw [Finset.fold_insert hx]
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · exact le_max_left _ _
            · exact le_max_of_le_right (ih ha')
        exact hfold (range d) stage.val hmem
      dsimp only [M_const]; exact_mod_cast hnat
    have hl_le_w : (l_st : ℝ) ≤ w * (n : ℝ) + 1 := by
      have hcol_step : W_samp (Nat.pair D mκ) + 1 ≤ collarRecip W_samp A_gap d (stage.val + 1) := by
        dsimp only [D, mκ]
        simp only [collarRecip]
        have hmr := le_max_left (W_samp (Nat.pair (max d 2) (2 * collarRecip W_samp A_gap d stage.val)) + 1)
          (collarRecip W_samp A_gap d stage.val)
        omega
      have hdiv : (l_st : ℝ) ≤ (n : ℝ) / (collarRecip W_samp A_gap d (stage.val + 1) : ℝ) := by
        dsimp only [l_st, eCol]; exact Nat.cast_div_le
      have hdiv2 : (n : ℝ) / (collarRecip W_samp A_gap d (stage.val + 1) : ℝ) ≤ w * (n : ℝ) := by
        dsimp only [w]; rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hcol_step)
      linarith
    have hblk_w : ∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n ∧ ((hi j - lo j : ℕ) : ℝ) ≤ w * (n : ℝ) + 1 := by
      intro j
      refine ⟨le_of_lt (hblk_props j).1, (hblk_props j).2.1, ?_⟩
      have hcast : ((hi j - lo j : ℕ) : ℝ) ≤ ((n / Wmin + 1 : ℕ) : ℝ) := by exact_mod_cast (hblk_props j).2.2
      push_cast at hcast
      have hdiv : ((n / Wmin : ℕ) : ℝ) ≤ (n : ℝ) / (Wmin : ℝ) := Nat.cast_div_le (m := n) (n := Wmin)
      have hdiv2 : (n : ℝ) / (Wmin : ℝ) ≤ w * (n : ℝ) := by
        dsimp only [w]; rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hwi_le_Wmin)
      linarith
    have hlam := hsamp_spec D mκ b0 S hD2 n b l_st lo hi hn1 hb_le
      (heCol_ge1 ⟨stage.val + 1, Nat.succ_lt_succ stage.isLt⟩) hl_le_w
      (heCol_half ⟨stage.val + 1, Nat.succ_lt_succ stage.isLt⟩) hblk_w hpart
      E_hi M M u (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
      (le_min (by norm_num) (by positivity)) (min_le_left _ _)
      hE_bound hE_rep L U hL1 hLU hU ArithmeticFunction.vonMangoldt (Or.inl rfl)
    have hone := hsamp_spec D mκ b0 S hD2 n b l_st lo hi hn1 hb_le
      (heCol_ge1 ⟨stage.val + 1, Nat.succ_lt_succ stage.isLt⟩) hl_le_w
      (heCol_half ⟨stage.val + 1, Nat.succ_lt_succ stage.isLt⟩) hblk_w hpart
      E_hi M M u (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
      (le_min (by norm_num) (by positivity)) (min_le_left _ _)
      hE_bound hE_rep L U hL1 hLU hU (fun _ => 1) (Or.inr rfl)
    have hsplit_w :
        (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((weightDn m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n =
        (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n -
        2 * ((∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          (((1 : ℝ) : ℂ)) * E_hi m) / (2 : ℂ) ^ n) := by
      rw [← mul_div_assoc, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun m hm => ?_
      have hodd : m % 2 = 1 := (Finset.mem_filter.mp hm).2.2.2
      unfold weightDn; rw [if_pos hodd]; push_cast; ring
    rw [hsplit_w]
    have htri : ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n -
        2 * ((∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          (((1 : ℝ) : ℂ)) * E_hi m) / (2 : ℂ) ^ n)‖ ≤
        3 * (M_const * (n : ℝ) ^ M_const *
          (M * Real.sqrt u + (M + M) * (2 : ℝ) ^ (-(n : ℝ) / M_const))) := by
      calc ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n -
            2 * ((∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              (((1 : ℝ) : ℂ)) * E_hi m) / (2 : ℂ) ^ n)‖
          ≤ ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n‖ +
            ‖2 * ((∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              (((1 : ℝ) : ℂ)) * E_hi m) / (2 : ℂ) ^ n)‖ := norm_sub_le _ _
        _ = ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n‖ +
            2 * ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              (((1 : ℝ) : ℂ)) * E_hi m) / (2 : ℂ) ^ n‖ := by rw [norm_mul, Complex.norm_ofNat]
        _ ≤ M_const * (n : ℝ) ^ M_const *
              (M * Real.sqrt u + (M + M) * (2 : ℝ) ^ (-(n : ℝ) / M_const)) +
            2 * (M_const * (n : ℝ) ^ M_const *
              (M * Real.sqrt u + (M + M) * (2 : ℝ) ^ (-(n : ℝ) / M_const))) :=
            add_le_add hlam (mul_le_mul_of_nonneg_left hone (by norm_num))
        _ = 3 * (M_const * (n : ℝ) ^ M_const *
              (M * Real.sqrt u + (M + M) * (2 : ℝ) ^ (-(n : ℝ) / M_const))) := by ring
    have hmono : M_const * (n : ℝ) ^ M_const *
          (M * Real.sqrt u + (M + M) * (2 : ℝ) ^ (-(n : ℝ) / M_const)) ≤
        (Msamp : ℝ) * (n : ℝ) ^ (Msamp : ℝ) *
          (M * Real.sqrt u + (M + M) * (2 : ℝ) ^ (-(n : ℝ) / (Msamp : ℝ))) := by
      have hMc_pos : 0 < M_const := by positivity
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hpow_le : (n : ℝ) ^ M_const ≤ (n : ℝ) ^ (Msamp : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 hMconst_le
      have h2_le : (2 : ℝ) ^ (-(n : ℝ) / M_const) ≤ (2 : ℝ) ^ (-(n : ℝ) / (Msamp : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        have hdiv : (n : ℝ) / (Msamp : ℝ) ≤ (n : ℝ) / M_const :=
          div_le_div_of_nonneg_left (by positivity) hMc_pos hMconst_le
        linarith [show -(n : ℝ) / M_const = -((n : ℝ) / M_const) by ring,
                  show -(n : ℝ) / (Msamp : ℝ) = -((n : ℝ) / (Msamp : ℝ)) by ring]
      gcongr
    have hts : 3 * (M_const * (n : ℝ) ^ M_const *
          (M * Real.sqrt u + (M + M) * (2 : ℝ) ^ (-(n : ℝ) / M_const))) ≤
        3 * (Msamp : ℝ) * (n : ℝ) ^ (Msamp : ℝ) *
          (M * Real.sqrt u + (M + M) * (2 : ℝ) ^ (-(n : ℝ) / (Msamp : ℝ))) := by
      have h3 := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 3)
      linarith
    have hbd := high_sampler_numeric_bound hn_large hpos
    linarith
  let isInteriorBlock (r_col : Fin (d + 1)) (j : Fin b) : Prop :=
    lo j < hi j ∧ eCol r_col ≤ lo j ∧ hi j ≤ n - eCol r_col
  have hkappa_of_interior : ∀ (stage : Fin d) (j : Fin b),
      isInteriorBlock ⟨stage.val, Nat.lt_succ_of_lt stage.isLt⟩ j →
      let mκ := 2 * collarRecip W_samp A_gap d stage.val
      let κ : ℝ := 1 / ((mκ : ℝ) + 5)
      lo j < hi j ∧ κ * (n : ℝ) ≤ (lo j : ℝ) ∧ (hi j : ℝ) ≤ (1 - κ) * (n : ℝ) := by
    intro stage j ⟨hlt, hlo, hhi⟩ mκ κ
    have h1 : (n : ℝ) / ((mκ : ℝ) + 5) ≤ (eCol ⟨stage.val, Nat.lt_succ_of_lt stage.isLt⟩ : ℝ) := by
      dsimp only [eCol, mκ]
      set A := collarRecip W_samp A_gap d stage.val
      have hA : 10 ≤ A := hcol_ge10 stage.val
      have hq : (n : ℝ) / (A : ℝ) - 1 ≤ ((n / A : ℕ) : ℝ) := by
        have := Nat.lt_div_mul_add (show 0 < A by omega) (a := n)
        have hcast : (n : ℝ) < ((n / A : ℕ) : ℝ) * (A : ℝ) + (A : ℝ) := by exact_mod_cast this
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
      have hgap : (n : ℝ) / (2 * (A : ℝ) + 5) ≤ (n : ℝ) / (A : ℝ) - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
        have h2A : (2 * (A : ℝ) + 5) > 0 := by positivity
        have hAd_n : (32 : ℝ) * (A : ℝ) ≤ (n : ℝ) := by
          have := hcol_mono stage.val d (le_of_lt stage.isLt)
          exact_mod_cast (show 32 * A ≤ n by omega)
        have hA10 : (10 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
        have h1' : (A : ℝ) * (2 * (A : ℝ) + 5) ≤ (32 * (A : ℝ)) * ((A : ℝ) + 5) := by
          have : 2 * (A : ℝ) + 5 ≤ 32 * ((A : ℝ) + 5) := by linarith
          calc (A : ℝ) * (2 * (A : ℝ) + 5) ≤ (A : ℝ) * (32 * ((A : ℝ) + 5)) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = (32 * (A : ℝ)) * ((A : ℝ) + 5) := by ring
        have h2' : (32 * (A : ℝ)) * ((A : ℝ) + 5) ≤ (n : ℝ) * ((A : ℝ) + 5) :=
          mul_le_mul_of_nonneg_right hAd_n (by positivity)
        calc ((n : ℝ) / (2 * (A : ℝ) + 5) + 1) * (A : ℝ)
            = ((n : ℝ) * (A : ℝ) + (A : ℝ) * (2 * (A : ℝ) + 5)) / (2 * (A : ℝ) + 5) := by field_simp
          _ ≤ ((n : ℝ) * (2 * (A : ℝ) + 5)) / (2 * (A : ℝ) + 5) := by
              apply div_le_div_of_nonneg_right _ (le_of_lt h2A); linarith
          _ = (n : ℝ) := by field_simp
      have hgap' : (n : ℝ) / ((mκ : ℝ) + 5) ≤ (n : ℝ) / (A : ℝ) - 1 := by
        dsimp only [mκ]; push_cast; exact hgap
      exact le_trans hgap' hq
    refine ⟨hlt, ?_, ?_⟩
    · have hlo' : (eCol ⟨stage.val, Nat.lt_succ_of_lt stage.isLt⟩ : ℝ) ≤ (lo j : ℝ) := by exact_mod_cast hlo
      dsimp only [κ]; rw [one_div_mul_eq_div]; exact le_trans h1 hlo'
    · have hhi' : (hi j : ℝ) ≤ (n : ℝ) - (eCol ⟨stage.val, Nat.lt_succ_of_lt stage.isLt⟩ : ℝ) := by
        have hle_n : eCol ⟨stage.val, Nat.lt_succ_of_lt stage.isLt⟩ ≤ n := by
          have := heCol_half ⟨stage.val, Nat.lt_succ_of_lt stage.isLt⟩; omega
        rw [← Nat.cast_sub hle_n]; exact_mod_cast hhi
      have : (1 - κ) * (n : ℝ) = (n : ℝ) - (n : ℝ) / ((mκ : ℝ) + 5) := by dsimp only [κ]; ring
      rw [this]; linarith
  let projLabel (l₁ l₂ : ℕ) (z : Label) : Label :=
    (z.1 % 2 ^ l₁, z.2 / 2 ^ (l₂ - l₁))
  have hprojLabel_eq : ∀ {l₁ l₂ m : ℕ}, l₁ ≤ l₂ → l₂ ≤ n →
      projLabel l₁ l₂ (label n l₂ m) = label n l₁ m := by
    intro l₁ l₂ m h12 h2n
    unfold projLabel label
    ext
    · exact Nat.mod_mod_of_dvd m (Nat.pow_dvd_pow 2 h12)
    · rw [Nat.div_div_eq_div_mul, ← pow_add, show (n - l₂) + (l₂ - l₁) = n - l₁ by omega]
  have hprojLabel_mem : ∀ {l₁ l₂ : ℕ} {z : Label}, l₁ ≤ l₂ → l₂ ≤ n →
      z ∈ cells n l₂ → projLabel l₁ l₂ z ∈ cells n l₁ := by
    intro l₁ l₂ z h12 h2n hz
    rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
    rw [hprojLabel_eq h12 h2n]
    exact Finset.mem_image_of_mem _ hm
  let collarWord (l_col : ℕ) (z : Label) : Word n := fun i =>
    if i.val < l_col then (if z.1.testBit i.val then 1 else 0)
    else if n - l_col ≤ i.val then (if z.2.testBit (i.val - (n - l_col)) then 1 else 0)
    else 0
  have hcollar_bits : ∀ {l_col m : ℕ}, 2 * l_col ≤ n → m < 2 ^ n →
      ∀ i : Fin n, (i.val < l_col ∨ n - l_col ≤ i.val) →
        bits n m i = collarWord l_col (label n l_col m) i := by
    intro l_col m h2l hm i hi
    unfold bits collarWord label
    rcases hi with hlo | hhi
    · rw [if_pos hlo, Nat.testBit_mod_two_pow, decide_eq_true hlo, Bool.true_and]
    · have hnot : ¬ (i.val < l_col) := by omega
      rw [if_neg hnot, if_pos hhi, Nat.testBit_div_two_pow, Nat.sub_add_cancel hhi]
  -- Descending induction over `k = d, ..., 0`:
  have hdescent_stage : ∀ (k : ℕ) (hk : k ≤ d),
      ∃ (pos : ℕ) (E_rem : ℕ → ℂ),
        pos ≤ (d - k) * (d + 1) * 2 ^ b ∧
        ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
            ((weightDn m : ℝ) : ℂ) * (f_orig m - E_rem m)) / (2 : ℂ) ^ n‖ ≤
          (pos : ℝ) * (Real.exp (-B) / ((Ttot : ℝ) + 1)) ∧
        (∀ z ∈ cells n (eCol ⟨k, Nat.lt_succ_of_le hk⟩),
          ∃ (terms : Finset ℕ) (T : ℕ → ProdTerm n b),
            (∑ α ∈ terms, ‖(T α).coeff‖ ≤ Real.exp ((massBudget Mbox pos : ℝ) * B)) ∧
            (∀ α ∈ terms, ProdTermValid lo hi d (max k 1) (T α) ∧
              (k = 0 → ∃ (c_α : ℂ) (endMask : Word n) (S' : Finset ℕ),
                ‖c_α‖ = ‖(T α).coeff‖ ∧
                (∀ i : Fin n, 8 * n / 25 ≤ i.val → i.val < 17 * n / 25 → endMask i = 0) ∧
                S' ⊆ Finset.Ico (8 * n / 25) (17 * n / 25) ∧
                (S'.card : ℝ) ≤ (Wterm : ℝ) * B ∧
                ((Finset.univ.filter (fun i : Fin n => endMask i ≠ 0)).card : ℝ) ≤ (Wterm : ℝ) * B ∧
                ∀ m < 2 ^ n, evalProdTerm (T α) (bits n m) =
                  c_α * walshChar endMask (bits n m) * midWalsh S' m)) ∧
            (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n (eCol ⟨k, Nat.lt_succ_of_le hk⟩) m = z →
              E_rem m = ∑ α ∈ terms, evalProdTerm (T α) (bits n m))) := by
    suffices hstep : ∀ s ≤ d,
        let k := d - s
        ∃ (pos : ℕ) (E_rem : ℕ → ℂ),
          pos ≤ s * (d + 1) * 2 ^ b ∧
          ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              ((weightDn m : ℝ) : ℂ) * (f_orig m - E_rem m)) / (2 : ℂ) ^ n‖ ≤
            (pos : ℝ) * (Real.exp (-B) / ((Ttot : ℝ) + 1)) ∧
          (∀ z ∈ cells n (eCol ⟨k, by omega⟩),
            ∃ (terms : Finset ℕ) (T : ℕ → ProdTerm n b),
              (∑ α ∈ terms, ‖(T α).coeff‖ ≤ Real.exp ((massBudget Mbox pos : ℝ) * B)) ∧
              (∀ α ∈ terms, ProdTermValid lo hi d (max k 1) (T α) ∧
                (k = 0 → ∃ (c_α : ℂ) (endMask : Word n) (S' : Finset ℕ),
                  ‖c_α‖ = ‖(T α).coeff‖ ∧
                  (∀ i : Fin n, 8 * n / 25 ≤ i.val → i.val < 17 * n / 25 → endMask i = 0) ∧
                  S' ⊆ Finset.Ico (8 * n / 25) (17 * n / 25) ∧
                  (S'.card : ℝ) ≤ (Wterm : ℝ) * B ∧
                  ((Finset.univ.filter (fun i : Fin n => endMask i ≠ 0)).card : ℝ) ≤ (Wterm : ℝ) * B ∧
                  ∀ m < 2 ^ n, evalProdTerm (T α) (bits n m) =
                    c_α * walshChar endMask (bits n m) * midWalsh S' m)) ∧
              (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n (eCol ⟨k, by omega⟩) m = z →
                E_rem m = ∑ α ∈ terms, evalProdTerm (T α) (bits n m))) by
      intro k hk
      have := hstep (d - k) (Nat.sub_le d k)
      simpa [Nat.sub_sub_self hk] using this
    intro s hs
    induction s with
    | zero =>
      refine ⟨0, f_orig, by simp, by simp, ?_⟩
      intro z hz
      let T0 : ProdTerm n b :=
        { coeff := v z * phaseVal (blockComp lo hi ∅ (P z)) 0
          phase := fun V => if 1 ≤ V.card ∧ V.card ≤ d then blockComp lo hi V (P z) else 0 }
      refine ⟨{0}, fun _ => T0, ?_, ?_, ?_⟩
      · simp only [Finset.sum_singleton, T0, norm_mul, norm_phaseVal, mul_one,
          massBudget, Nat.cast_zero, zero_mul, Real.exp_zero]
        exact hv z hz
      · intro α hα
        simp only [Finset.mem_singleton] at hα; subst hα
        refine ⟨⟨?_, ?_, ?_, ?_⟩, fun h0 => absurd h0 (by omega)⟩
        · intro V; dsimp only [T0]; split_ifs
          · exact blockComp_degreeLE lo hi V (hP z hz)
          · exact degreeLE_le (Nat.zero_le d) (degreeLE_zero_of_const 0)
        · intro V x; dsimp only [T0]; split_ifs
          · unfold blockComp; refine Finset.sum_congr rfl fun W hW => ?_
            have hWV := Finset.mem_powerset.mp hW
            have hkk : keepBlockSet lo hi W (keepBlockSet lo hi V x) = keepBlockSet lo hi W x := by
              ext i; simp only [keepBlockSet]
              by_cases h1 : ∃ j ∈ W, lo j ≤ i.val ∧ i.val < hi j
              · obtain ⟨j, hjW, h1', h2'⟩ := h1
                simp [show ∃ j ∈ W, lo j ≤ i.val ∧ i.val < hi j from ⟨j, hjW, h1', h2'⟩,
                      show ∃ j ∈ V, lo j ≤ i.val ∧ i.val < hi j from ⟨j, hWV hjW, h1', h2'⟩]
              · simp [h1]
            simp [hkk]
          · rfl
        · intro V j hjV x hx0; dsimp only [T0]; split_ifs
          · exact blockComp_vanish_zero_block lo hi V (P z) x j hjV hx0
          · rfl
        · intro V hV; dsimp only [T0]
          have hnot : ¬ (1 ≤ V.card ∧ V.card ≤ d) := by
            rcases hV with h0 | hgt
            · rw [h0]; simp
            · omega
          rw [if_neg hnot]; intro; rfl
      · intro m hm _ hlab
        have hm' : m < 2 ^ n := Finset.mem_range.mp hm
        have hlab' : label n e_init m = z := hlab
        simp only [Finset.sum_singleton, f_orig, if_pos hm', hlab']
        unfold evalProdTerm phaseAt T0
        have hsumP := blockComp_sum lo hi hpart (P z) (bits n m)
        have hempty : blockComp lo hi ∅ (P z) (bits n m) = blockComp lo hi ∅ (P z) 0 := by
          unfold blockComp; simp; congr 1; ext i; unfold keepBlockSet; simp
        have hprod_eq : (∏ V : Finset (Fin b),
            phaseVal (if 1 ≤ V.card ∧ V.card ≤ d then blockComp lo hi V (P z) else 0) (bits n m)) =
            phaseVal (∑ V ∈ Finset.univ.filter (fun V : Finset (Fin b) => 1 ≤ V.card ∧ V.card ≤ d),
              blockComp lo hi V (P z)) (bits n m) := by
          have h1 : ∀ V : Finset (Fin b),
              phaseVal (if 1 ≤ V.card ∧ V.card ≤ d then blockComp lo hi V (P z) else 0) (bits n m) =
              if 1 ≤ V.card ∧ V.card ≤ d then phaseVal (blockComp lo hi V (P z)) (bits n m) else 1 := by
            intro V; split_ifs <;> simp [phaseVal]
          simp_rw [h1, ← Finset.prod_filter]
          have hprod_phase : ∀ (F : Finset (Finset (Fin b))) (f : Finset (Fin b) → Phase n),
              ∏ V ∈ F, phaseVal (f V) (bits n m) = phaseVal (∑ V ∈ F, f V) (bits n m) := by
            intro F f
            induction F using Finset.induction_on with
            | empty => simp [phaseVal]
            | insert a F ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
              unfold phaseVal; simp only [Pi.add_apply, AddCircle.toCircle_add, Circle.coe_mul]
          exact hprod_phase _ _
        rw [hprod_eq, mul_assoc]; congr 1
        unfold phaseVal; rw [← Circle.coe_mul, ← AddCircle.toCircle_add]; congr 2
        simp only [Finset.sum_apply]; rw [← hsumP, ← hempty]
        have hsplit : (∑ V : Finset (Fin b), blockComp lo hi V (P z) (bits n m)) =
            blockComp lo hi ∅ (P z) (bits n m) +
            ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin b) => 1 ≤ V.card ∧ V.card ≤ d),
              blockComp lo hi V (P z) (bits n m) := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin b))), add_comm]; congr 1
          symm
          refine Finset.sum_subset (fun V hV => ?_) (fun V hV hnot => ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV
            exact Finset.mem_erase.mpr ⟨by intro h0; rw [h0] at hV; simp at hV, Finset.mem_univ _⟩
          · have hne_empty : V ≠ ∅ := (Finset.mem_erase.mp hV).1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            have hcard_pos : 1 ≤ V.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hne_empty)
            exact blockComp_vanish_of_gt_deg lo hi hpart V (P z) (hP z hz) (by omega) (bits n m)
        exact hsplit
    | succ s ih =>
      obtain ⟨pos₀, E₀, hpos₀_le, hE₀_err, hE₀_rep⟩ := ih (Nat.le_of_succ_le hs)
      set k := d - s
      have hk1 : 1 ≤ k := by omega
      have hmaxk : max k 1 = k := Nat.max_eq_left hk1
      let stage : Fin d := ⟨k - 1, by omega⟩
      let intK : Finset (Finset (Fin b)) :=
        Finset.univ.powerset.filter (fun U =>
          U.card = k ∧ ∀ r ∈ U, isInteriorBlock ⟨k - 1, by omega⟩ r)
      have hintK_card : intK.card ≤ 2 ^ b := by
        calc intK.card ≤ (Finset.univ : Finset (Fin b)).powerset.card := Finset.card_filter_le _ _
          _ = 2 ^ b := by simp
      have hinner_U : ∀ (L_U : List (Finset (Fin b))),
          L_U.Nodup → (∀ U ∈ L_U, U ∈ intK) →
          ∃ (pos₁ : ℕ) (E₁ : ℕ → ℂ),
            pos₁ ≤ pos₀ + L_U.length * (d + 1) ∧
            ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                ((weightDn m : ℝ) : ℂ) * (f_orig m - E₁ m)) / (2 : ℂ) ^ n‖ ≤
              (pos₁ : ℝ) * (Real.exp (-B) / ((Ttot : ℝ) + 1)) ∧
            (∀ z ∈ cells n (eCol ⟨k, by omega⟩),
              ∃ (terms : Finset ℕ) (T : ℕ → ProdTerm n b),
                (∑ α ∈ terms, ‖(T α).coeff‖ ≤ Real.exp ((massBudget Mbox pos₁ : ℝ) * B)) ∧
                (∀ α ∈ terms, ProdTermValid lo hi d k (T α) ∧
                  (∀ U ∈ L_U,
                    (2 ≤ k → (T α).phase U = 0) ∧
                    (k = 1 → degreeLE 1 ((T α).phase U) ∧
                      ∃ (c : ℂ) (w : Word n), ‖c‖ = 1 ∧
                        (∀ x, phaseVal ((T α).phase U) x = c * walshChar w x) ∧
                        (∀ i : Fin n, (¬ ∃ r ∈ U, lo r ≤ i.val ∧ i.val < hi r) → w i = 0) ∧
                        ((Finset.univ.filter (fun i : Fin n => w i ≠ 0)).card : ℝ) ≤
                          (threshMult Mbox Ttot : ℝ) * B))) ∧
                (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n (eCol ⟨k, by omega⟩) m = z →
                  E₁ m = ∑ α ∈ terms, evalProdTerm (T α) (bits n m))) := by
        intro L_U hnodup hmem_intK
        induction L_U with
        | nil =>
          refine ⟨pos₀, E₀, by simp, hE₀_err, ?_⟩
          intro z hz
          obtain ⟨terms, T, hmass_le, hvalid, heval⟩ := hE₀_rep z hz
          exact ⟨terms, T, hmass_le, fun α hα => ⟨hmaxk ▸ (hvalid α hα).1, fun U hU => by simp at hU⟩, heval⟩
        | cons U₀ rest ihU =>
          rw [List.nodup_cons] at hnodup
          obtain ⟨hU₀_not, hrest_nodup⟩ := hnodup
          obtain ⟨pos_r, E_r, hpos_r_le, hE_r_err, hE_r_rep⟩ :=
            ihU hrest_nodup (fun U hU => hmem_intK U (List.mem_cons_of_mem _ hU))
          have hU₀_int : U₀ ∈ intK := hmem_intK U₀ (by simp)
          have hU₀_card : U₀.card = k := (Finset.mem_filter.mp hU₀_int).2.1
          have hU₀_iblk : ∀ r ∈ U₀, isInteriorBlock ⟨k - 1, by omega⟩ r := (Finset.mem_filter.mp hU₀_int).2.2
          have hpos_r_lt : pos_r + (d + 1) ≤ Ttot := by
            have hlen_le : rest.length + 1 ≤ 2 ^ b := by
              have hcard_le : (U₀ :: rest).toFinset.card ≤ intK.card := by
                apply Finset.card_le_card; intro V hV; exact hmem_intK V (List.mem_toFinset.mp hV)
              rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hU₀_not, hrest_nodup⟩)] at hcard_le
              exact le_trans hcard_le hintK_card
            have hTtot_ge : s * (d + 1) * 2 ^ b + 2 ^ b * (d + 1) ≤ Ttot := by
              unfold Ttot totalTests
              have h2b : 2 ^ b ≤ 2 ^ b0 := Nat.pow_le_pow_right (by norm_num) hb_le
              have hs1 : s + 1 ≤ d + 2 := by omega
              calc s * (d + 1) * 2 ^ b + 2 ^ b * (d + 1)
                  = (s + 1) * (d + 1) * 2 ^ b := by ring
                _ ≤ (d + 2) * (d + 1) * 2 ^ b0 := by gcongr
                _ = (d + 1) * (d + 2) * 2 ^ b0 := by ring
            have : (rest.length + 1) * (d + 1) ≤ 2 ^ b * (d + 1) := Nat.mul_le_mul_right _ hlen_le
            have hlen_mul : rest.length * (d + 1) + (d + 1) = (rest.length + 1) * (d + 1) := by ring
            omega
          have hdeg_desc : ∀ t ≤ d - 1,
              ∃ (pos_t : ℕ) (E_t : ℕ → ℂ),
                pos_t ≤ pos_r + t ∧
                ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                    ((weightDn m : ℝ) : ℂ) * (f_orig m - E_t m)) / (2 : ℂ) ^ n‖ ≤
                  (pos_t : ℝ) * (Real.exp (-B) / ((Ttot : ℝ) + 1)) ∧
                (∀ z ∈ cells n (eCol ⟨k, by omega⟩),
                  ∃ (terms : Finset ℕ) (T : ℕ → ProdTerm n b),
                    (∑ α ∈ terms, ‖(T α).coeff‖ ≤ Real.exp ((massBudget Mbox pos_t : ℝ) * B)) ∧
                    (∀ α ∈ terms, ProdTermValid lo hi d k (T α) ∧
                      degreeLE (d - t) ((T α).phase U₀) ∧
                      (∀ U ∈ rest,
                        (2 ≤ k → (T α).phase U = 0) ∧
                        (k = 1 → degreeLE 1 ((T α).phase U) ∧
                          ∃ (c : ℂ) (w : Word n), ‖c‖ = 1 ∧
                            (∀ x, phaseVal ((T α).phase U) x = c * walshChar w x) ∧
                            (∀ i : Fin n, (¬ ∃ r ∈ U, lo r ≤ i.val ∧ i.val < hi r) → w i = 0) ∧
                            ((Finset.univ.filter (fun i : Fin n => w i ≠ 0)).card : ℝ) ≤
                              (threshMult Mbox Ttot : ℝ) * B))) ∧
                    (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n (eCol ⟨k, by omega⟩) m = z →
                      E_t m = ∑ α ∈ terms, evalProdTerm (T α) (bits n m))) := by
            intro t ht
            induction t with
            | zero =>
              refine ⟨pos_r, E_r, by simp, hE_r_err, ?_⟩
              intro z hz
              obtain ⟨terms, T, hm_le, hval, hev⟩ := hE_r_rep z hz
              exact ⟨terms, T, hm_le, fun α hα => ⟨(hval α hα).1, (hval α hα).1.1 U₀, (hval α hα).2⟩, hev⟩
            | succ t iht =>
              obtain ⟨pos_t, E_t, hpos_t_le, hE_t_err, hE_t_rep⟩ := iht (Nat.le_of_succ_le ht)
              set j := d - t
              have hj2 : 2 ≤ j := by
                have ht2 : t + 2 ≤ d := by
                  have hd2 : 2 ≤ d := Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ t) ht) |> fun h => by
                    clear hE_t_rep hE_r_rep hE₀_rep hP hE₀_err; omega
                  clear hE_t_rep hE_r_rep hE₀_rep hP hE₀_err; omega
                dsimp only [j]
                exact (Nat.le_sub_iff_add_le (le_trans (by norm_num) ht2)).mpr (by omega)
              by_cases hjk : j < k
              · refine ⟨pos_t, E_t, by omega, hE_t_err, ?_⟩
                intro z hz
                obtain ⟨terms, T, hm_le, hval, hev⟩ := hE_t_rep z hz
                refine ⟨terms, T, hm_le, fun α hα => ?_, hev⟩
                have hvan0 : (T α).phase U₀ = 0 := by
                  have hbc : blockComp lo hi U₀ ((T α).phase U₀) = 0 := funext fun w =>
                    blockComp_vanish_of_gt_deg lo hi hpart U₀ ((T α).phase U₀) (hval α hα).2.1
                      (by rw [hU₀_card]; exact hjk) w
                  have heq_bc : blockComp lo hi U₀ ((T α).phase U₀) = (T α).phase U₀ := by
                    ext x; unfold blockComp
                    rw [Finset.sum_eq_single U₀]
                    · simp [(hval α hα).1.2.1 U₀ x]
                    · intro W hW hWne
                      obtain ⟨r, hrU, hrW⟩ := Finset.exists_of_ssubset
                        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hW, hWne⟩)
                      have hzero : (T α).phase U₀ (keepBlockSet lo hi W x) = 0 := by
                        apply (hval α hα).1.2.2.1 U₀ r hrU
                        intro i hlo hhi; unfold keepBlockSet; rw [if_neg]
                        rintro ⟨r', hr'W, hlo', hhi'⟩
                        exact hrW ((hpart i).unique ⟨hlo', hhi'⟩ ⟨hlo, hhi⟩ ▸ hr'W)
                      simp [hzero]
                    · intro h; exact absurd (Finset.mem_powerset_self U₀) h
                  rw [← heq_bc]; exact hbc
                refine ⟨(hval α hα).1, ?_, (hval α hα).2.2⟩
                rw [hvan0]; exact degreeLE_le (Nat.zero_le _) (degreeLE_zero_of_const 0)
              · push_neg at hjk
                have hpos_t_lt : pos_t < Ttot := by omega
                let K_t := threshMult Mbox pos_t
                let isHigh (P_u : Phase n) : Prop := (K_t : ℝ) * B < Lcost j P_u
                let E_hi : ℕ → ℂ := fun m =>
                  if hm : m < 2 ^ n ∧ m % 2 = 1 then
                    let z := label n (eCol ⟨k, by omega⟩) m
                    if hz : z ∈ cells n (eCol ⟨k, by omega⟩) then
                      let terms := Classical.choose (hE_t_rep z hz)
                      let T := Classical.choose (Classical.choose_spec (hE_t_rep z hz))
                      ∑ α ∈ terms.filter (fun α => isHigh ((T α).phase U₀)),
                        evalProdTerm (T α) (bits n m)
                    else 0
                  else 0
                let E_lo : ℕ → ℂ := fun m => E_t m - E_hi m
                have hE_hi_norm : ∀ m ∈ range (2 ^ n), m % 2 = 1 →
                    ‖E_hi m‖ ≤ Real.exp ((massBudget Mbox pos_t : ℝ) * B) := by
                  intro m hm hodd
                  have hm' : m < 2 ^ n := Finset.mem_range.mp hm
                  set z := label n (eCol ⟨k, by omega⟩) m
                  have hz : z ∈ cells n (eCol ⟨k, by omega⟩) :=
                    Finset.mem_image_of_mem _ hm
                  dsimp only [E_hi]; rw [dif_pos ⟨hm', hodd⟩, dif_pos hz]
                  set terms := Classical.choose (hE_t_rep z hz)
                  set T := Classical.choose (Classical.choose_spec (hE_t_rep z hz))
                  have hspec := Classical.choose_spec (Classical.choose_spec (hE_t_rep z hz))
                  calc ‖∑ α ∈ terms.filter (fun α => isHigh ((T α).phase U₀)), evalProdTerm (T α) (bits n m)‖
                      ≤ ∑ α ∈ terms.filter (fun α => isHigh ((T α).phase U₀)), ‖(T α).coeff‖ := by
                        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun α _ => ?_)
                        unfold evalProdTerm; rw [norm_mul, norm_prod]; simp [norm_phaseVal]
                    _ ≤ Real.exp ((massBudget Mbox pos_t : ℝ) * B) :=
                        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                          (fun _ _ _ => norm_nonneg _)) hspec.1
                have hE_hi_bound :
                    ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                        ((weightDn m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n‖ ≤
                      Real.exp (-B) / ((Ttot : ℝ) + 1) := by
                  apply hodd_from_samp stage pos_t hpos_t_lt E_hi hE_hi_norm
                  intro z hz_st
                  have hz : z ∈ cells n (eCol ⟨k, by omega⟩) := by
                    simpa [stage, Nat.sub_add_cancel hk1] using hz_st
                  set terms := Classical.choose (hE_t_rep z hz)
                  set T := Classical.choose (Classical.choose_spec (hE_t_rep z hz))
                  have hspec := Classical.choose_spec (Classical.choose_spec (hE_t_rep z hz))
                  let otherV : Finset (Finset (Fin b)) :=
                    (Finset.univ.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ k)).erase U₀
                  let eOther := otherV.equivFin
                  refine ⟨terms.filter (fun α => isHigh ((T α).phase U₀)),
                    fun α => (T α).coeff,
                    fun α => mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀),
                    fun _ => otherV.card,
                    fun α q => mkBlockTable lo hi (eOther.symm q).val hblk_basic hpart ((T α).phase (eOther.symm q).val),
                    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      (fun _ _ _ => norm_nonneg _)) hspec.1, ?_, ?_⟩
                  · intro α hα
                    have hα_mem : α ∈ terms := (Finset.mem_filter.mp hα).1
                    have hα_hi : isHigh ((T α).phase U₀) := (Finset.mem_filter.mp hα).2
                    have hTval := (hspec.2.1 α hα_mem).1
                    have hTdeg := (hspec.2.1 α hα_mem).2.1
                    refine ⟨by show 1 ≤ U₀.card; omega,
                      blockTableValid_mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)
                        (by rw [hU₀_card]; exact le_trans (by omega) (le_max_left d 2)), ?_, ?_, ?_, ?_⟩
                    · have hcard : 1 + otherV.card ≤ 2 ^ b := by
                        have hsub : insert U₀ otherV ⊆ (Finset.univ : Finset (Fin b)).powerset :=
                          Finset.subset_iff.mpr fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)
                        have := Finset.card_le_card hsub
                        have hne : U₀ ∉ otherV := by simp [otherV]
                        rw [Finset.card_insert_eq_ite, if_neg hne,
                          Finset.card_powerset, Finset.card_fin] at this
                        omega
                      have h2b : 2 ^ b ≤ samplerS W_samp A_gap d / 2 := by
                        unfold samplerS; rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
                        exact Nat.pow_le_pow_right (by norm_num) hb_le
                      exact le_trans hcard h2b
                    · intro r; set eU := U₀.orderIsoOfFin rfl
                      exact hkappa_of_interior stage (eU r).val (hU₀_iblk (eU r).val (eU r).property)
                    · intro q; set Vq := (eOther.symm q).val
                      have hVq_mem : Vq ∈ otherV := (eOther.symm q).property
                      refine ⟨blockTableValid_mkBlockTable lo hi Vq hblk_basic hpart ((T α).phase Vq)
                        (by have := (Finset.mem_filter.mp (Finset.mem_erase.mp hVq_mem).2).2.2; exact le_trans (by omega) (le_max_left d 2)), ?_⟩
                      have hVq_ne : Vq ≠ U₀ := (Finset.mem_erase.mp hVq_mem).1
                      have hVq_card : Vq.card ≤ k := (Finset.mem_filter.mp (Finset.mem_erase.mp hVq_mem).2).2.2
                      have hnot_sub : ¬ (U₀ ⊆ Vq) := fun hsub =>
                        hVq_ne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
                      obtain ⟨r_blk, hrU, hrVq⟩ := Finset.not_subset.mp hnot_sub
                      set eU := U₀.orderIsoOfFin rfl
                      refine ⟨eU.symm ⟨r_blk, hrU⟩, fun r' heq => ?_⟩
                      have h1 : ((U₀.orderIsoOfFin rfl) (eU.symm ⟨r_blk, hrU⟩)).val = r_blk := by simp [eU]
                      dsimp only [mkBlockTable] at heq; rw [h1] at heq; exact hrVq (heq ▸ (Vq.orderIsoOfFin rfl r').property)
                    · intro s_ord hs_ord
                      set smax := samplerS W_samp A_gap d + 2 * max d 2
                      have hsmax2 : 2 ≤ smax := by omega
                      have hM_le_Mbox : ((K_box (Nat.pair j (Nat.pair U₀.card smax)) : ℝ) + 1) ≤ (Mbox : ℝ) := by
                        have hnat : K_box (Nat.pair j (Nat.pair U₀.card smax)) + 1 ≤ Mbox := by
                          unfold Mbox boxScaleBound
                          refine le_trans ?_ (le_max_left _ _)
                          refine le_trans ?_ (le_max_left _ _)
                          have hfold_mem : ∀ (s : Finset ℕ) (f : ℕ → ℕ) (a : ℕ), a ∈ s →
                              f a ≤ s.fold max 1 f := by
                            intro s f a ha
                            induction s using Finset.induction_on with
                            | empty => exact absurd ha (Finset.notMem_empty _)
                            | insert x s hx ih =>
                              rw [Finset.fold_insert hx]
                              rcases Finset.mem_insert.mp ha with rfl | ha'
                              · exact le_max_left _ _
                              · exact le_max_of_le_right (ih ha')
                          exact le_trans
                            (hfold_mem (range (d + 1)) (fun t => K_box (Nat.pair j (Nat.pair t smax)) + 1)
                              U₀.card (Finset.mem_range.mpr (by omega)))
                            (hfold_mem (range (d + 1))
                              (fun jj => (range (d + 1)).fold max 1 (fun t => K_box (Nat.pair jj (Nat.pair t smax)) + 1))
                              j (Finset.mem_range.mpr (by omega)))
                        exact_mod_cast hnat
                      set eU := U₀.orderIsoOfFin rfl
                      set idxU := fun r : Fin U₀.card => (eU r).val
                      have hidxU_inj : Function.Injective idxU := fun r₁ r₂ h => eU.injective (Subtype.ext h)
                      set mU := fun r : Fin U₀.card => hi (idxU r) - lo (idxU r)
                      have hmU_pos : ∀ r, 1 ≤ mU r := fun r => by
                        dsimp only [mU]
                        have := (hU₀_iblk (idxU r) (eU r).property).1; omega
                      set P_emb : Phase (totalLen mU) :=
                        fun y => (T α).phase U₀ (embedBlockTupleLin lo hi idxU hidxU_inj hblk_basic hpart y)
                      have hP_emb_deg : degreeLE j P_emb := by
                        simpa using degreeLE_affine (embedBlockTupleLin lo hi idxU hidxU_inj hblk_basic hpart) 0 hTdeg
                      have hbox := hbox_spec j U₀.card smax hj2 (by omega) (by omega) hsmax2
                        mU s_ord hmU_pos hs_ord P_emb hP_emb_deg
                      have hanch : anchoredPhase mU P_emb = P_emb :=
                        anchoredPhase_embed_eq_self lo hi U₀ hblk_basic hpart ((T α).phase U₀) (hTval.2.2.1 U₀)
                      have hLcost : Lcost j P_emb = Lcost j ((T α).phase U₀) :=
                        Lcost_embed_eq hj2 hmass lo hi U₀ hblk_basic hpart ((T α).phase U₀) hTdeg (fun x => (hTval.2.1 U₀ x).symm)
                      rw [hanch, hLcost] at hbox
                      have hbox_le : ((K_box (Nat.pair j (Nat.pair U₀.card smax)) : ℝ) + 1) *
                            Real.exp (-(Lcost j ((T α).phase U₀) /
                              ((K_box (Nat.pair j (Nat.pair U₀.card smax)) : ℝ) + 1))) ≤
                          (Mbox : ℝ) * Real.exp (-((K_t : ℝ) * B / (Mbox : ℝ))) := by
                        have hLnonneg : 0 ≤ Lcost j ((T α).phase U₀) := by
                          have : 0 ≤ (K_t : ℝ) * B := by positivity
                          linarith [hα_hi]
                        have hexp_le : Real.exp (-(Lcost j ((T α).phase U₀) /
                              ((K_box (Nat.pair j (Nat.pair U₀.card smax)) : ℝ) + 1))) ≤
                            Real.exp (-((K_t : ℝ) * B / (Mbox : ℝ))) := by
                          apply Real.exp_le_exp.mpr
                          have h1 := div_le_div_of_nonneg_right (le_of_lt hα_hi) (by positivity : (0 : ℝ) ≤ (Mbox : ℝ))
                          have h2 := div_le_div_of_nonneg_left hLnonneg (by positivity) hM_le_Mbox
                          linarith
                        exact mul_le_mul hM_le_Mbox hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
                      have hbox_le1 : cartesianBoxNorm mU s_ord (mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)).val ≤ 1 := by
                        unfold cartesianBoxNorm mkBlockTable; dsimp only
                        have hnorm_sum : ‖∑ x : ∀ b, ZMod (2 ^ mU b), ∑ h : ∀ b, Fin (s_ord b) → ZMod (2 ^ mU b),
                            ∏ ω : ∀ b, Fin (s_ord b) → Bool,
                              conjBy (∑ b, (Finset.univ.filter fun l : Fin (s_ord b) => ω b l = true).card)
                                (phaseVal ((T α).phase U₀) (embedBlockTupleLin lo hi idxU hidxU_inj hblk_basic hpart
                                  (concatCyclic mU (fun b => x b + ∑ l, if ω b l then h b l else 0))))‖ ≤
                            (2 : ℝ) ^ (∑ b : Fin U₀.card, mU b * (s_ord b + 1)) := by
                          calc ‖∑ x, ∑ h, ∏ ω, _‖
                              ≤ ∑ x : ∀ b, ZMod (2 ^ mU b), ∑ h : ∀ b, Fin (s_ord b) → ZMod (2 ^ mU b),
                                  ‖∏ ω : ∀ b, Fin (s_ord b) → Bool, _‖ :=
                                le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
                            _ ≤ ∑ _x : ∀ b, ZMod (2 ^ mU b), ∑ _h : ∀ b, Fin (s_ord b) → ZMod (2 ^ mU b), (1 : ℝ) := by
                                refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
                                rw [norm_prod]
                                exact le_of_eq (Finset.prod_eq_one fun _ _ => by unfold conjBy; split_ifs <;> simp [norm_phaseVal])
                            _ = (2 : ℝ) ^ (∑ b : Fin U₀.card, mU b * (s_ord b + 1)) := by
                                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                                  Fintype.card_pi, Fintype.card_fun, Fintype.card_fin,
                                  ZMod.card, Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat, Finset.prod_const]
                                change (∏ x : Fin U₀.card, (2 : ℝ) ^ mU x) *
                                    ∏ x : Fin U₀.card, ((2 : ℝ) ^ mU x) ^ s_ord x =
                                  (2 : ℝ) ^ (∑ b : Fin U₀.card, mU b * (s_ord b + 1))
                                rw [← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
                                refine Finset.prod_congr rfl fun b _ => ?_
                                rw [← pow_mul, ← pow_add]; congr 1; ring
                        have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (∑ b : Fin U₀.card, mU b * (s_ord b + 1)) := by positivity
                        rw [norm_div, norm_pow, Complex.norm_ofNat]
                        exact Real.rpow_le_one (div_nonneg (norm_nonneg _) (le_of_lt hden_pos))
                          ((div_le_one hden_pos).mpr hnorm_sum) (by positivity)
                      exact le_min hbox_le1 (le_trans hbox hbox_le)
                  · intro m hm hodd hlab
                    have hm' : m < 2 ^ n := Finset.mem_range.mp hm
                    have hlab' : label n (eCol ⟨k, by omega⟩) m = z := by
                      simpa [stage, Nat.sub_add_cancel hk1] using hlab
                    dsimp only [E_hi]; rw [dif_pos ⟨hm', hodd⟩, hlab', dif_pos hz]
                    refine Finset.sum_congr rfl fun α hα => ?_
                    have hTval := (hspec.2.1 α (Finset.mem_filter.mp hα).1).1
                    unfold evalProdTerm
                    rw [evalBlockTable_mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀) (fun x => (hTval.2.1 U₀ x).symm) m]
                    have hprod_other : (∏ q : Fin otherV.card,
                        evalBlockTable (mkBlockTable lo hi (eOther.symm q).val hblk_basic hpart
                          ((T α).phase (eOther.symm q).val)) m) =
                        ∏ V ∈ otherV, phaseVal ((T α).phase V) (bits n m) := by
                      have h1 : ∀ q : Fin otherV.card,
                          evalBlockTable (mkBlockTable lo hi (eOther.symm q).val hblk_basic hpart
                            ((T α).phase (eOther.symm q).val)) m =
                          phaseVal ((T α).phase (eOther.symm q).val) (bits n m) := fun q =>
                        evalBlockTable_mkBlockTable lo hi _ hblk_basic hpart _ (fun x => (hTval.2.1 _ x).symm) m
                      simp_rw [h1]; rw [← Finset.prod_attach otherV]
                      exact Fintype.prod_equiv eOther.symm _ _ (fun _ => rfl)
                    rw [hprod_other, mul_assoc]; congr 1
                    have hU₀_in : U₀ ∈ Finset.univ.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ k) := by
                      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
                      exact ⟨by rw [hU₀_card]; exact hk1, by rw [hU₀_card]⟩
                    dsimp only [otherV]
                    change (∏ V, phaseVal ((T α).phase V) (bits n m)) = _
                    rw [Finset.mul_prod_erase (Finset.univ.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ k))
                      (fun V => phaseVal ((T α).phase V) (bits n m)) hU₀_in]
                    symm; refine Finset.prod_subset (Finset.subset_univ _) fun V _ hVnot => ?_
                    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hVnot
                    by_cases hV0 : V.card = 0
                    · have hph0 := hTval.2.2.2 ∅ (by simp) (bits n m)
                      rw [Finset.card_eq_zero.mp hV0]; unfold phaseVal; rw [hph0]; simp
                    · have hph0 := hTval.2.2.2 V (Or.inr (by omega)) (bits n m)
                      unfold phaseVal; rw [hph0]; simp
                refine ⟨pos_t + 1, E_lo, by omega, ?_, ?_⟩
                · have hsplit_err :
                      (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                        ((weightDn m : ℝ) : ℂ) * (f_orig m - E_lo m)) / (2 : ℂ) ^ n =
                      (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                        ((weightDn m : ℝ) : ℂ) * (f_orig m - E_t m)) / (2 : ℂ) ^ n +
                      (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                        ((weightDn m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n := by
                    rw [← add_div, ← Finset.sum_add_distrib]
                    congr 1; refine Finset.sum_congr rfl fun m _ => ?_; dsimp only [E_lo]; ring
                  rw [hsplit_err]
                  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
                    _ ≤ (pos_t : ℝ) * (Real.exp (-B) / ((Ttot : ℝ) + 1)) +
                          Real.exp (-B) / ((Ttot : ℝ) + 1) := add_le_add hE_t_err hE_hi_bound
                    _ = ((pos_t + 1 : ℕ) : ℝ) * (Real.exp (-B) / ((Ttot : ℝ) + 1)) := by push_cast; ring
                · intro z hz
                  set terms := Classical.choose (hE_t_rep z hz)
                  set T := Classical.choose (Classical.choose_spec (hE_t_rep z hz))
                  have hspec := Classical.choose_spec (Classical.choose_spec (hE_t_rep z hz))
                  let lowTerms := terms.filter (fun α => ¬ isHigh ((T α).phase U₀))
                  have hexp_α : ∀ α ∈ lowTerms,
                      ∃ (ι_α : Finset ℕ) (c_α : ℕ → ℂ) (A_α : ℕ → Phase n),
                        (∀ β ∈ ι_α, degreeLE (j - 1) (A_α β)) ∧
                        (∀ x, phaseVal ((T α).phase U₀) x = ∑ β ∈ ι_α, c_α β * phaseVal (A_α β) x) ∧
                        (∑ β ∈ ι_α, ‖c_α β‖ ≤ Real.exp ((K_t : ℝ) * B)) := by
                    intro α hα
                    have hα_mem := (Finset.mem_filter.mp hα).1
                    have hα_lo : Lcost j ((T α).phase U₀) ≤ (K_t : ℝ) * B :=
                      not_lt.mp (Finset.mem_filter.mp hα).2
                    obtain ⟨ι_α, c_α, A_α, hdegA, hsumA, hmassA⟩ :=
                      (hmass.1 n j hj2 ((T α).phase U₀) (hspec.2.1 α hα_mem).2.1).2
                    exact ⟨ι_α, c_α, A_α, hdegA, hsumA, hmassA.symm ▸ Real.exp_le_exp.mpr hα_lo⟩
                  let expI (α : ℕ) : Finset ℕ :=
                    if hα : α ∈ lowTerms then Classical.choose (hexp_α α hα) else ∅
                  let expC (α : ℕ) : ℕ → ℂ :=
                    if hα : α ∈ lowTerms then Classical.choose (Classical.choose_spec (hexp_α α hα)) else fun _ => 0
                  let expA (α : ℕ) : ℕ → Phase n :=
                    if hα : α ∈ lowTerms then Classical.choose (Classical.choose_spec (Classical.choose_spec (hexp_α α hα)))
                    else fun _ _ => 0
                  let A_supp (α β : ℕ) : Phase n := fun x => expA α β (keepBlockSet lo hi U₀ x)
                  let newTerms : Finset ℕ :=
                    lowTerms.biUnion (fun α => (expI α).image (fun β => Nat.pair α β))
                  let newT : ℕ → ProdTerm n b := fun p =>
                    let α := (Nat.unpair p).1
                    let β := (Nat.unpair p).2
                    if α ∈ lowTerms then
                      { coeff := (T α).coeff * expC α β * phaseVal (blockComp lo hi ∅ (A_supp α β)) 0
                        phase := fun V =>
                          if V = U₀ then blockComp lo hi U₀ (A_supp α β)
                          else if V ⊂ U₀ ∧ 1 ≤ V.card then (T α).phase V + blockComp lo hi V (A_supp α β)
                          else (T α).phase V }
                    else ⟨0, fun _ => 0⟩
                  refine ⟨newTerms, newT, ?_, ?_, ?_⟩
                  · have hsum_le : ∑ p ∈ newTerms, ‖(newT p).coeff‖ ≤
                        ∑ α ∈ lowTerms, ‖(T α).coeff‖ * Real.exp ((K_t : ℝ) * B) := by
                      calc ∑ p ∈ newTerms, ‖(newT p).coeff‖
                          = ∑ α ∈ lowTerms, ∑ p ∈ (expI α).image (fun β => Nat.pair α β),
                              ‖(newT p).coeff‖ := by
                            refine Finset.sum_biUnion fun α₁ hα₁ α₂ hα₂ hne => ?_
                            rw [Function.onFun, Finset.disjoint_left]
                            intro p hp1 hp2
                            rcases Finset.mem_image.mp hp1 with ⟨β₁, _, rfl⟩
                            rcases Finset.mem_image.mp hp2 with ⟨β₂, _, heq⟩
                            exact hne (by simpa [Nat.unpair_pair] using congr_arg (fun q => (Nat.unpair q).1) heq.symm)
                        _ = ∑ α ∈ lowTerms, ∑ β ∈ expI α, ‖(newT (Nat.pair α β)).coeff‖ := by
                            refine Finset.sum_congr rfl fun α _ => Finset.sum_image fun β₁ _ β₂ _ heq => ?_
                            simpa [Nat.unpair_pair] using congr_arg (fun q => (Nat.unpair q).2) heq
                        _ ≤ ∑ α ∈ lowTerms, ‖(T α).coeff‖ * Real.exp ((K_t : ℝ) * B) := by
                            refine Finset.sum_le_sum fun α hα => ?_
                            have hexpI_eq : expI α = Classical.choose (hexp_α α hα) := dif_pos hα
                            have hexpC_eq : expC α = Classical.choose (Classical.choose_spec (hexp_α α hα)) := dif_pos hα
                            have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hexp_α α hα)))
                            have hrew : ∑ β ∈ expI α, ‖(newT (Nat.pair α β)).coeff‖ =
                                ‖(T α).coeff‖ * ∑ β ∈ expI α, ‖expC α β‖ := by
                              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ => ?_
                              dsimp only [newT]; rw [Nat.unpair_pair]; dsimp only
                              rw [if_pos hα, norm_mul, norm_mul, norm_phaseVal, mul_one]
                            rw [hrew, hexpI_eq, hexpC_eq]; exact mul_le_mul_of_nonneg_left hsp.2.2 (norm_nonneg _)
                    calc ∑ p ∈ newTerms, ‖(newT p).coeff‖
                        ≤ (∑ α ∈ lowTerms, ‖(T α).coeff‖) * Real.exp ((K_t : ℝ) * B) := by
                          rw [Finset.sum_mul]; exact hsum_le
                      _ ≤ Real.exp ((massBudget Mbox pos_t : ℝ) * B) * Real.exp ((K_t : ℝ) * B) :=
                          mul_le_mul_of_nonneg_right
                            (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                              (fun _ _ _ => norm_nonneg _)) hspec.1) (le_of_lt (Real.exp_pos _))
                      _ = Real.exp ((massBudget Mbox (pos_t + 1) : ℝ) * B) := by
                          rw [← Real.exp_add]; congr 1
                          have : massBudget Mbox (pos_t + 1) = massBudget Mbox pos_t + K_t := rfl
                          rw [this]; push_cast; ring
                  · intro p hp
                    rcases Finset.mem_biUnion.mp hp with ⟨α, hα, hpα⟩
                    rcases Finset.mem_image.mp hpα with ⟨β, hβ, rfl⟩
                    have hα_mem := (Finset.mem_filter.mp hα).1
                    have hTval := (hspec.2.1 α hα_mem).1
                    have hexpI_eq : expI α = Classical.choose (hexp_α α hα) := dif_pos hα
                    have hexpA_eq : expA α = Classical.choose (Classical.choose_spec (Classical.choose_spec (hexp_α α hα))) := dif_pos hα
                    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hexp_α α hα)))
                    have hβ' : β ∈ Classical.choose (hexp_α α hα) := by rwa [← hexpI_eq]
                    have hA_deg : degreeLE (j - 1) (A_supp α β) := by
                      have h1 : degreeLE (j - 1) (fun x => expA α β (keepBlockSet lo hi U₀ x)) := by
                        rw [hexpA_eq]
                        simpa [keepBlockSetLin] using degreeLE_affine (keepBlockSetLin lo hi U₀) 0 (hsp.1 β hβ')
                      exact h1
                    have hA_deg_d : degreeLE d (A_supp α β) := degreeLE_le (by omega) hA_deg
                    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
                    · intro V; dsimp only [newT]; rw [Nat.unpair_pair]; dsimp only; rw [if_pos hα]; dsimp only
                      by_cases hV1 : V = U₀
                      · rw [if_pos hV1]
                        exact blockComp_degreeLE lo hi U₀ hA_deg_d
                      · by_cases hV2 : V ⊂ U₀ ∧ 1 ≤ V.card
                        · rw [if_neg hV1, if_pos hV2]
                          exact degreeLE_add (hTval.1 V) (blockComp_degreeLE lo hi V hA_deg_d)
                        · rw [if_neg hV1, if_neg hV2]; exact hTval.1 V
                    · intro V x; dsimp only [newT]; rw [Nat.unpair_pair]; dsimp only; rw [if_pos hα]; dsimp only
                      have hbc_supp : ∀ (W : Finset (Fin b)),
                          blockComp lo hi W (A_supp α β) (keepBlockSet lo hi W x) = blockComp lo hi W (A_supp α β) x := by
                        intro W; unfold blockComp
                        refine Finset.sum_congr rfl fun W' hW' => ?_
                        have hsub := Finset.mem_powerset.mp hW'
                        have hkk : keepBlockSet lo hi W' (keepBlockSet lo hi W x) = keepBlockSet lo hi W' x := by
                          ext i; simp only [keepBlockSet]
                          by_cases h1 : ∃ r ∈ W', lo r ≤ i.val ∧ i.val < hi r
                          · obtain ⟨r, hr, h1, h2⟩ := h1
                            simp [show ∃ r ∈ W', lo r ≤ i.val ∧ i.val < hi r from ⟨r, hr, h1, h2⟩,
                                  show ∃ r ∈ W, lo r ≤ i.val ∧ i.val < hi r from ⟨r, hsub hr, h1, h2⟩]
                          · simp [h1]
                        simp [hkk]
                      by_cases hV1 : V = U₀
                      · rw [if_pos hV1, hV1]; exact (hbc_supp U₀).symm
                      · by_cases hV2 : V ⊂ U₀ ∧ 1 ≤ V.card
                        · rw [if_neg hV1, if_pos hV2]
                          simp only [Pi.add_apply]
                          rw [← hTval.2.1 V x, hbc_supp V]
                        · rw [if_neg hV1, if_neg hV2]; exact hTval.2.1 V x
                    · intro V r hrV x hx0; dsimp only [newT]; rw [Nat.unpair_pair]; dsimp only; rw [if_pos hα]; dsimp only
                      by_cases hV1 : V = U₀
                      · subst hV1; rw [if_pos rfl]
                        exact blockComp_vanish_zero_block lo hi V (A_supp α β) x r hrV hx0
                      · by_cases hV2 : V ⊂ U₀ ∧ 1 ≤ V.card
                        · rw [if_neg hV1, if_pos hV2]
                          simp only [Pi.add_apply]
                          rw [hTval.2.2.1 V r hrV x hx0,
                            blockComp_vanish_zero_block lo hi V (A_supp α β) x r hrV hx0, add_zero]
                        · rw [if_neg hV1, if_neg hV2]; exact hTval.2.2.1 V r hrV x hx0
                    · intro V hV; dsimp only [newT]; rw [Nat.unpair_pair]; dsimp only; rw [if_pos hα]; dsimp only
                      have hne : V ≠ U₀ := by
                        intro heq
                        rcases hV with h0 | hgt
                        · rw [h0] at heq; rw [← heq] at hU₀_card; simp at hU₀_card; omega
                        · rw [heq, hU₀_card] at hgt; omega
                      have hnotss : ¬ (V ⊂ U₀ ∧ 1 ≤ V.card) := by
                        rintro ⟨hss, h1⟩; rcases hV with h0 | hgt
                        · rw [h0] at h1; simp at h1
                        · have := Finset.card_lt_card hss; omega
                      rw [if_neg hne, if_neg hnotss]; exact hTval.2.2.2 V hV
                    · dsimp only [newT]; rw [Nat.unpair_pair]; dsimp only; rw [if_pos hα]; dsimp only; rw [if_pos rfl]
                      have hdt : d - (t + 1) = j - 1 := by dsimp only [j]; omega
                      rw [hdt]
                      exact blockComp_degreeLE lo hi U₀ hA_deg
                    · intro U hU
                      have hUne : U ≠ U₀ := fun heq => hU₀_not (heq ▸ hU)
                      have hUcard : U.card = k := (Finset.mem_filter.mp (hmem_intK U (List.mem_cons_of_mem _ hU))).2.1
                      have hUnotss : ¬ (U ⊂ U₀ ∧ 1 ≤ U.card) := by
                        rintro ⟨hss, _⟩; have := Finset.card_lt_card hss; omega
                      have hphase_eq : (newT (Nat.pair α β)).phase U = (T α).phase U := by
                        dsimp only [newT]; rw [Nat.unpair_pair]; dsimp only
                        rw [if_pos hα]; dsimp only; rw [if_neg hUne, if_neg hUnotss]
                      rw [hphase_eq]; exact (hspec.2.1 α hα_mem).2.2 U hU
                  · intro m hm hodd hlab
                    have hm' : m < 2 ^ n := Finset.mem_range.mp hm
                    have hEt := hspec.2.2 m hm hodd hlab
                    have hEhi : E_hi m = ∑ α ∈ terms.filter (fun α => isHigh ((T α).phase U₀)),
                        evalProdTerm (T α) (bits n m) := by
                      dsimp only [E_hi]; rw [dif_pos ⟨hm', hodd⟩, hlab, dif_pos hz]
                    have hElo_eq : E_lo m = ∑ α ∈ lowTerms, evalProdTerm (T α) (bits n m) := by
                      dsimp only [E_lo]; rw [hEt, hEhi, sub_eq_iff_eq_add]
                      exact (Finset.sum_filter_add_sum_filter_not terms (fun α => isHigh ((T α).phase U₀)) _).symm.trans
                        (add_comm _ _)
                    rw [hElo_eq]
                    have hbiU : ∑ p ∈ newTerms, evalProdTerm (newT p) (bits n m) =
                        ∑ α ∈ lowTerms, ∑ β ∈ expI α, evalProdTerm (newT (Nat.pair α β)) (bits n m) := by
                      rw [Finset.sum_biUnion]
                      · refine Finset.sum_congr rfl fun α _ => Finset.sum_image fun β₁ _ β₂ _ heq => ?_
                        simpa [Nat.unpair_pair] using congr_arg (fun q => (Nat.unpair q).2) heq
                      · intro α₁ _ α₂ _ hne
                        rw [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2
                        rcases Finset.mem_image.mp hp1 with ⟨β₁, _, rfl⟩
                        rcases Finset.mem_image.mp hp2 with ⟨β₂, _, heq⟩
                        exact hne (by simpa [Nat.unpair_pair] using congr_arg (fun q => (Nat.unpair q).1) heq.symm)
                    rw [hbiU]; refine Finset.sum_congr rfl fun α hα => ?_
                    have hexpI_eq : expI α = Classical.choose (hexp_α α hα) := dif_pos hα
                    have hexpC_eq : expC α = Classical.choose (Classical.choose_spec (hexp_α α hα)) := dif_pos hα
                    have hexpA_eq : expA α = Classical.choose (Classical.choose_spec (Classical.choose_spec (hexp_α α hα))) := dif_pos hα
                    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hexp_α α hα)))
                    have hTval := (hspec.2.1 α (Finset.mem_filter.mp hα).1).1
                    have hfactor : ∀ β ∈ expI α,
                        evalProdTerm (newT (Nat.pair α β)) (bits n m) =
                        (T α).coeff * expC α β * phaseVal (expA α β) (keepBlockSet lo hi U₀ (bits n m)) *
                          ∏ V ∈ Finset.univ.erase U₀, phaseVal ((T α).phase V) (bits n m) := by
                      intro β _
                      unfold evalProdTerm; dsimp only [newT]; rw [Nat.unpair_pair]; dsimp only
                      rw [if_pos hα]; dsimp only; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ U₀), if_pos rfl]
                      let subU := (Finset.univ.erase U₀).filter (fun V => V ⊂ U₀ ∧ 1 ≤ V.card)
                      let restU := (Finset.univ.erase U₀).filter (fun V => ¬ (V ⊂ U₀ ∧ 1 ≤ V.card))
                      have hprod_split :
                          (∏ V ∈ Finset.univ.erase U₀,
                            phaseVal (if V = U₀ then blockComp lo hi U₀ (A_supp α β)
                              else if V ⊂ U₀ ∧ 1 ≤ V.card then (T α).phase V + blockComp lo hi V (A_supp α β)
                              else (T α).phase V) (bits n m)) =
                          (∏ V ∈ subU, phaseVal (blockComp lo hi V (A_supp α β)) (bits n m)) *
                          (∏ V ∈ Finset.univ.erase U₀, phaseVal ((T α).phase V) (bits n m)) := by
                        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase U₀) (fun V => V ⊂ U₀ ∧ 1 ≤ V.card)]
                        have hsub_eq : (∏ V ∈ subU,
                            phaseVal (if V = U₀ then blockComp lo hi U₀ (A_supp α β)
                              else if V ⊂ U₀ ∧ 1 ≤ V.card then (T α).phase V + blockComp lo hi V (A_supp α β)
                              else (T α).phase V) (bits n m)) =
                            (∏ V ∈ subU, phaseVal (blockComp lo hi V (A_supp α β)) (bits n m)) *
                            (∏ V ∈ subU, phaseVal ((T α).phase V) (bits n m)) := by
                          rw [← Finset.prod_mul_distrib]
                          refine Finset.prod_congr rfl fun V hV => ?_
                          have hVne : V ≠ U₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hV).1).1
                          rw [if_neg hVne, if_pos (Finset.mem_filter.mp hV).2]
                          unfold phaseVal; simp only [Pi.add_apply, AddCircle.toCircle_add, Circle.coe_mul, mul_comm]
                        have hrest_eq : (∏ V ∈ restU,
                            phaseVal (if V = U₀ then blockComp lo hi U₀ (A_supp α β)
                              else if V ⊂ U₀ ∧ 1 ≤ V.card then (T α).phase V + blockComp lo hi V (A_supp α β)
                              else (T α).phase V) (bits n m)) =
                            (∏ V ∈ restU, phaseVal ((T α).phase V) (bits n m)) := by
                          refine Finset.prod_congr rfl fun V hV => ?_
                          rw [if_neg (Finset.mem_erase.mp (Finset.mem_filter.mp hV).1).1,
                              if_neg (Finset.mem_filter.mp hV).2]
                        rw [hsub_eq, hrest_eq, mul_assoc]; congr 1
                        exact Finset.prod_filter_mul_prod_filter_not _ _ _
                      rw [hprod_split]
                      have hbc_all : phaseVal (blockComp lo hi ∅ (A_supp α β)) 0 *
                          (phaseVal (blockComp lo hi U₀ (A_supp α β)) (bits n m) *
                            ∏ V ∈ subU, phaseVal (blockComp lo hi V (A_supp α β)) (bits n m)) =
                          phaseVal (A_supp α β) (bits n m) := by
                        have hsumA := blockComp_sum lo hi hpart (A_supp α β) (bits n m)
                        have hkk0 : ∀ w : Word n, keepBlockSet lo hi ∅ w = 0 := fun w => by ext i; unfold keepBlockSet; simp
                        have h0_eq : blockComp lo hi ∅ (A_supp α β) 0 = blockComp lo hi ∅ (A_supp α β) (bits n m) := by
                          unfold blockComp; simp [hkk0]
                        have h0_eq' : phaseVal (blockComp lo hi ∅ (A_supp α β)) 0 =
                            phaseVal (blockComp lo hi ∅ (A_supp α β)) (bits n m) :=
                          congrArg (fun a => (AddCircle.toCircle a : ℂ)) h0_eq
                        rw [h0_eq']
                        have hprod_phase : ∀ (F : Finset (Finset (Fin b))) (f : Finset (Fin b) → Phase n),
                            ∏ V ∈ F, phaseVal (f V) (bits n m) = phaseVal (∑ V ∈ F, f V) (bits n m) := by
                          intro F f
                          induction F using Finset.induction_on with
                          | empty => simp [phaseVal]
                          | insert a F ha ih =>
                            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
                            unfold phaseVal; simp only [Pi.add_apply, AddCircle.toCircle_add, Circle.coe_mul]
                        have hvan_outside : ∀ V : Finset (Fin b), ¬ (V ⊆ U₀) →
                            blockComp lo hi V (A_supp α β) (bits n m) = 0 := by
                          intro V hVnot
                          obtain ⟨r, hrV, hrU⟩ := Finset.not_subset.mp hVnot
                          let F0 := V.powerset.filter (fun W => r ∉ W)
                          let F1 := V.powerset.filter (fun W => r ∈ W)
                          have hunion : V.powerset = F0 ∪ F1 := by
                            ext W; simp only [F0, F1, Finset.mem_union, Finset.mem_filter]
                            constructor
                            · intro h; by_cases hrW : r ∈ W; exact Or.inr ⟨h, hrW⟩; exact Or.inl ⟨h, hrW⟩
                            · rintro (h | h) <;> exact h.1
                          have hdisj : Disjoint F0 F1 := by
                            rw [Finset.disjoint_left]; intro W h0 h1
                            exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
                          unfold blockComp; rw [hunion, Finset.sum_union hdisj]
                          have hbij : ∑ W ∈ F1, ((-1 : ℤ) ^ (V.card - W.card)) • (A_supp α β) (keepBlockSet lo hi W (bits n m)) =
                              ∑ W ∈ F0, ((-1 : ℤ) ^ (V.card - (insert r W).card)) • (A_supp α β) (keepBlockSet lo hi (insert r W) (bits n m)) := by
                            refine Finset.sum_bij (fun W _ => W.erase r) ?_ ?_ ?_ ?_
                            · intro W hW; simp only [F0, F1, Finset.mem_filter, Finset.mem_powerset] at hW ⊢
                              exact ⟨Finset.Subset.trans (Finset.erase_subset _ _) hW.1, Finset.notMem_erase _ _⟩
                            · intro W₁ hW₁ W₂ hW₂ heq
                              rw [← Finset.insert_erase (Finset.mem_filter.mp hW₁).2,
                                  ← Finset.insert_erase (Finset.mem_filter.mp hW₂).2, heq]
                            · intro W hW; simp only [F0, F1, Finset.mem_filter, Finset.mem_powerset] at hW ⊢
                              exact ⟨insert r W, ⟨Finset.insert_subset hrV hW.1, Finset.mem_insert_self _ _⟩,
                                Finset.erase_insert hW.2⟩
                            · intro W hW; rw [Finset.insert_erase (Finset.mem_filter.mp hW).2]
                          rw [hbij, ← Finset.sum_add_distrib]
                          refine Finset.sum_eq_zero fun W hW => ?_
                          have hrW := (Finset.mem_filter.mp hW).2
                          have hWV := Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1
                          have hA_eq : A_supp α β (keepBlockSet lo hi (insert r W) (bits n m)) =
                              A_supp α β (keepBlockSet lo hi W (bits n m)) := by
                            dsimp only [A_supp]; congr 1; ext i; unfold keepBlockSet
                            by_cases hU : ∃ r' ∈ U₀, lo r' ≤ i.val ∧ i.val < hi r'
                            · rw [if_pos hU, if_pos hU]
                              obtain ⟨r', hr'U, hlo', hhi'⟩ := hU
                              have hr'ne : r' ≠ r := fun heq => hrU (heq ▸ hr'U)
                              have hiff : (∃ j ∈ insert r W, lo j ≤ i.val ∧ i.val < hi j) ↔
                                  (∃ j ∈ W, lo j ≤ i.val ∧ i.val < hi j) := by
                                constructor
                                · rintro ⟨j, hj, hlo, hhi⟩
                                  have hjeq : j = r' := (hpart i).unique ⟨hlo, hhi⟩ ⟨hlo', hhi'⟩
                                  rcases Finset.mem_insert.mp hj with rfl | hjW
                                  · exact absurd hjeq.symm hr'ne
                                  · exact ⟨j, hjW, hlo, hhi⟩
                                · rintro ⟨j, hjW, hlo, hhi⟩; exact ⟨j, Finset.mem_insert_of_mem hjW, hlo, hhi⟩
                              by_cases hW' : ∃ j ∈ W, lo j ≤ i.val ∧ i.val < hi j
                              · rw [if_pos (hiff.mpr hW'), if_pos hW']
                              · rw [if_neg (mt hiff.mp hW'), if_neg hW']
                            · rw [if_neg hU, if_neg hU]
                          rw [hA_eq, Finset.card_insert_eq_ite, if_neg hrW]
                          have hlt : W.card < V.card := Finset.card_lt_card
                            (Finset.ssubset_iff_subset_ne.mpr ⟨hWV, fun heq => hrW (heq ▸ hrV)⟩)
                          have hpow : (-1 : ℤ) ^ (V.card - W.card) = -((-1 : ℤ) ^ (V.card - (W.card + 1))) := by
                            rw [show V.card - W.card = (V.card - (W.card + 1)) + 1 by omega, pow_succ]; ring
                          rw [hpow, neg_zsmul, neg_add_cancel]
                        rw [hprod_phase]; unfold phaseVal
                        rw [← Circle.coe_mul, ← AddCircle.toCircle_add, ← Circle.coe_mul, ← AddCircle.toCircle_add]
                        congr 1; congr 1
                        conv_rhs => rw [← hsumA]
                        rw [← Finset.sum_subset (s₁ := insert ∅ (insert U₀ subU)) (Finset.subset_univ _)]
                        · have h0_not : (∅ : Finset (Fin b)) ∉ insert U₀ subU := by
                            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_erase, subU]
                            rintro (h | h)
                            · have := congr_arg Finset.card h; simp [hU₀_card] at this; omega
                            · simp at h
                          rw [Finset.sum_insert h0_not, Finset.sum_insert (by simp [subU]), Finset.sum_apply]
                        · intro V _ hVnot; apply hvan_outside V; intro hVU; apply hVnot
                          by_cases hV0 : V = ∅
                          · simp [hV0]
                          · by_cases hVU' : V = U₀
                            · simp [hVU']
                            · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
                              simp only [subU, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
                              exact ⟨hVU', Finset.ssubset_iff_subset_ne.mpr ⟨hVU, hVU'⟩,
                                Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hV0)⟩
                      calc ((T α).coeff * expC α β * phaseVal (blockComp lo hi ∅ (A_supp α β)) 0) *
                            (phaseVal (blockComp lo hi U₀ (A_supp α β)) (bits n m) *
                              ((∏ V ∈ subU, phaseVal (blockComp lo hi V (A_supp α β)) (bits n m)) *
                               ∏ V ∈ Finset.univ.erase U₀, phaseVal ((T α).phase V) (bits n m)))
                          = (T α).coeff * expC α β *
                              (phaseVal (blockComp lo hi ∅ (A_supp α β)) 0 *
                                (phaseVal (blockComp lo hi U₀ (A_supp α β)) (bits n m) *
                                  ∏ V ∈ subU, phaseVal (blockComp lo hi V (A_supp α β)) (bits n m))) *
                              ∏ V ∈ Finset.univ.erase U₀, phaseVal ((T α).phase V) (bits n m) := by ring
                        _ = (T α).coeff * expC α β * phaseVal (expA α β) (keepBlockSet lo hi U₀ (bits n m)) *
                              ∏ V ∈ Finset.univ.erase U₀, phaseVal ((T α).phase V) (bits n m) := by
                            rw [hbc_all]; rfl
                    rw [Finset.sum_congr rfl hfactor]
                    unfold evalProdTerm; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ U₀)]
                    have hsum_A' : phaseVal ((T α).phase U₀) (bits n m) =
                        ∑ β ∈ expI α, expC α β * phaseVal (expA α β) (keepBlockSet lo hi U₀ (bits n m)) := by
                      unfold phaseVal; rw [hTval.2.1 U₀]
                      rw [hexpI_eq, hexpC_eq, hexpA_eq]; exact hsp.2.1 (keepBlockSet lo hi U₀ (bits n m))
                    rw [hsum_A', Finset.sum_mul, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun β _ => by ring
          obtain ⟨pos_1, E_1, hpos_1_le, hE_1_err, hE_1_rep⟩ := hdeg_desc (d - 1) le_rfl
          have hd_sub : d - (d - 1) = 1 := by omega
          by_cases hk2 : 2 ≤ k
          · refine ⟨pos_1, E_1, by simp only [List.length_cons, Nat.add_mul, one_mul]; omega, hE_1_err, ?_⟩
            intro z hz
            obtain ⟨terms, T, hm_le, hval, hev⟩ := hE_1_rep z hz
            refine ⟨terms, T, hm_le, fun α hα => ⟨(hval α hα).1, fun U hU => ?_⟩, hev⟩
            rcases List.mem_cons.mp hU with hUU | hUrest
            · subst U
              refine ⟨fun _ => ?_, fun hk1' => absurd hk1' (by omega)⟩
              have hdeg1 : degreeLE 1 ((T α).phase U₀) := hd_sub ▸ (hval α hα).2.1
              have hbc : blockComp lo hi U₀ ((T α).phase U₀) = 0 := funext fun w => blockComp_vanish_of_gt_deg lo hi hpart U₀ ((T α).phase U₀) hdeg1 (by omega) w
              have heq_bc : blockComp lo hi U₀ ((T α).phase U₀) = (T α).phase U₀ := by
                ext x; unfold blockComp; rw [Finset.sum_eq_single U₀]
                · simp [(hval α hα).1.2.1 U₀ x]
                · intro W hW hWne
                  obtain ⟨r, hrU, hrW⟩ := Finset.exists_of_ssubset
                    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hW, hWne⟩)
                  have hzero : (T α).phase U₀ (keepBlockSet lo hi W x) = 0 := by
                    apply (hval α hα).1.2.2.1 U₀ r hrU
                    intro i hlo hhi; unfold keepBlockSet; rw [if_neg]
                    rintro ⟨r', hr'W, hlo', hhi'⟩
                    exact hrW ((hpart i).unique ⟨hlo', hhi'⟩ ⟨hlo, hhi⟩ ▸ hr'W)
                  simp [hzero]
                · intro h; exact absurd (Finset.mem_powerset_self U₀) h
              rw [← heq_bc]; exact hbc
            · exact (hval α hα).2.2 U hUrest
          · have hk_eq1 : k = 1 := by omega
            have hpos_1_lt : pos_1 < Ttot := by omega
            let K_w := threshMult Mbox pos_1
            let walshMaskOf (P : Phase n) : Word n :=
              if h : degreeLE 1 P then
                fun i => if ∃ r ∈ U₀, lo r ≤ i.val ∧ i.val < hi r then
                  (Classical.choose (degreeLE_one_eq_const_mul_walsh P h)) i
                else 0
              else 0
            let walshWtOf (P : Phase n) : ℕ :=
              (Finset.univ.filter (fun i : Fin n => walshMaskOf P i ≠ 0)).card
            let isHighW (P : Phase n) : Prop := (K_w : ℝ) * B < (walshWtOf P : ℝ)
            let E_hi : ℕ → ℂ := fun m =>
              if hm : m < 2 ^ n ∧ m % 2 = 1 then
                let z := label n (eCol ⟨k, by omega⟩) m
                if hz : z ∈ cells n (eCol ⟨k, by omega⟩) then
                  let terms := Classical.choose (hE_1_rep z hz)
                  let T := Classical.choose (Classical.choose_spec (hE_1_rep z hz))
                  ∑ α ∈ terms.filter (fun α => isHighW ((T α).phase U₀)),
                    evalProdTerm (T α) (bits n m)
                else 0
              else 0
            let E_lo : ℕ → ℂ := fun m => E_1 m - E_hi m
            have hE_hi_norm : ∀ m ∈ range (2 ^ n), m % 2 = 1 →
                ‖E_hi m‖ ≤ Real.exp ((massBudget Mbox pos_1 : ℝ) * B) := by
              intro m hm hodd
              have hm' : m < 2 ^ n := Finset.mem_range.mp hm
              set z := label n (eCol ⟨k, by omega⟩) m
              have hz : z ∈ cells n (eCol ⟨k, by omega⟩) :=
                Finset.mem_image_of_mem _ hm
              dsimp only [E_hi]; rw [dif_pos ⟨hm', hodd⟩, dif_pos hz]
              set terms := Classical.choose (hE_1_rep z hz)
              set T := Classical.choose (Classical.choose_spec (hE_1_rep z hz))
              have hspec := Classical.choose_spec (Classical.choose_spec (hE_1_rep z hz))
              calc ‖∑ α ∈ terms.filter (fun α => isHighW ((T α).phase U₀)), evalProdTerm (T α) (bits n m)‖
                  ≤ ∑ α ∈ terms.filter (fun α => isHighW ((T α).phase U₀)), ‖(T α).coeff‖ := by
                    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun α _ => ?_)
                    unfold evalProdTerm; rw [norm_mul, norm_prod]; simp [norm_phaseVal]
                _ ≤ Real.exp ((massBudget Mbox pos_1 : ℝ) * B) :=
                    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      (fun _ _ _ => norm_nonneg _)) hspec.1
            have hE_hi_bound :
                ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                    ((weightDn m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n‖ ≤
                  Real.exp (-B) / ((Ttot : ℝ) + 1) := by
              apply hodd_from_samp stage pos_1 hpos_1_lt E_hi hE_hi_norm
              intro z hz_z
              have hk_stage' : (⟨k, by omega⟩ : Fin (d + 1)) = ⟨stage.val + 1, by dsimp only [stage]; omega⟩ :=
                Fin.ext (by dsimp only [stage]; omega)
              have hz : z ∈ cells n (eCol ⟨k, by omega⟩) := by simpa [hk_stage'] using hz_z
              set terms := Classical.choose (hE_1_rep z hz)
              set T := Classical.choose (Classical.choose_spec (hE_1_rep z hz))
              have hspec := Classical.choose_spec (Classical.choose_spec (hE_1_rep z hz))
              let otherV : Finset (Finset (Fin b)) :=
                (Finset.univ.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ k)).erase U₀
              let eOther := otherV.equivFin
              refine ⟨terms.filter (fun α => isHighW ((T α).phase U₀)),
                fun α => (T α).coeff,
                fun α => mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀),
                fun _ => otherV.card,
                fun α q => mkBlockTable lo hi (eOther.symm q).val hblk_basic hpart ((T α).phase (eOther.symm q).val),
                le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => norm_nonneg _)) hspec.1, ?_, ?_⟩
              · intro α hα
                have hα_mem := (Finset.mem_filter.mp hα).1
                have hα_hi : isHighW ((T α).phase U₀) := (Finset.mem_filter.mp hα).2
                have hTval := (hspec.2.1 α hα_mem).1
                have hTdeg1 : degreeLE 1 ((T α).phase U₀) := hd_sub ▸ (hspec.2.1 α hα_mem).2.1
                refine ⟨by show 1 ≤ U₀.card; omega,
                  blockTableValid_mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)
                    (by rw [hU₀_card]; exact le_trans (by omega) (le_max_left d 2)), ?_, ?_, ?_, ?_⟩
                · have hcard : 1 + otherV.card ≤ 2 ^ b := by
                    have hsub : insert U₀ otherV ⊆ (Finset.univ : Finset (Fin b)).powerset :=
                      Finset.subset_iff.mpr fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)
                    have := Finset.card_le_card hsub
                    have hne : U₀ ∉ otherV := by simp [otherV]
                    rw [Finset.card_insert_eq_ite, if_neg hne,
                      Finset.card_powerset, Finset.card_fin] at this
                    omega
                  have h2b : 2 ^ b ≤ samplerS W_samp A_gap d / 2 := by
                    unfold samplerS; rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
                    exact Nat.pow_le_pow_right (by norm_num) hb_le
                  exact le_trans hcard h2b
                · intro r; set eU := U₀.orderIsoOfFin rfl
                  exact hkappa_of_interior stage (eU r).val (hU₀_iblk (eU r).val (eU r).property)
                · intro q; set Vq := (eOther.symm q).val
                  have hVq_mem := (eOther.symm q).property
                  have hVq_le_d : Vq.card ≤ d :=
                    le_trans (Finset.mem_filter.mp (Finset.mem_erase.mp hVq_mem).2).2.2 (Nat.sub_le d s)
                  refine ⟨blockTableValid_mkBlockTable lo hi Vq hblk_basic hpart ((T α).phase Vq)
                    (le_trans hVq_le_d (le_max_left d 2)), ?_⟩
                  have hVq_ne : Vq ≠ U₀ := (Finset.mem_erase.mp hVq_mem).1
                  have hVq_card : Vq.card ≤ k := (Finset.mem_filter.mp (Finset.mem_erase.mp hVq_mem).2).2.2
                  have hnot_sub : ¬ (U₀ ⊆ Vq) := fun hsub =>
                    hVq_ne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
                  obtain ⟨r_blk, hrU, hrVq⟩ := Finset.not_subset.mp hnot_sub
                  set eU := U₀.orderIsoOfFin rfl
                  refine ⟨eU.symm ⟨r_blk, hrU⟩, fun r' heq => ?_⟩
                  dsimp only [mkBlockTable] at heq
                  have h1 : (eU (eU.symm ⟨r_blk, hrU⟩)).val = r_blk := by simp [eU]
                  rw [h1] at heq; exact hrVq (heq ▸ (Vq.orderIsoOfFin rfl r').property)
                · intro s_ord hs_ord
                  set eU := U₀.orderIsoOfFin rfl
                  set idxU := fun r : Fin U₀.card => (eU r).val
                  have hidxU_inj : Function.Injective idxU := fun r₁ r₂ h => eU.injective (Subtype.ext h)
                  set mU := fun r : Fin U₀.card => hi (idxU r) - lo (idxU r)
                  have hcard1 : U₀.card = 1 := by omega
                  let r0 : Fin U₀.card := ⟨0, by omega⟩
                  let j_blk : Fin b := idxU r0
                  have hj_mem : j_blk ∈ U₀ := (eU r0).property
                  have hU₀_eq_sing : U₀ = {j_blk} :=
                    Finset.eq_singleton_iff_unique_mem.mpr ⟨hj_mem, fun r hr => by
                      have h1 : (eU.symm ⟨r, hr⟩).val = 0 := by omega
                      have h2 : eU.symm ⟨r, hr⟩ = r0 := Fin.ext h1
                      simpa [j_blk, idxU, h2] using congr_arg (fun q : U₀ => q.val) (eU.apply_symm_apply ⟨r, hr⟩).symm⟩
                  set c := phaseVal ((T α).phase U₀) 0
                  have hc_norm : ‖c‖ = 1 := norm_phaseVal _ _
                  have hcw := Classical.choose_spec (degreeLE_one_eq_const_mul_walsh ((T α).phase U₀) hTdeg1)
                  set w := walshMaskOf ((T α).phase U₀)
                  have hw_eval : ∀ x, phaseVal ((T α).phase U₀) x = c * walshChar w x := by
                    intro x
                    have hpx : phaseVal ((T α).phase U₀) x = phaseVal ((T α).phase U₀) (keepBlockSet lo hi U₀ x) := by
                      unfold phaseVal; exact congrArg (fun a => (AddCircle.toCircle a : ℂ)) (hTval.2.1 U₀ x)
                    rw [hpx, hcw]; congr 1; unfold walshChar; congr 1; unfold dotF2; congr 1
                    refine Finset.sum_congr rfl fun i _ => ?_
                    dsimp only [w, walshMaskOf]; rw [dif_pos hTdeg1]; unfold keepBlockSet
                    by_cases hmem : ∃ r ∈ U₀, lo r ≤ i.val ∧ i.val < hi r
                    · rw [if_pos hmem, if_pos hmem]; try rfl
                    · rw [if_neg hmem, if_neg hmem, mul_zero, zero_mul]
                  set m0 := mU r0
                  have ht_lt_diff : ∀ t : Fin m0, t.val < hi j_blk - lo j_blk := fun t => t.isLt
                  let w_blk : Word m0 := fun t =>
                    w ⟨lo j_blk + t.val, by have := (hblk_basic j_blk).2; have ht := ht_lt_diff t; omega⟩
                  have hw_cnt : (Finset.univ.filter (fun t : Fin m0 => w_blk t ≠ 0)).card = walshWtOf ((T α).phase U₀) := by
                    refine Finset.card_bij (fun t _ => ⟨lo j_blk + t.val, by
                        have := (hblk_basic j_blk).2; have ht := ht_lt_diff t; omega⟩) ?_ ?_ ?_
                    · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht
                    · intro t₁ _ t₂ _ heq; apply Fin.ext; have := congr_arg Fin.val heq; dsimp only at this; omega
                    · intro i hi_mem
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
                      have hrange : lo j_blk ≤ i.val ∧ i.val < hi j_blk := by
                        by_contra hnot
                        have h0 : w i = 0 := by
                          dsimp only [w, walshMaskOf]; rw [dif_pos hTdeg1, if_neg]
                          rintro ⟨r, hr, h1, h2⟩; rw [hU₀_eq_sing, Finset.mem_singleton] at hr; subst hr; exact hnot ⟨h1, h2⟩
                        exact hi_mem h0
                      refine ⟨⟨i.val - lo j_blk, show i.val - lo j_blk < m0 from by
                          change i.val - lo j_blk < hi j_blk - lo j_blk; omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w_blk]
                      convert hi_mem using 2; apply Fin.ext; dsimp only; omega
                  set s0 := s_ord r0
                  have hs0_ge2 : 2 ≤ s0 := (hs_ord r0).1
                  have hs0_le : s0 ≤ samplerS W_samp A_gap d + 2 * max d 2 := (hs_ord r0).2
                  have hm0_pos : 1 ≤ m0 := by
                    have hle : (Finset.univ.filter (fun t : Fin m0 => w_blk t ≠ 0)).card ≤ m0 := by
                      simpa using Finset.card_le_univ (Finset.univ.filter (fun t : Fin m0 => w_blk t ≠ 0))
                    have hkw_nonneg : (0 : ℝ) ≤ (K_w : ℝ) * B := by positivity
                    have hwt_pos : 0 < (walshWtOf ((T α).phase U₀) : ℝ) := lt_of_le_of_lt hkw_nonneg hα_hi
                    have hwt_nat : 1 ≤ walshWtOf ((T α).phase U₀) := by
                      by_contra h0; push_neg at h0
                      have : walshWtOf ((T α).phase U₀) = 0 := by omega
                      rw [this] at hwt_pos; norm_num at hwt_pos
                    omega
                  have hwalsh := D40cWalsh.lem_walsh_effective (s := s0) (n := m0) hs0_ge2 hm0_pos w_blk
                  dsimp only at hwalsh
                  have hbox_eq_cg :
                      cartesianBoxNorm mU s_ord (mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)).val =
                      cyclicGowersNorm m0 s0 (fun x => walshChar w_blk (bits m0 x.val)) := by
                    have hcb := cartesianBoxNorm_card_one_eq_cyclicGowersNorm hcard1 mU
                      s_ord (mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)).val
                    rw [hcb]
                    change cyclicGowersNorm m0 s0 (fun x : ZMod (2 ^ m0) =>
                        (mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)).val
                          (fun b => cast (congrArg (fun b => ZMod (2 ^ (mU b)))
                            (Fin.ext (by omega) : r0 = b)) x)) =
                      cyclicGowersNorm m0 s0 (fun x => walshChar w_blk (bits m0 x.val))
                    have hfn_eq : (fun x : ZMod (2 ^ m0) =>
                        (mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)).val
                          (fun b => cast (congrArg (fun b => ZMod (2 ^ (mU b)))
                            (Fin.ext (by omega) : r0 = b)) x)) =
                        (fun x : ZMod (2 ^ m0) => c * walshChar w_blk (bits m0 x.val)) := by
                      ext x; unfold mkBlockTable; dsimp only; rw [hw_eval]; congr 1
                      unfold walshChar dotF2
                      have hsum_eq : ∑ i : Fin n, w i *
                          embedBlockTupleLin lo hi idxU hidxU_inj hblk_basic hpart
                            (concatCyclic mU (fun b => cast (congrArg (fun b => ZMod (2 ^ (mU b)))
                              (Fin.ext (by omega) : r0 = b)) x)) i =
                          ∑ t : Fin m0, w_blk t * bits m0 x.val t := by
                        rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun i : Fin n => lo j_blk ≤ i.val ∧ i.val < hi j_blk))
                          (Finset.subset_univ _)]
                        · symm
                          refine Finset.sum_bij (fun t _ => ⟨lo j_blk + t.val, by
                              have := (hblk_basic j_blk).2; have ht := ht_lt_diff t; omega⟩) ?_ ?_ ?_ ?_
                          · intro t _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have ht := ht_lt_diff t; omega
                          · intro t₁ _ t₂ _ heq; apply Fin.ext; have := congr_arg Fin.val heq; dsimp only at this; omega
                          · intro i hi_mem
                            have hrg := (Finset.mem_filter.mp hi_mem).2
                            exact ⟨⟨i.val - lo j_blk, show i.val - lo j_blk < m0 from by
                                change i.val - lo j_blk < hi j_blk - lo j_blk; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; have := hrg.1; omega)⟩
                          · intro t _; congr 1
                            unfold embedBlockTupleLin concatCyclic bits
                            simp only [LinearMap.coe_mk, AddHom.coe_mk]
                            have hex1 : ∃ r : Fin U₀.card, lo (idxU r) ≤ lo j_blk + t.val ∧ lo j_blk + t.val < hi (idxU r) :=
                              ⟨r0, by have ht := ht_lt_diff t; have := (hblk_basic j_blk).1; refine ⟨Nat.le_add_right _ _, ?_⟩; show lo j_blk + t.val < hi j_blk; omega⟩
                            rw [dif_pos hex1]
                            have hch1 : Classical.choose hex1 = r0 := Fin.ext (by omega)
                            have hbo : blockOffset mU r0 = 0 := by
                              unfold blockOffset; simp [r0]
                            simp only [hch1, hbo, zero_add, Nat.add_sub_cancel_left]
                            have hsub : ∀ b : Fin U₀.card, b = r0 := fun b => Fin.ext (by have := b.isLt; simp only [r0]; omega)
                            rw [Fintype.sum_eq_single r0 (fun b hb => absurd (hsub b) hb)]
                            simp [hbo, j_blk]
                            rw [show blockOffset (fun r => hi (idxU r) - lo (idxU r)) r0 = 0 from hbo, zero_add, if_pos t.isLt]
                        · intro i _ hnot
                          have h0 : w i = 0 := by
                            dsimp only [w, walshMaskOf]; rw [dif_pos hTdeg1, if_neg]
                            rintro ⟨r, hr, h1, h2⟩; rw [hU₀_eq_sing, Finset.mem_singleton] at hr; subst hr
                            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
                          simp [h0]
                      rw [hsum_eq]
                    rw [hfn_eq, cyclicGowersNorm_const_mul (by omega) c hc_norm]
                  have h_box_lhs :
                      cartesianBoxNorm
                        (fun r => hi ((mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)).idx r) -
                          lo ((mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)).idx r))
                        s_ord (mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)).val =
                      cartesianBoxNorm mU s_ord (mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀)).val := rfl
                  rw [h_box_lhs, hbox_eq_cg]
                  set smax := samplerS W_samp A_gap d + 2 * max d 2
                  have hdenom_le : 2 * (D40cWalsh.walshB s0 * 2 ^ (D40cWalsh.walshB s0 * (s0 + 1) + s0)) ≤ Mbox := by
                    have h1 : D40cWalsh.walshB s0 ≤ D40cWalsh.walshB smax := by unfold D40cWalsh.walshB; omega
                    have h2 : D40cWalsh.walshB s0 * (s0 + 1) + s0 ≤ D40cWalsh.walshB smax * (smax + 1) + smax := by
                      exact Nat.add_le_add (Nat.mul_le_mul h1 (Nat.add_le_add_right hs0_le 1)) hs0_le
                    have hp := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h2
                    have hmul_le : 2 * (D40cWalsh.walshB s0 * 2 ^ (D40cWalsh.walshB s0 * (s0 + 1) + s0)) ≤
                        2 * (D40cWalsh.walshB smax * 2 ^ (D40cWalsh.walshB smax * (smax + 1) + smax)) :=
                      Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 hp)
                    have hinv_le : 2 * (D40cWalsh.walshB smax * 2 ^ (D40cWalsh.walshB smax * (smax + 1) + smax)) ≤ Mbox := by
                      dsimp only [Mbox, boxScaleBound]
                      rw [← mul_assoc]
                      exact le_trans (le_max_right _ _) (le_max_left _ _)
                    exact le_trans hmul_le hinv_le
                  have hcg_le1 : cyclicGowersNorm m0 s0 (fun x => walshChar w_blk (bits m0 x.val)) ≤ 1 :=
                    cyclicGowersNorm_le_one _ fun x => by unfold walshChar; split_ifs <;> simp
                  have hwalsh_exp : D40cWalsh.walshC s0 * Real.exp (-D40cWalsh.walshDecay s0 *
                      ((Finset.univ.filter (fun i : Fin m0 => w_blk i ≠ 0)).card : ℝ)) ≤
                      (Mbox : ℝ) * Real.exp (-((K_w : ℝ) * B / (Mbox : ℝ))) := by
                    rw [hw_cnt]
                    set D0 : ℝ := ((D40cWalsh.walshB s0 * 2 ^ (D40cWalsh.walshB s0 * (s0 + 1) + s0) : ℕ) : ℝ)
                    have hD0_pos : 0 < D0 := by dsimp only [D0, D40cWalsh.walshB]; positivity
                    have h2D0_le : 2 * D0 ≤ (Mbox : ℝ) := by dsimp only [D0]; exact_mod_cast hdenom_le
                    have hC_le : D40cWalsh.walshC s0 ≤ (Mbox : ℝ) := by
                      unfold D40cWalsh.walshC D40cWalsh.walshProb
                      have hpow1 : (2 : ℝ) ≤ (2 : ℝ) ^ (D40cWalsh.walshB s0 * (s0 + 1)) := by
                        have hge1 : 1 ≤ D40cWalsh.walshB s0 * (s0 + 1) :=
                          Nat.mul_pos (by unfold D40cWalsh.walshB; omega) (Nat.succ_pos s0)
                        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge1)
                      have hp_le1 : (2 : ℝ) / (2 : ℝ) ^ (D40cWalsh.walshB s0 * (s0 + 1)) ≤ 1 :=
                        (div_le_one (by positivity)).mpr hpow1
                      have hdiv_le1 : (2 : ℝ) / (2 : ℝ) ^ (D40cWalsh.walshB s0 * (s0 + 1)) / (2 : ℝ) ^ s0 ≤ 1 :=
                        le_trans (div_le_self (by positivity) (one_le_pow₀ (by norm_num))) hp_le1
                      have hexp_le3 : Real.exp ((2 : ℝ) / (2 : ℝ) ^ (D40cWalsh.walshB s0 * (s0 + 1)) / (2 : ℝ) ^ s0) ≤ 3 :=
                        le_trans (Real.exp_le_exp.mpr hdiv_le1) (by linarith [Real.exp_one_lt_d9])
                      have hwb2 : 2 ≤ D40cWalsh.walshB s0 := by unfold D40cWalsh.walshB; omega
                      have hM3 : (3 : ℝ) ≤ (Mbox : ℝ) := by
                        have hD0_ge : 2 ≤ D40cWalsh.walshB s0 * 2 ^ (D40cWalsh.walshB s0 * (s0 + 1) + s0) :=
                          Nat.mul_le_mul hwb2 (Nat.one_le_pow (D40cWalsh.walshB s0 * (s0 + 1) + s0) 2 (by norm_num))
                        exact_mod_cast (show 3 ≤ Mbox by omega)
                      exact le_trans hexp_le3 hM3
                    have hdecay_eq : D40cWalsh.walshDecay s0 = 2 / D0 := by
                      unfold D40cWalsh.walshDecay D40cWalsh.walshProb
                      dsimp only [D0]
                      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
                      have h1 : (D40cWalsh.walshB s0 : ℝ) ≠ 0 := by unfold D40cWalsh.walshB; positivity
                      have h2 : (2 : ℝ) ^ (D40cWalsh.walshB s0 * (s0 + 1)) ≠ 0 := by positivity
                      have h3 : (2 : ℝ) ^ s0 ≠ 0 := by positivity
                      field_simp [h1, h2, h3]
                    have hexp_le : Real.exp (-D40cWalsh.walshDecay s0 * (walshWtOf ((T α).phase U₀) : ℝ)) ≤
                        Real.exp (-((K_w : ℝ) * B / (Mbox : ℝ))) := by
                      apply Real.exp_le_exp.mpr
                      rw [hdecay_eq]
                      have h1 : (K_w : ℝ) * B / (Mbox : ℝ) ≤ (walshWtOf ((T α).phase U₀) : ℝ) / (2 * D0) :=
                        le_trans (div_le_div_of_nonneg_right (le_of_lt hα_hi) (Nat.cast_nonneg Mbox))
                          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos (by norm_num) hD0_pos) h2D0_le)
                      have h2 : (walshWtOf ((T α).phase U₀) : ℝ) / (2 * D0) ≤
                          (2 / D0) * (walshWtOf ((T α).phase U₀) : ℝ) := by
                        have hdiv : (walshWtOf ((T α).phase U₀) : ℝ) / (2 * D0) =
                            (1 / (2 * D0)) * (walshWtOf ((T α).phase U₀) : ℝ) := by ring
                        have hle12 : (1 : ℝ) / (2 * D0) ≤ 2 / D0 := by
                          rw [div_le_div_iff₀ (mul_pos (by norm_num) hD0_pos) hD0_pos]
                          calc (1 : ℝ) * D0 = D0 := one_mul D0
                            _ ≤ 4 * D0 := by linarith
                            _ = 2 * (2 * D0) := by ring
                        rw [hdiv]
                        exact mul_le_mul_of_nonneg_right hle12 (Nat.cast_nonneg _)
                      have h3 : (K_w : ℝ) * B / (Mbox : ℝ) ≤ (2 / D0) * (walshWtOf ((T α).phase U₀) : ℝ) :=
                        le_trans h1 h2
                      linarith [h3]
                    exact mul_le_mul hC_le hexp_le (le_of_lt (Real.exp_pos _)) (Nat.cast_nonneg Mbox)
                  exact le_min hcg_le1 (le_trans hwalsh hwalsh_exp)
              · intro m hm hodd hlab
                have hm' : m < 2 ^ n := Finset.mem_range.mp hm
                have hk_stage : (⟨k, by omega⟩ : Fin (d + 1)) = ⟨stage.val + 1, by dsimp only [stage]; omega⟩ :=
                  Fin.ext (by dsimp only [stage]; omega)
                have hlab' : label n (eCol ⟨k, by omega⟩) m = z := by simpa [hk_stage] using hlab
                dsimp only [E_hi]; rw [dif_pos ⟨hm', hodd⟩, hlab', dif_pos hz]
                refine Finset.sum_congr rfl fun α hα => ?_
                have hTval := (hspec.2.1 α (Finset.mem_filter.mp hα).1).1
                unfold evalProdTerm
                rw [evalBlockTable_mkBlockTable lo hi U₀ hblk_basic hpart ((T α).phase U₀) (fun x => (hTval.2.1 U₀ x).symm) m]
                have hprod_other : (∏ q : Fin otherV.card,
                    evalBlockTable (mkBlockTable lo hi (eOther.symm q).val hblk_basic hpart
                      ((T α).phase (eOther.symm q).val)) m) =
                    ∏ V ∈ otherV, phaseVal ((T α).phase V) (bits n m) := by
                  have h1 : ∀ q : Fin otherV.card,
                      evalBlockTable (mkBlockTable lo hi (eOther.symm q).val hblk_basic hpart
                        ((T α).phase (eOther.symm q).val)) m =
                      phaseVal ((T α).phase (eOther.symm q).val) (bits n m) := fun q =>
                    evalBlockTable_mkBlockTable lo hi _ hblk_basic hpart _ (fun x => (hTval.2.1 _ x).symm) m
                  simp_rw [h1]; rw [← Finset.prod_attach otherV]
                  exact Fintype.prod_equiv eOther.symm _ _ (fun _ => rfl)
                rw [hprod_other, mul_assoc]; congr 1
                have hU₀_in : U₀ ∈ Finset.univ.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ k) := by
                  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
                  exact ⟨by rw [hU₀_card]; exact hk1, by rw [hU₀_card]⟩
                dsimp only [otherV]
                rw [Finset.mul_prod_erase (Finset.univ.powerset.filter (fun V => 1 ≤ V.card ∧ V.card ≤ k))
                  (fun V => phaseVal ((T α).phase V) (bits n m)) hU₀_in]
                symm; refine Finset.prod_subset (Finset.subset_univ _) fun V _ hVnot => ?_
                simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hVnot
                by_cases hV0 : V.card = 0
                · have hph0 := hTval.2.2.2 ∅ (by simp) (bits n m)
                  rw [Finset.card_eq_zero.mp hV0]; unfold phaseVal; rw [hph0]; simp
                · have hph0 := hTval.2.2.2 V (Or.inr (by omega)) (bits n m)
                  unfold phaseVal; rw [hph0]; simp
            refine ⟨pos_1 + 1, E_lo, by simp only [List.length_cons, Nat.add_mul, one_mul]; omega, ?_, ?_⟩
            · have hsplit_err :
                  (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                    ((weightDn m : ℝ) : ℂ) * (f_orig m - E_lo m)) / (2 : ℂ) ^ n =
                  (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                    ((weightDn m : ℝ) : ℂ) * (f_orig m - E_1 m)) / (2 : ℂ) ^ n +
                  (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                    ((weightDn m : ℝ) : ℂ) * E_hi m) / (2 : ℂ) ^ n := by
                rw [← add_div, ← Finset.sum_add_distrib]
                congr 1; refine Finset.sum_congr rfl fun m _ => ?_; dsimp only [E_lo]; ring
              rw [hsplit_err]
              calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
                _ ≤ (pos_1 : ℝ) * (Real.exp (-B) / ((Ttot : ℝ) + 1)) +
                      Real.exp (-B) / ((Ttot : ℝ) + 1) := add_le_add hE_1_err hE_hi_bound
                _ = ((pos_1 + 1 : ℕ) : ℝ) * (Real.exp (-B) / ((Ttot : ℝ) + 1)) := by push_cast; ring
            · intro z hz
              set terms := Classical.choose (hE_1_rep z hz)
              set T := Classical.choose (Classical.choose_spec (hE_1_rep z hz))
              have hspec := Classical.choose_spec (Classical.choose_spec (hE_1_rep z hz))
              refine ⟨terms.filter (fun α => ¬ isHighW ((T α).phase U₀)), T, ?_, ?_, ?_⟩
              · have hm_inc : massBudget Mbox pos_1 ≤ massBudget Mbox (pos_1 + 1) := by
                  simp only [massBudget]; omega
                exact le_trans (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => norm_nonneg _)) hspec.1)
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_inc) (le_of_lt hB_pos)))
              · intro α hα
                have hα_mem := (Finset.mem_filter.mp hα).1
                have hα_lo : (walshWtOf ((T α).phase U₀) : ℝ) ≤ (K_w : ℝ) * B :=
                  not_lt.mp (Finset.mem_filter.mp hα).2
                refine ⟨(hspec.2.1 α hα_mem).1, fun U hU => ?_⟩
                rcases List.mem_cons.mp hU with hUU | hUrest
                · subst U
                  refine ⟨fun h2 => absurd h2 (by omega), fun _ => ?_⟩
                  have hTdeg1 : degreeLE 1 ((T α).phase U₀) := hd_sub ▸ (hspec.2.1 α hα_mem).2.1
                  set c := phaseVal ((T α).phase U₀) 0
                  have hcw := Classical.choose_spec (degreeLE_one_eq_const_mul_walsh ((T α).phase U₀) hTdeg1)
                  refine ⟨hTdeg1, c, walshMaskOf ((T α).phase U₀), norm_phaseVal _ _, ?_, ?_, ?_⟩
                  · intro x
                    have hpx : phaseVal ((T α).phase U₀) x = phaseVal ((T α).phase U₀) (keepBlockSet lo hi U₀ x) := by
                      unfold phaseVal; exact congrArg (fun a => (AddCircle.toCircle a : ℂ)) ((hspec.2.1 α hα_mem).1.2.1 U₀ x)
                    rw [hpx, hcw]
                    congr 1; unfold walshChar dotF2; congr 1; congr 1
                    refine Finset.sum_congr rfl fun i _ => ?_
                    dsimp only [walshMaskOf]; rw [dif_pos hTdeg1]; unfold keepBlockSet
                    by_cases hmem : ∃ r ∈ U₀, lo r ≤ i.val ∧ i.val < hi r <;> simp [hmem] <;> (try exact Or.inl rfl)
                  · intro i hi; dsimp only [walshMaskOf]; rw [dif_pos hTdeg1, if_neg hi]
                  · have hK_le : K_w ≤ threshMult Mbox Ttot := by
                      dsimp only [K_w, threshMult]
                      have hm_mono : ∀ a b, a ≤ b → massBudget Mbox a ≤ massBudget Mbox b := by
                        intro a b hab; induction hab with
                        | refl => exact le_rfl
                        | @step m _ ih =>
                          have hm_step : massBudget Mbox m ≤ massBudget Mbox (m + 1) := by
                            simp only [massBudget]; omega
                          exact le_trans ih hm_step
                      have hmb := hm_mono pos_1 Ttot (le_of_lt hpos_1_lt)
                      gcongr
                    exact le_trans hα_lo (mul_le_mul_of_nonneg_right
                      (Nat.cast_le.mpr hK_le : (K_w : ℝ) ≤ (threshMult Mbox Ttot : ℝ)) (le_of_lt hB_pos))
                · exact (hspec.2.1 α hα_mem).2.2 U hUrest
              · intro m hm hodd hlab
                have hm' : m < 2 ^ n := Finset.mem_range.mp hm
                have hE1 := hspec.2.2 m hm hodd hlab
                have hk_stage : (⟨k, by omega⟩ : Fin (d + 1)) = ⟨stage.val + 1, by dsimp only [stage]; omega⟩ :=
                  Fin.ext (by dsimp only [stage]; omega)
                have hlab' : label n (eCol ⟨k, by omega⟩) m = z := by simpa [hk_stage] using hlab
                have hEhi : E_hi m = ∑ α ∈ terms.filter (fun α => isHighW ((T α).phase U₀)),
                    evalProdTerm (T α) (bits n m) := by
                  dsimp only [E_hi]; rw [dif_pos ⟨hm', hodd⟩, hlab', dif_pos hz]
                dsimp only [E_lo]; rw [hE1, hEhi, sub_eq_iff_eq_add]
                exact (Finset.sum_filter_add_sum_filter_not terms (fun α => isHighW ((T α).phase U₀)) _).symm.trans
                  (add_comm _ _)
      obtain ⟨pos₁, E₁, hpos₁_le, hE₁_err, hE₁_rep⟩ :=
        hinner_U intK.toList (Finset.nodup_toList intK) (fun U hU => Finset.mem_toList.mp hU)
      have hpos₁_bound : pos₁ ≤ (s + 1) * (d + 1) * 2 ^ b := by
        have hlen : intK.toList.length ≤ 2 ^ b := by rw [Finset.length_toList]; exact hintK_card
        have hmul : intK.toList.length * (d + 1) ≤ 2 ^ b * (d + 1) := Nat.mul_le_mul_right (d + 1) hlen
        have hadd : (s + 1) * (d + 1) * 2 ^ b = s * (d + 1) * 2 ^ b + 2 ^ b * (d + 1) := by ring
        rw [hadd]; omega
      refine ⟨pos₁, E₁, hpos₁_bound, hE₁_err, ?_⟩
      intro z_fine hz_fine
      have hl_le : eCol ⟨k, by omega⟩ ≤ eCol ⟨k - 1, by omega⟩ := by
        dsimp only [eCol]
        exact Nat.div_le_div_left (hcol_mono (k - 1) k (by omega)) (by have := hcol_ge10 (k - 1); omega)
      have hln : eCol ⟨k - 1, by omega⟩ ≤ n := by have := heCol_half ⟨k - 1, by omega⟩; omega
      set z_coarse := projLabel (eCol ⟨k, by omega⟩) (eCol ⟨k - 1, by omega⟩) z_fine
      have hz_coarse : z_coarse ∈ cells n (eCol ⟨k, by omega⟩) := hprojLabel_mem hl_le hln hz_fine
      obtain ⟨terms, T, hmass₁, hval₁, heval₁⟩ := hE₁_rep z_coarse hz_coarse
      let colBlocks : Finset (Fin b) := Finset.univ.filter (fun r => ¬ isInteriorBlock ⟨k - 1, by omega⟩ r)
      let intBlocks : Finset (Fin b) := Finset.univ.filter (fun r => isInteriorBlock ⟨k - 1, by omega⟩ r)
      let cw : Word n := collarWord (eCol ⟨k - 1, by omega⟩) z_fine
      have hbits_split : ∀ m < 2 ^ n, label n (eCol ⟨k - 1, by omega⟩) m = z_fine →
          bits n m = keepBlockSet lo hi intBlocks (bits n m) + keepBlockSet lo hi colBlocks cw := by
        intro m hm hlab; ext i
        obtain ⟨r, ⟨hlo, hhi⟩, huniq⟩ := hpart i
        have hr_lt : lo r < hi r := by omega
        by_cases hint : isInteriorBlock ⟨k - 1, by omega⟩ r
        · have h1 : ∃ j ∈ intBlocks, lo j ≤ i.val ∧ i.val < hi j :=
            ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint⟩, hlo, hhi⟩
          have h2 : ¬ ∃ j ∈ colBlocks, lo j ≤ i.val ∧ i.val < hi j := by
            rintro ⟨j, hj, h1', h2'⟩; exact (Finset.mem_filter.mp hj).2 ((huniq j ⟨h1', h2'⟩) ▸ hint)
          simp [keepBlockSet, h1, h2]
        · have h1 : ¬ ∃ j ∈ intBlocks, lo j ≤ i.val ∧ i.val < hi j := by
            rintro ⟨j, hj, h1', h2'⟩; exact hint ((huniq j ⟨h1', h2'⟩) ▸ (Finset.mem_filter.mp hj).2)
          have h2 : ∃ j ∈ colBlocks, lo j ≤ i.val ∧ i.val < hi j :=
            ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint⟩, hlo, hhi⟩
          simp only [Pi.add_apply, keepBlockSet, if_neg h1, if_pos h2, zero_add]
          have halign := hcol_align ⟨k - 1, by omega⟩ r
          have hi_in_col : i.val < eCol ⟨k - 1, by omega⟩ ∨ n - eCol ⟨k - 1, by omega⟩ ≤ i.val := by
            rcases halign.1 with hhi_le | he_le
            · exact Or.inl (by omega)
            · rcases halign.2 with hhi_le2 | hne_le
              · exfalso; exact hint ⟨hr_lt, he_le, hhi_le2⟩
              · exact Or.inr (by omega)
          dsimp only [cw]; rw [← hlab]; exact hcollar_bits (heCol_half ⟨k - 1, by omega⟩) hm i hi_in_col
      by_cases hk2 : 2 ≤ k
      · have hmax_km1 : max (k - 1) 1 = k - 1 := Nat.max_eq_left (by omega)
        let frozenPhase (α : ℕ) : Phase n :=
          ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin b) => V.card = k ∧ ¬ (V ⊆ intBlocks)),
            fun x => (T α).phase V (keepBlockSet lo hi intBlocks x + keepBlockSet lo hi colBlocks cw)
        have hfrozen_deg : ∀ α ∈ terms, degreeLE d (frozenPhase α) := by
          intro α hα; dsimp only [frozenPhase]
          rw [show (∑ V ∈ Finset.univ.filter (fun V : Finset (Fin b) => V.card = k ∧ ¬ (V ⊆ intBlocks)),
              fun x => (T α).phase V (keepBlockSet lo hi intBlocks x + keepBlockSet lo hi colBlocks cw)) =
              fun x => ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin b) => V.card = k ∧ ¬ (V ⊆ intBlocks)),
                (T α).phase V (keepBlockSet lo hi intBlocks x + keepBlockSet lo hi colBlocks cw) from
            funext fun x => Finset.sum_apply x _ _]
          apply degreeLE_sum; intro V _
          exact degreeLE_affine (keepBlockSetLin lo hi intBlocks)
            (keepBlockSet lo hi colBlocks cw) ((hval₁ α hα).1.1 V)
        let T_new : ℕ → ProdTerm n b := fun α =>
          { coeff := (T α).coeff * phaseVal (blockComp lo hi ∅ (frozenPhase α)) 0
            phase := fun V =>
              if 1 ≤ V.card ∧ V.card ≤ k - 1 then (T α).phase V + blockComp lo hi V (frozenPhase α)
              else 0 }
        refine ⟨terms, T_new, ?_, ?_, ?_⟩
        · calc ∑ α ∈ terms, ‖(T_new α).coeff‖ = ∑ α ∈ terms, ‖(T α).coeff‖ :=
                Finset.sum_congr rfl fun α _ => by simp [T_new, norm_mul, norm_phaseVal]
            _ ≤ Real.exp ((massBudget Mbox pos₁ : ℝ) * B) := hmass₁
        · intro α hα; have hTval := (hval₁ α hα).1
          rw [show d - (s + 1) = k - 1 by omega, hmax_km1]
          refine ⟨⟨?_, ?_, ?_, ?_⟩, fun h0 => absurd h0 (by omega)⟩
          · intro V; dsimp only [T_new]; split_ifs
            · exact degreeLE_add (hTval.1 V) (blockComp_degreeLE lo hi V (hfrozen_deg α hα))
            · exact degreeLE_le (Nat.zero_le _) (degreeLE_zero_of_const 0)
          · intro V x; dsimp only [T_new]; split_ifs
            · have hbc : blockComp lo hi V (frozenPhase α) (keepBlockSet lo hi V x) =
                  blockComp lo hi V (frozenPhase α) x := by
                unfold blockComp; refine Finset.sum_congr rfl fun W hW => ?_
                have hsub := Finset.mem_powerset.mp hW
                have hkk : keepBlockSet lo hi W (keepBlockSet lo hi V x) = keepBlockSet lo hi W x := by
                  ext i; unfold keepBlockSet
                  by_cases h1 : ∃ r ∈ W, lo r ≤ i.val ∧ i.val < hi r
                  · obtain ⟨r, hr, h1, h2⟩ := h1
                    simp [show ∃ r ∈ W, lo r ≤ i.val ∧ i.val < hi r from ⟨r, hr, h1, h2⟩,
                          show ∃ r ∈ V, lo r ≤ i.val ∧ i.val < hi r from ⟨r, hsub hr, h1, h2⟩]
                  · simp [h1]
                simp [hkk]
              simp [Pi.add_apply, ← hTval.2.1 V x, hbc]
            · rfl
          · intro V r hrV x hx0; dsimp only [T_new]; split_ifs
            · simp [Pi.add_apply, hTval.2.2.1 V r hrV x hx0,
                blockComp_vanish_zero_block lo hi V (frozenPhase α) x r hrV hx0]
            · rfl
          · intro V hV; dsimp only [T_new]
            have hnot : ¬ (1 ≤ V.card ∧ V.card ≤ k - 1) := by
              rcases hV with h0 | hgt
              · rw [h0]; simp
              · omega
            rw [if_neg hnot]; intro; rfl
        · intro m hm hodd hlab
          have hm' : m < 2 ^ n := Finset.mem_range.mp hm
          have hk_idx : (⟨d - (s + 1), by omega⟩ : Fin (d + 1)) =
              ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hlab' : label n (eCol ⟨k - 1, by omega⟩) m = z_fine := by first | exact hlab | (rw [← hk_idx]; exact hlab) | rw [← hk_idx]
          have hlab_c : label n (eCol ⟨k, by omega⟩) m = z_coarse := by
            rw [← hprojLabel_eq (m := m) hl_le hln, hlab']; try rfl
          rw [heval₁ m hm hodd hlab_c]
          refine Finset.sum_congr rfl fun α hα => ?_
          have hTval := (hval₁ α hα).1
          unfold evalProdTerm T_new
          have hvan_ge : ∀ W : Finset (Fin b), k ≤ W.card → blockComp lo hi W (frozenPhase α) (bits n m) = 0 := by
            intro W hWk; unfold blockComp frozenPhase
            have hlin : ∑ S ∈ W.powerset, ((-1 : ℤ) ^ (W.card - S.card)) •
                (∑ V ∈ Finset.univ.filter (fun V : Finset (Fin b) => V.card = k ∧ ¬ (V ⊆ intBlocks)),
                  (T α).phase V (keepBlockSet lo hi intBlocks (keepBlockSet lo hi S (bits n m)) +
                    keepBlockSet lo hi colBlocks cw)) =
                ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin b) => V.card = k ∧ ¬ (V ⊆ intBlocks)),
                  ∑ S ∈ W.powerset, ((-1 : ℤ) ^ (W.card - S.card)) •
                    (T α).phase V (keepBlockSet lo hi intBlocks (keepBlockSet lo hi S (bits n m)) +
                      keepBlockSet lo hi colBlocks cw) := by
              simp_rw [Finset.smul_sum]; exact Finset.sum_comm
            simpa [Finset.sum_apply] using hlin.trans (Finset.sum_eq_zero fun V hV => by
              have hVcard := (Finset.mem_filter.mp hV).2.1
              have hVnot := (Finset.mem_filter.mp hV).2.2
              have hlt : (V ∩ intBlocks).card < k := by
                have hss : V ∩ intBlocks ⊂ V := Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.inter_subset_left, fun heq => hVnot (heq ▸ Finset.inter_subset_right)⟩
                have := Finset.card_lt_card hss; omega
              have hnot_sub : ¬ (W ⊆ V ∩ intBlocks) := fun hsub => by
                have := Finset.card_le_card hsub; omega
              obtain ⟨r, hrW, hrnot⟩ := Finset.not_subset.mp hnot_sub
              let F0 := W.powerset.filter (fun S => r ∉ S)
              let F1 := W.powerset.filter (fun S => r ∈ S)
              have hunion : W.powerset = F0 ∪ F1 := by
                ext S; simp only [F0, F1, Finset.mem_union, Finset.mem_filter]
                constructor
                · intro h; by_cases hrS : r ∈ S; exact Or.inr ⟨h, hrS⟩; exact Or.inl ⟨h, hrS⟩
                · rintro (h | h) <;> exact h.1
              have hdisj : Disjoint F0 F1 := by
                rw [Finset.disjoint_left]; intro S h0 h1
                exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
              rw [hunion, Finset.sum_union hdisj]
              have hbij : ∑ S ∈ F1, ((-1 : ℤ) ^ (W.card - S.card)) •
                    (T α).phase V (keepBlockSet lo hi intBlocks (keepBlockSet lo hi S (bits n m)) +
                      keepBlockSet lo hi colBlocks cw) =
                  ∑ S ∈ F0, ((-1 : ℤ) ^ (W.card - (insert r S).card)) •
                    (T α).phase V (keepBlockSet lo hi intBlocks (keepBlockSet lo hi (insert r S) (bits n m)) +
                      keepBlockSet lo hi colBlocks cw) := by
                refine Finset.sum_bij (fun S _ => S.erase r) ?_ ?_ ?_ ?_
                · intro S hS; simp only [F0, F1, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
                  exact ⟨Finset.Subset.trans (Finset.erase_subset _ _) hS.1, Finset.notMem_erase _ _⟩
                · intro S₁ hS₁ S₂ hS₂ heq
                  rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
                      ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, heq]
                · intro S hS; simp only [F0, F1, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
                  exact ⟨insert r S, ⟨Finset.insert_subset hrW hS.1, Finset.mem_insert_self _ _⟩,
                    Finset.erase_insert hS.2⟩
                · intro S hS; rw [Finset.insert_erase (Finset.mem_filter.mp hS).2]
              rw [hbij, ← Finset.sum_add_distrib]
              refine Finset.sum_eq_zero fun S hS => ?_
              have hrS := (Finset.mem_filter.mp hS).2
              have hSW := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
              have harg_eq : keepBlockSet lo hi V (keepBlockSet lo hi intBlocks
                    (keepBlockSet lo hi (insert r S) (bits n m)) + keepBlockSet lo hi colBlocks cw) =
                  keepBlockSet lo hi V (keepBlockSet lo hi intBlocks
                    (keepBlockSet lo hi S (bits n m)) + keepBlockSet lo hi colBlocks cw) := by
                ext i; unfold keepBlockSet; simp only [Pi.add_apply]
                by_cases hVi : ∃ j ∈ V, lo j ≤ i.val ∧ i.val < hi j
                · rw [if_pos hVi, if_pos hVi]
                  by_cases hIi : ∃ j ∈ intBlocks, lo j ≤ i.val ∧ i.val < hi j
                  · rw [if_pos hIi, if_pos hIi]
                    obtain ⟨j1, hj1V, hlo1, hhi1⟩ := hVi
                    obtain ⟨j2, hj2I, hlo2, hhi2⟩ := hIi
                    have hj12 : j1 = j2 := (hpart i).unique ⟨hlo1, hhi1⟩ ⟨hlo2, hhi2⟩
                    have hj1_ne_r : j1 ≠ r := fun heq =>
                      hrnot (Finset.mem_inter.mpr ⟨heq ▸ hj1V, heq ▸ hj12 ▸ hj2I⟩)
                    have hiff : (∃ j ∈ insert r S, lo j ≤ i.val ∧ i.val < hi j) ↔
                        (∃ j ∈ S, lo j ≤ i.val ∧ i.val < hi j) := by
                      constructor
                      · rintro ⟨j, hj, h1, h2⟩
                        have hjeq : j = j1 := (hpart i).unique ⟨h1, h2⟩ ⟨hlo1, hhi1⟩
                        rcases Finset.mem_insert.mp hj with rfl | hjS
                        · exact absurd hjeq.symm hj1_ne_r
                        · exact ⟨j, hjS, h1, h2⟩
                      · rintro ⟨j, hjS, h1, h2⟩; exact ⟨j, Finset.mem_insert_of_mem hjS, h1, h2⟩
                    by_cases hSi : ∃ j ∈ S, lo j ≤ i.val ∧ i.val < hi j
                    · rw [if_pos (hiff.mpr hSi), if_pos hSi]
                    · rw [if_neg (mt hiff.mp hSi), if_neg hSi]
                  · rw [if_neg hIi, if_neg hIi]
                · rw [if_neg hVi, if_neg hVi]
              have hPeq : (T α).phase V (keepBlockSet lo hi intBlocks
                    (keepBlockSet lo hi (insert r S) (bits n m)) + keepBlockSet lo hi colBlocks cw) =
                  (T α).phase V (keepBlockSet lo hi intBlocks
                    (keepBlockSet lo hi S (bits n m)) + keepBlockSet lo hi colBlocks cw) := by
                rw [hTval.2.1 V, harg_eq, ← hTval.2.1 V]
              rw [hPeq, Finset.card_insert_eq_ite, if_neg hrS]
              have hltS : S.card < W.card := Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨hSW, fun heq => hrS (heq ▸ hrW)⟩)
              have hpow : (-1 : ℤ) ^ (W.card - S.card) = -((-1 : ℤ) ^ (W.card - (S.card + 1))) := by
                rw [show W.card - S.card = (W.card - (S.card + 1)) + 1 by omega, pow_succ]; ring
              rw [hpow, neg_zsmul, neg_add_cancel])
          have hprod_eq : phaseVal (blockComp lo hi ∅ (frozenPhase α)) 0 *
              (∏ V : Finset (Fin b), phaseVal (if 1 ≤ V.card ∧ V.card ≤ k - 1
                then (T α).phase V + blockComp lo hi V (frozenPhase α) else 0) (bits n m)) =
              ∏ V : Finset (Fin b), phaseVal ((T α).phase V) (bits n m) := by
            have hprod_phase : ∀ (F : Finset (Finset (Fin b))) (f : Finset (Fin b) → Phase n),
                ∏ V ∈ F, phaseVal (f V) (bits n m) = phaseVal (∑ V ∈ F, f V) (bits n m) := by
              intro F f
              induction F using Finset.induction_on with
              | empty => simp [phaseVal]
              | insert a F ha ih =>
                rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
                unfold phaseVal; simp only [Pi.add_apply, AddCircle.toCircle_add, Circle.coe_mul]
            rw [hprod_phase, hprod_phase]; unfold phaseVal
            rw [← Circle.coe_mul, ← AddCircle.toCircle_add]; congr 1
            have hkk0 : ∀ w : Word n, keepBlockSet lo hi ∅ w = 0 := fun w => by
              ext i; unfold keepBlockSet; simp
            have h0_eq : blockComp lo hi ∅ (frozenPhase α) 0 = blockComp lo hi ∅ (frozenPhase α) (bits n m) := by
              unfold blockComp; simp [hkk0]
            rw [h0_eq]; simp only [Finset.sum_apply]
            have hbc_sum : blockComp lo hi ∅ (frozenPhase α) (bits n m) +
                ∑ V : Finset (Fin b), (if 1 ≤ V.card ∧ V.card ≤ k - 1 then
                  blockComp lo hi V (frozenPhase α) (bits n m) else 0) =
                frozenPhase α (bits n m) := by
              rw [← blockComp_sum lo hi hpart (frozenPhase α) (bits n m)]
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin b))), add_comm]; congr 1
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin b)))]
              have h0_if : (if 1 ≤ (∅ : Finset (Fin b)).card ∧ (∅ : Finset (Fin b)).card ≤ k - 1
                  then blockComp lo hi ∅ (frozenPhase α) (bits n m) else 0) = 0 := by simp
              rw [h0_if, add_zero]
              congr 1
              refine Finset.sum_congr rfl fun V hV => ?_
              have hV1 : 1 ≤ V.card := Finset.card_pos.mpr
                (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hV).1)
              by_cases hVk : V.card ≤ k - 1
              · rw [if_pos ⟨hV1, hVk⟩]
              · rw [if_neg (by omega), hvan_ge V (by omega)]
            have hsplit_lhs : (∑ V : Finset (Fin b), (if 1 ≤ V.card ∧ V.card ≤ k - 1 then
                ((T α).phase V + blockComp lo hi V (frozenPhase α)) else 0) (bits n m)) =
                (∑ V : Finset (Fin b), if 1 ≤ V.card ∧ V.card ≤ k - 1 then (T α).phase V (bits n m) else 0) +
                (∑ V : Finset (Fin b), if 1 ≤ V.card ∧ V.card ≤ k - 1 then
                  blockComp lo hi V (frozenPhase α) (bits n m) else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun V _ => by split_ifs <;> simp [Pi.add_apply]
            rw [hsplit_lhs, show blockComp lo hi ∅ (frozenPhase α) (bits n m) + (_ + _) =
              (∑ V : Finset (Fin b), if 1 ≤ V.card ∧ V.card ≤ k - 1 then (T α).phase V (bits n m) else 0) +
              (blockComp lo hi ∅ (frozenPhase α) (bits n m) +
                ∑ V : Finset (Fin b), if 1 ≤ V.card ∧ V.card ≤ k - 1 then
                  blockComp lo hi V (frozenPhase α) (bits n m) else 0) by abel, hbc_sum]
            have hfroz_eq : frozenPhase α (bits n m) =
                ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin b) => V.card = k), (T α).phase V (bits n m) := by
              dsimp only [frozenPhase]; rw [Finset.sum_apply]
              have hk_idx' : (⟨k - 1, by omega⟩ : Fin (d + 1)) =
                  ⟨d - (s + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [Finset.sum_congr rfl fun V _ => by rw [← hbits_split m hm' (by rw [hk_idx']; exact hlab)]]
              rw [Finset.sum_subset]
              · intro V hV; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV ⊢; exact hV.1
              · intro V hV hnot
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV hnot
                have hVsub : V ⊆ intBlocks := by
                  intro r hr; by_contra hrnot; apply hnot; exact ⟨hV, fun hsub => hrnot (hsub hr)⟩
                have hVin : V ∈ intK.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr
                  ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hV, fun r hr =>
                    (Finset.mem_filter.mp (hVsub hr)).2⟩)
                simp [((hval₁ α hα).2 V hVin).1 hk2]
            rw [hfroz_eq, ← Finset.sum_filter, ← Finset.sum_union]
            · rw [Finset.sum_subset (Finset.subset_univ _)]
              intro V _ hnot
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
              rcases Nat.eq_zero_or_pos V.card with h0 | hpos
              · exact hTval.2.2.2 V (Or.inl (Finset.card_eq_zero.mp h0)) (bits n m)
              · exact hTval.2.2.2 V (Or.inr (by omega)) (bits n m)
            · rw [Finset.disjoint_left]; intro V h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
          rw [mul_assoc, hprod_eq]
      · have hk_eq1 : k = 1 := by omega
        have hkm1_eq0 : d - (s + 1) = 0 := by omega
        let prodColConst (α : ℕ) : ℂ :=
          ∏ r ∈ colBlocks, phaseVal ((T α).phase {r}) cw
        let cInt (α : ℕ) (r : Fin b) : ℂ :=
          if hα : α ∈ terms then
            if hr : r ∈ intBlocks then
              have hUin : ({r} : Finset (Fin b)) ∈ intK.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simp [hk_eq1],
                  fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact (Finset.mem_filter.mp hr).2⟩)
              Classical.choose (((hval₁ α hα).2 {r} hUin).2 hk_eq1).2
            else 1
          else 1
        let wInt (α : ℕ) (r : Fin b) : Word n :=
          if hα : α ∈ terms then
            if hr : r ∈ intBlocks then
              have hUin : ({r} : Finset (Fin b)) ∈ intK.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simp [hk_eq1],
                  fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact (Finset.mem_filter.mp hr).2⟩)
              Classical.choose (Classical.choose_spec (((hval₁ α hα).2 {r} hUin).2 hk_eq1).2)
            else 0
          else 0
        let T_term : ℕ → ProdTerm n b := fun α =>
          { coeff := (T α).coeff * prodColConst α
            phase := fun V =>
              if ∃ r ∈ intBlocks, V = {r} then (T α).phase V else 0 }
        refine ⟨terms, T_term, ?_, ?_, ?_⟩
        · calc ∑ α ∈ terms, ‖(T_term α).coeff‖ = ∑ α ∈ terms, ‖(T α).coeff‖ :=
                Finset.sum_congr rfl fun α _ => by
                  simp [T_term, prodColConst, norm_mul, norm_prod, norm_phaseVal]
            _ ≤ Real.exp ((massBudget Mbox pos₁ : ℝ) * B) := hmass₁
        · intro α hα; have hTval := (hval₁ α hα).1
          rw [hkm1_eq0]
          refine ⟨⟨?_, ?_, ?_, ?_⟩, fun _ => ?_⟩
          · intro V; dsimp only [T_term]; split_ifs
            · exact hTval.1 V
            · exact degreeLE_le (Nat.zero_le _) (degreeLE_zero_of_const 0)
          · intro V x; dsimp only [T_term]; split_ifs
            · exact hTval.2.1 V x
            · rfl
          · intro V r hrV x hx0; dsimp only [T_term]; split_ifs
            · exact hTval.2.2.1 V r hrV x hx0
            · rfl
          · intro V hV; dsimp only [T_term]
            have : ¬ ∃ r ∈ intBlocks, V = {r} := by rintro ⟨r, _, rfl⟩; simp at hV
            rw [if_neg this]; intro; rfl
          · let wTot : Word n := ∑ r ∈ intBlocks, wInt α r
            let endMask : Word n := fun i =>
              if 8 * n / 25 ≤ i.val ∧ i.val < 17 * n / 25 then 0 else wTot i
            let S' : Finset ℕ := (Finset.Ico (8 * n / 25) (17 * n / 25)).filter (fun t =>
              if ht : t < n then wTot ⟨t, ht⟩ ≠ 0 else False)
            refine ⟨(T_term α).coeff * ∏ r ∈ intBlocks, cInt α r, endMask, S', ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [norm_mul, norm_prod]
              have hprod1 : ∏ r ∈ intBlocks, ‖cInt α r‖ = 1 := by
                refine Finset.prod_eq_one fun r hr => ?_
                have hUin : ({r} : Finset (Fin b)) ∈ intK.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr
                  ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simp [hk_eq1],
                    fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact (Finset.mem_filter.mp hr).2⟩)
                dsimp only [cInt]; rw [dif_pos hα, dif_pos hr]
                exact (Classical.choose_spec (Classical.choose_spec (((hval₁ α hα).2 {r} hUin).2 hk_eq1).2)).1
              rw [hprod1, mul_one]
            · intro i h1 h2; simp [endMask, h1, h2]
            · exact Finset.filter_subset _ _
            · have hcard_le : S'.card ≤ ∑ r ∈ intBlocks, (Finset.univ.filter (fun i : Fin n => wInt α r i ≠ 0)).card := by
                have hsub : S' ⊆ intBlocks.biUnion (fun r =>
                    (Finset.univ.filter (fun i : Fin n => wInt α r i ≠ 0)).image Fin.val) := by
                  intro t ht
                  have hmem := Finset.mem_filter.mp ht
                  have ht_lt : t < n := by have := (Finset.mem_Ico.mp hmem.1).2; omega
                  rw [dif_pos ht_lt] at hmem
                  have hex : ∃ r ∈ intBlocks, wInt α r ⟨t, ht_lt⟩ ≠ 0 := by
                    by_contra hall; push_neg at hall
                    apply hmem.2; dsimp only [wTot]; rw [Finset.sum_apply]; exact Finset.sum_eq_zero hall
                  obtain ⟨r, hr, hne⟩ := hex
                  exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr
                    ⟨⟨t, ht_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩⟩
                calc S'.card ≤ (intBlocks.biUnion (fun r =>
                        (Finset.univ.filter (fun i : Fin n => wInt α r i ≠ 0)).image Fin.val)).card :=
                      Finset.card_le_card hsub
                  _ ≤ ∑ r ∈ intBlocks, ((Finset.univ.filter (fun i : Fin n => wInt α r i ≠ 0)).image Fin.val).card :=
                      Finset.card_biUnion_le
                  _ ≤ ∑ r ∈ intBlocks, (Finset.univ.filter (fun i : Fin n => wInt α r i ≠ 0)).card :=
                      Finset.sum_le_sum fun _ _ => Finset.card_image_le
              calc (S'.card : ℝ)
                  ≤ ∑ r ∈ intBlocks, ((Finset.univ.filter (fun i : Fin n => wInt α r i ≠ 0)).card : ℝ) := by
                    exact_mod_cast hcard_le
                _ ≤ ∑ _r ∈ intBlocks, (threshMult Mbox Ttot : ℝ) * B := by
                    refine Finset.sum_le_sum fun r hr => ?_
                    have hUin : ({r} : Finset (Fin b)) ∈ intK.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr
                      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simp [hk_eq1],
                        fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact (Finset.mem_filter.mp hr).2⟩)
                    simp only [wInt, dif_pos hα, dif_pos hr]
                    exact (Classical.choose_spec (Classical.choose_spec (((hval₁ α hα).2 {r} hUin).2 hk_eq1).2)).2.2.2
                _ = (intBlocks.card : ℝ) * ((threshMult Mbox Ttot : ℝ) * B) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (b0 : ℝ) * ((threshMult Mbox Ttot : ℝ) * B) := by
                    have hcb : intBlocks.card ≤ b0 :=
                      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact hb_le)
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcb) (by positivity)
                _ = (Wterm : ℝ) * B := by dsimp only [Wterm]; push_cast; ring
            · have hcard_le : (Finset.univ.filter (fun i : Fin n => endMask i ≠ 0)).card ≤
                  ∑ r ∈ intBlocks, (Finset.univ.filter (fun i : Fin n => wInt α r i ≠ 0)).card := by
                have hsub : Finset.univ.filter (fun i : Fin n => endMask i ≠ 0) ⊆
                    intBlocks.biUnion (fun r => Finset.univ.filter (fun i : Fin n => wInt α r i ≠ 0)) := by
                  intro i hi
                  have hne := (Finset.mem_filter.mp hi).2
                  have hw : wTot i ≠ 0 := by
                    intro h0; apply hne; dsimp only [endMask]; split_ifs <;> simp [h0]
                  have hex : ∃ r ∈ intBlocks, wInt α r i ≠ 0 := by
                    by_contra hall; push_neg at hall
                    apply hw; dsimp only [wTot]; rw [Finset.sum_apply]; exact Finset.sum_eq_zero hall
                  obtain ⟨r, hr, hne'⟩ := hex
                  exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩⟩
                exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
              calc ((Finset.univ.filter (fun i : Fin n => endMask i ≠ 0)).card : ℝ)
                  ≤ ∑ r ∈ intBlocks, ((Finset.univ.filter (fun i : Fin n => wInt α r i ≠ 0)).card : ℝ) := by
                    exact_mod_cast hcard_le
                _ ≤ ∑ _r ∈ intBlocks, (threshMult Mbox Ttot : ℝ) * B := by
                    refine Finset.sum_le_sum fun r hr => ?_
                    have hUin : ({r} : Finset (Fin b)) ∈ intK.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr
                      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simp [hk_eq1],
                        fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact (Finset.mem_filter.mp hr).2⟩)
                    simp only [wInt, dif_pos hα, dif_pos hr]
                    exact (Classical.choose_spec (Classical.choose_spec (((hval₁ α hα).2 {r} hUin).2 hk_eq1).2)).2.2.2
                _ = (intBlocks.card : ℝ) * ((threshMult Mbox Ttot : ℝ) * B) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (b0 : ℝ) * ((threshMult Mbox Ttot : ℝ) * B) := by
                    have hcb : intBlocks.card ≤ b0 :=
                      le_trans (Finset.card_le_univ _) (by rw [Fintype.card_fin]; exact hb_le)
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcb) (by positivity)
                _ = (Wterm : ℝ) * B := by dsimp only [Wterm]; push_cast; ring
            · intro m hm'
              unfold evalProdTerm T_term
              have hprod_int : (∏ V : Finset (Fin b),
                  phaseVal (if ∃ r ∈ intBlocks, V = {r} then (T α).phase V else 0) (bits n m)) =
                  ∏ r ∈ intBlocks, phaseVal ((T α).phase {r}) (bits n m) := by
                rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun V => ∃ r ∈ intBlocks, V = {r})]
                have h2 : (∏ V ∈ Finset.univ.filter (fun V => ¬ ∃ r ∈ intBlocks, V = {r}),
                    phaseVal (if ∃ r ∈ intBlocks, V = {r} then (T α).phase V else 0) (bits n m)) = 1 :=
                  Finset.prod_eq_one fun V hV => by rw [if_neg (Finset.mem_filter.mp hV).2]; simp [phaseVal]
                rw [h2, mul_one]; symm
                refine Finset.prod_bij (fun r _ => {r}) ?_ ?_ ?_ ?_
                · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr, rfl⟩
                · intro r₁ _ r₂ _ heq; exact Finset.singleton_injective heq
                · intro V hV; obtain ⟨r, hr, rfl⟩ := (Finset.mem_filter.mp hV).2; exact ⟨r, hr, rfl⟩
                · intro r hr; rw [if_pos ⟨r, hr, rfl⟩]
              rw [hprod_int]
              have hprod_w : (∏ r ∈ intBlocks, phaseVal ((T α).phase {r}) (bits n m)) =
                  (∏ r ∈ intBlocks, cInt α r) * walshChar wTot (bits n m) := by
                have h1 : ∀ r ∈ intBlocks,
                    phaseVal ((T α).phase {r}) (bits n m) = cInt α r * walshChar (wInt α r) (bits n m) := by
                  intro r hr
                  have hUin : ({r} : Finset (Fin b)) ∈ intK.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr
                    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simp [hk_eq1],
                      fun r' hr' => by rw [Finset.mem_singleton.mp hr']; exact (Finset.mem_filter.mp hr).2⟩)
                  simp only [cInt, wInt, dif_pos hα, dif_pos hr]
                  exact (Classical.choose_spec (Classical.choose_spec (((hval₁ α hα).2 {r} hUin).2 hk_eq1).2)).2.1 (bits n m)
                rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib]; congr 1
                have hwalsh_prod : ∀ (F : Finset (Fin b)) (w : Fin b → Word n) (x : Word n),
                    ∏ r ∈ F, walshChar (w r) x = walshChar (∑ r ∈ F, w r) x := by
                  intro F w x
                  induction F using Finset.induction_on with
                  | empty => simp [walshChar, dotF2]
                  | insert a F ha ih =>
                    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
                    unfold walshChar dotF2
                    have hadd : (∑ i : Fin n, (w a + ∑ r ∈ F, w r) i * x i) =
                        (∑ i : Fin n, w a i * x i) + (∑ i : Fin n, (∑ r ∈ F, w r) i * x i) := by
                      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by simp [add_mul]
                    rw [hadd]
                    generalize (∑ i : Fin n, w a i * x i) = s1
                    generalize (∑ i : Fin n, (∑ r ∈ F, w r) i * x i) = s2
                    first | exact zmod2_sign_mul s1 s2 | (fin_cases s1 <;> fin_cases s2 <;> simp [Fin.ext_iff] <;> norm_num [Fin.ext_iff])
                exact hwalsh_prod intBlocks (wInt α) (bits n m)
              rw [hprod_w]
              have hsplit_wm : walshChar wTot (bits n m) = walshChar endMask (bits n m) * midWalsh S' m := by
                have hmid_eq : midWalsh S' m = walshChar (fun i : Fin n =>
                    if 8 * n / 25 ≤ i.val ∧ i.val < 17 * n / 25 then wTot i else 0) (bits n m) := by
                  unfold midWalsh walshChar dotF2
                  have hpar : (S'.filter (fun t => m.testBit t)).card % 2 =
                      (∑ i : Fin n, (if 8 * n / 25 ≤ i.val ∧ i.val < 17 * n / 25 then wTot i else 0) * bits n m i).val := by
                    have hcast : (((S'.filter (fun t => m.testBit t)).card : ℕ) : ZMod 2) =
                        ∑ i : Fin n, (if 8 * n / 25 ≤ i.val ∧ i.val < 17 * n / 25 then wTot i else 0) * bits n m i := by
                      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
                      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun i : Fin n =>
                        8 * n / 25 ≤ i.val ∧ i.val < 17 * n / 25 ∧ wTot i ≠ 0 ∧ m.testBit i.val)) (Finset.subset_univ _)]
                      · refine Finset.sum_bij (fun t ht => ⟨t, by
                            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).2; omega⟩) ?_ ?_ ?_ ?_
                        · intro t ht
                          have hm1 := Finset.mem_filter.mp ht
                          have hm0 := Finset.mem_filter.mp hm1.1
                          have hlt : t < n := by have := (Finset.mem_Ico.mp hm0.1).2; omega
                          rw [dif_pos hlt] at hm0
                          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm0.1).1,
                            (Finset.mem_Ico.mp hm0.1).2, hm0.2, hm1.2⟩
                        · intro t₁ _ t₂ _ heq; exact congr_arg Fin.val heq
                        · intro i hi
                          have hm1 := Finset.mem_filter.mp hi
                          refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm1.2.1, hm1.2.2.1⟩, ?_⟩, hm1.2.2.2.2⟩, rfl⟩
                          rw [dif_pos i.isLt]; exact hm1.2.2.2.1
                        · intro t ht
                          have hm1 := Finset.mem_filter.mp ht
                          have hm0 := Finset.mem_filter.mp hm1.1
                          have hlt : t < n := by have := (Finset.mem_Ico.mp hm0.1).2; omega
                          rw [dif_pos hlt] at hm0
                          have hw1 : wTot ⟨t, hlt⟩ = 1 := by
                            generalize hw_eq : wTot ⟨t, hlt⟩ = z
                            fin_cases z
                            · exact absurd hw_eq hm0.2
                            · rfl
                          simp [bits, (Finset.mem_Ico.mp hm0.1).1, (Finset.mem_Ico.mp hm0.1).2, hw1, hm1.2]
                      · intro i _ hnot
                        by_cases hrg : 8 * n / 25 ≤ i.val ∧ i.val < 17 * n / 25
                        · by_cases hw : wTot i = 0
                          · simp [hrg, hw]
                          · have htb : m.testBit i.val = false := by
                              by_contra hne
                              have ht : m.testBit i.val = true := Bool.eq_true_of_not_eq_false hne
                              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrg.1, hrg.2, hw, ht⟩)
                            simp [bits, hrg, htb]
                        · simp [hrg]
                    rw [← hcast, ZMod.val_natCast]
                  have h1 : ((-1 : ℂ) ^ (S'.filter (fun t => m.testBit t)).card) =
                      if (S'.filter (fun t => m.testBit t)).card % 2 = 0 then 1 else -1 := by
                    by_cases hp : (S'.filter (fun t => m.testBit t)).card % 2 = 0
                    · rw [if_pos hp, show (S'.filter (fun t => m.testBit t)).card =
                        2 * ((S'.filter (fun t => m.testBit t)).card / 2) by omega, pow_mul]; norm_num
                    · rw [if_neg hp, show (S'.filter (fun t => m.testBit t)).card =
                        2 * ((S'.filter (fun t => m.testBit t)).card / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
                  rw [h1, hpar]
                  generalize (∑ i : Fin n, (if 8 * n / 25 ≤ i.val ∧ i.val < 17 * n / 25 then wTot i else 0) * bits n m i) = z
                  simp only [ZMod.val_eq_zero]
                rw [hmid_eq]
                have hadd : wTot = endMask + fun i : Fin n =>
                    if 8 * n / 25 ≤ i.val ∧ i.val < 17 * n / 25 then wTot i else 0 := by
                  ext i; dsimp only [endMask, Pi.add_apply]; split_ifs <;> simp
                conv_lhs => rw [hadd]
                exact walshChar_add_q _ _ _
              rw [hsplit_wm]; ring
        · intro m hm hodd hlab
          have hm' : m < 2 ^ n := Finset.mem_range.mp hm
          have hk_idx : (⟨d - (s + 1), by omega⟩ : Fin (d + 1)) =
              ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hlab' : label n (eCol ⟨k - 1, by omega⟩) m = z_fine := by first | exact hlab | (rw [← hk_idx]; exact hlab) | rw [← hk_idx]
          have hlab_c : label n (eCol ⟨k, by omega⟩) m = z_coarse := by
            rw [← hprojLabel_eq (m := m) hl_le hln, hlab']; try rfl
          rw [heval₁ m hm hodd hlab_c]
          refine Finset.sum_congr rfl fun α hα => ?_
          have hTval := (hval₁ α hα).1
          unfold evalProdTerm T_term prodColConst
          have hprod_all : (∏ V : Finset (Fin b), phaseVal ((T α).phase V) (bits n m)) =
              (∏ r ∈ colBlocks, phaseVal ((T α).phase {r}) (bits n m)) *
              (∏ r ∈ intBlocks, phaseVal ((T α).phase {r}) (bits n m)) := by
            rw [← Finset.prod_subset (s₁ := Finset.univ.filter (fun V : Finset (Fin b) => V.card = 1))
              (Finset.subset_univ _)]
            · have hbij : ∏ V ∈ Finset.univ.filter (fun V : Finset (Fin b) => V.card = 1),
                  phaseVal ((T α).phase V) (bits n m) =
                  ∏ r : Fin b, phaseVal ((T α).phase {r}) (bits n m) := by
                symm; refine Finset.prod_bij (fun r _ => {r}) ?_ ?_ ?_ ?_
                · intro r _; simp
                · intro r₁ _ r₂ _ heq; exact Finset.singleton_injective heq
                · intro V hV; obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hV).2
                  exact ⟨r, Finset.mem_univ _, rfl⟩
                · intro _ _; rfl
              rw [hbij]
              have hunion : (Finset.univ : Finset (Fin b)) = colBlocks ∪ intBlocks := by
                ext r; simp only [colBlocks, intBlocks, Finset.mem_univ, Finset.mem_union,
                  Finset.mem_filter, true_and]; exact iff_of_true trivial (Classical.em _).symm
              have hdisj : Disjoint colBlocks intBlocks := by
                rw [Finset.disjoint_left]; intro r h1 h2
                exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
              rw [hunion, Finset.prod_union hdisj]
            · intro V _ hnot
              have hne1 : V.card ≠ 1 := fun h1 => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
              have hV' : V = ∅ ∨ 1 < V.card := by
                rcases Nat.eq_zero_or_pos V.card with h0 | hpos
                · exact Or.inl (Finset.card_eq_zero.mp h0)
                · exact Or.inr (by omega)
              have hph0 := hTval.2.2.2 V (by
                rcases hV' with rfl | hgt
                · exact Or.inl rfl
                · exact Or.inr (by omega)) (bits n m)
              unfold phaseVal; rw [hph0]; simp
          have hcol_eq : (∏ r ∈ colBlocks, phaseVal ((T α).phase {r}) cw) =
              (∏ r ∈ colBlocks, phaseVal ((T α).phase {r}) (bits n m)) := by
            refine Finset.prod_congr rfl fun r hr => ?_
            unfold phaseVal
            rw [hTval.2.1 {r} cw, hTval.2.1 {r} (bits n m)]; congr 1; congr 1; congr 1
            rw [hbits_split m hm' (by rw [← hk_idx]; exact hlab)]
            ext i; unfold keepBlockSet; simp only [Pi.add_apply]
            by_cases hri : ∃ j ∈ ({r} : Finset (Fin b)), lo j ≤ i.val ∧ i.val < hi j
            · rw [if_pos hri, if_pos hri]
              obtain ⟨j, hj, h1, h2⟩ := hri; rw [Finset.mem_singleton.mp hj] at h1 h2
              have hnot_int : ¬ ∃ j' ∈ intBlocks, lo j' ≤ i.val ∧ i.val < hi j' := by
                rintro ⟨j', hj', h1', h2'⟩
                exact (Finset.mem_filter.mp hr).2 (((hpart i).unique ⟨h1', h2'⟩ ⟨h1, h2⟩) ▸ (Finset.mem_filter.mp hj').2)
              rw [if_neg hnot_int, if_pos ⟨r, hr, h1, h2⟩, zero_add]
            · rw [if_neg hri, if_neg hri]
          have hprod_int : (∏ V : Finset (Fin b),
              phaseVal (if ∃ r ∈ intBlocks, V = {r} then (T α).phase V else 0) (bits n m)) =
              ∏ r ∈ intBlocks, phaseVal ((T α).phase {r}) (bits n m) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun V => ∃ r ∈ intBlocks, V = {r})]
            have h2 : (∏ V ∈ Finset.univ.filter (fun V => ¬ ∃ r ∈ intBlocks, V = {r}),
                phaseVal (if ∃ r ∈ intBlocks, V = {r} then (T α).phase V else 0) (bits n m)) = 1 :=
              Finset.prod_eq_one fun V hV => by rw [if_neg (Finset.mem_filter.mp hV).2]; simp [phaseVal]
            rw [h2, mul_one]; symm
            refine Finset.prod_bij (fun r _ => {r}) ?_ ?_ ?_ ?_
            · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr, rfl⟩
            · intro r₁ _ r₂ _ heq; exact Finset.singleton_injective heq
            · intro V hV; obtain ⟨r, hr, rfl⟩ := (Finset.mem_filter.mp hV).2; exact ⟨r, hr, rfl⟩
            · intro r hr; rw [if_pos ⟨r, hr, rfl⟩]
          rw [hprod_all, ← hcol_eq, hprod_int, mul_assoc]
  obtain ⟨pos_f, E_term, hpos_f_le, hE_term_err, hE_term_rep⟩ := hdescent_stage 0 (Nat.zero_le d)
  have hpos_f_le_Ttot : pos_f ≤ Ttot := by
    unfold Ttot totalTests
    have h2b : 2 ^ b ≤ 2 ^ b0 := Nat.pow_le_pow_right (by norm_num) hb_le
    calc pos_f ≤ d * (d + 1) * 2 ^ b := by simpa using hpos_f_le
      _ ≤ (d + 1) * (d + 2) * 2 ^ b0 := by gcongr <;> omega
  have hhigh_le :
      ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((weightDn m : ℝ) : ℂ) * (f_orig m - E_term m)) / (2 : ℂ) ^ n‖ ≤
        Real.exp (-B) := by
    calc _ ≤ (pos_f : ℝ) * (Real.exp (-B) / ((Ttot : ℝ) + 1)) := hE_term_err
      _ = ((pos_f : ℝ) / ((Ttot : ℝ) + 1)) * Real.exp (-B) := by ring
      _ ≤ 1 * Real.exp (-B) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
          rw [div_le_one (by positivity)]; exact_mod_cast (show pos_f ≤ Ttot + 1 by omega)
      _ = Real.exp (-B) := one_mul _
  have hterm_odd_bound :
      ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((weightDn m : ℝ) : ℂ) * E_term m) / (2 : ℂ) ^ n‖ ≤
        ((C_gap_nat : ℝ) + 1) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
    set k₀ := 8 * n / 25
    set u₀ := 17 * n / 25
    set l₀ := eCol ⟨0, Nat.zero_lt_succ d⟩
    set K_card := Nat.floor ((Wterm : ℝ) * B)
    have hl₀_gap : (l₀ : ℝ) ≤ a_gap * (n : ℝ) := by
      have hA0 : (2 : ℝ) / a_gap ≤ (collarRecip W_samp A_gap d 0 : ℝ) := by
        have h1 : 2 * A_gap + 1 ≤ collarRecip W_samp A_gap d 0 := by unfold collarRecip; exact le_max_right _ _
        have h2 : (A_gap : ℝ) ≤ (collarRecip W_samp A_gap d 0 : ℝ) := by exact_mod_cast (show A_gap ≤ collarRecip W_samp A_gap d 0 by omega)
        linarith
      have hdiv : (l₀ : ℝ) ≤ (n : ℝ) / (collarRecip W_samp A_gap d 0 : ℝ) := by
        dsimp only [l₀, eCol]; exact Nat.cast_div_le
      have hpos_col : (0 : ℝ) < (collarRecip W_samp A_gap d 0 : ℝ) := by have := hcol_ge10 0; positivity
      have hle2 : (n : ℝ) / (collarRecip W_samp A_gap d 0 : ℝ) ≤ a_gap * (n : ℝ) / 2 := by
        rw [div_le_iff₀ hpos_col]
        have h1 : (2 : ℝ) ≤ a_gap * (collarRecip W_samp A_gap d 0 : ℝ) := by
          rwa [div_le_iff₀ ha_gap, mul_comm] at hA0
        calc (n : ℝ) = (n : ℝ) / 2 * 2 := by ring
          _ ≤ (n : ℝ) / 2 * (a_gap * (collarRecip W_samp A_gap d 0 : ℝ)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = a_gap * (n : ℝ) / 2 * (collarRecip W_samp A_gap d 0 : ℝ) := by ring
      linarith
    have hl₀_half : 2 * l₀ ≤ n := heCol_half ⟨0, Nat.zero_lt_succ d⟩
    let E_full : ℕ → ℂ := fun m =>
      if hm : m < 2 ^ n then
        let z := label n l₀ m
        if hz : z ∈ cells n l₀ then
          let terms := Classical.choose (hE_term_rep z hz)
          let T := Classical.choose (Classical.choose_spec (hE_term_rep z hz))
          ∑ α ∈ terms, evalProdTerm (T α) (bits n m)
        else 0
      else 0
    have hE_full_eq_odd : ∀ m ∈ range (2 ^ n), m % 2 = 1 → E_term m = E_full m := by
      intro m hm hodd
      have hm' : m < 2 ^ n := Finset.mem_range.mp hm
      set z := label n l₀ m
      have hz : z ∈ cells n l₀ :=
        Finset.mem_image_of_mem _ hm
      dsimp only [E_full]; rw [dif_pos hm', dif_pos hz]
      exact (Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))).2.2 m hm hodd rfl
    have hE_full_norm : ∀ m, ‖E_full m‖ ≤ Real.exp ((Mterm : ℝ) * B) := by
      intro m; dsimp only [E_full]
      split_ifs with hm hz
      · set terms := Classical.choose (hE_term_rep (label n l₀ m) hz)
        set T := Classical.choose (Classical.choose_spec (hE_term_rep (label n l₀ m) hz))
        have hsp := Classical.choose_spec (Classical.choose_spec (hE_term_rep (label n l₀ m) hz))
        have hm_le : massBudget Mbox pos_f ≤ Mterm := by
          have hm_mono : ∀ a b, a ≤ b → massBudget Mbox a ≤ massBudget Mbox b := by
            intro a b hab; induction hab with
            | refl => exact le_rfl
            | @step c _ ih => simp only [massBudget]; omega
          exact hm_mono pos_f Ttot hpos_f_le_Ttot
        calc ‖∑ α ∈ terms, evalProdTerm (T α) (bits n m)‖
            ≤ ∑ α ∈ terms, ‖(T α).coeff‖ := by
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun α _ => ?_)
              unfold evalProdTerm; rw [norm_mul, norm_prod]; simp [norm_phaseVal]
          _ ≤ Real.exp ((massBudget Mbox pos_f : ℝ) * B) := hsp.1
          _ ≤ Real.exp ((Mterm : ℝ) * B) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) (le_of_lt hB_pos))
      · simp; positivity
      · simp; positivity
    have hsplit_full :
        (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((weightDn m : ℝ) : ℂ) * E_term m) / (2 : ℂ) ^ n =
        (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
          ((weightDn m : ℝ) : ℂ) * E_full m) / (2 : ℂ) ^ n -
        (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
          ((weightDn m : ℝ) : ℂ) * E_full m) / (2 : ℂ) ^ n := by
      rw [← sub_div]; congr 1; rw [eq_sub_iff_add_eq]
      have hcongr : ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
            ((weightDn m : ℝ) : ℂ) * E_term m =
          ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
            ((weightDn m : ℝ) : ℂ) * E_full m :=
        Finset.sum_congr rfl fun m hm => by
          rw [hE_full_eq_odd m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2.2.2]
      rw [hcongr, add_comm, ← Finset.sum_union]
      · congr 1; ext m; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; by_cases h : m % 2 = 0
          · exact Or.inl ⟨h1, h2, h3, h⟩
          · exact Or.inr ⟨h1, h2, h3, by omega⟩
      · rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    have heven_full :
        ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
            ((weightDn m : ℝ) : ℂ) * E_full m) / (2 : ℂ) ^ n‖ ≤
          Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
      set M_sc := Real.exp ((Mterm : ℝ) * B)
      have hM_pos : 0 < M_sc := Real.exp_pos _
      have hsc := even_part_bound (n := n) L U (fun m => (M_sc : ℂ)⁻¹ * E_full m) (fun m => by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hM_pos)]
        exact (inv_mul_le_iff₀ hM_pos).mpr (by simpa using hE_full_norm m))
      have hrew : ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
            ((weightDn m : ℝ) : ℂ) * E_full m) / (2 : ℂ) ^ n‖ =
          M_sc * ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
            ((weightDn m : ℝ) : ℂ) * ((M_sc : ℂ)⁻¹ * E_full m)) / (2 : ℂ) ^ n‖ := by
        rw [← Real.norm_of_nonneg (le_of_lt hM_pos), ← Complex.norm_real, ← norm_mul,
          mul_div_assoc', Finset.mul_sum]
        congr 1; congr 1; refine Finset.sum_congr rfl fun m _ => ?_
        have hne : (M_sc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hM_pos)
        have hnorm : ((‖(M_sc : ℂ)‖ : ℝ) : ℂ) = (M_sc : ℂ) := by
          rw [Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
        try simp only [hnorm]
        field_simp [hne]
      rw [hrew]
      have h1 : M_sc * ((n : ℝ) / (2 : ℝ) ^ n) ≤ Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
        have hZ_le : Z n ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
          unfold Z; exact div_le_self (by positivity) (Real.one_le_rpow hlog_ge1 (by norm_num))
        have hB_le : B ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
          le_trans (div_le_self (le_of_lt (Z_pos hn1)) (by exact_mod_cast (show 1 ≤ E_eta by omega))) hZ_le
        have hMtB : ((Mterm : ℝ) + 1) * B ≤ (n : ℝ) / 4 := by
          have hMt_R : (Mterm : ℝ) + 1 ≤ (R : ℝ) := by
            have : Mterm + 1 ≤ R := by
              have hE : 1 ≤ E_eta := by dsimp only [E_eta]; omega
              have hMt : Mterm = massBudget (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d) := rfl
              dsimp only [R, descentBase]
              refine le_trans ?_ (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) hE))
              omega
            exact_mod_cast this
          have h4R : 4 * (R : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
            have hR16 : (R : ℝ) ^ 16 ≤ (n : ℝ) := by exact_mod_cast hn_large
            have hR12 : (R : ℝ) ^ 12 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
              calc (R : ℝ) ^ 12 = ((R : ℝ) ^ (16 : ℕ)) ^ (3 / 4 : ℝ) := by
                    rw [← Real.rpow_natCast ((R : ℝ)) 16, ← Real.rpow_mul (by positivity)]; norm_num
                _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hR16 (by norm_num)
            have hR4 : (4 : ℝ) ≤ (R : ℝ) := by
              have : (2 ^ 18 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge
              linarith
            have hR1 : (1 : ℝ) ≤ (R : ℝ) := by linarith
            calc 4 * (R : ℝ) ≤ (R : ℝ) * (R : ℝ) := mul_le_mul_of_nonneg_right hR4 (by linarith)
              _ = (R : ℝ) ^ 2 := by ring
              _ ≤ (R : ℝ) ^ 12 := pow_le_pow_right₀ hR1 (by norm_num)
              _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) := hR12
          have : 4 * (((Mterm : ℝ) + 1) * B) ≤ (n : ℝ) := by
            calc 4 * (((Mterm : ℝ) + 1) * B) = (4 * ((Mterm : ℝ) + 1)) * B := by ring
              _ ≤ (4 * (R : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) :=
                  mul_le_mul (by linarith) hB_le (le_of_lt hB_pos) (by positivity)
              _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
                  mul_le_mul_of_nonneg_right h4R (by positivity)
              _ = (n : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
          linarith
        have h2n : (n : ℝ) / (2 : ℝ) ^ n ≤ Real.exp (-(n : ℝ) / 4) := by
          rw [div_le_iff₀ (by positivity)]
          have h1' : (n : ℝ) ≤ Real.exp ((n : ℝ) / 4) := by
            have hn' : (2 ^ 18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge218
            exact q_le_exp_quarter (by linarith)
          have h2' : Real.exp ((n : ℝ) / 2) ≤ (2 : ℝ) ^ n := by
            exact q_exp_half_le_two_pow n
          calc (n : ℝ) ≤ Real.exp ((n : ℝ) / 4) := h1'
            _ = Real.exp (-(n : ℝ) / 4) * Real.exp ((n : ℝ) / 2) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-(n : ℝ) / 4) * (2 : ℝ) ^ n :=
                mul_le_mul_of_nonneg_left h2' (le_of_lt (Real.exp_pos _))
        calc M_sc * ((n : ℝ) / (2 : ℝ) ^ n)
            ≤ Real.exp ((Mterm : ℝ) * B) * Real.exp (-(n : ℝ) / 4) :=
              mul_le_mul_of_nonneg_left h2n (le_of_lt hM_pos)
          _ = Real.exp ((Mterm : ℝ) * B - (n : ℝ) / 4) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp (-B) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
              have hB2 : Z n / (2 * (E_eta : ℝ)) = B / 2 := by dsimp only [B]; ring
              exact Real.exp_le_exp.mpr (by rw [hB2]; linarith [hB_pos])
      exact le_trans (mul_le_mul_of_nonneg_left hsc (le_of_lt hM_pos)) h1
    have hfull_bound :
        ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
            ((weightDn m : ℝ) : ℂ) * E_full m) / (2 : ℂ) ^ n‖ ≤
          (C_gap_nat : ℝ) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
      let maskSet : Finset (Finset ℕ) :=
        (Finset.Ico k₀ u₀).powerset.filter (fun S' => S'.card ≤ K_card)
      let cellTerm (z : Label) (S' : Finset ℕ) (m : ℕ) : ℂ :=
        if hz : z ∈ cells n l₀ then
          let terms := Classical.choose (hE_term_rep z hz)
          have hsp := Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))
          ∑ α ∈ terms,
            if hα : α ∈ terms then
              let hterm := (hsp.2.1 α hα).2 rfl
              let c_α := Classical.choose hterm
              let endMask := Classical.choose (Classical.choose_spec hterm)
              let S_α := Classical.choose (Classical.choose_spec (Classical.choose_spec hterm))
              if S_α = S' then c_α * walshChar endMask (bits n m) else 0
            else 0
        else 0
      have hfourier : ∀ S' ∈ maskSet,
          ∃ a_S : ℕ → ℂ,
            (∑ j ∈ range (2 ^ u₀), ‖a_S j‖ ≤ ((2 * u₀ : ℝ)) ^ S'.card) ∧
            (∀ m : ℕ, midWalsh S' m = ∑ j ∈ range (2 ^ u₀), a_S j * eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) := by
        intro S' hS'
        apply midWalsh_fourier_expansion S'
        intro r hr
        exact (Finset.mem_Ico.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS').1) hr)).2
      have hE_full_decomp : ∀ m < 2 ^ n,
          E_full m = ∑ S' ∈ maskSet,
            if hS' : S' ∈ maskSet then
              ∑ j ∈ range (2 ^ u₀),
                Classical.choose (hfourier S' hS') j *
                  cellTerm (label n l₀ m) S' m *
                  eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)
            else 0 := by
        intro m hm'
        set z := label n l₀ m
        have hz : z ∈ cells n l₀ :=
          Finset.mem_image_of_mem _ (Finset.mem_range.mpr hm')
        dsimp only [E_full]; rw [dif_pos hm', dif_pos hz]
        set terms := Classical.choose (hE_term_rep z hz)
        have hsp := Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))
        have h1 : ∀ S' ∈ maskSet,
            (if hS' : S' ∈ maskSet then
              ∑ j ∈ range (2 ^ u₀),
                Classical.choose (hfourier S' hS') j *
                  cellTerm z S' m *
                  eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)
            else 0) = cellTerm z S' m * midWalsh S' m := by
          intro S' hS'; rw [dif_pos hS', (Classical.choose_spec (hfourier S' hS')).2 m, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [Finset.sum_congr rfl h1]
        have h2 : ∑ S' ∈ maskSet, cellTerm z S' m * midWalsh S' m =
            ∑ α ∈ terms,
              if hα : α ∈ terms then
                let hterm := (hsp.2.1 α hα).2 rfl
                let c_α := Classical.choose hterm
                let endMask := Classical.choose (Classical.choose_spec hterm)
                let S_α := Classical.choose (Classical.choose_spec (Classical.choose_spec hterm))
                c_α * walshChar endMask (bits n m) * midWalsh S_α m
              else 0 := by
          have hexp_ct : ∀ S' ∈ maskSet, cellTerm z S' m * midWalsh S' m =
              ∑ α ∈ terms,
                if hα : α ∈ terms then
                  let hterm := (hsp.2.1 α hα).2 rfl
                  let c_α := Classical.choose hterm
                  let endMask := Classical.choose (Classical.choose_spec hterm)
                  let S_α := Classical.choose (Classical.choose_spec (Classical.choose_spec hterm))
                  if S_α = S' then c_α * walshChar endMask (bits n m) * midWalsh S' m else 0
                else 0 := by
            intro S' _; dsimp only [cellTerm]; rw [dif_pos hz, Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => by split_ifs <;> ring
          rw [Finset.sum_congr rfl hexp_ct, Finset.sum_comm]
          refine Finset.sum_congr rfl fun α hα => ?_; rw [dif_pos hα]
          let hterm := (hsp.2.1 α hα).2 rfl
          let S_α := Classical.choose (Classical.choose_spec (Classical.choose_spec hterm))
          have hS_sp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hterm))
          have hS_mem : S_α ∈ maskSet :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS_sp.2.2.1, Nat.le_floor hS_sp.2.2.2.1⟩
          rw [Finset.sum_eq_single S_α]
          · dsimp only [cellTerm, S_α, hterm]; rw [dif_pos hα, if_pos rfl]
          · intro S' _ hne; dsimp only [cellTerm, S_α, hterm]; rw [dif_pos hα, if_neg (Ne.symm hne)]
          · intro hnot; exact absurd hS_mem hnot
        rw [h2]; refine Finset.sum_congr rfl fun α hα => ?_; rw [dif_pos hα]
        exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ((hsp.2.1 α hα).2 rfl)))).2.2.2.2.2 m hm'
      have hterm_Sj : ∀ S' ∈ maskSet, ∀ j ∈ range (2 ^ u₀),
          ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
              ((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n‖ ≤
            Real.exp ((Mterm : ℝ) * B) * (C_gap * Real.exp (-c_gap * gapY n)) := by
        intro S' _ j _
        let ι_fn (z : Label) : Finset ℕ :=
          if hz : z ∈ cells n l₀ then Classical.choose (hE_term_rep z hz) else ∅
        let c_fn (z : Label) (α : ℕ) : ℂ :=
          if hz : z ∈ cells n l₀ then
            let terms := Classical.choose (hE_term_rep z hz)
            have hsp := Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))
            if hα : α ∈ terms then
              let hterm := (hsp.2.1 α hα).2 rfl
              let S_α := Classical.choose (Classical.choose_spec (Classical.choose_spec hterm))
              if S_α = S' then Classical.choose hterm else 0
            else 0
          else 0
        let v_fn (z : Label) (α : ℕ) : ℂ :=
          if hz : z ∈ cells n l₀ then
            let terms := Classical.choose (hE_term_rep z hz)
            have hsp := Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))
            if hα : α ∈ terms then
              let hterm := (hsp.2.1 α hα).2 rfl
              let endMask := Classical.choose (Classical.choose_spec hterm)
              (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ label n l₀ m = z),
                ((weightDn m : ℝ) : ℂ) * walshChar endMask (bits n m) *
                  eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n
            else 0
          else 0
        have hrew : (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
              ((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n =
            ∑ z ∈ cells n l₀, ∑ α ∈ ι_fn z, c_fn z α * v_fn z α := by
          have hpart_m : (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                  eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) =
              ∑ z ∈ cells n l₀, ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ label n l₀ m = z),
                ((weightDn m : ℝ) : ℂ) * cellTerm z S' m *
                  eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := label n l₀) (t := cells n l₀)]
            · refine Finset.sum_congr rfl fun z _ => ?_
              have hfilt : ((range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U)).filter (fun m => label n l₀ m = z) =
                  (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ label n l₀ m = z) := by ext m; simp [and_assoc]
              rw [hfilt]; refine Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.mp hm).2.2.2]
            · intro m hm
              exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hm).1
          rw [hpart_m, Finset.sum_div]
          refine Finset.sum_congr rfl fun z hz => ?_
          dsimp only [ι_fn, c_fn, v_fn, cellTerm]; simp_rw [dif_pos hz]
          set terms := Classical.choose (hE_term_rep z hz)
          have hsp := Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))
          rw [Finset.sum_div]
          have h1 : ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ label n l₀ m = z),
                (((weightDn m : ℝ) : ℂ) *
                  (∑ α ∈ terms,
                    if hα : α ∈ terms then
                      let hterm := (hsp.2.1 α hα).2 rfl
                      let c_α := Classical.choose hterm
                      let endMask := Classical.choose (Classical.choose_spec hterm)
                      let S_α := Classical.choose (Classical.choose_spec (Classical.choose_spec hterm))
                      if S_α = S' then c_α * walshChar endMask (bits n m) else 0
                    else 0) * eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n =
              ∑ α ∈ terms,
                if hα : α ∈ terms then
                  let hterm := (hsp.2.1 α hα).2 rfl
                  let c_α := Classical.choose hterm
                  let endMask := Classical.choose (Classical.choose_spec hterm)
                  let S_α := Classical.choose (Classical.choose_spec (Classical.choose_spec hterm))
                  (if S_α = S' then c_α else 0) *
                    ((∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ label n l₀ m = z),
                      ((weightDn m : ℝ) : ℂ) * walshChar endMask (bits n m) *
                        eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n)
                else 0 := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α hα => ?_
            simp only [dif_pos hα, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            split_ifs <;> ring
          clear h1
          simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α hα => ?_
          simp only [dif_pos hα, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs <;> ring
        rw [hrew]
        apply norm_sum_l1_le_of_uniform (Z_set := cells n l₀) (ι := ι_fn) (c := c_fn) (A := v_fn)
          (M := Real.exp ((Mterm : ℝ) * B)) (ε := C_gap * Real.exp (-c_gap * gapY n))
          (Real.exp_pos _) (by positivity)
        · intro z hz; dsimp only [ι_fn]; rw [dif_pos hz]
          set terms := Classical.choose (hE_term_rep z hz)
          set T := Classical.choose (Classical.choose_spec (hE_term_rep z hz))
          have hsp := Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))
          have hm_le : massBudget Mbox pos_f ≤ Mterm := by
            have hm_mono : ∀ a b, a ≤ b → massBudget Mbox a ≤ massBudget Mbox b := by
              intro a b hab; induction hab with
              | refl => exact le_rfl
              | @step c _ ih => simp only [massBudget]; omega
            exact hm_mono pos_f Ttot hpos_f_le_Ttot
          calc ∑ α ∈ terms, ‖c_fn z α‖
              ≤ ∑ α ∈ terms, ‖(T α).coeff‖ := by
                refine Finset.sum_le_sum fun α hα => ?_
                dsimp only [c_fn]; rw [dif_pos hz, dif_pos hα]; split_ifs
                · exact le_of_eq (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ((hsp.2.1 α hα).2 rfl)))).1
                · simp
            _ ≤ Real.exp ((massBudget Mbox pos_f : ℝ) * B) := hsp.1
            _ ≤ Real.exp ((Mterm : ℝ) * B) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) (le_of_lt hB_pos))
        · intro sc α_ch hsc hα_ch
          let mask_ch : Label → Word n := fun z =>
            if hz : z ∈ cells n l₀ then
              let terms := Classical.choose (hE_term_rep z hz)
              have hsp := Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))
              if hα : α_ch z ∈ terms then
                Classical.choose (Classical.choose_spec ((hsp.2.1 (α_ch z) hα).2 rfl))
              else 0
            else 0
          let sc_ch : Label → ℂ := fun z =>
            if hz : z ∈ cells n l₀ then
              if α_ch z ∈ Classical.choose (hE_term_rep z hz) then sc z else 0
            else 0
          have hsc_ch : ∀ z ∈ cells n l₀, ‖sc_ch z‖ ≤ 1 := by
            intro z hz; dsimp only [sc_ch]; rw [dif_pos hz]; split_ifs
            · exact hsc z hz
            · simp
          have hmask_ch : ∀ z ∈ cells n l₀, ∀ i : Fin n, k₀ ≤ i.val → i.val < u₀ → mask_ch z i = 0 := by
            intro z hz i hi1 hi2; dsimp only [mask_ch]; rw [dif_pos hz]; split_ifs with hα
            · exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
                (((Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))).2.1 (α_ch z) hα).2 rfl)))).2.1 i hi1 hi2
            · rfl
          have hwt_ch : ∀ z ∈ cells n l₀,
              ((Finset.univ.filter (fun i : Fin n => mask_ch z i ≠ 0)).card : ℝ) ≤ Kw * Z n := by
            intro z hz
            have hW : (Wterm : ℝ) ≤ Kw := hKw
            have hEge : (1 : ℝ) ≤ (E_eta : ℝ) := by exact_mod_cast (show 1 ≤ E_eta by dsimp only [E_eta]; omega)
            have hZnn : 0 ≤ Z n := le_of_lt (Z_pos hn1)
            have hBZ : B ≤ Z n := div_le_self hZnn hEge
            have hWnn : (0 : ℝ) ≤ (Wterm : ℝ) := Nat.cast_nonneg _
            by_cases hα : α_ch z ∈ Classical.choose (hE_term_rep z hz)
            · have hb := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
                (((Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))).2.1 (α_ch z) hα).2 rfl)))).2.2.2.2.1
              have hmeq : mask_ch z = Classical.choose (Classical.choose_spec
                  (((Classical.choose_spec (Classical.choose_spec (hE_term_rep z hz))).2.1 (α_ch z) hα).2 rfl)) := by
                dsimp only [mask_ch]; rw [dif_pos hz, dif_pos hα]
              rw [hmeq]
              calc _ ≤ (Wterm : ℝ) * B := hb
                _ ≤ Kw * Z n := mul_le_mul hW hBZ (le_of_lt hB_pos) (le_trans hWnn hW)
            · have hmeq : mask_ch z = 0 := by dsimp only [mask_ch]; rw [dif_pos hz, dif_neg hα]
              have h0 : (Finset.univ.filter (fun i : Fin n => (0 : Word n) i ≠ 0)) = ∅ := by
                ext i; simp
              rw [hmeq, h0, Finset.card_empty, Nat.cast_zero]
              exact mul_nonneg (le_trans hWnn hW) hZnn
          have hgap := hgap_spec n hn1 l₀ hl₀_gap hl₀_half sc_ch mask_ch hsc_ch hmask_ch hwt_ch L U (j : ℤ) hL hLU hU
          have heq_gap : ∑ z ∈ cells n l₀, sc z * v_fn z (α_ch z) =
              (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) *
                  (sc_ch (label n l₀ m) * walshChar (mask_ch (label n l₀ m)) (bits n m)) *
                  eC ((((j : ℤ) : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := label n l₀) (t := cells n l₀)]
            · rw [Finset.sum_div]; refine Finset.sum_congr rfl fun z hz => ?_
              have hfilt : ((range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U)).filter (fun m => label n l₀ m = z) =
                  (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ label n l₀ m = z) := by ext m; simp [and_assoc]
              rw [hfilt]; dsimp only [v_fn]; rw [dif_pos hz]
              by_cases hα : α_ch z ∈ Classical.choose (hE_term_rep z hz)
              · rw [dif_pos hα, mul_div_assoc', Finset.mul_sum]; congr 1
                refine Finset.sum_congr rfl fun m hm => ?_
                rw [(Finset.mem_filter.mp hm).2.2.2]
                dsimp only [sc_ch, mask_ch]; simp only [dif_pos hz]
                split_ifs with hc
                · push_cast; ring_nf
                · first
                  | exact absurd hα hc
                  | (have hα' := hα; simp only [dif_pos hz] at hα'; exact absurd hα' hc)
                  | (have hα' := hα; simp only [] at hα'; exact absurd hα' hc)
                  | (exfalso; simp only [dif_pos hz] at hc; exact hc hα)
                  | (exfalso; simp only [] at hc; exact hc hα)
              · rw [dif_neg hα, mul_zero]; symm; rw [div_eq_zero_iff]; left
                refine Finset.sum_eq_zero fun m hm => ?_
                rw [(Finset.mem_filter.mp hm).2.2.2]
                dsimp only [sc_ch]; rw [dif_pos hz, if_neg hα]; simp
            · intro m hm
              exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hm).1
          rw [heq_gap]; exact hgap
      have hsum_full :
          (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
            ((weightDn m : ℝ) : ℂ) * E_full m) / (2 : ℂ) ^ n =
          ∑ S' ∈ maskSet, if hS' : S' ∈ maskSet then
            ∑ j ∈ range (2 ^ u₀), Classical.choose (hfourier S' hS') j *
              ((∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                  eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n)
          else 0 := by
        have h1 : ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
              ((weightDn m : ℝ) : ℂ) * E_full m =
            ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
              ∑ S' ∈ maskSet, if hS' : S' ∈ maskSet then
                ∑ j ∈ range (2 ^ u₀), Classical.choose (hfourier S' hS') j *
                  (((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                    eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀))
              else 0 := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [hE_full_decomp m (Finset.mem_range.mp (Finset.mem_filter.mp hm).1), Finset.mul_sum]
          refine Finset.sum_congr rfl fun S' hS' => ?_
          rw [dif_pos hS', dif_pos hS', Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1, Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun S' hS' => ?_; simp only [dif_pos hS']
        have h2 : ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
              (∑ j ∈ range (2 ^ u₀), Classical.choose (hfourier S' hS') j *
                (((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                  eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀))) =
            ∑ j ∈ range (2 ^ u₀), Classical.choose (hfourier S' hS') j *
              ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                  eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        rw [h2, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_full]
      have hcard_mask : (maskSet.card : ℝ) ≤ (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) := by
        have hIco_le : (Finset.Ico k₀ u₀).card ≤ n := by rw [Nat.card_Ico]; omega
        have hc := card_powerset_le (Finset.Ico k₀ u₀) n K_card hIco_le
        have h1 : (maskSet.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ K_card := by exact_mod_cast hc
        have h2 : ((n + 1 : ℕ) : ℝ) ^ K_card ≤ (2 * (n : ℝ)) ^ K_card :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show n + 1 ≤ 2 * n by omega)) K_card
        have h3 : (2 * (n : ℝ)) ^ K_card = (2 * (n : ℝ)) ^ (K_card : ℝ) := (Real.rpow_natCast _ _).symm
        have h4 : (2 * (n : ℝ)) ^ (K_card : ℝ) ≤ (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ 2 * n by omega))
            (Nat.floor_le (by positivity))
        exact le_trans h1 (le_trans h2 (h3 ▸ h4))
      have hnorm_tot : ‖∑ S' ∈ maskSet, if hS' : S' ∈ maskSet then
            ∑ j ∈ range (2 ^ u₀), Classical.choose (hfourier S' hS') j *
              ((∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                  eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n) else 0‖ ≤
          (maskSet.card : ℝ) * (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) *
            (Real.exp ((Mterm : ℝ) * B) * (C_gap * Real.exp (-c_gap * gapY n))) := by
        calc ‖_‖ ≤ ∑ S' ∈ maskSet, ‖if hS' : S' ∈ maskSet then
                ∑ j ∈ range (2 ^ u₀), Classical.choose (hfourier S' hS') j *
                  ((∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                    ((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                      eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n) else 0‖ := norm_sum_le _ _
          _ ≤ ∑ _S' ∈ maskSet, (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) *
                (Real.exp ((Mterm : ℝ) * B) * (C_gap * Real.exp (-c_gap * gapY n))) := by
              refine Finset.sum_le_sum fun S' hS' => ?_; rw [dif_pos hS']
              have hfl1 := (Classical.choose_spec (hfourier S' hS')).1
              have h2u_le : (2 * (u₀ : ℝ)) ^ S'.card ≤ (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) := by
                have hu_le_n : (2 * (u₀ : ℝ)) ≤ 2 * (n : ℝ) := by exact_mod_cast (show 2 * u₀ ≤ 2 * n by omega)
                have h1 : (2 * (u₀ : ℝ)) ^ S'.card ≤ (2 * (n : ℝ)) ^ S'.card :=
                  pow_le_pow_left₀ (by positivity) hu_le_n S'.card
                have h2 : (2 * (n : ℝ)) ^ S'.card = (2 * (n : ℝ)) ^ (S'.card : ℝ) := (Real.rpow_natCast _ _).symm
                have hS_le : (S'.card : ℝ) ≤ (Wterm : ℝ) * B :=
                  le_trans (by exact_mod_cast (Finset.mem_filter.mp hS').2) (Nat.floor_le (by positivity))
                exact le_trans h1 (h2 ▸ Real.rpow_le_rpow_of_exponent_le
                  (by exact_mod_cast (show 1 ≤ 2 * n by omega)) hS_le)
              calc ‖∑ j ∈ range (2 ^ u₀), _‖
                  ≤ ∑ j ∈ range (2 ^ u₀), ‖Classical.choose (hfourier S' hS') j‖ *
                      ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                        ((weightDn m : ℝ) : ℂ) * cellTerm (label n l₀ m) S' m *
                          eC (((j : ℝ) * (m : ℝ)) / (2 : ℝ) ^ u₀)) / (2 : ℂ) ^ n‖ :=
                    le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => le_of_eq (norm_mul _ _))
                _ ≤ ∑ j ∈ range (2 ^ u₀), ‖Classical.choose (hfourier S' hS') j‖ *
                      (Real.exp ((Mterm : ℝ) * B) * (C_gap * Real.exp (-c_gap * gapY n))) :=
                    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hterm_Sj S' hS' j hj) (norm_nonneg _)
                _ = (∑ j ∈ range (2 ^ u₀), ‖Classical.choose (hfourier S' hS') j‖) *
                      (Real.exp ((Mterm : ℝ) * B) * (C_gap * Real.exp (-c_gap * gapY n))) :=
                    (Finset.sum_mul _ _ _).symm
                _ ≤ (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) *
                      (Real.exp ((Mterm : ℝ) * B) * (C_gap * Real.exp (-c_gap * gapY n))) :=
                    mul_le_mul_of_nonneg_right (le_trans hfl1 h2u_le) (by positivity)
          _ = (maskSet.card : ℝ) * ((2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) *
                (Real.exp ((Mterm : ℝ) * B) * (C_gap * Real.exp (-c_gap * gapY n)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = _ := by ring
      have hexp_final :
          (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) * (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) *
            Real.exp ((Mterm : ℝ) * B) * Real.exp (-c_gap * gapY n) ≤
          Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
        have hrpow_exp : (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) =
            Real.exp ((Wterm : ℝ) * B * Real.log (2 * (n : ℝ))) := by
          rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring
        rw [hrpow_exp, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hE_pos : (0 : ℝ) < (E_eta : ℝ) := by positivity
        have hgap_pos : 0 < gapY n := by rw [← Z_mul_log hn1]; exact mul_pos (Z_pos hn1) (by linarith)
        have hgap_id : B * Real.log (2 * (n : ℝ)) = gapY n / (E_eta : ℝ) := by
          dsimp only [B]; rw [div_mul_eq_mul_div, Z_mul_log hn1]
        have hMt_le : (Mterm : ℝ) * B ≤ (Mterm : ℝ) * (B * Real.log (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (le_of_lt hB_pos) hlog_ge1) (by positivity)
        have hc1 : 1 ≤ c_gap * (c_gap_inv : ℝ) := by rwa [div_le_iff₀ hc_gap, mul_comm] at hcg
        have hE_def : (E_eta : ℝ) = 4 * (c_gap_inv : ℝ) * ((Mterm : ℝ) + 4 * (Wterm : ℝ) + 9) + 4 := by
          dsimp only [E_eta, Mterm, Wterm, b0, Ttot, Mbox]; push_cast; ring
        have hE_ge_c : 4 * ((Mterm : ℝ) + 4 * (Wterm : ℝ) + 9) ≤ c_gap * (E_eta : ℝ) := by
          have h1 : 4 * ((Mterm : ℝ) + 4 * (Wterm : ℝ) + 9) * 1 ≤
              4 * ((Mterm : ℝ) + 4 * (Wterm : ℝ) + 9) * (c_gap * (c_gap_inv : ℝ)) :=
            mul_le_mul_of_nonneg_left hc1 (by positivity)
          calc 4 * ((Mterm : ℝ) + 4 * (Wterm : ℝ) + 9)
              ≤ 4 * ((Mterm : ℝ) + 4 * (Wterm : ℝ) + 9) * (c_gap * (c_gap_inv : ℝ)) := by linarith
            _ = c_gap * (4 * (c_gap_inv : ℝ) * ((Mterm : ℝ) + 4 * (Wterm : ℝ) + 9)) := by ring
            _ ≤ c_gap * (4 * (c_gap_inv : ℝ) * ((Mterm : ℝ) + 4 * (Wterm : ℝ) + 9) + 4) := by
                apply mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hc_gap)
            _ = c_gap * (E_eta : ℝ) := by rw [← hE_def]
        have hpart1 : ((Mterm : ℝ) + 2 * (Wterm : ℝ)) * (gapY n / (E_eta : ℝ)) ≤ (c_gap / 4) * gapY n := by
          rw [mul_div_assoc', div_le_iff₀ hE_pos]
          have hMW_le : (Mterm : ℝ) + 2 * (Wterm : ℝ) ≤ (Mterm : ℝ) + 4 * (Wterm : ℝ) + 9 := by
            have : (0 : ℝ) ≤ (Wterm : ℝ) := by positivity
            linarith
          calc ((Mterm : ℝ) + 2 * (Wterm : ℝ)) * gapY n
              ≤ ((Mterm : ℝ) + 4 * (Wterm : ℝ) + 9) * gapY n :=
                mul_le_mul_of_nonneg_right hMW_le (le_of_lt hgap_pos)
            _ ≤ (c_gap * (E_eta : ℝ) / 4) * gapY n :=
                mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hgap_pos)
            _ = (c_gap / 4) * gapY n * (E_eta : ℝ) := by ring
        have hZ_le_gap : Z n ≤ gapY n := by
          rw [← Z_mul_log hn1]; exact le_mul_of_one_le_right (le_of_lt (Z_pos hn1)) hlog_ge1
        have hcE : 4 ≤ c_gap * (E_eta : ℝ) := by
          have : (0 : ℝ) ≤ (Mterm : ℝ) + 4 * (Wterm : ℝ) := by positivity
          linarith
        have hpart2 : Z n / (2 * (E_eta : ℝ)) ≤ (3 / 4 : ℝ) * c_gap * gapY n := by
          rw [div_le_iff₀ (by positivity)]
          calc Z n ≤ gapY n := hZ_le_gap
            _ ≤ gapY n * (1.5 * (c_gap * (E_eta : ℝ))) := by
                apply le_mul_of_one_le_right (le_of_lt hgap_pos); linarith
            _ = (3 / 4 : ℝ) * c_gap * gapY n * (2 * (E_eta : ℝ)) := by ring
        calc (Wterm : ℝ) * B * Real.log (2 * (n : ℝ)) + (Wterm : ℝ) * B * Real.log (2 * (n : ℝ)) +
              (Mterm : ℝ) * B + (-c_gap * gapY n)
            ≤ 2 * ((Wterm : ℝ) * (B * Real.log (2 * (n : ℝ)))) +
                (Mterm : ℝ) * (B * Real.log (2 * (n : ℝ))) - c_gap * gapY n := by linarith
          _ = ((Mterm : ℝ) + 2 * (Wterm : ℝ)) * (gapY n / (E_eta : ℝ)) - c_gap * gapY n := by
              rw [hgap_id]; ring
          _ ≤ (c_gap / 4) * gapY n - c_gap * gapY n := by linarith
          _ = -((3 / 4 : ℝ) * c_gap * gapY n) := by ring
          _ ≤ -(Z n / (2 * (E_eta : ℝ))) := by linarith
      calc ‖_‖ ≤ (maskSet.card : ℝ) * (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) *
              (Real.exp ((Mterm : ℝ) * B) * (C_gap * Real.exp (-c_gap * gapY n))) := hnorm_tot
        _ ≤ (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) * (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) *
              (Real.exp ((Mterm : ℝ) * B) * (C_gap * Real.exp (-c_gap * gapY n))) := by gcongr
        _ = C_gap * ((2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) * (2 * (n : ℝ)) ^ ((Wterm : ℝ) * B) *
              Real.exp ((Mterm : ℝ) * B) * Real.exp (-c_gap * gapY n)) := by ring
        _ ≤ (C_gap_nat : ℝ) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) :=
            mul_le_mul hCg hexp_final (by positivity) (by positivity)
    rw [hsplit_full]
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ (C_gap_nat : ℝ) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) +
            Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := add_le_add hfull_bound heven_full
      _ = ((C_gap_nat : ℝ) + 1) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by ring
  have hodd_bound :
      ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((weightDn m : ℝ) : ℂ) * v (label n e_init m) * phaseAt (P (label n e_init m)) m) /
        (2 : ℂ) ^ n‖ ≤
        ((C_gap_nat : ℝ) + 3) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
    have hsplit_odd :
        (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((weightDn m : ℝ) : ℂ) * v (label n e_init m) * phaseAt (P (label n e_init m)) m) /
        (2 : ℂ) ^ n =
        (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((weightDn m : ℝ) : ℂ) * (f_orig m - E_term m)) / (2 : ℂ) ^ n +
        (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((weightDn m : ℝ) : ℂ) * E_term m) / (2 : ℂ) ^ n := by
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m < 2 ^ n := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      simp only [f_orig, if_pos hm']; ring
    rw [hsplit_odd]
    have hB_half : Real.exp (-B) ≤ Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
      have hB2 : Z n / (2 * (E_eta : ℝ)) = B / 2 := by dsimp only [B]; ring
      exact Real.exp_le_exp.mpr (by rw [hB2]; linarith [hB_pos])
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ Real.exp (-B) + ((C_gap_nat : ℝ) + 1) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) :=
          add_le_add hhigh_le hterm_odd_bound
      _ ≤ ((C_gap_nat : ℝ) + 3) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
          have hexp_pos := le_of_lt (Real.exp_pos (-(Z n / (2 * (E_eta : ℝ)))))
          linarith
  have hsplit_eo :
      (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
        ((weightDn m : ℝ) : ℂ) * v (label n e_init m) * phaseAt (P (label n e_init m)) m) =
      (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 0),
        ((weightDn m : ℝ) : ℂ) * v (label n e_init m) * phaseAt (P (label n e_init m)) m) +
      (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
        ((weightDn m : ℝ) : ℂ) * v (label n e_init m) * phaseAt (P (label n e_init m)) m) := by
    rw [← Finset.sum_union]
    · congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2, h3⟩; by_cases h : m % 2 = 0
        · exact Or.inl ⟨h1, h2, h3, h⟩
        · exact Or.inr ⟨h1, h2, h3, by omega⟩
      · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩
    · rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  rw [hsplit_eo, add_div]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (n : ℝ) / (2 : ℝ) ^ n + ((C_gap_nat : ℝ) + 3) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) :=
        add_le_add heven_le' hodd_bound
    _ ≤ ((C_gap_nat : ℝ) + 4) * Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
        have h1 : (n : ℝ) / (2 : ℝ) ^ n ≤ Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
          have hZ_le : Z n ≤ (n : ℝ) := by
            unfold Z
            have hn' : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 64 ≤ n by omega)
            have hden : 1 ≤ Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) := Real.one_le_rpow hlog_ge1 (by norm_num)
            have hnum : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
              calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
                _ = (n : ℝ) := Real.rpow_one _
            calc (n : ℝ) ^ (1 / 4 : ℝ) / Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ)
                ≤ (n : ℝ) / 1 := div_le_div₀ (by linarith) hnum (by norm_num) hden
              _ = (n : ℝ) := div_one _
          have hE_ge : (4 : ℝ) ≤ (E_eta : ℝ) := by exact_mod_cast (show 4 ≤ E_eta by omega)
          have hexp_ge : Real.exp (-(n : ℝ) / 8) ≤ Real.exp (-(Z n / (2 * (E_eta : ℝ)))) := by
            apply Real.exp_le_exp.mpr
            have hdiv : Z n / (2 * (E_eta : ℝ)) ≤ (n : ℝ) / 8 := by
              calc Z n / (2 * (E_eta : ℝ)) ≤ (n : ℝ) / (2 * 4) :=
                    div_le_div₀ (by positivity) hZ_le (by positivity) (by linarith)
                _ = (n : ℝ) / 8 := by ring
            linarith
          have h2n : (n : ℝ) / (2 : ℝ) ^ n ≤ Real.exp (-(n : ℝ) / 8) := by
            rw [div_le_iff₀ (by positivity)]
            have hn' : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 64 ≤ n by omega)
            have h1' : (n : ℝ) ≤ Real.exp (3 * (n : ℝ) / 8) := by
              have hex := Real.sum_le_exp_of_nonneg (show 0 ≤ 3 * (n : ℝ) / 8 by positivity) 3
              have hterm2 : (n : ℝ) ≤ (3 * (n : ℝ) / 8) ^ 2 / 2 := by
                calc (n : ℝ) = (9 / 128 : ℝ) * (64 / (9 / 2 : ℝ)) * (n : ℝ) := by ring
                  _ ≤ (9 / 128 : ℝ) * (n : ℝ) * (n : ℝ) := by
                      have h64 : (64 / (9 / 2 : ℝ)) ≤ (n : ℝ) := by linarith
                      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h64 (by norm_num)) (Nat.cast_nonneg n)
                  _ = (3 * (n : ℝ) / 8) ^ 2 / 2 := by ring
              have hsum3 : (3 * (n : ℝ) / 8) ^ 2 / 2 ≤
                  ∑ i ∈ range 3, (3 * (n : ℝ) / 8) ^ i / (Nat.factorial i : ℝ) := by
                simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
                  Nat.factorial, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one]
                have h01 : (0 : ℝ) ≤ 1 + 3 * (n : ℝ) / 8 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
                linarith
              exact le_trans hterm2 (le_trans hsum3 hex)
            have h2' : Real.exp ((n : ℝ) / 2) ≤ (2 : ℝ) ^ n := by
              rw [show (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) by
                rw [← Real.log_pow, Real.exp_log (pow_pos (by norm_num) n)]]
              apply Real.exp_le_exp.mpr
              have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
              rw [div_eq_mul_one_div]
              exact mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg n)
            calc (n : ℝ) ≤ Real.exp (3 * (n : ℝ) / 8) := h1'
              _ = Real.exp (-(n : ℝ) / 8) * Real.exp ((n : ℝ) / 2) := by
                  rw [← Real.exp_add]; congr 1; ring
              _ ≤ Real.exp (-(n : ℝ) / 8) * (2 : ℝ) ^ n :=
                  mul_le_mul_of_nonneg_left h2' (le_of_lt (Real.exp_pos _))
          exact le_trans h2n hexp_ge
        linarith

/-! ## Section 6: Common-interval estimate via dyadic shell summation -/

/-- Zero-extension linear map `Word m →ₗ[ZMod 2] Word n` for `m ≤ n`. -/
def zeroExtendLin {m n : ℕ} (hmn : m ≤ n) : Word m →ₗ[ZMod 2] Word n where
  toFun x i := if h : i.val < m then x ⟨i.val, h⟩ else 0
  map_add' x y := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' a x := by funext i; simp only [Pi.smul_apply]; split_ifs <;> simp

lemma bits_zeroExtend {m n x : ℕ} (hmn : m ≤ n) (hx : x < 2 ^ m) :
    bits n x = zeroExtendLin hmn (bits m x) := by
  ext i
  unfold bits zeroExtendLin
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi : i.val < m
  · simp [hi]
  · simp only [hi, ↓reduceDIte]
    have htb : x.testBit i.val = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [htb]

set_option maxHeartbeats 1600000 in
/-- Common-interval bound on `[0, 2^n)` for `L_col = n / (3 * Ad1)`-cell-indexed rotations and phases
when `n ≥ 2 * descentN0`. -/
lemma common_interval_estimate
    {K_box W_samp K_samp : ℕ → ℕ}
    (hbox_spec : ∀ (j t smax : ℕ), 2 ≤ j → 1 ≤ t → t ≤ j → 2 ≤ smax →
      let M : ℝ := (K_box (Nat.pair j (Nat.pair t smax)) : ℝ) + 1
      ∀ (m s : Fin t → ℕ), (∀ b, 1 ≤ m b) → (∀ b, 2 ≤ s b ∧ s b ≤ smax) →
        ∀ P : Phase (totalLen m), degreeLE j P →
          cartesianBoxNorm m s (fun x => phaseVal P (concatCyclic m x)) ≤
            M * Real.exp (-(Lcost j (anchoredPhase m P) / M)))
    (hsamp_spec : ∀ (D mκ b₀ S : ℕ), 2 ≤ D →
      let κ : ℝ := 1 / ((mκ : ℝ) + 5)
      let w : ℝ := 1 / ((W_samp (Nat.pair D mκ) : ℝ) + 1)
      let M_const : ℝ := (K_samp (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1
      ∀ (n b l : ℕ) (lo hi : Fin b → ℕ),
        1 ≤ n → b ≤ b₀ → 1 ≤ l → (l : ℝ) ≤ w * (n : ℝ) + 1 → 2 * l ≤ n →
        (∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n ∧ ((hi j - lo j : ℕ) : ℝ) ≤ w * (n : ℝ) + 1) →
        (∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j) →
        ∀ (E : ℕ → ℂ) (M₀ M u : ℝ),
          0 ≤ M₀ → 0 ≤ M → 0 ≤ u → u ≤ 1 →
          (∀ m ∈ range (2 ^ n), m % 2 = 1 → ‖E m‖ ≤ M₀) →
          (∀ z ∈ cells n l,
            ∃ (ι : Finset ℕ) (coeff : ℕ → ℂ)
              (distT : ℕ → BlockTable lo hi)
              (numOther : ℕ → ℕ)
              (otherT : ∀ α : ℕ, Fin (numOther α) → BlockTable lo hi),
              (∑ α ∈ ι, ‖coeff α‖ ≤ M) ∧
              (∀ α ∈ ι,
                1 ≤ (distT α).t ∧
                BlockTableValid D (distT α) ∧
                (1 + numOther α ≤ S / 2) ∧
                (∀ r : Fin (distT α).t,
                  let j := (distT α).idx r
                  lo j < hi j ∧
                  κ * (n : ℝ) ≤ (lo j : ℝ) ∧
                  (hi j : ℝ) ≤ (1 - κ) * (n : ℝ)) ∧
                (∀ q : Fin (numOther α),
                  BlockTableValid D (otherT α q) ∧
                  ∃ r : Fin (distT α).t,
                    ∀ r' : Fin (otherT α q).t, (otherT α q).idx r' ≠ (distT α).idx r) ∧
                (∀ s : Fin (distT α).t → ℕ,
                  (∀ r, 2 ≤ s r ∧ s r ≤ S + 2 * D) →
                  cartesianBoxNorm (fun r => hi ((distT α).idx r) - lo ((distT α).idx r))
                    s (distT α).val ≤ u)) ∧
              (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n l m = z →
                E m = ∑ α ∈ ι, coeff α * evalBlockTable (distT α) m *
                  ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m)) →
          ∀ (L U : ℕ), 1 ≤ L → L ≤ U → U ≤ 2 ^ n →
            ∀ (W_fn : ℕ → ℝ),
              (W_fn = ArithmeticFunction.vonMangoldt ∨ W_fn = fun _ => (1 : ℝ)) →
              ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                  ((W_fn m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n‖ ≤
                M_const * (n : ℝ) ^ M_const *
                  (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const)))
    {a_gap c_gap C_gap : ℝ} (ha_gap : 0 < a_gap) (hc_gap : 0 < c_gap) (hC_gap : 0 < C_gap) {Kw : ℝ}
    (hgap_spec : ∀ n : ℕ, 1 ≤ n →
      let k := 8 * n / 25
      let u := 17 * n / 25
      let H : ℝ := (2 : ℝ) ^ u
      ∀ l : ℕ, (l : ℝ) ≤ a_gap * (n : ℝ) → 2 * l ≤ n →
        ∀ (sc : Label → ℂ) (mask : Label → Word n),
          (∀ z ∈ cells n l, ‖sc z‖ ≤ 1) →
          (∀ z ∈ cells n l, ∀ i : Fin n, k ≤ i.val → i.val < u → mask z i = 0) →
          (∀ z ∈ cells n l, ((Finset.univ.filter (fun i : Fin n => mask z i ≠ 0)).card : ℝ) ≤ Kw * Z n) →
          ∀ (L U : ℕ) (j : ℤ), 2 ^ (n - 1) ≤ L → L ≤ U → U ≤ 2 ^ n →
            ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) *
                  (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
                  eC (((j : ℝ) * (m : ℝ)) / H)) / (2 : ℂ) ^ n‖ ≤
              C_gap * Real.exp (-c_gap * gapY n))
    (hmass : DigitSums.H1A.InternalSpecs.lem_mass)
    {A_gap C_gap_nat c_gap_inv : ℕ}
    (hAg : (2 : ℝ) / a_gap ≤ (A_gap : ℝ))
    (hCg : C_gap ≤ (C_gap_nat : ℝ))
    (hcg : 1 / c_gap ≤ (c_gap_inv : ℝ))
    (d : ℕ) (hd : 1 ≤ d)
    (hKw : ((blockCountBound W_samp A_gap d * threshMult (boxScaleBound K_box W_samp A_gap d)
      (totalTests W_samp A_gap d) : ℕ) : ℝ) ≤ Kw)
    (n : ℕ)
    (hn_large : 2 * descentN0 K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d ≤ n)
    (v : Label → ℂ) (P : Label → Phase n)
    (hv : ∀ z ∈ cells n (n / (3 * collarRecip W_samp A_gap d d)), ‖v z‖ ≤ 1)
    (hP : ∀ z ∈ cells n (n / (3 * collarRecip W_samp A_gap d d)), degreeLE d (P z)) :
    let E_eta := 4 * c_gap_inv * (massBudget (boxScaleBound K_box W_samp A_gap d)
      (totalTests W_samp A_gap d) + 4 * (blockCountBound W_samp A_gap d *
      threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 8 + 1) + 4
    let L_col := n / (3 * collarRecip W_samp A_gap d d)
    ‖(∑ x ∈ range (2 ^ n),
        ((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x) /
      (2 : ℂ) ^ n‖ ≤
      (2 * (C_gap_nat : ℝ) + 9) * Real.exp (-(Z n / (4 * (E_eta : ℝ)))) := by
  intro E_eta L_col
  set Ad1 := collarRecip W_samp A_gap d d
  set b0 := blockCountBound W_samp A_gap d
  set Ttot := totalTests W_samp A_gap d
  set Mbox := boxScaleBound K_box W_samp A_gap d
  set Msamp := sampScaleBound W_samp K_samp A_gap d
  set Mterm := massBudget Mbox Ttot
  set Wterm := b0 * threshMult Mbox Ttot
  set N0 := descentN0 K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d
  set R := descentBase K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d
  have hAd1_ge10 : 10 ≤ Ad1 := by
    have hcol_ge10 : ∀ i, 10 ≤ collarRecip W_samp A_gap d i := by
      intro i; induction i with
      | zero => dsimp only [collarRecip]; exact le_max_left _ _
      | succ k ih => dsimp only [collarRecip]; omega
    exact hcol_ge10 d
  have hR_ge : 2 ^ 18 ≤ R := by
    have hE : 1 ≤ E_eta := by dsimp only [E_eta]; omega
    have hs : 1 ≤ Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16 := by omega
    dsimp only [R, descentBase]
    calc 2 ^ 18 = 2 ^ 18 * 1 * 1 := by ring
      _ ≤ 2 ^ 18 * E_eta * (Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hE) hs
  have hN0_ge : 2 ^ 18 ≤ N0 := le_trans hR_ge (Nat.le_self_pow (by norm_num) R)
  have hn_ge_N0 : N0 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hAd1_le_R : Ad1 ≤ R :=
    le_trans (by omega) (le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 ^ 18 * E_eta)) le_rfl)
  have hLcol_le : L_col ≤ n / 30 := by
    dsimp only [L_col]
    exact Nat.div_le_div_left (by omega) (by norm_num)
  have hLcol_ge1 : 1 ≤ L_col := by
    have h1 : 3 * Ad1 ≤ n := by
      have hR16 : R ^ 16 ≤ n := hn_ge_N0
      have : 3 * R ≤ R ^ 16 := by
        calc 3 * R ≤ R * R := Nat.mul_le_mul_right R (by omega)
          _ = R ^ 2 := by ring
          _ ≤ R ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    exact Nat.div_pos h1 (by omega)
  have hlog_ge1 : 1 ≤ Real.log (2 * (n : ℝ)) := by
    have : Real.exp 1 ≤ 2 * (n : ℝ) := by
      have hn' : (2 ^ 18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ^ 18 ≤ n by omega)
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr this
  -- Split `range (2^n)` into `[0, 2^(n - L_col))` and dyadic shells `[2^(m-1), 2^m)` for `m ∈ Icc (n - L_col + 1) n`.
  have hrange_split :
      (∑ x ∈ range (2 ^ n),
        ((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x) =
      (∑ x ∈ range (2 ^ (n - L_col)),
        ((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x) +
      ∑ m ∈ Finset.Icc (n - L_col + 1) n,
        ∑ x ∈ (range (2 ^ m)).filter (fun x => 2 ^ (m - 1) ≤ x ∧ x < 2 ^ m),
          ((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x := by
    -- Induction on `L_col` (or telescoping on `k = 0, ..., L_col`):
    have htele : ∀ (k : ℕ) (hk : k ≤ L_col) (f : ℕ → ℂ),
        ∑ x ∈ range (2 ^ (n - L_col + k)), f x =
        ∑ x ∈ range (2 ^ (n - L_col)), f x +
        ∑ m ∈ Finset.Icc (n - L_col + 1) (n - L_col + k),
          ∑ x ∈ (range (2 ^ m)).filter (fun x => 2 ^ (m - 1) ≤ x ∧ x < 2 ^ m), f x := by
      intro k hk f
      induction k with
      | zero => simp
      | succ k ih =>
        have hstep : Finset.Icc (n - L_col + 1) (n - L_col + (k + 1)) =
            insert (n - L_col + k + 1) (Finset.Icc (n - L_col + 1) (n - L_col + k)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : n - L_col + k + 1 ∉ Finset.Icc (n - L_col + 1) (n - L_col + k) := by simp
        rw [hstep, Finset.sum_insert hnot]
        rw [add_left_comm (∑ x ∈ range (2 ^ (n - L_col)), f x),
            ← ih (Nat.le_of_succ_le hk), add_comm]
        set m := n - L_col + k + 1
        have hsub : range (2 ^ m) = range (2 ^ (m - 1)) ∪
            (range (2 ^ m)).filter (fun x => 2 ^ (m - 1) ≤ x ∧ x < 2 ^ m) := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter]
          have hpow : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hdisj : Disjoint (range (2 ^ (m - 1)))
            ((range (2 ^ m)).filter (fun x => 2 ^ (m - 1) ≤ x ∧ x < 2 ^ m)) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          have := Finset.mem_range.mp h1; have := (Finset.mem_filter.mp h2).2.1; omega
        have hm_sub : m - 1 = n - L_col + k := by omega
        have hk_succ : k + 1 + (n - L_col) = m := by omega
        have hsplit_m : ∑ x ∈ range (2 ^ m), f x =
            ∑ x ∈ range (2 ^ (m - 1)), f x +
            ∑ x ∈ (range (2 ^ m)).filter (fun x => 2 ^ (m - 1) ≤ x ∧ x < 2 ^ m), f x := by
          rw [← Finset.sum_union hdisj, ← hsub]
        rw [hk_succ, hsplit_m, add_comm, hm_sub]
    simpa [Nat.sub_add_cancel (show L_col ≤ n by omega)] using htele L_col le_rfl _
  -- Part 1: Trivial bound on `[0, 2^(n - L_col))`
  have hsmall_le :
      ‖(∑ x ∈ range (2 ^ (n - L_col)),
          ((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x) /
        (2 : ℂ) ^ n‖ ≤
        Real.exp (-(Z n / (4 * (E_eta : ℝ)))) := by
    have htri : ‖(∑ x ∈ range (2 ^ (n - L_col)),
          ((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x) /
        (2 : ℂ) ^ n‖ ≤ ((n : ℝ) + 2) / (2 : ℝ) ^ L_col := by
      rw [norm_div, norm_pow, Complex.norm_ofNat]
      have h1 : ‖∑ x ∈ range (2 ^ (n - L_col)),
            ((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x‖ ≤
          (2 : ℝ) ^ (n - L_col) * ((n : ℝ) + 2) := by
        calc _ ≤ ∑ x ∈ range (2 ^ (n - L_col)),
                ‖((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _x ∈ range (2 ^ (n - L_col)), ((n : ℝ) + 2) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hx_lt : x < 2 ^ n := lt_of_lt_of_le (Finset.mem_range.mp hx)
                (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, phaseAt, norm_phaseVal, mul_one]
              exact mul_le_of_le_one_right (abs_nonneg _)
                (hv _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hx_lt))) |>.trans (weightDn_abs_le hx_lt)
          _ = (2 : ℝ) ^ (n - L_col) * ((n : ℝ) + 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      calc _ ≤ ((2 : ℝ) ^ (n - L_col) * ((n : ℝ) + 2)) / (2 : ℝ) ^ n :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = ((n : ℝ) + 2) / (2 : ℝ) ^ L_col := by
            have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - L_col) * (2 : ℝ) ^ L_col := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            rw [hpow]; field_simp [show (2 : ℝ) ^ (n - L_col) ≠ 0 by positivity, show (2 : ℝ) ^ L_col ≠ 0 by positivity]
    -- `((n : ℝ) + 2) / 2^L_col ≤ exp(-Z n / (4 * E_eta))` since `L_col ≥ n / (4 * Ad1) ≥ 4 * Z n + 4 * log(n+2)`
    have hLcol_big : 2 * Real.log ((n : ℝ) + 2) + Z n ≤ (L_col : ℝ) * Real.log 2 := by
      have hL_ge : (n : ℝ) / (4 * (Ad1 : ℝ)) ≤ (L_col : ℝ) := by
        have h1 : n < (L_col + 1) * (3 * Ad1) := by
          have hlt := Nat.lt_div_mul_add (show 0 < 3 * Ad1 by omega) (a := n)
          dsimp only [L_col]
          calc n < (n / (3 * Ad1)) * (3 * Ad1) + 3 * Ad1 := hlt
            _ = (n / (3 * Ad1) + 1) * (3 * Ad1) := by ring
        have h12 : 12 * Ad1 ≤ n := by
          have hR16 : R ^ 16 ≤ n := hn_ge_N0
          have : 12 * R ≤ R ^ 16 := by
            calc 12 * R ≤ R * R := Nat.mul_le_mul_right R (by omega)
              _ = R ^ 2 := by ring
              _ ≤ R ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
          omega
        have hL_ge3 : 3 ≤ L_col := by
          dsimp only [L_col]
          exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
        have hcast : (n : ℝ) < ((L_col : ℝ) + 1) * (3 * (Ad1 : ℝ)) := by exact_mod_cast h1
        have hL3 : (3 : ℝ) ≤ (L_col : ℝ) := by exact_mod_cast hL_ge3
        have hmul : ((L_col : ℝ) + 1) * (3 * (Ad1 : ℝ)) ≤ (L_col : ℝ) * (4 * (Ad1 : ℝ)) := by
          have hle : 3 * ((L_col : ℝ) + 1) ≤ 4 * (L_col : ℝ) := by linarith
          calc ((L_col : ℝ) + 1) * (3 * (Ad1 : ℝ)) = (3 * ((L_col : ℝ) + 1)) * (Ad1 : ℝ) := by ring
            _ ≤ (4 * (L_col : ℝ)) * (Ad1 : ℝ) := mul_le_mul_of_nonneg_right hle (by positivity)
            _ = (L_col : ℝ) * (4 * (Ad1 : ℝ)) := by ring
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hZ_le : Z n ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        unfold Z; exact div_le_self (by positivity) (Real.one_le_rpow hlog_ge1 (by norm_num))
      have hlog_le : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        have hn2_nat : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
        have h1 : Real.log ((n : ℝ) + 2) ≤ Real.log (2 * (n : ℝ)) :=
          Real.log_le_log (by positivity) (by linarith)
        have h2 := log_le_rpow_sixteenth hn1
        have h3 : (32 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
          have h32 : (32 : ℝ) ≤ (n : ℝ) ^ (3 / 16 : ℝ) := by
            have hn232_nat : 2 ^ 32 ≤ n := by
              have hR16 : R ^ 16 ≤ n := hn_ge_N0
              have h218_16 : (2 ^ 18) ^ 16 ≤ R ^ 16 := Nat.pow_le_pow_left hR_ge 16
              have h32_288 : 2 ^ 32 ≤ (2 ^ 18) ^ 16 := by norm_num
              omega
            have hn232 : ((2 : ℝ) ^ (32 : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hn232_nat
            calc (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
              _ ≤ (2 : ℝ) ^ (6 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = ((2 : ℝ) ^ (32 : ℝ)) ^ (3 / 16 : ℝ) := by
                  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
              _ ≤ (n : ℝ) ^ (3 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) hn232 (by norm_num)
          calc (32 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)
              ≤ (n : ℝ) ^ (3 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) :=
                mul_le_mul_of_nonneg_right h32 (by positivity)
            _ = (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
        linarith
      have hAd_n34 : 24 * (Ad1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
        have hR16 : (R : ℝ) ^ 16 ≤ (n : ℝ) := by exact_mod_cast hn_ge_N0
        have hR12 : (R : ℝ) ^ 12 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
          calc (R : ℝ) ^ (12 : ℕ) = (R : ℝ) ^ ((12 : ℕ) : ℝ) := (Real.rpow_natCast (R : ℝ) 12).symm
            _ = ((R : ℝ) ^ ((16 : ℕ) : ℝ)) ^ (3 / 4 : ℝ) := by
                rw [← Real.rpow_mul (by positivity)]; norm_num
            _ = ((R : ℝ) ^ (16 : ℕ)) ^ (3 / 4 : ℝ) := by rw [Real.rpow_natCast]
            _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hR16 (by norm_num)
        have hR24 : (24 : ℝ) ≤ (R : ℝ) := by
          have : (2 ^ 18 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge
          linarith
        have hR1 : (1 : ℝ) ≤ (R : ℝ) := by linarith
        have hAdR : (Ad1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hAd1_le_R
        calc 24 * (Ad1 : ℝ) ≤ (R : ℝ) * (R : ℝ) := mul_le_mul hR24 hAdR (by positivity) (by positivity)
          _ = (R : ℝ) ^ 2 := by ring
          _ ≤ (R : ℝ) ^ 12 := pow_le_pow_right₀ hR1 (by norm_num)
          _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) := hR12
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h3n14 : 3 * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) / (8 * (Ad1 : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        calc 3 * (n : ℝ) ^ (1 / 4 : ℝ) * (8 * (Ad1 : ℝ))
            = (24 * (Ad1 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
          _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right hAd_n34 (by positivity)
          _ = (n : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
      have hLlog2 : (n : ℝ) / (8 * (Ad1 : ℝ)) ≤ (L_col : ℝ) * Real.log 2 := by
        calc (n : ℝ) / (8 * (Ad1 : ℝ)) = ((n : ℝ) / (4 * (Ad1 : ℝ))) * (1 / 2 : ℝ) := by ring
          _ ≤ (L_col : ℝ) * Real.log 2 := mul_le_mul hL_ge hlog2 (by norm_num) (by positivity)
      linarith
    refine le_trans htri ?_
    rw [div_le_iff₀ (by positivity),
        show (2 : ℝ) ^ L_col = Real.exp ((L_col : ℝ) * Real.log 2) by
          rw [← Real.log_pow, Real.exp_log (by positivity)],
        ← Real.exp_add,
        show (n : ℝ) + 2 = Real.exp (Real.log ((n : ℝ) + 2)) from (Real.exp_log (by positivity)).symm]
    apply Real.exp_le_exp.mpr
    have hE4 : Z n / (4 * (E_eta : ℝ)) ≤ Z n :=
      div_le_self (le_of_lt (Z_pos hn1)) (by exact_mod_cast (show 1 ≤ 4 * E_eta by omega))
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
    linarith
  -- Part 2: Bound each dyadic shell `m ∈ Icc (n - L_col + 1) n` via `shell_estimate`!
  have hshell_each : ∀ m ∈ Finset.Icc (n - L_col + 1) n,
      ‖(∑ x ∈ (range (2 ^ m)).filter (fun x => 2 ^ (m - 1) ≤ x ∧ x < 2 ^ m),
          ((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x) /
        (2 : ℂ) ^ n‖ ≤
        (2 : ℝ) ^ (-(n - m : ℤ)) * ((C_gap_nat : ℝ) + 4) * Real.exp (-(Z n / (4 * (E_eta : ℝ)))) := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm_lo, hm_hi⟩
    have hm_ge_N0 : N0 ≤ m := by omega
    have hm_half : n / 2 ≤ m := by omega
    set e_m := m / Ad1
    have h2L_le_em : 2 * L_col ≤ e_m := by
      -- `2 * Ad1 * L_col + Ad1 ≤ n - L_col ≤ m`
      have h1 : 3 * Ad1 * L_col ≤ n := Nat.mul_div_le n (3 * Ad1)
      have h2 : L_col + Ad1 ≤ Ad1 * L_col := by
        have hL2 : 2 ≤ L_col := by
          have : 6 * Ad1 ≤ n := by
            have hR16 : R ^ 16 ≤ n := hn_ge_N0
            have : 6 * R ≤ R ^ 16 := by
              calc 6 * R ≤ R * R := Nat.mul_le_mul_right R (by omega)
                _ = R ^ 2 := by ring
                _ ≤ R ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
            omega
          exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
        have hp : 1 ≤ (Ad1 - 1) * (L_col - 1) := Nat.mul_pos (by omega) (by omega)
        have hAd1 : 1 ≤ Ad1 := by omega
        have hL1 : 1 ≤ L_col := by omega
        calc L_col + Ad1 = (L_col - 1) + (Ad1 - 1) + 2 := by omega
          _ ≤ (L_col - 1) + (Ad1 - 1) + 1 + (Ad1 - 1) * (L_col - 1) := by omega
          _ = Ad1 * L_col := by
              zify [hAd1, hL1]; ring
      have h3 : 2 * Ad1 * L_col ≤ m := by
        have hL_le : L_col ≤ m := by
          have : L_col ≤ n / 30 := by dsimp only [L_col]; exact Nat.div_le_div_left (by omega) (by norm_num)
          omega
        have hsum_3 : 2 * Ad1 * L_col + Ad1 * L_col = 3 * Ad1 * L_col := by ring
        have : 2 * Ad1 * L_col ≤ n - L_col := by
          have : L_col + Ad1 + 2 * Ad1 * L_col ≤ n := by omega
          omega
        omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [show 2 * L_col * Ad1 = 2 * Ad1 * L_col by ring]; exact h3)
    -- Map `label m e_m x` to `label n L_col x` for `x < 2^m`
    let liftLab (w : Label) : Label :=
      (w.1 % 2 ^ L_col, w.2 / 2 ^ ((n - L_col) - (m - e_m)))
    have hlift_eq : ∀ x < 2 ^ m, liftLab (label m e_m x) = label n L_col x := by
      intro x hx
      unfold liftLab label
      ext
      · exact Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (by omega))
      · rw [Nat.div_div_eq_div_mul, ← pow_add]
        have heq : m - e_m + (n - L_col - (m - e_m)) = n - L_col := by omega
        rw [heq]
    have hlift_mem : ∀ w ∈ cells m e_m, liftLab w ∈ cells n L_col := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
      have hx' : x < 2 ^ m := Finset.mem_range.mp hx
      rw [hlift_eq x hx']
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr
        (lt_of_lt_of_le hx' (Nat.pow_le_pow_right (by norm_num) hm_hi)))
    let v_m : Label → ℂ := fun w => v (liftLab w)
    let P_m : Label → Phase m := fun w y => P (liftLab w) (zeroExtendLin hm_hi y)
    have hv_m : ∀ w ∈ cells m e_m, ‖v_m w‖ ≤ 1 := fun w hw => hv _ (hlift_mem w hw)
    have hP_m : ∀ w ∈ cells m e_m, degreeLE d (P_m w) := fun w hw => by
      simpa [P_m] using degreeLE_affine (zeroExtendLin hm_hi) 0 (hP _ (hlift_mem w hw))
    have hsh := shell_estimate hbox_spec hsamp_spec ha_gap hc_gap hC_gap hgap_spec hmass hAg hCg hcg
      d hd hKw m hm_ge_N0 v_m P_m hv_m hP_m (2 ^ (m - 1)) (2 ^ m) le_rfl
      (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)) le_rfl
    have hcongr :
        (∑ x ∈ (range (2 ^ m)).filter (fun x => 2 ^ (m - 1) ≤ x ∧ x < 2 ^ m),
          ((weightDn x : ℝ) : ℂ) * v (label n L_col x) * phaseAt (P (label n L_col x)) x) =
        (∑ x ∈ (range (2 ^ m)).filter (fun x => 2 ^ (m - 1) ≤ x ∧ x < 2 ^ m),
          ((weightDn x : ℝ) : ℂ) * v_m (label m e_m x) * phaseAt (P_m (label m e_m x)) x) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : x < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      dsimp only [v_m, P_m]
      rw [hlift_eq x hx']
      congr 1; unfold phaseAt phaseVal
      exact congrArg (fun w => (AddCircle.toCircle (P (label n L_col x) w) : ℂ)) (bits_zeroExtend hm_hi hx')
    rw [hcongr]
    have hpow_fac : (2 : ℂ) ^ n = (2 : ℂ) ^ m * (2 : ℂ) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hm_hi]
    rw [hpow_fac, ← div_div, norm_div, norm_pow, Complex.norm_ofNat, div_eq_inv_mul,
        show ((2 : ℝ) ^ (n - m))⁻¹ = (2 : ℝ) ^ (-(n - m : ℤ)) by
          rw [← Int.ofNat_sub hm_hi, zpow_neg, zpow_natCast]]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans hsh ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hZm := Z_shell_lower hn4 hm_half hm_hi
    have hE_pos : (0 : ℝ) < (E_eta : ℝ) := by positivity
    have : Z n / (4 * (E_eta : ℝ)) ≤ Z m / (2 * (E_eta : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc Z n * (2 * (E_eta : ℝ)) = 2 * Z n * (E_eta : ℝ) := by ring
        _ ≤ Z m * (4 * (E_eta : ℝ)) := by
            have h1 : 2 * Z n ≤ 4 * Z m := by linarith [hZm]
            calc 2 * Z n * (E_eta : ℝ) ≤ 4 * Z m * (E_eta : ℝ) := mul_le_mul_of_nonneg_right h1 (le_of_lt hE_pos)
              _ = Z m * (4 * (E_eta : ℝ)) := by ring
    linarith
  -- Combine `[0, 2^(n - L_col))` and the geometric sum over shells `m ∈ Icc (n - L_col + 1) n`
  rw [hrange_split, add_div]
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ Real.exp (-(Z n / (4 * (E_eta : ℝ)))) +
          ∑ m ∈ Finset.Icc (n - L_col + 1) n,
            (2 : ℝ) ^ (-(n - m : ℤ)) * ((C_gap_nat : ℝ) + 4) * Real.exp (-(Z n / (4 * (E_eta : ℝ)))) := by
        apply add_le_add hsmall_le
        rw [Finset.sum_div]
        exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum hshell_each)
    _ ≤ Real.exp (-(Z n / (4 * (E_eta : ℝ)))) +
          2 * (((C_gap_nat : ℝ) + 4) * Real.exp (-(Z n / (4 * (E_eta : ℝ))))) := by
        gcongr
        have hfac : ∑ m ∈ Finset.Icc (n - L_col + 1) n,
              (2 : ℝ) ^ (-(n - m : ℤ)) * ((C_gap_nat : ℝ) + 4) * Real.exp (-(Z n / (4 * (E_eta : ℝ)))) =
            (∑ m ∈ Finset.Icc (n - L_col + 1) n, (1 / 2 : ℝ) ^ (n - m)) *
              (((C_gap_nat : ℝ) + 4) * Real.exp (-(Z n / (4 * (E_eta : ℝ))))) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m hm => ?_
          have hm_le : m ≤ n := (Finset.mem_Icc.mp hm).2
          rw [← Int.ofNat_sub hm_le, zpow_neg, zpow_natCast, one_div, inv_pow]; ring
        rw [hfac]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hgeom : ∑ m ∈ Finset.Icc (n - L_col + 1) n, (1 / 2 : ℝ) ^ (n - m) =
            ∑ r ∈ range L_col, (1 / 2 : ℝ) ^ r := by
          refine Finset.sum_bij (fun m _ => n - m) ?_ ?_ ?_ ?_
          · intro m hm; rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
          · intro m₁ hm₁ m₂ hm₂ h; rcases Finset.mem_Icc.mp hm₁ with ⟨_, h1⟩; rcases Finset.mem_Icc.mp hm₂ with ⟨_, h2⟩; omega
          · intro r hr; have hr' := Finset.mem_range.mp hr
            exact ⟨n - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hgeom, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L_col := by positivity
        have hring : ((1 / 2 : ℝ) ^ L_col - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ L_col := by ring
        linarith
    _ = (2 * (C_gap_nat : ℝ) + 9) * Real.exp (-(Z n / (4 * (E_eta : ℝ)))) := by ring

/-! ## Section 7: Independent prefixes for large `n` -/

set_option maxHeartbeats 1600000 in
/-- Large-`n` case of `D40Bridge.independentPrefixes` (`n ≥ 2 * descentN0`). -/
lemma independent_prefixes_large_n
    {K_box W_samp K_samp : ℕ → ℕ}
    (hbox_spec : ∀ (j t smax : ℕ), 2 ≤ j → 1 ≤ t → t ≤ j → 2 ≤ smax →
      let M : ℝ := (K_box (Nat.pair j (Nat.pair t smax)) : ℝ) + 1
      ∀ (m s : Fin t → ℕ), (∀ b, 1 ≤ m b) → (∀ b, 2 ≤ s b ∧ s b ≤ smax) →
        ∀ P : Phase (totalLen m), degreeLE j P →
          cartesianBoxNorm m s (fun x => phaseVal P (concatCyclic m x)) ≤
            M * Real.exp (-(Lcost j (anchoredPhase m P) / M)))
    (hsamp_spec : ∀ (D mκ b₀ S : ℕ), 2 ≤ D →
      let κ : ℝ := 1 / ((mκ : ℝ) + 5)
      let w : ℝ := 1 / ((W_samp (Nat.pair D mκ) : ℝ) + 1)
      let M_const : ℝ := (K_samp (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1
      ∀ (n b l : ℕ) (lo hi : Fin b → ℕ),
        1 ≤ n → b ≤ b₀ → 1 ≤ l → (l : ℝ) ≤ w * (n : ℝ) + 1 → 2 * l ≤ n →
        (∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n ∧ ((hi j - lo j : ℕ) : ℝ) ≤ w * (n : ℝ) + 1) →
        (∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j) →
        ∀ (E : ℕ → ℂ) (M₀ M u : ℝ),
          0 ≤ M₀ → 0 ≤ M → 0 ≤ u → u ≤ 1 →
          (∀ m ∈ range (2 ^ n), m % 2 = 1 → ‖E m‖ ≤ M₀) →
          (∀ z ∈ cells n l,
            ∃ (ι : Finset ℕ) (coeff : ℕ → ℂ)
              (distT : ℕ → BlockTable lo hi)
              (numOther : ℕ → ℕ)
              (otherT : ∀ α : ℕ, Fin (numOther α) → BlockTable lo hi),
              (∑ α ∈ ι, ‖coeff α‖ ≤ M) ∧
              (∀ α ∈ ι,
                1 ≤ (distT α).t ∧
                BlockTableValid D (distT α) ∧
                (1 + numOther α ≤ S / 2) ∧
                (∀ r : Fin (distT α).t,
                  let j := (distT α).idx r
                  lo j < hi j ∧
                  κ * (n : ℝ) ≤ (lo j : ℝ) ∧
                  (hi j : ℝ) ≤ (1 - κ) * (n : ℝ)) ∧
                (∀ q : Fin (numOther α),
                  BlockTableValid D (otherT α q) ∧
                  ∃ r : Fin (distT α).t,
                    ∀ r' : Fin (otherT α q).t, (otherT α q).idx r' ≠ (distT α).idx r) ∧
                (∀ s : Fin (distT α).t → ℕ,
                  (∀ r, 2 ≤ s r ∧ s r ≤ S + 2 * D) →
                  cartesianBoxNorm (fun r => hi ((distT α).idx r) - lo ((distT α).idx r))
                    s (distT α).val ≤ u)) ∧
              (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n l m = z →
                E m = ∑ α ∈ ι, coeff α * evalBlockTable (distT α) m *
                  ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m)) →
          ∀ (L U : ℕ), 1 ≤ L → L ≤ U → U ≤ 2 ^ n →
            ∀ (W_fn : ℕ → ℝ),
              (W_fn = ArithmeticFunction.vonMangoldt ∨ W_fn = fun _ => (1 : ℝ)) →
              ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                  ((W_fn m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n‖ ≤
                M_const * (n : ℝ) ^ M_const *
                  (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const)))
    {a_gap c_gap C_gap : ℝ} (ha_gap : 0 < a_gap) (hc_gap : 0 < c_gap) (hC_gap : 0 < C_gap) {Kw : ℝ}
    (hgap_spec : ∀ n : ℕ, 1 ≤ n →
      let k := 8 * n / 25
      let u := 17 * n / 25
      let H : ℝ := (2 : ℝ) ^ u
      ∀ l : ℕ, (l : ℝ) ≤ a_gap * (n : ℝ) → 2 * l ≤ n →
        ∀ (sc : Label → ℂ) (mask : Label → Word n),
          (∀ z ∈ cells n l, ‖sc z‖ ≤ 1) →
          (∀ z ∈ cells n l, ∀ i : Fin n, k ≤ i.val → i.val < u → mask z i = 0) →
          (∀ z ∈ cells n l, ((Finset.univ.filter (fun i : Fin n => mask z i ≠ 0)).card : ℝ) ≤ Kw * Z n) →
          ∀ (L U : ℕ) (j : ℤ), 2 ^ (n - 1) ≤ L → L ≤ U → U ≤ 2 ^ n →
            ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) *
                  (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
                  eC (((j : ℝ) * (m : ℝ)) / H)) / (2 : ℂ) ^ n‖ ≤
              C_gap * Real.exp (-c_gap * gapY n))
    (hmass : DigitSums.H1A.InternalSpecs.lem_mass)
    {A_gap C_gap_nat c_gap_inv : ℕ}
    (hAg : (2 : ℝ) / a_gap ≤ (A_gap : ℝ))
    (hCg : C_gap ≤ (C_gap_nat : ℝ))
    (hcg : 1 / c_gap ≤ (c_gap_inv : ℝ))
    (d : ℕ) (hd : 1 ≤ d)
    (hKw : ((blockCountBound W_samp A_gap d * threshMult (boxScaleBound K_box W_samp A_gap d)
      (totalTests W_samp A_gap d) : ℕ) : ℝ) ≤ Kw)
    (n : ℕ)
    (hn_large : 2 * descentN0 K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d ≤ n)
    (P : Label → Phase n) (T : Label → ℕ)
    (hP : ∀ z ∈ cells n (width n (descentK K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d)),
      degreeLE d (P z)) :
    let k_d := descentK K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d
    ∑ z ∈ cells n (width n k_d), ‖cellSum (width n k_d) z (P z) 0 (T z)‖ ≤
      scale k_d * Real.exp (-(Z n / scale k_d)) := by
  intro k_d
  set Ad1 := collarRecip W_samp A_gap d d
  set b0 := blockCountBound W_samp A_gap d
  set Ttot := totalTests W_samp A_gap d
  set Mbox := boxScaleBound K_box W_samp A_gap d
  set Msamp := sampScaleBound W_samp K_samp A_gap d
  set Mterm := massBudget Mbox Ttot
  set Wterm := b0 * threshMult Mbox Ttot
  set E_eta := 4 * c_gap_inv * (Mterm + 4 * Wterm + 8 + 1) + 4
  set N0 := descentN0 K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d
  set R := descentBase K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d
  set l := width n k_d
  set L_col := n / (3 * Ad1)
  have hAd1_ge10 : 10 ≤ Ad1 := by
    have hcol_ge10 : ∀ i, 10 ≤ collarRecip W_samp A_gap d i := by
      intro i; induction i with
      | zero => dsimp only [collarRecip]; exact le_max_left _ _
      | succ k ih => dsimp only [collarRecip]; omega
    exact hcol_ge10 d
  have hR_ge : 2 ^ 18 ≤ R := by
    have hE : 1 ≤ E_eta := by dsimp only [E_eta]; omega
    have hs : 1 ≤ Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16 := by omega
    dsimp only [R, descentBase]
    calc 2 ^ 18 = 2 ^ 18 * 1 * 1 := by ring
      _ ≤ 2 ^ 18 * E_eta * (Ad1 + Msamp + Ttot + Mbox + Mterm + C_gap_nat + c_gap_inv + 16) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hE) hs
  have hn1 : 1 ≤ n := by
    have : 2 ^ 18 ≤ N0 := le_trans hR_ge (Nat.le_self_pow (by norm_num) R)
    omega
  have hk_ge_8Ad : 8 * Ad1 + 2 ≤ k_d := le_max_left _ _
  have hk_ge_scale : 8 * E_eta * c_gap_inv + 8 * C_gap_nat + 32 ≤ k_d :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hl_le_Lcol : l ≤ L_col := by
    dsimp only [l, width, L_col]
    exact Nat.div_le_div_left (by omega) (by omega)
  have hLcol_le_n : L_col ≤ n := Nat.div_le_self _ _
  have hl_le_nL : l ≤ n - L_col := by
    have hLcol_le30 : L_col ≤ n / 30 := by
      dsimp only [L_col]
      exact Nat.div_le_div_left (by omega) (by norm_num)
    omega
  -- Round `T z` down to a multiple of `2^(n - L_col)`: `T' z := (T z / 2^(n - L_col)) * 2^(n - L_col)`.
  let T' : Label → ℕ := fun z => (T z / 2 ^ (n - L_col)) * 2 ^ (n - L_col)
  have hT'_le : ∀ z, T' z ≤ T z := fun z => Nat.div_mul_le_self _ _
  have hT_sub_T' : ∀ z, T z - T' z < 2 ^ (n - L_col) := by
    intro z; dsimp only [T']
    have hmul : (T z / 2 ^ (n - L_col)) * 2 ^ (n - L_col) = 2 ^ (n - L_col) * (T z / 2 ^ (n - L_col)) :=
      mul_comm _ _
    have := Nat.mod_add_div (T z) (2 ^ (n - L_col))
    have := Nat.mod_lt (T z) (by positivity : 0 < 2 ^ (n - L_col))
    omega
  -- Split `cellSum l z (P z) 0 (T z) = cellSum l z (P z) 0 (T' z) + cellSum l z (P z) (T' z) (T z)`
  have hsplit : ∑ z ∈ cells n l, ‖cellSum l z (P z) 0 (T z)‖ ≤
      (∑ z ∈ cells n l, ‖cellSum l z (P z) 0 (T' z)‖) +
      (∑ z ∈ cells n l, ‖cellSum l z (P z) (T' z) (T z)‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    have heq : cellSum l z (P z) 0 (T z) = cellSum l z (P z) 0 (T' z) + cellSum l z (P z) (T' z) (T z) := by
      rw [D40Bridge.sub_prefix (hT'_le z)]; ring
    rw [heq]; exact norm_add_le _ _
  -- Main term: rotate and lift to `L_col`-cells, then apply `common_interval_estimate`.
  have hmain : ∑ z ∈ cells n l, ‖cellSum l z (P z) 0 (T' z)‖ ≤
      (2 * (C_gap_nat : ℝ) + 9) * Real.exp (-(Z n / (4 * (E_eta : ℝ)))) := by
    obtain ⟨rot, hrot_le, hrot_eq⟩ := sum_norm_eq_norm_sum_rot (cells n l)
      (fun z => cellSum l z (P z) 0 (T' z))
    rw [hrot_eq]
    let projL (w : Label) : Label := (w.1 % 2 ^ l, w.2 / 2 ^ (L_col - l))
    have hprojL_eq : ∀ x, projL (label n L_col x) = label n l x := by
      intro x; unfold projL label; ext
      · exact Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 hl_le_Lcol)
      · rw [Nat.div_div_eq_div_mul, ← pow_add, show (n - L_col) + (L_col - l) = n - l by omega]
    have hprojL_mem : ∀ w ∈ cells n L_col, projL w ∈ cells n l := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
      rw [hprojL_eq x]; exact Finset.mem_image_of_mem _ hx
    let v_col : Label → ℂ := fun w =>
      if w.2 < T (projL w) / 2 ^ (n - L_col) then rot (projL w) else 0
    let P_col : Label → Phase n := fun w => P (projL w)
    have hv_col : ∀ w ∈ cells n L_col, ‖v_col w‖ ≤ 1 := by
      intro w hw; dsimp only [v_col]; split_ifs
      · exact hrot_le _ (hprojL_mem w hw)
      · simp
    have hP_col : ∀ w ∈ cells n L_col, degreeLE d (P_col w) := fun w hw => hP _ (hprojL_mem w hw)
    have hsum_id : ∑ z ∈ cells n l, rot z * cellSum l z (P z) 0 (T' z) =
        (∑ x ∈ range (2 ^ n),
          ((weightDn x : ℝ) : ℂ) * v_col (label n L_col x) * phaseAt (P_col (label n L_col x)) x) /
        (2 : ℂ) ^ n := by
      have h1 : ∑ z ∈ cells n l, rot z * cellSum l z (P z) 0 (T' z) =
          ∑ x ∈ range (2 ^ n), rot (label n l x) * inInterval (P (label n l x)) 0 (T' (label n l x)) x := by
        unfold cellSum
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_fiberwise_of_maps_to (g := label n l) (t := cells n l)
          (fun x hx => Finset.mem_image_of_mem _ hx)]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
      rw [h1, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [v_col, P_col]
      rw [hprojL_eq x]
      unfold inInterval term
      have hiff : (0 ≤ x ∧ x < T' (label n l x)) ↔
          (label n L_col x).2 < T (label n l x) / 2 ^ (n - L_col) := by
        simp only [Nat.zero_le, true_and, T', label]
        exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (n - L_col))).symm
      by_cases hlt : x < T' (label n l x)
      · have h2 : (label n L_col x).2 < T (label n l x) / 2 ^ (n - L_col) :=
          hiff.mp ⟨Nat.zero_le _, hlt⟩
        simp only [Nat.zero_le, hlt, and_self, ↓reduceIte, h2]
        unfold phaseAt phaseVal weightDn; ring
      · have h2 : ¬ ((label n L_col x).2 < T (label n l x) / 2 ^ (n - L_col)) :=
          fun hc => hlt (hiff.mpr hc).2
        simp [hlt, h2]
    rw [hsum_id]
    exact common_interval_estimate hbox_spec hsamp_spec ha_gap hc_gap hC_gap hgap_spec hmass hAg hCg hcg
      d hd hKw n hn_large v_col P_col hv_col hP_col
  -- Remainder term: each cell `z ∈ cells n l` has at most `2^(n - L_col - l) + 1` points in `[T' z, T z)`.
  have hrem : ∑ z ∈ cells n l, ‖cellSum l z (P z) (T' z) (T z)‖ ≤
      Real.exp (-(Z n / (4 * (E_eta : ℝ)))) := by
    have hcell_rem : ∀ z ∈ cells n l,
        ‖cellSum l z (P z) (T' z) (T z)‖ ≤
          (((2 ^ (n - L_col - l) + 1 : ℕ) : ℝ) * ((n : ℝ) + 2)) / (2 : ℝ) ^ n := by
      intro z _
      unfold cellSum
      let S_z := (range (2 ^ n)).filter (fun m => label n l m = z ∧ T' z ≤ m ∧ m < T z)
      have hcard_Sz : S_z.card ≤ 2 ^ (n - L_col - l) + 1 := by
        -- Map `m ∈ S_z` injectively to `(m - T' z) / 2^l < 2^(n - L_col - l) + 1`
        have hinj : S_z.card ≤ (range (2 ^ (n - L_col - l) + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun m => (m - T' z) / 2 ^ l)
          · intro m hm
            rcases Finset.mem_filter.mp hm with ⟨_, _, h1, h2⟩
            simp only [Finset.mem_range]
            have hlt : m - T' z < 2 ^ (n - L_col) := by have := hT_sub_T' z; omega
            have hpow : 2 ^ (n - L_col) = 2 ^ (n - L_col - l) * 2 ^ l := by
              rw [← pow_add, Nat.sub_add_cancel hl_le_nL]
            have hdiv : (m - T' z) / 2 ^ l < 2 ^ (n - L_col - l) :=
              Nat.div_lt_of_lt_mul (by linarith)
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_lt hdiv))
          · intro m₁ hm₁ m₂ hm₂ heq
            dsimp only at heq
            rcases Finset.mem_filter.mp hm₁ with ⟨_, hlab1, h11, _⟩
            rcases Finset.mem_filter.mp hm₂ with ⟨_, hlab2, h21, _⟩
            have hmod : m₁ % 2 ^ l = m₂ % 2 ^ l := by
              have h1 := congr_arg Prod.fst hlab1; have h2 := congr_arg Prod.fst hlab2
              unfold label at h1 h2; omega
            have hmod_sub : (m₁ - T' z) % 2 ^ l = (m₂ - T' z) % 2 ^ l := by
              -- Since `T' z` is a multiple of `2^(n - L_col)` and `l ≤ n - L_col`, `2^l ∣ T' z`!
              have hdvd : 2 ^ l ∣ T' z := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hl_le_nL) _
              rcases hdvd with ⟨q, hq⟩
              have h1 : m₁ = (m₁ - T' z) + 2 ^ l * q := by omega
              have h2 : m₂ = (m₂ - T' z) + 2 ^ l * q := by omega
              have hm1 : m₁ % 2 ^ l = (m₁ - T' z) % 2 ^ l := by
                conv_lhs => rw [h1, Nat.add_mul_mod_self_left]
              have hm2 : m₂ % 2 ^ l = (m₂ - T' z) % 2 ^ l := by
                conv_lhs => rw [h2, Nat.add_mul_mod_self_left]
              omega
            have hd1 := Nat.div_add_mod (m₁ - T' z) (2 ^ l)
            have hd2 := Nat.div_add_mod (m₂ - T' z) (2 ^ l)
            rw [heq, hmod_sub] at hd1
            omega
        simpa using hinj
      have hsum_eq : ∑ m ∈ (range (2 ^ n)).filter (fun m => label n l m = z),
            inInterval (P z) (T' z) (T z) m =
          ∑ m ∈ S_z, term (P z) m := by
        rw [← Finset.sum_subset (s₁ := S_z)]
        · refine Finset.sum_congr rfl fun m hm => ?_
          rcases Finset.mem_filter.mp hm with ⟨_, _, h1, h2⟩
          simp [inInterval, h1, h2]
        · intro m hm; rcases Finset.mem_filter.mp hm with ⟨h1, h2, _, _⟩
          exact Finset.mem_filter.mpr ⟨h1, h2⟩
        · intro m hm hnot
          rcases Finset.mem_filter.mp hm with ⟨h1, h2⟩
          have hnot' : ¬ (T' z ≤ m ∧ m < T z) := fun h => hnot (Finset.mem_filter.mpr ⟨h1, h2, h.1, h.2⟩)
          simp [inInterval, hnot']
      rw [hsum_eq]
      calc ‖∑ m ∈ S_z, term (P z) m‖ ≤ ∑ m ∈ S_z, ‖term (P z) m‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ S_z, ((n : ℝ) + 2) / (2 : ℝ) ^ n := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm_lt : m < 2 ^ n := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
            unfold term
            rw [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_eq_abs, Circle.norm_coe, mul_one]
            exact div_le_div_of_nonneg_right (weightDn_abs_le hm_lt) (by positivity)
        _ = (S_z.card : ℝ) * (((n : ℝ) + 2) / (2 : ℝ) ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((2 ^ (n - L_col - l) + 1 : ℕ) : ℝ) * ((n : ℝ) + 2)) / (2 : ℝ) ^ n := by
            have hcardR : (S_z.card : ℝ) ≤ ((2 ^ (n - L_col - l) + 1 : ℕ) : ℝ) := by
              exact_mod_cast hcard_Sz
            have hnn : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
            calc (S_z.card : ℝ) * (((n : ℝ) + 2) / (2 : ℝ) ^ n)
                = ((S_z.card : ℝ) * ((n : ℝ) + 2)) / (2 : ℝ) ^ n := by ring
              _ ≤ (((2 ^ (n - L_col - l) + 1 : ℕ) : ℝ) * ((n : ℝ) + 2)) / (2 : ℝ) ^ n :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcardR hnn) (by positivity)
    have hcells_card : (cells n l).card ≤ 2 ^ (2 * l) := by
      unfold cells
      have hsub : (range (2 ^ n)).image (label n l) ⊆ range (2 ^ l) ×ˢ range (2 ^ l) := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
        have hm' : m < 2 ^ n := Finset.mem_range.mp hm
        unfold label
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),
          Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by
            rw [← pow_add, Nat.sub_add_cancel (le_trans hl_le_Lcol hLcol_le_n)]; exact hm'))⟩
      calc ((range (2 ^ n)).image (label n l)).card ≤ (range (2 ^ l) ×ˢ range (2 ^ l)).card :=
            Finset.card_le_card hsub
        _ = 2 ^ l * 2 ^ l := by simp
        _ = 2 ^ (2 * l) := by rw [← pow_add, two_mul]
    have hsum_rem : ∑ z ∈ cells n l, ‖cellSum l z (P z) (T' z) (T z)‖ ≤
        2 * ((n : ℝ) + 2) / (2 : ℝ) ^ (L_col - l) := by
      calc ∑ z ∈ cells n l, ‖cellSum l z (P z) (T' z) (T z)‖
          ≤ ∑ _z ∈ cells n l, (((2 ^ (n - L_col - l) + 1 : ℕ) : ℝ) * ((n : ℝ) + 2)) / (2 : ℝ) ^ n :=
            Finset.sum_le_sum hcell_rem
        _ = ((cells n l).card : ℝ) * ((((2 ^ (n - L_col - l) + 1 : ℕ) : ℝ) * ((n : ℝ) + 2)) / (2 : ℝ) ^ n) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ (2 * l) * (((2 * (2 : ℝ) ^ (n - L_col - l)) * ((n : ℝ) + 2)) / (2 : ℝ) ^ n) := by
            have h2p : ((2 ^ (n - L_col - l) + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (n - L_col - l) := by
              have : (1 : ℝ) ≤ (2 : ℝ) ^ (n - L_col - l) := one_le_pow₀ (by norm_num)
              push_cast; linarith
            gcongr; exact_mod_cast hcells_card
        _ = 2 * ((n : ℝ) + 2) / (2 : ℝ) ^ (L_col - l) := by
            have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (2 * l) * (2 : ℝ) ^ (n - L_col - l) * (2 : ℝ) ^ (L_col - l) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            rw [hpow]; field_simp [show (2 : ℝ) ^ (2 * l) ≠ 0 by positivity,
              show (2 : ℝ) ^ (n - L_col - l) ≠ 0 by positivity,
              show (2 : ℝ) ^ (L_col - l) ≠ 0 by positivity]
    -- Bound `2 * (n + 2) / 2^(L_col - l) ≤ exp(-Z n / (4 * E_eta))` using `L_col - l ≥ n / (6 * Ad1)`
    refine le_trans hsum_rem ?_
    have hdiff_ge : (n : ℝ) / (6 * (Ad1 : ℝ)) ≤ ((L_col - l : ℕ) : ℝ) := by
      have h1 : (n : ℝ) / (3 * (Ad1 : ℝ)) - 1 ≤ (L_col : ℝ) := by
        have hlt := Nat.lt_div_mul_add (by omega : 0 < 3 * Ad1) (a := n)
        have hlt' : n < (L_col + 1) * (3 * Ad1) := by
          calc n < L_col * (3 * Ad1) + 3 * Ad1 := hlt
            _ = (L_col + 1) * (3 * Ad1) := by ring
        have hcast : (n : ℝ) < ((L_col : ℝ) + 1) * (3 * (Ad1 : ℝ)) := by exact_mod_cast hlt'
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
      have h2 : (l : ℝ) ≤ (n : ℝ) / (8 * (Ad1 : ℝ)) := by
        have hdiv : (l : ℝ) ≤ (n : ℝ) / (k_d : ℝ) := by
          have hkd_pos : (0 : ℝ) < (k_d : ℝ) := by exact_mod_cast (show 0 < k_d by omega)
          rw [le_div_iff₀ hkd_pos]
          dsimp only [l, width]
          calc ((n / (k_d + 2) : ℕ) : ℝ) * (k_d : ℝ)
              ≤ ((n / (k_d + 2) : ℕ) : ℝ) * ((k_d + 2 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_add_right k_d 2)) (by positivity)
            _ = (((n / (k_d + 2)) * (k_d + 2) : ℕ) : ℝ) := by rw [Nat.cast_mul]
            _ ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.div_mul_le_self n (k_d + 2))
        have hk8 : (8 * (Ad1 : ℝ)) ≤ (k_d : ℝ) := by exact_mod_cast (le_trans (by omega) hk_ge_8Ad)
        exact le_trans hdiv (div_le_div_of_nonneg_left (by positivity) (by positivity) hk8)
      have h3 : 48 * (Ad1 : ℝ) ≤ (n : ℝ) := by
        have hAdR : Ad1 ≤ R :=
          le_trans (by omega) (le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 ^ 18 * E_eta)) le_rfl)
        have h48R : 48 * R ≤ R ^ 16 := by
          calc 48 * R ≤ R * R := Nat.mul_le_mul_right R (le_trans (by norm_num) hR_ge)
            _ = R ^ 2 := by ring
            _ ≤ R ^ 16 := Nat.pow_le_pow_right (le_trans (by norm_num) hR_ge) (by norm_num)
        have h48Ad : 48 * Ad1 ≤ R ^ 16 := le_trans (Nat.mul_le_mul_left 48 hAdR) h48R
        have hR16_N0 : R ^ 16 ≤ N0 := by dsimp only [R, N0, descentN0]; exact le_rfl
        exact_mod_cast le_trans h48Ad (le_trans hR16_N0 (le_trans (by omega : N0 ≤ 2 * N0) hn_large))
      have hcast_sub : ((L_col - l : ℕ) : ℝ) = (L_col : ℝ) - (l : ℝ) := Nat.cast_sub hl_le_Lcol
      rw [hcast_sub]
      have h4 : (n : ℝ) / (3 * (Ad1 : ℝ)) - 1 - (n : ℝ) / (8 * (Ad1 : ℝ)) ≥ (n : ℝ) / (6 * (Ad1 : ℝ)) := by
        have hAd_pos : (0 : ℝ) < (Ad1 : ℝ) := by positivity
        have hcalc : (n : ℝ) / (3 * (Ad1 : ℝ)) - (n : ℝ) / (8 * (Ad1 : ℝ)) - (n : ℝ) / (6 * (Ad1 : ℝ)) =
            (n : ℝ) / (24 * (Ad1 : ℝ)) := by field_simp; ring
        have hge2 : (2 : ℝ) ≤ (n : ℝ) / (24 * (Ad1 : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      linarith
    have hlog_ge1 : 1 ≤ Real.log (2 * (n : ℝ)) := by
      have : Real.exp 1 ≤ 2 * (n : ℝ) := by
        have : 2 ^ 18 ≤ n := le_trans hR_ge
          (le_trans (Nat.le_self_pow (by norm_num) R) (le_trans (by omega : N0 ≤ 2 * N0) hn_large))
        have hn' : (2 ^ 18 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith [Real.exp_one_lt_d9]
      exact (Real.le_log_iff_exp_le (by positivity)).mpr this
    have hZ_le : Z n ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      unfold Z; exact div_le_self (by positivity) (Real.one_le_rpow hlog_ge1 (by norm_num))
    have hlog2n : Real.log (2 * ((n : ℝ) + 2)) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : 2 * ((n : ℝ) + 2) ≤ (2 * (n : ℝ)) ^ 2 := by
        have hn2 : (4 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans (by norm_num : 4 ≤ 2 ^ 18)
            (le_trans hR_ge (le_trans (Nat.le_self_pow (by norm_num) R) (le_trans (by omega : N0 ≤ 2 * N0) hn_large)))
        calc 2 * ((n : ℝ) + 2) ≤ 2 * ((n : ℝ) + (n : ℝ)) := by linarith
          _ = 4 * (n : ℝ) := by ring
          _ ≤ (n : ℝ) * (4 * (n : ℝ)) := le_mul_of_one_le_left (by positivity) (by linarith)
          _ = (2 * (n : ℝ)) ^ 2 := by ring
      have h2 : Real.log (2 * ((n : ℝ) + 2)) ≤ 2 * Real.log (2 * (n : ℝ)) := by
        calc Real.log (2 * ((n : ℝ) + 2)) ≤ Real.log ((2 * (n : ℝ)) ^ 2) := Real.log_le_log (by positivity) h1
          _ = 2 * Real.log (2 * (n : ℝ)) := by rw [Real.log_pow]; norm_num
      have h3 : Real.log (2 * (n : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h32 := log_le_rpow_sixteenth hn1
        have hn232 : (2 ^ 32 : ℝ) ≤ (n : ℝ) := by
          have h232 : 2 ^ 32 ≤ R ^ 16 := by
            calc 2 ^ 32 ≤ (2 ^ 18) ^ 16 := by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
              _ ≤ R ^ 16 := Nat.pow_le_pow_left hR_ge 16
          exact_mod_cast le_trans h232 (le_trans (le_rfl : R ^ 16 ≤ N0) (le_trans (by omega : N0 ≤ 2 * N0) hn_large))
        have h32' : (32 : ℝ) ≤ (n : ℝ) ^ (3 / 16 : ℝ) := by
          calc (32 : ℝ) = (2 ^ (5 : ℝ)) := by norm_num
            _ ≤ (2 ^ (32 : ℝ)) ^ (3 / 16 : ℝ) := by
                rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = ((2 ^ 32 : ℝ)) ^ (3 / 16 : ℝ) := by norm_num
            _ ≤ (n : ℝ) ^ (3 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) hn232 (by norm_num)
        calc Real.log (2 * (n : ℝ)) ≤ 32 * (n : ℝ) ^ (1 / 16 : ℝ) := h32
          _ ≤ (n : ℝ) ^ (3 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) := mul_le_mul_of_nonneg_right h32' (by positivity)
          _ = (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
      linarith
    have hAd_n34 : 36 * (Ad1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
      have hR16 : (R : ℝ) ^ 16 ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_rfl : R ^ 16 ≤ N0) (le_trans (by omega : N0 ≤ 2 * N0) hn_large)
      have hR12 : (R : ℝ) ^ 12 ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
        calc (R : ℝ) ^ 12 = ((R : ℝ) ^ (16 : ℕ)) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_natCast (R : ℝ) 12, ← Real.rpow_natCast (R : ℝ) 16, ← Real.rpow_mul (Nat.cast_nonneg R)]; norm_num
          _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hR16 (by norm_num)
      have hR36 : (36 : ℝ) ≤ (R : ℝ) := by
        have : (2 ^ 18 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge
        linarith
      have hR1 : (1 : ℝ) ≤ (R : ℝ) := by linarith
      have hAdR : (Ad1 : ℝ) ≤ (R : ℝ) := by
        have : Ad1 ≤ R := le_trans (by omega) (le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 ^ 18 * E_eta)) le_rfl)
        exact_mod_cast this
      calc 36 * (Ad1 : ℝ) ≤ (R : ℝ) * (R : ℝ) := mul_le_mul hR36 hAdR (by positivity) (by positivity)
        _ = (R : ℝ) ^ 2 := by ring
        _ ≤ (R : ℝ) ^ 12 := pow_le_pow_right₀ hR1 (by norm_num)
        _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) := hR12
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hcomb : Real.log (2 * ((n : ℝ) + 2)) + Z n / (4 * (E_eta : ℝ)) ≤
        ((L_col - l : ℕ) : ℝ) * Real.log 2 := by
      have hE4 : Z n / (4 * (E_eta : ℝ)) ≤ Z n :=
        div_le_self (le_of_lt (Z_pos hn1)) (by exact_mod_cast (show 1 ≤ 4 * E_eta by omega))
      have h3n14 : 3 * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) / (12 * (Ad1 : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        calc 3 * (n : ℝ) ^ (1 / 4 : ℝ) * (12 * (Ad1 : ℝ))
            = (36 * (Ad1 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
          _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right hAd_n34 (by positivity)
          _ = (n : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
      have hLlog2 : (n : ℝ) / (12 * (Ad1 : ℝ)) ≤ ((L_col - l : ℕ) : ℝ) * Real.log 2 := by
        calc (n : ℝ) / (12 * (Ad1 : ℝ)) = ((n : ℝ) / (6 * (Ad1 : ℝ))) * (1 / 2 : ℝ) := by ring
          _ ≤ ((L_col - l : ℕ) : ℝ) * Real.log 2 := mul_le_mul hdiff_ge hlog2 (by norm_num) (by positivity)
      linarith
    rw [div_le_iff₀ (by positivity),
        show (2 : ℝ) ^ (L_col - l) = Real.exp (((L_col - l : ℕ) : ℝ) * Real.log 2) by
          rw [← Real.log_pow, Real.exp_log (by positivity)],
        ← Real.exp_add,
        show 2 * ((n : ℝ) + 2) = Real.exp (Real.log (2 * ((n : ℝ) + 2))) from (Real.exp_log (by positivity)).symm]
    exact Real.exp_le_exp.mpr (by linarith)
  -- Final combination: `(2 * C_gap_nat + 10) * exp(-Z n / (4 * E_eta)) ≤ scale k_d * exp(-Z n / scale k_d)`
  have hcomb_final : (2 * (C_gap_nat : ℝ) + 10) * Real.exp (-(Z n / (4 * (E_eta : ℝ)))) ≤
      scale k_d * Real.exp (-(Z n / scale k_d)) := by
    have hsc_ge1 : (2 * (C_gap_nat : ℝ) + 10) ≤ scale k_d := by
      unfold scale
      have : 2 * C_gap_nat + 10 ≤ k_d := by omega
      have hcast : (2 * (C_gap_nat : ℝ) + 10) ≤ (k_d : ℝ) := by exact_mod_cast this
      linarith
    have hsc_ge2 : 4 * (E_eta : ℝ) ≤ scale k_d := by
      unfold scale
      have : 4 * E_eta ≤ k_d := by
        have hc1 : 1 ≤ c_gap_inv := by
          by_contra h0; push_neg at h0
          have hc0 : c_gap_inv = 0 := by omega
          rw [hc0] at hcg; simp at hcg
          have : 0 < 1 / c_gap := by positivity
          linarith
        calc 4 * E_eta ≤ 8 * E_eta * 1 := by omega
          _ ≤ 8 * E_eta * c_gap_inv := Nat.mul_le_mul_left (8 * E_eta) hc1
          _ ≤ k_d := by omega
      have hcast : 4 * (E_eta : ℝ) ≤ (k_d : ℝ) := by exact_mod_cast this
      linarith
    have hexp_le : Real.exp (-(Z n / (4 * (E_eta : ℝ)))) ≤ Real.exp (-(Z n / scale k_d)) := by
      apply Real.exp_le_exp.mpr
      have := div_le_div_of_nonneg_left (le_of_lt (Z_pos hn1)) (by positivity) hsc_ge2
      linarith
    exact mul_le_mul hsc_ge1 hexp_le (le_of_lt (Real.exp_pos _)) (by unfold scale; positivity)
  linarith [hsplit, hmain, hrem, hcomb_final]

/-! ## Section 8: Main theorems (`independentPrefixes_of_estimates`, `thm_main_of_estimates`) -/

/-- Deduction of `D40Bridge.independentPrefixes` from the frozen `Spec.D40d` and `Spec.D40c`
estimates (T-H1b). Note that `DigitSums.H1A.InternalSpecs.lem_walsh` is discharged unconditionally via
`D40cWalsh.lem_walsh_effective` rather than taken as a hypothesis. -/
theorem independentPrefixes_of_estimates
    (hbox : DigitSums.H1A.InternalSpecs.prop_box)
    (hsamp : DigitSums.H1A.InternalSpecs.prop_sampler)
    (hgap : DigitSums.H1A.InternalSpecs.prop_gap)
    (hmass : DigitSums.H1A.InternalSpecs.lem_mass) :
    D40Bridge.independentPrefixes := by
  obtain ⟨K_box, hKb_comp, hbox_spec⟩ := hbox
  obtain ⟨W_samp, K_samp, hWs_comp, hKs_comp, hsamp_spec⟩ := hsamp
  obtain ⟨a_gap, c_gap, C_gap, ha_gap, hc_gap, hC_gap, hgap_spec⟩ := hgap
  obtain ⟨A_gap, hAg⟩ := exists_nat_ge ((2 : ℝ) / a_gap)
  obtain ⟨C_gap_nat, hCg⟩ := exists_nat_ge C_gap
  obtain ⟨c_gap_inv, hcg⟩ := exists_nat_ge (1 / c_gap)
  let k : ℕ → ℕ := descentK K_box W_samp K_samp A_gap C_gap_nat c_gap_inv
  refine ⟨k, computable_descentK hKb_comp hWs_comp hKs_comp A_gap C_gap_nat c_gap_inv, ?_⟩
  intro d hd n hn P T hP
  set N0 := descentN0 K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d
  by_cases hn_big : 2 * N0 ≤ n
  · exact independent_prefixes_large_n (Kw := ((blockCountBound W_samp A_gap d *
        threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d) : ℕ) : ℝ))
      hbox_spec hsamp_spec ha_gap hc_gap hC_gap
      (fun n hn l hl h2l sc mask hsc hmask _ L U j hL hLU hU =>
        hgap_spec n hn l hl h2l sc mask hsc hmask L U j hL hLU hU)
      hmass hAg hCg hcg d hd le_rfl n hn_big P T hP
  · -- Small-`n` regime (`1 ≤ n < 2 * N0`): `trivial_cellSum_bound` (`≤ n + 2`)
    -- together with `Z n ≤ 4 * n < 8 * N0 < scale (k d)`, so `exp(-Z n / scale (k d)) ≥ exp(-1) ≥ 1 / 3`,
    -- and `scale (k d) / 3 ≥ (8 * N0 + 1) / 3 ≥ 2 * N0 + 2 ≥ n + 2`.
    push_neg at hn_big
    have htriv := trivial_cellSum_bound (width n (k d)) P T
    have hR_ge : 2 ^ 18 ≤ descentBase K_box W_samp K_samp A_gap C_gap_nat c_gap_inv d := by
      unfold descentBase
      have h1 : 1 ≤ 4 * c_gap_inv * (massBudget (boxScaleBound K_box W_samp A_gap d)
          (totalTests W_samp A_gap d) + 4 * (blockCountBound W_samp A_gap d *
          threshMult (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d)) + 8 + 1) + 4 := by omega
      have h2 : 1 ≤ collarRecip W_samp A_gap d d + sampScaleBound W_samp K_samp A_gap d +
          totalTests W_samp A_gap d + boxScaleBound K_box W_samp A_gap d +
          massBudget (boxScaleBound K_box W_samp A_gap d) (totalTests W_samp A_gap d) +
          C_gap_nat + c_gap_inv + 16 := by omega
      calc 2 ^ 18 = 2 ^ 18 * 1 * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    have hN0_ge : 2 ^ 18 ≤ N0 := le_trans hR_ge (Nat.le_self_pow (by norm_num) _)
    have hk_ge : 8 * N0 ≤ k d := le_trans (le_max_right _ _) (le_max_right _ _)
    have hsc_ge : 8 * (N0 : ℝ) + 1 ≤ scale (k d) := by
      unfold scale; exact_mod_cast (show 8 * N0 + 1 ≤ k d + 1 by omega)
    have hZ_le_4n : Z n ≤ 4 * (n : ℝ) := by
      unfold Z
      have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
        have h1 : Real.log 2 ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
        linarith [Real.log_two_gt_d9]
      have hden : (1 / 4 : ℝ) ≤ Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) := by
        have h1 : (1 / 2 : ℝ) ^ (7 / 4 : ℝ) ≤ Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hlog_ge (by norm_num)
        have h2 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (7 / 4 : ℝ) := by
          have : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ (1 / 2 : ℝ) ^ (7 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
          calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
            _ ≤ (1 / 2 : ℝ) ^ (7 / 4 : ℝ) := this
        linarith
      have hnum : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      calc (n : ℝ) ^ (1 / 4 : ℝ) / Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ)
          ≤ (n : ℝ) / (1 / 4 : ℝ) := div_le_div₀ (by linarith) hnum (by norm_num) hden
        _ = 4 * (n : ℝ) := by ring
    have hZ_div_le1 : Z n / scale (k d) ≤ 1 := by
      rw [div_le_one (by unfold scale; positivity)]
      have hn_lt : (n : ℝ) ≤ 2 * (N0 : ℝ) := by exact_mod_cast (le_of_lt hn_big)
      linarith
    have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-(Z n / scale (k d))) := by
      have h1 : Real.exp (-1) ≤ Real.exp (-(Z n / scale (k d))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      linarith
    have hn_le_N0 : (n : ℝ) + 2 ≤ scale (k d) * (1 / 3 : ℝ) := by
      have hn_lt : (n : ℝ) ≤ 2 * (N0 : ℝ) := by exact_mod_cast (le_of_lt hn_big)
      have hN0' : (2 ^ 18 : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hN0_ge
      linarith
    calc ∑ z ∈ cells n (width n (k d)), ‖cellSum (width n (k d)) z (P z) 0 (T z)‖
        ≤ (n : ℝ) + 2 := htriv
      _ ≤ scale (k d) * (1 / 3 : ℝ) := hn_le_N0
      _ ≤ scale (k d) * Real.exp (-(Z n / scale (k d))) :=
          mul_le_mul_of_nonneg_left hexp_ge (by unfold scale; positivity)

/-- Deduction of `DigitSums.H1A.Spec.thm_main` from the frozen `Spec.D40d` and `Spec.D40c` estimates. -/
theorem thm_main_of_estimates
    (hbox : DigitSums.H1A.InternalSpecs.prop_box)
    (hsamp : DigitSums.H1A.InternalSpecs.prop_sampler)
    (hgap : DigitSums.H1A.InternalSpecs.prop_gap)
    (hmass : DigitSums.H1A.InternalSpecs.lem_mass) :
    DigitSums.H1A.Spec.thm_main :=
  D40Bridge.thm_main_part_prefix (independentPrefixes_of_estimates hbox hsamp hgap hmass)

end

end H1Descent
