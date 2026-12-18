import DigitSums.H1A.Spec
/-!
# D40 Shell and Independent-Prefix Bridge

This module reduces the remaining internal obligation `D40Bridge.independentPrefixes`
(and hence the frozen headline `DigitSums.H1A.Spec.thm_main`) to `D40ShellBridge.oddShellFull`:
an estimate on odd integers in the single top dyadic shell `[2^(n-1), 2^n)` with no
interval or prefix cutoffs.

Reduction chain proved in full:
1. `oddShellFull → shellFull`: removes the unique even prime power `2^(n-1)` in `[2^(n-1), 2^n)`.
2. `shellFull → commonFullInterval`: decomposes `[0, 2^n)` into `[0, 2^(n/2))` plus shells
   `[2^(m-1), 2^m)` for `n/2 < m ≤ n`, restricting phases affinely and projecting labels.
3. `commonFullInterval → independentPrefixes`: rounds each coarse-cell prefix `[0, T z)` to
   complete fine top-`L` bins plus at most one partial bin of size `≤ 2^(n - L - l)`.
4. `independentPrefixes → DigitSums.H1A.Spec.thm_main`: recovers arbitrary independent cell intervals
   and every pure exponent `0 < β < 1/4`.

Also includes the zero-guard carry reset lemma (`carryStep_zero_reset`) for Appendix A packets.
-/

namespace D40ShellBridge

open DigitSums.H1A.Spec Finset
open scoped BigOperators

noncomputable section

/-- Normalized summand restricted to odd integers in the top shell `[2^(n-1), 2^n)`. -/
def oddShellTerm {n : ℕ} (P : Phase n) (m : ℕ) : ℂ :=
  if 2^(n - 1) ≤ m ∧ m % 2 = 1 then term P m else 0

/-- Cell sum over odd integers in the top shell `[2^(n-1), 2^n)`. -/
def oddShellCellSum {n : ℕ} (l : ℕ) (z : Label) (P : Phase n) : ℂ :=
  ∑ m ∈ (range (2^n)).filter (fun m => label n l m = z), oddShellTerm P m

/-- Cell sum over the full top shell `[2^(n-1), 2^n)`. -/
def shellCellSum {n : ℕ} (l : ℕ) (z : Label) (P : Phase n) : ℂ :=
  cellSum l z P (2^(n - 1)) (2^n)

/-- Cell sum over the full dyadic range `[0, 2^n)`. -/
def fullCellSum {n : ℕ} (l : ℕ) (z : Label) (P : Phase n) : ℂ :=
  ∑ m ∈ (range (2^n)).filter (fun m => label n l m = z), term P m

/-- Internal analytic obligation on odd integers in the single top shell `[2^(n-1), 2^n)`
with no interval or prefix cutoffs. -/
def oddShellFull : Prop :=
  ∃ k : ℕ → ℕ, Computable k ∧ ∀ d : ℕ, 1 ≤ d →
    ∀ n : ℕ, 1 ≤ n → ∀ P : Label → Phase n,
      (∀ z ∈ cells n (width n (k d)), degreeLE d (P z)) →
      ∑ z ∈ cells n (width n (k d)), ‖oddShellCellSum (width n (k d)) z (P z)‖ ≤
        scale (k d) * Real.exp (-(Z n / scale (k d)))

/-- Internal obligation on all integers in the single top shell `[2^(n-1), 2^n)`. -/
def shellFull : Prop :=
  ∃ k : ℕ → ℕ, Computable k ∧ ∀ d : ℕ, 1 ≤ d →
    ∀ n : ℕ, 1 ≤ n → ∀ P : Label → Phase n,
      (∀ z ∈ cells n (width n (k d)), degreeLE d (P z)) →
      ∑ z ∈ cells n (width n (k d)), ‖shellCellSum (width n (k d)) z (P z)‖ ≤
        scale (k d) * Real.exp (-(Z n / scale (k d)))

/-- Internal obligation on the full dyadic range `[0, 2^n)` without interval cutoffs. -/
def commonFullInterval : Prop :=
  ∃ k : ℕ → ℕ, Computable k ∧ ∀ d : ℕ, 1 ≤ d →
    ∀ n : ℕ, 1 ≤ n → ∀ P : Label → Phase n,
      (∀ z ∈ cells n (width n (k d)), degreeLE d (P z)) →
      ∑ z ∈ cells n (width n (k d)), ‖fullCellSum (width n (k d)) z (P z)‖ ≤
        scale (k d) * Real.exp (-(Z n / scale (k d)))

/-- Internal analytic obligation on a prefix chosen independently in each cell
(matching `D40Bridge.independentPrefixes`). -/
def independentPrefixes : Prop :=
  ∃ k : ℕ → ℕ, Computable k ∧ ∀ d : ℕ, 1 ≤ d →
    ∀ n : ℕ, 1 ≤ n → ∀ (P : Label → Phase n) (T : Label → ℕ),
      (∀ z ∈ cells n (width n (k d)), degreeLE d (P z)) →
      ∑ z ∈ cells n (width n (k d)), ‖cellSum (width n (k d)) z (P z) 0 (T z)‖ ≤
        scale (k d) * Real.exp (-(Z n / scale (k d)))

/-! ### Computability and elementary real inequalities -/

private lemma computable_mul_add {k : ℕ → ℕ} (hk : Computable k) (a b : ℕ) :
    Computable (fun d => a * k d + b) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const a) hk)
    (Computable.const b)

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)]
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h2 : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
    calc
      (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
          ≤ (Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right h1 hpos.le
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma Z_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ Z n := by
  unfold Z
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  exact div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hlog.le _)

private lemma Z_le_four_mul {n : ℕ} (hn : 1 ≤ n) : Z n ≤ 4 * (n : ℝ) := by
  unfold Z
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ)) :=
    le_trans half_le_log_two (Real.log_le_log (by norm_num) (by linarith))
  have hden : (1 / 4 : ℝ) ≤ Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) := by
    have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    calc
      (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := hsq
      _ ≤ (1 / 2 : ℝ) ^ (7 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ ≤ Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) hlog_ge (by norm_num)
  have hnum : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := by
    calc
      (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  rw [div_le_iff₀ (by linarith)]
  calc
    (n : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) := hnum
    _ = 4 * (n : ℝ) * (1 / 4 : ℝ) := by ring
    _ ≤ 4 * (n : ℝ) * Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hden (by linarith)

private lemma Z_ge_half {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (h2m : n ≤ 2 * m) :
    (1 / 2 : ℝ) * Z n ≤ Z m := by
  unfold Z
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (hm.trans hmn)
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have h2m' : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast h2m
  have hlogm : 0 < Real.log (2 * (m : ℝ)) := Real.log_pos (by linarith)
  have hlogn : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hden_le : Real.log (2 * (m : ℝ)) ^ (7 / 4 : ℝ) ≤ Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) :=
    Real.rpow_le_rpow hlogm.le (Real.log_le_log (by linarith) (by linarith)) (by norm_num)
  have htwo : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    calc
      (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  have hnum : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (2 * (m : ℝ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by linarith) h2m' (by norm_num)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith)] at h1
    have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg (by linarith) _)
    linarith
  calc
    (1 / 2 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ) / Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ))
        = ((1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) / Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) := by
      ring
    _ ≤ (m : ℝ) ^ (1 / 4 : ℝ) / Real.log (2 * (n : ℝ)) ^ (7 / 4 : ℝ) :=
      div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hlogn.le _)
    _ ≤ (m : ℝ) ^ (1 / 4 : ℝ) / Real.log (2 * (m : ℝ)) ^ (7 / 4 : ℝ) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_pos_of_pos hlogm _) hden_le

private lemma mul_exp_neg_le {a x : ℝ} (ha : 0 < a) :
    x * Real.exp (-(a * x)) ≤ (2 / a) * Real.exp (-((a / 2) * x)) := by
  have h1 : (a / 2) * x ≤ Real.exp ((a / 2) * x) := by
    linarith [Real.add_one_le_exp ((a / 2) * x)]
  have h2 : 0 ≤ (2 / a) * Real.exp (-(a * x)) := by positivity
  calc
    x * Real.exp (-(a * x))
        = ((a / 2) * x) * ((2 / a) * Real.exp (-(a * x))) := by
      field_simp [ha.ne']
    _ ≤ Real.exp ((a / 2) * x) * ((2 / a) * Real.exp (-(a * x))) :=
      mul_le_mul_of_nonneg_right h1 h2
    _ = (2 / a) * (Real.exp ((a / 2) * x) * Real.exp (-(a * x))) := by ring
    _ = (2 / a) * Real.exp (-((a / 2) * x)) := by
      rw [← Real.exp_add]
      congr 2
      ring

private lemma inv_pow_two_le_exp_half (r : ℕ) :
    ((2 : ℝ) ^ r)⁻¹ ≤ Real.exp (-((1 / 2 : ℝ) * (r : ℝ))) := by
  have hpow : (2 : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hpow, ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  have h1 : (1 / 2 : ℝ) * (r : ℝ) ≤ (r : ℝ) * Real.log 2 := by
    rw [mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg r)
  linarith

private lemma norm_term_le {n m : ℕ} (hn : 1 ≤ n) (hm : m < 2^n) (P : Phase n) :
    ‖term P m‖ ≤ (3 * (n : ℝ)) / (2 : ℝ)^n := by
  unfold term
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcirc : ‖(AddCircle.toCircle (P (bits n m)) : ℂ)‖ = 1 := by simp
  have hden : ‖(2 : ℂ)^n‖ = (2 : ℝ)^n := by rw [norm_pow]; norm_num
  rw [hcirc, mul_one, hden]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hvm_nonneg : 0 ≤ ArithmeticFunction.vonMangoldt m :=
    ArithmeticFunction.vonMangoldt_nonneg
  have hvm_le : ArithmeticFunction.vonMangoldt m ≤ (n : ℝ) := by
    calc
      ArithmeticFunction.vonMangoldt m ≤ Real.log (m : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      _ ≤ (n : ℝ) := by
        by_cases hm0 : m = 0
        · simp [hm0]
        · have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
          have hmlt : (m : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast hm.le
          calc
            Real.log (m : ℝ) ≤ Real.log ((2 : ℝ)^n) := Real.log_le_log hmpos hmlt
            _ = (n : ℝ) * Real.log 2 := Real.log_pow 2 n
            _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg n)
            _ = (n : ℝ) := mul_one _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : (0 : ℝ) ≤ if m % 2 = 1 then 2 else 0 := by split_ifs <;> norm_num
  have hc2 : (if m % 2 = 1 then (2 : ℝ) else 0) ≤ 2 := by split_ifs <;> norm_num
  rw [abs_le]
  constructor <;> linarith

private lemma sum_inv_pow_two_range_le (b : ℕ) :
    ∑ j ∈ range b, ((2 : ℝ)^j)⁻¹ ≤ 2 := by
  have hid : ∀ k : ℕ, ∑ j ∈ range k, ((2 : ℝ)^j)⁻¹ = 2 - 2 * ((2 : ℝ)^k)⁻¹ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, pow_succ, mul_inv]
      ring
  rw [hid b]
  have hnonneg : (0 : ℝ) ≤ 2 * ((2 : ℝ)^b)⁻¹ := by positivity
  linarith

/-! ### Label projection and cell refinement -/

/-- Projection from a fine `L`-label to a coarse `l`-label (`l ≤ L ≤ n`). -/
def projLabel (l L : ℕ) (w : Label) : Label :=
  (w.1 % 2^l, w.2 / 2^(L - l))

private lemma projLabel_label {n l L : ℕ} (hlL : l ≤ L) (hLn : L ≤ n) (m : ℕ) :
    projLabel l L (label n L m) = label n l m :=
  Prod.ext
    (Nat.mod_mod_of_dvd m (Nat.pow_dvd_pow 2 hlL))
    (by
      dsimp only [projLabel, label]
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      have hexp : n - L + (L - l) = n - l := by omega
      rw [hexp])

private lemma projLabel_mem_cells {n l L : ℕ} (hlL : l ≤ L) (hLn : L ≤ n)
    {w : Label} (hw : w ∈ cells n L) : projLabel l L w ∈ cells n l := by
  rcases mem_image.mp hw with ⟨m, hm, rfl⟩
  rw [projLabel_label hlL hLn]
  exact mem_image_of_mem (label n l) hm

private lemma sum_coarse_le_sum_fine {n l L : ℕ} (hlL : l ≤ L) (hLn : L ≤ n)
    (f : Label → ℕ → ℂ) :
    ∑ z ∈ cells n l, ‖∑ m ∈ (range (2^n)).filter (fun m => label n l m = z), f z m‖ ≤
      ∑ w ∈ cells n L, ‖∑ m ∈ (range (2^n)).filter (fun m => label n L m = w),
        f (projLabel l L w) m‖ := by
  classical
  calc
    ∑ z ∈ cells n l, ‖∑ m ∈ (range (2^n)).filter (fun m => label n l m = z), f z m‖
        ≤ ∑ z ∈ cells n l, ∑ w ∈ (cells n L).filter (fun w => projLabel l L w = z),
            ‖∑ m ∈ (range (2^n)).filter (fun m => label n L m = w), f (projLabel l L w) m‖ := by
      apply sum_le_sum
      intro z _
      have hfib :
          ∑ m ∈ (range (2^n)).filter (fun m => label n l m = z), f z m =
            ∑ w ∈ (cells n L).filter (fun w => projLabel l L w = z),
              ∑ m ∈ (range (2^n)).filter (fun m => label n L m = w), f (projLabel l L w) m := by
        have h1 := (sum_fiberwise_of_maps_to
          (s := (range (2^n)).filter (fun m => label n l m = z))
          (t := (cells n L).filter (fun w => projLabel l L w = z))
          (g := label n L)
          (f := fun m => f z m)
          (fun m hm => by
            rw [mem_filter] at hm ⊢
            exact ⟨mem_image_of_mem (label n L) hm.1, by rw [projLabel_label hlL hLn, hm.2]⟩)).symm
        rw [h1]
        apply sum_congr rfl
        intro w hw
        rw [mem_filter] at hw
        rw [hw.2]
        apply sum_congr _ (fun _ _ => rfl)
        ext m
        simp only [mem_filter]
        constructor
        · rintro ⟨⟨hm, _⟩, hmw⟩
          exact ⟨hm, hmw⟩
        · rintro ⟨hm, hmw⟩
          exact ⟨⟨hm, by rw [← projLabel_label hlL hLn, hmw, hw.2]⟩, hmw⟩
      rw [hfib]
      exact norm_sum_le _ _
    _ = ∑ w ∈ cells n L, ‖∑ m ∈ (range (2^n)).filter (fun m => label n L m = w),
          f (projLabel l L w) m‖ :=
      sum_fiberwise_of_maps_to (fun w hw => projLabel_mem_cells hlL hLn hw) _

/-! ### Stage 1: `oddShellFull → shellFull` -/

private lemma not_isPrimePow_even_shell {n m : ℕ}
    (hlo : 2^(n - 1) < m) (hhi : m < 2^n) (heven : m % 2 ≠ 1) : ¬ IsPrimePow m := by
  intro hpp
  rcases hpp with ⟨p, k, hp, _, hpk⟩
  have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
  rw [← hpk] at h2m
  have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2m
  rcases h2p with ⟨q, rfl⟩
  have hq : q = 1 := by
    have hne0 : 2 * q ≠ 0 := hp.ne_zero
    rcases hp.dvd_or_dvd (dvd_refl (2 * q)) with h | h
    · have hle : 2 * q ≤ 2 := Nat.le_of_dvd (by norm_num) h
      omega
    · have hle : 2 * q ≤ q := Nat.le_of_dvd (by omega) h
      omega
  subst hq
  simp only [mul_one] at hpk
  rw [← hpk] at hlo hhi
  have h1 : n - 1 < k := by
    by_contra hk
    have hle : 2 ^ k ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2 : k < n := by
    by_contra hk
    have hle : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  omega

private lemma even_shell_term_eq_zero {n m : ℕ}
    (hlo : 2^(n - 1) ≤ m) (hhi : m < 2^n) (heven : m % 2 ≠ 1) (hne : m ≠ 2^(n - 1))
    (P : Phase n) : term P m = 0 := by
  have hlt : 2^(n - 1) < m := lt_of_le_of_ne hlo hne.symm
  have hnotpp : ¬ IsPrimePow m := not_isPrimePow_even_shell hlt hhi heven
  have hvm : ArithmeticFunction.vonMangoldt m = 0 := by
    simp [ArithmeticFunction.vonMangoldt_apply, hnotpp]
  unfold term
  simp [hvm, heven]

theorem shellFull_of_oddShellFull (h : oddShellFull) : shellFull := by
  classical
  obtain ⟨k0, hk0, hodd⟩ := h
  refine ⟨fun d => 1 * k0 d + 16, computable_mul_add hk0 1 16, ?_⟩
  intro d hd n hn P hP
  dsimp only at hP ⊢
  simp only [one_mul] at hP ⊢
  let l := width n (k0 d + 16)
  let L := width n (k0 d)
  have hlL : l ≤ L := Nat.div_le_div_left (by omega) (by omega)
  have hLn : L ≤ n := Nat.div_le_self n _
  have hodd_bound :
      ∑ z ∈ cells n l, ‖oddShellCellSum l z (P z)‖ ≤
        scale (k0 d) * Real.exp (-(Z n / scale (k0 d + 16))) := by
    calc
      ∑ z ∈ cells n l, ‖oddShellCellSum l z (P z)‖
          ≤ ∑ w ∈ cells n L, ‖oddShellCellSum L w (P (projLabel l L w))‖ :=
        sum_coarse_le_sum_fine hlL hLn (fun z m => oddShellTerm (P z) m)
      _ ≤ scale (k0 d) * Real.exp (-(Z n / scale (k0 d))) :=
        hodd d hd n hn (fun w => P (projLabel l L w))
          (fun w hw => hP _ (projLabel_mem_cells hlL hLn hw))
      _ ≤ scale (k0 d) * Real.exp (-(Z n / scale (k0 d + 16))) := by
        apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
        apply Real.exp_le_exp.mpr
        have hsc : scale (k0 d) ≤ scale (k0 d + 16) := by unfold scale; push_cast; linarith
        have hpos : 0 < scale (k0 d) := by unfold scale; positivity
        exact neg_le_neg (div_le_div_of_nonneg_left (Z_nonneg hn) hpos hsc)
  let evenTerm : Label → ℕ → ℂ := fun z m =>
    if 2^(n - 1) ≤ m ∧ m % 2 ≠ 1 then term (P z) m else 0
  have heven_bound :
      ∑ z ∈ cells n l, ‖∑ m ∈ (range (2^n)).filter (fun m => label n l m = z), evenTerm z m‖ ≤
        12 * Real.exp (-(Z n / scale (k0 d + 16))) := by
    have hsum_even :
        ∑ z ∈ cells n l, ‖∑ m ∈ (range (2^n)).filter (fun m => label n l m = z), evenTerm z m‖ ≤
          (3 * (n : ℝ)) / (2 : ℝ)^n := by
      calc
        ∑ z ∈ cells n l, ‖∑ m ∈ (range (2^n)).filter (fun m => label n l m = z), evenTerm z m‖
            ≤ ∑ z ∈ cells n l,
                ∑ m ∈ (range (2^n)).filter (fun m => label n l m = z), ‖evenTerm z m‖ :=
          sum_le_sum (fun _ _ => norm_sum_le _ _)
        _ = ∑ z ∈ cells n l,
              ∑ m ∈ (range (2^n)).filter (fun m => label n l m = z),
                ‖evenTerm (label n l m) m‖ := by
          apply sum_congr rfl
          intro z _
          apply sum_congr rfl
          intro m hm
          rw [(mem_filter.mp hm).2]
        _ = ∑ m ∈ range (2^n), ‖evenTerm (label n l m) m‖ :=
          sum_fiberwise_of_maps_to (fun m hm => mem_image_of_mem (label n l) hm) _
        _ = ‖evenTerm (label n l (2^(n - 1))) (2^(n - 1))‖ := by
          apply sum_eq_single (2^(n - 1))
          · intro m hm hne
            have hlt : m < 2^n := mem_range.mp hm
            dsimp [evenTerm]
            split_ifs with hc
            · rw [even_shell_term_eq_zero hc.1 hlt hc.2 hne, norm_zero]
            · exact norm_zero
          · intro hnotmem
            exfalso
            apply hnotmem
            rw [mem_range]
            exact Nat.pow_lt_pow_right (by norm_num) (by omega)
        _ ≤ (3 * (n : ℝ)) / (2 : ℝ)^n := by
          dsimp [evenTerm]
          split_ifs
          · exact norm_term_le hn (Nat.pow_lt_pow_right (by norm_num) (by omega)) _
          · rw [norm_zero]; positivity
    calc
      ∑ z ∈ cells n l, ‖∑ m ∈ (range (2^n)).filter (fun m => label n l m = z), evenTerm z m‖
          ≤ (3 * (n : ℝ)) / (2 : ℝ)^n := hsum_even
      _ = 3 * ((n : ℝ) * ((2 : ℝ)^n)⁻¹) := by rw [div_eq_mul_inv]; ring
      _ ≤ 3 * ((n : ℝ) * Real.exp (-((1 / 2 : ℝ) * (n : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left (inv_pow_two_le_exp_half n) (Nat.cast_nonneg n)
      _ ≤ 3 * ((2 / (1 / 2 : ℝ)) * Real.exp (-(((1 / 2 : ℝ) / 2) * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_exp_neg_le (by norm_num)) (by norm_num)
      _ = 12 * Real.exp (-((1 / 4 : ℝ) * (n : ℝ))) := by
        rw [show ((1 / 2 : ℝ) / 2) = (1 / 4 : ℝ) by norm_num]
        ring
      _ ≤ 12 * Real.exp (-(Z n / scale (k0 d + 16))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have hsc : (16 : ℝ) ≤ scale (k0 d + 16) := by
          unfold scale; push_cast; linarith
        have hZ : Z n / scale (k0 d + 16) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
          rw [div_le_iff₀ (by linarith)]
          calc
            Z n ≤ 4 * (n : ℝ) := Z_le_four_mul hn
            _ = (1 / 4 : ℝ) * (n : ℝ) * 16 := by ring
            _ ≤ (1 / 4 : ℝ) * (n : ℝ) * scale (k0 d + 16) :=
              mul_le_mul_of_nonneg_left hsc (by positivity)
        linarith
  have hsplit :
      ∑ z ∈ cells n l, ‖shellCellSum l z (P z)‖ ≤
        ∑ z ∈ cells n l, ‖oddShellCellSum l z (P z)‖ +
          ∑ z ∈ cells n l,
            ‖∑ m ∈ (range (2^n)).filter (fun m => label n l m = z), evenTerm z m‖ := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro z _
    have heq :
        shellCellSum l z (P z) =
          oddShellCellSum l z (P z) +
            ∑ m ∈ (range (2^n)).filter (fun m => label n l m = z), evenTerm z m := by
      unfold shellCellSum cellSum oddShellCellSum
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro m hm
      have hmlt : m < 2^n := mem_range.mp (mem_filter.mp hm).1
      dsimp [inInterval, oddShellTerm, evenTerm]
      by_cases h1 : 2^(n - 1) ≤ m
      · by_cases h2 : m % 2 = 1
        · simp [h1, hmlt, h2]
        · simp [h1, hmlt, h2]
      · simp [h1]
    rw [heq]
    exact norm_add_le _ _
  have hsc_sum : scale (k0 d) + 12 ≤ scale (k0 d + 16) := by
    unfold scale; push_cast; linarith
  calc
    ∑ z ∈ cells n l, ‖shellCellSum l z (P z)‖
        ≤ scale (k0 d) * Real.exp (-(Z n / scale (k0 d + 16))) +
            12 * Real.exp (-(Z n / scale (k0 d + 16))) := by
      linarith [hsplit, hodd_bound, heven_bound]
    _ = (scale (k0 d) + 12) * Real.exp (-(Z n / scale (k0 d + 16))) := by ring
    _ ≤ scale (k0 d + 16) * Real.exp (-(Z n / scale (k0 d + 16))) :=
      mul_le_mul_of_nonneg_right hsc_sum (Real.exp_pos _).le

/-! ### Stage 2: `shellFull → commonFullInterval` -/

/-- Zero-padded embedding of an `m`-bit word into an `n`-bit word (`m ≤ n`). -/
def restrictWord {m n : ℕ} (_h : m ≤ n) (x : Word m) : Word n :=
  fun i => if hi : i.val < m then x ⟨i.val, hi⟩ else 0

/-- Affine restriction of an `n`-bit phase to an `m`-bit shell (`m ≤ n`). -/
def restrictPhase {m n : ℕ} (h : m ≤ n) (P : Phase n) : Phase m :=
  fun x => P (restrictWord h x)

private lemma restrictWord_add {m n : ℕ} (h : m ≤ n) (x y : Word m) :
    restrictWord h (x + y) = restrictWord h x + restrictWord h y := by
  funext i
  simp only [restrictWord, Pi.add_apply]
  split_ifs <;> simp

private lemma degreeLE_restrictPhase {m n : ℕ} (h : m ≤ n) :
    ∀ {d : ℕ} {P : Phase n}, degreeLE d P → degreeLE d (restrictPhase h P)
  | 0, P, hP => fun x y => hP (restrictWord h x) (restrictWord h y)
  | d + 1, P, hP => fun u => by
      have hstep : (fun x => restrictPhase h P (x + u) - restrictPhase h P x) =
          restrictPhase h (fun y => P (y + restrictWord h u) - P y) := by
        funext x
        simp [restrictPhase, restrictWord_add]
      rw [hstep]
      exact degreeLE_restrictPhase h (hP (restrictWord h u))

private lemma restrictWord_bits {m n x : ℕ} (h : m ≤ n) (hx : x < 2^m) :
    restrictWord h (bits m x) = bits n x := by
  funext i
  simp only [restrictWord, bits]
  by_cases hi : i.val < m
  · simp [hi]
  · have hfalse : x.testBit i.val = false :=
      Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (Nat.not_lt.mp hi)))
    simp [hi, hfalse]

private lemma term_restrict {m n x : ℕ} (h : m ≤ n) (hx : x < 2^m) (P : Phase n) :
    term P x = ((2 : ℂ)^(n - m))⁻¹ * term (restrictPhase h P) x := by
  unfold term restrictPhase
  rw [restrictWord_bits h hx]
  have hpow : (2 : ℂ)^n = (2 : ℂ)^(n - m) * (2 : ℂ)^m := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [hpow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Projection from a shell `L_m`-label on `[0, 2^m)` to the full-word `L`-label on `[0, 2^n)`. -/
def shellToFullLabel (m n L_m L : ℕ) (w : Label) : Label :=
  (w.1 % 2^L, w.2 / 2^((n - L) - (m - L_m)))

private lemma shellToFullLabel_label {m n L_m L : ℕ}
    (hL : L ≤ L_m) (hLm : L_m ≤ m) (hmn : m ≤ n) (x : ℕ) :
    shellToFullLabel m n L_m L (label m L_m x) = label n L x :=
  Prod.ext
    (Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 hL))
    (by
      dsimp only [shellToFullLabel, label]
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      have hexp : m - L_m + (n - L - (m - L_m)) = n - L := by omega
      rw [hexp])

private lemma shellToFullLabel_mem_cells {m n L_m L : ℕ}
    (hL : L ≤ L_m) (hLm : L_m ≤ m) (hmn : m ≤ n)
    {w : Label} (hw : w ∈ cells m L_m) :
    shellToFullLabel m n L_m L w ∈ cells n L := by
  rcases mem_image.mp hw with ⟨x, hx, rfl⟩
  rw [shellToFullLabel_label hL hLm hmn]
  exact mem_image_of_mem (label n L)
    (mem_range.mpr (lt_of_lt_of_le (mem_range.mp hx) (Nat.pow_le_pow_right (by norm_num) hmn)))

private lemma sum_range_pow_two_split (n : ℕ) (f : ℕ → ℂ) :
    ∑ x ∈ range (2^n), f x =
      ∑ x ∈ range (2^(n / 2)), f x +
        ∑ m ∈ Icc (n / 2 + 1) n, ∑ x ∈ Ico (2^(m - 1)) (2^m), f x := by
  have h : ∀ k : ℕ, n / 2 ≤ k →
      ∑ x ∈ range (2^k), f x =
        ∑ x ∈ range (2^(n / 2)), f x +
          ∑ m ∈ Icc (n / 2 + 1) k, ∑ x ∈ Ico (2^(m - 1)) (2^m), f x := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have hempty : Icc (n / 2 + 1) (n / 2) = ∅ := by
        ext m; simp
      rw [hempty, sum_empty, add_zero]
    | succ k hk ih =>
      have hIcc : Icc (n / 2 + 1) (k + 1) = insert (k + 1) (Icc (n / 2 + 1) k) := by
        ext m; simp only [mem_Icc, mem_insert]; omega
      have hnotmem : k + 1 ∉ Icc (n / 2 + 1) k := by
        simp only [mem_Icc]; omega
      rw [hIcc, sum_insert hnotmem, Nat.add_sub_cancel]
      have hsplit : ∑ x ∈ range (2^(k + 1)), f x =
          ∑ x ∈ range (2^k), f x + ∑ x ∈ Ico (2^k) (2^(k + 1)), f x := by
        rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
        exact (sum_Ico_consecutive f (Nat.zero_le _)
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))).symm
      rw [hsplit, ih]
      ring
  exact h n (Nat.div_le_self n 2)

theorem commonFullInterval_of_shellFull (h : shellFull) : commonFullInterval := by
  classical
  obtain ⟨k0, hk0, hshell⟩ := h
  refine ⟨fun d => 2 * k0 d + 32, computable_mul_add hk0 2 32, ?_⟩
  intro d hd n hn P hP
  let k := 2 * k0 d + 32
  let L := width n k
  -- Split each full cell sum into small arguments `[0, 2^(n/2))` and shells `[2^(m-1), 2^m)`.
  have hcell_decomp :
      ∀ z ∈ cells n L,
        ‖fullCellSum L z (P z)‖ ≤
          ‖∑ x ∈ range (2^(n / 2)), if label n L x = z then term (P z) x else 0‖ +
            ∑ m ∈ Icc (n / 2 + 1) n,
              ‖∑ x ∈ Ico (2^(m - 1)) (2^m), if label n L x = z then term (P z) x else 0‖ := by
    intro z _
    have heq :
        fullCellSum L z (P z) =
          (∑ x ∈ range (2^(n / 2)), if label n L x = z then term (P z) x else 0) +
            ∑ m ∈ Icc (n / 2 + 1) n,
              ∑ x ∈ Ico (2^(m - 1)) (2^m), if label n L x = z then term (P z) x else 0 := by
      unfold fullCellSum
      rw [sum_filter]
      exact sum_range_pow_two_split n (fun x => if label n L x = z then term (P z) x else 0)
    rw [heq]
    calc
      ‖_ + _‖ ≤ ‖∑ x ∈ range (2^(n / 2)), if label n L x = z then term (P z) x else 0‖ +
          ‖∑ m ∈ Icc (n / 2 + 1) n,
            ∑ x ∈ Ico (2^(m - 1)) (2^m), if label n L x = z then term (P z) x else 0‖ :=
        norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl (norm_sum_le _ _)
  -- Bound the small-argument contribution `x < 2^(n/2)`.
  have hsmall_bound :
      ∑ z ∈ cells n L, ‖∑ x ∈ range (2^(n / 2)), if label n L x = z then term (P z) x else 0‖ ≤
        24 * Real.exp (-(Z n / scale k)) := by
    have h1 :
        ∑ z ∈ cells n L,
            ‖∑ x ∈ range (2^(n / 2)), if label n L x = z then term (P z) x else 0‖ ≤
          (3 * (n : ℝ)) * ((2 : ℝ)^(n - n / 2))⁻¹ := by
      calc
        ∑ z ∈ cells n L,
            ‖∑ x ∈ range (2^(n / 2)), if label n L x = z then term (P z) x else 0‖
            ≤ ∑ z ∈ cells n L,
                ∑ x ∈ range (2^(n / 2)),
                  ‖if label n L x = z then term (P z) x else 0‖ :=
          sum_le_sum (fun _ _ => norm_sum_le _ _)
        _ = ∑ x ∈ range (2^(n / 2)),
              ∑ z ∈ cells n L, ‖if label n L x = z then term (P z) x else 0‖ :=
          sum_comm
        _ = ∑ x ∈ range (2^(n / 2)), ‖term (P (label n L x)) x‖ := by
          apply sum_congr rfl
          intro x hx
          have hxn : x < 2^n :=
            lt_of_lt_of_le (mem_range.mp hx)
              (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self n 2))
          rw [sum_eq_single (label n L x)]
          · simp
          · intro z _ hne
            simp [Ne.symm hne]
          · intro hnot
            exact absurd (mem_image_of_mem (label n L) (mem_range.mpr hxn)) hnot
        _ ≤ ∑ _x ∈ range (2^(n / 2)), (3 * (n : ℝ)) / (2 : ℝ)^n := by
          apply sum_le_sum
          intro x hx
          have hxn : x < 2^n :=
            lt_of_lt_of_le (mem_range.mp hx)
              (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self n 2))
          exact norm_term_le hn hxn _
        _ = (2 : ℝ)^(n / 2) * ((3 * (n : ℝ)) / (2 : ℝ)^n) := by
          rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ = (3 * (n : ℝ)) * ((2 : ℝ)^(n - n / 2))⁻¹ := by
          have hpow : (2 : ℝ)^n = (2 : ℝ)^(n / 2) * (2 : ℝ)^(n - n / 2) := by
            rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self n 2)]
          rw [hpow]
          have hne : (2 : ℝ)^(n / 2) ≠ 0 := by positivity
          field_simp [hne]
    have hhalf : (n : ℝ) / 2 ≤ ((n - n / 2 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - n / 2) := by omega
      have hcast : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    calc
      ∑ z ∈ cells n L,
          ‖∑ x ∈ range (2^(n / 2)), if label n L x = z then term (P z) x else 0‖
          ≤ 3 * ((n : ℝ) * ((2 : ℝ)^(n - n / 2))⁻¹) := by linarith
      _ ≤ 3 * ((n : ℝ) * Real.exp (-((1 / 2 : ℝ) * ((n - n / 2 : ℕ) : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left (inv_pow_two_le_exp_half _) (Nat.cast_nonneg n)
      _ ≤ 3 * ((n : ℝ) * Real.exp (-((1 / 4 : ℝ) * (n : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        apply Real.exp_le_exp.mpr
        linarith
      _ ≤ 3 * ((2 / (1 / 4 : ℝ)) * Real.exp (-(((1 / 4 : ℝ) / 2) * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_exp_neg_le (by norm_num)) (by norm_num)
      _ = 24 * Real.exp (-((1 / 8 : ℝ) * (n : ℝ))) := by
        rw [show ((1 / 4 : ℝ) / 2) = (1 / 8 : ℝ) by norm_num]
        ring
      _ ≤ 24 * Real.exp (-(Z n / scale k)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have hsc : (32 : ℝ) ≤ scale k := by
          dsimp [k]; unfold scale; push_cast; linarith
        have hZ : Z n / scale k ≤ (1 / 8 : ℝ) * (n : ℝ) := by
          rw [div_le_iff₀ (by linarith)]
          calc
            Z n ≤ 4 * (n : ℝ) := Z_le_four_mul hn
            _ = (1 / 8 : ℝ) * (n : ℝ) * 32 := by ring
            _ ≤ (1 / 8 : ℝ) * (n : ℝ) * scale k :=
              mul_le_mul_of_nonneg_left hsc (by positivity)
        linarith
  -- Bound each shell `m ∈ Icc (n/2 + 1) n`.
  have hshell_each :
      ∀ m ∈ Icc (n / 2 + 1) n,
        ∑ z ∈ cells n L,
            ‖∑ x ∈ Ico (2^(m - 1)) (2^m), if label n L x = z then term (P z) x else 0‖ ≤
          ((2 : ℝ)^(n - m))⁻¹ * (scale (k0 d) * Real.exp (-(Z n / scale k))) := by
    intro m hm
    rw [mem_Icc] at hm
    have hm1 : 1 ≤ m := by omega
    have hmn : m ≤ n := hm.2
    have h2m : n ≤ 2 * m := by omega
    let L_m := width m (k0 d)
    have hLLm : L ≤ L_m := by
      dsimp [L, L_m, width, k]
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h1 : (n / (2 * k0 d + 32 + 2)) * (2 * k0 d + 32 + 2) ≤ n :=
        Nat.div_mul_le_self n _
      have h2 : (n / (2 * k0 d + 32 + 2)) * (2 * (k0 d + 2)) ≤
          (n / (2 * k0 d + 32 + 2)) * (2 * k0 d + 32 + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have h3 : 2 * ((n / (2 * k0 d + 32 + 2)) * (k0 d + 2)) =
          (n / (2 * k0 d + 32 + 2)) * (2 * (k0 d + 2)) := by ring
      omega
    have hLm : L_m ≤ m := Nat.div_le_self m _
    let Pm : Label → Phase m := fun w => restrictPhase hmn (P (shellToFullLabel m n L_m L w))
    have hPm_deg : ∀ w ∈ cells m L_m, degreeLE d (Pm w) := fun w hw =>
      degreeLE_restrictPhase hmn (hP _ (shellToFullLabel_mem_cells hLLm hLm hmn hw))
    have hfiber_shell :
        ∑ z ∈ cells n L,
            ‖∑ x ∈ Ico (2^(m - 1)) (2^m), if label n L x = z then term (P z) x else 0‖ ≤
          ((2 : ℝ)^(n - m))⁻¹ * ∑ w ∈ cells m L_m, ‖shellCellSum L_m w (Pm w)‖ := by
      rw [mul_sum]
      calc
        ∑ z ∈ cells n L,
            ‖∑ x ∈ Ico (2^(m - 1)) (2^m), if label n L x = z then term (P z) x else 0‖
            ≤ ∑ z ∈ cells n L,
                ∑ w ∈ (cells m L_m).filter (fun w => shellToFullLabel m n L_m L w = z),
                  ((2 : ℝ)^(n - m))⁻¹ * ‖shellCellSum L_m w (Pm w)‖ := by
          apply sum_le_sum
          intro z _
          have hrew :
              ∑ x ∈ Ico (2^(m - 1)) (2^m), (if label n L x = z then term (P z) x else 0) =
                ((2 : ℂ)^(n - m))⁻¹ *
                  ∑ w ∈ (cells m L_m).filter (fun w => shellToFullLabel m n L_m L w = z),
                    shellCellSum L_m w (Pm w) := by
            have hleft :
                ∑ x ∈ Ico (2^(m - 1)) (2^m), (if label n L x = z then term (P z) x else 0) =
                  ((2 : ℂ)^(n - m))⁻¹ *
                    ∑ x ∈ (range (2^m)).filter (fun x => label n L x = z),
                      inInterval (restrictPhase hmn (P z)) (2^(m - 1)) (2^m) x := by
              rw [mul_sum, ← sum_filter]
              have hsub :
                  (Ico (2^(m - 1)) (2^m)).filter (fun x => label n L x = z) =
                    ((range (2^m)).filter (fun x => label n L x = z)).filter
                      (fun x => 2^(m - 1) ≤ x) := by
                ext x
                simp only [mem_filter, mem_Ico, mem_range]
                tauto
              rw [hsub, sum_filter]
              apply sum_congr rfl
              intro x hx
              have hxm : x < 2^m := mem_range.mp (mem_filter.mp hx).1
              dsimp [inInterval]
              by_cases hlo : 2^(m - 1) ≤ x
              · simp [hlo, hxm, term_restrict hmn hxm (P z)]
              · simp [hlo]
            rw [hleft]
            congr 1
            have hfib := (sum_fiberwise_of_maps_to
              (s := (range (2^m)).filter (fun x => label n L x = z))
              (t := (cells m L_m).filter (fun w => shellToFullLabel m n L_m L w = z))
              (g := label m L_m)
              (f := fun x => inInterval (restrictPhase hmn (P z)) (2^(m - 1)) (2^m) x)
              (fun x hx => by
                rw [mem_filter] at hx ⊢
                exact ⟨mem_image_of_mem (label m L_m) hx.1,
                  by rw [shellToFullLabel_label hLLm hLm hmn, hx.2]⟩)).symm
            rw [hfib]
            apply sum_congr rfl
            intro w hw
            rw [mem_filter] at hw
            unfold shellCellSum cellSum
            dsimp [Pm]
            rw [hw.2]
            apply sum_congr _ (fun _ _ => rfl)
            ext x
            simp only [mem_filter]
            constructor
            · rintro ⟨⟨hx, _⟩, hxw⟩
              exact ⟨hx, hxw⟩
            · rintro ⟨hx, hxw⟩
              exact ⟨⟨hx, by rw [← shellToFullLabel_label hLLm hLm hmn, hxw, hw.2]⟩, hxw⟩
          rw [hrew, norm_mul, norm_inv, norm_pow]
          have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
          rw [h2, ← mul_sum]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = ∑ w ∈ cells m L_m, ((2 : ℝ)^(n - m))⁻¹ * ‖shellCellSum L_m w (Pm w)‖ :=
          sum_fiberwise_of_maps_to (fun w hw => shellToFullLabel_mem_cells hLLm hLm hmn hw) _
    calc
      ∑ z ∈ cells n L,
          ‖∑ x ∈ Ico (2^(m - 1)) (2^m), if label n L x = z then term (P z) x else 0‖
          ≤ ((2 : ℝ)^(n - m))⁻¹ * ∑ w ∈ cells m L_m, ‖shellCellSum L_m w (Pm w)‖ := hfiber_shell
      _ ≤ ((2 : ℝ)^(n - m))⁻¹ * (scale (k0 d) * Real.exp (-(Z m / scale (k0 d)))) :=
        mul_le_mul_of_nonneg_left (hshell d hd m hm1 Pm hPm_deg) (by positivity)
      _ ≤ ((2 : ℝ)^(n - m))⁻¹ * (scale (k0 d) * Real.exp (-(Z n / scale k))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
        apply Real.exp_le_exp.mpr
        have hZm : (1 / 2 : ℝ) * Z n ≤ Z m := Z_ge_half hm1 hmn h2m
        have hsc2 : 2 * scale (k0 d) ≤ scale k := by
          dsimp [k]; unfold scale; push_cast; linarith
        have hpos : 0 < scale (k0 d) := by unfold scale; positivity
        have hdiv : Z n / scale k ≤ Z m / scale (k0 d) := by
          calc
            Z n / scale k ≤ Z n / (2 * scale (k0 d)) :=
              div_le_div_of_nonneg_left (Z_nonneg hn) (by positivity) hsc2
            _ = ((1 / 2 : ℝ) * Z n) / scale (k0 d) := by ring
            _ ≤ Z m / scale (k0 d) := div_le_div_of_nonneg_right hZm hpos.le
        linarith
  -- Sum the geometric weights `2^{-(n - m)}` over `m ∈ Icc (n/2 + 1) n`.
  have hgeom : ∑ m ∈ Icc (n / 2 + 1) n, ((2 : ℝ)^(n - m))⁻¹ ≤ 2 := by
    have hinj : Set.InjOn (fun m => n - m) (Icc (n / 2 + 1) n : Set ℕ) := by
      intro a ha b hb hab
      simp only [mem_coe, mem_Icc] at ha hb
      dsimp only at hab
      omega
    have hsub : (Icc (n / 2 + 1) n).image (fun m => n - m) ⊆ range (n + 1) := by
      intro j hj
      rcases mem_image.mp hj with ⟨m, hm, rfl⟩
      rw [mem_Icc] at hm
      rw [mem_range]
      omega
    calc
      ∑ m ∈ Icc (n / 2 + 1) n, ((2 : ℝ)^(n - m))⁻¹
          = ∑ j ∈ (Icc (n / 2 + 1) n).image (fun m => n - m), ((2 : ℝ)^j)⁻¹ :=
        (sum_image (f := fun j => ((2 : ℝ)^j)⁻¹) hinj).symm
      _ ≤ ∑ j ∈ range (n + 1), ((2 : ℝ)^j)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2 := sum_inv_pow_two_range_le (n + 1)
  have hshells_total :
      ∑ z ∈ cells n L,
          ∑ m ∈ Icc (n / 2 + 1) n,
            ‖∑ x ∈ Ico (2^(m - 1)) (2^m), if label n L x = z then term (P z) x else 0‖ ≤
        2 * scale (k0 d) * Real.exp (-(Z n / scale k)) := by
    rw [sum_comm]
    calc
      ∑ m ∈ Icc (n / 2 + 1) n,
          ∑ z ∈ cells n L,
            ‖∑ x ∈ Ico (2^(m - 1)) (2^m), if label n L x = z then term (P z) x else 0‖
          ≤ ∑ m ∈ Icc (n / 2 + 1) n,
              ((2 : ℝ)^(n - m))⁻¹ * (scale (k0 d) * Real.exp (-(Z n / scale k))) :=
        sum_le_sum hshell_each
      _ = (∑ m ∈ Icc (n / 2 + 1) n, ((2 : ℝ)^(n - m))⁻¹) *
            (scale (k0 d) * Real.exp (-(Z n / scale k))) := (sum_mul _ _ _).symm
      _ ≤ 2 * (scale (k0 d) * Real.exp (-(Z n / scale k))) :=
        mul_le_mul_of_nonneg_right hgeom (by unfold scale; positivity)
      _ = 2 * scale (k0 d) * Real.exp (-(Z n / scale k)) := by ring
  have hsc_final : 24 + 2 * scale (k0 d) ≤ scale k := by
    dsimp [k]; unfold scale; push_cast; linarith
  calc
    ∑ z ∈ cells n L, ‖fullCellSum L z (P z)‖
        ≤ ∑ z ∈ cells n L,
            (‖∑ x ∈ range (2^(n / 2)), if label n L x = z then term (P z) x else 0‖ +
              ∑ m ∈ Icc (n / 2 + 1) n,
                ‖∑ x ∈ Ico (2^(m - 1)) (2^m), if label n L x = z then term (P z) x else 0‖) :=
      sum_le_sum hcell_decomp
    _ = (∑ z ∈ cells n L,
            ‖∑ x ∈ range (2^(n / 2)), if label n L x = z then term (P z) x else 0‖) +
          ∑ z ∈ cells n L,
            ∑ m ∈ Icc (n / 2 + 1) n,
              ‖∑ x ∈ Ico (2^(m - 1)) (2^m), if label n L x = z then term (P z) x else 0‖ :=
      sum_add_distrib
    _ ≤ 24 * Real.exp (-(Z n / scale k)) + 2 * scale (k0 d) * Real.exp (-(Z n / scale k)) :=
      add_le_add hsmall_bound hshells_total
    _ = (24 + 2 * scale (k0 d)) * Real.exp (-(Z n / scale k)) := by ring
    _ ≤ scale k * Real.exp (-(Z n / scale k)) :=
      mul_le_mul_of_nonneg_right hsc_final (Real.exp_pos _).le

/-! ### Stage 3: `commonFullInterval → independentPrefixes` -/

private lemma card_cells_le {n l : ℕ} (hl : l ≤ n) : (cells n l).card ≤ 2^(2 * l) := by
  have hsub : cells n l ⊆ range (2^l) ×ˢ range (2^l) := by
    intro z hz
    rcases mem_image.mp hz with ⟨m, hm, rfl⟩
    rw [mem_range] at hm
    rw [mem_product, mem_range, mem_range]
    refine ⟨Nat.mod_lt m (by positivity), ?_⟩
    dsimp only [label]
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc
      m < 2^n := hm
      _ = 2^l * 2^(n - l) := by rw [← pow_add, Nat.add_sub_of_le hl]
  calc
    (cells n l).card ≤ (range (2^l) ×ˢ range (2^l)).card := card_le_card hsub
    _ = 2^l * 2^l := by rw [card_product, card_range]
    _ = 2^(2 * l) := by rw [← pow_add, two_mul]

private lemma card_partial_bin_le {n l L : ℕ} (hlL : l + L ≤ n) (z : Label) (q : ℕ) :
    ((range (2^n)).filter (fun m => label n l m = z ∧ m / 2^(n - L) = q)).card ≤
      2^(n - L - l) := by
  let S := (range (2^n)).filter (fun m => label n l m = z ∧ m / 2^(n - L) = q)
  let g : ℕ → ℕ := fun m => m / 2^l - q * 2^(n - L - l)
  have hpow : 2^(n - L) = 2^(n - L - l) * 2^l := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hmaps : ∀ m ∈ S, g m ∈ range (2^(n - L - l)) := by
    intro m hm
    rcases mem_filter.mp hm with ⟨_, _, hq⟩
    rw [mem_range]
    have hlt : m < (q + 1) * 2^(n - L) :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
    rw [hpow, ← mul_assoc] at hlt
    have hdiv : m / 2^l < (q + 1) * 2^(n - L - l) :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr hlt
    have : (q + 1) * 2^(n - L - l) = q * 2^(n - L - l) + 2^(n - L - l) := by ring
    have hpos : 0 < 2^(n - L - l) := by positivity
    dsimp [g]
    omega
  have hinj : Set.InjOn g (S : Set ℕ) := by
    intro m1 hm1 m2 hm2 hEq
    rcases mem_filter.mp (mem_coe.mp hm1) with ⟨_, hz1, hq1⟩
    rcases mem_filter.mp (mem_coe.mp hm2) with ⟨_, hz2, hq2⟩
    have hge1 : q * 2^(n - L - l) ≤ m1 / 2^l := by
      rw [Nat.le_div_iff_mul_le (by positivity), mul_assoc, ← hpow, ← hq1]
      exact Nat.div_mul_le_self m1 _
    have hge2 : q * 2^(n - L - l) ≤ m2 / 2^l := by
      rw [Nat.le_div_iff_mul_le (by positivity), mul_assoc, ← hpow, ← hq2]
      exact Nat.div_mul_le_self m2 _
    have hdiv_eq : m1 / 2^l = m2 / 2^l := by dsimp [g] at hEq; omega
    have hmod_eq : m1 % 2^l = m2 % 2^l := by
      have := congrArg Prod.fst (hz1.trans hz2.symm)
      simpa [label] using this
    rw [← Nat.div_add_mod m1 (2^l), ← Nat.div_add_mod m2 (2^l), hdiv_eq, hmod_eq]
  calc
    S.card ≤ (range (2^(n - L - l))).card := card_le_card_of_injOn g hmaps hinj
    _ = 2^(n - L - l) := card_range _

theorem independentPrefixes_of_commonFullInterval (h : commonFullInterval) :
    independentPrefixes := by
  classical
  obtain ⟨k0, hk0, hfull⟩ := h
  refine ⟨fun d => 50 * k0 d + 100, computable_mul_add hk0 50 100, ?_⟩
  intro d hd n hn P T hP
  let k := 50 * k0 d + 100
  let l := width n k
  let L := width n (k0 d)
  have hlL : l ≤ L := Nat.div_le_div_left (by omega) (by omega)
  have hLn : L ≤ n := Nat.div_le_self n _
  have hsum_le : l + L ≤ n := by
    have h1 : l ≤ n / 2 := Nat.div_le_div_left (by dsimp [k]; omega) (by norm_num)
    have h2 : L ≤ n / 2 := Nat.div_le_div_left (by omega) (by norm_num)
    omega
  -- Split each coarse-cell prefix into complete top-`L` bins (`m / 2^(n-L) < T z / 2^(n-L)`)
  -- and at most one partial top-`L` bin (`m / 2^(n-L) = T z / 2^(n-L)`).
  let q : Label → ℕ := fun z => T z / 2^(n - L)
  let compSum : Label → ℂ := fun z =>
    ∑ m ∈ (range (2^n)).filter (fun m => label n l m = z ∧ m / 2^(n - L) < q z), term (P z) m
  let partSum : Label → ℂ := fun z =>
    ∑ m ∈ (range (2^n)).filter (fun m => label n l m = z ∧ m / 2^(n - L) = q z),
      inInterval (P z) 0 (T z) m
  have hcell_split : ∀ z ∈ cells n l, cellSum l z (P z) 0 (T z) = compSum z + partSum z := by
    intro z _
    unfold cellSum
    dsimp [compSum, partSum]
    have hdisj :
        Disjoint
          ((range (2^n)).filter (fun m => label n l m = z ∧ m / 2^(n - L) < q z))
          ((range (2^n)).filter (fun m => label n l m = z ∧ m / 2^(n - L) = q z)) := by
      rw [disjoint_filter]
      intro m _ h1 h2
      omega
    have hlt_in :
        ∑ m ∈ (range (2^n)).filter (fun m => label n l m = z ∧ m / 2^(n - L) < q z),
            term (P z) m =
          ∑ m ∈ (range (2^n)).filter (fun m => label n l m = z ∧ m / 2^(n - L) < q z),
            inInterval (P z) 0 (T z) m := by
      apply sum_congr rfl
      intro m hm
      have hqm : m / 2^(n - L) < q z := (mem_filter.mp hm).2.2
      have hmlt : m < T z := by
        have h1 : m < (m / 2^(n - L) + 1) * 2^(n - L) :=
          (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
        have h2 : (m / 2^(n - L) + 1) * 2^(n - L) ≤ q z * 2^(n - L) :=
          Nat.mul_le_mul_right _ hqm
        have h3 : q z * 2^(n - L) ≤ T z := Nat.div_mul_le_self (T z) _
        omega
      simp [inInterval, hmlt]
    rw [hlt_in, ← sum_union hdisj]
    symm
    apply sum_subset
    · intro m hm
      rcases mem_union.mp hm with hm | hm
      · exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2.1⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2.1⟩
    · intro m hm hnotmem
      rcases mem_filter.mp hm with ⟨hmr, hmz⟩
      have hgt : q z < m / 2^(n - L) := by
        by_contra hle
        rw [not_lt] at hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hnotmem (mem_union_left _ (mem_filter.mpr ⟨hmr, hmz, hlt⟩))
        · exact hnotmem (mem_union_right _ (mem_filter.mpr ⟨hmr, hmz, heq⟩))
      have hmge : T z ≤ m := by
        have h1 : T z < (q z + 1) * 2^(n - L) :=
          (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
        have h2 : (q z + 1) * 2^(n - L) ≤ (m / 2^(n - L)) * 2^(n - L) :=
          Nat.mul_le_mul_right _ hgt
        have h3 : (m / 2^(n - L)) * 2^(n - L) ≤ m := Nat.div_mul_le_self m _
        omega
      simp [inInterval, Nat.not_lt.mpr hmge]
  -- Bound the complete-bin sum by refining to fine `L`-cells.
  have hcomp_bound :
      ∑ z ∈ cells n l, ‖compSum z‖ ≤ scale (k0 d) * Real.exp (-(Z n / scale k)) := by
    have hcomp_fine :
        ∑ z ∈ cells n l, ‖compSum z‖ ≤
          ∑ w ∈ cells n L, ‖fullCellSum L w (P (projLabel l L w))‖ := by
      calc
        ∑ z ∈ cells n l, ‖compSum z‖
            ≤ ∑ z ∈ cells n l,
                ∑ w ∈ (cells n L).filter (fun w => projLabel l L w = z),
                  ‖fullCellSum L w (P (projLabel l L w))‖ := by
          apply sum_le_sum
          intro z _
          have hfib :
              compSum z =
                ∑ w ∈ (cells n L).filter (fun w => projLabel l L w = z ∧ w.2 < q z),
                  fullCellSum L w (P (projLabel l L w)) := by
            dsimp [compSum]
            have h1 := (sum_fiberwise_of_maps_to
              (s := (range (2^n)).filter (fun m => label n l m = z ∧ m / 2^(n - L) < q z))
              (t := (cells n L).filter (fun w => projLabel l L w = z ∧ w.2 < q z))
              (g := label n L)
              (f := fun m => term (P z) m)
              (fun m hm => by
                rw [mem_filter] at hm ⊢
                refine ⟨mem_image_of_mem (label n L) hm.1, ?_, hm.2.2⟩
                rw [projLabel_label hlL hLn, hm.2.1])).symm
            rw [h1]
            apply sum_congr rfl
            intro w hw
            rw [mem_filter] at hw
            unfold fullCellSum
            rw [hw.2.1]
            apply sum_congr _ (fun _ _ => rfl)
            ext m
            simp only [mem_filter]
            constructor
            · rintro ⟨⟨hm, _, _⟩, hmw⟩
              exact ⟨hm, hmw⟩
            · rintro ⟨hm, hmw⟩
              refine ⟨⟨hm, by rw [← projLabel_label hlL hLn, hmw, hw.2.1], ?_⟩, hmw⟩
              have h2 := congrArg Prod.snd hmw
              dsimp [label] at h2
              rw [h2]
              exact hw.2.2
          rw [hfib]
          calc
            ‖∑ w ∈ (cells n L).filter (fun w => projLabel l L w = z ∧ w.2 < q z),
                fullCellSum L w (P (projLabel l L w))‖
                ≤ ∑ w ∈ (cells n L).filter (fun w => projLabel l L w = z ∧ w.2 < q z),
                    ‖fullCellSum L w (P (projLabel l L w))‖ :=
              norm_sum_le _ _
            _ ≤ ∑ w ∈ (cells n L).filter (fun w => projLabel l L w = z),
                  ‖fullCellSum L w (P (projLabel l L w))‖ := by
              apply sum_le_sum_of_subset_of_nonneg
              · intro w hw
                rw [mem_filter] at hw ⊢
                exact ⟨hw.1, hw.2.1⟩
              · intro _ _ _
                exact norm_nonneg _
        _ = ∑ w ∈ cells n L, ‖fullCellSum L w (P (projLabel l L w))‖ :=
          sum_fiberwise_of_maps_to (fun w hw => projLabel_mem_cells hlL hLn hw) _
    calc
      ∑ z ∈ cells n l, ‖compSum z‖
          ≤ ∑ w ∈ cells n L, ‖fullCellSum L w (P (projLabel l L w))‖ := hcomp_fine
      _ ≤ scale (k0 d) * Real.exp (-(Z n / scale (k0 d))) :=
        hfull d hd n hn (fun w => P (projLabel l L w))
          (fun w hw => hP _ (projLabel_mem_cells hlL hLn hw))
      _ ≤ scale (k0 d) * Real.exp (-(Z n / scale k)) := by
        apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
        apply Real.exp_le_exp.mpr
        have hsc : scale (k0 d) ≤ scale k := by
          dsimp [k]; unfold scale; push_cast; linarith
        exact neg_le_neg (div_le_div_of_nonneg_left (Z_nonneg hn) (by unfold scale; positivity) hsc)
  -- Bound the partial-bin contribution by `3 * n * 2^(-(L - l))`.
  have hpart_bound :
      ∑ z ∈ cells n l, ‖partSum z‖ ≤
        (48 * ((k0 d : ℝ) + 2)) * Real.exp (-(Z n / scale k)) := by
    have hpart_count :
        ∑ z ∈ cells n l, ‖partSum z‖ ≤ (3 * (n : ℝ)) * ((2 : ℝ)^(L - l))⁻¹ := by
      have h1 :
          ∀ z ∈ cells n l,
            ‖partSum z‖ ≤ (2 : ℝ)^(n - L - l) * ((3 * (n : ℝ)) / (2 : ℝ)^n) := by
        intro z _
        dsimp [partSum]
        calc
          ‖∑ m ∈ (range (2^n)).filter (fun m => label n l m = z ∧ m / 2^(n - L) = q z),
              inInterval (P z) 0 (T z) m‖
              ≤ ∑ m ∈ (range (2^n)).filter (fun m => label n l m = z ∧ m / 2^(n - L) = q z),
                  ‖inInterval (P z) 0 (T z) m‖ :=
            norm_sum_le _ _
          _ ≤ ∑ _m ∈ (range (2^n)).filter (fun m => label n l m = z ∧ m / 2^(n - L) = q z),
                (3 * (n : ℝ)) / (2 : ℝ)^n := by
            apply sum_le_sum
            intro m hm
            have hmlt : m < 2^n := mem_range.mp (mem_filter.mp hm).1
            dsimp [inInterval]
            split_ifs
            · exact norm_term_le hn hmlt (P z)
            · rw [norm_zero]; positivity
          _ = (((range (2^n)).filter
                (fun m => label n l m = z ∧ m / 2^(n - L) = q z)).card : ℝ) *
                ((3 * (n : ℝ)) / (2 : ℝ)^n) := by
            rw [sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ)^(n - L - l) * ((3 * (n : ℝ)) / (2 : ℝ)^n) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast card_partial_bin_le hsum_le z (q z)
      calc
        ∑ z ∈ cells n l, ‖partSum z‖
            ≤ ∑ _z ∈ cells n l, (2 : ℝ)^(n - L - l) * ((3 * (n : ℝ)) / (2 : ℝ)^n) :=
          sum_le_sum h1
        _ = ((cells n l).card : ℝ) * ((2 : ℝ)^(n - L - l) * ((3 * (n : ℝ)) / (2 : ℝ)^n)) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ)^(2 * l) * ((2 : ℝ)^(n - L - l) * ((3 * (n : ℝ)) / (2 : ℝ)^n)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast card_cells_le (le_trans hlL hLn)
        _ = (3 * (n : ℝ)) * ((2 : ℝ)^(L - l))⁻¹ := by
          have hexp : 2 * l + (n - L - l) + (L - l) = n := by omega
          have hpow : (2 : ℝ)^(2 * l) * (2 : ℝ)^(n - L - l) * (2 : ℝ)^(L - l) = (2 : ℝ)^n := by
            rw [← pow_add, ← pow_add, hexp]
          have hne : (2 : ℝ)^n ≠ 0 := by positivity
          have hne2 : (2 : ℝ)^(L - l) ≠ 0 := by positivity
          rw [← hpow]
          field_simp [hne2]
    -- Lower bound `L - l ≥ n / (2*(k0 d + 2)) - 1`.
    have hgap : (n : ℝ) / (2 * ((k0 d : ℝ) + 2)) - 1 ≤ ((L - l : ℕ) : ℝ) := by
      have hL_gt : (n : ℝ) < ((L : ℝ) + 1) * ((k0 d : ℝ) + 2) := by
        have : n < (L + 1) * (k0 d + 2) :=
          (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self L)
        exact_mod_cast this
      have hL_ge : (n : ℝ) / ((k0 d : ℝ) + 2) - 1 ≤ (L : ℝ) := by
        have hpos : (0 : ℝ) < (k0 d : ℝ) + 2 := by positivity
        have : (n : ℝ) / ((k0 d : ℝ) + 2) < (L : ℝ) + 1 := (div_lt_iff₀ hpos).mpr hL_gt
        linarith
      have hl_le : (l : ℝ) ≤ (n : ℝ) / (2 * ((k0 d : ℝ) + 2)) := by
        have h1 : l * (k + 2) ≤ n := Nat.div_mul_le_self n _
        have h2 : l * (2 * (k0 d + 2)) ≤ l * (k + 2) :=
          Nat.mul_le_mul_left l (by dsimp [k]; omega)
        have h3 : (l : ℝ) * (2 * ((k0 d : ℝ) + 2)) ≤ (n : ℝ) := by
          exact_mod_cast le_trans h2 h1
        exact (le_div_iff₀ (by positivity)).mpr h3
      have hsub : ((L - l : ℕ) : ℝ) = (L : ℝ) - (l : ℝ) := Nat.cast_sub hlL
      have hhalf_div :
          2 * ((n : ℝ) / (2 * ((k0 d : ℝ) + 2))) = (n : ℝ) / ((k0 d : ℝ) + 2) := by
        rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
      rw [hsub]
      linarith
    have hinv_exp :
        ((2 : ℝ)^(L - l))⁻¹ ≤
          2 * Real.exp (-((1 / (4 * ((k0 d : ℝ) + 2))) * (n : ℝ))) := by
      have hpos : (0 : ℝ) < (k0 d : ℝ) + 2 := by positivity
      calc
        ((2 : ℝ)^(L - l))⁻¹ ≤ Real.exp (-((1 / 2 : ℝ) * ((L - l : ℕ) : ℝ))) :=
          inv_pow_two_le_exp_half (L - l)
        _ ≤ Real.exp (-((1 / 2 : ℝ) * ((n : ℝ) / (2 * ((k0 d : ℝ) + 2)) - 1))) := by
          apply Real.exp_le_exp.mpr
          linarith
        _ = Real.exp (1 / 2 : ℝ) * Real.exp (-((1 / (4 * ((k0 d : ℝ) + 2))) * (n : ℝ))) := by
          rw [← Real.exp_add]
          congr 1
          field_simp [hpos.ne']
          ring
        _ ≤ 2 * Real.exp (-((1 / (4 * ((k0 d : ℝ) + 2))) * (n : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact (Real.le_log_iff_exp_le (by norm_num)).mp half_le_log_two
    let a : ℝ := 1 / (4 * ((k0 d : ℝ) + 2))
    have hpos : (0 : ℝ) < (k0 d : ℝ) + 2 := by positivity
    have ha : 0 < a := by dsimp [a]; positivity
    calc
      ∑ z ∈ cells n l, ‖partSum z‖
          ≤ (3 * (n : ℝ)) * ((2 : ℝ)^(L - l))⁻¹ := hpart_count
      _ ≤ (3 * (n : ℝ)) * (2 * Real.exp (-(a * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hinv_exp (by positivity)
      _ = 6 * ((n : ℝ) * Real.exp (-(a * (n : ℝ)))) := by ring
      _ ≤ 6 * ((2 / a) * Real.exp (-((a / 2) * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_exp_neg_le ha) (by norm_num)
      _ = (48 * ((k0 d : ℝ) + 2)) * Real.exp (-((1 / (8 * ((k0 d : ℝ) + 2))) * (n : ℝ))) := by
        dsimp [a]
        rw [show (1 / (4 * ((k0 d : ℝ) + 2))) / 2 = 1 / (8 * ((k0 d : ℝ) + 2)) by
          field_simp [hpos.ne']; ring]
        field_simp [hpos.ne']
        ring
      _ ≤ (48 * ((k0 d : ℝ) + 2)) * Real.exp (-(Z n / scale k)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have hsc : 32 * ((k0 d : ℝ) + 2) ≤ scale k := by
          dsimp [k]; unfold scale; push_cast; linarith
        have hZ : Z n / scale k ≤ (1 / (8 * ((k0 d : ℝ) + 2))) * (n : ℝ) := by
          rw [div_le_iff₀ (by unfold scale; positivity)]
          calc
            Z n ≤ 4 * (n : ℝ) := Z_le_four_mul hn
            _ = (1 / (8 * ((k0 d : ℝ) + 2))) * (n : ℝ) * (32 * ((k0 d : ℝ) + 2)) := by
              field_simp [hpos.ne']
              ring
            _ ≤ (1 / (8 * ((k0 d : ℝ) + 2))) * (n : ℝ) * scale k :=
              mul_le_mul_of_nonneg_left hsc (by positivity)
        linarith
  have hsc_total : scale (k0 d) + 48 * ((k0 d : ℝ) + 2) ≤ scale k := by
    dsimp [k]; unfold scale; push_cast; linarith
  calc
    ∑ z ∈ cells n l, ‖cellSum l z (P z) 0 (T z)‖
        ≤ ∑ z ∈ cells n l, (‖compSum z‖ + ‖partSum z‖) := by
      apply sum_le_sum
      intro z hz
      rw [hcell_split z hz]
      exact norm_add_le _ _
    _ = (∑ z ∈ cells n l, ‖compSum z‖) + ∑ z ∈ cells n l, ‖partSum z‖ := sum_add_distrib
    _ ≤ scale (k0 d) * Real.exp (-(Z n / scale k)) +
          (48 * ((k0 d : ℝ) + 2)) * Real.exp (-(Z n / scale k)) :=
      add_le_add hcomp_bound hpart_bound
    _ = (scale (k0 d) + 48 * ((k0 d : ℝ) + 2)) * Real.exp (-(Z n / scale k)) := by ring
    _ ≤ scale k * Real.exp (-(Z n / scale k)) :=
      mul_le_mul_of_nonneg_right hsc_total (Real.exp_pos _).le

theorem independentPrefixes_of_oddShellFull (h : oddShellFull) : independentPrefixes :=
  independentPrefixes_of_commonFullInterval
    (commonFullInterval_of_shellFull (shellFull_of_oddShellFull h))

/-! ### Stage 4: `independentPrefixes → DigitSums.H1A.Spec.thm_main` -/

theorem sub_prefix {n l L U : ℕ} (h : L ≤ U) (z : Label) (P : Phase n) :
    cellSum l z P L U = cellSum l z P 0 U - cellSum l z P 0 L := by
  classical
  unfold cellSum
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  by_cases hm : m < L
  · simp [inInterval, hm, hm.trans_le h, Nat.not_le.mpr hm]
  · simp [inInterval, hm, Nat.le_of_not_gt hm]

theorem partition_sum {n : ℕ} (l : ℕ) (P : Phase n) (L U : ℕ) :
    ∑ z ∈ cells n l, cellSum l z P L U = globalSum P L U := by
  classical
  exact sum_fiberwise_of_maps_to (fun m hm => mem_image_of_mem (label n l) hm)
    (inInterval P L U)

theorem scale_lower {β : ℝ} (hb : β < 1/4) :
    ∃ K > (0 : ℝ), ∀ n : ℕ, 1 ≤ n → (n : ℝ)^β ≤ K * Z n := by
  let u : ℝ := (1/4 - β) / (7/4)
  have hu : 0 < u := by dsimp [u]; linarith
  let K : ℝ := ((2 : ℝ)^u / u) ^ (7/4 : ℝ)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
  have hbase := Real.log_le_rpow_div (x := 2 * (n : ℝ)) (by positivity) hu
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn0.le] at hbase
  have hden : Real.log (2 * n) ^ (7/4 : ℝ) ≤ K * (n : ℝ)^(1/4 - β) := by
    calc
      _ ≤ (((2 : ℝ)^u / u) * (n : ℝ)^u) ^ (7/4 : ℝ) :=
        Real.rpow_le_rpow hlog.le (by linarith only [hbase, (show
          (2 : ℝ)^u * (n : ℝ)^u / u = 2^u / u * (n : ℝ)^u by ring)]) (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn0.le]
        have he : u * (7/4) = 1/4 - β := by dsimp [u]; ring
        rw [he]
  unfold Z
  rw [← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hlog _)]
  calc
    _ ≤ (n : ℝ)^β * (K * (n : ℝ)^(1/4 - β)) :=
      mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg hn0.le _)
    _ = K * (n : ℝ)^(1/4 : ℝ) := by
      rw [mul_left_comm, ← Real.rpow_add hn0, add_sub_cancel]

theorem thm_main_from_independentPrefixes (h : independentPrefixes) : DigitSums.H1A.Spec.thm_main := by
  classical
  obtain ⟨k, hk, hp⟩ := h
  refine ⟨k, hk, ?_⟩
  intro d hd
  have hs : sharp d (k d) := by
    intro n hn P L U hP hLU
    let zs := cells n (width n (k d))
    calc
      _ ≤ ∑ z ∈ zs, (‖cellSum (width n (k d)) z (P z) 0 (U z)‖ +
                        ‖cellSum (width n (k d)) z (P z) 0 (L z)‖) := by
        apply sum_le_sum
        intro z hz
        rw [sub_prefix (hLU z hz)]
        exact norm_sub_le _ _
      _ ≤ _ := by
        rw [sum_add_distrib]
        linarith only [hp d hd n hn P U hP, hp d hd n hn P L hP]
  refine ⟨hs, ?_⟩
  intro β _ hb
  obtain ⟨K, hK, hscale⟩ := scale_lower hb
  let M := scale (k d)
  have hM : 0 < M := by dsimp [M, scale]; positivity
  refine ⟨1 / (K * M), by positivity, 2 * M, by positivity, ?_⟩
  intro n hn P hP L U hLU
  calc
    _ ≤ ∑ z ∈ cells n (width n (k d)), ‖cellSum (width n (k d)) z P L U‖ := by
      rw [← partition_sum (width n (k d)) P L U]
      exact norm_sum_le _ _
    _ ≤ 2 * M * Real.exp (-(Z n / M)) :=
      hs n hn (fun _ => P) (fun _ => L) (fun _ => U) (fun _ _ => hP) (fun _ _ => hLU)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have h' := (div_le_iff₀ hK).mpr (by linarith only [hscale n hn] :
        (n : ℝ)^β ≤ Z n * K)
      have h'' := div_le_div_of_nonneg_right h' hM.le
      convert neg_le_neg h'' using 1
      · ring

/-- Main gated reduction: `oddShellFull` implies the frozen headline `DigitSums.H1A.Spec.thm_main`. -/
theorem thm_main_from_oddShellFull (h : oddShellFull) : DigitSums.H1A.Spec.thm_main :=
  thm_main_from_independentPrefixes (independentPrefixes_of_oddShellFull h)

/-! ### Appendix A zero-guard carry reset lemma -/

/-- Binary carry transition for a column with `s` active summand bits and incoming carry `c`. -/
def carryStep (s c : ℕ) : ℕ := (s + c) / 2

theorem carryStep_zero_iter (g c : ℕ) : (carryStep 0)^[g] c = c / 2^g := by
  induction g generalizing c with
  | zero => simp
  | succ g ih =>
    rw [Function.iterate_succ_apply, ih, carryStep, zero_add,
        Nat.div_div_eq_div_mul, ← pow_succ']

theorem carryStep_zero_reset {g c : ℕ} (h : c < 2^g) : (carryStep 0)^[g] c = 0 := by
  rw [carryStep_zero_iter]
  exact Nat.div_eq_of_lt h

end

end D40ShellBridge
