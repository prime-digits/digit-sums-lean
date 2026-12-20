import Mathlib
import DigitSums.H1.P1B1.TermFullTypeISum
import DigitSums.H1.P1B1.WindowClip

/-!
# prop:term-full Step 2, Type I: from reduced denominators to `exp(-c√n)`-type savings
(Duet E, thread b1poly, 20 Dec 2026)

* `T_mono_dvd`, `T_succ_le`, `T_le_tau_pow`, `T_le_rpow`: `τ_K(n) ≤ C_{K,δ} n^δ` (from Duet's
  `H4.tau_bound` and `τ_{k+1} ≤ τ τ_k`).
* `typeI_sum_denominators_cop`: `typeI_sum_denominators` with `q, u` coprime to `B`; then every
  denominator `w ∣ uq` is coprime to `B`.
* `small_weight_sum_le`: `∑_{u ≤ U0} wt(u) φ(u) ≤ 2 L U0 (1 + log U0)^K` for
  `wt(u) = 2 τ_K(u) L/u`.
* `typeI_step2_digital`: for a twisted cylinder `g` on `[0, b^m)` (`f = g`, `S = [0, b^m)`) and
  `B` with `b ∣ B`, `r₀ ∣ B`, the Type I sum over `q ≤ Q, u ≤ A` is at most
  `#Z ((1 - c_b)^ν · 2 L U0 (1 + log U0)^{C₀+4} + 8 C_T L W U0^{-1/2})`
  where `ν = nblocks l bs`, `L = (1 + log AQ)^{C₀+4}`, `C_T` the constant of `τ_{C₀+4}(n) ≤ C_T √n`,
  and `W` bounds the window factors `8 (b(3 + m_k log b))^{1 + N_k/J_k}` of
  `WindowClip.digital_savings_explicit` (all geometric hypotheses are passed through).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullTypeIStep2

open Finset
open scoped BigOperators
open DigitSums.H1.EndBlock DigitSums.H1.P1B1.DivisorMoments DigitSums.H1.P1B1.TermFullTypeIDen
open DigitSums.H1.P1B1.TermFullTypeISum

/-- `τ_K` is monotone under divisibility (`K ≥ 1`). -/
lemma T_mono_dvd (k : ℕ) {d n : ℕ} (hdn : d ∣ n) (hn : n ≠ 0) : T (k + 1) d ≤ T (k + 1) n := by
  rw [T_succ_apply, T_succ_apply]
  exact sum_le_sum_of_subset_of_nonneg (Nat.divisors_subset_of_dvd hn hdn) fun _ _ _ => Nat.zero_le _

/-- `τ_{k+2}(n) ≤ τ(n) τ_{k+1}(n)`. -/
lemma T_succ_le (k n : ℕ) : T (k + 2) n ≤ T 2 n * T (k + 1) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [T_apply_zero]
  rw [T_succ_apply, T_two_eq_card, card_eq_sum_ones, sum_mul, one_mul]
  exact sum_le_sum fun d hd => T_mono_dvd k (Nat.dvd_of_mem_divisors hd) hn.ne'

/-- `τ_{k+1}(n) ≤ τ(n)^k`. -/
lemma T_le_tau_pow (k n : ℕ) : T (k + 1) n ≤ (T 2 n) ^ k := by
  induction k with
  | zero =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [T_one_apply hn.ne']
  | succ k ih =>
    calc T (k + 2) n ≤ T 2 n * T (k + 1) n := T_succ_le k n
      _ ≤ T 2 n * (T 2 n) ^ k := Nat.mul_le_mul_left _ ih
      _ = (T 2 n) ^ (k + 1) := by ring

/-- **Pointwise divisor bound** `τ_K(n) ≤ C n^δ`. -/
theorem T_le_rpow (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (T K n : ℝ) ≤ C * (n : ℝ) ^ δ := by
  rcases K with _ | k
  · refine ⟨1, one_pos, fun n hn => ?_⟩
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast hn) hδ.le
    rw [T_zero_apply]
    split_ifs <;> push_cast <;> linarith
  · obtain ⟨C0, hC0, hτ⟩ := H4.tau_bound (δ / (k + 1)) (by positivity)
    refine ⟨C0 ^ k, by positivity, fun n hn => ?_⟩
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (T (k + 1) n : ℝ) ≤ (T 2 n : ℝ) ^ k := by exact_mod_cast T_le_tau_pow k n
    have h2 : (T 2 n : ℝ) ≤ C0 * (n : ℝ) ^ (δ / (k + 1)) := by
      rw [T_two_eq_card]; exact hτ n hn
    have h3 : ((n : ℝ) ^ (δ / (k + 1))) ^ k ≤ (n : ℝ) ^ δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      apply Real.rpow_le_rpow_of_exponent_le hn1
      have : (k : ℝ) / (k + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc δ / (k + 1) * k = δ * (k / (k + 1)) := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left this hδ.le
        _ = δ := mul_one δ
    calc (T (k + 1) n : ℝ) ≤ (T 2 n : ℝ) ^ k := h1
      _ ≤ (C0 * (n : ℝ) ^ (δ / (k + 1))) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 k
      _ = C0 ^ k * ((n : ℝ) ^ (δ / (k + 1))) ^ k := mul_pow _ _ _
      _ ≤ C0 ^ k * (n : ℝ) ^ δ := mul_le_mul_of_nonneg_left h3 (by positivity)

theorem typeI_sum_denominators_cop (S : Finset ℕ) (f : ℕ → ℂ) (A Q C0 B : ℕ) (α : ℕ → ℂ)
    (hα : ∀ u, ‖α u‖ ≤ (T C0 u : ℝ)) (a_q : ℕ → ℕ) :
    ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
        ‖α u‖ * ‖∑ x ∈ S.filter (fun x => x % u = 0 % u ∧ x % q = a_q q % q), f x -
          ((q.totient : ℂ))⁻¹ *
            ∑ x ∈ S.filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q), f x‖ ≤
      ∑ w ∈ (Icc 2 (A * Q)).filter (fun w => Nat.Coprime w B), 2 * (T (C0 + 4) w : ℝ) / w *
        (1 + Real.log (A * Q : ℕ)) ^ (C0 + 4) * R S f w := by
  set X := A * Q
  set WS := (Icc 2 X).filter (fun w => Nat.Coprime w B) with hWS
  set c : ℕ → ℕ → ℝ := fun u q => (T C0 u : ℝ) * (2 * (T 4 q : ℝ) / q) / u
  have hc0 : ∀ u q, 0 ≤ c u q := fun u q => by positivity
  -- step 1: each term
  have hterm : ∀ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∀ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
      ‖α u‖ * ‖∑ x ∈ S.filter (fun x => x % u = 0 % u ∧ x % q = a_q q % q), f x -
          ((q.totient : ℂ))⁻¹ *
            ∑ x ∈ S.filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q), f x‖ ≤
        ∑ w ∈ WS, (if w ∣ u * q then c u q else 0) * R S f w := by
    intro q hqB u hu
    obtain ⟨hq, hqB'⟩ := mem_filter.mp hqB
    obtain ⟨hu', huq, huB⟩ := mem_filter.mp hu
    have hq1 := (mem_Icc.mp hq).1
    have hu1 := (mem_Icc.mp hu').1
    have h := typeI_denominators_tau S f (a := a_q q) hu1 hq1 huq
    have hu0 : (0 : ℝ) < u := by exact_mod_cast hu1
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hcoef : ‖α u‖ * ((1 + (q.divisors.card : ℝ)) / ((u : ℝ) * q.totient)) ≤ c u q := by
      have h1 := one_add_tau_div_totient_le hq1
      have : (1 + (q.divisors.card : ℝ)) / ((u : ℝ) * q.totient) =
          (1 + (q.divisors.card : ℝ)) / q.totient / u := by rw [div_div, mul_comm]
      rw [this]
      simp only [c]
      rw [mul_div_assoc']
      apply div_le_div_of_nonneg_right _ hu0.le
      exact mul_le_mul (hα u) h1 (by positivity) (Nat.cast_nonneg _)
    have hsub : ∑ w ∈ (u * q).divisors.erase 1, R S f w ≤
        ∑ w ∈ WS, (if w ∣ u * q then (1 : ℝ) else 0) * R S f w := by
      rw [show ∑ w ∈ WS, (if w ∣ u * q then (1 : ℝ) else 0) * R S f w =
          ∑ w ∈ WS.filter (fun w => w ∣ u * q), R S f w by
        rw [sum_filter (s := WS) (p := fun w => w ∣ u * q)]; refine sum_congr rfl fun w _ => ?_; split_ifs <;> simp]
      apply sum_le_sum_of_subset_of_nonneg _ fun w _ _ => R_nonneg S f w
      intro w hw
      obtain ⟨hw1, hwd⟩ := mem_erase.mp hw
      have hwd' := Nat.dvd_of_mem_divisors hwd
      have huq0 : 0 < u * q := Nat.mul_pos hu1 hq1
      have hw0 : 1 ≤ w := Nat.pos_of_dvd_of_pos hwd' huq0
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨by omega, ?_⟩,
        Nat.Coprime.coprime_dvd_left hwd' (Nat.coprime_mul_iff_left.2 ⟨huB, hqB'⟩)⟩, hwd'⟩
      exact (Nat.le_of_dvd huq0 hwd').trans
        (Nat.mul_le_mul (mem_Icc.mp hu').2 (mem_Icc.mp hq).2)
    have hRt : 0 ≤ ∑ w ∈ (u * q).divisors.erase 1, R S f w :=
      sum_nonneg fun w _ => R_nonneg S f w
    calc _ ≤ ‖α u‖ * ((1 + (q.divisors.card : ℝ)) / ((u : ℝ) * q.totient) *
            ∑ w ∈ (u * q).divisors.erase 1, R S f w) :=
          mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = ‖α u‖ * ((1 + (q.divisors.card : ℝ)) / ((u : ℝ) * q.totient)) *
            ∑ w ∈ (u * q).divisors.erase 1, R S f w := by ring
      _ ≤ c u q * ∑ w ∈ WS, (if w ∣ u * q then (1 : ℝ) else 0) * R S f w :=
          mul_le_mul hcoef hsub hRt (hc0 u q)
      _ = ∑ w ∈ WS, (if w ∣ u * q then c u q else 0) * R S f w := by
          rw [mul_sum]; refine sum_congr rfl fun w _ => ?_; split_ifs <;> simp
  -- step 2: swap and bound the weight
  have hW : ∀ w ∈ WS, ∑ q ∈ Icc 1 Q, ∑ u ∈ Icc 1 A, (if w ∣ u * q then c u q else 0) ≤
      2 * (T (C0 + 4) w : ℝ) / w * (1 + Real.log (X : ℕ)) ^ (C0 + 4) := by
    intro w hw
    have hw1 : 1 ≤ w := by have := (mem_Icc.mp (mem_filter.mp hw).1).1; omega
    rw [sum_comm]
    refine (pair_sum_le A Q w c hc0).trans ?_
    have hn : ∀ n ∈ (Icc 1 X).filter (fun n => w ∣ n),
        ∑ x ∈ n.divisorsAntidiagonal, c x.1 x.2 = 2 * ((T (C0 + 4) n : ℝ) / n) := by
      intro n hn
      have hn1 : 1 ≤ n := (mem_Icc.mp (mem_filter.mp hn).1).1
      rw [T_add_apply, Nat.cast_sum, sum_div, mul_sum]
      refine sum_congr rfl fun x hx => ?_
      have hx' := Nat.mem_divisorsAntidiagonal.mp hx
      have h1 : (x.1 : ℝ) ≠ 0 := by
        have : x.1 ≠ 0 := by rintro h; rw [h, zero_mul] at hx'; exact hx'.2 hx'.1.symm
        exact_mod_cast this
      have h2 : (x.2 : ℝ) ≠ 0 := by
        have : x.2 ≠ 0 := by rintro h; rw [h, mul_zero] at hx'; exact hx'.2 hx'.1.symm
        exact_mod_cast this
      simp only [c]
      rw [← hx'.1]
      push_cast
      field_simp
    rw [sum_congr rfl hn, ← mul_sum]
    have := sum_dvd_T_div_le (C0 + 4) X w hw1
    calc 2 * ∑ n ∈ (Icc 1 X).filter (fun n => w ∣ n), (T (C0 + 4) n : ℝ) / n
        ≤ 2 * ((T (C0 + 4) w : ℝ) / w * (1 + Real.log X) ^ (C0 + 4)) := by linarith
      _ = _ := by ring
  calc _ ≤ ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
        ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
        ∑ w ∈ WS, (if w ∣ u * q then c u q else 0) * R S f w :=
        sum_le_sum fun q hq => sum_le_sum fun u hu => hterm q hq u hu
    _ ≤ ∑ q ∈ Icc 1 Q, ∑ u ∈ Icc 1 A,
        ∑ w ∈ WS, (if w ∣ u * q then c u q else 0) * R S f w := by
        refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ =>
          sum_nonneg fun u _ => sum_nonneg fun w _ => ?_).trans ?_
        · split_ifs
          · exact mul_nonneg (hc0 _ _) (R_nonneg S f w)
          · simp
        refine sum_le_sum fun q _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun u _ _ => sum_nonneg fun w _ => by
            split_ifs
            · exact mul_nonneg (hc0 _ _) (R_nonneg S f w)
            · simp
    _ = ∑ w ∈ WS, (∑ q ∈ Icc 1 Q, ∑ u ∈ Icc 1 A, (if w ∣ u * q then c u q else 0)) *
        R S f w := by
        simp_rw [sum_mul]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun q _ => ?_
        exact sum_comm
    _ ≤ _ := by
        refine sum_le_sum fun w hw => ?_
        exact mul_le_mul_of_nonneg_right (hW w hw) (R_nonneg S f w)


/-- The hypothesis `τ_K(n) ≤ C_T √n` of `typeI_step2_digital` holds for some `C_T`. -/
theorem exists_CT (K : ℕ) : ∃ CT : ℝ, 0 < CT ∧ ∀ n : ℕ, 1 ≤ n → (T K n : ℝ) ≤ CT * Real.sqrt n := by
  obtain ⟨C, hC, h⟩ := T_le_rpow K (δ := 1 / 2) (by norm_num)
  exact ⟨C, hC, fun n hn => by rw [Real.sqrt_eq_rpow]; exact h n hn⟩

/-- `∑_{u ≤ N} τ_K(u) ≤ N (1 + log N)^K`. -/
lemma sum_T_le (K N : ℕ) : ∑ u ∈ Icc 1 N, (T K u : ℝ) ≤ N * (1 + Real.log N) ^ K := by
  calc ∑ u ∈ Icc 1 N, (T K u : ℝ) ≤ ∑ u ∈ Icc 1 N, (N : ℝ) * ((T K u : ℝ) / u) := by
        refine sum_le_sum fun u hu => ?_
        have hu1 : (0 : ℝ) < u := by exact_mod_cast (mem_Icc.mp hu).1
        have huN : (u : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hu).2
        rw [mul_div_assoc', le_div_iff₀ hu1, mul_comm]
        exact mul_le_mul_of_nonneg_right huN (Nat.cast_nonneg _)
    _ = N * ∑ u ∈ Icc 1 N, (T K u : ℝ) / u := by rw [mul_sum]
    _ ≤ N * (1 + Real.log N) ^ K := mul_le_mul_of_nonneg_left (sum_T_div_le K N) (Nat.cast_nonneg _)

/-- The small denominators: `∑_{u ∈ U, u < U0} wt(u) φ(u) ≤ 2 L U0 (1 + log U0)^K`,
`wt(u) = 2 τ_K(u)/u · L`. -/
lemma small_weight_sum_le (K : ℕ) {L U0 : ℝ} (hL : 0 ≤ L) (hU0 : 1 ≤ U0) (Uset : Finset ℕ)
    (hU : ∀ u ∈ Uset, 1 ≤ u) :
    ∑ u ∈ Uset.filter (fun u : ℕ => (u : ℝ) < U0), 2 * (T K u : ℝ) / u * L * (u.totient : ℝ) ≤
      2 * L * (U0 * (1 + Real.log U0) ^ K) := by
  set N := ⌊U0⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hU0)
  have hNU : (N : ℝ) ≤ U0 := Nat.floor_le (by linarith)
  have hsub : Uset.filter (fun u : ℕ => (u : ℝ) < U0) ⊆ Icc 1 N := by
    intro u hu
    obtain ⟨huU, hlt⟩ := mem_filter.mp hu
    exact mem_Icc.2 ⟨hU u huU, Nat.le_floor hlt.le⟩
  have hlog : Real.log N ≤ Real.log U0 := Real.log_le_log (by exact_mod_cast hN1) hNU
  have hlog0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  calc ∑ u ∈ Uset.filter (fun u : ℕ => (u : ℝ) < U0), 2 * (T K u : ℝ) / u * L * (u.totient : ℝ)
      ≤ ∑ u ∈ Icc 1 N, 2 * (T K u : ℝ) / u * L * (u.totient : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ u ∈ Icc 1 N, 2 * L * (T K u : ℝ) := by
        refine sum_le_sum fun u hu => ?_
        have hu1 : (0 : ℝ) < u := by exact_mod_cast (mem_Icc.mp hu).1
        have hφ : (u.totient : ℝ) ≤ u := by exact_mod_cast Nat.totient_le u
        have : 2 * (T K u : ℝ) / u * L * (u.totient : ℝ) =
            2 * L * (T K u : ℝ) * ((u.totient : ℝ) / u) := by field_simp
        rw [this]
        calc 2 * L * (T K u : ℝ) * ((u.totient : ℝ) / u) ≤ 2 * L * (T K u : ℝ) * 1 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [div_le_one hu1]; exact hφ
          _ = 2 * L * (T K u : ℝ) := mul_one _
    _ = 2 * L * ∑ u ∈ Icc 1 N, (T K u : ℝ) := by rw [mul_sum]
    _ ≤ 2 * L * (N * (1 + Real.log N) ^ K) := mul_le_mul_of_nonneg_left (sum_T_le K N) (by positivity)
    _ ≤ 2 * L * (U0 * (1 + Real.log U0) ^ K) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul hNU (pow_le_pow_left₀ (by linarith) (by linarith) K) (by positivity)
          (by linarith)

/-- `∑_{k < K} (U0 2^k)^{-1/2} ≤ 4 U0^{-1/2}`. -/
lemma sum_inv_sqrt_dyU_le {U0 : ℝ} (hU0 : 0 < U0) (K : ℕ) :
    ∑ k ∈ range K, 1 / Real.sqrt (TermFullDigital.dyU U0 k) ≤ 4 / Real.sqrt U0 := by
  set r : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 3 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  have hterm : ∀ k, 1 / Real.sqrt (TermFullDigital.dyU U0 k) = (1 / Real.sqrt U0) * r ^ k := by
    intro k
    unfold TermFullDigital.dyU
    rw [Real.sqrt_mul hU0.le, Real.sqrt_eq_rpow (2 ^ k : ℝ)]
    rw [show ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) = (Real.sqrt 2) ^ k by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]]
    simp only [r, inv_pow]
    field_simp
  simp_rw [hterm]
  rw [← mul_sum, range_eq_Ico]
  have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := K) hr0 (by linarith)
  rw [pow_zero] at hg
  have h4 : 1 / (1 - r) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  calc 1 / Real.sqrt U0 * ∑ i ∈ Ico 0 K, r ^ i ≤ 1 / Real.sqrt U0 * 4 :=
        mul_le_mul_of_nonneg_left (hg.trans h4) (by positivity)
    _ = 4 / Real.sqrt U0 := by ring

/-- **Type I of prop:term-full Step 2, explicit.** For a twisted cylinder `g` on `[0, b^m)`,
`b ∣ B`, `r₀ ∣ B`, moduli `q ≤ Q` and `u ≤ A` coprime to `B`, `‖α_u‖ ≤ τ_{C₀}(u)`:
the Type I sum is at most `#Z ((1 - c_b)^ν 2 L U0 (1 + log U0)^{C₀+4} + 8 C_T L W/√U0)`,
`ν = nblocks l bs`, `L = (1 + log AQ)^{C₀+4}`. -/
theorem typeI_step2_digital (C : TwCyl) {b m : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m)
    (hd : C.Disj) {l : ℕ} (hl : 1 ≤ l) (bs : List Blk) (hbs : C.TCompat b 0 bs)
    (hlen : totLen bs = m) (hcard : (cardZ b m C.Z C.dv : ℝ) ≠ 0)
    (A Q C0 B : ℕ) (α : ℕ → ℂ) (hα : ∀ u, ‖α u‖ ≤ (T C0 u : ℝ)) (a_q : ℕ → ℕ)
    (hBb : b ∣ B) (hBr : C.r0 ∣ B)
    {U0 : ℝ} (hU0 : 1 ≤ U0) (K : ℕ)
    (hlow : ∀ u : ℕ, 2 ≤ u → (u : ℝ) < U0 → Real.logb b ((u : ℝ) * (C.r0 : ℝ)) + 2 ≤ (l : ℝ))
    (htop : ((A * Q : ℕ) : ℝ) < U0 * 2 ^ K)
    (sk mk Jk : ℕ → ℕ) (hJ : ∀ k < K, 1 ≤ Jk k) (hfit : ∀ k < K, sk k + Jk k * mk k ≤ m)
    (hUm : ∀ k < K, 4 * TermFullDigital.dyU U0 k ^ 2 ≤ (b : ℝ) ^ mk k)
    {CT : ℝ} (hCT : ∀ n : ℕ, 1 ≤ n → (T (C0 + 4) n : ℝ) ≤ CT * Real.sqrt n)
    {Wmax : ℝ} (hW0 : 0 ≤ Wmax)
    (hWin : ∀ k < K, 8 * ((b : ℝ) * (3 + (mk k : ℝ) * Real.log b)) ^
        (1 + WindowClip.startsIn (sk k) (sk k + Jk k * mk k) 0 bs / Jk k) ≤ Wmax) :
    ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
        ‖α u‖ * ‖∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ x % q = a_q q % q),
            C.g b x - ((q.totient : ℂ))⁻¹ *
            ∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q), C.g b x‖ ≤
      (cardZ b m C.Z C.dv : ℝ) *
        ((1 - cb b) ^ SegBlocks.nblocks l bs *
            (2 * (1 + Real.log (A * Q : ℕ)) ^ (C0 + 4) *
              (U0 * (1 + Real.log U0) ^ (C0 + 4))) +
          8 * CT * (1 + Real.log (A * Q : ℕ)) ^ (C0 + 4) * Wmax / Real.sqrt U0) := by
  set L := (1 + Real.log (A * Q : ℕ)) ^ (C0 + 4) with hLdef
  have hL : 0 ≤ L := pow_nonneg (one_add_log_nonneg _) _
  have hU0pos : 0 < U0 := by linarith
  set WS := (Icc 2 (A * Q)).filter (fun w => Nat.Coprime w B) with hWS
  set wt : ℕ → ℝ := fun w => 2 * (T (C0 + 4) w : ℝ) / w * L with hwt
  have hwt0 : ∀ u, 0 ≤ wt u := fun u => by positivity
  have hCT0 : 0 ≤ CT := by
    have h := hCT 1 le_rfl
    rw [T_apply_one] at h
    simp only [Nat.cast_one, Real.sqrt_one, mul_one] at h
    linarith
  -- step 1: denominators
  have h1 := typeI_sum_denominators_cop (range (b ^ m)) (C.g b) A Q C0 B α hα a_q
  refine h1.trans ?_
  have hRcyl : ∑ w ∈ WS, 2 * (T (C0 + 4) w : ℝ) / w * L * R (range (b ^ m)) (C.g b) w =
      (cardZ b m C.Z C.dv : ℝ) * ∑ w ∈ WS, wt w * TermFullDigital.redSum C b m w := by
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [R_cyl C hcard w]; simp only [wt]; ring
  rw [hRcyl]
  have hZc : 0 ≤ (cardZ b m C.Z C.dv : ℝ) := Nat.cast_nonneg _
  apply mul_le_mul_of_nonneg_left _ hZc
  -- step 2: digital savings
  have hUset : ∀ u ∈ WS, 1 < u ∧ Nat.Coprime u b ∧ ¬ (u ∣ C.r0) := by
    intro u hu
    obtain ⟨hu1, hcop⟩ := mem_filter.mp hu
    have h2 : 2 ≤ u := (mem_Icc.mp hu1).1
    refine ⟨by omega, Nat.Coprime.coprime_dvd_right hBb hcop, fun hdvd => ?_⟩
    have := Nat.Coprime.eq_one_of_dvd hcop (hdvd.trans hBr)
    omega
  have hlow' : ∀ u ∈ WS, (u : ℝ) < U0 → Real.logb b ((u : ℝ) * (C.r0 : ℝ)) + 2 ≤ (l : ℝ) :=
    fun u hu hlt => hlow u (mem_Icc.mp (mem_filter.mp hu).1).1 hlt
  have htop' : ∀ u ∈ WS, (u : ℝ) < U0 * 2 ^ K := by
    intro u hu
    have : u ≤ A * Q := (mem_Icc.mp (mem_filter.mp hu).1).2
    exact lt_of_le_of_lt (by exact_mod_cast this) htop
  set w : ℕ → ℝ := fun k => 2 * CT * L / Real.sqrt (TermFullDigital.dyU U0 k) with hwdef
  have hw0 : ∀ k, 0 ≤ w k := fun k => by positivity
  have hw : ∀ k < K, ∀ u ∈ WS, TermFullDigital.dyU U0 k ≤ u →
      (u : ℝ) < 2 * TermFullDigital.dyU U0 k → wt u ≤ w k := by
    intro k _ u hu hlo _
    have hu1 : 1 ≤ u := by have := (mem_Icc.mp (mem_filter.mp hu).1).1; omega
    have hupos : (0 : ℝ) < u := by exact_mod_cast hu1
    have hdy : 0 < TermFullDigital.dyU U0 k := by unfold TermFullDigital.dyU; positivity
    have hsu : 0 < Real.sqrt (u : ℝ) := Real.sqrt_pos.2 hupos
    have hsq : Real.sqrt (u : ℝ) * Real.sqrt u = u := Real.mul_self_sqrt hupos.le
    have hsd : Real.sqrt (TermFullDigital.dyU U0 k) ≤ Real.sqrt u := Real.sqrt_le_sqrt hlo
    have hsd0 : 0 < Real.sqrt (TermFullDigital.dyU U0 k) := Real.sqrt_pos.2 hdy
    simp only [wt, w]
    calc 2 * (T (C0 + 4) u : ℝ) / u * L ≤ 2 * (CT * Real.sqrt u) / u * L := by
          gcongr; exact hCT u hu1
      _ = 2 * (CT * Real.sqrt u) / (Real.sqrt u ^ 2) * L := by
          rw [Real.sq_sqrt hupos.le]
      _ = 2 * CT * L / Real.sqrt u := by
          have := hsu.ne'
          field_simp
      _ ≤ 2 * CT * L / Real.sqrt (TermFullDigital.dyU U0 k) :=
          div_le_div_of_nonneg_left (by positivity) hsd0 hsd
  have hDS := (WindowClip.digital_savings_explicit C hb hZ hd hl bs hbs hlen wt hwt0 WS hU0 K
    hUset hlow' htop' w hw0 hw sk mk Jk hJ hfit hUm).2
  refine hDS.trans ?_
  have hsmall := small_weight_sum_le (C0 + 4) hL hU0 WS
    (fun u hu => by have := (mem_Icc.mp (mem_filter.mp hu).1).1; omega)
  have hcb : 0 ≤ 1 - cb b := by
    have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
    unfold cb
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith [sq_nonneg ((b : ℝ) ^ 2 - 1), sq_nonneg ((b : ℝ) - 1)]
  have hbig : ∑ k ∈ range K, w k *
      (8 * ((b : ℝ) * (3 + (mk k : ℝ) * Real.log b)) ^
        (1 + WindowClip.startsIn (sk k) (sk k + Jk k * mk k) 0 bs / Jk k)) ≤
      8 * CT * L * Wmax / Real.sqrt U0 := by
    calc ∑ k ∈ range K, w k * (8 * ((b : ℝ) * (3 + (mk k : ℝ) * Real.log b)) ^
          (1 + WindowClip.startsIn (sk k) (sk k + Jk k * mk k) 0 bs / Jk k))
        ≤ ∑ k ∈ range K, w k * Wmax :=
          sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hWin k (mem_range.mp hk)) (hw0 k)
      _ = 2 * CT * L * Wmax * ∑ k ∈ range K, 1 / Real.sqrt (TermFullDigital.dyU U0 k) := by
          rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; simp only [w]; ring
      _ ≤ 2 * CT * L * Wmax * (4 / Real.sqrt U0) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_dyU_le hU0pos K) (by positivity)
      _ = 8 * CT * L * Wmax / Real.sqrt U0 := by ring
  have hsmall' : ∑ u ∈ WS.filter (fun u : ℕ => (u : ℝ) < U0), wt u * (u.totient : ℝ) ≤
      2 * L * (U0 * (1 + Real.log U0) ^ (C0 + 4)) := hsmall
  calc (1 - cb b) ^ SegBlocks.nblocks l bs *
        ∑ u ∈ WS.filter (fun u : ℕ => (u : ℝ) < U0), wt u * (u.totient : ℝ) +
      ∑ k ∈ range K, w k * (8 * ((b : ℝ) * (3 + (mk k : ℝ) * Real.log b)) ^
        (1 + WindowClip.startsIn (sk k) (sk k + Jk k * mk k) 0 bs / Jk k))
      ≤ (1 - cb b) ^ SegBlocks.nblocks l bs * (2 * L * (U0 * (1 + Real.log U0) ^ (C0 + 4))) +
        8 * CT * L * Wmax / Real.sqrt U0 :=
        add_le_add (mul_le_mul_of_nonneg_left hsmall' (pow_nonneg hcb _)) hbig

end DigitSums.H1.P1B1.TermFullTypeIStep2

#print axioms DigitSums.H1.P1B1.TermFullTypeIStep2.T_le_rpow
#print axioms DigitSums.H1.P1B1.TermFullTypeIStep2.typeI_sum_denominators_cop
#print axioms DigitSums.H1.P1B1.TermFullTypeIStep2.exists_CT
#print axioms DigitSums.H1.P1B1.TermFullTypeIStep2.small_weight_sum_le
#print axioms DigitSums.H1.P1B1.TermFullTypeIStep2.sum_inv_sqrt_dyU_le
#print axioms DigitSums.H1.P1B1.TermFullTypeIStep2.typeI_step2_digital
