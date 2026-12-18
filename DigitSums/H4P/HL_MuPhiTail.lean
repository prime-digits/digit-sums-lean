import Mathlib

/-!
# HL_MuPhiTail — blueprint node T7f (`∑_{r>w} μ(r)²/φ(r)³ ≪ 1/w²` and the `ℚ/ℤ` Cauchy–Schwarz)

Paper: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3), proof of
`lem:parseval-collapse`, lines 365–377 (the display at lines 368–375):
`∑_{x∈ℚ/ℤ} g(x) g(x - a'/q_⊥) ≤ ∑_{x∈ℚ/ℤ} g(x)² = ∑_{r>w,(r,W)=1} φ(r)·μ(r)²/φ(r)⁴
   ≤ ∑_{r>w} μ(r)²/φ(r)³ ≪ 1/w²`.

What is proved (PROVED, complete proofs, explicit constant):
* `mu2_phi3_tail` : for all integers `w ≥ 1`, `R`:
  `∑_{w<r≤R} μ(r)²/φ(r)³ ≤ 2e^{14}/w²`.
* `mu2_phi3_tsum_tail` : the series `∑_r μ(r)²/φ(r)³` converges and
  `∑_{r>w} μ(r)²/φ(r)³ ≤ 2e^{14}/w²` (as a `tsum` of `1_{r>w} μ(r)²/φ(r)³`).
* `coprime_tail_le` : the `(r,W) = 1` restriction and the identity `φ(r)·μ(r)²/φ(r)⁴ = μ(r)²/φ(r)³`
  (the middle step of the display), for every finite range.
* `tsum_mul_shift_le` : the Cauchy–Schwarz step for a translation bijection `τ`:
  `∑_x g(x) g(τ x) ≤ ∑_x g(x)²` for any real `g` with `∑ g² < ∞` (stated for an arbitrary type and
  an arbitrary bijection, which covers `x ↦ x - a'/q_⊥` on `ℚ/ℤ`).

NARROWER THAN THE PAPER (stated, not silently): the evaluation
`∑_{x∈ℚ/ℤ} g(x)² = ∑_{r>w,(r,W)=1} φ(r)μ(r)²/φ(r)⁴` (the count of `x ∈ ℚ/ℤ` with reduced
denominator `r` is `φ(r)`) is not formalized here; only the steps on either side of it are.

Proof of the tail (a standard route, not the paper's, which gives no proof): for squarefree
`r`, `1/φ(r)³ = r^{-3} ∏_{p∣r} (1 + h(p))`, `h(p) = (p/(p-1))³ - 1 ≤ 14/p`; expand the product over
subsets `t` of the prime factors, swap sums, use `∑_{r>w, d∣r} r^{-3} ≤ 2/(d w²)` for
`d = ∏_{p∈t} p`, and `∑_t ∏_{p∈t} h(p)/p = ∏_p (1 + h(p)/p) ≤ exp(14 ∑_{n≥2} n^{-2}) ≤ e^{14}`.
-/

open Finset

namespace H4P.HL

/-! ### Elementary tail sums -/

theorem tele_cube_step (t : ℝ) (ht : 1 ≤ t) :
    (1 : ℝ) / (t + 1) ^ 3 + 1 / (2 * (t + 1) ^ 2) ≤ 1 / (2 * t ^ 2) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [sq_nonneg t, mul_pos (by linarith : (0:ℝ) < t) (by linarith : (0:ℝ) < t),
    pow_pos (by linarith : (0:ℝ) < t) 3, pow_pos (by linarith : (0:ℝ) < t) 4,
    pow_pos (by linarith : (0:ℝ) < t) 5]

theorem tele_cube (n m : ℕ) (hn : 1 ≤ n) :
    ∑ s ∈ Icc (n + 1) (n + m), (1 : ℝ) / (s : ℝ) ^ 3 ≤
      1 / (2 * (n : ℝ) ^ 2) - 1 / (2 * ((n + m : ℕ) : ℝ) ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show n + (m + 1) = (n + m) + 1 by ring, Finset.sum_Icc_succ_top (by omega)]
    have hstep := tele_cube_step ((n + m : ℕ) : ℝ) (by exact_mod_cast (by omega : 1 ≤ n + m))
    push_cast at hstep ih ⊢
    linarith

theorem tail_cube (n R : ℕ) (hn : 1 ≤ n) :
    ∑ s ∈ Icc (n + 1) R, (1 : ℝ) / (s : ℝ) ^ 3 ≤ 1 / (2 * (n : ℝ) ^ 2) := by
  by_cases hR : R ≤ n
  · rw [Finset.Icc_eq_empty (by omega), sum_empty]; positivity
  · have := tele_cube n (R - n) hn
    rw [show n + (R - n) = R by omega] at this
    have h2 : 0 ≤ 1 / (2 * ((R : ℕ) : ℝ) ^ 2) := by positivity
    linarith

theorem sum_cube_le (R : ℕ) : ∑ s ∈ Icc 1 R, (1 : ℝ) / (s : ℝ) ^ 3 ≤ 3 / 2 := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · norm_num
  · rw [show Icc 1 R = insert 1 (Icc 2 R) by ext x; simp; omega, sum_insert (by simp)]
    have := tail_cube 1 R le_rfl
    norm_num at this ⊢
    linarith

/-- `∑_{w < r ≤ R, d ∣ r} r^{-3} ≤ 2/(d w²)`. -/
theorem mult_sum_le (d w R : ℕ) (hd : 1 ≤ d) (hw : 1 ≤ w) :
    ∑ r ∈ (Ioc w R).filter (d ∣ ·), (1 : ℝ) / (r : ℝ) ^ 3 ≤ 2 / ((d : ℝ) * (w : ℝ) ^ 2) := by
  set T := (Icc 1 R).filter (fun s => w < d * s) with hT
  have hsub : (Ioc w R).filter (d ∣ ·) ⊆ T.image (fun s => d * s) := by
    intro r hr
    simp only [mem_filter, mem_Ioc] at hr
    obtain ⟨⟨h1, h2⟩, ⟨s, rfl⟩⟩ := hr
    refine mem_image.2 ⟨s, ?_, rfl⟩
    simp only [hT, mem_filter, mem_Icc]
    refine ⟨⟨?_, ?_⟩, h1⟩
    · rcases Nat.eq_zero_or_pos s with rfl | hs
      · simp at h1
      · exact hs
    · nlinarith
  have h1 : ∑ r ∈ (Ioc w R).filter (d ∣ ·), (1 : ℝ) / (r : ℝ) ^ 3 ≤
      ∑ r ∈ T.image (fun s => d * s), (1 : ℝ) / (r : ℝ) ^ 3 :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  rw [sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hd hab)] at h1
  have h2 : ∑ s ∈ T, (1 : ℝ) / (((d * s : ℕ) : ℝ)) ^ 3 =
      (1 / (d : ℝ) ^ 3) * ∑ s ∈ T, (1 : ℝ) / (s : ℝ) ^ 3 := by
    rw [mul_sum]; refine sum_congr rfl fun s _ => ?_; push_cast; rw [mul_pow]; field_simp
  rw [h2] at h1
  -- bound `∑_{s∈T} s^{-3} ≤ 2 d² / w²`
  set n₀ := w / d with hn₀
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hwpos : (0 : ℝ) < w := by exact_mod_cast hw
  have hT2 : ∑ s ∈ T, (1 : ℝ) / (s : ℝ) ^ 3 ≤ 2 * (d : ℝ) ^ 2 / (w : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n₀ with h0 | h0
    · have hwd : w < d := by
        by_contra hc; push_neg at hc
        have : 1 ≤ w / d := Nat.div_pos hc (by omega)
        omega
      have : ∑ s ∈ T, (1 : ℝ) / (s : ℝ) ^ 3 ≤ ∑ s ∈ Icc 1 R, (1 : ℝ) / (s : ℝ) ^ 3 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      have hc := sum_cube_le R
      have hwd' : (w : ℝ) ≤ d := by exact_mod_cast hwd.le
      have : (1 : ℝ) ≤ (d : ℝ) ^ 2 / (w : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have e2 : 2 * (d : ℝ) ^ 2 / (w : ℝ) ^ 2 = 2 * ((d : ℝ) ^ 2 / (w : ℝ) ^ 2) := by ring
      linarith
    · have hsubT : T ⊆ Icc (n₀ + 1) R := by
        intro s hs
        simp only [hT, mem_filter, mem_Icc] at hs ⊢
        refine ⟨?_, hs.1.2⟩
        by_contra hc; push_neg at hc
        have : d * s ≤ d * n₀ := Nat.mul_le_mul_left d (by omega)
        have : d * n₀ ≤ w := Nat.mul_div_le w d
        omega
      have h3 : ∑ s ∈ T, (1 : ℝ) / (s : ℝ) ^ 3 ≤ ∑ s ∈ Icc (n₀ + 1) R, (1 : ℝ) / (s : ℝ) ^ 3 :=
        sum_le_sum_of_subset_of_nonneg hsubT fun _ _ _ => by positivity
      have h4 := tail_cube n₀ R h0
      have hlt : w < 2 * d * n₀ := by
        have := Nat.lt_mul_div_succ w (show 0 < d by omega)
        nlinarith
      have hlt' : (w : ℝ) < 2 * d * n₀ := by exact_mod_cast hlt
      have hn₀pos : (0 : ℝ) < n₀ := by exact_mod_cast h0
      have h5 : 1 / (2 * (n₀ : ℝ) ^ 2) ≤ 2 * (d : ℝ) ^ 2 / (w : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  calc ∑ r ∈ (Ioc w R).filter (d ∣ ·), (1 : ℝ) / (r : ℝ) ^ 3
      ≤ (1 / (d : ℝ) ^ 3) * ∑ s ∈ T, (1 : ℝ) / (s : ℝ) ^ 3 := h1
    _ ≤ (1 / (d : ℝ) ^ 3) * (2 * (d : ℝ) ^ 2 / (w : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hT2 (by positivity)
    _ = 2 / ((d : ℝ) * (w : ℝ) ^ 2) := by field_simp

theorem sum_inv_sq_le_one (R : ℕ) : ∑ n ∈ Icc 2 R, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
  have key : ∀ m : ℕ, ∑ n ∈ Icc 2 (m + 1), (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 - 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hstep : (1 : ℝ) / ((m : ℝ) + 1 + 1) ^ 2 ≤ 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      push_cast at ih ⊢
      linarith
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  · have := key (R - 1)
    rw [show R - 1 + 1 = R by omega] at this
    have : 0 ≤ 1 / ((R : ℕ) : ℝ) := by positivity
    linarith

/-! ### The multiplicative part -/

/-- `h(p) = (p/(p-1))³ - 1`. -/
noncomputable def hfac (p : ℕ) : ℝ := ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 - 1

theorem hfac_nonneg (p : ℕ) (hp : 2 ≤ p) : 0 ≤ hfac p := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold hfac
  have : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  nlinarith [one_le_pow₀ (n := 3) this]

theorem hfac_le (p : ℕ) (hp : 2 ≤ p) : hfac p / p ≤ 14 / (p : ℝ) ^ 2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  unfold hfac
  rw [div_pow, div_sub_one (by positivity), div_div, div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hp') (by nlinarith : (0 : ℝ) ≤ 11 * (p : ℝ) ^ 2 - 17 * p + 7),
    sq_nonneg ((p : ℝ)), pow_pos (by linarith : (0 : ℝ) < p) 3]

/-- For squarefree `r ≠ 0`: `1/φ(r)³ = r^{-3} ∏_{p∣r} (h(p) + 1)`. -/
theorem inv_totient_cube (r : ℕ) (hr : r ≠ 0) (hsq : Squarefree r) :
    (1 : ℝ) / ((Nat.totient r : ℕ) : ℝ) ^ 3 =
      (1 / (r : ℝ) ^ 3) * ∏ p ∈ r.primeFactors, (hfac p + 1) := by
  have hprod : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsq
  have htot : Nat.totient r = ∏ p ∈ r.primeFactors, (p - 1) := by
    have := Nat.totient_mul_prod_primeFactors r
    rw [hprod, mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hr) this
  have hp2 : ∀ p ∈ r.primeFactors, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hcastT : ((Nat.totient r : ℕ) : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
    rw [htot, Nat.cast_prod]
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (by linarith [hp2 p hp])]; simp
  have hcastR : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
    rw [← hprod, Nat.cast_prod, hprod]
  have hne1 : ∀ p ∈ r.primeFactors, (p : ℝ) - 1 ≠ 0 := fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2 p hp
    linarith
  have hne2 : ∀ p ∈ r.primeFactors, (p : ℝ) ≠ 0 := fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2 p hp
    linarith
  have hH : ∀ p ∈ r.primeFactors, hfac p + 1 = ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 := fun p _ => by
    unfold hfac; ring
  rw [prod_congr rfl hH, hcastT, hcastR, prod_pow, prod_div_distrib, div_pow]
  have a1 : ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) ≠ 0 := prod_ne_zero_iff.2 hne1
  have a2 : ∏ p ∈ r.primeFactors, (p : ℝ) ≠ 0 := prod_ne_zero_iff.2 hne2
  field_simp

/-- `∑_{t ⊆ P} ∏_{p∈t} x(p) = ∏_{p∈P} (x(p) + 1)`. -/
theorem sum_powerset_prod {ι : Type*} [DecidableEq ι] (P : Finset ι) (x : ι → ℝ) :
    ∑ t ∈ P.powerset, ∏ p ∈ t, x p = ∏ p ∈ P, (x p + 1) := by
  rw [prod_add]
  simp

/-- **The tail bound** (v3 line 374): `∑_{w<r≤R} μ(r)²/φ(r)³ ≤ 2e^{14}/w²` for all `w ≥ 1`, `R`. -/
theorem mu2_phi3_tail (w R : ℕ) (hw : 1 ≤ w) :
    ∑ r ∈ Ioc w R, ((ArithmeticFunction.moebius r : ℝ)) ^ 2 / ((Nat.totient r : ℕ) : ℝ) ^ 3 ≤
      2 * Real.exp 14 / (w : ℝ) ^ 2 := by
  classical
  set P := (Icc 1 R).filter Nat.Prime with hP
  -- Step 1: pointwise expansion over subsets of `P`.
  have step1 : ∀ r ∈ Ioc w R,
      ((ArithmeticFunction.moebius r : ℝ)) ^ 2 / ((Nat.totient r : ℕ) : ℝ) ^ 3 ≤
      ∑ t ∈ P.powerset, (if t ⊆ r.primeFactors then ∏ p ∈ t, hfac p else 0) *
        (1 / (r : ℝ) ^ 3) := by
    intro r hr
    simp only [mem_Ioc] at hr
    have hr0 : r ≠ 0 := by omega
    have hnn : 0 ≤ ∑ t ∈ P.powerset, (if t ⊆ r.primeFactors then ∏ p ∈ t, hfac p else 0) *
        (1 / (r : ℝ) ^ 3) := by
      refine sum_nonneg fun t ht => mul_nonneg ?_ (by positivity)
      split_ifs with h
      · exact prod_nonneg fun p hp =>
          hfac_nonneg p (Nat.prime_of_mem_primeFactors (h hp)).two_le
      · exact le_rfl
    by_cases hsq : Squarefree r
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      have : (((-1 : ℤ) ^ ArithmeticFunction.cardFactors r : ℤ) : ℝ) ^ 2 = 1 := by
        push_cast; rw [← pow_mul, mul_comm, pow_mul]; simp
      rw [this, inv_totient_cube r hr0 hsq, ← sum_powerset_prod, mul_comm, sum_mul]
      have hsubP : r.primeFactors ⊆ P := by
        intro p hp
        simp only [hP, mem_filter, mem_Icc]
        have hpr := Nat.prime_of_mem_primeFactors hp
        exact ⟨⟨hpr.one_lt.le, (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans
          hr.2⟩, hpr⟩
      rw [← sum_filter_add_sum_filter_not P.powerset (fun t => t ⊆ r.primeFactors)]
      have hfilt : P.powerset.filter (fun t => t ⊆ r.primeFactors) = r.primeFactors.powerset := by
        ext t; simp only [mem_filter, mem_powerset]
        exact ⟨fun h => h.2, fun h => ⟨h.trans hsubP, h⟩⟩
      rw [hfilt]
      have hz : ∑ t ∈ P.powerset.filter (fun t => ¬ t ⊆ r.primeFactors),
          (if t ⊆ r.primeFactors then ∏ p ∈ t, hfac p else 0) * (1 / (r : ℝ) ^ 3) = 0 :=
        sum_eq_zero fun t ht => by rw [if_neg (mem_filter.1 ht).2, zero_mul]
      rw [hz, add_zero]
      refine le_of_eq (sum_congr rfl fun t ht => ?_)
      rw [if_pos (mem_powerset.1 ht)]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simpa using hnn
  -- Step 2: swap and bound each `t`.
  have step2 : ∀ t ∈ P.powerset, ∑ r ∈ Ioc w R,
      (if t ⊆ r.primeFactors then ∏ p ∈ t, hfac p else 0) * (1 / (r : ℝ) ^ 3) ≤
      (∏ p ∈ t, hfac p) * (2 / (((∏ p ∈ t, p : ℕ) : ℝ) * (w : ℝ) ^ 2)) := by
    intro t ht
    have htP : ∀ p ∈ t, Nat.Prime p := fun p hp =>
      (mem_filter.1 (mem_powerset.1 ht hp)).2
    have hH : 0 ≤ ∏ p ∈ t, hfac p := prod_nonneg fun p hp => hfac_nonneg p (htP p hp).two_le
    have hd : 1 ≤ ∏ p ∈ t, p := by
      rw [Nat.one_le_iff_ne_zero, prod_ne_zero_iff]
      exact fun p hp => (htP p hp).ne_zero
    calc ∑ r ∈ Ioc w R, (if t ⊆ r.primeFactors then ∏ p ∈ t, hfac p else 0) * (1 / (r : ℝ) ^ 3)
        ≤ ∑ r ∈ Ioc w R, (∏ p ∈ t, hfac p) *
            (if (∏ p ∈ t, p) ∣ r then 1 / (r : ℝ) ^ 3 else 0) := by
          refine sum_le_sum fun r hr => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            refine Finset.prod_primes_dvd r (fun p hp => (htP p hp).prime) fun p hp => ?_
            exact Nat.dvd_of_mem_primeFactors (h1 hp)
          · rw [zero_mul]; exact mul_nonneg hH (by positivity)
          · simp
      _ = (∏ p ∈ t, hfac p) * ∑ r ∈ (Ioc w R).filter ((∏ p ∈ t, p) ∣ ·), 1 / (r : ℝ) ^ 3 := by
          rw [← mul_sum, sum_filter]
      _ ≤ (∏ p ∈ t, hfac p) * (2 / (((∏ p ∈ t, p : ℕ) : ℝ) * (w : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mult_sum_le _ w R hd hw) hH
  -- Step 3: assemble.
  have hwpos : (0 : ℝ) < w := by exact_mod_cast hw
  calc ∑ r ∈ Ioc w R, ((ArithmeticFunction.moebius r : ℝ)) ^ 2 / ((Nat.totient r : ℕ) : ℝ) ^ 3
      ≤ ∑ r ∈ Ioc w R, ∑ t ∈ P.powerset,
          (if t ⊆ r.primeFactors then ∏ p ∈ t, hfac p else 0) * (1 / (r : ℝ) ^ 3) :=
        sum_le_sum step1
    _ = ∑ t ∈ P.powerset, ∑ r ∈ Ioc w R,
          (if t ⊆ r.primeFactors then ∏ p ∈ t, hfac p else 0) * (1 / (r : ℝ) ^ 3) := sum_comm
    _ ≤ ∑ t ∈ P.powerset, (∏ p ∈ t, hfac p) * (2 / (((∏ p ∈ t, p : ℕ) : ℝ) * (w : ℝ) ^ 2)) :=
        sum_le_sum step2
    _ = (2 / (w : ℝ) ^ 2) * ∑ t ∈ P.powerset, ∏ p ∈ t, (hfac p / p) := by
        rw [mul_sum]
        refine sum_congr rfl fun t _ => ?_
        rw [prod_div_distrib, Nat.cast_prod]
        have : ∏ p ∈ t, (p : ℝ) ≠ 0 := by
          rw [prod_ne_zero_iff]; intro p hp hp0
          have : t ⊆ P := mem_powerset.1 ‹_›
          have := (mem_filter.1 (this hp)).2.ne_zero
          exact this (by exact_mod_cast hp0)
        field_simp
    _ = (2 / (w : ℝ) ^ 2) * ∏ p ∈ P, (hfac p / p + 1) := by rw [sum_powerset_prod]
    _ ≤ (2 / (w : ℝ) ^ 2) * Real.exp 14 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hP2 : ∀ p ∈ P, 2 ≤ p := fun p hp => (mem_filter.1 hp).2.two_le
        calc ∏ p ∈ P, (hfac p / p + 1) ≤ ∏ p ∈ P, Real.exp (hfac p / p) :=
              prod_le_prod₀ (fun p hp => by
                have := hfac_nonneg p (hP2 p hp); positivity)
                fun p _ => by linarith [Real.add_one_le_exp (hfac p / p)]
          _ = Real.exp (∑ p ∈ P, hfac p / p) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp 14 := by
              rw [Real.exp_le_exp]
              calc ∑ p ∈ P, hfac p / p ≤ ∑ p ∈ P, 14 / (p : ℝ) ^ 2 :=
                    sum_le_sum fun p hp => hfac_le p (hP2 p hp)
                _ ≤ ∑ n ∈ Icc 2 R, 14 / (n : ℝ) ^ 2 := by
                    refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
                      fun _ _ _ => by positivity
                    simp only [mem_Icc]
                    exact ⟨hP2 p hp, (mem_Icc.1 (mem_filter.1 hp).1).2⟩
                _ = 14 * ∑ n ∈ Icc 2 R, 1 / (n : ℝ) ^ 2 := by
                    rw [mul_sum]; refine sum_congr rfl fun n _ => ?_; ring
                _ ≤ 14 * 1 := by linarith [sum_inv_sq_le_one R]
                _ = 14 := by ring
    _ = 2 * Real.exp 14 / (w : ℝ) ^ 2 := by ring

/-- `μ(r)²/φ(r)³` as a real sequence. -/
noncomputable def muphi3 (r : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius r : ℝ)) ^ 2 / ((Nat.totient r : ℕ) : ℝ) ^ 3

theorem muphi3_nonneg (r : ℕ) : 0 ≤ muphi3 r := by unfold muphi3; positivity

theorem muphi3_le_one (r : ℕ) : muphi3 r ≤ 1 := by
  unfold muphi3
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have h1 : ((ArithmeticFunction.moebius r : ℝ)) ^ 2 ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := r)
      have h : |((ArithmeticFunction.moebius r : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast this
      nlinarith [abs_nonneg ((ArithmeticFunction.moebius r : ℤ) : ℝ), sq_abs
        ((ArithmeticFunction.moebius r : ℤ) : ℝ)]
    have h2 : (1 : ℝ) ≤ ((Nat.totient r : ℕ) : ℝ) ^ 3 := by
      have : 1 ≤ Nat.totient r := Nat.totient_pos.2 hr
      exact one_le_pow₀ (by exact_mod_cast this)
    rw [div_le_one (by linarith)]; linarith

/-- The series `∑_r μ(r)²/φ(r)³` converges. -/
theorem muphi3_summable : Summable muphi3 := by
  refine summable_of_sum_range_le (c := 2 + 2 * Real.exp 14) muphi3_nonneg fun n => ?_
  have hsub : range n ⊆ insert 0 (insert 1 (Ioc 1 n)) := by
    intro r hr; simp only [mem_range] at hr; simp only [mem_insert, mem_Ioc]; omega
  calc ∑ r ∈ range n, muphi3 r ≤ ∑ r ∈ insert 0 (insert 1 (Ioc 1 n)), muphi3 r :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => muphi3_nonneg _
    _ = muphi3 0 + (muphi3 1 + ∑ r ∈ Ioc 1 n, muphi3 r) := by
        rw [sum_insert (by simp), sum_insert (by simp)]
    _ ≤ 1 + (1 + 2 * Real.exp 14 / ((1 : ℕ) : ℝ) ^ 2) := by
        gcongr
        · exact muphi3_le_one 0
        · exact muphi3_le_one 1
        · exact mu2_phi3_tail 1 n le_rfl
    _ = 2 + 2 * Real.exp 14 := by norm_num; ring

/-- **The tail bound as a series** (v3 line 374): `∑_{r>w} μ(r)²/φ(r)³ ≤ 2e^{14}/w²`. -/
theorem mu2_phi3_tsum_tail (w : ℕ) (hw : 1 ≤ w) :
    ∑' r : ℕ, (if w < r then muphi3 r else 0) ≤ 2 * Real.exp 14 / (w : ℝ) ^ 2 := by
  refine Real.tsum_le_of_sum_range_le (fun r => by split_ifs <;> simp [muphi3_nonneg]) fun n => ?_
  rw [← sum_filter]
  calc ∑ r ∈ (range n).filter (fun r => w < r), muphi3 r ≤ ∑ r ∈ Ioc w n, muphi3 r := by
        refine sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun _ _ _ => muphi3_nonneg _
        simp only [mem_filter, mem_range] at hr; simp only [mem_Ioc]; omega
    _ ≤ 2 * Real.exp 14 / (w : ℝ) ^ 2 := mu2_phi3_tail w n hw

/-- The middle step of the display (v3 lines 372–374): restricting to `(r, W) = 1` and the
identity `φ(r) · μ(r)²/φ(r)⁴ = μ(r)²/φ(r)³` (`r ≥ 1`):
`∑_{w<r≤R, (r,W)=1} φ(r) μ(r)²/φ(r)⁴ ≤ ∑_{w<r≤R} μ(r)²/φ(r)³ ≤ 2e^{14}/w²`. -/
theorem coprime_tail_le (w R W : ℕ) (hw : 1 ≤ w) :
    ∑ r ∈ (Ioc w R).filter (fun r => Nat.Coprime r W),
        ((Nat.totient r : ℕ) : ℝ) * (((ArithmeticFunction.moebius r : ℝ)) ^ 2 /
          ((Nat.totient r : ℕ) : ℝ) ^ 4) ≤ 2 * Real.exp 14 / (w : ℝ) ^ 2 := by
  calc ∑ r ∈ (Ioc w R).filter (fun r => Nat.Coprime r W),
        ((Nat.totient r : ℕ) : ℝ) * (((ArithmeticFunction.moebius r : ℝ)) ^ 2 /
          ((Nat.totient r : ℕ) : ℝ) ^ 4)
      = ∑ r ∈ (Ioc w R).filter (fun r => Nat.Coprime r W), muphi3 r := by
        refine sum_congr rfl fun r hr => ?_
        have hr1 : 0 < r := by simp only [mem_filter, mem_Ioc] at hr; omega
        have : ((Nat.totient r : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.totient_pos.2 hr1).ne'
        unfold muphi3; field_simp
    _ ≤ ∑ r ∈ Ioc w R, muphi3 r :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => muphi3_nonneg _
    _ ≤ 2 * Real.exp 14 / (w : ℝ) ^ 2 := mu2_phi3_tail w R hw

/-- **Cauchy–Schwarz for a translation** (v3 lines 369–371): for any real `g` with `∑ g² < ∞`
on any type and any bijection `τ` (e.g. `x ↦ x - a'/q_⊥` on `ℚ/ℤ`),
`∑_x g(x) g(τ x)` converges and is `≤ ∑_x g(x)²`. -/
theorem tsum_mul_shift_le {α : Type*} (g : α → ℝ) (τ : α ≃ α)
    (hg : Summable fun x => g x ^ 2) :
    Summable (fun x => g x * g (τ x)) ∧ ∑' x, g x * g (τ x) ≤ ∑' x, g x ^ 2 := by
  have hgτ : Summable fun x => g (τ x) ^ 2 :=
    (Equiv.summable_iff τ (f := fun x => g x ^ 2)).2 hg
  have hb : ∀ x, g x * g (τ x) ≤ (g x ^ 2 + g (τ x) ^ 2) / 2 := fun x => by
    nlinarith [sq_nonneg (g x - g (τ x))]
  have hsum : Summable fun x => (g x ^ 2 + g (τ x) ^ 2) / 2 := (hg.add hgτ).div_const 2
  have hs : Summable (fun x => g x * g (τ x)) := by
    refine Summable.of_norm_bounded hsum fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|g x| - |g (τ x)|), sq_abs (g x), sq_abs (g (τ x))]
  refine ⟨hs, ?_⟩
  calc ∑' x, g x * g (τ x) ≤ ∑' x, (g x ^ 2 + g (τ x) ^ 2) / 2 :=
        Summable.tsum_le_tsum hb hs hsum
    _ = (∑' x, g x ^ 2 + ∑' x, g (τ x) ^ 2) / 2 := by
        rw [tsum_div_const, Summable.tsum_add hg hgτ]
    _ = ∑' x, g x ^ 2 := by
        rw [Equiv.tsum_eq τ (fun x => g x ^ 2)]; ring

end H4P.HL

#print axioms H4P.HL.mu2_phi3_tail
#print axioms H4P.HL.muphi3_summable
#print axioms H4P.HL.mu2_phi3_tsum_tail
#print axioms H4P.HL.coprime_tail_le
#print axioms H4P.HL.tsum_mul_shift_le
