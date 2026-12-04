import Mathlib

/-!
# D13 Elementary, Carry-Truncation, CRT, Divisor, and Parseval Lemmas

Self-contained formalization of the elementary arithmetic, carry-truncation,
composite-base CRT unit-lift, divisor-tail, and `Q'`-Parseval lemmas from
D13 (`multibase_level_bv_and_chen.tex`), valid for all composite bases `g ≥ 2`
and moduli `B ≥ 1`.

Paper label mapping:
- `lem_gcd_q2_r`: `lem:gcd_q2_r` (GCD-square divisor average)
- `carry_tail_single_base`, `lem_carry_tail_full_range`: `lem:carry_tail_full_range`
- `composite_unit_lift`: composite-base CRT unit lift used in `thm:halfscale_jstar` and `prop:hybrid_m10_type2`
- `divisor_count_pow`, `divisor_tail_bound`, `card_gcd_eq_le`, `totient_div_le`:
  divisor-count, `τ(B)` divisor-tail, and unit-orbit multiplicity lemmas
- `lem_qprime_parseval_a`, `lem_qprime_parseval_a_two`, `lem_qprime_parseval_b`: `lem:qprime_parseval`
-/

namespace DigitSums.D13Elementary

open scoped BigOperators Classical

/-- Complex additive character `e(x) = exp(2π i x)`. -/
noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_neg (x : ℝ) : e (-x) = star (e x) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

lemma e_int (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  have h : 2 * Real.pi * Complex.I * ((n : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma e_zmod_add {L : ℕ} (hL : 0 < L) (a b : ZMod L) :
    e (((a + b).val : ℝ) / L) = e ((a.val : ℝ) / L) * e ((b.val : ℝ) / L) := by
  haveI : NeZero L := ⟨hL.ne'⟩
  set k : ℕ := (a.val + b.val) / L
  have hval : ((a + b).val : ℤ) = (a.val : ℤ) + (b.val : ℤ) - (L : ℤ) * (k : ℤ) := by
    rw [ZMod.val_add]
    have hdiv : L * k + (a.val + b.val) % L = a.val + b.val := Nat.div_add_mod (a.val + b.val) L
    omega
  have hLne : (L : ℝ) ≠ 0 := by positivity
  have hreal : (((a + b).val : ℝ) / L) = (a.val : ℝ) / L + (b.val : ℝ) / L + ((- (k : ℤ) : ℤ) : ℝ) := by
    have h1 : (((a + b).val : ℝ)) = (a.val : ℝ) + (b.val : ℝ) - (L : ℝ) * (k : ℝ) := by
      exact_mod_cast hval
    rw [h1, Int.cast_neg, Int.cast_natCast]
    field_simp [hLne]; ring
  rw [hreal, e_add, e_add, e_int, mul_one]

lemma e_zmod_nat {L : ℕ} (hL : 0 < L) (n : ℕ) :
    e ((((n : ZMod L).val : ℝ)) / L) = e ((n : ℝ) / L) := by
  haveI : NeZero L := ⟨hL.ne'⟩
  set k : ℕ := n / L
  have hval : ((n : ZMod L).val : ℤ) = (n : ℤ) - (L : ℤ) * (k : ℤ) := by
    rw [ZMod.val_natCast]
    have hdiv : L * k + n % L = n := Nat.div_add_mod n L
    omega
  have hLne : (L : ℝ) ≠ 0 := by positivity
  have hreal : (((n : ZMod L).val : ℝ) / L) = (n : ℝ) / L + ((- (k : ℤ) : ℤ) : ℝ) := by
    have h1 : (((n : ZMod L).val : ℝ)) = (n : ℝ) - (L : ℝ) * (k : ℝ) := by
      exact_mod_cast hval
    rw [h1, Int.cast_neg, Int.cast_natCast]
    field_simp [hLne]; ring
  rw [hreal, e_add, e_int, mul_one]

lemma e_zmod_mul {L : ℕ} (hL : 0 < L) (a : ZMod L) (k : ℕ) :
    e ((((a * (k : ZMod L)).val : ℝ)) / L) = e ((a.val * k : ℝ) / L) := by
  haveI : NeZero L := ⟨hL.ne'⟩
  have h1 : a * (k : ZMod L) = ((a.val * k : ℕ) : ZMod L) := by
    simp [ZMod.natCast_zmod_val]
  rw [h1, e_zmod_nat hL (a.val * k)]
  push_cast
  rfl

lemma sum_e_zmod {L : ℕ} (hL : 0 < L) (a : ZMod L) :
    ∑ k ∈ Finset.range L, e ((a.val * k : ℝ) / L) = if a = 0 then (L : ℂ) else 0 := by
  haveI : NeZero L := ⟨hL.ne'⟩
  split_ifs with ha
  · subst ha
    simp [e]
  · have hpow : ∀ k : ℕ, e ((a.val * k : ℝ) / L) = (e ((a.val : ℝ) / L)) ^ k := by
      intro k
      induction k with
      | zero => simp [e]
      | succ k ih =>
        rw [pow_succ, ← ih, ← e_add]
        congr 1
        push_cast
        ring
    simp_rw [hpow]
    have hne : e ((a.val : ℝ) / L) ≠ 1 := by
      intro heq
      unfold e at heq
      rw [Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨n, hn⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hreal_eq : ((a.val : ℝ) / L : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc 2 * Real.pi * Complex.I * ((a.val : ℝ) / L : ℂ)
            = (n : ℂ) * (2 * Real.pi * Complex.I) := by
              convert hn using 1; push_cast; ring
          _ = 2 * Real.pi * Complex.I * (n : ℂ) := by ring
      have hreal : (a.val : ℝ) / L = (n : ℝ) := by exact_mod_cast hreal_eq
      have hLpos : (0 : ℝ) < L := by positivity
      have ha_lt : (a.val : ℝ) < L := by exact_mod_cast a.val_lt
      have ha_pos : (0 : ℝ) < a.val := by
        have : a.val ≠ 0 := by
          intro h0
          apply ha
          exact (ZMod.val_eq_zero a).mp h0
        positivity
      have h0 : (0 : ℝ) < (n : ℝ) := by rw [← hreal]; positivity
      have h1 : (n : ℝ) < 1 := by rw [← hreal]; exact (div_lt_one hLpos).mpr ha_lt
      have hn0 : 0 < n := by exact_mod_cast h0
      have hn1 : n < 1 := by exact_mod_cast h1
      omega
    rw [geom_sum_eq hne]
    have hLpow : (e ((a.val : ℝ) / L)) ^ L = 1 := by
      rw [← hpow L]
      have hLne : (L : ℝ) ≠ 0 := by positivity
      have harg : (a.val * (L : ℝ)) / (L : ℝ) = (a.val : ℤ) := by
        push_cast; field_simp [hLne]
      rw [harg, e_int]
    rw [hLpow, sub_self, zero_div]

/-! ### 1. GCD-square divisor average (`lem:gcd_q2_r`) -/

/-- Square-root-ceiling radical `rad₂(d) = ∏ p^{⌈v_p(d)/2⌉}`. -/
def rad2 (d : ℕ) : ℕ :=
  d.factorization.prod fun p e => p ^ ((e + 1) / 2)

lemma rad2_pos (d : ℕ) : 0 < rad2 d := by
  unfold rad2
  rw [Finsupp.prod]
  apply Finset.prod_pos
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  exact pow_pos hp_prime.pos _

lemma dvd_rad2_sq {d : ℕ} (hd : 0 < d) : d ∣ (rad2 d) ^ 2 := by
  have hd0 : d ≠ 0 := hd.ne'
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
  unfold rad2
  rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  rw [← pow_mul]
  apply Nat.pow_dvd_pow
  omega

lemma rad2_dvd_of_dvd_sq {d q : ℕ} (hd : 0 < d) (hdvd : d ∣ q ^ 2) : rad2 d ∣ q := by
  by_cases hq : q = 0
  · subst hq; exact dvd_zero _
  unfold rad2
  rw [Finsupp.prod]
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      (∀ p ∈ s, p ^ ((d.factorization p + 1) / 2) ∣ q) →
      (∏ p ∈ s, p ^ ((d.factorization p + 1) / 2)) ∣ q := by
    intro s
    induction s using Finset.induction_on with
    | empty => intros; simp
    | insert a s ha ih =>
      intro hpr hdvd_s
      rw [Finset.prod_insert ha]
      have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
      have hcop : Nat.Coprime (a ^ ((d.factorization a + 1) / 2))
          (∏ p ∈ s, p ^ ((d.factorization p + 1) / 2)) := by
        apply Nat.Coprime.prod_right
        intro p hp
        have hp_pr : p.Prime := hpr p (Finset.mem_insert_of_mem hp)
        have hne : a ≠ p := fun h => ha (h ▸ hp)
        exact (ha_pr.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq ha_pr hp_pr).mp h))).pow _ _
      exact hcop.mul_dvd_of_dvd_of_dvd (hdvd_s a (Finset.mem_insert_self a s))
        (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
            (fun p hp => hdvd_s p (Finset.mem_insert_of_mem hp)))
  apply haux
  · intro p hp; exact Nat.prime_of_mem_primeFactors (by simpa using hp)
  · intro p _
    have hd_le : d.factorization p ≤ (q ^ 2).factorization p :=
      Nat.factorization_le_iff_dvd hd.ne' (pow_ne_zero 2 hq) |>.mpr hdvd p
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hd_le
    have hle : (d.factorization p + 1) / 2 ≤ q.factorization p := by omega
    exact (Nat.pow_dvd_pow p hle).trans (Nat.ordProj_dvd q p)

lemma card_multiples_Ioc_le (R m : ℕ) (hm : 0 < m) :
    ((Finset.Ioc R (2 * R)).filter (fun q => m ∣ q)).card ≤ 2 * R / m := by
  have hinj : Set.InjOn (fun q => q / m) ((Finset.Ioc R (2 * R)).filter (fun q => m ∣ q) : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    have h1 : m * (a / m) = a := Nat.mul_div_cancel' ha.2
    have h2 : m * (b / m) = b := Nat.mul_div_cancel' hb.2
    rw [← h1, ← h2, hab]
  have hmaps : Set.MapsTo (fun q => q / m)
      ((Finset.Ioc R (2 * R)).filter (fun q => m ∣ q) : Set ℕ)
      (Finset.Icc 1 (2 * R / m) : Set ℕ) := by
    intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
    refine ⟨?_, Nat.div_le_div_right hq.1.2⟩
    rcases hq.2 with ⟨k, rfl⟩
    have hk : 0 < k := by
      by_contra h0
      push_neg at h0
      have : k = 0 := by omega
      subst this
      omega
    rw [Nat.mul_div_cancel_left k hm]
    exact hk
  calc ((Finset.Ioc R (2 * R)).filter (fun q => m ∣ q)).card
      ≤ (Finset.Icc 1 (2 * R / m)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = 2 * R / m := by simp

/-- **D13 Lemma `lem:gcd_q2_r`**: For all `R, r ≥ 1`,
`∑_{R < q ≤ 2R} gcd(q^2, r) / r ≤ 3 R τ(r) / √r`. -/
theorem lem_gcd_q2_r (R r : ℕ) (hr : 1 ≤ r) :
    ∑ q ∈ Finset.Ioc R (2 * R), ((Nat.gcd (q ^ 2) r : ℝ) / (r : ℝ)) ≤
      3 * (R : ℝ) * (r.divisors.card : ℝ) / Real.sqrt (r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
  have hstep1 : ∑ q ∈ Finset.Ioc R (2 * R), (Nat.gcd (q ^ 2) r : ℝ) ≤
      ∑ d ∈ r.divisors, (d : ℝ) * (((Finset.Ioc R (2 * R)).filter (fun q => d ∣ q ^ 2)).card : ℝ) := by
    calc ∑ q ∈ Finset.Ioc R (2 * R), (Nat.gcd (q ^ 2) r : ℝ)
        ≤ ∑ q ∈ Finset.Ioc R (2 * R), ∑ d ∈ r.divisors.filter (fun d => d ∣ q ^ 2), (d : ℝ) := by
          apply Finset.sum_le_sum
          intro q _
          have hmem : Nat.gcd (q ^ 2) r ∈ r.divisors.filter (fun d => d ∣ q ^ 2) := by
            rw [Finset.mem_filter, Nat.mem_divisors]
            exact ⟨⟨Nat.gcd_dvd_right _ _, by omega⟩, Nat.gcd_dvd_left _ _⟩
          exact Finset.single_le_sum (f := fun d : ℕ => (d : ℝ)) (fun _ _ => by positivity) hmem
      _ = ∑ q ∈ Finset.Ioc R (2 * R), ∑ d ∈ r.divisors, if d ∣ q ^ 2 then (d : ℝ) else 0 := by
          congr 1; ext q; rw [Finset.sum_filter]
      _ = ∑ d ∈ r.divisors, ∑ q ∈ Finset.Ioc R (2 * R), if d ∣ q ^ 2 then (d : ℝ) else 0 :=
          Finset.sum_comm
      _ = ∑ d ∈ r.divisors, (d : ℝ) * (((Finset.Ioc R (2 * R)).filter (fun q => d ∣ q ^ 2)).card : ℝ) := by
          congr 1; ext d
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hstep2 : ∑ d ∈ r.divisors, (d : ℝ) * (((Finset.Ioc R (2 * R)).filter (fun q => d ∣ q ^ 2)).card : ℝ) ≤
      2 * (R : ℝ) * (r.divisors.card : ℝ) * Real.sqrt (r : ℝ) := by
    calc ∑ d ∈ r.divisors, (d : ℝ) * (((Finset.Ioc R (2 * R)).filter (fun q => d ∣ q ^ 2)).card : ℝ)
        ≤ ∑ d ∈ r.divisors, (2 * (R : ℝ) * Real.sqrt (r : ℝ)) := by
          apply Finset.sum_le_sum
          intro d hd
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
          have hd_le_r : d ≤ r := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
          have hrad_pos : 0 < rad2 d := rad2_pos d
          have hsub : (Finset.Ioc R (2 * R)).filter (fun q => d ∣ q ^ 2) ⊆
              (Finset.Ioc R (2 * R)).filter (fun q => rad2 d ∣ q) := by
            intro q hq
            simp only [Finset.mem_filter] at hq ⊢
            exact ⟨hq.1, rad2_dvd_of_dvd_sq hd_pos hq.2⟩
          have hcard : (((Finset.Ioc R (2 * R)).filter (fun q => d ∣ q ^ 2)).card : ℝ) ≤
              (2 * (R : ℝ)) / (rad2 d : ℝ) := by
            have hc1 : ((Finset.Ioc R (2 * R)).filter (fun q => d ∣ q ^ 2)).card ≤ 2 * R / rad2 d :=
              (Finset.card_le_card hsub).trans (card_multiples_Ioc_le R (rad2 d) hrad_pos)
            calc (((Finset.Ioc R (2 * R)).filter (fun q => d ∣ q ^ 2)).card : ℝ)
                ≤ ((2 * R / rad2 d : ℕ) : ℝ) := by exact_mod_cast hc1
              _ ≤ (2 * (R : ℝ)) / (rad2 d : ℝ) := by
                  have hmul : (2 * R / rad2 d) * rad2 d ≤ 2 * R := Nat.div_mul_le_self _ _
                  have hmul' : ((2 * R / rad2 d : ℕ) : ℝ) * (rad2 d : ℝ) ≤ 2 * (R : ℝ) := by
                    exact_mod_cast hmul
                  exact (le_div_iff₀ (by positivity)).mpr hmul'
          have hsqrt_le : Real.sqrt (d : ℝ) ≤ (rad2 d : ℝ) := by
            have hle : d ≤ (rad2 d) ^ 2 := Nat.le_of_dvd (pow_pos hrad_pos 2) (dvd_rad2_sq hd_pos)
            have hle' : (d : ℝ) ≤ (rad2 d : ℝ) ^ 2 := by exact_mod_cast hle
            calc Real.sqrt (d : ℝ) ≤ Real.sqrt ((rad2 d : ℝ) ^ 2) := Real.sqrt_le_sqrt hle'
              _ = (rad2 d : ℝ) := Real.sqrt_sq (by positivity)
          have hd_div : (d : ℝ) / (rad2 d : ℝ) ≤ Real.sqrt (r : ℝ) := by
            have h1 : (d : ℝ) / (rad2 d : ℝ) ≤ Real.sqrt (d : ℝ) := by
              rw [div_le_iff₀ (by positivity)]
              calc (d : ℝ) = Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) := (Real.mul_self_sqrt (by positivity)).symm
                _ ≤ Real.sqrt (d : ℝ) * (rad2 d : ℝ) :=
                    mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
            exact h1.trans (Real.sqrt_le_sqrt (by exact_mod_cast hd_le_r))
          calc (d : ℝ) * (((Finset.Ioc R (2 * R)).filter (fun q => d ∣ q ^ 2)).card : ℝ)
              ≤ (d : ℝ) * ((2 * (R : ℝ)) / (rad2 d : ℝ)) :=
                mul_le_mul_of_nonneg_left hcard (by positivity)
            _ = 2 * (R : ℝ) * ((d : ℝ) / (rad2 d : ℝ)) := by ring
            _ ≤ 2 * (R : ℝ) * Real.sqrt (r : ℝ) :=
                mul_le_mul_of_nonneg_left hd_div (by positivity)
      _ = 2 * (R : ℝ) * (r.divisors.card : ℝ) * Real.sqrt (r : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc ∑ q ∈ Finset.Ioc R (2 * R), ((Nat.gcd (q ^ 2) r : ℝ) / (r : ℝ))
      = (∑ q ∈ Finset.Ioc R (2 * R), (Nat.gcd (q ^ 2) r : ℝ)) / (r : ℝ) := by
        rw [Finset.sum_div]
    _ ≤ (2 * (R : ℝ) * (r.divisors.card : ℝ) * Real.sqrt (r : ℝ)) / (r : ℝ) := by
        apply div_le_div_of_nonneg_right (hstep1.trans hstep2) (by positivity)
    _ = 2 * (R : ℝ) * (r.divisors.card : ℝ) / Real.sqrt (r : ℝ) := by
        have h1 : (2 * (R : ℝ) * (r.divisors.card : ℝ) * Real.sqrt (r : ℝ)) / (r : ℝ) =
            (2 * (R : ℝ) * (r.divisors.card : ℝ) * Real.sqrt (r : ℝ)) / (Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ)) := by
          rw [Real.mul_self_sqrt (by positivity)]
        rw [h1, mul_div_mul_right _ _ hsqrt_pos.ne']
    _ ≤ 3 * (R : ℝ) * (r.divisors.card : ℝ) / Real.sqrt (r : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hnn : 0 ≤ (R : ℝ) * (r.divisors.card : ℝ) := by positivity
        linarith

/-! ### 2. Full-range carry-truncation bound (`lem:carry_tail_full_range`) -/

/-- Single-base carry count on one complete period `[t * P, (t + 1) * P)` where `P = M / gcd(d, M)`. -/
lemma carry_tail_one_period (M d h t : ℕ) (a0 : ℤ) (hM : 2 ≤ M) (hd : 1 ≤ d) :
    let e_gcd := Nat.gcd d M
    let P := M / e_gcd
    ((Finset.Ico (t * P) ((t + 1) * P)).filter
      (fun k : ℕ => (M : ℤ) - (d * h : ℤ) ≤ (a0 + (d : ℤ) * (k : ℤ)) % (M : ℤ))).card ≤
      d * h / e_gcd + 1 := by
  intro e_gcd P
  have he_pos : 0 < e_gcd := Nat.gcd_pos_of_pos_left M (by omega)
  have he_dvd_M : e_gcd ∣ M := Nat.gcd_dvd_right d M
  have he_dvd_d : e_gcd ∣ d := Nat.gcd_dvd_left d M
  have hP_pos : 0 < P := Nat.div_pos (Nat.le_of_dvd (by omega) he_dvd_M) he_pos
  have hM_eq : P * e_gcd = M := Nat.div_mul_cancel he_dvd_M
  by_cases hbig : M ≤ d * h
  · have hcard : ((Finset.Ico (t * P) ((t + 1) * P)).filter
        (fun k : ℕ => (M : ℤ) - (d * h : ℤ) ≤ (a0 + (d : ℤ) * (k : ℤ)) % (M : ℤ))).card ≤ P := by
      calc _ ≤ (Finset.Ico (t * P) ((t + 1) * P)).card := Finset.card_filter_le _ _
        _ = P := by rw [Nat.card_Ico, Nat.add_mul, one_mul]; omega
    have hP_le : P ≤ d * h / e_gcd := by
      have : P * e_gcd ≤ d * h := by omega
      exact (Nat.le_div_iff_mul_le he_pos).mpr this
    omega
  · push Not at hbig
    let f : ℕ → ℕ := fun k => (((a0 + (d : ℤ) * (k : ℤ)) % (M : ℤ)).toNat - (M - d * h)) / e_gcd
    have hmaps : Set.MapsTo f
        ((Finset.Ico (t * P) ((t + 1) * P)).filter
          (fun k : ℕ => (M : ℤ) - (d * h : ℤ) ≤ (a0 + (d : ℤ) * (k : ℤ)) % (M : ℤ)) : Set ℕ)
        (Finset.range (d * h / e_gcd + 1) : Set ℕ) := by
      intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk ⊢
      have hlt : (a0 + (d : ℤ) * (k : ℤ)) % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hnn : 0 ≤ (a0 + (d : ℤ) * (k : ℤ)) % (M : ℤ) := Int.emod_nonneg _ (by omega)
      have htoNat_lt : ((a0 + (d : ℤ) * (k : ℤ)) % (M : ℤ)).toNat < M := by omega
      have hdiff : ((a0 + (d : ℤ) * (k : ℤ)) % (M : ℤ)).toNat - (M - d * h) ≤ d * h := by omega
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hdiff)
    have hinj : Set.InjOn f
        ((Finset.Ico (t * P) ((t + 1) * P)).filter
          (fun k : ℕ => (M : ℤ) - (d * h : ℤ) ≤ (a0 + (d : ℤ) * (k : ℤ)) % (M : ℤ)) : Set ℕ) := by
      intro k1 hk1 k2 hk2 hfeq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hk1 hk2
      set v1 := ((a0 + (d : ℤ) * (k1 : ℤ)) % (M : ℤ)).toNat
      set v2 := ((a0 + (d : ℤ) * (k2 : ℤ)) % (M : ℤ)).toNat
      have hv1_ge : M - d * h ≤ v1 := by omega
      have hv2_ge : M - d * h ≤ v2 := by omega
      have hv1_cast : (v1 : ℤ) = (a0 + (d : ℤ) * (k1 : ℤ)) % (M : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have hv2_cast : (v2 : ℤ) = (a0 + (d : ℤ) * (k2 : ℤ)) % (M : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have hv_mod : (v1 : ℤ) % (e_gcd : ℤ) = (v2 : ℤ) % (e_gcd : ℤ) := by
        have he_dvd_M' : (e_gcd : ℤ) ∣ (M : ℤ) := Int.natCast_dvd_natCast.mpr he_dvd_M
        have he_dvd_d' : (e_gcd : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr he_dvd_d
        rw [hv1_cast, hv2_cast, Int.emod_emod_of_dvd _ he_dvd_M', Int.emod_emod_of_dvd _ he_dvd_M']
        have hsub : (a0 + (d : ℤ) * (k1 : ℤ)) - (a0 + (d : ℤ) * (k2 : ℤ)) =
            (d : ℤ) * ((k1 : ℤ) - (k2 : ℤ)) := by ring
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
          (Int.emod_eq_zero_of_dvd (by rw [hsub]; exact dvd_mul_of_dvd_left he_dvd_d' _))
      have hv_nat_mod : v1 % e_gcd = v2 % e_gcd := by
        have : ((v1 % e_gcd : ℕ) : ℤ) = ((v2 % e_gcd : ℕ) : ℤ) := by
          simpa [Int.natCast_emod] using hv_mod
        exact_mod_cast this
      -- Same quotient of (v - (M - d*h)) / e_gcd and same v % e_gcd implies v1 = v2
      have hv_eq : v1 = v2 := by
        have hq : (v1 - (M - d * h)) / e_gcd = (v2 - (M - d * h)) / e_gcd := hfeq
        have h1 : (v1 - (M - d * h)) % e_gcd = (v2 - (M - d * h)) % e_gcd := by
          haveI : NeZero e_gcd := ⟨he_pos.ne'⟩
          have hz : ((v1 - (M - d * h) : ℕ) : ZMod e_gcd) = ((v2 - (M - d * h) : ℕ) : ZMod e_gcd) := by
            have hvz : (v1 : ZMod e_gcd) = (v2 : ZMod e_gcd) :=
              (ZMod.natCast_eq_natCast_iff v1 v2 e_gcd).mpr hv_nat_mod
            have h1z : ((v1 - (M - d * h) : ℕ) : ZMod e_gcd) + ((M - d * h : ℕ) : ZMod e_gcd) = (v1 : ZMod e_gcd) := by
              rw [← Nat.cast_add, Nat.sub_add_cancel hv1_ge]
            have h2z : ((v2 - (M - d * h) : ℕ) : ZMod e_gcd) + ((M - d * h : ℕ) : ZMod e_gcd) = (v2 : ZMod e_gcd) := by
              rw [← Nat.cast_add, Nat.sub_add_cancel hv2_ge]
            linear_combination h1z - h2z + hvz
          exact (ZMod.natCast_eq_natCast_iff _ _ e_gcd).mp hz
        have hu1 := Nat.div_add_mod (v1 - (M - d * h)) e_gcd
        have hu2 := Nat.div_add_mod (v2 - (M - d * h)) e_gcd
        rw [hq, h1] at hu1
        omega
      -- v1 = v2 means M ∣ d * (k1 - k2), so P ∣ (k1 - k2)
      have hMdvd : (M : ℤ) ∣ (d : ℤ) * ((k1 : ℤ) - (k2 : ℤ)) := by
        have hmod : (a0 + (d : ℤ) * (k1 : ℤ)) % (M : ℤ) = (a0 + (d : ℤ) * (k2 : ℤ)) % (M : ℤ) := by
          rw [← hv1_cast, ← hv2_cast, hv_eq]
        have hsub : (a0 + (d : ℤ) * (k1 : ℤ)) - (a0 + (d : ℤ) * (k2 : ℤ)) =
            (d : ℤ) * ((k1 : ℤ) - (k2 : ℤ)) := by ring
        rw [← hsub]
        exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
      have hPdvd : (P : ℤ) ∣ ((k1 : ℤ) - (k2 : ℤ)) := by
        have hcop : Nat.Coprime (d / e_gcd) P := Nat.coprime_div_gcd_div_gcd he_pos
        have hcop' : IsCoprime ((d / e_gcd : ℕ) : ℤ) (P : ℤ) := by
          exact_mod_cast hcop.isCoprime
        have hMul : (P : ℤ) * (e_gcd : ℤ) ∣ ((d / e_gcd : ℕ) : ℤ) * (e_gcd : ℤ) * ((k1 : ℤ) - (k2 : ℤ)) := by
          have h1 : (P : ℤ) * (e_gcd : ℤ) = (M : ℤ) := by exact_mod_cast hM_eq
          have h2 : ((d / e_gcd : ℕ) : ℤ) * (e_gcd : ℤ) = (d : ℤ) := by
            exact_mod_cast Nat.div_mul_cancel he_dvd_d
          rw [h1, h2]
          exact hMdvd
        have hPdvd_mul : (P : ℤ) ∣ ((d / e_gcd : ℕ) : ℤ) * ((k1 : ℤ) - (k2 : ℤ)) := by
          have he_ne : (e_gcd : ℤ) ≠ 0 := by positivity
          rcases hMul with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          apply mul_right_cancel₀ he_ne
          linarith
        exact hcop'.symm.dvd_of_dvd_mul_left hPdvd_mul
      rcases hPdvd with ⟨c, hc⟩
      have hk1_lt : k1 < t * P + P := by simpa [Nat.add_mul, one_mul] using hk1.1.2
      have hk2_lt : k2 < t * P + P := by simpa [Nat.add_mul, one_mul] using hk2.1.2
      have hk1_ge : t * P ≤ k1 := hk1.1.1
      have hk2_ge : t * P ≤ k2 := hk2.1.1
      have hbound1 : -((P : ℤ)) < (k1 : ℤ) - (k2 : ℤ) := by omega
      have hbound2 : (k1 : ℤ) - (k2 : ℤ) < (P : ℤ) := by omega
      have hc0 : c = 0 := by nlinarith
      have hdiff0 : (k1 : ℤ) - (k2 : ℤ) = 0 := by rw [hc, hc0, mul_zero]
      omega
    calc ((Finset.Ico (t * P) ((t + 1) * P)).filter
          (fun k : ℕ => (M : ℤ) - (d * h : ℤ) ≤ (a0 + (d : ℤ) * (k : ℤ)) % (M : ℤ))).card
        ≤ (Finset.range (d * h / e_gcd + 1)).card := Finset.card_le_card_of_injOn f hmaps hinj
      _ = d * h / e_gcd + 1 := Finset.card_range _

/-- Single-base carry count over `[0, K0)`. -/
theorem carry_tail_single_base (M K0 d H h : ℕ) (a0 : ℤ)
    (hM : 2 ≤ M) (hd : 1 ≤ d) (hH : 1 ≤ H) (hh : h < H) :
    (((Finset.range K0).filter
      (fun k : ℕ => (M : ℤ) - (d * h : ℤ) ≤ (a0 + (d : ℤ) * (k : ℤ)) % (M : ℤ))).card : ℝ) ≤
      (K0 : ℝ) * (2 * (d : ℝ) * (H : ℝ) / (M : ℝ)) + (M : ℝ) := by
  set e_gcd := Nat.gcd d M
  set P := M / e_gcd
  set q0 := K0 / P
  have he_pos : 0 < e_gcd := Nat.gcd_pos_of_pos_left M (by omega)
  have he_dvd_M : e_gcd ∣ M := Nat.gcd_dvd_right d M
  have he_le_d : e_gcd ≤ d := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d M)
  have hP_pos : 0 < P := Nat.div_pos (Nat.le_of_dvd (by omega) he_dvd_M) he_pos
  have hP_le_M : P ≤ M := Nat.div_le_self M e_gcd
  have hM_eq : P * e_gcd = M := Nat.div_mul_cancel he_dvd_M
  let bad : ℕ → Prop := fun k => (M : ℤ) - (d * h : ℤ) ≤ (a0 + (d : ℤ) * (k : ℤ)) % (M : ℤ)
  have hsub : (Finset.range K0).filter bad ⊆
      (Finset.range q0).biUnion (fun t => (Finset.Ico (t * P) ((t + 1) * P)).filter bad) ∪
      Finset.Ico (q0 * P) K0 := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_Ico] at hk ⊢
    by_cases hlt : k < q0 * P
    · left
      refine ⟨k / P, ?_, ⟨?_, ?_⟩, hk.2⟩
      · exact (Nat.div_lt_iff_lt_mul hP_pos).mpr hlt
      · exact Nat.div_mul_le_self k P
      · have := Nat.div_add_mod k P
        have := Nat.mod_lt k hP_pos
        nlinarith
    · right
      exact ⟨by omega, hk.1⟩
  have hcard_nat : ((Finset.range K0).filter bad).card ≤
      q0 * (d * h / e_gcd + 1) + (K0 - q0 * P) := by
    calc ((Finset.range K0).filter bad).card
        ≤ ((Finset.range q0).biUnion (fun t => (Finset.Ico (t * P) ((t + 1) * P)).filter bad) ∪
            Finset.Ico (q0 * P) K0).card := Finset.card_le_card hsub
      _ ≤ ((Finset.range q0).biUnion (fun t => (Finset.Ico (t * P) ((t + 1) * P)).filter bad)).card +
            (Finset.Ico (q0 * P) K0).card := Finset.card_union_le _ _
      _ ≤ (∑ t ∈ Finset.range q0, ((Finset.Ico (t * P) ((t + 1) * P)).filter bad).card) +
            (K0 - q0 * P) := by
          rw [Nat.card_Ico]
          exact Nat.add_le_add_right Finset.card_biUnion_le _
      _ ≤ (∑ _t ∈ Finset.range q0, (d * h / e_gcd + 1)) + (K0 - q0 * P) := by
          apply Nat.add_le_add_right
          apply Finset.sum_le_sum
          intro t _
          exact carry_tail_one_period M d h t a0 hM hd
      _ = q0 * (d * h / e_gcd + 1) + (K0 - q0 * P) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hrem_le : K0 - q0 * P ≤ M := by
    have hdiv := Nat.div_add_mod K0 P
    have h1 : K0 - q0 * P = K0 % P := by
      dsimp only [q0]; rw [mul_comm] at hdiv; omega
    have h2 : K0 % P < P := Nat.mod_lt K0 hP_pos
    omega
  have hq0_le : (q0 : ℝ) ≤ (K0 : ℝ) / (P : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self K0 P
  have hdh_le : ((d * h / e_gcd : ℕ) : ℝ) + 1 ≤ ((d : ℝ) * (h : ℝ) + (e_gcd : ℝ)) / (e_gcd : ℝ) := by
    have h1 : ((d * h / e_gcd : ℕ) : ℝ) ≤ ((d : ℝ) * (h : ℝ)) / (e_gcd : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (d * h) e_gcd
    have he_ne : (e_gcd : ℝ) ≠ 0 := by positivity
    calc ((d * h / e_gcd : ℕ) : ℝ) + 1
        ≤ ((d : ℝ) * (h : ℝ)) / (e_gcd : ℝ) + 1 := by linarith
      _ = ((d : ℝ) * (h : ℝ) + (e_gcd : ℝ)) / (e_gcd : ℝ) := by field_simp [he_ne]
  have hnum_le : (d : ℝ) * (h : ℝ) + (e_gcd : ℝ) ≤ 2 * (d : ℝ) * (H : ℝ) := by
    have h1 : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hh.le
    have h2 : (e_gcd : ℝ) ≤ (d : ℝ) := by exact_mod_cast he_le_d
    have h3 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    nlinarith
  have hM_real : (P : ℝ) * (e_gcd : ℝ) = (M : ℝ) := by exact_mod_cast hM_eq
  calc (((Finset.range K0).filter bad).card : ℝ)
      ≤ (q0 : ℝ) * (((d * h / e_gcd : ℕ) : ℝ) + 1) + ((K0 - q0 * P : ℕ) : ℝ) := by
        exact_mod_cast hcard_nat
    _ ≤ ((K0 : ℝ) / (P : ℝ)) * (((d : ℝ) * (h : ℝ) + (e_gcd : ℝ)) / (e_gcd : ℝ)) + (M : ℝ) := by
        apply add_le_add
        · exact mul_le_mul hq0_le hdh_le (by positivity) (by positivity)
        · exact_mod_cast hrem_le
    _ = (K0 : ℝ) * (((d : ℝ) * (h : ℝ) + (e_gcd : ℝ)) / (M : ℝ)) + (M : ℝ) := by
        rw [← hM_real]; ring
    _ ≤ (K0 : ℝ) * (2 * (d : ℝ) * (H : ℝ) / (M : ℝ)) + (M : ℝ) := by
        apply add_le_add _ le_rfl
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right hnum_le (by positivity)

/-- **D13 Lemma `lem:carry_tail_full_range`**: Multi-base carry-truncation count over `B` bases
with truncation moduli `M j ≥ 2`. -/
theorem lem_carry_tail_full_range {B : ℕ} (M : Fin B → ℕ) (hM : ∀ j, 2 ≤ M j)
    (K0 d H h : ℕ) (a0 : ℤ) (hd : 1 ≤ d) (hH : 1 ≤ H) (hh : h < H) :
    (((Finset.range K0).filter
      (fun k : ℕ => ∃ j : Fin B,
        (M j : ℤ) - (d * h : ℤ) ≤ (a0 + (d : ℤ) * (k : ℤ)) % (M j : ℤ))).card : ℝ) ≤
      ∑ j : Fin B, ((K0 : ℝ) * (2 * (d : ℝ) * (H : ℝ) / (M j : ℝ)) + (M j : ℝ)) := by
  have hsub : (Finset.range K0).filter
      (fun k : ℕ => ∃ j : Fin B,
        (M j : ℤ) - (d * h : ℤ) ≤ (a0 + (d : ℤ) * (k : ℤ)) % (M j : ℤ)) ⊆
      Finset.univ.biUnion (fun j : Fin B =>
        (Finset.range K0).filter
          (fun k : ℕ => (M j : ℤ) - (d * h : ℤ) ≤ (a0 + (d : ℤ) * (k : ℤ)) % (M j : ℤ))) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hk ⊢
    rcases hk.2 with ⟨j, hj⟩
    exact ⟨j, hk.1, hj⟩
  have hcard : (((Finset.range K0).filter
      (fun k : ℕ => ∃ j : Fin B,
        (M j : ℤ) - (d * h : ℤ) ≤ (a0 + (d : ℤ) * (k : ℤ)) % (M j : ℤ))).card : ℝ) ≤
      ∑ j : Fin B, (((Finset.range K0).filter
        (fun k : ℕ => (M j : ℤ) - (d * h : ℤ) ≤ (a0 + (d : ℤ) * (k : ℤ)) % (M j : ℤ))).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  exact hcard.trans (Finset.sum_le_sum fun j _ => carry_tail_single_base (M j) K0 d H h a0 (hM j) hd hH hh)

/-! ### 3. Composite-base CRT unit-lift lemma -/

/-- **Composite CRT Unit-Lift Lemma** (used in `thm:halfscale_jstar` and `prop:hybrid_m10_type2`):
For any `B ≥ 1`, `D ∣ B`, and `a0'` coprime to `B / D`, there exists `a_tilde` coprime to `B`
such that `a_tilde * a0' ≡ 1 [MOD B / D]`. -/
theorem composite_unit_lift (B D a0' : ℕ) (hB : 1 ≤ B) (hD : D ∣ B)
    (hcop : Nat.Coprime a0' (B / D)) :
    ∃ a_tilde : ℕ, Nat.Coprime a_tilde B ∧ a_tilde * a0' ≡ 1 [MOD B / D] := by
  set B' := B / D
  have hB'_pos : 0 < B' := Nat.div_pos (Nat.le_of_dvd (by omega) hD) (Nat.pos_of_dvd_of_pos hD (by omega))
  haveI : NeZero B' := ⟨hB'_pos.ne'⟩
  -- Inverse of a0' mod B'
  let u0 : ℕ := ((ZMod.unitOfCoprime a0' hcop)⁻¹ : (ZMod B')ˣ).val.val
  have hu0_mul : u0 * a0' ≡ 1 [MOD B'] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have h1 : (u0 : ZMod B') = ((ZMod.unitOfCoprime a0' hcop)⁻¹ : (ZMod B')ˣ).val :=
      ZMod.natCast_zmod_val _
    have h2 : (a0' : ZMod B') = (ZMod.unitOfCoprime a0' hcop).val := rfl
    rw [h1, h2, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hu0_cop : Nat.Coprime u0 B' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : (Nat.gcd u0 B' : ℕ) ∣ u0 * a0' := dvd_mul_of_dvd_left (Nat.gcd_dvd_left u0 B') a0'
    have h2 : (Nat.gcd u0 B' : ℕ) ∣ B' := Nat.gcd_dvd_right u0 B'
    have h3 : u0 * a0' % B' = 1 % B' := hu0_mul
    have h4 : Nat.gcd u0 B' ∣ 1 := by
      have hdiv := Nat.div_add_mod (u0 * a0') B'
      have hmod : Nat.gcd u0 B' ∣ (u0 * a0') % B' := by
        have := (Nat.dvd_add_right (dvd_mul_of_dvd_left h2 (u0 * a0' / B'))).mp (by rwa [hdiv])
        exact this
      rw [h3] at hmod
      by_cases hB'1 : B' = 1
      · rw [hB'1] at h2; simpa [hB'1] using h2
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod
    exact Nat.dvd_one.mp h4
  -- Split B = B1 * B2 by primes dividing B' vs not dividing B'
  set S1 := B.primeFactors.filter (fun p => p ∣ B')
  set S2 := B.primeFactors.filter (fun p => ¬ p ∣ B')
  set B1 := ∏ p ∈ S1, p ^ (B.factorization p)
  set B2 := ∏ p ∈ S2, p ^ (B.factorization p)
  have hB_split : B = B1 * B2 := by
    have hprod := Nat.prod_factorization_pow_eq_self (by omega : B ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    rw [← hprod]
    exact (Finset.prod_filter_mul_prod_filter_not B.primeFactors (fun p => p ∣ B') _).symm
  have hcop12 : Nat.Coprime B1 B2 := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    simp only [S1, S2, Finset.mem_filter] at hp hq
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq.1
    have hne : p ≠ q := fun heq => hq.2 (heq ▸ hp.2)
    exact (hp_prime.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp h))).pow _ _
  have hB'_dvd_B1 : B' ∣ B1 := by
    have hB'_dvd_B : B' ∣ B := Nat.div_dvd_of_dvd hD
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hB'_pos.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    have hsub : B'.primeFactors ⊆ S1 := by
      intro p hp
      rw [Finset.mem_filter]
      exact ⟨Nat.primeFactors_mono hB'_dvd_B (by omega) hp, Nat.dvd_of_mem_primeFactors hp⟩
    calc ∏ p ∈ B'.primeFactors, p ^ B'.factorization p
        ∣ ∏ p ∈ B'.primeFactors, p ^ B.factorization p := by
          apply Finset.prod_dvd_prod_of_dvd
          intro p _
          exact Nat.pow_dvd_pow p ((Nat.factorization_le_iff_dvd hB'_pos.ne' (by omega)).mpr hB'_dvd_B p)
      _ ∣ ∏ p ∈ S1, p ^ B.factorization p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hu0_cop_B1 : Nat.Coprime u0 B1 := by
    apply Nat.Coprime.prod_right
    intro p hp
    simp only [S1, Finset.mem_filter] at hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    have hp_ndvd : ¬ p ∣ u0 := by
      intro hpu
      have hpg : p ∣ Nat.gcd u0 B' := Nat.dvd_gcd hpu hp.2
      rw [hu0_cop.gcd_eq_one] at hpg
      exact hp_prime.not_dvd_one hpg
    exact (hp_prime.coprime_iff_not_dvd.mpr hp_ndvd).symm.pow_right _
  let crt := Nat.chineseRemainder hcop12 u0 1
  have hcop_modEq : ∀ {a b m : ℕ}, a ≡ b [MOD m] → Nat.Coprime b m → Nat.Coprime a m := by
    intro a b m hmod hc
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hc.gcd_eq_one
  refine ⟨crt.val, ?_, ?_⟩
  · rw [hB_split]
    apply Nat.Coprime.mul_right
    · exact hcop_modEq crt.property.1 hu0_cop_B1
    · exact hcop_modEq crt.property.2 (Nat.coprime_one_left B2)
  · have hmod : crt.val ≡ u0 [MOD B'] := crt.property.1.of_dvd hB'_dvd_B1
    exact (hmod.mul_right a0').trans hu0_mul

/-! ### 4. Divisor-count, `τ(B)` divisor-tail, and multiplicity bounds -/

/-- Exact divisor count of a base power `g^K` (`g ≥ 1`). -/
theorem divisor_count_pow (g K : ℕ) (hg : 1 ≤ g) :
    (g ^ K).divisors.card = ∏ p ∈ g.primeFactors, (g.factorization p * K + 1) := by
  have hgK : g ^ K ≠ 0 := pow_ne_zero K (by omega)
  rw [Nat.card_divisors hgK]
  by_cases hK : K = 0
  · subst hK; simp
  · rw [Nat.primeFactors_pow g hK]
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- **Divisor-tail bound with `τ(B)`**: For any `B ≥ 1` and `T > 0`,
`∑_{D ∣ B, D > T} 1/D ≤ τ(B) / T`. -/
theorem divisor_tail_bound (B : ℕ) (T : ℝ) (hT : 0 < T) :
    ∑ D ∈ B.divisors.filter (fun D : ℕ => T < (D : ℝ)), (1 / (D : ℝ)) ≤
      (B.divisors.card : ℝ) / T := by
  calc ∑ D ∈ B.divisors.filter (fun D : ℕ => T < (D : ℝ)), (1 / (D : ℝ))
      ≤ ∑ _D ∈ B.divisors.filter (fun D : ℕ => T < (D : ℝ)), (1 / T) := by
        apply Finset.sum_le_sum
        intro D hD
        rw [Finset.mem_filter] at hD
        exact one_div_le_one_div_of_le hT hD.2.le
    _ = ((B.divisors.filter (fun D : ℕ => T < (D : ℝ))).card : ℝ) / T := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (B.divisors.card : ℝ) / T := by
        apply div_le_div_of_nonneg_right _ hT.le
        exact_mod_cast Finset.card_filter_le B.divisors _

/-- Multiplicity bound: `#{a < B | gcd(a, B) = D} ≤ B / D` for `D ∣ B`. -/
theorem card_gcd_eq_le (B D : ℕ) (hB : 1 ≤ B) (hD : D ∣ B) :
    ((Finset.range B).filter (fun a => Nat.gcd a B = D)).card ≤ B / D := by
  have hD_pos : 0 < D := Nat.pos_of_dvd_of_pos hD (by omega)
  have hinj : Set.InjOn (fun a => a / D) ((Finset.range B).filter (fun a => Nat.gcd a B = D) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    have h1 : D ∣ a := ha.2 ▸ Nat.gcd_dvd_left a B
    have h2 : D ∣ b := hb.2 ▸ Nat.gcd_dvd_left b B
    dsimp only at hab
    rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hab]
  have hmaps : Set.MapsTo (fun a => a / D)
      ((Finset.range B).filter (fun a => Nat.gcd a B = D) : Set ℕ)
      (Finset.range (B / D) : Set ℕ) := by
    intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ⊢
    exact (Nat.div_lt_iff_lt_mul hD_pos).mpr (by rw [Nat.div_mul_cancel hD]; exact ha.1)
  calc ((Finset.range B).filter (fun a => Nat.gcd a B = D)).card
      ≤ (Finset.range (B / D)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = B / D := Finset.card_range _

/-- Unit-orbit multiplicity bound: `φ(B) ≤ D · φ(B / D)` for all `B ≥ 1` and `D ∣ B`. -/
theorem totient_div_le (B D : ℕ) (hB : 1 ≤ B) (hD : D ∣ B) :
    Nat.totient B ≤ D * Nat.totient (B / D) := by
  set B' := B / D
  have hB_eq : B' * D = B := Nat.div_mul_cancel hD
  have hB'_pos : 0 < B' := Nat.div_pos (Nat.le_of_dvd (by omega) hD) (Nat.pos_of_dvd_of_pos hD (by omega))
  let S := (Finset.range B).filter (fun x => Nat.Coprime B x)
  let T := (Finset.range B').filter (fun y => Nat.Coprime B' y)
  have hS_card : S.card = Nat.totient B := rfl
  have hT_card : T.card = Nat.totient B' := rfl
  let f : ℕ → ℕ × ℕ := fun x => (x / B', x % B')
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro x1 _ x2 _ heq
    have h1 : x1 / B' = x2 / B' := congrArg Prod.fst heq
    have h2 : x1 % B' = x2 % B' := congrArg Prod.snd heq
    have hd1 := Nat.div_add_mod x1 B'
    have hd2 := Nat.div_add_mod x2 B'
    rw [h1, h2] at hd1
    omega
  have hmaps : Set.MapsTo f (S : Set ℕ) ((Finset.range D ×ˢ T : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro x hx
    simp only [S, T, f, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hx ⊢
    refine ⟨(Nat.div_lt_iff_lt_mul hB'_pos).mpr (by rw [mul_comm, hB_eq]; exact hx.1),
      Nat.mod_lt x hB'_pos, ?_⟩
    have hcop_B' : Nat.Coprime B' x := hx.2.coprime_dvd_left (Nat.div_dvd_of_dvd hD)
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec]
    exact hcop_B'.gcd_eq_one
  calc Nat.totient B = S.card := hS_card.symm
    _ ≤ (Finset.range D ×ˢ T).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = D * Nat.totient B' := by rw [Finset.card_product, Finset.card_range, hT_card]

/-! ### 5. `Q'`-Parseval and short-interval Parseval (`lem:qprime_parseval`) -/

/-- **D13 Lemma `lem:qprime_parseval` (a)**: For `L, Q' ≥ 1` with `gcd(Q', L) = 1` and `Q' ≥ L`,
`(1/Q') ∑_{k0 < Q'} |∑_{r mod L} c_r e(r Q'⁻¹ k0 / L)|^2 ≤ (1 + L / Q') ∑_{r mod L} |c_r|^2`. -/
theorem lem_qprime_parseval_a (L Q' : ℕ) (hL : 1 ≤ L) (hQ' : L ≤ Q')
    (hcop : Nat.Coprime Q' L) (c : ZMod L → ℂ) :
    letI : NeZero L := ⟨by omega⟩
    let qInv : ZMod L := (ZMod.unitOfCoprime Q' hcop)⁻¹
    (1 / (Q' : ℝ)) * ∑ k0 ∈ Finset.range Q',
      ‖∑ r : ZMod L, c r * e (((r * qInv * (k0 : ZMod L)).val : ℝ) / L)‖ ^ 2 ≤
      (1 + (L : ℝ) / (Q' : ℝ)) * ∑ r : ZMod L, ‖c r‖ ^ 2 := by
  haveI : NeZero L := ⟨by omega⟩
  let qInv : ZMod L := (ZMod.unitOfCoprime Q' hcop)⁻¹
  have hQ'_pos : 0 < Q' := lt_of_lt_of_le (by omega) hQ'
  set q := Q' / L
  have hQ'_le : Q' ≤ (q + 1) * L := by
    have hdiv := Nat.div_add_mod Q' L
    have hmod := Nat.mod_lt Q' (by omega : 0 < L)
    have : L * (Q' / L) + Q' % L < (Q' / L + 1) * L := by nlinarith
    exact le_of_lt (by rwa [hdiv] at this)
  let F : ℕ → ℝ := fun k0 =>
    ‖∑ r : ZMod L, c r * e (((r * qInv * (k0 : ZMod L)).val : ℝ) / L)‖ ^ 2
  -- F is periodic of period L
  have hF_per : ∀ k0 : ℕ, F (k0 + L) = F k0 := by
    intro k0
    simp only [F, Nat.cast_add, ZMod.natCast_self, add_zero]
  -- Sum over one full period [0, L) equals L * ∑_r ‖c r‖^2
  have hperiod : ∑ k0 ∈ Finset.range L, F k0 = (L : ℝ) * ∑ r : ZMod L, ‖c r‖ ^ 2 := by
    have hcomplex : ((∑ k0 ∈ Finset.range L, F k0 : ℝ) : ℂ) =
        ((L : ℝ) * ∑ r : ZMod L, ‖c r‖ ^ 2 : ℝ) := by
      push_cast
      have hterm : ∀ k0 ∈ Finset.range L, (F k0 : ℂ) =
          (∑ r1 : ZMod L, c r1 * e (((r1 * qInv * (k0 : ZMod L)).val : ℝ) / L)) *
          star (∑ r2 : ZMod L, c r2 * e (((r2 * qInv * (k0 : ZMod L)).val : ℝ) / L)) := by
        intro k0 _
        simp only [F]
        symm
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Finset.sum_congr rfl hterm]
      simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ r1 : ZMod L, ∑ r2 : ZMod L, c r1 * star (c r2) *
          ∑ k0 ∈ Finset.range L, e ((((r1 - r2) * qInv).val * k0 : ℝ) / L)
      · apply Finset.sum_congr rfl; intro r1 _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r2 _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k0 _
        have he1 : e (((r1 * qInv * (k0 : ZMod L)).val : ℝ) / L) =
            e (((r1 * qInv).val * k0 : ℝ) / L) := e_zmod_mul (by omega) (r1 * qInv) k0
        have he2 : e (((r2 * qInv * (k0 : ZMod L)).val : ℝ) / L) =
            e (((r2 * qInv).val * k0 : ℝ) / L) := e_zmod_mul (by omega) (r2 * qInv) k0
        rw [he1, he2, star_mul, ← e_neg]
        have he_prod : e (((r1 * qInv).val * k0 : ℝ) / L) * e (-(((r2 * qInv).val * k0 : ℝ) / L)) =
            e ((((r1 - r2) * qInv).val * k0 : ℝ) / L) := by
          rw [← e_add]
          have hsub : ((r1 - r2) * qInv : ZMod L) = r1 * qInv - r2 * qInv := sub_mul r1 r2 qInv
          rw [hsub]
          have hadd_e := e_zmod_add (by omega : 0 < L) (r1 * qInv - r2 * qInv) (r2 * qInv)
          rw [sub_add_cancel] at hadd_e
          have hpow : ∀ n : ℕ, e ((((r1 * qInv - r2 * qInv).val * n : ℝ)) / L) *
              e (((r2 * qInv).val * n : ℝ) / L) = e (((r1 * qInv).val * n : ℝ) / L) := by
            intro n
            induction n with
            | zero => simp [e]
            | succ n ih =>
              have ha : (((r1 * qInv - r2 * qInv).val * ((n + 1 : ℕ) : ℝ)) / L) =
                  (((r1 * qInv - r2 * qInv).val * (n : ℝ)) / L) + ((r1 * qInv - r2 * qInv).val : ℝ) / L := by
                push_cast; ring
              have hb : (((r2 * qInv).val * ((n + 1 : ℕ) : ℝ)) / L) =
                  (((r2 * qInv).val * (n : ℝ)) / L) + ((r2 * qInv).val : ℝ) / L := by
                push_cast; ring
              have hc : (((r1 * qInv).val * ((n + 1 : ℕ) : ℝ)) / L) =
                  (((r1 * qInv).val * (n : ℝ)) / L) + ((r1 * qInv).val : ℝ) / L := by
                push_cast; ring
              rw [ha, hb, hc, e_add, e_add, e_add, ← ih, hadd_e]
              ring
          have hcancel := hpow k0
          have hinv : e (((r2 * qInv).val * k0 : ℝ) / L) * e (-(((r2 * qInv).val * k0 : ℝ) / L)) = 1 := by
            rw [← e_add, add_neg_cancel]
            simp [e]
          calc e (((r1 * qInv).val * k0 : ℝ) / L + -(((r2 * qInv).val * k0 : ℝ) / L))
              = e (((r1 * qInv).val * k0 : ℝ) / L) * e (-(((r2 * qInv).val * k0 : ℝ) / L)) := e_add _ _
            _ = e ((((r1 * qInv - r2 * qInv).val * k0 : ℝ)) / L) *
                  (e (((r2 * qInv).val * k0 : ℝ) / L) * e (-(((r2 * qInv).val * k0 : ℝ) / L))) := by
                rw [← hcancel]; ring
            _ = e ((((r1 * qInv - r2 * qInv).val * k0 : ℝ)) / L) := by rw [hinv, mul_one]
        calc c r1 * e (((r1 * qInv).val * k0 : ℝ) / L) * (e (-(((r2 * qInv).val * k0 : ℝ) / L)) * star (c r2))
            = c r1 * star (c r2) * (e (((r1 * qInv).val * k0 : ℝ) / L) * e (-(((r2 * qInv).val * k0 : ℝ) / L))) := by ring
          _ = c r1 * star (c r2) * e ((((r1 - r2) * qInv).val * k0 : ℝ) / L) := by rw [he_prod]
      · simp_rw [sum_e_zmod (by omega : 0 < L)]
        have hunit : ∀ r1 r2 : ZMod L, ((r1 - r2) * qInv = 0) ↔ r1 = r2 := by
          intro r1 r2
          constructor
          · intro h0
            have hmul : (r1 - r2) * (qInv * (ZMod.unitOfCoprime Q' hcop).val) = 0 := by
              rw [← mul_assoc, h0, zero_mul]
            have h1 : qInv * (ZMod.unitOfCoprime Q' hcop).val = 1 := by
              simp [qInv]
            rw [h1, mul_one, sub_eq_zero] at hmul
            exact hmul
          · intro heq; subst heq; simp
        simp_rw [hunit]
        apply Finset.sum_congr rfl; intro r1 _
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; ring
    exact_mod_cast hcomplex
  -- Sum over (q + 1) periods
  have hF_shift : ∀ m x : ℕ, F (m * L + x) = F x := by
    intro m x
    induction m with
    | zero => simp
    | succ m' ihm =>
      rw [Nat.succ_mul, show m' * L + L + x = (m' * L + x) + L by omega, hF_per, ihm]
  have hsum_mult : ∀ m : ℕ, ∑ k0 ∈ Finset.range (m * L), F k0 = (m : ℝ) * ∑ k0 ∈ Finset.range L, F k0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have hshift : ∑ x ∈ Finset.range L, F (m * L + x) = ∑ x ∈ Finset.range L, F x := by
        apply Finset.sum_congr rfl; intro x _; exact hF_shift m x
      rw [hshift]
      push_cast; ring
  have hle_ext : ∑ k0 ∈ Finset.range Q', F k0 ≤ ∑ k0 ∈ Finset.range ((q + 1) * L), F k0 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hQ'_le) (fun _ _ _ => sq_nonneg _)
  have hqL_le : (q : ℝ) * (L : ℝ) ≤ (Q' : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self Q' L
  have hQ'_ne : (Q' : ℝ) ≠ 0 := by positivity
  calc (1 / (Q' : ℝ)) * ∑ k0 ∈ Finset.range Q', F k0
      ≤ (1 / (Q' : ℝ)) * ∑ k0 ∈ Finset.range ((q + 1) * L), F k0 :=
        mul_le_mul_of_nonneg_left hle_ext (by positivity)
    _ = (1 / (Q' : ℝ)) * (((q + 1 : ℕ) : ℝ) * ((L : ℝ) * ∑ r : ZMod L, ‖c r‖ ^ 2)) := by
        rw [hsum_mult (q + 1), hperiod]
    _ = (((q : ℝ) * (L : ℝ) + (L : ℝ)) / (Q' : ℝ)) * ∑ r : ZMod L, ‖c r‖ ^ 2 := by
        push_cast; ring
    _ ≤ (((Q' : ℝ) + (L : ℝ)) / (Q' : ℝ)) * ∑ r : ZMod L, ‖c r‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = (1 + (L : ℝ) / (Q' : ℝ)) * ∑ r : ZMod L, ‖c r‖ ^ 2 := by
        field_simp [hQ'_ne]

/-- Corollary of `lem:qprime_parseval` (a) with constant `2` when `Q' ≥ L`. -/
theorem lem_qprime_parseval_a_two (L Q' : ℕ) (hL : 1 ≤ L) (hQ' : L ≤ Q')
    (hcop : Nat.Coprime Q' L) (c : ZMod L → ℂ) :
    letI : NeZero L := ⟨by omega⟩
    let qInv : ZMod L := (ZMod.unitOfCoprime Q' hcop)⁻¹
    (1 / (Q' : ℝ)) * ∑ k0 ∈ Finset.range Q',
      ‖∑ r : ZMod L, c r * e (((r * qInv * (k0 : ZMod L)).val : ℝ) / L)‖ ^ 2 ≤
      2 * ∑ r : ZMod L, ‖c r‖ ^ 2 := by
  haveI : NeZero L := ⟨by omega⟩
  have hQ'_pos : 0 < Q' := lt_of_lt_of_le (by omega) hQ'
  have h1 := lem_qprime_parseval_a L Q' hL hQ' hcop c
  have hLQ : (L : ℝ) / (Q' : ℝ) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hQ')
  have hnn : 0 ≤ ∑ r : ZMod L, ‖c r‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  dsimp only at h1 ⊢
  nlinarith

/-- **D13 Lemma `lem:qprime_parseval` (b)**: Short-interval Fourier `L²` bound:
for any `L, U ≥ 1`, `∑_{r mod L} |(1/U) ∑_{u < U} e(r u / L)|^2 ≤ 1 + L / U`. -/
theorem lem_qprime_parseval_b (L U : ℕ) (hL : 1 ≤ L) (hU : 1 ≤ U) :
    letI : NeZero L := ⟨by omega⟩
    ∑ r : ZMod L, ‖(1 / (U : ℂ)) * ∑ u ∈ Finset.range U, e ((r.val * u : ℝ) / L)‖ ^ 2 ≤
      1 + (L : ℝ) / (U : ℝ) := by
  haveI : NeZero L := ⟨by omega⟩
  have hLpos : (0 : ℝ) < L := by positivity
  have hUpos : (0 : ℝ) < U := by positivity
  let cnt : ZMod L → ℕ := fun m => ((Finset.range U).filter (fun u : ℕ => (u : ZMod L) = m)).card
  -- Parseval identity: ∑_{r : ZMod L} |∑_{u < U} e(r u / L)|^2 = L * ∑_{m : ZMod L} (cnt m)^2
  have hparseval : ∑ r : ZMod L, ‖∑ u ∈ Finset.range U, e ((r.val * u : ℝ) / L)‖ ^ 2 =
      (L : ℝ) * ∑ m : ZMod L, (cnt m : ℝ) ^ 2 := by
    have hcomplex : ((∑ r : ZMod L, ‖∑ u ∈ Finset.range U, e ((r.val * u : ℝ) / L)‖ ^ 2 : ℝ) : ℂ) =
        (((L : ℝ) * ∑ m : ZMod L, (cnt m : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast
      have hterm : ∀ r : ZMod L, (‖∑ u ∈ Finset.range U, e ((r.val * u : ℝ) / L)‖ ^ 2 : ℂ) =
          (∑ u1 ∈ Finset.range U, e ((r.val * u1 : ℝ) / L)) *
          star (∑ u2 ∈ Finset.range U, e ((r.val * u2 : ℝ) / L)) := by
        intro r
        symm
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
      rw [Finset.sum_congr rfl (fun r _ => hterm r)]
      simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans ∑ u1 ∈ Finset.range U, ∑ u2 ∈ Finset.range U,
          ∑ r : ZMod L, e ((((u1 : ZMod L) - (u2 : ZMod L)).val * r.val : ℝ) / L)
      · apply Finset.sum_congr rfl; intro u1 _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u2 _
        apply Finset.sum_congr rfl; intro r _
        have h1 : e ((r.val * u1 : ℝ) / L) = e (((r * (u1 : ZMod L)).val : ℝ) / L) :=
          (e_zmod_mul (by omega) r u1).symm
        have h2 : e ((r.val * u2 : ℝ) / L) = e (((r * (u2 : ZMod L)).val : ℝ) / L) :=
          (e_zmod_mul (by omega) r u2).symm
        have h3 : e ((((u1 : ZMod L) - (u2 : ZMod L)).val * r.val : ℝ) / L) =
            e (((((u1 : ZMod L) - (u2 : ZMod L)) * r).val : ℝ) / L) := by
          have := e_zmod_mul (by omega) ((u1 : ZMod L) - (u2 : ZMod L)) r.val
          simpa [ZMod.natCast_zmod_val] using this.symm
        rw [h1, h2, ← e_neg, h3]
        have hadd := e_zmod_add (by omega : 0 < L) (((u1 : ZMod L) - (u2 : ZMod L)) * r) (r * (u2 : ZMod L))
        have hsum_eq : (((u1 : ZMod L) - (u2 : ZMod L)) * r) + r * (u2 : ZMod L) = r * (u1 : ZMod L) := by
          ring
        rw [hsum_eq] at hadd
        have hinv : e (((r * (u2 : ZMod L)).val : ℝ) / L) * e (-(((r * (u2 : ZMod L)).val : ℝ) / L)) = 1 := by
          rw [← e_add, add_neg_cancel]; simp [e]
        calc e (((r * (u1 : ZMod L)).val : ℝ) / L) * e (-(((r * (u2 : ZMod L)).val : ℝ) / L))
            = e (((((u1 : ZMod L) - (u2 : ZMod L)) * r).val : ℝ) / L) *
                (e (((r * (u2 : ZMod L)).val : ℝ) / L) * e (-(((r * (u2 : ZMod L)).val : ℝ) / L))) := by
              rw [hadd]; ring
          _ = e (((((u1 : ZMod L) - (u2 : ZMod L)) * r).val : ℝ) / L) := by rw [hinv, mul_one]
      · -- Evaluate inner sum over r : ZMod L
        have hinner : ∀ a : ZMod L,
            ∑ r : ZMod L, e ((a.val * r.val : ℝ) / L) = if a = 0 then (L : ℂ) else 0 := by
          intro a
          have hbij : ∑ r : ZMod L, e ((a.val * r.val : ℝ) / L) =
              ∑ k ∈ Finset.range L, e ((a.val * k : ℝ) / L) := by
            refine Finset.sum_nbij (fun r : ZMod L => r.val) ?_ ?_ ?_ ?_
            · intro r _; exact Finset.mem_range.mpr r.val_lt
            · intro r1 _ r2 _ heq; exact (ZMod.val_injective L) heq
            · intro k hk
              refine ⟨(k : ZMod L), Finset.mem_univ _, ?_⟩
              exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
            · intro _ _; rfl
          rw [hbij, sum_e_zmod (by omega : 0 < L) a]
        simp_rw [hinner, sub_eq_zero]
        have hpair : ∑ u1 ∈ Finset.range U, ∑ u2 ∈ Finset.range U,
            (if (u1 : ZMod L) = (u2 : ZMod L) then (L : ℂ) else 0) =
            ∑ m : ZMod L, (L : ℂ) * (cnt m : ℂ) ^ 2 := by
          have hsplit : ∀ u1 ∈ Finset.range U,
              ∑ u2 ∈ Finset.range U, (if (u1 : ZMod L) = (u2 : ZMod L) then (L : ℂ) else 0) =
              (L : ℂ) * (cnt (u1 : ZMod L) : ℂ) := by
            intro u1 _
            simp_rw [eq_comm (a := (u1 : ZMod L))]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          rw [Finset.sum_congr rfl hsplit]
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : ℕ => (u : ZMod L)) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          apply Finset.sum_congr rfl; intro m _
          have hconst : ∀ x ∈ (Finset.range U).filter (fun u : ℕ => (u : ZMod L) = m),
              (L : ℂ) * (cnt (x : ZMod L) : ℂ) = (L : ℂ) * (cnt m : ℂ) := by
            intro x hx; rw [(Finset.mem_filter.mp hx).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
          dsimp only [cnt]
          ring
        exact hpair
    exact_mod_cast hcomplex
  -- Fiber size bound: cnt m ≤ U / L + 1
  have hcnt_le : ∀ m : ZMod L, (cnt m : ℝ) ≤ (U : ℝ) / (L : ℝ) + 1 := by
    intro m
    have hnat : cnt m ≤ U / L + 1 := by
      have hinj : Set.InjOn (fun u : ℕ => u / L) (((Finset.range U).filter (fun u : ℕ => (u : ZMod L) = m)) : Set ℕ) := by
        intro u1 hu1 u2 hu2 heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hu1 hu2
        have hmod1 : u1 % L = m.val := by
          rw [← ZMod.val_natCast, hu1.2]
        have hmod2 : u2 % L = m.val := by
          rw [← ZMod.val_natCast, hu2.2]
        have hd1 := Nat.div_add_mod u1 L
        have hd2 := Nat.div_add_mod u2 L
        rw [heq, hmod1, ← hmod2] at hd1
        omega
      have hmaps : Set.MapsTo (fun u : ℕ => u / L)
          (((Finset.range U).filter (fun u : ℕ => (u : ZMod L) = m)) : Set ℕ)
          (Finset.range (U / L + 1) : Set ℕ) := by
        intro u hu
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hu ⊢
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hu.1.le)
      calc cnt m ≤ (Finset.range (U / L + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
        _ = U / L + 1 := Finset.card_range _
    have hdiv : ((U / L : ℕ) : ℝ) ≤ (U : ℝ) / (L : ℝ) := by
      rw [le_div_iff₀ hLpos]
      exact_mod_cast Nat.div_mul_le_self U L
    have h1 : (cnt m : ℝ) ≤ ((U / L : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hcnt_sum : ∑ m : ZMod L, (cnt m : ℝ) = (U : ℝ) := by
    have hnat : ∑ m : ZMod L, cnt m = U := by
      have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.range U) Finset.univ (fun u : ℕ => (u : ZMod L))
      simpa [cnt] using h
    exact_mod_cast hnat
  have hnorm_pull : ∑ r : ZMod L, ‖(1 / (U : ℂ)) * ∑ u ∈ Finset.range U, e ((r.val * u : ℝ) / L)‖ ^ 2 =
      (1 / (U : ℝ) ^ 2) * ∑ r : ZMod L, ‖∑ u ∈ Finset.range U, e ((r.val * u : ℝ) / L)‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [norm_mul, mul_pow, one_div, norm_inv, Complex.norm_natCast, inv_pow, one_div]
  rw [hnorm_pull, hparseval]
  calc (1 / (U : ℝ) ^ 2) * ((L : ℝ) * ∑ m : ZMod L, (cnt m : ℝ) ^ 2)
      ≤ (1 / (U : ℝ) ^ 2) * ((L : ℝ) * ∑ m : ZMod L, ((U : ℝ) / (L : ℝ) + 1) * (cnt m : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum; intro m _
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hcnt_le m) (by positivity)
    _ = (1 / (U : ℝ) ^ 2) * ((L : ℝ) * (((U : ℝ) / (L : ℝ) + 1) * (U : ℝ))) := by
        rw [← Finset.mul_sum, hcnt_sum]
    _ = 1 + (L : ℝ) / (U : ℝ) := by
        field_simp [hLpos.ne', hUpos.ne']

end DigitSums.D13Elementary
