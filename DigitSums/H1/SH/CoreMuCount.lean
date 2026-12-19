import DigitSums.H1.SH.CoreMuSplit
/-!
# Core estimate of `prop:small-height` for `f = μ`: counting lemmas

* `rad`, `rad_dvd_of_Sm`, `Sm_rad`: the radical `rad(d) = ∏_{p ∣ d} p`;
* `sum_inv_totient_rad_le`: `∑_{d ≤ X} 1/φ(rad d) ≪_ε X^{3ε}` (group by the radical, count each
  fibre by (K3), and sum `1/φ` by `sum_inv_totient_le`);
* `cnt_le`: `#{d ≤ 2N : d ∣ (qs)^∞} ≪_ε N^{2ε}` (K3);
* the sums over `g ∣ s` of the weights `W2 = √(s/g)/φ(s/g)` against `1/g`, `√s/g`, `s/√g`.
-/

open Finset

noncomputable section

namespace DigitSums.H1.SH

namespace CoreMu

open Classical CoreLam

/-- The radical. -/
def rad (d : ℕ) : ℕ := ∏ p ∈ d.primeFactors, p

lemma rad_dvd (d : ℕ) : rad d ∣ d := Nat.prod_primeFactors_dvd d

lemma rad_pos (d : ℕ) : 0 < rad d :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma rad_le (d : ℕ) (hd : 1 ≤ d) : rad d ≤ d := Nat.le_of_dvd hd (rad_dvd d)

lemma rad_dvd_of_Sm {q d : ℕ} (hq : q ≠ 0) (h : Sm q d) : rad d ∣ q := by
  unfold rad
  rw [Nat.prod_primeFactors_dvd_iff hq]
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  exact Nat.mem_primeFactors.2 ⟨hp'.1, h p hp'.1 hp'.2.1, hq⟩

lemma Sm_rad (d : ℕ) (hd : d ≠ 0) : Sm (rad d) d := by
  intro p hp hpd
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨hp, hpd, hd⟩)

/-- `∑_{d ≤ X} 1/φ(rad d) ≤ C_{K3} (X²)^ε · C_inv X^ε`. -/
theorem sum_inv_totient_rad_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∑ d ∈ Icc 1 ⌊X⌋₊, (1 : ℝ) / Nat.totient (rad d) ≤ C * X ^ (3 * ε) := by
  obtain ⟨C3, hC3⟩ := K3 ε hε
  obtain ⟨Ci, hCi, hinv⟩ := sum_inv_totient_le ε hε
  have hC30 : 0 ≤ C3 := by
    have h := hC3 1 le_rfl 1 le_rfl
    have : (0 : ℝ) ≤ (((Icc 1 ⌊(1 : ℝ)⌋₊).filter
        (fun q => ∀ p, p.Prime → p ∣ q → p ∣ 1)).card : ℝ) := by positivity
    have h1 : ((1 : ℝ) * ((1 : ℕ) : ℝ)) ^ ε = 1 := by simp
    rw [h1, mul_one] at h
    linarith
  refine ⟨(C3 + 1) * Ci, by positivity, fun X hX => ?_⟩
  set S := Icc 1 ⌊X⌋₊ with hS
  have hX0 : 0 ≤ X := by linarith
  have hmaps : ∀ d ∈ S, rad d ∈ S := by
    intro d hd
    have hd' := Finset.mem_Icc.1 hd
    exact Finset.mem_Icc.2 ⟨rad_pos d, (rad_le d hd'.1).trans hd'.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ e ∈ S, ∑ d ∈ S.filter (fun d => rad d = e), (1 : ℝ) / Nat.totient (rad d)
      ≤ (1 / (Nat.totient e : ℝ)) * (C3 * (X * X) ^ ε) := by
    intro e he
    have he1 : 1 ≤ e := (Finset.mem_Icc.1 he).1
    have heX : (e : ℝ) ≤ X := ((by exact_mod_cast (Finset.mem_Icc.1 he).2 :
      (e : ℝ) ≤ ⌊X⌋₊)).trans (Nat.floor_le hX0)
    rw [Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.1 hd).2],
      Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : S.filter (fun d => rad d = e)
        ⊆ (Icc 1 ⌊X⌋₊).filter (fun q => ∀ p, p.Prime → p ∣ q → p ∣ e) := by
      intro d hd
      have hd' := Finset.mem_filter.1 hd
      have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.1 hd'.1).1; omega
      refine Finset.mem_filter.2 ⟨hd'.1, ?_⟩
      have := Sm_rad d hd0
      rw [hd'.2] at this
      exact this
    have h1 := Finset.card_le_card hsub
    have h2 := hC3 X hX e he1
    have h3 : (X * e) ^ ε ≤ (X * X) ^ ε :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left heX hX0) hε.le
    calc ((S.filter (fun d => rad d = e)).card : ℝ)
        ≤ (((Icc 1 ⌊X⌋₊).filter (fun q => ∀ p, p.Prime → p ∣ q → p ∣ e)).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ C3 * (X * e) ^ ε := h2
      _ ≤ C3 * (X * X) ^ ε := mul_le_mul_of_nonneg_left h3 hC30
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [← Finset.sum_mul]
  have hS1 := hinv X hX
  have hXX : (X * X) ^ ε = X ^ (2 * ε) := by
    rw [Real.mul_rpow hX0 hX0, ← Real.rpow_add (by linarith)]; ring_nf
  have hX3 : X ^ (3 * ε) = X ^ ε * X ^ (2 * ε) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  have hXe : 0 ≤ X ^ (2 * ε) := by positivity
  calc (∑ e ∈ S, 1 / (Nat.totient e : ℝ)) * (C3 * (X * X) ^ ε)
      ≤ (Ci * X ^ ε) * (C3 * X ^ (2 * ε)) := by
        rw [hXX]; exact mul_le_mul_of_nonneg_right hS1 (by positivity)
    _ ≤ (C3 + 1) * Ci * X ^ (3 * ε) := by
        rw [hX3]
        have : 0 ≤ Ci * X ^ ε * X ^ (2 * ε) := by positivity
        nlinarith

/-- The count `#{d ≤ 2N : d ∣ (qs)^∞}`. -/
lemma cnt_le (ε : ℝ) (C3 : ℝ)
    (hC3 : ∀ X : ℝ, 1 ≤ X → ∀ s : ℕ, 1 ≤ s →
      (((Icc 1 ⌊X⌋₊).filter (fun q => ∀ p, p.Prime → p ∣ q → p ∣ s)).card : ℝ)
        ≤ C3 * (X * s) ^ ε)
    (hε : 0 ≤ ε) (N Q' : ℝ) (q s : ℕ) (hN : 1 ≤ N) (hq : 1 ≤ q) (hs : 1 ≤ s)
    (hqQ : (q : ℝ) ≤ 2 * Q') (hQs4 : 2 * Q' * s ≤ 4 * N) :
    cnt N q s ≤ C3 * ((4 * N) ^ ε) ^ 2 := by
  unfold cnt
  have h := hC3 (2 * N) (by linarith) (q * s) (Nat.mul_le_mul hq hs)
  have hC30 : 0 ≤ C3 := by
    have h0 : (0 : ℝ) ≤ (((Icc 1 ⌊2 * N⌋₊).filter
        (fun q' => ∀ p, p.Prime → p ∣ q' → p ∣ q * s)).card : ℝ) := by positivity
    have hp : 0 < (2 * N * ((q * s : ℕ) : ℝ)) ^ ε := by
      have : (1 : ℝ) ≤ ((q * s : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hq hs
      exact Real.rpow_pos_of_pos (by positivity) _
    by_contra hc
    push Not at hc
    have : C3 * (2 * N * ((q * s : ℕ) : ℝ)) ^ ε < 0 := mul_neg_of_neg_of_pos hc hp
    linarith
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC30)
  have hqs : ((q * s : ℕ) : ℝ) ≤ 4 * N := by
    push_cast
    have : (q : ℝ) * s ≤ 2 * Q' * s := mul_le_mul_of_nonneg_right hqQ (by positivity)
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  calc (2 * N * ((q * s : ℕ) : ℝ)) ^ ε ≤ ((4 * N) ^ (2 : ℝ)) ^ ε := by
        refine Real.rpow_le_rpow (by positivity) ?_ hε
        rw [Real.rpow_two]
        have : 2 * N * ((q * s : ℕ) : ℝ) ≤ 2 * N * (4 * N) :=
          mul_le_mul_of_nonneg_left hqs (by linarith)
        nlinarith
    _ = (4 * N) ^ (ε * ((2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_mul (by linarith)]; push_cast; ring_nf

/-! ### Sums over `g ∣ s` -/

lemma cast_div_of_dvd {s g : ℕ} (h : g ∣ s) (hg : 1 ≤ g) :
    ((s / g : ℕ) : ℝ) = (s : ℝ) / g := Nat.cast_div h (by exact_mod_cast (by omega : g ≠ 0))

lemma W2_le (s g : ℕ) (hs : 1 ≤ s) (hg : g ∈ s.divisors) :
    W2 s g ≤ (s.divisors.card : ℝ) / Real.sqrt ((s / g : ℕ) : ℝ) := by
  have hgs := Nat.dvd_of_mem_divisors hg
  have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgs (by omega)
  have hs2 : 1 ≤ s / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgs) hg1
  unfold W2
  refine (sqrt_div_totient_le (s / g) hs2).trans ?_
  have hsub : (s / g).divisors ⊆ s.divisors :=
    Nat.divisors_subset_of_dvd (by omega) (Nat.div_dvd_of_dvd hgs)
  have : ((s / g).divisors.card : ℝ) ≤ (s.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact div_le_div_of_nonneg_right this (Real.sqrt_nonneg _)

lemma sqrt_s2_ge_one (s g : ℕ) (hs : 1 ≤ s) (hg : g ∈ s.divisors) :
    1 ≤ Real.sqrt ((s / g : ℕ) : ℝ) := by
  have hgs := Nat.dvd_of_mem_divisors hg
  have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgs (by omega)
  have hs2 : 1 ≤ s / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgs) hg1
  rw [Real.one_le_sqrt]; exact_mod_cast hs2

/-- `√(s/g) · g ≥ √s` (indeed `= √(gs)`). -/
lemma sqrt_s2_mul_g (s g : ℕ) (hs : 1 ≤ s) (hg : g ∈ s.divisors) :
    Real.sqrt ((s / g : ℕ) : ℝ) * g = Real.sqrt s * Real.sqrt g := by
  have hgs := Nat.dvd_of_mem_divisors hg
  have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgs (by omega)
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
  have hsg : 0 < Real.sqrt g := Real.sqrt_pos.2 hg0
  rw [cast_div_of_dvd hgs hg1, Real.sqrt_div' _ hg0.le]
  have : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hg0.le
  rw [div_mul_eq_mul_div, div_eq_iff hsg.ne', mul_assoc, this]

lemma sum_W2_le (s : ℕ) (hs : 1 ≤ s) :
    ∑ g ∈ s.divisors, W2 s g ≤ (s.divisors.card : ℝ) ^ 2 := by
  calc ∑ g ∈ s.divisors, W2 s g ≤ ∑ g ∈ s.divisors, (s.divisors.card : ℝ) := by
        refine Finset.sum_le_sum fun g hg => (W2_le s g hs hg).trans ?_
        exact div_le_self (by positivity) (sqrt_s2_ge_one s g hs hg)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma sum_W2_div_le (s : ℕ) (hs : 1 ≤ s) :
    ∑ g ∈ s.divisors, W2 s g * (1 / (g : ℝ)) ≤ (s.divisors.card : ℝ) ^ 2 / Real.sqrt s := by
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 (by exact_mod_cast hs)
  calc ∑ g ∈ s.divisors, W2 s g * (1 / (g : ℝ))
      ≤ ∑ g ∈ s.divisors, (s.divisors.card : ℝ) / Real.sqrt s := by
        refine Finset.sum_le_sum fun g hg => ?_
        have hgs := Nat.dvd_of_mem_divisors hg
        have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgs (by omega)
        have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
        have h2 := sqrt_s2_ge_one s g hs hg
        refine (mul_le_mul_of_nonneg_right (W2_le s g hs hg) (by positivity)).trans ?_
        rw [div_mul_div_comm, mul_one, sqrt_s2_mul_g s g hs hg]
        apply div_le_div_of_nonneg_left (by positivity) hsq
        have : 1 ≤ Real.sqrt g := by rw [Real.one_le_sqrt]; exact_mod_cast hg1
        nlinarith
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma sum_W2_sqrt_div_le (s : ℕ) (hs : 1 ≤ s) :
    ∑ g ∈ s.divisors, W2 s g * (Real.sqrt s / (g : ℝ)) ≤ (s.divisors.card : ℝ) ^ 2 := by
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 (by exact_mod_cast hs)
  have h := sum_W2_div_le s hs
  have e : ∑ g ∈ s.divisors, W2 s g * (Real.sqrt s / (g : ℝ))
      = Real.sqrt s * ∑ g ∈ s.divisors, W2 s g * (1 / (g : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => by ring
  rw [e]
  calc Real.sqrt s * ∑ g ∈ s.divisors, W2 s g * (1 / (g : ℝ))
      ≤ Real.sqrt s * ((s.divisors.card : ℝ) ^ 2 / Real.sqrt s) :=
        mul_le_mul_of_nonneg_left h hsq.le
    _ = _ := by field_simp

lemma sum_W2_s_sqrt_le (s : ℕ) (hs : 1 ≤ s) :
    ∑ g ∈ s.divisors, W2 s g * ((s : ℝ) / Real.sqrt g) ≤ (s.divisors.card : ℝ) ^ 2 * Real.sqrt s := by
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 (by exact_mod_cast hs)
  calc ∑ g ∈ s.divisors, W2 s g * ((s : ℝ) / Real.sqrt g)
      ≤ ∑ g ∈ s.divisors, (s.divisors.card : ℝ) * Real.sqrt s := by
        refine Finset.sum_le_sum fun g hg => ?_
        have hgs := Nat.dvd_of_mem_divisors hg
        have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgs (by omega)
        have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
        have hsg : 0 < Real.sqrt g := Real.sqrt_pos.2 hg0
        have h2 := sqrt_s2_ge_one s g hs hg
        refine (mul_le_mul_of_nonneg_right (W2_le s g hs hg) (by positivity)).trans (le_of_eq ?_)
        have e := sqrt_s2_mul_g s g hs hg
        have hgg : Real.sqrt g * Real.sqrt g = g := Real.mul_self_sqrt hg0.le
        have hss : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt (by positivity)
        have hs2 : Real.sqrt ((s / g : ℕ) : ℝ) = Real.sqrt s / Real.sqrt g := by
          rw [cast_div_of_dvd hgs hg1, Real.sqrt_div' _ hg0.le]
        rw [hs2]
        have hds : (s : ℝ) / Real.sqrt s = Real.sqrt s := Real.div_sqrt
        calc (s.divisors.card : ℝ) / (Real.sqrt s / Real.sqrt g) * ((s : ℝ) / Real.sqrt g)
            = (s.divisors.card : ℝ) * ((s : ℝ) / Real.sqrt s) := by
              field_simp
          _ = _ := by rw [hds]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma sum_sqrt_s2_le (s : ℕ) (hs : 1 ≤ s) :
    ∑ g ∈ s.divisors, Real.sqrt ((s / g : ℕ) : ℝ) ≤ (s.divisors.card : ℝ) * Real.sqrt s := by
  calc ∑ g ∈ s.divisors, Real.sqrt ((s / g : ℕ) : ℝ) ≤ ∑ g ∈ s.divisors, Real.sqrt s := by
        refine Finset.sum_le_sum fun g hg => Real.sqrt_le_sqrt ?_
        exact_mod_cast Nat.div_le_self s g
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end CoreMu

end DigitSums.H1.SH
