import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace DivisorFourierAux

theorem e_add (x y : ℝ) : Spec.e (x + y) = Spec.e x * Spec.e y := by
  unfold Spec.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring


theorem zeta (q : ℕ) (hq : 1 ≤ q) (m : ℤ) (k : ℕ) :
    Spec.e ((k : ℝ) * m / q) = (Complex.exp (2 * Real.pi * Complex.I * m / q)) ^ k := by
  unfold Spec.e
  rw [← Complex.exp_nat_mul]
  congr 1
  have : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp

theorem csum (q : ℕ) (hq : 1 ≤ q) (m : ℤ) :
    ∑ k ∈ Finset.range q, Spec.e ((k : ℝ) * m / q) = if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [zeta q hq m]
  set ζ := Complex.exp (2 * Real.pi * Complex.I * m / q) with hζ
  have hζq : ζ ^ q = 1 := by
    rw [hζ, ← Complex.exp_nat_mul]
    have : (q : ℂ) * (2 * Real.pi * Complex.I * m / q) = m * (2 * Real.pi * Complex.I) := by
      field_simp
    rw [this]
    exact Complex.exp_int_mul_two_pi_mul_I m
  by_cases hd : (q : ℤ) ∣ m
  · rw [if_pos hd]
    obtain ⟨t, ht⟩ := hd
    have : ζ = 1 := by
      rw [hζ, ht]
      have : 2 * (Real.pi : ℂ) * Complex.I * ((q * t : ℤ) : ℂ) / q = t * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I t
    simp [this]
  · rw [if_neg hd]
    have hne : ζ ≠ 1 := by
      intro h
      rw [hζ, Complex.exp_eq_one_iff] at h
      obtain ⟨n, hn⟩ := h
      apply hd
      refine ⟨n, ?_⟩
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have : (m : ℂ) = q * n := by
        rw [div_eq_iff hq0] at hn
        apply mul_left_cancel₀ hpi
        linear_combination hn
      exact_mod_cast this
    rw [geom_sum_eq hne, hζq]
    simp


lemma group (m : ℕ) (hm : 1 ≤ m) (T : ℝ) (u : ℤ) :
    ∑ j ∈ (Finset.range m).filter (fun j : ℕ => T ≤ ((m / Nat.gcd j m : ℕ) : ℝ)),
        Spec.e ((j : ℝ) * (u : ℝ) / (m : ℝ))
      = ∑ r ∈ m.divisors.filter (fun r : ℕ => T ≤ (r : ℝ)), ramanujan r u := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : ℕ => m / Nat.gcd j m)
    (t := m.divisors.filter (fun r : ℕ => T ≤ (r : ℝ)))]
  · apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_filter, Nat.mem_divisors] at hr
    obtain ⟨⟨⟨q, hq⟩, -⟩, hTr⟩ := hr
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h; omega
      · exact h
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; omega
      · exact h
    have hmq : m / q = r := by rw [hq]; exact Nat.mul_div_cancel r hq0
    unfold ramanujan
    symm
    apply Finset.sum_bij (fun k _ => q * k)
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      have hg : Nat.gcd (q * k) m = q := by
        rw [hq, mul_comm r q, Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hk.2, mul_one]
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hq]; nlinarith [hk.1]
      · rw [hg, hmq]; exact hTr
      · simp only [hg, hmq]
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hq0 h
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨⟨hjm, _⟩, hjr⟩ := hj
      have hjr' : m / Nat.gcd j m = r := hjr
      have hgm : Nat.gcd j m ∣ m := Nat.gcd_dvd_right j m
      have hgj : Nat.gcd j m ∣ j := Nat.gcd_dvd_left j m
      obtain ⟨g, hg⟩ : ∃ g, Nat.gcd j m = g := ⟨_, rfl⟩
      rw [hg] at hgm hgj hjr'
      have hmg : m = g * r := by rw [← hjr']; exact (Nat.mul_div_cancel' hgm).symm
      have hgq : g = q := by
        apply Nat.eq_of_mul_eq_mul_left hr0
        linarith
      subst hgq
      obtain ⟨k', hk'⟩ := hgj
      refine ⟨k', ?_, hk'.symm⟩
      rw [Finset.mem_filter, Finset.mem_range]
      have hk'r : k' < r := by
        by_contra hcon
        push Not at hcon
        have : g * r ≤ g * k' := Nat.mul_le_mul_left g hcon
        rw [← hk'] at this
        omega
      refine ⟨hk'r, ?_⟩
      have h1 : g * Nat.gcd k' r = g * 1 := by
        rw [← Nat.gcd_mul_left, ← hk', ← hmg, hg, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hq0 h1
    · intro k hk
      have hmr : (m : ℝ) = (r : ℝ) * (q : ℝ) := by rw [hq]; push_cast; ring
      have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr0.ne'
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
      congr 1
      push_cast
      rw [hmr]
      field_simp
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right j m), by omega⟩, by simpa using hj.2⟩

lemma divsum (x : ℕ) (hx : 1 ≤ x) (w : ℤ) :
    ∑ r ∈ x.divisors, ramanujan r w = if (x : ℤ) ∣ w then (x : ℂ) else 0 := by
  have h := group x hx 0 w
  have hf : (Finset.range x).filter (fun j : ℕ => (0 : ℝ) ≤ ((x / Nat.gcd j x : ℕ) : ℝ)) = Finset.range x := by
    apply Finset.filter_true_of_mem; intro j _; positivity
  have hg : x.divisors.filter (fun r : ℕ => (0 : ℝ) ≤ (r : ℝ)) = x.divisors := by
    apply Finset.filter_true_of_mem; intro j _; positivity
  rw [hf] at h
  rw [hg] at h
  rw [← h]
  exact csum x hx w

lemma mainA (A : ℝ) (hA : 0 ≤ A) (v : ℕ → ℂ) (w : ℤ) :
    (∑ x ∈ Spec.dy A, if (x : ℤ) ∣ w then v x else 0)
      = ∑ r ∈ Finset.Icc 1 ⌊2 * A⌋₊, ∑ b ∈ (Finset.range r).filter (fun b : ℕ => Nat.Coprime b r),
          (∑ x ∈ (Spec.dy A).filter (fun x : ℕ => r ∣ x), v x / (x : ℂ)) * Spec.e ((b : ℝ) * w / r) := by
  have hmem : ∀ x ∈ Spec.dy A, 1 ≤ x ∧ x ≤ ⌊2 * A⌋₊ := by
    intro x hx
    unfold Spec.dy at hx
    rw [Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨h1, h2⟩ := hx
    refine ⟨?_, by omega⟩
    by_contra h
    have h0 : x = 0 := by omega
    subst h0
    rw [Nat.cast_zero] at h2
    linarith
  have step1 : ∀ r : ℕ, ∑ b ∈ (Finset.range r).filter (fun b : ℕ => Nat.Coprime b r),
          (∑ x ∈ (Spec.dy A).filter (fun x : ℕ => r ∣ x), v x / (x : ℂ)) * Spec.e ((b : ℝ) * w / r)
        = ∑ x ∈ Spec.dy A, (if r ∣ x then v x / (x : ℂ) * ramanujan r w else 0) := by
    intro r
    calc _ = (∑ x ∈ (Spec.dy A).filter (fun x : ℕ => r ∣ x), v x / (x : ℂ)) * ramanujan r w := by
          unfold ramanujan; rw [Finset.mul_sum]
      _ = _ := by
          rw [Finset.sum_filter, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          split_ifs <;> simp
  simp_rw [step1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hx1, hx2⟩ := hmem x hx
  rw [← Finset.sum_filter]
  have hfil : (Finset.Icc 1 ⌊2 * A⌋₊).filter (fun r : ℕ => r ∣ x) = x.divisors := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), by have := Nat.le_of_dvd (by omega) h; omega⟩, h⟩
  rw [hfil, ← Finset.mul_sum, divsum x hx1 w]
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
  split_ifs
  · field_simp
  · simp

end DivisorFourierAux

theorem divisor_fourier_nonneg (A : ℝ) (hA : 0 ≤ A) (v : ℕ → ℂ) (w : ℤ) :
    (∑ x ∈ Spec.dy A, if (x : ℤ) ∣ w then v x else 0)
      = ∑ r ∈ Finset.Icc 1 ⌊2 * A⌋₊, ∑ b ∈ (Finset.range r).filter (fun b : ℕ => Nat.Coprime b r),
          (∑ x ∈ (Spec.dy A).filter (fun x : ℕ => r ∣ x), v x / (x : ℂ)) * Spec.e ((b : ℝ) * w / r) :=
  DivisorFourierAux.mainA A hA v w

/-- Counterexample to the frozen statement: A = -1, v = 1, w = 0. -/
theorem divisor_fourier_counterexample :
    ¬ ((∑ x ∈ Spec.dy (-1), if (x : ℤ) ∣ (0 : ℤ) then (fun _ : ℕ => (1 : ℂ)) x else 0)
      = ∑ r ∈ Finset.Icc 1 ⌊2 * (-1 : ℝ)⌋₊, ∑ b ∈ (Finset.range r).filter (fun b : ℕ => Nat.Coprime b r),
          (∑ x ∈ (Spec.dy (-1)).filter (fun x : ℕ => r ∣ x), (fun _ : ℕ => (1 : ℂ)) x / (x : ℂ)) * Spec.e ((b : ℝ) * (0 : ℤ) / r)) := by
  have h1 : ⌊2 * (-1 : ℝ)⌋₊ = 0 := by
    apply Nat.floor_of_nonpos; norm_num
  have h2 : Spec.dy (-1) = {0} := by
    unfold Spec.dy
    rw [h1]
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨h, _⟩; omega
    · rintro rfl; norm_num
  rw [h1, h2]
  simp

-- Node statement corrected by the orchestrator (Q8148): the first frozen text lacked `0 ≤ A`
-- and is FALSE for A < 0 (x = 0 ∈ dy A; see `divisor_fourier_counterexample`, found by the worker).
theorem divisor_fourier (A : ℝ) (hA : 0 ≤ A) (v : ℕ → ℂ) (w : ℤ) :
    (∑ x ∈ Spec.dy A, if (x : ℤ) ∣ w then v x else 0)
      = ∑ r ∈ Finset.Icc 1 ⌊2 * A⌋₊, ∑ b ∈ (Finset.range r).filter (fun b : ℕ => Nat.Coprime b r),
          (∑ x ∈ (Spec.dy A).filter (fun x : ℕ => r ∣ x), v x / (x : ℂ)) * Spec.e ((b : ℝ) * w / r) :=
  divisor_fourier_nonneg A hA v w

end DigitSums.H1
