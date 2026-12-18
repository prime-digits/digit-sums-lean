import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.DivisorFourier
import DigitSums.H1.TernaryDefs
import DigitSums.H1.TernaryExpand

/-!
# `thm:quarter`, step (c): the square of one `(q,z)` sum, grouped by reduced denominators

Source: `Paper1-v2.5-final.tex`, proof of `thm:quarter`: "additive orthogonality gives for the
rest … `Σ_{d|q} Σ*_{j mod d} S(qh, j/d) Σ_z e(ξqhz - j b_q z̄/d)`".

From `coreInner_sq` (node `TernaryExpand`), substituting `a ↦ a z̄` and grouping `a/q = j/d`
in lowest terms:
`|Σ_{zw≡b} g(w) e(ξzw+θw)|² = Σ_h e((ξz+θ)qh) (1/q) Σ_{d|q} Σ*_{j<d} e(-j z̄ b/d) S(qh, j/d)`.
Exact identity (rigor: proved).
-/

open Finset

noncomputable section

namespace DigitSums.H1

/-- A modular inverse of `z` modulo `q`, as a natural number below `q`. -/
def zinv (q z : ℕ) : ℕ := ((z : ZMod q)⁻¹).val

namespace TernaryDenGroupAux

lemma e_add (x y : ℝ) : Spec.e (x + y) = Spec.e x * Spec.e y := DivisorFourierAux.e_add x y

lemma e_int (n : ℤ) : Spec.e n = 1 := by
  unfold Spec.e
  have : 2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ) = n * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

lemma e_add_int (x : ℝ) (n : ℤ) : Spec.e (x + n) = Spec.e x := by
  rw [e_add, e_int, mul_one]

/-- Grouping `a/q`, `0 ≤ a < q`, by the reduced fraction `j/d`. -/
lemma sum_range_den (q : ℕ) (hq : 1 ≤ q) (F : ℝ → ℂ) :
    ∑ a ∈ range q, F ((a : ℝ) / q)
      = ∑ d ∈ q.divisors, ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d), F ((j : ℝ) / d) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun dj _ => dj.2 * (q / dj.1))
    (fun a _ => ⟨q / Nat.gcd a q, a / Nat.gcd a q⟩) ?_ ?_ ?_ ?_ ?_
  · intro dj hdj
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range] at hdj
    obtain ⟨⟨⟨c, hc⟩, _⟩, hj, _⟩ := hdj
    rw [Finset.mem_range]
    have hd0 : 0 < dj.1 := by
      rcases Nat.eq_zero_or_pos dj.1 with h | h
      · rw [h] at hc; omega
      · exact h
    rw [hc, Nat.mul_div_cancel_left _ hd0]
    calc dj.2 * c < dj.1 * c := by
          apply Nat.mul_lt_mul_of_pos_right hj
          rcases Nat.eq_zero_or_pos c with h | h
          · rw [h] at hc; omega
          · exact h
      _ = dj.1 * c := rfl
  · intro a ha
    rw [Finset.mem_range] at ha
    have hg : 0 < Nat.gcd a q := Nat.gcd_pos_of_pos_right _ (by omega)
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
    refine ⟨⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a q), by omega⟩, ?_, ?_⟩
    · apply Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_right a q) ha
    · exact Nat.coprime_div_gcd_div_gcd hg
  · intro dj hdj
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range] at hdj
    obtain ⟨⟨⟨c, hc⟩, hq0⟩, _, hcop⟩ := hdj
    have hd0 : 0 < dj.1 := by
      rcases Nat.eq_zero_or_pos dj.1 with h | h
      · rw [h] at hc; omega
      · exact h
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h] at hc; omega
      · exact h
    have hqd : q / dj.1 = c := by rw [hc, Nat.mul_div_cancel_left _ hd0]
    have hgcd : Nat.gcd (dj.2 * c) q = c := by
      rw [hc, Nat.gcd_mul_right, Nat.Coprime.gcd_eq_one hcop, one_mul]
    rw [hqd, hgcd]
    ext
    · simp only; rw [hc, Nat.mul_div_cancel _ hc0]
    · simp only; rw [Nat.mul_div_cancel _ hc0]
  · intro a ha
    rw [Finset.mem_range] at ha
    have hg : 0 < Nat.gcd a q := Nat.gcd_pos_of_pos_right _ (by omega)
    rw [Nat.div_div_self (Nat.gcd_dvd_right a q) (by omega)]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left a q)
  · intro dj hdj
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range] at hdj
    obtain ⟨⟨⟨c, hc⟩, hq0⟩, _, _⟩ := hdj
    have hd0 : 0 < dj.1 := by
      rcases Nat.eq_zero_or_pos dj.1 with h | h
      · rw [h] at hc; omega
      · exact h
    have hc0 : (0 : ℝ) < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h] at hc; omega
      · exact_mod_cast h
    have hqd : q / dj.1 = c := by rw [hc, Nat.mul_div_cancel_left _ hd0]
    rw [hqd]
    congr 1
    have hd0' : (0 : ℝ) < dj.1 := by exact_mod_cast hd0
    rw [hc]; push_cast; field_simp

lemma zinv_spec (q z : ℕ) (hq : 1 ≤ q) (hz : Nat.Coprime z q) :
    z * zinv q z ≡ 1 [MOD q] := by
  have : NeZero q := ⟨by omega⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  unfold zinv
  rw [ZMod.natCast_val, ZMod.cast_id', id]
  exact ZMod.coe_mul_inv_eq_one z hz

lemma zinv_lt (q z : ℕ) (hq : 1 ≤ q) : zinv q z < q := by
  have : NeZero q := ⟨by omega⟩
  exact ZMod.val_lt _

/-- Substituting `a ↦ a z̄` in a sum over residues modulo `q`, for `G` of period one. -/
lemma subst_inv (q z b : ℕ) (hq : 1 ≤ q) (hz : Nat.Coprime z q) (G : ℝ → ℂ)
    (hG : ∀ t : ℝ, ∀ n : ℤ, G (t + n) = G t) :
    ∑ a ∈ range q, Spec.e (-((a : ℝ) * b / q)) * G ((a : ℝ) * z / q)
      = ∑ a ∈ range q, Spec.e (-((a : ℝ) * zinv q z * b / q)) * G ((a : ℝ) / q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hzi := zinv_spec q z hq hz
  symm
  refine Finset.sum_nbij' (fun a => a * zinv q z % q) (fun a => a * z % q) ?_ ?_ ?_ ?_ ?_
  · intro a _; simp only [Finset.mem_range]; exact Nat.mod_lt _ (by omega)
  · intro a _; simp only [Finset.mem_range]; exact Nat.mod_lt _ (by omega)
  · intro a ha
    simp only [Finset.mem_range] at ha
    have : a * zinv q z % q * z % q = a % q := by
      rw [Nat.mod_mul_mod, mul_assoc]
      have h1 : zinv q z * z ≡ 1 [MOD q] := by rw [mul_comm]; exact hzi
      exact (Nat.ModEq.mul_left a h1).trans (by rw [mul_one])
    rw [this, Nat.mod_eq_of_lt ha]
  · intro a ha
    simp only [Finset.mem_range] at ha
    have : a * z % q * zinv q z % q = a % q := by
      rw [Nat.mod_mul_mod, mul_assoc]
      exact (Nat.ModEq.mul_left a hzi).trans (by rw [mul_one])
    rw [this, Nat.mod_eq_of_lt ha]
  · intro a _
    -- the summand at `a` equals the summand at `a' = a z̄ mod q`
    set a' := a * zinv q z % q with ha'
    have hdiv := Nat.div_add_mod (a * zinv q z) q
    -- `a' = a z̄ - q m`
    set m := a * zinv q z / q
    have hreal : (a' : ℝ) = (a : ℝ) * zinv q z - q * m := by
      have : ((q * m + a' : ℕ) : ℝ) = ((a * zinv q z : ℕ) : ℝ) := by exact_mod_cast hdiv
      push_cast at this; linarith
    -- `a' z ≡ a (mod q)`: write `a' z = a + q n`
    have hcong : a' * z ≡ a [MOD q] := by
      rw [ha']
      calc a * zinv q z % q * z ≡ a * zinv q z * z [MOD q] := Nat.ModEq.mul_right _ (Nat.mod_modEq _ _)
        _ = a * (z * zinv q z) := by ring
        _ ≡ a * 1 [MOD q] := Nat.ModEq.mul_left _ hzi
        _ = a := mul_one a
    obtain ⟨n, hn⟩ : ∃ n : ℤ, ((a' * z : ℕ) : ℤ) = a + q * n := by
      have := (Nat.modEq_iff_dvd.1 hcong.symm)
      obtain ⟨n, hn⟩ := this
      exact ⟨n, by push_cast at hn ⊢; linarith⟩
    have hnR : (a' : ℝ) * z = a + q * n := by exact_mod_cast hn
    have h1 : Spec.e (-((a' : ℝ) * b / q)) = Spec.e (-((a : ℝ) * zinv q z * b / q)) := by
      have : -((a' : ℝ) * b / q) = -((a : ℝ) * zinv q z * b / q) + ((m * b : ℕ) : ℤ) := by
        rw [hreal]; push_cast; field_simp; ring
      rw [this]; exact e_add_int _ _
    have h2 : G ((a' : ℝ) * z / q) = G ((a : ℝ) / q) := by
      have : (a' : ℝ) * z / q = (a : ℝ) / q + n := by
        rw [hnR]; field_simp
      rw [this, hG]
    rw [h1, h2]

lemma corrS_periodic (f : ℤ → ℂ) (M' : ℕ) (l : ℤ) (t : ℝ) (n : ℤ) :
    corrS f M' l (t + n) = corrS f M' l t := by
  unfold corrS
  refine Finset.sum_congr rfl (fun w _ => ?_)
  congr 1
  have : (t + n) * w = t * w + ((n * w : ℤ) : ℝ) := by push_cast; ring
  rw [this, e_add_int]

end TernaryDenGroupAux

open TernaryDenGroupAux in
/-- `|Σ_{zw≡b} g(w) e(ξzw+θw)|² = Σ_h e((ξz+θ)qh) (1/q) Σ_{d|q} Σ*_{j<d} e(-j z̄ b/d) S(qh, j/d)`
for `z` coprime to `q`. -/
theorem coreInner_sq_den (ψ : ℝ → ℝ) (W ξ θ A : ℝ) (v : ℕ → ℂ) (q z b : ℕ) (hq : 1 ≤ q)
    (hz : Nat.Coprime z q) :
    (((‖coreInner ψ W ξ θ A v q z b‖ ^ 2 : ℝ)) : ℂ)
      = ∑ h ∈ Icc (-((⌊8 * W⌋₊ / q : ℕ) : ℤ)) ((⌊8 * W⌋₊ / q : ℕ) : ℤ),
          Spec.e ((ξ * z + θ) * ((q : ℤ) * h : ℤ)) * ((1 / (q : ℂ)) *
            ∑ d ∈ q.divisors, ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d),
              Spec.e (-((j : ℝ) * zinv q z * b / d)) *
                corrS (gT ψ W A v ⌊8 * W⌋₊) ⌊8 * W⌋₊ ((q : ℤ) * h) ((j : ℝ) / d)) := by
  rw [coreInner_sq ψ W ξ θ A v q z b hq hz]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  congr 2
  rw [subst_inv q z b hq hz _ (fun t n => corrS_periodic _ _ _ t n)]
  have := sum_range_den q hq (fun t => Spec.e (-(t * zinv q z * b)) *
    corrS (gT ψ W A v ⌊8 * W⌋₊) ⌊8 * W⌋₊ ((q : ℤ) * h) t)
  convert this using 2 with a _ d _
  · congr 2; ring
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 2; ring

end DigitSums.H1
