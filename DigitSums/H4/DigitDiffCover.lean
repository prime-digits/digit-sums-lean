import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs

open Finset

namespace H4

lemma digitSet_cons (m : ℕ) (E : Finset ℕ) (k x u : ℕ) (hx : x ∈ E)
    (hu : u ∈ digitSet m E k) : x + m * u ∈ digitSet m E (k + 1) := by
  unfold digitSet at *
  rw [Finset.mem_image] at *
  obtain ⟨c, hc, rfl⟩ := hu
  rw [Fintype.mem_piFinset] at hc
  refine ⟨Fin.cons x c, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa using hx
    · intro j; simpa using hc j
  · rw [Fin.sum_univ_succ]
    simp [pow_succ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem digitSet_diff_cover (m : ℕ) (hm : 1 ≤ m) (E : Finset ℕ)
    (hcov : ∀ t : ℤ, ∃ x ∈ E, ∃ y ∈ E, (x : ℤ) - y ≡ t [ZMOD m]) (k : ℕ) (t : ℤ) :
    ∃ u ∈ digitSet m E k, ∃ v ∈ digitSet m E k, (u : ℤ) - v ≡ t [ZMOD ((m ^ k : ℕ) : ℤ)] := by
  induction k generalizing t with
  | zero =>
    refine ⟨0, by simp [digitSet], 0, by simp [digitSet], ?_⟩
    simp [Int.modEq_one]
  | succ k ih =>
    obtain ⟨x0, hx0, y0, hy0, h0⟩ := hcov t
    have hd : (m : ℤ) ∣ t - ((x0 : ℤ) - y0) := (Int.modEq_iff_dvd.mp h0)
    obtain ⟨t', ht'⟩ := hd
    obtain ⟨u', hu', v', hv', h'⟩ := ih t'
    refine ⟨x0 + m * u', digitSet_cons m E k x0 u' hx0 hu', y0 + m * v',
      digitSet_cons m E k y0 v' hy0 hv', ?_⟩
    have h2 := Int.ModEq.mul_left' (c := (m : ℤ)) h'
    have : ((x0 + m * u' : ℕ) : ℤ) - ((y0 + m * v' : ℕ) : ℤ)
        = ((x0 : ℤ) - y0) + m * ((u' : ℤ) - v') := by push_cast; ring
    rw [this]
    have e : t = ((x0 : ℤ) - y0) + m * t' := by linarith
    push_cast [pow_succ'] at *
    conv_rhs => rw [e]
    exact Int.ModEq.add_left _ h2
end H4
