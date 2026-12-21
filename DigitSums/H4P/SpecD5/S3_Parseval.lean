import DigitSums.H4P.SpecD5.LMS_KernelWindow
import DigitSums.H4P.SpecD5.LMS_Product

/-! Q13046 (arc-ii ingredient): discrete Parseval in `h`: for a window `S` of integers of spread `< Q`,
`∑_{h<Q} |∑_{n∈S} d_n e(nh/Q)|² = Q ∑_{n∈S} |d_n|²`. -/

open Finset Real
open H4P.SpecHL H4P.SpecD5 H4P.SpecD5.LMS

namespace H4P.SpecD5.LMS.S3

lemma conj_e (x : ℝ) : starRingEnd ℂ (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, map_ofNat]

/-- `∑_{h<Q} e(kh/Q) = 0` for an integer `k` with `0 < |k| < Q`. -/
lemma sum_e_zero (Q : ℕ) (hQ : 0 < Q) (k : ℤ) (hk0 : k ≠ 0) (hk : |k| < Q) :
    ∑ h ∈ range Q, e ((k : ℝ) * h / Q) = 0 := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  set ζ : ℂ := e ((k : ℝ) / Q) with hζ
  have hpow : ∀ h : ℕ, e ((k : ℝ) * h / Q) = ζ ^ h := by
    intro h
    rw [hζ, ← e_nat_mul]; congr 1; ring
  have hne : ζ ≠ 1 := by
    intro h1
    have h2 := norm_e_sub_one ((k : ℝ) / Q)
    rw [← hζ, h1, sub_self, norm_zero] at h2
    have h3 : sin (π * ((k : ℝ) / Q)) = 0 := by
      have : |sin (π * ((k : ℝ) / Q))| = 0 := by linarith
      exact abs_eq_zero.mp this
    rw [Real.sin_eq_zero_iff] at h3
    obtain ⟨m, hm⟩ := h3
    have hm' : (m : ℝ) * Q = k := by
      have : (m : ℝ) = (k : ℝ) / Q := by
        have := Real.pi_pos
        field_simp at hm ⊢
        nlinarith [hm]
      rw [this]; field_simp
    have hmz : m * (Q : ℤ) = k := by exact_mod_cast hm'
    have hm0 : m ≠ 0 := by rintro rfl; simp at hmz; exact hk0 hmz.symm
    have : (Q : ℤ) ≤ |k| := by
      rw [← hmz, abs_mul]
      have : 1 ≤ |m| := Int.one_le_abs hm0
      have hQ' : (0 : ℤ) ≤ Q := by positivity
      simp only [abs_of_nonneg hQ']
      nlinarith
    have : (Q : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast this
    have h4 : |(k : ℝ)| < Q := by exact_mod_cast hk
    linarith
  have hζQ : ζ ^ Q = 1 := by
    rw [hζ, ← e_nat_mul]
    have : (Q : ℝ) * ((k : ℝ) / Q) = (k : ℝ) := by field_simp
    rw [this]; exact e_intCast k
  simp_rw [hpow]
  rw [geom_sum_eq hne, hζQ]; simp

lemma inner_e (Q : ℕ) (hQ : 0 < Q) (n n' : ℕ) (h1 : n < n' + Q) (h2 : n' < n + Q) :
    ∑ h ∈ range Q, e ((n : ℝ) * h / Q) * starRingEnd ℂ (e ((n' : ℝ) * h / Q)) =
      if n = n' then (Q : ℂ) else 0 := by
  split_ifs with hn
  · subst hn
    have : ∀ h : ℕ, e ((n : ℝ) * h / Q) * starRingEnd ℂ (e ((n : ℝ) * h / Q)) = 1 := by
      intro h
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e]; simp
    simp [this]
  · have hk : ((n : ℤ) - n') ≠ 0 := by omega
    have hk2 : |((n : ℤ) - n')| < Q := by
      rw [abs_lt]; constructor <;> omega
    have := sum_e_zero Q hQ ((n : ℤ) - n') hk hk2
    rw [← this]
    refine sum_congr rfl (fun h _ => ?_)
    rw [conj_e, ← e_add']
    congr 1; push_cast; ring

theorem parseval_h (Q : ℕ) (hQ : 0 < Q) (S : Finset ℕ) (d : ℕ → ℂ)
    (hS : ∀ n ∈ S, ∀ n' ∈ S, n < n' + Q) :
    ∑ h ∈ range Q, ‖∑ n ∈ S, d n * e ((n : ℝ) * h / Q)‖ ^ 2 = Q * ∑ n ∈ S, ‖d n‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hz : ∀ h : ℕ, (((‖∑ n ∈ S, d n * e ((n : ℝ) * h / Q)‖ ^ 2 : ℝ)) : ℂ) =
      (∑ n ∈ S, d n * e ((n : ℝ) * h / Q)) *
        starRingEnd ℂ (∑ n ∈ S, d n * e ((n : ℝ) * h / Q)) := fun h => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc ∑ h ∈ range Q, (((‖∑ n ∈ S, d n * e ((n : ℝ) * h / Q)‖ : ℝ) : ℂ) ^ 2)
      = ∑ h ∈ range Q, (∑ n ∈ S, d n * e ((n : ℝ) * h / Q)) *
        starRingEnd ℂ (∑ n ∈ S, d n * e ((n : ℝ) * h / Q)) := by
        refine sum_congr rfl (fun h _ => ?_)
        rw [← hz h]; push_cast; rfl
    _ = ∑ h ∈ range Q, ∑ n ∈ S, ∑ n' ∈ S,
          (d n * starRingEnd ℂ (d n')) *
            (e ((n : ℝ) * h / Q) * starRingEnd ℂ (e ((n' : ℝ) * h / Q))) := by
        refine sum_congr rfl (fun h _ => ?_)
        rw [map_sum, sum_mul]
        refine sum_congr rfl (fun n _ => ?_)
        rw [mul_sum]
        refine sum_congr rfl (fun n' _ => ?_)
        simp only [map_mul]; ring
    _ = ∑ n ∈ S, ∑ n' ∈ S, (d n * starRingEnd ℂ (d n')) *
          ∑ h ∈ range Q, (e ((n : ℝ) * h / Q) * starRingEnd ℂ (e ((n' : ℝ) * h / Q))) := by
        rw [sum_comm]
        refine sum_congr rfl (fun n _ => ?_)
        rw [sum_comm]
        refine sum_congr rfl (fun n' _ => ?_)
        rw [mul_sum]
    _ = ∑ n ∈ S, ∑ n' ∈ S, (d n * starRingEnd ℂ (d n')) * (if n = n' then (Q : ℂ) else 0) := by
        refine sum_congr rfl (fun n hn => sum_congr rfl (fun n' hn' => ?_))
        rw [inner_e Q hQ n n' (hS n hn n' hn') (hS n' hn' n hn)]
    _ = (Q : ℂ) * ∑ n ∈ S, (((‖d n‖ : ℝ) : ℂ) ^ 2) := by
        simp only [mul_ite, mul_zero, sum_ite_eq', Finset.mem_def]
        rw [mul_sum]
        refine sum_congr rfl (fun n hn => ?_)
        have : n ∈ S := hn
        simp [this, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        ring

end H4P.SpecD5.LMS.S3

#print axioms H4P.SpecD5.LMS.S3.sum_e_zero
#print axioms H4P.SpecD5.LMS.S3.parseval_h
