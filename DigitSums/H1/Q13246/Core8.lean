import Mathlib
import DigitSums.H1.Q13206.Spec
import DigitSums.H1.Q13246.Defs
import DigitSums.H1.Q13246.Euler
import DigitSums.H1.Q13246.HalfNum
import DigitSums.H1.Q13246.Core1
import DigitSums.H1.Q13246.Core2
import DigitSums.H1.Q13246.Core4
import DigitSums.H1.Q13246.Core5
import DigitSums.H1.Q13246.Core7

open Real MeasureTheory
noncomputable section
namespace DigitSums.H1.Q13246

/-- equivalence `Fin b × ℤ ≃ ℤ`, `(j,m) ↦ m*b + j`. -/
def finIntEquiv (b : ℕ) [NeZero b] : Fin b × ℤ ≃ ℤ :=
  (Equiv.prodComm (Fin b) ℤ).trans (Int.divModEquiv b).symm

theorem finIntEquiv_apply (b : ℕ) [NeZero b] (j : Fin b) (m : ℤ) :
    finIntEquiv b (j, m) = m * b + j := by
  simp [finIntEquiv]

theorem reindex_sum (b : ℕ) (hb : 0 < b) (f : ℤ → ℝ) (hf : Summable f) :
    ∑ j ∈ Finset.range b, ∑' m : ℤ, f ((j : ℤ) + m * b) = ∑' k : ℤ, f k := by
  haveI : NeZero b := ⟨hb.ne'⟩
  have h1 : HasSum (fun p : Fin b × ℤ => f (finIntEquiv b p)) (∑' k : ℤ, f k) :=
    ((finIntEquiv b).hasSum_iff).2 hf.hasSum
  have hfib : ∀ j : Fin b, HasSum (fun m : ℤ => f (finIntEquiv b (j, m)))
      (∑' m : ℤ, f ((j : ℤ) + m * b)) := by
    intro j
    have hinj : Function.Injective (fun m : ℤ => (finIntEquiv b (j, m))) := by
      intro m m' h
      have := (finIntEquiv b).injective h
      simpa using this
    have hs : Summable (fun m : ℤ => f (finIntEquiv b (j, m))) :=
      hf.comp_injective (i := fun m : ℤ => finIntEquiv b (j, m)) hinj
    have : (fun m : ℤ => f (finIntEquiv b (j, m))) = fun m : ℤ => f ((j : ℤ) + m * b) := by
      funext m; rw [finIntEquiv_apply]; congr 1; ring
    rw [← this]
    exact hs.hasSum
  have h2 := h1.prod_fiberwise hfib
  have h3 := h2.tsum_eq
  rw [tsum_fintype] at h3
  rw [← h3]
  exact (Finset.sum_range (fun j : ℕ => ∑' m : ℤ, f ((j : ℤ) + m * b)))


theorem wgt_pos (b : ℕ) (hb : 1 ≤ b) (j : ℕ) (hj : j < b) (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) :
    0 < DigitSums.H1.Q13206.Spec.wgt b j y := by
  have hpi := Real.pi_pos
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hj' : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
  have hx0 : 0 < (y + j) / b := by positivity
  have hx1 : (y + j) / b < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hsx : 0 < Real.sin (π * ((y + j) / b)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hsy : 0 < Real.sin (π * y) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  unfold DigitSums.H1.Q13206.Spec.wgt DigitSums.H1.Q13206.Spec.zf
  rw [if_neg hsx.ne']
  rw [abs_of_pos hsy, abs_of_pos hsx]
  positivity

theorem negMulLog_sq (w : ℝ) (hw : 0 < w) :
    Real.negMulLog (w ^ 2) = 2 * (w ^ 2 * Real.log (1 / w)) := by
  simp only [Real.negMulLog, Real.log_pow, one_div, Real.log_inv]
  push_cast; ring

theorem Hent_le (b : ℕ) (hb : 1 ≤ b) (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) :
    2 * DigitSums.H1.Q13206.Spec.Hent b y ≤ ∑' k : ℤ, Real.negMulLog (qk y k) := by
  have hsum := summable_negMulLog_qk y hy0 hy1
  have h1 : 2 * DigitSums.H1.Q13206.Spec.Hent b y =
      ∑ j ∈ Finset.range b, Real.negMulLog (DigitSums.H1.Q13206.Spec.wgt b j y ^ 2) := by
    unfold DigitSums.H1.Q13206.Spec.Hent
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [negMulLog_sq _ (wgt_pos b hb j (Finset.mem_range.1 hj) y hy0 hy1)]
  rw [h1, ← reindex_sum b hb _ hsum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjb : j < b := Finset.mem_range.1 hj
  have hHS := wgt_sq_hasSum_unit b hb j y hy0 hy1
  have hinj : Function.Injective (fun m : ℤ => (j : ℤ) + m * b) := by
    intro m m' h
    have hb0 : (b : ℤ) ≠ 0 := by exact_mod_cast hb.trans_lt' Nat.zero_lt_one |>.ne'
    have : m * b = m' * b := by simpa using h
    exact mul_right_cancel₀ hb0 this
  have hs2 : Summable (fun m : ℤ => Real.negMulLog (qk y ((j : ℤ) + m * b))) :=
    hsum.comp_injective (i := fun m : ℤ => (j : ℤ) + m * b) hinj
  exact negMulLog_tsum_le (fun m : ℤ => qk y ((j : ℤ) + m * b))
    (fun m => qk_nonneg _ _) (fun m => qk_le_one y hy0 hy1 _) hHS hs2


theorem entropy_symm (y : ℝ) :
    ∑' k : ℤ, Real.negMulLog (qk (1 - y) k) = ∑' k : ℤ, Real.negMulLog (qk y k) := by
  obtain ⟨e, he⟩ : ∃ e : ℤ ≃ ℤ, ∀ k, e k = -k + (-1) :=
    ⟨(Equiv.neg ℤ).trans (Equiv.addRight (-1 : ℤ)), fun k => rfl⟩
  refine Eq.trans ?_ (Equiv.tsum_eq e (fun k : ℤ => Real.negMulLog (qk y k)))
  refine tsum_congr fun k => ?_
  have h1 : Real.sin (π * (1 - y)) ^ 2 = Real.sin (π * y) ^ 2 := by
    rw [mul_sub, mul_one, Real.sin_pi_sub]
  have hq : qk (1 - y) k = qk y (e k) := by
    unfold qk
    rw [he]
    push_cast
    rw [h1]
    congr 1
    ring
  rw [hq]

theorem small_angle_entropy_all (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) :
    ∑' k : ℤ, Real.negMulLog (qk y k) ≤
      (1 - 4 / π ^ 2) * Real.sin (π * y) ^ 2 * Real.log (1 / Real.sin (π * y) ^ 2) +
        2.47 * Real.sin (π * y) ^ 2 := by
  rcases le_or_gt y (1 / 2) with h | h
  · exact small_angle_entropy y hy0 h
  · have := small_angle_entropy (1 - y) (by linarith) (by linarith)
    rw [entropy_symm] at this
    have h1 : Real.sin (π * (1 - y)) ^ 2 = Real.sin (π * y) ^ 2 := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [h1] at this
    exact this

theorem half_entropy_le : ∑' k : ℤ, Real.negMulLog (qk (1 / 2) k) ≤ 1.581 := by
  have := H_half_le.2
  have e : (fun k : ℤ => Real.negMulLog (qk (1 / 2) k)) =
      fun k : ℤ => Real.negMulLog (1 / (π ^ 2 * ((k : ℝ) + 1 / 2) ^ 2)) := by
    funext k; rw [qk_half]
  rw [e]; exact this

/-- the pointwise bound `2 H(y) ≤ G(sin² πy)` -/
theorem Hent_bound (b : ℕ) (hb : 1 ≤ b) (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) :
    2 * DigitSums.H1.Q13206.Spec.Hent b y ≤
      min 1.581 ((1 - 4 / π ^ 2) * Real.sin (π * y) ^ 2 * Real.log (1 / Real.sin (π * y) ^ 2) +
        2.47 * Real.sin (π * y) ^ 2) := by
  have h1 := Hent_le b hb y hy0 hy1
  rw [le_min_iff]
  constructor
  · exact le_trans h1 (le_trans (cross_entropy_le y hy0 hy1) half_entropy_le)
  · exact le_trans h1 (small_angle_entropy_all y hy0 hy1)

end DigitSums.H1.Q13246
end
