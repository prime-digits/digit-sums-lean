import DigitSums.H1.D1220.B3PCFL2
import DigitSums.H1.D1220.B3Fejer

/-!
# D1220 / (b3): Q13198, Stage A of PCF-6: Fejér majorant of the near set along a progression

For a window `d1(x_t) < η ≤ 1/(2J)` at the points `x_t = (k0 + P t + c)/D`, `t < L`:
`#{t : near} ≤ (π²/(4J²)) Σ_{a,b<J} ‖Σ_{t<L} e((a-b) P t / D)‖`.
No Fourier coefficients are needed: the Fejér majorant is `(π²/4J)·‖Σ_a e(xa)‖²/J` and `‖·‖²` is expanded.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

/-- `‖Σ_a e(xa)‖² = Re Σ_{a,b} e(x(a-b))` (as a real number). -/
theorem norm_sq_ep_sum (J : ℕ) (x : ℝ) :
    ‖∑ a ∈ range J, ep (x * a)‖ ^ 2 =
      (∑ a ∈ range J, ∑ b ∈ range J, ep (x * ((a : ℝ) - b))).re := by
  have h := congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z := ∑ a ∈ range J, ep (x * a)))
  rw [Complex.ofReal_re] at h
  rw [Complex.sq_norm, h]
  rw [mul_comm, map_sum, Finset.sum_mul_sum]
  simp only [conj_ep]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← ep_add]
  congr 1
  ring

theorem near_count_fejer (D P k0 L J : ℕ) (hJ : 1 ≤ J) (hD : 0 < D) (c η : ℝ)
    (hη : η ≤ 1 / (2 * (J : ℝ))) :
    (((range L).filter
      (fun t : ℕ => d1 ((((k0 + P * t : ℕ) : ℝ) + c) / D) < η)).card : ℝ) ≤
      Real.pi ^ 2 / (4 * (J : ℝ) ^ 2) *
        ∑ a ∈ range J, ∑ b ∈ range J,
          ‖∑ t ∈ range L, ep (((a : ℝ) - b) * (P : ℝ) / D * t)‖ := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  set xt : ℕ → ℝ := fun t => (((k0 + P * t : ℕ) : ℝ) + c) / D with hxt
  set f : ℕ → ℝ := fun t => Real.pi ^ 2 / (4 * J) * (‖∑ a ∈ range J, ep (xt t * a)‖ ^ 2 / J)
    with hf
  have hind : (((range L).filter (fun t : ℕ => d1 (xt t) < η)).card : ℝ) ≤ ∑ t ∈ range L, f t := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs with h
    · simpa using fejer_lower J hJ (xt t) (by linarith [h])
    · simp only [Nat.cast_zero]
      positivity
  refine hind.trans ?_
  have hexp : ∀ t, f t = Real.pi ^ 2 / (4 * (J : ℝ) ^ 2) *
      (∑ a ∈ range J, ∑ b ∈ range J, ep (xt t * ((a : ℝ) - b))).re := by
    intro t
    rw [hf]
    simp only
    rw [norm_sq_ep_sum]
    field_simp
  simp_rw [hexp]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Complex.re_sum, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := range L)]
  rw [Complex.re_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  refine (Complex.re_le_norm _).trans (le_of_eq ?_)
  have : ∀ t ∈ range L, ep (xt t * ((a : ℝ) - b)) =
      ep ((((k0 : ℝ) + c) / D) * ((a : ℝ) - b)) * ep ((((a : ℝ) - b) * (P : ℝ) / D) * t) := by
    intro t _
    rw [← ep_add]
    congr 1
    rw [hxt]
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, norm_mul, norm_ep, one_mul]

end D1220.B3
