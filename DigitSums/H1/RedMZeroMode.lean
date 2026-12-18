import Mathlib
import DigitSums.H1.RedMParseval

/-!
# Zero Fourier mode of `prop:both`: the additive expansion and its fourth moment

Source: `/tmp/final/P1.tex`, proof of `prop:both`, paragraph "Zero Fourier mode", ll. 2181–2189:
"With `q = q₁`, `b = u b_{q₁}` and `x₀ = z b̄ mod q` the additive expansion is
`S_X(0,z,n) = q⁻¹ Σ_{h mod q} e_q(h x₀) |V_h|²`, `V_h = Σ*_x ψ(x/A) e_q(h x̄) e(αpnx)`
up to consistent signs. … Hence the mean square for this portion of `R_X` is at most
`≺ A⁻⁴ Σ_{h : d > A} |V_h|⁴`."

In `ZMod q` form, with `f(r)` the total weight of the `x` with `x̄ = r`:
* `correlation_eq`: `Σ_s f(s + x₀) conj f(s) = q⁻¹ Σ_h ψ(-h x₀) |f̂(h)|²` (the additive
  expansion; the text's "consistent signs" are the sign of `h`);
* `mean_square_partial`: for any set `H` of frequencies (a range of conductors),
  `Σ_{x₀} |q⁻¹ Σ_{h∈H} ψ(-h x₀) |f̂(h)|²|² = q⁻¹ Σ_{h∈H} |f̂(h)|⁴`. Averaged over `x₀` this is
  the text's `q⁻² Σ_{h∈H} |V_h|⁴`, which after the normalization `(Q/A²)²` is `≍ A⁻⁴ Σ |V_h|⁴`.

Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.RedM

variable {q : ℕ} [NeZero q]

/-- Additive expansion of a shifted correlation (`prop:both`, l. 2183). -/
theorem correlation_eq (f : ZMod q → ℂ) (x0 : ZMod q) :
    ∑ s, f (s + x0) * conj (f s)
      = (q : ℂ)⁻¹ * ∑ h, psi q (-(h * x0)) * ((‖fhat f h‖ ^ 2 : ℝ) : ℂ) := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have h1 : ∀ h r s : ZMod q, psi q (-(h * x0)) * (f r * conj (f s) * psi q (h * (r - s)))
      = f r * conj (f s) * psi q (h * (r - s - x0)) := by
    intro h r s
    have e : h * (r - s) + -(h * x0) = h * (r - s - x0) := by ring
    calc psi q (-(h * x0)) * (f r * conj (f s) * psi q (h * (r - s)))
        = f r * conj (f s) * (psi q (h * (r - s)) * psi q (-(h * x0))) := by ring
      _ = f r * conj (f s) * psi q (h * (r - s - x0)) := by
        rw [← AddChar.map_add_eq_mul, e]
  have hiff : ∀ r s : ZMod q, (r - s - x0 = 0 ↔ s = r - x0) := by
    intro r s; constructor
    · intro h; linear_combination -h
    · intro h; subst h; ring
  symm
  calc (q : ℂ)⁻¹ * ∑ h, psi q (-(h * x0)) * ((‖fhat f h‖ ^ 2 : ℝ) : ℂ)
      = (q : ℂ)⁻¹ * ∑ h : ZMod q, ∑ r, ∑ s, f r * conj (f s) * psi q (h * (r - s - x0)) := by
        refine congrArg ((q : ℂ)⁻¹ * ·) ?_
        refine Finset.sum_congr rfl (fun h _ => ?_)
        rw [normSq_fhat, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun s _ => h1 h r s)
    _ = (q : ℂ)⁻¹ * ∑ r, ∑ s, ∑ h : ZMod q, f r * conj (f s) * psi q (h * (r - s - x0)) := by
        refine congrArg ((q : ℂ)⁻¹ * ·) ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun r _ => Finset.sum_comm)
    _ = (q : ℂ)⁻¹ * ∑ r, ∑ s : ZMod q, f r * conj (f s) * (if s = r - x0 then (q : ℂ) else 0) := by
        refine congrArg ((q : ℂ)⁻¹ * ·) ?_
        refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun s _ => ?_))
        rw [← Finset.mul_sum, sum_psi]
        simp only [hiff]
    _ = (q : ℂ)⁻¹ * ∑ r, (q : ℂ) * (f r * conj (f (r - x0))) := by
        refine congrArg ((q : ℂ)⁻¹ * ·) ?_
        refine Finset.sum_congr rfl (fun r _ => ?_)
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
    _ = ∑ r, f r * conj (f (r - x0)) := by
        rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
    _ = ∑ s, f (s + x0) * conj (f s) := by
        symm
        apply Fintype.sum_equiv (Equiv.addRight x0)
        intro s
        simp only [Equiv.coe_addRight, add_sub_cancel_right]

/-- Parseval for a dual sum: `Σ_{x₀} |Σ_h G(h) ψ(-h x₀)|² = q Σ_h |G(h)|²`. -/
theorem dual_parseval (G : ZMod q → ℂ) :
    ∑ x0 : ZMod q, ‖∑ h, G h * psi q (-(h * x0))‖ ^ 2 = (q : ℝ) * ∑ h, ‖G h‖ ^ 2 := by
  rw [← parseval G]
  refine Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ (fun x0 => ?_)
  simp only [fhat, Equiv.neg_apply]
  refine congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [show -(h * x0) = -x0 * h by ring]

/-- **Zero-mode fourth moment** (`prop:both`, ll. 2186–2189). For any set `H` of frequencies,
`Σ_{x₀} |q⁻¹ Σ_{h∈H} ψ(-h x₀) |f̂(h)|²|² = q⁻¹ Σ_{h∈H} |f̂(h)|⁴`.

Rigor: proved in Lean (standard axioms). -/
theorem mean_square_partial (f : ZMod q → ℂ) (H : Finset (ZMod q)) :
    ∑ x0 : ZMod q, ‖(q : ℂ)⁻¹ * ∑ h ∈ H, psi q (-(h * x0)) * ((‖fhat f h‖ ^ 2 : ℝ) : ℂ)‖ ^ 2
      = (q : ℝ)⁻¹ * ∑ h ∈ H, ‖fhat f h‖ ^ 4 := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set G : ZMod q → ℂ := fun h => if h ∈ H then ((‖fhat f h‖ ^ 2 : ℝ) : ℂ) else 0 with hG
  have hsum : ∀ x0 : ZMod q, ∑ h ∈ H, psi q (-(h * x0)) * ((‖fhat f h‖ ^ 2 : ℝ) : ℂ)
      = ∑ h, G h * psi q (-(h * x0)) := by
    intro x0
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H)]
    have e1 : Finset.univ.filter (· ∈ H) = H := by ext h; simp
    have e2 : ∑ h ∈ Finset.univ.filter (fun h => ¬ h ∈ H), G h * psi q (-(h * x0)) = 0 := by
      apply Finset.sum_eq_zero; intro h hh
      simp only [Finset.mem_filter] at hh
      simp [hG, hh.2]
    rw [e1, e2, add_zero]
    refine Finset.sum_congr rfl (fun h hh => ?_)
    simp [hG, hh, mul_comm]
  simp_rw [norm_mul, mul_pow, hsum]
  rw [← Finset.mul_sum, dual_parseval]
  have hnorm : ‖(q : ℂ)⁻¹‖ = (q : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  rw [hnorm]
  have hG2 : ∑ h, ‖G h‖ ^ 2 = ∑ h ∈ H, ‖fhat f h‖ ^ 4 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H)]
    have e1 : Finset.univ.filter (· ∈ H) = H := by ext h; simp
    have e2 : ∑ h ∈ Finset.univ.filter (fun h => ¬ h ∈ H), ‖G h‖ ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro h hh
      simp only [Finset.mem_filter] at hh
      simp [hG, hh.2]
    rw [e1, e2, add_zero]
    refine Finset.sum_congr rfl (fun h hh => ?_)
    simp only [hG, hh, if_true, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]; ring
  rw [hG2]
  field_simp

end DigitSums.H1.RedM
