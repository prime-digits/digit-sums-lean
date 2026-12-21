import Mathlib
import DigitSums.H4.Q13261.FKKernel
import DigitSums.H4.Q13261.FKFejer

/-!
# Q13313 / FKSetup: finitely supported measures on the circle, `I_{2r}(μ;H)`, and the Fejér expansion

A finite atomic measure on the circle `ℝ/ℤ` is given by a finite index type `ι`, points `x : ι → ℝ` and
weights `m : ι → ℝ` (non-negative in the theorems).  We have
`μ̂(h) = ∑ᵢ mᵢ e(-h xᵢ)` and
`I_{2r}(μ;H) = H⁻¹ ∑_{|h|<H} (1-|h|/H) |μ̂(h)|^{2r}`.

`I_expand`:  `I_{2r}(μ;H) = ∑_{p : Fin r → ι×ι} (∏_j m(p_j.1) m(p_j.2)) · Phi_H(∑_j (x(p_j.1) - x(p_j.2)))`.
(Paper 4: `H⁻² ∫ K_H(∑(α_j-β_j)) dμ^{⊗r}(α) dμ^{⊗r}(β)`.)
-/

namespace Q13313

open Finset Complex

variable {ι : Type*} [Fintype ι]

noncomputable def muHat (m x : ι → ℝ) (h : ℤ) : ℂ :=
  ∑ i, (m i : ℂ) * ee (-((h : ℝ) * x i))

/-- `I_{2r}(μ;H)` of the paper. -/
noncomputable def Imom (H r : ℕ) (m x : ι → ℝ) : ℝ :=
  (1 / (H : ℝ)) * ∑ h ∈ Ioo (-(H : ℤ)) H, (1 - |(h : ℝ)| / H) * ‖muHat m x h‖ ^ (2 * r)

lemma ee_sum {κ : Type*} (s : Finset κ) (t : κ → ℝ) : ∏ k ∈ s, ee (t k) = ee (∑ k ∈ s, t k) := by
  unfold ee
  rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum, Finset.sum_mul]

lemma muHat_sq (m x : ι → ℝ) (h : ℤ) :
    ((‖muHat m x h‖ ^ 2 : ℝ) : ℂ) =
      ∑ a : ι × ι, ((m a.1 * m a.2 : ℝ) : ℂ) * ee ((h : ℝ) * (-(x a.1 - x a.2))) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  unfold muHat
  rw [map_sum, sum_mul_sum, ← Finset.sum_product']
  refine sum_congr rfl fun a _ => ?_
  rw [map_mul, Complex.conj_ofReal, conj_ee]
  have : ee (-((h : ℝ) * x a.1)) * ee (-(-((h : ℝ) * x a.2))) =
      ee ((h : ℝ) * (-(x a.1 - x a.2))) := by
    rw [← ee_add]; congr 1; ring
  push_cast
  calc (m a.1 : ℂ) * ee (-((h : ℝ) * x a.1)) * ((m a.2 : ℂ) * ee (-(-((h : ℝ) * x a.2))))
      = (m a.1 : ℂ) * (m a.2 : ℂ) * (ee (-((h : ℝ) * x a.1)) * ee (-(-((h : ℝ) * x a.2)))) := by ring
    _ = _ := by rw [this]

lemma muHat_pow (m x : ι → ℝ) (h : ℤ) (r : ℕ) :
    ((‖muHat m x h‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ p : Fin r → ι × ι, ((∏ j, (m (p j).1 * m (p j).2) : ℝ) : ℂ) *
        ee ((h : ℝ) * (-(∑ j, (x (p j).1 - x (p j).2)))) := by
  have h1 : ((‖muHat m x h‖ ^ (2 * r) : ℝ) : ℂ) = (((‖muHat m x h‖ ^ 2 : ℝ) : ℂ)) ^ r := by
    rw [pow_mul]; push_cast; rfl
  rw [h1, muHat_sq]
  have h2 : ∀ w : ι × ι → ℂ, (∑ a, w a) ^ r = ∏ _j : Fin r, ∑ a, w a := by
    intro w; simp [Finset.prod_const]
  rw [h2, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun p _ => ?_
  rw [prod_mul_distrib, ee_sum, Complex.ofReal_prod]
  congr 2
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]

/-- Fejér expansion of `I_{2r}`. -/
theorem I_expand {H : ℕ} (hH : 1 ≤ H) (r : ℕ) (m x : ι → ℝ) :
    Imom H r m x = ∑ p : Fin r → ι × ι, (∏ j, (m (p j).1 * m (p j).2)) *
      Phi H (∑ j, (x (p j).1 - x (p j).2)) := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  apply Complex.ofReal_injective
  have step : ∀ h : ℤ, (((1 - |(h : ℝ)| / H) * ‖muHat m x h‖ ^ (2 * r) : ℝ) : ℂ) =
      ∑ p : Fin r → ι × ι, ((∏ j, (m (p j).1 * m (p j).2) : ℝ) : ℂ) *
        ((1 / (H : ℂ)) * (((H : ℂ) - ((|h| : ℤ) : ℂ)) *
          ee ((h : ℝ) * (-(∑ j, (x (p j).1 - x (p j).2)))))) := by
    intro h
    rw [Complex.ofReal_mul, muHat_pow, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    have : (((1 - |(h : ℝ)| / H : ℝ)) : ℂ) = (1 / (H : ℂ)) * ((H : ℂ) - ((|h| : ℤ) : ℂ)) := by
      have hc : ((|h| : ℤ) : ℂ) = ((|(h : ℝ)| : ℝ) : ℂ) := by
        rw [← Int.cast_abs]; norm_cast
      rw [hc]
      have : (H : ℂ) ≠ 0 := by exact_mod_cast hHpos.ne'
      push_cast
      field_simp
    rw [this]; ring
  unfold Imom
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  simp_rw [step]
  rw [Finset.sum_comm, Complex.ofReal_sum, Finset.mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, fejer_identity]
  rw [← Phi_neg H (∑ j, (x (p j).1 - x (p j).2))]
  unfold Phi
  push_cast
  ring

end Q13313
