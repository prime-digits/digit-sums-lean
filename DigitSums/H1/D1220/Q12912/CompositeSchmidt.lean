import DigitSums.H1.D1220.Q12912.CompositeBias

namespace Q12409
open DigitSums.H1.StructDecomp

/-- Composite modulus `r ≤ b`, prime `p ∣ r`: digit bias of `e(Q/r)` gives `Q mod p = f0 + ∑ A_j B_j`
(`A_j` linear, `B_j, f0` quadratic, `R ≤ 9(a+1)`). Same wrapper as the prime case with the
composite uniform-rank bound. -/
theorem digit_cubic_bias_to_schmidt_lin_comp {p r n b : ℕ} [Fact p.Prime] [NeZero r] (hpr : p ∣ r)
    (hrb : r ≤ b)
    (A3 : Fin n → Fin n → Fin n → ℤ) (A2 : Fin n → Fin n → ℤ) (A1 : Fin n → ℤ) (A0 : ℤ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hbias : δ * (b : ℝ) ^ n ≤
      ‖∑ x : Fin n → Fin b, ee (((cubQ A3 A2 A1 A0 (dv x) : ℤ) : ℝ) / r)‖)
    (R₁ R₂ a : ℕ)
    (hR₁ : ((1 - (r : ℝ) * (1 / (b : ℝ)) ^ 4) +
      (r : ℝ) * (1 / (b : ℝ)) ^ 4 * (1 - (1 / (b : ℝ)) ^ 4)) ^ (R₁ + 1) ≤ δ ^ 4 / 2)
    (hR₂ : (1 - (1 / (b : ℝ)) ^ 2) ^ (R₂ + 1) ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2)
    (ha : ((p : ℝ) ^ a)⁻¹ ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2 * ((p : ℝ) ^ R₂)⁻¹) :
    ∃ (R : ℕ) (f0 : (Fin n → ZMod p) → ZMod p) (A B : Fin R → (Fin n → ZMod p) → ZMod p),
      R ≤ 9 * (a + 1) ∧ IsQuadZMod f0 ∧ (∀ j, IsLinZMod (A j)) ∧ (∀ j, IsQuadZMod (B j)) ∧
      ∀ y, cubQ (fun s t u => (A3 s t u : ZMod p)) (fun s t => (A2 s t : ZMod p))
        (fun s => (A1 s : ZMod p)) (A0 : ZMod p) y = f0 y + ∑ j : Fin R, A j y * B j y := by
  classical
  have hU := digit_cubic_bias_to_uniform_rank_comp hpr hrb A3 A2 A1 A0 δ hδ hbias R₁ R₂ hR₁ hR₂
  set a3 : Fin n → Fin n → Fin n → ZMod p := fun s t u => (A3 s t u : ZMod p)
  set a2 : Fin n → Fin n → ZMod p := fun s t => (A2 s t : ZMod p)
  set a1 : Fin n → ZMod p := fun s => (A1 s : ZMod p)
  set a0 : ZMod p := (A0 : ZMod p)
  let M : (Fin n → ZMod p) →ₗ[ZMod p] Matrix (Fin n) (Fin n) (ZMod p) :=
    (LinearMap.toMatrix' : ((Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)) ≃ₗ[ZMod p] _).toLinearMap
      ∘ₗ (TL a3).flip
  have hMrank : ∀ k, (M k).rank = Module.finrank (ZMod p) (LinearMap.range ((TL a3).flip k)) := by
    intro k
    have hML : Matrix.toLin' (M k) = (TL a3).flip k := Matrix.toLin'_toMatrix' _
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.toLin'_apply']
    exact congrArg (fun f : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) =>
      Module.finrank (ZMod p) (LinearMap.range f)) hML
  have hMvec : ∀ k z, (M k).mulVec z = (TL a3).flip k z := by
    intro k z
    rw [← Matrix.toLin'_apply]
    simp only [M, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Matrix.toLin'_toMatrix']
  have havg : ((p : ℝ) ^ a)⁻¹ ≤ ((p : ℝ) ^ n)⁻¹ * ∑ x : Fin n → ZMod p,
      ((p : ℝ) ^ (M x).rank)⁻¹ := by
    refine le_trans ha (le_trans hU (le_of_eq ?_))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hMrank]
  obtain ⟨W, hcodim, hvan⟩ := trilinear_analytic_to_vanishing_subspace M havg
  have hcub : IsCubicZMod (cubQ a3 a2 a1 a0) :=
    ⟨a0, a1, a2, a3, fun x => by simp only [cubQ]; ring⟩
  have hD3 : ∀ x y z : Fin n → ZMod p,
      dDeriv (dDeriv (dDeriv (cubQ a3 a2 a1 a0) x) y) z 0 = ∑ v, Tsym a3 x y v * z v := by
    intro x y z
    have h2 : ∀ w : Fin n → ZMod p, dDeriv (dDeriv (cubQ a3 a2 a1 a0) x) y w =
        (∑ v, Tsym a3 y x v * w v) + Ccst a3 a2 y x := by
      intro w
      have := second_diff_cubic a3 a2 a1 a0 y x w
      simp only [dDeriv]
      rw [← this, show w + y + x = w + x + y by abel]
      ring
    simp only [dDeriv] at h2 ⊢
    rw [h2 (0 + z), h2 0]
    simp only [zero_add, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    rw [add_sub_cancel_right]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Tsym_comm]
  have hvan' : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W,
      dDeriv (dDeriv (dDeriv (cubQ a3 a2 a1 a0) x) y) z 0 = 0 := by
    intro x hx y hy z hz
    rw [hD3]
    have := hvan x hx z hz y hy
    rw [hMvec] at this
    simp only [LinearMap.flip_apply, TL_apply, dotProduct] at this
    rw [← this]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  exact cubic_vanishing_subspace_to_schmidt_lin hcub W hcodim hvan'

end Q12409
