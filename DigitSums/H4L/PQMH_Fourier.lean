import DigitSums.H4L.PQMH_Defs
import DigitSums.H4L.PQMH_FourierAux

/-! # Q10117 / mixed_harm, step 3: pointwise `E_G` bound of the conditional draw mean
(PR "Quadratics": Fourier-expand the tents (8), truncate at `N0`, geometric sums, normalizer by
`H4.draw_normalizer`). -/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4L.PQMH

open H4 H4.Int H4.IntP H4.IntPQ

noncomputable section


/-- the unnormalized draw weight (8) of label `kk`, indexed by the base monomials. -/
def Aw (pc : PCtx) (kk : ℕ) (hh : Fin pc.base.H) (M p : ℕ) (c : ℤ) (t : ℕ) : ℝ :=
  ∏ α : Mon pc hh, max 0 (1 - dist1 ((pc.lab kk).fco hh M p c α.1 * t) / pc.base.dco hh α.1)

lemma dwt_eq_Aw (pc : PCtx) (kk : ℕ) (hh : Fin pc.base.H)
    (hmon : (pc.lab kk).monos hh = pc.base.monos hh) (M p : ℕ) (c : ℤ) (t : ℕ) :
    (pc.lab kk).dwt hh M p c t = Aw pc kk hh M p c t := by
  unfold Ctx.dwt Aw
  rw [hmon]
  exact (Finset.prod_coe_sort (pc.base.monos hh)
    (fun α => max 0 (1 - dist1 ((pc.lab kk).fco hh M p c α * t) / pc.base.dco hh α))).symm

/-- truncated tent series of monomial `α`. -/
def Bt (pc : PCtx) (kk : ℕ) (hh : Fin pc.base.H) (M p : ℕ) (c : ℤ) (N0 : ℕ) (α : Mon pc hh)
    (t : ℕ) : ℂ :=
  ∑ n ∈ Icc (-(N0:ℤ)) N0, ((pc.base.dco hh α.1 * ptentCoeff (pc.base.dco hh α.1) n : ℝ) : ℂ) *
    Spec.e (n * ((pc.lab kk).fco hh M p c α.1 * t))

lemma prod_Bt (pc : PCtx) (kk : ℕ) (hh : Fin pc.base.H) (M p : ℕ) (c : ℤ) (N0 : ℕ) (t : ℕ) :
    ∏ α, Bt pc kk hh M p c N0 α t =
      ∑ n ∈ nbox pc hh N0, (acoef pc hh n : ℂ) * Spec.e (nphase pc kk hh M p c n * t) := by
  unfold Bt nbox
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Finset.prod_mul_distrib, prod_e', acoef, nphase, Complex.ofReal_prod, Finset.sum_mul]
  congr 2
  refine Finset.sum_congr rfl (fun α _ => ?_)
  ring

lemma Aw_sub_prod_le (pc : PCtx) (kk : ℕ) (hh : Fin pc.base.H) (M p : ℕ) (c : ℤ) (N0 : ℕ)
    (hN0 : 1 ≤ N0)
    (hdco : ∀ α ∈ pc.base.monos hh, 0 < pc.base.dco hh α ∧ pc.base.dco hh α ≤ 1 / 2) (t : ℕ) :
    ‖((Aw pc kk hh M p c t : ℝ) : ℂ) - ∏ α, Bt pc kk hh M p c N0 α t‖ ≤
      ∑ α : Mon pc hh, 1 / (pc.base.dco hh α.1 * N0) := by
  unfold Aw
  rw [Complex.ofReal_prod]
  refine (norm_prod_sub_prod_le' _ _ _ (fun α _ => ?_) (fun α _ => ?_)).trans
    (Finset.sum_le_sum (fun α _ => ?_))
  · rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
    exact tent_le_one _ _ (hdco α.1 α.2).1
  · unfold Bt
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (le_of_eq ?_) (sum_Icc_coeff_le _ (hdco α.1 α.2).1 (hdco α.1 α.2).2 N0)
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [norm_mul, Complex.norm_real, norm_e, mul_one, Real.norm_of_nonneg
      (mul_nonneg (hdco α.1 α.2).1.le (ptentCoeff_nonneg _ _))]
  · exact tent_trunc _ (hdco α.1 α.2).1 (hdco α.1 α.2).2 N0 hN0 _


theorem acoef_nonneg (pc : PCtx) (hh : Fin pc.base.H) (n : Mon pc hh → ℤ)
    (hdco : ∀ α ∈ pc.base.monos hh, 0 < pc.base.dco hh α) : 0 ≤ acoef pc hh n :=
  Finset.prod_nonneg (fun α _ => mul_nonneg (hdco α.1 α.2).le (ptentCoeff_nonneg _ _))

theorem acoef_sum_le (pc : PCtx) (hh : Fin pc.base.H) (N0 : ℕ)
    (hdco : ∀ α ∈ pc.base.monos hh, 0 < pc.base.dco hh α ∧ pc.base.dco hh α ≤ 1 / 2) :
    ∑ n ∈ nbox pc hh N0, acoef pc hh n ≤ 1 := by
  unfold acoef nbox
  rw [← Finset.prod_univ_sum (fun _ => Icc (-(N0:ℤ)) N0)
    (fun (α : Mon pc hh) (n : ℤ) => pc.base.dco hh α.1 * ptentCoeff (pc.base.dco hh α.1) n)]
  exact Finset.prod_le_one₀
    (fun α _ => Finset.sum_nonneg (fun n _ =>
      mul_nonneg (hdco α.1 α.2).1.le (ptentCoeff_nonneg _ _)))
    (fun α _ => sum_Icc_coeff_le _ (hdco α.1 α.2).1 (hdco α.1 α.2).2 N0)

lemma num_bound (pc : PCtx) (kk : ℕ) (hh : Fin pc.base.H) (M p : ℕ) (c : ℤ) (β : ℝ)
    (N0 : ℕ) (hN0 : 1 ≤ N0) (δ0 : ℝ) (hδ0 : 0 < δ0) (hG : 1 ≤ pc.base.G hh)
    (hdco : ∀ α ∈ pc.base.monos hh, 0 < pc.base.dco hh α ∧ pc.base.dco hh α ≤ 1 / 2) :
    ‖∑ a ∈ range (pc.base.G hh), ((Aw pc kk hh M p c a : ℝ) : ℂ) * Spec.e (β * a)‖ ≤
      (pc.base.G hh : ℝ) * ((∑ n ∈ nbox pc hh N0, acoef pc hh n *
          (if δ0 < dist1 (β + nphase pc kk hh M p c n) then 0 else 1))
        + 1 / (2 * (pc.base.G hh : ℝ) * δ0)
        + ∑ α : Mon pc hh, 1 / (pc.base.dco hh α.1 * N0)) := by
  set G := pc.base.G hh with hGdef
  set E := ∑ α : Mon pc hh, 1 / (pc.base.dco hh α.1 * N0) with hE
  set P : ℕ → ℂ := fun t => ∏ α, Bt pc kk hh M p c N0 α t with hPdef
  have hsplit : ∑ a ∈ range G, ((Aw pc kk hh M p c a : ℝ) : ℂ) * Spec.e (β * a) =
      ∑ a ∈ range G, P a * Spec.e (β * a) +
      ∑ a ∈ range G, (((Aw pc kk hh M p c a : ℝ) : ℂ) - P a) * Spec.e (β * a) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun a _ => by ring)
  have h2 : ‖∑ a ∈ range G, (((Aw pc kk hh M p c a : ℝ) : ℂ) - P a) * Spec.e (β * a)‖
      ≤ G * E := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a ∈ range G, ‖(((Aw pc kk hh M p c a : ℝ) : ℂ) - P a) * Spec.e (β * a)‖
        ≤ ∑ a ∈ range G, E := Finset.sum_le_sum (fun a _ => by
          rw [norm_mul, norm_e, mul_one]; exact Aw_sub_prod_le pc kk hh M p c N0 hN0 hdco a)
      _ = G * E := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1eq : ∑ a ∈ range G, P a * Spec.e (β * a) = ∑ n ∈ nbox pc hh N0,
      (acoef pc hh n : ℂ) * ∑ a ∈ range G, Spec.e ((β + nphase pc kk hh M p c n) * a) := by
    simp only [hPdef, prod_Bt, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [mul_assoc, ← wi_e_add]; congr 2; ring
  set S1 := ∑ n ∈ nbox pc hh N0, acoef pc hh n *
    (if δ0 < dist1 (β + nphase pc kk hh M p c n) then 0 else 1) with hS1
  have hhalf : 0 ≤ 1 / (2 * δ0) := by positivity
  have h1 : ‖∑ a ∈ range G, P a * Spec.e (β * a)‖ ≤ G * S1 + 1 / (2 * δ0) := by
    rw [h1eq]
    refine (norm_sum_le _ _).trans ?_
    have hac := acoef_sum_le pc hh N0 hdco
    calc ∑ n ∈ nbox pc hh N0, ‖(acoef pc hh n : ℂ) *
          ∑ a ∈ range G, Spec.e ((β + nphase pc kk hh M p c n) * a)‖
        ≤ ∑ n ∈ nbox pc hh N0, ((G : ℝ) * (acoef pc hh n *
            (if δ0 < dist1 (β + nphase pc kk hh M p c n) then 0 else 1)) +
            1 / (2 * δ0) * acoef pc hh n) := by
          refine Finset.sum_le_sum (fun n _ => ?_)
          have hn0 := acoef_nonneg pc hh n (fun α hα => (hdco α hα).1)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hn0]
          have hg := norm_sum_range_e_le (β + nphase pc kk hh M p c n) δ0 hδ0 G
          have hpos := mul_nonneg hhalf hn0
          split_ifs at hg ⊢ with hd
          · have := mul_le_mul_of_nonneg_left hg hn0
            simp only [mul_zero, zero_add]; linarith
          · have := mul_le_mul_of_nonneg_left hg hn0
            simp only [mul_one]; linarith
      _ = G * S1 + 1 / (2 * δ0) * ∑ n ∈ nbox pc hh N0, acoef pc hh n := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ G * S1 + 1 / (2 * δ0) := by nlinarith
  have hG0 : (0:ℝ) < G := by exact_mod_cast hG
  have hGh : (G:ℝ) * (1 / (2 * G * δ0)) = 1 / (2 * δ0) := by field_simp
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [mul_add, mul_add, hGh]
  linarith

/-- pointwise bound: `T ≤ C_n (∑_{|n|≤N0} a_n 1[‖β + n·f‖ ≤ δ0] + 1/(2Gδ0) + ∑_α 1/(δ_α N0))`. -/
theorem Tm_fourier (pc : PCtx) (kk : ℕ) (hh : Fin pc.base.H)
    (hmon : (pc.lab kk).monos hh = pc.base.monos hh) (M p : ℕ) (c : ℤ) (β : ℝ)
    (N0 : ℕ) (hN0 : 1 ≤ N0) (δ0 : ℝ) (hδ0 : 0 < δ0) (hG : 1 ≤ pc.base.G hh)
    (hdco : ∀ α ∈ pc.base.monos hh, 0 < pc.base.dco hh α ∧ pc.base.dco hh α ≤ 1 / 2) :
    Tm pc kk hh M p c β ≤ Cn pc hh *
      ((∑ n ∈ nbox pc hh N0, acoef pc hh n *
          (if δ0 < dist1 (β + nphase pc kk hh M p c n) then 0 else 1))
        + 1 / (2 * (pc.base.G hh : ℝ) * δ0)
        + ∑ α : Mon pc hh, 1 / (pc.base.dco hh α.1 * N0)) := by
  have hZdef : ∀ a, (pc.lab kk).dlaw hh M p c a = Aw pc kk hh M p c a /
      ∑ t ∈ range (pc.base.G hh), Aw pc kk hh M p c t := by
    intro a; unfold Ctx.dlaw; simp only [dwt_eq_Aw pc kk hh hmon]; rfl
  have hnorm : (pc.base.G hh : ℝ) ≤ Cn pc hh * ∑ t ∈ range (pc.base.G hh), Aw pc kk hh M p c t :=
    normalizer_gen (ι := Mon pc hh) _ hG (fun α => (pc.lab kk).fco hh M p c α.1)
      (fun α => pc.base.dco hh α.1) (fun α => hdco α.1 α.2)
  have hnum := num_bound pc kk hh M p c β N0 hN0 δ0 hδ0 hG hdco
  have hTm : Tm pc kk hh M p c β = (∑ t ∈ range (pc.base.G hh), Aw pc kk hh M p c t)⁻¹ *
      ‖∑ a ∈ range (pc.base.G hh), ((Aw pc kk hh M p c a : ℝ) : ℂ) * Spec.e (β * a)‖ := by
    unfold Tm; simp only [hZdef]
    have hZnn : 0 ≤ ∑ t ∈ range (pc.base.G hh), Aw pc kk hh M p c t :=
      Finset.sum_nonneg (fun t _ => Finset.prod_nonneg (fun _ _ => le_max_left _ _))
    rw [← Real.norm_of_nonneg (inv_nonneg.mpr hZnn), ← Complex.norm_real, ← norm_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    push_cast; ring
  rw [hTm]
  have hZnn : 0 ≤ ∑ t ∈ range (pc.base.G hh), Aw pc kk hh M p c t :=
    Finset.sum_nonneg (fun t _ => Finset.prod_nonneg (fun _ _ => le_max_left _ _))
  generalize hZ : (∑ t ∈ range (pc.base.G hh), Aw pc kk hh M p c t) = Z at hnorm hZnn
  generalize hN : ‖∑ a ∈ range (pc.base.G hh), ((Aw pc kk hh M p c a : ℝ) : ℂ) *
    Spec.e (β * a)‖ = N at hnum
  have hX : 0 ≤ (∑ n ∈ nbox pc hh N0, acoef pc hh n *
          (if δ0 < dist1 (β + nphase pc kk hh M p c n) then 0 else 1))
        + 1 / (2 * (pc.base.G hh : ℝ) * δ0)
        + ∑ α : Mon pc hh, 1 / (pc.base.dco hh α.1 * N0) := by
    have h1 : 0 ≤ ∑ n ∈ nbox pc hh N0, acoef pc hh n *
          (if δ0 < dist1 (β + nphase pc kk hh M p c n) then 0 else 1) :=
      Finset.sum_nonneg (fun n _ => mul_nonneg
        (acoef_nonneg pc hh n (fun α hα => (hdco α hα).1)) (by split_ifs <;> norm_num))
    have h3 : 0 ≤ ∑ α : Mon pc hh, 1 / (pc.base.dco hh α.1 * N0) :=
      Finset.sum_nonneg (fun α _ => by have := (hdco α.1 α.2).1; positivity)
    have h2 : 0 ≤ 1 / (2 * (pc.base.G hh : ℝ) * δ0) := by positivity
    linarith
  generalize (∑ n ∈ nbox pc hh N0, acoef pc hh n *
          (if δ0 < dist1 (β + nphase pc kk hh M p c n) then 0 else 1))
        + 1 / (2 * (pc.base.G hh : ℝ) * δ0)
        + ∑ α : Mon pc hh, 1 / (pc.base.dco hh α.1 * N0) = X at hnum hX ⊢
  have hG0 : (0:ℝ) < pc.base.G hh := by exact_mod_cast hG
  have hZ0 : 0 < Z := by
    rcases hZnn.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hnorm; linarith
  rw [inv_mul_le_iff₀ hZ0]
  calc N ≤ (pc.base.G hh : ℝ) * X := hnum
    _ ≤ (Cn pc hh * Z) * X := mul_le_mul_of_nonneg_right hnorm hX
    _ = Z * (Cn pc hh * X) := by ring

end

end H4L.PQMH
