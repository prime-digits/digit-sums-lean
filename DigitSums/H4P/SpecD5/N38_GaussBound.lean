import Mathlib
import DigitSums.H4P.SpecD5.N38_Ramanujan

/-! # `|τ(ψ̄)| ≤ √q` for every Dirichlet character (imprimitive included): Parseval trick (Q13045 r1)
`∑_{a mod q} |∑_x ψ(x)e(ax/q)|² = q ∑|ψ|² = qφ(q)`; for unit `a` the inner sum has modulus `|τ|`. -/

open Finset
open H4P.SpecD5.LMS.Arc

namespace H4P.SpecD5.LMS.Arc

lemma conj_std (q : ℕ) [NeZero q] (a : ZMod q) :
    (starRingEnd ℂ) (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply]
  rw [← Circle.coe_inv_eq_conj]; rfl

theorem parseval_gauss (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∑ a : ZMod q, ‖∑ x : ZMod q, χ x * ZMod.stdAddChar (x * a)‖ ^ 2
      = q * ∑ x : ZMod q, ‖χ x‖ ^ 2 := by
  have key : ∀ a : ZMod q, (((‖∑ x : ZMod q, χ x * ZMod.stdAddChar (x * a)‖ ^ 2 : ℝ)) : ℂ)
      = ∑ x : ZMod q, ∑ y : ZMod q, χ x * (starRingEnd ℂ) (χ y) * ZMod.stdAddChar (a * (x - y)) := by
    intro a
    set S : ℂ := ∑ x : ZMod q, χ x * ZMod.stdAddChar (x * a) with hS
    have h0 : (((‖S‖ ^ 2 : ℝ)) : ℂ) = S * (starRingEnd ℂ) S := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h0, hS, map_sum, sum_mul_sum]
    refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
    rw [map_mul (starRingEnd ℂ) (χ y), conj_std]
    have : ZMod.stdAddChar (a * (x - y)) = ZMod.stdAddChar (x * a) * ZMod.stdAddChar (-(y * a)) := by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [this]; ring
  have key2 : ∀ x y : ZMod q, ∑ a : ZMod q, ZMod.stdAddChar (a * (x - y)) = if x = y then (q : ℂ) else 0 := by
    intro x y
    rw [AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := q)) (x - y) (ZMod.isPrimitive_stdAddChar q)]
    simp [sub_eq_zero, ZMod.card]
  have h3 : (((∑ a : ZMod q, ‖∑ x : ZMod q, χ x * ZMod.stdAddChar (x * a)‖ ^ 2 : ℝ)) : ℂ)
      = ((q * ∑ x : ZMod q, ‖χ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [key]
    have e1 : ∑ a : ZMod q, ∑ x : ZMod q, ∑ y : ZMod q,
        χ x * (starRingEnd ℂ) (χ y) * ZMod.stdAddChar (a * (x - y))
        = ∑ x : ZMod q, ∑ y : ZMod q, ∑ a : ZMod q,
        χ x * (starRingEnd ℂ) (χ y) * ZMod.stdAddChar (a * (x - y)) := by
      rw [sum_comm]
      exact sum_congr rfl (fun x _ => sum_comm)
    rw [e1]
    have e2 : ∀ x y : ZMod q, ∑ a : ZMod q, χ x * (starRingEnd ℂ) (χ y) * ZMod.stdAddChar (a * (x - y))
        = χ x * (starRingEnd ℂ) (χ y) * (if x = y then (q : ℂ) else 0) := by
      intro x y; rw [← mul_sum, key2]
    simp_rw [e2]
    have e3 : ∀ x : ZMod q, ∑ y : ZMod q, χ x * (starRingEnd ℂ) (χ y) * (if x = y then (q : ℂ) else 0)
        = (q : ℂ) * (‖χ x‖ : ℂ) ^ 2 := by
      intro x
      rw [sum_eq_single x]
      · simp only [ite_true]
        rw [Complex.mul_conj']
        ring
      · intro y _ hy; simp [Ne.symm hy]
      · simp
    simp_rw [e3]
    push_cast
    rw [mul_sum]
  exact_mod_cast h3

/-- `GaussBound`, proved for all characters (imprimitive included). -/
theorem gaussBound : GaussBound := by
  intro q _ ψ
  set χ : DirichletCharacter ℂ q := ψ⁻¹ with hχ
  have hP := parseval_gauss q χ
  set U : Finset (ZMod q) := univ.filter (fun a => IsUnit a) with hU
  have hcard : 0 < (U.card : ℝ) := by
    have : (1 : ZMod q) ∈ U := by simp [hU]
    exact_mod_cast Finset.card_pos.mpr ⟨1, this⟩
  have hnorm : ∀ x : ZMod q, ‖χ x‖ ^ 2 = if IsUnit x then 1 else 0 := by
    intro x
    by_cases hx : IsUnit x
    · rw [if_pos hx]
      have := DirichletCharacter.unit_norm_eq_one χ hx.unit
      simp only [IsUnit.unit_spec] at this
      rw [this]; norm_num
    · rw [if_neg hx, MulChar.map_nonunit _ hx]; simp
  have hR : ∑ x : ZMod q, ‖χ x‖ ^ 2 = U.card := by
    simp_rw [hnorm]; rw [← sum_filter]; simp [hU]
  have hG : ∀ a ∈ U, ‖tau ψ‖ ^ 2 = ‖∑ x : ZMod q, χ x * ZMod.stdAddChar (x * a)‖ ^ 2 := by
    intro a ha
    have hau : IsUnit a := by simpa [hU] using ha
    have h1 := gaussSum_mulShift_eq χ ZMod.stdAddChar hau.unit
    have h2 : tau ψ = gaussSum χ ZMod.stdAddChar := rfl
    have h3 : gaussSum χ (AddChar.mulShift ZMod.stdAddChar (hau.unit : ZMod q))
        = ∑ x : ZMod q, χ x * ZMod.stdAddChar (x * a) := by
      unfold gaussSum; simp [AddChar.mulShift_apply, mul_comm]
    rw [h3] at h1
    rw [h1, h2, norm_mul]
    have : ‖χ⁻¹ (hau.unit : ZMod q)‖ = 1 := by
      have := DirichletCharacter.unit_norm_eq_one χ⁻¹ hau.unit
      simpa using this
    rw [this, one_mul]
  have hsub : ∑ a ∈ U, ‖∑ x : ZMod q, χ x * ZMod.stdAddChar (x * a)‖ ^ 2
      ≤ ∑ a : ZMod q, ‖∑ x : ZMod q, χ x * ZMod.stdAddChar (x * a)‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hL : ∑ a ∈ U, ‖∑ x : ZMod q, χ x * ZMod.stdAddChar (x * a)‖ ^ 2 = U.card * ‖tau ψ‖ ^ 2 := by
    rw [sum_congr rfl (fun a ha => (hG a ha).symm), sum_const, nsmul_eq_mul]
  rw [hL, hP, hR] at hsub
  have : ‖tau ψ‖ ^ 2 ≤ q := by
    have := hsub
    nlinarith
  calc ‖tau ψ‖ = Real.sqrt (‖tau ψ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt q := Real.sqrt_le_sqrt this

/-- **N3.8 `lem:arc`, conditional only on N3.6 (`SelbergNode`).** -/
theorem arc_lemma_of_selberg {C1 : ℝ} (hC1 : 0 ≤ C1) (hS : SelbergNode C1)
    (X U q : ℕ) [NeZero q] (hU : 2 ≤ U) (hUX : U ≤ X) (hqX : q ≤ X)
    (a : ℤ) (ha : Int.gcd a q = 1) (η : ℝ) (hη : |η| ≤ 1 / 2) :
    ∑ m ∈ range (4 * X + 1 + U),
        ‖H4P.HL.D.G10.Gw (Ioc X (4 * X)) (aSeq q a η) U m
          - ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ))
              * H4P.HL.D.G10.Gw (Ioc X (4 * X)) (tSeq η) U m‖ ^ 2
      ≤ (128 * Real.pi ^ 2 * C1 + 8) * q * X * U ^ 2 * (1 / U + |η|) * (Real.log (2 * X)) ^ 4 :=
  arc_lemma hC1 hS gaussBound gaussTrivial X U q hU hUX hqX a ha η hη

#print axioms H4P.SpecD5.LMS.Arc.arc_lemma_of_selberg


end H4P.SpecD5.LMS.Arc
