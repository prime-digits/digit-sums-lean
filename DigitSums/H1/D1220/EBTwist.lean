import Mathlib

/-!
# D1220.EB — twisted exponential sums reduce to untwisted ones (Gauss-sum reduction)

Paper 1 v4.3, l. 1423: the minor-arc estimate [digitsII (3.5)–(3.7)] (Vinogradov,
[IK Thm 13.6]) is stated for the *untwisted* `S(α) = Σ Λ(m) e(mα)`, but the paper applies it to
`Σ Λ(m) λ(m) e(mα)` with `λ` primitive mod `q̃ ≤ D`.  For primitive `λ` the Gauss-sum expansion
`λ(m) τ(λ̄) = Σ_{c mod q̃} λ̄(c) e(mc/q̃)` (valid for *all* `m`, since `λ` is primitive) gives

  `√q̃ · |Σ_m a_m λ(m) e(mα)| ≤ Σ_{c mod q̃} |Σ_m a_m e(m(α + c/q̃))|`        (`twist_le`)

for arbitrary weights `a_m`.  So a twisted minor-arc bound follows from the untwisted one at the
shifted frequencies `α + c/q̃`; these lie on minor arcs of level `P/q̃ ≥ P/D = P^{15/16}`
(`shift_minor`), so the loss is at most `√q̃ · P^{1/32}`, which the `P^{-3/8}` saving absorbs.
-/

open Finset Complex
open scoped BigOperators

noncomputable section

namespace D1220.EB

/-- `e(x) = exp(2π i x)`. -/
def eAdd (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- `Σ_{m<N} a_m e(mα)`. -/
def expSum (a : ℕ → ℂ) (N : ℕ) (α : ℝ) : ℂ := ∑ m ∈ range N, a m * eAdd (m * α)

lemma eAdd_add (x y : ℝ) : eAdd (x + y) = eAdd x * eAdd y := by
  unfold eAdd; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma norm_eAdd (x : ℝ) : ‖eAdd x‖ = 1 := by
  unfold eAdd
  rw [Complex.norm_exp]
  simp

lemma stdAddChar_mul_nat {q : ℕ} [NeZero q] (m : ℕ) (c : ZMod q) :
    (ZMod.stdAddChar ((m : ZMod q) * c) : ℂ) = eAdd ((m : ℝ) * ((c.val : ℝ) / q)) := by
  have h : ((m : ZMod q) * c) = (((m * c.val : ℕ) : ℤ) : ZMod q) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.stdAddChar_coe]
  unfold eAdd; congr 1; push_cast; ring

/-- Gauss-sum expansion of a primitive character: `χ(m) τ(χ⁻¹) = Σ_c χ⁻¹(c) e(mc/q)`. -/
lemma char_mul_gauss {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (m : ℕ) :
    χ m * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ c : ZMod q, χ⁻¹ c * eAdd ((m : ℝ) * ((c.val : ℝ) / q)) := by
  have h := gaussSum_mulShift_of_isPrimitive (ZMod.stdAddChar (N := q)) hχ.inv (m : ZMod q)
  rw [inv_inv] at h
  rw [← h]
  unfold gaussSum
  refine sum_congr rfl fun c _ => ?_
  rw [AddChar.mulShift_apply, stdAddChar_mul_nat]

/-- **Twisted-to-untwisted reduction.** For `χ` primitive mod `q` and any weights `a`,
`√q |Σ_{m<N} a_m χ(m) e(mα)| ≤ Σ_{c mod q} |Σ_{m<N} a_m e(m(α + c/q))|`. -/
theorem twist_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (a : ℕ → ℂ) (N : ℕ) (α : ℝ) :
    Real.sqrt q * ‖∑ m ∈ range N, a m * χ m * eAdd (m * α)‖ ≤
      ∑ c : ZMod q, ‖expSum a N (α + (c.val : ℝ) / q)‖ := by
  have hτ : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ = Real.sqrt q :=
    DirichletCharacter.norm_gaussSum_stdAddChar hχ.inv
  have key : (∑ m ∈ range N, a m * χ m * eAdd (m * α)) * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ c : ZMod q, χ⁻¹ c * expSum a N (α + (c.val : ℝ) / q) := by
    rw [sum_mul]
    have h1 : ∀ m ∈ range N, a m * χ m * eAdd (m * α) * gaussSum χ⁻¹ ZMod.stdAddChar =
        ∑ c : ZMod q, χ⁻¹ c * (a m * eAdd (m * (α + (c.val : ℝ) / q))) := by
      intro m _
      rw [mul_assoc (a m), mul_comm (χ m), mul_assoc, mul_assoc, char_mul_gauss hχ, mul_sum,
        mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_add, eAdd_add]; ring
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun c _ => ?_
    unfold expSum
    rw [mul_sum]
  calc Real.sqrt q * ‖∑ m ∈ range N, a m * χ m * eAdd (m * α)‖
      = ‖(∑ m ∈ range N, a m * χ m * eAdd (m * α)) * gaussSum χ⁻¹ ZMod.stdAddChar‖ := by
        rw [norm_mul, hτ, mul_comm]
    _ = ‖∑ c : ZMod q, χ⁻¹ c * expSum a N (α + (c.val : ℝ) / q)‖ := by rw [key]
    _ ≤ ∑ c : ZMod q, ‖χ⁻¹ c * expSum a N (α + (c.val : ℝ) / q)‖ := norm_sum_le _ _
    _ ≤ ∑ c : ZMod q, ‖expSum a N (α + (c.val : ℝ) / q)‖ := by
        refine sum_le_sum fun c _ => ?_
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)

/-- Corollary: a uniform untwisted bound `B` on the shifted frequencies gives the twisted bound
`√q · B` (the loss in the minor arcs is `√q̃ ≤ D^{1/2} = P^{1/32}`). -/
theorem twist_le_of_unif {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (a : ℕ → ℂ) (N : ℕ) (α B : ℝ)
    (hB : ∀ c : ZMod q, ‖expSum a N (α + (c.val : ℝ) / q)‖ ≤ B) :
    ‖∑ m ∈ range N, a m * χ m * eAdd (m * α)‖ ≤ Real.sqrt q * B := by
  have h := twist_le hχ a N α
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hsum : ∑ c : ZMod q, ‖expSum a N (α + (c.val : ℝ) / q)‖ ≤ q * B := by
    refine (sum_le_sum fun c _ => hB c).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]
    congr 1
    have : (univ : Finset (ZMod q)).card = q := by
      rw [card_univ]; exact ZMod.card q
    exact_mod_cast this
  have hsq : (q : ℝ) * B = Real.sqrt q * (Real.sqrt q * B) := by
    rw [← mul_assoc, Real.mul_self_sqrt hq.le]
  have h2 : Real.sqrt q * ‖∑ m ∈ range N, a m * χ m * eAdd (m * α)‖ ≤
      Real.sqrt q * (Real.sqrt q * B) := (h.trans hsum).trans (le_of_eq hsq)
  exact le_of_mul_le_mul_left h2 hs

/-- The shifted frequencies stay on minor arcs at level `P/q`: if `α + c/q` lies within
`R/(vN)` of `a/v` (`v ≤ P/q`), then `α` lies within `R q/(v' N)` of a fraction `a'/v'` with
`v' = v q ≤ P` (`a' = a q − c v`). -/
theorem shift_minor (α : ℝ) (q c v N : ℕ) (a : ℤ) (R : ℝ) (hq : 0 < q) (hv : 0 < v) (hN : 0 < N)
    (h : |α + (c : ℝ) / q - (a : ℝ) / v| ≤ R / (v * N)) :
    |α - ((a * q - c * v : ℤ) : ℝ) / ((v * q : ℕ) : ℝ)| ≤ R * q / ((v * q : ℕ) * N) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : α - ((a * q - c * v : ℤ) : ℝ) / ((v * q : ℕ) : ℝ) = α + (c : ℝ) / q - (a : ℝ) / v := by
    push_cast; field_simp; ring
  have e2 : R * q / ((v * q : ℕ) * N) = R / (v * N) := by
    push_cast; field_simp
  rw [e1, e2]; exact h

end D1220.EB
