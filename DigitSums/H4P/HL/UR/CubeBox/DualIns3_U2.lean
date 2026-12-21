import DigitSums.H4P.SpecHL

/-!
# DualIns3: the `U²` dual function is an `ℓ¹`-combination of characters

For `r = 2`, `dualFn 2 M g n = M⁻² Σ_{h₀,h₁} conj g(n+h₀) conj g(n+h₁) g(n+h₀+h₁)`.  Expanding
the last factor in characters of `ℤ/Mℤ` gives `dualFn 2 M g n = Σ_ξ c(ξ) χ(ξ n)` with
`c(ξ) = ĝ(-ξ) ǧ(-ξ)²`, and `Σ_ξ |c(ξ)| ≤ max |ĝ| · Σ |ǧ|² ≤ 1` (Parseval).

Here (no `sorry`), with `χ = ZMod.stdAddChar`:
* `chiZ_add`, `norm_chiZ`, `conj_chiZ`, `sum_chiZ_mul` (orthogonality);
* `fhat`, **`fourier_inv`** (inversion), **`parseval`**;
* **`dualFn_two_expand`**: `∃ c, Σ_ξ ‖c ξ‖ ≤ 1 ∧ ∀ n, dualFn 2 M g n = Σ_ξ c ξ · χ(ξ n)`
  for `‖g‖ ≤ 1`.
-/

open Finset

namespace H4P.HL.UR.DC.DualIns3

open H4P.SpecHL

noncomputable section

variable {M : ℕ} [NeZero M]

/-- the standard character `χ(j) = e(j/M)` of `ℤ/Mℤ`. -/
def chiZ (j : ZMod M) : ℂ := (ZMod.stdAddChar (N := M) j : ℂ)

theorem chiZ_add (a b : ZMod M) : chiZ (a + b) = chiZ a * chiZ b :=
  AddChar.map_add_eq_mul _ a b

theorem chiZ_zero : chiZ (0 : ZMod M) = 1 := AddChar.map_zero_eq_one _

theorem norm_chiZ (j : ZMod M) : ‖chiZ j‖ = 1 := by
  unfold chiZ; rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

theorem conj_chiZ (j : ZMod M) : starRingEnd ℂ (chiZ j) = chiZ (-j) := by
  unfold chiZ
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

theorem sum_chiZ_mul (m : ZMod M) :
    ∑ ξ : ZMod M, chiZ (ξ * m) = if m = 0 then (M : ℂ) else 0 := by
  unfold chiZ
  rw [AddChar.sum_mulShift m (ZMod.isPrimitive_stdAddChar M), ZMod.card]
  split_ifs <;> simp

/-- Fourier coefficient `ĝ(ξ) = M⁻¹ Σ_a g(a) χ(-ξa)`. -/
def fhat (g : ZMod M → ℂ) (ξ : ZMod M) : ℂ :=
  (M : ℂ)⁻¹ * ∑ a : ZMod M, g a * chiZ (-(ξ * a))

theorem M_ne_zero : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M

theorem sum_ite_mul_chi (F : ZMod M → ℂ) (m : ZMod M) :
    ∑ a : ZMod M, F a * (∑ ξ : ZMod M, chiZ (ξ * (m - a))) = (M : ℂ) * F m := by
  simp_rw [sum_chiZ_mul, sub_eq_zero]
  rw [Finset.sum_eq_single m]
  · simp [mul_comm]
  · intro a _ ha; rw [ite_eq_right_iff.mpr (fun h => absurd h.symm ha), mul_zero]
  · intro h; exact absurd (Finset.mem_univ m) h

/-- **Fourier inversion** on `ℤ/Mℤ`. -/
theorem fourier_inv (g : ZMod M → ℂ) (m : ZMod M) :
    g m = ∑ ξ : ZMod M, fhat g ξ * chiZ (ξ * m) := by
  have h1 : ∀ ξ : ZMod M, fhat g ξ * chiZ (ξ * m)
      = (M : ℂ)⁻¹ * ∑ a : ZMod M, g a * chiZ (ξ * (m - a)) := by
    intro ξ
    unfold fhat
    rw [mul_assoc, Finset.sum_mul]
    have : ∀ a : ZMod M, g a * chiZ (-(ξ * a)) * chiZ (ξ * m) = g a * chiZ (ξ * (m - a)) := by
      intro a
      rw [mul_assoc, ← chiZ_add, show -(ξ * a) + ξ * m = ξ * (m - a) by ring]
    simp_rw [this]
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [sum_ite_mul_chi g m, ← mul_assoc, inv_mul_cancel₀ M_ne_zero, one_mul]

theorem fhat_mul_conj (g : ZMod M → ℂ) (ξ : ZMod M) :
    fhat g ξ * starRingEnd ℂ (fhat g ξ)
      = (M : ℂ)⁻¹ * (M : ℂ)⁻¹ * ∑ a : ZMod M, ∑ c : ZMod M,
          g a * starRingEnd ℂ (g c) * chiZ (ξ * (c - a)) := by
  unfold fhat
  rw [map_mul, map_sum, map_inv₀, Complex.conj_natCast]
  rw [show ∀ A B C D : ℂ, A * B * (C * D) = A * C * (B * D) from fun A B C D => by ring]
  rw [Finset.sum_mul_sum]
  have : ∀ a c : ZMod M, g a * chiZ (-(ξ * a)) * starRingEnd ℂ (g c * chiZ (-(ξ * c)))
      = g a * starRingEnd ℂ (g c) * chiZ (ξ * (c - a)) := by
    intro a c
    rw [map_mul, conj_chiZ, mul_mul_mul_comm, ← chiZ_add,
      show -(ξ * a) + -(-(ξ * c)) = ξ * (c - a) by ring]
  simp_rw [this]

/-- **Parseval** on `ℤ/Mℤ`: `Σ_ξ |ĝ(ξ)|² = M⁻¹ Σ_a |g(a)|²`. -/
theorem parseval (g : ZMod M → ℂ) :
    ∑ ξ : ZMod M, ‖fhat g ξ‖ ^ 2 = (M : ℝ)⁻¹ * ∑ a : ZMod M, ‖g a‖ ^ 2 := by
  have key : ∑ ξ : ZMod M, fhat g ξ * starRingEnd ℂ (fhat g ξ)
      = (M : ℂ)⁻¹ * ∑ a : ZMod M, g a * starRingEnd ℂ (g a) := by
    simp_rw [fhat_mul_conj]
    rw [← Finset.mul_sum]
    have h3 : ∑ ξ : ZMod M, ∑ a : ZMod M, ∑ c : ZMod M,
          g a * starRingEnd ℂ (g c) * chiZ (ξ * (c - a))
        = ∑ a : ZMod M, ∑ c : ZMod M, g a * starRingEnd ℂ (g c) *
            ∑ ξ : ZMod M, chiZ (ξ * (c - a)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    have h4 : ∀ a : ZMod M, ∑ c : ZMod M, g a * starRingEnd ℂ (g c) *
        ∑ ξ : ZMod M, chiZ (ξ * (c - a)) = (M : ℂ) * (g a * starRingEnd ℂ (g a)) := by
      intro a
      simp_rw [sum_chiZ_mul, sub_eq_zero]
      rw [Finset.sum_eq_single a]
      · simp [mul_comm]
      · intro c _ hc; rw [ite_eq_right_iff.mpr (fun h => absurd h hc), mul_zero]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [h3]
    simp_rw [h4]
    rw [← Finset.mul_sum, ← mul_assoc, mul_assoc ((M : ℂ)⁻¹) ((M : ℂ)⁻¹),
      inv_mul_cancel₀ M_ne_zero, mul_one]
  have hn : ∀ z : ℂ, z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hn] at key
  have : ((∑ ξ : ZMod M, ‖fhat g ξ‖ ^ 2 : ℝ) : ℂ)
      = (((M : ℝ)⁻¹ * ∑ a : ZMod M, ‖g a‖ ^ 2 : ℝ) : ℂ) := by
    push_cast at key ⊢; rw [key]
  exact_mod_cast this


theorem norm_fhat_le (g : ZMod M → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (ξ : ZMod M) : ‖fhat g ξ‖ ≤ 1 := by
  unfold fhat
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have : ‖∑ a : ZMod M, g a * chiZ (-(ξ * a))‖ ≤ M := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a : ZMod M, ‖g a * chiZ (-(ξ * a))‖ ≤ ∑ _a : ZMod M, (1 : ℝ) :=
          Finset.sum_le_sum fun a _ => by rw [norm_mul, norm_chiZ, mul_one]; exact hg a
      _ = M := by simp [ZMod.card]
  calc (M : ℝ)⁻¹ * ‖∑ a : ZMod M, g a * chiZ (-(ξ * a))‖ ≤ (M : ℝ)⁻¹ * M :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 1 := inv_mul_cancel₀ hM.ne'

theorem sum_sq_fhat_le (g : ZMod M → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∑ ξ : ZMod M, ‖fhat g ξ‖ ^ 2 ≤ 1 := by
  rw [parseval]
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  calc (M : ℝ)⁻¹ * ∑ a : ZMod M, ‖g a‖ ^ 2 ≤ (M : ℝ)⁻¹ * ∑ _a : ZMod M, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
        have := hg a
        have h0 := norm_nonneg (g a)
        nlinarith
    _ = 1 := by simp [ZMod.card, inv_mul_cancel₀ hM.ne']

/-- the nonzero vertices of `{0,1}²`. -/
theorem filter_two :
    (Finset.univ.filter (fun ω : Fin 2 → Bool => ω ≠ fun _ => false)) =
      {![true, false], ![false, true], ![true, true]} := by decide

/-- `dualFn 2` written out. -/
theorem dualFn_two_eq (g : ZMod M → ℂ) (n : ZMod M) :
    dualFn 2 M g n = ((M : ℂ) ^ 2)⁻¹ * ∑ a : ZMod M, ∑ c : ZMod M,
      starRingEnd ℂ (g (n + a)) * starRingEnd ℂ (g (n + c)) * g (n + (a + c)) := by
  unfold dualFn
  rw [filter_two]
  congr 1
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finTwoArrowEquiv (ZMod M)) _ _ fun h => ?_
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  have w1 : cubeWeight (![true, false] : Fin 2 → Bool) = 1 := by decide
  have w2 : cubeWeight (![false, true] : Fin 2 → Bool) = 1 := by decide
  have w3 : cubeWeight (![true, true] : Fin 2 → Bool) = 2 := by decide
  have c1 : ∀ z : ℂ, conjPow 1 z = starRingEnd ℂ z := fun z => by
    unfold conjPow; simp
  have c2 : ∀ z : ℂ, conjPow 2 z = z := fun z => by
    unfold conjPow; simp
  rw [w1, w2, w3, c1, c1, c2]
  simp [dotZ, Fin.sum_univ_two, finTwoArrowEquiv]
  ring

/-- the `U²` dual function as an `ℓ¹`-combination of characters: the identity. -/
theorem dualFn_two_fourier (g : ZMod M → ℂ) (n : ZMod M) :
    dualFn 2 M g n = ∑ ξ : ZMod M,
      fhat g (-ξ) * fhat (fun a => starRingEnd ℂ (g a)) ξ ^ 2 * chiZ (ξ * n) := by
  rw [dualFn_two_eq]
  -- expand the last factor
  have hexp : ∀ a c : ZMod M, starRingEnd ℂ (g (n + a)) * starRingEnd ℂ (g (n + c)) *
      g (n + (a + c)) = ∑ η : ZMod M, fhat g η * chiZ (-(η * n)) *
        ((starRingEnd ℂ (g (n + a)) * chiZ (η * (n + a))) *
          (starRingEnd ℂ (g (n + c)) * chiZ (η * (n + c)))) := by
    intro a c
    rw [fourier_inv g (n + (a + c)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    have : chiZ (η * (n + (a + c))) = chiZ (-(η * n)) * (chiZ (η * (n + a)) * chiZ (η * (n + c))) := by
      rw [← chiZ_add, ← chiZ_add]; congr 1; ring
    rw [this]; ring
  simp_rw [hexp]
  -- swap the sums
  have hsw : ∑ a : ZMod M, ∑ c : ZMod M, ∑ η : ZMod M, fhat g η * chiZ (-(η * n)) *
        ((starRingEnd ℂ (g (n + a)) * chiZ (η * (n + a))) *
          (starRingEnd ℂ (g (n + c)) * chiZ (η * (n + c))))
      = ∑ η : ZMod M, fhat g η * chiZ (-(η * n)) *
          ((∑ a : ZMod M, starRingEnd ℂ (g (n + a)) * chiZ (η * (n + a))) *
            (∑ c : ZMod M, starRingEnd ℂ (g (n + c)) * chiZ (η * (n + c)))) := by
    calc _ = ∑ a : ZMod M, ∑ η : ZMod M, ∑ c : ZMod M, fhat g η * chiZ (-(η * n)) *
            ((starRingEnd ℂ (g (n + a)) * chiZ (η * (n + a))) *
              (starRingEnd ℂ (g (n + c)) * chiZ (η * (n + c)))) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun η _ => ?_
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
  rw [hsw, Finset.mul_sum]
  -- the shifted single sums
  have hshift : ∀ η : ZMod M, ∑ a : ZMod M, starRingEnd ℂ (g (n + a)) * chiZ (η * (n + a))
      = (M : ℂ) * fhat (fun a => starRingEnd ℂ (g a)) (-η) := by
    intro η
    unfold fhat
    rw [← mul_assoc, mul_inv_cancel₀ M_ne_zero, one_mul]
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_)
      (Equiv.sum_comp (Equiv.addLeft n) (fun a => starRingEnd ℂ (g a) * chiZ (-(-η * a))))
    simp only [Equiv.coe_addLeft]
    congr 2; ring
  simp_rw [hshift]
  rw [← Equiv.sum_comp (Equiv.neg (ZMod M)) (fun ξ => fhat g (-ξ) *
    fhat (fun a => starRingEnd ℂ (g a)) ξ ^ 2 * chiZ (ξ * n))]
  refine Finset.sum_congr rfl fun ξ' _ => ?_
  simp only [Equiv.neg_apply, neg_neg]
  rw [show -(ξ' * n) = -ξ' * n by ring]
  have hM2 : ((M : ℂ) ^ 2)⁻¹ * ((M : ℂ) * (M : ℂ)) = 1 := by
    rw [← sq, inv_mul_cancel₀ (pow_ne_zero 2 M_ne_zero)]
  calc _ = (((M : ℂ) ^ 2)⁻¹ * ((M : ℂ) * (M : ℂ))) *
          (fhat g ξ' * fhat (fun a => starRingEnd ℂ (g a)) (-ξ') ^ 2 * chiZ (-ξ' * n)) := by ring
    _ = _ := by rw [hM2, one_mul]

/-- **PROVED**: the `U²` dual function of a `1`-bounded `g` is an `ℓ¹`-combination, of mass
`≤ 1`, of the characters `n ↦ χ(ξ n)`. -/
theorem dualFn_two_expand (g : ZMod M → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∃ c : ZMod M → ℂ, ∑ ξ : ZMod M, ‖c ξ‖ ≤ 1 ∧
      ∀ n, dualFn 2 M g n = ∑ ξ : ZMod M, c ξ * chiZ (ξ * n) := by
  refine ⟨fun ξ => fhat g (-ξ) * fhat (fun a => starRingEnd ℂ (g a)) ξ ^ 2, ?_,
    fun n => dualFn_two_fourier g n⟩
  have hg' : ∀ x, ‖starRingEnd ℂ (g x)‖ ≤ 1 := fun x => by rw [Complex.norm_conj]; exact hg x
  calc ∑ ξ : ZMod M, ‖fhat g (-ξ) * fhat (fun a => starRingEnd ℂ (g a)) ξ ^ 2‖
      ≤ ∑ ξ : ZMod M, ‖fhat (fun a => starRingEnd ℂ (g a)) ξ‖ ^ 2 := by
        refine Finset.sum_le_sum fun ξ _ => ?_
        rw [norm_mul, norm_pow]
        have h1 := norm_fhat_le g hg (-ξ)
        have h2 : 0 ≤ ‖fhat (fun a => starRingEnd ℂ (g a)) ξ‖ ^ 2 := by positivity
        nlinarith [norm_nonneg (fhat g (-ξ))]
    _ ≤ 1 := sum_sq_fhat_le _ hg'

end

end H4P.HL.UR.DC.DualIns3

#print axioms H4P.HL.UR.DC.DualIns3.fourier_inv
#print axioms H4P.HL.UR.DC.DualIns3.parseval
#print axioms H4P.HL.UR.DC.DualIns3.dualFn_two_fourier
#print axioms H4P.HL.UR.DC.DualIns3.dualFn_two_expand
