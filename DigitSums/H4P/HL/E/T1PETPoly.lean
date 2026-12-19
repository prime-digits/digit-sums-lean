import DigitSums.H4P.HL.E.T1GVNInv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Roots

/-!
# T1PET (polynomials): `z`-degree, leading `z`-coefficients, and the van der Corput substitutions

Positions `P ∈ ℤ[z, h̃]` are viewed as polynomials in `z` over `ℤ[h̃]` via `optionEquivLeft`
(`zd` = `z`-degree, `zl` = leading `z`-coefficient). We record:
* `ZFree P ↔ zd P = 0`, and the ultrametric behaviour of `zd` / `zl` under subtraction;
* `shiftP t` (`z ↦ z + h̃_{s+t}`) and `liftP` preserve `zd` and (renamed) `zl`;
* `killP` (new variables `↦ 0`) is a left inverse of `shiftP t`, and preserves `ZFree`;
* the finite difference `shiftP 1 U - shiftP 0 U` is not `z`-free when `zd U ≥ 2`;
* `GK k P` (every homogeneous component of total degree `< k` is `z`-free) is preserved by the
  substitutions; it yields the lower bound `k - 1 ≤ deg` of the box directions.
-/

open Finset MvPolynomial

namespace H4P.HL.E.T1GVN

/-! ## `z` as the polynomial variable -/

/-- `ℤ[z, h̃_0, …, h̃_{s-1}] ≃ ℤ[h̃][z]`. -/
noncomputable abbrev phiZ (s : ℕ) : Pol s ≃ₐ[ℤ] Polynomial (MvPolynomial (Fin s) ℤ) :=
  optionEquivLeft ℤ (Fin s)

/-- The `z`-degree. -/
noncomputable def zd {s : ℕ} (P : Pol s) : ℕ := (phiZ s P).natDegree

/-- The leading `z`-coefficient. -/
noncomputable def zl {s : ℕ} (P : Pol s) : MvPolynomial (Fin s) ℤ := (phiZ s P).leadingCoeff

theorem zd_eq_degreeOf {s : ℕ} (P : Pol s) : zd P = P.degreeOf none :=
  natDegree_optionEquivLeft ℤ P

theorem zfree_iff {s : ℕ} (P : Pol s) : ZFree P ↔ zd P = 0 := by
  rw [zd_eq_degreeOf, degreeOf_eq_sup]
  constructor
  · intro h
    apply le_antisymm _ (Nat.zero_le _)
    exact Finset.sup_le fun m hm => (h m hm).le
  · intro h m hm
    have := Finset.le_sup (f := fun m : Option (Fin s) →₀ ℕ => m none) hm
    simp only [h] at this
    omega

theorem zd_le_totalDegree {s : ℕ} (P : Pol s) : zd P ≤ P.totalDegree := by
  rw [zd_eq_degreeOf]; exact degreeOf_le_totalDegree _ _

theorem zd_sub_le {s : ℕ} (P Q : Pol s) : zd (P - Q) ≤ max (zd P) (zd Q) := by
  unfold zd; rw [map_sub]; exact Polynomial.natDegree_sub_le _ _

theorem zd_add_le {s : ℕ} (P Q : Pol s) : zd (P + Q) ≤ max (zd P) (zd Q) := by
  unfold zd; rw [map_add]; exact Polynomial.natDegree_add_le _ _

theorem zd_neg {s : ℕ} (P : Pol s) : zd (-P) = zd P := by
  unfold zd; rw [map_neg, Polynomial.natDegree_neg]

theorem zd_sub_comm {s : ℕ} (P Q : Pol s) : zd (P - Q) = zd (Q - P) := by
  rw [← neg_sub, zd_neg]

theorem zd_mul_le {s : ℕ} (P Q : Pol s) : zd (P * Q) ≤ zd P + zd Q := by
  unfold zd; rw [map_mul]; exact Polynomial.natDegree_mul_le

/-- Strict ultrametric inequality. -/
theorem zd_sub_of_lt {s : ℕ} {P Q : Pol s} (h : zd Q < zd P) :
    zd (P - Q) = zd P ∧ zl (P - Q) = zl P := by
  unfold zd zl at *
  rw [map_sub]
  exact ⟨Polynomial.natDegree_sub_eq_left_of_natDegree_lt h,
    Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree h)⟩

theorem zd_sub_of_lt' {s : ℕ} {P Q : Pol s} (h : zd P < zd Q) : zd (P - Q) = zd Q := by
  rw [zd_sub_comm]; exact (zd_sub_of_lt h).1

/-- Equal degrees and leading coefficients: the degree drops. -/
theorem zd_sub_lt_of_zl {s : ℕ} {P Q : Pol s} (he : zd P = zd Q) (hl : zl P = zl Q)
    (h1 : 1 ≤ zd P) : zd (P - Q) < zd P := by
  unfold zd zl at *
  rw [map_sub]
  set p := phiZ s P
  set q := phiZ s Q
  by_cases h0 : p - q = 0
  · rw [h0, Polynomial.natDegree_zero]; omega
  have hle : (p - q).natDegree ≤ p.natDegree := by
    have := Polynomial.natDegree_sub_le p q; omega
  have hne : (p - q).natDegree ≠ p.natDegree := by
    intro heq
    have hc : (p - q).coeff p.natDegree = 0 := by
      rw [Polynomial.coeff_sub]
      have : q.coeff p.natDegree = q.leadingCoeff := by rw [he]; rfl
      rw [this]
      show p.leadingCoeff - q.leadingCoeff = 0
      rw [hl, sub_self]
    have : (p - q).leadingCoeff = 0 := by
      unfold Polynomial.leadingCoeff; rw [heq]; exact hc
    exact h0 (Polynomial.leadingCoeff_eq_zero.mp this)
  omega

/-- Equal degrees, different leading coefficients. -/
theorem zd_sub_of_zl_ne {s : ℕ} {P Q : Pol s} (he : zd P = zd Q) (hl : zl P ≠ zl Q) :
    zd (P - Q) = zd P ∧ zl (P - Q) = zl P - zl Q := by
  unfold zd zl at *
  rw [map_sub]
  set p := phiZ s P
  set q := phiZ s Q
  have hc : (p - q).coeff p.natDegree = p.leadingCoeff - q.leadingCoeff := by
    rw [Polynomial.coeff_sub]
    have : q.coeff p.natDegree = q.leadingCoeff := by rw [he]; rfl
    rw [this]; rfl
  have hne : (p - q).coeff p.natDegree ≠ 0 := by rw [hc]; exact sub_ne_zero.mpr hl
  have hle : (p - q).natDegree ≤ p.natDegree := by
    have := Polynomial.natDegree_sub_le p q; omega
  have hge : p.natDegree ≤ (p - q).natDegree := Polynomial.le_natDegree_of_ne_zero hne
  have heq : (p - q).natDegree = p.natDegree := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  rw [Polynomial.leadingCoeff, heq, hc]

/-! ## `z`-free polynomials -/

theorem zfree_zero {s : ℕ} : ZFree (0 : Pol s) := by
  rw [zfree_iff]; simp [zd]

theorem zfree_add {s : ℕ} {P Q : Pol s} (hP : ZFree P) (hQ : ZFree Q) : ZFree (P + Q) := by
  rw [zfree_iff] at *; have := zd_add_le P Q; omega

theorem zfree_sub {s : ℕ} {P Q : Pol s} (hP : ZFree P) (hQ : ZFree Q) : ZFree (P - Q) := by
  rw [zfree_iff] at *; have := zd_sub_le P Q; omega

theorem zfree_neg {s : ℕ} {P : Pol s} (hP : ZFree P) : ZFree (-P) := by
  rw [zfree_iff] at *; rw [zd_neg]; exact hP

theorem zfree_mul {s : ℕ} {P Q : Pol s} (hP : ZFree P) (hQ : ZFree Q) : ZFree (P * Q) := by
  rw [zfree_iff] at *; have := zd_mul_le P Q; omega

theorem phiZ_rename_some {s : ℕ} (c : MvPolynomial (Fin s) ℤ) :
    phiZ s (rename some c) = Polynomial.C c := by
  have : ((phiZ s : Pol s →+* Polynomial (MvPolynomial (Fin s) ℤ)).comp
      (rename (some : Fin s → Option (Fin s)) : MvPolynomial (Fin s) ℤ →ₐ[ℤ] Pol s).toRingHom) =
      Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [optionEquivLeft_C]
    · intro i; simp [optionEquivLeft_X_some]
  exact congrArg (fun f => f c) this

theorem zfree_rename_some {s : ℕ} (c : MvPolynomial (Fin s) ℤ) : ZFree (rename some c : Pol s) := by
  rw [zfree_iff, zd, phiZ_rename_some, Polynomial.natDegree_C]

theorem phiZ_symm_C {s : ℕ} (c : MvPolynomial (Fin s) ℤ) :
    (phiZ s).symm (Polynomial.C c) = rename some c := by
  rw [AlgEquiv.symm_apply_eq, phiZ_rename_some]

theorem zfree_iff_rename {s : ℕ} (P : Pol s) : ZFree P ↔ ∃ c, P = rename some c := by
  constructor
  · intro h
    rw [zfree_iff, zd] at h
    refine ⟨(phiZ s P).coeff 0, ?_⟩
    rw [← phiZ_symm_C, ← Polynomial.eq_C_of_natDegree_eq_zero h, AlgEquiv.symm_apply_apply]
  · rintro ⟨c, rfl⟩; exact zfree_rename_some c

theorem zfree_X_some {s : ℕ} (i : Fin s) : ZFree (X (some i) : Pol s) := by
  have := zfree_rename_some (X i : MvPolynomial (Fin s) ℤ); simpa using this

theorem zfree_C {s : ℕ} (a : ℤ) : ZFree (C a : Pol s) := by
  have := zfree_rename_some (C a : MvPolynomial (Fin s) ℤ); simpa using this

theorem zfree_aeval {s : ℕ} {σ : Type*} (f : σ → Pol s) (hf : ∀ i, ZFree (f i))
    (c : MvPolynomial σ ℤ) : ZFree (aeval f c) := by
  induction c using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact zfree_C a
  | add p q hp hq => rw [map_add]; exact zfree_add hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact zfree_mul hp (hf i)

/-- An algebra map sending the fine variables to `z`-free polynomials preserves `z`-freeness. -/
theorem zfree_map {s s' : ℕ} (g : Pol s →ₐ[ℤ] Pol s') (hg : ∀ i, ZFree (g (X (some i))))
    {P : Pol s} (hP : ZFree P) : ZFree (g P) := by
  obtain ⟨c, rfl⟩ := (zfree_iff_rename P).mp hP
  have : g (rename some c) = aeval (fun i => g (X (some i))) c := by
    rw [← AlgHom.comp_apply]
    congr 1
    apply MvPolynomial.algHom_ext
    intro i; simp
  rw [this]
  exact zfree_aeval _ hg c

/-- `z`-free polynomials vanish identically on monomials containing `z`. -/
theorem coeff_zfree {s : ℕ} {Z : Pol s} (hZ : ZFree Z) {m : Option (Fin s) →₀ ℕ} (hm : m none ≠ 0) :
    Z.coeff m = 0 := by
  by_contra h
  exact hm (hZ m (mem_support_iff.mpr h))

/-! ## The substitutions as polynomial maps in `z` -/

/-- A general substitution `z ↦ z + a`, `h̃_i ↦ f_i` (with `a, f_i` free of `z`). -/
noncomputable def subZ {s s' : ℕ} (f : Fin s → MvPolynomial (Fin s') ℤ) (a : MvPolynomial (Fin s') ℤ) :
    Pol s →ₐ[ℤ] Pol s' :=
  aeval fun o => Option.elim o (X none + rename some a) (fun i => rename some (f i))

theorem phiZ_subZ {s s' : ℕ} (f : Fin s → MvPolynomial (Fin s') ℤ) (a : MvPolynomial (Fin s') ℤ)
    (P : Pol s) :
    phiZ s' (subZ f a P) =
      (Polynomial.map (aeval f : MvPolynomial (Fin s) ℤ →ₐ[ℤ] _).toRingHom (phiZ s P)).comp
        (Polynomial.X + Polynomial.C a) := by
  have : ((phiZ s' : Pol s' →+* Polynomial (MvPolynomial (Fin s') ℤ)).comp (subZ f a).toRingHom) =
      (Polynomial.compRingHom (Polynomial.X + Polynomial.C a)).comp
        ((Polynomial.mapRingHom (aeval f : MvPolynomial (Fin s) ℤ →ₐ[ℤ] _).toRingHom).comp
          (phiZ s : Pol s →+* Polynomial (MvPolynomial (Fin s) ℤ))) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [subZ, optionEquivLeft_C]
    · intro o
      cases o with
      | none =>
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, subZ, aeval_X, Option.elim]
        simp [optionEquivLeft_X_none, phiZ_rename_some]
      | some i =>
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, subZ, aeval_X, Option.elim]
        simp [optionEquivLeft_X_some, phiZ_rename_some]
  exact congrArg (fun g => g P) this

theorem zd_subZ {s s' : ℕ} (f : Fin s → MvPolynomial (Fin s') ℤ) (a : MvPolynomial (Fin s') ℤ)
    (hf : Function.Injective (aeval f : MvPolynomial (Fin s) ℤ →ₐ[ℤ] _)) (P : Pol s) :
    zd (subZ f a P) = zd P ∧ zl (subZ f a P) = aeval f (zl P) := by
  unfold zd zl
  rw [phiZ_subZ]
  have hinj : Function.Injective (aeval f : MvPolynomial (Fin s) ℤ →ₐ[ℤ] _).toRingHom := hf
  refine ⟨?_, ?_⟩
  · rw [Polynomial.natDegree_comp, Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_X_add_C, mul_one]
  · rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; exact one_ne_zero),
      Polynomial.leadingCoeff_map_of_injective hinj, Polynomial.leadingCoeff_X_add_C, one_pow,
      mul_one]
    rfl

theorem shiftP_eq_subZ {s : ℕ} (t : Fin 2) :
    (shiftP t : Pol s →ₐ[ℤ] Pol (s + 2)) =
      subZ (fun i => X (Fin.castAdd 2 i)) (X (Fin.natAdd s t)) := by
  unfold shiftP subZ
  congr 1
  funext o; cases o <;> simp

theorem liftP_eq_subZ {s : ℕ} :
    (liftP : Pol s →ₐ[ℤ] Pol (s + 2)) = subZ (fun i => X (Fin.castAdd 2 i)) 0 := by
  unfold liftP subZ
  apply MvPolynomial.algHom_ext
  intro o; cases o <;> simp

theorem aeval_castAdd_injective (s : ℕ) :
    Function.Injective (aeval (fun i => X (Fin.castAdd 2 i)) :
      MvPolynomial (Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin (s + 2)) ℤ) := by
  have : (aeval (fun i => X (Fin.castAdd 2 i)) :
      MvPolynomial (Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin (s + 2)) ℤ) = rename (Fin.castAdd 2) := by
    apply MvPolynomial.algHom_ext; intro i; simp
  rw [this]
  exact rename_injective _ (Fin.castAdd_injective _ _)

theorem aeval_castAdd_eq (s : ℕ) :
    (aeval (fun i => X (Fin.castAdd 2 i)) :
      MvPolynomial (Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin (s + 2)) ℤ) = rename (Fin.castAdd 2) := by
  apply MvPolynomial.algHom_ext; intro i; simp

theorem zd_shiftP {s : ℕ} (t : Fin 2) (P : Pol s) :
    zd (shiftP t P) = zd P ∧ zl (shiftP t P) = rename (Fin.castAdd 2) (zl P) := by
  rw [shiftP_eq_subZ, ← aeval_castAdd_eq]
  exact zd_subZ _ _ (aeval_castAdd_injective s) P

theorem zd_liftP {s : ℕ} (P : Pol s) :
    zd (liftP P) = zd P ∧ zl (liftP P) = rename (Fin.castAdd 2) (zl P) := by
  rw [liftP_eq_subZ, ← aeval_castAdd_eq]
  exact zd_subZ _ _ (aeval_castAdd_injective s) P

theorem zfree_shiftP_iff {s : ℕ} (t : Fin 2) (P : Pol s) : ZFree (shiftP t P) ↔ ZFree P := by
  rw [zfree_iff, zfree_iff, (zd_shiftP t P).1]

theorem zfree_liftP_iff {s : ℕ} (P : Pol s) : ZFree (liftP P) ↔ ZFree P := by
  rw [zfree_iff, zfree_iff, (zd_liftP P).1]

theorem shiftP_X_none {s : ℕ} (t : Fin 2) :
    shiftP t (X none : Pol s) = X none + X (some (Fin.natAdd s t)) := by
  simp [shiftP]

theorem liftP_X_none {s : ℕ} : liftP (X none : Pol s) = X none := by
  simp [liftP]

/-- On `z`-free polynomials the two substitutions agree. -/
theorem shiftP_of_zfree {s : ℕ} (t : Fin 2) {Z : Pol s} (hZ : ZFree Z) : shiftP t Z = liftP Z := by
  obtain ⟨c, rfl⟩ := (zfree_iff_rename Z).mp hZ
  have h1 : (shiftP t : Pol s →ₐ[ℤ] Pol (s + 2)).comp (rename some) =
      (liftP : Pol s →ₐ[ℤ] Pol (s + 2)).comp (rename some) := by
    apply MvPolynomial.algHom_ext
    intro i; simp [shiftP, liftP]
  exact congrArg (fun g => g c) h1

/-- `z`-linear polynomials under the shift. -/
theorem shiftP_lin {s : ℕ} (t : Fin 2) {Z R : Pol s} (hZ : ZFree Z) (hR : ZFree R) :
    shiftP t (Z + X none * R) = liftP (Z + X none * R) + X (some (Fin.natAdd s t)) * liftP R := by
  rw [map_add, map_mul, shiftP_X_none, shiftP_of_zfree t hZ, shiftP_of_zfree t hR, map_add,
    map_mul, liftP_X_none]
  ring

/-! ## Killing the new variables -/

/-- New variables `↦ 0`. -/
noncomputable def killP {s : ℕ} : Pol (s + 2) →ₐ[ℤ] Pol s :=
  aeval fun o => Option.elim o (X none) fun i =>
    if h : (i : ℕ) < s then X (some ⟨i, h⟩) else 0

theorem killP_shiftP {s : ℕ} (t : Fin 2) (P : Pol s) : killP (shiftP t P) = P := by
  have : (killP : Pol (s + 2) →ₐ[ℤ] Pol s).comp (shiftP t) = AlgHom.id ℤ (Pol s) := by
    apply MvPolynomial.algHom_ext
    intro o
    cases o with
    | none => simp [killP, shiftP]
    | some i => simp [killP, shiftP]
  exact congrArg (fun g => g P) this

theorem killP_liftP {s : ℕ} (P : Pol s) : killP (liftP P) = P := by
  have : (killP : Pol (s + 2) →ₐ[ℤ] Pol s).comp liftP = AlgHom.id ℤ (Pol s) := by
    apply MvPolynomial.algHom_ext
    intro o
    cases o with
    | none => simp [killP, liftP]
    | some i => simp [killP, liftP]
  exact congrArg (fun g => g P) this

theorem zfree_killP {s : ℕ} {P : Pol (s + 2)} (hP : ZFree P) : ZFree (killP P) := by
  refine zfree_map _ (fun i => ?_) hP
  simp only [killP, aeval_X, Option.elim]
  split_ifs
  · exact zfree_X_some _
  · exact zfree_zero

/-- Two copies of different shifts are in the same class only if the originals are. -/
theorem zfree_of_shift_sub {s : ℕ} (t t' : Fin 2) {U V : Pol s}
    (h : ZFree (shiftP t U - shiftP t' V)) : ZFree (U - V) := by
  have := zfree_killP h
  rwa [map_sub, killP_shiftP, killP_shiftP] at this

theorem zfree_of_lift_sub_shift {s : ℕ} (t : Fin 2) {U V : Pol s}
    (h : ZFree (liftP U - shiftP t V)) : ZFree (U - V) := by
  have := zfree_killP h
  rwa [map_sub, killP_liftP, killP_shiftP] at this

/-! ## The finite difference -/

theorem natDegree_comp_add_one_sub {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (p : Polynomial R) (hp : 2 ≤ p.natDegree) :
    (p.comp (Polynomial.X + Polynomial.C 1) - p).natDegree ≠ 0 := by
  intro h0
  set q := p.comp (Polynomial.X + Polynomial.C 1) - p
  have hq := Polynomial.eq_C_of_natDegree_eq_zero h0
  set c := q.coeff 0
  have hstep : ∀ x : R, p.eval (x + 1) - p.eval x = c := by
    intro x
    have := congrArg (Polynomial.eval x) hq
    simpa [q, Polynomial.eval_comp] using this
  have hn : ∀ n : ℕ, p.eval (n : R) = p.eval 0 + n * c := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hstep n
      push_cast
      linear_combination this + ih
  set r := p - (Polynomial.C (p.eval 0) + Polynomial.C c * Polynomial.X)
  have hr : r = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (Nat.cast_injective (R := R)))
    rintro x ⟨n, rfl⟩
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, r, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, hn n]
    ring
  have hp' : p = Polynomial.C (p.eval 0) + Polynomial.C c * Polynomial.X := by
    rw [← sub_eq_zero]; exact hr
  have : p.natDegree ≤ 1 := by
    rw [hp']
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_C]; omega
    · exact (Polynomial.natDegree_C_mul_le c _).trans Polynomial.natDegree_X_le
  omega

/-- New variable `h̃_s ↦ 0`, `h̃_{s+1} ↦ 1`. -/
noncomputable def kill1P {s : ℕ} : Pol (s + 2) →ₐ[ℤ] Pol s :=
  aeval fun o => Option.elim o (X none) fun i =>
    if h : (i : ℕ) < s then X (some ⟨i, h⟩) else if (i : ℕ) = s then 0 else 1

theorem zfree_kill1P {s : ℕ} {P : Pol (s + 2)} (hP : ZFree P) : ZFree (kill1P P) := by
  refine zfree_map _ (fun i => ?_) hP
  simp only [kill1P, aeval_X, Option.elim]
  split_ifs
  · exact zfree_X_some _
  · exact zfree_zero
  · have := zfree_C (s := s) 1; simpa using this

theorem kill1P_shift0 {s : ℕ} (P : Pol s) : kill1P (shiftP 0 P) = P := by
  have : (kill1P : Pol (s + 2) →ₐ[ℤ] Pol s).comp (shiftP 0) = AlgHom.id ℤ (Pol s) := by
    apply MvPolynomial.algHom_ext
    intro o
    cases o with
    | none => simp [kill1P, shiftP]
    | some i => simp [kill1P, shiftP]
  exact congrArg (fun g => g P) this

theorem kill1P_shift1 {s : ℕ} (P : Pol s) : kill1P (shiftP 1 P) = subZ X 1 P := by
  have : (kill1P : Pol (s + 2) →ₐ[ℤ] Pol s).comp (shiftP 1) = subZ X 1 := by
    apply MvPolynomial.algHom_ext
    intro o
    cases o with
    | none =>
      simp [kill1P, shiftP, subZ]
    | some i => simp [kill1P, shiftP, subZ]
  exact congrArg (fun g => g P) this

/-- **The finite difference of a position of `z`-degree `≥ 2` depends on `z`.** -/
theorem not_zfree_shift_diff {s : ℕ} (U : Pol s) (hU : 2 ≤ zd U) :
    ¬ ZFree (shiftP 1 U - shiftP 0 U) := by
  intro h
  have h1 := zfree_kill1P h
  rw [map_sub, kill1P_shift1, kill1P_shift0, zfree_iff, zd, map_sub, phiZ_subZ] at h1
  have hX : (aeval X : MvPolynomial (Fin s) ℤ →ₐ[ℤ] MvPolynomial (Fin s) ℤ) = AlgHom.id ℤ _ := by
    apply MvPolynomial.algHom_ext; intro i; simp
  rw [hX] at h1
  have hm : Polynomial.map (AlgHom.id ℤ (MvPolynomial (Fin s) ℤ)).toRingHom (phiZ s U) = phiZ s U := by
    exact Polynomial.map_id
  rw [hm, map_one] at h1
  exact natDegree_comp_add_one_sub (phiZ s U) hU h1

/-! ## Low homogeneous components free of `z` -/

/-- Every homogeneous component of total degree `< k` is `z`-free. -/
def GK {s : ℕ} (k : ℕ) (P : Pol s) : Prop := ∀ n < k, ZFree (homogeneousComponent n P)

theorem GK_add {s k : ℕ} {P Q : Pol s} (hP : GK k P) (hQ : GK k Q) : GK k (P + Q) := by
  intro n hn; rw [map_add]; exact zfree_add (hP n hn) (hQ n hn)

theorem GK_sub {s k : ℕ} {P Q : Pol s} (hP : GK k P) (hQ : GK k Q) : GK k (P - Q) := by
  intro n hn; rw [map_sub]; exact zfree_sub (hP n hn) (hQ n hn)

theorem GK_of_zfree {s k : ℕ} {P : Pol s} (hP : ZFree P) : GK k P := by
  intro n _ m hm
  rw [support_homogeneousComponent, Finset.mem_filter] at hm
  exact hP m hm.1

theorem GK_of_isHomogeneous {s k : ℕ} {P : Pol s} (hP : P.IsHomogeneous k) : GK k P := by
  intro n hn
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hP), if_neg (by omega)]
  exact zfree_zero

theorem hc_aeval_deg1 {σ τ : Type*} (g : σ → MvPolynomial τ ℤ) (hg : ∀ i, (g i).IsHomogeneous 1)
    (n : ℕ) (P : MvPolynomial σ ℤ) :
    homogeneousComponent n (aeval g P) = aeval g (homogeneousComponent n P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    have h1 : (aeval g (monomial d c)).IsHomogeneous (1 * d.degree) :=
      (isHomogeneous_monomial c rfl).aeval g hg
    rw [one_mul] at h1
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr h1),
      homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial c rfl))]
    split_ifs <;> simp
  | add p q hp hq => simp only [map_add, hp, hq]

theorem GK_shiftP {s k : ℕ} (t : Fin 2) {P : Pol s} (hP : GK k P) : GK k (shiftP t P) := by
  intro n hn
  have : homogeneousComponent n (shiftP t P) = shiftP t (homogeneousComponent n P) := by
    unfold shiftP
    refine hc_aeval_deg1 _ (fun o => ?_) n P
    cases o with
    | none => exact (isHomogeneous_X _ _).add (isHomogeneous_X _ _)
    | some i => exact isHomogeneous_X _ _
  rw [this, zfree_shiftP_iff]
  exact hP n hn

theorem GK_liftP {s k : ℕ} {P : Pol s} (hP : GK k P) : GK k (liftP P) := by
  intro n hn
  unfold liftP
  rw [← rename_homogeneousComponent]
  have := (zfree_liftP_iff (homogeneousComponent n P)).mpr (hP n hn)
  exact this

/-! ## `z`-linear polynomials -/

/-- The embedding of the direction variables. -/
theorem not_zfree_lin {s s1 : ℕ} (E : Fin s1 → Option (Fin s)) (hE : Function.Injective E)
    (hEn : ∀ l, E l ≠ none) {Z : Pol s} (hZ : ZFree Z) {b : MvPolynomial (Fin s1) ℤ} (hb : b ≠ 0) :
    ∃ m : Option (Fin s) →₀ ℕ, m none ≠ 0 ∧ (Z + X none * rename E b).coeff m ≠ 0 ∧
      m.degree = b.totalDegree + 1 := by
  classical
  obtain ⟨m0, hm0, hdeg⟩ := Finset.exists_mem_eq_sup b.support (support_nonempty.mpr hb)
    (fun m => m.sum fun _ e => e)
  have hEm : (Finsupp.mapDomain E m0) none = 0 := by
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨l, hl⟩; exact hEn l hl
  refine ⟨Finsupp.single none 1 + Finsupp.mapDomain E m0, ?_, ?_, ?_⟩
  · simp [hEm]
  · rw [MvPolynomial.coeff_add, coeff_X_mul, coeff_rename_mapDomain _ hE,
      coeff_zfree hZ (by simp [hEm]), zero_add]
    exact mem_support_iff.mp hm0
  · rw [map_add, Finsupp.degree_single, Finsupp.degree_mapDomain, add_comm]
    congr 1
    show _ = b.support.sup _
    rw [hdeg]; rfl

theorem not_zfree_lin' {s s1 : ℕ} (E : Fin s1 → Option (Fin s)) (hE : Function.Injective E)
    (hEn : ∀ l, E l ≠ none) {Z : Pol s} (hZ : ZFree Z) {b : MvPolynomial (Fin s1) ℤ} (hb : b ≠ 0) :
    ¬ ZFree (Z + X none * rename E b) := by
  intro h
  obtain ⟨m, hm, hc, -⟩ := not_zfree_lin E hE hEn hZ hb
  exact hm (h m (mem_support_iff.mpr hc))

/-- The degree bounds on the `z`-coefficient of a `z`-linear difference. -/
theorem lin_bounds {s s1 d k : ℕ} (E : Fin s1 → Option (Fin s)) (hE : Function.Injective E)
    (hEn : ∀ l, E l ≠ none) {Z : Pol s} (hZ : ZFree Z) {b : MvPolynomial (Fin s1) ℤ} (hb : b ≠ 0)
    (hd : (Z + X none * rename E b).totalDegree ≤ d) (hk : GK k (Z + X none * rename E b)) :
    k - 1 ≤ b.totalDegree ∧ b.totalDegree ≤ d - 1 := by
  obtain ⟨m, hm, hc, hdeg⟩ := not_zfree_lin E hE hEn hZ hb
  have hle : m.degree ≤ (Z + X none * rename E b).totalDegree :=
    le_totalDegree (mem_support_iff.mpr hc)
  refine ⟨?_, by omega⟩
  by_contra hlt
  have hn : m.degree < k := by omega
  have h1 := hk m.degree hn
  apply hm
  apply h1
  rw [mem_support_iff, coeff_homogeneousComponent, if_pos rfl]
  exact hc

/-- Uniqueness of the `z`-coefficient. -/
theorem lin_unique {s s1 : ℕ} (E : Fin s1 → Option (Fin s)) (hE : Function.Injective E)
    (hEn : ∀ l, E l ≠ none) {Q : Pol s} {c c' : MvPolynomial (Fin s1) ℤ}
    (h : ZFree (Q - X none * rename E c)) (h' : ZFree (Q - X none * rename E c')) : c = c' := by
  by_contra hne
  have hb : c - c' ≠ 0 := sub_ne_zero.mpr hne
  have := zfree_sub h' h
  have e : Q - X none * rename E c' - (Q - X none * rename E c) = 0 + X none * rename E (c - c') := by
    rw [map_sub]; ring
  rw [e] at this
  exact not_zfree_lin' E hE hEn zfree_zero hb this

/-- A polynomial of `z`-degree `≤ 1` is `z`-linear. -/
theorem lin_of_zd_le_one {s : ℕ} (Q : Pol s) (h : zd Q ≤ 1) :
    ∃ (Z : Pol s) (c : MvPolynomial (Fin s) ℤ), ZFree Z ∧ Q = Z + X none * rename some c := by
  refine ⟨rename some ((phiZ s Q).coeff 0), (phiZ s Q).coeff 1, zfree_rename_some _, ?_⟩
  have e := Polynomial.eq_X_add_C_of_natDegree_le_one h
  have := congrArg (phiZ s).symm e
  rw [AlgEquiv.symm_apply_apply, map_add, map_mul, phiZ_symm_C, phiZ_symm_C] at this
  have hX : (phiZ s).symm Polynomial.X = X none := optionEquivLeft_symm_X ℤ (Fin s)
  rw [hX] at this
  refine this.trans ?_
  ring

end H4P.HL.E.T1GVN

#print axioms H4P.HL.E.T1GVN.not_zfree_shift_diff
#print axioms H4P.HL.E.T1GVN.lin_bounds
