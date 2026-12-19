import DigitSums.H4P.HL.E.T1GVNBox

/-!
# T1GVN (scaling): the box steps `P(Wh)` as polynomials in `h`, padded to `s₀` variables

`scaleW W P = P(W·)` coefficientwise (`coeff_scaleW`), `padP` renames into `Fin s₀`; the family
`padP (scaleW W P)` is `PolyFamOK` with `C_box = d` once `A ≥ max |coeff P|` (`polyFamOK_pad`).
-/

open Finset MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R9
open H4P.HL.E.R9f.CFZBox H4P.HL.E.T1Dens

namespace H4P.HL.E.T1GVN

variable {s1 : ℕ}

/-- `P(W x)` with the coefficients written out. -/
noncomputable def scaleW (W : ℕ) (P : MvPolynomial (Fin s1) ℤ) : MvPolynomial (Fin s1) ℤ :=
  ∑ t ∈ P.support, monomial t ((W : ℤ) ^ (t.sum fun _ e => e) * P.coeff t)

theorem coeff_scaleW (W : ℕ) (P : MvPolynomial (Fin s1) ℤ) (t : Fin s1 →₀ ℕ) :
    (scaleW W P).coeff t = (W : ℤ) ^ (t.sum fun _ e => e) * P.coeff t := by
  classical
  unfold scaleW
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, mul_zero]

theorem mem_support_scaleW (W : ℕ) (hW : 1 ≤ W) (P : MvPolynomial (Fin s1) ℤ)
    (t : Fin s1 →₀ ℕ) : t ∈ (scaleW W P).support ↔ t ∈ P.support := by
  rw [mem_support_iff, mem_support_iff, coeff_scaleW]
  have : (W : ℤ) ^ (t.sum fun _ e => e) ≠ 0 := pow_ne_zero _ (by omega)
  constructor
  · intro h h'; exact h (by rw [h', mul_zero])
  · intro h h'; exact h ((mul_eq_zero.mp h').resolve_left this)

theorem totalDegree_scaleW (W : ℕ) (hW : 1 ≤ W) (P : MvPolynomial (Fin s1) ℤ) :
    (scaleW W P).totalDegree = P.totalDegree := by
  have : (scaleW W P).support = P.support := Finset.ext (mem_support_scaleW W hW P)
  unfold totalDegree; rw [this]

theorem scaleW_ne_zero (W : ℕ) (hW : 1 ≤ W) (P : MvPolynomial (Fin s1) ℤ) (hP : P ≠ 0) :
    scaleW W P ≠ 0 := by
  intro h
  apply hP
  ext t
  have := coeff_scaleW W P t
  rw [h, AddMonoidAlgebra.coeff_zero] at this
  have hne : (W : ℤ) ^ (t.sum fun _ e => e) ≠ 0 := pow_ne_zero _ (by omega)
  rw [AddMonoidAlgebra.coeff_zero]
  exact ((mul_eq_zero.mp this.symm).resolve_left hne)

theorem eval_scaleW (W : ℕ) (hW : 1 ≤ W) (P : MvPolynomial (Fin s1) ℤ) (h : Fin s1 → ℤ) :
    eval h (scaleW W P) = eval (fun l => (W : ℤ) * h l) P := by
  have hs : (scaleW W P).support = P.support := Finset.ext (mem_support_scaleW W hW P)
  rw [eval_eq, eval_eq, hs]
  refine sum_congr rfl fun t _ => ?_
  rw [coeff_scaleW]
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  unfold Finsupp.sum
  ring

/-- The padding into `s₀ ≥ s₁` variables. -/
noncomputable def padP {s0 : ℕ} (hs : s1 ≤ s0) (P : MvPolynomial (Fin s1) ℤ) :
    MvPolynomial (Fin s0) ℤ :=
  rename (Fin.castLE hs) P

theorem eval_padP {s0 : ℕ} (hs : s1 ≤ s0) (P : MvPolynomial (Fin s1) ℤ) (h : Fin s0 → ℤ) :
    eval h (padP hs P) = eval (fun l => h (Fin.castLE hs l)) P := by
  unfold padP; rw [eval_rename]; rfl

theorem padP_ne_zero {s0 : ℕ} (hs : s1 ≤ s0) (P : MvPolynomial (Fin s1) ℤ) (hP : P ≠ 0) :
    padP hs P ≠ 0 := by
  intro h; apply hP
  exact rename_injective _ (Fin.castLE_injective hs) (by rw [map_zero]; exact h)

theorem totalDegree_padP {s0 : ℕ} (hs : s1 ≤ s0) (P : MvPolynomial (Fin s1) ℤ) :
    (padP hs P).totalDegree = P.totalDegree := by
  classical
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  rcases P.support.eq_empty_or_nonempty with he | hne
  · have : P = 0 := by
      ext t; rw [AddMonoidAlgebra.coeff_zero]; exact notMem_support_iff.mp (by rw [he]; exact notMem_empty t)
    subst this; simp
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image P.support (fun t => t.sum fun _ e => e) hne
  have hdeg : P.totalDegree = t.sum fun _ e => e := by
    unfold totalDegree
    exact le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun s => s.sum fun _ e => e) ht)
  rw [hdeg]
  have hmem : Finsupp.mapDomain (Fin.castLE hs) t ∈ (padP hs P).support := by
    rw [mem_support_iff]; unfold padP
    rw [coeff_rename_mapDomain _ (Fin.castLE_injective hs)]
    exact mem_support_iff.mp ht
  have := le_totalDegree hmem
  rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at this

theorem abs_coeff_padP_le {s0 : ℕ} (hs : s1 ≤ s0) (P : MvPolynomial (Fin s1) ℤ) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ t, |(P.coeff t : ℝ)| ≤ B) (t : Fin s0 →₀ ℕ) :
    |((padP hs P).coeff t : ℝ)| ≤ B := by
  classical
  by_cases h : ∃ u : Fin s1 →₀ ℕ, Finsupp.mapDomain (Fin.castLE hs) u = t
  · obtain ⟨u, rfl⟩ := h
    unfold padP
    rw [coeff_rename_mapDomain _ (Fin.castLE_injective hs)]
    exact hB u
  · unfold padP
    rw [coeff_rename_eq_zero _ _ _ (fun u hu => absurd ⟨u, hu⟩ h)]
    simpa using hB0

/-- The coefficient size `∑ |coeff|` of a polynomial. -/
noncomputable def cmax (P : MvPolynomial (Fin s1) ℤ) : ℕ := ∑ t ∈ P.support, (P.coeff t).natAbs

theorem abs_coeff_le_cmax (P : MvPolynomial (Fin s1) ℤ) (t : Fin s1 →₀ ℕ) :
    |(P.coeff t : ℝ)| ≤ cmax P := by
  classical
  by_cases ht : t ∈ P.support
  · have : (P.coeff t).natAbs ≤ cmax P :=
      Finset.single_le_sum (f := fun t => (P.coeff t).natAbs) (fun _ _ => Nat.zero_le _) ht
    have e : |(P.coeff t : ℝ)| = ((P.coeff t).natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e]; exact_mod_cast this
  · rw [notMem_support_iff.mp ht]; simp

/-- **`PolyFamOK` for the padded scaled family** (`C_box = d`): with `1 ≤ W ≤ A`,
`max |coeff| ≤ A` and degrees in `[k-1, d-1]`. -/
theorem polyFamOK_pad {s0 D : ℕ} (hs : s1 ≤ s0) (k d W : ℕ) (hd : 1 ≤ d) (hW : 1 ≤ W) (A : ℝ)
    (hWA : (W : ℝ) ≤ A) (P : Fin D → MvPolynomial (Fin s1) ℤ)
    (hP : ∀ i, P i ≠ 0 ∧ k - 1 ≤ (P i).totalDegree ∧ (P i).totalDegree ≤ d - 1)
    (hA : ∀ i, (cmax (P i) : ℝ) ≤ A) :
    T1Core.PolyFamOK k d (A ^ (d : ℝ)) (fun i => padP hs (scaleW W (P i))) := by
  have hA1 : (1 : ℝ) ≤ A := le_trans (by exact_mod_cast hW) hWA
  refine ⟨fun i => padP_ne_zero hs _ (scaleW_ne_zero W hW _ (hP i).1), fun i => ?_, fun i t => ?_⟩
  · rw [totalDegree_padP, totalDegree_scaleW W hW]; exact (hP i).2
  · have hB0 : (0 : ℝ) ≤ A ^ (d : ℝ) := by positivity
    refine abs_coeff_padP_le hs _ hB0 (fun u => ?_) t
    rw [coeff_scaleW]
    by_cases hu : u ∈ (P i).support
    · have hdeg : (u.sum fun _ e => e) ≤ d - 1 := (le_totalDegree hu).trans (hP i).2.2
      push_cast
      rw [abs_mul, abs_pow, Nat.abs_cast, Real.rpow_natCast]
      have h1 : (W : ℝ) ^ (u.sum fun _ e => e) ≤ A ^ (d - 1) :=
        (pow_le_pow_left₀ (by positivity) hWA _).trans (pow_le_pow_right₀ hA1 hdeg)
      have h2 : |((P i).coeff u : ℝ)| ≤ A := (abs_coeff_le_cmax _ u).trans (hA i)
      have h3 : A ^ (d - 1) * A ≤ A ^ d := by
        rw [← pow_succ]; exact pow_le_pow_right₀ hA1 (by omega)
      calc (W : ℝ) ^ (u.sum fun _ e => e) * |((P i).coeff u : ℝ)| ≤ A ^ (d - 1) * A :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ ≤ A ^ d := h3
    · rw [notMem_support_iff.mp hu]; simpa using hB0

/-- **Padding the `h`-average**: extra coordinates are averaged trivially. -/
theorem avg_pad {s0 : ℕ} (hs : s1 ≤ s0) (I : Finset ℤ) (hI : I.Nonempty) (F : (Fin s1 → ℤ) → ℝ) :
    avg (Fintype.piFinset fun _ : Fin s0 => I) (fun h => F fun l => h (Fin.castLE hs l)) =
      avg (Fintype.piFinset fun _ : Fin s1 => I) F := by
  set e : Fin s1 ⊕ Fin (s0 - s1) ≃ Fin s0 := finSumFinEquiv.trans (finCongr (by omega))
  rw [avg_pi_equiv e, avg_pi_sum]
  refine avg_congr' fun a _ => ?_
  have hne : (Fintype.piFinset fun _ : Fin (s0 - s1) => I).Nonempty := by
    obtain ⟨x, hx⟩ := hI
    exact ⟨fun _ => x, by simp [Fintype.mem_piFinset, hx]⟩
  have : ∀ b : Fin (s0 - s1) → ℤ, (F fun l => (fun t => Sum.elim a b (e.symm t)) (Fin.castLE hs l)) =
      F a := by
    intro b
    congr 1; funext l
    have : e.symm (Fin.castLE hs l) = Sum.inl l := by
      rw [Equiv.symm_apply_eq]; ext; simp [e]
    simp [this]
  simp only [this]
  exact avg_const hne _

end H4P.HL.E.T1GVN

#print axioms H4P.HL.E.T1GVN.eval_scaleW
#print axioms H4P.HL.E.T1GVN.polyFamOK_pad
#print axioms H4P.HL.E.T1GVN.avg_pad
