import DigitSums.H1.B1B5.SpecB1B5

/-!
# D1220 / (b3): bookkeeping for the Type I sum of `thm:typeI-level-one`

Paper 1 v4.3, Theorem 1.2 (b3) = `thm:typeI-level-one`, eq:typeI-level-one (l.146-153);
proof l.1769-2003.

This file proves the elementary bookkeeping used in the first paragraph of that proof:
* `typeIDisc` is a kernel sum over `m ∈ I` (`typeIDisc_eq_kernel`), hence linear in the
  test function and additive in the interval;
* `maxUnitNorm` is a seminorm-like maximum (`maxUnitNorm_le`, `le_maxUnitNorm`,
  subadditivity, homogeneity);
* the left side `typeISum` of eq:typeI-level-one is subadditive in the test function and
  in finite partitions of the interval.
No hypotheses, no literature inputs.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

/-- The left-hand side of eq:typeI-level-one with coprimality modulus `W`. -/
noncomputable def typeISum (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (U0 Q0 : ℕ) (α : ℕ → ℂ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 Q0).filter (fun q => Nat.Coprime q W),
    maxUnitNorm q (fun a => typeIDisc G I U0 α q a)

/-- The Type I kernel: `typeIDisc G I U0 α q a = ∑_{m ∈ I} G m * kern U0 α q a m`. -/
noncomputable def kern (U0 : ℕ) (α : ℕ → ℂ) (q a m : ℕ) : ℂ :=
  ∑ u ∈ (Finset.Icc 1 U0).filter (fun u => Nat.Coprime u q),
    α u * ((if u ∣ m ∧ m % q = a % q then 1 else 0) -
      (Nat.totient q : ℂ)⁻¹ * (if u ∣ m ∧ Nat.Coprime m q then 1 else 0))

theorem typeIDisc_eq_kernel (G : ℕ → ℂ) (I : Finset ℕ) (U0 : ℕ) (α : ℕ → ℂ) (q a : ℕ) :
    typeIDisc G I U0 α q a = ∑ m ∈ I, G m * kern U0 α q a m := by
  unfold typeIDisc kern
  rw [Finset.sum_congr rfl (fun m _ => Finset.mul_sum _ _ (G m)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> ring

/-! ## `maxUnitNorm` -/

theorem maxUnitNorm_nonneg (q : ℕ) (g : ℕ → ℂ) : 0 ≤ maxUnitNorm q g := by
  unfold maxUnitNorm; exact NNReal.coe_nonneg _

theorem maxUnitNorm_le {q : ℕ} {g : ℕ → ℂ} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ‖g a‖ ≤ x) :
    maxUnitNorm q g ≤ x := by
  unfold maxUnitNorm
  have hs : ((Finset.range q).filter (fun a => Nat.Coprime a q)).sup (fun a => ‖g a‖₊)
      ≤ (⟨x, hx⟩ : NNReal) := by
    refine Finset.sup_le fun a ha => ?_
    show ((‖g a‖₊ : NNReal) : ℝ) ≤ x
    simpa using h a ha
  exact_mod_cast hs

theorem le_maxUnitNorm {q : ℕ} {g : ℕ → ℂ} {a : ℕ}
    (ha : a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q)) :
    ‖g a‖ ≤ maxUnitNorm q g := by
  unfold maxUnitNorm
  have := Finset.le_sup (f := fun a => ‖g a‖₊) ha
  exact_mod_cast this

theorem maxUnitNorm_add_le (q : ℕ) (g h : ℕ → ℂ) :
    maxUnitNorm q (fun a => g a + h a) ≤ maxUnitNorm q g + maxUnitNorm q h :=
  maxUnitNorm_le (add_nonneg (maxUnitNorm_nonneg _ _) (maxUnitNorm_nonneg _ _))
    fun a ha => (norm_add_le _ _).trans (add_le_add (le_maxUnitNorm ha) (le_maxUnitNorm ha))

theorem maxUnitNorm_mul_le (q : ℕ) (c : ℂ) (g : ℕ → ℂ) :
    maxUnitNorm q (fun a => c * g a) ≤ ‖c‖ * maxUnitNorm q g :=
  maxUnitNorm_le (mul_nonneg (norm_nonneg _) (maxUnitNorm_nonneg _ _)) fun a ha => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (le_maxUnitNorm ha) (norm_nonneg _)

theorem maxUnitNorm_sum_le {ι : Type*} (J : Finset ι) (q : ℕ) (g : ι → ℕ → ℂ) :
    maxUnitNorm q (fun a => ∑ j ∈ J, g j a) ≤ ∑ j ∈ J, maxUnitNorm q (g j) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact maxUnitNorm_le le_rfl fun _ _ => by simp
  | insert j J hj ih =>
    simp only [Finset.sum_insert hj]
    exact (maxUnitNorm_add_le q (g j) _).trans (add_le_add le_rfl ih)

theorem maxUnitNorm_congr {q : ℕ} {g h : ℕ → ℂ} (hgh : ∀ a, g a = h a) :
    maxUnitNorm q g = maxUnitNorm q h := by
  have : g = h := funext hgh
  rw [this]

/-! ## Linearity of `typeIDisc` and subadditivity of `typeISum` -/

theorem typeIDisc_sub (G H : ℕ → ℂ) (I : Finset ℕ) (U0 : ℕ) (α : ℕ → ℂ) (q a : ℕ) :
    typeIDisc (fun m => G m - H m) I U0 α q a = typeIDisc G I U0 α q a - typeIDisc H I U0 α q a := by
  simp only [typeIDisc_eq_kernel, sub_mul, Finset.sum_sub_distrib]

theorem typeIDisc_listSum {β : Type*} (Ts : List β) (c : β → ℂ) (g : β → ℕ → ℂ) (I : Finset ℕ)
    (U0 : ℕ) (α : ℕ → ℂ) (q a : ℕ) :
    typeIDisc (fun m => (Ts.map (fun p => c p * g p m)).sum) I U0 α q a =
      (Ts.map (fun p => c p * typeIDisc (g p) I U0 α q a)).sum := by
  induction Ts with
  | nil => simp [typeIDisc_eq_kernel]
  | cons p Ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    simp only [typeIDisc_eq_kernel, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem typeISum_nonneg (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (U0 Q0 : ℕ) (α : ℕ → ℂ) :
    0 ≤ typeISum W G I U0 Q0 α :=
  Finset.sum_nonneg fun _ _ => maxUnitNorm_nonneg _ _

/-- Subadditivity in the test function: `F = (F - T) + T`. -/
theorem typeISum_le_sub_add (W : ℕ) (F T : ℕ → ℂ) (I : Finset ℕ) (U0 Q0 : ℕ) (α : ℕ → ℂ) :
    typeISum W F I U0 Q0 α ≤
      typeISum W (fun m => F m - T m) I U0 Q0 α + typeISum W T I U0 Q0 α := by
  unfold typeISum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have h : ∀ a, typeIDisc F I U0 α q a =
      typeIDisc (fun m => F m - T m) I U0 α q a + typeIDisc T I U0 α q a := by
    intro a; rw [typeIDisc_sub]; ring
  rw [maxUnitNorm_congr h]
  exact maxUnitNorm_add_le _ _ _

/-- Additivity in the interval: if `I` is the disjoint union of `I0` and the fibres
`I.filter (key · = j)`, `j ∈ J`, then the Type I sum splits subadditively. -/
theorem typeISum_split (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (U0 Q0 : ℕ) (α : ℕ → ℂ)
    (P : ℕ → Prop) [DecidablePred P] (key : ℕ → ℕ) (J : Finset ℕ)
    (hkey : ∀ m ∈ I, ¬ P m → key m ∈ J) :
    typeISum W G I U0 Q0 α ≤ typeISum W G (I.filter P) U0 Q0 α +
      ∑ j ∈ J, typeISum W G ((I.filter (fun m => ¬ P m)).filter (fun m => key m = j)) U0 Q0 α := by
  unfold typeISum
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have h : ∀ a, typeIDisc G I U0 α q a = typeIDisc G (I.filter P) U0 α q a +
      ∑ j ∈ J, typeIDisc G ((I.filter (fun m => ¬ P m)).filter (fun m => key m = j)) U0 α q a := by
    intro a
    simp only [typeIDisc_eq_kernel]
    rw [← Finset.sum_filter_add_sum_filter_not I P]
    congr 1
    rw [Finset.sum_fiberwise_of_maps_to (g := key)]
    intro m hm
    rw [Finset.mem_filter] at hm
    exact hkey m hm.1 hm.2
  rw [maxUnitNorm_congr h]
  exact (maxUnitNorm_add_le _ _ _).trans (add_le_add le_rfl (maxUnitNorm_sum_le J q _))

end D1220.B3
