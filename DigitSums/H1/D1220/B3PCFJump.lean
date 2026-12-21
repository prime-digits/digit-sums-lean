import DigitSums.H1.D1220.B3PCFAssem2
import DigitSums.H1.D1220.B3CellTriv

/-!
# D1220 / (b3): PCF-6 interface, the unsigned Type I majorant `typeIAbs`

`kernAbs` replaces the minus sign of `kern` by a plus and `α_u` by a nonnegative weight `w_u`.
If `‖G m‖ ≤ H m` on `I` and `‖α u‖ ≤ w u`, then `typeISum W G I U0 Q0 α ≤ typeIAbs W H I U0 Q0 w`;
`typeIAbs` is subadditive and positively homogeneous in `H` (so it is applied scale by scale).
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

noncomputable def kernAbs (U0 : ℕ) (w : ℕ → ℝ) (q a m : ℕ) : ℝ :=
  ∑ u ∈ (Finset.Icc 1 U0).filter (fun u => Nat.Coprime u q),
    w u * ((if u ∣ m ∧ m % q = a % q then 1 else 0) +
      (Nat.totient q : ℝ)⁻¹ * (if u ∣ m ∧ Nat.Coprime m q then 1 else 0))

noncomputable def typeIAbs (W : ℕ) (H : ℕ → ℝ) (I : Finset ℕ) (U0 Q0 : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ q ∈ (Finset.Icc 1 Q0).filter (fun q => Nat.Coprime q W),
    maxUnitNorm q (fun a => (((∑ m ∈ I, H m * kernAbs U0 w q a m : ℝ)) : ℂ))

theorem kernAbs_nonneg (U0 : ℕ) (w : ℕ → ℝ) (hw : ∀ u, 0 ≤ w u) (q a m : ℕ) :
    0 ≤ kernAbs U0 w q a m := by
  unfold kernAbs
  refine Finset.sum_nonneg fun u _ => mul_nonneg (hw u) ?_
  positivity

theorem norm_kern_le (U0 : ℕ) (α : ℕ → ℂ) (w : ℕ → ℝ) (hα : ∀ u, ‖α u‖ ≤ w u) (q a m : ℕ) :
    ‖kern U0 α q a m‖ ≤ kernAbs U0 w q a m := by
  unfold kern kernAbs
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [norm_mul]
  refine mul_le_mul (hα u) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hα u))
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  gcongr
  · split_ifs <;> simp
  · split_ifs <;> simp

theorem norm_typeIDisc_le_abs (G : ℕ → ℂ) (H : ℕ → ℝ) (I : Finset ℕ) (U0 : ℕ) (α : ℕ → ℂ)
    (w : ℕ → ℝ) (hα : ∀ u, ‖α u‖ ≤ w u) (hGH : ∀ m ∈ I, ‖G m‖ ≤ H m) (q a : ℕ) :
    ‖typeIDisc G I U0 α q a‖ ≤ ∑ m ∈ I, H m * kernAbs U0 w q a m := by
  rw [typeIDisc_eq_kernel]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul]
  exact mul_le_mul (hGH m hm) (norm_kern_le U0 α w hα q a m) (norm_nonneg _)
    ((norm_nonneg _).trans (hGH m hm))

theorem typeISum_le_typeIAbs (W : ℕ) (G : ℕ → ℂ) (H : ℕ → ℝ) (I : Finset ℕ) (U0 Q0 : ℕ) (α : ℕ → ℂ)
    (w : ℕ → ℝ) (hα : ∀ u, ‖α u‖ ≤ w u) (hGH : ∀ m ∈ I, ‖G m‖ ≤ H m) :
    typeISum W G I U0 Q0 α ≤ typeIAbs W H I U0 Q0 w := by
  unfold typeISum typeIAbs
  refine Finset.sum_le_sum fun q _ => ?_
  refine maxUnitNorm_le (maxUnitNorm_nonneg _ _) fun a ha => ?_
  refine (norm_typeIDisc_le_abs G H I U0 α w hα hGH q a).trans ?_
  have h2 := le_maxUnitNorm (g := fun a => (((∑ m ∈ I, H m * kernAbs U0 w q a m : ℝ)) : ℂ)) ha
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  exact le_trans (le_abs_self _) h2

theorem typeIAbs_sum_le {ι : Type*} (S : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ S, 0 ≤ c i)
    (h : ι → ℕ → ℝ) (W : ℕ) (I : Finset ℕ) (U0 Q0 : ℕ) (w : ℕ → ℝ) :
    typeIAbs W (fun m => ∑ i ∈ S, c i * h i m) I U0 Q0 w ≤
      ∑ i ∈ S, c i * typeIAbs W (h i) I U0 Q0 w := by
  unfold typeIAbs
  have hq : ∀ q ∈ (Finset.Icc 1 Q0).filter (fun q => Nat.Coprime q W),
      maxUnitNorm q (fun a => (((∑ m ∈ I, (∑ i ∈ S, c i * h i m) * kernAbs U0 w q a m : ℝ)) : ℂ)) ≤
        ∑ i ∈ S, c i * maxUnitNorm q (fun a => (((∑ m ∈ I, h i m * kernAbs U0 w q a m : ℝ)) : ℂ)) := by
    intro q _
    have e : ∀ a, (((∑ m ∈ I, (∑ i ∈ S, c i * h i m) * kernAbs U0 w q a m : ℝ)) : ℂ) =
        ∑ i ∈ S, (c i : ℂ) * (((∑ m ∈ I, h i m * kernAbs U0 w q a m : ℝ)) : ℂ) := by
      intro a
      push_cast
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
    rw [maxUnitNorm_congr e]
    refine (maxUnitNorm_sum_le S q (fun i a => (c i : ℂ) *
      (((∑ m ∈ I, h i m * kernAbs U0 w q a m : ℝ)) : ℂ))).trans ?_
    refine Finset.sum_le_sum fun i hi => ?_
    refine (maxUnitNorm_mul_le q (c i : ℂ) _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hc i hi)]
  refine (Finset.sum_le_sum hq).trans ?_
  rw [Finset.sum_comm]
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.mul_sum]

end D1220.B3

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

theorem typeIAbs_nonneg (W : ℕ) (H : ℕ → ℝ) (I : Finset ℕ) (U0 Q0 : ℕ) (w : ℕ → ℝ) :
    0 ≤ typeIAbs W H I U0 Q0 w :=
  Finset.sum_nonneg fun _ _ => maxUnitNorm_nonneg _ _

theorem typeIAbs_add_le (W : ℕ) (H1 H2 : ℕ → ℝ) (I : Finset ℕ) (U0 Q0 : ℕ) (w : ℕ → ℝ) :
    typeIAbs W (fun m => H1 m + H2 m) I U0 Q0 w ≤
      typeIAbs W H1 I U0 Q0 w + typeIAbs W H2 I U0 Q0 w := by
  unfold typeIAbs
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have e : ∀ a, (((∑ m ∈ I, (H1 m + H2 m) * kernAbs U0 w q a m : ℝ)) : ℂ) =
      (((∑ m ∈ I, H1 m * kernAbs U0 w q a m : ℝ)) : ℂ) + (((∑ m ∈ I, H2 m * kernAbs U0 w q a m : ℝ)) : ℂ) := by
    intro a; push_cast; simp only [add_mul, Finset.sum_add_distrib]
  rw [maxUnitNorm_congr e]
  exact maxUnitNorm_add_le _ _ _

theorem typeIAbs_smul_le (W : ℕ) (c : ℝ) (hc : 0 ≤ c) (H : ℕ → ℝ) (I : Finset ℕ) (U0 Q0 : ℕ) (w : ℕ → ℝ) :
    typeIAbs W (fun m => c * H m) I U0 Q0 w ≤ c * typeIAbs W H I U0 Q0 w := by
  unfold typeIAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  have e : ∀ a, (((∑ m ∈ I, (c * H m) * kernAbs U0 w q a m : ℝ)) : ℂ) =
      (c : ℂ) * (((∑ m ∈ I, H m * kernAbs U0 w q a m : ℝ)) : ℂ) := by
    intro a; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
  rw [maxUnitNorm_congr e]
  refine (maxUnitNorm_mul_le q (c : ℂ) _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg hc]

theorem typeIAbs_zero (W : ℕ) (I : Finset ℕ) (U0 Q0 : ℕ) (w : ℕ → ℝ) :
    typeIAbs W (fun _ => 0) I U0 Q0 w = 0 := by
  unfold typeIAbs
  refine Finset.sum_eq_zero fun q _ => ?_
  have : (fun a => (((∑ m ∈ I, (0 : ℝ) * kernAbs U0 w q a m : ℝ)) : ℂ)) = fun _ => 0 := by
    funext a; simp
  rw [this]
  have := maxUnitNorm_le (q := q) (g := fun _ => (0 : ℂ)) (x := 0) le_rfl (fun a _ => by simp)
  exact le_antisymm this (maxUnitNorm_nonneg _ _)

/-- list version of subadditivity / homogeneity. -/
theorem typeIAbs_list_le {β : Type*} (Ls : List β) (c : β → ℝ) (hc : ∀ p ∈ Ls, 0 ≤ c p)
    (h : β → ℕ → ℝ) (W : ℕ) (I : Finset ℕ) (U0 Q0 : ℕ) (w : ℕ → ℝ) :
    typeIAbs W (fun m => (Ls.map fun p => c p * h p m).sum) I U0 Q0 w ≤
      (Ls.map fun p => c p * typeIAbs W (h p) I U0 Q0 w).sum := by
  induction Ls with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (typeIAbs_zero W I U0 Q0 w).le
  | cons p Ls ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (typeIAbs_add_le W (fun m => c p * h p m) _ I U0 Q0 w).trans ?_
    refine add_le_add (typeIAbs_smul_le W (c p) (hc p List.mem_cons_self) _ I U0 Q0 w) ?_
    exact ih (fun q hq => hc q (List.mem_cons_of_mem _ hq))

end D1220.B3
