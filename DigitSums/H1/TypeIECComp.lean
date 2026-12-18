import Mathlib
import DigitSums.H1.TypeIECPhase

/-!
# Colour components of a phase (proof of `lem:EC`)

Final text `/tmp/final/P1.tex`, l. 2616 (proof of `lem:EC`): "colour the rest by word and local
position modulo `L`, and anchor by inclusion-exclusion on colours. There are at most
`M = ∑_{i ≤ j} binom(uL, i)` components since more than `j` disjoint differences vanish. By
Lemma `lem:mass`, some component on colours `T` has cost at least …", and l. 2625: "Since `Q_T` is
the full `T`-component of `R`, `L_j(R) ≥ 2^{-j} L_j(Q_T)` by Lemma `lem:mass`."

For a colouring `col` of the bits and a set `T` of colours, the `T`-component of `p` is
`p[T](x) = ∏_{V ⊆ T} C^{|T|-|V|} p(x|_V)` (multiplicatively; `x|_V` keeps the bits of colours in
`V`), i.e. `P[T] = ∑_{V ⊆ T} (-1)^{|T|-|V|} P_{∪V}` for `p = e(P)`.

Main results (proved, standard axioms):
* `Lj_le_sum_comp`: `L_j(p) ≤ ∑_{|T| ≤ j} L_j(p[T])`;
* `comp_prod`, `comp_cjPow`: components commute with products and conjugation;
* `comp_eq_one_of_blind`: the component on `T` is trivial if `p` ignores a colour of `T`;
* `Lj_comp_le`: `L_j(p[T]) ≤ 2^{|T|} L_j(p)`.
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace DigitSums.H1.TypeI

variable {n : ℕ} {C : Type} [Fintype C] [DecidableEq C] (col : Fin n → C)

/-- Keep the bits whose colour lies in `V`, zero the others. -/
def restrC (V : Finset C) : (Fin n → ZMod 2) →+ (Fin n → ZMod 2) where
  toFun x := fun i => if col i ∈ V then x i else 0
  map_zero' := by funext i; simp
  map_add' x y := by funext i; by_cases h : col i ∈ V <;> simp [h]

/-- The `T`-component `p[T](x) = ∏_{V ⊆ T} C^{|T|-|V|} p(x|_V)`. -/
def comp (p : (Fin n → ZMod 2) → ℂ) (T : Finset C) : (Fin n → ZMod 2) → ℂ :=
  fun x => ∏ V ∈ T.powerset, cjPow (T.card - V.card) (p (restrC col V x))

lemma degLT_comp {k : ℕ} {p : (Fin n → ZMod 2) → ℂ} (hp : DegLT k p) (T : Finset C) :
    DegLT k (comp col p T) := by
  refine degLT_prod T.powerset _ fun V _ => ?_
  have := (hp.comp_affine (restrC col V) 0).cjPow (T.card - V.card)
  simpa using this

/-- **Decomposition into components** (P1.tex l. 2616 with `lem:mass`):
`L_j(p) ≤ ∑_{|T| ≤ j} L_j(p[T])`. Rigor: proved in Lean (standard axioms). -/
theorem Lj_le_sum_comp {j : ℕ} (hj : 2 ≤ j) {p : (Fin n → ZMod 2) → ℂ}
    (hp : DegLT (j + 1) p) :
    Lj j p ≤ ∑ T ∈ (univ : Finset (Finset C)).filter (fun T => T.card ≤ j),
      Lj j (comp col p T) := by
  classical
  set Pr := lift p
  have hePr : ∀ x, Spec.e (Pr x) = p x := e_lift hp.1
  set y : (Fin n → ZMod 2) → C → (Fin n → ZMod 2) := fun x c => restrC col {c} x
  have hr : ∀ x (V : Finset C), restrC col V x = 0 + ∑ c ∈ V, y x c := by
    intro x V; funext i
    simp only [zero_add, Finset.sum_apply, y, restrC, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Finset.mem_singleton]
    rw [Finset.sum_ite_eq]
  set Ψ : Finset C → (Fin n → ZMod 2) → ℝ := fun T x => altSum T (y x) Pr 0
  have hΨ : ∀ T x, Ψ T x = ∑ V ∈ T.powerset, (-1 : ℝ) ^ (T.card - V.card) *
      Pr (restrC col V x) := by
    intro T x; simp only [Ψ, altSum, hr]
  have hsum : ∀ x, ∑ T ∈ (univ : Finset C).powerset, Ψ T x = Pr x := by
    intro x
    simp_rw [hΨ]
    rw [mobius_powerset univ (fun V => Pr (restrC col V x))]
    congr 1; funext i; simp [restrC]
  have hbig : ∀ T : Finset C, ¬ T.card ≤ j → ∀ x, ∃ z : ℤ, Ψ T x = z := by
    intro T hT x
    apply altSum_int
    have : (fun x => Spec.e (Pr x)) = p := funext hePr
    rw [this]; exact hp.mono (by omega)
  have hprod : p = fun x => ∏ T ∈ (univ : Finset (Finset C)).filter (fun T => T.card ≤ j),
      comp col p T x := by
    funext x
    rw [← hePr x, ← hsum x, Finset.powerset_univ, e_finset_sum,
      ← Finset.prod_filter_mul_prod_filter_not univ (fun T : Finset C => T.card ≤ j)]
    have h1 : ∏ T ∈ (univ : Finset (Finset C)).filter (fun T => ¬ T.card ≤ j),
        Spec.e (Ψ T x) = 1 := by
      refine Finset.prod_eq_one fun T hT => ?_
      obtain ⟨z, hz⟩ := hbig T (Finset.mem_filter.1 hT).2 x
      rw [hz, e_intCast]
    rw [h1, mul_one]
    refine Finset.prod_congr rfl fun T _ => ?_
    rw [hΨ, e_finset_sum]
    refine Finset.prod_congr rfl fun V _ => ?_
    rw [e_neg_one_pow, hePr]; rfl
  conv_lhs => rw [hprod]
  exact Lj_prod_le hj _ _ fun T _ => degLT_comp col hp T

lemma cjPow_prod {ι : Type*} (s : Finset ι) (k : ℕ) (f : ι → ℂ) :
    cjPow k (∏ i ∈ s, f i) = ∏ i ∈ s, cjPow k (f i) := by
  unfold cjPow
  split_ifs <;> simp [map_prod]

lemma cjPow_cjPow (a b : ℕ) (z : ℂ) : cjPow a (cjPow b z) = cjPow b (cjPow a z) := by
  unfold cjPow; split_ifs <;> simp

lemma comp_prod {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ZMod 2) → ℂ) (T : Finset C) :
    comp col (fun x => ∏ i ∈ s, f i x) T = fun x => ∏ i ∈ s, comp col (f i) T x := by
  funext x
  simp only [comp, cjPow_prod]
  exact Finset.prod_comm

lemma comp_cjPow (s : ℕ) (p : (Fin n → ZMod 2) → ℂ) (T : Finset C) :
    comp col (fun x => cjPow s (p x)) T = fun x => cjPow s (comp col p T x) := by
  funext x
  simp only [comp, cjPow_prod, cjPow_cjPow]

lemma restrC_restrC (V W : Finset C) (x : Fin n → ZMod 2) :
    restrC col V (restrC col W x) = restrC col (V ∩ W) x := by
  funext i
  simp only [restrC, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.mem_inter]
  split_ifs <;> tauto

/-- **A component ignoring one of its colours is trivial**: if `c ∈ T` and `p` does not see the
bits of colour `c`, then `p[T] = 1`. Rigor: proved in Lean (standard axioms). -/
lemma comp_eq_one_of_blind {p : (Fin n → ZMod 2) → ℂ} (hp : ∀ x, ‖p x‖ = 1) {T : Finset C}
    {c : C} (hc : c ∈ T) (hblind : ∀ (V : Finset C) x,
      p (restrC col (insert c V) x) = p (restrC col V x)) (x : Fin n → ZMod 2) :
    comp col p T x = 1 := by
  classical
  obtain ⟨T', hcT', rfl⟩ : ∃ T', c ∉ T' ∧ T = insert c T' :=
    ⟨T.erase c, Finset.notMem_erase c T, (Finset.insert_erase hc).symm⟩
  unfold comp
  rw [Finset.prod_powerset_insert hcT', ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun V hV => ?_
  have hcV : c ∉ V := fun h => hcT' (Finset.mem_powerset.1 hV h)
  have hVT : V.card ≤ T'.card := Finset.card_le_card (Finset.mem_powerset.1 hV)
  rw [hblind V x, Finset.card_insert_of_notMem hcT', Finset.card_insert_of_notMem hcV,
    show T'.card + 1 - V.card = (T'.card - V.card) + 1 by omega,
    show T'.card + 1 - (V.card + 1) = T'.card - V.card by omega, cjPow_succ]
  set z := cjPow (T'.card - V.card) (p (restrC col V x))
  have hz : ‖z‖ = 1 := by rw [norm_cjPow]; exact hp _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

/-- **`L_j(p[T]) ≤ 2^{|T|} L_j(p)`** (subadditivity, conjugation invariance and affine pullback,
`lem:mass`). Rigor: proved in Lean (standard axioms). -/
lemma Lj_comp_le {j : ℕ} (hj : 2 ≤ j) {p : (Fin n → ZMod 2) → ℂ} (hp : DegLT (j + 1) p)
    (T : Finset C) : Lj j (comp col p T) ≤ 2 ^ T.card * Lj j p := by
  have hdeg : ∀ V ∈ T.powerset, DegLT (j + 1)
      (fun x => cjPow (T.card - V.card) (p (restrC col V x))) := by
    intro V _
    have := (hp.comp_affine (restrC col V) 0).cjPow (T.card - V.card)
    simpa using this
  refine (Lj_prod_le hj T.powerset _ hdeg).trans ?_
  have h1 : ∀ V ∈ T.powerset,
      Lj j (fun x => cjPow (T.card - V.card) (p (restrC col V x))) ≤ Lj j p := by
    intro V _
    have e : Lj j (fun x => cjPow (T.card - V.card) (p (restrC col V x))) =
        Lj j (fun x => p (restrC col V x + 0)) := by
      unfold cjPow
      by_cases he : Even (T.card - V.card)
      · simp [he]
      · simp only [he, ↓reduceIte, add_zero]
        exact Lj_conj j _
    rw [e]
    exact Lj_comp_affine hj hp (restrC col V) 0
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
  push_cast; ring

end DigitSums.H1.TypeI
