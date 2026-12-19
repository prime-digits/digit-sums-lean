import Mathlib

/-!
# Conditional multi-operand Cauchy–Schwarz (`ColumnCS`)

Core decoupling step of the column bound in the proof of Paper 1 v4.3 `prop:sampler`
(`P1v43.tex` l. 427: "Condition each operand on its other observed coordinates and endpoint
piece, attach each separate Fourier phase to a factor omitting a different operand, and apply
`s` Cauchy–Schwarz steps in the product space").

Setting.  `k+1` independent operands `ω i`, operand `i` uniform on a finite set `S i ⊆ ℕ`.
Each operand carries a *conditioning label* `Z i : ℕ → ℕ` (in the application: operand `i`'s
words in the blocks of the distinguished table other than its assigned coordinate, its words in
the blocks of the nuisance assigned to it, and its endpoint piece).  Nuisance `H q` is bounded
by one and depends on operand `q` **only through** `Z q (ω q)` (it may depend arbitrarily on all
other operands).  Then for an arbitrary function `F`
```
  ‖E_ω F ω · ∏_q H q ω‖ ^ (2 ^ (k+1)) ≤ condCube (k+1) S Z F ,
```
where `condCube` is the conditional cube average: recursively, operand `0` is replaced by a
pair `(ω₀, ω₀')` drawn as `ω₀` uniform in `S 0` and `ω₀'` uniform in the `Z 0`-fibre of `ω₀`.

This is the step in which the paper's argument needs `Z q` to contain the nuisance's *own*
blocks (see the report): if `Z q` held only the distinguished table's coordinates, `H q` would
not be a function of `Z q (ω q)` and the Cauchy–Schwarz step would be invalid.

Main results: `one_step_cs`, `cond_operand_cauchy_schwarz`.
-/

namespace ColumnCS

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

/-! ## Fibres -/

/-- The `Z`-fibre of `ω` inside `T`. -/
def fib (T : Finset ℕ) (Z : ℕ → ℕ) (ω : ℕ) : Finset ℕ := T.filter (fun ω' => Z ω' = Z ω)

lemma mem_fib {T : Finset ℕ} {Z : ℕ → ℕ} {ω ω' : ℕ} :
    ω' ∈ fib T Z ω ↔ ω' ∈ T ∧ Z ω' = Z ω := by
  simp [fib]

lemma self_mem_fib {T : Finset ℕ} {Z : ℕ → ℕ} {ω : ℕ} (h : ω ∈ T) : ω ∈ fib T Z ω :=
  mem_fib.2 ⟨h, rfl⟩

lemma fib_card_pos {T : Finset ℕ} {Z : ℕ → ℕ} {ω : ℕ} (h : ω ∈ T) : 0 < (fib T Z ω).card :=
  card_pos.2 ⟨ω, self_mem_fib h⟩

lemma fib_congr {T : Finset ℕ} {Z : ℕ → ℕ} {ω ω' : ℕ} (h : Z ω' = Z ω) :
    fib T Z ω' = fib T Z ω := by
  ext x; simp [mem_fib, h]

/-- Averaging over the fibre and then summing over `T` is summing over `T`. -/
lemma sum_fib_avg (T : Finset ℕ) (Z : ℕ → ℕ) (g : ℕ → ℂ) :
    ∑ ω ∈ T, ((fib T Z ω).card : ℂ)⁻¹ * ∑ ω' ∈ fib T Z ω, g ω' = ∑ ω ∈ T, g ω := by
  have h1 : ∀ ω ∈ T, ((fib T Z ω).card : ℂ)⁻¹ * ∑ ω' ∈ fib T Z ω, g ω' =
      ∑ ω' ∈ T, if Z ω = Z ω' then ((fib T Z ω').card : ℂ)⁻¹ * g ω' else 0 := by
    intro ω _
    rw [fib, sum_filter, mul_sum]
    refine sum_congr rfl fun ω' _ => ?_
    by_cases h : Z ω' = Z ω
    · rw [if_pos h, if_pos h.symm, ← fib, fib_congr h]
    · rw [if_neg h, if_neg (fun h' => h h'.symm), mul_zero]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun ω' hω' => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hfe : T.filter (fun ω => Z ω = Z ω') = fib T Z ω' := rfl
  rw [hfe]
  have hc : ((fib T Z ω').card : ℂ) ≠ 0 := by
    exact_mod_cast (fib_card_pos (Z := Z) hω').ne'
  field_simp

/-! ## Pair measure on fibres -/

/-- Pairs `(ω, ω')` in `T × T` lying in a common `Z`-fibre. -/
def pairSet (T : Finset ℕ) (Z : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (T ×ˢ T).filter (fun p => Z p.2 = Z p.1)

/-- Weight of a pair: `ω` uniform in `T`, then `ω'` uniform in the fibre of `ω`. -/
def pairW (T : Finset ℕ) (Z : ℕ → ℕ) (p : ℕ × ℕ) : ℝ :=
  1 / ((T.card : ℝ) * ((fib T Z p.1).card : ℝ))

lemma sum_pairSet {M : Type*} [AddCommMonoid M] (T : Finset ℕ) (Z : ℕ → ℕ) (f : ℕ × ℕ → M) :
    ∑ p ∈ pairSet T Z, f p = ∑ ω ∈ T, ∑ ω' ∈ fib T Z ω, f (ω, ω') := by
  rw [pairSet, sum_filter, sum_product]
  refine sum_congr rfl fun ω _ => ?_
  rw [fib, sum_filter]

lemma pairW_nonneg (T : Finset ℕ) (Z : ℕ → ℕ) (p : ℕ × ℕ) : 0 ≤ pairW T Z p := by
  unfold pairW; positivity

lemma sum_pairW (T : Finset ℕ) (Z : ℕ → ℕ) (hT : T.Nonempty) :
    ∑ p ∈ pairSet T Z, pairW T Z p = 1 := by
  rw [sum_pairSet]
  have hTc : (T.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hT).ne'
  have h : ∀ ω ∈ T, ∑ ω' ∈ fib T Z ω, pairW T Z (ω, ω') = 1 / (T.card : ℝ) := by
    intro ω hω
    have hc : ((fib T Z ω).card : ℝ) ≠ 0 := by exact_mod_cast (fib_card_pos (Z := Z) hω).ne'
    simp only [pairW, sum_const, nsmul_eq_mul]
    field_simp
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
  field_simp

/-! ## One Cauchy–Schwarz step with conditioning -/

/-- One conditional Cauchy–Schwarz step.  `h ω ρ` is bounded by one and depends on `ω ∈ T` only
through `Z ω`.  Then the sum of `f · h` is controlled by the fibre-pair correlation of `f`. -/
theorem one_step_cs {β : Type*} (T : Finset ℕ) (R : Finset β) (Z : ℕ → ℕ)
    (f h : ℕ → β → ℂ) (hh : ∀ ω ρ, ‖h ω ρ‖ ≤ 1)
    (hdep : ∀ ω ∈ T, ∀ ω' ∈ T, Z ω = Z ω' → ∀ ρ, h ω ρ = h ω' ρ) :
    ‖∑ ω ∈ T, ∑ ρ ∈ R, f ω ρ * h ω ρ‖ ^ 2 ≤
      (T.card : ℝ) * (R.card : ℝ) *
        ∑ ρ ∈ R, ∑ ω ∈ T, ((fib T Z ω).card : ℝ)⁻¹ *
          (∑ ω' ∈ fib T Z ω, f ω ρ * conj (f ω' ρ)).re := by
  -- fibre means
  set m : ℕ → β → ℂ := fun ω ρ => ((fib T Z ω).card : ℂ)⁻¹ * ∑ ω' ∈ fib T Z ω, f ω' ρ with hm
  have hm_congr : ∀ ω ω', Z ω' = Z ω → ∀ ρ, m ω' ρ = m ω ρ := by
    intro ω ω' h ρ; simp only [hm, fib_congr (T := T) h]
  -- step 1: replace f by its fibre mean
  have hstep1 : ∀ ρ ∈ R, ∑ ω ∈ T, f ω ρ * h ω ρ = ∑ ω ∈ T, h ω ρ * m ω ρ := by
    intro ρ _
    rw [← sum_fib_avg T Z (fun ω => f ω ρ * h ω ρ)]
    refine sum_congr rfl fun ω hω => ?_
    have : ∑ ω' ∈ fib T Z ω, f ω' ρ * h ω' ρ = ∑ ω' ∈ fib T Z ω, f ω' ρ * h ω ρ := by
      refine sum_congr rfl fun ω' hω' => ?_
      have hω'' := mem_fib.1 hω'
      rw [hdep ω' hω''.1 ω hω hω''.2 ρ]
    rw [this, ← sum_mul]
    simp only [hm]; ring
  rw [sum_comm, sum_congr rfl hstep1, sum_comm]
  -- step 2: triangle inequality and Cauchy–Schwarz
  have htri : ‖∑ ω ∈ T, ∑ ρ ∈ R, h ω ρ * m ω ρ‖ ≤ ∑ p ∈ T ×ˢ R, ‖m p.1 p.2‖ := by
    rw [sum_product]
    refine le_trans (norm_sum_le _ _) (sum_le_sum fun ω _ => le_trans (norm_sum_le _ _) ?_)
    refine sum_le_sum fun ρ _ => ?_
    rw [norm_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (hh ω ρ) (norm_nonneg _)) (by simp)
  have hcs := sq_sum_le_card_mul_sum_sq (s := T ×ˢ R) (f := fun p => ‖m p.1 p.2‖)
  rw [card_product] at hcs
  have h0 : 0 ≤ ‖∑ ω ∈ T, ∑ ρ ∈ R, h ω ρ * m ω ρ‖ := norm_nonneg _
  have hsq : ‖∑ ω ∈ T, ∑ ρ ∈ R, h ω ρ * m ω ρ‖ ^ 2 ≤
      (T.card : ℝ) * (R.card : ℝ) * ∑ p ∈ T ×ˢ R, ‖m p.1 p.2‖ ^ 2 := by
    calc _ ≤ (∑ p ∈ T ×ˢ R, ‖m p.1 p.2‖) ^ 2 := pow_le_pow_left₀ h0 htri 2
      _ ≤ _ := by push_cast at hcs; exact hcs
  refine le_trans hsq (le_of_eq ?_)
  congr 1
  rw [sum_product, sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  -- step 3: ∑ ‖m‖² is the fibre-pair correlation
  have hnorm : ∀ ω, (‖m ω ρ‖ ^ 2 : ℝ) = (m ω ρ * conj (m ω ρ)).re := by
    intro ω
    rw [Complex.mul_conj']; norm_cast
  simp_rw [hnorm]
  rw [← Complex.re_sum]
  have hkey : ∑ ω ∈ T, m ω ρ * conj (m ω ρ) =
      ∑ ω ∈ T, ((fib T Z ω).card : ℂ)⁻¹ * ∑ ω' ∈ fib T Z ω, f ω ρ * conj (f ω' ρ) := by
    -- ∑ m·conj m = ∑ f·conj m  (fibre average of f, conj m constant on fibres)
    have e1 : ∑ ω ∈ T, m ω ρ * conj (m ω ρ) = ∑ ω ∈ T, f ω ρ * conj (m ω ρ) := by
      rw [← sum_fib_avg T Z (fun ω => f ω ρ * conj (m ω ρ))]
      refine sum_congr rfl fun ω hω => ?_
      have : ∑ ω' ∈ fib T Z ω, f ω' ρ * conj (m ω' ρ) =
          ∑ ω' ∈ fib T Z ω, f ω' ρ * conj (m ω ρ) := by
        refine sum_congr rfl fun ω' hω' => ?_
        rw [hm_congr ω ω' (mem_fib.1 hω').2 ρ]
      rw [this, ← sum_mul]
      simp only [hm]; ring
    rw [e1]
    refine sum_congr rfl fun ω _ => ?_
    simp only [hm, map_mul, map_inv₀, map_natCast, map_sum]
    simp only [mul_sum]
    refine sum_congr rfl fun ω' _ => ?_
    ring
  rw [hkey, Complex.re_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]

/-! ## Operand tuples -/

lemma sum_piFinset_cons {M : Type*} [AddCommMonoid M] {k : ℕ} (S : Fin (k + 1) → Finset ℕ)
    (φ : (Fin (k + 1) → ℕ) → M) :
    ∑ ω ∈ Fintype.piFinset S, φ ω =
      ∑ x ∈ S 0, ∑ ρ ∈ Fintype.piFinset (Fin.tail S), φ (Fin.cons x ρ) := by
  rw [← sum_product']
  refine sum_nbij' (fun ω => (ω 0, Fin.tail ω)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro ω hω
    have := Fin.mem_piFinset_iff_zero_tail.1 (mem_coe.1 hω)
    exact mem_coe.2 (mem_product.2 this)
  · intro p hp
    have hp' := mem_product.1 (mem_coe.1 hp)
    refine mem_coe.2 (Fin.mem_piFinset_iff_zero_tail.2 ?_)
    simpa using hp'
  · intro ω _; exact Fin.cons_self_tail ω
  · intro p _; simp
  · intro ω _; simp

lemma card_piFinset_cons {k : ℕ} (S : Fin (k + 1) → Finset ℕ) :
    ((Fintype.piFinset S).card : ℝ) =
      ((S 0).card : ℝ) * ((Fintype.piFinset (Fin.tail S)).card : ℝ) := by
  rw [Fintype.card_piFinset, Fintype.card_piFinset, Fin.prod_univ_succ]
  push_cast; rfl

/-! ## Conditional cube average -/

/-- The conditional cube average.  `condCube 0 _ _ F = Re F ()`; for `k+1` operands, operand
`0` is replaced by a fibre pair `(ω₀, ω₀')` (weights `pairW`) and the remaining `k` operands are
treated recursively for `ρ ↦ F (ω₀, ρ) · conj F (ω₀', ρ)`. -/
def condCube : (k : ℕ) → (Fin k → Finset ℕ) → (Fin k → ℕ → ℕ) → ((Fin k → ℕ) → ℂ) → ℝ
  | 0, _, _, F => (F Fin.elim0).re
  | k + 1, S, Z, F =>
      ∑ p ∈ pairSet (S 0) (Z 0), pairW (S 0) (Z 0) p *
        condCube k (Fin.tail S) (Fin.tail Z)
          (fun ρ => F (Fin.cons p.1 ρ) * conj (F (Fin.cons p.2 ρ)))

/-- Normalized operand average `‖E_ω F ω ∏_q H q ω‖`. -/
def opAvgNorm {k : ℕ} (S : Fin k → Finset ℕ) (F : (Fin k → ℕ) → ℂ)
    (H : Fin k → (Fin k → ℕ) → ℂ) : ℝ :=
  ‖∑ ω ∈ Fintype.piFinset S, F ω * ∏ q, H q ω‖ / ((Fintype.piFinset S).card : ℝ)

/-- Hypothesis on nuisances: `H q` is bounded by one and depends on operand `q` only through
the conditioning label `Z q (ω q)`. -/
def NuisanceOK {k : ℕ} (Z : Fin k → ℕ → ℕ) (H : Fin k → (Fin k → ℕ) → ℂ) : Prop :=
  (∀ q ω, ‖H q ω‖ ≤ 1) ∧
  ∀ q (ω ω' : Fin k → ℕ), (∀ i, i ≠ q → ω i = ω' i) → Z q (ω q) = Z q (ω' q) → H q ω = H q ω'

/-- The basic step: one Cauchy–Schwarz in operand `0` bounds the square of the operand average
by the `pairW`-average of the real parts of the averages for the doubled functions. -/
lemma opAvg_sq_le {k : ℕ} (S : Fin (k + 1) → Finset ℕ) (Z : Fin (k + 1) → ℕ → ℕ)
    (hS : ∀ i, (S i).Nonempty) (F : (Fin (k + 1) → ℕ) → ℂ)
    (H : Fin (k + 1) → (Fin (k + 1) → ℕ) → ℂ) (hH : NuisanceOK Z H) :
    opAvgNorm S F H ^ 2 ≤
      ∑ p ∈ pairSet (S 0) (Z 0), pairW (S 0) (Z 0) p *
        ((∑ ρ ∈ Fintype.piFinset (Fin.tail S),
            (F (Fin.cons p.1 ρ) * conj (F (Fin.cons p.2 ρ))) *
              ∏ q : Fin k, (H q.succ (Fin.cons p.1 ρ) * conj (H q.succ (Fin.cons p.2 ρ)))) /
          ((Fintype.piFinset (Fin.tail S)).card : ℂ)).re := by
  set T := S 0
  set R := Fintype.piFinset (Fin.tail S)
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast card_pos.2 (hS 0)
  have hRne : R.Nonempty := by
    refine Fintype.piFinset_nonempty.2 fun i => hS i.succ
  have hRpos : (0 : ℝ) < R.card := by exact_mod_cast card_pos.2 hRne
  set f : ℕ → (Fin k → ℕ) → ℂ := fun x ρ => F (Fin.cons x ρ) * ∏ q : Fin k, H q.succ (Fin.cons x ρ)
  set h : ℕ → (Fin k → ℕ) → ℂ := fun x ρ => H 0 (Fin.cons x ρ)
  have hsum : ∑ ω ∈ Fintype.piFinset S, F ω * ∏ q, H q ω = ∑ x ∈ T, ∑ ρ ∈ R, f x ρ * h x ρ := by
    rw [sum_piFinset_cons]
    refine sum_congr rfl fun x _ => sum_congr rfl fun ρ _ => ?_
    simp only [f, h, Fin.prod_univ_succ]; ring
  have hcs := one_step_cs T R (Z 0) f h (fun ω ρ => hH.1 0 _) (by
    intro ω _ ω' _ hz ρ
    refine hH.2 0 _ _ (fun i hi => ?_) (by simpa using hz)
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    simp)
  unfold opAvgNorm
  rw [hsum, card_piFinset_cons, div_pow]
  have hden : (0 : ℝ) < ((T.card : ℝ) * R.card) ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  refine le_trans hcs (le_of_eq ?_)
  rw [sum_pairSet]
  have hg : ∀ ω ω' ρ, (F (Fin.cons ω ρ) * conj (F (Fin.cons ω' ρ))) *
      ∏ q : Fin k, (H q.succ (Fin.cons ω ρ) * conj (H q.succ (Fin.cons ω' ρ))) =
      f ω ρ * conj (f ω' ρ) := by
    intro ω ω' ρ
    simp only [f, map_mul, map_prod, prod_mul_distrib]; ring
  simp_rw [hg]
  have hRc : (R.card : ℝ) ≠ 0 := hRpos.ne'
  have hTc : (T.card : ℝ) ≠ 0 := hTpos.ne'
  have hL : (T.card : ℝ) * (R.card : ℝ) *
      ∑ ρ ∈ R, ∑ ω ∈ T, ((fib T (Z 0) ω).card : ℝ)⁻¹ *
        (∑ ω' ∈ fib T (Z 0) ω, f ω ρ * conj (f ω' ρ)).re =
      ∑ ω ∈ T, ∑ ω' ∈ fib T (Z 0) ω, ∑ ρ ∈ R,
        (T.card : ℝ) * (R.card : ℝ) * ((fib T (Z 0) ω).card : ℝ)⁻¹ *
          (f ω ρ * conj (f ω' ρ)).re := by
    simp only [Complex.re_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun ω' _ => sum_congr rfl fun ρ _ => ?_
    ring
  have hR' : (∑ ω ∈ T, ∑ ω' ∈ fib T (Z 0) ω, pairW T (Z 0) (ω, ω') *
        ((∑ ρ ∈ R, f ω ρ * conj (f ω' ρ)) / (R.card : ℂ)).re) *
        ((T.card : ℝ) * (R.card : ℝ)) ^ 2 =
      ∑ ω ∈ T, ∑ ω' ∈ fib T (Z 0) ω, ∑ ρ ∈ R,
        (T.card : ℝ) * (R.card : ℝ) * ((fib T (Z 0) ω).card : ℝ)⁻¹ *
          (f ω ρ * conj (f ω' ρ)).re := by
    rw [sum_mul]
    refine sum_congr rfl fun ω hω => ?_
    rw [sum_mul]
    refine sum_congr rfl fun ω' _ => ?_
    have hfc : ((fib T (Z 0) ω).card : ℝ) ≠ 0 := by
      exact_mod_cast (fib_card_pos (Z := Z 0) hω).ne'
    rw [Complex.div_natCast_re, Complex.re_sum, sum_div, mul_sum, sum_mul]
    refine sum_congr rfl fun ρ _ => ?_
    simp only [pairW]
    field_simp
  rw [hL, hR']

/-- The doubled nuisances for a fixed fibre pair `p` of operand `0`. -/
def dblH {k : ℕ} (H : Fin (k + 1) → (Fin (k + 1) → ℕ) → ℂ) (p : ℕ × ℕ) :
    Fin k → (Fin k → ℕ) → ℂ :=
  fun q ρ => H q.succ (Fin.cons p.1 ρ) * conj (H q.succ (Fin.cons p.2 ρ))

/-- The doubled function for a fixed fibre pair `p` of operand `0`. -/
def dblF {k : ℕ} (F : (Fin (k + 1) → ℕ) → ℂ) (p : ℕ × ℕ) : (Fin k → ℕ) → ℂ :=
  fun ρ => F (Fin.cons p.1 ρ) * conj (F (Fin.cons p.2 ρ))

lemma nuisanceOK_dbl {k : ℕ} {Z : Fin (k + 1) → ℕ → ℕ}
    {H : Fin (k + 1) → (Fin (k + 1) → ℕ) → ℂ} (hH : NuisanceOK Z H) (p : ℕ × ℕ) :
    NuisanceOK (Fin.tail Z) (dblH H p) := by
  refine ⟨fun q ρ => ?_, fun q ρ ρ' hρ hz => ?_⟩
  · unfold dblH
    rw [norm_mul, Complex.norm_conj]
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (hH.1 _ _) (hH.1 _ _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have hcons : ∀ x : ℕ, H q.succ (Fin.cons x ρ) = H q.succ (Fin.cons x ρ') := by
      intro x
      refine hH.2 q.succ _ _ (fun i hi => ?_) (by simpa [Fin.tail] using hz)
      refine Fin.cases (by simp) (fun j hj => ?_) i hi
      have hjq : j ≠ q := fun h => hj (by rw [h])
      simp [hρ j hjq]
    unfold dblH
    rw [hcons p.1, hcons p.2]

lemma opAvgNorm_dbl {k : ℕ} (S : Fin (k + 1) → Finset ℕ) (F : (Fin (k + 1) → ℕ) → ℂ)
    (H : Fin (k + 1) → (Fin (k + 1) → ℕ) → ℂ) (p : ℕ × ℕ) :
    ‖(∑ ρ ∈ Fintype.piFinset (Fin.tail S),
          (F (Fin.cons p.1 ρ) * conj (F (Fin.cons p.2 ρ))) *
            ∏ q : Fin k, (H q.succ (Fin.cons p.1 ρ) * conj (H q.succ (Fin.cons p.2 ρ)))) /
        ((Fintype.piFinset (Fin.tail S)).card : ℂ)‖ =
      opAvgNorm (Fin.tail S) (dblF F p) (dblH H p) := by
  unfold opAvgNorm dblF dblH
  rw [norm_div, Complex.norm_natCast]

/-- **Conditional multi-operand Cauchy–Schwarz.**  For `k+1` independent uniform operands, an
arbitrary function `F`, and nuisances `H q` bounded by one that see operand `q` only through its
conditioning label `Z q`, the `2^(k+1)`-th power of the operand average of `F · ∏ H` is at most
the conditional cube average of `F`. -/
theorem cond_operand_cauchy_schwarz : ∀ (k : ℕ) (S : Fin (k + 1) → Finset ℕ)
    (Z : Fin (k + 1) → ℕ → ℕ), (∀ i, (S i).Nonempty) →
    ∀ (F : (Fin (k + 1) → ℕ) → ℂ) (H : Fin (k + 1) → (Fin (k + 1) → ℕ) → ℂ),
      NuisanceOK Z H → opAvgNorm S F H ^ (2 ^ (k + 1)) ≤ condCube (k + 1) S Z F := by
  intro k
  induction k with
  | zero =>
    intro S Z hS F H hH
    have h1 := opAvg_sq_le S Z hS F H hH
    refine le_trans (le_of_eq (by norm_num)) (le_trans h1 (le_of_eq ?_))
    simp only [condCube]
    refine sum_congr rfl fun p _ => ?_
    congr 1
    rw [Fintype.piFinset_of_isEmpty]
    have hu : (univ : Finset (Fin 0 → ℕ)) = {Fin.elim0} := by
      ext x; simp only [mem_univ, mem_singleton, true_iff]; funext i; exact i.elim0
    rw [hu, sum_singleton, card_singleton]
    simp
  | succ k ih =>
    intro S Z hS F H hH
    have h1 := opAvg_sq_le S Z hS F H hH
    have hS' : ∀ i, (Fin.tail S i).Nonempty := fun i => hS i.succ
    set w := pairW (S 0) (Z 0)
    set P := pairSet (S 0) (Z 0)
    have hw0 : ∀ p ∈ P, 0 ≤ w p := fun p _ => pairW_nonneg _ _ p
    have hw1 : ∑ p ∈ P, w p = 1 := sum_pairW _ _ (hS 0)
    -- Re ≤ ‖·‖
    have h2 : opAvgNorm S F H ^ 2 ≤
        ∑ p ∈ P, w p * opAvgNorm (Fin.tail S) (dblF F p) (dblH H p) := by
      refine le_trans h1 (sum_le_sum fun p hp => ?_)
      refine mul_le_mul_of_nonneg_left ?_ (hw0 p hp)
      rw [← opAvgNorm_dbl]
      exact Complex.re_le_norm _
    have hA0 : 0 ≤ opAvgNorm S F H := by unfold opAvgNorm; positivity
    have hB0 : ∀ p ∈ P, 0 ≤ opAvgNorm (Fin.tail S) (dblF F p) (dblH H p) := by
      intro p _; unfold opAvgNorm; positivity
    calc opAvgNorm S F H ^ (2 ^ (k + 1 + 1))
        = (opAvgNorm S F H ^ 2) ^ (2 ^ (k + 1)) := by rw [← pow_mul]; congr 1; ring
      _ ≤ (∑ p ∈ P, w p * opAvgNorm (Fin.tail S) (dblF F p) (dblH H p)) ^ (2 ^ (k + 1)) :=
          pow_le_pow_left₀ (by positivity) h2 _
      _ ≤ ∑ p ∈ P, w p * opAvgNorm (Fin.tail S) (dblF F p) (dblH H p) ^ (2 ^ (k + 1)) :=
          Real.pow_arith_mean_le_arith_mean_pow P w _ hw0 hw1 hB0 _
      _ ≤ ∑ p ∈ P, w p * condCube (k + 1) (Fin.tail S) (Fin.tail Z) (dblF F p) := by
          refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hw0 p hp)
          exact ih (Fin.tail S) (Fin.tail Z) hS' (dblF F p) (dblH H p) (nuisanceOK_dbl hH p)
      _ = condCube (k + 1 + 1) S Z F := by
          simp only [condCube]; rfl

end

end ColumnCS
