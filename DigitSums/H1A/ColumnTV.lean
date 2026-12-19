import Mathlib
import DigitSums.H1A.ColumnCS

/-!
# From the conditional cube to the ideal cube (`ColumnTV`)

Second half of the decoupling step in the column bound of Paper 1 v4.3 `prop:sampler`
(`P1v43.tex` l. 427: "Replacing the two conditionally independent copies of each assigned
coordinate by independent uniform words errs by `O_s(2^{-cn})` and produces the `2^s`-th power of
the Cartesian norm").

Here `F` has the special form of the application (`specF`): the distinguished table `G` on the
cyclic group `Cyc mw = ∏_r ℤ/2^{mw r}` evaluated at `y ω + ∑_i e_{asg i} · X i (ω i)`, where operand
`i` contributes its *assigned coordinate* `X i (ω i)` to coordinate `asg i`, and everything else
(`y ω`: offsets and operand `i`'s words in the other distinguished blocks) is a function of the
conditioning labels `Z i (ω i)`.

`cond_vs_ideal`: the conditional cube average of `F` differs from the *ideal* cube average
(`idealCube`, the same recursion with each fibre pair of assigned coordinates replaced by two
independent uniform words) by at most `2 ∑_i condTV i`, where `condTV i` is the mean `ℓ¹`
distance between the conditional law of `X i` given `Z i` and the uniform law.
-/

namespace ColumnCS

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

lemma sum_fib_avg_real (T : Finset ℕ) (Z : ℕ → ℕ) (g : ℕ → ℝ) :
    ∑ ω ∈ T, ((fib T Z ω).card : ℝ)⁻¹ * ∑ ω' ∈ fib T Z ω, g ω' = ∑ ω ∈ T, g ω := by
  have h := sum_fib_avg T Z (fun ω => (g ω : ℂ))
  have h2 : ((∑ ω ∈ T, ((fib T Z ω).card : ℝ)⁻¹ * ∑ ω' ∈ fib T Z ω, g ω' : ℝ) : ℂ) =
      ((∑ ω ∈ T, g ω : ℝ) : ℂ) := by
    push_cast; exact h
  exact_mod_cast h2

/-! ## Conditional laws -/

/-- Conditional law of `X` on the `Z`-fibre of `ω` in `T`. -/
def condDist {q : ℕ} (T : Finset ℕ) (Z : ℕ → ℕ) (X : ℕ → ZMod q) (ω : ℕ) (x : ZMod q) : ℝ :=
  (((fib T Z ω).filter (fun ω' => X ω' = x)).card : ℝ) / ((fib T Z ω).card : ℝ)

/-- Mean `ℓ¹` distance between the conditional law of `X` given `Z` and the uniform law. -/
def condTV {q : ℕ} [NeZero q] (T : Finset ℕ) (Z : ℕ → ℕ) (X : ℕ → ZMod q) : ℝ :=
  (∑ ω ∈ T, ∑ x : ZMod q, |condDist T Z X ω x - 1 / (q : ℝ)|) / (T.card : ℝ)

lemma condDist_nonneg {q : ℕ} (T : Finset ℕ) (Z : ℕ → ℕ) (X : ℕ → ZMod q) (ω : ℕ)
    (x : ZMod q) : 0 ≤ condDist T Z X ω x := by
  unfold condDist; positivity

lemma condTV_nonneg {q : ℕ} [NeZero q] (T : Finset ℕ) (Z : ℕ → ℕ) (X : ℕ → ZMod q) :
    0 ≤ condTV T Z X := by
  unfold condTV; positivity

/-- Averaging a function of `X` over the fibre is integrating against the conditional law. -/
lemma avg_fib_comp {q : ℕ} [NeZero q] (T : Finset ℕ) (Z : ℕ → ℕ) (X : ℕ → ZMod q) (ω : ℕ)
    (φ : ZMod q → ℝ) :
    ((fib T Z ω).card : ℝ)⁻¹ * ∑ ω' ∈ fib T Z ω, φ (X ω') =
      ∑ x : ZMod q, condDist T Z X ω x * φ x := by
  rw [← sum_fiberwise' (fib T Z ω) X φ, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const, nsmul_eq_mul, condDist]
  ring

lemma sum_condDist {q : ℕ} [NeZero q] (T : Finset ℕ) (Z : ℕ → ℕ) (X : ℕ → ZMod q) {ω : ℕ}
    (hω : ω ∈ T) : ∑ x : ZMod q, condDist T Z X ω x = 1 := by
  have h := avg_fib_comp T Z X ω (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  rw [← h]
  have hc : ((fib T Z ω).card : ℝ) ≠ 0 := by exact_mod_cast (fib_card_pos (Z := Z) hω).ne'
  field_simp

lemma condDist_congr {q : ℕ} {T : Finset ℕ} {Z : ℕ → ℕ} {X : ℕ → ZMod q} {ω ω' : ℕ}
    (h : Z ω' = Z ω) : condDist T Z X ω' = condDist T Z X ω := by
  funext x; unfold condDist; rw [fib_congr h]

/-- The fibre-pair average of `ψ (X ω) (X ω') ω` is the average over `ω` of the product of two
copies of the conditional law. -/
lemma pair_avg_eq {q : ℕ} [NeZero q] (T : Finset ℕ) (Z : ℕ → ℕ) (X : ℕ → ZMod q)
    (ψ : ZMod q → ZMod q → ℕ → ℝ) (hψ : ∀ x x' ω ω', Z ω = Z ω' → ψ x x' ω = ψ x x' ω') :
    ∑ p ∈ pairSet T Z, pairW T Z p * ψ (X p.1) (X p.2) p.1 =
      (∑ ω ∈ T, ∑ x : ZMod q, ∑ x' : ZMod q,
        condDist T Z X ω x * condDist T Z X ω x' * ψ x x' ω) / (T.card : ℝ) := by
  set g : ℕ → ℝ := fun ω => ((fib T Z ω).card : ℝ)⁻¹ * ∑ ω' ∈ fib T Z ω, ψ (X ω) (X ω') ω
  have hL : ∑ p ∈ pairSet T Z, pairW T Z p * ψ (X p.1) (X p.2) p.1 =
      (∑ ω ∈ T, g ω) / (T.card : ℝ) := by
    rw [sum_pairSet, sum_div]
    refine sum_congr rfl fun ω _ => ?_
    simp only [g, pairW, mul_sum, sum_div]
    refine sum_congr rfl fun ω' _ => ?_
    field_simp
  rw [hL, ← sum_fib_avg_real T Z g]
  congr 1
  refine sum_congr rfl fun ω _ => ?_
  have hg : ∀ ω'' ∈ fib T Z ω,
      g ω'' = ∑ x' : ZMod q, condDist T Z X ω x' * ψ (X ω'') x' ω := by
    intro ω'' h''
    have hz := (mem_fib.1 h'').2
    simp only [g]
    rw [fib_congr hz, avg_fib_comp T Z X ω (fun x' => ψ (X ω'') x' ω'')]
    refine sum_congr rfl fun x' _ => ?_
    rw [hψ _ _ ω'' ω hz]
  rw [sum_congr rfl hg]
  rw [avg_fib_comp T Z X ω (fun x => ∑ x' : ZMod q, condDist T Z X ω x' * ψ x x' ω)]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x' _ => ?_
  ring

/-- Replacing the conditional pair law by two independent uniform words costs at most twice the
conditional `ℓ¹` distance. -/
lemma pair_vs_uniform {q : ℕ} [NeZero q] (T : Finset ℕ) (hT : T.Nonempty) (Z : ℕ → ℕ)
    (X : ℕ → ZMod q) (ψ : ZMod q → ZMod q → ℕ → ℝ)
    (hψ : ∀ x x' ω ω', Z ω = Z ω' → ψ x x' ω = ψ x x' ω') (hψ1 : ∀ x x' ω, |ψ x x' ω| ≤ 1) :
    |∑ p ∈ pairSet T Z, pairW T Z p * ψ (X p.1) (X p.2) p.1 -
        (∑ ω ∈ T, ∑ x : ZMod q, ∑ x' : ZMod q, ψ x x' ω / (q : ℝ) ^ 2) / (T.card : ℝ)| ≤
      2 * condTV T Z X := by
  rw [pair_avg_eq T Z X ψ hψ, ← sub_div, ← sum_sub_distrib]
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast card_pos.2 hT
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hsum_unif : ∑ _x : ZMod q, (1 / (q : ℝ)) = 1 := by
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; field_simp
  rw [abs_div, abs_of_pos hTc, condTV, mul_div_assoc', div_le_div_iff_of_pos_right hTc, mul_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun ω hω => ?_)
  set μ := condDist T Z X ω
  set ν : ℝ := 1 / (q : ℝ)
  have hμ1 : ∑ x : ZMod q, μ x = 1 := sum_condDist T Z X hω
  have hμ0 : ∀ x, 0 ≤ μ x := condDist_nonneg T Z X ω
  have hν0 : 0 ≤ ν := by positivity
  have hexp : ∑ x : ZMod q, ∑ x' : ZMod q, μ x * μ x' * ψ x x' ω -
      ∑ x : ZMod q, ∑ x' : ZMod q, ψ x x' ω / (q : ℝ) ^ 2 =
      ∑ x : ZMod q, ∑ x' : ZMod q,
        ((μ x - ν) * μ x' + ν * (μ x' - ν)) * ψ x x' ω := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x' _ => ?_
    simp only [ν]; field_simp; ring
  rw [hexp]
  calc |∑ x : ZMod q, ∑ x' : ZMod q, ((μ x - ν) * μ x' + ν * (μ x' - ν)) * ψ x x' ω|
      ≤ ∑ x : ZMod q, ∑ x' : ZMod q, (|μ x - ν| * μ x' + ν * |μ x' - ν|) := by
        refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun x _ => ?_)
        refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun x' _ => ?_)
        rw [abs_mul]
        have h1 : |(μ x - ν) * μ x' + ν * (μ x' - ν)| ≤ |μ x - ν| * μ x' + ν * |μ x' - ν| := by
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hμ0 x'), abs_of_nonneg hν0]
        calc _ ≤ (|μ x - ν| * μ x' + ν * |μ x' - ν|) * 1 :=
              mul_le_mul h1 (hψ1 x x' ω) (abs_nonneg _)
                (add_nonneg (mul_nonneg (abs_nonneg _) (hμ0 x')) (mul_nonneg hν0 (abs_nonneg _)))
          _ = _ := mul_one _
    _ = 2 * ∑ x : ZMod q, |μ x - ν| := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_mul, hμ1]
        have hνq : ν * (q : ℝ) = 1 := by simp only [ν]; field_simp
        rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc, hνq]; ring

/-! ## The special form and the ideal cube -/

/-- The cyclic group of a distinguished table on `t` blocks of widths `mw`. -/
abbrev Cyc {t : ℕ} (mw : Fin t → ℕ) := ∀ r : Fin t, ZMod (2 ^ mw r)

/-- Unit vector `x · e_r` in `Cyc mw`. -/
def unitAt {t : ℕ} (mw : Fin t → ℕ) (r : Fin t) (x : ZMod (2 ^ mw r)) : Cyc mw :=
  Pi.single (M := fun r => ZMod (2 ^ mw r)) r x

/-- The special form of the application: `G (y ω + ∑_i e_{asg i} · X i (ω i))`. -/
def specF {t k : ℕ} (mw : Fin t → ℕ) (asg : Fin k → Fin t)
    (X : (i : Fin k) → ℕ → ZMod (2 ^ mw (asg i))) (y : (Fin k → ℕ) → Cyc mw)
    (G : Cyc mw → ℂ) : (Fin k → ℕ) → ℂ :=
  fun ω => G (y ω + ∑ i, unitAt mw (asg i) (X i (ω i)))

/-- The multiplicative derivative of `G` in direction `asg`-coordinate `r` with endpoints
`x, x'`. -/
def dG {t : ℕ} (mw : Fin t → ℕ) (r : Fin t) (G : Cyc mw → ℂ) (x x' : ZMod (2 ^ mw r)) :
    Cyc mw → ℂ :=
  fun Y => G (Y + unitAt mw r x) * conj (G (Y + unitAt mw r x'))

/-- The ideal cube average: as `condCube`, but operand `0`'s pair of assigned coordinates is a
pair of independent uniform words (the operand itself still fixes the offsets `y`). -/
def idealCube {t : ℕ} (mw : Fin t → ℕ) : (k : ℕ) → (Fin k → Fin t) → (Fin k → Finset ℕ) →
    ((Fin k → ℕ) → Cyc mw) → (Cyc mw → ℂ) → ℝ
  | 0, _, _, y, G => (G (y Fin.elim0)).re
  | k + 1, asg, S, y, G =>
      (∑ ω ∈ S 0, ∑ x : ZMod (2 ^ mw (asg 0)), ∑ x' : ZMod (2 ^ mw (asg 0)),
        idealCube mw k (Fin.tail asg) (Fin.tail S) (fun ρ => y (Fin.cons ω ρ))
            (dG mw (asg 0) G x x') / ((2 ^ mw (asg 0) : ℕ) : ℝ) ^ 2) / ((S 0).card : ℝ)

lemma dG_bound {t : ℕ} (mw : Fin t → ℕ) (r : Fin t) {G : Cyc mw → ℂ} (hG : ∀ Y, ‖G Y‖ ≤ 1)
    (x x' : ZMod (2 ^ mw r)) (Y : Cyc mw) : ‖dG mw r G x x' Y‖ ≤ 1 := by
  unfold dG
  rw [norm_mul, Complex.norm_conj]
  calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (hG _) (hG _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma idealCube_abs_le_one {t : ℕ} (mw : Fin t → ℕ) : ∀ (k : ℕ) (asg : Fin k → Fin t)
    (S : Fin k → Finset ℕ) (y : (Fin k → ℕ) → Cyc mw) (G : Cyc mw → ℂ),
    (∀ i, (S i).Nonempty) → (∀ Y, ‖G Y‖ ≤ 1) → |idealCube mw k asg S y G| ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro asg S y G _ hG
    exact le_trans (Complex.abs_re_le_norm _) (hG _)
  | succ k ih =>
    intro asg S y G hS hG
    simp only [idealCube]
    have hTc : (0 : ℝ) < (S 0).card := by exact_mod_cast card_pos.2 (hS 0)
    set q : ℕ := 2 ^ mw (asg 0)
    have hq : (0 : ℝ) < (q : ℝ) := by positivity
    rw [abs_div, abs_of_pos hTc, div_le_one hTc]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have hbd : ∀ ω ∈ S 0, |∑ x : ZMod q, ∑ x' : ZMod q,
        idealCube mw k (Fin.tail asg) (Fin.tail S) (fun ρ => y (Fin.cons ω ρ))
          (dG mw (asg 0) G x x') / (q : ℝ) ^ 2| ≤ 1 := by
      intro ω _
      refine le_trans (abs_sum_le_sum_abs _ _) ?_
      calc _ ≤ ∑ _x : ZMod q, ∑ _x' : ZMod q, 1 / (q : ℝ) ^ 2 := by
            refine sum_le_sum fun x _ => le_trans (abs_sum_le_sum_abs _ _) ?_
            refine sum_le_sum fun x' _ => ?_
            rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) ^ 2)]
            exact div_le_div_of_nonneg_right
              (ih _ _ _ _ (fun i => hS i.succ) (dG_bound mw (asg 0) hG x x')) (by positivity)
        _ = 1 := by
            simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
            field_simp
    calc _ ≤ ∑ _ω ∈ S 0, (1 : ℝ) := sum_le_sum hbd
      _ = (S 0).card := by simp

/-- **Conditional cube vs ideal cube.**  For the special form `specF`, the conditional cube
average differs from the ideal cube average by at most `2 ∑_i condTV i`. -/
theorem cond_vs_ideal {t : ℕ} (mw : Fin t → ℕ) : ∀ (k : ℕ) (asg : Fin k → Fin t)
    (S : Fin k → Finset ℕ) (Z : Fin k → ℕ → ℕ)
    (X : (i : Fin k) → ℕ → ZMod (2 ^ mw (asg i))) (y : (Fin k → ℕ) → Cyc mw) (G : Cyc mw → ℂ),
    (∀ i, (S i).Nonempty) → (∀ Y, ‖G Y‖ ≤ 1) →
    (∀ ω ω' : Fin k → ℕ, (∀ i, Z i (ω i) = Z i (ω' i)) → y ω = y ω') →
    |condCube k S Z (specF mw asg X y G) - idealCube mw k asg S y G| ≤
      2 * ∑ i, condTV (S i) (Z i) (X i) := by
  intro k
  induction k with
  | zero =>
    intro asg S Z X y G _ _ _
    simp [condCube, idealCube, specF]
  | succ k ih =>
    intro asg S Z X y G hS hG hy
    -- doubled function is again of the special form
    have hdbl : ∀ p ∈ pairSet (S 0) (Z 0),
        (fun ρ => specF mw asg X y G (Fin.cons p.1 ρ) *
            conj (specF mw asg X y G (Fin.cons p.2 ρ))) =
          specF mw (Fin.tail asg) (fun i => X i.succ) (fun ρ => y (Fin.cons p.1 ρ))
            (dG mw (asg 0) G (X 0 p.1) (X 0 p.2)) := by
      intro p hp
      have hz : Z 0 p.2 = Z 0 p.1 := (mem_filter.1 hp).2
      funext ρ
      have hyy : y (Fin.cons p.2 ρ) = y (Fin.cons p.1 ρ) :=
        hy _ _ (fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using hz
          · simp)
      have e : ∀ a b : Cyc mw, y (Fin.cons p.1 ρ) + (a + b) = y (Fin.cons p.1 ρ) + b + a := by
        intro a b; abel
      simp only [specF, dG, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hyy, Fin.tail]
      rw [e, e]
    set q : ℕ := 2 ^ mw (asg 0)
    set ψ : ZMod q → ZMod q → ℕ → ℝ := fun x x' ω =>
      idealCube mw k (Fin.tail asg) (Fin.tail S) (fun ρ => y (Fin.cons ω ρ))
        (dG mw (asg 0) G x x') with hψdef
    have hψ : ∀ x x' ω ω', Z 0 ω = Z 0 ω' → ψ x x' ω = ψ x x' ω' := by
      intro x x' ω ω' hz
      have : (fun ρ => y (Fin.cons ω ρ)) = (fun ρ => y (Fin.cons ω' ρ)) := by
        funext ρ
        exact hy _ _ (fun i => by
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using hz
          · simp)
      simp only [hψdef, this]
    have hψ1 : ∀ x x' ω, |ψ x x' ω| ≤ 1 := fun x x' ω =>
      idealCube_abs_le_one mw k _ _ _ _ (fun i => hS i.succ) (dG_bound mw (asg 0) hG x x')
    set P := pairSet (S 0) (Z 0)
    set w := pairW (S 0) (Z 0)
    set C : ℕ × ℕ → ℝ := fun p => condCube k (Fin.tail S) (Fin.tail Z)
      (specF mw (Fin.tail asg) (fun i => X i.succ) (fun ρ => y (Fin.cons p.1 ρ))
        (dG mw (asg 0) G (X 0 p.1) (X 0 p.2)))
    have hcond : condCube (k + 1) S Z (specF mw asg X y G) = ∑ p ∈ P, w p * C p := by
      simp only [condCube]
      refine sum_congr rfl fun p hp => ?_
      rw [hdbl p hp]
    have hideal : idealCube mw (k + 1) asg S y G =
        (∑ ω ∈ S 0, ∑ x : ZMod q, ∑ x' : ZMod q, ψ x x' ω / (q : ℝ) ^ 2) / ((S 0).card : ℝ) := by
      simp only [idealCube]; rfl
    have hsplit : condCube (k + 1) S Z (specF mw asg X y G) - idealCube mw (k + 1) asg S y G =
        (∑ p ∈ P, w p * (C p - ψ (X 0 p.1) (X 0 p.2) p.1)) +
          (∑ p ∈ P, w p * ψ (X 0 p.1) (X 0 p.2) p.1 -
            (∑ ω ∈ S 0, ∑ x : ZMod q, ∑ x' : ZMod q, ψ x x' ω / (q : ℝ) ^ 2) /
              ((S 0).card : ℝ)) := by
      rw [hcond, hideal]
      simp only [mul_sub, sum_sub_distrib]; ring
    have hw0 : ∀ p ∈ P, 0 ≤ w p := fun p _ => pairW_nonneg _ _ p
    have hw1 : ∑ p ∈ P, w p = 1 := sum_pairW _ _ (hS 0)
    have hfirst : |∑ p ∈ P, w p * (C p - ψ (X 0 p.1) (X 0 p.2) p.1)| ≤
        2 * ∑ j : Fin k, condTV (S j.succ) (Z j.succ) (X j.succ) := by
      refine le_trans (abs_sum_le_sum_abs _ _) ?_
      calc _ ≤ ∑ p ∈ P, w p * (2 * ∑ j : Fin k, condTV (S j.succ) (Z j.succ) (X j.succ)) := by
            refine sum_le_sum fun p hp => ?_
            rw [abs_mul, abs_of_nonneg (hw0 p hp)]
            refine mul_le_mul_of_nonneg_left ?_ (hw0 p hp)
            have hyt : ∀ ρ ρ' : Fin k → ℕ, (∀ i, Fin.tail Z i (ρ i) = Fin.tail Z i (ρ' i)) →
                y (Fin.cons p.1 ρ) = y (Fin.cons p.1 ρ') := by
              intro ρ ρ' hρ
              exact hy _ _ (fun i => by
                refine Fin.cases ?_ (fun j => ?_) i
                · simp
                · simpa [Fin.tail] using hρ j)
            exact ih (Fin.tail asg) (Fin.tail S) (Fin.tail Z) (fun i => X i.succ)
              (fun ρ => y (Fin.cons p.1 ρ)) (dG mw (asg 0) G (X 0 p.1) (X 0 p.2))
              (fun i => hS i.succ) (dG_bound mw (asg 0) hG _ _) hyt
        _ = 2 * ∑ j : Fin k, condTV (S j.succ) (Z j.succ) (X j.succ) := by
            rw [← sum_mul, hw1, one_mul]
    have hsecond := pair_vs_uniform (S 0) (hS 0) (Z 0) (X 0) ψ hψ hψ1
    rw [hsplit, Fin.sum_univ_succ, mul_add]
    refine le_trans (abs_add_le _ _) ?_
    linarith

end

end ColumnCS
