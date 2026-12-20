import Mathlib
import DigitSums.H1.FullLevelJoint
import DigitSums.H1.Step4Bound

/-!
# prop:term-full Step 4, Subcase B: the square of one frequency `θ` (Duet E, p1b1, 20 Dec 2026)

Paper 1 (v4.2, prop:term-full, Subcase B): in the square `S_θ`, for `u₁ ≠ u₂`, `g ≤ T₁`,
"the inner `v`-sum has frequency `x₀ + h d₁²g²e₂e₂'α₂`. With `ε_v := T₁/L_v*`, good tuples save
`T₁^{-1}`, and the bad fraction (`‖x₀ + h d₁²g²e₂e₂'α₂‖ < ε_v`) is `O(T₁^{-1})` by Lemma lem:joint."

* `good_bad_sum`: if each inner sum is `≤ L` and `≤ 1/(2‖x_t‖)`, and at most `B` tuples have
  `‖x_t‖ ≤ T/L`, then `∑_t |s_t| ≤ #tuples · L/(2T) + B L`.
* `inner_geom`: the inner sum `∑_{a<v≤b} e(v x)` satisfies both bounds (`L ≥ b − a`).
* `subcaseB_square_bound`: with the bad count from `FullLevel.termFull_subcaseB_bad_lt`
  (Duet A, lem:joint under the Subcase B hypothesis), for tuples `(d,e,e',h)` in the dyadic box
  and `h` in a window of length `H`:
  `∑_t |∑_{a_t<v≤b_t} e(v x_t)| ≤ #tuples · L/(2T) + L · D R² H / T`, where
  `x_t = x(d,e,e') + h d² g² e e' α`, `b_t − a_t ≤ L`, `T^{201} ≤ L`.

The remaining assembly of Subcase B (Cauchy–Schwarz in `(d₁, v)` producing these tuples,
`#tuples ≪ D R² H`, the diagonal and `g > T₁`) is not done here.

No `sorry`, no `axiom`, no `native_decide`.
-/

set_option maxRecDepth 100000

namespace DigitSums.H1.P1B1.TermFullSubcaseB

open scoped BigOperators
open Finset
open DigitSums.H1

/-- Good/bad split of a sum of inner sums. -/
theorem good_bad_sum {ι : Type*} (Tp : Finset ι) (s fr : ι → ℝ) {L T B : ℝ} (hT : 0 < T)
    (hL : 0 < L) (hs0 : ∀ t ∈ Tp, 0 ≤ s t) (hsL : ∀ t ∈ Tp, s t ≤ L)
    (hsg : ∀ t ∈ Tp, T / L < Spec.dnint (fr t) → s t ≤ 1 / (2 * Spec.dnint (fr t)))
    (hbad : ((Tp.filter (fun t => Spec.dnint (fr t) ≤ T / L)).card : ℝ) ≤ B) :
    ∑ t ∈ Tp, s t ≤ (Tp.card : ℝ) * (L / (2 * T)) + B * L := by
  rw [← sum_filter_add_sum_filter_not Tp (fun t => Spec.dnint (fr t) ≤ T / L)]
  have hgood : ∑ t ∈ Tp.filter (fun t => ¬ Spec.dnint (fr t) ≤ T / L), s t ≤
      (Tp.card : ℝ) * (L / (2 * T)) := by
    calc ∑ t ∈ Tp.filter (fun t => ¬ Spec.dnint (fr t) ≤ T / L), s t
        ≤ ∑ t ∈ Tp.filter (fun t => ¬ Spec.dnint (fr t) ≤ T / L), L / (2 * T) := by
          refine sum_le_sum fun t ht => ?_
          obtain ⟨htT, hgt⟩ := mem_filter.mp ht
          push Not at hgt
          refine (hsg t htT hgt).trans ?_
          have hpos : 0 < T / L := div_pos hT hL
          rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
          have : T < L * Spec.dnint (fr t) := by
            rw [div_lt_iff₀ hL] at hgt; linarith
          nlinarith
      _ = ((Tp.filter (fun t => ¬ Spec.dnint (fr t) ≤ T / L)).card : ℝ) * (L / (2 * T)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (Tp.card : ℝ) * (L / (2 * T)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast card_filter_le _ _
  have hbadsum : ∑ t ∈ Tp.filter (fun t => Spec.dnint (fr t) ≤ T / L), s t ≤ B * L := by
    calc ∑ t ∈ Tp.filter (fun t => Spec.dnint (fr t) ≤ T / L), s t
        ≤ ∑ t ∈ Tp.filter (fun t => Spec.dnint (fr t) ≤ T / L), L :=
          sum_le_sum fun t ht => hsL t (mem_filter.mp ht).1
      _ = ((Tp.filter (fun t => Spec.dnint (fr t) ≤ T / L)).card : ℝ) * L := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ B * L := mul_le_mul_of_nonneg_right hbad hL.le
  linarith

/-- The inner geometric sum satisfies both bounds used in `good_bad_sum`. -/
theorem inner_geom (a b : ℕ) (hab : a ≤ b) (x L : ℝ) (hL : (b : ℝ) - a ≤ L) :
    ‖∑ v ∈ Ioc a b, Spec.e (v * x)‖ ≤ L ∧
      (Spec.dnint x ≠ 0 → ‖∑ v ∈ Ioc a b, Spec.e (v * x)‖ ≤ 1 / (2 * Spec.dnint x)) := by
  have h := Step4BoundAux.geom_min a b hab x L hL
  refine ⟨?_, fun hx => ?_⟩
  · split_ifs at h with h0
    · exact h
    · exact h.trans (min_le_left _ _)
  · rw [if_neg hx] at h; exact h.trans (min_le_right _ _)

/-- The frequency of the inner `v`-sum at a tuple `t = (d, e, e', h)`. -/
noncomputable def freq (x : ℕ → ℕ → ℕ → ℝ) (g : ℕ) (α : ℝ) (t : ℕ × ℕ × ℕ × ℤ) : ℝ :=
  x t.1 t.2.1 t.2.2.1 + (t.2.2.2 : ℝ) * (t.1 : ℝ) ^ 2 * (g : ℝ) ^ 2 * t.2.1 * t.2.2.1 * α

/-- **Subcase B square bound for one frequency.** -/
theorem subcaseB_square_bound : ∃ Tstar : ℝ, 1 ≤ Tstar ∧ ∀ T : ℝ, Tstar ≤ T →
    ∀ g : ℕ, 1 ≤ g → (g : ℝ) ≤ T → ∀ (H D R α X c0 L : ℝ),
    T ^ 200 ≤ H → T ^ 201 ≤ L → 1 ≤ D → 1 ≤ R → 0 < X →
    (∀ q3 : ℕ, 1 ≤ q3 → (q3 : ℝ) ≤ T ^ 600 → X * T ^ 600 < Spec.dnint (q3 * α)) →
    T / L ≤ c0 * T * (g : ℝ) ^ 2 * X * (H * D ^ 2 * R ^ 2) → c0 ≤ T ^ 437 →
    ∀ (x h0 : ℕ → ℕ → ℕ → ℝ) (Tp : Finset (ℕ × ℕ × ℕ × ℤ)) (va vb : ℕ × ℕ × ℕ × ℤ → ℕ),
      (∀ t ∈ Tp, t.1 ∈ Spec.dy D ∧ t.2.1 ∈ Spec.dy R ∧ t.2.2.1 ∈ Spec.dy R ∧
        h0 t.1 t.2.1 t.2.2.1 ≤ (t.2.2.2 : ℝ) ∧ (t.2.2.2 : ℝ) ≤ h0 t.1 t.2.1 t.2.2.1 + H) →
      (∀ t ∈ Tp, va t ≤ vb t ∧ (vb t : ℝ) - va t ≤ L) →
      ∑ t ∈ Tp, ‖∑ v ∈ Ioc (va t) (vb t), Spec.e (v * freq x g α t)‖ ≤
        (Tp.card : ℝ) * (L / (2 * T)) + D * R ^ 2 * H / T * L := by
  obtain ⟨Tstar, hT1, hbad⟩ := FullLevel.termFull_subcaseB_bad_lt
  refine ⟨Tstar, hT1, ?_⟩
  intro T hT g hg hgT H D R α X c0 L hH hLT hD hR hX hB hEle hc0 x h0 Tp va vb hbox hv
  have hT1' : (1 : ℝ) ≤ T := le_trans hT1 hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hLT
  have hE : 0 < T / L := div_pos hTpos hLpos
  have hEi : T ^ 200 ≤ (T / L)⁻¹ := by
    rw [inv_div, le_div_iff₀ hTpos]
    calc T ^ 200 * T = T ^ 201 := by ring
      _ ≤ L := hLT
  have hS : FullLevel.BadSet D R H (T / L) α g x h0 (Tp.filter (fun t => Spec.dnint (freq x g α t) ≤ T / L)) := by
    intro t ht
    obtain ⟨htT, hle⟩ := mem_filter.mp ht
    obtain ⟨h1, h2, h3, h4, h5⟩ := hbox t htT
    exact ⟨h1, h2, h3, h4, h5, hle⟩
  have hc1 := hbad T hT g hg hgT H (T / L) D R α X c0 hH hE hEi hD hR hX
  have hc2 := hc1 hB
  have hc3 := hc2 hEle hc0 x h0 _ hS
  refine good_bad_sum Tp (fun t => ‖∑ v ∈ Ioc (va t) (vb t), Spec.e (v * freq x g α t)‖) (freq x g α) hTpos hLpos
    (fun _ _ => norm_nonneg _) (fun t ht => (inner_geom _ _ (hv t ht).1 _ L (hv t ht).2).1)
    (fun t ht hgt => (inner_geom _ _ (hv t ht).1 _ L (hv t ht).2).2 (by
      intro h0'; rw [h0'] at hgt; linarith)) hc3.le |>.trans (le_of_eq ?_)
  ring

end DigitSums.H1.P1B1.TermFullSubcaseB

#print axioms DigitSums.H1.P1B1.TermFullSubcaseB.good_bad_sum
#print axioms DigitSums.H1.P1B1.TermFullSubcaseB.inner_geom
#print axioms DigitSums.H1.P1B1.TermFullSubcaseB.subcaseB_square_bound
