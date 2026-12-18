import Mathlib
import DigitSums.H1A.Spec
import DigitSums.H1A.InternalSpecs
/-!
# Low-weight gap node (Q9117 re-anchoring target)

`InternalSpecs.prop_gap` asks for the harmonic gap bound for *every* end mask. The Section 2
descent (`H1Descent`) applies it only to terminal Walsh masks whose weight it has already bounded
(`walshWtOf ≤ K_w · B` with `B ≍ Z(n)`). Paper 1 v2 likewise proves its terminal ("physical
one-letter") estimate only for patterns with at most `ε Z(n)` defects (frozen ll. 778–800).

`prop_gap_lowWeight` is the weaker node with that weight hypothesis. It is the faithful target
for the next run. The bridge `prop_gap → prop_gap_lowWeight` is proved here. Re-routing
`H1Descent` to need only the weaker node is left open (NEXT-ATTACK.md).
-/

namespace H1AGapLW

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs
open scoped BigOperators Classical

noncomputable section

/-- Hamming weight of a binary word. -/
def wt {n : ℕ} (w : Word n) : ℕ := (univ.filter (fun i : Fin n => w i ≠ 0)).card

/-- `prop_gap` restricted to end masks of weight `≤ K · Z(n)`, with constants depending on `K`. -/
def prop_gap_lowWeight : Prop :=
  ∀ K : ℝ, 0 < K → ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, 1 ≤ n →
      let k := 8 * n / 25
      let u := 17 * n / 25
      let H : ℝ := (2 : ℝ) ^ u
      ∀ l : ℕ, (l : ℝ) ≤ a * (n : ℝ) → 2 * l ≤ n →
        ∀ (sc : Label → ℂ) (mask : Label → Word n),
          (∀ z ∈ cells n l, ‖sc z‖ ≤ 1) →
          (∀ z ∈ cells n l, ∀ i : Fin n, k ≤ i.val → i.val < u → mask z i = 0) →
          (∀ z ∈ cells n l, (wt (mask z) : ℝ) ≤ K * Z n) →
          ∀ (L U : ℕ) (j : ℤ), 2 ^ (n - 1) ≤ L → L ≤ U → U ≤ 2 ^ n →
            ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) *
                  (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
                  eC (((j : ℝ) * (m : ℝ)) / H)) / (2 : ℂ) ^ n‖ ≤
              C * Real.exp (-c * gapY n)

/-- The full node implies the low-weight node (it drops one hypothesis). -/
theorem prop_gap_lowWeight_of_prop_gap (h : prop_gap) : prop_gap_lowWeight := by
  intro K _
  obtain ⟨a, c, C, ha, hc, hC, hgap⟩ := h
  refine ⟨a, c, C, ha, hc, hC, ?_⟩
  intro n hn k u H l hl h2l sc mask hsc hmask _ L U j hL hLU hU
  exact hgap n hn l hl h2l sc mask hsc hmask L U j hL hLU hU

/-- Effective low-weight gap node, in the form the descent can consume: the collar constant `a`
does not depend on the weight parameter `K`, and the decay constants are computable functions of
`K` (rule E). Constants: `c = 1/(cInv K + 1)`, `C = Cn K + 1`. -/
def prop_gap_lowWeight_eff : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ cInv Cn : ℕ → ℕ, Computable cInv ∧ Computable Cn ∧
    ∀ K n : ℕ, 1 ≤ n →
      let k := 8 * n / 25
      let u := 17 * n / 25
      let H : ℝ := (2 : ℝ) ^ u
      ∀ l : ℕ, (l : ℝ) ≤ a * (n : ℝ) → 2 * l ≤ n →
        ∀ (sc : Label → ℂ) (mask : Label → Word n),
          (∀ z ∈ cells n l, ‖sc z‖ ≤ 1) →
          (∀ z ∈ cells n l, ∀ i : Fin n, k ≤ i.val → i.val < u → mask z i = 0) →
          (∀ z ∈ cells n l, (wt (mask z) : ℝ) ≤ (K : ℝ) * Z n) →
          ∀ (L U : ℕ) (j : ℤ), 2 ^ (n - 1) ≤ L → L ≤ U → U ≤ 2 ^ n →
            ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                ((weightDn m : ℝ) : ℂ) *
                  (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
                  eC (((j : ℝ) * (m : ℝ)) / H)) / (2 : ℂ) ^ n‖ ≤
              ((Cn K : ℝ) + 1) * Real.exp (-(gapY n / ((cInv K : ℝ) + 1)))

theorem gapY_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ gapY n := by
  unfold gapY
  have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (Real.rpow_nonneg (Real.log_nonneg h1) _)

/-- The full node implies the effective low-weight node (constant witnesses). -/
theorem prop_gap_lowWeight_eff_of_prop_gap (h : prop_gap) : prop_gap_lowWeight_eff := by
  obtain ⟨a, c, C, ha, hc, hC, hgap⟩ := h
  obtain ⟨N1, hN1⟩ := exists_nat_one_div_lt hc
  obtain ⟨N2, hN2⟩ := exists_nat_ge C
  refine ⟨a, ha, fun _ => N1, fun _ => N2, Computable.const N1, Computable.const N2, ?_⟩
  intro K n hn k u H l hl h2l sc mask hsc hmask _ L U j hL hLU hU
  refine le_trans (hgap n hn l hl h2l sc mask hsc hmask L U j hL hLU hU) ?_
  have hg := gapY_nonneg hn
  have hpos : (0 : ℝ) < (N1 : ℝ) + 1 := by positivity
  apply mul_le_mul (by linarith) _ (Real.exp_pos _).le (by positivity)
  apply Real.exp_le_exp.mpr
  have : gapY n / ((N1 : ℝ) + 1) ≤ c * gapY n := by
    rw [div_le_iff₀ hpos]
    have h1 : 1 / ((N1 : ℝ) + 1) * ((N1 : ℝ) + 1) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hN1.le hg]
  linarith

end

end H1AGapLW

#print axioms H1AGapLW.prop_gap_lowWeight_of_prop_gap
#print axioms H1AGapLW.prop_gap_lowWeight_eff_of_prop_gap
