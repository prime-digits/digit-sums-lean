import Mathlib
import DigitSums.H1A.SigDescShell
import DigitSums.H1A.GapCloseDescent
/-!
# Check of the weight abstraction on `weightDn` (`SigDescCheck`)

`SigDesc.shell_estimate_w` at `w = weightDn` reproduces `GapCloseDescent.shell_estimate_t`
(same statement, via `type_of%`): (W-EVEN) is `Descent.even_part_bound`, (W-SAMP) follows from
`prop_sampler_at` at `Λ` and `1` by `weightDn = Λ − 2·1` on odd `m`.  So the generic hypotheses
are no stronger than what the unweighted descent already had.
-/

namespace SigDesc

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40cWalsh H1Descent
open scoped BigOperators Classical

noncomputable section

/-- (W-SAMP) for a weight `w`, sampler constants `W`, `K`. -/
def SampW (wt : ℕ → ℝ) (W K : ℕ → ℕ) : Prop :=
  ∀ (D mκ b₀ S : ℕ), 2 ≤ D →
  let κ : ℝ := 1 / ((mκ : ℝ) + 5)
  let w : ℝ := 1 / ((W (Nat.pair D mκ) : ℝ) + 1)
  let M_const : ℝ := (K (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1
  ∀ (n b l : ℕ) (lo hi : Fin b → ℕ),
    1 ≤ n → b ≤ b₀ → 1 ≤ l → (l : ℝ) ≤ w * (n : ℝ) + 1 → 2 * l ≤ n →
    (∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n ∧ ((hi j - lo j : ℕ) : ℝ) ≤ w * (n : ℝ) + 1) →
    (∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j) →
    ∀ (E : ℕ → ℂ) (M₀ M u : ℝ),
      0 ≤ M₀ → 0 ≤ M → 0 ≤ u → u ≤ 1 →
      (∀ m ∈ range (2 ^ n), m % 2 = 1 → ‖E m‖ ≤ M₀) →
      (∀ z ∈ cells n l,
        ∃ (ι : Finset ℕ) (coeff : ℕ → ℂ)
          (distT : ℕ → BlockTable lo hi)
          (numOther : ℕ → ℕ)
          (otherT : ∀ α : ℕ, Fin (numOther α) → BlockTable lo hi),
          (∑ α ∈ ι, ‖coeff α‖ ≤ M) ∧
          (∀ α ∈ ι,
            1 ≤ (distT α).t ∧
            BlockTableValid D (distT α) ∧
            (1 + numOther α ≤ S / 2) ∧
            (∀ r : Fin (distT α).t,
              let j := (distT α).idx r
              lo j < hi j ∧
              κ * (n : ℝ) ≤ (lo j : ℝ) ∧
              (hi j : ℝ) ≤ (1 - κ) * (n : ℝ)) ∧
            (∀ q : Fin (numOther α),
              BlockTableValid D (otherT α q) ∧
              ∃ r : Fin (distT α).t,
                ∀ r' : Fin (otherT α q).t, (otherT α q).idx r' ≠ (distT α).idx r) ∧
            (∀ s : Fin (distT α).t → ℕ,
              (∀ r, 2 ≤ s r ∧ s r ≤ S + 2 * D) →
              cartesianBoxNorm (fun r => hi ((distT α).idx r) - lo ((distT α).idx r))
                s (distT α).val ≤ u)) ∧
          (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n l m = z →
            E m = ∑ α ∈ ι, coeff α * evalBlockTable (distT α) m *
              ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m)) →
      ∀ (L U : ℕ), 1 ≤ L → L ≤ U → U ≤ 2 ^ n →
          ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              ((wt m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n‖ ≤
            3 * (M_const * (n : ℝ) ^ M_const *
              (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const)))

/-- (W-SAMP) for `weightDn` from `prop_sampler_at` (`Λ − 2·1`). -/
theorem sampW_weightDn {W K : ℕ → ℕ} (h : prop_sampler_at W K) : SampW weightDn W K := by
  intro D mκ b₀ S hD κ w M_const n b l lo hi h1 h2 h3 h4 h5 h6 h7 E M₀ M u h8 h9 h10 h11 h12 h13
    L U h14 h15 h16
  have hlam := h D mκ b₀ S hD n b l lo hi h1 h2 h3 h4 h5 h6 h7 E M₀ M u h8 h9 h10 h11
    h12 h13 L U h14 h15 h16 ArithmeticFunction.vonMangoldt (Or.inl rfl)
  have hone := h D mκ b₀ S hD n b l lo hi h1 h2 h3 h4 h5 h6 h7 E M₀ M u h8 h9 h10 h11
    h12 h13 L U h14 h15 h16 (fun _ => 1) (Or.inr rfl)
  have hsplit :
      (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
        ((weightDn m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n =
      (∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
        ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n -
      2 * ((∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
        ((((fun _ => (1 : ℝ)) m : ℝ) : ℂ)) * E m) / (2 : ℂ) ^ n) := by
    rw [← mul_div_assoc, ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun m hm => ?_
    have hodd : m % 2 = 1 := (Finset.mem_filter.mp hm).2.2.2
    unfold weightDn; rw [if_pos hodd]; push_cast; ring
  rw [hsplit]
  refine le_trans (norm_sub_le _ _) ?_
  rw [norm_mul, Complex.norm_ofNat]
  linarith

/-- **Check:** the generic shell estimate at `weightDn` is `GapCloseDescent.shell_estimate_t`. -/
theorem shell_estimate_t_check : type_of% @GapCloseDescent.shell_estimate_t := by
  intro K_box W_samp K_samp hbox hsamp a c C ha hc hC Kw hgap hmass A Cg ci hAg hCg hcg d hd hKw
    n hn v P hv hP L U hL hLU hU
  exact shell_estimate_w weightDn (fun _ L U f hf => even_part_bound L U f hf) hbox
    (sampW_weightDn hsamp) ha hc hC hgap hmass hAg hCg hcg d hd hKw n hn v P hv hP L U hL hLU hU

end

end SigDesc

#print axioms SigDesc.sampW_weightDn
#print axioms SigDesc.shell_estimate_t_check
