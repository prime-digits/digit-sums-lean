import DigitSums.H1.D1220.B3PCFNodeB

/-!
# D1220 / (b3): PCF-7c, part C: `Node_PCJump` (the residual PCF-6) and degenerate / small-`n` cases
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

/-- **Node_PCJump** (PCF-6, Paper 1 l.2095-2120): the unsigned Type I counting bound for the
set of `m` in the top cell that are `δ`-near a jump of a Fejér-replaced factor at scale `j`
(`δ = M_F^{-1/2}`, `r_0 b^{j-l} > M_F^{1/2}`), for the weight `τ_{C_0} 1_{s_u ≤ S_0}`.
This is the content of the three bullets (majorant `ψ`, `h = 0`; `D_ρ > 8KUQ`; the divisor-weighted
Cauchy-Schwarz with the `ℓ²` jump sum `jump_range_sum`).  Hypothesis only; not proved here. -/
def Node_PCJump (b r C0 : ℕ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ C0 →
  ∀ ε Kc : ℝ, 0 < ε → ε < 1 / 100 → ∀ R0 : ℕ,
    ∃ C6 : ℝ, ∀ BF : ℝ, 0 < BF → ∃ (CJ : ℝ) (n0 : ℕ), 0 < CJ ∧
      ∀ n : ℕ, n0 ≤ n → ∀ (L R U0 Q0 : ℕ) (α : ℕ → ℂ) (f : TwCyl),
        PCCtx b r C0 ε Kc R0 n L R U0 Q0 α f →
        ∀ j : ℕ, collar b ε n ≤ j → j ≤ n - collar b ε n →
          ⌊MF BF n ^ ((1 : ℝ) / 2)⌋₊ < f.r0 * b ^ (j - collar b ε n) →
          typeIAbs (radNat (b * r))
            (fun m => if (m / b ^ (n - collar b ε n) = f.top ∧ m % b ^ collar b ε n = f.rz) ∧
                ¬ FarJ b f.r0 j (MF BF n ^ (-(1 : ℝ) / 2)) m then 1 else 0)
            (Finset.Ico L R) U0 Q0
            (fun u => if (sPart b u : ℝ) ≤ S0F BF n then (tauK C0 u : ℝ) else 0)
          ≤ CJ * (n : ℝ) ^ C6 *
            ((((b ^ (n - 2 * collar b ε n) : ℕ) : ℝ) + (U0 : ℝ) * Q0) * MF BF n ^ (-(1 : ℝ) / 16) +
              ((b ^ (n - 2 * collar b ε n) : ℕ) : ℝ) * ((b ^ n : ℕ) : ℝ) ^ (-(ε / 3)))

theorem UQ_le (b n U0 Q0 : ℕ) (hb : 2 ≤ b) (ε : ℝ) (hε : 0 < ε) (hU : 1 ≤ U0) (hQ : 1 ≤ Q0)
    (h : ((U0 : ℝ) * (Q0 : ℝ)) ≤ ((b ^ n : ℕ) : ℝ) ^ (1 - ε)) : U0 ≤ b ^ n ∧ Q0 ≤ b ^ n := by
  have hN : (1 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := by
    have : 1 ≤ b ^ n := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  have h1 : ((b ^ n : ℕ) : ℝ) ^ (1 - ε) ≤ ((b ^ n : ℕ) : ℝ) := by
    calc ((b ^ n : ℕ) : ℝ) ^ (1 - ε) ≤ ((b ^ n : ℕ) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      _ = _ := Real.rpow_one _
  have hU' : (1 : ℝ) ≤ U0 := by exact_mod_cast hU
  have hQ' : (1 : ℝ) ≤ Q0 := by exact_mod_cast hQ
  constructor
  · have : (U0 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := by nlinarith
    exact_mod_cast this
  · have : (Q0 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) := by nlinarith
    exact_mod_cast this

end D1220.B3
