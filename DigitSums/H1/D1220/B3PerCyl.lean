import DigitSums.H1.D1220.B3TermParts

/-!
# D1220 / (b3): eq:per-cylinder (l.1874-1878) split into the paper's sub-steps

Paper 1 v4.3, proof of `thm:typeI-level-one`, Step 2 (Fejér truncation, l.1883-1933) and
Step 3 (Dirichlet dichotomy, Subcases A and B, l.1935-1996), for one cylinder `f` on one
interior top cell `z`, with the weight restricted to `s_u ≤ S_0`.

## The `r_0` issue (recorded, not hidden)
The constants of Step 2 are `O_{b,r_0}(1)` (l.1894: "`O_{b,r_0}(1)` smooth pieces, variation
`O_{b,r_0}(1)`"; l.1898: "`ℓ^1` mass `O_{b,r_0}(log M_F)`"), Step 2 also loses
`r_0 M_z` (l.1917-1918), and Subcase A needs `q' ≤ r_0 N^{ε/4} < X_0/2` (l.1960).  Yet l.1877/1879 assert `C_6 = C_6(b, r, C_0)`, and neither
eq:per-cylinder nor `TwCyl.WF` (l.1810: only `(r_0,b) = 1`, `rad(b r_0) ∣ W`) bounds `r_0`.
So eq:per-cylinder is stated here as `Node_PerCylinderR0`: an explicit hypothesis
`f.r0 ≤ R0`, constants depending on `R0`.  `Node_TerminalR0` (all cylinders of `T` with
`r_0 ≤ R_0`) follows from it (`node_terminalR0_of_parts`).  To wire this to
`Node_StructDecomp` one needs `r_0 ≤ R_0(b, r, d)` for the cylinders it produces;
l.1484 (proof of prop:struct-decomp) gives `r_0 ∣ r'` with `r'` the run denominator,
which is `O_{b,r,d}(1)`, but the current `Node_StructDecomp` / `TermWF` do not record it.
**Gap**: `Node_StructDecomp` must be strengthened by `∀ p ∈ T, p.2.r0 ≤ R_0(b,r,d)`.

## Sub-steps (each stated as in the paper, each strictly smaller than eq:per-cylinder)
* `Node_PCFejer` (Step 2, l.1883-1933): on `z`, `f` is replaced by a trigonometric polynomial
  `1_z Σ_θ c_θ e(θ m)` with `Σ|c_θ| ≤ 𝓜_F = (C log M_F)^R` and frequencies
  `θ = Σ_{j∈S} c_j/(r_0 b^j)`, `S ⊂ [l, n-l]`, `|S| ≪ log n`, `|c_j| ≪ (log n) M_F`, at cost
  `≪ n^{C_6}((M_z + UQ) M_F^{-1/16} + M_z N^{-ε/3})`.
* `Node_PCSubcaseA` (l.1949-1966): `v_1 ≤ V_0`: `𝓜_F |𝒯(θ)| ≪ UQ e^{3√n}`.
* `Node_PCSubcaseB` (l.1968-1996): `V_0 < v_1 ≤ X_0`: `𝓜_F |𝒯(θ)| ≪ M_z e^{-√n/16}`.
Here `V_0 = e^{√n}`, `X_0 = M_z / V_0^2` and `a_1/v_1` is the Dirichlet approximation of
`α = b^l θ` (l.1944-1947); Dirichlet's theorem is Mathlib's
`Real.exists_rat_abs_sub_le_and_den_le`.

Proved here: the assembly `Node_PerCylinderR0 ⇐ Node_PCFejer ∧ Node_PCSubcaseA ∧
Node_PCSubcaseB` (`node_perCylinderR0_of_parts`), and `Node_TerminalR0` from
`Node_TermEndpoint`, `Node_TermSTail` (both proved) and `Node_PerCylinderR0`.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

/-! ## Definitions -/

/-- `1_z(m) e(θ m)` on the top cell `z` of `f` (depth `l`). -/
noncomputable def expCell (b n l : ℕ) (f : TwCyl) (θ : ℝ) (m : ℕ) : ℂ :=
  if m / b ^ (n - l) = f.top ∧ m % b ^ l = f.rz then ePhase (θ * m) else 0

/-- The shape of the frequencies left by Step 2 (l.1931-1933):
`θ = Σ_{j ∈ S} c_j / (r_0 b^j)`, `S ⊂ [l, n - l]`, `|S| ≤ C_θ (1 + log n)` (`≤ 2R`),
`|c_j| ≤ C_θ (1 + log n) M_F` (`≪ R M_F`). -/
def ThetaShape (b n l r0 : ℕ) (Cθ MFv θ : ℝ) : Prop :=
  ∃ (S : Finset ℕ) (c : ℕ → ℤ), (∀ j ∈ S, l ≤ j ∧ j ≤ n - l) ∧
    ((S.card : ℕ) : ℝ) ≤ Cθ * (1 + Real.log n) ∧
    (∀ j ∈ S, (|(c j : ℝ)|) ≤ Cθ * (1 + Real.log n) * MFv) ∧
    θ = ∑ j ∈ S, (c j : ℝ) / ((r0 : ℝ) * (b : ℝ) ^ j)

/-- `𝓜_F = (C_{b,r_0} log M_F)^R`, `R ≤ C (1 + log n)` (l.1930-1931). -/
noncomputable def massF (Cθ BF : ℝ) (n : ℕ) : ℝ :=
  (Cθ * (1 + Real.log (MF BF n))) ^ (Cθ * (1 + Real.log n))

/-- `V_0 = e^{√n}` (l.1944). -/
noncomputable def V0 (n : ℕ) : ℝ := Real.exp (Real.sqrt n)

/-- The Dirichlet range `X_0 = M_z / V_0^2` (l.1944), as a natural number `≥ 1`. -/
noncomputable def X0D (b n l : ℕ) : ℕ := max 1 ⌊((b ^ (n - 2 * l) : ℕ) : ℝ) / V0 n ^ 2⌋₊

/-- The context of eq:per-cylinder: a top shell interval, `U_0 Q_0 ≤ N^{1-ε}`, a
`τ_{C_0}`-bounded weight, one well-formed cylinder with `r_0 ≤ R_0` on an interior top cell. -/
def PCCtx (b r C0 : ℕ) (ε Kc : ℝ) (R0 n L R U0 Q0 : ℕ) (α : ℕ → ℂ) (f : TwCyl) : Prop :=
  b ^ (n - 1) ≤ L ∧ L ≤ R ∧ R ≤ b ^ n ∧
  ((U0 : ℝ) * (Q0 : ℝ)) ≤ ((b ^ n : ℕ) : ℝ) ^ (1 - ε) ∧
  (∀ u, ‖α u‖ ≤ (tauK C0 u : ℝ)) ∧
  f.WF b r n (collar b ε n) (Kc * Real.log n) ∧ f.r0 ≤ R0 ∧
  f.Interior b n (collar b ε n) L R

/-! ## The nodes -/

/-- **Node_PerCylinderR0** = eq:per-cylinder (l.1874-1878) with the explicit bound
`r_0 ≤ R_0`; `C_6 = C_6(b, r, C_0, ε, K_c, R_0)` does not depend on `B_F`. -/
def Node_PerCylinderR0 (b r C0 : ℕ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ C0 →
  ∀ ε Kc : ℝ, 0 < ε → ε < 1 / 100 → ∀ R0 : ℕ,
    ∃ C6 : ℝ, ∀ BF : ℝ, 0 < BF →
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (L R U0 Q0 : ℕ) (α : ℕ → ℂ) (f : TwCyl),
        PCCtx b r C0 ε Kc R0 n L R U0 Q0 α f →
        typeISum (radNat (b * r)) (f.eval b n (collar b ε n)) (Finset.Ico L R) U0 Q0
            (alphaLow b (S0F BF n) α)
          ≤ C * ((((b ^ (n - 2 * collar b ε n) : ℕ) : ℝ) + (U0 : ℝ) * Q0) *
                (n : ℝ) ^ (C6 - BF / 16) +
              ((b ^ (n - 2 * collar b ε n) : ℕ) : ℝ) * Real.exp (-Real.sqrt n / 16) +
              (U0 : ℝ) * Q0 * Real.exp (3 * Real.sqrt n))

/-- **Node_TerminalR0**: `Node_Terminal` for combinations whose cylinders have `r_0 ≤ R_0`. -/
def Node_TerminalR0 (b r C0 : ℕ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ C0 →
  ∀ ε A Kc cT : ℝ, ∀ R0 : ℕ, 0 < ε → ε < 1 / 100 → 0 < A →
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
      ∀ (L R : ℕ), b ^ (n - 1) ≤ L → L ≤ R → R ≤ b ^ n →
      ∀ (U0 Q0 : ℕ) (α : ℕ → ℂ),
        ((U0 : ℝ) * (Q0 : ℝ)) ≤ ((b ^ n : ℕ) : ℝ) ^ (1 - ε) →
        (∀ u, ‖α u‖ ≤ (tauK C0 u : ℝ)) →
      ∀ T : List (ℂ × TwCyl), TermWF b r n (collar b ε n) (Kc * Real.log n) cT T →
        (∀ p ∈ T, p.2.r0 ≤ R0) →
        typeISum (radNat (b * r)) (termEval b n (collar b ε n) T) (Finset.Ico L R) U0 Q0 α
          ≤ C * ((b ^ n : ℕ) : ℝ) * (n : ℝ) ^ (-A)

/-- **Node_PCFejer** (Step 2, l.1883-1933): on the interior cell `z`, `f` equals
`1_z Σ_θ c_θ e(θ m)` up to an error whose Type I sum (weight `s_u ≤ S_0`, uniformly in `a`)
is `≪ n^{C_6}((M_z + UQ) M_F^{-1/16} + M_z N^{-ε/3})`; `Σ_θ |c_θ| ≤ 𝓜_F` and every `θ` has
the shape of l.1931-1933. -/
def Node_PCFejer (b r C0 : ℕ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ C0 →
  ∀ ε Kc : ℝ, 0 < ε → ε < 1 / 100 → ∀ R0 : ℕ,
    ∃ C6 Cθ : ℝ, 1 ≤ Cθ ∧ ∀ BF : ℝ, 0 < BF →
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (L R U0 Q0 : ℕ) (α : ℕ → ℂ) (f : TwCyl),
        PCCtx b r C0 ε Kc R0 n L R U0 Q0 α f →
        ∃ Θ : List (ℂ × ℝ),
          (Θ.map (fun p => ‖p.1‖)).sum ≤ massF Cθ BF n ∧
          (∀ p ∈ Θ, ThetaShape b n (collar b ε n) f.r0 Cθ (MF BF n) p.2) ∧
          typeISum (radNat (b * r))
              (fun m => f.eval b n (collar b ε n) m -
                (Θ.map (fun p => p.1 * expCell b n (collar b ε n) f p.2 m)).sum)
              (Finset.Ico L R) U0 Q0 (alphaLow b (S0F BF n) α)
            ≤ C * (n : ℝ) ^ C6 *
              ((((b ^ (n - 2 * collar b ε n) : ℕ) : ℝ) + (U0 : ℝ) * Q0) *
                  MF BF n ^ (-(1 : ℝ) / 16) +
                ((b ^ (n - 2 * collar b ε n) : ℕ) : ℝ) * ((b ^ n : ℕ) : ℝ) ^ (-(ε / 3)))

/-- **Node_PCSubcaseA** (l.1949-1966): if the Dirichlet approximation `a_1/v_1` of
`α = b^l θ` (`|α - a_1/v_1| ≤ 1/(v_1 X_0)`) has `v_1 ≤ V_0`, then
`𝓜_F |𝒯(θ)| ≪ UQ e^{3√n}`. -/
def Node_PCSubcaseA (b r C0 : ℕ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ C0 →
  ∀ ε Kc : ℝ, 0 < ε → ε < 1 / 100 → ∀ R0 : ℕ, ∀ Cθ : ℝ, 1 ≤ Cθ → ∀ BF : ℝ, 0 < BF →
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (L R U0 Q0 : ℕ) (α : ℕ → ℂ) (f : TwCyl),
        PCCtx b r C0 ε Kc R0 n L R U0 Q0 α f →
      ∀ θ : ℝ, ThetaShape b n (collar b ε n) f.r0 Cθ (MF BF n) θ →
      ∀ (a1 : ℤ) (v1 : ℕ), 1 ≤ v1 → Nat.Coprime a1.natAbs v1 →
        |(b : ℝ) ^ collar b ε n * θ - (a1 : ℝ) / v1| ≤ 1 / ((v1 : ℝ) * X0D b n (collar b ε n)) →
        (v1 : ℝ) ≤ V0 n →
        massF Cθ BF n * typeISum (radNat (b * r)) (expCell b n (collar b ε n) f θ)
            (Finset.Ico L R) U0 Q0 (alphaLow b (S0F BF n) α)
          ≤ C * ((U0 : ℝ) * Q0) * Real.exp (3 * Real.sqrt n)

/-- **Node_PCSubcaseB** (l.1968-1996): if `V_0 < v_1 ≤ X_0`, then
`𝓜_F |𝒯(θ)| ≪ M_z e^{-√n/16}`. -/
def Node_PCSubcaseB (b r C0 : ℕ) : Prop :=
  2 ≤ b → 2 ≤ r → 1 ≤ C0 →
  ∀ ε Kc : ℝ, 0 < ε → ε < 1 / 100 → ∀ R0 : ℕ, ∀ Cθ : ℝ, 1 ≤ Cθ → ∀ BF : ℝ, 0 < BF →
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (L R U0 Q0 : ℕ) (α : ℕ → ℂ) (f : TwCyl),
        PCCtx b r C0 ε Kc R0 n L R U0 Q0 α f →
      ∀ θ : ℝ, ThetaShape b n (collar b ε n) f.r0 Cθ (MF BF n) θ →
      ∀ (a1 : ℤ) (v1 : ℕ), 1 ≤ v1 → Nat.Coprime a1.natAbs v1 →
        |(b : ℝ) ^ collar b ε n * θ - (a1 : ℝ) / v1| ≤ 1 / ((v1 : ℝ) * X0D b n (collar b ε n)) →
        V0 n < (v1 : ℝ) → v1 ≤ X0D b n (collar b ε n) →
        massF Cθ BF n * typeISum (radNat (b * r)) (expCell b n (collar b ε n) f θ)
            (Finset.Ico L R) U0 Q0 (alphaLow b (S0F BF n) α)
          ≤ C * ((b ^ (n - 2 * collar b ε n) : ℕ) : ℝ) * Real.exp (-Real.sqrt n / 16)

/-! ## Elementary lemmas -/

theorem massF_pos {Cθ BF : ℝ} (hC : 1 ≤ Cθ) (hBF : 0 < BF) (n : ℕ) (hn : 1 ≤ n) :
    0 < massF Cθ BF n := by
  unfold massF
  have hM : 1 ≤ MF BF n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hx : (1 : ℝ) ≤ (n : ℝ) ^ BF := Real.one_le_rpow hn1 hBF.le
    unfold MF; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
      intro h; rw [Nat.floor_eq_zero] at h; linarith)
  have : 0 ≤ Real.log (MF BF n) := Real.log_nonneg hM
  apply Real.rpow_pos_of_pos
  nlinarith

/-- `M_F^{-1/16} ≤ 2 n^{-B_F/16}`. -/
theorem MF_inv_le (BF : ℝ) (hBF : 0 < BF) (n : ℕ) (hn : 1 ≤ n) :
    MF BF n ^ (-(1 : ℝ) / 16) ≤ 2 * (n : ℝ) ^ (-(BF / 16)) := by
  have h := (S0F_inv_le BF hBF n hn).2
  have hM : 0 ≤ MF BF n := by unfold MF; positivity
  have e : MF BF n ^ (-(1 : ℝ) / 16) = S0F BF n ^ (-(1 : ℝ) / 2) := by
    unfold S0F; rw [← Real.rpow_mul hM]; norm_num
  rw [e]; exact h

/-- `n^{C} N^{-ε/3} ≪ e^{-√n/16}`. -/
theorem poly_mul_Npow_le (b : ℕ) (hb : 2 ≤ b) (K ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ K * ((b ^ n : ℕ) : ℝ) ^ (-(ε / 3)) ≤ C * Real.exp (-Real.sqrt n / 16) := by
  obtain ⟨C, hC, h⟩ := poly_mul_bpow_exp_sqrt_le b hb K 0 (2 * ε / 3) (by positivity)
  refine ⟨C, hC, fun n hn => ?_⟩
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := h n hn
  rw [neg_zero, Real.rpow_zero, mul_one] at h1
  have e1 : ((b ^ n : ℕ) : ℝ) ^ (-(ε / 3)) = (b : ℝ) ^ (-(2 * ε / 3 / 2 * n)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]; ring_nf
  rw [e1]
  set x := Real.sqrt n
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have h2 : (n : ℝ) ^ K * (b : ℝ) ^ (-(2 * ε / 3 / 2 * n)) ≤ C * Real.exp (-(3 * x)) := by
    have he : 0 < Real.exp (3 * x) := Real.exp_pos _
    have e2 : Real.exp (-(3 * x)) = (Real.exp (3 * x))⁻¹ := Real.exp_neg _
    rw [e2, ← div_eq_mul_inv, le_div_iff₀ he]
    linarith
  have h3 : Real.exp (-(3 * x)) ≤ Real.exp (-x / 16) := Real.exp_le_exp.mpr (by linarith)
  exact h2.trans (mul_le_mul_of_nonneg_left h3 hC.le)

/-- Per frequency: Dirichlet's theorem and the two subcases. -/
theorem perTheta_le {b r C0 : ℕ} {ε Kc : ℝ} {R0 : ℕ} {Cθ BF CA CB : ℝ}
    (hA : ∀ (n : ℕ), 1 ≤ n → ∀ (L R U0 Q0 : ℕ) (α : ℕ → ℂ) (f : TwCyl),
        PCCtx b r C0 ε Kc R0 n L R U0 Q0 α f →
      ∀ θ : ℝ, ThetaShape b n (collar b ε n) f.r0 Cθ (MF BF n) θ →
      ∀ (a1 : ℤ) (v1 : ℕ), 1 ≤ v1 → Nat.Coprime a1.natAbs v1 →
        |(b : ℝ) ^ collar b ε n * θ - (a1 : ℝ) / v1| ≤ 1 / ((v1 : ℝ) * X0D b n (collar b ε n)) →
        (v1 : ℝ) ≤ V0 n →
        massF Cθ BF n * typeISum (radNat (b * r)) (expCell b n (collar b ε n) f θ)
            (Finset.Ico L R) U0 Q0 (alphaLow b (S0F BF n) α)
          ≤ CA * ((U0 : ℝ) * Q0) * Real.exp (3 * Real.sqrt n))
    (hB : ∀ (n : ℕ), 1 ≤ n → ∀ (L R U0 Q0 : ℕ) (α : ℕ → ℂ) (f : TwCyl),
        PCCtx b r C0 ε Kc R0 n L R U0 Q0 α f →
      ∀ θ : ℝ, ThetaShape b n (collar b ε n) f.r0 Cθ (MF BF n) θ →
      ∀ (a1 : ℤ) (v1 : ℕ), 1 ≤ v1 → Nat.Coprime a1.natAbs v1 →
        |(b : ℝ) ^ collar b ε n * θ - (a1 : ℝ) / v1| ≤ 1 / ((v1 : ℝ) * X0D b n (collar b ε n)) →
        V0 n < (v1 : ℝ) → v1 ≤ X0D b n (collar b ε n) →
        massF Cθ BF n * typeISum (radNat (b * r)) (expCell b n (collar b ε n) f θ)
            (Finset.Ico L R) U0 Q0 (alphaLow b (S0F BF n) α)
          ≤ CB * ((b ^ (n - 2 * collar b ε n) : ℕ) : ℝ) * Real.exp (-Real.sqrt n / 16))
    (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (n : ℕ) (hn : 1 ≤ n) (L R U0 Q0 : ℕ) (α : ℕ → ℂ) (f : TwCyl)
    (hctx : PCCtx b r C0 ε Kc R0 n L R U0 Q0 α f) (θ : ℝ)
    (hθ : ThetaShape b n (collar b ε n) f.r0 Cθ (MF BF n) θ) :
    massF Cθ BF n * typeISum (radNat (b * r)) (expCell b n (collar b ε n) f θ)
        (Finset.Ico L R) U0 Q0 (alphaLow b (S0F BF n) α)
      ≤ CA * ((U0 : ℝ) * Q0) * Real.exp (3 * Real.sqrt n) +
        CB * ((b ^ (n - 2 * collar b ε n) : ℕ) : ℝ) * Real.exp (-Real.sqrt n / 16) := by
  set l := collar b ε n
  set X := X0D b n l with hX
  have hX1 : 1 ≤ X := le_max_left _ _
  obtain ⟨q, hq1, hq2⟩ := Real.exists_rat_abs_sub_le_and_den_le ((b : ℝ) ^ l * θ) (n := X)
    (by omega)
  have hden : 1 ≤ q.den := q.den_pos
  have hdenR : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have happ : |(b : ℝ) ^ l * θ - (q.num : ℝ) / q.den| ≤ 1 / ((q.den : ℝ) * X) := by
    rw [← Rat.cast_def]
    refine hq1.trans ?_
    have hXR : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hA0 : 0 ≤ CA * ((U0 : ℝ) * Q0) * Real.exp (3 * Real.sqrt n) := by positivity
  have hB0 : 0 ≤ CB * ((b ^ (n - 2 * l) : ℕ) : ℝ) * Real.exp (-Real.sqrt n / 16) := by
    positivity
  by_cases hv : (q.den : ℝ) ≤ V0 n
  · have := hA n hn L R U0 Q0 α f hctx θ hθ q.num q.den hden q.reduced happ hv
    linarith
  · push Not at hv
    have := hB n hn L R U0 Q0 α f hctx θ hθ q.num q.den hden q.reduced happ hv hq2
    linarith

/-! ## The assembly of eq:per-cylinder -/

/-- **eq:per-cylinder from its sub-steps** (l.1874-1996). -/
theorem node_perCylinderR0_of_parts (b r C0 : ℕ) (hF : Node_PCFejer b r C0)
    (hA : Node_PCSubcaseA b r C0) (hB : Node_PCSubcaseB b r C0) :
    Node_PerCylinderR0 b r C0 := by
  intro hb hr hC0 ε Kc hε hε1 R0
  obtain ⟨C6, Cθ, hCθ, hF'⟩ := hF hb hr hC0 ε Kc hε hε1 R0
  refine ⟨C6, fun BF hBF => ?_⟩
  obtain ⟨CF, hCF, hFb⟩ := hF' BF hBF
  obtain ⟨CA, hCA, hAb⟩ := hA hb hr hC0 ε Kc hε hε1 R0 Cθ hCθ BF hBF
  obtain ⟨CB, hCB, hBb⟩ := hB hb hr hC0 ε Kc hε hε1 R0 Cθ hCθ BF hBF
  obtain ⟨KN, hKN, hKNb⟩ := poly_mul_Npow_le b hb C6 ε hε
  refine ⟨2 * CF + CF * KN + CA + CB, by positivity, ?_⟩
  intro n hn L R U0 Q0 α f hctx
  set l := collar b ε n
  set W := radNat (b * r)
  set αL := alphaLow b (S0F BF n) α
  obtain ⟨Θ, hmass, hshape, herr⟩ := hFb n hn L R U0 Q0 α f hctx
  set Ft : ℕ → ℂ := fun m => (Θ.map (fun p => p.1 * expCell b n l f p.2 m)).sum
  have hsplit : typeISum W (f.eval b n l) (Finset.Ico L R) U0 Q0 αL ≤
      typeISum W (fun m => f.eval b n l m - Ft m) (Finset.Ico L R) U0 Q0 αL +
        typeISum W Ft (Finset.Ico L R) U0 Q0 αL := by
    have h := typeISum_add_le W (fun m => f.eval b n l m - Ft m) Ft (Finset.Ico L R) U0 Q0 αL
    rw [typeISum_congr W (Finset.Ico L R) U0 Q0 αL (G' := f.eval b n l)
      (fun m _ => by ring)] at h
    exact h
  set Mz : ℝ := ((b ^ (n - 2 * l) : ℕ) : ℝ) with hMz
  set e3 := Real.exp (3 * Real.sqrt n)
  set e16 := Real.exp (-Real.sqrt n / 16)
  set Y : ℝ := CA * ((U0 : ℝ) * Q0) * e3 + CB * Mz * e16 with hY
  have hM0 := massF_pos hCθ hBF n hn
  -- the trigonometric polynomial
  have htrig : typeISum W Ft (Finset.Ico L R) U0 Q0 αL ≤ Y := by
    have h1 := typeISum_list_le W Θ (fun p m => p.1 * expCell b n l f p.2 m) (Finset.Ico L R)
      U0 Q0 αL
    refine h1.trans ?_
    have h2 : (Θ.map (fun p => typeISum W (fun m => p.1 * expCell b n l f p.2 m)
        (Finset.Ico L R) U0 Q0 αL)).sum ≤
        (Θ.map (fun p => ‖p.1‖ * typeISum W (expCell b n l f p.2) (Finset.Ico L R) U0 Q0 αL)).sum :=
      List.sum_le_sum fun p _ => typeISum_smul_le W p.1 _ _ U0 Q0 αL
    refine h2.trans ?_
    refine (list_sum_le_mul Θ (fun p => ‖p.1‖) _ (Y / massF Cθ BF n) (fun p => norm_nonneg _)
      fun p hp => ?_).trans ?_
    · rw [le_div_iff₀ hM0, mul_comm]
      exact perTheta_le (hAb) (hBb) hCA.le hCB.le n hn L R U0 Q0 α f hctx p.2 (hshape p hp)
    · have hY0 : 0 ≤ Y := by positivity
      calc (Θ.map (fun p => ‖p.1‖)).sum * (Y / massF Cθ BF n)
          ≤ massF Cθ BF n * (Y / massF Cθ BF n) :=
            mul_le_mul_of_nonneg_right hmass (div_nonneg hY0 hM0.le)
        _ = Y := by field_simp
  -- the replacement error
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hMF := MF_inv_le BF hBF n hn
  have hKNn := hKNb n hn
  have hUQ0 : (0 : ℝ) ≤ (U0 : ℝ) * Q0 := by positivity
  have hMz0 : 0 ≤ Mz := by positivity
  have hpow : (n : ℝ) ^ C6 * (2 * (n : ℝ) ^ (-(BF / 16))) = 2 * (n : ℝ) ^ (C6 - BF / 16) := by
    rw [sub_eq_add_neg, Real.rpow_add hn0]; ring
  have hferr : CF * (n : ℝ) ^ C6 * ((Mz + (U0 : ℝ) * Q0) * MF BF n ^ (-(1 : ℝ) / 16) +
      Mz * ((b ^ n : ℕ) : ℝ) ^ (-(ε / 3))) ≤
      2 * CF * ((Mz + (U0 : ℝ) * Q0) * (n : ℝ) ^ (C6 - BF / 16)) + CF * KN * (Mz * e16) := by
    have hp0 : 0 ≤ (n : ℝ) ^ C6 := by positivity
    have t1 : (n : ℝ) ^ C6 * ((Mz + (U0 : ℝ) * Q0) * MF BF n ^ (-(1 : ℝ) / 16)) ≤
        2 * ((Mz + (U0 : ℝ) * Q0) * (n : ℝ) ^ (C6 - BF / 16)) := by
      calc (n : ℝ) ^ C6 * ((Mz + (U0 : ℝ) * Q0) * MF BF n ^ (-(1 : ℝ) / 16))
          = (Mz + (U0 : ℝ) * Q0) * ((n : ℝ) ^ C6 * MF BF n ^ (-(1 : ℝ) / 16)) := by ring
        _ ≤ (Mz + (U0 : ℝ) * Q0) * ((n : ℝ) ^ C6 * (2 * (n : ℝ) ^ (-(BF / 16)))) := by gcongr
        _ = _ := by rw [hpow]; ring
    have t2 : (n : ℝ) ^ C6 * (Mz * ((b ^ n : ℕ) : ℝ) ^ (-(ε / 3))) ≤ KN * (Mz * e16) := by
      calc (n : ℝ) ^ C6 * (Mz * ((b ^ n : ℕ) : ℝ) ^ (-(ε / 3)))
          = Mz * ((n : ℝ) ^ C6 * ((b ^ n : ℕ) : ℝ) ^ (-(ε / 3))) := by ring
        _ ≤ Mz * (KN * e16) := mul_le_mul_of_nonneg_left hKNn hMz0
        _ = _ := by ring
    have := add_le_add t1 t2
    calc CF * (n : ℝ) ^ C6 * ((Mz + (U0 : ℝ) * Q0) * MF BF n ^ (-(1 : ℝ) / 16) +
          Mz * ((b ^ n : ℕ) : ℝ) ^ (-(ε / 3)))
        = CF * ((n : ℝ) ^ C6 * ((Mz + (U0 : ℝ) * Q0) * MF BF n ^ (-(1 : ℝ) / 16)) +
            (n : ℝ) ^ C6 * (Mz * ((b ^ n : ℕ) : ℝ) ^ (-(ε / 3)))) := by ring
      _ ≤ CF * (2 * ((Mz + (U0 : ℝ) * Q0) * (n : ℝ) ^ (C6 - BF / 16)) + KN * (Mz * e16)) :=
          mul_le_mul_of_nonneg_left this hCF.le
      _ = _ := by ring
  have hP0 : 0 ≤ (Mz + (U0 : ℝ) * Q0) * (n : ℝ) ^ (C6 - BF / 16) := by positivity
  have he3 : 0 ≤ (U0 : ℝ) * Q0 * e3 := by positivity
  have he16 : 0 ≤ Mz * e16 := by positivity
  calc typeISum W (f.eval b n l) (Finset.Ico L R) U0 Q0 αL
      ≤ _ := hsplit
    _ ≤ (2 * CF * ((Mz + (U0 : ℝ) * Q0) * (n : ℝ) ^ (C6 - BF / 16)) + CF * KN * (Mz * e16)) + Y :=
        add_le_add (herr.trans hferr) htrig
    _ ≤ (2 * CF + CF * KN + CA + CB) *
          ((Mz + (U0 : ℝ) * Q0) * (n : ℝ) ^ (C6 - BF / 16) + Mz * e16 + (U0 : ℝ) * Q0 * e3) := by
        simp only [hY]
        nlinarith [mul_nonneg hCF.le hP0, mul_nonneg (mul_nonneg hCF.le hKN.le) he16,
          mul_nonneg hCA.le he3, mul_nonneg hCB.le he16, mul_nonneg hCA.le hP0,
          mul_nonneg hCB.le hP0, mul_nonneg hCF.le he3, mul_nonneg hCF.le he16,
          mul_nonneg (mul_nonneg hCF.le hKN.le) hP0, mul_nonneg (mul_nonneg hCF.le hKN.le) he3,
          mul_nonneg hCA.le he16, mul_nonneg hCB.le he3]

/-! ## `Node_TerminalR0` from the pieces -/

theorem node_terminalR0_of_parts (b r C0 : ℕ) (hE : Node_TermEndpoint b r C0)
    (hS : Node_TermSTail b r C0) (hP : Node_PerCylinderR0 b r C0) : Node_TerminalR0 b r C0 := by
  intro hb hr hC0 ε A Kc cT R0 hε hε1 hA
  obtain ⟨CE, hCE, hEb⟩ := hE hb hr hC0 ε A Kc cT hε hε1 hA
  obtain ⟨CS, C', hCS, hSb⟩ := hS hb hr hC0
  obtain ⟨C6, hP'⟩ := hP hb hr hC0 ε Kc hε hε1 R0
  set BF : ℝ := 16 * (|A| + |cT| + |C6| + |C'| + 1) with hBF
  have hBF0 : 0 < BF := by positivity
  obtain ⟨CP, hCP, hPb⟩ := hP' BF hBF0
  obtain ⟨K1, hK1, hK1b⟩ := poly_mul_exp_sqrt_le cT A
  obtain ⟨K2, hK2, hK2b⟩ := poly_mul_bpow_exp_sqrt_le b hb cT A ε hε
  obtain ⟨K3, hK3, hK3b⟩ := poly_mul_bpow_le' b hb (C' + cT) ε A hε
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  refine ⟨CS * (2 + K3) + CE + CP * (b : ℝ) ^ 2 * (2 + K1 + K2), by positivity, ?_⟩
  intro n hn L R hL hLR hR U0 Q0 α hUQ hα T hT hTR
  set l := collar b ε n with hl
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnA : 0 ≤ (n : ℝ) ^ (-A) := by positivity
  set W := radNat (b * r)
  set I := Finset.Ico L R
  set S0 := S0F BF n
  obtain ⟨hS01, hS0inv⟩ := S0F_inv_le BF hBF0 n hn
  by_cases h0 : U0 = 0 ∨ Q0 = 0
  · rw [typeISum_eq_zero_of _ _ _ U0 Q0 α h0]; positivity
  push Not at h0
  have hN1 : (1 : ℝ) ≤ N := by simp only [hN]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hNle : N ^ (1 - ε) ≤ N := by
    calc N ^ (1 - ε) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one _
  have hU1 : (1 : ℝ) ≤ U0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0.1
  have hQ1 : (1 : ℝ) ≤ Q0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0.2
  have hUN : U0 ≤ b ^ n := by
    have : (U0 : ℝ) ≤ N := by nlinarith
    exact_mod_cast (show (U0 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) from this)
  have hQN : Q0 ≤ b ^ n := by
    have : (Q0 : ℝ) ≤ N := by nlinarith
    exact_mod_cast (show (Q0 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) from this)
  have hUQ' : (U0 : ℝ) * Q0 ≤ N * (b : ℝ) ^ (-(ε * n)) := by
    refine hUQ.trans (le_of_eq ?_)
    simp only [hN, Nat.cast_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le, ← Real.rpow_add hb0]
    ring_nf
  -- (1) split the weight
  have hsplit := typeISum_alpha_add_le W (termEval b n l T) I U0 Q0 (alphaLow b S0 α)
    (alphaHigh b S0 α)
  rw [← alpha_eq_low_add_high] at hsplit
  -- (2) the tail `s_u > S_0`
  have hhigh : typeISum W (termEval b n l T) I U0 Q0 (alphaHigh b S0 α) ≤
      CS * (2 + K3) * N * (n : ℝ) ^ (-A) := by
    have h := hSb n hn S0 ((n : ℝ) ^ cT) hS01 (by positivity) (termEval b n l T)
      (fun m _ _ => termEval_pointwise hT m) L R hL hLR hR U0 Q0 α hUN hQN hα
    refine h.trans ?_
    have e1 : (n : ℝ) ^ C' * (n : ℝ) ^ cT = (n : ℝ) ^ (C' + cT) := (Real.rpow_add hn0 _ _).symm
    have e2 : (n : ℝ) ^ (C' + cT) * (n : ℝ) ^ (-(BF / 16)) ≤ (n : ℝ) ^ (-A) := by
      rw [← Real.rpow_add hn0]
      apply Real.rpow_le_rpow_of_exponent_le hn1
      have := le_abs_self A; have := le_abs_self cT; have := le_abs_self C'
      have := abs_nonneg C6; rw [hBF]; linarith
    have e3 : (n : ℝ) ^ (C' + cT) * ((U0 : ℝ) * Q0) ≤ K3 * N * (n : ℝ) ^ (-A) := by
      calc (n : ℝ) ^ (C' + cT) * ((U0 : ℝ) * Q0) ≤ (n : ℝ) ^ (C' + cT) * (N * (b : ℝ) ^ (-(ε * n))) :=
            mul_le_mul_of_nonneg_left hUQ' (by positivity)
        _ = N * ((n : ℝ) ^ (C' + cT) * (b : ℝ) ^ (-(ε * n))) := by ring
        _ ≤ N * (K3 * (n : ℝ) ^ (-A)) := mul_le_mul_of_nonneg_left (hK3b n hn) hN0
        _ = _ := by ring
    have hpos : 0 ≤ (n : ℝ) ^ (C' + cT) := by positivity
    calc CS * (n : ℝ) ^ C' * (n : ℝ) ^ cT * (N * S0 ^ (-(1 : ℝ) / 2) + (U0 : ℝ) * Q0)
        = CS * (N * ((n : ℝ) ^ (C' + cT) * S0 ^ (-(1 : ℝ) / 2)) +
            (n : ℝ) ^ (C' + cT) * ((U0 : ℝ) * Q0)) := by rw [← e1]; ring
      _ ≤ CS * (N * ((n : ℝ) ^ (C' + cT) * (2 * (n : ℝ) ^ (-(BF / 16)))) +
            K3 * N * (n : ℝ) ^ (-A)) := by gcongr
      _ ≤ CS * (N * (2 * (n : ℝ) ^ (-A)) + K3 * N * (n : ℝ) ^ (-A)) := by
          have key : (n : ℝ) ^ (C' + cT) * (2 * (n : ℝ) ^ (-(BF / 16))) ≤ 2 * (n : ℝ) ^ (-A) := by
            rw [show (n : ℝ) ^ (C' + cT) * (2 * (n : ℝ) ^ (-(BF / 16))) =
              2 * ((n : ℝ) ^ (C' + cT) * (n : ℝ) ^ (-(BF / 16))) by ring]
            linarith
          have := mul_le_mul_of_nonneg_left key hN0
          nlinarith [hCS]
      _ = _ := by ring
  -- (3) the weight `s_u ≤ S_0`: endpoint and interior cylinders
  have hαL := norm_alphaLow_le (b := b) (S := S0) hα
  set Tint := T.filter (fun p => decide (p.2.Interior b n l L R))
  set Tend := T.filter (fun p => decide (¬ p.2.Interior b n l L R))
  have hlowsplit : typeISum W (termEval b n l T) I U0 Q0 (alphaLow b S0 α) ≤
      typeISum W (termEval b n l Tint) I U0 Q0 (alphaLow b S0 α) +
        typeISum W (termEval b n l Tend) I U0 Q0 (alphaLow b S0 α) := by
    rw [typeISum_congr W I U0 Q0 _ fun m _ => termEval_split b n l T
      (fun f => f.Interior b n l L R) m]
    exact typeISum_add_le W _ _ I U0 Q0 _
  have hend := hEb n hn L R hL hLR hR U0 Q0 (alphaLow b S0 α) hUQ hαL T hT
  set Mz : ℝ := ((b ^ (n - 2 * l) : ℕ) : ℝ) with hMz
  set PB : ℝ := CP * ((Mz + (U0 : ℝ) * Q0) * (n : ℝ) ^ (C6 - BF / 16) +
      Mz * Real.exp (-Real.sqrt n / 16) + (U0 : ℝ) * Q0 * Real.exp (3 * Real.sqrt n)) with hPB
  have hint : typeISum W (termEval b n l Tint) I U0 Q0 (alphaLow b S0 α) ≤
      (T.map (fun p => ‖p.1‖)).sum * PB := by
    refine (typeISum_termEval_le W b n l Tint I U0 Q0 _).trans ?_
    refine (list_sum_le_mul Tint (fun p => ‖p.1‖) _ PB (fun p => norm_nonneg _) fun p hp => ?_).trans ?_
    · rw [List.mem_filter] at hp
      exact hPb n hn L R U0 Q0 α p.2
        ⟨hL, hLR, hR, hUQ, hα, hT.1 p hp.1, hTR p hp.1, by simpa using hp.2⟩
    · have hPB0 : 0 ≤ PB := by positivity
      exact mul_le_mul_of_nonneg_right (list_filter_sum_le T _ (fun p => norm_nonneg _) _) hPB0
  have hmass := termMass_le hT
  set B2 : ℝ := ((b ^ l : ℕ) : ℝ) * ((b ^ l : ℕ) : ℝ) with hB2
  have hB20 : 0 ≤ B2 := by positivity
  have hBM : B2 * Mz ≤ (b : ℝ) ^ 2 * N := cells_mass_le hb hε hε1 n
  have hBU : B2 * ((U0 : ℝ) * Q0) ≤ (b : ℝ) ^ 2 * N * (b : ℝ) ^ (-(ε / 2 * n)) := by
    have h := cells_level hb hε n l le_rfl
    rw [Real.rpow_two] at h
    calc B2 * ((U0 : ℝ) * Q0) ≤ B2 * N ^ (1 - ε) := mul_le_mul_of_nonneg_left hUQ hB20
      _ ≤ _ := h
  have hbe : (b : ℝ) ^ (-(ε / 2 * n)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hb1.le (by nlinarith [hn1])
  have hpw : (n : ℝ) ^ cT * (n : ℝ) ^ (C6 - BF / 16) ≤ (n : ℝ) ^ (-A) := by
    rw [← Real.rpow_add hn0]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have := le_abs_self A; have := le_abs_self cT; have := le_abs_self C6
    have := abs_nonneg C'; rw [hBF]; linarith
  have hk1 := hK1b n hn
  have hk2 := hK2b n hn
  set p1 := (n : ℝ) ^ cT
  set e1 := Real.exp (-Real.sqrt n / 16)
  set e2 := Real.exp (3 * Real.sqrt n)
  set q := (n : ℝ) ^ (C6 - BF / 16)
  set ν := (n : ℝ) ^ (-A)
  set be := (b : ℝ) ^ (-(ε / 2 * n))
  have hp10 : 0 ≤ p1 := by positivity
  have he1 : 0 ≤ e1 := by positivity
  have he2 : 0 ≤ e2 := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hbe0 : 0 ≤ be := by positivity
  have hUQ0 : (0 : ℝ) ≤ (U0 : ℝ) * Q0 := by positivity
  have hMz0 : 0 ≤ Mz := by positivity
  have hb2 : (0 : ℝ) ≤ (b : ℝ) ^ 2 := by positivity
  have hterm : B2 * p1 * PB ≤ CP * (b : ℝ) ^ 2 * (2 + K1 + K2) * N * ν := by
    have t1 : p1 * q * (B2 * Mz + B2 * ((U0 : ℝ) * Q0)) ≤ ν * (2 * ((b : ℝ) ^ 2 * N)) := by
      have : B2 * Mz + B2 * ((U0 : ℝ) * Q0) ≤ 2 * ((b : ℝ) ^ 2 * N) := by
        have : (b : ℝ) ^ 2 * N * be ≤ (b : ℝ) ^ 2 * N := by
          calc (b : ℝ) ^ 2 * N * be ≤ (b : ℝ) ^ 2 * N * 1 :=
                mul_le_mul_of_nonneg_left hbe (by positivity)
            _ = _ := mul_one _
        linarith
      exact mul_le_mul hpw this (by positivity) (by positivity)
    have t2 : p1 * e1 * (B2 * Mz) ≤ K1 * ν * ((b : ℝ) ^ 2 * N) :=
      mul_le_mul hk1 hBM (by positivity) (by positivity)
    have t3 : p1 * e2 * (B2 * ((U0 : ℝ) * Q0)) ≤ K2 * ν * ((b : ℝ) ^ 2 * N) := by
      calc p1 * e2 * (B2 * ((U0 : ℝ) * Q0)) ≤ p1 * e2 * ((b : ℝ) ^ 2 * N * be) :=
            mul_le_mul_of_nonneg_left hBU (by positivity)
        _ = p1 * (be * e2) * ((b : ℝ) ^ 2 * N) := by ring
        _ ≤ K2 * ν * ((b : ℝ) ^ 2 * N) := mul_le_mul_of_nonneg_right hk2 (by positivity)
    have e : B2 * p1 * PB = CP * (p1 * q * (B2 * Mz + B2 * ((U0 : ℝ) * Q0)) +
        p1 * e1 * (B2 * Mz) + p1 * e2 * (B2 * ((U0 : ℝ) * Q0))) := by rw [hPB]; ring
    rw [e]
    have := add_le_add (add_le_add t1 t2) t3
    calc CP * (p1 * q * (B2 * Mz + B2 * ((U0 : ℝ) * Q0)) + p1 * e1 * (B2 * Mz) +
          p1 * e2 * (B2 * ((U0 : ℝ) * Q0)))
        ≤ CP * (ν * (2 * ((b : ℝ) ^ 2 * N)) + K1 * ν * ((b : ℝ) ^ 2 * N) +
            K2 * ν * ((b : ℝ) ^ 2 * N)) := mul_le_mul_of_nonneg_left this hCP.le
      _ = _ := by ring
  have hPB0 : 0 ≤ PB := by positivity
  have hint' : typeISum W (termEval b n l Tint) I U0 Q0 (alphaLow b S0 α) ≤
      CP * (b : ℝ) ^ 2 * (2 + K1 + K2) * N * ν :=
    hint.trans ((mul_le_mul_of_nonneg_right hmass hPB0).trans hterm)
  calc typeISum W (termEval b n l T) I U0 Q0 α
      ≤ _ := hsplit
    _ ≤ (CP * (b : ℝ) ^ 2 * (2 + K1 + K2) * N * ν + CE * N * ν) + CS * (2 + K3) * N * ν :=
        add_le_add (hlowsplit.trans (add_le_add hint' hend)) hhigh
    _ = _ := by ring

/-- `Node_TerminalR0` from the proved endpoint and tail pieces and eq:per-cylinder's
sub-steps. -/
theorem node_terminalR0_of_steps (b r C0 : ℕ) (hF : Node_PCFejer b r C0)
    (hA : Node_PCSubcaseA b r C0) (hB : Node_PCSubcaseB b r C0) : Node_TerminalR0 b r C0 :=
  node_terminalR0_of_parts b r C0 (node_termEndpoint b r C0) (node_termSTail b r C0)
    (node_perCylinderR0_of_parts b r C0 hF hA hB)

end D1220.B3
