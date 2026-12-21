import DigitSums.H4P.HL.UR.CubeBox.DualIns2_Q0

/-!
# DualIns3: the twisted plain `d = 2` pair box (`q = 0`, polynomial twists of any degree)

At `q = 0` every stage of the `d = 2` pair chain holds for twists of any degree `D`
(`samplingMCPQ_holds`, `highMCPQ_holds`, `eq9MCPQ_holds`, `blockDelMCPQgap_holds` are stated for
every `D`, and the window `blockDelMCPQwin_q0` is empty for every `D`).  So the all-pair
corner-family bound `MCPairCoreU b 2 γ D 0 u` holds for every `D`, and unfolds to the plain pair
sum with a per-pair twist `R k₁ k₂` of degree `≤ D`, over ALL pairs `k₁, k₂ ∈ [K, 2K)`.

Here (no `sorry`):
* **`mcPairCoreQ0`**: `MCPairCoreU b 2 γ D 0 u` (every `D`, `u > 0`);
* **`twPair_deg2`**: for `u > 0`, `D`, there is `c > 0` (before `P`) such that for quadratic `P`,
  `Σ_{k₁,k₂ ∈ [K,2K)} ‖Σ_{x ∈ [a,a')} psi2 b P γ k₁ k₂ (R k₁ k₂) x‖ ≤ C K² X^{1−c}`
  for `X^u ≤ K ≤ X`, `[a, a') ⊆ [X, 2X]`, `deg R k₁ k₂ ≤ D`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.DualIns3

open H4P.HL.UR.DC H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4P.HL.UR.DC.IntMCP H4P.HL.UR.DC.IntMCPQ H4P.HL.UR.DC.DualIns2
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

/-- **PROVED**: the all-pair corner-family bound at `q = 0`, twists of any degree `D`. -/
theorem mcPairCoreQ0 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (D : ℕ) (u : ℝ) (hu : 0 < u) : MCPairCoreU b 2 γ D 0 u :=
  mcPairCoreQ_of_claims b hb γ u hu D 0 (samplingMCPQ_holds b hb γ D 0 u hu)
    (highMCPQ_holds b hb γ D 0 u hu)
    (lowMCPQ_of_parts b hb γ hγ D 0 u hu (eq9MCPQ_holds b hb 0 u hu)
      (blockDelMCPQ_of_win b hb γ D 0 u hu (blockDelMCPQwin_q0 b hb γ D u hu))
      (lawMassMCPQ_of_mass b hb 0 u (massMCPQ_of_marg b 0 u (margMCPQ_holds b hb 0 u hu))))

/-- at `q = 0` (offsets `0`, no conjugation) the family summand is the twisted pair phase. -/
theorem famP2_q0 (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k1 k2 : ℕ) (R : ℝ[X]) (x : ℕ) :
    famP2 b P γ k1 k2 (fun _ : Fin 0 → Bool => (0 : ℤ)) (fun _ => 0) R x
      = CubeBox.psi2 b P γ k1 k2 R x := by
  unfold famP2 CubeBox.psi2
  rw [Fintype.prod_unique]
  have h0 : conjPow 0 = fun z : ℂ => z := by
    funext z; unfold conjPow; simp
  rw [h0]
  simp only [add_zero]
  rw [add_comm (γ * _ - _), CubeBox.e_add]
  push_cast
  ring_nf

/-- **PROVED**: the twisted plain `d = 2` pair box over all pairs, twists of degree `≤ D`,
saving before `P`. -/
theorem twPair_deg2 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (D : ℕ) (u : ℝ) (hu : 0 < u) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∃ X₂ : ℕ, ∀ X : ℕ, X₂ ≤ X → ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
        ∀ a a' : ℕ → ℕ → ℕ, (∀ k₁ k₂, X ≤ a k₁ k₂ ∧ a' k₁ k₂ ≤ 2 * X) →
        ∀ R : ℕ → ℕ → ℝ[X], (∀ k₁ k₂, (R k₁ k₂).natDegree ≤ D) →
          ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
            ‖∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂), CubeBox.psi2 b P γ k₁ k₂ (R k₁ k₂) x‖
            ≤ C * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c) := by
  obtain ⟨c, hc, η, hη, H⟩ := mcPairCoreQ0 b hb γ hγ D u hu
  refine ⟨min c 1, lt_min hc one_pos, fun P hPd hlead => ?_⟩
  obtain ⟨C, ν0, HC⟩ := H P hPd hlead
  have hb1 : 1 < b := by omega
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1.le
  refine ⟨max C 0, b ^ (max ν0 1), ?_⟩
  intro X hX K hKl hKu a a' haa R hR
  have hX0 : X ≠ 0 := by have := Nat.one_le_pow (max ν0 1) b (by omega); omega
  have hlo : b ^ Nat.log b X ≤ X := Nat.pow_log_le_self b hX0
  have hhi : X < b ^ (Nat.log b X + 1) := Nat.lt_pow_succ_log_self hb1 X
  have hν : max ν0 1 ≤ Nat.log b X := Nat.le_log_of_pow_le hb1 hX
  set ν := Nat.log b X with hνdef
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hXr : ((b : ℝ) ^ ν) ≤ (X : ℝ) := by exact_mod_cast hlo
  have hXb1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ hbR
  have hK : H4.IntP.Kok b u ν K :=
    ⟨le_trans (Real.rpow_le_rpow (by positivity) hXr hu.le) hKl, by omega⟩
  have hwin : ∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1) := by
    intro k1 k2
    have h1 := haa k1 k2
    constructor <;> omega
  have hinj : Function.Injective (fun _ : Fin 0 → Bool => (0 : ℤ)) :=
    fun ω ω' _ => Subsingleton.elim ω ω'
  have hρb : ∀ ω : Fin 0 → Bool, ((|(fun _ : Fin 0 → Bool => (0 : ℤ)) ω| : ℤ) : ℝ)
      ≤ ((b : ℝ) ^ ν) ^ η := fun ω => by simp; positivity
  have hmain := HC ν hν0 K hK a a' hwin R hR (fun _ => 0) hinj hρb (fun _ => 0)
  simp only [famP2_q0] at hmain
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  calc _ ≤ C * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - c) := hmain
    _ ≤ max C 0 * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - c) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hK2)
          (by positivity)
    _ ≤ max C 0 * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - min c 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hXb1
          (by have := min_le_left c 1; linarith)) (by positivity)
    _ ≤ max C 0 * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - min c 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hXr
          (by have := min_le_right c 1; linarith)) (by positivity)

end

end H4P.HL.UR.DC.DualIns3

#print axioms H4P.HL.UR.DC.DualIns3.mcPairCoreQ0
#print axioms H4P.HL.UR.DC.DualIns3.famP2_q0
#print axioms H4P.HL.UR.DC.DualIns3.twPair_deg2
