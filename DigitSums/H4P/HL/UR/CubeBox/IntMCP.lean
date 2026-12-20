import DigitSums.H4P.HL.UR.CubeBox.IntMC
import DigitSums.H4.IntPUniform

/-!
# App. G, pairs: the corner family for `MCPair` — top layer

Written design: `notes/duet/lean-E-1219/G3-CORNERS.md`, section "Pairs".

`MCPair b P γ q u c η` sums, over the non-resonant pairs `k₁ ≠ k₂` in `[K, 2K)`, the signed corner
sum of `x ↦ e(γ s_b(P(k₁x)) − γ s_b(P(k₂x)))`.  The pair corner family has the `2 · 2^q` labels
`(i, ω) ↦ P(k_i (x + ω·s))` (the dilate of the corner, not the corner of the dilate).

**Top layer (PROVED here).** The corner-family pair bound at radix scales, summed over **all**
pairs (`MCPairCoreU`: windows `[b^ν, 2b^{ν+1})`, `X^u ≤ K ≤ bX`, injective offsets `|ρ| ≤ X^η`,
any conjugation pattern, twists of degree `≤ D`; `c, η` before `P`) gives `MCPair` with `c, η`
before `P`:
* `cornerSum_eq2`: the signed corner sum as a sum over the base `x` of the family summand
  `famP2` with offsets `ω·s` (the dilate multiplies `x + ω·s`, so no character is needed);
* `mcPair_of_core`: radix scale `ν = ⌊log_b X⌋`, windows clipped at `2X`, and the
  non-resonant pairs bounded by all pairs (terms are norms). Non-resonance is not used.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCP

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC

/-- the pair corner-family summand
`e(R(x)) ∏_ω conj^{ε ω} e(γ s_b(P(k₁(x + ρ ω))) − γ s_b(P(k₂(x + ρ ω))))`. -/
noncomputable def famP2 (b : ℕ) (P : ℤ[X]) (γ : ℝ) {q : ℕ} (k1 k2 : ℕ)
    (ρ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (R : ℝ[X]) (x : ℕ) : ℂ :=
  e (R.eval (x : ℝ)) * ∏ ω : Fin q → Bool, conjPow (ε ω)
    (e (γ * (sb b (P.eval ((k1 : ℤ) * ((x : ℤ) + ρ ω))) : ℝ)
      - γ * (sb b (P.eval ((k2 : ℤ) * ((x : ℤ) + ρ ω))) : ℝ)))

/-- **The corner-family pair bound at radix scales, all pairs** (savings `c` and offset
exponent `η` before `P`): windows in `[b^ν, 2b^{ν+1})`, `X^u ≤ K ≤ bX` (`Kok`), offsets `ρ`
injective with `|ρ| ≤ X^η` (the same for every pair), any conjugation pattern, twists of degree
`≤ D` (per pair). -/
def MCPairCoreU (b d : ℕ) (γ : ℝ) (D q : ℕ) (u : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
    ∃ C : ℝ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, H4.IntP.Kok b u ν K →
    ∀ a a' : ℕ → ℕ → ℕ, (∀ k1 k2, b ^ ν ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * b ^ (ν + 1)) →
    ∀ Rf : ℕ → ℕ → ℝ[X], (∀ k1 k2, (Rf k1 k2).natDegree ≤ D) →
    ∀ ρ : (Fin q → Bool) → ℤ, Function.Injective ρ →
    (∀ ω, ((|ρ ω| : ℤ) : ℝ) ≤ ((b : ℝ) ^ ν) ^ η) → ∀ ε : (Fin q → Bool) → ℕ,
      ∑ k1 ∈ Ico K (2 * K), ∑ k2 ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (a k1 k2) (a' k1 k2), famP2 b P γ k1 k2 ρ ε (Rf k1 k2) x‖
        ≤ C * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - c)

lemma e_zero' : e 0 = 1 := by simp [e]

/-- the signed pair corner sum as a sum over the base `x = a + y`. -/
lemma cornerSum_eq2 (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k1 k2 : ℕ) {q : ℕ} (a Y : ℕ) (s : Fin q → ℤ) :
    cornerSum (digF2 b P γ k1 k2) a s (shiftLow s) ((Y : ℤ) - shiftHigh s) =
      ∑ x ∈ Ico ((a : ℤ) + shiftLow s).toNat ((a : ℤ) + Y - shiftHigh s).toNat,
        famP2 b P γ k1 k2 (cornerOff s) (fun ω => cubeWeight ω) 0 x := by
  have h0 := shiftLow_nonneg s
  unfold cornerSum
  apply Finset.sum_nbij' (fun y => ((a : ℤ) + y).toNat) (fun x => (x : ℤ) - a)
  · intro y hy
    simp only [Finset.mem_Ico] at hy ⊢
    omega
  · intro x hx
    simp only [Finset.mem_Ico] at hx ⊢
    omega
  · intro y hy
    simp only [Finset.mem_Ico] at hy
    omega
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    omega
  · intro y hy
    simp only [Finset.mem_Ico] at hy
    unfold famP2
    rw [eval_zero, e_zero', one_mul]
    refine Finset.prod_congr rfl fun ω _ => ?_
    have hb : -shiftLow s ≤ cornerOff s ω := (shift_bounds s ω).1
    have e1 : (((y + cornerOff s ω).toNat : ℕ) : ℤ) = y + cornerOff s ω :=
      Int.toNat_of_nonneg (by omega)
    have e2 : ((((a : ℤ) + y).toNat : ℕ) : ℤ) = a + y := Int.toNat_of_nonneg (by omega)
    unfold digF2
    have e3 : ∀ k : ℕ, (((k * (a + (y + cornerOff s ω).toNat) : ℕ) : ℕ) : ℤ)
        = (k : ℤ) * (((((a : ℤ) + y).toNat : ℕ) : ℤ) + cornerOff s ω) := by
      intro k; push_cast; rw [e1, e2]; ring
    rw [e3 k1, e3 k2]

/-- **Top layer, pairs**: the all-pair corner-family bound at radix scales (no twist needed)
gives `MCPair` with the saving `min c 1` and the offset exponent `η/4`, both before `P`. -/
theorem mcPair_of_core (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (γ : ℝ) (q : ℕ) (u : ℝ) (hu : 0 < u)
    (h : MCPairCoreU b d γ 0 q u) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff → MCPair b P γ q u c η := by
  obtain ⟨c, hc, η, hη, H⟩ := h
  refine ⟨min c 1, lt_min hc one_pos, η / 4, by positivity, ?_⟩
  intro P hPd hlead
  obtain ⟨C, ν0, HC⟩ := H P hPd hlead
  obtain ⟨ν1, hν1⟩ := tend_pow b hb (η / 2) (by positivity) (q : ℝ)
  have hb1 : 1 < b := by omega
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1.le
  refine ⟨max C 0, b ^ (max (max ν0 ν1) 1), ?_⟩
  intro X hX K hKl hKu a a' haa s hs hsj
  have hX0 : X ≠ 0 := by have := Nat.one_le_pow (max (max ν0 ν1) 1) b (by omega); omega
  have hlo : b ^ Nat.log b X ≤ X := Nat.pow_log_le_self b hX0
  have hhi : X < b ^ (Nat.log b X + 1) := Nat.lt_pow_succ_log_self hb1 X
  have hν : max (max ν0 ν1) 1 ≤ Nat.log b X := Nat.le_log_of_pow_le hb1 hX
  set ν := Nat.log b X with hνdef
  have hν0 : ν0 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν1' : ν1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνpos : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hXr : ((b : ℝ) ^ ν) ≤ (X : ℝ) := by exact_mod_cast hlo
  have hXb1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ hbR
  have hXR : (1 : ℝ) ≤ X := le_trans hXb1 hXr
  have hX0r : (0 : ℝ) < X := by linarith
  have hK : H4.IntP.Kok b u ν K :=
    ⟨le_trans (Real.rpow_le_rpow (by positivity) hXr hu.le) hKl, by omega⟩
  -- offsets
  set ρ : (Fin q → Bool) → ℤ := cornerOff s with hρ
  have hXsq : (X : ℝ) ≤ ((b : ℝ) ^ ν) ^ (2 : ℝ) := by
    have : X ≤ b ^ (2 * ν) := by
      have : b ^ (ν + 1) ≤ b ^ (2 * ν) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [Real.rpow_two, ← pow_mul, mul_comm]; exact_mod_cast this
  have hρb : ∀ ω, ((|ρ ω| : ℤ) : ℝ) ≤ ((b : ℝ) ^ ν) ^ η := by
    intro ω
    have h1 := cornerOff_abs_le s ω _ hsj
    have h2 : (X : ℝ) ^ (η / 4) ≤ ((b : ℝ) ^ ν) ^ (η / 2) := by
      calc (X : ℝ) ^ (η / 4) ≤ (((b : ℝ) ^ ν) ^ (2 : ℝ)) ^ (η / 4) :=
            Real.rpow_le_rpow (by positivity) hXsq (by positivity)
        _ = ((b : ℝ) ^ ν) ^ (η / 2) := by rw [← Real.rpow_mul (by positivity)]; ring_nf
    have h3 := hν1 ν hν1'
    have hsq : ((b : ℝ) ^ ν) ^ η = ((b : ℝ) ^ ν) ^ (η / 2) * ((b : ℝ) ^ ν) ^ (η / 2) := by
      rw [← Real.rpow_add (by positivity)]; ring_nf
    rw [hsq]
    calc ((|ρ ω| : ℤ) : ℝ) ≤ (q : ℝ) * (X : ℝ) ^ (η / 4) := h1
      _ ≤ ((b : ℝ) ^ ν) ^ (η / 2) * ((b : ℝ) ^ ν) ^ (η / 2) :=
          mul_le_mul h3 h2 (by positivity) (by positivity)
  -- windows
  set A : ℕ → ℕ → ℕ := fun k1 k2 => ((a k1 k2 : ℤ) + shiftLow s).toNat with hA
  set A' : ℕ → ℕ → ℕ := fun k1 k2 =>
    ((a k1 k2 : ℤ) + ((a' k1 k2 - a k1 k2 : ℕ) : ℤ) - shiftHigh s).toNat with hA'
  set a1 : ℕ → ℕ → ℕ := fun k1 k2 => min (A k1 k2) (2 * X) with ha1
  set a1' : ℕ → ℕ → ℕ := fun k1 k2 => min (A' k1 k2) (2 * X) with ha1'
  have hsL := shiftLow_nonneg s
  have hsH := shiftHigh_nonneg s
  have hIco : ∀ k1 k2, Ico (A k1 k2) (A' k1 k2) = Ico (a1 k1 k2) (a1' k1 k2) := by
    intro k1 k2
    have h1 := haa k1 k2
    ext x
    simp only [Finset.mem_Ico, hA, hA', ha1, ha1']
    omega
  have hwin : ∀ k1 k2, b ^ ν ≤ a1 k1 k2 ∧ a1' k1 k2 ≤ 2 * b ^ (ν + 1) := by
    intro k1 k2
    have h1 := haa k1 k2
    simp only [ha1, ha1', hA]
    constructor <;> omega
  have hmain := HC ν hν0 K hK a1 a1' hwin (fun _ _ => 0) (fun _ _ => by simp) ρ hs hρb
    (fun ω => cubeWeight ω)
  have hterm : ∀ k1 k2, ‖cornerSum (digF2 b P γ k1 k2) (a k1 k2) s (shiftLow s)
      (((a' k1 k2 - a k1 k2 : ℕ) : ℤ) - shiftHigh s)‖
      = ‖∑ x ∈ Ico (a1 k1 k2) (a1' k1 k2),
          famP2 b P γ k1 k2 ρ (fun ω => cubeWeight ω) ((fun _ _ => (0 : ℝ[X])) k1 k2) x‖ := by
    intro k1 k2
    rw [cornerSum_eq2, ← hIco k1 k2]
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  calc ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ (Ico K (2 * K)).filter
          (fun k₂ => k₂ ≠ k₁ ∧ Nat.floor ((K : ℝ) ^ (1 / 3 : ℝ)) < k₁ / Nat.gcd k₁ k₂),
        ‖cornerSum (digF2 b P γ k₁ k₂) (a k₁ k₂) s (shiftLow s)
            (((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℤ) - shiftHigh s)‖
      ≤ ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖cornerSum (digF2 b P γ k₁ k₂) (a k₁ k₂) s (shiftLow s)
            (((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℤ) - shiftHigh s)‖ :=
        Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _
    _ = ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
        ‖∑ x ∈ Ico (a1 k₁ k₂) (a1' k₁ k₂),
          famP2 b P γ k₁ k₂ ρ (fun ω => cubeWeight ω) ((fun _ _ => (0 : ℝ[X])) k₁ k₂) x‖ :=
        Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => hterm k₁ k₂
    _ ≤ C * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - c) := hmain
    _ ≤ max C 0 * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - c) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hK2)
          (by positivity)
    _ ≤ max C 0 * (K : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 - min c 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hXb1
          (by have := min_le_left c 1; linarith)) (by positivity)
    _ ≤ max C 0 * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - min c 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hXr
          (by have := min_le_right c 1; linarith)) (by positivity)

end H4P.HL.UR.DC.IntMCP

#print axioms H4P.HL.UR.DC.IntMCP.cornerSum_eq2
#print axioms H4P.HL.UR.DC.IntMCP.mcPair_of_core
