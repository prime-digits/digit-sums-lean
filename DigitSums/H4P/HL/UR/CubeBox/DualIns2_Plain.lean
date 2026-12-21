import DigitSums.H4P.HL.UR.CubeBox.DualIns2_Q0

/-!
# DualIns2: the plain `d = 2` pair box (Proposition `box`, pairs, `R = 0`, no duals) — PROVED

`mcPair_q0_deg2` (DualIns2_Q0) unfolded: with no offsets the corner sum is the plain sum.

* **`cornerSum_q0`**: `cornerSum F a s 0 (Y − 0) = Σ_{x ∈ [a, a+Y)} F x` for `s : Fin 0 → ℤ`;
* **`plainPair_deg2`**: for `u > 0` there is `c > 0` (before `P`) such that for every quadratic
  `P` with positive leading coefficient, `Σ_{k₁ ∈ [K,2K)} Σ_{k₂ non-res}
  |Σ_{x ∈ [a, a')} e(γ s_b(P(k₁x)) − γ s_b(P(k₂x)))| ≤ C K² X^{1−c}` for `X^u ≤ K ≤ X`,
  `[a, a') ⊆ [X, 2X]` (depending on the pair).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.DualIns2

open H4P.HL.UR.DC H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner

theorem sum_Ico_int_toNat (F : ℕ → ℂ) (a Y : ℕ) :
    ∑ y ∈ Ico (0 : ℤ) (Y : ℤ), F (a + y.toNat) = ∑ x ∈ Ico a (a + Y), F x := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine Finset.sum_bij' (fun y _ => y.toNat) (fun k _ => (k : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro y hy; simp only [Finset.mem_Ico] at hy; simp only [Finset.mem_range]; omega
  · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
  · intro y hy; simp only [Finset.mem_Ico] at hy; omega
  · intro k _; simp
  · intro y _; rfl

theorem cornerSum_q0 (F : ℕ → ℂ) (a Y : ℕ) (s : Fin 0 → ℤ) :
    cornerSum F a s (shiftLow s) ((Y : ℤ) - shiftHigh s) = ∑ x ∈ Ico a (a + Y), F x := by
  have h1 : shiftLow s = 0 := by simp [shiftLow]
  have h2 : shiftHigh s = 0 := by simp [shiftHigh]
  rw [h1, h2, sub_zero, ← sum_Ico_int_toNat]
  unfold cornerSum
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_unique]
  simp [CubeBox.conjPow, CubeBox.cubeWeight, cornerOff]

/-- **PROVED**: the plain `d = 2` pair box (`R = 0`, no duals), savings before `P`. -/
theorem plainPair_deg2 (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (u : ℝ) (hu : 0 < u) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∃ X₂ : ℕ, ∀ X : ℕ, X₂ ≤ X → ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
        ∀ a a' : ℕ → ℕ → ℕ, (∀ k₁ k₂, X ≤ a k₁ k₂ ∧ a' k₁ k₂ ≤ 2 * X) →
          ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ (Ico K (2 * K)).filter
              (fun k₂ => k₂ ≠ k₁ ∧ Nat.floor ((K : ℝ) ^ (1 / 3 : ℝ)) < k₁ / Nat.gcd k₁ k₂),
            ‖∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂), digF2 b P γ k₁ k₂ x‖
            ≤ C * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c) := by
  obtain ⟨c, hc, η, hη, H⟩ := mcPair_q0_deg2 b hb γ hγ u hu
  refine ⟨c, hc, fun P hPd hPl => ?_⟩
  obtain ⟨C, X₂, hC⟩ := H P hPd hPl
  refine ⟨C, X₂, fun X hX K hK1 hK2 a a' haa => ?_⟩
  have hs : NonDeg (fun i : Fin 0 => i.elim0) := fun ω ω' _ =>
    funext fun i => i.elim0
  have h := hC X hX K hK1 hK2 a a' haa (fun i => i.elim0) hs (fun j => j.elim0)
  refine le_of_eq_of_le ?_ h
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  rw [cornerSum_q0]
  by_cases hle : a k₁ k₂ ≤ a' k₁ k₂
  · rw [Nat.add_sub_cancel' hle]
  · rw [Finset.Ico_eq_empty (by omega), show a' k₁ k₂ - a k₁ k₂ = 0 by omega, add_zero,
      Finset.Ico_self]

end H4P.HL.UR.DC.DualIns2

#print axioms H4P.HL.UR.DC.DualIns2.cornerSum_q0
#print axioms H4P.HL.UR.DC.DualIns2.plainPair_deg2
