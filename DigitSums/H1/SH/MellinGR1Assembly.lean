import DigitSums.H1.SH.MellinGR1TypeII

/-!
# R3(a) assembly (Q13248): `typeII_Fg_summed_r1_lit`

`typeII_Fg_summed_lit` with the character sum restricted to primitive conductor `> R1` (`R1 ≥ 1`):
the diagonal term `8N` of the bound is `16 N / R1`.  With `R1 = ⌈N^ρ⌉` the main term is
`(I0+1) N^{1-ρ}`, which is the factor the statement `PrimSmoothedStatement` needs.
Only the two literature inputs `C1_LargeSieve`, `C2_Gallagher` are hypotheses.
-/
open Finset MeasureTheory Complex
noncomputable section
namespace DigitSums.H1.SH
open MellinG CoreLam
open DigitSums.H1.ShellClean (AdmPhi smoothG PwConst)

open Classical in
theorem typeII_Fg_summed_r1 {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ) {M : ℝ} (hM : ∀ y, |deriv ϱ y| ≤ M)
    {φ : ℝ → ℝ} (hφ : AdmPhi φ) {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D)
    {b : ℕ} (hb : 2 ≤ b) (k : ℕ) (hk : 2 ≤ k) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ (CLS : ℝ), 0 < CLS → LSHyp CLS →
    ∀ (CK2 ε : ℝ), (∀ X : ℝ, 1 ≤ X → ∀ m : ℕ, 1 ≤ m →
      ∑ q ∈ (Icc 1 ⌊X⌋₊).filter (m ∣ ·), (1 : ℝ) / Nat.totient q ≤ CK2 * X ^ ε / Nat.totient m) →
    ∀ (s : ℕ), 1 ≤ s → ∀ (R1 : ℕ), 1 ≤ R1 → ∀ (Q' : ℝ), 1 / 2 ≤ Q' → ∀ (Qs : Finset ℕ),
    (∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ 2 * Q' ∧ Nat.Coprime q s) →
    ∀ (N L U' Δw Δ : ℝ), 1 ≤ N → N ≤ L → L + 2 * Δw ≤ U' → U' ≤ 2 * N → 0 < Δw → 0 < Δ →
    ∀ (ρ : ℝ), 1 ≤ ρ → ∀ (I0 : ℕ), ρ * (N * Δw⁻¹ + 1 + (Real.log b)⁻¹ * Δ⁻¹) ≤ (2 : ℝ) ^ I0 →
    0 ≤ CK2 →
    ∀ (U0 : ℕ), 1 ≤ U0 → ∀ (a b' : ℕ → ℂ), (∀ m, m ≤ U0 → a m = 0) → (∀ k, k ≤ U0 → b' k = 0) →
    ∀ (Ba Bb : ℝ), 0 < Ba → 0 < Bb →
    (∀ m : ℕ, (m : ℝ) ≤ 4 * N → ‖a m‖ ≤ Ba) → (∀ k : ℕ, (k : ℝ) ≤ 4 * N → ‖b' k‖ ≤ Bb) →
      ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ ∈ (Finset.univ :
          Finset (DirichletCharacter ℂ q)).filter (fun χ => R1 < χ.conductor),
        ∑ ψ : DirichletCharacter ℂ s,
          ‖∑ m ∈ Icc 1 ⌊2 * N⌋₊, ∑ k ∈ Icc 1 (⌊2 * N⌋₊ / m),
            a m * b' k * lamPair χ ψ m * lamPair χ ψ k *
              Fg ϱ g φ b Δw L U' Δ ((m * k : ℕ) : ℝ)‖
      ≤ ((Nat.log 2 ⌊2 * N⌋₊ + 1 : ℕ) : ℝ) ^ 2 * (Ba * Bb * (1 / (2 * Real.pi) * CK2 *
            (2 * Q') ^ ε * CLS * (I0 + 1) *
            (16 * N / R1 + 16 * ((Nat.log 2 ⌊2 * Q'⌋₊ : ℝ) + 1) * Real.sqrt (s * (4 * (4 * M + 2 * D.card) + 4)) *
              Real.sqrt (N / U0) * Real.sqrt (2 * N) +
              16 * ⌊2 * Q'⌋₊ * s * (4 * (4 * M + 2 * D.card) + 4) * Real.sqrt (2 * N))
          + Qs.card * s.totient *
            ((4 * Ck * (N * Δw⁻¹ + 1 + (Real.log b)⁻¹ * Δ⁻¹) ^ 2 * (1 / ρ) ^ (k - 2)) * I2 * (2 * N)
              / (2 * Real.pi)))) := by
  obtain ⟨Ck, hCk0, hCk⟩ := mellinDataW_G hϱ hM hφ hg hb k hk
  refine ⟨Ck, hCk0, ?_⟩
  intro CLS hCLS hLS CK2 ε hK2 s hs R1 hR1 Q' hQ' Qs hQs N L U' Δw Δ hN1 hNL hLU hU hΔw hΔ ρ hρ I0 hI0
    hCK2 U0 hU0 a b' ha0 hb0 Ba Bb hBa hBb haB hbB
  have hMD := hCk N L U' Δw Δ hN1 hNL hLU hU hΔw hΔ ρ hρ I0 hI0 Qs
  set Bw : ℝ := 4 * (4 * M + 2 * D.card) + 4 with hBw
  have hA : (0:ℝ) ≤ M := (abs_nonneg _).trans (hM 0)
  have hBw1 : 1 ≤ Bw := by
    have : (0:ℝ) ≤ D.card := Nat.cast_nonneg _
    rw [hBw]; nlinarith
  have hS1 : 1 ≤ N * Δw⁻¹ + 1 + (Real.log b)⁻¹ * Δ⁻¹ := by
    have hlogb : (0:ℝ) < Real.log b := Real.log_pos (by exact_mod_cast hb)
    have hN0 : 0 < N := by linarith
    have h1 : 0 ≤ N * Δw⁻¹ := by positivity
    have h2 : 0 ≤ (Real.log b)⁻¹ * Δ⁻¹ := by positivity
    linarith
  have hC2 : 0 ≤ 4 * Ck * (N * Δw⁻¹ + 1 + (Real.log b)⁻¹ * Δ⁻¹) ^ 2 * (1 / ρ) ^ (k - 2) := by
    have : 0 < ρ := by linarith
    positivity
  refine typeII_summed_w_r1 CLS hCLS hLS CK2 ε hK2 s hs R1 hR1 Q' hQ' Qs hQs N hN1 _ _ _ I0 (phiW Bw)
    (phiW_cont Bw) Bw hBw1 (phiW_nonneg (by linarith)) (phiW_le_two Bw) (phiW_le_B Bw) hC2 hCK2 hMD
    (fun q _ x hx => ?_) U0 hU0 a b' ha0 hb0 Ba Bb hBa hBb haB hbB |>.trans (le_of_eq rfl)
  -- support of `Fg` beyond `2N`
  show Fg ϱ g φ b Δw L U' Δ x = 0
  unfold Fg
  rw [wI_eq_zero hϱ hΔw (Or.inr (by linarith)), Complex.ofReal_zero, zero_mul]


open Classical in
theorem typeII_Fg_summed_r1_lit {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ) {M : ℝ} (hM : ∀ y, |deriv ϱ y| ≤ M)
    {φ : ℝ → ℝ} (hφ : AdmPhi φ) {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D)
    {b : ℕ} (hb : 2 ≤ b) (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε)
    (h1 : C1_LargeSieve) (h2 : C2_Gallagher) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∃ (CLS CK2 : ℝ), 0 < CLS ∧ 0 ≤ CK2 ∧
    ∀ (s : ℕ), 1 ≤ s → ∀ (R1 : ℕ), 1 ≤ R1 → ∀ (Q' : ℝ), 1 / 2 ≤ Q' → ∀ (Qs : Finset ℕ),
    (∀ q ∈ Qs, 1 ≤ q ∧ (q : ℝ) ≤ 2 * Q' ∧ Nat.Coprime q s) →
    ∀ (N L U' Δw Δ : ℝ), 1 ≤ N → N ≤ L → L + 2 * Δw ≤ U' → U' ≤ 2 * N → 0 < Δw → 0 < Δ →
    ∀ (ρ : ℝ), 1 ≤ ρ → ∀ (I0 : ℕ), ρ * (N * Δw⁻¹ + 1 + (Real.log b)⁻¹ * Δ⁻¹) ≤ (2 : ℝ) ^ I0 →
    ∀ (U0 : ℕ), 1 ≤ U0 → ∀ (a b' : ℕ → ℂ), (∀ m, m ≤ U0 → a m = 0) → (∀ k, k ≤ U0 → b' k = 0) →
    ∀ (Ba Bb : ℝ), 0 < Ba → 0 < Bb →
    (∀ m : ℕ, (m : ℝ) ≤ 4 * N → ‖a m‖ ≤ Ba) → (∀ k : ℕ, (k : ℝ) ≤ 4 * N → ‖b' k‖ ≤ Bb) →
      ∑ q ∈ Qs, (1 / (Nat.totient q : ℝ)) * ∑ χ ∈ (Finset.univ :
          Finset (DirichletCharacter ℂ q)).filter (fun χ => R1 < χ.conductor),
        ∑ ψ : DirichletCharacter ℂ s,
          ‖∑ m ∈ Icc 1 ⌊2 * N⌋₊, ∑ k ∈ Icc 1 (⌊2 * N⌋₊ / m),
            a m * b' k * lamPair χ ψ m * lamPair χ ψ k *
              Fg ϱ g φ b Δw L U' Δ ((m * k : ℕ) : ℝ)‖
      ≤ ((Nat.log 2 ⌊2 * N⌋₊ + 1 : ℕ) : ℝ) ^ 2 * (Ba * Bb * (1 / (2 * Real.pi) * CK2 *
            (2 * Q') ^ ε * CLS * (I0 + 1) *
            (16 * N / R1 + 16 * ((Nat.log 2 ⌊2 * Q'⌋₊ : ℝ) + 1) * Real.sqrt (s * (4 * (4 * M + 2 * D.card) + 4)) *
              Real.sqrt (N / U0) * Real.sqrt (2 * N) +
              16 * ⌊2 * Q'⌋₊ * s * (4 * (4 * M + 2 * D.card) + 4) * Real.sqrt (2 * N))
          + Qs.card * s.totient *
            ((4 * Ck * (N * Δw⁻¹ + 1 + (Real.log b)⁻¹ * Δ⁻¹) ^ 2 * (1 / ρ) ^ (k - 2)) * I2 * (2 * N)
              / (2 * Real.pi)))) := by
  obtain ⟨Ck, hCk0, hCk⟩ := typeII_Fg_summed_r1 hϱ hM hφ hg hb k hk
  obtain ⟨CLS, hCLS, hLS⟩ := lsHyp_of_inputs h1 h2
  obtain ⟨C0, hC0⟩ := DigitSums.H1.SH.K2 ε hε
  refine ⟨Ck, hCk0, CLS, max C0 0, hCLS, le_max_right _ _, ?_⟩
  intro s hs R1 hR1 Q' hQ' Qs hQs N L U' Δw Δ hN1 hNL hLU hU hΔw hΔ ρ hρ I0 hI0 U0 hU0 a b' ha0 hb0 Ba Bb hBa hBb haB hbB
  refine hCk CLS hCLS hLS (max C0 0) ε (fun X hX m hm => ?_) s hs R1 hR1 Q' hQ' Qs hQs N L U' Δw Δ hN1 hNL hLU hU
    hΔw hΔ ρ hρ I0 hI0 (le_max_right _ _) U0 hU0 a b' ha0 hb0 Ba Bb hBa hBb haB hbB
  refine (hC0 X hX m hm).trans ?_
  have hφm : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm
  have hX0 : 0 ≤ X ^ ε := Real.rpow_nonneg (by linarith) _
  gcongr
  exact le_max_left _ _

end DigitSums.H1.SH

#print axioms DigitSums.H1.SH.typeII_Fg_summed_r1
#print axioms DigitSums.H1.SH.typeII_Fg_summed_r1_lit
