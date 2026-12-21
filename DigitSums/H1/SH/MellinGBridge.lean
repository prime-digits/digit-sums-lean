import DigitSums.H1.SH.MellinGTypeII

/-!
# R2 ⟶ R1 bridge (Q13191): `MellinDataW` for the weight `w_I(x) G_Δ(log_b x)`

`mellinDataW_G`: for `F = Fg ϱ g φ b Δw L U' Δ` (independent of `q`), `φ_t = min(2, B/(1+|t|))` with
`B = 4(4M + 2|D|) + 4`, `S = N/Δw + 1 + 1/(Δ log b)` and any `I0` with `ρ S ≤ 2^{I0}` (`ρ ≥ 1`):
`MellinDataW Qs (fun _ => F) (fun _ => F̃) φ (4 C_k S² ρ^{-(k-2)}) (2^{I0})`.
-/
open MeasureTheory Complex Set
noncomputable section
namespace DigitSums.H1.SH
open MellinG CoreLam
open DigitSums.H1.ShellClean (AdmPhi smoothG PwConst)

/-- The decaying weight. -/
def phiW (B : ℝ) (t : ℝ) : ℝ := min 2 (B / (1 + |t|))

lemma phiW_cont (B : ℝ) : Continuous (phiW B) := by
  unfold phiW
  exact continuous_const.min (continuous_const.div (continuous_const.add continuous_abs)
    fun t => (by positivity : (1:ℝ) + |t| ≠ 0))

lemma phiW_nonneg {B : ℝ} (hB : 0 ≤ B) (t : ℝ) : 0 ≤ phiW B t := by
  unfold phiW; exact le_min (by norm_num) (by positivity)

lemma phiW_le_two (B t : ℝ) : phiW B t ≤ 2 := min_le_left _ _

lemma phiW_le_B (B t : ℝ) : phiW B t ≤ B / (1 + |t|) := min_le_right _ _

theorem mellinDataW_G {ϱ : ℝ → ℝ} (hϱ : IsStepC ϱ) {M : ℝ} (hM : ∀ y, |deriv ϱ y| ≤ M)
    {φ : ℝ → ℝ} (hφ : AdmPhi φ) {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D)
    {b : ℕ} (hb : 2 ≤ b) (k : ℕ) (hk : 2 ≤ k) :
    ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ (N L U' Δw Δ : ℝ), 1 ≤ N → N ≤ L → L + 2 * Δw ≤ U' → U' ≤ 2 * N →
      0 < Δw → 0 < Δ → ∀ (ρ : ℝ), 1 ≤ ρ → ∀ (I0 : ℕ),
      ρ * (N * Δw⁻¹ + 1 + (Real.log b)⁻¹ * Δ⁻¹) ≤ (2 : ℝ) ^ I0 → ∀ (Qs : Finset ℕ),
      MellinDataW Qs (fun _ => Fg ϱ g φ b Δw L U' Δ)
        (fun _ => fun t => mellinT (Fg ϱ g φ b Δw L U' Δ) t)
        (phiW (4 * (4 * M + 2 * D.card) + 4))
        (4 * Ck * (N * Δw⁻¹ + 1 + (Real.log b)⁻¹ * Δ⁻¹) ^ 2 * (1 / ρ) ^ (k - 2)) ((2 : ℝ) ^ I0) := by
  obtain ⟨Ck, hCk0, hCk⟩ := mellin_G hϱ hM hφ hg hb k hk
  refine ⟨Ck, hCk0, ?_⟩
  intro N L U' Δw Δ hN1 hNL hLU hU hΔw hΔ ρ hρ I0 hI0 Qs
  obtain ⟨hcont, hint, hB0, hB1, hB2, hinv⟩ := hCk N L U' Δw Δ hN1 hNL hLU hU hΔw hΔ
  set S : ℝ := N * Δw⁻¹ + 1 + (Real.log b)⁻¹ * Δ⁻¹ with hS
  have hlogb : (0:ℝ) < Real.log b := Real.log_pos (by exact_mod_cast hb)
  have hS1 : 1 ≤ S := by
    have hN0 : 0 < N := by linarith
    have h1 : 0 ≤ N * Δw⁻¹ := by positivity
    have h2 : 0 ≤ (Real.log b)⁻¹ * Δ⁻¹ := by positivity
    linarith
  have hA : (0:ℝ) ≤ 4 * M + 2 * D.card := by
    have h0 := hM 0
    have : 0 ≤ M := (abs_nonneg _).trans h0
    positivity
  refine ⟨fun q _ => hint, fun q _ => hcont, fun q _ x hx => hinv x hx, fun q _ t => ?_,
    fun q _ t ht => ?_⟩
  · -- bound1
    unfold phiW
    refine le_min (hB0 t) ?_
    by_cases ht1 : 1 ≤ |t|
    · have := hB1 t ht1
      refine this.trans ?_
      rw [le_div_iff₀ (by positivity)]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith [abs_nonneg t]
    · push Not at ht1
      have h2 := hB0 t
      rw [le_div_iff₀ (by positivity)]
      nlinarith [abs_nonneg t]
  · -- bound2
    have hρS : ρ * S ≤ |t| := hI0.trans ht
    have ht1 : 1 ≤ |t| := by nlinarith
    have h1 := hB2 t ht1
    have hq : S / |t| ≤ 1 / ρ := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have hq0 : 0 ≤ S / |t| := by positivity
    have e1 : (S / |t|) ^ k = (S / |t|) ^ 2 * (S / |t|) ^ (k - 2) := by
      rw [← pow_add]; congr 1; omega
    have e2 : (S / |t|) ^ (k - 2) ≤ (1 / ρ) ^ (k - 2) := pow_le_pow_left₀ hq0 hq _
    have e3 : (S / |t|) ^ 2 ≤ 4 * S ^ 2 * (1 + |t|) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two, div_pow, ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : (1 + |t|) ^ 2 ≤ 4 * |t| ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg S)]
    have hp : 0 < (1 + |t|) ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    calc ‖mellinT (Fg ϱ g φ b Δw L U' Δ) t‖ ≤ Ck * (S / |t|) ^ k := h1
      _ = Ck * ((S / |t|) ^ 2 * (S / |t|) ^ (k - 2)) := by rw [e1]
      _ ≤ Ck * ((4 * S ^ 2 * (1 + |t|) ^ (-(2 : ℝ))) * (1 / ρ) ^ (k - 2)) := by
          gcongr
      _ = 4 * Ck * S ^ 2 * (1 / ρ) ^ (k - 2) * (1 + |t|) ^ (-(2 : ℝ)) := by ring

end DigitSums.H1.SH

#print axioms DigitSums.H1.SH.mellinDataW_G
