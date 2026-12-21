import DigitSums.H1.SH.CoreLamTypeII

/-!
# Mellin data of a twisted weight `x ↦ x^{iτ} F_q(x)` (Step 3, Type II: Fourier expansion of `G`)

Paper 1 App. B: `g_Δ({log_b n})` is expanded as `∑_j c_j n^{2π i j / log b}`; each term twists the
smooth-cut weight `F_q` (whose `MellinData` is `CoreLam`) by `x^{iτ}`.  `MellinData.shift` gives the
Mellin data of the twisted weight: the transform is translated, `F̃'(t) = F̃(t+τ)`, the sup bound is
unchanged and the tail constant becomes `C₂ (1+|τ|)²` beyond `T₁ + |τ|`.
No `sorry`, no `axiom`.
-/

open MeasureTheory Complex Finset

noncomputable section
namespace DigitSums.H1.SH
open CoreLam

theorem CoreLam.MellinData.shift {Qs : Finset ℕ} {Fq Ftq : ℕ → ℝ → ℂ} {C1 C2 T1 : ℝ}
    (hMD : CoreLam.MellinData Qs Fq Ftq C1 C2 T1) (τ : ℝ) :
    CoreLam.MellinData Qs (fun q x => (x : ℂ) ^ ((τ : ℂ) * I) * Fq q x)
      (fun q t => Ftq q (t + τ)) C1 (C2 * (1 + |τ|) ^ 2) (T1 + |τ|) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq x hx => ?_, fun q hq t => ?_,
    fun q hq t ht => ?_⟩
  · exact (hMD.integrable q hq).comp_add_right τ
  · exact (hMD.cont q hq).comp (continuous_id.add continuous_const)
  · have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have h := hMD.inv q hq x hx
    have h2 : ∫ t : ℝ, Ftq q (t + τ) * (x : ℂ) ^ (-((t : ℂ) * I))
        = (x : ℂ) ^ ((τ : ℂ) * I) * ∫ s : ℝ, Ftq q s * (x : ℂ) ^ (-((s : ℂ) * I)) := by
      rw [← integral_add_right_eq_self (fun s : ℝ => Ftq q s * (x : ℂ) ^ (-((s : ℂ) * I))) τ ]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only
      have : (x : ℂ) ^ (-(((t + τ : ℝ) : ℂ) * I))
          = (x : ℂ) ^ (-((t : ℂ) * I)) * (x : ℂ) ^ (-((τ : ℂ) * I)) := by
        rw [← cpow_add _ _ hx0]; congr 1; push_cast; ring
      rw [this]
      have h3 : (x : ℂ) ^ ((τ : ℂ) * I) * (x : ℂ) ^ (-((τ : ℂ) * I)) = 1 := by
        rw [← cpow_add _ _ hx0]; simp
      calc Ftq q (t + τ) * (x : ℂ) ^ (-((t : ℂ) * I))
          = Ftq q (t + τ) * (x : ℂ) ^ (-((t : ℂ) * I)) *
              ((x : ℂ) ^ ((τ : ℂ) * I) * (x : ℂ) ^ (-((τ : ℂ) * I))) := by rw [h3, mul_one]
        _ = _ := by ring
    beta_reduce
    rw [h, h2]; ring
  · exact hMD.bound1 q hq _
  · have hτ : T1 ≤ |t + τ| := by
      have h4 : |t| ≤ |t + τ| + |τ| := by
        calc |t| = |(t + τ) + (-τ)| := by ring_nf
          _ ≤ |t + τ| + |-τ| := abs_add_le _ _
          _ = _ := by rw [abs_neg]
      linarith
    have hb := hMD.bound2 q hq (t + τ) hτ
    have hC2 : 0 ≤ C2 := by
      have h0 : 0 ≤ C2 * (1 + |t + τ|) ^ (-(2 : ℝ)) := (norm_nonneg _).trans hb
      have hp : (0 : ℝ) < (1 + |t + τ|) ^ (-(2 : ℝ)) := by positivity
      exact nonneg_of_mul_nonneg_left h0 hp
    refine hb.trans ?_
    have hp : (0 : ℝ) < 1 + |t + τ| := by positivity
    have hp2 : (0 : ℝ) < 1 + |t| := by positivity
    have h4 : |t| ≤ |t + τ| + |τ| := by
      calc |t| = |(t + τ) + (-τ)| := by ring_nf
        _ ≤ |t + τ| + |-τ| := abs_add_le _ _
        _ = _ := by rw [abs_neg]
    have hle : (1 + |t|) ≤ (1 + |t + τ|) * (1 + |τ|) := by
      nlinarith [abs_nonneg (t + τ), abs_nonneg τ]
    have hsq : (1 + |t|) ^ 2 ≤ (1 + |τ|) ^ 2 * (1 + |t + τ|) ^ 2 := by
      have := pow_le_pow_left₀ hp2.le hle 2
      nlinarith [this]
    have hinv : (1 + |t + τ|) ^ (-(2 : ℝ)) ≤ (1 + |τ|) ^ 2 * (1 + |t|) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hp.le, Real.rpow_neg hp2.le, Real.rpow_two, Real.rpow_two,
        inv_eq_one_div, inv_eq_one_div, mul_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc C2 * (1 + |t + τ|) ^ (-(2 : ℝ)) ≤ C2 * ((1 + |τ|) ^ 2 * (1 + |t|) ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv hC2
      _ = _ := by ring

end DigitSums.H1.SH

#print axioms DigitSums.H1.SH.CoreLam.MellinData.shift
