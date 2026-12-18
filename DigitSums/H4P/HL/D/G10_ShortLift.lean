import Mathlib
import DigitSums.H4P.HL.C_L1b

/-!
# Node G10 (Duet D): the short-interval lift (Gallagher's lemma on `𝕋`)

Paper: `final-papers/v7.1/H4-final-v7.1.tex`, Case 2 of `lem:grh-L2`, l.259–265:
"By Plancherel on the short-interval lift, for `|β| ≤ 1/(8y) = 4R/V` we have
`|\widehat{1_{[-y,0]}}(β)| ≫ y` …".

The paper uses the continuous lift `u ↦ ∑_{u<n≤u+y} c(n)` and Plancherel on `ℝ`. Here we use the
discrete lift `m ↦ G_m = ∑_{m-h<n≤m} c(n)` (`h ∈ ℕ`, `h ≥ 1`) and Parseval on `𝕋`
(`DigitSums.H4P.HL.C.parseval_torus`, node G3). For integer `h` the two are the same object: the
continuous window sum is constant on `u ∈ [m-h, m-h+1)`, so `∫_ℝ |…|² du = ∑_m |G_m|²`.

Formalized here:
* `Dk h β = ∑_{j<h} e(jβ)` (the Fourier transform of the window, up to a unimodular factor);
* `norm_Dk_ge`: `|Dk h β| ≥ h/2` whenever `h |β| ≤ 1/6` (the paper's `|\hat 1_{[-y,0]}(β)| ≫ y`);
* `sum_mul_Dk`: `(∑_{n∈s} c(n) e(nβ)) · Dk h β = ∑_{m<N+h} G_m e(mβ)` for `s ⊆ [0, N)`;
* `gallagher_torus` (main theorem): for any arc `I = [t, t+ℓ]`, `ℓ ≤ 1`, on which `h|β| ≤ 1/6`,
  `∫_I |∑_{n∈s} c(n) e(nβ)|² dβ ≤ (4/h²) ∑_{m<N+h} |G_m|²`.
-/

open Finset MeasureTheory
open H4P.SpecHL

namespace H4P.HL.D.G10

/-- `Dk h β = ∑_{j<h} e(jβ)`. -/
noncomputable def Dk (h : ℕ) (β : ℝ) : ℂ := ∑ j ∈ range h, e (j * β)

/-- The discrete short-interval lift: `G_m = ∑_{n∈s, m-h < n ≤ m} c(n)`. -/
noncomputable def Gw (s : Finset ℕ) (c : ℕ → ℂ) (h m : ℕ) : ℂ :=
  ∑ n ∈ s.filter (fun n => n ≤ m ∧ m < n + h), c n

lemma re_e (x : ℝ) : (e x).re = Real.cos (2 * Real.pi * x) := by
  have : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, this, Complex.exp_ofReal_mul_I_re]

/-- **The window's transform is large near `0`.** If `h |β| ≤ 1/6` then `|∑_{j<h} e(jβ)| ≥ h/2`. -/
theorem norm_Dk_ge (h : ℕ) (β : ℝ) (hβ : (h : ℝ) * |β| ≤ 1 / 6) :
    (h : ℝ) / 2 ≤ ‖Dk h β‖ := by
  have hre : (Dk h β).re = ∑ j ∈ range h, Real.cos (2 * Real.pi * (j * β)) := by
    rw [Dk, Complex.re_sum]; simp only [re_e]
  have hcos : ∀ j ∈ range h, (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * (j * β)) := by
    intro j hj
    have hj : (j : ℝ) ≤ h := by exact_mod_cast (mem_range.mp hj).le
    have hb : |2 * Real.pi * (j * β)| ≤ Real.pi / 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_pos Real.pi_pos, abs_of_nonneg (by positivity : (0:ℝ) ≤ j)]
      have h1 : (j : ℝ) * |β| ≤ 1 / 6 :=
        le_trans (mul_le_mul_of_nonneg_right hj (abs_nonneg _)) hβ
      nlinarith [Real.pi_pos]
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [Real.pi_pos]) hb
  calc (h : ℝ) / 2 = ∑ _j ∈ range h, (1 / 2 : ℝ) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ j ∈ range h, Real.cos (2 * Real.pi * (j * β)) := sum_le_sum hcos
    _ = (Dk h β).re := hre.symm
    _ ≤ ‖Dk h β‖ := Complex.re_le_norm _

/-- **The lift identity.** For `s ⊆ [0, N)`:
`(∑_{n∈s} c(n) e(nβ)) · ∑_{j<h} e(jβ) = ∑_{m<N+h} G_m e(mβ)`. -/
theorem sum_mul_Dk (s : Finset ℕ) (N : ℕ) (hs : s ⊆ range N) (c : ℕ → ℂ) (h : ℕ) (β : ℝ) :
    (∑ n ∈ s, c n * e (n * β)) * Dk h β =
      ∑ m ∈ range (N + h), Gw s c h m * e (m * β) := by
  rw [Dk, sum_mul]
  simp_rw [Gw, sum_mul]
  rw [sum_comm' (t' := s) (s' := fun n => (range (N + h)).filter (fun m => n ≤ m ∧ m < n + h))]
  · apply sum_congr rfl; intro n hn
    have hnN : n < N := mem_range.mp (hs hn)
    have hfil : (range (N + h)).filter (fun m => n ≤ m ∧ m < n + h) = Ico n (n + h) := by
      ext m; simp only [mem_filter, mem_range, mem_Ico]; omega
    rw [hfil, sum_Ico_eq_sum_range, mul_sum, add_tsub_cancel_left]
    apply sum_congr rfl; intro j _
    rw [mul_assoc, e_add']
    congr 2; push_cast; ring
  · intro m n
    simp only [mem_filter, mem_range]
    tauto
where
  e_add' (x y : ℝ) : e x * e y = e (x + y) := (DigitSums.H4P.HL.C.e_add x y).symm

lemma continuous_sum_e (s : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (fun β : ℝ => ∑ n ∈ s, c n * e (n * β)) :=
  continuous_finsetSum _ (fun _ _ =>
    continuous_const.mul (DigitSums.H4P.HL.C.continuous_e.comp (continuous_const.mul continuous_id)))

/-- **G10, Gallagher's lemma on `𝕋` (discrete short-interval lift).** Let `s ⊆ [0, N)`, `h ≥ 1`,
and `I = [t, t + ℓ]` with `ℓ ≤ 1` such that `h |β| ≤ 1/6` on `I`. Then
`∫_I |∑_{n∈s} c(n) e(nβ)|² dβ ≤ (4/h²) ∑_{m<N+h} |∑_{n∈s, m-h<n≤m} c(n)|²`. -/
theorem gallagher_torus (s : Finset ℕ) (N : ℕ) (hs : s ⊆ range N) (c : ℕ → ℂ) (h : ℕ)
    (hh : 1 ≤ h) (t ℓ : ℝ) (hℓ : ℓ ≤ 1)
    (hI : ∀ β ∈ Set.Icc t (t + ℓ), (h : ℝ) * |β| ≤ 1 / 6) :
    ∫ β in Set.Icc t (t + ℓ), ‖∑ n ∈ s, c n * e (n * β)‖ ^ 2 ≤
      4 / (h : ℝ) ^ 2 * ∑ m ∈ range (N + h), ‖Gw s c h m‖ ^ 2 := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have hpt : ∀ β ∈ Set.Icc t (t + ℓ), ‖∑ n ∈ s, c n * e (n * β)‖ ^ 2 ≤
      4 / (h : ℝ) ^ 2 * ‖∑ m ∈ range (N + h), Gw s c h m * e (m * β)‖ ^ 2 := by
    intro β hβ
    rw [← sum_mul_Dk s N hs c h β, norm_mul, mul_pow]
    have hD := norm_Dk_ge h β (hI β hβ)
    have hD2 : ((h : ℝ) / 2) ^ 2 ≤ ‖Dk h β‖ ^ 2 := pow_le_pow_left₀ (by positivity) hD 2
    have hF := sq_nonneg ‖∑ n ∈ s, c n * e (n * β)‖
    have : 4 / (h : ℝ) ^ 2 * ((h : ℝ) / 2) ^ 2 = 1 := by field_simp; ring
    calc ‖∑ n ∈ s, c n * e (n * β)‖ ^ 2
        = 4 / (h : ℝ) ^ 2 * ((h : ℝ) / 2) ^ 2 * ‖∑ n ∈ s, c n * e (n * β)‖ ^ 2 := by
          rw [this, one_mul]
      _ ≤ 4 / (h : ℝ) ^ 2 * ‖Dk h β‖ ^ 2 * ‖∑ n ∈ s, c n * e (n * β)‖ ^ 2 := by
          gcongr
      _ = 4 / (h : ℝ) ^ 2 * (‖∑ n ∈ s, c n * e (n * β)‖ ^ 2 * ‖Dk h β‖ ^ 2) := by ring
  have hc1 := (continuous_sum_e s c).norm.pow 2
  have hc2 := ((continuous_sum_e (range (N + h)) (Gw s c h)).norm.pow 2).const_smul
    (4 / (h : ℝ) ^ 2)
  calc ∫ β in Set.Icc t (t + ℓ), ‖∑ n ∈ s, c n * e (n * β)‖ ^ 2
      ≤ ∫ β in Set.Icc t (t + ℓ),
          4 / (h : ℝ) ^ 2 * ‖∑ m ∈ range (N + h), Gw s c h m * e (m * β)‖ ^ 2 :=
        setIntegral_mono_on hc1.integrableOn_Icc hc2.integrableOn_Icc measurableSet_Icc hpt
    _ = 4 / (h : ℝ) ^ 2 * ∫ β in Set.Icc t (t + ℓ),
          ‖∑ m ∈ range (N + h), Gw s c h m * e (m * β)‖ ^ 2 := integral_const_mul _ _
    _ ≤ 4 / (h : ℝ) ^ 2 * ∑ m ∈ range (N + h), ‖Gw s c h m‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (DigitSums.H4P.HL.C.arc_le_parseval _ _ t ℓ hℓ) (by positivity)

end H4P.HL.D.G10

#print axioms H4P.HL.D.G10.norm_Dk_ge
#print axioms H4P.HL.D.G10.sum_mul_Dk
#print axioms H4P.HL.D.G10.gallagher_torus
