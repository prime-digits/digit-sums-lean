import Mathlib
import DigitSums.H1.RedMDefs
import DigitSums.H1.PerronKernel
import DigitSums.H1.PerronReduction

/-!
# Perron separation of the intervals in `prop:both` (l. 2107)

Source: `/tmp/final/P1.tex`, proof of `prop:both`, l. 2107: "Separate intervals by half-integer
Perron of height `N^{10}` and real part `1/log N`, with logarithmic absolute mass and negligible
error. At each integration variable the phases of the coefficients are common to all moduli
apart from bounded modulus scalars."

Here the height is `N²` and the error per integer is `O(1/N)` (enough: the error term below is
`≪ Q N^{o(1)} ≤ N^{1-δ}`), the real part is `0` (the half-integer endpoints `L - 1/2`,
`U + 1/2` keep every integer at distance `≥ 1/2` from the jumps). The intervals `I_q` depend on
`q`, so the kernels `w_q` differ; they are dominated by ONE continuous majorant `M` with
`∫ M ≪ log N` (`perron_kernel_unif`), which is what makes the sum over `q` pass inside the
integral.

* `perron_kernel_unif`: the uniform kernel.
* `bothFree`: the inner sum of `prop:both` without the interval condition.
* `perron_sep`: `Σ_q |inner_q(I_q)| ≤ C log(2N) · sup_t Σ_q |free_q(c m^{-it}, d y^{-it})|
   + C (Q/N) Σ_m |c_m| Σ_y |d_y|`.

Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.RedM

open DigitSums.H1 DigitSums.H1.PerronKernelAux

/-- `D ↦ D/(1 + D s)` is monotone for `s ≥ 0`. -/
lemma majorant_mono {D D' s : ℝ} (hD : 0 < D) (hDD : D ≤ D') (hs : 0 ≤ s) :
    D / (1 + D * s) ≤ D' / (1 + D' * s) := by
  have h1 : 0 < 1 + D * s := by positivity
  have h2 : 0 < 1 + D' * s := by nlinarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-- **Uniform Perron kernel.** There is `C > 0` such that for every `X ≥ 2` there is a
continuous `M ≥ 0` with `∫_{-X²}^{X²} M ≤ C log(2X)`, and for all integers `1 ≤ L ≤ U ≤ 2X` a
continuous kernel `w` with `|w| ≤ M` and
`|1_{L ≤ n ≤ U} - ∫_{-X²}^{X²} w(t) n^{-it} dt| ≤ C/X` for `1 ≤ n ≤ 4X`.
Rigor: proved in Lean (standard axioms). -/
theorem perron_kernel_unif : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
    ∃ M : ℝ → ℝ, Continuous M ∧ (∀ t, 0 ≤ M t) ∧
      (∫ t in (-(X ^ 2))..(X ^ 2), M t) ≤ C * Real.log (2 * X) ∧
    ∀ L U : ℕ, 1 ≤ L → L ≤ U → (U : ℝ) ≤ 2 * X →
    ∃ w : ℝ → ℂ, Continuous w ∧ (∀ t, ‖w t‖ ≤ M t) ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 4 * X →
        ‖(if L ≤ n ∧ n ≤ U then (1 : ℂ) else 0) - ∫ t in (-(X ^ 2))..(X ^ 2), w t * npow n t‖
          ≤ C / X := by
  have hc := c_pos
  refine ⟨20 / c, by positivity, ?_⟩
  intro X hX
  have hX0 : 0 < X := by linarith
  set T : ℝ := X ^ 2 with hT
  have hT0 : 0 ≤ T := by positivity
  set Dm : ℝ := 4 * X with hDm
  have hDm0 : 0 < Dm := by positivity
  refine ⟨fun t => Dm / (1 + Dm * |t|) / c, (majorant_cont hDm0).div_const c,
    fun t => by positivity, ?_, ?_⟩
  · rw [intervalIntegral.integral_div, majorant_int hDm0 hT0]
    have hlog : Real.log (1 + Dm * T) ≤ 3 * Real.log (2 * X) := by
      have e3 : 3 * Real.log (2 * X) = Real.log ((2 * X) ^ 3) := by rw [Real.log_pow]; norm_num
      rw [e3]
      apply Real.log_le_log (by positivity)
      rw [hT, hDm]
      nlinarith [pow_pos hX0 3]
    have hlog0 : 0 ≤ Real.log (2 * X) := Real.log_nonneg (by linarith)
    calc 2 * Real.log (1 + Dm * T) / c ≤ 2 * (3 * Real.log (2 * X)) / c := by gcongr
      _ ≤ 20 / c * Real.log (2 * X) := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hc.le
        nlinarith
  intro L U hL hLU hU
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLUr : (L : ℝ) ≤ U := by exact_mod_cast hLU
  set A' : ℝ := (L : ℝ) - 1 / 2 with hA'
  set B' : ℝ := (U : ℝ) + 1 / 2 with hB'
  have hA'pos : 0 < A' := by rw [hA']; linarith
  have hAB : A' < B' := by rw [hA', hB']; linarith
  set a := Real.log A' with ha
  set b := Real.log B' with hb
  have hab : a < b := Real.log_lt_log hA'pos hAB
  have hD : 0 < b - a := by linarith
  have hDle : b - a ≤ 4 * X := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < B') hA'pos)
    rw [Real.log_div (by linarith) hA'pos.ne'] at h1
    have h2 : B' / A' ≤ 4 * X + 1 := by
      rw [div_le_iff₀ hA'pos, hB', hA']; nlinarith
    linarith
  have hwc : Continuous (fun t : ℝ =>
      (((4 * c)⁻¹ : ℝ) : ℂ) * ((b : ℂ) * phi (t * b) - (a : ℂ) * phi (t * a))) :=
    continuous_const.mul ((continuous_const.mul (phi_cont.comp (continuous_id.mul
      continuous_const))).sub (continuous_const.mul (phi_cont.comp (continuous_id.mul
      continuous_const))))
  refine ⟨fun t => (((4 * c)⁻¹ : ℝ) : ℂ) * ((b : ℂ) * phi (t * b) - (a : ℂ) * phi (t * a)),
    hwc, ?_, ?_⟩
  · intro t
    refine (w_norm hab t).trans ?_
    exact div_le_div_of_nonneg_right (majorant_mono hD hDle (abs_nonneg t)) hc.le
  · intro n hn1 hn4
    set y := Real.log n with hy
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hint : (∫ t in (-T)..T, (((4 * c)⁻¹ : ℝ) : ℂ) *
        ((b : ℂ) * phi (t * b) - (a : ℂ) * phi (t * a)) * npow n t)
        = (((S (T * (b - y)) - S (T * (a - y))) / (2 * c) : ℝ) : ℂ) := by
      have hcg : ∀ t, (((4 * c)⁻¹ : ℝ) : ℂ) * ((b : ℂ) * phi (t * b) - (a : ℂ) * phi (t * a))
          * npow n t = (((4 * c)⁻¹ : ℝ) : ℂ) * (((b - y : ℝ) : ℂ) * phi (t * (b - y))
            - ((a - y : ℝ) : ℂ) * phi (t * (a - y))) := by
        intro t
        rw [npow_eq hn1, ← shift t b a y]
        ring
      simp_rw [hcg]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
        ((phib_cont (b - y)).intervalIntegrable _ _) ((phib_cont (a - y)).intervalIntegrable _ _),
        I_beta, I_beta]
      push_cast
      field_simp
      ring
    rw [hint]
    have hn5 : (n : ℝ) ≤ 5 * X := by linarith
    have hsepB : 1 / (10 * X) ≤ |b - y| := by
      rw [abs_sub_comm]
      apply sep hX0 (by linarith) (by linarith) hn5 (by rw [hB']; linarith)
      rcases le_or_gt n U with h | h
      · have : (n : ℝ) ≤ U := by exact_mod_cast h
        rw [hB', abs_of_nonpos (by linarith)]; linarith
      · have : (U : ℝ) + 1 ≤ n := by exact_mod_cast h
        rw [hB', abs_of_nonneg (by linarith)]; linarith
    have hsepA : 1 / (10 * X) ≤ |a - y| := by
      rw [abs_sub_comm]
      apply sep hX0 (by linarith) hA'pos hn5 (by rw [hA']; linarith)
      rcases lt_or_ge n L with h | h
      · have : (n : ℝ) + 1 ≤ L := by exact_mod_cast h
        rw [hA', abs_of_nonpos (by linarith)]; linarith
      · have : (L : ℝ) ≤ n := by exact_mod_cast h
        rw [hA', abs_of_nonneg (by linarith)]; linarith
    have hbig : ∀ β : ℝ, 1 / (10 * X) ≤ |β| → X / 10 ≤ |T * β| := by
      intro β hβ
      rw [abs_mul, abs_of_nonneg hT0, hT]
      have : X ^ 2 * (1 / (10 * X)) = X / 10 := by field_simp
      rw [← this]
      exact mul_le_mul_of_nonneg_left hβ (by positivity)
    obtain ⟨hB1, hB2⟩ := near hX0 (hbig _ hsepB)
    obtain ⟨hA1, hA2⟩ := near hX0 (hbig _ hsepA)
    have hTpos : 0 < T := by positivity
    have h40 : 40 / X = 2 * (20 / X) := by ring
    have hite : (if L ≤ n ∧ n ≤ U then (1 : ℂ) else 0)
        = ((if L ≤ n ∧ n ≤ U then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      split_ifs <;> simp
    rw [hite, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, div_div]
    rw [show 20 / (c * X) = 20 / c / X by rw [div_div]]
    apply fin_bound hX0
    split_ifs with hin
    · obtain ⟨h1, h2⟩ := hin
      have hy1 : a < y := Real.log_lt_log hA'pos (by
        have : (L : ℝ) ≤ n := by exact_mod_cast h1
        rw [hA']; linarith)
      have hy2 : y < b := Real.log_lt_log (by linarith) (by
        have : (n : ℝ) ≤ U := by exact_mod_cast h2
        rw [hB']; linarith)
      have e1 := hB1 (mul_pos hTpos (by linarith))
      have e2 := hA2 (mul_neg_of_pos_of_neg hTpos (by linarith))
      rw [abs_le] at e1 e2 ⊢
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, h40]
    · rcases not_and_or.mp hin with h | h
      · have hy1 : y < a := Real.log_lt_log (by linarith) (by
          have : (n : ℝ) + 1 ≤ L := by exact_mod_cast (Nat.lt_of_not_le h)
          rw [hA']; linarith)
        have e1 := hB1 (mul_pos hTpos (by linarith))
        have e2 := hA1 (mul_pos hTpos (by linarith))
        rw [abs_le] at e1 e2 ⊢
        constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, h40]
      · have hy1 : b < y := Real.log_lt_log (by linarith) (by
          have : (U : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.lt_of_not_le h)
          rw [hB']; linarith)
        have e1 := hB2 (mul_neg_of_pos_of_neg hTpos (by linarith))
        have e2 := hA2 (mul_neg_of_pos_of_neg hTpos (by linarith))
        rw [abs_le] at e1 e2 ⊢
        constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, h40]

/-- The inner sum of `prop:both` without the interval condition:
`Σ_{m∼A, y∼B, my≡b (q)} c_m d_y e(αmy)`, `B = N/A`. -/
def bothFree (A N α : ℝ) (c d : ℕ → ℂ) (q b : ℕ) : ℂ :=
  ∑ m ∈ Spec.dy A, ∑ y ∈ Spec.dy (N / A),
    if m * y ≡ b [MOD q] then c m * d y * Spec.e (α * (m * y : ℕ)) else 0

/-- Twist by `n^{-it}`. -/
def twistT (c : ℕ → ℂ) (t : ℝ) : ℕ → ℂ := fun m => c m * npow m t

/-- One application of a kernel to a finite sum indexed by `ι`. -/
lemma kernel_apply {ι : Type*} (S : Finset ι) (n : ι → ℕ) (X C : ℝ) (G : ι → ℂ)
    (hn : ∀ i ∈ S, 1 ≤ n i) (w : ℝ → ℂ) (hw : Continuous w) (Lk Uk : ℕ)
    (hK : ∀ i ∈ S, ‖(if Lk ≤ n i ∧ n i ≤ Uk then (1 : ℂ) else 0)
        - ∫ t in (-(X ^ 2))..(X ^ 2), w t * npow (n i) t‖ ≤ C / X) :
    ‖∑ i ∈ S, (if Lk ≤ n i ∧ n i ≤ Uk then G i else 0)‖
      ≤ (∫ t in (-(X ^ 2))..(X ^ 2), ‖w t‖ * ‖∑ i ∈ S, npow (n i) t * G i‖)
        + C / X * ∑ i ∈ S, ‖G i‖ := by
  have hab : -(X ^ 2) ≤ X ^ 2 := by nlinarith [sq_nonneg X]
  have hint : ∀ i ∈ S, IntervalIntegrable (fun t => w t * (npow (n i) t * G i))
      MeasureTheory.volume (-(X ^ 2)) (X ^ 2) := by
    intro i hi
    exact (hw.mul ((PerronReductionAux.npow_continuous (n i) (hn i hi)).mul
      continuous_const)).intervalIntegrable _ _
  have hswap : ∑ i ∈ S, (∫ t in (-(X ^ 2))..(X ^ 2), w t * npow (n i) t) * G i
      = ∫ t in (-(X ^ 2))..(X ^ 2), w t * ∑ i ∈ S, npow (n i) t * G i := by
    simp_rw [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum hint]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← intervalIntegral.integral_mul_const]
    congr 1; funext t; ring
  have hsplit : ∑ i ∈ S, (if Lk ≤ n i ∧ n i ≤ Uk then G i else 0)
      = (∫ t in (-(X ^ 2))..(X ^ 2), w t * ∑ i ∈ S, npow (n i) t * G i)
        + ∑ i ∈ S, ((if Lk ≤ n i ∧ n i ≤ Uk then (1 : ℂ) else 0)
            - ∫ t in (-(X ^ 2))..(X ^ 2), w t * npow (n i) t) * G i := by
    rw [← hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> ring
  rw [hsplit]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · refine le_trans (intervalIntegral.norm_integral_le_integral_norm hab) (le_of_eq ?_)
    congr 1; funext t; exact norm_mul _ _
  · rw [Finset.mul_sum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i hi => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hK i hi) (norm_nonneg _)

lemma one_le_of_mem_dy {A : ℝ} (hA : 0 ≤ A) {m : ℕ} (hm : m ∈ Spec.dy A) : 1 ≤ m := by
  unfold Spec.dy at hm
  rw [mem_filter] at hm
  have : (0 : ℝ) < m := lt_of_le_of_lt hA hm.2
  exact_mod_cast this

lemma le_of_mem_dy {A : ℝ} (hA : 0 ≤ A) {m : ℕ} (hm : m ∈ Spec.dy A) : (m : ℝ) ≤ 2 * A := by
  unfold Spec.dy at hm
  rw [mem_filter, mem_range] at hm
  have h1 : m ≤ ⌊2 * A⌋₊ := by omega
  exact (Nat.cast_le.2 h1).trans (Nat.floor_le (by linarith))

lemma continuous_bothFree (A N α : ℝ) (hA : 0 < A) (hN : 0 ≤ N) (c d : ℕ → ℂ) (q b : ℕ) :
    Continuous (fun t => bothFree A N α (twistT c t) (twistT d t) q b) := by
  unfold bothFree twistT
  refine continuous_finsetSum _ (fun m hm => continuous_finsetSum _ (fun y hy => ?_))
  have hm1 := one_le_of_mem_dy hA.le hm
  have hy1 := one_le_of_mem_dy (div_nonneg hN hA.le) hy
  split_ifs
  · exact ((continuous_const.mul (PerronReductionAux.npow_continuous m hm1)).mul
      (continuous_const.mul (PerronReductionAux.npow_continuous y hy1))).mul continuous_const
  · exact continuous_const

/-- **Perron separation for `prop:both`** (l. 2107). There is `C > 0` such that for `N ≥ 2`,
`A > 0`, `Q ≥ 0`, any coefficients, units `b_q` and intervals `[L_q, U_q] ⊆ [N, 2N]`: if
`Σ_{q∼Q} |free_q(c m^{-it}, d y^{-it})| ≤ B₀` for every real `t`, then
`Σ_{q∼Q} |inner_q(I_q)| ≤ C log(2N) B₀ + C (Q/N) Σ_{m∼A} |c_m| Σ_{y∼B} |d_y|`.
Rigor: proved in Lean (standard axioms). -/
theorem perron_sep : ∃ C : ℝ, 0 < C ∧ ∀ (N A α Q : ℝ), 2 ≤ N → 0 < A → 0 ≤ Q →
    ∀ (c d : ℕ → ℂ) (b : ℕ → ℕ) (L U : ℕ → ℝ), (∀ q, N ≤ L q ∧ U q ≤ 2 * N) →
    ∀ B0 : ℝ, (∀ t : ℝ, ∑ q ∈ Spec.dyadic Q,
        ‖bothFree A N α (twistT c t) (twistT d t) q (b q)‖ ≤ B0) →
      ∑ q ∈ Spec.dyadic Q, ‖bothInner A N α c d q (b q) (L q) (U q)‖
        ≤ C * Real.log (2 * N) * B0
          + C * (Q / N) * (∑ m ∈ Spec.dy A, ‖c m‖) * (∑ y ∈ Spec.dy (N / A), ‖d y‖) := by
  obtain ⟨C, hC, hK⟩ := perron_kernel_unif
  refine ⟨2 * C, by positivity, ?_⟩
  intro N A α Q hN hA hQ c d b L U hLU B0 hB
  have hN0 : 0 < N := by linarith
  obtain ⟨M, hMc, hM0, hMint, hKw⟩ := hK N hN
  have hab : -(N ^ 2) ≤ N ^ 2 := by nlinarith [sq_nonneg N]
  have hB0 : 0 ≤ B0 := le_trans (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (hB 0)
  have hlog : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  set Sc := ∑ m ∈ Spec.dy A, ‖c m‖
  set Sd := ∑ y ∈ Spec.dy (N / A), ‖d y‖
  have hSc : 0 ≤ Sc := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hSd : 0 ≤ Sd := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  set S := Spec.dy A ×ˢ Spec.dy (N / A)
  set nn : ℕ × ℕ → ℕ := fun p => p.1 * p.2
  have hBA : 0 ≤ N / A := div_nonneg hN0.le hA.le
  have hn1 : ∀ p ∈ S, 1 ≤ nn p := by
    intro p hp
    rw [mem_product] at hp
    exact Nat.mul_le_mul (one_le_of_mem_dy hA.le hp.1) (one_le_of_mem_dy hBA hp.2)
  have hn4 : ∀ p ∈ S, (nn p : ℝ) ≤ 4 * N := by
    intro p hp
    rw [mem_product] at hp
    have h1 := le_of_mem_dy hA.le hp.1
    have h2 := le_of_mem_dy hBA hp.2
    simp only [nn]; push_cast
    calc (p.1 : ℝ) * p.2 ≤ (2 * A) * (2 * (N / A)) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = 4 * N := by field_simp; ring
  set F : ℕ → ℕ × ℕ → ℂ := fun q p =>
    if p.1 * p.2 ≡ b q [MOD q] then c p.1 * d p.2 * Spec.e (α * (p.1 * p.2 : ℕ)) else 0
  have hFn : ∀ q, ∑ p ∈ S, ‖F q p‖ ≤ Sc * Sd := by
    intro q
    rw [Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun y _ => ?_
    simp only [F]
    split_ifs
    · rw [norm_mul, norm_mul, DigitSums.H1.PerronReductionAux.norm_e, mul_one]
    · simp only [norm_zero]; positivity
  have hfree : ∀ q t, ∑ p ∈ S, npow (nn p) t * F q p
      = bothFree A N α (twistT c t) (twistT d t) q (b q) := by
    intro q t
    unfold bothFree twistT
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [F, nn]
    rw [PerronReductionAux.npow_mul]
    split_ifs <;> ring
  -- per modulus
  have hper : ∀ q, ‖bothInner A N α c d q (b q) (L q) (U q)‖
      ≤ (∫ t in (-(N ^ 2))..(N ^ 2),
          M t * ‖bothFree A N α (twistT c t) (twistT d t) q (b q)‖) + C / N * (Sc * Sd) := by
    intro q
    obtain ⟨hLq, hUq⟩ := hLU q
    have hint1 : 0 ≤ ∫ t in (-(N ^ 2))..(N ^ 2),
        M t * ‖bothFree A N α (twistT c t) (twistT d t) q (b q)‖ :=
      intervalIntegral.integral_nonneg hab (fun t _ => mul_nonneg (hM0 t) (norm_nonneg _))
    by_cases hU0 : U q < 0
    · have h0 : bothInner A N α c d q (b q) (L q) (U q) = 0 := by
        unfold bothInner
        refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun y _ => ?_
        rw [if_neg]
        rintro ⟨h1, h2, _⟩
        linarith
      rw [h0, norm_zero]
      have : 0 ≤ C / N * (Sc * Sd) := by positivity
      linarith
    push_neg at hU0
    have hinner : bothInner A N α c d q (b q) (L q) (U q) = ∑ p ∈ S,
        (if ⌈L q⌉₊ ≤ nn p ∧ nn p ≤ ⌊U q⌋₊ then F q p else 0) := by
      unfold bothInner
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [F, nn]
      have e1 : L q ≤ ((m * y : ℕ) : ℝ) ↔ ⌈L q⌉₊ ≤ m * y := Nat.ceil_le.symm
      have e2 : ((m * y : ℕ) : ℝ) ≤ U q ↔ m * y ≤ ⌊U q⌋₊ :=
        (Nat.le_floor_iff hU0).symm
      by_cases h1 : L q ≤ ((m * y : ℕ) : ℝ) <;> by_cases h2 : ((m * y : ℕ) : ℝ) ≤ U q <;>
        by_cases h3 : m * y ≡ b q [MOD q] <;> simp_all
    by_cases hLUn : ⌈L q⌉₊ ≤ ⌊U q⌋₊
    · have hL1 : 1 ≤ ⌈L q⌉₊ := Nat.one_le_iff_ne_zero.2 (by
        rw [Ne, Nat.ceil_eq_zero]; linarith)
      have hUr : ((⌊U q⌋₊ : ℕ) : ℝ) ≤ 2 * N := (Nat.floor_le hU0).trans hUq
      obtain ⟨w, hwc, hwM, hwerr⟩ := hKw _ _ hL1 hLUn hUr
      rw [hinner]
      refine (kernel_apply S nn N C (F q) hn1 w hwc _ _
        (fun p hp => hwerr _ (hn1 p hp) (hn4 p hp))).trans (add_le_add ?_ ?_)
      · refine intervalIntegral.integral_mono_on hab ?_ ?_ (fun t _ => ?_)
        · refine (hwc.norm.mul (Continuous.norm ?_)).intervalIntegrable _ _
          refine continuous_finsetSum _ (fun p hp => ?_)
          exact (PerronReductionAux.npow_continuous _ (hn1 p hp)).mul continuous_const
        · exact (hMc.mul (continuous_bothFree A N α hA hN0.le c d q (b q)).norm).intervalIntegrable
            _ _
        · rw [hfree]
          exact mul_le_mul_of_nonneg_right (hwM t) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_left (hFn q) (by positivity)
    · have h0 : bothInner A N α c d q (b q) (L q) (U q) = 0 := by
        rw [hinner]
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [if_neg]
        intro h; exact hLUn (h.1.trans h.2)
      rw [h0, norm_zero]
      have : 0 ≤ C / N * (Sc * Sd) := by positivity
      linarith
  have hcard : ((Spec.dyadic Q).card : ℝ) ≤ 2 * Q := by
    unfold Spec.dyadic
    rw [Nat.card_Ioc]
    exact le_trans (Nat.cast_le.2 (Nat.sub_le _ _)) (Nat.floor_le (by positivity))
  have hintq : ∀ q ∈ Spec.dyadic Q, IntervalIntegrable
      (fun t => M t * ‖bothFree A N α (twistT c t) (twistT d t) q (b q)‖)
      MeasureTheory.volume (-(N ^ 2)) (N ^ 2) := fun q _ =>
    (hMc.mul (continuous_bothFree A N α hA hN0.le c d q (b q)).norm).intervalIntegrable _ _
  have hsumint : ∑ q ∈ Spec.dyadic Q, (∫ t in (-(N ^ 2))..(N ^ 2),
      M t * ‖bothFree A N α (twistT c t) (twistT d t) q (b q)‖) ≤ C * Real.log (2 * N) * B0 := by
    rw [← intervalIntegral.integral_finsetSum hintq]
    calc _ ≤ ∫ t in (-(N ^ 2))..(N ^ 2), M t * B0 := by
          refine intervalIntegral.integral_mono_on hab
            (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum _ hintq)
            ((hMc.mul continuous_const).intervalIntegrable _ _) (fun t _ => ?_)
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hB t) (hM0 t)
      _ = (∫ t in (-(N ^ 2))..(N ^ 2), M t) * B0 := intervalIntegral.integral_mul_const B0 _
      _ ≤ C * Real.log (2 * N) * B0 := mul_le_mul_of_nonneg_right hMint hB0
  calc _ ≤ ∑ q ∈ Spec.dyadic Q, ((∫ t in (-(N ^ 2))..(N ^ 2),
          M t * ‖bothFree A N α (twistT c t) (twistT d t) q (b q)‖) + C / N * (Sc * Sd)) :=
        Finset.sum_le_sum fun q _ => hper q
    _ = (∑ q ∈ Spec.dyadic Q, (∫ t in (-(N ^ 2))..(N ^ 2),
          M t * ‖bothFree A N α (twistT c t) (twistT d t) q (b q)‖))
          + ((Spec.dyadic Q).card : ℝ) * (C / N * (Sc * Sd)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * Real.log (2 * N) * B0 + (2 * Q) * (C / N * (Sc * Sd)) :=
        add_le_add hsumint (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ ≤ _ := by
        have e1 : C * Real.log (2 * N) * B0 ≤ 2 * C * Real.log (2 * N) * B0 := by
          nlinarith [mul_nonneg (mul_nonneg hC.le hlog) hB0]
        have e2 : (2 * Q) * (C / N * (Sc * Sd)) = 2 * C * (Q / N) * Sc * Sd := by ring
        linarith

end DigitSums.H1.RedM
