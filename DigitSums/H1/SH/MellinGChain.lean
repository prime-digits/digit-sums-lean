import DigitSums.H1.SH.MellinGConv

/-!
# Chain rule for `G ∘ (c · log)` and real/imaginary parts (Q13191, R2, step 2)
-/
open MeasureTheory Complex Set Filter Topology
open scoped ContDiff

noncomputable section
namespace DigitSums.H1.SH.MellinG

/-- Derivatives of `x ↦ G (c log x)` on `x > 0`: `x^{-i} ∑_{j ≤ i} a_j c^j G^{(j)}(c log x)`,
with `∑ |a_j| ≤ i!`, `a_j = 0` for `j > i`. -/
theorem iteratedDeriv_comp_log {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (c : ℝ) (i : ℕ) :
    ∃ a : ℕ → ℝ, (∑ j ∈ Finset.range (i + 1), |a j|) ≤ (i.factorial : ℝ) ∧ (∀ j, i < j → a j = 0) ∧
      ∀ x : ℝ, 0 < x → iteratedDeriv i (fun x => G (c * Real.log x)) x =
        (x⁻¹) ^ i * ∑ j ∈ Finset.range (i + 1), a j * (c ^ j * iteratedDeriv j G (c * Real.log x)) := by
  induction i with
  | zero => exact ⟨fun j => if j = 0 then 1 else 0, by simp, fun j hj => by simp [Nat.pos_iff_ne_zero.mp hj],
      fun x hx => by simp⟩
  | succ i ih =>
    obtain ⟨a, ha, hz, hform⟩ := ih
    refine ⟨fun j => -(i : ℝ) * a j + (if j = 0 then 0 else a (j - 1)), ?_, ?_, ?_⟩
    · have h1 : ∀ j ∈ Finset.range (i + 2), |-(i : ℝ) * a j + (if j = 0 then 0 else a (j - 1))| ≤
          (i : ℝ) * |a j| + |if j = 0 then 0 else a (j - 1)| := by
        intro j _
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_neg, Nat.abs_cast]
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have e1 : ∑ j ∈ Finset.range (i + 2), |a j| = ∑ j ∈ Finset.range (i + 1), |a j| := by
        rw [Finset.sum_range_succ, hz (i + 1) (by omega), abs_zero, add_zero]
      have e2 : ∑ j ∈ Finset.range (i + 2), |if j = 0 then (0:ℝ) else a (j - 1)| =
          ∑ j ∈ Finset.range (i + 1), |a j| := by
        rw [Finset.sum_range_succ']
        simp
      rw [e1, e2, Nat.factorial_succ]
      push_cast
      nlinarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.range (i + 1)) => abs_nonneg (a j)),
        (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    · intro j hj
      simp only
      have hj0 : j ≠ 0 := by omega
      rw [hz j (by omega), if_neg hj0, hz (j - 1) (by omega)]; ring
    · intro x hx
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv i (fun x => G (c * Real.log x)) =ᶠ[𝓝 x]
          fun y => (y⁻¹) ^ i * ∑ j ∈ Finset.range (i + 1),
            a j * (c ^ j * iteratedDeriv j G (c * Real.log y)) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy using hform y hy
      rw [hev.deriv_eq]
      have hGj : ∀ j, HasDerivAt (fun y => iteratedDeriv j G (c * Real.log y))
          (iteratedDeriv (j + 1) G (c * Real.log x) * (c * x⁻¹)) x := by
        intro j
        have h1 : HasDerivAt (fun y => c * Real.log y) (c * x⁻¹) x :=
          (Real.hasDerivAt_log hx.ne').const_mul c
        have h2 : HasDerivAt (iteratedDeriv j G) (iteratedDeriv (j + 1) G (c * Real.log x))
            (c * Real.log x) := by
          have hd : Differentiable ℝ (iteratedDeriv j G) :=
            ((hG.iterate_deriv j |> fun h => by simpa [iteratedDeriv_eq_iterate] using h :
              ContDiff ℝ ∞ (iteratedDeriv j G))).differentiable (by simp)
          have := hd.differentiableAt.hasDerivAt (x := c * Real.log x)
          rwa [← iteratedDeriv_succ] at this
        exact h2.comp x h1
      have hsum : HasDerivAt (fun y => ∑ j ∈ Finset.range (i + 1),
          a j * (c ^ j * iteratedDeriv j G (c * Real.log y)))
          (∑ j ∈ Finset.range (i + 1), a j * (c ^ j *
            (iteratedDeriv (j + 1) G (c * Real.log x) * (c * x⁻¹)))) x := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        exact ((hGj j).const_mul (c ^ j)).const_mul (a j)
      have hpow : HasDerivAt (fun y : ℝ => (y⁻¹) ^ i) (-(i : ℝ) * (x⁻¹) ^ (i + 1)) x := by
        have h := (hasDerivAt_inv hx.ne').fun_pow i
        convert h using 1
        rcases i with _ | m
        · simp
        · have hx0 := hx.ne'
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          field_simp
          have h3 : x ^ 2 * (1 / x) ^ 2 = 1 := by field_simp
          rw [show (1 / x) ^ (m + 1 + 1) = (1 / x) ^ m * (1 / x) ^ 2 by ring,
            show x ^ 2 * ((1 / x) ^ m * (1 / x) ^ 2) = (x ^ 2 * (1 / x) ^ 2) * (1 / x) ^ m by ring,
            h3, one_mul]
      have hprod := hpow.fun_mul hsum
      rw [hprod.deriv]
      -- compare with target formula
      have e3 : ∑ j ∈ Finset.range (i + 2),
          (-(i : ℝ) * a j + (if j = 0 then 0 else a (j - 1))) *
            (c ^ j * iteratedDeriv j G (c * Real.log x)) =
          -(i : ℝ) * ∑ j ∈ Finset.range (i + 1), a j * (c ^ j * iteratedDeriv j G (c * Real.log x))
          + ∑ j ∈ Finset.range (i + 1), a j *
              (c ^ j * (iteratedDeriv (j + 1) G (c * Real.log x) * c)) := by
        simp_rw [add_mul]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_range_succ, hz (i + 1) (by omega)]
          rw [Finset.mul_sum]
          simp [mul_assoc]
        · rw [Finset.sum_range_succ']
          simp [mul_assoc, pow_succ]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      show _ = x⁻¹ ^ (i + 1) * ∑ j ∈ Finset.range (i + 1 + 1),
        (-(i : ℝ) * a j + (if j = 0 then 0 else a (j - 1))) * (c ^ j * iteratedDeriv j G (c * Real.log x))
      rw [e3]
      have e4 : ∑ j ∈ Finset.range (i + 1), a j * (c ^ j *
            (iteratedDeriv (j + 1) G (c * Real.log x) * (c * x⁻¹))) =
          x⁻¹ * ∑ j ∈ Finset.range (i + 1), a j *
              (c ^ j * (iteratedDeriv (j + 1) G (c * Real.log x) * c)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [e4]; ring

end DigitSums.H1.SH.MellinG
