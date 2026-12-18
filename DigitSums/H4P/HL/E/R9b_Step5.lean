import DigitSums.H4P.HL.E.R9b_SizeOK
import DigitSums.H4P.HL.E.R9_Assembly

/-!
# Node R9.5 (Duet E seat R9b): Step 5 of `lem:transfer-T1` — from scale `L_3` to scale `L_0`

Paper: H4 v7.3 (`duetE-work/T2/h4v73.tex`), proof of `lem:transfer-T1`, Step 3 (l.343,
`L_3 = ⌊A_3^{-2D_*} M^k⌋ ≤ L_0`, `A_3 = A^{C_box}`, `M = A^{-1} H_*'`) and Step 5 (l.347).

Step 5 of the paper: write `[L_0] = ⋃_{i < m} (iL_3 + [L_3]) ∪ (mL_3, L_0]`, `m = ⌊L_0/L_3⌋`.
Then `E_{t∈[L_0]} g(x+qt) = ∑_{i<m} (L_3/L_0) E_{s∈[L_3]} g(x+qiL_3+qs) + L_0⁻¹∑_{mL_3<t≤L_0} g(x+qt)`,
and Minkowski in `x` gives (`sqrt_IntU1_split`)
`√IntU1_{L_0}(g) ≤ m(L_3/L_0) √IntU1_{L_3}(g) + √EndBlock(g) ≤ √IntU1_{L_3}(g) + √EndBlock(g)`.
The end block is bounded by `|g| ≤ 13C μ` (`EndBlock_le_of_abs_le`). This reduces R9_Defs'
`ModelStep` to `ModelStepL3` (Steps 1–4 at scale `L_3`) and `RemBound` (`modelStep_of`).

## Paper finding F1 (l.343, l.347), graded **gap**
* l.343 asserts `L_3 ≤ L_0`; with `A_3 = A^{C_box}` this needs `C_box ≥ 1` (`L3_le_L0`), not stated.
* l.347: "the remaining block has length `< L_3` and contributes `O(L_3/L_0) = o(1)`". Since
  `L_3/L_0 ≈ A^{-2D_*(C_box-1)}`, this needs `C_box > 1` and `A → ∞`; with `C_box = 1`, `L_3 = L_0`.
  The fix: take `C_box ≥ 2` (harmless: Step 2 only uses the bound `A^{C_box}` on the coefficients,
  and a larger `A_3` only requires `w` to grow more slowly); then `L_3/L_0 ≤ 2A^{-2D_*(C_box-1)}`
  (`scaleL3_of`). Also, the end block `(mL_3, L_0]` can be much shorter than `(H_*')^{1/2}`, so
  `lem:majorant-m4` (which needs box sides `≥ (H_*')^{1/2}`) does not apply to it directly. Fix:
  since `μ ≥ 0`, the end block lies in the window `(L_0 - L_3, L_0]` of length `L_3`, so the end
  contribution is `≤ (L_3/L_0)²` times the mean square of a window average of `μ` at side `L_3`
  (`EndBlock_le_window`), which is `O(1)` by `lem:majorant-m4` with box side
  `L_3 ≥ (H_*')^{1/2}` (true for large `X`: `A^{2C_box D_*+k} = W^{O(1)} ≤ (log X)^{O(1)}`).
  The last step is the open node `WinBound` (an instance of R8's forms condition, as `StripBound`).

Status: compiled by seat r9 on 18 Dec (rc=0, no `sorry`; see `/home/claude/gate/ol-r9`).
-/

open Finset Filter Real Topology
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R9

/-! ## Block decomposition of `[L_0]` -/

theorem Icc_one_eq_Ioc (n : ℕ) : Icc 1 n = Ioc 0 n := by
  ext t; simp only [mem_Icc, mem_Ioc]; omega

/-- `∑_{t ∈ [a+L]} φ = ∑_{t ∈ [a]} φ + ∑_{s ∈ [L]} φ(a+s)`. -/
theorem sum_Icc_one_add (φ : ℕ → ℝ) (a L : ℕ) :
    ∑ t ∈ Icc 1 (a + L), φ t = ∑ t ∈ Icc 1 a, φ t + ∑ s ∈ Icc 1 L, φ (a + s) := by
  induction L with
  | zero =>
    rw [Nat.add_zero, Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), sum_empty, add_zero]
  | succ L ih =>
    rw [← Nat.add_assoc, Finset.sum_Icc_succ_top (by omega : 1 ≤ a + L + 1), ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1)]
    simp only [Nat.add_assoc]
    ring

/-- `∑_{t ∈ [mL]} φ = ∑_{i < m} ∑_{s ∈ [L]} φ(iL+s)`. -/
theorem sum_Icc_blocks (φ : ℕ → ℝ) (m L : ℕ) :
    ∑ t ∈ Icc 1 (m * L), φ t = ∑ i ∈ range m, ∑ s ∈ Icc 1 L, φ (i * L + s) := by
  induction m with
  | zero =>
    rw [Nat.zero_mul, Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), sum_empty,
      Finset.range_zero, sum_empty]
  | succ m ih =>
    rw [add_mul, one_mul, sum_Icc_one_add, ih, Finset.sum_range_succ]

/-- **The block identity of Step 5.** For `L_3 ≥ 1` and `m = ⌊L_0/L_3⌋`,
`E_{t∈[L_0]} g(x+qt) = ∑_{i<m} (L_3/L_0) E_{s∈[L_3]} g(x+qiL_3+qs) + L_0⁻¹ ∑_{mL_3<t≤L_0} g(x+qt)`. -/
theorem avgL_blocks (q L0 L3 : ℕ) (hL3 : 1 ≤ L3) (g : ℤ → ℝ) (x : ℤ) :
    avgL q L0 g x =
      ∑ i ∈ range (L0 / L3),
          ((L3 : ℝ) / L0) * avgL q L3 g (x + (q : ℤ) * ((i * L3 : ℕ) : ℤ)) +
        (1 / (L0 : ℝ)) * ∑ t ∈ Ioc (L0 / L3 * L3) L0, g (x + (q : ℤ) * t) := by
  have hle : L0 / L3 * L3 ≤ L0 := Nat.div_mul_le_self L0 L3
  have hsplit : ∑ t ∈ Icc 1 L0, g (x + (q : ℤ) * t) =
      ∑ t ∈ Icc 1 (L0 / L3 * L3), g (x + (q : ℤ) * t) +
        ∑ t ∈ Ioc (L0 / L3 * L3) L0, g (x + (q : ℤ) * t) := by
    rw [Icc_one_eq_Ioc, Icc_one_eq_Ioc]
    exact (Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hle).symm
  have hblk : ∑ t ∈ Icc 1 (L0 / L3 * L3), g (x + (q : ℤ) * t) =
      ∑ i ∈ range (L0 / L3), ∑ s ∈ Icc 1 L3, g (x + (q : ℤ) * ((i * L3 + s : ℕ) : ℤ)) :=
    sum_Icc_blocks (fun t : ℕ => g (x + (q : ℤ) * t)) (L0 / L3) L3
  have hL3' : (L3 : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ L3 := by exact_mod_cast hL3
    linarith
  have hin : ∀ i : ℕ, ∑ s ∈ Icc 1 L3, g (x + (q : ℤ) * ((i * L3 + s : ℕ) : ℤ)) =
      (L3 : ℝ) * avgL q L3 g (x + (q : ℤ) * ((i * L3 : ℕ) : ℤ)) := by
    intro i
    unfold avgL
    rw [← mul_assoc, mul_one_div_cancel hL3', one_mul]
    refine sum_congr rfl fun s _ => ?_
    congr 1
    push_cast
    ring
  rw [show avgL q L0 g x = (1 / (L0 : ℝ)) * ∑ t ∈ Icc 1 L0, g (x + (q : ℤ) * t) from rfl,
    hsplit, hblk]
  simp only [hin]
  rw [mul_add]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-! ## Minkowski over a finite family -/

/-- `√(∑_x (∑_i a_i(x))²) ≤ ∑_i √(∑_x a_i(x)²)`. -/
theorem sqrt_sum_sq_sum_le {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (I : Finset κ)
    (a : κ → ι → ℝ) :
    Real.sqrt (∑ x ∈ s, (∑ i ∈ I, a i x) ^ 2) ≤ ∑ i ∈ I, Real.sqrt (∑ x ∈ s, a i x ^ 2) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j I hj ih =>
    simp only [sum_insert hj]
    exact (sqrt_sum_sq_add_le s (a j) (fun x => ∑ i ∈ I, a i x)).trans (add_le_add le_rfl ih)

/-! ## Interior windows -/

/-- The interior `x`-range `{x ∈ [1-qL, N] : 1 ≤ x, x + qL ≤ N}` of `IntU1` / `EndBlock`. -/
def intW (N q L : ℕ) : Finset ℤ :=
  (U1win N q L).filter (fun x => 1 ≤ x ∧ x + ((q * L : ℕ) : ℤ) ≤ N)

theorem IntU1_eq (N q L : ℕ) (g : ℤ → ℝ) :
    IntU1 N q L g = (1 / (N : ℝ)) * ∑ x ∈ intW N q L, avgL q L g x ^ 2 := rfl

theorem EndBlock_eq (N q L0 L3 : ℕ) (g : ℤ → ℝ) :
    EndBlock N q L0 L3 g = (1 / (N : ℝ)) * ∑ x ∈ intW N q L0,
      ((1 / (L0 : ℝ)) * ∑ t ∈ Ioc (L0 / L3 * L3) L0, g (x + (q : ℤ) * t)) ^ 2 := rfl

theorem IntU1_nonneg (N q L : ℕ) (g : ℤ → ℝ) : 0 ≤ IntU1 N q L g := by
  rw [IntU1_eq]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

theorem EndBlock_nonneg (N q L0 L3 : ℕ) (g : ℤ → ℝ) : 0 ≤ EndBlock N q L0 L3 g := by
  rw [EndBlock_eq]
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

/-- For `iL_3 + L_3 ≤ L_0`, the shift `x ↦ x + qiL_3` maps the `L_0`-interior into the
`L_3`-interior, so a nonnegative sum over the shifted `L_0`-interior is at most the `L_3` sum. -/
theorem sum_shift_le (N q L0 L3 i : ℕ) (hi : i * L3 + L3 ≤ L0) (h : ℤ → ℝ)
    (hh : ∀ x, 0 ≤ h x) :
    ∑ x ∈ intW N q L0, h (x + (q : ℤ) * ((i * L3 : ℕ) : ℤ)) ≤ ∑ y ∈ intW N q L3, h y := by
  have hmap : ∑ x ∈ intW N q L0, h (x + (q : ℤ) * ((i * L3 : ℕ) : ℤ)) =
      ∑ y ∈ (intW N q L0).map (addRightEmbedding ((q : ℤ) * ((i * L3 : ℕ) : ℤ))), h y := by
    simp only [sum_map, addRightEmbedding_apply]
  rw [hmap]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => hh y
  intro y hy
  rw [Finset.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hkey : ((q * (i * L3 + L3) : ℕ) : ℤ) ≤ ((q * L0 : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left q hi
  simp only [intW, U1win, mem_filter, mem_Icc, addRightEmbedding_apply] at hx ⊢
  push_cast at hkey hx ⊢
  have hq0 : (0 : ℤ) ≤ q := by positivity
  have hs0 : 0 ≤ (q : ℤ) * ((i : ℤ) * L3) := by positivity
  have hq3 : 0 ≤ (q : ℤ) * L3 := by positivity
  obtain ⟨⟨-, -⟩, hx1, hx2⟩ := hx
  refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩

/-! ## The Step 5 split -/

/-- **Step 5 (l.347), the split.** For `L_3 ≥ 1`:
`√IntU1_{L_0}(g) ≤ √IntU1_{L_3}(g) + √EndBlock(g)`. -/
theorem sqrt_IntU1_split (N q L0 L3 : ℕ) (hL3 : 1 ≤ L3) (g : ℤ → ℝ) :
    Real.sqrt (IntU1 N q L0 g) ≤
      Real.sqrt (IntU1 N q L3 g) + Real.sqrt (EndBlock N q L0 L3 g) := by
  have hmle : L0 / L3 * L3 ≤ L0 := Nat.div_mul_le_self L0 L3
  have hc : (0 : ℝ) ≤ (L3 : ℝ) / L0 := by positivity
  have hmc : ((L0 / L3 : ℕ) : ℝ) * ((L3 : ℝ) / L0) ≤ 1 := by
    rcases Nat.eq_zero_or_pos L0 with h0 | h0
    · simp [h0]
    · have hL0 : (0 : ℝ) < L0 := by exact_mod_cast h0
      rw [← mul_div_assoc, div_le_one hL0]
      exact_mod_cast hmle
  have hblock : ∀ i ∈ range (L0 / L3),
      Real.sqrt (∑ x ∈ intW N q L0,
          (((L3 : ℝ) / L0) * avgL q L3 g (x + (q : ℤ) * ((i * L3 : ℕ) : ℤ))) ^ 2) ≤
        ((L3 : ℝ) / L0) * Real.sqrt (∑ y ∈ intW N q L3, avgL q L3 g y ^ 2) := by
    intro i hi
    have hi' : i * L3 + L3 ≤ L0 := by
      rw [mem_range] at hi
      have h1 : (i + 1) * L3 ≤ L0 / L3 * L3 := Nat.mul_le_mul_right L3 (show i + 1 ≤ L0 / L3 from hi)
      rw [add_mul, one_mul] at h1
      exact h1.trans hmle
    have e : ∑ x ∈ intW N q L0,
          (((L3 : ℝ) / L0) * avgL q L3 g (x + (q : ℤ) * ((i * L3 : ℕ) : ℤ))) ^ 2 =
        ((L3 : ℝ) / L0) ^ 2 *
          ∑ x ∈ intW N q L0, avgL q L3 g (x + (q : ℤ) * ((i * L3 : ℕ) : ℤ)) ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (sum_shift_le N q L0 L3 i hi' _ fun y => sq_nonneg _)) hc
  have hsum0 : ∑ x ∈ intW N q L0, avgL q L0 g x ^ 2 =
      ∑ x ∈ intW N q L0, ((fun x => ∑ i ∈ range (L0 / L3),
          ((L3 : ℝ) / L0) * avgL q L3 g (x + (q : ℤ) * ((i * L3 : ℕ) : ℤ))) x +
        (fun x => (1 / (L0 : ℝ)) * ∑ t ∈ Ioc (L0 / L3 * L3) L0, g (x + (q : ℤ) * t)) x) ^ 2 :=
    sum_congr rfl fun x _ => by rw [avgL_blocks q L0 L3 hL3 g x]
  have hkey : Real.sqrt (∑ x ∈ intW N q L0, avgL q L0 g x ^ 2) ≤
      Real.sqrt (∑ y ∈ intW N q L3, avgL q L3 g y ^ 2) +
        Real.sqrt (∑ x ∈ intW N q L0,
          ((1 / (L0 : ℝ)) * ∑ t ∈ Ioc (L0 / L3 * L3) L0, g (x + (q : ℤ) * t)) ^ 2) := by
    rw [hsum0]
    refine (sqrt_sum_sq_add_le (intW N q L0) _ _).trans (add_le_add ?_ le_rfl)
    refine (sqrt_sum_sq_sum_le (intW N q L0) (range (L0 / L3))
      (fun i x => ((L3 : ℝ) / L0) * avgL q L3 g (x + (q : ℤ) * ((i * L3 : ℕ) : ℤ)))).trans ?_
    refine (sum_le_sum hblock).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hmc (Real.sqrt_nonneg _)).trans (le_of_eq (one_mul _))
  have hN : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  rw [IntU1_eq, IntU1_eq, EndBlock_eq, Real.sqrt_mul hN, Real.sqrt_mul hN, Real.sqrt_mul hN,
    ← mul_add]
  exact mul_le_mul_of_nonneg_left hkey (Real.sqrt_nonneg _)

/-- **The end block under a pointwise majorant**: `|g| ≤ B m` gives `EndBlock(g) ≤ B² EndBlock(m)`. -/
theorem EndBlock_le_of_abs_le (N q L0 L3 : ℕ) (B : ℝ) (g m : ℤ → ℝ)
    (hg : ∀ n, |g n| ≤ B * m n) :
    EndBlock N q L0 L3 g ≤ B ^ 2 * EndBlock N q L0 L3 m := by
  have hpt : ∀ x : ℤ,
      ((1 / (L0 : ℝ)) * ∑ t ∈ Ioc (L0 / L3 * L3) L0, g (x + (q : ℤ) * t)) ^ 2 ≤
        B ^ 2 * ((1 / (L0 : ℝ)) * ∑ t ∈ Ioc (L0 / L3 * L3) L0, m (x + (q : ℤ) * t)) ^ 2 := by
    intro x
    have hab : |(1 / (L0 : ℝ)) * ∑ t ∈ Ioc (L0 / L3 * L3) L0, g (x + (q : ℤ) * t)| ≤
        B * ((1 / (L0 : ℝ)) * ∑ t ∈ Ioc (L0 / L3 * L3) L0, m (x + (q : ℤ) * t)) := by
      have hL : (0 : ℝ) ≤ 1 / (L0 : ℝ) := by positivity
      rw [abs_mul, abs_of_nonneg hL,
        show B * ((1 / (L0 : ℝ)) * ∑ t ∈ Ioc (L0 / L3 * L3) L0, m (x + (q : ℤ) * t)) =
          (1 / (L0 : ℝ)) * (B * ∑ t ∈ Ioc (L0 / L3 * L3) L0, m (x + (q : ℤ) * t)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hL
      rw [mul_sum]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => hg _)
    calc ((1 / (L0 : ℝ)) * ∑ t ∈ Ioc (L0 / L3 * L3) L0, g (x + (q : ℤ) * t)) ^ 2
        = |(1 / (L0 : ℝ)) * ∑ t ∈ Ioc (L0 / L3 * L3) L0, g (x + (q : ℤ) * t)| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (B * ((1 / (L0 : ℝ)) * ∑ t ∈ Ioc (L0 / L3 * L3) L0, m (x + (q : ℤ) * t))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hab 2
      _ = B ^ 2 * ((1 / (L0 : ℝ)) * ∑ t ∈ Ioc (L0 / L3 * L3) L0, m (x + (q : ℤ) * t)) ^ 2 := by
          ring
  have hs := sum_le_sum fun x (_ : x ∈ intW N q L0) => hpt x
  rw [← mul_sum] at hs
  have hN : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  rw [EndBlock_eq, EndBlock_eq]
  calc _ ≤ _ := mul_le_mul_of_nonneg_left hs hN
    _ = _ := by ring

/-- `IntU1` at `L_0` from `IntU1` at `L_3` and the end block of a majorant. -/
theorem IntU1_le_of_split (N q L0 L3 : ℕ) (hL3 : 1 ≤ L3) (g m : ℤ → ℝ) (B ε : ℝ)
    (hε : 0 < ε) (hg : ∀ n, |g n| ≤ B * m n) (h3 : IntU1 N q L3 g ≤ ε / 4)
    (hE : B ^ 2 * EndBlock N q L0 L3 m ≤ ε / 4) : IntU1 N q L0 g ≤ ε := by
  have hsplit := sqrt_IntU1_split N q L0 L3 hL3 g
  have hEg := (EndBlock_le_of_abs_le N q L0 L3 B g m hg).trans hE
  have hs1 : Real.sqrt (IntU1 N q L3 g) ≤ Real.sqrt (ε / 4) := Real.sqrt_le_sqrt h3
  have hs2 : Real.sqrt (EndBlock N q L0 L3 g) ≤ Real.sqrt (ε / 4) := Real.sqrt_le_sqrt hEg
  have hsq : Real.sqrt (ε / 4) ^ 2 = ε / 4 := Real.sq_sqrt (by positivity)
  have htot : Real.sqrt (IntU1 N q L0 g) ≤ 2 * Real.sqrt (ε / 4) := by linarith
  calc IntU1 N q L0 g = Real.sqrt (IntU1 N q L0 g) ^ 2 :=
        (Real.sq_sqrt (IntU1_nonneg N q L0 g)).symm
    _ ≤ (2 * Real.sqrt (ε / 4)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) htot 2
    _ = 4 * Real.sqrt (ε / 4) ^ 2 := by ring
    _ = ε := by rw [hsq]; ring

/-! ## `L_3 ≤ L_0` -/

/-- **`L_3 ≤ L_0` (l.343)** — needs `C_box ≥ 1` (finding F1). -/
theorem L3_le_L0 (K : KappaData) (κ : ℝ) (hκ : 0 < κ) (Cbox k w H : ℕ) (hC : 1 ≤ Cbox) :
    L3 K κ Cbox k w H ≤ L0 K κ k w H := by
  unfold L3 L0
  apply Nat.floor_le_floor
  have hW : (1 : ℝ) ≤ primorial w := by exact_mod_cast HL2a.primorial_pos w
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le hW
  apply neg_le_neg
  refine div_le_div_of_nonneg_right ?_ hκ.le
  have h1 : (1 : ℝ) ≤ Cbox := by exact_mod_cast hC
  have hD : (0 : ℝ) ≤ K.Dstar := by positivity
  nlinarith

/-! ## `ModelStep` from `ModelStepL3` and `RemBound` -/

/-- **Node R9.5: `ModelStep ⇐ ModelStepL3 + RemBound + SizeOK`** (Step 5, l.347). The model `f'`
of `ModelStepL3` (at `ε₂/4`) works at scale `L_0`: `|G_k - f'_k| ≤ Cμ + 3C ≤ 13Cμ` (`μ ≥ ¼`
since `R ≥ 1`), so the end block of `G_k - f'_k` is `≤ (13C)² EndBlock(μ) ≤ ε₂/4`. -/
theorem modelStep_of (K : KappaData) (κ : ℝ) (Cbox : ℕ) (χ : ℝ → ℝ) (d k : ℕ) (η C : ℝ)
    (w : ℝ → ℕ) (hkd : k ≤ d) (hC : 0 ≤ C) (hsz : SizeOK κ d η w)
    (hM3 : ModelStepL3 K κ Cbox χ d k η C w) (hR : RemBound K κ Cbox χ d k η w) :
    ModelStep K κ χ d k η C w := by
  intro ε₂ hε₂
  have hpos : 0 < (13 * C) ^ 2 + 1 := by positivity
  have hε₄ : 0 < ε₂ / 4 / ((13 * C) ^ 2 + 1) := by positivity
  have hε₄e : ε₂ / 4 / ((13 * C) ^ 2 + 1) * ((13 * C) ^ 2 + 1) = ε₂ / 4 :=
    div_mul_cancel₀ _ (ne_of_gt hpos)
  have hkJ : k ∈ Jk d k := mem_insert_of_mem (mem_Icc.mpr ⟨le_rfl, hkd⟩)
  filter_upwards [hM3 (ε₂ / 4) (by positivity), hR _ hε₄, hsz] with X hMX hRX hszX
  intro H b r hv y hy u hu G hG
  obtain ⟨f', hf'b, hpel, hU⟩ := hMX H b r hv y hy u hu G hG
  obtain ⟨-, -, hRp, -⟩ := hszX H b r hv
  refine ⟨f', hf'b, by linarith, fun q hq1 hq2 => ?_⟩
  obtain ⟨hL31, -, hEB⟩ := hRX H b r hv y hy u hu q hq1 hq2
  have hg : ∀ n, |G k n - f' k n| ≤ 13 * C * mu χ κ (w X) H b r k y u n := by
    intro n
    have hmu : 1 / 4 ≤ mu χ κ (w X) H b r k y u n :=
      muP_ge χ (w X) (Rpar κ (w X) H) hRp (bJ b r k) y (u + n)
    obtain ⟨h1a, h1b⟩ := abs_le.mp (hG.1 k hkJ n)
    obtain ⟨h2a, h2b⟩ := abs_le.mp (hf'b k n)
    have h3 : 3 * C ≤ 12 * C * mu χ κ (w X) H b r k y u n := by nlinarith
    rw [abs_le]
    constructor <;> linarith
  refine IntU1_le_of_split _ q _ _ hL31 _ _ (13 * C) ε₂ hε₂ hg (hU q hq1 hq2) ?_
  calc (13 * C) ^ 2 * EndBlock (Ns d (w X) H) q (L0 K κ k (w X) H) (L3 K κ Cbox k (w X) H)
        (fun n => mu χ κ (w X) H b r k y u n)
      ≤ (13 * C) ^ 2 * (ε₂ / 4 / ((13 * C) ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left hEB (sq_nonneg _)
    _ ≤ ε₂ / 4 := by nlinarith

/-! ## `RemBound` from a window bound and the scale facts (fix of F1) -/

/-- The window block: `N⁻¹ ∑_{x interior at L_0} |L_3⁻¹ ∑_{L_0-L_3 < t ≤ L_0} g(x+qt)|²`. -/
noncomputable def WinBlock (N q L0 L3 : ℕ) (g : ℤ → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ x ∈ intW N q L0,
    ((1 / (L3 : ℝ)) * ∑ t ∈ Ioc (L0 - L3) L0, g (x + (q : ℤ) * t)) ^ 2

theorem WinBlock_nonneg (N q L0 L3 : ℕ) (g : ℤ → ℝ) : 0 ≤ WinBlock N q L0 L3 g :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)

/-- **The end block inside a window of length `L_3`** (F1 fix): for `m ≥ 0` and `L_3 ≥ 1`,
`EndBlock(m) ≤ (L_3/L_0)² WinBlock(m)`, since `(⌊L_0/L_3⌋L_3, L_0] ⊆ (L_0 - L_3, L_0]`. -/
theorem EndBlock_le_window (N q L0 L3 : ℕ) (hL3 : 1 ≤ L3) (m : ℤ → ℝ) (hm : ∀ n, 0 ≤ m n) :
    EndBlock N q L0 L3 m ≤ ((L3 : ℝ) / L0) ^ 2 * WinBlock N q L0 L3 m := by
  have key : L0 - L3 ≤ L0 / L3 * L3 := by
    have h1 := Nat.div_add_mod' L0 L3
    have h2 := Nat.mod_lt L0 (show L3 > 0 by omega)
    generalize L0 / L3 * L3 = a at h1 ⊢
    generalize L0 % L3 = r at h1 h2
    omega
  have hsub : Ioc (L0 / L3 * L3) L0 ⊆ Ioc (L0 - L3) L0 := by
    intro t ht
    rw [mem_Ioc] at ht ⊢
    exact ⟨lt_of_le_of_lt key ht.1, ht.2⟩
  have hL3' : (L3 : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ L3 := by exact_mod_cast hL3
    linarith
  have hcan : (L3 : ℝ) / L0 * (1 / L3) = 1 / L0 := by
    rw [div_mul_div_comm, mul_one, mul_comm (L0 : ℝ), ← div_div, div_self hL3']
  have hpt : ∀ x : ℤ,
      ((1 / (L0 : ℝ)) * ∑ t ∈ Ioc (L0 / L3 * L3) L0, m (x + (q : ℤ) * t)) ^ 2 ≤
        ((L3 : ℝ) / L0) ^ 2 *
          ((1 / (L3 : ℝ)) * ∑ t ∈ Ioc (L0 - L3) L0, m (x + (q : ℤ) * t)) ^ 2 := by
    intro x
    have ha : 0 ≤ ∑ t ∈ Ioc (L0 / L3 * L3) L0, m (x + (q : ℤ) * t) :=
      sum_nonneg fun _ _ => hm _
    have hab : ∑ t ∈ Ioc (L0 / L3 * L3) L0, m (x + (q : ℤ) * t) ≤
        ∑ t ∈ Ioc (L0 - L3) L0, m (x + (q : ℤ) * t) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hm _
    have he : ((L3 : ℝ) / L0) * ((1 / (L3 : ℝ)) * ∑ t ∈ Ioc (L0 - L3) L0, m (x + (q : ℤ) * t)) =
        (1 / (L0 : ℝ)) * ∑ t ∈ Ioc (L0 - L3) L0, m (x + (q : ℤ) * t) := by
      rw [← mul_assoc, hcan]
    rw [← mul_pow, he]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) ha)
      (mul_le_mul_of_nonneg_left hab (by positivity)) 2
  have hs := sum_le_sum fun x (_ : x ∈ intW N q L0) => hpt x
  rw [← mul_sum] at hs
  have hN : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  rw [EndBlock_eq]
  unfold WinBlock
  calc _ ≤ _ := mul_le_mul_of_nonneg_left hs hN
    _ = _ := by ring

/-- **Node R9.5w (open; an instance of R8's forms condition / `lem:majorant-m4` with box side
`L_3 ≥ (H_*')^{1/2}`)**: the window block of `μ^{(y)}_{u,k}` is bounded, uniformly. -/
def WinBound (K : KappaData) (κ : ℝ) (Cbox : ℕ) (χ : ℝ → ℝ) (d k : ℕ) (η : ℝ)
    (w : ℝ → ℕ) : Prop :=
  ∃ Bw : ℝ, EvU d η w fun X H b r =>
    ∀ y ∈ yWin (Xp (w X) X) \ H4P.HL.D.R15.Ew (w X) X, ∀ u ∈ uWin (Xp (w X) X) (Ns d (w X) H),
    ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ qMax K κ (w X) →
      WinBlock (Ns d (w X) H) q (L0 K κ k (w X) H) (L3 K κ Cbox k (w X) H)
        (fun n => mu χ κ (w X) H b r k y u n) ≤ Bw

/-- The scale facts for `L_3`: eventually `1 ≤ L_3 ≤ L_0` and `L_3 ≤ ε L_0`. -/
def ScaleL3 (K : KappaData) (κ : ℝ) (Cbox k d : ℕ) (η : ℝ) (w : ℝ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → EvU d η w fun X H _b _r =>
    1 ≤ L3 K κ Cbox k (w X) H ∧ L3 K κ Cbox k (w X) H ≤ L0 K κ k (w X) H ∧
      (L3 K κ Cbox k (w X) H : ℝ) ≤ ε * L0 K κ k (w X) H

/-- **`ScaleL3` for `C_box ≥ 2`** (fix of F1), under R15's hypotheses on `w`: `w → ∞` and
`W(X) ≤ log X` for large `X`. With `a_j = (2C_j D_* + k)/κ` (`C_0 = 1`, `C_3 = C_box`),
`v_j = W^{-a_j}(2H')^k`: `R15.inst_facts` (with `e = a_3`) gives `v_3 ≥ 1`, and
`v_3 = δ v_0` with `δ = W^{-(a_3-a_0)} → 0`. -/
theorem scaleL3_of (K : KappaData) (κ : ℝ) (hκ : 0 < κ) (Cbox k d : ℕ) (hC : 2 ≤ Cbox)
    (hk : 1 ≤ k) (hd : 1 ≤ d) (η : ℝ) (hη : 0 < η) (w : ℝ → ℕ)
    (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) :
    ScaleL3 K κ Cbox k d η w := by
  intro ε hε
  have hD : (2 : ℝ) ≤ K.Dstar := by exact_mod_cast K.two_le_Dstar
  have hC' : (2 : ℝ) ≤ Cbox := by exact_mod_cast hC
  set a3 : ℝ := (2 * Cbox * K.Dstar + k) / κ with ha3
  set a0 : ℝ := (2 * K.Dstar + k) / κ with ha0
  have ha3n : 0 ≤ a3 := div_nonneg (by positivity) hκ.le
  have hc : 0 < a3 - a0 := by
    rw [ha3, ha0, div_sub_div_same]
    refine div_pos ?_ hκ
    nlinarith
  have hWtend : Tendsto (fun X => (primorial (w X) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun X => ?_) (tendsto_natCast_atTop_atTop.comp hw)
    show (w X : ℝ) ≤ _
    exact_mod_cast (le_primorial_self (n := w X))
  have hδ : Tendsto (fun X => (primorial (w X) : ℝ) ^ (-(a3 - a0))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc).comp hWtend
  have hm : 0 < min (ε / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
  filter_upwards [hWlog, ev_logs η hη a3, (tendsto_order.1 hδ).2 _ hm] with X hWX hlogs hδX
  obtain ⟨hlog, h2, h3⟩ := hlogs
  intro H b r hv
  rcases hv with ⟨hH1, hH2, -⟩
  obtain ⟨-, -, -, hHp3, hWe, -, -⟩ :=
    inst_facts d hd X η a3 ha3n (w X) H hlog h2 h3 hWX hH1 hH2
  have hW1 : (1 : ℝ) ≤ primorial (w X) := by exact_mod_cast HL2a.primorial_pos (w X)
  have hW0 : (0 : ℝ) < primorial (w X) := by linarith
  have hP : (6 : ℝ) ≤ 2 * (Hp (w X) H : ℝ) := by
    have : (3 : ℝ) ≤ Hp (w X) H := by exact_mod_cast hHp3
    linarith
  -- `v_3 ≥ 1`
  have hPk : 2 * (Hp (w X) H : ℝ) ≤ (2 * (Hp (w X) H : ℝ)) ^ k :=
    le_self_pow₀ (by linarith) (by omega)
  have hpa3 : 0 < (primorial (w X) : ℝ) ^ a3 := Real.rpow_pos_of_pos hW0 _
  have hv3 : (1 : ℝ) ≤ (primorial (w X) : ℝ) ^ (-a3) * (2 * (Hp (w X) H : ℝ)) ^ k := by
    rw [Real.rpow_neg hW0.le]
    calc (1 : ℝ) = ((primorial (w X) : ℝ) ^ a3)⁻¹ * (primorial (w X) : ℝ) ^ a3 :=
          (inv_mul_cancel₀ (ne_of_gt hpa3)).symm
      _ ≤ ((primorial (w X) : ℝ) ^ a3)⁻¹ * (2 * (Hp (w X) H : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left (hWe.trans hPk) (inv_nonneg.2 hpa3.le)
  -- `v_3 = δ v_0`
  have hsplitW : (primorial (w X) : ℝ) ^ (-a3) =
      (primorial (w X) : ℝ) ^ (-(a3 - a0)) * (primorial (w X) : ℝ) ^ (-a0) := by
    rw [← Real.rpow_add hW0]; congr 1; ring
  set δ : ℝ := (primorial (w X) : ℝ) ^ (-(a3 - a0)) with hδdef
  set v0 : ℝ := (primorial (w X) : ℝ) ^ (-a0) * (2 * (Hp (w X) H : ℝ)) ^ k with hv0
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hW0 _
  have hδm : δ < min (ε / 2) (1 / 2) := hδX
  have hδ1 : δ ≤ 1 / 2 := (lt_of_lt_of_le hδm (min_le_right _ _)).le
  have hδε : δ ≤ ε / 2 := (lt_of_lt_of_le hδm (min_le_left _ _)).le
  have hv3e : (primorial (w X) : ℝ) ^ (-a3) * (2 * (Hp (w X) H : ℝ)) ^ k = δ * v0 := by
    rw [hsplitW, hv0]; ring
  have hv0pos : 0 ≤ v0 := by
    rw [hv0]; exact mul_nonneg (Real.rpow_nonneg hW0.le _) (by positivity)
  have hv0_2 : 2 ≤ v0 := by
    rw [hv3e] at hv3
    nlinarith
  have hL3def : L3 K κ Cbox k (w X) H =
      ⌊(primorial (w X) : ℝ) ^ (-a3) * (2 * (Hp (w X) H : ℝ)) ^ k⌋₊ := rfl
  have hL0def : L0 K κ k (w X) H = ⌊v0⌋₊ := rfl
  refine ⟨?_, L3_le_L0 K κ hκ Cbox k (w X) H (by omega), ?_⟩
  · rw [hL3def]
    exact Nat.le_floor (by exact_mod_cast hv3)
  · have hL3le : (L3 K κ Cbox k (w X) H : ℝ) ≤ δ * v0 := by
      rw [hL3def, hv3e]
      exact Nat.floor_le (mul_nonneg hδ0.le hv0pos)
    have hL0ge : v0 - 1 < (L0 K κ k (w X) H : ℝ) := by
      rw [hL0def]
      linarith [Nat.lt_floor_add_one v0]
    have e1 : ε * (v0 - 1) ≤ ε * (L0 K κ k (w X) H : ℝ) :=
      mul_le_mul_of_nonneg_left hL0ge.le hε.le
    have e2 : δ * v0 ≤ ε / 2 * v0 := mul_le_mul_of_nonneg_right hδε hv0pos
    have e3 : 0 ≤ ε * (v0 - 2) := mul_nonneg hε.le (by linarith)
    nlinarith

/-- **Node R9.5b: `RemBound ⇐ ScaleL3 + WinBound + SizeOK`** (F1 fix). -/
theorem remBound_of (K : KappaData) (κ : ℝ) (Cbox : ℕ) (χ : ℝ → ℝ) (d k : ℕ) (η : ℝ)
    (w : ℝ → ℕ) (hsz : SizeOK κ d η w) (hsc : ScaleL3 K κ Cbox k d η w)
    (hWB : WinBound K κ Cbox χ d k η w) : RemBound K κ Cbox χ d k η w := by
  intro ε₄ hε₄
  obtain ⟨Bw, hBw⟩ := hWB
  have hB1 : 0 < max Bw 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ε' : ℝ := min 1 (ε₄ / max Bw 1) with hε'def
  have hε' : 0 < ε' := lt_min one_pos (div_pos hε₄ hB1)
  have hε'1 : ε' ≤ 1 := min_le_left _ _
  have hε'2 : ε' * max Bw 1 ≤ ε₄ := by
    have := min_le_right 1 (ε₄ / max Bw 1)
    rw [← hε'def] at this
    calc ε' * max Bw 1 ≤ ε₄ / max Bw 1 * max Bw 1 := mul_le_mul_of_nonneg_right this hB1.le
      _ = ε₄ := div_mul_cancel₀ _ (ne_of_gt hB1)
  filter_upwards [hsz, hsc ε' hε', hBw] with X hszX hscX hBX
  intro H b r hv y hy u hu q hq1 hq2
  obtain ⟨-, -, hRp, -⟩ := hszX H b r hv
  obtain ⟨hL31, hL30, hL3ε⟩ := hscX H b r hv
  refine ⟨hL31, hL30, ?_⟩
  have hmu : ∀ n, 0 ≤ mu χ κ (w X) H b r k y u n := fun n =>
    le_trans (by norm_num) (muP_ge χ (w X) (Rpar κ (w X) H) hRp (bJ b r k) y (u + n))
  have hwin := EndBlock_le_window (Ns d (w X) H) q (L0 K κ k (w X) H) (L3 K κ Cbox k (w X) H)
    hL31 _ hmu
  have hWB0 := WinBlock_nonneg (Ns d (w X) H) q (L0 K κ k (w X) H) (L3 K κ Cbox k (w X) H)
    (fun n => mu χ κ (w X) H b r k y u n)
  have hWBX := hBX H b r hv y hy u hu q hq1 hq2
  have hL3pos : (1 : ℝ) ≤ L3 K κ Cbox k (w X) H := by exact_mod_cast hL31
  have hL0pos : (0 : ℝ) < L0 K κ k (w X) H := by
    have : (L3 K κ Cbox k (w X) H : ℝ) ≤ L0 K κ k (w X) H := by exact_mod_cast hL30
    linarith
  have hratio : (L3 K κ Cbox k (w X) H : ℝ) / L0 K κ k (w X) H ≤ ε' := by
    rw [div_le_iff₀ hL0pos]; linarith
  have hr0 : (0 : ℝ) ≤ (L3 K κ Cbox k (w X) H : ℝ) / L0 K κ k (w X) H := by positivity
  have hr2 : ((L3 K κ Cbox k (w X) H : ℝ) / L0 K κ k (w X) H) ^ 2 ≤ ε' :=
    calc _ ≤ ε' ^ 2 := pow_le_pow_left₀ hr0 hratio 2
      _ ≤ ε' := by nlinarith
  have hWBm : WinBlock (Ns d (w X) H) q (L0 K κ k (w X) H) (L3 K κ Cbox k (w X) H)
      (fun n => mu χ κ (w X) H b r k y u n) ≤ max Bw 1 := hWBX.trans (le_max_left _ _)
  calc _ ≤ _ := hwin
    _ ≤ ε' * max Bw 1 := mul_le_mul hr2 hWBm hWB0 hε'.le
    _ ≤ ε₄ := hε'2

/-! ## Assembly with the R9 drafts -/

/-- **R15's `TransferT1` from `ModelStepL3`, the end-block nodes, `StripBound`, `R8Dom`**, for
`C_box ≥ 2`, `κ > 0`, `C ≥ 1`, under R15's hypotheses on `w` (`w → ∞`, `W ≤ log X`).
CONDITIONAL on the open nodes `ModelStepL3` (Steps 1–4 at scale `L_3`; uses the requested
Inputs TZ18 Thm 2.6 and 3.5), `WinBound`, `StripBound`, `R8Dom`. -/
theorem transferT1_of_step5 (K : KappaData) (κ : ℝ) (hκ : 0 < κ) (Cbox : ℕ) (hCbox : 2 ≤ Cbox)
    (χ : ℝ → ℝ) (d k : ℕ) (η C : ℝ) (hη : 0 < η) (w : ℝ → ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hkd : k ≤ d) (hC : 1 ≤ C) (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hM3 : ModelStepL3 K κ Cbox χ d k η C w) (hWB : WinBound K κ Cbox χ d k η w)
    (hS : StripBound K κ χ d k η w) (hD : R8Dom χ κ d k η C w) :
    TransferT1 K κ d k η w := by
  have hsz := sizeOK_of κ hκ.le d hd η hη w hWlog
  have hsc := scaleL3_of K κ hκ Cbox k d hCbox hk hd η hη w hw hWlog
  have hR := remBound_of K κ Cbox χ d k η w hsz hsc hWB
  have hM := modelStep_of K κ Cbox χ d k η C w hkd (by linarith) hsz hM3 hR
  have hT := transferLemma_of K κ χ d k η C w hk hkd hC hsz hM hS
  exact transferT1_of K κ χ d k η C w hd hk hT hD hsz

end H4P.HL.E.R9
