import Mathlib
import DigitSums.H4.Q13261.FKKernel
import DigitSums.H4.Q13261.FKFejer
import DigitSums.H4.Q13261.FKSetup
import DigitSums.H4.Q13261.FKPartI
import DigitSums.H4.Q13261.FKPartIMain
import DigitSums.H4.Q13261.FKSub
import DigitSums.H4.Q13261.FKPartII

/-!
# Q13313 / FKFinal: the paper's statements (i) and (ii) for finitely supported measures

Setting: `μ = ∑ᵢ mᵢ δ_{xᵢ}` on the circle `[0,1)`, `mᵢ ≥ 0`, `H, r ≥ 1`.

* `FK.i`   : `I_2(μ;H) ≤ 4 s_2`,  `s_2 = ∑_{k<H} μ([k/H,(k+1)/H))²`.
* `FK.ii`  : with `M = ⌈4√r⌉`, if `8 r M E² ≤ I_2` (E bounds the mass of each arc `[k/H,(k+1)/H)`)
  then `I_{2r} ≥ (2/5) r! (I_2/(8M))^r` and `((1/18) r^{1/4} I_2^{1/2})^{2r} ≤ I_{2r}`,
  i.e. `I_{2r}^{1/(2r)} ≥ (1/18) r^{1/4} I_2^{1/2}`.
-/

namespace Q13313

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma factorial_ge (r : ℕ) : ((r : ℝ) / 3) ^ r ≤ (r.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (x := (r : ℝ)) (Nat.cast_nonneg r) r
  have he : Real.exp (r : ℝ) ≤ 3 ^ r := by
    have : Real.exp (r : ℝ) = (Real.exp 1) ^ r := by rw [← Real.exp_natCast_mul]; simp
    rw [this]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith) r
  have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  rw [div_le_iff₀ hf] at h
  rw [div_pow, div_le_iff₀ (by positivity)]
  have h3 : (3 : ℝ) ^ r * (r.factorial : ℝ) ≥ (r : ℝ) ^ r := by
    calc (r : ℝ) ^ r ≤ Real.exp r * r.factorial := h
      _ ≤ 3 ^ r * r.factorial := mul_le_mul_of_nonneg_right he hf.le
  linarith

/-- **Theorem (ii), paper form.** -/
theorem FK_ii {H : ℕ} [NeZero H] (r : ℕ) (hr : 1 ≤ r) (m x : ι → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1) (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ k, arcMass (arcIdx H x hx) m k ≤ E)
    (hdisp : 8 * (r : ℝ) * (⌈4 * Real.sqrt r⌉₊ : ℕ) * E ^ 2 ≤ Imom H 1 m x) :
    (2 / 5) * (r.factorial : ℝ) * (Imom H 1 m x / (8 * (⌈4 * Real.sqrt r⌉₊ : ℕ))) ^ r ≤ Imom H r m x ∧
    ((1 / 18) * Real.sqrt (Real.sqrt r) * Real.sqrt (Imom H 1 m x)) ^ (2 * r) ≤ Imom H r m x := by
  have hH : 1 ≤ H := Nat.pos_of_ne_zero (NeZero.ne H)
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set s := Real.sqrt r with hs
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hrR
  have hs2 : s ^ 2 = r := Real.sq_sqrt (by linarith)
  set M : ℕ := ⌈4 * s⌉₊ with hMdef
  have hMge : 4 * s ≤ M := Nat.le_ceil _
  have hMlt : (M : ℝ) < 4 * s + 1 := Nat.ceil_lt_add_one (by linarith)
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := by linarith
    exact_mod_cast this
  have : NeZero M := ⟨hMpos.ne'⟩
  have hM16 : (16 : ℝ) * r ≤ (M : ℝ) ^ 2 := by
    rw [← hs2]; nlinarith
  have h1 := partII (H := H) (M := M) r m x hm hx E hE0 hE hM16 hdisp
  refine ⟨h1, ?_⟩
  set I2 := Imom H 1 m x with hI2
  have hI20 : 0 ≤ I2 := Imom_nonneg hH 1 m x
  have hLHS : ((1 / 18) * Real.sqrt s * Real.sqrt I2) ^ (2 * r) = (1 / 18) ^ (2 * r) * s ^ r * I2 ^ r := by
    rw [mul_pow, mul_pow, pow_mul (Real.sqrt s), pow_mul (Real.sqrt I2), Real.sq_sqrt (by linarith),
      Real.sq_sqrt hI20]
  rw [hLHS]
  refine le_trans ?_ h1
  have hM5 : (8 * (M : ℝ)) ≤ 40 * s := by linarith
  have hMpos' : (0 : ℝ) < 8 * M := by positivity
  have hfac := factorial_ge r
  -- key numeric inequality
  have key : (1 / 18 : ℝ) ^ (2 * r) * s ^ r * (8 * M) ^ r ≤ (2 / 5) * (r.factorial : ℝ) := by
    have e1 : (1 / 18 : ℝ) ^ (2 * r) * s ^ r * (8 * M) ^ r ≤ (1 / 18 : ℝ) ^ (2 * r) * s ^ r * (40 * s) ^ r := by
      gcongr
    have e2 : (1 / 18 : ℝ) ^ (2 * r) * s ^ r * (40 * s) ^ r = (40 / 324 * r) ^ r := by
      rw [pow_mul, ← mul_pow, ← mul_pow]
      congr 1
      nlinarith [hs2]
    have e3 : (40 / 324 * (r : ℝ)) ^ r = (10 / 27) ^ r * ((r : ℝ) / 3) ^ r := by
      rw [← mul_pow]; congr 1; ring
    have e4 : (10 / 27 : ℝ) ^ r ≤ 2 / 5 := by
      calc (10 / 27 : ℝ) ^ r ≤ (10 / 27) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hr
        _ ≤ 2 / 5 := by norm_num
    calc _ ≤ (40 / 324 * (r : ℝ)) ^ r := e1.trans (le_of_eq e2)
      _ = (10 / 27) ^ r * ((r : ℝ) / 3) ^ r := e3
      _ ≤ (2 / 5) * (r.factorial : ℝ) := by
          apply mul_le_mul e4 hfac (by positivity) (by norm_num)
  have hdiv : (Imom H 1 m x / (8 * M)) ^ r = I2 ^ r / (8 * M) ^ r := by rw [div_pow]
  rw [hdiv]
  have hpos : (0 : ℝ) < (8 * M) ^ r := by positivity
  calc (1 / 18 : ℝ) ^ (2 * r) * s ^ r * I2 ^ r
      = (I2 ^ r / (8 * M) ^ r) * ((1 / 18 : ℝ) ^ (2 * r) * s ^ r * (8 * M) ^ r) := by
        field_simp
    _ ≤ (I2 ^ r / (8 * M) ^ r) * ((2 / 5) * (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left key (div_nonneg (pow_nonneg hI20 r) hpos.le)
    _ = 2 / 5 * (r.factorial : ℝ) * (I2 ^ r / (8 * M) ^ r) := by ring

end Q13313
