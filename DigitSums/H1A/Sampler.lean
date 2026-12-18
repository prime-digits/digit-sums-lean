import Mathlib
import DigitSums.H1A.Spec
import DigitSums.H1A.InternalSpecs
import DigitSums.H1A.Box

/-!
# Block Sampler Architecture & Reduction of `DigitSums.H1A.InternalSpecs.prop_sampler` (`D40dSampler`)

Formalizes H1 Appendix B (`prop:sampler`, `series/H1/H1.tex` lines 1053–1216)
with zero `sorry`, zero `admit`, and zero `axiom`:
1. **Computable parameter hierarchy (`samplerW`, `samplerK`)**:
   Explicit primitive-recursive parameters `(H₁, K₀, J₀, Γ, R₀, M_merge, F_budget)`
   with `Primrec` → `Computable` proofs (`computable_samplerW`, `computable_samplerK`).
2. **Small-`n` absorption & elementary exponential/harmonic bounds**:
   `vonMangoldt_le_nat_of_lt_two_pow`, `sampler_trivial_bound`, `small_n_absorption`,
   `geom_sum_eC_bound`, and `harmonic_sum_le` (all unconditional).
3. **Finite Fourier inversion, discrete trapezoidal bump & TV conditioning**:
   `eC_orthogonality_nat`, `dftNat_inversion`, `dftNat_discreteBump_bound`,
   and `tv_cond_le_two_tv_joint` (all unconditional).
4. **Abel partial summation, Vaughan's identity & Operand Cauchy–Schwarz**:
   `abel_summation_range`, `vaughan_identity`, and `operand_cauchy_schwarz`
   reducing `k` nuisance factors directly to `DigitSums.H1A.InternalSpecs.cartesianBoxNorm` (unconditional).
5. **Exceptional row counting, greedy component merging & unconditional `W_fn = 1` sampler**:
   `exceptional_row_count`, `greedy_merge_exists`, and `prop_sampler_const_one`
   (proving the entire `W_fn = fun _ => 1` branch of `DigitSums.H1A.InternalSpecs.prop_sampler` unconditionally).
6. **Assembly (`prop_sampler_of_bilinear : BilinearEquidist → DigitSums.H1A.InternalSpecs.prop_sampler`)**:
   Reduces `DigitSums.H1A.InternalSpecs.prop_sampler` cleanly to the large-`n` Vaughan bilinear equidistribution
   estimate `BilinearEquidist` (`W_fn = Λ`), discharging `Computable samplerW`,
   `Computable samplerK`, all small-`n` cases, and the entire `W_fn = 1` branch.
-/

namespace D40dSampler

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs    D40dBox
open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: Computable parameter hierarchy (`samplerW`, `samplerK`) -/

def samplerH1 (D : ℕ) : ℕ := 20 * (D + 1)
def samplerK0 (D : ℕ) : ℕ := 100 * (D + 1) ^ 2
def samplerJ0 (D : ℕ) : ℕ := 400 * (D + 1) ^ 2
def samplerGamma (D : ℕ) : ℕ := 100000 * (D + 1) ^ 3
def samplerR0 (D : ℕ) : ℕ := 42 * D * (D + 1)
def samplerMmerge (D : ℕ) : ℕ := (samplerGamma D + 2) ^ (2 * D + 1)

def samplerFbudget (D mκ : ℕ) : ℕ :=
  max (50 * (mκ + 5))
    (50 * (samplerGamma D + samplerJ0 D + samplerK0 D + 2 * D * samplerH1 D + 20))

/-- Explicit primitive-recursive width denominator `W(pair D mκ)` for `DigitSums.H1A.InternalSpecs.prop_sampler`. -/
def samplerW (p : ℕ) : ℕ :=
  let D := (Nat.unpair p).1
  let mκ := (Nat.unpair p).2
  8 * (D + 1) * samplerMmerge D * samplerFbudget D mκ

/-- Explicit primitive-recursive scale/threshold `K(pair D (pair mκ (pair b₀ S)))`. -/
def samplerK (p : ℕ) : ℕ :=
  let D := (Nat.unpair p).1
  let r1 := (Nat.unpair p).2
  let mκ := (Nat.unpair r1).1
  let r2 := (Nat.unpair r1).2
  let b₀ := (Nat.unpair r2).1
  let S := (Nat.unpair r2).2
  let Wd := samplerW (Nat.pair D mκ) + 1
  let sMax := S + 2 * D + 4
  let n0 := 100 * Wd * (sMax + b₀ + D + 10)
  let cExp := 4 * Wd * (2 ^ sMax) + 4 * b₀ + 4 * sMax + 64
  max (n0 + cExp) 64

/-- `Primrec₂ (· ^ ·)` on `ℕ` (repair: `Primrec.nat_pow` is absent from the current Mathlib). -/
theorem primrec_nat_pow_q : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

lemma primrec_samplerH1 : Primrec samplerH1 := by
  unfold samplerH1
  exact Primrec.nat_mul.comp (Primrec.const 20)
    (Primrec.nat_add.comp Primrec.id (Primrec.const 1))

lemma primrec_samplerK0 : Primrec samplerK0 := by
  unfold samplerK0
  exact Primrec.nat_mul.comp (Primrec.const 100)
    (primrec_nat_pow_q.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) (Primrec.const 2))

lemma primrec_samplerJ0 : Primrec samplerJ0 := by
  unfold samplerJ0
  exact Primrec.nat_mul.comp (Primrec.const 400)
    (primrec_nat_pow_q.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) (Primrec.const 2))

lemma primrec_samplerGamma : Primrec samplerGamma := by
  unfold samplerGamma
  exact Primrec.nat_mul.comp (Primrec.const 100000)
    (primrec_nat_pow_q.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) (Primrec.const 3))

lemma primrec_samplerMmerge : Primrec samplerMmerge := by
  unfold samplerMmerge
  exact primrec_nat_pow_q.comp
    (Primrec.nat_add.comp primrec_samplerGamma (Primrec.const 2))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1))

lemma primrec_nat_max {α : Type*} [Primcodable α] {f g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => max (f a) (g a)) := by
  have heq : (fun a => max (f a) (g a)) = (fun a => f a + (g a - f a)) := by
    funext a; omega
  rw [heq]
  exact Primrec.nat_add.comp hf (Primrec.nat_sub.comp hg hf)

lemma primrec_samplerW : Primrec samplerW := by
  unfold samplerW samplerFbudget
  have hD : Primrec (fun p : ℕ => (Nat.unpair p).1) := Primrec.fst.comp Primrec.unpair
  have hm : Primrec (fun p : ℕ => (Nat.unpair p).2) := Primrec.snd.comp Primrec.unpair
  have hM : Primrec (fun p : ℕ => samplerMmerge (Nat.unpair p).1) :=
    primrec_samplerMmerge.comp hD
  have hA : Primrec (fun p : ℕ => 50 * ((Nat.unpair p).2 + 5)) :=
    Primrec.nat_mul.comp (Primrec.const 50) (Primrec.nat_add.comp hm (Primrec.const 5))
  have hB : Primrec (fun p : ℕ =>
      50 * (samplerGamma (Nat.unpair p).1 + samplerJ0 (Nat.unpair p).1 +
        samplerK0 (Nat.unpair p).1 + 2 * (Nat.unpair p).1 * samplerH1 (Nat.unpair p).1 + 20)) := by
    refine Primrec.nat_mul.comp (Primrec.const 50) ?_
    refine Primrec.nat_add.comp ?_ (Primrec.const 20)
    refine Primrec.nat_add.comp ?_ ?_
    · refine Primrec.nat_add.comp ?_ (primrec_samplerK0.comp hD)
      exact Primrec.nat_add.comp (primrec_samplerGamma.comp hD) (primrec_samplerJ0.comp hD)
    · exact Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 2) hD)
        (primrec_samplerH1.comp hD)
  have hF := primrec_nat_max hA hB
  exact Primrec.nat_mul.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 8) (Primrec.nat_add.comp hD (Primrec.const 1)))
      hM)
    hF

lemma computable_samplerW : Computable samplerW := primrec_samplerW.to_comp

lemma primrec_samplerK : Primrec samplerK := by
  unfold samplerK
  have hD : Primrec (fun p : ℕ => (Nat.unpair p).1) := Primrec.fst.comp Primrec.unpair
  have hr1 : Primrec (fun p : ℕ => (Nat.unpair p).2) := Primrec.snd.comp Primrec.unpair
  have hm : Primrec (fun p : ℕ => (Nat.unpair (Nat.unpair p).2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp hr1)
  have hr2 : Primrec (fun p : ℕ => (Nat.unpair (Nat.unpair p).2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp hr1)
  have hb₀ : Primrec (fun p : ℕ => (Nat.unpair (Nat.unpair (Nat.unpair p).2).2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp hr2)
  have hS : Primrec (fun p : ℕ => (Nat.unpair (Nat.unpair (Nat.unpair p).2).2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp hr2)
  have hWd : Primrec (fun p : ℕ => samplerW (Nat.pair (Nat.unpair p).1
      (Nat.unpair (Nat.unpair p).2).1) + 1) :=
    Primrec.nat_add.comp (primrec_samplerW.comp (Primrec.pair hD hm)) (Primrec.const 1)
  have hsMax : Primrec (fun p : ℕ => (Nat.unpair (Nat.unpair (Nat.unpair p).2).2).2 +
      2 * (Nat.unpair p).1 + 4) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp hS (Primrec.nat_mul.comp (Primrec.const 2) hD))
      (Primrec.const 4)
  have hn0 : Primrec (fun p : ℕ => 100 * (samplerW (Nat.pair (Nat.unpair p).1
      (Nat.unpair (Nat.unpair p).2).1) + 1) *
      (((Nat.unpair (Nat.unpair (Nat.unpair p).2).2).2 + 2 * (Nat.unpair p).1 + 4) +
        (Nat.unpair (Nat.unpair (Nat.unpair p).2).2).1 + (Nat.unpair p).1 + 10)) :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 100) hWd)
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_add.comp hsMax hb₀) hD)
        (Primrec.const 10))
  have hcExp : Primrec (fun p : ℕ => 4 * (samplerW (Nat.pair (Nat.unpair p).1
      (Nat.unpair (Nat.unpair p).2).1) + 1) *
      2 ^ ((Nat.unpair (Nat.unpair (Nat.unpair p).2).2).2 + 2 * (Nat.unpair p).1 + 4) +
      4 * (Nat.unpair (Nat.unpair (Nat.unpair p).2).2).1 +
      4 * ((Nat.unpair (Nat.unpair (Nat.unpair p).2).2).2 + 2 * (Nat.unpair p).1 + 4) + 64) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hWd)
            (primrec_nat_pow_q.comp (Primrec.const 2) hsMax))
          (Primrec.nat_mul.comp (Primrec.const 4) hb₀))
        (Primrec.nat_mul.comp (Primrec.const 4) hsMax))
      (Primrec.const 64)
  exact primrec_nat_max (Primrec.nat_add.comp hn0 hcExp) (Primrec.const 64)

lemma computable_samplerK : Computable samplerK := primrec_samplerK.to_comp

lemma samplerW_pos (p : ℕ) : 0 < samplerW p := by
  unfold samplerW samplerMmerge samplerFbudget samplerGamma
  have h1 : 0 < 8 * ((Nat.unpair p).1 + 1) := by omega
  have h2 : 0 < (100000 * ((Nat.unpair p).1 + 1) ^ 3 + 2) ^ (2 * (Nat.unpair p).1 + 1) := by
    positivity
  have h3 : 0 < max (50 * ((Nat.unpair p).2 + 5))
      (50 * (100000 * ((Nat.unpair p).1 + 1) ^ 3 + samplerJ0 (Nat.unpair p).1 +
        samplerK0 (Nat.unpair p).1 + 2 * (Nat.unpair p).1 * samplerH1 (Nat.unpair p).1 + 20)) := by
    exact lt_of_lt_of_le (by omega : 0 < 50 * ((Nat.unpair p).2 + 5)) (le_max_left _ _)
  exact Nat.mul_pos (Nat.mul_pos h1 h2) h3

/-! ## Section 2: Small-`n` absorption & elementary exponential/harmonic bounds -/

lemma vonMangoldt_le_nat_of_lt_two_pow {n m : ℕ} (hn : 1 ≤ n) (hm : m < 2 ^ n) :
    ArithmeticFunction.vonMangoldt m ≤ (n : ℝ) := by
  have hle_log : ArithmeticFunction.vonMangoldt m ≤ Real.log (m : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast le_of_lt hm
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    calc ArithmeticFunction.vonMangoldt m
        ≤ Real.log (m : ℝ) := hle_log
      _ ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log hm_pos hm_le
      _ = (n : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le (by positivity)
      _ = (n : ℝ) := mul_one _

lemma sampler_trivial_bound {n L U : ℕ} (hn : 1 ≤ n)
    (E : ℕ → ℂ) (M₀ : ℝ) (hM₀ : 0 ≤ M₀)
    (hE : ∀ m ∈ range (2 ^ n), m % 2 = 1 → ‖E m‖ ≤ M₀)
    (W_fn : ℕ → ℝ) (hW : W_fn = ArithmeticFunction.vonMangoldt ∨ W_fn = fun _ => (1 : ℝ)) :
    ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
        ((W_fn m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n‖ ≤ (n : ℝ) * M₀ := by
  rw [norm_div, norm_pow, Complex.norm_ofNat]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ h2n_pos]
  calc ‖∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((W_fn m : ℝ) : ℂ) * E m‖
      ≤ ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ‖((W_fn m : ℝ) : ℂ) * E m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((n : ℝ) * M₀) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' := Finset.mem_filter.mp hm
        have hm_lt : m < 2 ^ n := Finset.mem_range.mp hm'.1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hW_abs : |W_fn m| ≤ (n : ℝ) := by
          rcases hW with rfl | rfl
          · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact vonMangoldt_le_nat_of_lt_two_pow hn hm_lt
          · simp; exact_mod_cast hn
        exact mul_le_mul hW_abs (hE m hm'.1 hm'.2.2.2) (norm_nonneg _) (by positivity)
    _ = (((range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1)).card : ℝ) *
          ((n : ℝ) * M₀) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((range (2 ^ n)).card : ℝ) * ((n : ℝ) * M₀) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    _ = (n : ℝ) * M₀ * (2 : ℝ) ^ n := by
        rw [Finset.card_range]; push_cast; ring

lemma small_n_absorption {n : ℕ} {M_const M M₀ u : ℝ}
    (hn : 1 ≤ n) (hM_ge_n : (n : ℝ) ≤ M_const) (hM_ge4 : 4 ≤ M_const)
    (hM₀ : 0 ≤ M₀) (hM : 0 ≤ M) (hu : 0 ≤ u) :
    (n : ℝ) * M₀ ≤
      M_const * (n : ℝ) ^ M_const *
        (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const)) := by
  have hM_pos : 0 < M_const := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow_ge : (n : ℝ) ≤ (n : ℝ) ^ M_const := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ M_const := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have hexp_ge : (-1 : ℝ) ≤ -(n : ℝ) / M_const := by
    rw [le_div_iff₀ hM_pos]; linarith
  have h2pow_ge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / M_const) := by
    calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) / M_const) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
  have hinner : M₀ / 2 ≤ M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const) := by
    have h1 : 0 ≤ M * Real.sqrt u := mul_nonneg hM (Real.sqrt_nonneg u)
    have h2 : M₀ * (1 / 2 : ℝ) ≤ (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const) :=
      mul_le_mul (by linarith) h2pow_ge (by norm_num) (by linarith)
    linarith
  have hfront : 2 * (n : ℝ) ≤ M_const * (n : ℝ) ^ M_const := by nlinarith
  calc (n : ℝ) * M₀ = (2 * (n : ℝ)) * (M₀ / 2) := by ring
    _ ≤ (M_const * (n : ℝ) ^ M_const) *
          (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const)) :=
      mul_le_mul hfront hinner (by positivity) (by positivity)

lemma eC_zero : eC 0 = 1 := by simp [eC]

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma eC_neg (x : ℝ) : eC (-x) = starRingEnd ℂ (eC x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma eC_norm (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eC_int (k : ℤ) : eC (k : ℝ) = 1 := by
  unfold eC
  have h : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma distInt_nonneg (y : ℝ) : 0 ≤ distInt y := abs_nonneg _

lemma distInt_le_half (y : ℝ) : distInt y ≤ 1 / 2 := abs_sub_round y

lemma norm_one_sub_eC_eq (θ : ℝ) :
    ‖(1 : ℂ) - eC θ‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have hhalf : (1 : ℂ) - eC θ =
      eC (θ / 2) * (eC (-(θ / 2)) - eC (θ / 2)) := by
    rw [mul_sub, ← eC_add, ← eC_add]
    have h1 : θ / 2 + -(θ / 2) = 0 := by ring
    have h2 : θ / 2 + θ / 2 = θ := by ring
    rw [h1, h2, eC_zero]
  rw [hhalf, norm_mul, eC_norm, one_mul]
  have hsin : eC (-(θ / 2)) - eC (θ / 2) =
      (-2 : ℂ) * Complex.I * ((Real.sin (Real.pi * θ) : ℝ) : ℂ) := by
    unfold eC
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : 2 * Real.pi * Complex.I * ((-(θ / 2) : ℝ) : ℂ) =
        -((Real.pi * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : 2 * Real.pi * Complex.I * (((θ / 2) : ℝ) : ℂ) =
        ((Real.pi * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, h2]
    push_cast
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    simp only [Complex.I_sq]; ring
  have h2 : ‖(-2 : ℂ)‖ = 2 := by simp
  rw [hsin, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, h2, mul_one]

lemma abs_sin_pi_ge_two_distInt (θ : ℝ) :
    2 * distInt θ ≤ |Real.sin (Real.pi * θ)| := by
  set k : ℤ := round θ
  set t : ℝ := θ - (k : ℝ)
  have ht : |t| ≤ 1 / 2 := abs_sub_round θ
  have hsin_eq : |Real.sin (Real.pi * θ)| = |Real.sin (Real.pi * t)| := by
    have hθ : Real.pi * θ = Real.pi * t + (k : ℝ) * Real.pi := by dsimp only [t]; ring
    rw [hθ, Real.sin_add_int_mul_pi, abs_mul]
    simp [abs_neg_one_zpow]
  rw [hsin_eq]
  have hsin_abs : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, abs_of_nonneg ht0])
    · rw [abs_of_nonpos ht0]
      have hneg : Real.sin (Real.pi * (-t)) = -Real.sin (Real.pi * t) := by
        rw [mul_neg, Real.sin_neg]
      have hnn : 0 ≤ Real.sin (Real.pi * (-t)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos, abs_of_nonpos ht0])
      rw [hneg] at hnn
      rw [mul_neg, Real.sin_neg]
      rw [abs_of_nonpos (by linarith)]
  rw [hsin_abs]
  have hlin : (2 / Real.pi) * (Real.pi * |t|) ≤ Real.sin (Real.pi * |t|) :=
    Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hsimp : (2 / Real.pi) * (Real.pi * |t|) = 2 * |t| := by field_simp [hpi]
  rw [hsimp] at hlin
  simpa [distInt, t, k] using hlin

lemma norm_one_sub_eC_ge (θ : ℝ) : 4 * distInt θ ≤ ‖(1 : ℂ) - eC θ‖ := by
  rw [norm_one_sub_eC_eq]
  linarith [abs_sin_pi_ge_two_distInt θ]

lemma geom_sum_eC_bound (L : ℕ) (θ : ℝ) :
    ‖∑ k ∈ range L, eC ((k : ℝ) * θ)‖ ≤ (L : ℝ) ∧
    (distInt θ ≠ 0 → ‖∑ k ∈ range L, eC ((k : ℝ) * θ)‖ ≤ 1 / (2 * distInt θ)) := by
  constructor
  · calc ‖∑ k ∈ range L, eC ((k : ℝ) * θ)‖
        ≤ ∑ k ∈ range L, ‖eC ((k : ℝ) * θ)‖ := norm_sum_le _ _
      _ = ∑ _k ∈ range L, (1 : ℝ) := Finset.sum_congr rfl fun k _ => eC_norm _
      _ = (L : ℝ) := by simp
  · intro hne
    have hd_pos : 0 < distInt θ := lt_of_le_of_ne (distInt_nonneg θ) (Ne.symm hne)
    have hden_ge : 4 * distInt θ ≤ ‖(1 : ℂ) - eC θ‖ := norm_one_sub_eC_ge θ
    have hden_pos : 0 < ‖(1 : ℂ) - eC θ‖ := by linarith
    have htele : ((1 : ℂ) - eC θ) * (∑ k ∈ range L, eC ((k : ℝ) * θ)) =
        1 - eC ((L : ℝ) * θ) := by
      rw [Finset.mul_sum]
      have hterm : ∀ k : ℕ, ((1 : ℂ) - eC θ) * eC ((k : ℝ) * θ) =
          eC ((k : ℝ) * θ) - eC (((k + 1 : ℕ) : ℝ) * θ) := by
        intro k
        rw [sub_mul, one_mul, ← eC_add]
        congr 2; push_cast; ring
      simp_rw [hterm]
      induction L with
      | zero => simp [eC_zero]
      | succ L ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    have hnorm_le2 : ‖((1 : ℂ) - eC θ) * (∑ k ∈ range L, eC ((k : ℝ) * θ))‖ ≤ 2 := by
      rw [htele]
      calc ‖(1 : ℂ) - eC ((L : ℝ) * θ)‖
          ≤ ‖(1 : ℂ)‖ + ‖eC ((L : ℝ) * θ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, eC_norm]; norm_num
    rw [norm_mul] at hnorm_le2
    calc ‖∑ k ∈ range L, eC ((k : ℝ) * θ)‖
        ≤ 2 / ‖(1 : ℂ) - eC θ‖ := (le_div_iff₀' hden_pos).mpr hnorm_le2
      _ ≤ 2 / (4 * distInt θ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
      _ = 1 / (2 * distInt θ) := by ring

lemma harmonic_sum_le (m : ℕ) :
    ∑ k ∈ range m, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log ((m : ℝ) + 1) := by
  have haux : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ range n, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        rw [Finset.sum_range_succ]
        have hih := ih hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hstep : (1 : ℝ) / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
          rw [← Real.log_div (ne_of_gt hn1_pos) (ne_of_gt hn_pos)]
          have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn1_pos hn_pos)
          have h2 : (1 : ℝ) - (((n : ℝ) + 1) / (n : ℝ))⁻¹ = 1 / ((n : ℝ) + 1) := by
            rw [inv_div]
            field_simp [ne_of_gt hn1_pos]
            ring
          linarith
        push_cast
        linarith
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hlog_le : Real.log (m : ℝ) ≤ Real.log ((m : ℝ) + 1) :=
      Real.log_le_log hm_pos (by linarith)
    linarith [haux m hm1]

/-! ## Section 3: Finite Fourier inversion, discrete trapezoidal bump & TV conditioning -/

lemma eC_orthogonality_nat {Q : ℕ} (hQ : 0 < Q) (h : ℕ) (hh : h < Q) :
    ∑ x ∈ range Q, eC (((x : ℝ) * (h : ℝ)) / (Q : ℝ)) =
      if h = 0 then (Q : ℂ) else 0 := by
  by_cases hh0 : h = 0
  · subst hh0
    simp [eC_zero]
  · rw [if_neg hh0]
    set θ : ℝ := (h : ℝ) / (Q : ℝ)
    have hθ_ne : eC θ ≠ 1 := by
      intro heq
      have hnorm := norm_one_sub_eC_ge θ
      rw [heq, sub_self, norm_zero] at hnorm
      have hd0 : distInt θ = 0 := le_antisymm (by linarith) (distInt_nonneg θ)
      have hround : θ = (round θ : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp hd0)
      have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
      have hθ_pos : 0 < θ := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hh0) hQ_pos
      have hθ_lt1 : θ < 1 := (div_lt_one hQ_pos).mpr (by exact_mod_cast hh)
      have hr_gt0 : (0 : ℤ) < round θ := by
        have : (0 : ℝ) < (round θ : ℝ) := by linarith
        exact_mod_cast this
      have hr_lt1 : round θ < 1 := by
        have : (round θ : ℝ) < 1 := by linarith
        exact_mod_cast this
      omega
    have htele : ((1 : ℂ) - eC θ) *
        ∑ x ∈ range Q, eC (((x : ℝ) * (h : ℝ)) / (Q : ℝ)) = 0 := by
      have hrew : ∀ x : ℕ, eC (((x : ℝ) * (h : ℝ)) / (Q : ℝ)) = eC ((x : ℝ) * θ) := by
        intro x; congr 1; dsimp only [θ]; ring
      simp_rw [hrew, Finset.mul_sum]
      have hterm : ∀ x : ℕ, ((1 : ℂ) - eC θ) * eC ((x : ℝ) * θ) =
          eC ((x : ℝ) * θ) - eC (((x + 1 : ℕ) : ℝ) * θ) := by
        intro x
        rw [sub_mul, one_mul, ← eC_add]
        congr 2; push_cast; ring
      simp_rw [hterm]
      have hsum : ∀ N : ℕ, ∑ x ∈ range N, (eC ((x : ℝ) * θ) - eC (((x + 1 : ℕ) : ℝ) * θ)) =
          1 - eC ((N : ℝ) * θ) := by
        intro N
        induction N with
        | zero => simp [eC_zero]
        | succ N ih => rw [Finset.sum_range_succ, ih]; ring
      rw [hsum Q]
      have hQ_ne : (Q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hQ
      have hQθ : (Q : ℝ) * θ = ((h : ℤ) : ℝ) := by dsimp only [θ]; field_simp [hQ_ne]; norm_cast
      rw [hQθ, eC_int, sub_self]
    have h1sub : (1 : ℂ) - eC θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ_ne)
    exact (mul_eq_zero.mp htele).resolve_left h1sub

/-- Discrete Fourier transform on `range Q`. -/
def dftNat (Q : ℕ) (f : ℕ → ℂ) (h : ℕ) : ℂ :=
  (∑ x ∈ range Q, f x * eC (-((x : ℝ) * (h : ℝ)) / (Q : ℝ))) / (Q : ℂ)

/-- Exact finite Fourier inversion on `range Q`. -/
lemma dftNat_inversion {Q : ℕ} (hQ : 0 < Q) (f : ℕ → ℂ) {x : ℕ} (hx : x < Q) :
    ∑ h ∈ range Q, dftNat Q f h * eC (((x : ℝ) * (h : ℝ)) / (Q : ℝ)) = f x := by
  unfold dftNat
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y ∈ range Q,
      ∑ h ∈ range Q, f y * eC (-((y : ℝ) * (h : ℝ)) / (Q : ℝ)) *
          eC (((x : ℝ) * (h : ℝ)) / (Q : ℝ)) =
        if y = x then f x * (Q : ℂ) else 0 := by
    intro y hy
    have hy_lt : y < Q := Finset.mem_range.mp hy
    have hrew : ∀ h : ℕ,
        f y * eC (-((y : ℝ) * (h : ℝ)) / (Q : ℝ)) * eC (((x : ℝ) * (h : ℝ)) / (Q : ℝ)) =
        f y * eC (((h : ℝ) * (((x + Q - y) % Q : ℕ) : ℝ)) / (Q : ℝ)) := by
      intro h
      rw [mul_assoc, ← eC_add]
      congr 1
      have hdiv_mod := Nat.div_add_mod (x + Q - y) Q
      have hdiff : -((y : ℝ) * (h : ℝ)) / (Q : ℝ) + ((x : ℝ) * (h : ℝ)) / (Q : ℝ) =
          ((h : ℝ) * (((x + Q - y) % Q : ℕ) : ℝ)) / (Q : ℝ) +
          ((((h * ((x + Q - y) / Q) : ℕ) : ℤ) - (h : ℤ)) : ℝ) := by
        have hQ_ne : (Q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hQ
        have hxy : (x : ℝ) + (Q : ℝ) - (y : ℝ) =
            (Q : ℝ) * (((x + Q - y) / Q : ℕ) : ℝ) + (((x + Q - y) % Q : ℕ) : ℝ) := by
          have : (x + Q - y : ℕ) = Q * ((x + Q - y) / Q) + (x + Q - y) % Q := hdiv_mod.symm
          have hcast : ((x + Q - y : ℕ) : ℝ) = (x : ℝ) + (Q : ℝ) - (y : ℝ) := by
            have hle : y ≤ x + Q := by omega
            rw [Nat.cast_sub hle, Nat.cast_add]
          have h' : ((x + Q - y : ℕ) : ℝ) =
              (Q : ℝ) * (((x + Q - y) / Q : ℕ) : ℝ) + (((x + Q - y) % Q : ℕ) : ℝ) := by
            exact_mod_cast this
          rw [← hcast]; exact h'
        have key : -((y : ℝ) * (h : ℝ)) / (Q : ℝ) + ((x : ℝ) * (h : ℝ)) / (Q : ℝ) =
            (h : ℝ) * ((x : ℝ) + (Q : ℝ) - (y : ℝ)) / (Q : ℝ) - (h : ℝ) := by
          field_simp; ring
        have key2 : (h : ℝ) * ((x : ℝ) + (Q : ℝ) - (y : ℝ)) / (Q : ℝ) - (h : ℝ) =
            (h : ℝ) * (((x + Q - y) % Q : ℕ) : ℝ) / (Q : ℝ) +
              ((h : ℝ) * (((x + Q - y) / Q : ℕ) : ℝ) - (h : ℝ)) := by
          rw [hxy]; field_simp; ring
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
        linarith [key, key2]
      rw [hdiff, eC_add, ← Int.cast_sub, eC_int, mul_one]
    simp_rw [hrew, ← Finset.mul_sum]
    have hmod_lt : (x + Q - y) % Q < Q := Nat.mod_lt _ hQ
    rw [eC_orthogonality_nat hQ _ hmod_lt]
    by_cases hyx : y = x
    · subst hyx
      have hmod0 : (y + Q - y) % Q = 0 := by simp
      rw [if_pos hmod0, if_pos rfl]
    · have hmod_ne : (x + Q - y) % Q ≠ 0 := by
        intro h0
        have hdvd : Q ∣ x + Q - y := Nat.dvd_of_mod_eq_zero h0
        obtain ⟨k, hk⟩ := hdvd
        have : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
        rcases this with rfl | rfl | hk2
        · omega
        · omega
        · have := Nat.mul_le_mul_left Q hk2; omega
      rw [if_neg hmod_ne, if_neg hyx, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (range Q) x,
    if_pos (Finset.mem_range.mpr hx)]
  have hQ_ne : (Q : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hQ
  exact mul_div_cancel_right₀ (f x) hQ_ne

/-- Discrete trapezoidal bump on `range Q`: convolution of `1_{[a, a+L) mod Q}` with
`(1/Δ) 1_{[0, Δ)}`. -/
def discreteBump (Q a L Δ x : ℕ) : ℝ :=
  (∑ d ∈ range Δ, if (x + Q - (a + d) % Q) % Q < L then (1 : ℝ) else 0) / (Δ : ℝ)

lemma discreteBump_nonneg (Q a L Δ x : ℕ) : 0 ≤ discreteBump Q a L Δ x := by
  unfold discreteBump
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma discreteBump_le_one {Q a L Δ x : ℕ} (hΔ : 0 < Δ) : discreteBump Q a L Δ x ≤ 1 := by
  unfold discreteBump
  rw [div_le_one (by exact_mod_cast hΔ)]
  calc ∑ d ∈ range Δ, (if (x + Q - (a + d) % Q) % Q < L then (1 : ℝ) else 0)
      ≤ ∑ _d ∈ range Δ, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
    _ = (Δ : ℝ) := by simp

/-- Fourier coefficient bound for `discreteBump`:
`‖dftNat Q (fun x => (discreteBump Q a L Δ x : ℂ)) h‖ ≤ min (L / Q) (min (1 / (2 * Q * d)) (1 / (4 * Q * Δ * d^2)))`
where `d = distInt (h / Q)`. -/
lemma dftNat_discreteBump_bound {Q a L Δ h : ℕ} (hQ : 0 < Q) (hL : L ≤ Q) (hΔ : 0 < Δ)
    (hh : h < Q) :
    let d := distInt ((h : ℝ) / (Q : ℝ))
    ‖dftNat Q (fun x => (discreteBump Q a L Δ x : ℂ)) h‖ ≤ (L : ℝ) / (Q : ℝ) ∧
    (d ≠ 0 →
      ‖dftNat Q (fun x => (discreteBump Q a L Δ x : ℂ)) h‖ ≤ 1 / (2 * (Q : ℝ) * d) ∧
      ‖dftNat Q (fun x => (discreteBump Q a L Δ x : ℂ)) h‖ ≤
        1 / (4 * (Q : ℝ) * (Δ : ℝ) * d ^ 2)) := by
  intro d
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hfac : dftNat Q (fun x => (discreteBump Q a L Δ x : ℂ)) h =
      eC (-((a : ℝ) * (h : ℝ)) / (Q : ℝ)) *
      ((∑ u ∈ range L, eC ((u : ℝ) * (-(h : ℝ) / (Q : ℝ)))) *
       (∑ k ∈ range Δ, eC ((k : ℝ) * (-(h : ℝ) / (Q : ℝ))))) / ((Q : ℂ) * (Δ : ℂ)) := by
    unfold dftNat discreteBump
    push_cast
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, div_div, Finset.sum_mul]
    congr 1
    on_goal 2 => first | ring1 | skip
    rw [Finset.sum_comm]
    have hinner : ∀ k ∈ range Δ,
        ∑ x ∈ range Q,
          (if (x + Q - (a + k) % Q) % Q < L then (1 : ℂ) else 0) *
            eC (-((x : ℝ) * (h : ℝ)) / (Q : ℝ)) =
        eC (-((a : ℝ) * (h : ℝ)) / (Q : ℝ)) * eC ((k : ℝ) * (-(h : ℝ) / (Q : ℝ))) *
          ∑ u ∈ range L, eC ((u : ℝ) * (-(h : ℝ) / (Q : ℝ))) := by
      intro k _
      rw [Finset.mul_sum]
      have hfilt : ∑ x ∈ range Q,
            (if (x + Q - (a + k) % Q) % Q < L then (1 : ℂ) else 0) *
              eC (-((x : ℝ) * (h : ℝ)) / (Q : ℝ)) =
          ∑ x ∈ (range Q).filter (fun x => (x + Q - (a + k) % Q) % Q < L),
            eC (-((x : ℝ) * (h : ℝ)) / (Q : ℝ)) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun u _ => (a + k + u) % Q) ?_ ?_ ?_ ?_
      · intro u hu
        have hu_lt : u < L := Finset.mem_range.mp hu
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ hQ, ?_⟩
        have hmod : ((a + k + u) % Q + Q - (a + k) % Q) % Q = u := by
          have h1 : (a + k + u) % Q = ((a + k) % Q + u) % Q := by
            exact (Nat.mod_add_mod _ _ _).symm
          rw [h1]
          have hlt1 := Nat.mod_lt (a + k) hQ
          have huQ : u < Q := lt_of_lt_of_le hu_lt hL
          by_cases hsum : (a + k) % Q + u < Q
          · rw [Nat.mod_eq_of_lt hsum,
              show (a + k) % Q + u + Q - (a + k) % Q = u + Q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt huQ]
          · have e1 : ((a + k) % Q + u) % Q = (a + k) % Q + u - Q := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [e1, show (a + k) % Q + u - Q + Q - (a + k) % Q = u by omega, Nat.mod_eq_of_lt huQ]
        rw [hmod]; exact hu_lt
      · intro u₁ hu₁ u₂ hu₂ heq
        have hu1_lt : u₁ < Q := lt_of_lt_of_le (Finset.mem_range.mp hu₁) hL
        have hu2_lt : u₂ < Q := lt_of_lt_of_le (Finset.mem_range.mp hu₂) hL
        have h1 : ((a + k + u₁) % Q + Q - (a + k) % Q) % Q =
            ((a + k + u₂) % Q + Q - (a + k) % Q) % Q := by rw [heq]
        have hsimp : ∀ u < Q, ((a + k + u) % Q + Q - (a + k) % Q) % Q = u := by
          intro u huQ
          have h1' : (a + k + u) % Q = ((a + k) % Q + u) % Q := by
            exact (Nat.mod_add_mod _ _ _).symm
          rw [h1']
          have hlt1 := Nat.mod_lt (a + k) hQ
          by_cases hsum : (a + k) % Q + u < Q
          · rw [Nat.mod_eq_of_lt hsum,
              show (a + k) % Q + u + Q - (a + k) % Q = u + Q by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt huQ]
          · have e1 : ((a + k) % Q + u) % Q = (a + k) % Q + u - Q := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [e1, show (a + k) % Q + u - Q + Q - (a + k) % Q = u by omega, Nat.mod_eq_of_lt huQ]
        rw [hsimp u₁ hu1_lt, hsimp u₂ hu2_lt] at h1
        exact h1
      · intro x hx
        have hx' := Finset.mem_filter.mp hx
        have hxQ : x < Q := Finset.mem_range.mp hx'.1
        refine ⟨(x + Q - (a + k) % Q) % Q, Finset.mem_range.mpr hx'.2, ?_⟩
        have hlt1 := Nat.mod_lt (a + k) hQ
        have h2 : ((a + k) % Q + (x + Q - (a + k) % Q)) % Q = x := by
          rw [show (a + k) % Q + (x + Q - (a + k) % Q) = x + Q by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hxQ]
        show (a + k + (x + Q - (a + k) % Q) % Q) % Q = x
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod]; exact h2
      · intro u _
        rw [← eC_add, ← eC_add]
        have hdiv := Nat.div_add_mod (a + k + u) Q
        have hQ_ne : (Q : ℝ) ≠ 0 := ne_of_gt hQ_pos
        have hdiff :
            -((a : ℝ) * (h : ℝ)) / (Q : ℝ) + (k : ℝ) * (-(h : ℝ) / (Q : ℝ)) +
              (u : ℝ) * (-(h : ℝ) / (Q : ℝ)) =
            -((((a + k + u) % Q : ℕ) : ℝ) * (h : ℝ)) / (Q : ℝ) +
              ((-(h * ((a + k + u) / Q) : ℤ)) : ℝ) := by
          have hcast : ((a + k + u : ℕ) : ℝ) =
              (Q : ℝ) * (((a + k + u) / Q : ℕ) : ℝ) + (((a + k + u) % Q : ℕ) : ℝ) := by
            exact_mod_cast hdiv.symm.trans (by ring)
          have key : -((a : ℝ) * (h : ℝ)) / (Q : ℝ) + (k : ℝ) * (-(h : ℝ) / (Q : ℝ)) +
              (u : ℝ) * (-(h : ℝ) / (Q : ℝ)) = -((h : ℝ) * ((a + k + u : ℕ) : ℝ)) / (Q : ℝ) := by
            push_cast; field_simp; ring
          have key2 : -((h : ℝ) * ((a + k + u : ℕ) : ℝ)) / (Q : ℝ) =
              -((((a + k + u) % Q : ℕ) : ℝ) * (h : ℝ)) / (Q : ℝ) -
                (h : ℝ) * (((a + k + u) / Q : ℕ) : ℝ) := by
            rw [hcast]; field_simp; ring
          have hz : (((a + k + u) / Q : ℕ) : ℤ) = ((a : ℤ) + k + u) / (Q : ℤ) := by
            first | (push_cast; done) | (push_cast; rfl) | norm_cast
          rw [← hz]
          simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast]
          linarith [key, key2]
        rw [hdiff, eC_add, ← Int.cast_neg, eC_int, mul_one]
    first
      | rw [Finset.sum_congr rfl hinner]
      | (simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
         rw [Finset.sum_congr rfl hinner])
      | (simp only [apply_ite (Nat.cast : ℕ → ℂ), Nat.cast_one, Nat.cast_zero]
         rw [Finset.sum_congr rfl hinner])
    simp only [Finset.mul_sum, Finset.sum_mul]
    first
      | exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      | (rw [Finset.sum_comm]
         exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [hfac, norm_div, norm_mul, norm_mul, norm_mul, eC_norm, one_mul,
    Complex.norm_natCast, Complex.norm_natCast]
  have hgL := geom_sum_eC_bound L (-(h : ℝ) / (Q : ℝ))
  have hgΔ := geom_sum_eC_bound Δ (-(h : ℝ) / (Q : ℝ))
  have hd_neg : distInt (-(h : ℝ) / (Q : ℝ)) = d := by
    dsimp only [d, distInt]
    have hround_neg : ∀ y : ℝ, |(-y) - (round (-y) : ℝ)| = |y - (round y : ℝ)| := by
      intro y
      have h1 : ∀ k : ℤ, |y - (round y : ℝ)| ≤ |y - (k : ℝ)| := fun k => by
        have hle : |y - (round y : ℝ)| ≤ 1 / 2 := abs_sub_round y
        by_cases hk : k = round y
        · subst hk; exact le_rfl
        · have hdiff : (1 : ℝ) ≤ |((k : ℝ) - (round y : ℝ))| := by
            have : (1 : ℤ) ≤ |k - round y| := Int.one_le_abs (sub_ne_zero.mpr hk)
            exact_mod_cast this
          have htri : |((k : ℝ) - (round y : ℝ))| ≤ |y - (k : ℝ)| + |y - (round y : ℝ)| := by
            calc |((k : ℝ) - (round y : ℝ))|
                = |(y - (round y : ℝ)) - (y - (k : ℝ))| := by ring_nf
              _ ≤ |y - (round y : ℝ)| + |y - (k : ℝ)| := abs_sub _ _
              _ = |y - (k : ℝ)| + |y - (round y : ℝ)| := add_comm _ _
          linarith
      apply le_antisymm
      · calc |(-y) - (round (-y) : ℝ)| ≤ |(-y) - ((-round y : ℤ) : ℝ)| := by
              have hsub := abs_sub_round (-y)
              by_cases hk : (-round y : ℤ) = round (-y)
              · rw [hk]
              · have hdiff : (1 : ℝ) ≤ |((-round y : ℤ) : ℝ) - (round (-y) : ℝ)| := by
                  have : (1 : ℤ) ≤ |(-round y) - round (-y)| := Int.one_le_abs (sub_ne_zero.mpr hk)
                  exact_mod_cast this
                have htri : |((-round y : ℤ) : ℝ) - (round (-y) : ℝ)| ≤
                    |(-y) - ((-round y : ℤ) : ℝ)| + |(-y) - (round (-y) : ℝ)| := by
                  calc _ = |((-y) - (round (-y) : ℝ)) - ((-y) - ((-round y : ℤ) : ℝ))| := by ring_nf
                    _ ≤ |(-y) - (round (-y) : ℝ)| + |(-y) - ((-round y : ℤ) : ℝ)| := abs_sub _ _
                    _ = _ := add_comm _ _
                linarith
          _ = |y - (round y : ℝ)| := by push_cast; rw [show -y - -(round y : ℝ) = -(y - (round y : ℝ)) by ring, abs_neg]
      · calc |y - (round y : ℝ)| ≤ |y - ((-round (-y) : ℤ) : ℝ)| := h1 (-round (-y))
          _ = |(-y) - (round (-y) : ℝ)| := by push_cast; rw [show y - -(round (-y) : ℝ) = -((-y) - (round (-y) : ℝ)) by ring, abs_neg]
    have heq : -(h : ℝ) / (Q : ℝ) = -((h : ℝ) / (Q : ℝ)) := by ring
    rw [heq]
    exact hround_neg ((h : ℝ) / (Q : ℝ))
  constructor
  · calc ‖∑ u ∈ range L, eC ((u : ℝ) * (-(h : ℝ) / (Q : ℝ)))‖ *
            ‖∑ k ∈ range Δ, eC ((k : ℝ) * (-(h : ℝ) / (Q : ℝ)))‖ / ((Q : ℝ) * (Δ : ℝ))
        ≤ (L : ℝ) * (Δ : ℝ) / ((Q : ℝ) * (Δ : ℝ)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul hgL.1 hgΔ.1 (norm_nonneg _) (Nat.cast_nonneg _)
      _ = (L : ℝ) / (Q : ℝ) := mul_div_mul_right _ _ (ne_of_gt hΔ_pos)
  · intro hd_ne
    have hd_ne' : distInt (-(h : ℝ) / (Q : ℝ)) ≠ 0 := hd_neg.symm ▸ hd_ne
    have hL_bd := hgL.2 hd_ne'
    have hΔ_bd := hgΔ.2 hd_ne'
    rw [hd_neg] at hL_bd hΔ_bd
    have hd_pos : 0 < d := lt_of_le_of_ne (distInt_nonneg _) (Ne.symm hd_ne)
    constructor
    · calc ‖∑ u ∈ range L, eC ((u : ℝ) * (-(h : ℝ) / (Q : ℝ)))‖ *
              ‖∑ k ∈ range Δ, eC ((k : ℝ) * (-(h : ℝ) / (Q : ℝ)))‖ / ((Q : ℝ) * (Δ : ℝ))
          ≤ (1 / (2 * d)) * (Δ : ℝ) / ((Q : ℝ) * (Δ : ℝ)) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul hL_bd hgΔ.1 (norm_nonneg _) (by positivity)
        _ = 1 / (2 * (Q : ℝ) * d) := by field_simp [ne_of_gt hQ_pos, ne_of_gt hΔ_pos, ne_of_gt hd_pos]
    · calc ‖∑ u ∈ range L, eC ((u : ℝ) * (-(h : ℝ) / (Q : ℝ)))‖ *
              ‖∑ k ∈ range Δ, eC ((k : ℝ) * (-(h : ℝ) / (Q : ℝ)))‖ / ((Q : ℝ) * (Δ : ℝ))
          ≤ (1 / (2 * d)) * (1 / (2 * d)) / ((Q : ℝ) * (Δ : ℝ)) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul hL_bd hΔ_bd (norm_nonneg _) (by positivity)
        _ = 1 / (4 * (Q : ℝ) * (Δ : ℝ) * d ^ 2) := by
            field_simp [ne_of_gt hQ_pos, ne_of_gt hΔ_pos, ne_of_gt hd_pos]; ring

/-- Mean conditional total variation is at most twice the joint total variation. -/
lemma tv_cond_le_two_tv_joint {α β : Type*} [Fintype α] [Fintype β]
    (p q : α → β → ℝ) (hp : ∀ x y, 0 ≤ p x y) (hq : ∀ x y, 0 ≤ q x y) :
    let pY : β → ℝ := fun y => ∑ x : α, p x y
    let qY : β → ℝ := fun y => ∑ x : α, q x y
    ∑ y : β, ∑ x : α,
        (if qY y = 0 then 0 else |p x y - (pY y / qY y) * q x y|) ≤
      2 * ∑ y : β, ∑ x : α, |p x y - q x y| := by
  intro pY qY
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hqy : qY y = 0
  · simp only [hqy, ↓reduceIte, Finset.sum_const_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  · simp only [hqy, ↓reduceIte]
    have hqy_pos : 0 < qY y :=
      lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hq x y) (Ne.symm hqy)
    have htri : ∀ x : α,
        |p x y - (pY y / qY y) * q x y| ≤
          |p x y - q x y| + |(1 - pY y / qY y) * q x y| := by
      intro x
      have heq : p x y - (pY y / qY y) * q x y =
          (p x y - q x y) + (1 - pY y / qY y) * q x y := by ring
      rw [heq]; exact abs_add_le _ _
    have hsum1 : ∑ x : α, |p x y - (pY y / qY y) * q x y| ≤
        (∑ x : α, |p x y - q x y|) + ∑ x : α, |(1 - pY y / qY y) * q x y| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => htri x
    have hsum2 : ∑ x : α, |(1 - pY y / qY y) * q x y| = |qY y - pY y| := by
      have hterm : ∀ x : α, |(1 - pY y / qY y) * q x y| = |1 - pY y / qY y| * q x y := by
        intro x; rw [abs_mul, abs_of_nonneg (hq x y)]
      simp_rw [hterm, ← Finset.mul_sum]
      change |1 - pY y / qY y| * qY y = |qY y - pY y|
      rw [show qY y - pY y = (1 - pY y / qY y) * qY y by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hqy_pos.ne'], abs_mul, abs_of_pos hqy_pos]
    have hsum3 : |qY y - pY y| ≤ ∑ x : α, |p x y - q x y| := by
      dsimp only [pY, qY]
      rw [← Finset.sum_sub_distrib]
      calc |∑ x : α, (q x y - p x y)|
          ≤ ∑ x : α, |q x y - p x y| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : α, |p x y - q x y| := Finset.sum_congr rfl fun x _ => abs_sub_comm _ _
    linarith

/-! ## Section 4: Abel partial summation, Vaughan's identity & Operand Cauchy–Schwarz -/

/-- Finite Abel partial summation on `range U`. -/
lemma abel_summation_range (U : ℕ) (a b : ℕ → ℂ) :
    ∑ m ∈ range U, a m * b m =
      (∑ m ∈ range U, a m) * b U -
      ∑ m ∈ range U, (∑ k ∈ range (m + 1), a k) * (b (m + 1) - b m) := by
  induction U with
  | zero => simp
  | succ U ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ]
    ring

/-- Vaughan's identity for `ArithmeticFunction.vonMangoldt` at arbitrary cutoffs `U_v, V_v : ℕ`. -/
lemma vaughan_identity (U_v V_v m : ℕ) :
    let Λ_le : ArithmeticFunction ℝ :=
      ⟨fun n => if n ≤ U_v then ArithmeticFunction.vonMangoldt n else 0, by simp⟩
    let Λ_gt : ArithmeticFunction ℝ :=
      ⟨fun n => if U_v < n then ArithmeticFunction.vonMangoldt n else 0, by simp⟩
    let μ_le : ArithmeticFunction ℝ :=
      ⟨fun n => if n ≤ V_v then ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0, by simp⟩
    let μ_gt : ArithmeticFunction ℝ :=
      ⟨fun n => if V_v < n then ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0, by simp⟩
    ArithmeticFunction.vonMangoldt m =
      Λ_le m + (μ_le * ArithmeticFunction.log) m -
      ((μ_le * Λ_le) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m +
      (Λ_gt * (μ_gt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ))) m := by
  intro Λ_le Λ_gt μ_le μ_gt
  have hΛ_split : ArithmeticFunction.vonMangoldt = Λ_le + Λ_gt := by
    ext n; rw [ArithmeticFunction.add_apply]
    show ArithmeticFunction.vonMangoldt n =
      (if n ≤ U_v then ArithmeticFunction.vonMangoldt n else 0) +
        (if U_v < n then ArithmeticFunction.vonMangoldt n else 0)
    by_cases h : n ≤ U_v
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add]
  have hμ_split : (ArithmeticFunction.moebius : ArithmeticFunction ℝ) = μ_le + μ_gt := by
    ext n; rw [ArithmeticFunction.add_apply, ArithmeticFunction.intCoe_apply]
    show ((ArithmeticFunction.moebius n : ℤ) : ℝ) =
      (if n ≤ V_v then ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0) +
        (if V_v < n then ((ArithmeticFunction.moebius n : ℤ) : ℝ) else 0)
    by_cases h : n ≤ V_v
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add]
  have hlog_eq : ArithmeticFunction.log =
      ArithmeticFunction.vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
    ext n
    simp only [ArithmeticFunction.log_apply, ArithmeticFunction.mul_apply,
      ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
    rw [← ArithmeticFunction.vonMangoldt_sum]
    rw [Nat.sum_divisorsAntidiagonal (f := fun d e =>
      ArithmeticFunction.vonMangoldt d * ((if e = 0 then (0 : ℕ) else 1 : ℕ) : ℝ))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hne : n / d ≠ 0 := by
      have hd_dvd := Nat.dvd_of_mem_divisors hd
      have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_divisors hd
      have hd_le := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd
      exact Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_mem_divisors hd).ne', hd_le⟩
    simp [hne]
  have hμζ : (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = 1 := by
    have hZ : (ArithmeticFunction.moebius : ArithmeticFunction ℤ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = 1 :=
      ArithmeticFunction.moebius_mul_coe_zeta
    ext n
    have h1 := congrArg (fun f : ArithmeticFunction ℤ => (f n : ℝ)) hZ
    simpa [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
      ArithmeticFunction.intCoe_apply, ArithmeticFunction.natCoe_apply] using h1
  have hid : ArithmeticFunction.vonMangoldt =
      Λ_le + μ_le * ArithmeticFunction.log -
      (μ_le * Λ_le) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
      Λ_gt * (μ_gt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
    rw [hlog_eq]
    calc ArithmeticFunction.vonMangoldt
        = Λ_le + Λ_gt := hΛ_split
      _ = Λ_le + Λ_gt * 1 := by rw [mul_one]
      _ = Λ_le + Λ_gt * ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by rw [hμζ]
      _ = Λ_le + Λ_gt * ((μ_le + μ_gt) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
            rw [hμ_split]
      _ = Λ_le + Λ_gt * (μ_le * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) +
            Λ_gt * (μ_gt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
            rw [add_mul, mul_add, add_assoc]
      _ = Λ_le + μ_le * ((Λ_le + Λ_gt) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) -
            (μ_le * Λ_le) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
            Λ_gt * (μ_gt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
            ring
      _ = Λ_le + μ_le * (ArithmeticFunction.vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) -
            (μ_le * Λ_le) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) +
            Λ_gt * (μ_gt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
            rw [← hΛ_split]
  exact congrArg (fun f : ArithmeticFunction ℝ => f m) hid

/-- Iterated operand Cauchy–Schwarz: if `F : (∀ b : Fin t, ZMod (2^m b)) → ℂ` is multiplied by
`k` bounded-by-1 functions `G q`, each independent of some coordinate `omitIdx q : Fin t`,
then the uniform average has modulus at most `cartesianBoxNorm m s F`, where
`s b = #{q : Fin k | omitIdx q = b}`. -/
lemma operand_cauchy_schwarz {t : ℕ} (m : Fin t → ℕ)
    (F : (∀ b : Fin t, ZMod (2 ^ m b)) → ℂ)
    (k : ℕ) (G : Fin k → (∀ b : Fin t, ZMod (2 ^ m b)) → ℂ)
    (hG_bd : ∀ q x, ‖G q x‖ ≤ 1)
    (omitIdx : Fin k → Fin t)
    (hG_indep : ∀ q x x', (∀ b, b ≠ omitIdx q → x b = x' b) → G q x = G q x') :
    ‖(∑ x : (∀ b : Fin t, ZMod (2 ^ m b)), F x * ∏ q : Fin k, G q x) /
      (2 : ℂ) ^ (∑ b : Fin t, m b)‖ ≤
      cartesianBoxNorm m
        (fun b => (Finset.univ.filter (fun q : Fin k => omitIdx q = b)).card) F := by
  induction k generalizing F with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Finset.filter_empty,
      Finset.card_empty]
    rw [cartesianBoxNorm_eq_avg]
    simp only [Finset.sum_const_zero, pow_zero, div_one, Real.rpow_one]
    unfold cartesianBoxAvg
    have hsum_h : ∀ x : (∀ b : Fin t, ZMod (2 ^ m b)),
        ∑ h : (∀ b : Fin t, Fin 0 → ZMod (2 ^ m b)),
          ∏ ω : (∀ b : Fin t, Fin 0 → Bool),
            conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin 0 => ω b l = true)).card)
              (F (fun b => x b + ∑ l : Fin 0, if ω b l then h b l else 0)) = F x := by
      intro x
      have huniqueH : Unique (∀ b : Fin t, Fin 0 → ZMod (2 ^ m b)) :=
        ⟨⟨fun _ i => Fin.elim0 i⟩, fun f => by funext b i; exact Fin.elim0 i⟩
      have huniqueΩ : Unique (∀ b : Fin t, Fin 0 → Bool) :=
        ⟨⟨fun _ i => Fin.elim0 i⟩, fun f => by funext b i; exact Fin.elim0 i⟩
      rw [Fintype.sum_unique, Fintype.prod_unique]
      simp [conjBy]
    simp_rw [hsum_h]
    have hexp : ∑ b : Fin t, m b * (0 + 1) = ∑ b : Fin t, m b :=
      Finset.sum_congr rfl fun b _ => by ring
    rw [hexp]
  | succ k ih =>
    let b₀ : Fin t := omitIdx (Fin.last k)
    let Xrest := ∀ b : {b : Fin t // b ≠ b₀}, ZMod (2 ^ m b.1)
    let eX : (∀ b : Fin t, ZMod (2 ^ m b)) ≃ Xrest × ZMod (2 ^ m b₀) :=
      { toFun := fun x => (fun b => x b.1, x b₀)
        invFun := fun p b => if hb : b = b₀ then hb ▸ p.2 else p.1 ⟨b, hb⟩
        left_inv := fun x => by
          funext b
          by_cases hb : b = b₀
          · subst hb; simp
          · simp [hb]
        right_inv := fun ⟨xr, u⟩ => by
          refine Prod.ext ?_ ?_
          · funext b; exact dif_neg b.2
          · exact dif_pos rfl }
    let G0 : Xrest → ℂ := fun xr => G (Fin.last k) (eX.symm (xr, 0))
    have hG0_eq : ∀ (xr : Xrest) (u : ZMod (2 ^ m b₀)),
        G (Fin.last k) (eX.symm (xr, u)) = G0 xr := by
      intro xr u
      apply hG_indep (Fin.last k)
      intro b hb
      have hb' : ¬ b = b₀ := hb
      simp [eX, hb']
    have hG0_bd : ∀ xr : Xrest, ‖G0 xr‖ ≤ 1 := fun xr => hG_bd (Fin.last k) _
    let Hfun : (∀ b : Fin t, ZMod (2 ^ m b)) → ℂ :=
      fun x => F x * ∏ q : Fin k, G q.castSucc x
    have hprod_split : ∀ x, F x * ∏ q : Fin (k + 1), G q x = Hfun x * G (Fin.last k) x := by
      intro x; rw [Fin.prod_univ_castSucc]; dsimp only [Hfun]; ring
    have hexp_split : ∑ b : Fin t, m b = (∑ b ∈ Finset.univ.erase b₀, m b) + m b₀ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀), add_comm]
    set D_rest := ∑ b ∈ Finset.univ.erase b₀, m b
    have hcard_rest : (Fintype.card Xrest : ℝ) = (2 : ℝ) ^ D_rest := by
      have hpos : ∀ b : Fin t, NeZero (2 ^ m b) := fun b => ⟨by positivity⟩
      have hX : Fintype.card Xrest = ∏ b : {b : Fin t // b ≠ b₀}, 2 ^ m b.1 := by
        simp [Xrest, Fintype.card_pi, ZMod.card]
      rw [hX, Finset.prod_pow_eq_pow_sum]
      push_cast; congr 1
      refine Finset.sum_bij (fun b _ => b.1)
        (fun b _ => Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun b hb => ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    let avg_u : Xrest → ℂ := fun xr =>
      (∑ u : ZMod (2 ^ m b₀), Hfun (eX.symm (xr, u))) / (2 : ℂ) ^ m b₀
    have hcs_sq :
        ‖(∑ x : (∀ b : Fin t, ZMod (2 ^ m b)), F x * ∏ q : Fin (k + 1), G q x) /
          (2 : ℂ) ^ (∑ b : Fin t, m b)‖ ^ 2 ≤
        (∑ xr : Xrest, ‖avg_u xr‖ ^ 2) / (2 : ℝ) ^ D_rest := by
      have hrew : (∑ x : (∀ b : Fin t, ZMod (2 ^ m b)), F x * ∏ q : Fin (k + 1), G q x) /
            (2 : ℂ) ^ (∑ b : Fin t, m b) =
          (∑ xr : Xrest, G0 xr * avg_u xr) / (2 : ℂ) ^ D_rest := by
        simp_rw [hprod_split]
        rw [Fintype.sum_equiv eX _ (fun p => Hfun (eX.symm p) * G (Fin.last k) (eX.symm p))
          (fun x => by simp)]
        rw [Fintype.sum_prod_type, hexp_split, pow_add, mul_comm ((2 : ℂ) ^ D_rest), ← div_div,
          Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun xr _ => ?_
        simp_rw [hG0_eq xr, mul_comm _ (G0 xr), ← Finset.mul_sum, mul_div_assoc]
        try rfl
      rw [hrew, norm_div, norm_pow, Complex.norm_ofNat]
      have hle1 : ‖∑ xr : Xrest, G0 xr * avg_u xr‖ ≤ ∑ xr : Xrest, ‖avg_u xr‖ := by
        calc ‖∑ xr : Xrest, G0 xr * avg_u xr‖
            ≤ ∑ xr : Xrest, ‖G0 xr * avg_u xr‖ := norm_sum_le _ _
          _ ≤ ∑ xr : Xrest, ‖avg_u xr‖ := Finset.sum_le_sum fun xr _ => by
              rw [norm_mul]
              exact mul_le_of_le_one_left (norm_nonneg _) (hG0_bd xr)
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Xrest))
        (f := fun xr => ‖avg_u xr‖)
      rw [Finset.card_univ, hcard_rest] at hcs
      calc (‖∑ xr : Xrest, G0 xr * avg_u xr‖ / (2 : ℝ) ^ D_rest) ^ 2
          ≤ ((∑ xr : Xrest, ‖avg_u xr‖) / (2 : ℝ) ^ D_rest) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hle1 (by positivity)) 2
        _ = (∑ xr : Xrest, ‖avg_u xr‖) ^ 2 / ((2 : ℝ) ^ D_rest * (2 : ℝ) ^ D_rest) := by
            rw [div_pow, sq, sq]
        _ ≤ ((2 : ℝ) ^ D_rest * ∑ xr : Xrest, ‖avg_u xr‖ ^ 2) /
              ((2 : ℝ) ^ D_rest * (2 : ℝ) ^ D_rest) :=
            div_le_div_of_nonneg_right hcs (by positivity)
        _ = (∑ xr : Xrest, ‖avg_u xr‖ ^ 2) / (2 : ℝ) ^ D_rest := by
            have hD : (2 : ℝ) ^ D_rest ≠ 0 := by positivity
            field_simp [hD]
    let s_prev : Fin t → ℕ := fun b =>
      (Finset.univ.filter (fun q : Fin k => omitIdx q.castSucc = b)).card
    let s_curr : Fin t → ℕ := fun b =>
      (Finset.univ.filter (fun q : Fin (k + 1) => omitIdx q = b)).card
    have hs_curr_eq : s_curr = Function.update s_prev b₀ (s_prev b₀ + 1) := by
      funext b
      dsimp only [s_curr, s_prev]
      have hcard_split :
          (Finset.univ.filter (fun q : Fin (k + 1) => omitIdx q = b)).card =
          (Finset.univ.filter (fun q : Fin k => omitIdx q.castSucc = b)).card +
            if omitIdx (Fin.last k) = b then 1 else 0 := by
        simp only [Finset.card_filter]
        exact Fin.sum_univ_castSucc _
      rw [hcard_split]
      by_cases hb : b = b₀
      · subst hb; simp [b₀]
      · simp [hb, show omitIdx (Fin.last k) ≠ b from Ne.symm hb]
    have hbox_nn : 0 ≤ cartesianBoxNorm m s_curr F := by
      rw [cartesianBoxNorm_eq_avg]; positivity
    suffices hsq_goal : (∑ xr : Xrest, ‖avg_u xr‖ ^ 2) / (2 : ℝ) ^ D_rest ≤
        (cartesianBoxNorm m s_curr F) ^ 2 by
      have hsq : ‖(∑ x : (∀ b : Fin t, ZMod (2 ^ m b)), F x * ∏ q : Fin (k + 1), G q x) /
          (2 : ℂ) ^ (∑ b : Fin t, m b)‖ ^ 2 ≤ (cartesianBoxNorm m s_curr F) ^ 2 :=
        le_trans hcs_sq hsq_goal
      nlinarith [norm_nonneg ((∑ x : (∀ b : Fin t, ZMod (2 ^ m b)), F x * ∏ q : Fin (k + 1), G q x) /
        (2 : ℂ) ^ (∑ b : Fin t, m b))]
    rcases eq_or_ne k 0 with rfl | hk0
    · have hs_prev0 : s_prev = fun _ => 0 := by funext b; simp [s_prev]
      have hreal := (D40dBox.cartesianBoxAvg_update_succ_real m (fun _ => 0) b₀ F).2
      have hs_eq : s_curr = Function.update (fun _ : Fin t => 0) b₀ 1 := by
        rw [hs_curr_eq, hs_prev0]
      have hsum_s : ∑ b : Fin t, s_curr b = 1 := by
        rw [hs_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)]
        have hrest : ∑ b ∈ Finset.univ.erase b₀, Function.update (fun _ : Fin t => 0) b₀ 1 b = 0 :=
          Finset.sum_eq_zero fun b hb => by simp [(Finset.mem_erase.mp hb).1]
        rw [hrest]; simp
      have hbox_sq : (cartesianBoxNorm m s_curr F) ^ 2 = ‖cartesianBoxAvg m s_curr F‖ := by
        rw [cartesianBoxNorm_eq_avg, hsum_s, pow_one, ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg _)]
        norm_num
      rw [hbox_sq, hs_eq, hreal, Complex.norm_real, Real.norm_of_nonneg (by
        apply div_nonneg
        · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        · positivity)]
      have huniqueH : Unique (∀ b : Fin t, Fin 0 → ZMod (2 ^ m b)) :=
        ⟨⟨fun _ i => Fin.elim0 i⟩, fun f => by funext b i; exact Fin.elim0 i⟩
      have huniqueΩ : Unique (∀ b : Fin t, Fin 0 → Bool) :=
        ⟨⟨fun _ i => Fin.elim0 i⟩, fun f => by funext b i; exact Fin.elim0 i⟩
      have hEq_num :
          (∑ xr : Xrest, ∑ _h : (∀ b : Fin t, Fin 0 → ZMod (2 ^ m b)),
            ‖(∑ u : ZMod (2 ^ m b₀),
              ∏ ω : (∀ b : Fin t, Fin 0 → Bool),
                conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin 0 => ω b l = true)).card)
                  (F (fun b => (if hb : b = b₀ then hb ▸ u else xr ⟨b, hb⟩) +
                    ∑ l : Fin 0, if ω b l then _h b l else 0))) / (2 : ℂ) ^ m b₀‖ ^ 2) =
          ∑ xr : Xrest, ‖avg_u xr‖ ^ 2 := by
        refine Finset.sum_congr rfl fun xr _ => ?_
        rw [Fintype.sum_unique]
        congr 2; congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Fintype.prod_unique]
        simp [conjBy, Hfun, eX]
      rw [hEq_num]
      simp [D_rest]
    · let shiftX : ZMod (2 ^ m b₀) → (∀ b : Fin t, ZMod (2 ^ m b)) → (∀ b : Fin t, ZMod (2 ^ m b)) :=
        fun h₀ x b => if hb : b = b₀ then x b + (hb ▸ h₀) else x b
      let ΔF : ZMod (2 ^ m b₀) → (∀ b : Fin t, ZMod (2 ^ m b)) → ℂ :=
        fun h₀ x => F x * starRingEnd ℂ (F (shiftX h₀ x))
      let ΔG : ZMod (2 ^ m b₀) → Fin k → (∀ b : Fin t, ZMod (2 ^ m b)) → ℂ :=
        fun h₀ q x => G q.castSucc x * starRingEnd ℂ (G q.castSucc (shiftX h₀ x))
      have hexpand :
          ((∑ xr : Xrest, ‖avg_u xr‖ ^ 2) / (2 : ℝ) ^ D_rest : ℂ) =
          (∑ h₀ : ZMod (2 ^ m b₀),
            (∑ x : (∀ b : Fin t, ZMod (2 ^ m b)),
              ΔF h₀ x * ∏ q : Fin k, ΔG h₀ q x) / (2 : ℂ) ^ (∑ b : Fin t, m b)) /
            (2 : ℂ) ^ m b₀ := by
        have hterm : ∀ xr : Xrest,
            (‖avg_u xr‖ : ℂ) ^ 2 =
            (∑ u : ZMod (2 ^ m b₀), ∑ h₀ : ZMod (2 ^ m b₀),
              Hfun (eX.symm (xr, u)) * starRingEnd ℂ (Hfun (eX.symm (xr, u + h₀)))) /
              ((2 : ℂ) ^ m b₀ * (2 : ℂ) ^ m b₀) := by
          intro xr
          dsimp only [avg_u]
          rw [norm_div, norm_pow, Complex.norm_ofNat]
          push_cast
          rw [div_pow]
          congr 1
          on_goal 2 => ring
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [map_sum, Finset.mul_sum]
          exact (Fintype.sum_equiv (Equiv.addLeft u) _ _ (fun _ => rfl)).symm
        push_cast
        simp_rw [hterm]
        rw [← Finset.sum_div, div_div, ← Finset.sum_div, div_div]
        have hden : (2 : ℂ) ^ m b₀ * (2 : ℂ) ^ m b₀ * (2 : ℂ) ^ D_rest =
            (2 : ℂ) ^ (∑ b : Fin t, m b) * (2 : ℂ) ^ m b₀ := by
          rw [hexp_split, pow_add]; ring
        rw [hden]
        congr 1
        calc ∑ xr : Xrest, ∑ u : ZMod (2 ^ m b₀), ∑ h₀ : ZMod (2 ^ m b₀),
                Hfun (eX.symm (xr, u)) * starRingEnd ℂ (Hfun (eX.symm (xr, u + h₀)))
            = ∑ xr : Xrest, ∑ h₀ : ZMod (2 ^ m b₀), ∑ u : ZMod (2 ^ m b₀),
                Hfun (eX.symm (xr, u)) * starRingEnd ℂ (Hfun (eX.symm (xr, u + h₀))) :=
              Finset.sum_congr rfl fun xr _ => Finset.sum_comm
          _ = ∑ h₀ : ZMod (2 ^ m b₀), ∑ xr : Xrest, ∑ u : ZMod (2 ^ m b₀),
                Hfun (eX.symm (xr, u)) * starRingEnd ℂ (Hfun (eX.symm (xr, u + h₀))) :=
              Finset.sum_comm
          _ = ∑ h₀ : ZMod (2 ^ m b₀), ∑ x : (∀ b : Fin t, ZMod (2 ^ m b)),
                ΔF h₀ x * ∏ q : Fin k, ΔG h₀ q x := by
              refine Finset.sum_congr rfl fun h₀ _ => ?_
              rw [← Fintype.sum_prod_type']
              symm
              refine Fintype.sum_equiv eX _ _ fun x => ?_
              have hsh : shiftX h₀ x = eX.symm ((eX x).1, (eX x).2 + h₀) := by
                funext b; by_cases hb : b = b₀
                · subst hb; simp [shiftX, eX]
                · simp [shiftX, eX, hb]
              have hxe : eX.symm (eX x) = x := eX.symm_apply_apply x
              change ΔF h₀ x * ∏ q : Fin k, ΔG h₀ q x =
                Hfun (eX.symm (eX x)) * starRingEnd ℂ (Hfun (eX.symm ((eX x).1, (eX x).2 + h₀)))
              rw [hxe, ← hsh]
              dsimp only [ΔF, ΔG, Hfun]
              rw [Finset.prod_mul_distrib, map_mul, map_prod]
              ring
      have hih_bd : ∀ h₀ : ZMod (2 ^ m b₀),
          ‖(∑ x : (∀ b : Fin t, ZMod (2 ^ m b)), ΔF h₀ x * ∏ q : Fin k, ΔG h₀ q x) /
            (2 : ℂ) ^ (∑ b : Fin t, m b)‖ ≤ cartesianBoxNorm m s_prev (ΔF h₀) := fun h₀ =>
        ih (ΔF h₀) (ΔG h₀)
          (fun q x => by
            dsimp only [ΔG]; rw [norm_mul, Complex.norm_conj]
            exact mul_le_one₀ (hG_bd _ _) (norm_nonneg _) (hG_bd _ _))
          (fun q => omitIdx q.castSucc)
          (fun q x x' hEq => by
            dsimp only [ΔG]
            have h1 := hG_indep q.castSucc x x' hEq
            have h2 : G q.castSucc (shiftX h₀ x) = G q.castSucc (shiftX h₀ x') := by
              apply hG_indep q.castSucc
              intro b hb
              dsimp only [shiftX]
              split_ifs with hbb
              · rw [hEq b hb]
              · exact hEq b hb
            rw [h1, h2])
      have hstep_tri :
          (∑ xr : Xrest, ‖avg_u xr‖ ^ 2) / (2 : ℝ) ^ D_rest ≤
          (∑ h₀ : ZMod (2 ^ m b₀), cartesianBoxNorm m s_prev (ΔF h₀)) / (2 : ℝ) ^ m b₀ := by
        have hnn : 0 ≤ (∑ xr : Xrest, ‖avg_u xr‖ ^ 2) / (2 : ℝ) ^ D_rest :=
          div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        calc (∑ xr : Xrest, ‖avg_u xr‖ ^ 2) / (2 : ℝ) ^ D_rest
            = ‖(((∑ xr : Xrest, ‖avg_u xr‖ ^ 2) / (2 : ℝ) ^ D_rest : ℝ) : ℂ)‖ := by
                rw [Complex.norm_real, Real.norm_of_nonneg hnn]
          _ = ‖(∑ h₀ : ZMod (2 ^ m b₀),
                (∑ x : (∀ b : Fin t, ZMod (2 ^ m b)),
                  ΔF h₀ x * ∏ q : Fin k, ΔG h₀ q x) / (2 : ℂ) ^ (∑ b : Fin t, m b)) /
                (2 : ℂ) ^ m b₀‖ := by
                  first | rw [hexpand] | (push_cast; rw [hexpand]) | (congr 1; push_cast; exact hexpand) | (congr 1; exact_mod_cast hexpand)
          _ ≤ (∑ h₀ : ZMod (2 ^ m b₀), cartesianBoxNorm m s_prev (ΔF h₀)) / (2 : ℝ) ^ m b₀ := by
                rw [norm_div, norm_pow, Complex.norm_ofNat]
                apply div_le_div_of_nonneg_right _ (by positivity)
                exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun h₀ _ => hih_bd h₀)
      refine le_trans hstep_tri ?_
      set P : ℝ := (2 : ℝ) ^ (∑ b : Fin t, s_prev b)
      have hP_ge1 : 1 ≤ P := one_le_pow₀ (by norm_num)
      have hP_pos : 0 < P := by positivity
      have havg_id :
          cartesianBoxAvg m s_curr F =
          (∑ h₀ : ZMod (2 ^ m b₀), cartesianBoxAvg m s_prev (ΔF h₀)) / (2 : ℂ) ^ m b₀ := by
        rw [hs_curr_eq]
        let s' := Function.update s_prev b₀ (s_prev b₀ + 1)
        let Htype := ∀ b : Fin t, Fin (s_prev b) → ZMod (2 ^ m b)
        let Ω := ∀ b : Fin t, Fin (s_prev b) → Bool
        let eH : (∀ b : Fin t, Fin (s' b) → ZMod (2 ^ m b)) ≃ Htype × ZMod (2 ^ m b₀) :=
          { toFun := fun h' =>
              (fun b l =>
                if hb : b = b₀ then hb ▸ h' b₀ (Fin.cast (by simp [s', hb]) l.castSucc)
                else h' b (Fin.cast (by simp [s', hb]) l),
               h' b₀ (Fin.cast (by simp [s']) (Fin.last (s_prev b₀))))
            invFun := fun p b l =>
              if hb : b = b₀ then
                hb ▸ Fin.lastCases p.2 (fun l₀ => p.1 b₀ l₀) (Fin.cast (by simp [s', hb]) l)
              else p.1 b (Fin.cast (by simp [s', hb]) l)
            left_inv := fun h' => by
              funext b l; by_cases hb : b = b₀
              · subst hb
                obtain ⟨l', rfl⟩ : ∃ l' : Fin (s_prev b₀ + 1),
                    l = Fin.cast (show s_prev b₀ + 1 = s' b₀ by simp [s']) l' :=
                  ⟨Fin.cast (show s' b₀ = s_prev b₀ + 1 by simp [s']) l, by simp⟩
                induction l' using Fin.lastCases with
                | last => simp [Fin.cast_cast]
                | cast l₀ => simp [Fin.cast_cast]
              · simp [hb]
            right_inv := fun ⟨h, hnew⟩ => by
              refine Prod.ext ?_ ?_
              all_goals try funext b l
              · by_cases hb : b = b₀
                · subst hb; simp
                · simp [hb]
              · simp }
        let eΩ : (∀ b : Fin t, Fin (s' b) → Bool) ≃ Ω × Bool :=
          { toFun := fun ω' =>
              (fun b l =>
                if hb : b = b₀ then ω' b₀ (Fin.cast (by simp [s', hb]) l.castSucc)
                else ω' b (Fin.cast (by simp [s', hb]) l),
               ω' b₀ (Fin.cast (by simp [s']) (Fin.last (s_prev b₀))))
            invFun := fun p b l =>
              if hb : b = b₀ then
                Fin.lastCases p.2 (fun l₀ => p.1 b₀ l₀) (Fin.cast (by simp [s', hb]) l)
              else p.1 b (Fin.cast (by simp [s', hb]) l)
            left_inv := fun ω' => by
              funext b l; by_cases hb : b = b₀
              · subst hb
                obtain ⟨l', rfl⟩ : ∃ l' : Fin (s_prev b₀ + 1),
                    l = Fin.cast (show s_prev b₀ + 1 = s' b₀ by simp [s']) l' :=
                  ⟨Fin.cast (show s' b₀ = s_prev b₀ + 1 by simp [s']) l, by simp⟩
                induction l' using Fin.lastCases with
                | last => simp [Fin.cast_cast]
                | cast l₀ => simp [Fin.cast_cast]
              · simp [hb]
            right_inv := fun ⟨ω, ε⟩ => by
              refine Prod.ext ?_ ?_
              all_goals try funext b l
              · by_cases hb : b = b₀
                · subst hb; simp
                · simp [hb]
              · simp }
        have hexp_s' : ∑ b : Fin t, m b * (s' b + 1) = (∑ b : Fin t, m b * (s_prev b + 1)) + m b₀ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)]
          have hrest : ∑ b ∈ Finset.univ.erase b₀, m b * (s' b + 1) =
              ∑ b ∈ Finset.univ.erase b₀, m b * (s_prev b + 1) :=
            Finset.sum_congr rfl fun b hb => by simp [s', (Finset.mem_erase.mp hb).1]
          rw [hrest]; simp [s']; ring
        unfold cartesianBoxAvg
        rw [hexp_s', pow_add, ← Finset.sum_div, div_div]
        congr 1
        have hinner_eq : ∀ x : (∀ b : Fin t, ZMod (2 ^ m b)),
            (∑ h' : (∀ b : Fin t, Fin (s' b) → ZMod (2 ^ m b)),
              ∏ ω' : (∀ b : Fin t, Fin (s' b) → Bool),
                conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s' b) => ω' b l = true)).card)
                  (F (fun b => x b + ∑ l : Fin (s' b), if ω' b l then h' b l else 0))) =
            ∑ h₀ : ZMod (2 ^ m b₀), ∑ h : Htype,
              ∏ ω : Ω,
                conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s_prev b) => ω b l = true)).card)
                  (ΔF h₀ (fun b => x b + ∑ l : Fin (s_prev b), if ω b l then h b l else 0)) := by
          intro x
          rw [Fintype.sum_equiv eH _ (fun p =>
            ∏ ω : Ω,
              conjBy (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s_prev b) => ω b l = true)).card)
                (ΔF p.2 (fun b => x b + ∑ l : Fin (s_prev b), if ω b l then p.1 b l else 0)))
            (fun h' => by
              rw [Fintype.prod_equiv eΩ _ (fun r =>
                let pop_r := (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s_prev b) => r.1 b l = true)).card) +
                  if r.2 then 1 else 0
                conjBy pop_r
                  (F (fun b =>
                    (if r.2 then shiftX (eH h').2 (fun c => x c + ∑ l : Fin (s_prev c), if r.1 c l then (eH h').1 c l else 0) b
                     else x b + ∑ l : Fin (s_prev b), if r.1 b l then (eH h').1 b l else 0))))
                (fun ω' => by
                  have hpop :
                      (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s' b) => ω' b l = true)).card) =
                      (∑ b : Fin t, (Finset.univ.filter (fun l : Fin (s_prev b) => (eΩ ω').1 b l = true)).card) +
                        if (eΩ ω').2 then 1 else 0 := by
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₀),
                        ← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)]
                    have hrest :
                        ∑ b ∈ Finset.univ.erase b₀, (Finset.univ.filter (fun l : Fin (s' b) => ω' b l = true)).card =
                        ∑ b ∈ Finset.univ.erase b₀, (Finset.univ.filter (fun l : Fin (s_prev b) => (eΩ ω').1 b l = true)).card := by
                      apply Finset.sum_congr rfl; intro b hb
                      have hne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
                      refine Finset.card_bij (fun l _ => Fin.cast (by simp [s', hne]) l)
                        (fun l hl => by simp [eΩ, hne, (Finset.mem_filter.mp hl).2])
                        (fun _ _ _ _ heq => Fin.ext (by simpa [Fin.ext_iff] using heq))
                        (fun l hl => ⟨Fin.cast (by simp [s', hne]) l, by simpa [eΩ, hne] using hl, by ext; simp⟩)
                    rw [hrest]
                    have hcard_b0 :
                        (Finset.univ.filter (fun l : Fin (s' b₀) => ω' b₀ l = true)).card =
                        (Finset.univ.filter (fun l : Fin (s_prev b₀) => (eΩ ω').1 b₀ l = true)).card +
                          if (eΩ ω').2 then 1 else 0 := by
                      have heq : (Finset.univ.filter (fun l : Fin (s' b₀) => ω' b₀ l = true)).card =
                          (Finset.univ.filter (fun l : Fin (s_prev b₀ + 1) =>
                            ω' b₀ (Fin.cast (by simp [s']) l) = true)).card := by
                        refine Finset.card_bij (fun l _ => Fin.cast (by simp [s']) l)
                          (fun l hl => by simpa using hl)
                          (fun _ _ _ _ heq => Fin.ext (by simpa [Fin.ext_iff] using heq))
                          (fun l hl => ⟨Fin.cast (by simp [s']) l, by simpa using hl, by ext; simp⟩)
                      rw [heq]
                      first
                        | (rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]; simp [eΩ])
                        | (simp only [Finset.card_filter]; rw [Fin.sum_univ_castSucc]; simp [eΩ])
                        | simpa [eΩ, Finset.card_filter] using Fin.sum_univ_castSucc (fun l : Fin (s_prev b₀ + 1) =>
                            if ω' b₀ (Fin.cast (by simp [s']) l) = true then 1 else 0)
                    omega
                  rw [hpop]; congr 2; funext b
                  by_cases hb : b = b₀
                  · have hcast :
                        (∑ l : Fin (s' b), if ω' b l then h' b l else 0) =
                        ∑ l : Fin (s_prev b + 1),
                          if ω' b (Fin.cast (by simp [s', hb]) l) then h' b (Fin.cast (by simp [s', hb]) l) else 0 :=
                      Fintype.sum_equiv (finCongr (by simp [s', hb])) _ _ (fun _ => rfl)
                    rw [hcast, Fin.sum_univ_castSucc]
                    subst hb
                    cases hε : ω' b₀ (Fin.cast (by simp [s']) (Fin.last (s_prev b₀))) <;>
                      simp [eΩ, eH, shiftX, hε] <;> first | abel | rfl | ring1 | (simp only [add_comm]; done)
                  · have hcast :
                        (∑ l : Fin (s' b), if ω' b l then h' b l else 0) =
                        ∑ l : Fin (s_prev b), if (eΩ ω').1 b l then (eH h').1 b l else 0 :=
                      Fintype.sum_equiv (finCongr (by simp [s', hb])) _ _ (fun l => by simp [eΩ, eH, hb])
                    rw [hcast]; cases (eΩ ω').2 <;> simp [shiftX, hb])]
              rw [Fintype.prod_prod_type]
              have hbool : ∀ g : Bool → ℂ, (∏ ε : Bool, g ε) = g false * g true := fun g => by
                rw [Fintype.prod_bool, mul_comm]
              simp_rw [hbool]
              refine Finset.prod_congr rfl fun ω _ => ?_
              try simp only [Bool.false_eq_true, ↓reduceIte, add_zero, conjBy_succ, conjBy_mul, ΔF]
              congr 1
              unfold conjBy; split_ifs <;> simp)]
          rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine (Finset.sum_congr rfl fun x _ => hinner_eq x).trans ?_
        exact Finset.sum_comm
      have hcard_h0 : (Fintype.card (ZMod (2 ^ m b₀)) : ℝ) = (2 : ℝ) ^ m b₀ := by
        haveI : NeZero (2 ^ m b₀) := ⟨by positivity⟩
        simp [ZMod.card]
      have hpow_le :
          ((∑ h₀ : ZMod (2 ^ m b₀), cartesianBoxNorm m s_prev (ΔF h₀)) / (2 : ℝ) ^ m b₀) ^ P ≤
          (∑ h₀ : ZMod (2 ^ m b₀), (cartesianBoxNorm m s_prev (ΔF h₀)) ^ P) / (2 : ℝ) ^ m b₀ := by
        have hconv := convexOn_rpow hP_ge1
        have hw_nn : ∀ h₀ ∈ (Finset.univ : Finset (ZMod (2 ^ m b₀))), (0 : ℝ) ≤ ((2 : ℝ) ^ m b₀)⁻¹ :=
          fun _ _ => by positivity
        have hw_sum : ∑ _h₀ ∈ (Finset.univ : Finset (ZMod (2 ^ m b₀))), ((2 : ℝ) ^ m b₀)⁻¹ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_h0, mul_inv_cancel₀ (by positivity)]
        have hj := ConvexOn.map_sum_le hconv hw_nn hw_sum
          (fun h₀ _ => show 0 ≤ cartesianBoxNorm m s_prev (ΔF h₀) by
            rw [cartesianBoxNorm_eq_avg]; positivity)
        simpa [div_eq_inv_mul, Finset.mul_sum] using hj
      have hbox_rpow : ∀ h₀ : ZMod (2 ^ m b₀),
          (cartesianBoxNorm m s_prev (ΔF h₀)) ^ P = ‖cartesianBoxAvg m s_prev (ΔF h₀)‖ := by
        intro h₀
        rw [cartesianBoxNorm_eq_avg, ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel (ne_of_gt hP_pos),
          Real.rpow_one]
      have hex_b1 : ∃ b₁ : Fin t, 1 ≤ s_prev b₁ := by
        let q₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk0⟩
        refine ⟨omitIdx q₀.castSucc, Finset.one_le_card.mpr ⟨q₀, by simp⟩⟩
      obtain ⟨b₁, hb₁⟩ := hex_b1
      have hsum_norms :
          (∑ h₀ : ZMod (2 ^ m b₀), ‖cartesianBoxAvg m s_prev (ΔF h₀)‖) / (2 : ℝ) ^ m b₀ =
          ‖cartesianBoxAvg m s_curr F‖ := by
        have hnonneg : ∀ h₀ : ZMod (2 ^ m b₀),
            ∃ r : ℝ, 0 ≤ r ∧ cartesianBoxAvg m s_prev (ΔF h₀) = (r : ℂ) :=
          fun h₀ => D40dBox.cartesianBoxAvg_nonneg_of_pos m s_prev b₁ hb₁ (ΔF h₀)
        choose r hr_nn hr_eq using hnonneg
        rw [havg_id, norm_div, norm_pow, Complex.norm_ofNat]
        congr 1
        simp_rw [hr_eq, Complex.norm_real]
        have hsum_r : ∑ h₀ : ZMod (2 ^ m b₀), (r h₀ : ℂ) = ((∑ h₀ : ZMod (2 ^ m b₀), r h₀ : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hsum_r, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun h₀ _ => hr_nn h₀)]
        exact Finset.sum_congr rfl fun h₀ _ => Real.norm_of_nonneg (hr_nn h₀)
      have hpow_tot :
          ((∑ h₀ : ZMod (2 ^ m b₀), cartesianBoxNorm m s_prev (ΔF h₀)) / (2 : ℝ) ^ m b₀) ^ P ≤
          ‖cartesianBoxAvg m s_curr F‖ := by
        calc ((∑ h₀ : ZMod (2 ^ m b₀), cartesianBoxNorm m s_prev (ΔF h₀)) / (2 : ℝ) ^ m b₀) ^ P
            ≤ (∑ h₀ : ZMod (2 ^ m b₀), (cartesianBoxNorm m s_prev (ΔF h₀)) ^ P) / (2 : ℝ) ^ m b₀ := hpow_le
          _ = (∑ h₀ : ZMod (2 ^ m b₀), ‖cartesianBoxAvg m s_prev (ΔF h₀)‖) / (2 : ℝ) ^ m b₀ := by
                simp_rw [hbox_rpow]
          _ = ‖cartesianBoxAvg m s_curr F‖ := hsum_norms
      have hsum_s_curr : ∑ b : Fin t, s_curr b = (∑ b : Fin t, s_prev b) + 1 := by
        rw [hs_curr_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ b₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ b₀)]
        have hrest : ∑ b ∈ Finset.univ.erase b₀, Function.update s_prev b₀ (s_prev b₀ + 1) b =
            ∑ b ∈ Finset.univ.erase b₀, s_prev b :=
          Finset.sum_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
        rw [hrest]; simp; omega
      have havg_nn : 0 ≤ (∑ h₀ : ZMod (2 ^ m b₀), cartesianBoxNorm m s_prev (ΔF h₀)) / (2 : ℝ) ^ m b₀ :=
        div_nonneg (Finset.sum_nonneg fun _ _ => by rw [cartesianBoxNorm_eq_avg]; positivity) (by positivity)
      calc (∑ h₀ : ZMod (2 ^ m b₀), cartesianBoxNorm m s_prev (ΔF h₀)) / (2 : ℝ) ^ m b₀
          = (((∑ h₀ : ZMod (2 ^ m b₀), cartesianBoxNorm m s_prev (ΔF h₀)) / (2 : ℝ) ^ m b₀) ^ P) ^ (1 / P) := by
              rw [← Real.rpow_mul havg_nn, mul_one_div_cancel (ne_of_gt hP_pos), Real.rpow_one]
        _ ≤ ‖cartesianBoxAvg m s_curr F‖ ^ (1 / P) :=
              Real.rpow_le_rpow (Real.rpow_nonneg havg_nn P) hpow_tot (by positivity)
        _ = (cartesianBoxNorm m s_curr F) ^ 2 := by
              rw [cartesianBoxNorm_eq_avg, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
                hsum_s_curr, pow_succ]
              congr 1; dsimp only [P]; field_simp; ring

/-! ## Section 5: Exceptional row counting, greedy component merging & unconditional `W_fn = 1` sampler -/

/-- Exact exceptional-row bound: for any `A ≥ 1`, slope `γ ≠ 0`, offset `β`, and `0 ≤ ε ≤ 1/2`,
the fraction of `r ∈ range A` with `distInt (γ * r + β) ≤ ε` is at most
`6 * (|γ| + 1 / A + ε + ε / (A * |γ|))`. -/
lemma exceptional_row_count {A : ℕ} (hA : 1 ≤ A) {γ β ε : ℝ}
    (hγ : γ ≠ 0) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    (((range A).filter (fun r : ℕ => distInt (γ * (r : ℝ) + β) ≤ ε)).card : ℝ) / (A : ℝ) ≤
      6 * (|γ| + 1 / (A : ℝ) + ε + ε / ((A : ℝ) * |γ|)) := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hγ_pos : 0 < |γ| := abs_pos.mpr hγ
  set S_bad : Finset ℕ := (range A).filter (fun r : ℕ => distInt (γ * (r : ℝ) + β) ≤ ε)
  have hfibre_le : ∀ k : ℤ,
      ((S_bad.filter (fun r : ℕ => round (γ * (r : ℝ) + β) = k)).card : ℝ) ≤ 2 * ε / |γ| + 1 := by
    intro k
    by_cases hemp : (S_bad.filter (fun r : ℕ => round (γ * (r : ℝ) + β) = k)).Nonempty
    · let rMin := (S_bad.filter (fun r : ℕ => round (γ * (r : ℝ) + β) = k)).min' hemp
      let rMax := (S_bad.filter (fun r : ℕ => round (γ * (r : ℝ) + β) = k)).max' hemp
      have hmin_mem := Finset.min'_mem _ hemp
      have hmax_mem := Finset.max'_mem _ hemp
      have hsub_Icc : S_bad.filter (fun r : ℕ => round (γ * (r : ℝ) + β) = k) ⊆ Finset.Icc rMin rMax := by
        intro r hr
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ r hr, Finset.le_max' _ r hr⟩
      have hmin_le_max : rMin ≤ rMax := Finset.min'_le _ rMax hmax_mem
      have hcard_le : (S_bad.filter (fun r : ℕ => round (γ * (r : ℝ) + β) = k)).card ≤ rMax - rMin + 1 := by
        calc _ ≤ (Finset.Icc rMin rMax).card := Finset.card_le_card hsub_Icc
          _ = rMax + 1 - rMin := Nat.card_Icc rMin rMax
          _ = rMax - rMin + 1 := by omega
      have hmin_d : |(γ * (rMin : ℝ) + β) - (k : ℝ)| ≤ ε := by
        have h1 := (Finset.mem_filter.mp hmin_mem).1
        have h2 := (Finset.mem_filter.mp hmin_mem).2
        simpa [distInt, h2] using (Finset.mem_filter.mp h1).2
      have hmax_d : |(γ * (rMax : ℝ) + β) - (k : ℝ)| ≤ ε := by
        have h1 := (Finset.mem_filter.mp hmax_mem).1
        have h2 := (Finset.mem_filter.mp hmax_mem).2
        simpa [distInt, h2] using (Finset.mem_filter.mp h1).2
      have hdiff_mul : |γ| * ((rMax : ℝ) - (rMin : ℝ)) ≤ 2 * ε := by
        have heq : γ * ((rMax : ℝ) - (rMin : ℝ)) =
            ((γ * (rMax : ℝ) + β) - (k : ℝ)) - ((γ * (rMin : ℝ) + β) - (k : ℝ)) := by ring
        have hnn : 0 ≤ (rMax : ℝ) - (rMin : ℝ) := by
          have : (rMin : ℝ) ≤ (rMax : ℝ) := by exact_mod_cast hmin_le_max
          linarith
        calc |γ| * ((rMax : ℝ) - (rMin : ℝ))
            = |γ * ((rMax : ℝ) - (rMin : ℝ))| := by rw [abs_mul, abs_of_nonneg hnn]
          _ = |((γ * (rMax : ℝ) + β) - (k : ℝ)) - ((γ * (rMin : ℝ) + β) - (k : ℝ))| := by rw [heq]
          _ ≤ |(γ * (rMax : ℝ) + β) - (k : ℝ)| + |(γ * (rMin : ℝ) + β) - (k : ℝ)| := abs_sub _ _
          _ ≤ ε + ε := add_le_add hmax_d hmin_d
          _ = 2 * ε := by ring
      have hdiff_le : (rMax : ℝ) - (rMin : ℝ) ≤ 2 * ε / |γ| :=
        (le_div_iff₀' hγ_pos).mpr hdiff_mul
      have hcard_R : ((S_bad.filter (fun r : ℕ => round (γ * (r : ℝ) + β) = k)).card : ℝ) ≤
          ((rMax - rMin + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
      rw [Nat.cast_add, Nat.cast_sub hmin_le_max, Nat.cast_one] at hcard_R
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
      positivity
  rw [div_le_iff₀ hA_pos]
  by_cases hS_ne : S_bad.Nonempty
  · let Kimg : Finset ℤ := S_bad.image (fun r : ℕ => round (γ * (r : ℝ) + β))
    have hK_ne : Kimg.Nonempty := hS_ne.image _
    let kMin := Kimg.min' hK_ne
    let kMax := Kimg.max' hK_ne
    obtain ⟨r₁, hr₁, hk₁⟩ := Finset.mem_image.mp (Finset.min'_mem Kimg hK_ne)
    obtain ⟨r₂, hr₂, hk₂⟩ := Finset.mem_image.mp (Finset.max'_mem Kimg hK_ne)
    have hK_sub : Kimg ⊆ Finset.Icc kMin kMax := fun k hk =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le _ k hk, Finset.le_max' _ k hk⟩
    have hk_le : kMin ≤ kMax := Finset.min'_le _ kMax (Finset.max'_mem Kimg hK_ne)
    have hd1 : |(γ * (r₁ : ℝ) + β) - (kMin : ℝ)| ≤ ε := by
      simpa [distInt, hk₁] using (Finset.mem_filter.mp hr₁).2
    have hd2 : |(γ * (r₂ : ℝ) + β) - (kMax : ℝ)| ≤ ε := by
      simpa [distInt, hk₂] using (Finset.mem_filter.mp hr₂).2
    have hr1_lt : (r₁ : ℝ) ≤ (A : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1)
    have hr2_lt : (r₂ : ℝ) ≤ (A : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)
    have hdiff_r : |(r₂ : ℝ) - (r₁ : ℝ)| ≤ (A : ℝ) := by
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) r₁, Nat.cast_nonneg (α := ℝ) r₂]
    have hK_span : (kMax : ℝ) - (kMin : ℝ) ≤ |γ| * (A : ℝ) + 2 * ε := by
      have heq : (kMax : ℝ) - (kMin : ℝ) =
          γ * ((r₂ : ℝ) - (r₁ : ℝ)) + ((γ * (r₁ : ℝ) + β) - (kMin : ℝ)) -
          ((γ * (r₂ : ℝ) + β) - (kMax : ℝ)) := by ring
      have h1 : γ * ((r₂ : ℝ) - (r₁ : ℝ)) ≤ |γ| * (A : ℝ) := by
        calc γ * ((r₂ : ℝ) - (r₁ : ℝ))
            ≤ |γ * ((r₂ : ℝ) - (r₁ : ℝ))| := le_abs_self _
          _ = |γ| * |(r₂ : ℝ) - (r₁ : ℝ)| := abs_mul _ _
          _ ≤ |γ| * (A : ℝ) := mul_le_mul_of_nonneg_left hdiff_r (abs_nonneg _)
      have h2 := (abs_le.mp hd1).2
      have h3 := (abs_le.mp hd2).1
      linarith
    have hK_card : (Kimg.card : ℝ) ≤ |γ| * (A : ℝ) + 2 * ε + 1 := by
      have hle_Icc : (Kimg.card : ℝ) ≤ ((Finset.Icc kMin kMax).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hK_sub
      have hIcc : ((Finset.Icc kMin kMax).card : ℝ) = (kMax : ℝ) - (kMin : ℝ) + 1 := by
        rw [Int.card_Icc]
        have hnn : 0 ≤ kMax + 1 - kMin := by omega
        have hcast : ((Int.toNat (kMax + 1 - kMin) : ℕ) : ℝ) = ((kMax + 1 - kMin : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hnn
        rw [hcast]; push_cast; ring
      linarith
    have hcov : S_bad ⊆ Kimg.biUnion (fun k => S_bad.filter (fun r : ℕ => round (γ * (r : ℝ) + β) = k)) := by
      intro r hr
      exact Finset.mem_biUnion.mpr ⟨round (γ * (r : ℝ) + β),
        Finset.mem_image.mpr ⟨r, hr, rfl⟩, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
    have hS_le : (S_bad.card : ℝ) ≤ (Kimg.card : ℝ) * (2 * ε / |γ| + 1) := by
      have hnat : S_bad.card ≤ ∑ k ∈ Kimg, (S_bad.filter (fun r : ℕ => round (γ * (r : ℝ) + β) = k)).card :=
        le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
      have hR : (S_bad.card : ℝ) ≤ ∑ k ∈ Kimg, ((S_bad.filter (fun r : ℕ => round (γ * (r : ℝ) + β) = k)).card : ℝ) := by
        exact_mod_cast hnat
      calc (S_bad.card : ℝ)
          ≤ ∑ k ∈ Kimg, ((S_bad.filter (fun r : ℕ => round (γ * (r : ℝ) + β) = k)).card : ℝ) := hR
        _ ≤ ∑ _k ∈ Kimg, (2 * ε / |γ| + 1) := Finset.sum_le_sum fun k _ => hfibre_le k
        _ = (Kimg.card : ℝ) * (2 * ε / |γ| + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hprod : (S_bad.card : ℝ) ≤ (|γ| * (A : ℝ) + 2 * ε + 1) * (2 * ε / |γ| + 1) :=
      le_trans hS_le (mul_le_mul_of_nonneg_right hK_card (by positivity))
    have h1 : (|γ| * (A : ℝ) + 2 * ε + 1) * (2 * ε / |γ| + 1) =
        2 * ε * (A : ℝ) + |γ| * (A : ℝ) + (4 * ε ^ 2 + 2 * ε) / |γ| + (2 * ε + 1) := by
      field_simp [ne_of_gt hγ_pos] <;> ring
    have h2 : 6 * (|γ| + 1 / (A : ℝ) + ε + ε / ((A : ℝ) * |γ|)) * (A : ℝ) =
        6 * |γ| * (A : ℝ) + 6 + 6 * ε * (A : ℝ) + 6 * ε / |γ| := by
      field_simp [ne_of_gt hA_pos, ne_of_gt hγ_pos] <;> ring
    have h4e2 : 4 * ε ^ 2 + 2 * ε ≤ 6 * ε := by nlinarith
    have hdiv_e : (4 * ε ^ 2 + 2 * ε) / |γ| ≤ 6 * ε / |γ| :=
      div_le_div_of_nonneg_right h4e2 (le_of_lt hγ_pos)
    have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS_ne, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Greedy interval merging: any finite set `S` of intervals `[a, b]` (`a ≤ b`) in `ℕ`
can be merged into a set `M` of at most `S.card` intervals that covers every interval of `S`,
has pairwise gaps strictly greater than `G`, and total width at most
`(∑ p ∈ S, (p.2 - p.1)) + (S.card - M.card) * G`. -/
lemma greedy_merge_exists (G : ℕ) (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, p.1 ≤ p.2) :
    ∃ M : Finset (ℕ × ℕ),
      M.card ≤ S.card ∧
      (∀ p ∈ M, p.1 ≤ p.2) ∧
      (∀ q ∈ S, ∃ p ∈ M, p.1 ≤ q.1 ∧ q.2 ≤ p.2) ∧
      (∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁ ≠ p₂ → p₁.2 + G < p₂.1 ∨ p₂.2 + G < p₁.1) ∧
      (∑ p ∈ M, (p.2 - p.1)) + M.card * G ≤ (∑ p ∈ S, (p.2 - p.1)) + S.card * G := by
  suffices h : ∀ k : ℕ, ∀ S : Finset (ℕ × ℕ), S.card = k → (∀ p ∈ S, p.1 ≤ p.2) →
      ∃ M : Finset (ℕ × ℕ),
        M.card ≤ S.card ∧
        (∀ p ∈ M, p.1 ≤ p.2) ∧
        (∀ q ∈ S, ∃ p ∈ M, p.1 ≤ q.1 ∧ q.2 ≤ p.2) ∧
        (∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁ ≠ p₂ → p₁.2 + G < p₂.1 ∨ p₂.2 + G < p₁.1) ∧
        (∑ p ∈ M, (p.2 - p.1)) + M.card * G ≤ (∑ p ∈ S, (p.2 - p.1)) + S.card * G by
    exact h S.card S rfl hS
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hcard hS
    by_cases hsep : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → p₁.2 + G < p₂.1 ∨ p₂.2 + G < p₁.1
    · exact ⟨S, le_rfl, hS, fun q hq => ⟨q, hq, le_rfl, le_rfl⟩, hsep, le_rfl⟩
    · push_neg at hsep
      obtain ⟨p₁, hp₁, p₂, hp₂, hne, h1, h2⟩ := hsep
      let pNew : ℕ × ℕ := (min p₁.1 p₂.1, max p₁.2 p₂.2)
      let S' : Finset (ℕ × ℕ) := insert pNew ((S.erase p₁).erase p₂)
      have hp₂_mem : p₂ ∈ S.erase p₁ := Finset.mem_erase.mpr ⟨hne.symm, hp₂⟩
      have hcard_er : ((S.erase p₁).erase p₂).card + 2 = S.card := by
        have h1' := Finset.card_erase_add_one hp₂_mem
        have h2' := Finset.card_erase_add_one hp₁
        omega
      have hcard_S' : S'.card < S.card := by
        dsimp only [S']
        rw [Finset.card_insert_eq_ite]
        split_ifs <;> omega
      have hS' : ∀ p ∈ S', p.1 ≤ p.2 := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · have := hS p₁ hp₁; dsimp only [pNew]; omega
        · exact hS p (Finset.erase_subset _ _ (Finset.erase_subset _ _ hp'))
      have hwidth_merge : (pNew.2 - pNew.1) + G ≤ (p₁.2 - p₁.1) + (p₂.2 - p₂.1) + 2 * G := by
        have hp1 := hS p₁ hp₁
        have hp2 := hS p₂ hp₂
        dsimp only [pNew]
        omega
      have hsum_er : (∑ p ∈ S, (p.2 - p.1)) =
          (p₁.2 - p₁.1) + (p₂.2 - p₂.1) + ∑ p ∈ (S.erase p₁).erase p₂, (p.2 - p.1) := by
        rw [← Finset.add_sum_erase S (fun p => p.2 - p.1) hp₁,
            ← Finset.add_sum_erase (S.erase p₁) (fun p => p.2 - p.1) hp₂_mem]
        omega
      have hsum_S' : (∑ p ∈ S', (p.2 - p.1)) + S'.card * G ≤
          (∑ p ∈ S, (p.2 - p.1)) + S.card * G := by
        dsimp only [S']
        by_cases hmem : pNew ∈ (S.erase p₁).erase p₂
        · rw [Finset.insert_eq_of_mem hmem]
          have : ((S.erase p₁).erase p₂).card ≤ S.card := by omega
          nlinarith [hsum_er]
        · rw [Finset.sum_insert hmem, Finset.card_insert_eq_ite, if_neg hmem]
          rw [hsum_er]
          have : (((S.erase p₁).erase p₂).card + 1) * G + G = S.card * G := by
            rw [← hcard_er]; ring
          nlinarith [hwidth_merge]
      obtain ⟨M, hM_card, hM_wf, hM_cov, hM_sep, hM_sum⟩ :=
        ih S'.card (by omega) S' rfl hS'
      refine ⟨M, le_trans hM_card (le_of_lt hcard_S'), hM_wf, ?_, hM_sep, le_trans hM_sum hsum_S'⟩
      intro q hq
      by_cases hq1 : q = p₁
      · subst hq1
        obtain ⟨p, hpM, hlo, hhi⟩ := hM_cov pNew (Finset.mem_insert_self _ _)
        exact ⟨p, hpM, le_trans hlo (min_le_left _ _), le_trans (le_max_left _ _) hhi⟩
      · by_cases hq2 : q = p₂
        · subst hq2
          obtain ⟨p, hpM, hlo, hhi⟩ := hM_cov pNew (Finset.mem_insert_self _ _)
          exact ⟨p, hpM, le_trans hlo (min_le_right _ _), le_trans (le_max_right _ _) hhi⟩
        · exact hM_cov q (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hq2, Finset.mem_erase.mpr ⟨hq1, hq⟩⟩))

/-- Geometric sum of powers of two (repair helper, Q9117). -/
theorem q_geom_sum (M : ℕ) : ∑ k ∈ Finset.range M, 2 ^ k = 2 ^ M - 1 := by
  induction M with
  | zero => simp
  | succ k ihk =>
    rw [Finset.sum_range_succ, ihk, pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num); omega

/-- Bits of a sum of distinct powers of two (copied from Box.lean, where it is private; Q9117). -/
theorem q_testBit_range_sum (N : ℕ) (f : ℕ → Bool) (r : ℕ) :
    (∑ k ∈ Finset.range N, if f k then 2 ^ k else 0).testBit r =
      if r < N then f r else false := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    set S := ∑ k ∈ Finset.range N, if f k then 2 ^ k else 0
    have hS_lt : S < 2 ^ N := by
      have hgeom : ∀ M : ℕ, ∑ k ∈ Finset.range M, 2 ^ k = 2 ^ M - 1 := by
        intro M; induction M with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, ihk, pow_succ]
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num); omega
      have hle : S ≤ ∑ k ∈ Finset.range N, 2 ^ k :=
        Finset.sum_le_sum fun k _ => by split_ifs <;> simp
      have hN := hgeom N
      have h1 : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num); omega
    by_cases hrN : r < N
    · rw [if_pos (Nat.lt_succ_of_lt hrN)]
      have hbit : (S + (if f N then 2 ^ N else 0)).testBit r = S.testBit r := by
        cases hfN : f N
        · simp
        · simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
          have hpow : 2 ^ N = 2 ^ (N - r) * 2 ^ r := by rw [← pow_add]; congr 1; omega
          rw [hpow, Nat.add_mul_div_right _ _ (by positivity)]
          obtain ⟨c, hc⟩ := dvd_pow_self 2 (show N - r ≠ 0 by omega)
          rw [hc, Nat.add_mul_mod_self_left]
      rw [hbit, ih, if_pos hrN]
    · by_cases hreq : r = N
      · subst hreq
        rw [if_pos (Nat.lt_succ_self r)]
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
        cases hf : f r
        · simp [Nat.div_eq_of_lt hS_lt]
        · simp only [↓reduceIte]
          rw [show S + 2 ^ r = S + 1 * 2 ^ r by ring,
            Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hS_lt]; rfl
      · rw [if_neg (show ¬ (r < N + 1) by omega)]
        have htot_lt : S + (if f N then 2 ^ N else 0) < 2 ^ (N + 1) := by
          rw [pow_succ]
          by_cases hfN : f N = true
          · simp [hfN]; omega
          · simp [hfN]; have : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by norm_num); omega
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le htot_lt
          (Nat.pow_le_pow_right (by norm_num) (show N + 1 ≤ r by omega)))

/-- Helper: reconstruct an `m`-bit integer from its bits `Fin m → Bool`. -/
private def bitsToNat (m : ℕ) (f : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if f i then 2 ^ i.val else 0

private lemma bitsToNat_lt (m : ℕ) (f : Fin m → Bool) : bitsToNat m f < 2 ^ m := by
  unfold bitsToNat
  have hgeom : ∑ i : Fin m, 2 ^ i.val = 2 ^ m - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k)]; exact q_geom_sum m
  have hle : (∑ i : Fin m, if f i then 2 ^ i.val else 0) ≤ ∑ i : Fin m, 2 ^ i.val :=
    Finset.sum_le_sum fun i _ => by split_ifs <;> simp
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  omega

private lemma bitsToNat_testBit (m : ℕ) (f : Fin m → Bool) (k : ℕ) :
    (bitsToNat m f).testBit k = if hk : k < m then f ⟨k, hk⟩ else false := by
  unfold bitsToNat
  have hgen : ∀ (N : ℕ) (g : ℕ → Bool) (k : ℕ),
      (∑ r ∈ range N, if g r then 2 ^ r else 0).testBit k =
        if k < N then g k else false := fun N g k => q_testBit_range_sum N g k
  have hsum_eq : (∑ i : Fin m, if f i then 2 ^ i.val else 0) =
      ∑ r ∈ range m, if (if hr : r < m then f ⟨r, hr⟩ else false) then 2 ^ r else 0 := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  rw [hsum_eq, hgen m _ k]
  by_cases hk : k < m <;> simp [hk]

/-- `(q * B + r) / B = q + r / B` (repair helper, Q9117: `Nat.mul_add_div` now has `B * q`). -/
theorem q_mul_add_div' {B : ℕ} (hB : 0 < B) (q r : ℕ) : (q * B + r) / B = q + r / B := by
  rw [Nat.mul_comm]; exact Nat.mul_add_div hB q r

set_option maxHeartbeats 1600000 in
/-- Unconditional proof of the `W_fn = fun _ => 1` case of `DigitSums.H1A.InternalSpecs.prop_sampler`
with the explicit computable functions `samplerW` and `samplerK`. -/
theorem prop_sampler_const_one :
    ∀ (D mκ b₀ S : ℕ), 2 ≤ D →
      let κ : ℝ := 1 / ((mκ : ℝ) + 5)
      let w : ℝ := 1 / ((samplerW (Nat.pair D mκ) : ℝ) + 1)
      let M_const : ℝ := (samplerK (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1
      ∀ (n b l : ℕ) (lo hi : Fin b → ℕ),
        1 ≤ n → b ≤ b₀ → 1 ≤ l → (l : ℝ) ≤ w * (n : ℝ) + 1 → 2 * l ≤ n →
        (∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n ∧ ((hi j - lo j : ℕ) : ℝ) ≤ w * (n : ℝ) + 1) →
        (∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j) →
        ∀ (E : ℕ → ℂ) (M₀ M u : ℝ),
          0 ≤ M₀ → 0 ≤ M → 0 ≤ u → u ≤ 1 →
          (∀ m ∈ range (2 ^ n), m % 2 = 1 → ‖E m‖ ≤ M₀) →
          (∀ z ∈ cells n l,
            ∃ (ι : Finset ℕ) (coeff : ℕ → ℂ)
              (distT : ℕ → BlockTable lo hi)
              (numOther : ℕ → ℕ)
              (otherT : ∀ α : ℕ, Fin (numOther α) → BlockTable lo hi),
              (∑ α ∈ ι, ‖coeff α‖ ≤ M) ∧
              (∀ α ∈ ι,
                1 ≤ (distT α).t ∧
                BlockTableValid D (distT α) ∧
                (1 + numOther α ≤ S / 2) ∧
                (∀ r : Fin (distT α).t,
                  let j := (distT α).idx r
                  lo j < hi j ∧
                  κ * (n : ℝ) ≤ (lo j : ℝ) ∧
                  (hi j : ℝ) ≤ (1 - κ) * (n : ℝ)) ∧
                (∀ q : Fin (numOther α),
                  BlockTableValid D (otherT α q) ∧
                  ∃ r : Fin (distT α).t,
                    ∀ r' : Fin (otherT α q).t, (otherT α q).idx r' ≠ (distT α).idx r) ∧
                (∀ s : Fin (distT α).t → ℕ,
                  (∀ r, 2 ≤ s r ∧ s r ≤ S + 2 * D) →
                  cartesianBoxNorm (fun r => hi ((distT α).idx r) - lo ((distT α).idx r))
                    s (distT α).val ≤ u)) ∧
              (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n l m = z →
                E m = ∑ α ∈ ι, coeff α * evalBlockTable (distT α) m *
                  ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m)) →
          ∀ (L U : ℕ), 1 ≤ L → L ≤ U → U ≤ 2 ^ n →
            ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                ((1 : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n‖ ≤
              M_const * (n : ℝ) ^ M_const *
                (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const)) := by
  intro D mκ b₀ S hD κ w M_const n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
    E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU
  have hM_ge65 : (65 : ℝ) ≤ M_const := by
    dsimp only [M_const]
    have : (64 : ℝ) ≤ (samplerK (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) := by
      unfold samplerK; exact_mod_cast le_max_right _ _
    linarith
  by_cases hn_small : (n : ℝ) ≤ M_const
  · exact le_trans
      (sampler_trivial_bound hn E M₀ hM₀ hE_bd (fun _ => (1 : ℝ)) (Or.inr rfl))
      (small_n_absorption hn hn_small (by linarith) hM₀ hM hu0)
  · push_neg at hn_small
    have hWd_ge : 50 * (mκ + 5) ≤ samplerW (Nat.pair D mκ) := by
      unfold samplerW samplerFbudget
      simp only [Nat.unpair_pair]
      have h1 : 1 ≤ 8 * (D + 1) := by omega
      have h2 : 0 < samplerMmerge D := by unfold samplerMmerge samplerGamma; positivity
      have h3 : ∀ y : ℕ, 50 * (mκ + 5) ≤ max (50 * (mκ + 5)) y := fun y => le_max_left _ _
      first
        | exact le_trans (h3 _) (Nat.le_mul_of_pos_left _ (by positivity))
        | (apply le_trans (h3 _); apply Nat.le_mul_of_pos_left; positivity)
    have hM_ge_Wd : 4 * (samplerW (Nat.pair D mκ) + 1) ≤
        samplerK (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) := by
      unfold samplerK
      simp only [Nat.unpair_pair]
      have hpow : 1 ≤ 2 ^ (S + 2 * D + 4) := Nat.one_le_pow _ 2 (by norm_num)
      have hle : 4 * (samplerW (Nat.pair D mκ) + 1) ≤
          4 * (samplerW (Nat.pair D mκ) + 1) * 2 ^ (S + 2 * D + 4) :=
        Nat.le_mul_of_pos_right _ hpow
      exact le_trans (by omega) (le_max_left _ _)
    have hM_ge_mκ : (2 * ((mκ : ℝ) + 5)) ≤ M_const := by
      have : 2 * (mκ + 5) ≤ samplerK (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) := by omega
      have hR : (2 * (mκ + 5) : ℝ) ≤ (samplerK (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) := by
        exact_mod_cast this
      dsimp only [M_const]; linarith
    have hn_ge_mκ : 200 * (mκ + 5) < n := by
      have h1 : 200 * (mκ + 5) ≤ samplerK (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) := by omega
      have hR : (200 * (mκ + 5) : ℝ) ≤ M_const := by
        have : (200 * (mκ + 5) : ℝ) ≤ (samplerK (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) := by
          exact_mod_cast h1
        dsimp only [M_const]; linarith
      have : (200 * (mκ + 5) : ℝ) < (n : ℝ) := lt_of_le_of_lt hR hn_small
      exact_mod_cast this
    set l' : ℕ := n / (2 * (mκ + 5))
    have hl'_le_half_kn : (l' : ℝ) ≤ (κ / 2) * (n : ℝ) := by
      have hdiv : l' * (2 * (mκ + 5)) ≤ n := Nat.div_mul_le_self n (2 * (mκ + 5))
      have hR : (l' : ℝ) * (2 * ((mκ : ℝ) + 5)) ≤ (n : ℝ) := by exact_mod_cast hdiv
      dsimp only [κ]
      have hpos : (0 : ℝ) < (mκ : ℝ) + 5 := by positivity
      rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hl_le_l' : l ≤ l' := by
      have hw_le : w ≤ 1 / (50 * ((mκ : ℝ) + 5)) := by
        dsimp only [w]
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have : (50 * (mκ + 5) : ℝ) ≤ (samplerW (Nat.pair D mκ) : ℝ) := by exact_mod_cast hWd_ge
        linarith
      have hl_lt : (l : ℝ) ≤ (n : ℝ) / (50 * ((mκ : ℝ) + 5)) + 1 := by
        calc (l : ℝ) ≤ w * (n : ℝ) + 1 := hlw
          _ ≤ (1 / (50 * ((mκ : ℝ) + 5))) * (n : ℝ) + 1 := by nlinarith
          _ = (n : ℝ) / (50 * ((mκ : ℝ) + 5)) + 1 := by ring
      have hl'_gt : (n : ℝ) / (2 * ((mκ : ℝ) + 5)) - 1 < (l' : ℝ) := by
        have hlt := Nat.lt_mul_div_succ n (show 0 < 2 * (mκ + 5) by omega)
        have hR : (n : ℝ) < (2 * ((mκ : ℝ) + 5)) * ((l' : ℝ) + 1) := by exact_mod_cast hlt
        have hpos : (0 : ℝ) < 2 * ((mκ : ℝ) + 5) := by positivity
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]; linarith
      have hgap : (n : ℝ) / (50 * ((mκ : ℝ) + 5)) + 2 ≤ (n : ℝ) / (2 * ((mκ : ℝ) + 5)) := by
        have hpos : (0 : ℝ) < (mκ : ℝ) + 5 := by positivity
        have hnR : (200 * ((mκ : ℝ) + 5)) < (n : ℝ) := by exact_mod_cast hn_ge_mκ
        have h1 : (n : ℝ) / (2 * ((mκ : ℝ) + 5)) - (n : ℝ) / (50 * ((mκ : ℝ) + 5)) =
            24 * (n : ℝ) / (50 * ((mκ : ℝ) + 5)) := by field_simp [ne_of_gt hpos]; ring
        have h2 : (2 : ℝ) ≤ 24 * (n : ℝ) / (50 * ((mκ : ℝ) + 5)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      have : (l : ℝ) < (l' : ℝ) + 1 := by linarith
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this : l < l' + 1)
    have h2l'_le_n : 2 * l' ≤ n := by
      have : l' * (2 * (mκ + 5)) ≤ n := Nat.div_mul_le_self n (2 * (mκ + 5))
      have : 2 ≤ 2 * (mκ + 5) := by omega
      nlinarith
    have hll'_le_n : l + l' ≤ n := by omega
    set B : ℕ := 2 ^ (n - l')
    have hB_pos : 0 < B := by positivity
    let isInt : ℕ → Prop := fun q => L ≤ q * B ∧ (q + 1) * B ≤ U
    let isBdy : ℕ → Prop := fun q => q = L / B ∨ q = U / B
    have hm_int_or_bdy : ∀ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
        isInt (m / B) ∨ isBdy (m / B) := by
      intro m hm
      have hm' := (Finset.mem_filter.mp hm).2
      have hdiv := Nat.div_add_mod m B
      have hmod := Nat.mod_lt m hB_pos
      by_cases h1 : L ≤ (m / B) * B
      · by_cases h2 : (m / B + 1) * B ≤ U
        · exact Or.inl ⟨h1, h2⟩
        · right; right
          have hle : m / B * B ≤ m := Nat.div_mul_le_self m B
          exact (Nat.div_eq_of_lt_le (le_trans hle hm'.2.1.le) (not_le.mp h2)).symm
      · right; left
        have hlt := Nat.lt_div_mul_add (a := m) hB_pos
        exact (Nat.div_eq_of_lt_le (not_le.mp h1).le (by nlinarith [hm'.1])).symm
    let S_all : Finset ℕ := (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1)
    let S_int : Finset ℕ := S_all.filter (fun m => isInt (m / B))
    let S_bdy : Finset ℕ := S_all.filter (fun m => ¬ isInt (m / B))
    have hS_split : ∑ m ∈ S_all, ((1 : ℝ) : ℂ) * E m =
        (∑ m ∈ S_int, E m) + (∑ m ∈ S_bdy, E m) := by
      have h1 : ∑ m ∈ S_all, ((1 : ℝ) : ℂ) * E m = ∑ m ∈ S_all, E m :=
        Finset.sum_congr rfl fun _ _ => by simp
      rw [h1, ← Finset.sum_filter_add_sum_filter_not S_all (fun m => isInt (m / B)) E]
    have hbdy_card : S_bdy.card ≤ 2 * B := by
      let Bset : Finset ℕ :=
        ({L / B, U / B} : Finset ℕ).biUnion (fun q => (range B).image (fun r => q * B + r))
      have hsub : S_bdy ⊆ Bset := by
        intro m hm
        have hm' := Finset.mem_filter.mp hm
        have hor := hm_int_or_bdy m hm'.1
        have hbdy : isBdy (m / B) := hor.resolve_left hm'.2
        refine Finset.mem_biUnion.mpr ⟨m / B, by simpa [isBdy] using hbdy, ?_⟩
        refine Finset.mem_image.mpr ⟨m % B, Finset.mem_range.mpr (Nat.mod_lt m hB_pos), ?_⟩
        have := Nat.div_add_mod m B; linarith
      calc S_bdy.card ≤ Bset.card := Finset.card_le_card hsub
        _ ≤ ∑ q ∈ ({L / B, U / B} : Finset ℕ), ((range B).image (fun r => q * B + r)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ ({L / B, U / B} : Finset ℕ), B :=
            Finset.sum_le_sum fun _ _ => le_trans Finset.card_image_le (by simp)
        _ = ({L / B, U / B} : Finset ℕ).card * B := by simp
        _ ≤ 2 * B := Nat.mul_le_mul_right B (by
            rw [Finset.card_insert_eq_ite]; split_ifs <;> simp)
    have hbdy_bd : ‖(∑ m ∈ S_bdy, E m) / (2 : ℂ) ^ n‖ ≤ 4 * M₀ * (2 : ℝ) ^ (-(n : ℝ) / M_const) := by
      rw [norm_div, norm_pow, Complex.norm_ofNat]
      have h1 : ‖∑ m ∈ S_bdy, E m‖ ≤ (2 * B : ℝ) * M₀ := by
        calc ‖∑ m ∈ S_bdy, E m‖ ≤ ∑ m ∈ S_bdy, ‖E m‖ := norm_sum_le _ _
          _ ≤ ∑ _m ∈ S_bdy, M₀ := Finset.sum_le_sum fun m hm => by
              have hm1 := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
              exact hE_bd m hm1.1 hm1.2.2.2
          _ = (S_bdy.card : ℝ) * M₀ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * B : ℝ) * M₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hbdy_card) hM₀
      have hdiv_B : (2 * (B : ℝ)) / (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (-(l' : ℝ)) := by
        dsimp only [B]
        have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - l') * (2 : ℝ) ^ l' := by
          rw [← pow_add]; congr 1; omega
        rw [Nat.cast_pow, Nat.cast_ofNat, hpow, Real.rpow_neg (by norm_num), Real.rpow_natCast]
        have h21 : (2 : ℝ) ^ (n - l') ≠ 0 := by positivity
        have h22 : (2 : ℝ) ^ l' ≠ 0 := by positivity
        field_simp [h21, h22]
      have hl'_ge : (n : ℝ) / M_const - 1 ≤ (l' : ℝ) := by
        have hlt := Nat.lt_mul_div_succ n (show 0 < 2 * (mκ + 5) by omega)
        have hR : (n : ℝ) < (2 * ((mκ : ℝ) + 5)) * ((l' : ℝ) + 1) := by exact_mod_cast hlt
        have hpos : (0 : ℝ) < 2 * ((mκ : ℝ) + 5) := by positivity
        have h1' : (n : ℝ) / (2 * ((mκ : ℝ) + 5)) - 1 ≤ (l' : ℝ) := by
          rw [sub_le_iff_le_add, div_le_iff₀ hpos]; linarith
        have h2' : (n : ℝ) / M_const ≤ (n : ℝ) / (2 * ((mκ : ℝ) + 5)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg n) hpos hM_ge_mκ
        linarith
      have h2pow_le : (2 : ℝ) ^ (-(l' : ℝ)) ≤ 2 * (2 : ℝ) ^ (-(n : ℝ) / M_const) := by
        have hexp : -(l' : ℝ) ≤ 1 + -(n : ℝ) / M_const := by rw [neg_div]; linarith
        calc (2 : ℝ) ^ (-(l' : ℝ))
            ≤ (2 : ℝ) ^ (1 + -(n : ℝ) / M_const) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = 2 * (2 : ℝ) ^ (-(n : ℝ) / M_const) := by
              rw [Real.rpow_add (by norm_num), Real.rpow_one]
      calc ‖∑ m ∈ S_bdy, E m‖ / (2 : ℝ) ^ n
          ≤ ((2 * (B : ℝ)) * M₀) / (2 : ℝ) ^ n := div_le_div_of_nonneg_right h1 (by positivity)
        _ = ((2 * (B : ℝ)) / (2 : ℝ) ^ n) * M₀ := by ring
        _ = 2 * (2 : ℝ) ^ (-(l' : ℝ)) * M₀ := by rw [hdiv_B]
        _ ≤ 2 * (2 * (2 : ℝ) ^ (-(n : ℝ) / M_const)) * M₀ := by nlinarith [hM₀]
        _ = 4 * M₀ * (2 : ℝ) ^ (-(n : ℝ) / M_const) := by ring
    have hint_bd : ‖(∑ m ∈ S_int, E m) / (2 : ℂ) ^ n‖ ≤ M * Real.sqrt u := by
      let Q_int : Finset ℕ := (range (2 ^ l')).filter isInt
      let Z_odd : Finset ℕ := (range (2 ^ l)).filter (fun z => z % 2 = 1)
      let mkM : ℕ → ℕ → ℕ → ℕ := fun q zLo mMid => q * B + mMid * 2 ^ l + zLo
      have hS_int_sum : ∑ m ∈ S_int, E m =
          ∑ q ∈ Q_int, ∑ zLo ∈ Z_odd, ∑ mMid ∈ range (2 ^ (n - l' - l)), E (mkM q zLo mMid) := by
        rw [← Finset.sum_product', ← Finset.sum_product']
        symm
        refine Finset.sum_bij (fun p _ => mkM p.1.1 p.1.2 p.2) ?_ ?_ ?_ ?_
        · rintro ⟨⟨q, zLo⟩, mMid⟩ hp
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Q_int, Z_odd] at hp
          rcases hp with ⟨⟨⟨hq_lt, hq_int⟩, ⟨hz_lt, hz_odd⟩⟩, hm_lt⟩
          have hpowB : 2 ^ (n - l' - l) * 2 ^ l = B := by
            dsimp only [B]; rw [← pow_add]; congr 1; omega
          have hbot_lt : mMid * 2 ^ l + zLo < B := by nlinarith
          have hm_lt_2n : mkM q zLo mMid < 2 ^ n := by
            dsimp only [mkM]
            have h2n : 2 ^ l' * B = 2 ^ n := by dsimp only [B]; rw [← pow_add]; congr 1; omega
            nlinarith
          have hdiv_eq : mkM q zLo mMid / B = q := by
            dsimp only [mkM]
            rw [add_assoc, q_mul_add_div' hB_pos, Nat.div_eq_of_lt hbot_lt, add_zero]
          have hmod2 : mkM q zLo mMid % 2 = 1 := by
            dsimp only [mkM]
            obtain ⟨c1, hc1⟩ := dvd_pow_self 2 (show n - l' ≠ 0 by omega)
            obtain ⟨c2, hc2⟩ := dvd_pow_self 2 (show l ≠ 0 by omega)
            change (q * 2 ^ (n - l') + mMid * 2 ^ l + zLo) % 2 = 1
            rw [hc1, hc2, show q * (2 * c1) + mMid * (2 * c2) + zLo = zLo + 2 * (q * c1 + mMid * c2) by ring,
              Nat.add_mul_mod_self_left]
            omega
          simp only [S_int, S_all, Finset.mem_filter, Finset.mem_range]
          have e2 : B = 2 ^ (n - l') := rfl
          exact ⟨⟨hm_lt_2n, by dsimp only [mkM]; nlinarith [hq_int.1],
                  by dsimp only [mkM]; nlinarith [hq_int.2, hbot_lt], hmod2⟩,
                by rw [hdiv_eq]; exact hq_int⟩
        · rintro ⟨⟨q₁, z₁⟩, m₁⟩ hp₁ ⟨⟨q₂, z₂⟩, m₂⟩ hp₂ heq
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Q_int, Z_odd] at hp₁ hp₂
          have hpowB : 2 ^ (n - l' - l) * 2 ^ l = B := by
            dsimp only [B]; rw [← pow_add]; congr 1; omega
          have hb1 : m₁ * 2 ^ l + z₁ < B := by nlinarith
          have hb2 : m₂ * 2 ^ l + z₂ < B := by nlinarith
          have hq_eq : q₁ = q₂ := by
            have h1 : mkM q₁ z₁ m₁ / B = q₁ := by
              dsimp only [mkM]; rw [add_assoc, q_mul_add_div' hB_pos, Nat.div_eq_of_lt hb1, add_zero]
            have h2 : mkM q₂ z₂ m₂ / B = q₂ := by
              dsimp only [mkM]; rw [add_assoc, q_mul_add_div' hB_pos, Nat.div_eq_of_lt hb2, add_zero]
            rw [← h1, heq, h2]
          subst hq_eq
          have hbot_eq : m₁ * 2 ^ l + z₁ = m₂ * 2 ^ l + z₂ := by dsimp only [mkM] at heq; omega
          have h2l_pos : 0 < 2 ^ l := by positivity
          have hm_eq : m₁ = m₂ := by
            have h1 : (m₁ * 2 ^ l + z₁) / 2 ^ l = m₁ := by
              rw [q_mul_add_div' h2l_pos, Nat.div_eq_of_lt hp₁.1.2.1, add_zero]
            have h2 : (m₂ * 2 ^ l + z₂) / 2 ^ l = m₂ := by
              rw [q_mul_add_div' h2l_pos, Nat.div_eq_of_lt hp₂.1.2.1, add_zero]
            rw [← h1, hbot_eq, h2]
          subst hm_eq
          have hz_eq : z₁ = z₂ := by omega
          subst hz_eq; rfl
        · intro m hm
          simp only [S_int, S_all, Finset.mem_filter, Finset.mem_range] at hm
          rcases hm with ⟨⟨hm_lt, hmL, hmU, hm_odd⟩, hm_int⟩
          let q := m / B
          let zLo := m % 2 ^ l
          let mMid := (m % B) / 2 ^ l
          refine ⟨((q, zLo), mMid), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Q_int, Z_odd]
            have hq_lt : q < 2 ^ l' := by
              dsimp only [q]
              have h2n : 2 ^ n = B * 2 ^ l' := by dsimp only [B]; rw [← pow_add]; congr 1; omega
              exact Nat.div_lt_of_lt_mul (by linarith)
            have hz_odd : zLo % 2 = 1 := by
              have hd : 2 ∣ 2 ^ l := dvd_pow_self 2 (by omega)
              dsimp only [zLo]; rw [Nat.mod_mod_of_dvd m hd]; exact hm_odd
            have hmMid_lt : mMid < 2 ^ (n - l' - l) := by
              dsimp only [mMid]
              have hpowB : B = 2 ^ l * 2 ^ (n - l' - l) := by
                dsimp only [B]; rw [← pow_add]; congr 1; omega
              exact Nat.div_lt_of_lt_mul (by rw [← hpowB]; exact Nat.mod_lt m hB_pos)
            exact ⟨⟨⟨hq_lt, hm_int⟩, ⟨Nat.mod_lt m (by positivity), hz_odd⟩⟩, hmMid_lt⟩
          · dsimp only [mkM, q, zLo, mMid]
            have hdvd : 2 ^ l ∣ B := Nat.pow_dvd_pow 2 (by omega)
            have hmod_eq : (m % B) % 2 ^ l = m % 2 ^ l := Nat.mod_mod_of_dvd m hdvd
            have h1 := Nat.div_add_mod (m % B) (2 ^ l)
            have h2 := Nat.div_add_mod m B
            rw [hmod_eq] at h1
            linarith
        · intro _ _; rfl
      have hper_block : ∀ q ∈ Q_int, ∀ zLo ∈ Z_odd,
          ‖(∑ mMid ∈ range (2 ^ (n - l' - l)), E (mkM q zLo mMid)) / (2 : ℂ) ^ (n - l' - l)‖ ≤
            M * u := by
        intro q hq zLo hzLo
        have hq' := Finset.mem_filter.mp hq
        have hz' := Finset.mem_filter.mp hzLo
        have hq_lt : q < 2 ^ l' := Finset.mem_range.mp hq'.1
        have hz_lt : zLo < 2 ^ l := Finset.mem_range.mp hz'.1
        have hz_odd : zLo % 2 = 1 := hz'.2
        let z : Label := (zLo, q / 2 ^ (l' - l))
        have hmkM_props : ∀ mMid < 2 ^ (n - l' - l),
            mkM q zLo mMid ∈ range (2 ^ n) ∧
            mkM q zLo mMid % 2 = 1 ∧
            label n l (mkM q zLo mMid) = z := by
          intro mMid hmMid
          have hpowB : 2 ^ (n - l' - l) * 2 ^ l = B := by dsimp only [B]; rw [← pow_add]; congr 1; omega
          have hbot_lt : mMid * 2 ^ l + zLo < B := by nlinarith
          have h2n : 2 ^ l' * B = 2 ^ n := by dsimp only [B]; rw [← pow_add]; congr 1; omega
          have hm_lt : mkM q zLo mMid < 2 ^ n := by dsimp only [mkM]; nlinarith
          have hm_odd : mkM q zLo mMid % 2 = 1 := by
            dsimp only [mkM]
            obtain ⟨c1, hc1⟩ := dvd_pow_self 2 (show n - l' ≠ 0 by omega)
            obtain ⟨c2, hc2⟩ := dvd_pow_self 2 (show l ≠ 0 by omega)
            change (q * 2 ^ (n - l') + mMid * 2 ^ l + zLo) % 2 = 1
            rw [hc1, hc2, show q * (2 * c1) + mMid * (2 * c2) + zLo = zLo + 2 * (q * c1 + mMid * c2) by ring,
              Nat.add_mul_mod_self_left]
            omega
          have hlab : label n l (mkM q zLo mMid) = z := by
            unfold label
            ext
            · dsimp only [mkM, z]
              have hdvd : 2 ^ l ∣ B := Nat.pow_dvd_pow 2 (by omega)
              obtain ⟨c, hc⟩ := hdvd
              rw [hc, show q * (2 ^ l * c) + mMid * 2 ^ l + zLo = zLo + (q * c + mMid) * 2 ^ l by ring,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz_lt]
            · dsimp only [mkM, z]
              have hpow : 2 ^ (n - l) = B * 2 ^ (l' - l) := by
                dsimp only [B]; rw [← pow_add]; congr 1; omega
              rw [hpow, ← Nat.div_div_eq_div_mul, add_assoc, q_mul_add_div' hB_pos,
                Nat.div_eq_of_lt hbot_lt, add_zero]
          exact ⟨Finset.mem_range.mpr hm_lt, hm_odd, hlab⟩
        have hz_mem : z ∈ cells n l := by
          unfold cells
          have h0 := hmkM_props 0 (by positivity)
          exact Finset.mem_image.mpr ⟨mkM q zLo 0, h0.1, h0.2.2⟩
        obtain ⟨ι, coeff, distT, numOther, otherT, hcoeff_sum, hα_spec, hE_eq⟩ := hE_decomp z hz_mem
        have hrew : ∑ mMid ∈ range (2 ^ (n - l' - l)), E (mkM q zLo mMid) =
            ∑ α ∈ ι, coeff α *
              ∑ mMid ∈ range (2 ^ (n - l' - l)),
                evalBlockTable (distT α) (mkM q zLo mMid) *
                  ∏ r : Fin (numOther α), evalBlockTable (otherT α r) (mkM q zLo mMid) := by
          have hpt : ∀ mMid ∈ range (2 ^ (n - l' - l)),
              E (mkM q zLo mMid) = ∑ α ∈ ι, coeff α *
                (evalBlockTable (distT α) (mkM q zLo mMid) *
                  ∏ r : Fin (numOther α), evalBlockTable (otherT α r) (mkM q zLo mMid)) := by
            intro mMid hmMid
            have hp := hmkM_props mMid (Finset.mem_range.mp hmMid)
            rw [hE_eq _ hp.1 hp.2.1 hp.2.2]
            exact Finset.sum_congr rfl fun α _ => by ring
          rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ => (Finset.mul_sum _ _ _).symm
        rw [hrew, Finset.sum_div]
        have hper_α : ∀ α ∈ ι,
            ‖(∑ mMid ∈ range (2 ^ (n - l' - l)),
                evalBlockTable (distT α) (mkM q zLo mMid) *
                  ∏ r : Fin (numOther α), evalBlockTable (otherT α r) (mkM q zLo mMid)) /
              (2 : ℂ) ^ (n - l' - l)‖ ≤ u := by
          intro α hα
          obtain ⟨ht1, hdist_val, hnumO, hdist_geom, hother_spec, hbox_u⟩ := hα_spec α hα
          let t := (distT α).t
          let idx := (distT α).idx
          let m_dist : Fin t → ℕ := fun r => hi (idx r) - lo (idx r)
          have hdist_in_mid : ∀ r : Fin t, l ≤ lo (idx r) ∧ hi (idx r) ≤ n - l' := by
            intro r
            obtain ⟨hlt, hlo_ge, hhi_le⟩ := hdist_geom r
            have h1 : (l' : ℝ) ≤ (lo (idx r) : ℝ) := by
              have : (κ / 2) * (n : ℝ) ≤ κ * (n : ℝ) := by
                have : 0 ≤ κ * (n : ℝ) := by dsimp only [κ]; positivity
                linarith
              linarith
            have h2 : (hi (idx r) : ℝ) + (l' : ℝ) ≤ (n : ℝ) := by
              have : (κ / 2) * (n : ℝ) ≤ κ * (n : ℝ) := by
                have : 0 ≤ κ * (n : ℝ) := by dsimp only [κ]; positivity
                linarith
              linarith
            have hlo_ge' : l' ≤ lo (idx r) := by exact_mod_cast h1
            have hhi_le' : hi (idx r) + l' ≤ n := by exact_mod_cast h2
            exact ⟨le_trans hl_le_l' hlo_ge', by omega⟩
          have hdist_disj : ∀ r₁ r₂ : Fin t, r₁ ≠ r₂ → ∀ p : ℕ,
              lo (idx r₁) ≤ p ∧ p < hi (idx r₁) → ¬ (lo (idx r₂) ≤ p ∧ p < hi (idx r₂)) := by
            intro r₁ r₂ hne p h1 h2
            have hp_lt : p < n := lt_of_lt_of_le h1.2 (hpart_bd (idx r₁)).2.1
            have huniq := (hpart_uniq ⟨p, hp_lt⟩).unique h1 h2
            exact hne (hdist_val.2.1 huniq)
          let isDistBit : Fin (n - l' - l) → Prop := fun p =>
            ∃ r : Fin t, lo (idx r) ≤ l + p.val ∧ l + p.val < hi (idx r)
          let C_rest := {p : Fin (n - l' - l) // ¬ isDistBit p}
          let X_dist := ∀ r : Fin t, ZMod (2 ^ m_dist r)
          let eBits : (X_dist × (C_rest → Bool)) ≃ (Fin (n - l' - l) → Bool) :=
            { toFun := fun ⟨x, y⟩ p =>
                if hp : isDistBit p then
                  let r := Classical.choose hp
                  (x r).val.testBit (l + p.val - lo (idx r))
                else y ⟨p, hp⟩
              invFun := fun f =>
                (fun r =>
                  ((bitsToNat (m_dist r) (fun k =>
                    f ⟨lo (idx r) - l + k.val, by
                      have := hdist_in_mid r; have := k.isLt; dsimp only [m_dist] at this; omega⟩) : ℕ) :
                    ZMod (2 ^ m_dist r)),
                 fun p => f p.1)
              left_inv := fun ⟨x, y⟩ => by
                refine Prod.ext ?_ ?_
                · funext r
                  apply ZMod.val_injective (2 ^ m_dist r)
                  apply Nat.eq_of_testBit_eq; intro k
                  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (bitsToNat_lt _ _), bitsToNat_testBit]
                  by_cases hk : k < m_dist r
                  · rw [dif_pos hk]
                    set p : Fin (n - l' - l) := ⟨lo (idx r) - l + k, by
                      have := hdist_in_mid r; dsimp only [m_dist] at hk; omega⟩
                    have hp : isDistBit p := ⟨r,
                      by have := (hdist_in_mid r).1; show lo (idx r) ≤ l + (lo (idx r) - l + k); omega,
                      by have := (hdist_in_mid r).1; dsimp only [m_dist] at hk
                         show l + (lo (idx r) - l + k) < hi (idx r); omega⟩
                    dsimp only
                    rw [dif_pos hp]
                    have hr_eq : Classical.choose hp = r := by
                      by_contra hne
                      exact hdist_disj _ _ hne (l + p.val) (Classical.choose_spec hp)
                        ⟨by have := (hdist_in_mid r).1; show lo (idx r) ≤ l + (lo (idx r) - l + k); omega,
                         by have := (hdist_in_mid r).1; dsimp only [m_dist] at hk
                            show l + (lo (idx r) - l + k) < hi (idx r); omega⟩
                    have hsub_eq : l + p.val - lo (idx r) = k := by
                      have := (hdist_in_mid r).1; dsimp only [p]; omega
                    rw [hr_eq, hsub_eq]
                  · rw [dif_neg hk]
                    have hlt := ZMod.val_lt (x r)
                    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
                      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
                · funext ⟨p, hp⟩; simp [hp]
              right_inv := fun f => by
                funext p
                dsimp only
                by_cases hp : isDistBit p
                · rw [dif_pos hp]
                  set r := Classical.choose hp
                  have hr : lo (idx r) ≤ l + p.val ∧ l + p.val < hi (idx r) := Classical.choose_spec hp
                  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (bitsToNat_lt _ _), bitsToNat_testBit]
                  have hk : l + p.val - lo (idx r) < m_dist r := by dsimp only [m_dist]; omega
                  rw [dif_pos hk]
                  congr 1; ext; have := (hdist_in_mid r).1; have := hr.1
                  first | omega | (dsimp only; omega) | (show lo (idx r) - l + (l + p.val - lo (idx r)) = p.val; omega)
                · simp [hp] }
          let mOf : X_dist → (C_rest → Bool) → ℕ := fun x y =>
            mkM q zLo (bitsToNat (n - l' - l) (eBits (x, y)))
          have hmOf_bit : ∀ (x : X_dist) (y : C_rest → Bool) (k : ℕ),
              (hk1 : l ≤ k) → (hk2 : k < n - l') →
              (mOf x y).testBit k = eBits (x, y) ⟨k - l, by omega⟩ := by
            intro x y k hk1 hk2
            set mm := bitsToNat (n - l' - l) (eBits (x, y))
            dsimp only [mOf, mkM]
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
            have hpow1 : B = 2 ^ (n - l' - k) * 2 ^ k := by dsimp only [B]; rw [← pow_add]; congr 1; omega
            have hdiv1 : (q * B + mm * 2 ^ l + zLo) / 2 ^ k =
                q * 2 ^ (n - l' - k) + (mm * 2 ^ l + zLo) / 2 ^ k := by
              rw [add_assoc, hpow1, show q * (2 ^ (n - l' - k) * 2 ^ k) = (q * 2 ^ (n - l' - k)) * 2 ^ k by ring,
                q_mul_add_div' (by positivity)]
            rw [hdiv1]
            obtain ⟨c, hc⟩ := dvd_pow_self 2 (show n - l' - k ≠ 0 by omega)
            rw [hc, show q * (2 * c) + (mm * 2 ^ l + zLo) / 2 ^ k =
                (mm * 2 ^ l + zLo) / 2 ^ k + 2 * (q * c) by ring,
              Nat.add_mul_mod_self_left]
            have hpow2 : 2 ^ k = 2 ^ l * 2 ^ (k - l) := by rw [← pow_add]; congr 1; omega
            rw [hpow2, ← Nat.div_div_eq_div_mul, q_mul_add_div' (by positivity),
              Nat.div_eq_of_lt hz_lt, add_zero]
            have htb := bitsToNat_testBit (n - l' - l) (eBits (x, y)) (k - l)
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod,
              dif_pos (show k - l < n - l' - l by omega)] at htb
            exact htb
          have hblock_dist : ∀ (x : X_dist) (y : C_rest → Bool) (r : Fin t),
              blockWord lo hi (idx r) (mOf x y) = x r := by
            intro x y r
            unfold blockWord
            apply ZMod.val_injective (2 ^ m_dist r)
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_mod_two_pow]
            by_cases hk : k < m_dist r
            · rw [decide_eq_true hk, Bool.true_and]
              have hdiv_bit : ((mOf x y) / 2 ^ lo (idx r)).testBit k = (mOf x y).testBit (lo (idx r) + k) := by
                simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
              rw [hdiv_bit, hmOf_bit x y (lo (idx r) + k)
                (by have := (hdist_in_mid r).1; omega)
                (by have := (hdist_in_mid r).2; dsimp only [m_dist] at hk; omega)]
              set p : Fin (n - l' - l) := ⟨lo (idx r) + k - l, by
                have := hdist_in_mid r; dsimp only [m_dist] at hk; omega⟩
              have hp : isDistBit p := ⟨r,
                by have := (hdist_in_mid r).1; show lo (idx r) ≤ l + (lo (idx r) + k - l); omega,
                by have := (hdist_in_mid r).1; dsimp only [m_dist] at hk
                   show l + (lo (idx r) + k - l) < hi (idx r); omega⟩
              dsimp only [eBits, Equiv.coe_fn_mk]
              rw [dif_pos hp]
              have hr_eq : Classical.choose hp = r := by
                by_contra hne
                exact hdist_disj _ _ hne (l + p.val) (Classical.choose_spec hp)
                  ⟨by have := (hdist_in_mid r).1; show lo (idx r) ≤ l + (lo (idx r) + k - l); omega,
                   by have := (hdist_in_mid r).1; dsimp only [m_dist] at hk
                      show l + (lo (idx r) + k - l) < hi (idx r); omega⟩
              have hsub : l + p.val - lo (idx r) = k := by
                have := (hdist_in_mid r).1; dsimp only [p]; omega
              rw [hr_eq, hsub]
            · rw [decide_eq_false hk, Bool.false_and]
              have hlt := ZMod.val_lt (x r)
              exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
                (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
          have hblock_indep : ∀ (j : Fin b) (r₀ : Fin t) (hne : j ≠ idx r₀)
              (x x' : X_dist) (y : C_rest → Bool),
              (∀ r, r ≠ r₀ → x r = x' r) →
              blockWord lo hi j (mOf x y) = blockWord lo hi j (mOf x' y) := by
            intro j r₀ hne x x' y hEq
            unfold blockWord
            congr 1
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
            by_cases hk : k < hi j - lo j
            · simp only [decide_eq_true hk, Bool.true_and]
              have hdiv_bit : ∀ m : ℕ, (m / 2 ^ lo j).testBit k = m.testBit (lo j + k) := fun m => by
                simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
              rw [hdiv_bit, hdiv_bit]
              set pos := lo j + k
              have hpos_j : lo j ≤ pos ∧ pos < hi j := ⟨by omega, by omega⟩
              by_cases hmid : l ≤ pos ∧ pos < n - l'
              · rw [hmOf_bit x y pos hmid.1 hmid.2, hmOf_bit x' y pos hmid.1 hmid.2]
                set p : Fin (n - l' - l) := ⟨pos - l, by omega⟩
                dsimp only [eBits, Equiv.coe_fn_mk]
                by_cases hp : isDistBit p
                · rw [dif_pos hp, dif_pos hp]
                  set r := Classical.choose hp
                  have hr := Classical.choose_spec hp
                  have hr_ne : r ≠ r₀ := by
                    intro heq; subst heq
                    have hpos_lt : pos < n := lt_of_lt_of_le hpos_j.2 (hpart_bd j).2.1
                    have hpos_r : lo (idx r) ≤ pos ∧ pos < hi (idx r) := by
                      have : l + p.val = pos := by dsimp only [p]; omega
                      have hr' : lo (idx r) ≤ l + p.val ∧ l + p.val < hi (idx r) := hr
                      rw [this] at hr'; exact hr'
                    exact hne ((hpart_uniq ⟨pos, hpos_lt⟩).unique hpos_j hpos_r)
                  rw [hEq r hr_ne]
                · rw [dif_neg hp, dif_neg hp]
              · have hbot_lt : ∀ f, bitsToNat (n - l' - l) f * 2 ^ l + zLo < B := fun f => by
                  have := bitsToNat_lt (n - l' - l) f
                  have hpowB : 2 ^ (n - l' - l) * 2 ^ l = B := by dsimp only [B]; rw [← pow_add]; congr 1; omega
                  nlinarith
                rcases lt_or_ge pos l with hlt_l | hge_l
                · have hbit_lo : ∀ mm, (mkM q zLo mm).testBit pos = zLo.testBit pos := fun mm => by
                    dsimp only [mkM]
                    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
                    have hpow1 : B = 2 ^ (n - l' - pos) * 2 ^ pos := by dsimp only [B]; rw [← pow_add]; congr 1; omega
                    have hpow2 : 2 ^ l = 2 ^ (l - pos) * 2 ^ pos := by rw [← pow_add]; congr 1; omega
                    rw [hpow1, hpow2,
                      show q * (2 ^ (n - l' - pos) * 2 ^ pos) + mm * (2 ^ (l - pos) * 2 ^ pos) + zLo =
                        zLo + (q * 2 ^ (n - l' - pos) + mm * 2 ^ (l - pos)) * 2 ^ pos by ring,
                      Nat.add_mul_div_right _ _ (by positivity)]
                    obtain ⟨c1, hc1⟩ := dvd_pow_self 2 (show n - l' - pos ≠ 0 by omega)
                    obtain ⟨c2, hc2⟩ := dvd_pow_self 2 (show l - pos ≠ 0 by omega)
                    rw [hc1, hc2, show zLo / 2 ^ pos + (q * (2 * c1) + mm * (2 * c2)) =
                        zLo / 2 ^ pos + 2 * (q * c1 + mm * c2) by ring, Nat.add_mul_mod_self_left]
                  dsimp only [mOf]; rw [hbit_lo, hbit_lo]
                · have hge_hi : n - l' ≤ pos := by omega
                  have hbit_hi : ∀ f, (mkM q zLo (bitsToNat (n - l' - l) f)).testBit pos =
                      q.testBit (pos - (n - l')) := fun f => by
                    dsimp only [mkM]
                    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
                    have hpow : 2 ^ pos = B * 2 ^ (pos - (n - l')) := by
                      dsimp only [B]; rw [← pow_add]; congr 1; omega
                    rw [hpow, ← Nat.div_div_eq_div_mul, add_assoc, q_mul_add_div' hB_pos,
                      Nat.div_eq_of_lt (hbot_lt f), add_zero]
                  dsimp only [mOf]; rw [hbit_hi, hbit_hi]
            · simp [hk]
          have hcard_eq : Fintype.card X_dist * Fintype.card (C_rest → Bool) = 2 ^ (n - l' - l) := by
            rw [← Fintype.card_prod, Fintype.card_congr eBits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          have hcard_X : Fintype.card X_dist = 2 ^ (∑ r : Fin t, m_dist r) :=
            D40dBox.card_cyclic_tuple m_dist
          have hsum_bij :
              (∑ mMid ∈ range (2 ^ (n - l' - l)),
                evalBlockTable (distT α) (mkM q zLo mMid) *
                  ∏ r : Fin (numOther α), evalBlockTable (otherT α r) (mkM q zLo mMid)) =
              ∑ y : C_rest → Bool, ∑ x : X_dist,
                (distT α).val x *
                  ∏ r : Fin (numOther α), evalBlockTable (otherT α r) (mOf x y) := by
            rw [Finset.sum_comm, ← Fintype.sum_prod_type']
            symm
            refine Finset.sum_bij (fun p _ => bitsToNat (n - l' - l) (eBits p)) ?_ ?_ ?_ ?_
            · intro p _; exact Finset.mem_range.mpr (bitsToNat_lt _ _)
            · intro p₁ _ p₂ _ heq
              apply eBits.injective
              funext k
              have h1 := bitsToNat_testBit (n - l' - l) (eBits p₁) k.val
              have h2 := bitsToNat_testBit (n - l' - l) (eBits p₂) k.val
              rw [heq] at h1
              simpa [k.isLt] using h1.symm.trans h2
            · intro mMid hmMid
              let f : Fin (n - l' - l) → Bool := fun k => mMid.testBit k.val
              refine ⟨eBits.symm f, Finset.mem_univ _, ?_⟩
              rw [eBits.apply_symm_apply]
              apply Nat.eq_of_testBit_eq; intro k
              rw [bitsToNat_testBit]
              by_cases hk : k < n - l' - l
              · simp [hk, f]
              · rw [dif_neg hk]
                exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (Finset.mem_range.mp hmMid)
                  (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
            · rintro ⟨x, y⟩ _
              congr 1
              unfold evalBlockTable
              congr 1; funext r
              exact (hblock_dist x y r).symm
          rw [hsum_bij]
          have hpow_split : (2 : ℂ) ^ (n - l' - l) =
              ((Fintype.card (C_rest → Bool) : ℕ) : ℂ) * (2 : ℂ) ^ (∑ r : Fin t, m_dist r) := by
            have hnat : 2 ^ (n - l' - l) = Fintype.card (C_rest → Bool) * 2 ^ (∑ r : Fin t, m_dist r) := by
              rw [← hcard_X, mul_comm, hcard_eq]
            exact_mod_cast hnat
          rw [hpow_split, mul_comm ((Fintype.card (C_rest → Bool) : ℕ) : ℂ), ← div_div, Finset.sum_div]
          choose omitIdx homit using fun r : Fin (numOther α) => (hother_spec r).2
          have hper_y : ∀ y : C_rest → Bool,
              ‖(∑ x : X_dist, (distT α).val x *
                  ∏ r : Fin (numOther α), evalBlockTable (otherT α r) (mOf x y)) /
                (2 : ℂ) ^ (∑ r : Fin t, m_dist r)‖ ≤ u := by
            intro y
            have hcs := operand_cauchy_schwarz m_dist (distT α).val (numOther α)
              (fun r x => evalBlockTable (otherT α r) (mOf x y))
              (fun r x => (hother_spec r).1.2.2 _)
              omitIdx
              (fun r x x' hEq => by
                unfold evalBlockTable
                congr 1; funext r'
                exact hblock_indep _ _ (homit r r') x x' y hEq)
            let s_act : Fin t → ℕ := fun b =>
              (Finset.univ.filter (fun q : Fin (numOther α) => omitIdx q = b)).card
            let s_hi : Fin t → ℕ := fun b => max 2 (s_act b)
            have hs_mono : ∀ b, s_act b ≤ s_hi b := fun b => le_max_right _ _
            have hs_bd : ∀ b, 2 ≤ s_hi b ∧ s_hi b ≤ S + 2 * D := fun b => by
              refine ⟨le_max_left _ _, max_le (by omega) ?_⟩
              have hcard : s_act b ≤ numOther α := by
                simpa using Finset.card_le_univ (Finset.univ.filter (fun q : Fin (numOther α) => omitIdx q = b))
              omega
            exact le_trans hcs (le_trans (D40dBox.cartesianBoxNorm_mono m_dist s_act s_hi hs_mono _)
              (hbox_u s_hi hs_bd))
          have hcard_C_pos : (0 : ℝ) < (Fintype.card (C_rest → Bool) : ℝ) := by
            exact_mod_cast Fintype.card_pos (α := C_rest → Bool)
          rw [norm_div, Complex.norm_natCast]
          calc ‖∑ y : C_rest → Bool,
                (∑ x : X_dist, (distT α).val x *
                  ∏ r : Fin (numOther α), evalBlockTable (otherT α r) (mOf x y)) /
                (2 : ℂ) ^ (∑ r : Fin t, m_dist r)‖ / (Fintype.card (C_rest → Bool) : ℝ)
              ≤ (∑ y : C_rest → Bool,
                  ‖(∑ x : X_dist, (distT α).val x *
                    ∏ r : Fin (numOther α), evalBlockTable (otherT α r) (mOf x y)) /
                  (2 : ℂ) ^ (∑ r : Fin t, m_dist r)‖) / (Fintype.card (C_rest → Bool) : ℝ) :=
                div_le_div_of_nonneg_right (norm_sum_le _ _) (le_of_lt hcard_C_pos)
            _ ≤ (∑ _y : C_rest → Bool, u) / (Fintype.card (C_rest → Bool) : ℝ) :=
                div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hper_y y) (le_of_lt hcard_C_pos)
            _ = u := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                  mul_div_cancel_left₀ u (ne_of_gt hcard_C_pos)]
        calc ‖∑ α ∈ ι, coeff α *
                (∑ mMid ∈ range (2 ^ (n - l' - l)),
                  evalBlockTable (distT α) (mkM q zLo mMid) *
                    ∏ r : Fin (numOther α), evalBlockTable (otherT α r) (mkM q zLo mMid)) /
                (2 : ℂ) ^ (n - l' - l)‖
            ≤ ∑ α ∈ ι, ‖coeff α *
                ((∑ mMid ∈ range (2 ^ (n - l' - l)),
                  evalBlockTable (distT α) (mkM q zLo mMid) *
                    ∏ r : Fin (numOther α), evalBlockTable (otherT α r) (mkM q zLo mMid)) /
                (2 : ℂ) ^ (n - l' - l))‖ := by
                refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun α _ => ?_)
                rw [mul_div_assoc]
          _ ≤ ∑ α ∈ ι, ‖coeff α‖ * u := Finset.sum_le_sum fun α hα => by
                rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hper_α α hα) (norm_nonneg _)
          _ = (∑ α ∈ ι, ‖coeff α‖) * u := (Finset.sum_mul _ _ _).symm
          _ ≤ M * u := mul_le_mul_of_nonneg_right hcoeff_sum hu0
      rw [hS_int_sum]
      have h2n_split : (2 : ℂ) ^ n = (2 : ℂ) ^ (l' + l) * (2 : ℂ) ^ (n - l' - l) := by
        rw [← pow_add]; congr 1; omega
      rw [h2n_split, mul_comm ((2 : ℂ) ^ (l' + l)), ← div_div, norm_div, norm_pow, Complex.norm_ofNat]
      have hreshape : (∑ q ∈ Q_int, ∑ zLo ∈ Z_odd, ∑ mMid ∈ range (2 ^ (n - l' - l)), E (mkM q zLo mMid)) /
            (2 : ℂ) ^ (n - l' - l) =
          ∑ q ∈ Q_int, ∑ zLo ∈ Z_odd,
            (∑ mMid ∈ range (2 ^ (n - l' - l)), E (mkM q zLo mMid)) / (2 : ℂ) ^ (n - l' - l) := by
        simp only [Finset.sum_div]
      rw [hreshape]
      have hcard_QZ : (Q_int.card : ℝ) * (Z_odd.card : ℝ) ≤ (2 : ℝ) ^ (l' + l) := by
        have h1 : Q_int.card ≤ 2 ^ l' := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
        have h2 : Z_odd.card ≤ 2 ^ l := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)
        have h3 : Q_int.card * Z_odd.card ≤ 2 ^ l' * 2 ^ l := Nat.mul_le_mul h1 h2
        rw [← pow_add] at h3; exact_mod_cast h3
      have hu_le_sqrt : u ≤ Real.sqrt u := by
        calc u = Real.sqrt u * Real.sqrt u := (Real.mul_self_sqrt hu0).symm
          _ ≤ Real.sqrt u * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hu1) (Real.sqrt_nonneg u)
          _ = Real.sqrt u := mul_one _
      calc ‖∑ q ∈ Q_int, ∑ zLo ∈ Z_odd,
              (∑ mMid ∈ range (2 ^ (n - l' - l)), E (mkM q zLo mMid)) / (2 : ℂ) ^ (n - l' - l)‖ /
            (2 : ℝ) ^ (l' + l)
          ≤ (∑ q ∈ Q_int, ∑ zLo ∈ Z_odd,
              ‖(∑ mMid ∈ range (2 ^ (n - l' - l)), E (mkM q zLo mMid)) / (2 : ℂ) ^ (n - l' - l)‖) /
            (2 : ℝ) ^ (l' + l) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun q _ => norm_sum_le _ _)
        _ ≤ (∑ _q ∈ Q_int, ∑ _zLo ∈ Z_odd, (M * u)) / (2 : ℝ) ^ (l' + l) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun zLo hz => hper_block q hq zLo hz
        _ = ((Q_int.card : ℝ) * (Z_odd.card : ℝ) / (2 : ℝ) ^ (l' + l)) * (M * u) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (M * u) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg hM hu0)
            exact (div_le_one (by positivity)).mpr hcard_QZ
        _ = M * u := one_mul _
        _ ≤ M * Real.sqrt u := mul_le_mul_of_nonneg_left hu_le_sqrt hM
    have hfront : (4 : ℝ) ≤ M_const * (n : ℝ) ^ M_const := by
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpow : (1 : ℝ) ≤ (n : ℝ) ^ M_const := Real.one_le_rpow hn_ge1 (by linarith)
      nlinarith
    rw [hS_split, add_div]
    calc ‖(∑ m ∈ S_int, E m) / (2 : ℂ) ^ n + (∑ m ∈ S_bdy, E m) / (2 : ℂ) ^ n‖
        ≤ ‖(∑ m ∈ S_int, E m) / (2 : ℂ) ^ n‖ + ‖(∑ m ∈ S_bdy, E m) / (2 : ℂ) ^ n‖ :=
          norm_add_le _ _
      _ ≤ M * Real.sqrt u + 4 * M₀ * (2 : ℝ) ^ (-(n : ℝ) / M_const) :=
          add_le_add hint_bd hbdy_bd
      _ ≤ 4 * (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const)) := by
          have h1 : 0 ≤ M * Real.sqrt u := mul_nonneg hM (Real.sqrt_nonneg u)
          have h2 : 0 ≤ M * (2 : ℝ) ^ (-(n : ℝ) / M_const) := by positivity
          linarith
      _ ≤ M_const * (n : ℝ) ^ M_const *
            (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const)) :=
          mul_le_mul_of_nonneg_right hfront (by positivity)

/-! ## Section 6: Reduction of `DigitSums.H1A.InternalSpecs.prop_sampler` to Vaughan Bilinear Equidistribution -/

/-- Remaining elementary input for `DigitSums.H1A.InternalSpecs.prop_sampler`: the Vaughan Type I/II bilinear
equidistribution bound (`W_fn = ArithmeticFunction.vonMangoldt`) at large `n > samplerK (...)`,
where the computable parameters `(samplerW, samplerK)`, small-`n` absorption, Vaughan identity,
finite Fourier inversion, discrete trapezoidal bump, conditional TV, operand Cauchy–Schwarz,
exceptional row count, greedy component merging, and the entire `W_fn = 1` branch are already
proved unconditionally above. -/
def BilinearEquidist : Prop :=
  ∀ (D mκ b₀ S : ℕ), 2 ≤ D →
    let κ : ℝ := 1 / ((mκ : ℝ) + 5)
    let w : ℝ := 1 / ((samplerW (Nat.pair D mκ) : ℝ) + 1)
    let M_const : ℝ := (samplerK (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1
    ∀ (n b l : ℕ) (lo hi : Fin b → ℕ),
      M_const < (n : ℝ) → b ≤ b₀ → 1 ≤ l → (l : ℝ) ≤ w * (n : ℝ) + 1 → 2 * l ≤ n →
      (∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n ∧ ((hi j - lo j : ℕ) : ℝ) ≤ w * (n : ℝ) + 1) →
      (∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j) →
      ∀ (E : ℕ → ℂ) (M₀ M u : ℝ),
        0 ≤ M₀ → 0 ≤ M → 0 ≤ u → u ≤ 1 →
        (∀ m ∈ range (2 ^ n), m % 2 = 1 → ‖E m‖ ≤ M₀) →
        (∀ z ∈ cells n l,
          ∃ (ι : Finset ℕ) (coeff : ℕ → ℂ)
            (distT : ℕ → BlockTable lo hi)
            (numOther : ℕ → ℕ)
            (otherT : ∀ α : ℕ, Fin (numOther α) → BlockTable lo hi),
            (∑ α ∈ ι, ‖coeff α‖ ≤ M) ∧
            (∀ α ∈ ι,
              1 ≤ (distT α).t ∧
              BlockTableValid D (distT α) ∧
              (1 + numOther α ≤ S / 2) ∧
              (∀ r : Fin (distT α).t,
                let j := (distT α).idx r
                lo j < hi j ∧
                κ * (n : ℝ) ≤ (lo j : ℝ) ∧
                (hi j : ℝ) ≤ (1 - κ) * (n : ℝ)) ∧
              (∀ q : Fin (numOther α),
                BlockTableValid D (otherT α q) ∧
                ∃ r : Fin (distT α).t,
                  ∀ r' : Fin (otherT α q).t, (otherT α q).idx r' ≠ (distT α).idx r) ∧
              (∀ s : Fin (distT α).t → ℕ,
                (∀ r, 2 ≤ s r ∧ s r ≤ S + 2 * D) →
                cartesianBoxNorm (fun r => hi ((distT α).idx r) - lo ((distT α).idx r))
                  s (distT α).val ≤ u)) ∧
            (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n l m = z →
              E m = ∑ α ∈ ι, coeff α * evalBlockTable (distT α) m *
                ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m)) →
        ∀ (L U : ℕ), 1 ≤ L → L ≤ U → U ≤ 2 ^ n →
          ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
              ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n‖ ≤
            M_const * (n : ℝ) ^ M_const *
              (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const))

/-- Reduction of `DigitSums.H1A.InternalSpecs.prop_sampler` to `BilinearEquidist`, discharging
`Computable samplerW`, `Computable samplerK`, all small-`n` cases, and the entire
`W_fn = fun _ => 1` branch unconditionally. -/
theorem prop_sampler_of_bilinear (hbil : BilinearEquidist) : DigitSums.H1A.InternalSpecs.prop_sampler := by
  refine ⟨samplerW, samplerK, computable_samplerW, computable_samplerK, ?_⟩
  intro D mκ b₀ S hD κ w M_const n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
    E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU W_fn hW
  rcases hW with rfl | rfl
  · by_cases hn_small : (n : ℝ) ≤ (samplerK (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1
    · have hM_ge4 : (4 : ℝ) ≤ (samplerK (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1 := by
        have : (64 : ℝ) ≤ (samplerK (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) := by
          unfold samplerK; exact_mod_cast le_max_right _ _
        linarith
      exact le_trans
        (sampler_trivial_bound hn E M₀ hM₀ hE_bd ArithmeticFunction.vonMangoldt (Or.inl rfl))
        (small_n_absorption hn hn_small hM_ge4 hM₀ hM hu0)
    · push_neg at hn_small
      exact hbil D mκ b₀ S hD n b l lo hi hn_small hb hl hlw h2l hpart_bd hpart_uniq
        E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU
  · exact prop_sampler_const_one D mκ b₀ S hD n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
      E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU

end

end D40dSampler
