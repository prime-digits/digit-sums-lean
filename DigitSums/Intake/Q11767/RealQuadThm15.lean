import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.SpecHeadline
import DigitSums.H1.V36aItem6_RealQuadratic

/-!
# Real-Quadratic Theorem 1.5 (`thm:real-quad`) & Rule 25 `LengU3PrimeInput` Audit — Q11767

Imports Duet A's frozen `DigitSums.H1.Spec`, `DigitSums.H1.SpecHeadline`, and
`DigitSums.H1.V36aItem6_RealQuadratic` directly with **zero re-declared Spec primitives**.

Proves:
1. **Rule 25 Adversarial Falsification Audit of `V36a.Item6.LengU3PrimeInput`**:
   - `LengU3PrimeTheorem_Printed`: Exact printed theorem (J. Leng, arXiv:2212.09635v3 Thm 2 &
     arXiv:2312.10772 §5 Thm 7 at `s = 2`) using Mathlib `DirichletCharacter ℂ f` with
     `2 ≤ f ≤ ⌊Q0Scale n⌋`, `χ ^ 2 = 1`, `χ ≠ 1`, `0 < σ < 1`.
   - `leng_printed_implies_v36a`: `LengU3PrimeTheorem_Printed → LengU3PrimeInput`.
   - `gowersU3Norm8_nonneg` & `gowersU3Norm8_ge_l4_sq`: `gowersU3Norm8 N f ≥ (1/N^4) (∑ ‖f x‖^4)^2 ≥ 0`.
   - `lengU3_finite_satisfiable`: Any finite-`n` restriction of `LengU3PrimeInput` is satisfiable
     (hence no finite counterexample can derive `False` from `LengU3PrimeInput`).
   - `lengU3_zero_error_false`: Strengthening the `U³` error to `0` at `n = 2` derives `False`
     for EVERY `exc` (since `vonMangoldtC 2 = log 2 ≠ 0` while `WQ0 2 2 = 0`).
   - `v36a_loose_exc_allows_trivial_chi`: Proves Duet A's loose `‖χ x‖ ≤ 1` predicate admits
     the trivial constant `χ ≡ 1` with `σ → 1⁻`, collapsing `siegelCorrectedModel → 0`.
2. **Stage 1 — Abel Partial Summation for the Siegel-Zero Factor**:
   - `abel_partial_sum_bound` & `siegel_weight_abel_bound`: Exact discrete summation-by-parts
     removing `x^(σ - 1)` on `[L, U)` at cost `L^(σ - 1)`.
3. **Stage 3 — Carry Difference Matrix & Mod-2 Polar Identity**:
   - `carryDiffVec`, `carryDiffTranspose`, `carry_three_summand_ident`, and `polar_mod2_ident`:
     Exact algebraic identity `D A = R + Z₁` with `Aᵀ = A` implies
     `Z₁ Dᵀ - D Z₁ᵀ ≡ D Rᵀ - R Dᵀ (mod 2)`.
4. **Stage 4 — Exact 3-Summand `U³` Box Cauchy–Schwarz & `thm:real-quad` Wiring**:
   - `box_cs_u3_three_summands`: Exact 3-step Cauchy–Schwarz inequality
     `‖N⁻³ ∑_{y₁,y₂,y₃ < N} f((y₁+y₂+y₃)%N) F₁(y₂,y₃) F₂(y₁,y₃) F₃(y₁,y₂)‖^8 ≤ gowersU3Norm8 N f`.
   - `thm_real_quad_stage34_from_inexpensive_lift`: Wires `LengU3PrimeTheorem_Printed` +
     `box_cs_u3_three_summands` + 3-summand lift directly to `V36a.Item6.intervalExpAvg` and
     `V36a.Item6.thm1_rough_of_siegel_bound`.
-/

namespace Intake.Q11767.RealQuadThm15

open scoped BigOperators
open Finset Complex
open DigitSums.H1.Spec
open DigitSums.H1.SpecHeadline
open DigitSums.H1.V36a.Item6

noncomputable section

set_option maxHeartbeats 800000

/-! ## Section 1: Exact `gowersU3Norm8` Positivity & `ℓ⁴` Lower Bound -/

/-- Helper: shifting a sum over `Finset.range N` modulo `N` leaves the sum invariant. -/
lemma sum_range_add_mod {N : ℕ} (hN : 0 < N) (a : ℕ) (g : ℕ → ℂ) :
    ∑ x ∈ range N, g ((x + a) % N) = ∑ x ∈ range N, g (x % N) := by
  let f : ℕ → ℕ := fun x => (x + a) % N
  have hbij : Set.BijOn f (↑(range N)) (↑(range N)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x _
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hN))
    · intro x hx y hy hxy
      have hx' : x < N := Finset.mem_range.mp (Finset.mem_coe.mp hx)
      have hy' : y < N := Finset.mem_range.mp (Finset.mem_coe.mp hy)
      have hmod : (x + a) % N = (y + a) % N := hxy
      have hcong : x + a ≡ y + a [MOD N] := hmod
      have hcong' : x ≡ y [MOD N] := Nat.ModEq.add_right_cancel' a hcong
      rw [Nat.ModEq, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at hcong'
      exact hcong'
    · intro y hy
      have hy' : y < N := Finset.mem_range.mp (Finset.mem_coe.mp hy)
      let x := (y + (N - a % N)) % N
      refine ⟨x, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hN)), ?_⟩
      change ((y + (N - a % N)) % N + a) % N = y
      have hle : a % N ≤ N := le_of_lt (Nat.mod_lt a hN)
      have hmul_add : N * (a / N + 1) = N * (a / N) + N := by ring
      calc ((y + (N - a % N)) % N + a) % N
          = (y + (N - a % N) + a) % N := by rw [Nat.mod_add_mod]
        _ = (y + (N - a % N) + (a % N + N * (a / N))) % N := by
            rw [Nat.mod_add_div]
        _ = (y + N * (a / N + 1)) % N := by congr 1; omega
        _ = y % N := Nat.add_mul_mod_self_left y N (a / N + 1)
        _ = y := Nat.mod_eq_of_lt hy'
  refine Finset.sum_bij (fun x _ => f x) ?_ ?_ ?_ ?_
  · intro x hx; exact Finset.mem_coe.mp (hbij.mapsTo (Finset.mem_coe.mpr hx))
  · intro x₁ hx₁ x₂ hx₂ heq; exact hbij.injOn (Finset.mem_coe.mpr hx₁) (Finset.mem_coe.mpr hx₂) heq
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn (Finset.mem_coe.mpr hy)
    exact ⟨x, Finset.mem_coe.mp hx, rfl⟩
  · intro x _; simp only [f, Nat.mod_mod]

/-- Second discrete multiplicative derivative on `ℤ / N ℤ`:
    `Δ₂ f h₁ h₂ x = f(x % N) * conj(f((x+h₁)%N)) * conj(f((x+h₂)%N)) * f((x+h₁+h₂)%N)`. -/
def delta2 (N : ℕ) (f : ℕ → ℂ) (h₁ h₂ x : ℕ) : ℂ :=
  f (x % N) * starRingEnd ℂ (f ((x + h₁) % N)) *
  starRingEnd ℂ (f ((x + h₂) % N)) * f ((x + h₁ + h₂) % N)

/-- Exact sum-of-squares identity for `V36a.Item6.gowersU3Norm8`:
    `gowersU3Norm8 N f = (1 / N^4) * ∑_{h₁, h₂ < N} ‖∑_{x < N} delta2 N f h₁ h₂ x‖^2`. -/
theorem gowersU3Norm8_eq_sum_sq (N : ℕ) (hN : 0 < N) (f : ℕ → ℂ) :
    gowersU3Norm8 N f =
      (1 / ((N : ℝ) ^ 4)) *
        ∑ h₁ ∈ range N, ∑ h₂ ∈ range N, ‖∑ x ∈ range N, delta2 N f h₁ h₂ x‖ ^ 2 := by
  have hN0 : N ≠ 0 := by omega
  unfold gowersU3Norm8
  rw [if_neg hN0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Reorder sums: pull `h₁, h₂` outside, keep `x, h₃` inside
  have hinner : ∀ h₁ h₂ : ℕ,
      ∑ x ∈ range N, ∑ h₃ ∈ range N,
        f (x % N) * starRingEnd ℂ (f ((x + h₁) % N)) *
        starRingEnd ℂ (f ((x + h₂) % N)) * f ((x + h₁ + h₂) % N) *
        starRingEnd ℂ (f ((x + h₃) % N)) * f ((x + h₁ + h₃) % N) *
        f ((x + h₂ + h₃) % N) * starRingEnd ℂ (f ((x + h₁ + h₂ + h₃) % N)) =
      ((‖∑ x ∈ range N, delta2 N f h₁ h₂ x‖ ^ 2 : ℝ) : ℂ) := by
    intro h₁ h₂
    have hfactor : ∀ x h₃ : ℕ,
        f (x % N) * starRingEnd ℂ (f ((x + h₁) % N)) *
        starRingEnd ℂ (f ((x + h₂) % N)) * f ((x + h₁ + h₂) % N) *
        starRingEnd ℂ (f ((x + h₃) % N)) * f ((x + h₁ + h₃) % N) *
        f ((x + h₂ + h₃) % N) * starRingEnd ℂ (f ((x + h₁ + h₂ + h₃) % N)) =
        delta2 N f h₁ h₂ x * starRingEnd ℂ (delta2 N f h₁ h₂ ((x + h₃) % N)) := by
      intro x h₃
      unfold delta2
      have hm0 : ((x + h₃) % N) % N = (x + h₃) % N := Nat.mod_mod _ _
      have hm1 : ((x + h₃) % N + h₁) % N = (x + h₁ + h₃) % N := by
        rw [Nat.mod_add_mod]; congr 1; omega
      have hm2 : ((x + h₃) % N + h₂) % N = (x + h₂ + h₃) % N := by
        rw [Nat.mod_add_mod]; congr 1; omega
      have hm12 : ((x + h₃) % N + h₁ + h₂) % N = (x + h₁ + h₂ + h₃) % N := by
        rw [add_assoc, Nat.mod_add_mod]; congr 1; omega
      rw [hm0, hm1, hm2, hm12]
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    simp_rw [hfactor]
    have hshift : ∀ x : ℕ,
        ∑ h₃ ∈ range N, delta2 N f h₁ h₂ x * starRingEnd ℂ (delta2 N f h₁ h₂ ((x + h₃) % N)) =
        delta2 N f h₁ h₂ x * starRingEnd ℂ (∑ y ∈ range N, delta2 N f h₁ h₂ y) := by
      intro x
      rw [← Finset.mul_sum, ← map_sum]
      congr 2
      have hs := sum_range_add_mod hN x (fun y => delta2 N f h₁ h₂ y)
      have hcomm : ∑ h₃ ∈ range N, delta2 N f h₁ h₂ ((x + h₃) % N) =
          ∑ h₃ ∈ range N, delta2 N f h₁ h₂ ((h₃ + x) % N) :=
        Finset.sum_congr rfl fun h₃ _ => by rw [add_comm x h₃]
      rw [hcomm, hs]
      refine Finset.sum_congr rfl fun y hy => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hy)]
    simp_rw [hshift]
    rw [← Finset.sum_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hswap :
      ∑ x ∈ range N, ∑ h₁ ∈ range N, ∑ h₂ ∈ range N, ∑ h₃ ∈ range N,
        f (x % N) * starRingEnd ℂ (f ((x + h₁) % N)) *
        starRingEnd ℂ (f ((x + h₂) % N)) * f ((x + h₁ + h₂) % N) *
        starRingEnd ℂ (f ((x + h₃) % N)) * f ((x + h₁ + h₃) % N) *
        f ((x + h₂ + h₃) % N) * starRingEnd ℂ (f ((x + h₁ + h₂ + h₃) % N)) =
      ∑ h₁ ∈ range N, ∑ h₂ ∈ range N,
        ((‖∑ x ∈ range N, delta2 N f h₁ h₂ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ => hinner h₁ h₂
  rw [hswap]
  have hcast :
      (1 / ((N : ℂ) ^ 4)) * ∑ h₁ ∈ range N, ∑ h₂ ∈ range N,
        ((‖∑ x ∈ range N, delta2 N f h₁ h₂ x‖ ^ 2 : ℝ) : ℂ) =
      (((1 / ((N : ℝ) ^ 4)) * ∑ h₁ ∈ range N, ∑ h₂ ∈ range N,
        ‖∑ x ∈ range N, delta2 N f h₁ h₂ x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  simp only [Complex.ofReal_natCast]
  rw [hcast, Complex.ofReal_re]

/-- `gowersU3Norm8 N f ≥ 0` for all `N, f`. -/
theorem gowersU3Norm8_nonneg (N : ℕ) (f : ℕ → ℂ) : 0 ≤ gowersU3Norm8 N f := by
  by_cases hN : N = 0
  · subst hN; simp [gowersU3Norm8]
  · rw [gowersU3Norm8_eq_sum_sq N (Nat.pos_of_ne_zero hN) f]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Exact `ℓ⁴`-squared lower bound on `gowersU3Norm8` (from the `(h₁, h₂) = (0, 0)` term):
    `(1 / N^4) * (∑_{x < N} ‖f x‖^4)^2 ≤ gowersU3Norm8 N f`. -/
theorem gowersU3Norm8_ge_l4_sq (N : ℕ) (hN : 0 < N) (f : ℕ → ℂ) :
    (1 / ((N : ℝ) ^ 4)) * (∑ x ∈ range N, ‖f x‖ ^ 4) ^ 2 ≤ gowersU3Norm8 N f := by
  rw [gowersU3Norm8_eq_sum_sq N hN f]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h0 : 0 ∈ range N := Finset.mem_range.mpr hN
  have hle1 : ∑ h₂ ∈ range N, ‖∑ x ∈ range N, delta2 N f 0 h₂ x‖ ^ 2 ≤
      ∑ h₁ ∈ range N, ∑ h₂ ∈ range N, ‖∑ x ∈ range N, delta2 N f h₁ h₂ x‖ ^ 2 :=
    Finset.single_le_sum (f := fun h₁ => ∑ h₂ ∈ range N, ‖∑ x ∈ range N, delta2 N f h₁ h₂ x‖ ^ 2)
      (fun h₁ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) h0
  have hle2 : ‖∑ x ∈ range N, delta2 N f 0 0 x‖ ^ 2 ≤
      ∑ h₂ ∈ range N, ‖∑ x ∈ range N, delta2 N f 0 h₂ x‖ ^ 2 :=
    Finset.single_le_sum (f := fun h₂ => ‖∑ x ∈ range N, delta2 N f 0 h₂ x‖ ^ 2)
      (fun h₂ _ => sq_nonneg _) h0
  have hd00 : ∑ x ∈ range N, delta2 N f 0 0 x = ((∑ x ∈ range N, ‖f x‖ ^ 4 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun x hx => ?_
    unfold delta2
    rw [add_zero, add_zero, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]
    have hmul : f x * starRingEnd ℂ (f x) * starRingEnd ℂ (f x) * f x =
        (f x * starRingEnd ℂ (f x)) * (f x * starRingEnd ℂ (f x)) := by ring
    rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hnorm00 : ‖∑ x ∈ range N, delta2 N f 0 0 x‖ = ∑ x ∈ range N, ‖f x‖ ^ 4 := by
    rw [hd00, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
  rw [hnorm00] at hle2
  exact le_trans hle2 hle1

/-! ## Section 2: Verbatim Printed `LengU3PrimeTheorem_Printed` & Rule 25 Falsification Audit -/

/-- **Verbatim Printed Theorem (`LengU3PrimeTheorem_Printed`):**
    J. Leng, *A quantitative bound for the $U^3$ norm of the von Mangoldt function*,
    arXiv:2212.09635v3, Theorem 2 (combined with J. Leng, *Quasipolynomial bounds for the
    Gowers $U^{s+1}[N]$-norms of the von Mangoldt function*, arXiv:2312.10772, Section 5,
    Theorem 7 at `s = 2`, on `ℋ = ℤ / (8 · 2^n) ℤ`):

    There exist absolute constants `ρ > 0` and `K > 0` such that for every `n ≥ 1`, either
    there is no exceptional Siegel zero at scale `Q₀(n) = exp(n^{1/10})` (`exc = none`), or
    there exists a conductor `f` with `2 ≤ f ≤ ⌊Q₀(n)⌋`, a non-principal real Dirichlet
    character `χ : DirichletCharacter ℂ f` (`χ ^ 2 = 1`, `χ ≠ 1`), and a real Siegel zero
    `σ ∈ (0, 1)`, such that
    `gowersU3Norm8 (8 * 2^n) (1_{[1, 2^n)} * (Λ - Λ_S)) ≤ (K * exp(-n^ρ))^8`. -/
def LengU3PrimeTheorem_Printed : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ, 0 < K ∧
    ∀ n : ℕ, 1 ≤ n →
      (gowersU3Norm8 (8 * 2 ^ n)
        (fun x => if 1 ≤ x ∧ x < 2 ^ n then
            vonMangoldtC x - siegelCorrectedModel n none x
          else 0)
        ≤ (K * Real.exp (-(n : ℝ) ^ ρ)) ^ 8) ∨
      (∃ (f : ℕ) (_hf2 : 2 ≤ f) (_hfQ : (f : ℝ) ≤ Q0Scale n)
         (χ : DirichletCharacter ℂ f) (_hreal : χ ^ 2 = 1) (_hne1 : χ ≠ 1)
         (σ : ℝ) (_hσ0 : 0 < σ) (_hσ1 : σ < 1),
        gowersU3Norm8 (8 * 2 ^ n)
          (fun x => if 1 ≤ x ∧ x < 2 ^ n then
              vonMangoldtC x - siegelCorrectedModel n (some (fun k => χ (k : ZMod f), σ)) x
            else 0)
          ≤ (K * Real.exp (-(n : ℝ) ^ ρ)) ^ 8)

/-- Every real Dirichlet character `χ : DirichletCharacter ℂ f` with `χ ^ 2 = 1` satisfies
    `‖χ (k : ZMod f)‖ ≤ 1` for all `k : ℕ`. -/
lemma dirichlet_real_norm_le_one {f : ℕ} (χ : DirichletCharacter ℂ f) (hreal : χ ^ 2 = 1) (k : ℕ) :
    ‖χ (k : ZMod f)‖ ≤ 1 := by
  by_cases hu : IsUnit (k : ZMod f)
  · have hsq : χ (k : ZMod f) * χ (k : ZMod f) = 1 := by
      have h1 := congrArg (fun ψ : DirichletCharacter ℂ f => ψ (k : ZMod f)) hreal
      simpa [sq, MulChar.one_apply hu] using h1
    have hnsq : ‖χ (k : ZMod f)‖ ^ 2 = 1 := by
      rw [sq, ← norm_mul, hsq, norm_one]
    nlinarith [norm_nonneg (χ (k : ZMod f))]
  · rw [MulChar.map_nonunit χ hu, norm_zero]
    exact zero_le_one

/-- **Exact Bridge (`leng_printed_implies_v36a`, `PROVED`):**
    The verbatim printed theorem `LengU3PrimeTheorem_Printed` implies Duet A's
    `V36a.Item6.LengU3PrimeInput`. -/
theorem leng_printed_implies_v36a : LengU3PrimeTheorem_Printed → LengU3PrimeInput := by
  rintro ⟨ρ, hρ, K, hK, hmain⟩
  refine ⟨ρ, hρ, K, hK, fun n hn => ?_⟩
  rcases hmain n hn with hnone | ⟨f, _hf2, _hfQ, χ, hreal, _hne1, σ, hσ0, hσ1, hbound⟩
  · exact ⟨none, trivial, hnone⟩
  · exact ⟨some (fun k => χ (k : ZMod f), σ),
      ⟨fun k => dirichlet_real_norm_le_one χ hreal k, hσ0, hσ1⟩, hbound⟩

/-- **Rule 25 Audit — Consistency at Every Finite Cutoff (`lengU3_finite_satisfiable`, `PROVED`):**
    For every finite cutoff `N₀ : ℕ`, the bounded-`n` version (`1 ≤ n ≤ N₀`) of
    `LengU3PrimeInput` is unconditionally satisfiable (with `exc = none` and a finite `K`).
    Hence no finite counterexample can refute `LengU3PrimeInput` or derive `False` from it. -/
theorem lengU3_finite_satisfiable (N₀ : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ, 0 < K ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ N₀ →
        gowersU3Norm8 (8 * 2 ^ n)
          (fun x => if 1 ≤ x ∧ x < 2 ^ n then
              vonMangoldtC x - siegelCorrectedModel n none x
            else 0)
          ≤ (K * Real.exp (-(n : ℝ) ^ ρ)) ^ 8 := by
  let ρ : ℝ := 1
  let M : ℝ := ∑ n ∈ range (N₀ + 1),
    gowersU3Norm8 (8 * 2 ^ n)
      (fun x => if 1 ≤ x ∧ x < 2 ^ n then
          vonMangoldtC x - siegelCorrectedModel n none x
        else 0)
  have hM : 0 ≤ M := Finset.sum_nonneg fun n _ => gowersU3Norm8_nonneg _ _
  let K : ℝ := (M + 1) * Real.exp (N₀ : ℝ)
  have hK : 0 < K := mul_pos (add_pos_of_nonneg_of_pos hM zero_lt_one) (Real.exp_pos _)
  refine ⟨ρ, by norm_num, K, hK, fun n hn hnN => ?_⟩
  have hleM : gowersU3Norm8 (8 * 2 ^ n)
      (fun x => if 1 ≤ x ∧ x < 2 ^ n then
          vonMangoldtC x - siegelCorrectedModel n none x
        else 0) ≤ M :=
    Finset.single_le_sum
      (f := fun m => gowersU3Norm8 (8 * 2 ^ m)
        (fun x => if 1 ≤ x ∧ x < 2 ^ m then
            vonMangoldtC x - siegelCorrectedModel m none x
          else 0))
      (fun m _ => gowersU3Norm8_nonneg _ _) (Finset.mem_range.mpr (by omega))
  have hexp_ge : 1 ≤ K * Real.exp (-(n : ℝ) ^ ρ) := by
    have h1 : (n : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr hnN
    have h2 : (1 : ℝ) ≤ Real.exp (N₀ : ℝ) * Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have h3 : 1 ≤ M + 1 := le_add_of_nonneg_left hM
    dsimp only [K, ρ]
    rw [Real.rpow_one, mul_assoc]
    exact one_le_mul_of_one_le_of_one_le h3 h2
  have hM1 : M + 1 ≤ K * Real.exp (-(n : ℝ) ^ ρ) := by
    have h1 : (n : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr hnN
    have h2 : (1 : ℝ) ≤ Real.exp (N₀ : ℝ) * Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    dsimp only [K, ρ]
    rw [Real.rpow_one, mul_assoc]
    exact le_mul_of_one_le_right (add_nonneg hM zero_le_one) h2
  have hpow : M + 1 ≤ (K * Real.exp (-(n : ℝ) ^ ρ)) ^ 8 := by
    calc M + 1 ≤ K * Real.exp (-(n : ℝ) ^ ρ) := hM1
      _ = (K * Real.exp (-(n : ℝ) ^ ρ)) ^ 1 := (pow_one _).symm
      _ ≤ (K * Real.exp (-(n : ℝ) ^ ρ)) ^ 8 := pow_le_pow_right₀ hexp_ge (by omega)
  exact le_trans hleM (le_trans (le_add_of_nonneg_right zero_le_one) hpow)

/-- Generic positivity lemma: if `k < N` and `f k ≠ 0`, then `0 < gowersU3Norm8 N f`.
    Kept generic in `N` so concrete moduli (e.g. `N = 32`) are never unfolded. -/
lemma gowersU3Norm8_pos_of_ne_zero {N : ℕ} (hN : 0 < N) {f : ℕ → ℂ} {k : ℕ}
    (hk : k < N) (hfk : f k ≠ 0) : 0 < gowersU3Norm8 N f := by
  have hmem : k ∈ range N := Finset.mem_range.mpr hk
  have hpos_k : 0 < ‖f k‖ ^ 4 := pow_pos (norm_pos_iff.mpr hfk) 4
  have hle : ‖f k‖ ^ 4 ≤ ∑ x ∈ range N, ‖f x‖ ^ 4 :=
    Finset.single_le_sum (f := fun x => ‖f x‖ ^ 4) (fun _ _ => by positivity) hmem
  have hsum_pos : 0 < ∑ x ∈ range N, ‖f x‖ ^ 4 := lt_of_lt_of_le hpos_k hle
  have hpos : 0 < (1 / ((N : ℝ) ^ 4)) * (∑ x ∈ range N, ‖f x‖ ^ 4) ^ 2 :=
    mul_pos (div_pos zero_lt_one (pow_pos (Nat.cast_pos.mpr hN) 4)) (sq_pos_of_pos hsum_pos)
  exact lt_of_lt_of_le hpos (gowersU3Norm8_ge_l4_sq N hN f)

/-- **Rule 25 Audit — Zero-Error Strengthening Derives `False` (`lengU3_zero_error_false`, `PROVED`):**
    If one strengthens the `U³` error bound in `LengU3PrimeInput` to `0` at `n = 2`,
    then `False` follows for **every** `exc : Option ((ℕ → ℂ) × ℝ)`!
    Proof: at `n = 2`, `Q0Scale 2 = exp(2^{1/10}) > 2`, so `roughSieveWeight (Q0Scale 2) 2 = 0`,
    hence `siegelCorrectedModel 2 exc 2 = 0`, while `vonMangoldtC 2 = log 2 > 0`; by
    `gowersU3Norm8_ge_l4_sq`, `gowersU3Norm8 32 f ≥ (1/32^4) * (log 2)^8 > 0`, contradicting `≤ 0`. -/
theorem lengU3_zero_error_false (exc : Option ((ℕ → ℂ) × ℝ))
    (hzero : gowersU3Norm8 (8 * 2 ^ 2)
      (fun x => if 1 ≤ x ∧ x < 2 ^ 2 then
          vonMangoldtC x - siegelCorrectedModel 2 exc x
        else 0) ≤ 0) : False := by
  generalize hN_def : (8 * 2 ^ 2 : ℕ) = N at hzero
  generalize hf_def : (fun x =>
    if 1 ≤ x ∧ x < 2 ^ 2 then vonMangoldtC x - siegelCorrectedModel 2 exc x else 0) = f at hzero
  have h2ltQ : (2 : ℝ) < Q0Scale 2 := by
    unfold Q0Scale
    have hlog4 : (1 : ℝ) < Real.log (((2 ^ 2 : ℕ) : ℝ)) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he := Real.exp_one_lt_d9
      norm_num at he ⊢
      linarith
    have hpow : (1 : ℝ) < (Real.log (((2 ^ 2 : ℕ) : ℝ))) ^ ((1 : ℝ) / 10) := by
      calc (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 10) := (Real.one_rpow _).symm
        _ < (Real.log (((2 ^ 2 : ℕ) : ℝ))) ^ ((1 : ℝ) / 10) :=
          Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) hlog4 (by norm_num : (0 : ℝ) < 1 / 10)
    have hexp : Real.exp 1 < Real.exp ((Real.log (((2 ^ 2 : ℕ) : ℝ))) ^ ((1 : ℝ) / 10)) :=
      Real.exp_lt_exp.mpr hpow
    have he2 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      linarith
    exact lt_trans he2 hexp
  have hWQ2 : WQ0 2 2 = 0 := by
    unfold WQ0 roughSieveWeight
    rw [if_neg (by norm_num : (2 : ℕ) ≠ 0)]
    have hnot : ¬ (∀ p : ℕ, p.Prime → (p : ℝ) < Q0Scale 2 → ¬ p ∣ 2) := by
      intro h
      exact h 2 Nat.prime_two (by simpa using h2ltQ) dvd_rfl
    rw [if_neg hnot]
  have hS2 : siegelCorrectedModel 2 exc 2 = 0 := by
    cases exc with
    | none => exact hWQ2
    | some p =>
      rcases p with ⟨χ, σ⟩
      simp [siegelCorrectedModel, hWQ2]
  have hf2 : f 2 = ((Real.log 2 : ℝ) : ℂ) := by
    rw [← hf_def]
    simp only [show 1 ≤ 2 ∧ 2 < 2 ^ 2 by omega, and_self, ↓reduceIte, hS2, sub_zero,
      vonMangoldtC, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_ofNat]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf2_ne : f 2 ≠ 0 := by
    rw [hf2]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hlog2)
  have hNpos : 0 < N := by omega
  have h2ltN : 2 < N := by omega
  have hgt : 0 < gowersU3Norm8 N f :=
    gowersU3Norm8_pos_of_ne_zero hNpos h2ltN hf2_ne
  exact not_le_of_gt hgt hzero

/-- **Rule 25 Audit — Loose Predicate Defect in `V36a.Item6.LengU3PrimeInput` (`PROVED`):**
    Duet A's `LengU3PrimeInput` only constrains `exc = some (χ, σ)` by `(∀ x, ‖χ x‖ ≤ 1) ∧ 0 < σ ∧ σ < 1`,
    which admits the trivial constant function `χ ≡ 1` with `σ` arbitrarily close to `1`,
    driving `siegelCorrectedModel n (some (fun _ => 1, σ)) x → 0` at every `x ≥ 1`.
    `LengU3PrimeTheorem_Printed` closes this loophole by requiring a non-principal real
    `DirichletCharacter ℂ f` (`χ ≠ 1`, `2 ≤ f ≤ Q0Scale n`). -/
theorem v36a_loose_exc_allows_trivial_chi (n : ℕ) (x : ℕ) (hx : 1 ≤ x) (ε : ℝ) (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧
      (∀ k : ℕ, ‖(1 : ℂ)‖ ≤ 1) ∧
      ‖siegelCorrectedModel n (some (fun _ => (1 : ℂ), σ)) x‖ ≤ ε * ‖WQ0 n x‖ := by
  by_cases hx1 : x = 1
  · subst hx1
    refine ⟨1 / 2, by norm_num, by norm_num, fun _ => by simp, ?_⟩
    simp [siegelCorrectedModel]
    positivity
  · have hx_gt1 : (1 : ℝ) < (x : ℝ) := by
      have : 2 ≤ x := by omega
      exact_mod_cast (by omega : 1 < x)
    have hlogx : 0 < Real.log (x : ℝ) := Real.log_pos hx_gt1
    -- Choose `σ ∈ (0, 1)` close enough to `1` that `1 - x^(σ - 1) ≤ ε`
    let δ : ℝ := min (1 / 2) (ε / (2 * Real.log (x : ℝ)))
    have hδ0 : 0 < δ := by positivity
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let σ : ℝ := 1 - δ
    refine ⟨σ, by linarith, by linarith, fun _ => by simp, ?_⟩
    unfold siegelCorrectedModel
    dsimp only
    rw [if_neg (by omega : x ≠ 0), one_mul, norm_mul]
    have hsub : σ - 1 = -δ := by dsimp only [σ]; ring
    rw [hsub]
    have hxpow_le : (x : ℝ) ^ (-δ) ≤ 1 := by
      rw [Real.rpow_def_of_pos (by linarith)]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have h1sub : 1 - (x : ℝ) ^ (-δ) ≤ ε := by
      have hlin : 1 - δ * Real.log (x : ℝ) ≤ Real.exp (-δ * Real.log (x : ℝ)) := by
        have := Real.add_one_le_exp (-δ * Real.log (x : ℝ))
        linarith
      have hrp : (x : ℝ) ^ (-δ) = Real.exp (-δ * Real.log (x : ℝ)) := by
        rw [Real.rpow_def_of_pos (by linarith)]; ring_nf
      rw [hrp]
      have hδlog : δ * Real.log (x : ℝ) ≤ ε / 2 := by
        have hle : δ ≤ ε / (2 * Real.log (x : ℝ)) := min_le_right _ _
        calc δ * Real.log (x : ℝ)
            ≤ (ε / (2 * Real.log (x : ℝ))) * Real.log (x : ℝ) :=
              mul_le_mul_of_nonneg_right hle (le_of_lt hlogx)
          _ = ε / 2 := by field_simp
      linarith
    have hnorm_sub : ‖(1 : ℂ) - (((x : ℝ) ^ (-δ) : ℝ) : ℂ)‖ = 1 - (x : ℝ) ^ (-δ) := by
      have hcast : (1 : ℂ) - (((x : ℝ) ^ (-δ) : ℝ) : ℂ) = ((1 - (x : ℝ) ^ (-δ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hnorm_sub, mul_comm]
    exact mul_le_mul_of_nonneg_right h1sub (norm_nonneg _)

/-! ## Section 3: Stage 1 — Abel Partial Summation for the Siegel-Zero Factor -/

/-- **Exact Discrete Abel Partial Summation Bound (`abel_partial_sum_bound`, `PROVED`):**
    For any `L ≤ U`, sequence `a : ℕ → ℂ`, nonneg nonincreasing real weights `b : ℕ → ℝ`,
    and uniform partial-sum bound `M` (`∀ k ∈ Icc L U, ‖∑ x ∈ Ico L k, a x‖ ≤ M`),
    `‖∑ x ∈ Ico L U, a x * (b x : ℂ)‖ ≤ M * b L`. -/
theorem abel_partial_sum_bound {L U : ℕ} (hLU : L ≤ U)
    (a : ℕ → ℂ) (b : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hb_nn : ∀ x, L ≤ x → x ≤ U → 0 ≤ b x)
    (hb_anti : ∀ x, L ≤ x → x + 1 < U → b (x + 1) ≤ b x)
    (hpart : ∀ k, L ≤ k → k ≤ U → ‖∑ x ∈ Finset.Ico L k, a x‖ ≤ M) :
    ‖∑ x ∈ Finset.Ico L U, a x * (b x : ℂ)‖ ≤ M * b L := by
  by_cases hEq : L = U
  · subst hEq
    simp only [Finset.Ico_self, Finset.sum_empty, norm_zero]
    exact mul_nonneg hM (hb_nn L le_rfl le_rfl)
  · have hlt : L < U := lt_of_le_of_ne hLU hEq
    -- Partial sums `S k = ∑ x ∈ Ico L k, a x`
    let S : ℕ → ℂ := fun k => ∑ x ∈ Finset.Ico L k, a x
    have hS_step : ∀ x, L ≤ x → a x = S (x + 1) - S x := by
      intro x hx
      dsimp only [S]
      rw [Finset.sum_Ico_succ_top hx]
      ring
    have hab : ∑ x ∈ Finset.Ico L U, a x * (b x : ℂ) =
        S U * (b (U - 1) : ℂ) +
        ∑ x ∈ Finset.Ico L (U - 1), S (x + 1) * ((b x - b (x + 1) : ℝ) : ℂ) := by
      -- Prove by induction on `U ≥ L + 1`
      have hab_d : ∀ d : ℕ, ∑ x ∈ Finset.Ico L (L + d + 1), a x * (b x : ℂ) =
          S (L + d + 1) * (b (L + d) : ℂ) +
          ∑ x ∈ Finset.Ico L (L + d), S (x + 1) * ((b x - b (x + 1) : ℝ) : ℂ) := by
        intro d
        induction d with
        | zero =>
          have hI : Finset.Ico L (L + 0 + 1) = {L} := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
          have hI0 : Finset.Ico L (L + 0) = ∅ := by simp
          simp only [hI, Finset.sum_singleton, hI0, Finset.sum_empty, add_zero, S]
          simp [hI]
        | succ d ih =>
          have hstep1 : Finset.Ico L (L + (d + 1) + 1) =
              insert (L + d + 1) (Finset.Ico L (L + d + 1)) := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnotmem1 : L + d + 1 ∉ Finset.Ico L (L + d + 1) := by simp
          have hstep2 : Finset.Ico L (L + (d + 1)) =
              insert (L + d) (Finset.Ico L (L + d)) := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnotmem2 : L + d ∉ Finset.Ico L (L + d) := by simp
          rw [hstep1, Finset.sum_insert hnotmem1, ih, hstep2, Finset.sum_insert hnotmem2,
            hS_step (L + d + 1) (by omega)]
          have heq1 : L + (d + 1) + 1 = (L + d + 1) + 1 := by omega
          have heq2 : L + (d + 1) = L + d + 1 := by omega
          rw [heq1, heq2]; push_cast; ring
      obtain ⟨d, rfl⟩ : ∃ d, U = L + d + 1 := ⟨U - L - 1, by omega⟩
      simpa [Nat.add_sub_cancel] using hab_d d
    rw [hab]
    calc ‖S U * (b (U - 1) : ℂ) +
            ∑ x ∈ Finset.Ico L (U - 1), S (x + 1) * ((b x - b (x + 1) : ℝ) : ℂ)‖
        ≤ ‖S U * (b (U - 1) : ℂ)‖ +
            ‖∑ x ∈ Finset.Ico L (U - 1), S (x + 1) * ((b x - b (x + 1) : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ M * b (U - 1) +
            ∑ x ∈ Finset.Ico L (U - 1), M * (b x - b (x + 1)) := by
          refine add_le_add ?_ ?_
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb_nn (U - 1) (by omega) (by omega))]
            exact mul_le_mul_of_nonneg_right (hpart U hLU le_rfl) (hb_nn (U - 1) (by omega) (by omega))
          · calc ‖∑ x ∈ Finset.Ico L (U - 1), S (x + 1) * ((b x - b (x + 1) : ℝ) : ℂ)‖
                ≤ ∑ x ∈ Finset.Ico L (U - 1), ‖S (x + 1) * ((b x - b (x + 1) : ℝ) : ℂ)‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ x ∈ Finset.Ico L (U - 1), M * (b x - b (x + 1)) := by
                  refine Finset.sum_le_sum fun x hx => ?_
                  have hxL : L ≤ x := (Finset.mem_Ico.mp hx).1
                  have hxU : x + 1 < U := by have := (Finset.mem_Ico.mp hx).2; omega
                  have hdiff : 0 ≤ b x - b (x + 1) := sub_nonneg.mpr (hb_anti x hxL hxU)
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff]
                  exact mul_le_mul_of_nonneg_right (hpart (x + 1) (by omega) (by omega)) hdiff
      _ = M * (b (U - 1) + ∑ x ∈ Finset.Ico L (U - 1), (b x - b (x + 1))) := by
          rw [← Finset.mul_sum]; ring
      _ = M * b L := by
          congr 1
          have htele_d : ∀ d : ℕ, b (L + d) + ∑ x ∈ Finset.Ico L (L + d), (b x - b (x + 1)) = b L := by
            intro d
            induction d with
            | zero => simp
            | succ d ih =>
              rw [show L + (d + 1) = L + d + 1 by omega,
                Finset.sum_Ico_succ_top (by omega : L ≤ L + d)]
              linarith
          have htele : b (U - 1) + ∑ x ∈ Finset.Ico L (U - 1), (b x - b (x + 1)) = b L := by
            obtain ⟨d, rfl⟩ : ∃ d, U = L + d + 1 := ⟨U - L - 1, by omega⟩
            simpa [Nat.add_sub_cancel] using htele_d d
          exact htele

/-- **Stage 1 Siegel Weight Partial Summation (`siegel_weight_abel_bound`, `PROVED`):**
    For `1 ≤ L < U` and `σ ∈ (0, 1)`, removing the smooth weight `x^(σ - 1)` from
    `∑_{x ∈ Ico L U} a x * x^(σ - 1)` costs at most `L^(σ - 1)` times the maximal partial sum
    `M = sup_{L ≤ k ≤ U} ‖∑_{x ∈ Ico L k} a x‖`. -/
theorem siegel_weight_abel_bound {L U : ℕ} (hL : 1 ≤ L) (hLU : L < U) {σ : ℝ} (hσ1 : σ < 1)
    (a : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hpart : ∀ k, L ≤ k → k ≤ U → ‖∑ x ∈ Finset.Ico L k, a x‖ ≤ M) :
    ‖∑ x ∈ Finset.Ico L U, a x * (((x : ℝ) ^ (σ - 1) : ℝ) : ℂ)‖ ≤ M * (L : ℝ) ^ (σ - 1) := by
  refine abel_partial_sum_bound (le_of_lt hLU) a (fun x => (x : ℝ) ^ (σ - 1)) M hM ?_ ?_ hpart
  · intro x hxL _
    exact Real.rpow_nonneg (Nat.cast_nonneg x) _
  · intro x hxL _
    have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : (x : ℝ) ≤ ((x + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ x
    exact Real.rpow_le_rpow_of_nonpos hxpos hle (by linarith)

/-! ## Section 4: Stage 3 — Carry Difference Matrix & Mod-2 Polar Identity -/

/-- The binary carry-difference operator `(Dx)_0 = x_0`, `(Dx)_i = x_i - 2 x_{i-1}` (`i ≥ 1`)
    from `Paper1-v4.6.tex` Stage 2/3. -/
def carryDiffVec {n : ℕ} (x : Fin n → ℤ) : Fin n → ℤ :=
  fun i => if h : i.val = 0 then x i else x i - 2 * x ⟨i.val - 1, by omega⟩

/-- The transpose carry-difference operator `(Dᵀ h)_i = h_i - 2 h_{i+1}` (with `h_n = 0`). -/
def carryDiffTranspose {n : ℕ} (h : Fin n → ℤ) : Fin n → ℤ :=
  fun i => if hlt : i.val + 1 < n then h i - 2 * h ⟨i.val + 1, hlt⟩ else h i

/-- **Exact Carry-Difference Matrix Adjoint Identity (`carry_adjoint_ident`, `PROVED`):**
    `∑_i (Dx)_i * h_i = ∑_i x_i * (Dᵀ h)_i` for all `x, h : Fin n → ℤ`. -/
theorem carry_adjoint_ident {n : ℕ} (x h : Fin n → ℤ) :
    ∑ i : Fin n, carryDiffVec x i * h i = ∑ i : Fin n, x i * carryDiffTranspose h i := by
  have hL : ∑ i : Fin n, carryDiffVec x i * h i =
      ∑ i : Fin n, x i * h i -
      ∑ i : Fin n, if hi : i.val = 0 then (0 : ℤ) else 2 * x ⟨i.val - 1, by omega⟩ * h i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold carryDiffVec
    split_ifs <;> ring
  have hR : ∑ i : Fin n, x i * carryDiffTranspose h i =
      ∑ i : Fin n, x i * h i -
      ∑ i : Fin n, if hlt : i.val + 1 < n then 2 * x i * h ⟨i.val + 1, hlt⟩ else (0 : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold carryDiffTranspose
    split_ifs <;> ring
  rw [hL, hR]
  congr 1
  -- Bijection between `{i : Fin n | i.val ≠ 0}` and `{j : Fin n | j.val + 1 < n}` via `j = i - 1`
  have hshift :
      ∑ i : Fin n, (if hi : i.val = 0 then (0 : ℤ) else 2 * x ⟨i.val - 1, by omega⟩ * h i) =
      ∑ j : Fin n, (if hlt : j.val + 1 < n then 2 * x j * h ⟨j.val + 1, hlt⟩ else (0 : ℤ)) := by
    conv_lhs => rw [← Finset.sum_filter_of_ne (p := fun i : Fin n => i.val ≠ 0) (fun i _ hne => by
      intro h0; exact hne (by simp [h0]))]
    conv_rhs => rw [← Finset.sum_filter_of_ne (p := fun j : Fin n => j.val + 1 < n) (fun j _ hne => by
      by_contra hnot; exact hne (by simp [hnot]))]
    refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩)
      ?_ ?_ ?_ ?_
    · intro i hi
      have hne : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
      have hlt := i.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁.val ≠ 0 := (Finset.mem_filter.mp hi₁).2
      have h2 : i₂.val ≠ 0 := (Finset.mem_filter.mp hi₂).2
      have hval : i₁.val - 1 = i₂.val - 1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro j hj
      have hlt : j.val + 1 < n := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.val + 1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      ext; simp
    · intro i hi
      have hne : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
      have hilt := i.isLt
      have hlt : i.val - 1 + 1 < n := by omega
      simp only [hne, ↓reduceDIte, hlt]
      have hi_eq : (⟨i.val - 1 + 1, hlt⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
      rw [hi_eq]
  exact hshift

/-- **Stage 3 Exact Mod-2 Skew Polar Matrix Identity (`polar_mod2_ident`, `PROVED`):**
    If `A` is symmetric (`Aᵀ = A`) and `D * A = R + Z₁` (over `ZMod 2`), then
    `Z₁ * Dᵀ - D * Z₁ᵀ = D * Rᵀ - R * Dᵀ` over `ZMod 2`.
    This is the exact algebraic identity in `Paper1-v4.6.tex` Stage 3 that makes the
    skew parity sign `(-1)^{hᵀ Z₁ Dᵀ h}` depend only on the inexpensive matrix `R`! -/
theorem polar_mod2_ident {n : ℕ} (D A R Z₁ : Matrix (Fin n) (Fin n) (ZMod 2))
    (hAsym : A.transpose = A) (hsplit : D * A = R + Z₁) :
    Z₁ * D.transpose - D * Z₁.transpose = D * R.transpose - R * D.transpose := by
  have h1 : Z₁ = D * A - R := eq_sub_of_add_eq' hsplit.symm
  rw [h1, Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub,
    Matrix.transpose_mul, hAsym, Matrix.mul_assoc]
  abel

/-! ## Section 5: Stage 4 — Exact 3-Summand `U³` Box Cauchy–Schwarz (`box_cs_u3_three_summands`) -/

/-- **Exact 3-Summand Gowers `U³` Box Cauchy–Schwarz (`box_cs_u3_three_summands`, `PROVED`):**
    For any `N ≥ 1`, `f : ℕ → ℂ`, and `1`-bounded pair functions `F₁ F₂ F₃ : ℕ → ℕ → ℂ`,
    `‖(1 / N^3) ∑_{y₁, y₂, y₃ < N} f((y₁ + y₂ + y₃) % N) * F₁ y₂ y₃ * F₂ y₁ y₃ * F₃ y₁ y₂‖^8 ≤ gowersU3Norm8 N f`.
    Wired directly to Duet A's `DigitSums.H1.V36a.Item6.gowersU3Norm8`. -/
theorem box_cs_u3_three_summands {N : ℕ} (hN : 0 < N) (f : ℕ → ℂ)
    (F₁ F₂ F₃ : ℕ → ℕ → ℂ)
    (hF₁ : ∀ a b, ‖F₁ a b‖ ≤ 1) (hF₂ : ∀ a b, ‖F₂ a b‖ ≤ 1) (hF₃ : ∀ a b, ‖F₃ a b‖ ≤ 1) :
    ‖(1 / ((N : ℂ) ^ 3)) *
      ∑ y₁ ∈ range N, ∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
        f ((y₁ + y₂ + y₃) % N) * F₁ y₂ y₃ * F₂ y₁ y₃ * F₃ y₁ y₂‖ ^ 8 ≤
      gowersU3Norm8 N f := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  -- Step 1: Eliminate `F₁ y₂ y₃` via Cauchy–Schwarz over `(y₂, y₃)`
  let S₀ : ℂ := (1 / ((N : ℂ) ^ 3)) *
    ∑ y₁ ∈ range N, ∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
      f ((y₁ + y₂ + y₃) % N) * F₁ y₂ y₃ * F₂ y₁ y₃ * F₃ y₁ y₂
  have hstep1 : ‖S₀‖ ^ 2 ≤
      (1 / ((N : ℝ) ^ 4)) *
        ∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
          ‖∑ y₁ ∈ range N, f ((y₁ + y₂ + y₃) % N) * F₂ y₁ y₃ * F₃ y₁ y₂‖ ^ 2 := by
    have hreord : S₀ = (1 / ((N : ℂ) ^ 3)) *
        ∑ p ∈ range N ×ˢ range N, F₁ p.1 p.2 *
          (∑ y₁ ∈ range N, f ((y₁ + p.1 + p.2) % N) * F₂ y₁ p.2 * F₃ y₁ p.1) := by
      dsimp only [S₀]; congr 1
      rw [Finset.sum_product]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₃ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₁ _ => by ring
    rw [hreord, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, mul_pow, div_pow, one_pow]
    have htri : ‖∑ p ∈ range N ×ˢ range N, F₁ p.1 p.2 *
        (∑ y₁ ∈ range N, f ((y₁ + p.1 + p.2) % N) * F₂ y₁ p.2 * F₃ y₁ p.1)‖ ≤
        ∑ p ∈ range N ×ˢ range N,
          ‖∑ y₁ ∈ range N, f ((y₁ + p.1 + p.2) % N) * F₂ y₁ p.2 * F₃ y₁ p.1‖ := by
      calc ‖∑ p ∈ range N ×ˢ range N, _‖
          ≤ ∑ p ∈ range N ×ˢ range N, ‖F₁ p.1 p.2 * _‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ range N ×ˢ range N, ‖_‖ := Finset.sum_le_sum fun p _ => by
            rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hF₁ p.1 p.2)
    have hcs := sq_sum_le_card_mul_sum_sq (s := range N ×ˢ range N)
      (f := fun p => ‖∑ y₁ ∈ range N, f ((y₁ + p.1 + p.2) % N) * F₂ y₁ p.2 * F₃ y₁ p.1‖)
    simp only [Finset.card_product, Finset.card_range, Nat.cast_mul] at hcs
    have hsq := le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hcs
    conv at hsq => rhs; rw [Finset.sum_product]
    calc 1 / ((N : ℝ) ^ 3) ^ 2 * ‖∑ p ∈ range N ×ˢ range N, _‖ ^ 2
        ≤ 1 / ((N : ℝ) ^ 3) ^ 2 * ((N : ℝ) * (N : ℝ) *
            ∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
              ‖∑ y₁ ∈ range N, f ((y₁ + y₂ + y₃) % N) * F₂ y₁ y₃ * F₃ y₁ y₂‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (1 / ((N : ℝ) ^ 4)) *
            ∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
              ‖∑ y₁ ∈ range N, f ((y₁ + y₂ + y₃) % N) * F₂ y₁ y₃ * F₃ y₁ y₂‖ ^ 2 := by
          field_simp
  -- Expand Step 1 RHS as a sum over `h₁, y₁, y₃` of `G₂ * ∑_{y₂} Δ₁ f * G₃`
  let Δ₁ : ℕ → ℕ → ℂ := fun h₁ z => f (z % N) * starRingEnd ℂ (f ((z + h₁) % N))
  let G₂ : ℕ → ℕ → ℕ → ℂ := fun y₁ h₁ y₃ => F₂ y₁ y₃ * starRingEnd ℂ (F₂ ((y₁ + h₁) % N) y₃)
  let G₃ : ℕ → ℕ → ℕ → ℂ := fun y₁ h₁ y₂ => F₃ y₁ y₂ * starRingEnd ℂ (F₃ ((y₁ + h₁) % N) y₂)
  have hG₂ : ∀ y₁ h₁ y₃, ‖G₂ y₁ h₁ y₃‖ ≤ 1 := fun y₁ h₁ y₃ => by
    dsimp only [G₂]; rw [norm_mul, Complex.norm_conj]
    exact mul_le_one₀ (hF₂ _ _) (norm_nonneg _) (hF₂ _ _)
  have hG₃ : ∀ y₁ h₁ y₂, ‖G₃ y₁ h₁ y₂‖ ≤ 1 := fun y₁ h₁ y₂ => by
    dsimp only [G₃]; rw [norm_mul, Complex.norm_conj]
    exact mul_le_one₀ (hF₃ _ _) (norm_nonneg _) (hF₃ _ _)
  have hexp1 : ((∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
        ‖∑ y₁ ∈ range N, f ((y₁ + y₂ + y₃) % N) * F₂ y₁ y₃ * F₃ y₁ y₂‖ ^ 2 : ℝ) : ℂ) =
      ∑ h₁ ∈ range N, ∑ y₁ ∈ range N, ∑ y₃ ∈ range N,
        G₂ y₁ h₁ y₃ * (∑ y₂ ∈ range N, Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂) := by
    push_cast
    have hper : ∀ y₂ y₃ : ℕ,
        ((‖∑ y₁ ∈ range N, f ((y₁ + y₂ + y₃) % N) * F₂ y₁ y₃ * F₃ y₁ y₂‖ : ℝ) : ℂ) ^ 2 =
        ∑ y₁ ∈ range N, ∑ h₁ ∈ range N,
          G₂ y₁ h₁ y₃ * (Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂) := by
      intro y₂ y₃
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      have hsh := sum_range_add_mod hN y₁ (fun z =>
        starRingEnd ℂ (f ((z + y₂ + y₃) % N) * F₂ z y₃ * F₃ z y₂))
      have hsh' : ∑ z ∈ range N, starRingEnd ℂ (f ((z + y₂ + y₃) % N) * F₂ z y₃ * F₃ z y₂) =
          ∑ h₁ ∈ range N, starRingEnd ℂ (f (((y₁ + h₁) % N + y₂ + y₃) % N) *
            F₂ ((y₁ + h₁) % N) y₃ * F₃ ((y₁ + h₁) % N) y₂) := by
        have hL : ∑ z ∈ range N, starRingEnd ℂ (f ((z + y₂ + y₃) % N) * F₂ z y₃ * F₃ z y₂) =
            ∑ z ∈ range N, starRingEnd ℂ (f ((z % N + y₂ + y₃) % N) * F₂ (z % N) y₃ * F₃ (z % N) y₂) :=
          Finset.sum_congr rfl fun z hz => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hz)]
        rw [hL, ← hsh]
        refine Finset.sum_congr rfl fun h₁ _ => by rw [add_comm h₁ y₁]
      rw [hsh', Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      have hm : ((y₁ + h₁) % N + y₂ + y₃) % N = (y₁ + y₂ + y₃ + h₁) % N := by
        rw [add_assoc ((y₁ + h₁) % N), Nat.mod_add_mod]; congr 1; omega
      rw [hm]
      dsimp only [G₂, G₃, Δ₁]
      simp only [map_mul]
      ring
    simp_rw [hper]
    -- Reorder `∑ y₂, ∑ y₃, ∑ y₁, ∑ h₁` → `∑ h₁, ∑ y₁, ∑ y₃, ∑ y₂`
    calc ∑ y₂ ∈ range N, ∑ y₃ ∈ range N, ∑ y₁ ∈ range N, ∑ h₁ ∈ range N,
            G₂ y₁ h₁ y₃ * (Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂)
        = ∑ y₃ ∈ range N, ∑ y₂ ∈ range N, ∑ y₁ ∈ range N, ∑ h₁ ∈ range N,
            G₂ y₁ h₁ y₃ * (Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂) := Finset.sum_comm
      _ = ∑ y₃ ∈ range N, ∑ y₁ ∈ range N, ∑ y₂ ∈ range N, ∑ h₁ ∈ range N,
            G₂ y₁ h₁ y₃ * (Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y₃ ∈ range N, ∑ y₁ ∈ range N, ∑ h₁ ∈ range N, ∑ y₂ ∈ range N,
            G₂ y₁ h₁ y₃ * (Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y₁ ∈ range N, ∑ y₃ ∈ range N, ∑ h₁ ∈ range N, ∑ y₂ ∈ range N,
            G₂ y₁ h₁ y₃ * (Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂) := Finset.sum_comm
      _ = ∑ y₁ ∈ range N, ∑ h₁ ∈ range N, ∑ y₃ ∈ range N, ∑ y₂ ∈ range N,
            G₂ y₁ h₁ y₃ * (Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ h₁ ∈ range N, ∑ y₁ ∈ range N, ∑ y₃ ∈ range N, ∑ y₂ ∈ range N,
            G₂ y₁ h₁ y₃ * (Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂) := Finset.sum_comm
      _ = ∑ h₁ ∈ range N, ∑ y₁ ∈ range N, ∑ y₃ ∈ range N,
            G₂ y₁ h₁ y₃ * ∑ y₂ ∈ range N, Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂ := by
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  -- Step 2: Eliminate `G₂ y₁ h₁ y₃` via Cauchy–Schwarz over `(h₁, y₁, y₃)`
  have hstep2 : ‖S₀‖ ^ 4 ≤
      (1 / ((N : ℝ) ^ 5)) *
        ∑ h₁ ∈ range N, ∑ y₁ ∈ range N, ∑ y₃ ∈ range N,
          ‖∑ y₂ ∈ range N, Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂‖ ^ 2 := by
    have hnn1 : 0 ≤ ∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
        ‖∑ y₁ ∈ range N, f ((y₁ + y₂ + y₃) % N) * F₂ y₁ y₃ * F₃ y₁ y₂‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have htri2 : ∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
        ‖∑ y₁ ∈ range N, f ((y₁ + y₂ + y₃) % N) * F₂ y₁ y₃ * F₃ y₁ y₂‖ ^ 2 ≤
        ∑ p ∈ (range N ×ˢ range N) ×ˢ range N,
          ‖∑ y₂ ∈ range N, Δ₁ p.1.1 (p.1.2 + y₂ + p.2) * G₃ p.1.2 p.1.1 y₂‖ := by
      have h1 : ∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
          ‖∑ y₁ ∈ range N, f ((y₁ + y₂ + y₃) % N) * F₂ y₁ y₃ * F₃ y₁ y₂‖ ^ 2 =
          ‖((∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
            ‖∑ y₁ ∈ range N, f ((y₁ + y₂ + y₃) % N) * F₂ y₁ y₃ * F₃ y₁ y₂‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnn1]
      rw [h1, hexp1]
      have hprod : ∑ h₁ ∈ range N, ∑ y₁ ∈ range N, ∑ y₃ ∈ range N,
          G₂ y₁ h₁ y₃ * (∑ y₂ ∈ range N, Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂) =
          ∑ p ∈ (range N ×ˢ range N) ×ˢ range N,
            G₂ p.1.2 p.1.1 p.2 * (∑ y₂ ∈ range N, Δ₁ p.1.1 (p.1.2 + y₂ + p.2) * G₃ p.1.2 p.1.1 y₂) := by
        rw [Finset.sum_product, Finset.sum_product]
      rw [hprod]
      calc ‖∑ p ∈ (range N ×ˢ range N) ×ˢ range N, _‖
          ≤ ∑ p ∈ (range N ×ˢ range N) ×ˢ range N, ‖G₂ p.1.2 p.1.1 p.2 * _‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ (range N ×ˢ range N) ×ˢ range N, ‖_‖ :=
            Finset.sum_le_sum fun p _ => by
              rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hG₂ _ _ _)
    have hcs2 := sq_sum_le_card_mul_sum_sq (s := (range N ×ˢ range N) ×ˢ range N)
      (f := fun p => ‖∑ y₂ ∈ range N, Δ₁ p.1.1 (p.1.2 + y₂ + p.2) * G₃ p.1.2 p.1.1 y₂‖)
    simp only [Finset.card_product, Finset.card_range, Nat.cast_mul] at hcs2
    have hsq2 := le_trans (pow_le_pow_left₀ hnn1 htri2 2) hcs2
    rw [Finset.sum_product, Finset.sum_product] at hsq2
    have hsq1 := pow_le_pow_left₀ (sq_nonneg ‖S₀‖) hstep1 2
    calc ‖S₀‖ ^ 4 = (‖S₀‖ ^ 2) ^ 2 := by ring
      _ ≤ (1 / ((N : ℝ) ^ 4)) ^ 2 *
            (∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
              ‖∑ y₁ ∈ range N, f ((y₁ + y₂ + y₃) % N) * F₂ y₁ y₃ * F₃ y₁ y₂‖ ^ 2) ^ 2 := by
          simpa [mul_pow] using hsq1
      _ ≤ (1 / ((N : ℝ) ^ 4)) ^ 2 *
            ((N : ℝ) * (N : ℝ) * (N : ℝ) *
              ∑ h₁ ∈ range N, ∑ y₁ ∈ range N, ∑ y₃ ∈ range N,
                ‖∑ y₂ ∈ range N, Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq2 (by positivity)
      _ = (1 / ((N : ℝ) ^ 5)) *
            ∑ h₁ ∈ range N, ∑ y₁ ∈ range N, ∑ y₃ ∈ range N,
              ‖∑ y₂ ∈ range N, Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂‖ ^ 2 := by
          field_simp
  -- Expand Step 2 RHS as a sum over `h₁, h₂, y₁, y₂` of `H₃ * ∑_{y₃} delta2 N f h₁ h₂ (y₁+y₂+y₃)`
  let H₃ : ℕ → ℕ → ℕ → ℕ → ℂ := fun y₁ h₁ y₂ h₂ =>
    G₃ y₁ h₁ y₂ * starRingEnd ℂ (G₃ y₁ h₁ ((y₂ + h₂) % N))
  have hH₃ : ∀ y₁ h₁ y₂ h₂, ‖H₃ y₁ h₁ y₂ h₂‖ ≤ 1 := fun y₁ h₁ y₂ h₂ => by
    dsimp only [H₃]; rw [norm_mul, Complex.norm_conj]
    exact mul_le_one₀ (hG₃ _ _ _) (norm_nonneg _) (hG₃ _ _ _)
  have hexp2 : ((∑ h₁ ∈ range N, ∑ y₁ ∈ range N, ∑ y₃ ∈ range N,
        ‖∑ y₂ ∈ range N, Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂‖ ^ 2 : ℝ) : ℂ) =
      ∑ h₁ ∈ range N, ∑ h₂ ∈ range N, ∑ y₁ ∈ range N, ∑ y₂ ∈ range N,
        H₃ y₁ h₁ y₂ h₂ * (∑ x ∈ range N, delta2 N f h₁ h₂ x) := by
    push_cast
    have hper2 : ∀ h₁ y₁ y₃ : ℕ,
        ((‖∑ y₂ ∈ range N, Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂‖ : ℝ) : ℂ) ^ 2 =
        ∑ y₂ ∈ range N, ∑ h₂ ∈ range N,
          H₃ y₁ h₁ y₂ h₂ * delta2 N f h₁ h₂ (y₁ + y₂ + y₃) := by
      intro h₁ y₁ y₃
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      have hsh := sum_range_add_mod hN y₂ (fun z =>
        starRingEnd ℂ (Δ₁ h₁ (y₁ + z + y₃) * G₃ y₁ h₁ z))
      have hsh' : ∑ z ∈ range N, starRingEnd ℂ (Δ₁ h₁ (y₁ + z + y₃) * G₃ y₁ h₁ z) =
          ∑ h₂ ∈ range N, starRingEnd ℂ (Δ₁ h₁ (y₁ + (y₂ + h₂) % N + y₃) *
            G₃ y₁ h₁ ((y₂ + h₂) % N)) := by
        have hL : ∑ z ∈ range N, starRingEnd ℂ (Δ₁ h₁ (y₁ + z + y₃) * G₃ y₁ h₁ z) =
            ∑ z ∈ range N, starRingEnd ℂ (Δ₁ h₁ (y₁ + z % N + y₃) * G₃ y₁ h₁ (z % N)) :=
          Finset.sum_congr rfl fun z hz => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hz)]
        rw [hL, ← hsh]
        refine Finset.sum_congr rfl fun h₂ _ => by rw [add_comm h₂ y₂]
      rw [hsh', Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      dsimp only [H₃, Δ₁, delta2]
      have hm1 : (y₁ + (y₂ + h₂) % N + y₃) % N = (y₁ + y₂ + y₃ + h₂) % N := by
        calc (y₁ + (y₂ + h₂) % N + y₃) % N
            = (((y₂ + h₂) % N) + (y₁ + y₃)) % N := by congr 1; omega
          _ = (y₂ + h₂ + (y₁ + y₃)) % N := Nat.mod_add_mod _ _ _
          _ = (y₁ + y₂ + y₃ + h₂) % N := by congr 1; omega
      have hm2 : (y₁ + (y₂ + h₂) % N + y₃ + h₁) % N = (y₁ + y₂ + y₃ + h₁ + h₂) % N := by
        calc (y₁ + (y₂ + h₂) % N + y₃ + h₁) % N
            = (((y₂ + h₂) % N) + (y₁ + y₃ + h₁)) % N := by congr 1; omega
          _ = (y₂ + h₂ + (y₁ + y₃ + h₁)) % N := Nat.mod_add_mod _ _ _
          _ = (y₁ + y₂ + y₃ + h₁ + h₂) % N := by congr 1; omega
      rw [hm1, hm2]
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    simp_rw [hper2]
    -- Reorder `∑ h₁, ∑ y₁, ∑ y₃, ∑ y₂, ∑ h₂` → `∑ h₁, ∑ h₂, ∑ y₁, ∑ y₂, ∑ y₃` and shift `y₃`
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    have hshift_y3 : ∀ h₂ y₁ y₂ : ℕ,
        ∑ y₃ ∈ range N, delta2 N f h₁ h₂ (y₁ + y₂ + y₃) =
        ∑ x ∈ range N, delta2 N f h₁ h₂ x := by
      intro h₂ y₁ y₂
      have hs := sum_range_add_mod hN (y₁ + y₂) (fun z => delta2 N f h₁ h₂ z)
      have hcomm : ∑ y₃ ∈ range N, delta2 N f h₁ h₂ (y₁ + y₂ + y₃) =
          ∑ y₃ ∈ range N, delta2 N f h₁ h₂ ((y₃ + (y₁ + y₂)) % N) := by
        refine Finset.sum_congr rfl fun y₃ _ => ?_
        unfold delta2
        have h0 : (y₁ + y₂ + y₃) % N = ((y₃ + (y₁ + y₂)) % N) % N := by rw [Nat.mod_mod]; congr 1; omega
        have h1' : (y₁ + y₂ + y₃ + h₁) % N = ((y₃ + (y₁ + y₂)) % N + h₁) % N := by
          rw [Nat.mod_add_mod]; congr 1; omega
        have h2' : (y₁ + y₂ + y₃ + h₂) % N = ((y₃ + (y₁ + y₂)) % N + h₂) % N := by
          rw [Nat.mod_add_mod]; congr 1; omega
        have h12' : (y₁ + y₂ + y₃ + h₁ + h₂) % N = ((y₃ + (y₁ + y₂)) % N + h₁ + h₂) % N := by
          rw [add_assoc ((y₃ + (y₁ + y₂)) % N), Nat.mod_add_mod]; congr 1; omega
        rw [h0, h1', h2', h12']
      rw [hcomm, hs]
      refine Finset.sum_congr rfl fun x hx => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]
    calc ∑ y₁ ∈ range N, ∑ y₃ ∈ range N, ∑ y₂ ∈ range N, ∑ h₂ ∈ range N,
            H₃ y₁ h₁ y₂ h₂ * delta2 N f h₁ h₂ (y₁ + y₂ + y₃)
        = ∑ y₁ ∈ range N, ∑ y₂ ∈ range N, ∑ y₃ ∈ range N, ∑ h₂ ∈ range N,
            H₃ y₁ h₁ y₂ h₂ * delta2 N f h₁ h₂ (y₁ + y₂ + y₃) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y₁ ∈ range N, ∑ y₂ ∈ range N, ∑ h₂ ∈ range N, ∑ y₃ ∈ range N,
            H₃ y₁ h₁ y₂ h₂ * delta2 N f h₁ h₂ (y₁ + y₂ + y₃) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y₁ ∈ range N, ∑ h₂ ∈ range N, ∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
            H₃ y₁ h₁ y₂ h₂ * delta2 N f h₁ h₂ (y₁ + y₂ + y₃) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ h₂ ∈ range N, ∑ y₁ ∈ range N, ∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
            H₃ y₁ h₁ y₂ h₂ * delta2 N f h₁ h₂ (y₁ + y₂ + y₃) := Finset.sum_comm
      _ = ∑ h₂ ∈ range N, ∑ y₁ ∈ range N, ∑ y₂ ∈ range N,
            H₃ y₁ h₁ y₂ h₂ * ∑ x ∈ range N, delta2 N f h₁ h₂ x := by
          refine Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun y₁ _ =>
            Finset.sum_congr rfl fun y₂ _ => by rw [← Finset.mul_sum, hshift_y3]
  -- Step 3: Eliminate `H₃ y₁ h₁ y₂ h₂` via Cauchy–Schwarz over `(h₁, h₂, y₁, y₂)`
  have hnn2 : 0 ≤ ∑ h₁ ∈ range N, ∑ y₁ ∈ range N, ∑ y₃ ∈ range N,
      ‖∑ y₂ ∈ range N, Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htri3 : ∑ h₁ ∈ range N, ∑ y₁ ∈ range N, ∑ y₃ ∈ range N,
      ‖∑ y₂ ∈ range N, Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂‖ ^ 2 ≤
      ((N : ℝ) ^ 2) * ∑ h₁ ∈ range N, ∑ h₂ ∈ range N, ‖∑ x ∈ range N, delta2 N f h₁ h₂ x‖ := by
    have h1 : ∑ h₁ ∈ range N, ∑ y₁ ∈ range N, ∑ y₃ ∈ range N,
        ‖∑ y₂ ∈ range N, Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂‖ ^ 2 =
        ‖((∑ h₁ ∈ range N, ∑ y₁ ∈ range N, ∑ y₃ ∈ range N,
          ‖∑ y₂ ∈ range N, Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn2]
    rw [h1, hexp2]
    calc ‖∑ h₁ ∈ range N, ∑ h₂ ∈ range N, ∑ y₁ ∈ range N, ∑ y₂ ∈ range N,
            H₃ y₁ h₁ y₂ h₂ * ∑ x ∈ range N, delta2 N f h₁ h₂ x‖
        ≤ ∑ h₁ ∈ range N, ∑ h₂ ∈ range N, ∑ y₁ ∈ range N, ∑ y₂ ∈ range N,
            ‖H₃ y₁ h₁ y₂ h₂ * ∑ x ∈ range N, delta2 N f h₁ h₂ x‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ =>
            le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ =>
              le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)))
      _ ≤ ∑ h₁ ∈ range N, ∑ h₂ ∈ range N, ∑ _y₁ ∈ range N, ∑ _y₂ ∈ range N,
            ‖∑ x ∈ range N, delta2 N f h₁ h₂ x‖ := by
          refine Finset.sum_le_sum fun h₁ _ => Finset.sum_le_sum fun h₂ _ =>
            Finset.sum_le_sum fun y₁ _ => Finset.sum_le_sum fun y₂ _ => ?_
          rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hH₃ _ _ _ _)
      _ = ((N : ℝ) ^ 2) * ∑ h₁ ∈ range N, ∑ h₂ ∈ range N, ‖∑ x ∈ range N, delta2 N f h₁ h₂ x‖ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hcs3 := sq_sum_le_card_mul_sum_sq (s := range N ×ˢ range N)
    (f := fun p => ‖∑ x ∈ range N, delta2 N f p.1 p.2 x‖)
  simp only [Finset.card_product, Finset.card_range, Nat.cast_mul] at hcs3
  rw [Finset.sum_product, Finset.sum_product] at hcs3
  have hsq3 : (∑ h₁ ∈ range N, ∑ y₁ ∈ range N, ∑ y₃ ∈ range N,
      ‖∑ y₂ ∈ range N, Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂‖ ^ 2) ^ 2 ≤
      ((N : ℝ) ^ 6) * ∑ h₁ ∈ range N, ∑ h₂ ∈ range N, ‖∑ x ∈ range N, delta2 N f h₁ h₂ x‖ ^ 2 := by
    calc (∑ h₁ ∈ range N, ∑ y₁ ∈ range N, ∑ y₃ ∈ range N,
            ‖∑ y₂ ∈ range N, Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂‖ ^ 2) ^ 2
        ≤ (((N : ℝ) ^ 2) * ∑ h₁ ∈ range N, ∑ h₂ ∈ range N,
            ‖∑ x ∈ range N, delta2 N f h₁ h₂ x‖) ^ 2 := pow_le_pow_left₀ hnn2 htri3 2
      _ = ((N : ℝ) ^ 4) * (∑ h₁ ∈ range N, ∑ h₂ ∈ range N,
            ‖∑ x ∈ range N, delta2 N f h₁ h₂ x‖) ^ 2 := by ring
      _ ≤ ((N : ℝ) ^ 4) * ((N : ℝ) * (N : ℝ) *
            ∑ h₁ ∈ range N, ∑ h₂ ∈ range N, ‖∑ x ∈ range N, delta2 N f h₁ h₂ x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs3 (by positivity)
      _ = ((N : ℝ) ^ 6) * ∑ h₁ ∈ range N, ∑ h₂ ∈ range N,
            ‖∑ x ∈ range N, delta2 N f h₁ h₂ x‖ ^ 2 := by ring
  rw [gowersU3Norm8_eq_sum_sq N hN f]
  have hsq2_pow := pow_le_pow_left₀ (by positivity : 0 ≤ ‖S₀‖ ^ 4) hstep2 2
  calc ‖S₀‖ ^ 8 = (‖S₀‖ ^ 4) ^ 2 := by ring
    _ ≤ ((1 / ((N : ℝ) ^ 5)) ^ 2) *
          (∑ h₁ ∈ range N, ∑ y₁ ∈ range N, ∑ y₃ ∈ range N,
            ‖∑ y₂ ∈ range N, Δ₁ h₁ (y₁ + y₂ + y₃) * G₃ y₁ h₁ y₂‖ ^ 2) ^ 2 := by
        simpa [mul_pow] using hsq2_pow
    _ ≤ ((1 / ((N : ℝ) ^ 5)) ^ 2) *
          (((N : ℝ) ^ 6) * ∑ h₁ ∈ range N, ∑ h₂ ∈ range N,
            ‖∑ x ∈ range N, delta2 N f h₁ h₂ x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq3 (by positivity)
    _ = (1 / ((N : ℝ) ^ 4)) *
          ∑ h₁ ∈ range N, ∑ h₂ ∈ range N, ‖∑ x ∈ range N, delta2 N f h₁ h₂ x‖ ^ 2 := by
        field_simp

/-! ## Section 6: End-to-End Stage 3–4 Wiring to `V36a.Item6.intervalExpAvg` -/

/-- **Stage 3–4 Conditional Closure (`thm_real_quad_stage34_from_inexpensive_lift`, `PROVED`):**
    Suppose `n ≥ 1`, `L ≤ U ≤ 2^n`, and `g : ℕ → ℂ` satisfies the `U³` bound
    `gowersU3Norm8 (8 * 2^n) (1_{[1, 2^n)} * g) ≤ ε_U3 ^ 8` (supplied by
    `LengU3PrimeTheorem_Printed`). If the real-quadratic phase `e(quadDigitPhase a l A x)`
    on `[L, U)` admits a Stage-3/4 3-summand decomposition into `M` terms of `1`-bounded pair
    functions `(F₁, F₂, F₃)` on `ℋ = ℤ / (8 · 2^n) ℤ` with total `L¹` weight `≤ W_lift` and
    truncation error `≤ ε_trunc`, then
    `‖intervalExpAvg n L U g a l A‖ ≤ ε_trunc + 8 * W_lift * ε_U3`. -/
theorem thm_real_quad_stage34_from_inexpensive_lift
    {n L U : ℕ} (hLU : L ≤ U) (hU : U ≤ 2 ^ n)
    (g : ℕ → ℂ) (a : ℝ) (l : Fin n → ℝ) (A : Fin n → Fin n → ℝ)
    {ε_U3 W_lift ε_trunc : ℝ} (hε : 0 ≤ ε_U3) (hW : 0 ≤ W_lift)
    (hU3 : gowersU3Norm8 (8 * 2 ^ n) (fun x => if 1 ≤ x ∧ x < 2 ^ n then g x else 0) ≤ ε_U3 ^ 8)
    {ι : Type*} (I : Finset ι) (c : ι → ℂ)
    (F₁ F₂ F₃ : ι → ℕ → ℕ → ℂ)
    (hF₁ : ∀ i ∈ I, ∀ u v, ‖F₁ i u v‖ ≤ 1)
    (hF₂ : ∀ i ∈ I, ∀ u v, ‖F₂ i u v‖ ≤ 1)
    (hF₃ : ∀ i ∈ I, ∀ u v, ‖F₃ i u v‖ ≤ 1)
    (hc_sum : ∑ i ∈ I, ‖c i‖ ≤ W_lift)
    (hlift :
      let N : ℕ := 8 * 2 ^ n
      let f : ℕ → ℂ := fun x => if 1 ≤ x ∧ x < 2 ^ n then g x else 0
      ‖intervalExpAvg n L U g a l A -
        ∑ i ∈ I, c i * ((8 : ℂ) * ((1 / ((N : ℂ) ^ 3)) *
          ∑ y₁ ∈ range N, ∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
            f ((y₁ + y₂ + y₃) % N) * F₁ i y₂ y₃ * F₂ i y₁ y₃ * F₃ i y₁ y₂))‖ ≤ ε_trunc) :
    ‖intervalExpAvg n L U g a l A‖ ≤ ε_trunc + 8 * W_lift * ε_U3 := by
  let N : ℕ := 8 * 2 ^ n
  let f : ℕ → ℂ := fun x => if 1 ≤ x ∧ x < 2 ^ n then g x else 0
  have hN : 0 < N := by dsimp only [N]; positivity
  have hterm : ∀ i ∈ I,
      ‖(1 / ((N : ℂ) ^ 3)) *
        ∑ y₁ ∈ range N, ∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
          f ((y₁ + y₂ + y₃) % N) * F₁ i y₂ y₃ * F₂ i y₁ y₃ * F₃ i y₁ y₂‖ ≤ ε_U3 := by
    intro i hi
    have hbox := box_cs_u3_three_summands hN f (F₁ i) (F₂ i) (F₃ i)
      (hF₁ i hi) (hF₂ i hi) (hF₃ i hi)
    have hpow8 : ‖(1 / ((N : ℂ) ^ 3)) *
        ∑ y₁ ∈ range N, ∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
          f ((y₁ + y₂ + y₃) % N) * F₁ i y₂ y₃ * F₂ i y₁ y₃ * F₃ i y₁ y₂‖ ^ 8 ≤ ε_U3 ^ 8 :=
      le_trans hbox hU3
    by_contra hgt
    push_neg at hgt
    have hlt8 : ε_U3 ^ 8 < ‖(1 / ((N : ℂ) ^ 3)) *
        ∑ y₁ ∈ range N, ∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
          f ((y₁ + y₂ + y₃) % N) * F₁ i y₂ y₃ * F₂ i y₁ y₃ * F₃ i y₁ y₂‖ ^ 8 :=
      pow_lt_pow_left₀ hgt hε (by norm_num)
    linarith
  have hsum_le :
      ‖∑ i ∈ I, c i * ((8 : ℂ) * ((1 / ((N : ℂ) ^ 3)) *
        ∑ y₁ ∈ range N, ∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
          f ((y₁ + y₂ + y₃) % N) * F₁ i y₂ y₃ * F₂ i y₁ y₃ * F₃ i y₁ y₂))‖ ≤
        8 * W_lift * ε_U3 := by
    calc ‖∑ i ∈ I, _‖
        ≤ ∑ i ∈ I, ‖c i * ((8 : ℂ) * ((1 / ((N : ℂ) ^ 3)) *
            ∑ y₁ ∈ range N, ∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
              f ((y₁ + y₂ + y₃) % N) * F₁ i y₂ y₃ * F₂ i y₁ y₃ * F₃ i y₁ y₂))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ I, ‖c i‖ * (8 * ε_U3) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_mul, show ‖(8 : ℂ)‖ = (8 : ℝ) by norm_num]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hterm i hi) (by norm_num)) (norm_nonneg _)
      _ = (∑ i ∈ I, ‖c i‖) * (8 * ε_U3) := (Finset.sum_mul _ _ _).symm
      _ ≤ W_lift * (8 * ε_U3) := mul_le_mul_of_nonneg_right hc_sum (by positivity)
      _ = 8 * W_lift * ε_U3 := by ring
  set S_lift : ℂ := ∑ i ∈ I, c i * ((8 : ℂ) * ((1 / ((N : ℂ) ^ 3)) *
    ∑ y₁ ∈ range N, ∑ y₂ ∈ range N, ∑ y₃ ∈ range N,
      f ((y₁ + y₂ + y₃) % N) * F₁ i y₂ y₃ * F₂ i y₁ y₃ * F₃ i y₁ y₂))
  have hlift' : ‖intervalExpAvg n L U g a l A - S_lift‖ ≤ ε_trunc := hlift
  have htri : ‖intervalExpAvg n L U g a l A‖ ≤
      ‖intervalExpAvg n L U g a l A - S_lift‖ + ‖S_lift‖ := by
    calc ‖intervalExpAvg n L U g a l A‖
        = ‖(intervalExpAvg n L U g a l A - S_lift) + S_lift‖ := by rw [sub_add_cancel]
      _ ≤ ‖intervalExpAvg n L U g a l A - S_lift‖ + ‖S_lift‖ := norm_add_le _ _
  exact le_trans htri (add_le_add hlift' hsum_le)

end
end Intake.Q11767.RealQuadThm15

#print axioms Intake.Q11767.RealQuadThm15.gowersU3Norm8_eq_sum_sq
#print axioms Intake.Q11767.RealQuadThm15.gowersU3Norm8_nonneg
#print axioms Intake.Q11767.RealQuadThm15.gowersU3Norm8_ge_l4_sq
#print axioms Intake.Q11767.RealQuadThm15.leng_printed_implies_v36a
#print axioms Intake.Q11767.RealQuadThm15.lengU3_finite_satisfiable
#print axioms Intake.Q11767.RealQuadThm15.lengU3_zero_error_false
#print axioms Intake.Q11767.RealQuadThm15.v36a_loose_exc_allows_trivial_chi
#print axioms Intake.Q11767.RealQuadThm15.siegel_weight_abel_bound
#print axioms Intake.Q11767.RealQuadThm15.carry_adjoint_ident
#print axioms Intake.Q11767.RealQuadThm15.polar_mod2_ident
#print axioms Intake.Q11767.RealQuadThm15.box_cs_u3_three_summands
#print axioms Intake.Q11767.RealQuadThm15.thm_real_quad_stage34_from_inexpensive_lift
