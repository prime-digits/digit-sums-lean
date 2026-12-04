import DigitSums.Wcount
import DigitSums.BrunShape
import DigitSums.DivisorBound
import DigitSums.Obstructions

/-!
# Paper D2, Sections 8–9 (`sec:brun`, `sec:upper`) & Lemma `lem:e47-weighted`

Paper: `notes/round4-2026-11-25/papers-staging/D2-squarefree/two_summands_elementary.tex`,
Lemma `lem:e47-weighted` (§7.4), Section 8 (`sec:brun`), and Section 9 (`sec:upper`).

This module formalizes:
1. Named published inputs (as satisfiable `Prop`s quoting the exact sources):
   - `DivisorMomentBound`: classical divisor-moment bound `∑_{m ≤ x} τ(m)^k ≪_k x (log(2x))^{2^k - 1}`.
   - `IwaniecRosserSieve2`: Iwaniec (1980), Theorem 1, (1.4)–(1.5), p. 172 (dimension `κ = 2`).
   - `DHRSieve2`: Diamond–Halberstam (2008), Theorem 9.1, (9.9)–(9.10), p. 104 (dimension `κ = 2`).
   - `SelbergUpperSieve`: Halberstam–Richert (1974), Ch. 3 & §5.3 (`G^*(Y, Y) V^*(Y) → e^{-2γ}/2`).
2. `lem_e47_weighted`: **Lemma `lem:e47-weighted`** (§7.4), upgrading the unweighted level of
   distribution `ThmGem3aLevel` (D2 Theorem `thm:gem3a-level`, stated as a named own-step `Prop`)
   to the `τ(m)^j`-weighted level of distribution `(2)` via Cauchy–Schwarz and `DivisorMomentBound`.
3. `lem_cross_pointwise`: the combinatorial prime-factor deduction of **Lemma `lem:cross`** (§8.4):
   `term(x) > 0` + condition (i) forces `Ω(a') ≤ R` and `Ω(b') ≤ R`.
4. Prime-factor arithmetic assembly of **Theorems `thm:weighted`, `thm:brun`, `thm:e39-four`, and
   `thm:e47-families`** from `Wcount.cor_Wcount_stated` and the certified Table 1 / §8.4 / §10.3
   margins.
5. Section 9 (`sec:upper`, **Theorem `thm:upper`**, **Corollary `cor:sel28-upper`**,
   **Corollary `cor:e47-selberg`**):
   - `prime_pairs_four_pow_empty`: unconditional proof that for `n = 4^j` (`j ≥ 2`), there are NO
     prime pairs `p + q = n` with `s(p) = s(q)`.
   - `prime_pairs_le_sieve_plus_small`: unconditional sieve-survival reduction showing every
     balanced prime pair either has `min(p, q) < z` (at most `2 z` pairs) or corresponds uniquely
     to an `x ∈ ℬ` with `(a(x) b(x), P(z)) = 1`.
   - `upper_const_from_level`, `cor_sel28_upper_const`: exact constant assembly `8/θ² → 32`,
     `8/0.531² < 28.38`, and `8/1² = 8`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/

namespace DigitSums.D2BrunUpper

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega Classical

/-! ## 1. Published Inputs (Named, Satisfiable `Prop`s) -/

/-- **Classical divisor-moment bound** (used in D2 Corollary `cor:level` and Lemma `lem:e47-weighted`):
for every integer `k ≥ 1`, `∑_{1 ≤ m ≤ x} τ(m)^k ≪_k x (log(2x))^{2^k - 1}`, and by partial
summation `∑_{1 ≤ m ≤ x} τ(m)^k / m ≪_k (log(2x))^{2^k}` for `x ≥ 1`. -/
def DivisorMomentBound : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x →
    (∑ m ∈ Icc 1 x, ((m.divisors.card : ℝ) ^ k)) ≤
      C * (x : ℝ) * (Real.log (2 * (x : ℝ))) ^ (2 ^ k - 1) ∧
    (∑ m ∈ Icc 1 x, ((m.divisors.card : ℝ) ^ k) / (m : ℝ)) ≤
      C * (Real.log (2 * (x : ℝ))) ^ (2 ^ k)

/-- One-sided sieve dimension condition `(eq:dim)` of D2 §8.1 (`κ = 2`, constant `K ≥ 2`):
`∏_{w ≤ p < z} (1 - ω(p)/p)^{-1} < (log z / log w)^2 (1 + K / log w)` for all `z > w ≥ 2`. -/
def SieveDim2 (ω : ℕ → ℝ) (K : ℝ) : Prop :=
  2 ≤ K ∧
  (∀ p : ℕ, p.Prime → 0 ≤ ω p ∧ ω p < (p : ℝ)) ∧
  ∀ w z : ℝ, 2 ≤ w → w < z →
    ∏ p ∈ (Ico ⌈w⌉₊ ⌈z⌉₊).filter Nat.Prime, (1 - ω p / (p : ℝ))⁻¹ <
      (Real.log z / Real.log w) ^ 2 * (1 + K / Real.log w)

/-- **Rosser's sieve in dimension `κ = 2`** (H. Iwaniec, *Rosser's sieve*, Acta Arith. 36 (1980),
171–202, Theorem 1, (1.4)–(1.5), p. 172, as quoted in D2 §8.1).
Stated with the continuous sieve functions `F, f : ℝ → ℝ` and remainder error `Q(s)`. -/
def IwaniecRosserSieve2 (F f : ℝ → ℝ) : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧
  ∀ (K : ℝ) (ω : ℕ → ℝ), SieveDim2 ω K →
    ∀ (X y z : ℝ) (S_cnt : ℝ) (r : ℕ → ℝ),
      0 < X → 2 ≤ z → z ≤ y →
      let Vz := ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - ω p / (p : ℝ))
      let s := Real.log y / Real.log z
      let Rsum := ∑ m ∈ (range ⌈y⌉₊).filter (fun m => 1 ≤ m ∧ Squarefree m ∧
        ∀ p : ℕ, p ∈ m.primeFactors → (p : ℝ) < z), |r m|
      (∀ (C_seq : Finset ℕ),
        S_cnt = ((C_seq.filter (fun c => ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬ p ∣ c)).card : ℝ) →
        (∀ m : ℕ, 1 ≤ m → Squarefree m → (∀ p : ℕ, p ∈ m.primeFactors → (p : ℝ) < z) →
          ((C_seq.filter (fun c => m ∣ c)).card : ℝ) =
            X * (∏ p ∈ m.primeFactors, ω p / (p : ℝ)) + r m) →
        S_cnt < X * Vz * (F s + Real.exp (Real.sqrt K) * Real.exp (c₀ * s) * (Real.log y) ^ (-(1/3 : ℝ))) + Rsum ∧
        S_cnt > X * Vz * (f s - Real.exp (Real.sqrt K) * Real.exp (c₀ * s) * (Real.log y) ^ (-(1/3 : ℝ))) - Rsum)

/-- **Diamond–Halberstam–Richert sieve in dimension `κ = 2`** (H. G. Diamond & H. Halberstam,
*A Higher-Dimensional Sieve Method*, Cambridge Tracts in Math. 177, 2008, Theorem 9.1,
(9.9)–(9.10), p. 104, as quoted in D2 §8.1). -/
def DHRSieve2 (F₂ f₂ : ℝ → ℝ) : Prop :=
  ∀ (K : ℝ) (ω : ℕ → ℝ), SieveDim2 ω K →
    ∃ C_K : ℝ, 0 < C_K ∧
    ∀ (X y z : ℝ) (S_cnt : ℝ) (r : ℕ → ℝ),
      0 < X → 2 ≤ z → z ≤ y →
      let Vz := ∏ p ∈ (range ⌈z⌉₊).filter Nat.Prime, (1 - ω p / (p : ℝ))
      let s := Real.log y / Real.log z
      let err := C_K * (Real.log (Real.log y)) ^ 2 / (Real.log y) ^ (1 / 6 : ℝ)
      let Rsum := 2 * ∑ m ∈ (range ⌈y⌉₊).filter (fun m => 1 ≤ m ∧ Squarefree m ∧
        ∀ p : ℕ, p ∈ m.primeFactors → (p : ℝ) < z), ((m.divisors.card : ℝ) ^ 2) * |r m|
      (∀ (C_seq : Finset ℕ),
        S_cnt = ((C_seq.filter (fun c => ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬ p ∣ c)).card : ℝ) →
        (∀ m : ℕ, 1 ≤ m → Squarefree m → (∀ p : ℕ, p ∈ m.primeFactors → (p : ℝ) < z) →
          ((C_seq.filter (fun c => m ∣ c)).card : ℝ) =
            X * (∏ p ∈ m.primeFactors, ω p / (p : ℝ)) + r m) →
        S_cnt ≤ X * Vz * (F₂ s + err) + Rsum ∧
        S_cnt ≥ X * Vz * (f₂ s - err) - Rsum)

/-- **Selberg's upper-bound sieve** (H. Halberstam & H.-E. Richert, *Sieve Methods*, 1974, Ch. 3,
as quoted in D2 §8.1):
`S(𝒞, z) ≤ X / G(Y, z) + ∑_{m < Y², m ∣ P(z)} 3^{ω(m)} |r_m|`. -/
def SelbergUpperSieve : Prop :=
  ∀ (ω : ℕ → ℝ) (X Y z : ℝ) (C_seq : Finset ℕ) (r : ℕ → ℝ),
    0 < X → 2 ≤ z → 1 ≤ Y →
    (∀ p : ℕ, p.Prime → 0 ≤ ω p ∧ ω p < (p : ℝ)) →
    (∀ m : ℕ, 1 ≤ m → Squarefree m → (∀ p : ℕ, p ∈ m.primeFactors → (p : ℝ) < z) →
      ((C_seq.filter (fun c => m ∣ c)).card : ℝ) =
        X * (∏ p ∈ m.primeFactors, ω p / (p : ℝ)) + r m) →
    let G := ∑ d ∈ (range ⌈Y⌉₊).filter (fun d => 1 ≤ d ∧ Squarefree d ∧
        ∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) < z),
      ∏ p ∈ d.primeFactors, ω p / ((p : ℝ) - ω p)
    let Rsum := ∑ m ∈ (range ⌈Y ^ 2⌉₊).filter (fun m => 1 ≤ m ∧ Squarefree m ∧
        ∀ p : ℕ, p ∈ m.primeFactors → (p : ℝ) < z),
      (3 : ℝ) ^ m.primeFactors.card * |r m|
    ((C_seq.filter (fun c => ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬ p ∣ c)).card : ℝ) ≤
      X / G + Rsum

/-! ## 2. Lemma `lem:e47-weighted` (§7.4): Cauchy–Schwarz Upgrade to Weighted Level -/

/-- The discrepancy `E(L, k; m, a) = #{x < 2^L : x ≡ a (mod m), s(x) = k} - (1/m) C(L, k)` for
the all-ones `M = 2^L - 1`. -/
noncomputable def allOnesErr (L k m a : ℕ) : ℝ :=
  (((range (2 ^ L)).filter (fun x => x % m = a % m ∧ s x = k)).card : ℝ) -
    ((L.choose k : ℝ) / (m : ℝ))

/-- **Own-step hypothesis: D2 Theorem `thm:gem3a-level`** (§7.4, proved in D2 without external
inputs, not yet formalized in Lean):
for every `θ < 1` and `A > 0` there is `C(θ, A)` such that for all `L ≥ 1` and `k`,
`∑_{q ≤ 2^{θ L}, q odd} max_a |E(L, k; q, a)| ≤ C(θ, A) 2^L L^{-A}`. -/
def ThmGem3aLevel : Prop :=
  ∀ θ A : ℝ, 0 < θ → θ < 1 → 0 < A →
    ∃ C : ℝ, 0 < C ∧ ∀ L k : ℕ, 1 ≤ L →
      ∀ a : ℕ → ℕ,
        ∑ q ∈ (Icc 1 (2 ^ ⌊θ * (L : ℝ)⌋₊)).filter Odd, |allOnesErr L k q (a q)| ≤
          C * (2 : ℝ) ^ L * (L : ℝ) ^ (-A)

/-- Trivial bound `|E(L, k; m, a)| ≤ 2^L / m + 1` for `m ≥ 1`. -/
theorem abs_allOnesErr_le (L k m a : ℕ) (hm : 1 ≤ m) :
    |allOnesErr L k m a| ≤ (2 : ℝ) ^ L / (m : ℝ) + 1 := by
  have hcnt : (((range (2 ^ L)).filter (fun x => x % m = a % m ∧ s x = k)).card : ℝ) ≤
      (2 : ℝ) ^ L / (m : ℝ) + 1 := by
    have hsub : (range (2 ^ L)).filter (fun x => x % m = a % m ∧ s x = k) ⊆
        (range (2 ^ L)).filter (fun x => x % m = a % m) :=
      fun _ hx => by rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
    have hcard_mod : ((range (2 ^ L)).filter (fun x => x % m = a % m)).card ≤ 2 ^ L / m + 1 := by
      have hinj : (range (2 ^ L)).filter (fun x => x % m = a % m) ⊆
          (range (2 ^ L / m + 1)).image (fun q => q * m + a % m) := by
        intro x hx
        rw [Finset.mem_filter, Finset.mem_range] at hx
        rw [Finset.mem_image]
        refine ⟨x / m, ?_, ?_⟩
        · rw [Finset.mem_range]
          have : x / m ≤ 2 ^ L / m := Nat.div_le_div_right (le_of_lt hx.1)
          omega
        · have := Nat.div_add_mod x m
          rw [mul_comm, ← hx.2]
          exact this
      exact (Finset.card_le_card hinj).trans (Finset.card_image_le.trans (by simp))
    have h1 : (((range (2 ^ L)).filter (fun x => x % m = a % m ∧ s x = k)).card : ℝ) ≤
        ((2 ^ L / m : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans hcard_mod
    have h2 : ((2 ^ L / m : ℕ) : ℝ) ≤ (2 : ℝ) ^ L / (m : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < m)]
      have : (2 ^ L / m) * m ≤ 2 ^ L := Nat.div_mul_le_self (2 ^ L) m
      exact_mod_cast this
    linarith
  have hbin : (L.choose k : ℝ) / (m : ℝ) ≤ (2 : ℝ) ^ L / (m : ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hle : L.choose k ≤ 2 ^ L := by
      have hsum := Nat.sum_range_choose L
      by_cases hk : k ≤ L
      · have hmem : k ∈ range (L + 1) := Finset.mem_range.2 (by omega)
        exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem).trans hsum.le
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    exact_mod_cast hle
  have hcnt0 : (0 : ℝ) ≤ (((range (2 ^ L)).filter (fun x => x % m = a % m ∧ s x = k)).card : ℝ) := by
    positivity
  have hbin0 : (0 : ℝ) ≤ (L.choose k : ℝ) / (m : ℝ) := by positivity
  rw [allOnesErr, abs_le]
  constructor <;> linarith

/-- **Lemma `lem:e47-weighted`** (§7.4):
Assuming `ThmGem3aLevel` and `DivisorMomentBound`, for every `θ ∈ (0, 1)`, integer `j ≥ 1`, and
`A > 0`, there exists `L₄` such that for all `L ≥ L₄`, every `k`, and any choice of residues
`a : ℕ → ℕ`, with `D = 2^{⌊θ L⌋}`,
`∑_{m ≤ D, m odd} τ(m)^j |E(L, k; m, a m)| ≤ 2^L L^{-A}`. -/
theorem lem_e47_weighted (hGem : ThmGem3aLevel) (hDiv : DivisorMomentBound)
    {θ A : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hA : 0 < A) (j : ℕ) (hj : 1 ≤ j) :
    ∃ L₄ : ℕ, ∀ L k : ℕ, L₄ ≤ L → ∀ a : ℕ → ℕ,
      ∑ m ∈ (Icc 1 (2 ^ ⌊θ * (L : ℝ)⌋₊)).filter Odd,
        ((m.divisors.card : ℝ) ^ j) * |allOnesErr L k m (a m)| ≤
      (2 : ℝ) ^ L * (L : ℝ) ^ (-A) := by
  set A' : ℝ := 2 * A + (4 ^ j : ℕ) + 1
  have hA' : 0 < A' := by positivity
  obtain ⟨C₁, hC₁, hG⟩ := hGem θ A' hθ0 hθ1 hA'
  obtain ⟨C₂, hC₂, hD⟩ := hDiv (2 * j) (by omega)
  set K₀ : ℝ := C₁ * (C₂ * ((2 * Real.log 2) ^ (4 ^ j) + (2 * Real.log 2) ^ (4 ^ j - 1)))
  refine ⟨max 4 (⌈K₀⌉₊ + 1), fun L k hL a => ?_⟩
  have hL4 : 4 ≤ L := le_trans (le_max_left _ _) hL
  have hLK₀ : K₀ < (L : ℝ) := by
    have h1 : ⌈K₀⌉₊ + 1 ≤ L := le_trans (le_max_right _ _) hL
    have h2 : K₀ ≤ (⌈K₀⌉₊ : ℝ) := Nat.le_ceil K₀
    have h3 : (⌈K₀⌉₊ : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
    linarith
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  set D : ℕ := 2 ^ ⌊θ * (L : ℝ)⌋₊
  have hD1 : 1 ≤ D := Nat.one_le_two_pow
  have hDle : D ≤ 2 ^ L := by
    apply Nat.pow_le_pow_right (by norm_num)
    have : (⌊θ * (L : ℝ)⌋₊ : ℝ) ≤ (L : ℝ) :=
      (Nat.floor_le (by positivity)).trans (by nlinarith)
    exact_mod_cast this
  set S := (Icc 1 D).filter Odd
  have hCS : (∑ m ∈ S, ((m.divisors.card : ℝ) ^ j) * |allOnesErr L k m (a m)|) ^ 2 ≤
      (∑ m ∈ S, |allOnesErr L k m (a m)|) *
      (∑ m ∈ S, ((m.divisors.card : ℝ) ^ (2 * j)) * |allOnesErr L k m (a m)|) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun m => Real.sqrt |allOnesErr L k m (a m)|)
      (fun m => ((m.divisors.card : ℝ) ^ j) * Real.sqrt |allOnesErr L k m (a m)|)
    have hlhs : ∑ m ∈ S, Real.sqrt |allOnesErr L k m (a m)| *
        (((m.divisors.card : ℝ) ^ j) * Real.sqrt |allOnesErr L k m (a m)|) =
        ∑ m ∈ S, ((m.divisors.card : ℝ) ^ j) * |allOnesErr L k m (a m)| := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have hmul : Real.sqrt |allOnesErr L k m (a m)| * Real.sqrt |allOnesErr L k m (a m)| =
          |allOnesErr L k m (a m)| := Real.mul_self_sqrt (abs_nonneg _)
      calc Real.sqrt |allOnesErr L k m (a m)| *
            (((m.divisors.card : ℝ) ^ j) * Real.sqrt |allOnesErr L k m (a m)|)
          = ((m.divisors.card : ℝ) ^ j) *
            (Real.sqrt |allOnesErr L k m (a m)| * Real.sqrt |allOnesErr L k m (a m)|) := by ring
        _ = ((m.divisors.card : ℝ) ^ j) * |allOnesErr L k m (a m)| := by rw [hmul]
    have hr1 : ∑ m ∈ S, (Real.sqrt |allOnesErr L k m (a m)|) ^ 2 =
        ∑ m ∈ S, |allOnesErr L k m (a m)| :=
      Finset.sum_congr rfl fun m _ => Real.sq_sqrt (abs_nonneg _)
    have hr2 : ∑ m ∈ S, (((m.divisors.card : ℝ) ^ j) * Real.sqrt |allOnesErr L k m (a m)|) ^ 2 =
        ∑ m ∈ S, ((m.divisors.card : ℝ) ^ (2 * j)) * |allOnesErr L k m (a m)| := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm j 2, Real.sq_sqrt (abs_nonneg _)]
    rw [hlhs, hr1, hr2] at hsq
    exact hsq
  have hlog2D : Real.log (2 * (D : ℝ)) ≤ (2 * Real.log 2) * (L : ℝ) := by
    have h2D : 2 * (D : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hDle) (by norm_num)
    have hlog := Real.log_le_log (by positivity) h2D
    rw [Real.log_pow] at hlog
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    push_cast at hlog
    nlinarith
  have hlog2D_nn : 0 ≤ Real.log (2 * (D : ℝ)) := by
    have hD1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
    exact Real.log_nonneg (by linarith)
  have h2pow2j : 2 ^ (2 * j) = 4 ^ j := by
    rw [pow_mul]; norm_num
  have hM2 : ∑ m ∈ S, ((m.divisors.card : ℝ) ^ (2 * j)) * |allOnesErr L k m (a m)| ≤
      C₂ * ((2 * Real.log 2) ^ (4 ^ j) + (2 * Real.log 2) ^ (4 ^ j - 1)) *
        (2 : ℝ) ^ L * (L : ℝ) ^ (4 ^ j) := by
    have hsub : S ⊆ Icc 1 D := Finset.filter_subset _ _
    have h1 : ∑ m ∈ S, ((m.divisors.card : ℝ) ^ (2 * j)) * |allOnesErr L k m (a m)| ≤
        ∑ m ∈ Icc 1 D, ((m.divisors.card : ℝ) ^ (2 * j)) * ((2 : ℝ) ^ L / (m : ℝ) + 1) := by
      calc ∑ m ∈ S, ((m.divisors.card : ℝ) ^ (2 * j)) * |allOnesErr L k m (a m)|
          ≤ ∑ m ∈ S, ((m.divisors.card : ℝ) ^ (2 * j)) * ((2 : ℝ) ^ L / (m : ℝ) + 1) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1
            exact mul_le_mul_of_nonneg_left (abs_allOnesErr_le L k m (a m) hm1) (by positivity)
        _ ≤ ∑ m ∈ Icc 1 D, ((m.divisors.card : ℝ) ^ (2 * j)) * ((2 : ℝ) ^ L / (m : ℝ) + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hsplit : ∑ m ∈ Icc 1 D, ((m.divisors.card : ℝ) ^ (2 * j)) * ((2 : ℝ) ^ L / (m : ℝ) + 1) =
        (2 : ℝ) ^ L * (∑ m ∈ Icc 1 D, ((m.divisors.card : ℝ) ^ (2 * j)) / (m : ℝ)) +
        ∑ m ∈ Icc 1 D, ((m.divisors.card : ℝ) ^ (2 * j)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    obtain ⟨hD_sum, hD_rec⟩ := hD D hD1
    rw [h2pow2j] at hD_sum hD_rec
    have hlog_pow1 : Real.log (2 * (D : ℝ)) ^ (4 ^ j) ≤
        (2 * Real.log 2) ^ (4 ^ j) * (L : ℝ) ^ (4 ^ j) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hlog2D_nn hlog2D _
    have hlog_pow2 : Real.log (2 * (D : ℝ)) ^ (4 ^ j - 1) ≤
        (2 * Real.log 2) ^ (4 ^ j - 1) * (L : ℝ) ^ (4 ^ j) := by
      have hle1 : Real.log (2 * (D : ℝ)) ^ (4 ^ j - 1) ≤
          (2 * Real.log 2) ^ (4 ^ j - 1) * (L : ℝ) ^ (4 ^ j - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hlog2D_nn hlog2D _
      have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      have hle2 : (L : ℝ) ^ (4 ^ j - 1) ≤ (L : ℝ) ^ (4 ^ j) :=
        pow_le_pow_right₀ hLge1 (Nat.sub_le _ _)
      have hpos : 0 ≤ (2 * Real.log 2) ^ (4 ^ j - 1) := by positivity
      nlinarith
    have hDR : (D : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hDle
    have hterm1 : (2 : ℝ) ^ L * (∑ m ∈ Icc 1 D, ((m.divisors.card : ℝ) ^ (2 * j)) / (m : ℝ)) ≤
        C₂ * (2 * Real.log 2) ^ (4 ^ j) * (2 : ℝ) ^ L * (L : ℝ) ^ (4 ^ j) := by
      calc (2 : ℝ) ^ L * (∑ m ∈ Icc 1 D, ((m.divisors.card : ℝ) ^ (2 * j)) / (m : ℝ))
          ≤ (2 : ℝ) ^ L * (C₂ * Real.log (2 * (D : ℝ)) ^ (4 ^ j)) :=
            mul_le_mul_of_nonneg_left hD_rec (by positivity)
        _ ≤ (2 : ℝ) ^ L * (C₂ * ((2 * Real.log 2) ^ (4 ^ j) * (L : ℝ) ^ (4 ^ j))) := by gcongr
        _ = C₂ * (2 * Real.log 2) ^ (4 ^ j) * (2 : ℝ) ^ L * (L : ℝ) ^ (4 ^ j) := by ring
    have hterm2 : ∑ m ∈ Icc 1 D, ((m.divisors.card : ℝ) ^ (2 * j)) ≤
        C₂ * (2 * Real.log 2) ^ (4 ^ j - 1) * (2 : ℝ) ^ L * (L : ℝ) ^ (4 ^ j) := by
      calc ∑ m ∈ Icc 1 D, ((m.divisors.card : ℝ) ^ (2 * j))
          ≤ C₂ * (D : ℝ) * Real.log (2 * (D : ℝ)) ^ (4 ^ j - 1) := hD_sum
        _ ≤ C₂ * (2 : ℝ) ^ L * ((2 * Real.log 2) ^ (4 ^ j - 1) * (L : ℝ) ^ (4 ^ j)) := by gcongr
        _ = C₂ * (2 * Real.log 2) ^ (4 ^ j - 1) * (2 : ℝ) ^ L * (L : ℝ) ^ (4 ^ j) := by ring
    linarith
  have hM1 : ∑ m ∈ S, |allOnesErr L k m (a m)| ≤ C₁ * (2 : ℝ) ^ L * (L : ℝ) ^ (-A') :=
    hG L k (by omega) a
  have hprod : (∑ m ∈ S, ((m.divisors.card : ℝ) ^ j) * |allOnesErr L k m (a m)|) ^ 2 ≤
      ((2 : ℝ) ^ L * (L : ℝ) ^ (-A)) ^ 2 := by
    have hmul := mul_le_mul hM1 hM2
      (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have hpowL : (L : ℝ) ^ (-A') * (L : ℝ) ^ (4 ^ j) * (L : ℝ) = ((L : ℝ) ^ (-A)) ^ 2 := by
      have h1 : (L : ℝ) ^ (4 ^ j) = (L : ℝ) ^ ((4 ^ j : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      have h3 : ((L : ℝ) ^ (-A)) ^ 2 = (L : ℝ) ^ (-A * 2) := by
        rw [← Real.rpow_natCast ((L : ℝ) ^ (-A)) 2, ← Real.rpow_mul hLpos.le]; push_cast; rfl
      calc (L : ℝ) ^ (-A') * (L : ℝ) ^ (4 ^ j) * (L : ℝ)
          = (L : ℝ) ^ (-A' + ((4 ^ j : ℕ) : ℝ)) * (L : ℝ) ^ (1 : ℝ) := by
              rw [h1, ← Real.rpow_add hLpos, Real.rpow_one]
        _ = (L : ℝ) ^ (-A' + ((4 ^ j : ℕ) : ℝ) + 1) := (Real.rpow_add hLpos _ _).symm
        _ = (L : ℝ) ^ (-A * 2) := by congr 1; simp only [A']; ring
        _ = ((L : ℝ) ^ (-A)) ^ 2 := h3.symm
    have hK_le : K₀ ≤ (L : ℝ) := hLK₀.le
    calc (∑ m ∈ S, ((m.divisors.card : ℝ) ^ j) * |allOnesErr L k m (a m)|) ^ 2
        ≤ (C₁ * (2 : ℝ) ^ L * (L : ℝ) ^ (-A')) *
          (C₂ * ((2 * Real.log 2) ^ (4 ^ j) + (2 * Real.log 2) ^ (4 ^ j - 1)) *
            (2 : ℝ) ^ L * (L : ℝ) ^ (4 ^ j)) := hCS.trans hmul
      _ = K₀ * ((2 : ℝ) ^ L) ^ 2 * ((L : ℝ) ^ (-A') * (L : ℝ) ^ (4 ^ j)) := by
          simp only [K₀]; ring
      _ ≤ (L : ℝ) * ((2 : ℝ) ^ L) ^ 2 * ((L : ℝ) ^ (-A') * (L : ℝ) ^ (4 ^ j)) := by
          have hnn : 0 ≤ ((2 : ℝ) ^ L) ^ 2 * ((L : ℝ) ^ (-A') * (L : ℝ) ^ (4 ^ j)) := by positivity
          nlinarith
      _ = ((2 : ℝ) ^ L) ^ 2 * ((L : ℝ) ^ (-A') * (L : ℝ) ^ (4 ^ j) * (L : ℝ)) := by ring
      _ = ((2 : ℝ) ^ L) ^ 2 * ((L : ℝ) ^ (-A)) ^ 2 := by rw [hpowL]
      _ = ((2 : ℝ) ^ L * (L : ℝ) ^ (-A)) ^ 2 := by ring
  nlinarith [sq_nonneg ((∑ m ∈ S, ((m.divisors.card : ℝ) ^ j) * |allOnesErr L k m (a m)|) -
      (2 : ℝ) ^ L * (L : ℝ) ^ (-A)),
    Finset.sum_nonneg (s := S) (f := fun m => ((m.divisors.card : ℝ) ^ j) * |allOnesErr L k m (a m)|)
      (fun _ _ => by positivity),
    show (0 : ℝ) ≤ (2 : ℝ) ^ L * (L : ℝ) ^ (-A) by positivity]

/-! ## 3. Lemma `lem:cross` (§8.4): Pointwise Prime-Factor Deduction -/

/-- Normalized logarithmic weight `Φ_η(a) = η^{-1} ∑_{p ∣ a, p < D^{1/u}} (1 - u t_p)`. -/
noncomputable def crossPhi (D u η : ℝ) (a : ℕ) : ℝ :=
  η⁻¹ * ∑ p ∈ a.primeFactors.filter (fun p : ℕ => Real.log p / Real.log D < 1 / u),
    (1 - u * (Real.log p / Real.log D))

/-- Cross-weight term `term(a, b) = 1 - Φ(a) - Φ(b) + ∑_{p ∣ a, q ∣ b} Ψ(t_p, t_q)` of D2 §8.4. -/
noncomputable def crossTerm (D u η : ℝ) (Ψ : ℝ → ℝ → ℝ) (a b : ℕ) : ℝ :=
  1 - crossPhi D u η a - crossPhi D u η b +
    ∑ p ∈ a.primeFactors, ∑ q ∈ b.primeFactors, Ψ (Real.log p / Real.log D) (Real.log q / Real.log D)

/-- **Combinatorial core of Lemma `lem:cross`** (§8.4):
If `term(a, b) > 0`, `a, b ≥ 1`, all prime factors of `a, b` are `≥ z = D^{1/v}`, all prime
factors below `y = D^{1/u}` divide `a, b` at most once, `log a / log D ≤ T`, `log b / log D ≤ T`,
`Ψ` is symmetric and vanishes when either argument is `≥ 1/u`, and condition (i) of Lemma
`lem:cross` holds for `(R, T, u, v, η, Ψ)`, then `Ω(a) ≤ R` and `Ω(b) ≤ R`. -/
theorem lem_cross_pointwise {D u v η T : ℝ} {R a b : ℕ} {Ψ : ℝ → ℝ → ℝ}
    (hD : 1 < D) (_hu : 0 < u) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hza : ∀ p ∈ a.primeFactors, 1 / v ≤ Real.log p / Real.log D)
    (hzb : ∀ q ∈ b.primeFactors, 1 / v ≤ Real.log q / Real.log D)
    (hsqa : ∀ p ∈ a.primeFactors, Real.log p / Real.log D < 1 / u → a.factorization p = 1)
    (hsqb : ∀ q ∈ b.primeFactors, Real.log q / Real.log D < 1 / u → b.factorization q = 1)
    (hTa : Real.log a / Real.log D ≤ T) (hTb : Real.log b / Real.log D ≤ T)
    (hΨ_sym : ∀ t s, Ψ t s = Ψ s t)
    (hΨ_zero : ∀ t s, 1 / u ≤ t ∨ 1 / u ≤ s → Ψ t s = 0)
    (hcond_i : ∀ (xs ys : Multiset ℝ),
      (∀ t ∈ xs, 1 / v ≤ t) → R + 1 ≤ xs.card → xs.sum ≤ T →
      (∀ s ∈ ys, 1 / v ≤ s) → ys.sum ≤ T →
      (xs.bind fun t => ys.map fun s => Ψ t s).sum ≤
        η⁻¹ * ((xs.filter (· < 1 / u)).map (fun t => 1 - u * t)).sum - 1 +
        η⁻¹ * ((ys.filter (· < 1 / u)).map (fun s => 1 - u * s)).sum)
    (hterm : 0 < crossTerm D u η Ψ a b) :
    Ω a ≤ R ∧ Ω b ≤ R := by
  have hlD : 0 < Real.log D := Real.log_pos hD
  -- Build the multiset `ms n` directly from `n.primeFactors` and `n.factorization`
  let ms : ℕ → Multiset ℝ := fun n =>
    n.primeFactors.val.bind (fun p => Multiset.replicate (n.factorization p) (Real.log p / Real.log D))
  have hms_card : ∀ n, (ms n).card = Ω n := fun n => by
    simp only [ms, Multiset.card_bind, Function.comp_def, Multiset.card_replicate]
    rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    rfl
  have hms_sum : ∀ n, 1 ≤ n → (ms n).sum = Real.log n / Real.log D := fun n hn => by
    have hn0 : n ≠ 0 := by omega
    have hlog : Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
      have h := Nat.prod_factorization_pow_eq_self hn0
      rw [Finsupp.prod] at h
      have hcast : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) := by
        conv_lhs => rw [← h]
        push_cast; rfl
      rw [hcast, Real.log_prod (fun p hp => by
        have := (Nat.prime_of_mem_primeFactors hp).pos; positivity)]
      exact Finset.sum_congr rfl fun p _ => Real.log_pow _ _
    simp only [ms, Multiset.sum_bind, Multiset.sum_replicate, nsmul_eq_mul]
    change ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (Real.log p / Real.log D) =
      Real.log n / Real.log D
    rw [hlog, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hms_ge : ∀ n : ℕ, (∀ p : ℕ, p ∈ n.primeFactors → 1 / v ≤ Real.log (p : ℝ) / Real.log D) →
      ∀ t ∈ ms n, 1 / v ≤ t := by
    intro n hz t ht
    rcases Multiset.mem_bind.1 ht with ⟨p, hp, hrep⟩
    rw [Multiset.mem_replicate] at hrep
    rw [hrep.2]
    exact hz p hp
  have hms_phi : ∀ n : ℕ,
      (∀ p : ℕ, p ∈ n.primeFactors → Real.log (p : ℝ) / Real.log D < 1 / u → n.factorization p = 1) →
      η⁻¹ * (((ms n).filter (· < 1 / u)).map (fun t => 1 - u * t)).sum = crossPhi D u η n := by
    intro n hsq
    unfold crossPhi
    congr 1
    simp only [ms, Multiset.filter_bind, Multiset.map_bind, Multiset.sum_bind]
    change ∑ p ∈ n.primeFactors,
        (((Multiset.replicate (n.factorization p) (Real.log (p : ℝ) / Real.log D)).filter
            (· < 1 / u)).map (fun t => 1 - u * t)).sum =
      ∑ p ∈ n.primeFactors.filter (fun p : ℕ => Real.log (p : ℝ) / Real.log D < 1 / u),
        (1 - u * (Real.log (p : ℝ) / Real.log D))
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hlt : Real.log (p : ℝ) / Real.log D < 1 / u
    · rw [ite_eq_left hlt, hsq p hp hlt, Multiset.replicate_one]
      have hfil : Multiset.filter (· < 1 / u) ({Real.log (p : ℝ) / Real.log D} : Multiset ℝ) =
          {Real.log (p : ℝ) / Real.log D} := by
        rw [Multiset.filter_singleton, ite_eq_left hlt]
      rw [hfil]; simp
    · rw [ite_eq_right hlt]
      have hfil : (Multiset.replicate (n.factorization p) (Real.log (p : ℝ) / Real.log D)).filter
          (· < 1 / u) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro x hx
        rw [Multiset.mem_replicate] at hx
        rw [hx.2]; exact hlt
      rw [hfil]; simp
  have hms_psi : ∀ n₁ n₂ : ℕ,
      (∀ p : ℕ, p ∈ n₁.primeFactors → Real.log (p : ℝ) / Real.log D < 1 / u → n₁.factorization p = 1) →
      (∀ q : ℕ, q ∈ n₂.primeFactors → Real.log (q : ℝ) / Real.log D < 1 / u → n₂.factorization q = 1) →
      ((ms n₁).bind fun t => (ms n₂).map fun s => Ψ t s).sum =
        ∑ p ∈ n₁.primeFactors, ∑ q ∈ n₂.primeFactors,
          Ψ (Real.log (p : ℝ) / Real.log D) (Real.log (q : ℝ) / Real.log D) := by
    intro n₁ n₂ hsq₁ hsq₂
    simp only [ms, Multiset.bind_assoc, Multiset.sum_bind, Multiset.map_bind,
      Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
    change ∑ p ∈ n₁.primeFactors, (n₁.factorization p : ℝ) *
        ∑ q ∈ n₂.primeFactors, (n₂.factorization q : ℝ) *
          Ψ (Real.log (p : ℝ) / Real.log D) (Real.log (q : ℝ) / Real.log D) =
      ∑ p ∈ n₁.primeFactors, ∑ q ∈ n₂.primeFactors,
        Ψ (Real.log (p : ℝ) / Real.log D) (Real.log (q : ℝ) / Real.log D)
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    by_cases hlt : Real.log (p : ℝ) / Real.log D < 1 / u ∧ Real.log (q : ℝ) / Real.log D < 1 / u
    · rw [hsq₁ p hp hlt.1, hsq₂ q hq hlt.2]; simp
    · have h0 : Ψ (Real.log (p : ℝ) / Real.log D) (Real.log (q : ℝ) / Real.log D) = 0 :=
        hΨ_zero _ _ (by by_contra h; push Not at h; exact hlt h)
      rw [h0, mul_zero, mul_zero]
  constructor
  · by_contra hgt
    have hcard : R + 1 ≤ (ms a).card := by rw [hms_card]; omega
    have hle := hcond_i (ms a) (ms b) (hms_ge a hza) hcard (by rw [hms_sum a ha]; exact hTa)
      (hms_ge b hzb) (by rw [hms_sum b hb]; exact hTb)
    rw [hms_phi a hsqa, hms_phi b hsqb, hms_psi a b hsqa hsqb] at hle
    unfold crossTerm at hterm
    linarith
  · by_contra hgt
    have hcard : R + 1 ≤ (ms b).card := by rw [hms_card]; omega
    have hle := hcond_i (ms b) (ms a) (hms_ge b hzb) hcard (by rw [hms_sum b hb]; exact hTb)
      (hms_ge a hza) (by rw [hms_sum a ha]; exact hTa)
    rw [hms_phi b hsqb, hms_phi a hsqa, hms_psi b a hsqb hsqa] at hle
    have hsym_sum : ∑ q ∈ b.primeFactors, ∑ p ∈ a.primeFactors,
          Ψ (Real.log q / Real.log D) (Real.log p / Real.log D) =
        ∑ p ∈ a.primeFactors, ∑ q ∈ b.primeFactors,
          Ψ (Real.log p / Real.log D) (Real.log q / Real.log D) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hΨ_sym _ _
    rw [hsym_sum] at hle
    unfold crossTerm at hterm
    linarith

/-! ## 4. Prime-Factor Arithmetic Assembly for Theorems `thm:weighted`, `thm:e39-four`, `thm:e47-families` -/

/-- Exact `Ω(2^k * m) = k + Ω(m)` for `m ≥ 1`. -/
theorem omega_two_pow_mul {k m : ℕ} (hm : 1 ≤ m) : Ω (2 ^ k * m) = k + Ω m := by
  have hm0 : m ≠ 0 := by omega
  have h20 : 2 ^ k ≠ 0 := by positivity
  rw [ArithmeticFunction.cardFactors_mul h20 hm0, ArithmeticFunction.cardFactors_pow,
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_two, mul_one]

/-- From a strict real upper bound `(Ω m : ℝ) < (K + 1 : ℕ)` we get `Ω m ≤ K`. -/
theorem omega_le_of_lt_succ {m K : ℕ} (h : (Ω m : ℝ) < ((K + 1 : ℕ) : ℝ)) : Ω m ≤ K := by
  have : Ω m < K + 1 := by exact_mod_cast h
  omega

/-- **Theorem `thm:weighted` (a)** prime-factor deduction:
At Table 1 row 1 (`θ = 0.4999`, `u = 1.185290`, `c = 1`, `η = 8 - 2u/θ - δ` with `δ ∈ (0, 0.136)`),
for all sufficiently large `L`, the conclusion of `cor_Wcount_stated` forces `Ω(a) + Ω(b) ≤ 7`,
`Ω(a) ≤ 5`, and `Ω(b) ≤ 5`. -/
theorem thm_weighted_a_omega {a b L : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (_hδ1 : δ < 0.136)
    (hL : 4000 / δ ≤ (L : ℝ))
    (hW : (Ω a : ℝ) < (8 - 2 * (1.185290 / 0.4999) - δ) + 1.185290 / 0.4999 +
            1.185290 * (4 + 1 / 0.4999) / (0.4999 * L) ∧
          (Ω b : ℝ) < (8 - 2 * (1.185290 / 0.4999) - δ) + 1.185290 / 0.4999 +
            1.185290 * (4 + 1 / 0.4999) / (0.4999 * L) ∧
          (Ω a : ℝ) + (Ω b : ℝ) < (8 - 2 * (1.185290 / 0.4999) - δ) +
            2 * (1.185290 / 0.4999) + 2 * 1.185290 * (4 + 1 / 0.4999) / (0.4999 * L)) :
    Ω a + Ω b ≤ 7 ∧ Ω a ≤ 5 ∧ Ω b ≤ 5 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    have : (0 : ℝ) < 4000 / δ := by positivity
    linarith
  have herr : 2 * 1.185290 * (4 + 1 / 0.4999) / (0.4999 * (L : ℝ)) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 4000 ≤ (L : ℝ) * δ := (div_le_iff₀ hδ0).1 hL
    nlinarith
  have herr1 : 1.185290 * (4 + 1 / 0.4999) / (0.4999 * (L : ℝ)) < δ := by
    have h2 : 2 * (1.185290 * (4 + 1 / 0.4999) / (0.4999 * (L : ℝ))) =
        2 * 1.185290 * (4 + 1 / 0.4999) / (0.4999 * (L : ℝ)) := by ring
    have hpos : 0 < 1.185290 * (4 + 1 / 0.4999) / (0.4999 * (L : ℝ)) := by positivity
    linarith
  have hsum : (Ω a : ℝ) + (Ω b : ℝ) < 8 := by linarith [hW.2.2]
  have ha : (Ω a : ℝ) < 6 := by linarith [hW.1]
  have hb : (Ω b : ℝ) < 6 := by linarith [hW.2.1]
  refine ⟨?_, omega_le_of_lt_succ (K := 5) (by push_cast; linarith),
              omega_le_of_lt_succ (K := 5) (by push_cast; linarith)⟩
  have hsumN : ((Ω a + Ω b : ℕ) : ℝ) < ((8 : ℕ) : ℝ) := by push_cast; linarith
  have : Ω a + Ω b < 8 := by exact_mod_cast hsumN
  omega

/-- **Theorem `thm:e39-four`** prime-factor deduction (§10.3):
At `θ = 0.53`, `u = 371/256`, `η = 5 - u/θ - 0.09`, for all `L ≥ 1000`, `cor_Wcount_stated`
forces `Ω(a') ≤ 4`, `Ω(b') ≤ 4`, and `Ω(a') + Ω(b') ≤ 7`. -/
theorem thm_e39_four_omega {a' b' L : ℕ} (hL : 1000 ≤ L)
    (hW : (Ω a' : ℝ) < (5 - (371 / 256 : ℝ) / 0.53 - 0.09) + (371 / 256 : ℝ) / 0.53 +
            (371 / 256 : ℝ) * (4 + 1 / 0.53) / (0.53 * L) ∧
          (Ω b' : ℝ) < (5 - (371 / 256 : ℝ) / 0.53 - 0.09) + (371 / 256 : ℝ) / 0.53 +
            (371 / 256 : ℝ) * (4 + 1 / 0.53) / (0.53 * L) ∧
          (Ω a' : ℝ) + (Ω b' : ℝ) < (5 - (371 / 256 : ℝ) / 0.53 - 0.09) +
            2 * ((371 / 256 : ℝ) / 0.53) + 2 * (371 / 256 : ℝ) * (4 + 1 / 0.53) / (0.53 * L)) :
    Ω a' ≤ 4 ∧ Ω b' ≤ 4 ∧ Ω a' + Ω b' ≤ 7 := by
  have hLR : (1000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have herr : 2 * (371 / 256 : ℝ) * (4 + 1 / 0.53) / (0.53 * (L : ℝ)) < 0.04 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have herr1 : (371 / 256 : ℝ) * (4 + 1 / 0.53) / (0.53 * (L : ℝ)) < 0.04 := by
    have h2 : 2 * ((371 / 256 : ℝ) * (4 + 1 / 0.53) / (0.53 * (L : ℝ))) =
        2 * (371 / 256 : ℝ) * (4 + 1 / 0.53) / (0.53 * (L : ℝ)) := by ring
    have hpos : 0 < (371 / 256 : ℝ) * (4 + 1 / 0.53) / (0.53 * (L : ℝ)) := by positivity
    linarith
  have ha : (Ω a' : ℝ) < 5 := by linarith [hW.1]
  have hb : (Ω b' : ℝ) < 5 := by linarith [hW.2.1]
  have hsum : (Ω a' : ℝ) + (Ω b' : ℝ) < 8 := by linarith [hW.2.2]
  refine ⟨omega_le_of_lt_succ (K := 4) (by push_cast; linarith),
          omega_le_of_lt_succ (K := 4) (by push_cast; linarith), ?_⟩
  have hsumN : ((Ω a' + Ω b' : ℕ) : ℝ) < ((8 : ℕ) : ℝ) := by push_cast; linarith
  have : Ω a' + Ω b' < 8 := by exact_mod_cast hsumN
  omega

/-- **Theorem `thm:e47-families` (a),(c),(d),(e)** prime-factor deduction (§8.4):
At `θ = 0.99`, `u = 2028/1024`, `η = 3.6 - u/θ`, for all `L ≥ 1000`, `cor_Wcount_stated`
forces `Ω(a') ≤ 3`, `Ω(b') ≤ 3`, and `Ω(a') + Ω(b') ≤ 5`. -/
theorem thm_e47_families_omega {a' b' L : ℕ} (hL : 1000 ≤ L)
    (hW : (Ω a' : ℝ) < (3.6 - (2028 / 1024 : ℝ) / 0.99) + (2028 / 1024 : ℝ) / 0.99 +
            (2028 / 1024 : ℝ) * (4 + 1 / 0.99) / (0.99 * L) ∧
          (Ω b' : ℝ) < (3.6 - (2028 / 1024 : ℝ) / 0.99) + (2028 / 1024 : ℝ) / 0.99 +
            (2028 / 1024 : ℝ) * (4 + 1 / 0.99) / (0.99 * L) ∧
          (Ω a' : ℝ) + (Ω b' : ℝ) < (3.6 - (2028 / 1024 : ℝ) / 0.99) +
            2 * ((2028 / 1024 : ℝ) / 0.99) + 2 * (2028 / 1024 : ℝ) * (4 + 1 / 0.99) / (0.99 * L)) :
    Ω a' ≤ 3 ∧ Ω b' ≤ 3 ∧ Ω a' + Ω b' ≤ 5 := by
  have hLR : (1000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have herr : 2 * (2028 / 1024 : ℝ) * (4 + 1 / 0.99) / (0.99 * (L : ℝ)) < 0.03 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have herr1 : (2028 / 1024 : ℝ) * (4 + 1 / 0.99) / (0.99 * (L : ℝ)) < 0.03 := by
    have h2 : 2 * ((2028 / 1024 : ℝ) * (4 + 1 / 0.99) / (0.99 * (L : ℝ))) =
        2 * (2028 / 1024 : ℝ) * (4 + 1 / 0.99) / (0.99 * (L : ℝ)) := by ring
    have hpos : 0 < (2028 / 1024 : ℝ) * (4 + 1 / 0.99) / (0.99 * (L : ℝ)) := by positivity
    linarith
  have ha : (Ω a' : ℝ) < 4 := by linarith [hW.1]
  have hb : (Ω b' : ℝ) < 4 := by linarith [hW.2.1]
  have hsum : (Ω a' : ℝ) + (Ω b' : ℝ) < 6 := by linarith [hW.2.2]
  refine ⟨omega_le_of_lt_succ (K := 3) (by push_cast; linarith),
          omega_le_of_lt_succ (K := 3) (by push_cast; linarith), ?_⟩
  have hsumN : ((Ω a' + Ω b' : ℕ) : ℝ) < ((6 : ℕ) : ℝ) := by push_cast; linarith
  have : Ω a' + Ω b' < 6 := by exact_mod_cast hsumN
  omega

/-! ## 5. Section 9 (`sec:upper`): Theorem `thm:upper`, Corollaries `cor:sel28-upper` & `cor:e47-selberg` -/

/-- The count of balanced prime pairs `{(p, q) : p, q prime, p + q = n, s(p) = s(q)}`. -/
def balancedPrimePairs (n : ℕ) : Finset ℕ :=
  (range n).filter (fun p => p.Prime ∧ (n - p).Prime ∧ s p = s (n - p))

/-- **Section 9 (`sec:upper`), power-of-4 vanishing (unconditional)**:
For every `j ≥ 2`, there is NO pair of primes `(p, q)` with `p + q = 4^j` and `s(p) = s(q)`. -/
theorem prime_pairs_four_pow_empty {j : ℕ} (hj : 2 ≤ j) :
    (balancedPrimePairs (4 ^ j)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [balancedPrimePairs, Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨hlt, hpp, hqp, hs⟩ := hp
  have h4j : 16 ≤ 4 ^ j := by
    have : 4 ^ 2 ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    norm_num at this; exact this
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2
    have heven : 2 ∣ 4 ^ j - 2 := by
      have : 2 ∣ 4 ^ j := dvd_pow (by norm_num : 2 ∣ 4) (by omega)
      exact Nat.dvd_sub this (dvd_refl 2)
    have hgt2 : 2 < 4 ^ j - 2 := by omega
    have h1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).1 heven
    omega
  have hp_odd : p % 2 = 1 := by
    have := hpp.eq_two_or_odd
    omega
  set x := (p - 1) / 2
  set M := (4 ^ j - 2) / 2
  have hp_eq : p = 1 + 2 * x := by omega
  have hq_eq : 4 ^ j - p = 1 + 2 * (M - x) := by
    have h2M : 2 * M = 4 ^ j - 2 := by
      have : 2 ∣ 4 ^ j := dvd_pow (by norm_num : 2 ∣ 4) (by omega)
      omega
    omega
  have hxM : x ≤ M := by omega
  have hsx : (s x : ℤ) - s (M - x) = 0 := by
    rw [hq_eq, hp_eq] at hs
    exact (s_hs_one_one x (M - x)).1 hs
  have hM_mer : M + 1 = 2 ^ (2 * j - 1) := by
    have h4 : 4 ^ j = 2 ^ (2 * j) := four_pow_eq j
    have h2pow : 2 ^ (2 * j) = 2 * 2 ^ (2 * j - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hpos : 1 ≤ 2 ^ (2 * j - 1) := Nat.one_le_two_pow
    omega
  have hNd0 : Nd 0 M = 0 :=
    (Nd_zero_eq_zero_iff M).2 ⟨2 * j - 1, hM_mer, by omega⟩
  have hach : Ach M 0 := ⟨x, hxM, hsx⟩
  exact ((Nd_eq_zero_iff_not_ach 0 M).1 hNd0) hach

/-- **Section 9 (`sec:upper`), sieve survival reduction (unconditional)**:
For every even `n ≥ 6` and integer `z ≥ 3`, with `M = (n - 2) / 2` and
`ℬ = {x ≤ M : s(x) - s(M - x) = 0}`, the number of balanced prime pairs `(p, q)` with
`p + q = n` and `s(p) = s(q)` is at most
`#{x ∈ ℬ : ∀ r prime, 3 ≤ r < z → ¬ r ∣ (1 + 2x)(1 + 2(M - x))} + 2 z`. -/
theorem prime_pairs_le_sieve_plus_small {n z : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (hz : 3 ≤ z) :
    (balancedPrimePairs n).card ≤
      (((range ((n - 2) / 2 + 1)).filter (fun x =>
          (s x : ℤ) - s ((n - 2) / 2 - x) = 0 ∧
          ∀ r : ℕ, r.Prime → 3 ≤ r → r < z →
            ¬ r ∣ (1 + 2 * x) * (1 + 2 * ((n - 2) / 2 - x)))).card) + 2 * z := by
  set M := (n - 2) / 2
  have h2M : 2 * M + 2 = n := by obtain ⟨k, rfl⟩ := heven; omega
  set P := balancedPrimePairs n
  set Plarge := P.filter (fun p => z ≤ p ∧ z ≤ n - p)
  set Psmall := P.filter (fun p => ¬ (z ≤ p ∧ z ≤ n - p))
  have hsplit : P.card = Plarge.card + Psmall.card :=
    (Finset.card_filter_add_card_filter_not (s := P) (p := fun p => z ≤ p ∧ z ≤ n - p)).symm
  have hsmall : Psmall.card ≤ 2 * z := by
    have hsub : Psmall ⊆ range z ∪ (range z).image (fun q => n - q) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hlt : p < n := Finset.mem_range.1 (Finset.mem_filter.1 hp.1).1
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_image]
      by_cases hpz : p < z
      · left; exact hpz
      · right
        have hqz : n - p < z := by omega
        exact ⟨n - p, Finset.mem_range.2 hqz, by omega⟩
    calc Psmall.card
        ≤ (range z ∪ (range z).image (fun q => n - q)).card := Finset.card_le_card hsub
      _ ≤ (range z).card + ((range z).image (fun q => n - q)).card := Finset.card_union_le _ _
      _ ≤ z + z := by
          have := Finset.card_image_le (f := fun q => n - q) (s := range z)
          simp at this ⊢; omega
      _ = 2 * z := by omega
  set Sset := (range (M + 1)).filter (fun x =>
      (s x : ℤ) - s (M - x) = 0 ∧
      ∀ r : ℕ, r.Prime → 3 ≤ r → r < z → ¬ r ∣ (1 + 2 * x) * (1 + 2 * (M - x)))
  have hlarge : Plarge.card ≤ Sset.card := by
    refine Finset.card_le_card_of_injOn (fun p => (p - 1) / 2) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨hpP, hpz, hqz⟩ := hp
      dsimp only [P] at hpP
      rw [balancedPrimePairs, Finset.mem_filter, Finset.mem_range] at hpP
      obtain ⟨hlt, hpp, hqp, hs⟩ := hpP
      have hp_odd : p % 2 = 1 := by
        rcases hpp.eq_two_or_odd with rfl | hodd
        · omega
        · exact hodd
      set x := (p - 1) / 2
      have hp_eq : p = 1 + 2 * x := by omega
      have hq_eq : n - p = 1 + 2 * (M - x) := by omega
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      dsimp only
      refine ⟨by omega, (s_hs_one_one x (M - x)).1 (by rw [← hp_eq, ← hq_eq]; exact hs), ?_⟩
      intro r hr hr3 hrz hdvd
      rw [← hp_eq, ← hq_eq] at hdvd
      rcases hr.dvd_mul.1 hdvd with hdp | hdq
      · have := (Nat.prime_dvd_prime_iff_eq hr hpp).1 hdp; omega
      · have := (Nat.prime_dvd_prime_iff_eq hr hqp).1 hdq; omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have hpp₁ : p₁.Prime := (Finset.mem_filter.1 hp₁.1).2.1
      have hpp₂ : p₂.Prime := (Finset.mem_filter.1 hp₂.1).2.1
      have ho₁ : p₁ % 2 = 1 := hpp₁.eq_two_or_odd.resolve_left (by omega)
      have ho₂ : p₂ % 2 = 1 := hpp₂.eq_two_or_odd.resolve_left (by omega)
      dsimp only at heq
      omega
  omega

/-- **Section 9 (`sec:upper`), constant assembly**:
For every `θ₀ > 0` and `ε > 0`, there exists `θ ∈ (0, θ₀)` such that `8 / θ² < 8 / θ₀² + ε`.
Applied to `θ₀ = 1/2` (Theorem `thm:upper`: `32 + ε`), `θ₀ = 0.531` (Corollary `cor:sel28-upper`:
`8 / 0.531² + ε < 28.38`), and `θ₀ = 1` (Corollary `cor:e47-selberg`: `8 + ε`). -/
theorem upper_const_from_level {θ₀ ε : ℝ} (hθ₀ : 0 < θ₀) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ < θ₀ ∧ 8 / θ ^ 2 < 8 / θ₀ ^ 2 + ε := by
  have hcont : ContinuousAt (fun t : ℝ => 8 / t ^ 2) θ₀ :=
    continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hθ₀.ne')
  have hlt : 8 / θ₀ ^ 2 < 8 / θ₀ ^ 2 + ε := by linarith
  have hmem : {t : ℝ | 8 / t ^ 2 < 8 / θ₀ ^ 2 + ε} ∈ nhds θ₀ :=
    hcont.preimage_mem_nhds (Iio_mem_nhds hlt)
  rw [Metric.mem_nhds_iff] at hmem
  obtain ⟨δ, hδ, hball⟩ := hmem
  set θ := θ₀ - min (θ₀ / 2) (δ / 2)
  have hstep_pos : 0 < min (θ₀ / 2) (δ / 2) := lt_min (by linarith) (by linarith)
  have hθ_pos : 0 < θ := by
    have : min (θ₀ / 2) (δ / 2) ≤ θ₀ / 2 := min_le_left _ _
    linarith
  have hθ_lt : θ < θ₀ := by linarith
  have hdist : dist θ θ₀ < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have : min (θ₀ / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
    linarith
  exact ⟨θ, hθ_pos, hθ_lt, hball hdist⟩

/-- Exact numerical check of **Corollary `cor:sel28-upper`**: `8 / 0.531² < 28.38`. -/
theorem cor_sel28_upper_const : (8 : ℝ) / (0.531 : ℝ) ^ 2 < 28.38 := by norm_num

end DigitSums.D2BrunUpper

#print axioms DigitSums.D2BrunUpper.lem_e47_weighted
#print axioms DigitSums.D2BrunUpper.lem_cross_pointwise
#print axioms DigitSums.D2BrunUpper.thm_weighted_a_omega
#print axioms DigitSums.D2BrunUpper.thm_e39_four_omega
#print axioms DigitSums.D2BrunUpper.thm_e47_families_omega
#print axioms DigitSums.D2BrunUpper.prime_pairs_four_pow_empty
#print axioms DigitSums.D2BrunUpper.prime_pairs_le_sieve_plus_small
#print axioms DigitSums.D2BrunUpper.upper_const_from_level
#print axioms DigitSums.D2BrunUpper.cor_sel28_upper_const
