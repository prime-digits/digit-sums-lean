import Mathlib
import DigitSums.H4L.Spec
import DigitSums.H4L.Main
import DigitSums.H4L.PQMixedHarm
import DigitSums.H4.GelfondLinear

/-!
# H4P.Spec — `thm:gelfond-main` and `cor:res` as stated in the H4 paper

Statement source: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3; the v4 text has the
same two statements), `thm:gelfond-main` (lines 133–142) and `cor:res` (lines 144–156), with the
proof remarks of lines 759–782 (the `ℚ[x]` and resonant parts) and line 1218 (uniformity of `c`).

Two kinds of declaration:
* the WIDE statements, exactly as wide as the paper, `:= by sorry` by design (this file is a spec):
  `gelfond_main`, `gelfond_main_rat`, `res_integers`, `res_primes`, `res_coprime`;
* `*_of_H4L` (and `*_of_H4`): the part of each wide statement that the sorry-free development
  already covers, derived here without `sorry` from `H4L.Main` + `H4L.PQ.mixed_harm`
  (the exact terms of `H4L.Final.primes` / `H4L.Final.gelfond`; `H4L/Final.lean` is imported
  only through its two ingredients because its `.olean` is not built while the gate runs) and,
  for degree one, from `H4.primes_one_linear` / `H4.gelfond_integers_linear`.

Reading choices (each listed in `notes/duet/out/lean-h4/SPEC-DIFF.md`).
* `s_b`, `e`, the five weights: `H4L.Spec.sb`, `H4L.Spec.e`, `H4L.Spec.IsWeight` (a negative
  argument of `s_b` is read as `0`; this changes every sum or count by `O_P(1)`).
* Intervals `I ⊂ [N, 2N)` are `Ico a a'` with `N ≤ a`, `a' ≤ 2N` (empty allowed), as in `H4L.Spec`.
* "uniformly for `N ≥ 2`": the bound holds for every `N ≥ 2` with one constant `C`.
* "the saving `c` can be chosen in terms of `b, d, γ, D₀` alone": `∃ c` is quantified before `P`
  (and before the weight); `C` after `P`.
* Integer-valued `P ∈ ℚ[x]`: `P(n) ∈ ℤ` for all `n ∈ ℤ`; its value is `⌊P(n)⌋` (`evalZ`).
  "Common denominator `D` of `P`": `D ≥ 1` with `D • P ∈ ℤ[x]` (any such `D`; the formula of
  `cor:res` does not depend on the choice).
* `cor:res`: `x` is real, `x ≥ 2`; "`1 ≤ n ≤ x`" is `n ∈ Icc 1 ⌊x⌋₊`; `π(x) = Nat.primeCounting ⌊x⌋₊`;
  the residue `a` is an integer, `s_b(P(n)) ≡ a (mod m)` is `Int.ModEq m`; `g = gcd(m, b − 1)`;
  "`r mod Dg`" ranges over `0 ≤ r < Dg`, "`r mod g`" over `0 ≤ r < g`. The hypotheses on `b, P` are
  those of `thm:gelfond-main` (`b ≥ 2`, `deg P ≥ 1`, positive leading coefficient), integer-valued
  `P ∈ ℚ[x]` for the integer count, `P ∈ ℤ[x]` for the prime count ("for integral coefficients").
-/

open Polynomial Finset Filter
open H4L.Spec (sb e IsWeight)

namespace H4P.Spec

/-! ## Definitions -/

/-- The sum `∑_{n ∈ [a, a')} f(n) e(γ s_b(P(n)) + R(n))`, for an integer-valued map `Pz = P|_ℤ`. -/
noncomputable def expSum (f : ℕ → ℝ) (b : ℕ) (Pz : ℤ → ℤ) (γ : ℝ) (R : ℝ[X]) (a a' : ℕ) : ℂ :=
  ∑ n ∈ Ico a a', (f n : ℂ) * e (γ * (sb b (Pz n) : ℝ) + R.eval (n : ℝ))

/-- `P ∈ ℚ[x]` is integer-valued on `ℤ`. -/
def IntValued (P : ℚ[X]) : Prop := ∀ n : ℤ, ∃ k : ℤ, P.eval (n : ℚ) = k

/-- The value of an integer-valued `P ∈ ℚ[x]` at `n ∈ ℤ`, as an integer. -/
noncomputable def evalZ (P : ℚ[X]) (n : ℤ) : ℤ := ⌊P.eval (n : ℚ)⌋

/-- `D` is a common denominator of `P`: `D ≥ 1` and `D • P ∈ ℤ[x]`. -/
def IsCommonDenom (D : ℕ) (P : ℚ[X]) : Prop := 1 ≤ D ∧ ∀ i : ℕ, ∃ z : ℤ, (D : ℚ) * P.coeff i = z

/-- `#{1 ≤ n ≤ x : s_b(P(n)) ≡ a (mod m)}`. -/
noncomputable def cntInt (b m : ℕ) (Pz : ℤ → ℤ) (a : ℤ) (x : ℝ) : ℕ :=
  ((Icc 1 ⌊x⌋₊).filter (fun n : ℕ => (sb b (Pz n) : ℤ) ≡ a [ZMOD m])).card

/-- `#{p ≤ x prime : s_b(P(p)) ≡ a (mod m)}`. -/
noncomputable def cntPrime (b m : ℕ) (Pz : ℤ → ℤ) (a : ℤ) (x : ℝ) : ℕ :=
  ((Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n.Prime ∧ (sb b (Pz n) : ℤ) ≡ a [ZMOD m])).card

/-- `#{r mod L : P(r) ≡ a (mod g)}` (used with `L = D g`). -/
noncomputable def resCount (Pz : ℤ → ℤ) (a : ℤ) (g L : ℕ) : ℕ :=
  ((range L).filter (fun r : ℕ => Pz r ≡ a [ZMOD g])).card

/-- `#{r mod g : (r, g) = 1, P(r) ≡ a (mod g)}`. -/
noncomputable def resCountUnit (Pz : ℤ → ℤ) (a : ℤ) (g : ℕ) : ℕ :=
  ((range g).filter (fun r : ℕ => Nat.Coprime r g ∧ Pz r ≡ a [ZMOD g])).card

/-! ## `thm:gelfond-main` (wide statements; `sorry` by design) -/

/-- `thm:gelfond-main`, `P ∈ ℤ[x]`: every degree `d ≥ 1`, every base `b ≥ 2`, the five weights,
uniformly in `N ≥ 2`, `I ⊂ [N, 2N)` and `deg R ≤ D₀`; the saving `c` depends on `b, d, γ, D₀`
only, the constant `C` on `b, P, γ, D₀`. -/
theorem gelfond_main (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 1 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D₀ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∀ f : ℕ → ℝ, IsWeight f → ∀ N : ℕ, 2 ≤ N →
        ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N → ∀ R : ℝ[X], R.natDegree ≤ D₀ →
          ‖expSum f b (fun n => P.eval n) γ R a a'‖ ≤ C * (N : ℝ) ^ (1 - c) := by
  sorry

/-- `thm:gelfond-main`, last sentence: `f = 1` and integer-valued `P ∈ ℚ[x]` (same uniformity). -/
theorem gelfond_main_rat (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 1 ≤ d) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D₀ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℚ[X], IntValued P → P.natDegree = d → 0 < P.leadingCoeff →
      ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
        ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N → ∀ R : ℝ[X], R.natDegree ≤ D₀ →
          ‖expSum (fun _ => 1) b (evalZ P) γ R a a'‖ ≤ C * (N : ℝ) ^ (1 - c) := by
  sorry

/-! ## `cor:res` (wide statements; `sorry` by design) -/

/-- `cor:res`, integer count (resonant law, power-saving error), integer-valued `P ∈ ℚ[x]`. -/
theorem res_integers (b : ℕ) (hb : 2 ≤ b) (P : ℚ[X]) (hP : IntValued P)
    (hd : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (D : ℕ) (hD : IsCommonDenom D P)
    (m : ℕ) (hm : 2 ≤ m) (a : ℤ) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(cntInt b m (evalZ P) a x : ℝ)
          - x / (m * D) * resCount (evalZ P) a (Nat.gcd m (b - 1)) (D * Nat.gcd m (b - 1))|
        ≤ C * x ^ (1 - c') := by
  sorry

/-- `cor:res`, prime count (resonant law, error `O_A(x (log x)^{-A})`), `P ∈ ℤ[x]`. -/
theorem res_primes (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 2 ≤ m) (a : ℤ) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(cntPrime b m (fun n => P.eval n) a x : ℝ)
          - (Nat.primeCounting ⌊x⌋₊ : ℝ) * Nat.gcd m (b - 1)
              / (m * Nat.totient (Nat.gcd m (b - 1)))
              * resCountUnit (fun n => P.eval n) a (Nat.gcd m (b - 1))|
        ≤ C * x / Real.log x ^ A := by
  sorry

/-- `cor:res`, last sentence: if `g = 1` both distributions are uniform with power-saving errors
(integer count: integer-valued `P ∈ ℚ[x]`; prime count: `P ∈ ℤ[x]`). -/
theorem res_coprime (b : ℕ) (hb : 2 ≤ b) (m : ℕ) (hm : 2 ≤ m) (hcop : Nat.Coprime m (b - 1))
    (a : ℤ) :
    (∀ P : ℚ[X], IntValued P → 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
        |(cntInt b m (evalZ P) a x : ℝ) - x / m| ≤ C * x ^ (1 - c')) ∧
    (∀ P : ℤ[X], 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
        |(cntPrime b m (fun n => P.eval n) a x : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) / m|
          ≤ C * x ^ (1 - c')) := by
  sorry

/-! ## The parts already covered by the sorry-free development -/

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold H4L.Spec.e
  have : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- From `N ≥ N₀` to every `N ≥ 2`: lower `c` to `min c 1` and add the finite part to `C`. -/
lemma extend_from_N0 (f : ℕ → ℝ) (b : ℕ) (Pz : ℤ → ℤ) (γ : ℝ) (D₀ : ℕ)
    (h : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N → ∀ R : ℝ[X], R.natDegree ≤ D₀ →
        ‖expSum f b Pz γ R a a'‖ ≤ C * (N : ℝ) ^ (1 - c)) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N → ∀ R : ℝ[X], R.natDegree ≤ D₀ →
        ‖expSum f b Pz γ R a a'‖ ≤ C * (N : ℝ) ^ (1 - c) := by
  obtain ⟨c, hc, C, N₀, hN⟩ := h
  set B : ℝ := ∑ n ∈ range (2 * N₀), |f n| with hB
  have hB0 : 0 ≤ B := sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨min c 1, lt_min hc one_pos, max C 0 + B, ?_⟩
  intro N hN2 a a' ha ha' R hR
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpow1 : 1 ≤ (N : ℝ) ^ (1 - min c 1) :=
    Real.one_le_rpow hN1 (by linarith [min_le_right c 1])
  have hpowle : (N : ℝ) ^ (1 - c) ≤ (N : ℝ) ^ (1 - min c 1) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_left c 1])
  have hpow0 : 0 ≤ (N : ℝ) ^ (1 - c) := Real.rpow_nonneg (by positivity) _
  by_cases hNN : N₀ ≤ N
  · calc ‖expSum f b Pz γ R a a'‖ ≤ C * (N : ℝ) ^ (1 - c) := hN N hNN a a' ha ha' R hR
      _ ≤ max C 0 * (N : ℝ) ^ (1 - c) := mul_le_mul_of_nonneg_right (le_max_left _ _) hpow0
      _ ≤ max C 0 * (N : ℝ) ^ (1 - min c 1) :=
          mul_le_mul_of_nonneg_left hpowle (le_max_right _ _)
      _ ≤ (max C 0 + B) * (N : ℝ) ^ (1 - min c 1) := by
          have := mul_nonneg hB0 (le_trans zero_le_one hpow1); nlinarith
  · rw [not_le] at hNN
    have hsub : Ico a a' ⊆ range (2 * N₀) := by
      intro n hn; simp only [mem_Ico] at hn; simp only [mem_range]; omega
    calc ‖expSum f b Pz γ R a a'‖
        ≤ ∑ n ∈ Ico a a', ‖(f n : ℂ) * e (γ * (sb b (Pz n) : ℝ) + R.eval (n : ℝ))‖ :=
          norm_sum_le _ _
      _ = ∑ n ∈ Ico a a', |f n| := by
          refine sum_congr rfl (fun n _ => ?_)
          rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ B := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ ≤ B * (N : ℝ) ^ (1 - min c 1) := le_mul_of_one_le_right hB0 hpow1
      _ ≤ (max C 0 + B) * (N : ℝ) ^ (1 - min c 1) := by
          have := mul_nonneg (le_max_right C 0) (le_trans zero_le_one hpow1); nlinarith

/-- `thm:gelfond-main` for `d ≥ 2`, `P ∈ ℤ[x]`, the five weights, every `N ≥ 2`, but with `c`
chosen after `f` and `P` (PROVED, from `H4L.Final.primes`). -/
theorem gelfond_main_of_H4L (f : ℕ → ℝ) (hf : IsWeight f) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X])
    (hd : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D₀ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N → ∀ R : ℝ[X], R.natDegree ≤ D₀ →
        ‖expSum f b (fun n => P.eval n) γ R a a'‖ ≤ C * (N : ℝ) ^ (1 - c) :=
  extend_from_N0 f b _ γ D₀
    ((H4L.Main.primes_of_harm H4L.PQ.mixed_harm) f hf b hb P hd hlead γ hγ D₀)

/-- `thm:gelfond-main` for `d = 1`, weight `f = 1`, `P ∈ ℤ[x]`, every `N ≥ 2`, `c` after `P`
(PROVED, from `H4.primes_one_linear`). -/
theorem gelfond_main_linear_one_of_H4 (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X])
    (hd : P.natDegree = 1) (hlead : 0 < P.leadingCoeff) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D₀ : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N → ∀ R : ℝ[X], R.natDegree ≤ D₀ →
        ‖expSum (fun _ => 1) b (fun n => P.eval n) γ R a a'‖ ≤ C * (N : ℝ) ^ (1 - c) :=
  extend_from_N0 _ b _ γ D₀ (H4.primes_one_linear b hb P hd hlead γ hγ D₀)

/-- Residue conversion: for `m ≥ 1`, `s ≡ a (mod m)` in `ℤ` iff `s % m = r % m` in `ℕ`,
with `r = (a mod m)`. -/
lemma modEq_iff_nat (m : ℕ) (hm : 1 ≤ m) (a : ℤ) (s : ℕ) :
    ((s : ℤ) ≡ a [ZMOD m]) ↔ s % m = (a % m).toNat % m := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h0 : 0 ≤ a % m := Int.emod_nonneg _ hm'.ne'
  have h1 : a % m < m := Int.emod_lt_of_pos _ hm'
  have hr : (((a % m).toNat : ℕ) : ℤ) = a % m := Int.toNat_of_nonneg h0
  have hlt : (a % m).toNat < m := by omega
  rw [Nat.mod_eq_of_lt hlt, Int.ModEq]
  constructor
  · intro h
    have : (((s % m : ℕ)) : ℤ) = (((a % m).toNat : ℕ) : ℤ) := by
      rw [hr, ← h]; push_cast; rfl
    exact_mod_cast this
  · intro h
    have : (((s % m : ℕ)) : ℤ) = (((a % m).toNat : ℕ) : ℤ) := by rw [h]
    rw [hr] at this; rw [← this]; push_cast; rfl

/-- `cntInt` at a natural `x` is the `H4L` count up to `x + 1`, minus the term `n = 0`. -/
lemma cntInt_nat (b m : ℕ) (Pz : ℤ → ℤ) (a : ℤ) (x : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ n, p n ↔ ((sb b (Pz n) : ℤ) ≡ a [ZMOD m])) :
    (cntInt b m Pz a (x : ℝ) : ℝ) =
      (((range (x + 1)).filter p).card : ℝ) - (if p 0 then 1 else 0) := by
  have hsplit : (range (x + 1)).filter p
      = ((Icc 1 x).filter p) ∪ (({0} : Finset ℕ).filter p) := by
    ext n; simp only [mem_filter, mem_range, mem_union, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; by_cases hn : n = 0
      · exact Or.inr ⟨hn, h2⟩
      · exact Or.inl ⟨⟨by omega, by omega⟩, h2⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩)
      · exact ⟨by omega, h3⟩
      · exact ⟨by omega, h2⟩
  have hdisj : Disjoint ((Icc 1 x).filter p) (({0} : Finset ℕ).filter p) := by
    rw [disjoint_left]; intro n h1 h2
    simp only [mem_filter, mem_Icc, mem_singleton] at h1 h2; omega
  have hc : ((range (x + 1)).filter p).card
      = ((Icc 1 x).filter p).card + (({0} : Finset ℕ).filter p).card := by
    rw [hsplit, card_union_of_disjoint hdisj]
  have hcnt : cntInt b m Pz a (x : ℝ) = ((Icc 1 x).filter p).card := by
    unfold cntInt; rw [Nat.floor_natCast]; congr 1; ext n; simp [hp]
  rw [hcnt, hc, filter_singleton]; split_ifs <;> simp

/-- `cntPrime` at a natural `x` is the `H4L` prime count up to `x + 1`. -/
lemma cntPrime_nat (b m : ℕ) (Pz : ℤ → ℤ) (a : ℤ) (x : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ n, p n ↔ ((sb b (Pz n) : ℤ) ≡ a [ZMOD m])) :
    cntPrime b m Pz a (x : ℝ) = ((range (x + 1)).filter (fun n => n.Prime ∧ p n)).card := by
  unfold cntPrime; rw [Nat.floor_natCast]; congr 1; ext n
  simp only [mem_filter, mem_Icc, mem_range, hp]
  constructor
  · rintro ⟨⟨_, h2⟩, h3, h4⟩; exact ⟨by omega, h3, h4⟩
  · rintro ⟨h1, h3, h4⟩; exact ⟨⟨h3.one_lt.le, by omega⟩, h3, h4⟩

lemma primeCounting_eq_card (x : ℕ) :
    Nat.primeCounting x = ((range (x + 1)).filter Nat.Prime).card := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, ← Nat.primesBelow_card_eq_primeCounting']; rfl

/-- From the `H4L` ratio over `range N` to `cntInt(x)/x`. -/
lemma tendsto_cntInt (b m : ℕ) (Pz : ℤ → ℤ) (a : ℤ) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ n, p n ↔ ((sb b (Pz n) : ℤ) ≡ a [ZMOD m])) (L : ℝ)
    (h : Tendsto (fun N : ℕ => (((range N).filter p).card : ℝ) / N) atTop (nhds L)) :
    Tendsto (fun x : ℕ => (cntInt b m Pz a (x : ℝ) : ℝ) / x) atTop (nhds L) := by
  have h1 : Tendsto (fun x : ℕ => (((range (x + 1)).filter p).card : ℝ) / ((x + 1 : ℕ) : ℝ))
      atTop (nhds L) := h.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun x : ℕ => ((x + 1 : ℕ) : ℝ) / x) atTop (nhds 1) := by
    have : Tendsto (fun x : ℕ => (1 : ℝ) + 1 / (x : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 1)
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    have : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
    push_cast; field_simp
  have h3 : Tendsto (fun x : ℕ => (if p 0 then (1 : ℝ) else 0) / x) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h4 := (h1.mul h2).sub h3
  rw [mul_one, sub_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  have hx1 : ((x + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [cntInt_nat b m Pz a x p hp]
  field_simp

/-- `cor:res` for `g = (m, b − 1) = 1`, `d ≥ 2`, `P ∈ ℤ[x]`, in limit form (frequency `1/m`, no
rate), integers and primes (PROVED, from `H4L.Final.gelfond`). -/
theorem res_coprime_of_H4L (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 2 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 2 ≤ m) (hcop : Nat.Coprime m (b - 1)) (a : ℤ) :
    Tendsto (fun x : ℕ => (cntInt b m (fun n => P.eval n) a (x : ℝ) : ℝ) / x)
        atTop (nhds (1 / (m : ℝ))) ∧
    Tendsto (fun x : ℕ => (cntPrime b m (fun n => P.eval n) a (x : ℝ) : ℝ)
        / (Nat.primeCounting x : ℝ)) atTop (nhds (1 / (m : ℝ))) := by
  obtain ⟨hI, hP⟩ := (H4L.Main.gelfond_of_harm H4L.PQ.mixed_harm) b hb P hd hlead m
    (by omega) hcop (a % m).toNat
  have hp : ∀ n : ℕ, (sb b (P.eval (n : ℤ)) % m = (a % m).toNat % m) ↔
      ((sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD m]) := fun n =>
    (modEq_iff_nat m (by omega) a _).symm
  refine ⟨tendsto_cntInt b m _ a _ hp _ hI, ?_⟩
  refine (hP.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply]
  rw [cntPrime_nat b m _ a x _ hp, primeCounting_eq_card]

/-- Integer half of `cor:res` for `g = 1`, every degree `d ≥ 1`, `P ∈ ℤ[x]`, limit form
(PROVED: `d = 1` from `H4.gelfond_integers_linear`, `d ≥ 2` from `H4L.Final.gelfond`). -/
theorem res_coprime_integers_of_H4 (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 2 ≤ m) (hcop : Nat.Coprime m (b - 1)) (a : ℤ) :
    Tendsto (fun x : ℕ => (cntInt b m (fun n => P.eval n) a (x : ℝ) : ℝ) / x)
        atTop (nhds (1 / (m : ℝ))) := by
  rcases (show P.natDegree = 1 ∨ 2 ≤ P.natDegree by omega) with h1 | h2
  · have hp : ∀ n : ℕ, (sb b (P.eval (n : ℤ)) % m = (a % m).toNat % m) ↔
        ((sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD m]) := fun n =>
      (modEq_iff_nat m (by omega) a _).symm
    exact tendsto_cntInt b m _ a _ hp _
      (H4.gelfond_integers_linear b hb P h1 hlead m (by omega) hcop (a % m).toNat)
  · exact (res_coprime_of_H4L b hb P h2 hlead m hm hcop a).1

end H4P.Spec

#print axioms H4P.Spec.gelfond_main_of_H4L
#print axioms H4P.Spec.gelfond_main_linear_one_of_H4
#print axioms H4P.Spec.res_coprime_of_H4L
#print axioms H4P.Spec.res_coprime_integers_of_H4
