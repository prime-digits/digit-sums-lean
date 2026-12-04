import Mathlib

/-!
# P22 / D18 Digit Reflection Symmetry (`L064`, Part 1 & Optional Part 4)

Formalizes the digit-reflection reduction from the proof of Theorem `thm:asymp_base10_all` in
`notes/round4-2026-11-25/papers-staging/D18-forbidden-substring-primes/forbidden_substring_primes.tex`
(MD5 `c12ab6c59f82f908cad1636dba9911ac`), for general base `b ≥ 2` and specialized to base `10`:

1. `reflectDigit`, `reflectWord`: involution `d ↦ (b - 1) - d` on `Fin b`.
2. `kmpDelta`: the Knuth–Morris–Pratt automaton transition map defined as the
   "longest suffix of `w[:s] ++ [d]` that is a prefix of `w`" machine (`none` on completion of `w`,
   otherwise `some ⟨t, ht⟩` with `t < L`).
3. `kmpDelta_reflect`: exact automaton isomorphism `𝒟_{w̄}` ≅ `𝒟_w` under `d ↦ (b - 1) - d`.
4. `transferMatrix_reflect` & `transferMatrix_reflect_base10`: entrywise identity
   `M_{w̄}(θ)_{i,j} = e(-(b - 1)θ) * star (M_w(θ)_{i,j})` (in base 10: `e(-9θ) * star (M_w(θ)_{i,j})`).
5. `norm_transferMatrix_reflect`: entrywise equality `‖M_{w̄}(θ)_{i,j}‖ = ‖M_w(θ)_{i,j}‖`
   (so every entrywise-monotone norm agrees on `M_{w̄}(θ)` and `M_w(θ)`).
6. `adjMatrix_reflect`: equality of the 0/1 adjacency matrices `M_{w̄}(0) = M_w(0)` (hence identical
   powers, growth counts, and spectral radius).
7. Optional `L = 2` check: `rho_min_10_2_root` (`5 + 2√6` is the largest root of `x² - 10x + 1`)
   and `log10_rho_min_10_2_gt_half` (`log₁₀(5 + 2√6) > 1/2`).
-/

namespace DigitSums.D18Reflection

open scoped BigOperators

/-- Digit reflection `d ↦ (b - 1) - d` on `Fin b`. -/
def reflectDigit {b : ℕ} (d : Fin b) : Fin b :=
  ⟨b - 1 - d.val, by omega⟩

lemma reflectDigit_val {b : ℕ} (d : Fin b) :
    (reflectDigit d).val = b - 1 - d.val := rfl

lemma reflectDigit_involutive {b : ℕ} (d : Fin b) :
    reflectDigit (reflectDigit d) = d := by
  ext
  simp only [reflectDigit_val]
  omega

lemma reflectDigit_injective {b : ℕ} : Function.Injective (@reflectDigit b) :=
  Function.Involutive.injective reflectDigit_involutive

/-- Equivalences of `Fin b` induced by digit reflection. -/
def reflectEquiv (b : ℕ) : Fin b ≃ Fin b where
  toFun := reflectDigit
  invFun := reflectDigit
  left_inv := reflectDigit_involutive
  right_inv := reflectDigit_involutive

/-- Digitwise reflection `w̄_i = (b - 1) - w_i` of a word `w : Fin L → Fin b`. -/
def reflectWord {L b : ℕ} (w : Fin L → Fin b) : Fin L → Fin b :=
  fun i => reflectDigit (w i)

lemma reflectWord_involutive {L b : ℕ} (w : Fin L → Fin b) :
    reflectWord (reflectWord w) = w := by
  funext i
  exact reflectDigit_involutive (w i)

/-! ### KMP automaton via "longest suffix that is a prefix of `w`" -/

/-- `isPrefixMatch w s d t` holds when `t ≤ s.val + 1`, `t ≤ L`, and the prefix `w[:t]`
    equals the length-`t` suffix of `w[:s] ++ [d]`. -/
def isPrefixMatch {L b : ℕ} (w : Fin L → Fin b) (s : Fin L) (d : Fin b) (t : ℕ) : Prop :=
  ∃ (ht : t ≤ L), t ≤ s.val + 1 ∧
  ∀ k : ℕ, (hk : k < t) →
    w ⟨k, lt_of_lt_of_le hk ht⟩ =
      if h : s.val + 1 - t + k < s.val then
        w ⟨s.val + 1 - t + k, lt_trans h s.isLt⟩
      else
        d

instance instDecidableIsPrefixMatch {L b : ℕ} (w : Fin L → Fin b) (s : Fin L) (d : Fin b) (t : ℕ) :
    Decidable (isPrefixMatch w s d t) := by
  unfold isPrefixMatch
  infer_instance

lemma isPrefixMatch_zero {L b : ℕ} (w : Fin L → Fin b) (s : Fin L) (d : Fin b) :
    isPrefixMatch w s d 0 := by
  refine ⟨Nat.zero_le L, by omega, fun k hk => by omega⟩

lemma isPrefixMatch_reflect {L b : ℕ} (w : Fin L → Fin b) (s : Fin L) (d : Fin b) (t : ℕ) :
    isPrefixMatch (reflectWord w) s (reflectDigit d) t ↔ isPrefixMatch w s d t := by
  unfold isPrefixMatch reflectWord
  constructor <;> rintro ⟨ht, h1, h3⟩ <;> refine ⟨ht, h1, fun k hk => ?_⟩
  · have hEq := h3 k hk
    split_ifs at hEq ⊢
    · exact reflectDigit_injective hEq
    · exact reflectDigit_injective hEq
  · have hEq := h3 k hk
    split_ifs at hEq ⊢ <;> exact congrArg reflectDigit hEq

/-- The set of valid match lengths `t ∈ {0, …, L}` of `w[:s] ++ [d]`. -/
def matchSet {L b : ℕ} (w : Fin L → Fin b) (s : Fin L) (d : Fin b) : Finset ℕ :=
  (Finset.range (L + 1)).filter (fun t => isPrefixMatch w s d t)

lemma zero_mem_matchSet {L b : ℕ} (w : Fin L → Fin b) (s : Fin L) (d : Fin b) :
    0 ∈ matchSet w s d := by
  simp only [matchSet, Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.succ_pos L, isPrefixMatch_zero w s d⟩

lemma matchSet_nonempty {L b : ℕ} (w : Fin L → Fin b) (s : Fin L) (d : Fin b) :
    (matchSet w s d).Nonempty :=
  ⟨0, zero_mem_matchSet w s d⟩

lemma matchSet_reflect {L b : ℕ} (w : Fin L → Fin b) (s : Fin L) (d : Fin b) :
    matchSet (reflectWord w) s (reflectDigit d) = matchSet w s d := by
  ext t
  simp only [matchSet, Finset.mem_filter, Finset.mem_range, isPrefixMatch_reflect]

/-- Longest matching prefix length `t ≤ L` after reading digit `d` from state `s`. -/
def kmpNextLen {L b : ℕ} (w : Fin L → Fin b) (s : Fin L) (d : Fin b) : ℕ :=
  (matchSet w s d).max' (matchSet_nonempty w s d)

lemma kmpNextLen_reflect {L b : ℕ} (w : Fin L → Fin b) (s : Fin L) (d : Fin b) :
    kmpNextLen (reflectWord w) s (reflectDigit d) = kmpNextLen w s d := by
  unfold kmpNextLen
  congr 1
  exact matchSet_reflect w s d

/-- KMP automaton transition map `δ_w : Fin L × Fin b → Option (Fin L)`:
    returns `none` when `w` is completed (`kmpNextLen = L`), otherwise `some ⟨t, ht⟩`. -/
def kmpDelta {L b : ℕ} (w : Fin L → Fin b) (s : Fin L) (d : Fin b) : Option (Fin L) :=
  if h : kmpNextLen w s d < L then
    some ⟨kmpNextLen w s d, h⟩
  else
    none

/-- **Automaton isomorphism under digit reflection:**
    `δ_{w̄}(s, (b - 1) - d) = δ_w(s, d)` for every state `s` and digit `d`. -/
theorem kmpDelta_reflect {L b : ℕ} (w : Fin L → Fin b) (s : Fin L) (d : Fin b) :
    kmpDelta (reflectWord w) s (reflectDigit d) = kmpDelta w s d := by
  unfold kmpDelta
  simp only [kmpNextLen_reflect]

/-! ### Per-digit Fourier transfer matrix `M_w(θ)` and reflection symmetry -/

/-- Additive character `e(t) = exp(2π i t)`. -/
noncomputable def eChar (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eChar_neg (x : ℝ) : eChar (-x) = star (eChar x) := by
  unfold eChar
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

lemma norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Per-digit Fourier transfer matrix `M_w(θ)` of the KMP automaton `𝒟_w`. -/
noncomputable def transferMatrix {L : ℕ} (b : ℕ) (w : Fin L → Fin b) (θ : ℝ) :
    Matrix (Fin L) (Fin L) ℂ :=
  fun i j =>
    ∑ d : Fin b, if kmpDelta w i d = some j then eChar ((d.val : ℝ) * θ) else 0

/-- **Entrywise Fourier reflection identity:**
    `M_{w̄}(θ)_{i,j} = e(+(b - 1)θ) * star (M_w(θ)_{i,j})`.
    (Note: D18 prints `e(-9θ)` in base 10; the true phase factor is `e(+9θ)` since
    `e((9 - d)θ) = e(+9θ) * conj(e(dθ))`. Both have modulus 1, so all norm consequences hold.) -/
theorem transferMatrix_reflect {L : ℕ} (b : ℕ) (w : Fin L → Fin b) (θ : ℝ) (i j : Fin L) :
    transferMatrix b (reflectWord w) θ i j
      = eChar (((b - 1 : ℕ) : ℝ) * θ) * star (transferMatrix b w θ i j) := by
  unfold transferMatrix
  rw [star_sum, Finset.mul_sum]
  rw [← Equiv.sum_comp (reflectEquiv b)]
  refine Finset.sum_congr rfl fun d _ => ?_
  change (if kmpDelta (reflectWord w) i (reflectDigit d) = some j
          then eChar (((reflectDigit d).val : ℝ) * θ) else 0) =
         eChar (((b - 1 : ℕ) : ℝ) * θ) *
           star (if kmpDelta w i d = some j then eChar ((d.val : ℝ) * θ) else 0)
  rw [kmpDelta_reflect]
  split_ifs
  · rw [← eChar_neg, ← eChar_add]
    congr 1
    have hval : ((reflectDigit d).val : ℝ) = ((b - 1 : ℕ) : ℝ) - (d.val : ℝ) := by
      have hle : d.val ≤ b - 1 := by omega
      rw [reflectDigit_val, Nat.cast_sub hle]
    rw [hval]
    ring
  · simp

/-- Base-10 specialization: `M_{w̄}(θ)_{i,j} = e(+9θ) * star (M_w(θ)_{i,j})`. -/
theorem transferMatrix_reflect_base10 {L : ℕ} (w : Fin L → Fin 10) (θ : ℝ) (i j : Fin L) :
    transferMatrix 10 (reflectWord w) θ i j
      = eChar (9 * θ) * star (transferMatrix 10 w θ i j) := by
  simpa using transferMatrix_reflect 10 w θ i j

/-- **Entrywise modulus equality:** `‖M_{w̄}(θ)_{i,j}‖ = ‖M_w(θ)_{i,j}‖` for all `i, j, θ`.
    In particular, every entrywise-monotone matrix norm (Frobenius, operator 1/∞, Collatz–Wielandt
    `L^p` envelope) agrees identically on `M_{w̄}(θ)` and `M_w(θ)`. -/
theorem norm_transferMatrix_reflect {L : ℕ} (b : ℕ) (w : Fin L → Fin b) (θ : ℝ) (i j : Fin L) :
    ‖transferMatrix b (reflectWord w) θ i j‖ = ‖transferMatrix b w θ i j‖ := by
  rw [transferMatrix_reflect, norm_mul, norm_eChar, one_mul, norm_star]

/-- The 0/1 adjacency matrix `A_w` of the KMP automaton `𝒟_w`. -/
def adjMatrix {L : ℕ} (b : ℕ) (w : Fin L → Fin b) : Matrix (Fin L) (Fin L) ℕ :=
  fun i j => ∑ d : Fin b, if kmpDelta w i d = some j then 1 else 0

/-- **Adjacency matrix equality:** `A_{w̄} = A_w` identically, so all powers `(A_{w̄})^K = (A_w)^K`,
    word counts, and Perron–Frobenius spectral radii coincide. -/
theorem adjMatrix_reflect {L : ℕ} (b : ℕ) (w : Fin L → Fin b) :
    adjMatrix b (reflectWord w) = adjMatrix b w := by
  ext i j
  unfold adjMatrix
  rw [← Equiv.sum_comp (reflectEquiv b)]
  refine Finset.sum_congr rfl fun d _ => ?_
  change (if kmpDelta (reflectWord w) i (reflectDigit d) = some j then 1 else 0) =
         (if kmpDelta w i d = some j then 1 else 0)
  rw [kmpDelta_reflect]

/-! ### Optional Target 4: `L = 2` growth rate `ρ_min(10, 2) = 5 + 2√6` -/

/-- `5 + 2√6` is a root of `x² - 10x + 1 = 0`, and strictly exceeds the other root `5 - 2√6`. -/
theorem rho_min_10_2_root :
    let ρ : ℝ := 5 + 2 * Real.sqrt 6
    ρ ^ 2 - 10 * ρ + 1 = 0 ∧
    (∀ x : ℝ, x ^ 2 - 10 * x + 1 = 0 → x ≤ ρ) := by
  dsimp only
  have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by nlinarith, fun x hx => ?_⟩
  have hfac : (x - (5 + 2 * Real.sqrt 6)) * (x - (5 - 2 * Real.sqrt 6)) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h1 | h2 <;> linarith

/-- `log₁₀(5 + 2√6) > 1/2` (so `d_{10, w} > 1/2` for every decimal word of length `L ≥ 2`). -/
theorem log10_rho_min_10_2_gt_half :
    Real.log (5 + 2 * Real.sqrt 6) / Real.log 10 > 1 / 2 := by
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) hlog10]
  have hsqrt : (2 : ℝ) < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hrho_pos : (0 : ℝ) < 5 + 2 * Real.sqrt 6 := by linarith
  have hgt : (10 : ℝ) < (5 + 2 * Real.sqrt 6) ^ 2 := by nlinarith
  have hlog_lt : Real.log 10 < Real.log ((5 + 2 * Real.sqrt 6) ^ 2) :=
    Real.log_lt_log (by norm_num) hgt
  rw [Real.log_pow] at hlog_lt
  push_cast at hlog_lt
  linarith

#print axioms kmpDelta_reflect
#print axioms transferMatrix_reflect
#print axioms transferMatrix_reflect_base10
#print axioms norm_transferMatrix_reflect
#print axioms adjMatrix_reflect
#print axioms rho_min_10_2_root
#print axioms log10_rho_min_10_2_gt_half

end DigitSums.D18Reflection
