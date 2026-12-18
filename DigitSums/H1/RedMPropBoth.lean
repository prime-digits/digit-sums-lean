import Mathlib
import DigitSums.H1.RedMSqDiscard
import DigitSums.H1.RedMPerronSep
import DigitSums.H1.RedMCauchyY
import DigitSums.H1.RedMTrivialG
import DigitSums.H1.RedMDivSum
import DigitSums.H1.RedMBridge678

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.RedM

namespace B17

/-- The smooth bump of B-3: `= 1` on `[1, 2]`, supported in `(1/2, 5/2)`. -/
def bumpV : ContDiffBump ((3 : ℝ) / 2) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The majorant `V₀` of l. 2142 (`V(y/B)`). -/
def V0 (t : ℝ) : ℝ := bumpV t

lemma V0_nonneg (t : ℝ) : 0 ≤ V0 t := bumpV.nonneg
lemma V0_le_one (t : ℝ) : V0 t ≤ 1 := bumpV.le_one
lemma V0_eq_one (t : ℝ) (h1 : 1 ≤ t) (h2 : t ≤ 2) : V0 t = 1 := by
  apply bumpV.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  simp only [bumpV]
  constructor <;> linarith
lemma V0_contDiff (n : ℕ) : ContDiff ℝ n V0 := bumpV.contDiff
lemma V0_support (t : ℝ) (h : V0 t ≠ 0) : 1 / 2 < t ∧ t < 5 / 2 := by
  have : t ∈ Function.support (bumpV : ℝ → ℝ) := h
  rw [bumpV.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at this
  simp only [bumpV] at this
  constructor <;> linarith [this.1, this.2]
lemma V0_zero_of_le (t : ℝ) (h : t ≤ 0) : V0 t = 0 := by
  by_contra hne; have := V0_support t hne; linarith
lemma V0_zero_of_abs (r : ℝ) (h : 5 / 2 < |r|) : V0 r = 0 := by
  by_contra hne
  have := V0_support r hne
  rw [abs_of_pos (by linarith)] at h; linarith

/-- The `y`-range of the Cauchy step: `0 ≤ y ≤ 3B`. -/
def Ybig (B : ℝ) : Finset ℕ := Finset.range (⌊3 * B⌋₊ + 1)

/-- The correlation `G(q₁, q₂)` of l. 2142 with the majorant `V₀(y/B)`, `B = N/A`. -/
def Gpair (N A α : ℝ) (c : ℕ → ℂ) (b : ℕ → ℕ) (q1 q2 : ℕ) : ℂ :=
  cauchyG (Spec.dy A) (Ybig (N / A)) (fun n => V0 (n / (N / A))) α c b q1 q2

/-- The moduli kept after the squarefull discard (B-1): no `d² ∣ q` with `d > D`. -/
def goodQ (D Q : ℝ) : Finset ℕ := (Spec.dyadic Q).filter (fun q => ¬ sqBad D q)

/-- The gcd window of B-4: `g ≤ N^{2η} √L₀`, `L₀ = A Q²/N`. -/
def gcdWindow (N η A Q : ℝ) : ℝ := N ^ (2 * η) * Real.sqrt (A * Q ^ 2 / N)

lemma norm_npow_le' (n : ℕ) (t : ℝ) : ‖npow n t‖ ≤ 1 := by
  unfold npow
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases ht : (-((t : ℂ) * Complex.I)) = 0
    · rw [ht]; simp
    · simp [Complex.zero_cpow ht]
  · rw [Complex.norm_natCast_cpow_of_pos hn]; simp

lemma norm_twistT_le (c : ℕ → ℂ) (t : ℝ) (m : ℕ) : ‖twistT c t m‖ ≤ ‖c m‖ := by
  unfold twistT
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_npow_le' m t)

/-- Without the interval condition, `bothFree = bothInner` on `[0, 4N]`. -/
lemma bothFree_eq_bothInner (A N α : ℝ) (hA : 0 < A) (hN : 0 ≤ N) (c d : ℕ → ℂ) (q b : ℕ) :
    bothFree A N α c d q b = bothInner A N α c d q b 0 (4 * N) := by
  unfold bothFree bothInner
  refine sum_congr rfl fun m hm => sum_congr rfl fun y hy => ?_
  have h1 := le_of_mem_dy hA.le hm
  have h2 := le_of_mem_dy (div_nonneg hN hA.le) hy
  have hle : ((m * y : ℕ) : ℝ) ≤ 4 * N := by
    push_cast
    calc (m : ℝ) * y ≤ (2 * A) * (2 * (N / A)) :=
          mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
      _ = 4 * N := by field_simp; ring
  have h0 : (0 : ℝ) ≤ ((m * y : ℕ) : ℝ) := Nat.cast_nonneg _
  by_cases h : m * y ≡ b [MOD q]
  · rw [if_pos h, if_pos ⟨h0, hle, h⟩]
  · rw [if_neg h, if_neg (fun h' => h h'.2.2)]

/-- Restriction to `S` and division by `M`. -/
def cn (c : ℕ → ℂ) (S : Finset ℕ) (M : ℝ) : ℕ → ℂ := fun m => if m ∈ S then c m / M else 0

lemma norm_cn_le (c : ℕ → ℂ) (S : Finset ℕ) (M : ℝ) (hM : 0 < M) (hc : ∀ m ∈ S, ‖c m‖ ≤ M)
    (m : ℕ) : ‖cn c S M m‖ ≤ 1 := by
  unfold cn
  split_ifs with h
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM, div_le_one hM]
    exact hc m h
  · simp

/-- Normalization to one-bounded coefficients (l. 2140): `bothFree` is bilinear. -/
lemma bothFree_cn (A N α : ℝ) (c d : ℕ → ℂ) (q b : ℕ) (Mc Md : ℝ) (hMc : Mc ≠ 0)
    (hMd : Md ≠ 0) :
    bothFree A N α c d q b
      = ((Mc * Md : ℝ) : ℂ) * bothFree A N α (cn c (Spec.dy A) Mc) (cn d (Spec.dy (N / A)) Md) q b := by
  unfold bothFree
  rw [mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  unfold cn
  rw [if_pos hm, if_pos hy]
  have hMc' : (Mc : ℂ) ≠ 0 := by exact_mod_cast hMc
  have hMd' : (Md : ℂ) ≠ 0 := by exact_mod_cast hMd
  split_ifs
  · push_cast; field_simp
  · simp

lemma innerXY_eq_bothFree (A N α : ℝ) (c d : ℕ → ℂ) (b : ℕ → ℕ) (q : ℕ) :
    innerXY (Spec.dy A) (Spec.dy (N / A)) α c d b q = bothFree A N α c d q (b q) := rfl

/-- `Σ_{g ≤ D} 1/g ≤ 1 + log D` (`D ≥ 1`). -/
lemma sum_inv_le_log (D : ℝ) (hD : 1 ≤ D) :
    ∑ g ∈ Finset.Icc 1 ⌊D⌋₊, (1 / (g : ℝ)) ≤ 1 + Real.log D := by
  have h := harmonic_le_one_add_log ⌊D⌋₊
  have e : ((harmonic ⌊D⌋₊ : ℚ) : ℝ) = ∑ g ∈ Finset.Icc 1 ⌊D⌋₊, (1 / (g : ℝ)) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    refine sum_congr rfl fun g _ => by rw [one_div]
  rw [e] at h
  have hpos : (0 : ℝ) < (⌊D⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.2 hD
  have := Real.log_le_log hpos (Nat.floor_le (by linarith))
  linarith


/-- The split of the pair sum (B-4): pairs with `g = (q₁, q₂) > D₀` (summed over all of
`(Q, 2Q]²`) and, for each `1 ≤ g ≤ D₀`, the pairs with gcd exactly `g`. -/
lemma sum_pairs_split (Q D0 : ℝ) (S : Finset ℕ) (hS : S ⊆ Spec.dyadic Q) (f : ℕ → ℕ → ℝ)
    (hf : ∀ q1 q2, 0 ≤ f q1 q2) :
    ∑ q1 ∈ S, ∑ q2 ∈ S, f q1 q2 ≤
      ∑ q1 ∈ Spec.dyadic Q, ∑ q2 ∈ Spec.dyadic Q, (if D0 < Nat.gcd q1 q2 then f q1 q2 else 0)
      + ∑ g ∈ Icc 1 ⌊D0⌋₊, ∑ q1 ∈ S, ∑ q2 ∈ S, (if Nat.gcd q1 q2 = g then f q1 q2 else 0) := by
  have hpos : ∀ q ∈ S, 0 < q := by
    intro q hq; have := hS hq; unfold Spec.dyadic at this; rw [mem_Ioc] at this; omega
  have hpt : ∀ q1 ∈ S, ∀ q2 ∈ S, f q1 q2 ≤ (if D0 < Nat.gcd q1 q2 then f q1 q2 else 0)
      + ∑ g ∈ Icc 1 ⌊D0⌋₊, (if Nat.gcd q1 q2 = g then f q1 q2 else 0) := by
    intro q1 h1 q2 h2
    have hs0 : 0 ≤ ∑ g ∈ Icc 1 ⌊D0⌋₊, (if Nat.gcd q1 q2 = g then f q1 q2 else 0) :=
      sum_nonneg fun g _ => by split_ifs <;> simp [hf]
    by_cases h : D0 < Nat.gcd q1 q2
    · rw [if_pos h]; linarith
    · rw [if_neg h, sum_ite_eq, if_pos]
      · simp
      · push_neg at h
        rw [mem_Icc]
        refine ⟨Nat.gcd_pos_of_pos_left _ (hpos q1 h1), ?_⟩
        exact Nat.le_floor h
  calc ∑ q1 ∈ S, ∑ q2 ∈ S, f q1 q2
      ≤ ∑ q1 ∈ S, ∑ q2 ∈ S, ((if D0 < Nat.gcd q1 q2 then f q1 q2 else 0)
          + ∑ g ∈ Icc 1 ⌊D0⌋₊, (if Nat.gcd q1 q2 = g then f q1 q2 else 0)) :=
        sum_le_sum fun q1 h1 => sum_le_sum fun q2 h2 => hpt q1 h1 q2 h2
    _ = ∑ q1 ∈ S, ∑ q2 ∈ S, (if D0 < Nat.gcd q1 q2 then f q1 q2 else 0)
          + ∑ g ∈ Icc 1 ⌊D0⌋₊, ∑ q1 ∈ S, ∑ q2 ∈ S, (if Nat.gcd q1 q2 = g then f q1 q2 else 0) := by
        simp_rw [sum_add_distrib]
        congr 1
        rw [Finset.sum_congr rfl (fun q1 _ => Finset.sum_comm)]
        exact Finset.sum_comm
    _ ≤ _ := by
        gcongr ?_ + _
        have hnn : ∀ q1 q2, 0 ≤ (if D0 < Nat.gcd q1 q2 then f q1 q2 else 0) := fun q1 q2 => by
          split_ifs <;> simp [hf]
        calc ∑ q1 ∈ S, ∑ q2 ∈ S, (if D0 < Nat.gcd q1 q2 then f q1 q2 else 0)
            ≤ ∑ q1 ∈ S, ∑ q2 ∈ Spec.dyadic Q, (if D0 < Nat.gcd q1 q2 then f q1 q2 else 0) :=
              sum_le_sum fun q1 _ => sum_le_sum_of_subset_of_nonneg hS fun q2 _ _ => hnn q1 q2
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS fun q1 _ _ =>
              sum_nonneg fun q2 _ => hnn q1 q2

/-- Arithmetic of the squarefull discard (B-1). -/
lemma bad_est (N η Q A κ : ℝ) (hN : 1 ≤ N) (hQ : 0 < Q) (hA : 1 ≤ A) (hκ : 0 ≤ κ)
    (hAQ : A * Q ≤ κ ^ 2 * N) :
    8 * Q / N ^ η * ((A + 1) * ((N / A) / Q + 2)) ≤ 16 * (1 + 2 * κ ^ 2) * N ^ (1 - η) := by
  have hN0 : 0 < N := by linarith
  have hE : 0 < N ^ η := Real.rpow_pos_of_pos hN0 η
  rw [Real.rpow_sub hN0, Real.rpow_one]
  have hA0 : 0 < A := by linarith
  have h1 : (A + 1) * ((N / A) / Q + 2) ≤ 2 * A * ((N / A) / Q + 2) := by
    gcongr; linarith
  have h2 : 8 * Q * (2 * A * ((N / A) / Q + 2)) = 16 * N + 32 * (A * Q) := by
    field_simp; ring
  rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right hE]
  calc 8 * Q * ((A + 1) * ((N / A) / Q + 2)) ≤ 8 * Q * (2 * A * ((N / A) / Q + 2)) := by gcongr
    _ = 16 * N + 32 * (A * Q) := h2
    _ ≤ 16 * (1 + 2 * κ ^ 2) * N := by nlinarith

/-- Arithmetic of the large-gcd discard (B-4), with `D₀ = N^{2η} s`, `s² = A Q²/N = L₀`. -/
lemma large_est (N η Q A κ s Ym : ℝ) (hN : 1 ≤ N) (hη : 0 ≤ η) (hQ : 0 < Q) (hA : 1 ≤ A)
    (hB : 1 ≤ N / A) (hκ : 1 ≤ κ) (hs1 : 1 ≤ s) (hs2 : s ^ 2 = A * Q ^ 2 / N)
    (hQ2 : Q ^ 2 ≤ κ ^ 2 * N) (hA3 : N ≤ κ ^ 3 * A ^ 3) (hYm : Ym ≤ 3 * (N / A))
    (hYm0 : 0 ≤ Ym) :
    (N / A + 1) * (16 * ((1 : ℝ) ^ 2 * 1 * (A + 1)) * (2 * A * Ym / (N ^ (2 * η) * s)
        + 4 * A * Q ^ 2 / (N ^ (2 * η) * s) ^ 2 + 4 * Q * Ym / (N ^ (2 * η) * s)
        + 8 * Q ^ 2 / (N ^ (2 * η) * s)))
      ≤ 1920 * κ ^ 2 * N ^ 2 / N ^ (2 * η) := by
  have hN0 : 0 < N := by linarith
  have hA0 : 0 < A := by linarith
  set E := N ^ (2 * η) with hEdef
  have hE0 : 0 < E := Real.rpow_pos_of_pos hN0 _
  set B := N / A with hBdef
  have hAB : A * B = N := by rw [hBdef]; field_simp
  have hs0 : 0 < s := by linarith
  have hD : 0 < E * s := by positivity
  -- Q ≤ κ² A s
  have hQs : Q ≤ κ ^ 2 * A * s := by
    have hsq : Q ^ 2 ≤ (κ ^ 2 * A * s) ^ 2 := by
      have : (κ ^ 2 * A * s) ^ 2 = κ ^ 4 * A ^ 2 * (A * Q ^ 2 / N) := by rw [← hs2]; ring
      rw [this]
      have hk : κ ^ 3 ≤ κ ^ 4 := pow_le_pow_right₀ hκ (by norm_num)
      have h4 : N ≤ κ ^ 4 * A ^ 3 := hA3.trans (by gcongr)
      rw [show κ ^ 4 * A ^ 2 * (A * Q ^ 2 / N) = (κ ^ 4 * A ^ 3) * Q ^ 2 / N by ring,
        le_div_iff₀ hN0]
      nlinarith [sq_nonneg Q]
    exact (pow_le_pow_iff_left₀ hQ.le (by positivity) (by norm_num)).1 hsq
  have t1 : 2 * A * Ym / (E * s) ≤ 6 * N / E := by
    rw [div_le_div_iff₀ hD hE0]
    have : 2 * A * Ym ≤ 6 * N := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hs1 (by positivity : (0:ℝ) ≤ 6 * N * E)]
  have t2 : 4 * A * Q ^ 2 / (E * s) ^ 2 ≤ 4 * N / E := by
    have e : (E * s) ^ 2 = E ^ 2 * (A * Q ^ 2 / N) := by rw [mul_pow, hs2]
    rw [e, div_le_div_iff₀ (by positivity) hE0]
    have hE1 : 1 ≤ E := Real.one_le_rpow hN (by linarith)
    have hq : 0 < A * Q ^ 2 := by positivity
    rw [show E ^ 2 * (A * Q ^ 2 / N) = E ^ 2 * (A * Q ^ 2) / N by ring, mul_div_assoc',
      ← sub_nonneg]
    have : 4 * N * (E ^ 2 * (A * Q ^ 2)) / N - 4 * A * Q ^ 2 * E
        = 4 * A * Q ^ 2 * E * (E - 1) := by field_simp
    rw [this]
    have : 0 ≤ E - 1 := by linarith
    positivity
  have t3 : 4 * Q * Ym / (E * s) ≤ 12 * κ ^ 2 * N / E := by
    rw [div_le_div_iff₀ hD hE0]
    have h1 : 4 * Q * Ym ≤ 4 * (κ ^ 2 * A * s) * (3 * B) := by
      apply mul_le_mul (by linarith) hYm hYm0 (by positivity)
    have h2 : 4 * (κ ^ 2 * A * s) * (3 * B) = 12 * κ ^ 2 * N * s := by rw [← hAB]; ring
    nlinarith
  have t4 : 8 * Q ^ 2 / (E * s) ≤ 8 * κ ^ 2 * N / E := by
    rw [div_le_div_iff₀ hD hE0]
    nlinarith [mul_le_mul_of_nonneg_left hs1 (by positivity : (0:ℝ) ≤ 8 * κ ^ 2 * N * E)]
  have hsum : 2 * A * Ym / (E * s) + 4 * A * Q ^ 2 / (E * s) ^ 2 + 4 * Q * Ym / (E * s)
      + 8 * Q ^ 2 / (E * s) ≤ 30 * κ ^ 2 * N / E := by
    have : 6 * N / E + 4 * N / E + 12 * κ ^ 2 * N / E + 8 * κ ^ 2 * N / E
        ≤ 30 * κ ^ 2 * N / E := by
      rw [← add_div, ← add_div, ← add_div]
      apply div_le_div_of_nonneg_right _ hE0.le
      have hk2 : 1 ≤ κ ^ 2 := one_le_pow₀ hκ
      nlinarith [mul_le_mul_of_nonneg_right hk2 hN0.le]
    linarith
  have hpre : (B + 1) * (16 * ((1 : ℝ) ^ 2 * 1 * (A + 1))) ≤ 64 * N := by
    have : (B + 1) * (16 * ((1 : ℝ) ^ 2 * 1 * (A + 1))) ≤ (2 * B) * (16 * (2 * A)) := by
      norm_num; gcongr <;> linarith
    nlinarith
  have hS0 : 0 ≤ 2 * A * Ym / (E * s) + 4 * A * Q ^ 2 / (E * s) ^ 2 + 4 * Q * Ym / (E * s)
      + 8 * Q ^ 2 / (E * s) := by positivity
  rw [← mul_assoc]
  calc (B + 1) * (16 * ((1 : ℝ) ^ 2 * 1 * (A + 1))) * (2 * A * Ym / (E * s)
        + 4 * A * Q ^ 2 / (E * s) ^ 2 + 4 * Q * Ym / (E * s) + 8 * Q ^ 2 / (E * s))
      ≤ 64 * N * (30 * κ ^ 2 * N / E) := mul_le_mul hpre hsum hS0 (by positivity)
    _ = 1920 * κ ^ 2 * N ^ 2 / E := by ring


lemma rp_mono {N x y : ℝ} (hN : 1 ≤ N) (h : x ≤ y) : N ^ x ≤ N ^ y :=
  Real.rpow_le_rpow_of_exponent_le hN h

lemma rp_sq {N x : ℝ} (hN : 0 < N) : (N ^ x) ^ 2 = N ^ (2 * x) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; norm_num; ring_nf

lemma rp_cube {N x : ℝ} (hN : 0 < N) : (N ^ x) ^ 3 = N ^ (3 * x) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; norm_num; ring_nf

/-- Comparisons valid for every `N ≥ 1`. -/
lemma general_facts (N Q A κ a θ : ℝ) (hN : 1 ≤ N) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hθ1 : θ ≤ 1) (hκ : 1 ≤ κ)
    (hQ2 : Q ≤ κ * N ^ θ) (hA1 : N ^ a ≤ κ * A) (hA2 : A ≤ κ * N ^ a) :
    0 < A ∧ A ≤ κ * N ∧ N / A ≤ κ * N ∧ Q ≤ κ * N := by
  have hN0 : 0 < N := by linarith
  have hNa : 1 ≤ N ^ a := Real.one_le_rpow hN ha0
  have hA0 : 0 < A := by
    by_contra h; push_neg at h; nlinarith
  refine ⟨hA0, ?_, ?_, ?_⟩
  · calc A ≤ κ * N ^ a := hA2
      _ ≤ κ * N ^ (1 : ℝ) := mul_le_mul_of_nonneg_left (rp_mono hN ha1) (by positivity)
      _ = κ * N := by rw [Real.rpow_one]
  · rw [div_le_iff₀ hA0]
    nlinarith
  · calc Q ≤ κ * N ^ θ := hQ2
      _ ≤ κ * N ^ (1 : ℝ) := mul_le_mul_of_nonneg_left (rp_mono hN hθ1) (by positivity)
      _ = κ * N := by rw [Real.rpow_one]

/-- Comparisons in the regime `κ³ ≤ N^{1/6}` (B-17 parameter bookkeeping). -/
lemma large_facts (N Q A κ a θ : ℝ) (hN : 1 ≤ N) (ha13 : 1 / 3 ≤ a) (ha56 : a ≤ 5 / 6)
    (haθ : a + θ ≤ 1) (ha2θ : 7 / 6 ≤ a + 2 * θ) (hθ6 : 1 / 6 ≤ θ) (hθ2 : 2 * θ ≤ 1) (hκ : 1 ≤ κ)
    (hbig : κ ^ 3 ≤ N ^ ((1 : ℝ) / 6))
    (hQ1 : N ^ θ ≤ κ * Q) (hQ2 : Q ≤ κ * N ^ θ) (hA1 : N ^ a ≤ κ * A) (hA2 : A ≤ κ * N ^ a) :
    1 ≤ A ∧ 1 ≤ Q ∧ 1 ≤ N / A ∧ A * Q ≤ κ ^ 2 * N ∧ Q ^ 2 ≤ κ ^ 2 * N ∧
      N ≤ κ ^ 3 * A ^ 3 ∧ N ≤ A * Q ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hκ0 : 0 < κ := by linarith
  have hκ3 : κ ≤ κ ^ 3 := le_self_pow₀ hκ (by norm_num)
  have h6 : κ ≤ N ^ ((1 : ℝ) / 6) := hκ3.trans hbig
  have hNa6 : N ^ ((1 : ℝ) / 6) ≤ N ^ a := rp_mono hN (by linarith)
  have hA1' : 1 ≤ A := by
    have : κ * 1 ≤ κ * A := by linarith
    exact le_of_mul_le_mul_left this hκ0
  have hQ1' : 1 ≤ Q := by
    have : N ^ ((1 : ℝ) / 6) ≤ N ^ θ := rp_mono hN hθ6
    have : κ * 1 ≤ κ * Q := by linarith
    exact le_of_mul_le_mul_left this hκ0
  have hA0 : 0 < A := by linarith
  have hQ0 : 0 < Q := by linarith
  have hNθ0 : 0 < N ^ θ := Real.rpow_pos_of_pos hN0 θ
  have hNa0 : 0 < N ^ a := Real.rpow_pos_of_pos hN0 a
  refine ⟨hA1', hQ1', ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hA0, one_mul]
    have h1 : κ ≤ N ^ (1 - a) := h6.trans (rp_mono hN (by linarith))
    have h2 : N ^ (1 - a) * N ^ a = N := by
      rw [← Real.rpow_add hN0]; simp
    calc A ≤ κ * N ^ a := hA2
      _ ≤ N ^ (1 - a) * N ^ a := by gcongr
      _ = N := h2
  · calc A * Q ≤ (κ * N ^ a) * (κ * N ^ θ) := mul_le_mul hA2 hQ2 hQ0.le (by positivity)
      _ = κ ^ 2 * N ^ (a + θ) := by rw [Real.rpow_add hN0]; ring
      _ ≤ κ ^ 2 * N ^ (1 : ℝ) := mul_le_mul_of_nonneg_left (rp_mono hN haθ) (by positivity)
      _ = κ ^ 2 * N := by rw [Real.rpow_one]
  · calc Q ^ 2 ≤ (κ * N ^ θ) ^ 2 := pow_le_pow_left₀ hQ0.le hQ2 2
      _ = κ ^ 2 * N ^ (2 * θ) := by rw [mul_pow, rp_sq hN0]
      _ ≤ κ ^ 2 * N ^ (1 : ℝ) := mul_le_mul_of_nonneg_left (rp_mono hN (by linarith)) (by positivity)
      _ = κ ^ 2 * N := by rw [Real.rpow_one]
  · calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
      _ ≤ N ^ (3 * a) := rp_mono hN (by linarith)
      _ = (N ^ a) ^ 3 := (rp_cube hN0).symm
      _ ≤ (κ * A) ^ 3 := pow_le_pow_left₀ hNa0.le hA1 3
      _ = κ ^ 3 * A ^ 3 := by ring
  · have e1 : N ^ (a + 2 * θ) = N ^ a * (N ^ θ) ^ 2 := by
      rw [Real.rpow_add hN0, rp_sq hN0]
    have e2 : N * N ^ ((1 : ℝ) / 6) ≤ N ^ (a + 2 * θ) := by
      calc N * N ^ ((1 : ℝ) / 6) = N ^ (1 + (1 : ℝ) / 6) := by
            rw [Real.rpow_add hN0, Real.rpow_one]
        _ ≤ N ^ (a + 2 * θ) := rp_mono hN (by linarith)
    have e3 : N ^ a * (N ^ θ) ^ 2 ≤ (κ * A) * (κ * Q) ^ 2 :=
      mul_le_mul hA1 (pow_le_pow_left₀ hNθ0.le hQ1 2) (by positivity) (by positivity)
    have e4 : N * κ ^ 3 ≤ κ ^ 3 * (A * Q ^ 2) := by
      calc N * κ ^ 3 ≤ N * N ^ ((1 : ℝ) / 6) := by gcongr
        _ ≤ (κ * A) * (κ * Q) ^ 2 := by rw [← e1] at e3; linarith
        _ = κ ^ 3 * (A * Q ^ 2) := by ring
    have hk3 : 0 < κ ^ 3 := by positivity
    nlinarith


/-- **The per-`g` core of `prop:both`** (what remains after B-1, B-2, the normalization, B-3 and
B-4, i.e. the target of ll. 2148–2254 for one `g`): one-bounded `c`, units `b_q`, and for every
`1 ≤ g ≤ N^{2η}√L₀` the sum over the retained moduli pairs `(q₁, q₂) = (gp, gv)` (squarefull
part `≤ N^η`, i.e. not `sqBad (N^η)`) of `|G(q₁, q₂)|` saves `N^{-δ}` over `A N/g = P² · A²/L`
(`P = Q/g`, `L = L₀/g`, `A²/L = A g H`): the text's "save a power on `E|D|/(A²/L)` for each `g`;
the outside weight is `1/g`". The level `η` of the two discards is chosen by the core. -/
def propBothCore : Prop :=
  ∀ (θ σ μ : ℝ), 43 / 100 ≤ θ → θ < 1 / 2 → 0 < σ → 0 < μ → ∀ (κ : ℝ), 1 ≤ κ →
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ,
    ∀ (a : ℝ), 1 / 3 ≤ a → a ≤ θ + ε0 → 3 * θ + μ ≤ 1 + a →
    ∀ (N Q A α : ℝ), 2 ≤ N →
      N ^ θ ≤ κ * Q → Q ≤ κ * N ^ θ → N ^ a ≤ κ * A → A ≤ κ * N ^ a →
      Spec.heightAtLeast N α (N ^ σ) →
    ∀ (c : ℕ → ℂ), (∀ m, ‖c m‖ ≤ 1) →
    ∀ (b : ℕ → ℕ), (∀ q, Nat.Coprime (b q) q) →
    ∀ g : ℕ, 1 ≤ g → (g : ℝ) ≤ gcdWindow N η A Q →
      ∑ q1 ∈ goodQ (N ^ η) Q, ∑ q2 ∈ goodQ (N ^ η) Q,
        (if Nat.gcd q1 q2 = g then ‖Gpair N A α c b q1 q2‖ else 0)
        ≤ K * (A * N / g) * N ^ (-δ)

lemma goodQ_sub (D Q : ℝ) : goodQ D Q ⊆ Spec.dyadic Q := filter_subset _ _

set_option maxHeartbeats 1000000 in
/-- **B-3 + B-4 + the sum over `g`** for one-bounded coefficients: the square of the sum over
the retained moduli is `≤ C_g N^{2 - 2δ₂}`. -/
lemma good_free_est (N Q A α κ η δc Kc δ2 : ℝ) (b : ℕ → ℕ) (hb : ∀ q, Nat.Coprime (b q) q)
    (c d : ℕ → ℂ) (hc : ∀ m, ‖c m‖ ≤ 1) (hd : ∀ y, ‖d y‖ ≤ 1)
    (hN : 1 ≤ N) (hη : 0 < η) (hδc : 0 < δc) (hκ : 1 ≤ κ) (hδ2 : 0 < δ2) (hδ2η : δ2 ≤ η)
    (hδ2c : 4 * δ2 ≤ δc)
    (hA1 : 1 ≤ A) (hQ1 : 1 ≤ Q) (hB1 : 1 ≤ N / A) (hQ2 : Q ^ 2 ≤ κ ^ 2 * N)
    (hA3 : N ≤ κ ^ 3 * A ^ 3) (hL0 : N ≤ A * Q ^ 2) (hAle : A ≤ κ * N)
    (hcore : ∀ g : ℕ, 1 ≤ g → (g : ℝ) ≤ gcdWindow N η A Q →
      ∑ q1 ∈ goodQ (N ^ η) Q, ∑ q2 ∈ goodQ (N ^ η) Q,
        (if Nat.gcd q1 q2 = g then ‖Gpair N A α c b q1 q2‖ else 0)
        ≤ Kc * (A * N / g) * N ^ (-δc)) :
    (∑ q ∈ goodQ (N ^ η) Q, ‖bothFree A N α c d q (b q)‖) ^ 2
      ≤ (1920 * κ ^ 2 + 2 * max Kc 0 * (1 + 2 * Real.log κ + (2 * η + 1) * (2 / δc)))
          * (N ^ 2 * N ^ (-(2 * δ2))) := by
  classical
  have hN0 : 0 < N := by linarith
  have hA0 : 0 < A := by linarith
  have hQ0 : 0 < Q := by linarith
  set B := N / A with hBdef
  have hAB : A * B = N := by rw [hBdef]; field_simp
  have hB0 : 0 ≤ B := by linarith
  set S := goodQ (N ^ η) Q with hSdef
  set V : ℕ → ℝ := fun n => V0 (n / B) with hVdef
  -- B-3: Cauchy in y
  have hsub : Spec.dy B ⊆ Ybig B := by
    intro y hy
    unfold Spec.dy at hy; unfold Ybig
    rw [mem_filter, mem_range] at hy; rw [mem_range]
    have : ⌊2 * B⌋₊ ≤ ⌊3 * B⌋₊ := Nat.floor_le_floor (by linarith)
    omega
  have hV1 : ∀ y ∈ Spec.dy B, 1 ≤ V y := by
    intro y hy
    have hB0' : 0 < B := by linarith
    have h1 : B < (y : ℝ) := by unfold Spec.dy at hy; exact (mem_filter.1 hy).2
    have h2 := le_of_mem_dy hB0 hy
    simp only [hVdef]
    rw [V0_eq_one]
    · rw [le_div_iff₀ hB0']; linarith
    · rw [div_le_iff₀ hB0']; linarith
  have hcy := cauchy_y S (Spec.dy A) (Spec.dy B) (Ybig B) hsub V (fun y _ => V0_nonneg _) hV1 α c d b
  have hdsq : ∑ y ∈ Spec.dy B, ‖d y‖ ^ 2 ≤ B + 1 := by
    calc ∑ y ∈ Spec.dy B, ‖d y‖ ^ 2 ≤ ∑ y ∈ Spec.dy B, (1 : ℝ) :=
          sum_le_sum fun y _ => by
            have := hd y
            nlinarith [norm_nonneg (d y)]
      _ = (Spec.dy B).card := by simp
      _ ≤ B + 1 := card_dy_le B hB0
  -- B-4: the gcd window
  set s := Real.sqrt (A * Q ^ 2 / N) with hsdef
  have hL0' : 1 ≤ A * Q ^ 2 / N := by rw [le_div_iff₀ hN0]; linarith
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hL0'
  have hs2 : s ^ 2 = A * Q ^ 2 / N := Real.sq_sqrt (by linarith)
  set D0 := gcdWindow N η A Q with hD0def
  have hE1 : 1 ≤ N ^ (2 * η) := Real.one_le_rpow hN (by linarith)
  have hD0 : D0 = N ^ (2 * η) * s := rfl
  have hD01 : 1 ≤ D0 := by rw [hD0]; nlinarith
  set f : ℕ → ℕ → ℝ := fun q1 q2 => ‖Gpair N A α c b q1 q2‖ with hf
  have hsplit := sum_pairs_split Q D0 S (goodQ_sub _ _) f (fun _ _ => norm_nonneg _)
  have hYm : ∀ y ∈ Ybig B, y ≤ ⌊3 * B⌋₊ := by
    intro y hy; unfold Ybig at hy; rw [mem_range] at hy; omega
  have hlarge := cauchyG_large_gcd A α Q D0 hA0.le hQ1 hD01 (Ybig B) ⌊3 * B⌋₊ hYm V 1
    (fun y _ => ⟨V0_nonneg _, V0_le_one _⟩) zero_le_one c 1 zero_le_one (fun m _ => hc m) b hb
  have hYm3 : ((⌊3 * B⌋₊ : ℕ) : ℝ) ≤ 3 * B := Nat.floor_le (by linarith)
  have hlest := large_est N η Q A κ s (⌊3 * B⌋₊ : ℝ) hN hη.le hQ0 hA1 hB1 hκ hs1 hs2 hQ2 hA3
    hYm3 (Nat.cast_nonneg _)
  -- the per-g core summed with the outside weight 1/g
  set Kp := max Kc 0 with hKp
  have hKp0 : 0 ≤ Kp := le_max_right _ _
  have hsmall : ∑ g ∈ Icc 1 ⌊D0⌋₊, ∑ q1 ∈ S, ∑ q2 ∈ S,
      (if Nat.gcd q1 q2 = g then f q1 q2 else 0)
      ≤ Kp * A * N * N ^ (-δc) * (1 + Real.log D0) := by
    calc ∑ g ∈ Icc 1 ⌊D0⌋₊, ∑ q1 ∈ S, ∑ q2 ∈ S, (if Nat.gcd q1 q2 = g then f q1 q2 else 0)
        ≤ ∑ g ∈ Icc 1 ⌊D0⌋₊, Kp * A * N * N ^ (-δc) * (1 / (g : ℝ)) := by
          refine sum_le_sum fun g hg => ?_
          rw [mem_Icc] at hg
          have hg1 : (g : ℝ) ≤ D0 := (Nat.le_floor_iff (by linarith)).1 hg.2
          refine (hcore g hg.1 hg1).trans ?_
          have hgpos : (0 : ℝ) < g := by exact_mod_cast hg.1
          have hNd : 0 ≤ N ^ (-δc) := (Real.rpow_pos_of_pos hN0 _).le
          calc Kc * (A * N / g) * N ^ (-δc) ≤ Kp * (A * N / g) * N ^ (-δc) := by
                gcongr; exact le_max_left _ _
            _ = Kp * A * N * N ^ (-δc) * (1 / (g : ℝ)) := by ring
      _ = Kp * A * N * N ^ (-δc) * ∑ g ∈ Icc 1 ⌊D0⌋₊, (1 / (g : ℝ)) := by rw [mul_sum]
      _ ≤ Kp * A * N * N ^ (-δc) * (1 + Real.log D0) := by
          gcongr
          exact sum_inv_le_log D0 hD01
  -- log D0
  have hlogD0 : Real.log D0 ≤ 2 * Real.log κ + (2 * η + 1) * Real.log N := by
    have hspos : 0 < s := by linarith
    have hEpos : 0 < N ^ (2 * η) := by positivity
    rw [hD0, Real.log_mul hEpos.ne' hspos.ne', Real.log_rpow hN0, hsdef,
      Real.log_sqrt (by positivity)]
    have hx : A * Q ^ 2 / N ≤ κ ^ 3 * N := by
      rw [div_le_iff₀ hN0]
      calc A * Q ^ 2 ≤ (κ * N) * (κ ^ 2 * N) := mul_le_mul hAle hQ2 (by positivity) (by positivity)
        _ = κ ^ 3 * N * N := by ring
    have hl := Real.log_le_log (by positivity) hx
    rw [Real.log_mul (by positivity) hN0.ne', Real.log_pow] at hl
    have hlk : 0 ≤ Real.log κ := Real.log_nonneg hκ
    have hlN : 0 ≤ Real.log N := Real.log_nonneg hN
    push_cast at hl
    nlinarith
  have hlogN : Real.log N ≤ N ^ (δc / 2) / (δc / 2) := Real.log_le_rpow_div hN0.le (by positivity)
  -- assemble
  have hG : ∑ q1 ∈ S, ∑ q2 ∈ S, ‖cauchyG (Spec.dy A) (Ybig B) V α c b q1 q2‖
      ≤ 16 * ((1 : ℝ) ^ 2 * 1 * (A + 1)) * (2 * A * (⌊3 * B⌋₊ : ℝ) / D0 + 4 * A * Q ^ 2 / D0 ^ 2
          + 4 * Q * (⌊3 * B⌋₊ : ℝ) / D0 + 8 * Q ^ 2 / D0)
        + Kp * A * N * N ^ (-δc) * (1 + Real.log D0) := by
    have := hsplit.trans (add_le_add hlarge hsmall)
    exact this
  have hinner : ∀ q, innerXY (Spec.dy A) (Spec.dy B) α c d b q = bothFree A N α c d q (b q) :=
    fun q => rfl
  simp only [hinner] at hcy
  have hNe : N ^ (-(2 * δ2)) = 1 / N ^ (2 * δ2) := by rw [Real.rpow_neg hN0.le, one_div]
  -- the two exponent comparisons
  have hE2 : 1 / N ^ (2 * η) ≤ N ^ (-(2 * δ2)) := by
    rw [hNe]
    exact one_div_le_one_div_of_le (by positivity) (rp_mono hN (by linarith))
  have hE3 : N ^ (-(δc / 2)) ≤ N ^ (-(2 * δ2)) := rp_mono hN (by linarith)
  have hE4 : N ^ (-δc) ≤ N ^ (-(δc / 2)) := rp_mono hN (by linarith)
  have hE5 : N ^ (-δc) * N ^ (δc / 2) = N ^ (-(δc / 2)) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have hlk : 0 ≤ Real.log κ := Real.log_nonneg hκ
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hNd0 : 0 < N ^ (-δc) := Real.rpow_pos_of_pos hN0 _
  have hsmall2 : (B + 1) * (Kp * A * N * N ^ (-δc) * (1 + Real.log D0))
      ≤ 2 * Kp * (1 + 2 * Real.log κ + (2 * η + 1) * (2 / δc)) * (N ^ 2 * N ^ (-(2 * δ2))) := by
    have h1 : (B + 1) * (Kp * A * N * N ^ (-δc) * (1 + Real.log D0))
        ≤ (2 * B) * (Kp * A * N * N ^ (-δc) * (1 + 2 * Real.log κ + (2 * η + 1) * Real.log N)) := by
      have hlD0 : 0 ≤ Real.log D0 := Real.log_nonneg hD01
      have hX0 : 0 ≤ Kp * A * N * N ^ (-δc) := by positivity
      apply mul_le_mul (by linarith) _ (mul_nonneg hX0 (by linarith)) (by positivity)
      apply mul_le_mul_of_nonneg_left _ hX0
      linarith
    have h2 : (2 * B) * (Kp * A * N * N ^ (-δc) * (1 + 2 * Real.log κ + (2 * η + 1) * Real.log N))
        = 2 * Kp * N ^ 2 * (N ^ (-δc) * (1 + 2 * Real.log κ) + (2 * η + 1) * (N ^ (-δc) * Real.log N)) := by
      rw [← hAB]; ring
    have h3 : N ^ (-δc) * Real.log N ≤ (2 / δc) * N ^ (-(δc / 2)) := by
      calc N ^ (-δc) * Real.log N ≤ N ^ (-δc) * (N ^ (δc / 2) / (δc / 2)) :=
            mul_le_mul_of_nonneg_left hlogN hNd0.le
        _ = (2 / δc) * (N ^ (-δc) * N ^ (δc / 2)) := by field_simp
        _ = (2 / δc) * N ^ (-(δc / 2)) := by rw [hE5]
    have h4 : N ^ (-δc) * (1 + 2 * Real.log κ) + (2 * η + 1) * (N ^ (-δc) * Real.log N)
        ≤ (1 + 2 * Real.log κ + (2 * η + 1) * (2 / δc)) * N ^ (-(2 * δ2)) := by
      have a1 : N ^ (-δc) * (1 + 2 * Real.log κ) ≤ N ^ (-(2 * δ2)) * (1 + 2 * Real.log κ) :=
        mul_le_mul_of_nonneg_right (hE4.trans hE3) (by positivity)
      have a2 : (2 * η + 1) * (N ^ (-δc) * Real.log N)
          ≤ (2 * η + 1) * ((2 / δc) * N ^ (-(2 * δ2))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact h3.trans (mul_le_mul_of_nonneg_left hE3 (by positivity))
      calc _ ≤ N ^ (-(2 * δ2)) * (1 + 2 * Real.log κ) + (2 * η + 1) * ((2 / δc) * N ^ (-(2 * δ2))) :=
            add_le_add a1 a2
        _ = _ := by ring
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ 2 * Kp * N ^ 2 * ((1 + 2 * Real.log κ + (2 * η + 1) * (2 / δc)) * N ^ (-(2 * δ2))) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  have hlarge2 : (B + 1) * (16 * ((1 : ℝ) ^ 2 * 1 * (A + 1)) * (2 * A * (⌊3 * B⌋₊ : ℝ) / D0
        + 4 * A * Q ^ 2 / D0 ^ 2 + 4 * Q * (⌊3 * B⌋₊ : ℝ) / D0 + 8 * Q ^ 2 / D0))
      ≤ 1920 * κ ^ 2 * (N ^ 2 * N ^ (-(2 * δ2))) := by
    rw [hD0]
    refine hlest.trans ?_
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hE2 (by positivity)
  have hG0 : 0 ≤ ∑ q1 ∈ S, ∑ q2 ∈ S, ‖cauchyG (Spec.dy A) (Ybig B) V α c b q1 q2‖ :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  calc (∑ q ∈ S, ‖bothFree A N α c d q (b q)‖) ^ 2
      ≤ (∑ y ∈ Spec.dy B, ‖d y‖ ^ 2) * ∑ q1 ∈ S, ∑ q2 ∈ S, ‖cauchyG (Spec.dy A) (Ybig B) V α c b q1 q2‖ := hcy
    _ ≤ (B + 1) * ∑ q1 ∈ S, ∑ q2 ∈ S, ‖cauchyG (Spec.dy A) (Ybig B) V α c b q1 q2‖ :=
        mul_le_mul_of_nonneg_right hdsq hG0
    _ ≤ (B + 1) * (16 * ((1 : ℝ) ^ 2 * 1 * (A + 1)) * (2 * A * (⌊3 * B⌋₊ : ℝ) / D0
          + 4 * A * Q ^ 2 / D0 ^ 2 + 4 * Q * (⌊3 * B⌋₊ : ℝ) / D0 + 8 * Q ^ 2 / D0)
        + Kp * A * N * N ^ (-δc) * (1 + Real.log D0)) :=
        mul_le_mul_of_nonneg_left hG (by linarith)
    _ ≤ _ := by
        rw [mul_add]
        have := add_le_add hlarge2 hsmall2
        linarith


/-- The final `≺` normalization (B-17): logarithms and divisor bounds `N^ν` absorbed. -/
lemma final_est (N Q A κ θ η δ2 CP M0 Cg : ℝ) (hN : 1 ≤ N) (hCP : 0 ≤ CP) (hM0 : 0 ≤ M0)
    (hCg : 0 ≤ Cg) (hκ : 1 ≤ κ) (hδ2 : 0 < δ2) (hδ2η : δ2 ≤ η) (hδ24 : δ2 ≤ 1 / 4)
    (hθ : θ < 1 / 2) (hQ : Q ≤ κ * N ^ θ) (hQ0 : 0 ≤ Q) (hA : 0 < A) :
    CP * Real.log (2 * N) * ((M0 * N ^ (δ2 / 8)) ^ 2 * (16 * (1 + 2 * κ ^ 2) * N ^ (1 - η)
        + Real.sqrt Cg * N ^ (1 - δ2)))
      + CP * (Q / N) * (2 * A * (M0 * N ^ (δ2 / 8))) * (2 * (N / A) * (M0 * N ^ (δ2 / 8)))
      ≤ (CP * (1 + 4 / δ2) * M0 ^ 2 * (16 * (1 + 2 * κ ^ 2) + Real.sqrt Cg)
          + 4 * CP * κ * M0 ^ 2) * N ^ (1 - δ2 / 2) := by
  have hN0 : 0 < N := by linarith
  set u := N ^ (δ2 / 4) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hN (by linarith)
  have hM2 : (M0 * N ^ (δ2 / 8)) ^ 2 = M0 ^ 2 * u := by
    rw [mul_pow, rp_sq hN0, hu]; ring_nf
  have hlog : Real.log (2 * N) ≤ (1 + 4 / δ2) * u := by
    rw [Real.log_mul (by norm_num) hN0.ne']
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have hl : Real.log N ≤ u / (δ2 / 4) := Real.log_le_rpow_div hN0.le (by positivity)
    have : u / (δ2 / 4) = 4 / δ2 * u := by field_simp
    rw [this] at hl
    nlinarith
  have hpow1 : N ^ (1 - η) ≤ N ^ (1 - δ2) := rp_mono hN (by linarith)
  have hsq0 : 0 ≤ Real.sqrt Cg := Real.sqrt_nonneg _
  have hP1 : 0 ≤ N ^ (1 - δ2) := (Real.rpow_pos_of_pos hN0 _).le
  have hexp1 : u * u * N ^ (1 - δ2) = N ^ (1 - δ2 / 2) := by
    rw [hu, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; ring_nf
  have hexp2 : N ^ θ * u ≤ N ^ (1 - δ2 / 2) := by
    rw [hu, ← Real.rpow_add hN0]; exact rp_mono hN (by linarith)
  have hlog0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have t1 : CP * Real.log (2 * N) * ((M0 * N ^ (δ2 / 8)) ^ 2 * (16 * (1 + 2 * κ ^ 2) * N ^ (1 - η)
        + Real.sqrt Cg * N ^ (1 - δ2)))
      ≤ CP * (1 + 4 / δ2) * M0 ^ 2 * (16 * (1 + 2 * κ ^ 2) + Real.sqrt Cg) * N ^ (1 - δ2 / 2) := by
    rw [hM2, ← hexp1]
    have hin : 16 * (1 + 2 * κ ^ 2) * N ^ (1 - η) + Real.sqrt Cg * N ^ (1 - δ2)
        ≤ (16 * (1 + 2 * κ ^ 2) + Real.sqrt Cg) * N ^ (1 - δ2) := by
      have : 16 * (1 + 2 * κ ^ 2) * N ^ (1 - η) ≤ 16 * (1 + 2 * κ ^ 2) * N ^ (1 - δ2) :=
        mul_le_mul_of_nonneg_left hpow1 (by positivity)
      linarith
    calc CP * Real.log (2 * N) * (M0 ^ 2 * u * (16 * (1 + 2 * κ ^ 2) * N ^ (1 - η)
          + Real.sqrt Cg * N ^ (1 - δ2)))
        ≤ CP * ((1 + 4 / δ2) * u) * (M0 ^ 2 * u * ((16 * (1 + 2 * κ ^ 2) + Real.sqrt Cg)
            * N ^ (1 - δ2))) := by
          gcongr
      _ = _ := by ring
  have t2 : CP * (Q / N) * (2 * A * (M0 * N ^ (δ2 / 8))) * (2 * (N / A) * (M0 * N ^ (δ2 / 8)))
      ≤ 4 * CP * κ * M0 ^ 2 * N ^ (1 - δ2 / 2) := by
    have e : CP * (Q / N) * (2 * A * (M0 * N ^ (δ2 / 8))) * (2 * (N / A) * (M0 * N ^ (δ2 / 8)))
        = 4 * CP * M0 ^ 2 * (Q * u) := by
      rw [show CP * (Q / N) * (2 * A * (M0 * N ^ (δ2 / 8))) * (2 * (N / A) * (M0 * N ^ (δ2 / 8)))
          = 4 * CP * Q * (M0 * N ^ (δ2 / 8)) ^ 2 by field_simp; ring, hM2]; ring
    rw [e]
    have : Q * u ≤ κ * N ^ (1 - δ2 / 2) := by
      calc Q * u ≤ (κ * N ^ θ) * u := mul_le_mul_of_nonneg_right hQ (by linarith)
        _ = κ * (N ^ θ * u) := by ring
        _ ≤ κ * N ^ (1 - δ2 / 2) := mul_le_mul_of_nonneg_left hexp2 (by linarith)
    calc 4 * CP * M0 ^ 2 * (Q * u) ≤ 4 * CP * M0 ^ 2 * (κ * N ^ (1 - δ2 / 2)) := by gcongr
      _ = _ := by ring
  linarith

/-- The trivial bound, used for bounded `N` (`N < κ^{18}`). -/
lemma small_bound (A N α Q κ M M1 : ℝ) (c d : ℕ → ℂ) (b : ℕ → ℕ) (hb : ∀ q, Nat.Coprime (b q) q)
    (L U : ℕ → ℝ) (hN : 1 ≤ N) (hκ : 1 ≤ κ) (hQ0 : 0 < Q) (hA0 : 0 < A)
    (hA : A ≤ κ * N) (hB : N / A ≤ κ * N) (hQ : Q ≤ κ * N) (hM0 : 0 ≤ M) (hM : M ≤ M1 * N)
    (hcM : ∀ m ∈ Spec.dy A, ‖c m‖ ≤ M) (hdM : ∀ y ∈ Spec.dy (N / A), ‖d y‖ ≤ M) :
    ∑ q ∈ Spec.dyadic Q, ‖bothInner A N α c d q (b q) (L q) (U q)‖
      ≤ 12 * κ ^ 3 * M1 ^ 2 * N ^ 5 := by
  have hN0 : 0 < N := by linarith
  have hB0 : 0 ≤ N / A := by positivity
  have hcard : ((Spec.dyadic Q).card : ℝ) ≤ 2 * Q := by
    unfold Spec.dyadic
    rw [Nat.card_Ioc]
    exact le_trans (Nat.cast_le.2 (Nat.sub_le _ _)) (Nat.floor_le (by positivity))
  have hper : ∀ q ∈ Spec.dyadic Q, ‖bothInner A N α c d q (b q) (L q) (U q)‖
      ≤ M * M * ((A + 1) * ((N / A) + 2)) := by
    intro q hq
    have hq1 : 1 ≤ q := by unfold Spec.dyadic at hq; rw [mem_Ioc] at hq; omega
    refine (norm_bothInner_le A N α hA0.le hB0 c d M M hM0 hM0 hcM hdM q (b q) (by omega)
      (hb q) (L q) (U q)).trans ?_
    have : (N / A) / q ≤ N / A := div_le_self hB0 (by exact_mod_cast hq1)
    gcongr
  have hκN : 1 ≤ κ * N := by nlinarith
  calc ∑ q ∈ Spec.dyadic Q, ‖bothInner A N α c d q (b q) (L q) (U q)‖
      ≤ ∑ q ∈ Spec.dyadic Q, M * M * ((A + 1) * ((N / A) + 2)) := sum_le_sum hper
    _ = ((Spec.dyadic Q).card : ℝ) * (M * M * ((A + 1) * ((N / A) + 2))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * (κ * N)) * ((M1 * N) * (M1 * N) * ((2 * (κ * N)) * (3 * (κ * N)))) := by
        apply mul_le_mul (hcard.trans (by linarith)) _ (by positivity) (by positivity)
        apply mul_le_mul (mul_le_mul hM hM hM0 (hM0.trans hM)) _ (by positivity)
          (mul_nonneg (hM0.trans hM) (hM0.trans hM))
        apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = 12 * κ ^ 3 * M1 ^ 2 * N ^ 5 := by ring


set_option maxHeartbeats 2000000 in
/-- **B-17, first half: `prop:both` from its per-`g` core.** B-1 (squarefull discard), B-2
(Perron separation), the normalization to one-bounded coefficients, B-3 (Cauchy in `y` with the
majorant `V₀`), B-4 (discard of `g > N^{2η}√L₀`), the sum over `g` with the outside weight `1/g`,
the extension `a ≤ θ + ε₀` and all `≺` normalizations are carried out here; what remains is
`propBothCore`. -/
theorem prop_both_of_core (hcore : propBothCore) : propBothStatement := by
  intro θ σ μ hθ1 hθ2 hσ hμ k κ hκ
  obtain ⟨ε0, hε0, η, hη, δc, hδc, Kc, hK⟩ := hcore θ σ μ hθ1 hθ2 hσ hμ κ hκ
  obtain ⟨CP, hCP, hperron⟩ := perron_sep
  have hε1 : 0 < min ε0 ((1 - 2 * θ) / 4) := lt_min hε0 (by linarith)
  set ε1 := min ε0 ((1 - 2 * θ) / 4) with hε1def
  set δ2 := min (min η (δc / 4)) (1 / 4) with hδ2def
  have hδ2 : 0 < δ2 := lt_min (lt_min hη (by linarith)) (by norm_num)
  have hδ2η : δ2 ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2c : 4 * δ2 ≤ δc := by
    have : δ2 ≤ δc / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδ24 : δ2 ≤ 1 / 4 := min_le_right _ _
  obtain ⟨Cν, hCν, hτ⟩ := tauK_le_rpow k (δ2 / 8) (by positivity)
  set Cg := 1920 * κ ^ 2 + 2 * max Kc 0 * (1 + 2 * Real.log κ + (2 * η + 1) * (2 / δc)) with hCg
  have hlk : 0 ≤ Real.log κ := Real.log_nonneg hκ
  have hCg0 : 0 ≤ Cg := by
    have : 0 ≤ max Kc 0 := le_max_right _ _
    positivity
  set M0 := Cν * (2 * κ) ^ (δ2 / 8) with hM0def
  have hM00 : 0 < M0 := by positivity
  set M1 := Cν * (2 * κ) with hM1def
  set Klarge := CP * (1 + 4 / δ2) * M0 ^ 2 * (16 * (1 + 2 * κ ^ 2) + Real.sqrt Cg)
    + 4 * CP * κ * M0 ^ 2 with hKl
  set Ksmall := 12 * κ ^ 3 * M1 ^ 2 * (κ ^ 18) ^ 5 with hKs
  refine ⟨ε1, hε1, δ2 / 2, by positivity, max Klarge Ksmall, ?_⟩
  intro a ha1 ha2 ha3 N Q A α hN hQ1 hQ2 hA1 hA2 hH c d hc hd b hb L U hLU
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hε1le : ε1 ≤ (1 - 2 * θ) / 4 := min_le_right _ _
  have ha_le : a ≤ θ + ε0 := ha2.trans (by linarith [min_le_left ε0 ((1 - 2 * θ) / 4)])
  have ha1' : a ≤ 1 := by linarith
  obtain ⟨hA0, hAle, hBle, hQle⟩ :=
    general_facts N Q A κ a θ hN1 (by linarith) ha1' (by linarith) hκ hQ2 hA1 hA2
  have hQ0 : 0 < Q := by
    have h1 : 0 < N ^ θ := Real.rpow_pos_of_pos hN0 θ
    by_contra h; push_neg at h; nlinarith
  -- the divisor bound `|c_m|, |d_y| ≤ M = C_ν (2κN)^ν`
  set M := M0 * N ^ (δ2 / 8) with hMdef
  have hMpos : 0 < M := by positivity
  have hcoef : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * κ * N → Spec.tauK k n ≤ M := by
    intro n hn1 hn2
    refine (hτ n hn1).trans ?_
    calc Cν * (n : ℝ) ^ (δ2 / 8) ≤ Cν * (2 * κ * N) ^ (δ2 / 8) := by
          apply mul_le_mul_of_nonneg_left _ hCν.le
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) hn2 (by positivity)
      _ = M := by rw [Real.mul_rpow (by positivity) hN0.le, hMdef, hM0def]; ring
  have hcM : ∀ m ∈ Spec.dy A, ‖c m‖ ≤ M := fun m hm =>
    (hc m).trans (hcoef m (one_le_of_mem_dy hA0.le hm)
      (by have := le_of_mem_dy hA0.le hm; linarith))
  have hB0' : 0 ≤ N / A := by positivity
  have hdM : ∀ y ∈ Spec.dy (N / A), ‖d y‖ ≤ M := fun y hy =>
    (hd y).trans (hcoef y (one_le_of_mem_dy hB0' hy)
      (by have := le_of_mem_dy hB0' hy; linarith))
  by_cases hbig : κ ^ 3 ≤ N ^ ((1 : ℝ) / 6)
  · -- large `N`
    obtain ⟨hA1', hQ1', hB1, hAQ, hQsq, hA3, hL0⟩ := large_facts N Q A κ a θ hN1 ha1
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hκ hbig
      hQ1 hQ2 hA1 hA2
    set B0 := M ^ 2 * (16 * (1 + 2 * κ ^ 2) * N ^ (1 - η) + Real.sqrt Cg * N ^ (1 - δ2))
      with hB0def
    have hB0 : ∀ t : ℝ, ∑ q ∈ Spec.dyadic Q,
        ‖bothFree A N α (twistT c t) (twistT d t) q (b q)‖ ≤ B0 := by
      intro t
      have hctM : ∀ m ∈ Spec.dy A, ‖twistT c t m‖ ≤ M := fun m hm =>
        (norm_twistT_le c t m).trans (hcM m hm)
      have hdtM : ∀ y ∈ Spec.dy (N / A), ‖twistT d t y‖ ≤ M := fun y hy =>
        (norm_twistT_le d t y).trans (hdM y hy)
      rw [← sum_filter_add_sum_filter_not (Spec.dyadic Q) (fun q => sqBad (N ^ η) q)]
      have hbad : ∑ q ∈ (Spec.dyadic Q).filter (fun q => sqBad (N ^ η) q),
          ‖bothFree A N α (twistT c t) (twistT d t) q (b q)‖
          ≤ M ^ 2 * (16 * (1 + 2 * κ ^ 2) * N ^ (1 - η)) := by
        have e : ∀ q ∈ (Spec.dyadic Q).filter (fun q => sqBad (N ^ η) q),
            ‖bothFree A N α (twistT c t) (twistT d t) q (b q)‖
              = ‖bothInner A N α (twistT c t) (twistT d t) q (b q)
                  ((fun _ => (0 : ℝ)) q) ((fun _ => 4 * N) q)‖ := fun q _ => by
          rw [bothFree_eq_bothInner A N α hA0 hN0.le]
        rw [sum_congr rfl e]
        refine (sqBad_discard A N α Q (N ^ η) hA0.le hB0' hQ1' (Real.one_le_rpow hN1 hη.le)
          _ _ M M hMpos.le hMpos.le hctM hdtM b hb (fun _ => 0) (fun _ => 4 * N)).trans ?_
        have hbe := bad_est N η Q A κ hN1 hQ0 hA1' (by linarith) hAQ
        calc 8 * Q / N ^ η * (M * M * ((A + 1) * ((N / A) / Q + 2)))
            = M ^ 2 * (8 * Q / N ^ η * ((A + 1) * ((N / A) / Q + 2))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hbe (by positivity)
      have hgood : ∑ q ∈ (Spec.dyadic Q).filter (fun q => ¬ sqBad (N ^ η) q),
          ‖bothFree A N α (twistT c t) (twistT d t) q (b q)‖
          ≤ M ^ 2 * (Real.sqrt Cg * N ^ (1 - δ2)) := by
        have hMne : M ≠ 0 := hMpos.ne'
        set c' := cn (twistT c t) (Spec.dy A) M with hc'def
        set d' := cn (twistT d t) (Spec.dy (N / A)) M with hd'def
        have hc' : ∀ m, ‖c' m‖ ≤ 1 := norm_cn_le _ _ M hMpos hctM
        have hd' : ∀ y, ‖d' y‖ ≤ 1 := norm_cn_le _ _ M hMpos hdtM
        have e : ∀ q, ‖bothFree A N α (twistT c t) (twistT d t) q (b q)‖
            = M ^ 2 * ‖bothFree A N α c' d' q (b q)‖ := by
          intro q
          rw [bothFree_cn A N α _ _ q (b q) M M hMne hMne, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          ring
        rw [sum_congr rfl (fun q _ => e q), ← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hsq := good_free_est N Q A α κ η δc Kc δ2 b hb c' d' hc' hd' hN1 hη hδc hκ hδ2
          hδ2η hδ2c hA1' hQ1' hB1 hQsq hA3 hL0 hAle
          (hK a ha1 ha_le ha3 N Q A α hN hQ1 hQ2 hA1 hA2 hH c' hc' b hb)
        have hgoodeq : goodQ (N ^ η) Q = (Spec.dyadic Q).filter (fun q => ¬ sqBad (N ^ η) q) :=
          rfl
        rw [← hgoodeq]
        have hN2 : N ^ 2 * N ^ (-(2 * δ2)) = (N ^ (1 - δ2)) ^ 2 := by
          rw [rp_sq hN0, show (N ^ 2 : ℝ) = N ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast],
            ← Real.rpow_add hN0]
          ring_nf
        rw [hN2] at hsq
        have hX0 : 0 ≤ ∑ q ∈ goodQ (N ^ η) Q, ‖bothFree A N α c' d' q (b q)‖ :=
          sum_nonneg fun _ _ => norm_nonneg _
        have hR0 : 0 ≤ Real.sqrt Cg * N ^ (1 - δ2) := by positivity
        apply (pow_le_pow_iff_left₀ hX0 hR0 two_ne_zero).1
        rw [mul_pow, Real.sq_sqrt hCg0]
        exact hsq
      calc _ ≤ M ^ 2 * (16 * (1 + 2 * κ ^ 2) * N ^ (1 - η))
            + M ^ 2 * (Real.sqrt Cg * N ^ (1 - δ2)) := add_le_add hbad hgood
        _ = B0 := by ring
    have hP := hperron N A α Q hN hA0 hQ0.le c d b L U hLU B0 hB0
    have hSc : ∑ m ∈ Spec.dy A, ‖c m‖ ≤ 2 * A * M := by
      calc ∑ m ∈ Spec.dy A, ‖c m‖ ≤ ∑ m ∈ Spec.dy A, M := sum_le_sum hcM
        _ = (Spec.dy A).card * M := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (A + 1) * M := mul_le_mul_of_nonneg_right (card_dy_le A hA0.le) hMpos.le
        _ ≤ 2 * A * M := by nlinarith
    have hSd : ∑ y ∈ Spec.dy (N / A), ‖d y‖ ≤ 2 * (N / A) * M := by
      calc ∑ y ∈ Spec.dy (N / A), ‖d y‖ ≤ ∑ y ∈ Spec.dy (N / A), M := sum_le_sum hdM
        _ = (Spec.dy (N / A)).card * M := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (N / A + 1) * M := mul_le_mul_of_nonneg_right (card_dy_le _ hB0') hMpos.le
        _ ≤ 2 * (N / A) * M := by nlinarith
    have hfin := final_est N Q A κ θ η δ2 CP M0 Cg hN1 hCP.le hM00.le hCg0 hκ hδ2 hδ2η hδ24
      hθ2 hQ2 hQ0.le hA0
    have hSc0 : 0 ≤ ∑ m ∈ Spec.dy A, ‖c m‖ := sum_nonneg fun _ _ => norm_nonneg _
    calc _ ≤ CP * Real.log (2 * N) * B0
          + CP * (Q / N) * (∑ m ∈ Spec.dy A, ‖c m‖) * (∑ y ∈ Spec.dy (N / A), ‖d y‖) := hP
      _ ≤ CP * Real.log (2 * N) * B0
          + CP * (Q / N) * (2 * A * M) * (2 * (N / A) * M) := by gcongr
      _ ≤ Klarge * N ^ (1 - δ2 / 2) := hfin
      _ ≤ max Klarge Ksmall * N ^ (1 - δ2 / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hN0 _).le
  · -- bounded `N`: the trivial bound
    push_neg at hbig
    have h6 : (N ^ ((1 : ℝ) / 6)) ^ 6 = N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
    have hNs : N ≤ κ ^ 18 := by
      rw [← h6, show κ ^ 18 = (κ ^ 3) ^ 6 by ring]
      exact pow_le_pow_left₀ (Real.rpow_pos_of_pos hN0 _).le hbig.le 6
    have hM1 : M ≤ M1 * N := by
      have h1 : (2 * κ) ^ (δ2 / 8) ≤ 2 * κ := by
        calc (2 * κ) ^ (δ2 / 8) ≤ (2 * κ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = 2 * κ := Real.rpow_one _
      have h2 : N ^ (δ2 / 8) ≤ N := by
        calc N ^ (δ2 / 8) ≤ N ^ (1 : ℝ) := rp_mono hN1 (by linarith)
          _ = N := Real.rpow_one _
      rw [hMdef, hM0def, hM1def]
      calc Cν * (2 * κ) ^ (δ2 / 8) * N ^ (δ2 / 8) ≤ Cν * (2 * κ) * N := by gcongr
        _ = _ := rfl
    have hsb := small_bound A N α Q κ M M1 c d b hb L U hN1 hκ hQ0 hA0 hAle hBle hQle hMpos.le
      hM1 hcM hdM
    have hKs0 : 0 ≤ Ksmall := by positivity
    calc _ ≤ 12 * κ ^ 3 * M1 ^ 2 * N ^ 5 := hsb
      _ ≤ Ksmall := by
          rw [hKs]
          gcongr
      _ = Ksmall * 1 := (mul_one _).symm
      _ ≤ max Klarge Ksmall * N ^ (1 - δ2 / 2) :=
          mul_le_mul (le_max_right _ _) (Real.one_le_rpow hN1 (by linarith)) zero_le_one
            (hKs0.trans (le_max_right _ _))


/-! ## Interface pieces for the back half (B-1 link, masses, reindexing, unit vertex sets) -/

/-- The cofactors `p = q/g` of the moduli `q ∈ S` divisible by `g`. -/
def psSet (g : ℕ) (S : Finset ℕ) : Finset ℕ := (S.filter (g ∣ ·)).image (· / g)

/-- The pairs `(p, v)` with `gp, gv ∈ S` and `(p, v) = 1`, i.e. `(gp, gv) = g`. -/
def pvSet (g : ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (psSet g S ×ˢ psSet g S).filter (fun pv => Nat.Coprime pv.1 pv.2)

/-- Bézout coefficients `u₀ v + w₀ p = 1`. -/
def bezU (p v : ℕ) : ℤ := Nat.gcdB p v
def bezW (p v : ℕ) : ℤ := Nat.gcdA p v

lemma bez_eq (p v : ℕ) (h : Nat.Coprime p v) : bezU p v * v + bezW p v * p = 1 := by
  have := Nat.gcd_eq_gcd_ab p v
  rw [h] at this
  unfold bezU bezW
  push_cast at this
  linarith

lemma mem_psSet {g : ℕ} (hg : 0 < g) {S : Finset ℕ} {p : ℕ} :
    p ∈ psSet g S ↔ g * p ∈ S := by
  unfold psSet
  rw [mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_filter] at hq
    rw [Nat.mul_div_cancel' hq.2]; exact hq.1
  · intro h
    exact ⟨g * p, mem_filter.2 ⟨h, dvd_mul_right _ _⟩, Nat.mul_div_cancel_left _ hg⟩

lemma mem_pvSet {g : ℕ} (hg : 0 < g) {S : Finset ℕ} {pv : ℕ × ℕ} :
    pv ∈ pvSet g S ↔ g * pv.1 ∈ S ∧ g * pv.2 ∈ S ∧ Nat.Coprime pv.1 pv.2 := by
  unfold pvSet
  rw [mem_filter, mem_product, mem_psSet hg, mem_psSet hg, and_assoc]

/-- Reindexing the pairs with gcd exactly `g` by `(p, v)`. -/
lemma sum_gcd_eq_pv (g : ℕ) (hg : 0 < g) (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ q1 ∈ S, ∑ q2 ∈ S, (if Nat.gcd q1 q2 = g then f q1 q2 else 0)
      = ∑ pv ∈ pvSet g S, f (g * pv.1) (g * pv.2) := by
  rw [← Finset.sum_product' (f := fun q1 q2 => if Nat.gcd q1 q2 = g then f q1 q2 else 0),
    ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x => (x.1 / g, x.2 / g)) (fun pv => (g * pv.1, g * pv.2))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_filter, mem_product] at hx
    obtain ⟨⟨h1, h2⟩, hgcd⟩ := hx
    have d1 : g ∣ x.1 := hgcd ▸ Nat.gcd_dvd_left _ _
    have d2 : g ∣ x.2 := hgcd ▸ Nat.gcd_dvd_right _ _
    rw [mem_pvSet hg]
    refine ⟨by rw [Nat.mul_div_cancel' d1]; exact h1, by rw [Nat.mul_div_cancel' d2]; exact h2, ?_⟩
    have := Nat.coprime_div_gcd_div_gcd (m := x.1) (n := x.2) (by rw [hgcd]; exact hg)
    rw [hgcd] at this; exact this
  · intro pv hpv
    rw [mem_pvSet hg] at hpv
    rw [mem_filter, mem_product]
    refine ⟨⟨hpv.1, hpv.2.1⟩, ?_⟩
    simp only
    rw [Nat.gcd_mul_left, hpv.2.2, mul_one]
  · intro x hx
    rw [mem_filter] at hx
    have d1 : g ∣ x.1 := hx.2 ▸ Nat.gcd_dvd_left _ _
    have d2 : g ∣ x.2 := hx.2 ▸ Nat.gcd_dvd_right _ _
    simp only [Nat.mul_div_cancel' d1, Nat.mul_div_cancel' d2]
  · intro pv _
    simp only [Nat.mul_div_cancel_left _ hg]
  · intro x hx
    rw [mem_filter] at hx
    have d1 : g ∣ x.1 := hx.2 ▸ Nat.gcd_dvd_left _ _
    have d2 : g ∣ x.2 := hx.2 ▸ Nat.gcd_dvd_right _ _
    simp only [Nat.mul_div_cancel' d1, Nat.mul_div_cancel' d2]

/-- A set of naturals in `(P, 2P]` has at most `P + 1` elements. -/
lemma card_window_le (P : ℝ) (hP : 0 ≤ P) (T : Finset ℕ) (hT : ∀ p ∈ T, P < p ∧ (p : ℝ) ≤ 2 * P) :
    (T.card : ℝ) ≤ P + 1 := by
  have hsub : T ⊆ Ioc ⌊P⌋₊ ⌊2 * P⌋₊ := by
    intro p hp
    obtain ⟨h1, h2⟩ := hT p hp
    rw [mem_Ioc]
    exact ⟨Nat.floor_lt hP |>.2 h1, Nat.le_floor h2⟩
  have hc := card_le_card hsub
  rw [Nat.card_Ioc] at hc
  have h1 : (((⌊2 * P⌋₊ - ⌊P⌋₊ : ℕ)) : ℝ) ≤ (⌊2 * P⌋₊ : ℝ) - ⌊P⌋₊ := by
    have h : ⌊P⌋₊ ≤ ⌊2 * P⌋₊ := Nat.floor_le_floor (by linarith)
    rw [Nat.cast_sub h]
  have h2 : (⌊2 * P⌋₊ : ℝ) ≤ 2 * P := Nat.floor_le (by linarith)
  have h3 : P - 1 < (⌊P⌋₊ : ℝ) := Nat.sub_one_lt_floor P
  calc (T.card : ℝ) ≤ ((⌊2 * P⌋₊ - ⌊P⌋₊ : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ P + 1 := by linarith

/-- **The masses of B-8** (`|Ps|/P`, `|PV|/P²` are `O(1)`): for `P ≥ 1/2`,
`|Ps| ≤ 3P` and `|PV| ≤ 9P²` when `Ps ⊆ (P, 2P]` and `PV ⊆ Ps × (P, 2P]`. -/
lemma masses_le (P : ℝ) (hP : 1 / 2 ≤ P) (Ps : Finset ℕ) (PV : Finset (ℕ × ℕ))
    (hPs : ∀ p ∈ Ps, P < p ∧ (p : ℝ) ≤ 2 * P)
    (hPV : ∀ pv ∈ PV, pv.1 ∈ Ps ∧ P < pv.2 ∧ (pv.2 : ℝ) ≤ 2 * P) :
    (Ps.card : ℝ) / P ≤ 3 ∧ (PV.card : ℝ) / P ^ 2 ≤ 9 := by
  have hP0 : 0 < P := by linarith
  have h1 := card_window_le P hP0.le Ps hPs
  set Vs := PV.image Prod.snd with hVs
  have h2 : (Vs.card : ℝ) ≤ P + 1 := card_window_le P hP0.le Vs (by
    intro v hv
    obtain ⟨pv, hpv, rfl⟩ := mem_image.1 hv
    exact (hPV pv hpv).2)
  have hsub : PV ⊆ Ps ×ˢ Vs := by
    intro pv hpv
    rw [mem_product]
    exact ⟨(hPV pv hpv).1, mem_image_of_mem _ hpv⟩
  have h3 : (PV.card : ℝ) ≤ (P + 1) * (P + 1) := by
    calc (PV.card : ℝ) ≤ ((Ps ×ˢ Vs).card : ℝ) := by exact_mod_cast card_le_card hsub
      _ = (Ps.card : ℝ) * Vs.card := by rw [card_product]; push_cast; ring
      _ ≤ (P + 1) * (P + 1) := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by linarith)
  constructor
  · rw [div_le_iff₀ hP0]; linarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

/-- **The 2-part of a retained modulus is `≺ 1`** (the B-1 link of l. 2150): if `q` has no square
divisor `d²` with `d > D` (`¬ sqBad D q`), every power of two dividing `q` is `≤ 2D²`. -/
lemma two_pow_le_of_not_sqBad (D : ℝ) (q e : ℕ) (hq : ¬ ∃ d : ℕ, D < d ∧ d ^ 2 ∣ q)
    (he : 2 ^ e ∣ q) : ((2 ^ e : ℕ) : ℝ) ≤ 2 * D ^ 2 := by
  have hd : (2 ^ (e / 2)) ^ 2 ∣ q := by
    refine dvd_trans ?_ he
    rw [← pow_mul]
    exact pow_dvd_pow 2 (by omega)
  have h1 : ((2 ^ (e / 2) : ℕ) : ℝ) ≤ D := by
    by_contra hc
    exact hq ⟨_, not_le.1 hc, hd⟩
  have h0 : (0 : ℝ) ≤ ((2 ^ (e / 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : 2 ^ e ≤ 2 * (2 ^ (e / 2)) ^ 2 := by
    rw [← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc ((2 ^ e : ℕ) : ℝ) ≤ ((2 * (2 ^ (e / 2)) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h2
    _ = 2 * ((2 ^ (e / 2) : ℕ) : ℝ) ^ 2 := by push_cast; ring
    _ ≤ 2 * D ^ 2 := by gcongr


/-- **B-6/7/8 with unit vertex sets and `ψ ≡ 1`** (variant of `b678_G_to_B2`): the vertex sets are
the units `unitsZ X (g p)` per class and the cutoff is `1`, which satisfies at once B-8, B-11
(`0 ≤ ψ ≤ 1`) and B-16 (`ψ = 1` on the box). -/
theorem b678_units (g : ℕ) (hg : 0 < g) (P : ℝ) (hP : 0 < P)
    (PV : Finset (ℕ × ℕ)) (Ps : Finset ℕ)
    (hPV : ∀ pv ∈ PV, pv.1 ∈ Ps ∧ P < pv.2 ∧ (pv.2 : ℝ) ≤ 2 * P)
    (hPs : ∀ p ∈ Ps, P < p ∧ (p : ℝ) ≤ 2 * P)
    (u0 w0 : ℕ → ℕ → ℤ) (huw : ∀ pv ∈ PV, u0 pv.1 pv.2 * pv.2 + w0 pv.1 pv.2 * pv.1 = 1)
    (X Nset : Finset ℕ) (V0 : ℝ → ℝ) (B α : ℝ) (hB : 0 < B)
    (hV0 : ∀ t : ℝ, t ≤ 0 → V0 t = 0) (hNset : ∀ n : ℕ, V0 (n / B) ≠ 0 → n ∈ Nset)
    (cV : ℝ) (hcV : 0 ≤ cV) (hV : ∀ r, cV < |r| → V0 r = 0)
    (c : ℕ → ℂ) (hc1 : ∀ x, ‖c x‖ ≤ 1) (b : ℕ → ℕ)
    (hbP : ∀ p ∈ Ps, Nat.Coprime (b (g * p)) (g * p))
    (hbV : ∀ pv ∈ PV, Nat.Coprime (b (g * pv.2)) (g * pv.2))
    (a0 : ℤ) (H : ℕ) (hXint : ∀ x ∈ X, a0 ≤ (x : ℤ) ∧ (x : ℤ) ≤ a0 + H)
    (A L κ T : ℝ) (hA : 0 < A) (hL : 0 < L) (hLA : L ≤ A) (hκ : 0 ≤ κ)
    (hXc : (X.card : ℝ) ≤ 2 * A) (hH : (H : ℝ) ≤ A)
    (hLq : ∀ p ∈ Ps, L ≤ ((g * p : ℕ) : ℝ))
    (hRL : ∀ p ∈ Ps, 2 * cV * B / P * L ≤ κ * ((g * p : ℕ) : ℝ))
    (hT0 : 0 ≤ T) (hT : ∀ p ∈ Ps, ((g * p).divisors.card : ℝ) ≤ T) :
    (((1 / P ^ 2) * ∑ pv ∈ PV,
        ‖cauchyG X Nset (fun n => V0 (n / B)) α c b (g * pv.1) (g * pv.2)‖) / (A ^ 2 / L)) ^ 4
      ≤ 4 * ((PV.card : ℝ) / P ^ 2) ^ 2 * (2 * 3 ^ g.primeFactors.card) * ((Ps.card : ℝ) / P)
          * (8 * κ + 4 * T + 6) * (L ^ 3 / A ^ 4)
          * ∑ ω ∈ shiftSamples g PV u0 w0, shiftWeight g P u0 w0 ω *
              ∑ x ∈ unitsZ X (g * ω.1.1), ∑ x' ∈ unitsZ X (g * ω.1.1),
                ‖b8T (unitsZ X (g * ω.1.2)) (fun _ => (1 : ℝ)) (kerB8 V0 B α b g u0 w0 ω) x x'‖ ^ 2 := by
  set Ω := shiftSamples g PV u0 w0 with hΩ
  set w := shiftWeight g P u0 w0 with hwdef
  have hmem : ∀ ω ∈ Ω, ω.1 ∈ PV := fun ω hω => (Finset.mem_sigma.1 hω).1
  have hposp : ∀ p ∈ Ps, 0 < p := fun p hp => by
    have : (0 : ℝ) < p := hP.trans (hPs p hp).1
    exact_mod_cast this
  have hposv : ∀ pv ∈ PV, 0 < pv.2 := fun pv hpv => by
    have : (0 : ℝ) < pv.2 := hP.trans (hPV pv hpv).2.1
    exact_mod_cast this
  have hqeq : ∀ p, 0 < p → max (g * p) 1 = g * p := fun p hp => max_eq_left (Nat.mul_pos hg hp)
  have hw : ∀ ω ∈ Ω, 0 ≤ w ω := fun ω _ => by simp only [hwdef, shiftWeight]; positivity
  -- B-7, one shift at a time
  have hex : ∀ ω : ShiftIdx, ∃ cd : (ℤ → ℂ) × (ℤ → ℂ), (∀ x, ‖cd.1 x‖ ≤ 1) ∧
      (∀ y, ‖cd.2 y‖ ≤ 1) ∧ (ω ∈ Ω →
        ‖cauchyG X Nset (fun n => V0 (n / B)) α c b (g * ω.1.1) (g * ω.1.2)‖
          ≤ ‖b8D (unitsZ X (g * ω.1.1)) (unitsZ X (g * ω.1.2)) cd.1 cd.2
              (kerB8 V0 B α b g u0 w0 ω)‖) := by
    intro ω
    by_cases hω : ω ∈ Ω
    · have h1 := hmem ω hω
      have hp1 := (hPV _ h1).1
      obtain ⟨c8, d8, hc8, hd8, hG⟩ := b7_D_to_b8 X Nset V0 B α hB hV0 hNset c hc1 b g ω.1.1 ω.1.2
        hg (hposp _ hp1) (hposv _ h1) (hbP _ hp1) (hbV _ h1) (shiftU u0 ω) (shiftW w0 ω)
        (by unfold shiftU shiftW; linear_combination huw _ h1)
      exact ⟨(c8, d8), hc8, hd8, fun _ => hG⟩
    · exact ⟨(0, 0), fun _ => by simp, fun _ => by simp, fun h => absurd h hω⟩
  choose cd hcd1 hcd2 hcdG using hex
  -- B-6 gives `hmd`
  have hmd : ∀ p ∈ Ps, ∀ [NeZero (max (g * p) 1)], ∀ F : ZMod (max (g * p) 1) → ℝ,
      (∀ r, 0 ≤ F r) →
      ∑ ω ∈ Ω.filter (fun ω => ω.1.1 = p),
          w ω * F ((shiftU u0 ω * (b (g * ω.1.1) : ℤ) : ℤ) : ZMod (max (g * p) 1))
        ≤ 2 * 3 ^ g.primeFactors.card * (1 / P) / ((max (g * p) 1 : ℕ) : ℝ) * ∑ r, F r := by
    intro p hp _ F hF
    exact b6_hmd_u g hg P hP PV (fun pv h => (hPV pv h).2) u0 w0 huw b p (hPs p hp).1
      (hPs p hp).2 (hbP p hp) (max (g * p) 1) (hqeq p (hposp p hp)) F hF
  have hB2 := b8_B2 Ω w hw Ps (fun ω => ω.1.1) (fun ω hω => (hPV _ (hmem ω hω)).1)
    (fun p => max (g * p) 1) (fun p => lt_of_lt_of_le one_pos (le_max_right _ _))
    (fun ω => shiftU u0 ω * (b (g * ω.1.1) : ℤ)) (2 * 3 ^ g.primeFactors.card) (by positivity)
    (fun _ => 1 / P) (fun _ _ => by positivity)
    (fun p hp _ F hF => by convert hmd p hp F hF)
    (fun p => unitsZ X (max (g * p) 1)) (fun p => unitsZ X (max (g * p) 1)) (fun _ => a0) H
    (fun p x hx => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
      exact hXint n (Finset.mem_filter.1 hn).1)
    (fun p => unitsZ_isUnit X _) (fun p => Finset.Subset.refl _) (fun _ => (1 : ℝ))
    (fun _ _ _ => zero_le_one) (fun _ _ _ => le_refl _)
    (fun ω => unitsZ X (g * ω.1.2)) (fun ω => unitsZ X (g * ω.1.2))
    (fun ω _ => Finset.Subset.refl _) (fun _ => (1 : ℝ))
    (fun _ _ _ _ => zero_le_one)
    (fun _ _ _ _ => le_refl _)
    (fun ω => (cd ω).1) (fun ω => (cd ω).2) (fun ω => hcd1 ω) (fun ω => hcd2 ω) V0 cV hV
    (fun ω => ((g * ω.1.1 * ω.1.2 : ℕ) : ℝ) / B) (fun ω => α * ((g * ω.1.1 * ω.1.2 : ℕ) : ℝ))
    (fun ω hω => by
      have h1 := hmem ω hω
      have := Nat.mul_pos (Nat.mul_pos hg (hposp _ (hPV _ h1).1)) (hposv _ h1)
      positivity)
    (fun ω y => b8xVal (g * ω.1.2) (shiftW w0 ω * (b (g * ω.1.2) : ℤ)) y)
    (fun _ => 2 * cV * B / P) (fun _ => by positivity)
    (fun ω hω => by
      have h1 := hmem ω hω
      have hp := hposp _ (hPV _ h1).1
      have hv := hposv _ h1
      have hvP := (hPV _ h1).2.1
      rw [hqeq _ hp]
      have hgr : (0 : ℝ) < g := by exact_mod_cast hg
      have hpr : (0 : ℝ) < ω.1.1 := by exact_mod_cast hp
      have hvr : (0 : ℝ) < ω.1.2 := by exact_mod_cast hv
      have e : 2 * cV * ((g * ω.1.1 : ℕ) : ℝ) / (((g * ω.1.1 * ω.1.2 : ℕ) : ℝ) / B)
          = 2 * cV * B / ω.1.2 := by
        push_cast; field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (by positivity) hP hvP.le)
    A L κ T ((Ps.card : ℝ) / P) hA hL hLA hκ
    (fun p _ => (by exact_mod_cast unitsZ_card_le X _ : ((unitsZ X _).card : ℝ) ≤ X.card).trans hXc)
    (fun ω _ => (by exact_mod_cast unitsZ_card_le X _ : ((unitsZ X _).card : ℝ) ≤ X.card).trans hXc)
    hH
    (fun p hp => by rw [hqeq _ (hposp p hp)]; exact hLq p hp)
    (fun p hp => by rw [hqeq _ (hposp p hp)]; exact hRL p hp)
    hT0 (fun p hp => by rw [hqeq _ (hposp p hp)]; exact hT p hp)
    (by simp [Finset.sum_const, div_eq_mul_inv])
  beta_reduce at hB2
  -- the total mass and `E|G|`
  have hM : ∑ ω ∈ Ω, w ω = (PV.card : ℝ) / P ^ 2 := by
    have := shift_mass g hg P PV u0 w0 huw (fun _ => 1)
    simp only [mul_one] at this
    rw [hΩ, hwdef, this, Finset.sum_const, nsmul_eq_mul]; ring
  have hEG : (1 / P ^ 2) * ∑ pv ∈ PV,
        ‖cauchyG X Nset (fun n => V0 (n / B)) α c b (g * pv.1) (g * pv.2)‖
      ≤ ∑ ω ∈ Ω, w ω * ‖b8D (unitsZ X (max (g * ω.1.1) 1)) (unitsZ X (g * ω.1.2)) (cd ω).1
          (cd ω).2 (fun x y => b8K V0 (((g * ω.1.1 * ω.1.2 : ℕ) : ℝ) / B)
            (α * ((g * ω.1.1 * ω.1.2 : ℕ) : ℝ))
            (b8xVal (max (g * ω.1.1) 1) (shiftU u0 ω * (b (g * ω.1.1) : ℤ)) x)
            (b8xVal (g * ω.1.2) (shiftW w0 ω * (b (g * ω.1.2) : ℤ)) y) x y)‖ := by
    rw [Finset.mul_sum, ← shift_mass g hg P PV u0 w0 huw
      (fun pv => ‖cauchyG X Nset (fun n => V0 (n / B)) α c b (g * pv.1) (g * pv.2)‖)]
    refine Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left ?_ (hw ω hω)
    rw [hqeq _ (hposp _ (hPV _ (hmem ω hω)).1)]
    exact hcdG ω hω
  have hS : ∑ ω ∈ Ω, w ω * ∑ x ∈ unitsZ X (max (g * ω.1.1) 1), ∑ x' ∈ unitsZ X (max (g * ω.1.1) 1),
        1 * 1 *
        ‖b8T (unitsZ X (g * ω.1.2)) (fun _ => (1 : ℝ)) (fun x y => b8K V0 (((g * ω.1.1 * ω.1.2 : ℕ) : ℝ) / B)
            (α * ((g * ω.1.1 * ω.1.2 : ℕ) : ℝ))
            (b8xVal (max (g * ω.1.1) 1) (shiftU u0 ω * (b (g * ω.1.1) : ℤ)) x)
            (b8xVal (g * ω.1.2) (shiftW w0 ω * (b (g * ω.1.2) : ℤ)) y) x y) x x'‖ ^ 2
      = ∑ ω ∈ Ω, w ω * ∑ x ∈ unitsZ X (g * ω.1.1), ∑ x' ∈ unitsZ X (g * ω.1.1),
          ‖b8T (unitsZ X (g * ω.1.2)) (fun _ => (1 : ℝ)) (kerB8 V0 B α b g u0 w0 ω) x x'‖ ^ 2 := by
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [hqeq _ (hposp _ (hPV _ (hmem ω hω)).1)]
    simp only [one_mul]
    rfl
  have hG0 : 0 ≤ (1 / P ^ 2) * ∑ pv ∈ PV,
      ‖cauchyG X Nset (fun n => V0 (n / B)) α c b (g * pv.1) (g * pv.2)‖ := by
    have : 0 ≤ ∑ pv ∈ PV,
        ‖cauchyG X Nset (fun n => V0 (n / B)) α c b (g * pv.1) (g * pv.2)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    positivity
  have hAL : 0 < A ^ 2 / L := by positivity
  calc (((1 / P ^ 2) * ∑ pv ∈ PV,
        ‖cauchyG X Nset (fun n => V0 (n / B)) α c b (g * pv.1) (g * pv.2)‖) / (A ^ 2 / L)) ^ 4
      ≤ ((∑ ω ∈ Ω, w ω * ‖b8D (unitsZ X (max (g * ω.1.1) 1)) (unitsZ X (g * ω.1.2)) (cd ω).1
          (cd ω).2 (fun x y => b8K V0 (((g * ω.1.1 * ω.1.2 : ℕ) : ℝ) / B)
            (α * ((g * ω.1.1 * ω.1.2 : ℕ) : ℝ))
            (b8xVal (max (g * ω.1.1) 1) (shiftU u0 ω * (b (g * ω.1.1) : ℤ)) x)
            (b8xVal (g * ω.1.2) (shiftW w0 ω * (b (g * ω.1.2) : ℤ)) y) x y)‖) / (A ^ 2 / L)) ^ 4 := by
        gcongr
    _ ≤ _ := hB2
    _ = _ := by rw [hM, hS]



end B17

#print axioms B17.prop_both_of_core

end DigitSums.H1.RedM

#print axioms DigitSums.H1.RedM.B17.b678_units
