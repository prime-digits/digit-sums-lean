import Mathlib
import DigitSums.H1A.SignedENodes
import DigitSums.H1A.LetterRedTop
/-!
# Signed letter reduction, part A: one pattern on one top cell (`SignedELetterA`)

The signed mirror of `LetterRedMajor`, `LetterRedFreq(2)`, `LetterRedTop` for the weight
`sw ν m = ν(m)·1_{m odd}` (`|ν| ≤ 1`), `ν ∈ {μ, λ}` (v4.3 ll. 1001–1111: the one-letter estimate
for the signed weights is proved "as for `Λ`").

* major arcs: `SignedE.SignedBoxBound ν` (proved in `SignedEBox` from `GapLetter.Inputs`) replaces
  `GapLetter.BoxMajorBound`; its range `X ≥ e^{2000}` is met on top cells (`n ≥ 5000`);
* minor arcs: `SignedMinorAPBound ν`, the short-interval minor-arc bound for `ν` on a progression
  (same shape as `LetterRed.MinorAPBound` for `Λ`); on even residues `sw ν` vanishes, so no
  correction term is needed (for `Λ` the even residues carry the powers of two and the
  centring `−2·1_odd` gives a geometric sum).

Everything else (Fejér smoothing of the pattern, the two Dirichlet approximations, the gap
argument making small denominators powers of `2`) is weight-independent and is used verbatim
from `LetterRed`; the proofs below are those of `LetterRed` with `weightDn` replaced by `sw ν`
and `|weightDn m| ≤ n + 2` by `|sw ν m| ≤ 1 ≤ n + 2`.
-/

namespace SignedE

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler LetterRed
open scoped BigOperators

noncomputable section

/-- The signed weight on odd `m`: `sw ν m = ν m · 1_{m odd}`. -/
def sw (ν : ℕ → ℝ) (m : ℕ) : ℝ := if m % 2 = 1 then ν m else 0

lemma sw_def (ν : ℕ → ℝ) (m : ℕ) : sw ν m = if m % 2 = 1 then ν m else 0 := rfl

lemma abs_sw_le {ν : ℕ → ℝ} (hν : ∀ m, |ν m| ≤ 1) (m : ℕ) : |sw ν m| ≤ 1 := by
  unfold sw; split_ifs
  · exact hν m
  · simp

/-- Same shape as `LetterRed.abs_weightDn_le'`. -/
lemma abs_sw_le' {ν : ℕ → ℝ} (hν : ∀ m, |ν m| ≤ 1) {n m : ℕ} (_hm : m < 2 ^ n) :
    |sw ν m| ≤ (n : ℝ) + 2 := by
  have := abs_sw_le hν m
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma sum_sw_eq (ν : ℕ → ℝ) (s : Finset ℕ) (a b : ℕ → ℂ) :
    ∑ m ∈ s, ((sw ν m : ℝ) : ℂ) * a m * b m =
      ∑ m ∈ s.filter (fun m => m % 2 = 1), ((ν m : ℝ) : ℂ) * a m * b m := by
  rw [sum_filter]
  refine sum_congr rfl fun m _ => ?_
  unfold sw; split_ifs <;> simp

lemma exp2000_le_of_two_pow {X k : ℕ} (hX : 2 ^ k ≤ X) (hk : 3000 ≤ k) : Real.exp 2000 ≤ X := by
  have h1 : Real.exp 2000 ≤ (2 : ℝ) ^ k := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 ^ k by positivity), Real.exp_le_exp, Real.log_pow]
    have := log_two_gt
    have : (3000 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  exact le_trans h1 (by exact_mod_cast hX)

/-- **Short-interval minor-arc bound for `ν` on a progression** (open).  The signed analogue of
`LetterRed.MinorAPBound` in the shape v4.3 proves (ll. 1001–1077, "The two signed weights"):
the identity `μ = 2m − m⋆m⋆1 + b'⋆(b'⋆1)` (and its `λ` analogue) with `U = X^{1/10}`, Type I rows
up to `X^{3/10}` majorised by `τ₃` (second moment `≪ A log⁸ X`, via Cauchy–Schwarz) at `α₁ = qθ`,
and Type II with both factors `≫ X^{1/10}` at `α₂ = q²θ`, giving `O(Y n^C V^{-1/2})`.  The
Cauchy–Schwarz loss is visible in the terms `Y/(q√v₁)` and `√(Y v₁/q)` (for `Λ` these are
`Y/(q v₁)` and `v₁`); this weaker shape still suffices on top cells (`freq_top_s`). -/
def SignedMinorAPBound (ν : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ D : ℕ, ∀ (N X Y q x : ℕ) (θ : ℝ) (a₁ a₂ : ℤ) (v₁ v₂ : ℕ),
    2 ≤ N → N ≤ 4 * X → X + Y ≤ N → 1 ≤ q → Nat.Coprime x q →
    2 ≤ v₁ → IsCoprime a₁ (v₁ : ℤ) → |(q : ℝ) * θ - a₁ / v₁| ≤ 1 / (v₁ : ℝ) ^ 2 →
    2 ≤ v₂ → IsCoprime a₂ (v₂ : ℤ) → |(q : ℝ) ^ 2 * θ - a₂ / v₂| ≤ 1 / (v₂ : ℝ) ^ 2 →
    ‖∑ m ∈ (Ico X (X + Y)).filter (fun m => m % q = x % q),
        ((ν m : ℝ) : ℂ) * eC (θ * m)‖ ≤
      C * (Real.log N + 1) ^ D *
        ((Y : ℝ) / (q * Real.sqrt v₁) + Y / (q * Real.sqrt v₂) + Real.sqrt (Y * v₁ / q) +
          Real.sqrt (N * v₂) + (N : ℝ) ^ (9 / 10 : ℝ))

theorem major_interval_s {ν : ℕ → ℝ} (hν : ∀ m, |ν m| ≤ 1) (hbox : SignedBoxBound ν) :
    ∃ c > (0 : ℝ), ∃ (C : ℝ) (D : ℕ), ∀ (n A B Y₀ J : ℕ) (h0 : ℕ → ℂ) (β σ : ℝ),
      1 ≤ A → A ≤ B → 1 ≤ J → B ≤ 2 ^ n → 1 ≤ Y₀ → 0 ≤ σ →
      (∀ m, h0 (m + 2 ^ J) = h0 m) → (∀ m, ‖h0 m‖ ≤ 1) → |β| * Y₀ ≤ 1 →
      (∀ X : ℕ, A ≤ X + 1 → X < B →
        Real.exp 2000 ≤ X ∧ (2 : ℝ) ^ J ≤ (X : ℝ) ^ (1 / 100 : ℝ) ∧
        (X : ℝ) ^ (999 / 1000 : ℝ) ≤ Y₀ ∧ Y₀ ≤ X ∧
        C * Real.log X ^ D *
          ((X : ℝ) ^ (-(1 / 1000) : ℝ) + Real.exp (-(c * Real.log X / GapLetter.Xz (Real.log X))))
          ≤ σ) →
      ‖∑ m ∈ Ico A B, ((sw ν m : ℝ) : ℂ) * h0 m * eC (β * m)‖ ≤
        ((B - A : ℕ) : ℝ) * σ + (Y₀ : ℝ) * ((n : ℝ) + 2) := by
  obtain ⟨c, hc, C, D, hb⟩ := hbox
  refine ⟨c, hc, C, D, ?_⟩
  intro n A B Y₀ J h0 β σ hA hAB hJ hBn hY₀ hσ hper hh0 hβ hX
  set f : ℕ → ℂ := fun m => ((sw ν m : ℝ) : ℂ) * h0 m * eC (β * m) with hf
  set K := (B - A) / Y₀ with hK
  have hKY : K * Y₀ ≤ B - A := Nat.div_mul_le_self _ _
  have hsplit : ∑ m ∈ Ico A B, f m =
      ∑ i ∈ range K, ∑ m ∈ Ico (A + i * Y₀) (A + i * Y₀ + Y₀), f m +
        ∑ m ∈ Ico (A + K * Y₀) B, f m := by
    rw [← sum_Ico_blocks, sum_Ico_consecutive _ (by omega) (by omega)]
  rw [hsplit]
  have hbox_i : ∀ i ∈ range K, ‖∑ m ∈ Ico (A + i * Y₀) (A + i * Y₀ + Y₀), f m‖ ≤ (Y₀ : ℝ) * σ := by
    intro i hi
    have hi' := mem_range.1 hi
    set X := A + i * Y₀ - 1 with hXdef
    have hX1 : X + 1 = A + i * Y₀ := by omega
    have hiK : (i + 1) * Y₀ ≤ K * Y₀ := Nat.mul_le_mul_right _ hi'
    have hXB : X < B := by
      have : i * Y₀ + Y₀ = (i + 1) * Y₀ := by ring
      omega
    obtain ⟨h1, h2, h3, h4, h5⟩ := hX X (by omega) hXB
    have := hb J X Y₀ h0 β hJ h1 h2 h3 (by exact_mod_cast h4) hper hh0 hβ
    rw [hX1] at this
    rw [show (∑ m ∈ Ico (A + i * Y₀) (A + i * Y₀ + Y₀), f m) =
        ∑ m ∈ (Ico (A + i * Y₀) (A + i * Y₀ + Y₀)).filter (fun m => m % 2 = 1),
          ((ν m : ℝ) : ℂ) * h0 m * eC (β * m) from sum_sw_eq ν _ _ _]
    calc _ ≤ _ := this
      _ = (Y₀ : ℝ) * (C * Real.log X ^ D *
          ((X : ℝ) ^ (-(1 / 1000) : ℝ) + Real.exp (-(c * Real.log X / GapLetter.Xz (Real.log X))))) := by
        ring
      _ ≤ (Y₀ : ℝ) * σ := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
  have hrest : ‖∑ m ∈ Ico (A + K * Y₀) B, f m‖ ≤ (Y₀ : ℝ) * ((n : ℝ) + 2) := by
    calc _ ≤ ∑ m ∈ Ico (A + K * Y₀) B, ‖f m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Ico (A + K * Y₀) B, ((n : ℝ) + 2) := by
          refine sum_le_sum fun m hm => ?_
          have hmB := (mem_Ico.1 hm).2
          simp only [hf, norm_mul, eC_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have h1 := abs_sw_le' hν (n := n) (m := m) (by omega)
          calc |sw ν m| * ‖h0 m‖ ≤ ((n : ℝ) + 2) * 1 :=
                mul_le_mul h1 (hh0 m) (norm_nonneg _) (by positivity)
            _ = _ := mul_one _
      _ = ((B - (A + K * Y₀) : ℕ) : ℝ) * ((n : ℝ) + 2) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (Y₀ : ℝ) * ((n : ℝ) + 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : B - (A + K * Y₀) < Y₀ := by
            have := Nat.lt_div_mul_add (a := B - A) (b := Y₀) (by omega)
            rw [← hK] at this; omega
          exact_mod_cast this.le
  calc _ ≤ ‖∑ i ∈ range K, ∑ m ∈ Ico (A + i * Y₀) (A + i * Y₀ + Y₀), f m‖ +
        ‖∑ m ∈ Ico (A + K * Y₀) B, f m‖ := norm_add_le _ _
    _ ≤ ∑ i ∈ range K, (Y₀ : ℝ) * σ + (Y₀ : ℝ) * ((n : ℝ) + 2) :=
        add_le_add (le_trans (norm_sum_le _ _) (sum_le_sum hbox_i)) hrest
    _ ≤ ((B - A : ℕ) : ℝ) * σ + (Y₀ : ℝ) * ((n : ℝ) + 2) := by
        rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
        have : (K : ℝ) * Y₀ ≤ ((B - A : ℕ) : ℝ) := by exact_mod_cast hKY
        nlinarith

theorem major_top_s {ν : ℕ → ℝ} (hν : ∀ m, |ν m| ≤ 1) (hbox : SignedBoxBound ν) :
    ∃ c₀ > (0 : ℝ), ∃ (K : ℝ) (D : ℕ), ∀ (n l κ G A B : ℕ) (h : ℕ → ℂ) (a : ℤ) (e : ℕ) (β : ℝ),
      1 ≤ G → (κ : ℝ) ≤ gapY n → 1000 * (3 * G + 2 * l + κ + 2) ≤ n →
      2 ^ (n - 1) ≤ A → A ≤ B → B ≤ 2 ^ n → B - A ≤ 2 ^ (n - l) → (∀ x, ‖h x‖ ≤ 1) →
      e ≤ 2 * G + κ → |β| * (2 : ℝ) ^ (n - 2 * l - κ - 2) ≤ 1 →
      ‖∑ m ∈ Ico A B, ((sw ν m : ℝ) : ℂ) * h (m % 2 ^ G) *
          eC (((a : ℝ) / 2 ^ e + β) * m)‖ ≤
        K * ((n : ℝ) + 1) ^ D * (2 : ℝ) ^ (n - l) * Real.exp (-(c₀ * κ)) := by
  obtain ⟨c, hc, C, D, hmaj⟩ := major_interval_s hν hbox
  refine ⟨min (Real.log 2) (c / 2), lt_min (Real.log_pos (by norm_num)) (by linarith),
    2 * |C| + 2, D + 1, ?_⟩
  intro n l κ G A B h a e β hG hκ hn hA hAB hBn hBA hh he hβ
  have hn8 : 2002 ≤ n := by omega
  set c₀ := min (Real.log 2) (c / 2)
  set J := e + G
  set Y₀ := 2 ^ (n - 2 * l - κ - 2)
  set h0 : ℕ → ℂ := fun m => h (m % 2 ^ G) * eC ((a : ℝ) * m / 2 ^ e)
  set σ : ℝ := |C| * (n : ℝ) ^ D * (Real.exp (-(Real.log 2 * κ)) + Real.exp (-(c / 2 * κ)))
  have hJ : 1 ≤ J := by omega
  have hper : ∀ m, h0 (m + 2 ^ J) = h0 m := by
    intro m
    simp only [h0]
    have h1 : (m + 2 ^ J) % 2 ^ G = m % 2 ^ G := by
      rw [show 2 ^ J = 2 ^ G * 2 ^ e by simp only [J]; rw [← pow_add, add_comm], Nat.add_mul_mod_self_left]
    rw [h1]
    congr 1
    have : (a : ℝ) * ((m + 2 ^ J : ℕ) : ℝ) / 2 ^ e = (a : ℝ) * m / 2 ^ e + ((a * 2 ^ G : ℤ) : ℝ) := by
      push_cast
      rw [show (2 : ℝ) ^ J = 2 ^ e * 2 ^ G by simp only [J]; rw [← pow_add]]
      field_simp
    rw [this, eC_add, eC_int, mul_one]
  have hh0 : ∀ m, ‖h0 m‖ ≤ 1 := by
    intro m; simp only [h0]; rw [norm_mul, eC_norm, mul_one]; exact hh _
  have hY₀ : 1 ≤ Y₀ := Nat.one_le_two_pow
  have hσ : 0 ≤ σ := by positivity
  have hβ' : |β| * (Y₀ : ℝ) ≤ 1 := by simp only [Y₀]; push_cast; exact hβ
  have hA1 : 1 ≤ A := le_trans Nat.one_le_two_pow hA
  have hnlog : ∀ X : ℕ, X ≤ 2 ^ n → 1 ≤ X → 0 ≤ Real.log X ∧ Real.log X ≤ n := fun X h1 h2 =>
    ⟨Real.log_nonneg (by exact_mod_cast h2), log_le_of_le_two_pow h1⟩
  have hbound := hmaj n A B Y₀ J h0 β σ hA1 hAB hJ hBn hY₀ hσ hper hh0 hβ' (by
    intro X hX1 hX2
    have hXlo : 2 ^ (n - 2) ≤ X := by
      have : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
        rw [← pow_succ']; congr 1; omega
      have : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
      omega
    have hXhi : X ≤ 2 ^ n := by omega
    refine ⟨exp2000_le_of_two_pow hXlo (by omega), two_pow_le_rpow hXlo (by omega), ?_, ?_, ?_⟩
    · simp only [Y₀]; push_cast
      exact rpow_le_two_pow hXhi (by omega)
    · exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hXlo
    · obtain ⟨hl0, hln⟩ := hnlog X hXhi (le_trans Nat.one_le_two_pow hXlo)
      have hlD : Real.log X ^ D ≤ (n : ℝ) ^ D := pow_le_pow_left₀ hl0 hln D
      have h1 := rpow_neg_le hXlo (κ := κ) (by omega)
      have h2 := ratio_ge_gapY (by omega) hXlo hXhi
      have h3 : Real.exp (-(c * Real.log X / GapLetter.Xz (Real.log X))) ≤
          Real.exp (-(c / 2 * κ)) := by
        rw [Real.exp_le_exp, neg_le_neg_iff, mul_div_assoc]
        calc c / 2 * κ ≤ c / 2 * gapY n := mul_le_mul_of_nonneg_left hκ (by linarith)
          _ = c * (gapY n / 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 hc.le
      have hpos : 0 ≤ (X : ℝ) ^ (-(1 / 1000) : ℝ) +
          Real.exp (-(c * Real.log X / GapLetter.Xz (Real.log X))) := by positivity
      calc C * Real.log X ^ D * ((X : ℝ) ^ (-(1 / 1000) : ℝ) +
            Real.exp (-(c * Real.log X / GapLetter.Xz (Real.log X))))
          ≤ |C| * Real.log X ^ D * ((X : ℝ) ^ (-(1 / 1000) : ℝ) +
            Real.exp (-(c * Real.log X / GapLetter.Xz (Real.log X)))) := by
            apply mul_le_mul_of_nonneg_right _ hpos
            exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ σ := by
            simp only [σ]
            apply mul_le_mul (mul_le_mul_of_nonneg_left hlD (abs_nonneg C)) (add_le_add h1 h3)
              hpos (by positivity))
  have hsum : ∑ m ∈ Ico A B, ((sw ν m : ℝ) : ℂ) * h (m % 2 ^ G) *
      eC (((a : ℝ) / 2 ^ e + β) * m) =
      ∑ m ∈ Ico A B, ((sw ν m : ℝ) : ℂ) * h0 m * eC (β * m) := by
    refine sum_congr rfl fun m _ => ?_
    simp only [h0]
    rw [add_mul, eC_add]
    rw [show (a : ℝ) / 2 ^ e * m = (a : ℝ) * m / 2 ^ e by ring]
    ring
  rw [hsum]
  refine le_trans hbound ?_
  -- final arithmetic
  have hE1 : Real.exp (-(Real.log 2 * κ)) ≤ Real.exp (-(c₀ * κ)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  have hE2 : Real.exp (-(c / 2 * κ)) ≤ Real.exp (-(c₀ * κ)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
  have hBA' : ((B - A : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n - l) := by exact_mod_cast hBA
  have hY₀' : (Y₀ : ℝ) ≤ (2 : ℝ) ^ (n - l) * Real.exp (-(Real.log 2 * κ)) := by
    have : Real.exp (-(Real.log 2 * κ)) = ((2 : ℝ) ^ κ)⁻¹ := by
      rw [Real.exp_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    rw [this, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    simp only [Y₀]; push_cast
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hn1 : (n : ℝ) ^ D ≤ ((n : ℝ) + 1) ^ (D + 1) := by
    calc (n : ℝ) ^ D ≤ ((n : ℝ) + 1) ^ D := pow_le_pow_left₀ (by positivity) (by linarith) D
      _ ≤ ((n : ℝ) + 1) ^ (D + 1) := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)
  have hn2 : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) ^ (D + 1) := by
    have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ (D + 1) := by
      calc (n : ℝ) + 1 = ((n : ℝ) + 1) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)
    linarith
  set E := Real.exp (-(c₀ * κ))
  have hEpos : 0 < E := Real.exp_pos _
  have h2pos : (0 : ℝ) < 2 ^ (n - l) := by positivity
  calc ((B - A : ℕ) : ℝ) * σ + (Y₀ : ℝ) * ((n : ℝ) + 2)
      ≤ (2 : ℝ) ^ (n - l) * (|C| * (n : ℝ) ^ D * (E + E)) +
          ((2 : ℝ) ^ (n - l) * E) * ((n : ℝ) + 2) := by
        apply add_le_add
        · apply mul_le_mul hBA' _ hσ (by positivity)
          exact mul_le_mul_of_nonneg_left (add_le_add hE1 hE2) (by positivity)
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact le_trans hY₀' (mul_le_mul_of_nonneg_left hE1 h2pos.le)
    _ = (2 : ℝ) ^ (n - l) * E * (2 * |C| * (n : ℝ) ^ D + ((n : ℝ) + 2)) := by ring
    _ ≤ (2 : ℝ) ^ (n - l) * E * ((2 * |C| + 2) * ((n : ℝ) + 1) ^ (D + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [abs_nonneg C]
    _ = _ := by ring

/-- **Minor-arc case on a top cell** (signed: even residues vanish). -/
theorem minor_top_s {ν : ℕ → ℝ} (hν : ∀ m, |ν m| ≤ 1) (hmin : SignedMinorAPBound ν) :
    ∃ C : ℝ, ∃ D : ℕ, 0 ≤ C ∧ ∀ (N A B G : ℕ) (h : ℕ → ℂ) (θ : ℝ) (a₁ a₂ : ℤ) (v₁ v₂ X₁ : ℕ),
      2 ≤ N → N ≤ 4 * A → A ≤ B → B ≤ N → 1 ≤ G → (∀ x, ‖h x‖ ≤ 1) →
      2 ≤ v₁ → 2 ≤ X₁ → IsCoprime a₁ (v₁ : ℤ) → v₁ ≤ X₁ →
      |(2 : ℝ) ^ G * θ - a₁ / v₁| ≤ 1 / ((v₁ : ℝ) * X₁) →
      2 ≤ v₂ → IsCoprime a₂ (v₂ : ℤ) → |((2 : ℝ) ^ G) ^ 2 * θ - a₂ / v₂| ≤ 1 / (v₂ : ℝ) ^ 2 →
      ‖∑ m ∈ Ico A B, ((sw ν m : ℝ) : ℂ) * h (m % 2 ^ G) * eC (θ * m)‖ ≤
        (2 : ℝ) ^ G * (C * (Real.log N + 1) ^ D *
          (((B - A : ℕ) : ℝ) / (2 ^ G * Real.sqrt v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) +
          Real.sqrt ((B - A : ℕ) * v₁ / 2 ^ G) +
            Real.sqrt (N * v₂) + (N : ℝ) ^ (9 / 10 : ℝ)) + 4 * v₁) := by
  obtain ⟨C, D, hC⟩ := hmin
  refine ⟨|C|, D, abs_nonneg C, ?_⟩
  intro N A B G h θ a₁ a₂ v₁ v₂ X₁ hN hNA hAB hBN hG hh hv₁ hX₁ hc₁ hvX h₁ hv₂ hc₂ h₂
  set q := 2 ^ G with hqdef
  have hq : 0 < q := by positivity
  have hq2 : 2 ∣ q := by rw [hqdef]; exact dvd_pow_self 2 (by omega)
  have hqR : ((q : ℕ) : ℝ) = (2 : ℝ) ^ G := by rw [hqdef]; push_cast; rfl
  rw [sum_by_residue _ q hq]
  have hv₁R : (0 : ℝ) < v₁ := by exact_mod_cast (show 0 < v₁ by omega)
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hRHS : 0 ≤ ((B - A : ℕ) : ℝ) / (2 ^ G * Real.sqrt v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) +
          Real.sqrt ((B - A : ℕ) * v₁ / 2 ^ G) +
      Real.sqrt (N * v₂) + (N : ℝ) ^ (9 / 10 : ℝ) := by positivity
  have hres : ∀ x ∈ range q,
      ‖∑ m ∈ (Ico A B).filter (fun m => m % q = x % q),
          ((sw ν m : ℝ) : ℂ) * h (m % q) * eC (θ * m)‖ ≤
        |C| * (Real.log N + 1) ^ D *
          (((B - A : ℕ) : ℝ) / (2 ^ G * Real.sqrt v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) +
          Real.sqrt ((B - A : ℕ) * v₁ / 2 ^ G) +
            Real.sqrt (N * v₂) + (N : ℝ) ^ (9 / 10 : ℝ)) + 4 * v₁ := by
    intro x hx
    have hx' : x % q = x := Nat.mod_eq_of_lt (mem_range.1 hx)
    have hpar : ∀ m ∈ (Ico A B).filter (fun m => m % q = x % q), m % 2 = x % 2 := by
      intro m hm
      have := (mem_filter.1 hm).2
      rw [← Nat.mod_mod_of_dvd m hq2, this, Nat.mod_mod_of_dvd x hq2]
    have hR0 : 0 ≤ |C| * (Real.log N + 1) ^ D *
        (((B - A : ℕ) : ℝ) / (2 ^ G * Real.sqrt v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) +
          Real.sqrt ((B - A : ℕ) * v₁ / 2 ^ G) +
          Real.sqrt (N * v₂) + (N : ℝ) ^ (9 / 10 : ℝ)) := by positivity
    by_cases hxodd : x % 2 = 0
    · -- even residues: the signed weight vanishes
      have hz : ∑ m ∈ (Ico A B).filter (fun m => m % q = x % q),
          ((sw ν m : ℝ) : ℂ) * h (m % q) * eC (θ * m) = 0 := by
        refine sum_eq_zero fun m hm => ?_
        have : sw ν m = 0 := by unfold sw; rw [if_neg (by rw [hpar m hm]; omega)]
        rw [this]; simp
      rw [hz, norm_zero]
      have : (0 : ℝ) ≤ 4 * v₁ := by positivity
      linarith
    have hxcop : Nat.Coprime x q := by
      rw [hqdef]
      exact Nat.Coprime.pow_right G (by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega)
    have e : ∑ m ∈ (Ico A B).filter (fun m => m % q = x % q),
        ((sw ν m : ℝ) : ℂ) * h (m % q) * eC (θ * m) =
        h x * ∑ m ∈ (Ico A B).filter (fun m => m % q = x % q), ((ν m : ℝ) : ℂ) * eC (θ * m) := by
      rw [mul_sum]
      refine sum_congr rfl fun m hm => ?_
      have hmx : m % q = x := by rw [(mem_filter.1 hm).2, hx']
      rw [hmx]
      have : sw ν m = ν m := by unfold sw; rw [if_pos (by rw [hpar m hm]; omega)]
      rw [this]; ring
    have hmain := hC N A (B - A) q x θ a₁ a₂ v₁ v₂ hN hNA (by omega) hq hxcop hv₁ hc₁
      (by
        rw [hqR]; refine le_trans h₁ ?_
        apply one_div_le_one_div_of_le (by positivity)
        have : (v₁ : ℝ) ≤ X₁ := by exact_mod_cast hvX
        nlinarith)
      hv₂ hc₂ (by rw [hqR]; exact h₂)
    rw [show A + (B - A) = B by omega, hqR] at hmain
    have hCabs : C * (Real.log N + 1) ^ D ≤ |C| * (Real.log N + 1) ^ D :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    rw [e, norm_mul]
    calc ‖h x‖ * _ ≤ 1 * (|C| * (Real.log N + 1) ^ D *
          (((B - A : ℕ) : ℝ) / (2 ^ G * Real.sqrt v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) +
          Real.sqrt ((B - A : ℕ) * v₁ / 2 ^ G) +
            Real.sqrt (N * v₂) + (N : ℝ) ^ (9 / 10 : ℝ))) :=
          mul_le_mul (hh x) (le_trans hmain (mul_le_mul_of_nonneg_right hCabs hRHS))
            (norm_nonneg _) (by norm_num)
      _ ≤ _ := by have : (0 : ℝ) ≤ 4 * v₁ := by positivity
                  linarith
  calc _ ≤ ∑ x ∈ range q, ‖∑ m ∈ (Ico A B).filter (fun m => m % q = x % q),
          ((sw ν m : ℝ) : ℂ) * h (m % q) * eC (θ * m)‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ range q, (|C| * (Real.log N + 1) ^ D *
          (((B - A : ℕ) : ℝ) / (2 ^ G * Real.sqrt v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) +
          Real.sqrt ((B - A : ℕ) * v₁ / 2 ^ G) +
            Real.sqrt (N * v₂) + (N : ℝ) ^ (9 / 10 : ℝ)) + 4 * v₁) := sum_le_sum hres
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, hqR]

theorem freq_top_s {ν : ℕ → ℝ} (hν : ∀ m, |ν m| ≤ 1) (hmin : SignedMinorAPBound ν) (hbox : SignedBoxBound ν) :
    ∃ c₁ > (0 : ℝ), ∃ (K : ℝ) (D : ℕ), ∀ (n l κ G A B : ℕ) (h : ℕ → ℂ) (θ : ℝ),
      1 ≤ G → (κ : ℝ) ≤ gapY n → 1000 * (3 * G + 2 * l + κ + 2) ≤ n →
      2 ^ (n - 1) ≤ A → A ≤ B → B ≤ 2 ^ n → B - A ≤ 2 ^ (n - l) → (∀ x, ‖h x‖ ≤ 1) →
      (∀ (a : ℤ) (v : ℕ), 0 < v → v ≤ 2 ^ κ → IsCoprime a (v : ℤ) →
        |(2 : ℝ) ^ G * θ - a / v| ≤ 1 / ((v : ℝ) * ((2 ^ (n - l - G - κ) : ℕ) : ℝ)) →
        ∃ e, v = 2 ^ e) →
      (∀ (a : ℤ) (v : ℕ), 0 < v → v ≤ 2 ^ κ → IsCoprime a (v : ℤ) →
        |(2 : ℝ) ^ (2 * G) * θ - a / v| ≤ 1 / ((v : ℝ) * ((2 ^ (n - 2 * l - 2 * G - κ) : ℕ) : ℝ)) →
        ∃ e, v = 2 ^ e) →
      ‖∑ m ∈ Ico A B, ((sw ν m : ℝ) : ℂ) * h (m % 2 ^ G) * eC (θ * m)‖ ≤
        K * ((n : ℝ) + 1) ^ D * (2 : ℝ) ^ (n - l) * Real.exp (-(c₁ * κ)) := by
  obtain ⟨c₀, hc₀, Kj, Dj, hmaj⟩ := major_top_s hν hbox
  obtain ⟨Cm, Dm, hCm, hminor⟩ := minor_top_s hν hmin
  refine ⟨min c₀ (Real.log 2 / 2), lt_min hc₀ (by have := Real.log_pos (show (1:ℝ) < 2 by norm_num); linarith),
    |Kj| + 5 * Cm + 4, Dj + Dm, ?_⟩
  intro n l κ G A B h θ hG hκ hn hA hAB hBn hBA hh hdy₁ hdy₂
  set c₁ := min c₀ (Real.log 2 / 2)
  set X₁ := 2 ^ (n - l - G - κ) with hX₁
  set X₂ := 2 ^ (n - 2 * l - 2 * G - κ) with hX₂
  have hX₁2 : 2 ≤ X₁ := by
    rw [hX₁]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hX₂2 : 2 ≤ X₂ := by
    rw [hX₂]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨a₁, v₁, hv₁1, hv₁X, hc₁, happ₁⟩ := dirichlet_reduced ((2 : ℝ) ^ G * θ) X₁ (by omega)
  obtain ⟨a₂, v₂, hv₂1, hv₂X, hc₂, happ₂⟩ := dirichlet_reduced ((2 : ℝ) ^ (2 * G) * θ) X₂ (by omega)
  have hE : ∀ c' : ℝ, c₁ ≤ c' → Real.exp (-(c' * κ)) ≤ Real.exp (-(c₁ * κ)) := by
    intro c' hc'
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg _)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpowJ : ((n : ℝ) + 1) ^ Dj ≤ ((n : ℝ) + 1) ^ (Dj + Dm) := pow_le_pow_right₀ hn1 (by omega)
  have hpowM : ((n : ℝ) + 1) ^ Dm ≤ ((n : ℝ) + 1) ^ (Dj + Dm) := pow_le_pow_right₀ hn1 (by omega)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - l) := by positivity
  -- the major-case closing step
  have hmajor_close : ∀ (a : ℤ) (e : ℕ) (β : ℝ), e ≤ 2 * G + κ →
      |β| * (2 : ℝ) ^ (n - 2 * l - κ - 2) ≤ 1 → θ = (a : ℝ) / 2 ^ e + β →
      ‖∑ m ∈ Ico A B, ((sw ν m : ℝ) : ℂ) * h (m % 2 ^ G) * eC (θ * m)‖ ≤
        (|Kj| + 5 * Cm + 4) * ((n : ℝ) + 1) ^ (Dj + Dm) * (2 : ℝ) ^ (n - l) *
          Real.exp (-(c₁ * κ)) := by
    intro a e β he hβ hθ
    rw [hθ]
    refine le_trans (hmaj n l κ G A B h a e β hG hκ hn hA hAB hBn hBA hh he hβ) ?_
    have := hE c₀ (min_le_left _ _)
    have hK : Kj ≤ |Kj| + 5 * Cm + 4 := by linarith [le_abs_self Kj]
    calc Kj * ((n : ℝ) + 1) ^ Dj * (2 : ℝ) ^ (n - l) * Real.exp (-(c₀ * κ))
        ≤ |Kj| * ((n : ℝ) + 1) ^ Dj * (2 : ℝ) ^ (n - l) * Real.exp (-(c₀ * κ)) := by
          gcongr; exact le_abs_self Kj
      _ ≤ (|Kj| + 5 * Cm + 4) * ((n : ℝ) + 1) ^ (Dj + Dm) * (2 : ℝ) ^ (n - l) *
          Real.exp (-(c₁ * κ)) := by
          gcongr; linarith
  by_cases hsm₁ : v₁ ≤ 2 ^ κ
  · obtain ⟨e₁, rfl⟩ := hdy₁ a₁ v₁ (by omega) hsm₁ hc₁ (by push_cast at happ₁ ⊢; exact happ₁)
    have he₁ : e₁ ≤ κ := (Nat.pow_le_pow_iff_right (by norm_num)).1 hsm₁
    refine hmajor_close a₁ (G + e₁) (θ - (a₁ : ℝ) / 2 ^ (G + e₁)) (by omega) ?_ (by ring)
    have e1 : θ - (a₁ : ℝ) / 2 ^ (G + e₁) = ((2 : ℝ) ^ G * θ - a₁ / ((2 ^ e₁ : ℕ) : ℝ)) / 2 ^ G := by
      push_cast; rw [pow_add]; field_simp
    rw [e1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ G)]
    have hv1R : (1 : ℝ) ≤ ((2 ^ e₁ : ℕ) : ℝ) := by exact_mod_cast hv₁1
    have hb : |(2 : ℝ) ^ G * θ - a₁ / ((2 ^ e₁ : ℕ) : ℝ)| ≤ 1 / (X₁ : ℝ) := by
      refine le_trans happ₁ ?_
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [(by positivity : (0 : ℝ) < X₁)]
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    calc |(2 : ℝ) ^ G * θ - a₁ / ((2 ^ e₁ : ℕ) : ℝ)| * 2 ^ (n - 2 * l - κ - 2)
        ≤ 1 / (X₁ : ℝ) * 2 ^ (n - 2 * l - κ - 2) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ ≤ 2 ^ G := by
          rw [hX₁, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
          push_cast; rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  by_cases hsm₂ : v₂ ≤ 2 ^ κ
  · obtain ⟨e₂, rfl⟩ := hdy₂ a₂ v₂ (by omega) hsm₂ hc₂ (by push_cast at happ₂ ⊢; exact happ₂)
    have he₂ : e₂ ≤ κ := (Nat.pow_le_pow_iff_right (by norm_num)).1 hsm₂
    refine hmajor_close a₂ (2 * G + e₂) (θ - (a₂ : ℝ) / 2 ^ (2 * G + e₂)) (by omega) ?_ (by ring)
    have e1 : θ - (a₂ : ℝ) / 2 ^ (2 * G + e₂) =
        ((2 : ℝ) ^ (2 * G) * θ - a₂ / ((2 ^ e₂ : ℕ) : ℝ)) / 2 ^ (2 * G) := by
      push_cast; rw [pow_add]; field_simp
    rw [e1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (2 * G))]
    have hv1R : (1 : ℝ) ≤ ((2 ^ e₂ : ℕ) : ℝ) := by exact_mod_cast hv₂1
    have hb : |(2 : ℝ) ^ (2 * G) * θ - a₂ / ((2 ^ e₂ : ℕ) : ℝ)| ≤ 1 / (X₂ : ℝ) := by
      refine le_trans happ₂ ?_
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [(by positivity : (0 : ℝ) < X₂)]
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    calc |(2 : ℝ) ^ (2 * G) * θ - a₂ / ((2 ^ e₂ : ℕ) : ℝ)| * 2 ^ (n - 2 * l - κ - 2)
        ≤ 1 / (X₂ : ℝ) * 2 ^ (n - 2 * l - κ - 2) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ ≤ 2 ^ (2 * G) := by
          rw [hX₂, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
          push_cast; rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  -- minor case
  push Not at hsm₁ hsm₂
  have hv₁2 : 2 ≤ v₁ := lt_of_le_of_lt Nat.one_le_two_pow hsm₁
  have hv₂2 : 2 ≤ v₂ := lt_of_le_of_lt Nat.one_le_two_pow hsm₂
  have h2v : |((2 : ℝ) ^ G) ^ 2 * θ - a₂ / v₂| ≤ 1 / (v₂ : ℝ) ^ 2 := by
    rw [← pow_mul, mul_comm G 2]
    refine le_trans happ₂ ?_
    apply one_div_le_one_div_of_le (by positivity)
    have : (v₂ : ℝ) ≤ X₂ := by exact_mod_cast hv₂X
    nlinarith [(by positivity : (0 : ℝ) < v₂)]
  have hNA : 2 ^ n ≤ 4 * A := by
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hmin' := hminor (2 ^ n) A B G h θ a₁ a₂ v₁ v₂ X₁ (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)) hNA hAB hBn hG hh hv₁2 hX₁2 hc₁
    hv₁X happ₁ hv₂2 hc₂ h2v
  refine le_trans hmin' ?_
  -- bound the five terms
  set E := Real.exp (-(c₁ * κ))
  have hEpos : 0 < E := Real.exp_pos _
  have hE1 : Real.exp (-(Real.log 2 * κ)) ≤ E := hE _ (le_trans (min_le_right _ _) (by
    have := Real.log_pos (show (1:ℝ) < 2 by norm_num); linarith))
  have hE2 : Real.exp (-(Real.log 2 / 2 * κ)) ≤ E := hE _ (min_le_right _ _)
  have hlogN : Real.log ((2 ^ n : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have := log_le_of_le_two_pow (X := 2 ^ n) (n := n) le_rfl; linarith
  have hlogN0 : 0 ≤ Real.log ((2 ^ n : ℕ) : ℝ) + 1 := by
    have : 0 ≤ Real.log ((2 ^ n : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)
    linarith
  have hBAR : ((B - A : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n - l) := by exact_mod_cast hBA
  have hv₁R : (2 : ℝ) ^ κ < v₁ := by exact_mod_cast hsm₁
  have hv₁X' : (v₁ : ℝ) ≤ X₁ := by exact_mod_cast hv₁X
  have t1 : (2 : ℝ) ^ G * (((B - A : ℕ) : ℝ) / (2 ^ G * Real.sqrt v₁)) ≤ (2 : ℝ) ^ (n - l) * E := by
    rw [mul_div_assoc', mul_div_mul_left _ _ (by positivity)]
    exact le_trans (inv_sqrt_term_le (Y := B - A) hsm₁.le hBA) (mul_le_mul_of_nonneg_left hE2 h2pos.le)
  have t2 : (2 : ℝ) ^ G * (((B - A : ℕ) : ℝ) / (2 ^ G * Real.sqrt v₂)) ≤ (2 : ℝ) ^ (n - l) * E := by
    rw [mul_div_assoc', mul_div_mul_left _ _ (by positivity)]
    exact le_trans (inv_sqrt_term_le (Y := B - A) hsm₂.le hBA) (mul_le_mul_of_nonneg_left hE2 h2pos.le)
  have t3 : (2 : ℝ) ^ G * (v₁ : ℝ) ≤ (2 : ℝ) ^ (n - l) * E := by
    calc (2 : ℝ) ^ G * (v₁ : ℝ) ≤ (2 : ℝ) ^ G * (X₁ : ℝ) := mul_le_mul_of_nonneg_left hv₁X' (by positivity)
      _ = (2 : ℝ) ^ (n - l) * ((2 : ℝ) ^ κ)⁻¹ := by
          rw [hX₁, ← div_eq_mul_inv, eq_div_iff (by positivity)]; push_cast
          rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ (2 : ℝ) ^ (n - l) * E := by rw [← exp_log2_mul]; exact mul_le_mul_of_nonneg_left hE1 h2pos.le
  have hGX : (2 : ℝ) ^ G * (X₁ : ℝ) = (2 : ℝ) ^ (n - l) * ((2 : ℝ) ^ κ)⁻¹ := by
    rw [hX₁, ← div_eq_mul_inv, eq_div_iff (by positivity)]; push_cast
    rw [← pow_add, ← pow_add]; congr 1; omega
  have t3s : (2 : ℝ) ^ G * Real.sqrt ((B - A : ℕ) * v₁ / 2 ^ G) ≤ (2 : ℝ) ^ (n - l) * E := by
    have hsq : (2 : ℝ) ^ G * Real.sqrt ((B - A : ℕ) * v₁ / 2 ^ G) =
        Real.sqrt ((2 : ℝ) ^ G * (((B - A : ℕ) : ℝ) * v₁)) := by
      rw [show (2 : ℝ) ^ G * (((B - A : ℕ) : ℝ) * v₁) =
          ((2 : ℝ) ^ G) ^ 2 * (((B - A : ℕ) : ℝ) * v₁ / 2 ^ G) by field_simp]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hsq]
    have hc : (0 : ℝ) ≤ (2 : ℝ) ^ (n - l) * Real.exp (-(Real.log 2 / 2 * κ)) := by positivity
    refine le_trans (Real.sqrt_le_iff.mpr ⟨hc, ?_⟩) (mul_le_mul_of_nonneg_left hE2 h2pos.le)
    rw [mul_pow, exp_half_sq]
    calc (2 : ℝ) ^ G * (((B - A : ℕ) : ℝ) * v₁) ≤ (2 : ℝ) ^ G * ((2 : ℝ) ^ (n - l) * X₁) := by
          gcongr
      _ = (2 : ℝ) ^ (n - l) * ((2 : ℝ) ^ G * X₁) := by ring
      _ = _ := by rw [hGX]; ring
  have t4 : (2 : ℝ) ^ G * Real.sqrt (((2 ^ n : ℕ) : ℝ) * v₂) ≤ (2 : ℝ) ^ (n - l) * E :=
    le_trans (sqrt_term_le hv₂X (by omega)) (mul_le_mul_of_nonneg_left hE2 h2pos.le)
  have t5 : (2 : ℝ) ^ G * ((2 ^ n : ℕ) : ℝ) ^ (9 / 10 : ℝ) ≤ (2 : ℝ) ^ (n - l) * E :=
    le_trans (ninetenths_le (by omega)) (mul_le_mul_of_nonneg_left hE1 h2pos.le)
  have hsumT : (2 : ℝ) ^ G * (((B - A : ℕ) : ℝ) / (2 ^ G * Real.sqrt v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) +
          Real.sqrt ((B - A : ℕ) * v₁ / 2 ^ G) + Real.sqrt (((2 ^ n : ℕ) : ℝ) * v₂) + ((2 ^ n : ℕ) : ℝ) ^ (9 / 10 : ℝ)) ≤
      5 * ((2 : ℝ) ^ (n - l) * E) := by
    rw [mul_add, mul_add, mul_add, mul_add]; linarith [t3s]
  have hT0 : 0 ≤ ((B - A : ℕ) : ℝ) / (2 ^ G * Real.sqrt v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) +
          Real.sqrt ((B - A : ℕ) * v₁ / 2 ^ G) + Real.sqrt (((2 ^ n : ℕ) : ℝ) * v₂) + ((2 ^ n : ℕ) : ℝ) ^ (9 / 10 : ℝ) := by positivity
  have hlogD : (Real.log ((2 ^ n : ℕ) : ℝ) + 1) ^ Dm ≤ ((n : ℝ) + 1) ^ Dm := pow_le_pow_left₀ hlogN0 hlogN Dm
  calc (2 : ℝ) ^ G * (Cm * (Real.log ((2 ^ n : ℕ) : ℝ) + 1) ^ Dm *
        (((B - A : ℕ) : ℝ) / (2 ^ G * Real.sqrt v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) +
          Real.sqrt ((B - A : ℕ) * v₁ / 2 ^ G) +
          Real.sqrt (((2 ^ n : ℕ) : ℝ) * v₂) + ((2 ^ n : ℕ) : ℝ) ^ (9 / 10 : ℝ)) + 4 * v₁)
      = Cm * (Real.log ((2 ^ n : ℕ) : ℝ) + 1) ^ Dm * ((2 : ℝ) ^ G *
        (((B - A : ℕ) : ℝ) / (2 ^ G * Real.sqrt v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) +
          Real.sqrt ((B - A : ℕ) * v₁ / 2 ^ G) +
          Real.sqrt (((2 ^ n : ℕ) : ℝ) * v₂) + ((2 ^ n : ℕ) : ℝ) ^ (9 / 10 : ℝ))) +
        4 * ((2 : ℝ) ^ G * v₁) := by ring
    _ ≤ Cm * ((n : ℝ) + 1) ^ Dm * (5 * ((2 : ℝ) ^ (n - l) * E)) + 4 * ((2 : ℝ) ^ (n - l) * E) := by
        gcongr
    _ ≤ (|Kj| + 5 * Cm + 4) * ((n : ℝ) + 1) ^ (Dj + Dm) * (2 : ℝ) ^ (n - l) * E := by
        have hp1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (Dj + Dm) := one_le_pow₀ hn1
        have hX : 0 ≤ (2 : ℝ) ^ (n - l) * E := by positivity
        have k1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowM hCm) hX
        have k2 := mul_le_mul_of_nonneg_right hp1 hX
        have k3 : 0 ≤ |Kj| * ((n : ℝ) + 1) ^ (Dj + Dm) * ((2 : ℝ) ^ (n - l) * E) := by positivity
        have e1 : (|Kj| + 5 * Cm + 4) * ((n : ℝ) + 1) ^ (Dj + Dm) * (2 : ℝ) ^ (n - l) * E =
            |Kj| * ((n : ℝ) + 1) ^ (Dj + Dm) * ((2 : ℝ) ^ (n - l) * E) +
            5 * (Cm * ((n : ℝ) + 1) ^ (Dj + Dm) * ((2 : ℝ) ^ (n - l) * E)) +
            4 * (((n : ℝ) + 1) ^ (Dj + Dm) * ((2 : ℝ) ^ (n - l) * E)) := by ring
        rw [e1]
        nlinarith

theorem top_cell_s {ν : ℕ → ℝ} (hν : ∀ m, |ν m| ≤ 1) (hmin : SignedMinorAPBound ν) (hbox : SignedBoxBound ν) :
    ∃ c₁ > (0 : ℝ), ∃ (K : ℝ) (D : ℕ), ∀ (n l κ G A B u w : ℕ) (h : ℕ → ℂ) (p : Finset ℕ) (j : ℤ),
      1 ≤ G → (κ : ℝ) ≤ gapY n → 1000 * (3 * G + 2 * l + κ + 2) ≤ n →
      3 * κ + 2 ≤ G → 2 * G ≤ u → u ≤ n - 2 * l - κ - 1 →
      4 * κ + w ≤ (n - 2 * l - κ - 1 - u) / (w + 1) →
      2 ^ (n - 1) ≤ A → A ≤ B → B ≤ 2 ^ n → B - A ≤ 2 ^ (n - l) → (∀ x, ‖h x‖ ≤ 1) →
      p.card ≤ w → (∀ i ∈ p, G ≤ i ∧ i < n - l) →
      ‖∑ m ∈ Ico A B, ((sw ν m : ℝ) : ℂ) * h (m % 2 ^ G) * (∏ i ∈ p, sqw i m) *
          eC ((j : ℝ) / 2 ^ u * m)‖ ≤
        fmass (2 ^ (3 * κ)) ^ p.card * (K * ((n : ℝ) + 1) ^ D * (2 : ℝ) ^ (n - l) *
          Real.exp (-(c₁ * κ))) +
        ((n : ℝ) + 2) * (p.card * (19 * (2 : ℝ) ^ (n - l) * ((2 : ℝ) ^ κ)⁻¹)) := by
  obtain ⟨c₁, hc₁, K, D, hfreq⟩ := freq_top_s hν hmin hbox
  refine ⟨c₁, hc₁, K, D, ?_⟩
  intro n l κ G A B u w h p j hG hκ hn hG3 h2Gu hu hgapw hA hAB hBn hBA hh hpw hp
  set H := 2 ^ (3 * κ) with hHdef
  set g : ℕ → ℂ := fun m => ((sw ν m : ℝ) : ℂ) * h (m % 2 ^ G) with hg
  have hsplit : ∑ m ∈ Ico A B, ((sw ν m : ℝ) : ℂ) * h (m % 2 ^ G) * (∏ i ∈ p, sqw i m) *
      eC ((j : ℝ) / 2 ^ u * m) =
      ∑ m ∈ Ico A B, g m * (∏ i ∈ p, sm H i m) * eC ((j : ℝ) / 2 ^ u * m) +
      ∑ m ∈ Ico A B, g m * (∏ i ∈ p, sqw i m - ∏ i ∈ p, sm H i m) * eC ((j : ℝ) / 2 ^ u * m) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun m _ => ?_; simp only [hg]; ring
  rw [hsplit]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · -- main term: Fejér expansion and the per-frequency bound
    apply prod_sm_sum_le (by positivity) g (Ico A B) _ p
      (fun i hi => Nat.pow_le_pow_right (by norm_num) (by have := (hp i hi).1; omega))
    intro c hc
    -- the gap of `p` above `u`
    obtain ⟨gg, hug, hgw, hgap⟩ := GapLetter.exists_free_gap p w u (n - 2 * l - κ - 1) hpw hu
    set Δ := (n - 2 * l - κ - 1 - u) / (w + 1)
    have hcM : ∀ i ∈ p, |(c i : ℝ)| ≤ (H : ℝ) := by
      intro i hi; have := hc i hi; exact_mod_cast this.le
    have hΔ : ∀ v : ℕ, v ≤ 2 ^ κ → (v : ℝ) * p.card * (H : ℝ) < 2 ^ Δ := by
      intro v hv
      have h1 : (v : ℝ) ≤ 2 ^ κ := by exact_mod_cast hv
      have h2 : (p.card : ℝ) ≤ w := by exact_mod_cast hpw
      have h3 : (w : ℝ) < 2 ^ w := by exact_mod_cast Nat.lt_two_pow_self
      have h4 : (2 : ℝ) ^ (κ + 3 * κ + w) ≤ 2 ^ Δ := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_add, pow_add] at h4
      have hHR : (H : ℝ) = 2 ^ (3 * κ) := by rw [hHdef]; push_cast; rfl
      rw [hHR]
      have h5 : (v : ℝ) * p.card * 2 ^ (3 * κ) ≤ 2 ^ κ * w * 2 ^ (3 * κ) := by gcongr
      have h6 : (2 : ℝ) ^ κ * w * 2 ^ (3 * κ) < 2 ^ κ * 2 ^ (3 * κ) * 2 ^ w := by
        have hP : (0 : ℝ) < 2 ^ κ * 2 ^ (3 * κ) := by positivity
        have := mul_lt_mul_of_pos_left h3 hP
        linarith
      linarith
    have hdy : ∀ s : ℕ, s ≤ gg → ∀ (X : ℕ), 2 * (2 : ℝ) ^ (gg - s) ≤ X →
        ∀ (a : ℤ) (v : ℕ), 0 < v → v ≤ 2 ^ κ → IsCoprime a (v : ℤ) →
        |(2 : ℝ) ^ s * ((j : ℝ) / 2 ^ u + ∑ i ∈ p, (c i : ℝ) / 2 ^ (i + 1)) - a / v| ≤
          1 / ((v : ℝ) * X) → ∃ e, v = 2 ^ e := by
      intro s hs X hX a v hv hvκ hcop happ
      have hd := GapLetter.small_denominator_two_power p c (H : ℝ) (by positivity) hcM j u gg Δ s
        hug hs hgap hv hcop happ hX (hΔ v hvκ)
      have hd' : v ∣ 2 ^ (gg - s) := by exact_mod_cast hd
      obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd'
      exact ⟨e, he⟩
    have hθ := hfreq n l κ G A B h ((j : ℝ) / 2 ^ u + ∑ i ∈ p, (c i : ℝ) / 2 ^ (i + 1)) hG hκ hn hA hAB
      hBn hBA hh
      (fun a v hv hvκ hcop happ => hdy G (by omega) _ (by
        push_cast
        rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)) a v hv hvκ hcop happ)
      (fun a v hv hvκ hcop happ => hdy (2 * G) (by omega) _ (by
        push_cast
        rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)) a v hv hvκ hcop happ)
    simpa only [hg] using hθ
  · -- smoothing error
    calc _ ≤ ∑ m ∈ Ico A B, ‖g m * (∏ i ∈ p, sqw i m - ∏ i ∈ p, sm H i m) *
          eC ((j : ℝ) / 2 ^ u * m)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Ico A B, ((n : ℝ) + 2) * ∑ i ∈ p, ‖sqw i m - sm H i m‖ := by
          refine sum_le_sum fun m hm => ?_
          rw [norm_mul, eC_norm, mul_one, norm_mul]
          have hmB := (mem_Ico.1 hm).2
          have h1 : ‖g m‖ ≤ (n : ℝ) + 2 := by
            simp only [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc |sw ν m| * ‖h (m % 2 ^ G)‖ ≤ ((n : ℝ) + 2) * 1 :=
                  mul_le_mul (abs_sw_le' hν (by omega)) (hh _) (norm_nonneg _) (by positivity)
              _ = _ := mul_one _
          apply mul_le_mul h1 _ (norm_nonneg _) (by positivity)
          apply norm_prod_sub_prod_le
          · intro i _; rw [sqw_norm]
          · intro i hi
            exact sm_norm_le (by positivity) (Nat.pow_le_pow_right (by norm_num)
              (by have := (hp i hi).1; omega)) m
      _ = ((n : ℝ) + 2) * ∑ i ∈ p, ∑ m ∈ Ico A B, ‖sqw i m - sm H i m‖ := by
          rw [← mul_sum, sum_comm]
      _ ≤ ((n : ℝ) + 2) * ∑ i ∈ p, 19 * (2 : ℝ) ^ (n - l) * ((2 : ℝ) ^ κ)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine sum_le_sum fun i hi => ?_
          exact bit_error_le (by have := (hp i hi).1; omega) (hp i hi).2 hBA
      _ = _ := by rw [sum_const, nsmul_eq_mul]


end

end SignedE

#print axioms SignedE.major_interval_s
#print axioms SignedE.major_top_s
#print axioms SignedE.minor_top_s
#print axioms SignedE.freq_top_s
#print axioms SignedE.top_cell_s
