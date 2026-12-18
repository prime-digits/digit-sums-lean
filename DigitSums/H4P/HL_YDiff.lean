import Mathlib

/-!
# HL_YDiff — blueprint node T5 (the exact `y`-differencing identity `eq:y-diff`)

Paper: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3), Section 3, subsection
"The `y`-differencing expansion", lines 303–313 (identity `eq:y-diff`, line 305–310), with
`\widetilde{\mathcal V}_k` from `eq:Vk-def` (lines 293–297).

Statement (PROVED, complete proofs). Let `1 ≤ k`, let `Λ̃_j : ℤ → ℝ` (`0 ≤ j ≤ k-1`) and `f : ℤ → ℝ`
be arbitrary real functions, `P_j(m) ∈ ℤ` arbitrary with `P_0(m) = 0`, and suppose `Λ̃_0` is
supported on the `x'`-window `I = (X', 2X'] ∩ ℤ` (this is the support hypothesis stated at
lines 311–312: "`Λ̃_0` supported on `(X',2X']` (so that `F_0^{(y)}(x')` enforces both
`x' ∈ (X',2X']` and `x' + y ∈ (X',2X']` exactly)"). Then, with
`F_j^{(y)}(n) = Λ̃_j(n) Λ̃_j(n+y)` and `F_k^{(y)}(n) = f(n) f(n+y)`,
`(1/H') ∑_{m=1}^{H'} |(1/X') ∑_{x'∈(X',2X']} (∏_{j<k} Λ̃_j(x'+P_j(m))) f(x'+P_k(m))|²
   = (1/X') ∑_{|y|<X'} (1/(X'H')) ∑_{x'∈(X',2X']} ∑_{m=1}^{H'} (∏_{j<k} F_j^{(y)}(x'+P_j(m))) F_k^{(y)}(x'+P_k(m))`.

Nothing else about `Λ̃_j`, `f`, `P_j` is used: the identity is purely algebraic. `y_diff_general`
is the same identity over an arbitrary finite window `I` and any finite `y`-range `Y` containing
all differences `I - I`; `y_diff` is the paper's normalised form with `I = (X', 2X'] ∩ ℤ` and
`Y = {y ∈ ℤ : |y| < X'}` (`yWin`), for real `X' > 0` and `H' ∈ ℕ`.
-/

open Finset

namespace H4P.HL

/-- The summand `A(x,m) = (∏_{j<k} Λ̃_j(x+P_j(m))) f(x+P_k(m))` of `eq:Vk-def`. -/
def ydA (k : ℕ) (L : ℕ → ℤ → ℝ) (f : ℤ → ℝ) (P : ℕ → ℕ → ℤ) (x : ℤ) (m : ℕ) : ℝ :=
  (∏ j ∈ range k, L j (x + P j m)) * f (x + P k m)

/-- The `y`-differenced summand `(∏_{j<k} F_j^{(y)}(x+P_j(m))) F_k^{(y)}(x+P_k(m))`. -/
def ydB (k : ℕ) (L : ℕ → ℤ → ℝ) (f : ℤ → ℝ) (P : ℕ → ℕ → ℤ) (y x : ℤ) (m : ℕ) : ℝ :=
  (∏ j ∈ range k, (L j (x + P j m) * L j (x + P j m + y))) *
    (f (x + P k m) * f (x + P k m + y))

theorem ydB_eq (k : ℕ) (L : ℕ → ℤ → ℝ) (f : ℤ → ℝ) (P : ℕ → ℕ → ℤ) (y x : ℤ) (m : ℕ) :
    ydB k L f P y x m = ydA k L f P x m * ydA k L f P (x + y) m := by
  unfold ydB ydA
  have h1 : ∀ j, x + P j m + y = x + y + P j m := fun j => by ring
  simp only [h1, prod_mul_distrib]
  ring

theorem ydA_eq_zero (k : ℕ) (hk : 1 ≤ k) (L : ℕ → ℤ → ℝ) (f : ℤ → ℝ) (P : ℕ → ℕ → ℤ)
    (hP0 : ∀ m, P 0 m = 0) (I : Finset ℤ) (hL0 : ∀ n, n ∉ I → L 0 n = 0)
    (z : ℤ) (hz : z ∉ I) (m : ℕ) : ydA k L f P z m = 0 := by
  unfold ydA
  rw [prod_eq_zero (i := 0) (mem_range.2 hk) (by rw [hP0, add_zero]; exact hL0 z hz), zero_mul]

/-- Reindexing a sum over a shifted window: if `φ` vanishes off `I` and `x + Y ⊇ I`, then
`∑_{y∈Y} φ(x+y) = ∑_{z∈I} φ(z)`. -/
theorem sum_shift_window (I Y : Finset ℤ) (x : ℤ) (φ : ℤ → ℝ) (hφ : ∀ z, z ∉ I → φ z = 0)
    (hY : ∀ z ∈ I, z - x ∈ Y) : ∑ y ∈ Y, φ (x + y) = ∑ z ∈ I, φ z := by
  rw [← sum_image (s := Y) (g := fun y => x + y) (f := φ)
    (fun a _ b _ hab => by simpa using hab)]
  symm
  refine sum_subset (fun z hz => mem_image.2 ⟨z - x, hY z hz, by ring⟩) ?_
  intro z _ hz
  exact hφ z hz

/-- **`eq:y-diff`, un-normalised general form.** -/
theorem y_diff_general (k : ℕ) (hk : 1 ≤ k) (L : ℕ → ℤ → ℝ) (f : ℤ → ℝ) (P : ℕ → ℕ → ℤ)
    (hP0 : ∀ m, P 0 m = 0) (I Y : Finset ℤ) (M : Finset ℕ)
    (hL0 : ∀ n, n ∉ I → L 0 n = 0) (hY : ∀ x₁ ∈ I, ∀ x₂ ∈ I, x₂ - x₁ ∈ Y) :
    ∑ m ∈ M, (∑ x ∈ I, ydA k L f P x m) ^ 2 =
      ∑ y ∈ Y, ∑ x ∈ I, ∑ m ∈ M, ydB k L f P y x m := by
  simp only [ydB_eq]
  have h1 : ∀ m ∈ M, (∑ x ∈ I, ydA k L f P x m) ^ 2 =
      ∑ x ∈ I, ∑ y ∈ Y, ydA k L f P x m * ydA k L f P (x + y) m := by
    intro m _
    rw [sq, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [← mul_sum, sum_shift_window I Y x (fun z => ydA k L f P z m)
      (fun z hz => ydA_eq_zero k hk L f P hP0 I hL0 z hz m) (fun z hz => hY x hx z hz)]
  rw [sum_congr rfl h1, sum_comm]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]

/-- The window `(X', 2X'] ∩ ℤ`. -/
noncomputable def xWin (X' : ℝ) : Finset ℤ := Ioc ⌊X'⌋ ⌊2 * X'⌋

/-- The `y`-range `{y ∈ ℤ : |y| < X'}`. -/
noncomputable def yWin (X' : ℝ) : Finset ℤ := Ioo (-⌈X'⌉) ⌈X'⌉

theorem mem_yWin (X' : ℝ) (y : ℤ) : y ∈ yWin X' ↔ |(y : ℝ)| < X' := by
  rw [yWin, mem_Ioo, abs_lt]
  have e1 : -⌈X'⌉ < y ↔ -X' < (y : ℝ) := by
    rw [neg_lt, Int.lt_ceil]; push_cast; constructor <;> intro h <;> linarith
  rw [e1, Int.lt_ceil]

theorem xWin_sub_mem (X' : ℝ) (x₁ x₂ : ℤ) (h₁ : x₁ ∈ xWin X') (h₂ : x₂ ∈ xWin X') :
    x₂ - x₁ ∈ yWin X' := by
  rw [mem_yWin]
  simp only [xWin, mem_Ioc] at h₁ h₂
  have a1 : (⌊X'⌋ : ℝ) + 1 ≤ x₁ := by exact_mod_cast h₁.1
  have a2 : (⌊X'⌋ : ℝ) + 1 ≤ x₂ := by exact_mod_cast h₂.1
  have b1 : (x₁ : ℝ) ≤ ⌊2 * X'⌋ := by exact_mod_cast h₁.2
  have b2 : (x₂ : ℝ) ≤ ⌊2 * X'⌋ := by exact_mod_cast h₂.2
  have c1 := Int.floor_le (2 * X')
  have c2 := Int.lt_floor_add_one X'
  rw [abs_lt]; push_cast
  constructor <;> linarith

/-- **`eq:y-diff` (v3 lines 305–310), in the paper's normalisation.** For real `X' > 0`,
`H' ∈ ℕ`, `1 ≤ k`, real `Λ̃_j, f`, integer `P_j(m)` with `P_0 = 0` and `Λ̃_0` supported on
`(X', 2X']`:
`\widetilde{\mathcal V}_k = (1/X') ∑_{|y|<X'} (1/(X'H')) ∑_{x'} ∑_{m=1}^{H'} (∏_{j<k} F_j^{(y)}) F_k^{(y)}`. -/
theorem y_diff (k : ℕ) (hk : 1 ≤ k) (L : ℕ → ℤ → ℝ) (f : ℤ → ℝ) (P : ℕ → ℕ → ℤ)
    (hP0 : ∀ m, P 0 m = 0) (X' : ℝ) (H' : ℕ)
    (hL0 : ∀ n, n ∉ xWin X' → L 0 n = 0) :
    (1 / (H' : ℝ)) * ∑ m ∈ Icc 1 H',
        ((1 / X') * ∑ x ∈ xWin X', (∏ j ∈ range k, L j (x + P j m)) * f (x + P k m)) ^ 2 =
      (1 / X') * ∑ y ∈ yWin X', ((1 / (X' * H')) * ∑ x ∈ xWin X', ∑ m ∈ Icc 1 H',
        (∏ j ∈ range k, (L j (x + P j m) * L j (x + P j m + y))) *
          (f (x + P k m) * f (x + P k m + y))) := by
  have key := y_diff_general k hk L f P hP0 (xWin X') (yWin X') (Icc 1 H') hL0
    (fun x₁ h₁ x₂ h₂ => xWin_sub_mem X' x₁ x₂ h₁ h₂)
  simp only [ydA, ydB] at key
  simp only [mul_pow, ← mul_sum, ← mul_assoc] at key ⊢
  rw [key]
  ring

end H4P.HL

#print axioms H4P.HL.y_diff_general
#print axioms H4P.HL.y_diff
