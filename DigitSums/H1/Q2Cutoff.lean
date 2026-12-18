import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.IntervalFourier
import DigitSums.H1.DivisorFourier
import DigitSums.H1.TernaryLarge

/-!
# (Q2), step 2: the smooth inner sums decay off the frequency `0`

Source: `/tmp/final/P1.tex` (final text of Paper 1), proof of (Q2) in `thm:quarter`, l. 2290:
"By finite differencing we can insert a smooth cutoff to `‖T+t‖ ≤ 2X/W`, equal to one through
`X/W`, with negligible error to any power." The analytic input is the decay of
`Σ_w ψ((w+l)/W) ψ(w/W) e(αw)` in `W‖α‖`.

Main results.
* `cutoff_sum_bound`: for `F` smooth, supported in `[a, b]`, with `|F^{(k)}| ≤ B`, `W > 0` and any
  finset `S ⊇ {w : F(w/W) ≠ 0}`,
  `(4‖α‖)^k ‖Σ_{w∈S} F(w/W) e(αw)‖ ≤ ((b-a) W + k + 1) B / W^k`.
  Proof: `k`-fold finite differencing (`(e(α) - 1) Σ f(w) e(αw) = Σ (f(w-1) - f(w)) e(αw)`), the
  mean value theorem `|Δ_h^k F| ≤ h^k sup |F^{(k)}|` with `h = 1/W`, and `|e(α) - 1| ≥ 4‖α‖`.
* `q2_cutoff`: for `ψ` smooth with compact support in `[a, b]` and every `k` there is `C_k` with
  `(W‖α‖)^k ‖Σ_{w∈S} ψ((w+l)/W) ψ(w/W) e(αw)‖ ≤ C_k W` for all `W ≥ 1`, `l ∈ ℤ`, `α ∈ ℝ`, and
  finsets `S` containing every `w` with `ψ(w/W) ≠ 0`. This is the paper's `O_k(W (W‖α‖)^{-k})`.

Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators ContDiff
noncomputable section
namespace DigitSums.H1

/-- The backward difference with step `h`: `(Δ_h F)(y) = F(y - h) - F(y)`. -/
def bdiff (h : ℝ) (F : ℝ → ℝ) : ℝ → ℝ := fun y => F (y - h) - F y

namespace Q2CutoffAux

lemma bdiff_contDiff (h : ℝ) (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (bdiff h F) :=
  (hF.comp (contDiff_id.sub contDiff_const)).sub hF

lemma iterate_bdiff_contDiff (h : ℝ) (j : ℕ) (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ ((bdiff h)^[j] F) := by
  induction j generalizing F with
  | zero => simpa using hF
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (bdiff_contDiff h F hF)

lemma iteratedDeriv_contDiff (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j F) := by
  rw [iteratedDeriv_eq_iterate]; exact hF.iterate_deriv j

lemma iteratedDeriv_bdiff (h : ℝ) (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (j : ℕ) :
    iteratedDeriv j (bdiff h F) = bdiff h (iteratedDeriv j F) := by
  funext y
  have e : bdiff h F = (fun z => F (z - h)) - F := rfl
  rw [e, iteratedDeriv_sub]
  · rw [iteratedDeriv_comp_sub_const]; rfl
  · exact ((hF.comp (contDiff_id.sub contDiff_const)).of_le (by exact_mod_cast le_top)).contDiffAt
  · exact (hF.of_le (by exact_mod_cast le_top)).contDiffAt

/-- Mean value theorem: `|Δ_h G| ≤ h sup |G'|`. -/
lemma abs_bdiff_le (h : ℝ) (hh : 0 ≤ h) (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G) (B : ℝ)
    (hB : ∀ y, |deriv G y| ≤ B) (y : ℝ) : |bdiff h G y| ≤ h * B := by
  have hd : Differentiable ℝ G := hG.differentiable (by simp)
  have := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (f := G) (x := y)
    (y := y - h) (C := B) (fun x _ => hd x) (fun x _ => by simpa using hB x) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)
  unfold bdiff
  simp only [Real.norm_eq_abs] at this
  rw [show y - h - y = -h by ring, abs_neg, abs_of_nonneg hh] at this
  linarith

/-- `|Δ_h^j F| ≤ h^j sup |F^{(j)}|`. -/
lemma abs_iterate_bdiff_le (h : ℝ) (hh : 0 ≤ h) (j : ℕ) :
    ∀ (F : ℝ → ℝ), ContDiff ℝ ∞ F → ∀ B : ℝ, (∀ y, |iteratedDeriv j F y| ≤ B) →
      ∀ y, |(bdiff h)^[j] F y| ≤ h ^ j * B := by
  induction j with
  | zero => intro F _ B hB y; simpa using hB y
  | succ j ih =>
    intro F hF B hB y
    rw [Function.iterate_succ_apply]
    have hB' : ∀ z, |iteratedDeriv j (bdiff h F) z| ≤ h * B := by
      intro z
      rw [iteratedDeriv_bdiff h F hF j]
      apply abs_bdiff_le h hh _ (iteratedDeriv_contDiff F hF j)
      intro x
      rw [← iteratedDeriv_succ]; exact hB x
    have := ih (bdiff h F) (bdiff_contDiff h F hF) (h * B) hB' y
    rw [pow_succ]; linarith [this, show h ^ j * (h * B) = h ^ j * h * B by ring]

/-- Support of `Δ_h^j F`: `[a, b + j h]`. -/
lemma supp_iterate_bdiff (h : ℝ) (hh : 0 ≤ h) (j : ℕ) :
    ∀ (F : ℝ → ℝ) (a b : ℝ), (∀ y, F y ≠ 0 → a ≤ y ∧ y ≤ b) →
      ∀ y, (bdiff h)^[j] F y ≠ 0 → a ≤ y ∧ y ≤ b + j * h := by
  induction j with
  | zero => intro F a b hF y hy; simpa using hF y hy
  | succ j ih =>
    intro F a b hF y hy
    rw [Function.iterate_succ_apply] at hy
    have hD : ∀ z, bdiff h F z ≠ 0 → a ≤ z ∧ z ≤ b + h := by
      intro z hz
      unfold bdiff at hz
      by_cases h1 : F (z - h) = 0
      · have h2 : F z ≠ 0 := by intro h2; apply hz; rw [h1, h2]; ring
        have := hF z h2; constructor <;> linarith
      · have := hF (z - h) h1; constructor <;> linarith
    have := ih (bdiff h F) a (b + h) hD y hy
    push_cast; constructor <;> linarith

/-- Integers `w` with `F(w/W) ≠ 0` lie in `[⌈aW⌉, ⌊bW⌋]`. -/
lemma mem_Icc_of_supp (F : ℝ → ℝ) (a b W : ℝ) (hW : 0 < W)
    (hF : ∀ y, F y ≠ 0 → a ≤ y ∧ y ≤ b) (w : ℤ) (hw : F (w / W) ≠ 0) :
    w ∈ Finset.Icc ⌈a * W⌉ ⌊b * W⌋ := by
  have h := hF _ hw
  rw [le_div_iff₀ hW, div_le_iff₀ hW] at h
  rw [Finset.mem_Icc]
  exact ⟨Int.ceil_le.2 h.1, Int.le_floor.2 h.2⟩

/-- The sum `Σ_{w∈ℤ} F(w/W) e(αw)`. -/
def tsumF (W α : ℝ) (F : ℝ → ℝ) : ℂ := ∑' w : ℤ, (F (w / W) : ℂ) * Spec.e (α * w)

lemma summable_F (F : ℝ → ℝ) (a b W α : ℝ) (hW : 0 < W)
    (hF : ∀ y, F y ≠ 0 → a ≤ y ∧ y ≤ b) :
    Summable (fun w : ℤ => (F (w / W) : ℂ) * Spec.e (α * w)) := by
  apply summable_of_ne_finset_zero (s := Finset.Icc ⌈a * W⌉ ⌊b * W⌋)
  intro w hw
  by_cases h : F (w / W) = 0
  · rw [h]; simp
  · exact absurd (mem_Icc_of_supp F a b W hW hF w h) hw

lemma tsumF_eq_sum (F : ℝ → ℝ) (W α : ℝ) (S : Finset ℤ)
    (hS : ∀ w : ℤ, F (w / W) ≠ 0 → w ∈ S) :
    tsumF W α F = ∑ w ∈ S, (F (w / W) : ℂ) * Spec.e (α * w) := by
  unfold tsumF
  apply tsum_eq_sum
  intro w hw
  by_cases h : F (w / W) = 0
  · rw [h]; simp
  · exact absurd (hS w h) hw

/-- One summation by parts: `(e(α) - 1) Σ F(w/W) e(αw) = Σ (Δ_{1/W} F)(w/W) e(αw)`. -/
lemma sbp_one (F : ℝ → ℝ) (a b W α : ℝ) (hW : 0 < W) (hF : ∀ y, F y ≠ 0 → a ≤ y ∧ y ≤ b) :
    (Spec.e α - 1) * tsumF W α F = tsumF W α (bdiff (1 / W) F) := by
  have hs1 := summable_F F a b W α hW hF
  have hF' : ∀ y, F (y - 1 / W) ≠ 0 → a + 1 / W ≤ y ∧ y ≤ b + 1 / W := by
    intro y hy; have := hF _ hy; constructor <;> linarith
  have hs2 := summable_F (fun y => F (y - 1 / W)) (a + 1 / W) (b + 1 / W) W α hW hF'
  unfold tsumF bdiff
  simp only [Complex.ofReal_sub, sub_mul]
  rw [hs2.tsum_sub hs1, one_mul]
  congr 1
  -- the shift `w ↦ w - 1`
  set g : ℤ → ℂ := fun w => (F (w / W) : ℂ) * Spec.e (α * w) * Spec.e α with hg
  have h1 : ∑' w : ℤ, (F (w / W - 1 / W) : ℂ) * Spec.e (α * w) = ∑' w : ℤ, g (w - 1) := by
    apply tsum_congr; intro w
    rw [hg]; simp only
    have e1 : ((w - 1 : ℤ) : ℝ) / W = (w : ℝ) / W - 1 / W := by push_cast; ring
    rw [e1, mul_assoc, ← DivisorFourierAux.e_add]
    congr 2; push_cast; ring
  have h2 : ∑' w : ℤ, g (w - 1) = ∑' w : ℤ, g w := (Equiv.subRight (1 : ℤ)).tsum_eq g
  rw [h1, h2, hg, tsum_mul_right, mul_comm]

/-- `k`-fold summation by parts. -/
lemma sbp_iter (W α : ℝ) (hW : 0 < W) (k : ℕ) :
    ∀ (F : ℝ → ℝ) (a b : ℝ), (∀ y, F y ≠ 0 → a ≤ y ∧ y ≤ b) →
      (Spec.e α - 1) ^ k * tsumF W α F = tsumF W α ((bdiff (1 / W))^[k] F) := by
  induction k with
  | zero => intro F a b _; simp
  | succ k ih =>
    intro F a b hF
    have hD : ∀ z, bdiff (1 / W) F z ≠ 0 → a ≤ z ∧ z ≤ b + 1 / W := by
      have := supp_iterate_bdiff (1 / W) (by positivity) 1 F a b hF
      simpa using this
    rw [pow_succ, mul_assoc, sbp_one F a b W α hW hF, ih _ a (b + 1 / W) hD,
      Function.iterate_succ_apply]

/-- The trivial bound for `tsumF`. -/
lemma norm_tsumF_le (G : ℝ → ℝ) (a b W α B : ℝ) (hW : 0 < W) (hab : a ≤ b)
    (hG : ∀ y, G y ≠ 0 → a ≤ y ∧ y ≤ b) (hB : ∀ y, |G y| ≤ B) :
    ‖tsumF W α G‖ ≤ ((b - a) * W + 1) * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [tsumF_eq_sum G W α (Finset.Icc ⌈a * W⌉ ⌊b * W⌋) (mem_Icc_of_supp G a b W hW hG)]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ w ∈ Finset.Icc ⌈a * W⌉ ⌊b * W⌋, ‖(G (w / W) : ℂ) * Spec.e (α * w)‖ ≤ B := by
    intro w _
    rw [norm_mul, TernaryLargeAux.norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hB _
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
  apply mul_le_mul_of_nonneg_right _ hB0
  have h1 : (⌊b * W⌋ : ℝ) ≤ b * W := Int.floor_le _
  have h2 : a * W ≤ (⌈a * W⌉ : ℝ) := Int.le_ceil _
  have h3 : (0 : ℝ) ≤ (b - a) * W := mul_nonneg (by linarith) hW.le
  rcases le_or_gt 0 (⌊b * W⌋ + 1 - ⌈a * W⌉) with h | h
  · have : (((⌊b * W⌋ + 1 - ⌈a * W⌉).toNat : ℤ) : ℝ) = ((⌊b * W⌋ + 1 - ⌈a * W⌉ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg h]
    rw [show (((⌊b * W⌋ + 1 - ⌈a * W⌉).toNat : ℕ) : ℝ) =
      (((⌊b * W⌋ + 1 - ⌈a * W⌉).toNat : ℤ) : ℝ) by norm_cast, this]
    push_cast; nlinarith
  · rw [Int.toNat_of_nonpos h.le]; simp; nlinarith

end Q2CutoffAux

open Q2CutoffAux in
/-- **Decay of smooth sums by finite differencing** (`/tmp/final/P1.tex` l. 2290).
For `F` smooth, supported in `[a, b]`, with `|F^{(k)}| ≤ B`, `W > 0`, every `α` and every finset
`S` containing the integers `w` with `F(w/W) ≠ 0`:
`(4‖α‖)^k ‖Σ_{w∈S} F(w/W) e(αw)‖ ≤ ((b - a) W + k + 1) B / W^k`.

Rigor: proved in Lean (standard axioms). -/
theorem cutoff_sum_bound (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (a b : ℝ) (hab : a ≤ b)
    (hsupp : ∀ y, F y ≠ 0 → a ≤ y ∧ y ≤ b) (k : ℕ) (B : ℝ)
    (hB : ∀ y, |iteratedDeriv k F y| ≤ B) (W : ℝ) (hW : 0 < W) (α : ℝ) (S : Finset ℤ)
    (hS : ∀ w : ℤ, F (w / W) ≠ 0 → w ∈ S) :
    (4 * Spec.dnint α) ^ k * ‖∑ w ∈ S, (F (w / W) : ℂ) * Spec.e (α * w)‖
      ≤ ((b - a) * W + k + 1) * (B / W ^ k) := by
  rw [← tsumF_eq_sum F W α S hS]
  have hh : (0 : ℝ) ≤ 1 / W := by positivity
  have h4 : 0 ≤ 4 * Spec.dnint α := mul_nonneg (by norm_num) (abs_nonneg _)
  have hsupk := supp_iterate_bdiff (1 / W) hh k F a b hsupp
  have hbdk := abs_iterate_bdiff_le (1 / W) hh k F hF B hB
  have hn := norm_tsumF_le ((bdiff (1 / W))^[k] F) a (b + k * (1 / W)) W α ((1 / W) ^ k * B) hW
    (by have : 0 ≤ (k : ℝ) * (1 / W) := by positivity
        linarith) hsupk hbdk
  calc (4 * Spec.dnint α) ^ k * ‖tsumF W α F‖ ≤ ‖Spec.e α - 1‖ ^ k * ‖tsumF W α F‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact pow_le_pow_left₀ h4 (IntervalFourierAux.norm_e_sub_one α) k
    _ = ‖tsumF W α ((bdiff (1 / W))^[k] F)‖ := by
        rw [← norm_pow, ← norm_mul, sbp_iter W α hW k F a b hsupp]
    _ ≤ ((b + k * (1 / W) - a) * W + 1) * ((1 / W) ^ k * B) := hn
    _ = ((b - a) * W + k + 1) * (B / W ^ k) := by
        rw [one_div_pow]; field_simp; ring

/-- **(Q2), the cutoff** (`/tmp/final/P1.tex` l. 2290: "By finite differencing we can insert a
smooth cutoff … with negligible error to any power").
For `ψ` smooth with support in `[a, b]` and every `k` there is `C_k ≥ 0` such that for all
`W ≥ 1`, `l ∈ ℤ`, `α ∈ ℝ` and finsets `S` containing every `w` with `ψ(w/W) ≠ 0`,
`(W‖α‖)^k ‖Σ_{w∈S} ψ((w+l)/W) ψ(w/W) e(αw)‖ ≤ C_k W`,
i.e. the inner sum is `O_k(W (W‖α‖)^{-k})`, uniformly in the shift `l`.

Rigor: proved in Lean (standard axioms). -/
theorem q2_cutoff (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (a b : ℝ) (hab : a ≤ b)
    (hsupp : ∀ y, ψ y ≠ 0 → a ≤ y ∧ y ≤ b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : ℝ, 1 ≤ W → ∀ (l : ℤ) (α : ℝ) (S : Finset ℤ),
      (∀ w : ℤ, ψ (w / W) ≠ 0 → w ∈ S) →
      (W * Spec.dnint α) ^ k *
        ‖∑ w ∈ S, ((ψ (((w + l : ℤ) : ℝ) / W) * ψ ((w : ℝ) / W) : ℝ) : ℂ) * Spec.e (α * w)‖
        ≤ C * W := by
  -- bounds for the derivatives of `ψ`
  have hcs : HasCompactSupport ψ := by
    apply HasCompactSupport.intro (isCompact_Icc (a := a) (b := b))
    intro x hx
    by_contra h
    exact hx (Set.mem_Icc.2 (hsupp x h))
  have hbd : ∀ i : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i ψ x‖ ≤ C := fun i =>
    (hψ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hcs.iteratedFDeriv i)
  choose Mψ hMψ using hbd
  have hM0 : ∀ i, 0 ≤ Mψ i := fun i => (norm_nonneg _).trans (hMψ i 0)
  set Bk : ℝ := ∑ i ∈ range (k + 1), (k.choose i : ℝ) * Mψ i * Mψ (k - i) with hBk
  have hBk0 : 0 ≤ Bk := Finset.sum_nonneg (fun i _ => by
    have := hM0 i; have := hM0 (k - i); positivity)
  refine ⟨((b - a) + k + 1) * Bk / 4 ^ k, by
    have : 0 ≤ b - a := by linarith
    positivity, ?_⟩
  intro W hW l α S hS
  have hW0 : 0 < W := by linarith
  set c : ℝ := (l : ℝ) / W
  set F : ℝ → ℝ := fun y => ψ (y + c) * ψ y with hF
  have hFc : ContDiff ℝ ∞ F := (hψ.comp (contDiff_id.add contDiff_const)).mul hψ
  have hFs : ∀ y, F y ≠ 0 → a ≤ y ∧ y ≤ b := by
    intro y hy
    exact hsupp y (fun h => hy (by simp [hF, h]))
  have hFB : ∀ y, |iteratedDeriv k F y| ≤ Bk := by
    intro y
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞)
      (f := fun y => ψ (y + c)) (g := ψ) (hψ.comp (contDiff_id.add contDiff_const)) hψ y
      (n := k) (by exact_mod_cast le_top)
    refine hmul.trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [iteratedFDeriv_comp_add_right]
    have h1 := hMψ i (y + c)
    have h2 := hMψ (k - i) y
    have h3 : (0 : ℝ) ≤ (k.choose i : ℝ) := Nat.cast_nonneg _
    have := mul_le_mul h1 h2 (norm_nonneg _) (hM0 i)
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ (y + c)‖ * ‖iteratedFDeriv ℝ (k - i) ψ y‖
        = (k.choose i : ℝ) * (‖iteratedFDeriv ℝ i ψ (y + c)‖ * ‖iteratedFDeriv ℝ (k - i) ψ y‖) := by
          ring
      _ ≤ (k.choose i : ℝ) * (Mψ i * Mψ (k - i)) := mul_le_mul_of_nonneg_left this h3
      _ = (k.choose i : ℝ) * Mψ i * Mψ (k - i) := by ring
  have hSF : ∀ w : ℤ, F (w / W) ≠ 0 → w ∈ S := by
    intro w hw
    exact hS w (fun h => hw (by simp [hF, h]))
  have key := cutoff_sum_bound F hFc a b hab hFs k Bk hFB W hW0 α S hSF
  have hsum : ∑ w ∈ S, ((ψ (((w + l : ℤ) : ℝ) / W) * ψ ((w : ℝ) / W) : ℝ) : ℂ) * Spec.e (α * w)
      = ∑ w ∈ S, (F (w / W) : ℂ) * Spec.e (α * w) := by
    apply Finset.sum_congr rfl; intro w _
    simp only [hF, c]
    congr 4
    push_cast; ring
  rw [hsum]
  have hpow : (W * Spec.dnint α) ^ k = (W / 4) ^ k * (4 * Spec.dnint α) ^ k := by
    rw [← mul_pow]; congr 1; ring
  rw [hpow, mul_assoc]
  calc (W / 4) ^ k * ((4 * Spec.dnint α) ^ k * ‖∑ w ∈ S, (F (w / W) : ℂ) * Spec.e (α * w)‖)
      ≤ (W / 4) ^ k * (((b - a) * W + k + 1) * (Bk / W ^ k)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = ((b - a) * W + k + 1) * Bk / 4 ^ k := by
        rw [div_pow]; field_simp
    _ ≤ ((b - a) * W + (k + 1) * W) * Bk / 4 ^ k := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hBk0
        have : (k + 1 : ℝ) ≤ (k + 1) * W := by
          have : (0 : ℝ) ≤ k + 1 := by positivity
          nlinarith
        linarith
    _ = ((b - a) + k + 1) * Bk / 4 ^ k * W := by ring

end DigitSums.H1
