import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.RedMB4
import DigitSums.H1.RedMDivSum

/-!
# B-8 of `prop:both`: one averaged Cauchy inequality (B2) and the mean pair count `≺ A²/L`

Source: Paper 1 v3.0 (`inputs-final-papers/v3.0/Paper1-v3.0.tex`, md5 ecfb7621…), proof of
`prop:both`, ll. 2164–2179 ("One averaged Cauchy inequality"):

> Cauchy in `y`, inserting a smooth nonnegative majorant before opening the square, gives
> `|D|² ≪ A Σ*_{x,x'} |Σ*_y ψ(y/A) K(x',y) \overline{K(x,y)}|`. Write `z = q₁(X_{x'} − X_x)` with
> centered lift, so `|z| ≪ W` on the support. The mean number of available ordered pairs is
> `≺ A²/L`. Indeed for fixed `x, x', p` write `d = (x' − x, q₁)`. The expression
> `u b_{q₁}(x̄' − x̄)` modulo `q₁` lies in an interval of length `O(W)` around zero with
> probability `≺ (W + d)/Q` by marginal domination. The sum of `d` on nonzero differences is
> `≺ A²` by divisor summation, and the diagonal adds `O(A)` pairs, absorbed since `L ≤ A`.
> Apply Cauchy jointly over moduli, shifts and pairs, enlarging `x, x'` smoothly only in the
> nonnegative square. This gives
> `(E|D|/(A²/L))⁴ ≺ (L³/A⁴) E Σ*_{x,x'} ψ(x/A)ψ(x'/A) |Σ*_y ψ(y/A) K(x',y)\overline{K(x,y)}|²`
> (B2). The expectations need not be probability measures since their mass is bounded. Smooth
> majorants on the two sides may differ. All offsets, including zero, remain.

## What is proved here

Interface with B-7 (`RedMB7.lean`, in progress in parallel): the abstract part is stated for any
index type, so B-7's `bilinD X c' d' K` (over `ℕ`) is `b8D X X c' d' K`; B-7's `kerK` at
`t = X_x + Y_y` equals `b8K` with `s = l/B`, `a = αl` (it is `1`-periodic in `t`, so the
reduction of `X_x` mod `1` in `b8xVal` is harmless, but a bridge lemma `ℕ ↔ ℤ` is still needed
to feed B-7's output into `b8_averaged_cauchy`).

* `b8_cauchy_y`: the first display (Cauchy in `y` with a majorant), for one sample, with the
  constant `|Y|` (the text's `A`).
* `b8_averaged_abstract`: (B2) for an abstract kernel, before the pair count:
  `(E|D|)⁴ ≤ (mass E)² · A₁² · (E #available pairs) · E Σ_{x,x'} ψψ |T(x,x')|²`,
  where a pair `(x, x')` is "available" whenever some `y` has `K(x,y) ≠ 0 ≠ K(x',y)`.
* `b8K`, `b8xVal`: the kernel `K(x,y) = Σ_{k∈ℤ} V((l/B)(X_x+Y_y+k)) e(αl(x−y)(X_x+Y_y+k))` of
  l. 2160 and `X_x = (u b_{q₁} x̄ mod q₁)/q₁` of l. 2154, exactly in the paper's form
  (B-7's output); `b8_avail_of_K`: if `V` vanishes off `[−c, c]`, then on the support
  `u b_{q₁}(x̄' − x̄) ≡ t (mod q₁)` with `|t| ≤ 2c q₁/(l/B)` (the text's `|z| ≪ W`).
* `b8_card_window`, `b8_pair_count`: for every `x, x'`, at most `2R + (x' − x, q)` residues `b`
  put `b(x̄' − x̄)` in the window `[−R, R]` (the text's `(W + d)`, here exact); summed over the
  pairs of `X ⊆ [a₀, a₀ + H]` (units mod `q`) and divided by `q`:
  `2R|X|²/q + 2|X|Hτ(q)/q + |X|(2H/q + 1)`, using `RedMDivSum.pair_gcd_sum`.
* `b8_averaged_cauchy` (**main**): the combination, with the marginal domination of l. 2150
  (node B-6, not proved here) as an explicit hypothesis `hmd`.
* `b8_B2` (**main, normalized form**): under `|X|, |Y| ≤ 2A`, `H ≤ A`, `R L ≤ κ q`, `L ≤ q`,
  `L ≤ A`, `τ(q) ≤ T`, class masses `Σ m ≤ M_m`:
  `(E|D|/(A²/L))⁴ ≤ 4 (mass E)² · C_md · M_m · (8κ + 4T + 6) · (L³/A⁴) · E Σ ψψ|T|²`.
  The loss `≺` of (B2) is explicit: `(mass)² · C_md · M_m · (8κ + 4T + 6)`, with `T` a bound
  for the divisor function `τ(q₁)` and `C_md` the marginal-domination constant.

## Remarks on the text

* "the diagonal adds `O(A)` pairs": the pairs with `x ≡ x' (mod q₁)` (not only `x = x'`) must be
  counted with probability `1`; when `A > q₁` (allowed for `a ≤ θ + ε₀`) there are `≍ A²/Q` of
  them, still `≤ A²/L` since `L ≤ Q`. The bound `|X|(2H/q + 1)` covers both.
* The text needs `Q ≥ L` (i.e. `W ≫ 1`, l. 2146) for the term `Σ d/Q ≺ A²/Q ≤ A²/L`; it is a
  hypothesis (`L ≤ q`) here.
* Marginal domination (l. 2150) is used for a function of `u b_{q₁}` (equivalently of `u`,
  `b_{q₁}` being a unit); it is the hypothesis `hmd`, per class (fixed `p`, i.e. fixed `q₁`),
  with class mass `m`.

Rigor: proved in Lean (standard axioms); the marginal domination (B-6) is a hypothesis.
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.RedM

/-- `D = Σ_{x∈X} Σ_{y∈Y} c'_x d'_y K(x, y)`. -/
def b8D {κ : Type*} (X Y : Finset κ) (c' d' : κ → ℂ) (K : κ → κ → ℂ) : ℂ :=
  ∑ x ∈ X, ∑ y ∈ Y, c' x * d' y * K x y

/-- `T(x, x') = Σ_{y∈Y'} ψ(y) K(x', y) \overline{K(x, y)}`. -/
def b8T {κ : Type*} (Y' : Finset κ) (ψ : κ → ℝ) (K : κ → κ → ℂ) (x x' : κ) : ℂ :=
  ∑ y ∈ Y', (ψ y : ℂ) * K x' y * conj (K x y)

/-- **Cauchy in `y` with a majorant, one sample** (`prop:both`, l. 2166):
`|D|² ≤ |Y| Σ_{x,x'∈X} |Σ_{y∈Y'} ψ(y) K(x',y) \overline{K(x,y)}|` for one-bounded `c', d'`,
`ψ ≥ 0` on `Y' ⊇ Y`, `ψ ≥ 1` on `Y`. Rigor: proved in Lean (standard axioms). -/
theorem b8_cauchy_y {κ : Type*} (X Y Y' : Finset κ) (hY : Y ⊆ Y') (ψ : κ → ℝ) (hψ0 : ∀ y ∈ Y', 0 ≤ ψ y)
    (hψ1 : ∀ y ∈ Y, 1 ≤ ψ y) (c' d' : κ → ℂ) (hc : ∀ x, ‖c' x‖ ≤ 1) (hd : ∀ y, ‖d' y‖ ≤ 1)
    (K : κ → κ → ℂ) :
    ‖b8D X Y c' d' K‖ ^ 2 ≤ (Y.card : ℝ) * ∑ x ∈ X, ∑ x' ∈ X, ‖b8T Y' ψ K x x'‖ := by
  classical
  set F : κ → ℂ := fun y => ∑ x ∈ X, c' x * K x y with hF
  have hD : b8D X Y c' d' K = ∑ y ∈ Y, d' y * F y := by
    unfold b8D
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hF, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h1 : ‖b8D X Y c' d' K‖ ≤ ∑ y ∈ Y, ‖F y‖ := by
    rw [hD]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hd y)
  have h2 : (∑ y ∈ Y, ‖F y‖) ^ 2 ≤ (Y.card : ℝ) * ∑ y ∈ Y, ‖F y‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : ∑ y ∈ Y, ‖F y‖ ^ 2 ≤ ∑ y ∈ Y', ψ y * ‖F y‖ ^ 2 := by
    calc ∑ y ∈ Y, ‖F y‖ ^ 2 ≤ ∑ y ∈ Y, ψ y * ‖F y‖ ^ 2 :=
          Finset.sum_le_sum fun y hy => le_mul_of_one_le_left (sq_nonneg _) (hψ1 y hy)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hY fun y hy _ =>
          mul_nonneg (hψ0 y hy) (sq_nonneg _)
  have hexp : ((∑ y ∈ Y', ψ y * ‖F y‖ ^ 2 : ℝ) : ℂ)
      = ∑ x ∈ X, ∑ x' ∈ X, conj (c' x) * c' x' * b8T Y' ψ K x x' := by
    push_cast
    have hsq : ∀ y, ((‖F y‖ : ℂ)) ^ 2 = F y * conj (F y) := fun y => (Complex.mul_conj' _).symm
    simp_rw [hsq]
    simp only [hF, b8T, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have h4 : ∑ y ∈ Y', ψ y * ‖F y‖ ^ 2 ≤ ∑ x ∈ X, ∑ x' ∈ X, ‖b8T Y' ψ K x x'‖ := by
    have h0 : 0 ≤ ∑ y ∈ Y', ψ y * ‖F y‖ ^ 2 :=
      Finset.sum_nonneg fun y hy => mul_nonneg (hψ0 y hy) (sq_nonneg _)
    have := congrArg (fun z : ℂ => ‖z‖) hexp
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] at this
    rw [this]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x' _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    calc ‖c' x‖ * ‖c' x'‖ * ‖b8T Y' ψ K x x'‖ ≤ 1 * 1 * ‖b8T Y' ψ K x x'‖ := by
          gcongr
          · exact hc x
          · exact hc x'
      _ = _ := by ring
  have hS0 : 0 ≤ ∑ y ∈ Y, ‖F y‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  calc ‖b8D X Y c' d' K‖ ^ 2 ≤ (∑ y ∈ Y, ‖F y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (Y.card : ℝ) * ∑ y ∈ Y, ‖F y‖ ^ 2 := h2
    _ ≤ (Y.card : ℝ) * ∑ y ∈ Y', ψ y * ‖F y‖ ^ 2 := by gcongr
    _ ≤ _ := by gcongr


/-- Weighted Cauchy–Schwarz: `(Σ a b)² ≤ (Σ a)(Σ a b²)` for `a ≥ 0`. -/
lemma b8_weighted_cs {ν : Type*} (s : Finset ν) (a b : ν → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, a i * b i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (a i))
    (fun i => Real.sqrt (a i) * b i)
  have e1 : ∀ i ∈ s, Real.sqrt (a i) * (Real.sqrt (a i) * b i) = a i * b i := by
    intro i hi; rw [← mul_assoc, Real.mul_self_sqrt (ha i hi)]
  have e2 : ∀ i ∈ s, Real.sqrt (a i) ^ 2 = a i := fun i hi => Real.sq_sqrt (ha i hi)
  have e3 : ∀ i ∈ s, (Real.sqrt (a i) * b i) ^ 2 = a i * b i ^ 2 := by
    intro i hi; rw [mul_pow, Real.sq_sqrt (ha i hi)]
  rwa [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h

/-- Off the available pairs the correlation `T(x, x')` vanishes. -/
lemma b8T_eq_zero {κ : Type*} (Y' : Finset κ) (ψ : κ → ℝ) (K : κ → κ → ℂ) (x x' : κ) (P : Prop)
    (hsupp : ∀ y ∈ Y', K x y ≠ 0 → K x' y ≠ 0 → P) (hP : ¬ P) : b8T Y' ψ K x x' = 0 := by
  unfold b8T
  refine Finset.sum_eq_zero fun y hy => ?_
  by_cases h1 : K x y = 0
  · simp [h1]
  by_cases h2 : K x' y = 0
  · simp [h2]
  exact absurd (hsupp y hy h1 h2) hP

open Classical in
/-- **Abstract (B2)** (`prop:both`, ll. 2166–2177): Cauchy in `y` for each sample, then Cauchy
jointly over the samples and the available pairs, then smooth enlargement of `x, x'` in the
nonnegative square. Any index type `κ` (so `b8D X X` is B-7's `bilinD X` when `κ = ℕ`); `avail`
is any relation containing the pairs `(x, x')` with `K(x,y) ≠ 0 ≠ K(x',y)` for some `y ∈ Y'`.
Rigor: proved in Lean (standard axioms). -/
theorem b8_averaged_abstract {ι κ : Type*} (Ω : Finset ι) (w : ι → ℝ) (hw : ∀ ω ∈ Ω, 0 ≤ w ω)
    (X Xp Y Y' : ι → Finset κ) (hXp : ∀ ω ∈ Ω, X ω ⊆ Xp ω) (hY : ∀ ω ∈ Ω, Y ω ⊆ Y' ω)
    (ψx ψy : κ → ℝ) (hψx0 : ∀ ω ∈ Ω, ∀ x ∈ Xp ω, 0 ≤ ψx x) (hψx1 : ∀ ω ∈ Ω, ∀ x ∈ X ω, 1 ≤ ψx x)
    (hψy0 : ∀ ω ∈ Ω, ∀ y ∈ Y' ω, 0 ≤ ψy y) (hψy1 : ∀ ω ∈ Ω, ∀ y ∈ Y ω, 1 ≤ ψy y)
    (c' d' : ι → κ → ℂ) (hc : ∀ ω x, ‖c' ω x‖ ≤ 1) (hd : ∀ ω y, ‖d' ω y‖ ≤ 1)
    (K : ι → κ → κ → ℂ) (avail : ι → κ → κ → Prop)
    (hsupp : ∀ ω ∈ Ω, ∀ x x', ∀ y ∈ Y' ω, K ω x y ≠ 0 → K ω x' y ≠ 0 → avail ω x x')
    (A1 : ℝ) (hYc : ∀ ω ∈ Ω, ((Y ω).card : ℝ) ≤ A1) :
    (∑ ω ∈ Ω, w ω * ‖b8D (X ω) (Y ω) (c' ω) (d' ω) (K ω)‖) ^ 4
      ≤ (∑ ω ∈ Ω, w ω) ^ 2 * A1 ^ 2
        * (∑ ω ∈ Ω, w ω * (((X ω ×ˢ X ω).filter (fun p => avail ω p.1 p.2)).card : ℝ))
        * ∑ ω ∈ Ω, w ω * ∑ x ∈ Xp ω, ∑ x' ∈ Xp ω,
            ψx x * ψx x' * ‖b8T (Y' ω) ψy (K ω) x x'‖ ^ 2 := by
  set Pr : ι → Finset (κ × κ) := fun ω => (X ω ×ˢ X ω).filter (fun p => avail ω p.1 p.2)
    with hPr
  set Tn : ι → κ × κ → ℝ := fun ω p => ‖b8T (Y' ω) ψy (K ω) p.1 p.2‖ with hTn
  set Dn : ι → ℝ := fun ω => ‖b8D (X ω) (Y ω) (c' ω) (d' ω) (K ω)‖ with hDn
  set S : ℝ := ∑ ω ∈ Ω, w ω * ∑ x ∈ Xp ω, ∑ x' ∈ Xp ω,
      ψx x * ψx x' * ‖b8T (Y' ω) ψy (K ω) x x'‖ ^ 2 with hS
  -- Step 1: Cauchy in `y` for each sample, restricted to available pairs.
  have step1 : ∀ ω ∈ Ω, Dn ω ^ 2 ≤ A1 * ∑ p ∈ Pr ω, Tn ω p := by
    intro ω hω
    have h := b8_cauchy_y (X ω) (Y ω) (Y' ω) (hY ω hω) ψy (hψy0 ω hω) (hψy1 ω hω) (c' ω) (d' ω)
      (hc ω) (hd ω) (K ω)
    have hres : ∑ x ∈ X ω, ∑ x' ∈ X ω, ‖b8T (Y' ω) ψy (K ω) x x'‖ = ∑ p ∈ Pr ω, Tn ω p := by
      rw [← Finset.sum_product' (f := fun x x' => ‖b8T (Y' ω) ψy (K ω) x x'‖), hPr, hTn]
      simp only
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hp
      · rfl
      · rw [b8T_eq_zero (Y' ω) ψy (K ω) p.1 p.2 _ (hsupp ω hω p.1 p.2) hp, norm_zero]
    rw [hres] at h
    have hT0 : 0 ≤ ∑ p ∈ Pr ω, Tn ω p := Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact h.trans (mul_le_mul_of_nonneg_right (hYc ω hω) hT0)
  -- Step 2: Cauchy over the samples for `E|D|`.
  have step2 : (∑ ω ∈ Ω, w ω * Dn ω) ^ 2 ≤ (∑ ω ∈ Ω, w ω) * ∑ ω ∈ Ω, w ω * Dn ω ^ 2 :=
    b8_weighted_cs Ω w Dn hw
  -- Step 3: joint Cauchy over samples and available pairs.
  have step3 : (∑ ω ∈ Ω, w ω * ∑ p ∈ Pr ω, Tn ω p) ^ 2
      ≤ (∑ ω ∈ Ω, w ω * ((Pr ω).card : ℝ)) * ∑ ω ∈ Ω, w ω * ∑ p ∈ Pr ω, Tn ω p ^ 2 := by
    have h := b8_weighted_cs (Ω.sigma Pr) (fun i => w i.1) (fun i => Tn i.1 i.2)
      (fun i hi => hw i.1 (Finset.mem_sigma.1 hi).1)
    simp only [Finset.sum_sigma, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
    convert h using 3
    ring
  -- Step 4: enlarge to all `x, x'` with the majorant, in the nonnegative square.
  have step4 : ∀ ω ∈ Ω, ∑ p ∈ Pr ω, Tn ω p ^ 2
      ≤ ∑ x ∈ Xp ω, ∑ x' ∈ Xp ω, ψx x * ψx x' * ‖b8T (Y' ω) ψy (K ω) x x'‖ ^ 2 := by
    intro ω hω
    rw [← Finset.sum_product' (f := fun x x' => ψx x * ψx x' * ‖b8T (Y' ω) ψy (K ω) x x'‖ ^ 2)]
    have hsub : Pr ω ⊆ Xp ω ×ˢ Xp ω := by
      intro p hp
      rw [hPr, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_product.2 ⟨hXp ω hω hp.1.1, hXp ω hω hp.1.2⟩
    calc ∑ p ∈ Pr ω, Tn ω p ^ 2
        ≤ ∑ p ∈ Pr ω, ψx p.1 * ψx p.2 * ‖b8T (Y' ω) ψy (K ω) p.1 p.2‖ ^ 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [hPr, Finset.mem_filter, Finset.mem_product] at hp
          have h1 := hψx1 ω hω p.1 hp.1.1
          have h2 := hψx1 ω hω p.2 hp.1.2
          have : (1 : ℝ) ≤ ψx p.1 * ψx p.2 := by nlinarith
          exact le_mul_of_one_le_left (sq_nonneg _) this
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
          rw [Finset.mem_product] at hp
          exact mul_nonneg (mul_nonneg (hψx0 ω hω _ hp.1) (hψx0 ω hω _ hp.2)) (sq_nonneg _)
  have step4' : ∑ ω ∈ Ω, w ω * ∑ p ∈ Pr ω, Tn ω p ^ 2 ≤ S :=
    Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (step4 ω hω) (hw ω hω)
  -- Assemble.
  have hM0 : 0 ≤ ∑ ω ∈ Ω, w ω := Finset.sum_nonneg hw
  have hP0 : 0 ≤ ∑ ω ∈ Ω, w ω * ((Pr ω).card : ℝ) :=
    Finset.sum_nonneg fun ω hω => mul_nonneg (hw ω hω) (Nat.cast_nonneg _)
  have hE1 : ∑ ω ∈ Ω, w ω * Dn ω ^ 2 ≤ A1 * ∑ ω ∈ Ω, w ω * ∑ p ∈ Pr ω, Tn ω p := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun ω hω => by
      have := mul_le_mul_of_nonneg_left (step1 ω hω) (hw ω hω)
      linarith
  have hE10 : 0 ≤ ∑ ω ∈ Ω, w ω * Dn ω ^ 2 :=
    Finset.sum_nonneg fun ω hω => mul_nonneg (hw ω hω) (sq_nonneg _)
  have hDsq0 : 0 ≤ (∑ ω ∈ Ω, w ω * Dn ω) ^ 2 := sq_nonneg _
  calc (∑ ω ∈ Ω, w ω * Dn ω) ^ 4 = ((∑ ω ∈ Ω, w ω * Dn ω) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ ω ∈ Ω, w ω) * (A1 * ∑ ω ∈ Ω, w ω * ∑ p ∈ Pr ω, Tn ω p)) ^ 2 := by
        refine pow_le_pow_left₀ hDsq0 (step2.trans ?_) 2
        exact mul_le_mul_of_nonneg_left hE1 hM0
    _ = (∑ ω ∈ Ω, w ω) ^ 2 * A1 ^ 2 * (∑ ω ∈ Ω, w ω * ∑ p ∈ Pr ω, Tn ω p) ^ 2 := by ring
    _ ≤ (∑ ω ∈ Ω, w ω) ^ 2 * A1 ^ 2 * ((∑ ω ∈ Ω, w ω * ((Pr ω).card : ℝ))
          * ∑ ω ∈ Ω, w ω * ∑ p ∈ Pr ω, Tn ω p ^ 2) := by
        gcongr
    _ ≤ (∑ ω ∈ Ω, w ω) ^ 2 * A1 ^ 2 * ((∑ ω ∈ Ω, w ω * ((Pr ω).card : ℝ)) * S) := by
        gcongr
    _ = _ := by ring


open Classical in
/-- `#{b mod q : b D ≡ t (q) for some integer |t| ≤ R} ≤ 2R + (D, q)`. -/
lemma b8_card_window (q : ℕ) [NeZero q] (D : ZMod q) (R : ℝ) (hR : 0 ≤ R) :
    ((univ.filter (fun b : ZMod q => ∃ t : ℤ, |(t : ℝ)| ≤ R ∧ (t : ZMod q) = b * D)).card : ℝ)
      ≤ 2 * R + Nat.gcd D.val q := by
  classical
  set d := Nat.gcd D.val q with hd
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_right _ hq
  have : NeZero d := ⟨hd0.ne'⟩
  set M := ⌊R⌋₊ with hM
  set T := (Icc (-(M : ℤ)) M).filter (fun t : ℤ => (t : ZMod d) = 0) with hT
  have hsub : univ.filter (fun b : ZMod q => ∃ t : ℤ, |(t : ℝ)| ≤ R ∧ (t : ZMod q) = b * D)
      ⊆ T.biUnion (fun t => univ.filter (fun b : ZMod q => b * D = (t : ZMod q))) := by
    intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    obtain ⟨t, ht, htb⟩ := hb
    rw [mem_biUnion]
    refine ⟨t, ?_, by simp [htb]⟩
    rw [hT, mem_filter, mem_Icc]
    have habs : t.natAbs ≤ M := by
      rw [hM]
      apply Nat.le_floor
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact ht
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hdq : d ∣ q := Nat.gcd_dvd_right _ _
    have := congrArg (ZMod.castHom hdq (ZMod d)) htb
    rw [map_intCast, map_mul] at this
    rw [this]
    have hD : ZMod.castHom hdq (ZMod d) D = 0 := by
      rw [← ZMod.natCast_zmod_val D, map_natCast, ZMod.natCast_eq_zero_iff]
      exact Nat.gcd_dvd_left _ _
    rw [hD, mul_zero]
  have hcard : (univ.filter (fun b : ZMod q => ∃ t : ℤ, |(t : ℝ)| ≤ R ∧
      (t : ZMod q) = b * D)).card ≤ T.card * d := by
    refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
    calc ∑ t ∈ T, (univ.filter (fun b : ZMod q => b * D = (t : ZMod q))).card
        ≤ ∑ _t ∈ T, d := sum_le_sum fun t _ => card_solutions_le D _
      _ = T.card * d := by rw [sum_const, smul_eq_mul]
  have hT' : T.card ≤ (2 * M) / d + 1 := card_int_class_le (q := d) M 0
  have hnat : T.card * d ≤ 2 * M + d :=
    calc T.card * d ≤ ((2 * M) / d + 1) * d := Nat.mul_le_mul_right _ hT'
      _ = (2 * M) / d * d + d := by ring
      _ ≤ 2 * M + d := by have := Nat.div_mul_le_self (2 * M) d; omega
  have hMR : (M : ℝ) ≤ R := Nat.floor_le hR
  calc _ ≤ ((T.card * d : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ ((2 * M + d : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = 2 * (M : ℝ) + d := by push_cast; ring
    _ ≤ 2 * R + d := by linarith

/-- Elements of `X ⊆ [a₀, a₀ + H]` in the class of `x` modulo `q`: at most `2H/q + 1`. -/
lemma b8_card_class (q : ℕ) [NeZero q] (X : Finset ℤ) (a0 : ℤ) (H : ℕ)
    (hX : ∀ x ∈ X, a0 ≤ x ∧ x ≤ a0 + H) (x : ℤ) (hx : x ∈ X) :
    (X.filter (fun x' : ℤ => (x : ZMod q) = (x' : ZMod q))).card ≤ (2 * H) / q + 1 := by
  classical
  refine le_trans ?_ (card_int_class_le (q := q) H 0)
  apply card_le_card_of_injOn (fun x' => x' - x)
  · intro x' hx'
    simp only [coe_filter, Set.mem_ofPred_eq] at hx'
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
    have h1 := hX x hx
    have h2 := hX x' hx'.1
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    push_cast; rw [hx'.2, sub_self]
  · intro a _ b _ h
    simpa using h


open Classical in
/-- **Count of available pairs, summed over all residues `b` mod `q`.** -/
theorem b8_pair_count (q : ℕ) [NeZero q] (X : Finset ℤ) (a0 : ℤ) (H : ℕ)
    (hX : ∀ x ∈ X, a0 ≤ x ∧ x ≤ a0 + H) (hU : ∀ x ∈ X, IsUnit (x : ZMod q)) (R : ℝ)
    (hR : 0 ≤ R) :
    ∑ b : ZMod q, ((((X ×ˢ X).filter (fun p : ℤ × ℤ => ∃ t : ℤ, |(t : ℝ)| ≤ R ∧
        (t : ZMod q) = b * ((p.2 : ZMod q)⁻¹ - (p.1 : ZMod q)⁻¹))).card : ℕ) : ℝ)
      ≤ 2 * R * X.card ^ 2 + 2 * X.card * H * q.divisors.card + X.card * (2 * H + q) := by
  set g : ℤ → ℤ → ℝ := fun x x' =>
    (Nat.gcd ((x' : ZMod q)⁻¹ - (x : ZMod q)⁻¹).val q : ℝ) with hg
  have hswap : ∑ b : ZMod q, ((((X ×ˢ X).filter (fun p : ℤ × ℤ => ∃ t : ℤ, |(t : ℝ)| ≤ R ∧
        (t : ZMod q) = b * ((p.2 : ZMod q)⁻¹ - (p.1 : ZMod q)⁻¹))).card : ℕ) : ℝ)
      = ∑ p ∈ X ×ˢ X, (((univ.filter (fun b : ZMod q => ∃ t : ℤ, |(t : ℝ)| ≤ R ∧
        (t : ZMod q) = b * ((p.2 : ZMod q)⁻¹ - (p.1 : ZMod q)⁻¹))).card : ℕ) : ℝ) := by
    simp only [card_filter]
    push_cast
    rw [Finset.sum_comm]
  rw [hswap]
  have hper : ∀ p ∈ X ×ˢ X, (((univ.filter (fun b : ZMod q => ∃ t : ℤ, |(t : ℝ)| ≤ R ∧
        (t : ZMod q) = b * ((p.2 : ZMod q)⁻¹ - (p.1 : ZMod q)⁻¹))).card : ℕ) : ℝ)
      ≤ 2 * R + g p.1 p.2 := fun p _ => b8_card_window q _ R hR
  refine (sum_le_sum hper).trans ?_
  rw [sum_add_distrib, sum_const, card_product, nsmul_eq_mul]
  rw [sum_product (f := fun p : ℤ × ℤ => g p.1 p.2)]
  -- split diagonal classes and the rest
  have hsplit : ∀ x ∈ X, ∀ x' ∈ X, g x x' =
      (if (x : ZMod q) = x' then (q : ℝ) else 0)
        + (if (x : ZMod q) = x' then (0 : ℝ) else (Nat.gcd ((x : ZMod q) - x').val q : ℝ)) := by
    intro x hx x' hx'
    by_cases he : (x : ZMod q) = x'
    · simp [hg, he]
    · simp only [he, ↓reduceIte, zero_add, hg]
      rw [gcd_inv_sub _ _ (hU x hx) (hU x' hx')]
  have hdiag : ∑ x ∈ X, ∑ x' ∈ X, (if (x : ZMod q) = x' then (q : ℝ) else 0)
      ≤ X.card * (2 * H + q) := by
    have h1 : ∀ x ∈ X, ∑ x' ∈ X, (if (x : ZMod q) = x' then (q : ℝ) else 0) ≤ 2 * H + q := by
      intro x hx
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hc := b8_card_class q X a0 H hX x hx
      have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
      have hnat : (X.filter (fun x' : ℤ => (x : ZMod q) = (x' : ZMod q))).card * q
          ≤ 2 * H + q :=
        calc _ ≤ ((2 * H) / q + 1) * q := Nat.mul_le_mul_right _ hc
          _ = (2 * H) / q * q + q := by ring
          _ ≤ 2 * H + q := by have := Nat.div_mul_le_self (2 * H) q; omega
      have : (((X.filter (fun x' : ℤ => (x : ZMod q) = (x' : ZMod q))).card * q : ℕ) : ℝ)
          ≤ ((2 * H + q : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at this
      linarith
    calc _ ≤ ∑ _x ∈ X, ((2 * H + q : ℝ)) := sum_le_sum h1
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hoff := pair_gcd_sum q X a0 H hX
  have hall : ∑ x ∈ X, ∑ x' ∈ X, g x x'
      = ∑ x ∈ X, ∑ x' ∈ X, (if (x : ZMod q) = x' then (q : ℝ) else 0)
        + ∑ x ∈ X, ∑ x' ∈ X,
          (if (x : ZMod q) = x' then (0 : ℝ) else (Nat.gcd ((x : ZMod q) - x').val q : ℝ)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x' hx' => hsplit x hx x' hx'
  rw [hall]
  push_cast
  nlinarith [hdiag, hoff]


/-! ### The kernel `K(x, y)` of l. 2160 and the availability of pairs -/

/-- `X_x = (b x̄ mod q)/q ∈ [0, 1)` (l. 2154), with `b = u b_{q₁}` an integer. -/
def b8xVal (q : ℕ) (b x : ℤ) : ℝ := ((((b : ZMod q) * (x : ZMod q)⁻¹).val : ℕ) : ℝ) / q

/-- The kernel of l. 2160:
`K(x, y) = Σ_{k∈ℤ} V(s (X_x + Y_y + k)) e(a (x − y)(X_x + Y_y + k))`, with `s = l/B`,
`a = α l`, `Xx = X_x`, `Yy = Y_y`. -/
def b8K (V : ℝ → ℝ) (s a Xx Yy : ℝ) (x y : ℤ) : ℂ :=
  ∑' k : ℤ, (V (s * (Xx + Yy + k)) : ℂ) * Spec.e (a * ((x : ℝ) - y) * (Xx + Yy + k))

/-- Support of the kernel: if `V = 0` off `[−c, c]` and `K(x, y) ≠ 0`, then
`|X_x + Y_y + k| ≤ c/s` for some integer `k`. -/
lemma b8K_support (V : ℝ → ℝ) (c s : ℝ) (hs : 0 < s) (hV : ∀ r, c < |r| → V r = 0)
    (a Xx Yy : ℝ) (x y : ℤ) (h : b8K V s a Xx Yy x y ≠ 0) :
    ∃ k : ℤ, |Xx + Yy + k| ≤ c / s := by
  by_contra hne
  push Not at hne
  apply h
  unfold b8K
  have : ∀ k : ℤ, (V (s * (Xx + Yy + k)) : ℂ) * Spec.e (a * ((x : ℝ) - y) * (Xx + Yy + k)) = 0 := by
    intro k
    have hk := hne k
    have hr : c < |s * (Xx + Yy + k)| := by
      rw [abs_mul, abs_of_pos hs]
      rw [div_lt_iff₀ hs] at hk
      linarith
    rw [hV _ hr]; simp
  simp only [this, tsum_zero]

/-- **Available pairs** (l. 2170, "`|z| ≪ W` on the support"): if `K(x, y) ≠ 0` and
`K(x', y) ≠ 0` for one `y`, then `b(x̄' − x̄) ≡ t (mod q)` with `|t| ≤ 2cq/s`.
Rigor: proved in Lean (standard axioms). -/
theorem b8_avail_of_K (q : ℕ) [NeZero q] (V : ℝ → ℝ) (c s : ℝ) (hs : 0 < s)
    (hV : ∀ r, c < |r| → V r = 0) (a : ℝ) (b : ℤ) (Yy : ℝ) (x x' y : ℤ)
    (h1 : b8K V s a (b8xVal q b x) Yy x y ≠ 0) (h2 : b8K V s a (b8xVal q b x') Yy x' y ≠ 0) :
    ∃ t : ℤ, |(t : ℝ)| ≤ 2 * c * q / s ∧
      (t : ZMod q) = (b : ZMod q) * ((x' : ZMod q)⁻¹ - (x : ZMod q)⁻¹) := by
  obtain ⟨k, hk⟩ := b8K_support V c s hs hV a _ Yy x y h1
  obtain ⟨k', hk'⟩ := b8K_support V c s hs hV a _ Yy x' y h2
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set v := (((b : ZMod q) * (x : ZMod q)⁻¹).val : ℤ) with hv
  set v' := (((b : ZMod q) * (x' : ZMod q)⁻¹).val : ℤ) with hv'
  refine ⟨v' - v + q * (k' - k), ?_, ?_⟩
  · have e : ((v' - v + q * (k' - k) : ℤ) : ℝ)
        = q * ((b8xVal q b x' + Yy + k') - (b8xVal q b x + Yy + k)) := by
      simp only [b8xVal, hv, hv']
      push_cast
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos hq]
    have : |(b8xVal q b x' + Yy + k') - (b8xVal q b x + Yy + k)| ≤ 2 * (c / s) :=
      (abs_sub _ _).trans (by linarith)
    calc (q : ℝ) * |(b8xVal q b x' + Yy + k') - (b8xVal q b x + Yy + k)|
        ≤ q * (2 * (c / s)) := mul_le_mul_of_nonneg_left this hq.le
      _ = 2 * c * q / s := by ring
  · push_cast
    simp only [hv, hv', ZMod.natCast_val, ZMod.intCast_cast, ZMod.cast_id', id,
      ZMod.natCast_self, zero_mul, add_zero]
    ring

/-! ### The main theorems -/

open Classical in
/-- **B-8, (B2) with the mean pair count** (`prop:both`, ll. 2164–2179).

Samples `ω ∈ Ω` (moduli, shifts, retained `p, v`) carry weights `w ω ≥ 0` (the expectation `E`;
not necessarily a probability measure). Each sample has a class `cls ω ∈ Γ` (fixed `p`, i.e.
fixed `q₁ = q (cls ω)`), a multiplier `β ω` (the text's `u b_{q₁}`), short-variable sets
`X (cls ω)` (units mod `q₁` in `[a₀, a₀ + H]`) and `Y ω`, one-bounded weights `c' ω`, `d' ω`, and
the kernel `K_ω(x, y) = b8K V (s ω) (a ω) (X_x) (Y_y) x y` of l. 2160 (B-7's output),
`X_x = b8xVal q₁ (β ω) x`, with `V = 0` off `[−c_V, c_V]`, `s ω = l/B > 0` and
`2 c_V q₁/s ω ≤ R (cls ω)` (the window `|z| ≤ R ≍ W`). Marginal domination (l. 2150, node B-6)
is the hypothesis `hmd`: for each class, `E` restricted to the class of any nonnegative function
of `β mod q₁` is at most `C_md · m(class)` times its uniform average over all residues.

Conclusion: `(E|D|)⁴ ≤ (mass E)² · A₁² · (C_md Σ_γ m_γ E_γ) · E Σ_{x,x'∈X'} ψψ |T(x,x')|²` with
`E_γ = (2R|X|² + 2|X| H τ(q) + |X|(2H + q))/q` the uniform mean pair count.
Rigor: proved in Lean (standard axioms); marginal domination is a hypothesis. -/
theorem b8_averaged_cauchy {ι γ : Type*} (Ω : Finset ι) (w : ι → ℝ) (hw : ∀ ω ∈ Ω, 0 ≤ w ω)
    (Γ : Finset γ) (cls : ι → γ) (hcls : ∀ ω ∈ Ω, cls ω ∈ Γ)
    (q : γ → ℕ) (hq : ∀ g, 0 < q g) (β : ι → ℤ)
    (Cmd : ℝ) (hCmd : 0 ≤ Cmd) (m : γ → ℝ) (hm : ∀ g ∈ Γ, 0 ≤ m g)
    (hmd : ∀ g ∈ Γ, ∀ [NeZero (q g)], ∀ F : ZMod (q g) → ℝ, (∀ b, 0 ≤ F b) →
      ∑ ω ∈ Ω.filter (fun ω => cls ω = g), w ω * F (β ω : ZMod (q g))
        ≤ Cmd * m g / q g * ∑ b : ZMod (q g), F b)
    (X Xp : γ → Finset ℤ) (a0 : γ → ℤ) (H : ℕ)
    (hXint : ∀ g, ∀ x ∈ X g, a0 g ≤ x ∧ x ≤ a0 g + H)
    (hXunit : ∀ g, ∀ x ∈ X g, IsUnit (x : ZMod (q g))) (hXp : ∀ g, X g ⊆ Xp g)
    (ψx : ℤ → ℝ) (hψx0 : ∀ g, ∀ x ∈ Xp g, 0 ≤ ψx x) (hψx1 : ∀ g, ∀ x ∈ X g, 1 ≤ ψx x)
    (Y Y' : ι → Finset ℤ) (hY : ∀ ω ∈ Ω, Y ω ⊆ Y' ω)
    (ψy : ℤ → ℝ) (hψy0 : ∀ ω ∈ Ω, ∀ y ∈ Y' ω, 0 ≤ ψy y) (hψy1 : ∀ ω ∈ Ω, ∀ y ∈ Y ω, 1 ≤ ψy y)
    (A1 : ℝ) (hYc : ∀ ω ∈ Ω, ((Y ω).card : ℝ) ≤ A1)
    (c' d' : ι → ℤ → ℂ) (hc : ∀ ω x, ‖c' ω x‖ ≤ 1) (hd : ∀ ω y, ‖d' ω y‖ ≤ 1)
    (V : ℝ → ℝ) (cV : ℝ) (hV : ∀ r, cV < |r| → V r = 0)
    (s a : ι → ℝ) (hs : ∀ ω ∈ Ω, 0 < s ω) (Yv : ι → ℤ → ℝ)
    (R : γ → ℝ) (hR0 : ∀ g, 0 ≤ R g) (hRs : ∀ ω ∈ Ω, 2 * cV * q (cls ω) / s ω ≤ R (cls ω)) :
    (∑ ω ∈ Ω, w ω * ‖b8D (X (cls ω)) (Y ω) (c' ω) (d' ω)
        (fun x y => b8K V (s ω) (a ω) (b8xVal (q (cls ω)) (β ω) x) (Yv ω y) x y)‖) ^ 4
      ≤ (∑ ω ∈ Ω, w ω) ^ 2 * A1 ^ 2
        * (Cmd * ∑ g ∈ Γ, m g * ((2 * R g * (X g).card ^ 2
            + 2 * (X g).card * H * (q g).divisors.card + (X g).card * (2 * H + q g)) / q g))
        * ∑ ω ∈ Ω, w ω * ∑ x ∈ Xp (cls ω), ∑ x' ∈ Xp (cls ω), ψx x * ψx x' *
            ‖b8T (Y' ω) ψy (fun x y => b8K V (s ω) (a ω) (b8xVal (q (cls ω)) (β ω) x)
              (Yv ω y) x y) x x'‖ ^ 2 := by
  set K : ι → ℤ → ℤ → ℂ := fun ω x y =>
    b8K V (s ω) (a ω) (b8xVal (q (cls ω)) (β ω) x) (Yv ω y) x y with hK
  set avail : ι → ℤ → ℤ → Prop := fun ω x x' => ∃ t : ℤ, |(t : ℝ)| ≤ R (cls ω) ∧
    (t : ZMod (q (cls ω))) = (β ω : ZMod (q (cls ω))) *
      ((x' : ZMod (q (cls ω)))⁻¹ - (x : ZMod (q (cls ω)))⁻¹) with havail
  have hsupp : ∀ ω ∈ Ω, ∀ x x', ∀ y ∈ Y' ω, K ω x y ≠ 0 → K ω x' y ≠ 0 → avail ω x x' := by
    intro ω hω x x' y _ h1 h2
    have : NeZero (q (cls ω)) := ⟨(hq _).ne'⟩
    obtain ⟨t, ht, hte⟩ := b8_avail_of_K (q (cls ω)) V cV (s ω) (hs ω hω) hV (a ω) (β ω)
      (Yv ω y) x x' y h1 h2
    exact ⟨t, ht.trans (hRs ω hω), hte⟩
  have habs := b8_averaged_abstract Ω w hw (fun ω => X (cls ω)) (fun ω => Xp (cls ω)) Y Y'
    (fun ω _ => hXp (cls ω)) hY ψx ψy (fun ω _ => hψx0 (cls ω)) (fun ω _ => hψx1 (cls ω))
    hψy0 hψy1 c' d' hc hd K avail hsupp A1 hYc
  -- the mean pair count
  have hP : ∑ ω ∈ Ω, w ω * ((((X (cls ω)) ×ˢ (X (cls ω))).filter
        (fun p => avail ω p.1 p.2)).card : ℝ)
      ≤ Cmd * ∑ g ∈ Γ, m g * ((2 * R g * (X g).card ^ 2
            + 2 * (X g).card * H * (q g).divisors.card + (X g).card * (2 * H + q g)) / q g) := by
    rw [← Finset.sum_fiberwise_of_maps_to hcls, Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg => ?_
    have : NeZero (q g) := ⟨(hq g).ne'⟩
    set F : ZMod (q g) → ℝ := fun b => ((((X g ×ˢ X g).filter (fun p : ℤ × ℤ =>
      ∃ t : ℤ, |(t : ℝ)| ≤ R g ∧
        (t : ZMod (q g)) = b * ((p.2 : ZMod (q g))⁻¹ - (p.1 : ZMod (q g))⁻¹))).card : ℕ) : ℝ)
      with hF
    have hrw : ∑ ω ∈ Ω.filter (fun ω => cls ω = g), w ω * ((((X (cls ω)) ×ˢ (X (cls ω))).filter
        (fun p => avail ω p.1 p.2)).card : ℝ)
        = ∑ ω ∈ Ω.filter (fun ω => cls ω = g), w ω * F (β ω : ZMod (q g)) := by
      refine Finset.sum_congr rfl fun ω hω => ?_
      have hc : cls ω = g := (Finset.mem_filter.1 hω).2
      simp only [hF, havail]
      congr 3
      rw [hc]
    rw [hrw]
    refine (hmd g hg F fun b => Nat.cast_nonneg _).trans ?_
    have hcount := b8_pair_count (q g) (X g) (a0 g) H (hXint g) (hXunit g) (R g) (hR0 g)
    have hqpos : (0 : ℝ) < q g := by exact_mod_cast hq g
    have hcoef : 0 ≤ Cmd * m g / q g := div_nonneg (mul_nonneg hCmd (hm g hg)) hqpos.le
    calc Cmd * m g / q g * ∑ b : ZMod (q g), F b
        ≤ Cmd * m g / q g * (2 * R g * (X g).card ^ 2
            + 2 * (X g).card * H * (q g).divisors.card + (X g).card * (2 * H + q g)) :=
          mul_le_mul_of_nonneg_left hcount hcoef
      _ = _ := by ring
  have hS0 : 0 ≤ ∑ ω ∈ Ω, w ω * ∑ x ∈ Xp (cls ω), ∑ x' ∈ Xp (cls ω), ψx x * ψx x' *
      ‖b8T (Y' ω) ψy (K ω) x x'‖ ^ 2 := by
    refine Finset.sum_nonneg fun ω hω => mul_nonneg (hw ω hω) ?_
    exact Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun x' hx' =>
      mul_nonneg (mul_nonneg (hψx0 _ x hx) (hψx0 _ x' hx')) (sq_nonneg _)
  refine habs.trans ?_
  gcongr

open Classical in
/-- **B-8 in the normalized form (B2)** (`prop:both`, ll. 2164–2179):
`(E|D|/(A²/L))⁴ ≤ Π · (L³/A⁴) · E Σ_{x,x'} ψ(x)ψ(x') |Σ_y ψ(y) K(x',y)\overline{K(x,y)}|²`
with the explicit loss `Π = 4 (mass E)² · C_md · M_m · (8κ + 4T + 6)`, under
`|X| ≤ 2A`, `|Y| ≤ 2A`, `H ≤ A`, `R L ≤ κ q₁`, `L ≤ q₁`, `L ≤ A`, `τ(q₁) ≤ T` and
`Σ_γ m_γ ≤ M_m`. In the paper `C_md, T ≺ 1` (marginal domination and the divisor bound),
`κ ≪ 1` (`R ≍ W = Q/L`) and the mass of `E` is bounded, so `Π ≺ 1`: this is (B2).
Rigor: proved in Lean (standard axioms); marginal domination (B-6) is the hypothesis `hmd`. -/
theorem b8_B2 {ι γ : Type*} (Ω : Finset ι) (w : ι → ℝ) (hw : ∀ ω ∈ Ω, 0 ≤ w ω)
    (Γ : Finset γ) (cls : ι → γ) (hcls : ∀ ω ∈ Ω, cls ω ∈ Γ)
    (q : γ → ℕ) (hq : ∀ g, 0 < q g) (β : ι → ℤ)
    (Cmd : ℝ) (hCmd : 0 ≤ Cmd) (m : γ → ℝ) (hm : ∀ g ∈ Γ, 0 ≤ m g)
    (hmd : ∀ g ∈ Γ, ∀ [NeZero (q g)], ∀ F : ZMod (q g) → ℝ, (∀ b, 0 ≤ F b) →
      ∑ ω ∈ Ω.filter (fun ω => cls ω = g), w ω * F (β ω : ZMod (q g))
        ≤ Cmd * m g / q g * ∑ b : ZMod (q g), F b)
    (X Xp : γ → Finset ℤ) (a0 : γ → ℤ) (H : ℕ)
    (hXint : ∀ g, ∀ x ∈ X g, a0 g ≤ x ∧ x ≤ a0 g + H)
    (hXunit : ∀ g, ∀ x ∈ X g, IsUnit (x : ZMod (q g))) (hXp : ∀ g, X g ⊆ Xp g)
    (ψx : ℤ → ℝ) (hψx0 : ∀ g, ∀ x ∈ Xp g, 0 ≤ ψx x) (hψx1 : ∀ g, ∀ x ∈ X g, 1 ≤ ψx x)
    (Y Y' : ι → Finset ℤ) (hY : ∀ ω ∈ Ω, Y ω ⊆ Y' ω)
    (ψy : ℤ → ℝ) (hψy0 : ∀ ω ∈ Ω, ∀ y ∈ Y' ω, 0 ≤ ψy y) (hψy1 : ∀ ω ∈ Ω, ∀ y ∈ Y ω, 1 ≤ ψy y)
    (c' d' : ι → ℤ → ℂ) (hc : ∀ ω x, ‖c' ω x‖ ≤ 1) (hd : ∀ ω y, ‖d' ω y‖ ≤ 1)
    (V : ℝ → ℝ) (cV : ℝ) (hV : ∀ r, cV < |r| → V r = 0)
    (s a : ι → ℝ) (hs : ∀ ω ∈ Ω, 0 < s ω) (Yv : ι → ℤ → ℝ)
    (R : γ → ℝ) (hR0 : ∀ g, 0 ≤ R g) (hRs : ∀ ω ∈ Ω, 2 * cV * q (cls ω) / s ω ≤ R (cls ω))
    (A L κ T Mm : ℝ) (hA : 0 < A) (hL : 0 < L) (hLA : L ≤ A) (hκ : 0 ≤ κ)
    (hXc : ∀ g ∈ Γ, ((X g).card : ℝ) ≤ 2 * A) (hYc : ∀ ω ∈ Ω, ((Y ω).card : ℝ) ≤ 2 * A)
    (hH : (H : ℝ) ≤ A) (hLq : ∀ g ∈ Γ, L ≤ q g) (hRL : ∀ g ∈ Γ, R g * L ≤ κ * q g)
    (hT0 : 0 ≤ T) (hT : ∀ g ∈ Γ, ((q g).divisors.card : ℝ) ≤ T) (hMm : ∑ g ∈ Γ, m g ≤ Mm) :
    ((∑ ω ∈ Ω, w ω * ‖b8D (X (cls ω)) (Y ω) (c' ω) (d' ω)
        (fun x y => b8K V (s ω) (a ω) (b8xVal (q (cls ω)) (β ω) x) (Yv ω y) x y)‖)
        / (A ^ 2 / L)) ^ 4
      ≤ 4 * (∑ ω ∈ Ω, w ω) ^ 2 * Cmd * Mm * (8 * κ + 4 * T + 6) * (L ^ 3 / A ^ 4)
        * ∑ ω ∈ Ω, w ω * ∑ x ∈ Xp (cls ω), ∑ x' ∈ Xp (cls ω), ψx x * ψx x' *
            ‖b8T (Y' ω) ψy (fun x y => b8K V (s ω) (a ω) (b8xVal (q (cls ω)) (β ω) x)
              (Yv ω y) x y) x x'‖ ^ 2 := by
  have h := b8_averaged_cauchy Ω w hw Γ cls hcls q hq β Cmd hCmd m hm hmd X Xp a0 H hXint hXunit
    hXp ψx hψx0 hψx1 Y Y' hY ψy hψy0 hψy1 (2 * A) hYc c' d' hc hd V cV hV s a hs Yv R hR0 hRs
  set S := ∑ ω ∈ Ω, w ω * ∑ x ∈ Xp (cls ω), ∑ x' ∈ Xp (cls ω), ψx x * ψx x' *
            ‖b8T (Y' ω) ψy (fun x y => b8K V (s ω) (a ω) (b8xVal (q (cls ω)) (β ω) x)
              (Yv ω y) x y) x x'‖ ^ 2 with hS
  set E := ∑ ω ∈ Ω, w ω * ‖b8D (X (cls ω)) (Y ω) (c' ω) (d' ω)
        (fun x y => b8K V (s ω) (a ω) (b8xVal (q (cls ω)) (β ω) x) (Yv ω y) x y)‖ with hE
  set M := ∑ ω ∈ Ω, w ω with hM
  have hS0 : 0 ≤ S := by
    refine Finset.sum_nonneg fun ω hω => mul_nonneg (hw ω hω) ?_
    exact Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun x' hx' =>
      mul_nonneg (mul_nonneg (hψx0 _ x hx) (hψx0 _ x' hx')) (sq_nonneg _)
  -- the per-class mean pair count is `≤ (8κ + 4T + 6) A²/L`
  have hclass : ∀ g ∈ Γ, (2 * R g * (X g).card ^ 2
      + 2 * (X g).card * H * (q g).divisors.card + (X g).card * (2 * H + q g)) / q g
        ≤ (8 * κ + 4 * T + 6) * (A ^ 2 / L) := by
    intro g hg
    have hqpos : (0 : ℝ) < q g := by exact_mod_cast hq g
    have hX0 : (0 : ℝ) ≤ (X g).card := Nat.cast_nonneg _
    have hX2 := hXc g hg
    have hτ := hT g hg
    have hτ0 : (0 : ℝ) ≤ (q g).divisors.card := Nat.cast_nonneg _
    have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
    have hLq' := hLq g hg
    have hRL' := hRL g hg
    have hR0' := hR0 g
    rw [div_le_iff₀ hqpos, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hL]
    have t1 : 2 * R g * (X g).card ^ 2 * L ≤ 8 * κ * A ^ 2 * q g := by
      have : (X g).card ^ 2 ≤ (2 * A) ^ 2 := pow_le_pow_left₀ hX0 hX2 2
      calc 2 * R g * (X g).card ^ 2 * L = 2 * (R g * L) * (X g).card ^ 2 := by ring
        _ ≤ 2 * (κ * q g) * (2 * A) ^ 2 := by gcongr
        _ = 8 * κ * A ^ 2 * q g := by ring
    have t2 : 2 * (X g).card * H * (q g).divisors.card * L ≤ 4 * T * A ^ 2 * q g := by
      calc 2 * (X g).card * H * (q g).divisors.card * L
          ≤ 2 * (2 * A) * A * T * q g := by gcongr
        _ = 4 * T * A ^ 2 * q g := by ring
    have t3 : (X g).card * (2 * H + q g) * L ≤ 6 * A ^ 2 * q g := by
      calc (X g).card * (2 * H + q g) * L = (X g).card * (2 * H * L + q g * L) := by ring
        _ ≤ (2 * A) * (2 * A * q g + q g * A) := by gcongr
        _ = 6 * A ^ 2 * q g := by ring
    nlinarith
  have hK0 : 0 ≤ (8 * κ + 4 * T + 6) * (A ^ 2 / L) := by positivity
  have hsum : Cmd * ∑ g ∈ Γ, m g * ((2 * R g * (X g).card ^ 2
      + 2 * (X g).card * H * (q g).divisors.card + (X g).card * (2 * H + q g)) / q g)
        ≤ Cmd * (Mm * ((8 * κ + 4 * T + 6) * (A ^ 2 / L))) := by
    refine mul_le_mul_of_nonneg_left ?_ hCmd
    calc ∑ g ∈ Γ, m g * ((2 * R g * (X g).card ^ 2
          + 2 * (X g).card * H * (q g).divisors.card + (X g).card * (2 * H + q g)) / q g)
        ≤ ∑ g ∈ Γ, m g * ((8 * κ + 4 * T + 6) * (A ^ 2 / L)) :=
          Finset.sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (hclass g hg) (hm g hg)
      _ = (∑ g ∈ Γ, m g) * ((8 * κ + 4 * T + 6) * (A ^ 2 / L)) := by rw [Finset.sum_mul]
      _ ≤ Mm * ((8 * κ + 4 * T + 6) * (A ^ 2 / L)) := mul_le_mul_of_nonneg_right hMm hK0
  have h2 : E ^ 4 ≤ M ^ 2 * (2 * A) ^ 2 * (Cmd * (Mm * ((8 * κ + 4 * T + 6) * (A ^ 2 / L))))
      * S := by
    refine h.trans ?_
    gcongr
  have hAL : 0 < A ^ 2 / L := by positivity
  calc (E / (A ^ 2 / L)) ^ 4 = E ^ 4 / (A ^ 2 / L) ^ 4 := div_pow _ _ _
    _ ≤ M ^ 2 * (2 * A) ^ 2 * (Cmd * (Mm * ((8 * κ + 4 * T + 6) * (A ^ 2 / L)))) * S
          / (A ^ 2 / L) ^ 4 := div_le_div_of_nonneg_right h2 (by positivity)
    _ = _ := by
        field_simp
        ring

end DigitSums.H1.RedM

#print axioms DigitSums.H1.RedM.b8_B2
#print axioms DigitSums.H1.RedM.b8_averaged_cauchy
#print axioms DigitSums.H1.RedM.b8_averaged_abstract
#print axioms DigitSums.H1.RedM.b8_pair_count
