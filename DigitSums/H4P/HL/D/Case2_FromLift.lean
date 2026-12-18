import Mathlib
import DigitSums.H4P.HL.C3.G1_ScaleReduce
import DigitSums.H4P.HL.C_T7c
import DigitSums.H4P.HL.D.G10_ShortLift

/-!
# Case 2 of `lem:grh-L2` from the short-interval lift (Duet D, node G10 applied)

Paper: `final-papers/v7.1/H4-final-v7.1.tex`, l.259–265. With `y = V/(32R)` (here
`h = ⌊V/(32R)⌋ ∈ ℕ`) and `γ = a/q + λ`, `|λ| V ≤ 2R`, the paper bounds
`∫_{J ∩ 𝔪_{b,D}} |S|² ≪ y^{-2} ∫ |∑_{u<n≤u+y} Λ(n) e(an/q) − μ(q)y/φ(q)|² du + X L^{-A}`.

Formalized here (all proved):
* `S_split`: `S(a/q + β) = F(β) + (μ(q)/φ(q)) M(β)` with `F(β) = ∑_{n∈win X} c(n) e(nβ)`,
  `c(n) = Λ(n) e(an/q) − μ(q)/φ(q)` (`coef`) and `M(β) = ∑_{n∈win X} e(nβ)`;
* `norm_M_le`: `|M(β)| ≤ 1/(2|β|)` for `0 < |β| ≤ 1/2`;
* `integral_M_le`: on `J ∩ 𝔪` the main-term piece contributes `≤ X L^{-D}/2`
  (the paper's "continuous term on `|β| > L^D/X` contributes `O(X L^{-D})`");
* `F_part_le`: the `F` piece is bounded by G10 (`G10.gallagher_torus`) after translating the arc
  by `a/q`, giving `(4/h²) ∑_m |∑_{n∈win X, m-h<n≤m} c(n)|²`.

NOT YET DONE (time box): the assembly `case2_of_lift : LiftMeanSquare → C3.Case2`. What remains
is bookkeeping: `|S|² ≤ 2|F|² + 2|kq M|²` pointwise (from `S_split`); on `J ∩ 𝔪` one has
`L^D/X < |α - a/q| ≤ 3R/V ≤ 1/2` (minor arc + `q ≤ L^B ≤ L^b` + `round β = 0`); choose
`h = ⌊V/(32R)⌋`, so `h |α - a/q| ≤ 3/32 ≤ 1/6`; then `integral_M_le` (with
`c = L^D/X`, giving `X L^{-D}/2 ≤ X L^{-A}`) and `F_part_le` + `LiftMeanSquare`; and the case
`V < 64 L^K` (bounded `X`) by the trivial bound.

The single open hypothesis is `LiftMeanSquare` (the paper's l.265–270: the discrete lift of the
twisted, centred `Λ` has mean square `≪ h² X L^{-A}`; this is where the character expansion and
the GRH short-interval mean square G11 enter). The two boundary strips of the paper (l.261) are
inside `LiftMeanSquare` (the sum over `m` runs over all `m < ⌊2X⌋ + 1 + h`).

Small `X`: when `V < 64 L^K` (only possible for `X` bounded in terms of `A, δ`, since
`V ≥ X^δ`) the paper's `y` is `< 2` and the argument is not used; the trivial bound is used
instead (`small_case`).
-/

open Finset MeasureTheory
open H4P.SpecHL H4P.HL.C3

namespace H4P.HL.D.Case2

/-- `μ(q)/φ(q)`. -/
noncomputable def kq (q : ℕ) : ℝ := (ArithmeticFunction.moebius q : ℝ) / (q.totient : ℝ)

/-- The centred coefficient `c(n) = Λ(n) e(an/q) − μ(q)/φ(q)`. -/
noncomputable def coef (q : ℕ) (a : ℤ) (n : ℕ) : ℂ :=
  (vM n : ℂ) * e ((a : ℝ) / (q : ℝ) * n) - (kq q : ℂ)

/-- `M(β) = ∑_{n∈win X} e(nβ)`. -/
noncomputable def Mg (X β : ℝ) : ℂ := ∑ n ∈ win X, e (n * β)

/-- **Open node (paper l.265–270), discrete form.** For every `A ≥ 1`, `δ > 0` there is `C` such
that for `X ≥ 2` with `log X ≥ 1`, `1 ≤ q ≤ L^B`, `(a, q) = 1`, and `h ∈ ℕ` with
`X^δ ≤ 64 h L^K`, `1 ≤ h ≤ X^{1/2}`:
`(4/h²) ∑_{m < ⌊2X⌋+1+h} |∑_{n∈(X,2X], m-h<n≤m} (Λ(n) e(an/q) − μ(q)/φ(q))|² ≤ C X L^{-A}`.
(`B = expB A`, `K = expK A`.) This is the paper's
`y^{-2} ∫ |∑_{u<n≤u+y} Λ(n)e(an/q) − μ(q)y/φ(q)|² du ≪ X L^{-A}` (both boundary strips included),
for integer `y = h`, where the continuous and discrete lifts coincide. -/
def LiftMeanSquare : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ C : ℝ,
    ∀ X : ℝ, 2 ≤ X → 1 ≤ Real.log X → ∀ (q : ℕ) (a : ℤ), 1 ≤ q →
      (q : ℝ) ≤ Real.log X ^ expB A → Int.gcd a q = 1 →
      ∀ h : ℕ, 1 ≤ h → X ^ δ ≤ 64 * h * Real.log X ^ expK A → (h : ℝ) ≤ X ^ (1 / 2 : ℝ) →
        4 / (h : ℝ) ^ 2 * ∑ m ∈ range (⌊2 * X⌋₊ + 1 + h), ‖G10.Gw (win X) (coef q a) h m‖ ^ 2
          ≤ C * X * Real.log X ^ (-A)

lemma e_add' (x y : ℝ) : e (x + y) = e x * e y := DigitSums.H4P.HL.C.e_add x y

/-- `S(a/q + β) = F(β) + (μ(q)/φ(q)) M(β)`. -/
theorem S_split (X : ℝ) (q : ℕ) (a : ℤ) (β : ℝ) :
    S X ((a : ℝ) / (q : ℝ) + β) =
      ∑ n ∈ win X, coef q a n * e (n * β) + (kq q : ℂ) * Mg X β := by
  rw [S, Mg, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro n _
  rw [coef, mul_add, e_add']
  ring_nf

lemma abs_kq_le (q : ℕ) (hq : 1 ≤ q) : |kq q| ≤ 1 := by
  rw [kq, abs_div]
  have h1 : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
    have := ArithmeticFunction.abs_moebius_le_one (n := q)
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ |(q.totient : ℝ)| := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  rw [div_le_one (by linarith)]; linarith

lemma e_pow (β : ℝ) (n : ℕ) : e (n * β) = e β ^ n := by
  rw [e, e, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, show 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma norm_e_sub_one_ge (β : ℝ) (hβ : |β| ≤ 1 / 2) : 4 * |β| ≤ ‖e β - 1‖ := by
  have h1 : e β = Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) := by
    rw [e]; congr 1; push_cast; ring
  rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h2 : 2 * Real.pi * β / 2 = Real.pi * β := by ring
  rw [h2]
  have hpi := Real.pi_pos
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → 2 * x ≤ Real.sin (Real.pi * x) := by
    intro x hx0 hx1
    have := Real.mul_le_sin (x := Real.pi * x) (by positivity) (by nlinarith)
    have h3 : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    linarith
  rcases le_or_gt 0 β with hb | hb
  · rw [abs_of_nonneg hb] at hβ ⊢
    have := key β hb hβ
    rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_neg hb] at hβ ⊢
    have := key (-β) (by linarith) hβ
    rw [show Real.pi * -β = -(Real.pi * β) by ring, Real.sin_neg] at this
    rw [abs_of_nonpos (by linarith)]; linarith

/-- **Geometric sum.** `|∑_{n∈win X} e(nβ)| ≤ 1/(2|β|)` for `0 < |β| ≤ 1/2`. -/
theorem norm_M_le (X β : ℝ) (hX : 0 ≤ X) (hβ0 : 0 < |β|) (hβ : |β| ≤ 1 / 2) :
    ‖Mg X β‖ ≤ 1 / (2 * |β|) := by
  have hne4 := norm_e_sub_one_ge β hβ
  have hne : 0 < ‖e β - 1‖ := lt_of_lt_of_le (by linarith) hne4
  have hle : ⌊X⌋₊ + 1 ≤ ⌊2 * X⌋₊ + 1 := by
    have := Nat.floor_le_floor (show X ≤ 2 * X by linarith); omega
  have hgeo : Mg X β * (e β - 1) = e β ^ (⌊2 * X⌋₊ + 1) - e β ^ (⌊X⌋₊ + 1) := by
    have hI : Ioc ⌊X⌋₊ ⌊2 * X⌋₊ = Ico (⌊X⌋₊ + 1) (⌊2 * X⌋₊ + 1) := by
      ext n; simp only [mem_Ioc, mem_Ico]; omega
    rw [Mg, win, hI]
    simp_rw [e_pow]
    exact geom_sum_Ico_mul (e β) hle
  have h2 : ‖Mg X β‖ * ‖e β - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeo]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow, norm_e, one_pow, one_pow]; norm_num
  rw [le_div_iff₀ (by positivity)]
  have : ‖Mg X β‖ * (4 * |β|) ≤ 2 := le_trans (mul_le_mul_of_nonneg_left hne4 (norm_nonneg _)) h2
  nlinarith [norm_nonneg (Mg X β)]

lemma continuous_Mg (X p : ℝ) : Continuous (fun α : ℝ => Mg X (α - p)) :=
  continuous_finsetSum _ fun _ _ => DigitSums.H4P.HL.C.continuous_e.comp
    (continuous_const.mul (continuous_id.sub continuous_const))

lemma inv_sq_eq (x : ℝ) : 1 / (4 * x ^ 2) = (1 / 4 : ℝ) * x ^ (-2 : ℤ) := by
  rw [zpow_neg, zpow_ofNat]; ring

/-- `∫_{p+c}^{p+1/2} dα / (4(α-p)²) ≤ 1/(4c)`. -/
lemma integral_right_le (p c : ℝ) (hc : 0 < c) (hc2 : c ≤ 1 / 2) :
    ∫ α in Set.Icc (p + c) (p + 1 / 2), 1 / (4 * (α - p) ^ 2) ≤ 1 / (4 * c) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right (fun x => 1 / (4 * x ^ 2)) p]
  simp only [add_sub_cancel_left]
  simp_rw [inv_sq_eq]
  rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, ?_⟩)]
  · have h1 : (1 / 2 : ℝ) ^ ((-2 : ℤ) + 1) = 2 := by norm_num
    have h2 : c ^ ((-2 : ℤ) + 1) = 1 / c := by norm_num
    rw [h1, h2]
    have key : (1 / 4 : ℝ) * ((2 - 1 / c) / (-1)) ≤ 1 / (4 * c) := by
      rw [div_neg, div_one, neg_sub, mul_sub, one_div_mul_one_div]; linarith
    convert key using 4; norm_num
  · rw [Set.mem_uIcc]; push Not; constructor <;> intro h <;> linarith

/-- `∫_{p-1/2}^{p-c} dα / (4(α-p)²) ≤ 1/(4c)`. -/
lemma integral_left_le (p c : ℝ) (hc : 0 < c) (hc2 : c ≤ 1 / 2) :
    ∫ α in Set.Icc (p - 1 / 2) (p - c), 1 / (4 * (α - p) ^ 2) ≤ 1 / (4 * c) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right (fun x => 1 / (4 * x ^ 2)) p]
  simp only [sub_sub_cancel_left]
  simp_rw [inv_sq_eq]
  rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, ?_⟩)]
  · have h1 : (-(1 / 2) : ℝ) ^ ((-2 : ℤ) + 1) = -2 := by norm_num
    have h2 : (-c) ^ ((-2 : ℤ) + 1) = -(1 / c) := by
      norm_num
    rw [h1, h2]
    have key : (1 / 4 : ℝ) * ((-(1 / c) - -2) / (-1)) ≤ 1 / (4 * c) := by
      have : (1 / 4 : ℝ) * ((-(1 / c) - -2) / (-1)) = 1 / (4 * c) - 1 / 2 := by
        field_simp; ring
      linarith
    convert key using 4; norm_num
  · rw [Set.mem_uIcc]; push Not; constructor <;> intro h <;> linarith

/-- **The main-term piece (l.261, "the continuous term on `|β| > L^D/X`").** If every `α ∈ E`
has `c < |α - p| ≤ 1/2`, then `∫_E |k M(α - p)|² ≤ 1/(2c)` for `|k| ≤ 1`. -/
theorem integral_M_le (X p c kk : ℝ) (E : Set ℝ) (hX : 0 ≤ X) (hc : 0 < c) (hc2 : c ≤ 1 / 2)
    (hk : |kk| ≤ 1) (hsub : ∀ α ∈ E, c < |α - p| ∧ |α - p| ≤ 1 / 2) :
    ∫ α in E, ‖(kk : ℂ) * Mg X (α - p)‖ ^ 2 ≤ 1 / (2 * c) := by
  set g : ℝ → ℝ := fun α => ‖(kk : ℂ) * Mg X (α - p)‖ ^ 2 with hg
  have hgc : Continuous g := ((continuous_const.mul (continuous_Mg X p)).norm.pow 2)
  set P := Set.Icc (p + c) (p + 1 / 2)
  set N := Set.Icc (p - 1 / 2) (p - c)
  have hEPN : E ⊆ P ∪ N := by
    intro α hα
    obtain ⟨h1, h2⟩ := hsub α hα
    rcases le_or_gt 0 (α - p) with hb | hb
    · rw [abs_of_nonneg hb] at h1 h2
      exact Or.inl ⟨by linarith, by linarith⟩
    · rw [abs_of_neg hb] at h1 h2
      exact Or.inr ⟨by linarith, by linarith⟩
  have hdisj : Disjoint P N := by
    rw [Set.disjoint_left]; intro α h1 h2; linarith [h1.1, h2.2]
  have hpt : ∀ α : ℝ, c ≤ |α - p| → |α - p| ≤ 1 / 2 → g α ≤ 1 / (4 * (α - p) ^ 2) := by
    intro α h1 h2
    have hM := norm_M_le X (α - p) hX (by linarith) h2
    have h0 : 0 < |α - p| := by linarith
    simp only [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hk2 : |kk| ^ 2 ≤ 1 := by nlinarith [abs_nonneg kk]
    have hM2 : ‖Mg X (α - p)‖ ^ 2 ≤ (1 / (2 * |α - p|)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hM 2
    have heq : (1 / (2 * |α - p|)) ^ 2 = 1 / (4 * (α - p) ^ 2) := by
      rw [div_pow, mul_pow, sq_abs]; norm_num
    calc |kk| ^ 2 * ‖Mg X (α - p)‖ ^ 2 ≤ 1 * ‖Mg X (α - p)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
      _ ≤ 1 / (4 * (α - p) ^ 2) := by rw [one_mul, ← heq]; exact hM2
  have hden : Continuous (fun α : ℝ => 4 * (α - p) ^ 2) :=
    continuous_const.mul ((continuous_id.sub continuous_const).pow 2)
  have hcontP : ContinuousOn (fun α : ℝ => 1 / (4 * (α - p) ^ 2)) P := by
    apply ContinuousOn.div continuousOn_const hden.continuousOn
    intro α hα
    have h1 : 0 < α - p := by linarith [hα.1]
    exact ne_of_gt (by positivity)
  have hcontN : ContinuousOn (fun α : ℝ => 1 / (4 * (α - p) ^ 2)) N := by
    apply ContinuousOn.div continuousOn_const hden.continuousOn
    intro α hα
    have h1 : 0 < p - α := by linarith [hα.2]
    have : (α - p) ^ 2 = (p - α) ^ 2 := by ring
    rw [this]; exact ne_of_gt (by positivity)
  have hP : ∫ α in P, g α ≤ 1 / (4 * c) := by
    refine le_trans (setIntegral_mono_on hgc.integrableOn_Icc
      hcontP.integrableOn_Icc measurableSet_Icc fun α hα => ?_) (integral_right_le p c hc hc2)
    have h1 : c ≤ α - p := by linarith [hα.1]
    have h2 : α - p ≤ 1 / 2 := by linarith [hα.2]
    have h3 : |α - p| = α - p := abs_of_pos (by linarith)
    exact hpt α (by rw [h3]; exact h1) (by rw [h3]; exact h2)
  have hN : ∫ α in N, g α ≤ 1 / (4 * c) := by
    refine le_trans (setIntegral_mono_on hgc.integrableOn_Icc
      hcontN.integrableOn_Icc measurableSet_Icc fun α hα => ?_) (integral_left_le p c hc hc2)
    have h1 : c ≤ p - α := by linarith [hα.2]
    have h2 : p - α ≤ 1 / 2 := by linarith [hα.1]
    have h3 : |α - p| = p - α := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
    exact hpt α (by rw [h3]; exact h1) (by rw [h3]; exact h2)
  calc ∫ α in E, g α ≤ ∫ α in P ∪ N, g α :=
        setIntegral_mono_set (hgc.integrableOn_Icc.union hgc.integrableOn_Icc)
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hEPN)
    _ = (∫ α in P, g α) + ∫ α in N, g α :=
        setIntegral_union hdisj measurableSet_Icc hgc.integrableOn_Icc hgc.integrableOn_Icc
    _ ≤ 1 / (4 * c) + 1 / (4 * c) := add_le_add hP hN
    _ = 1 / (2 * c) := by field_simp; ring

lemma win_subset_range (X : ℝ) : win X ⊆ range (⌊2 * X⌋₊ + 1) := by
  intro n hn; rw [win, mem_Ioc] at hn; rw [mem_range]; omega

/-- **The `F` piece via G10.** For an arc `[t, t+ℓ]`, `0 ≤ ℓ ≤ 1`, on which `h |α - p| ≤ 1/6`:
`∫_{[t,t+ℓ]} |F(α - p)|² ≤ (4/h²) ∑_{m<⌊2X⌋+1+h} |G_m|²`. -/
theorem F_part_le (X p t ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 1) (q : ℕ) (a : ℤ) (h : ℕ)
    (hh : 1 ≤ h) (hI : ∀ α ∈ Set.Icc t (t + ℓ), (h : ℝ) * |α - p| ≤ 1 / 6) :
    ∫ α in Set.Icc t (t + ℓ), ‖∑ n ∈ win X, coef q a n * e (n * (α - p))‖ ^ 2 ≤
      4 / (h : ℝ) ^ 2 * ∑ m ∈ range (⌊2 * X⌋₊ + 1 + h), ‖G10.Gw (win X) (coef q a) h m‖ ^ 2 := by
  set f : ℝ → ℝ := fun β => ‖∑ n ∈ win X, coef q a n * e (n * β)‖ ^ 2 with hf
  have htr : ∫ α in Set.Icc t (t + ℓ), f (α - p) = ∫ β in Set.Icc (t - p) (t - p + ℓ), f β := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_right f p, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    congr 1; ring
  have := htr
  simp only [hf] at this
  rw [this]
  refine G10.gallagher_torus (win X) _ (win_subset_range X) (coef q a) h hh (t - p) ℓ hℓ ?_
  intro β hβ
  have := hI (β + p) ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  simpa using this

end H4P.HL.D.Case2

#print axioms H4P.HL.D.Case2.S_split
#print axioms H4P.HL.D.Case2.norm_M_le
#print axioms H4P.HL.D.Case2.integral_M_le
#print axioms H4P.HL.D.Case2.F_part_le
