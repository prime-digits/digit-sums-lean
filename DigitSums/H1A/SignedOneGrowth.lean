import Mathlib
/-!
# Growth of `L(s, χ)` and `(s-1)ζ(s)` to the right of `Re s = 1/2` (`SignedOneGrowth`)

v4.3 ll. 1089–1096 cite [MV, Lemma 10.15] and [MV, Cor. 1.17] for the bound
`log |L| ≤ 2v log(2JT) + O(log n)` on the Borel–Carathéodory disks.  We **prove** the bounds we
need from Mathlib's `DirichletCharacter.LFunction`, by block summation and the identity theorem
(no new input):

* `LFunction_norm_le` : `χ ≠ 1` modulo `q ≥ 1`, `1/2 ≤ σ ≤ 2`, `N = q (⌈|t|⌉ + 3)`:
  `‖L(s, χ)‖ ≤ N^{max(1-σ,0)} (log N + 4)`.
* `zeta₁_norm_le` : `‖(s-1) ζ(s)‖ ≤ (‖s-1‖ + 1) K^{max(1-σ,0)} (log K + 5)`, `K = ⌈|t|⌉ + 3`
  (for `(s-1)ζ(s)` we use Mathlib's entire `LFunctionTrivChar₁ 1`).
-/

namespace SignedOne

open Complex Finset

noncomputable section

/-! ## Mean value bounds for `u ↦ u^{-s}` -/

lemma hasDerivAt_cpow_neg {s : ℂ} (hs : s ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ (-s)) (-s * (x : ℂ) ^ (-s - 1)) x := by
  have h := hasDerivAt_ofReal_cpow_const' hx.ne' (r := -s - 1) (by
    intro h; apply hs; linear_combination -h)
  have e : (-s - 1 + 1) = -s := by ring
  rw [e] at h
  have h2 := h.const_mul (-s)
  convert h2 using 1
  funext y; field_simp

lemma norm_cpow_real {x : ℝ} (hx : 0 < x) (z : ℂ) : ‖(x : ℂ) ^ z‖ = x ^ z.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hx z

/-- `‖b^{-s} - a^{-s}‖ ≤ ‖s‖ (b - a) a^{-σ-1}` for `0 < a ≤ b`, `σ > -1`... (we use `σ ≥ 0`). -/
lemma cpow_neg_sub_le {s : ℂ} (hσ : 0 ≤ s.re) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖(b : ℂ) ^ (-s) - (a : ℂ) ^ (-s)‖ ≤ ‖s‖ * (b - a) * a ^ (-s.re - 1) := by
  by_cases hs : s = 0
  · subst hs; simp
  have hderiv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-s))
      (-s * (x : ℂ) ^ (-s - 1)) (Set.Icc a b) x :=
    fun x hx => (hasDerivAt_cpow_neg hs (lt_of_lt_of_le ha hx.1)).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico a b, ‖-s * (x : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    rw [norm_mul, norm_neg, norm_cpow_real hx0]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simp only [sub_re, neg_re, one_re]
    exact Real.rpow_le_rpow_of_nonpos ha hx.1 (by linarith)
  have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound b ⟨hab, le_rfl⟩
  simpa [mul_assoc, mul_comm (b - a)] using this

/-! ## Elementary sums -/

/-- `Σ_{1 ≤ n ≤ N} n^{-σ} ≤ N^{max(1-σ,0)} (1 + log N)` for `σ ≥ 0`. -/
lemma sum_rpow_neg_le (N : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∑ n ∈ Icc 1 N, (n : ℝ) ^ (-σ) ≤ (N : ℝ) ^ max (1 - σ) 0 * (1 + Real.log N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hterm : ∀ n ∈ Icc 1 N, (n : ℝ) ^ (-σ) ≤ (N : ℝ) ^ max (1 - σ) 0 * (1 / (n : ℝ)) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hn0 : (0 : ℝ) < n := by linarith
    have e : (n : ℝ) ^ (-σ) = (n : ℝ) ^ (1 - σ) * (1 / (n : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn0]; ring_nf
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc (n : ℝ) ^ (1 - σ) ≤ (n : ℝ) ^ max (1 - σ) 0 :=
          Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _)
      _ ≤ (N : ℝ) ^ max (1 - σ) 0 :=
          Real.rpow_le_rpow (by linarith) hnN (le_max_right _ _)
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := harmonic_le_one_add_log N
  have e : ∑ n ∈ Icc 1 N, (1 / (n : ℝ)) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  rw [e]; exact h

/-- Mean value: `σ b^{-σ-1} ≤ a^{-σ} - b^{-σ}` for `0 < a`, `b = a + 1`. -/
lemma rpow_neg_step {σ : ℝ} (hσ : 0 < σ) {a : ℝ} (ha : 0 < a) :
    σ * (a + 1) ^ (-σ - 1) ≤ a ^ (-σ) - (a + 1) ^ (-σ) := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => u ^ (-σ))
    (fun u => (-σ) * u ^ (-σ - 1)) (by linarith : a < a + 1)
    (fun u hu => (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hu.1]))).continuousWithinAt)
    (fun u hu => by
      have := Real.hasDerivAt_rpow_const (x := u) (p := -σ) (Or.inl (by linarith [hu.1]))
      simpa using this)
  simp only [add_sub_cancel_left, div_one] at hcd
  have hc0 : 0 < c := by linarith [hc.1]
  have hle : (a + 1) ^ (-σ - 1) ≤ c ^ (-σ - 1) :=
    Real.rpow_le_rpow_of_nonpos hc0 hc.2.le (by linarith)
  nlinarith

/-- `Σ_{k ≥ 0} (k+K)^{-σ-1} ≤ (1 + 1/σ) K^{-σ}`, `K ≥ 1`, `σ > 0`. -/
lemma tsum_rpow_tail_le {K : ℕ} (hK : 1 ≤ K) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((k + K : ℕ) : ℝ) ^ (-σ - 1)) ∧
    ∑' k : ℕ, ((k + K : ℕ) : ℝ) ^ (-σ - 1) ≤ (1 + 1 / σ) * (K : ℝ) ^ (-σ) := by
  have hsum0 : Summable (fun k : ℕ => (k : ℝ) ^ (-σ - 1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hsum : Summable (fun k : ℕ => ((k + K : ℕ) : ℝ) ^ (-σ - 1)) := by
    have := (summable_nat_add_iff K).mpr hsum0
    simpa using this
  refine ⟨hsum, ?_⟩
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  set g : ℕ → ℝ := fun k => ((k + K : ℕ) : ℝ) ^ (-σ) with hg
  have hg0 : ∀ k, 0 ≤ g k := fun k => by simp only [hg]; positivity
  have hS : ∀ n : ℕ, ∑ i ∈ range n, ((i + 1 + K : ℕ) : ℝ) ^ (-σ - 1) ≤ (g 0 - g n) / σ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hstep := rpow_neg_step hσ (a := ((n + K : ℕ) : ℝ)) (by positivity)
      have e1 : ((n + K : ℕ) : ℝ) + 1 = ((n + 1 + K : ℕ) : ℝ) := by push_cast; ring
      rw [e1] at hstep
      have e2 : g (n + 1) = ((n + 1 + K : ℕ) : ℝ) ^ (-σ) := by simp only [hg]
      have e3 : g n = ((n + K : ℕ) : ℝ) ^ (-σ) := rfl
      rw [e2]; rw [e3] at ih
      have : ((n + 1 + K : ℕ) : ℝ) ^ (-σ - 1) ≤ (((n + K : ℕ) : ℝ) ^ (-σ) -
          ((n + 1 + K : ℕ) : ℝ) ^ (-σ)) / σ := by rw [le_div_iff₀ hσ]; linarith
      calc _ ≤ (g 0 - ((n + K : ℕ) : ℝ) ^ (-σ)) / σ + (((n + K : ℕ) : ℝ) ^ (-σ) -
            ((n + 1 + K : ℕ) : ℝ) ^ (-σ)) / σ := add_le_add ih this
        _ = _ := by ring
  have hgK : g 0 = (K : ℝ) ^ (-σ) := by simp [hg]
  apply Real.tsum_le_of_sum_range_le (fun k => by positivity)
  intro n
  rcases n with _ | m
  · simp; positivity
  rw [Finset.sum_range_succ']
  have e : ∀ i ∈ range m, ((i + 1 + K : ℕ) : ℝ) ^ (-σ - 1) = ((i + 1 + K : ℕ) : ℝ) ^ (-σ - 1) :=
    fun _ _ => rfl
  have h1 := hS m
  have h2 : (g 0 - g m) / σ ≤ (K : ℝ) ^ (-σ) / σ := by
    rw [hgK]; exact div_le_div_of_nonneg_right (by linarith [hg0 m]) hσ.le
  have h3 : ((0 + K : ℕ) : ℝ) ^ (-σ - 1) ≤ (K : ℝ) ^ (-σ) := by
    simp only [zero_add]
    exact Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
  have e4 : ∑ i ∈ range m, (((i + 1 : ℕ) + K : ℕ) : ℝ) ^ (-σ - 1) =
      ∑ i ∈ range m, ((i + 1 + K : ℕ) : ℝ) ^ (-σ - 1) := rfl
  rw [e4]
  calc _ ≤ (K : ℝ) ^ (-σ) / σ + (K : ℝ) ^ (-σ) := add_le_add (h1.trans h2) h3
    _ = (1 + 1 / σ) * (K : ℝ) ^ (-σ) := by ring

/-! ## Block representation of `L(s, χ)`, `χ ≠ 1` -/

section Nonprincipal

variable {q : ℕ} [NeZero q]

/-- The `k`-th block of the tail, with the block constant `(kq)^{-s}` subtracted. -/
def blk (χ : DirichletCharacter ℂ q) (s : ℂ) (k : ℕ) : ℂ :=
  ∑ r ∈ range q, χ ((k * q + r : ℕ) : ZMod q) *
    (((k * q + r : ℕ) : ℂ) ^ (-s) - ((k * q : ℕ) : ℂ) ^ (-s))

lemma sum_range_zmod' (g : ZMod q → ℂ) : ∑ r ∈ range q, g (r : ZMod q) = ∑ a : ZMod q, g a := by
  rw [Finset.sum_range]
  apply Fintype.sum_bijective (fun i : Fin q => ((i : ℕ) : ZMod q))
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => ?_, by simp [ZMod.card]⟩
    have h' := congrArg ZMod.val h
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h'
    exact Fin.ext h'
  · intro i; rfl

lemma char_block_sum_zero {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (k : ℕ) :
    ∑ r ∈ range q, χ ((k * q + r : ℕ) : ZMod q) = 0 := by
  have : ∀ r, χ ((k * q + r : ℕ) : ZMod q) = χ (r : ZMod q) := by
    intro r; congr 1; push_cast; simp
  simp_rw [this]
  rw [sum_range_zmod' (fun a => χ a)]
  exact MulChar.sum_eq_zero_of_ne_one hχ

lemma natCast_cpow_neg (n : ℕ) (s : ℂ) : (n : ℂ) ^ (-s) = ((n : ℂ) ^ s)⁻¹ := cpow_neg _ _

lemma block_term_eq {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (s : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ r ∈ range q, LSeries.term (fun n => χ n) s (k * q + r) = blk χ s k := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hpos : ∀ r, k * q + r ≠ 0 := fun r => by
    have : 1 ≤ k * q := Nat.one_le_iff_ne_zero.mpr (by positivity); omega
  have e1 : ∀ r ∈ range q, LSeries.term (fun n => χ n) s (k * q + r) =
      χ ((k * q + r : ℕ) : ZMod q) * ((k * q + r : ℕ) : ℂ) ^ (-s) := by
    intro r _
    rw [LSeries.term_of_ne_zero (hpos r), natCast_cpow_neg, div_eq_mul_inv]
  rw [Finset.sum_congr rfl e1]
  unfold blk
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, char_block_sum_zero hχ, zero_mul, sub_zero]

lemma blk_norm_le {χ : DirichletCharacter ℂ q} {s : ℂ} (hσ : 0 ≤ s.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖blk χ s k‖ ≤ q * (‖s‖ * q * ((k * q : ℕ) : ℝ) ^ (-s.re - 1)) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hkq : (0 : ℝ) < ((k * q : ℕ) : ℝ) := by
    have : 1 ≤ k * q := Nat.one_le_iff_ne_zero.mpr (by
      have := NeZero.ne q; positivity)
    exact_mod_cast this
  unfold blk
  refine le_trans (norm_sum_le _ _) ?_
  have hterm : ∀ r ∈ range q, ‖χ ((k * q + r : ℕ) : ZMod q) *
      (((k * q + r : ℕ) : ℂ) ^ (-s) - ((k * q : ℕ) : ℂ) ^ (-s))‖ ≤
      ‖s‖ * q * ((k * q : ℕ) : ℝ) ^ (-s.re - 1) := by
    intro r hr
    rw [norm_mul]
    have h1 := DirichletCharacter.norm_le_one χ ((k * q + r : ℕ) : ZMod q)
    have h2 := cpow_neg_sub_le hσ hkq (b := ((k * q + r : ℕ) : ℝ)) (by push_cast; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)])
    have e : ∀ n : ℕ, (((n : ℝ) : ℂ)) = (n : ℂ) := fun n => by push_cast; rfl
    rw [e, e] at h2
    have hr' : ((k * q + r : ℕ) : ℝ) - ((k * q : ℕ) : ℝ) ≤ q := by
      have := Finset.mem_range.mp hr; push_cast
      have : (r : ℝ) ≤ q := by exact_mod_cast this.le
      linarith
    have h3 : ‖s‖ * (((k * q + r : ℕ) : ℝ) - ((k * q : ℕ) : ℝ)) * ((k * q : ℕ) : ℝ) ^ (-s.re - 1) ≤
        ‖s‖ * q * ((k * q : ℕ) : ℝ) ^ (-s.re - 1) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr' (norm_nonneg _))
        (Real.rpow_nonneg hkq.le _)
    calc _ ≤ 1 * (‖s‖ * q * ((k * q : ℕ) : ℝ) ^ (-s.re - 1)) :=
          mul_le_mul h1 (h2.trans h3) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

omit [NeZero q] in
lemma sum_range_mul_blocks (f : ℕ → ℂ) (K : ℕ) :
    ∑ n ∈ range (K * q), f n = ∑ k ∈ range K, ∑ r ∈ range q, f (k * q + r) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih, show (K + 1) * q = K * q + q by ring, Finset.sum_range_add]

/-- Block representation for `Re s > 1`. -/
lemma LSeries_eq_blocks {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re)
    {K : ℕ} (hK : 1 ≤ K) :
    LSeries (fun n => χ n) s = ∑ n ∈ range (K * q), LSeries.term (fun n => χ n) s n +
      ∑' k : ℕ, blk χ s (k + K) := by
  have hsum := (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).hasSum
  set f := LSeries.term (fun n => χ n) s with hf
  -- group into blocks
  have hblk : HasSum (fun k : ℕ => ∑ r ∈ range q, f (k * q + r)) (LSeries (fun n => χ n) s) := by
    have h1 := (Nat.divModEquiv q).symm.hasSum_iff.mpr hsum
    refine h1.prod_fiberwise fun k => ?_
    convert hasSum_fintype (fun r : Fin q => f (k * q + r)) using 1
    · funext r; simp [Function.comp_def, Nat.divModEquiv]
    · rw [Fin.sum_univ_eq_sum_range (fun r => f (k * q + r))]
  have hshift := (hasSum_nat_add_iff' (f := fun k : ℕ => ∑ r ∈ range q, f (k * q + r)) K).mpr hblk
  have e : (fun k => ∑ r ∈ range q, f ((k + K) * q + r)) = fun k => blk χ s (k + K) := by
    funext k; exact block_term_eq hχ s (by omega)
  rw [e] at hshift
  rw [hshift.tsum_eq, sum_range_mul_blocks]
  ring

/-- The right side of the block representation (entire in the strip `Re s > 0`). -/
def Hrep (χ : DirichletCharacter ℂ q) (K : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ range (K * q), (if n = 0 then 0 else χ n * (n : ℂ) ^ (-s)) + ∑' k : ℕ, blk χ s (k + K)

lemma term_eq_ite (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) :
    LSeries.term (fun n => χ n) s n = if n = 0 then 0 else χ n * (n : ℂ) ^ (-s) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn.ne', ite_eq_right hn.ne', natCast_cpow_neg, div_eq_mul_inv]

lemma differentiable_natCast_cpow_neg (n : ℕ) (hn : n ≠ 0) :
    Differentiable ℂ (fun s : ℂ => (n : ℂ) ^ (-s)) := fun s =>
  (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hn))

lemma blk_differentiable (χ : DirichletCharacter ℂ q) {k : ℕ} (hk : 1 ≤ k) :
    Differentiable ℂ (fun s => blk χ s k) := by
  have hkq : k * q ≠ 0 := by have := NeZero.ne q; positivity
  unfold blk
  refine Differentiable.fun_sum fun r _ => ?_
  refine (Differentiable.sub ?_ ?_).const_mul _
  · exact differentiable_natCast_cpow_neg _ (by omega)
  · exact differentiable_natCast_cpow_neg _ hkq

/-- The block representation is valid for `Re s > 1/4`. -/
theorem LFunction_eq_Hrep {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {K : ℕ} (hK : 1 ≤ K)
    {s : ℂ} (hs : 1 / 4 < s.re) : DirichletCharacter.LFunction χ s = Hrep χ K s := by
  set R : ℝ := ‖s‖ + 3 with hR
  set U : Set ℂ := {z | 1 / 4 < z.re} ∩ Metric.ball 0 R with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt (1 / 4)).inter (convex_ball 0 R)).isPreconnected
  have h2U : (2 : ℂ) ∈ U := ⟨by simp; norm_num, by
    simp only [Metric.mem_ball, dist_zero_right]; simp [hR]; linarith [norm_nonneg s]⟩
  have hsU : s ∈ U := ⟨hs, by simp only [Metric.mem_ball, dist_zero_right, hR]; linarith⟩
  -- analyticity
  have hL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hH : AnalyticOnNhd ℂ (Hrep χ K) U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    apply DifferentiableOn.add
    · refine (Differentiable.fun_sum fun n _ => ?_).differentiableOn
      by_cases hn : n = 0
      · simp only [hn, if_true]; exact differentiable_const _
      · simp only [hn, if_false]
        exact (differentiable_natCast_cpow_neg n hn).const_mul _
    · have hsum := (tsum_rpow_tail_le (σ := 1 / 4) hK (by norm_num)).1
      refine differentiableOn_tsum_of_summable_norm (u := fun k : ℕ =>
          q * (R * q * ((k + K : ℕ) : ℝ) ^ (-(1 / 4 : ℝ) - 1))) ((hsum.mul_left (R * q)).mul_left (q : ℝ))
        (fun k => (blk_differentiable χ (by omega)).differentiableOn) hUo ?_
      intro k z hz
      have hz1 : 1 / 4 < z.re := hz.1
      have hz0 : 0 ≤ z.re := by linarith
      refine le_trans (blk_norm_le hz0 (by omega)) ?_
      have hzR : ‖z‖ ≤ R := by
        have := hz.2; simp only [Metric.mem_ball, dist_zero_right] at this; exact this.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hkK : (1 : ℝ) ≤ ((k + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + K)
      have h1 : (((k + K) * q : ℕ) : ℝ) ^ (-z.re - 1) ≤ ((k + K : ℕ) : ℝ) ^ (-(1 / 4 : ℝ) - 1) := by
        have hge : ((k + K : ℕ) : ℝ) ≤ (((k + K) * q : ℕ) : ℝ) := by
          push_cast; nlinarith
        calc (((k + K) * q : ℕ) : ℝ) ^ (-z.re - 1) ≤ (((k + K) * q : ℕ) : ℝ) ^ (-(1 / 4 : ℝ) - 1) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ ≤ ((k + K : ℕ) : ℝ) ^ (-(1 / 4 : ℝ) - 1) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) hge (by norm_num)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hzR (by positivity)) h1
        (Real.rpow_nonneg (by positivity) _) (by positivity)
  -- equality near `2`
  have hV : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have hEq : DirichletCharacter.LFunction χ =ᶠ[nhds 2] Hrep χ K := by
    filter_upwards [hV] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz, LSeries_eq_blocks hχ hz hK, Hrep]
    congr 1
    exact Finset.sum_congr rfl fun n _ => term_eq_ite χ z n
  exact hL.eqOn_of_preconnected_of_eventuallyEq hH hUc h2U hEq hsU

/-- **Growth of `L(s, χ)`, `χ ≠ 1`** (in the spirit of [MV, Lemma 10.15]; proved here). -/
theorem LFunction_norm_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ}
    (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖DirichletCharacter.LFunction χ s‖ ≤
      ((q * (⌈|s.im|⌉₊ + 3) : ℕ) : ℝ) ^ max (1 - s.re) 0 *
        (Real.log ((q * (⌈|s.im|⌉₊ + 3) : ℕ) : ℝ) + 4) := by
  set K : ℕ := ⌈|s.im|⌉₊ + 3 with hK
  set N : ℕ := q * K with hN
  set σ := s.re with hσ
  have hK1 : 1 ≤ K := by omega
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; push_cast; nlinarith
  rw [LFunction_eq_Hrep hχ hK1 (by linarith), Hrep]
  refine le_trans (norm_add_le _ _) ?_
  -- finite part
  have hfin : ‖∑ n ∈ range (K * q), (if n = 0 then 0 else χ n * (n : ℂ) ^ (-s))‖ ≤
      (N : ℝ) ^ max (1 - σ) 0 * (1 + Real.log N) := by
    refine le_trans (norm_sum_le _ _) ?_
    have hle : ∀ n ∈ range (K * q), ‖(if n = 0 then 0 else χ n * (n : ℂ) ^ (-s))‖ ≤
        if n = 0 then 0 else (n : ℝ) ^ (-σ) := by
      intro n _
      split_ifs with hn
      · simp
      · rw [norm_mul]
        have hn0 : 0 < n := Nat.pos_of_ne_zero hn
        rw [Complex.norm_natCast_cpow_of_pos hn0]
        have := DirichletCharacter.norm_le_one χ (n : ZMod q)
        simp only [neg_re]
        calc ‖χ n‖ * (n : ℝ) ^ (-σ) ≤ 1 * (n : ℝ) ^ (-σ) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = _ := one_mul _
    refine le_trans (Finset.sum_le_sum hle) ?_
    have hite : ∀ i : ℕ, (if i = 0 then (0 : ℝ) else (i : ℝ) ^ (-σ)) =
        if i ≠ 0 then (i : ℝ) ^ (-σ) else 0 := fun i => by split_ifs <;> simp_all
    simp_rw [hite]
    rw [← Finset.sum_filter]
    refine le_trans ?_ (sum_rpow_neg_le N (by linarith))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_Icc]; rw [hN]; constructor <;> [omega; (rw [mul_comm]; omega)]
    · intro _ _ _; positivity
  -- tail
  have hσ0 : 0 < σ := by linarith
  obtain ⟨hsumK, htailK⟩ := tsum_rpow_tail_le hK1 hσ0
  have hqpow : (0 : ℝ) < (q : ℝ) ^ (-σ - 1) := by positivity
  have hbd : ∀ k : ℕ, ‖blk χ s (k + K)‖ ≤
      (q : ℝ) * (‖s‖ * q * (q : ℝ) ^ (-σ - 1)) * ((k + K : ℕ) : ℝ) ^ (-σ - 1) := by
    intro k
    refine le_trans (blk_norm_le (by linarith) (by omega)) (le_of_eq ?_)
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    ring
  have hsumN : Summable (fun k : ℕ => ‖blk χ s (k + K)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd (hsumK.mul_left _)
  have htail : ‖∑' k : ℕ, blk χ s (k + K)‖ ≤ 3 * (N : ℝ) ^ max (1 - σ) 0 := by
    refine le_trans (norm_tsum_le_tsum_norm hsumN) ?_
    refine le_trans (hsumN.tsum_le_tsum hbd (hsumK.mul_left _)) ?_
    rw [tsum_mul_left]
    have hs_le : ‖s‖ ≤ K := by
      have : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      have hc := Nat.le_ceil |s.im|
      rw [hK]; push_cast
      have : |s.re| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      linarith
    have hinv : 1 + 1 / σ ≤ 3 := by
      have : 1 / σ ≤ 2 := by rw [div_le_iff₀ hσ0]; linarith
      linarith
    have hKpow : (K : ℝ) * (K : ℝ) ^ (-σ) = (K : ℝ) ^ (1 - σ) := by
      rw [show 1 - σ = 1 + (-σ) by ring, Real.rpow_add (by positivity), Real.rpow_one]
    have hqq : (q : ℝ) * q * (q : ℝ) ^ (-σ - 1) = (q : ℝ) ^ (1 - σ) := by
      rw [show (1 - σ) = (1 + (1 + (-σ - 1))) by ring,
        Real.rpow_add (by positivity), Real.rpow_add (by positivity), Real.rpow_one]; ring
    have hNpow : (N : ℝ) ^ (1 - σ) = (q : ℝ) ^ (1 - σ) * (K : ℝ) ^ (1 - σ) := by
      rw [hN, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    have hmax : (N : ℝ) ^ (1 - σ) ≤ (N : ℝ) ^ max (1 - σ) 0 :=
      Real.rpow_le_rpow_of_exponent_le hN1 (le_max_left _ _)
    have hKs0 : 0 ≤ (K : ℝ) ^ (-σ) := by positivity
    calc (q : ℝ) * (‖s‖ * q * (q : ℝ) ^ (-σ - 1)) * ∑' k : ℕ, ((k + K : ℕ) : ℝ) ^ (-σ - 1)
        ≤ (q : ℝ) * (‖s‖ * q * (q : ℝ) ^ (-σ - 1)) * ((1 + 1 / σ) * (K : ℝ) ^ (-σ)) :=
          mul_le_mul_of_nonneg_left htailK (by positivity)
      _ ≤ (q : ℝ) * ((K : ℝ) * q * (q : ℝ) ^ (-σ - 1)) * (3 * (K : ℝ) ^ (-σ)) := by
          gcongr
      _ = 3 * ((q : ℝ) * q * (q : ℝ) ^ (-σ - 1)) * ((K : ℝ) * (K : ℝ) ^ (-σ)) := by ring
      _ = 3 * (N : ℝ) ^ (1 - σ) := by rw [hqq, hKpow, hNpow]; ring
      _ ≤ 3 * (N : ℝ) ^ max (1 - σ) 0 := by linarith
  have e : K * q = N := by rw [hN, mul_comm]
  rw [e] at hfin ⊢
  calc _ ≤ (N : ℝ) ^ max (1 - σ) 0 * (1 + Real.log N) + 3 * (N : ℝ) ^ max (1 - σ) 0 :=
        add_le_add hfin htail
    _ = (N : ℝ) ^ max (1 - σ) 0 * (Real.log N + 4) := by ring

end Nonprincipal

/-! ## `(s-1) ζ(s)` -/

section Zeta

/-- Euler–Maclaurin correction `e_k(s) = (s-1)k^{-s} + (k+1)^{1-s} - k^{1-s}` (entire in `s`). -/
def emc (k : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * (k : ℂ) ^ (-s) + ((k + 1 : ℕ) : ℂ) ^ (1 - s) - (k : ℂ) ^ (1 - s)

lemma hasDerivAt_cpow_one_sub {s : ℂ} (hs : s ≠ 1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s)) ((1 - s) * (x : ℂ) ^ (-s)) x := by
  have h := hasDerivAt_ofReal_cpow_const' hx.ne' (r := -s) (by
    intro h; apply hs; linear_combination -h)
  have e : (-s + 1) = 1 - s := by ring
  rw [e] at h
  have h2 := h.const_mul (1 - s)
  have hs' : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  convert h2 using 1
  funext y; field_simp

lemma emc_norm_le {s : ℂ} (hσ : 0 ≤ s.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖emc k s‖ ≤ ‖s - 1‖ * ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
  by_cases hs : s = 1
  · subst hs; simp [emc]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  -- `ψ(u) = u^{1-s} - (u - k)(1-s) k^{-s}`
  set ψ : ℝ → ℂ := fun u => (u : ℂ) ^ (1 - s) - ((u : ℂ) - k) * ((1 - s) * (k : ℂ) ^ (-s)) with hψ
  have hderiv : ∀ x ∈ Set.Icc (k : ℝ) (k + 1), HasDerivWithinAt ψ
      ((1 - s) * (x : ℂ) ^ (-s) - (1 - s) * (k : ℂ) ^ (-s)) (Set.Icc (k : ℝ) (k + 1)) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hk0 hx.1
    have h1 := hasDerivAt_cpow_one_sub hs hx0
    have h2 : HasDerivAt (fun u : ℝ => ((u : ℂ) - k) * ((1 - s) * (k : ℂ) ^ (-s)))
        (1 * ((1 - s) * (k : ℂ) ^ (-s))) x :=
      ((Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (k : ℂ)).mul_const _
    have h3 := (h1.sub h2).hasDerivWithinAt (s := Set.Icc (k : ℝ) (k + 1))
    rw [one_mul] at h3
    exact h3
  have hbound : ∀ x ∈ Set.Ico (k : ℝ) (k + 1),
      ‖(1 - s) * (x : ℂ) ^ (-s) - (1 - s) * (k : ℂ) ^ (-s)‖ ≤
        ‖s - 1‖ * ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
    intro x hx
    rw [← mul_sub, norm_mul, norm_sub_rev 1 s, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have := cpow_neg_sub_le hσ hk0 hx.1
    have e : ((k : ℝ) : ℂ) = (k : ℂ) := by push_cast; rfl
    rw [e] at this
    refine this.trans ?_
    have hx1 : x - k ≤ 1 := by linarith [hx.2]
    calc ‖s‖ * (x - k) * (k : ℝ) ^ (-s.re - 1) ≤ ‖s‖ * 1 * (k : ℝ) ^ (-s.re - 1) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1 (norm_nonneg _))
            (Real.rpow_nonneg hk0.le _)
      _ = _ := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (k + 1)
    ⟨by linarith, le_rfl⟩
  have e : emc k s = ψ (k + 1) - ψ k := by
    simp only [hψ, emc]; push_cast; ring
  rw [e]; simpa using hmv

lemma emc_differentiable {k : ℕ} (hk : 1 ≤ k) : Differentiable ℂ (emc k) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
  intro s
  unfold emc
  apply DifferentiableAt.sub
  · apply DifferentiableAt.add
    · exact (differentiableAt_id.sub_const 1).mul
        ((differentiableAt_id.neg).const_cpow (Or.inl hk0))
    · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hk1)
  · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hk0)

/-- Telescoping for `Re s > 1`. -/
lemma hasSum_telescope {s : ℂ} (hs : 1 < s.re) {K : ℕ} (hK : 1 ≤ K) :
    HasSum (fun k : ℕ => ((k + 1 + K : ℕ) : ℂ) ^ (1 - s) - ((k + K : ℕ) : ℂ) ^ (1 - s))
      (-((K : ℂ) ^ (1 - s))) := by
  set f : ℕ → ℂ := fun k => ((k + K : ℕ) : ℂ) ^ (1 - s) with hf
  have hsig : 0 ≤ (s - 1).re := by simp; linarith
  have hbd : ∀ k : ℕ, ‖f (k + 1) - f k‖ ≤ ‖s - 1‖ * ((k + K : ℕ) : ℝ) ^ (-s.re) := by
    intro k
    have hkK : (0 : ℝ) < ((k + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + K)
    have := cpow_neg_sub_le hsig hkK (b := ((k + 1 + K : ℕ) : ℝ)) (by push_cast; linarith)
    have e1 : -(s - 1) = 1 - s := by ring
    have e2 : -(s - 1).re - 1 = -s.re := by simp
    rw [e1, e2] at this
    have e3 : ((k + 1 + K : ℕ) : ℝ) - ((k + K : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [e3, mul_one] at this
    simp only [hf]
    have e4 : ∀ n : ℕ, (((n : ℝ) : ℂ)) = (n : ℂ) := fun n => by push_cast; rfl
    rw [e4, e4] at this
    rwa [show k + 1 + K = (k + 1) + K by ring] at this
  have hsumR : Summable (fun k : ℕ => ((k + K : ℕ) : ℝ) ^ (-s.re)) := by
    have h0 : Summable (fun k : ℕ => (k : ℝ) ^ (-s.re)) := Real.summable_nat_rpow.mpr (by linarith)
    have := (summable_nat_add_iff K).mpr h0
    simpa using this
  have hsum : Summable (fun k => f (k + 1) - f k) :=
    Summable.of_norm_bounded (hsumR.mul_left _) hbd
  have hlim : Filter.Tendsto f Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : ∀ k, ‖f k‖ = ((k + K : ℕ) : ℝ) ^ (1 - s.re) := by
      intro k; simp only [hf]
      rw [Complex.norm_natCast_cpow_of_pos (by omega)]; simp
    simp_rw [e]
    have h1 : Filter.Tendsto (fun k : ℕ => ((k + K : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      have := tendsto_natCast_atTop_atTop (R := ℝ)
      exact this.comp (Filter.tendsto_add_atTop_nat K)
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp h1 |>.congr
      (fun k => by simp only [Function.comp_apply]; ring_nf)
  have hps : Filter.Tendsto (fun n => ∑ i ∈ range n, (f (i + 1) - f i)) Filter.atTop
      (nhds (0 - f 0)) := by
    simp_rw [Finset.sum_range_sub]
    exact hlim.sub_const _
  have h := hsum.hasSum
  have huniq := tendsto_nhds_unique h.tendsto_sum_nat hps
  have hf0 : f 0 = (K : ℂ) ^ (1 - s) := by simp [hf]
  rw [huniq, hf0, zero_sub] at h
  convert h using 2

/-- Representation of `(s-1)ζ(s)` for `Re s > 1`. -/
lemma zeta_rep_of_one_lt {s : ℂ} (hs : 1 < s.re) {K : ℕ} (hK : 1 ≤ K) :
    (s - 1) * riemannZeta s = (s - 1) * ∑ n ∈ range K, (if n = 0 then 0 else (n : ℂ) ^ (-s)) +
      (K : ℂ) ^ (1 - s) + ∑' k : ℕ, emc (k + K) s := by
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
  have hsumZ : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) := by
    have := (DirichletCharacter.LSeriesSummable_of_one_lt_re (1 : DirichletCharacter ℂ 1) hs)
    refine this.congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0]
    · rw [LSeries.term_of_ne_zero hn.ne']; simp
  rw [← hsumZ.sum_add_tsum_nat_add K]
  have hfin : ∑ i ∈ range K, 1 / (i : ℂ) ^ s =
      ∑ n ∈ range K, (if n = 0 then 0 else (n : ℂ) ^ (-s)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0]
    · rw [ite_eq_right hn.ne', natCast_cpow_neg, one_div]
  rw [hfin]
  -- tail
  have htel := hasSum_telescope hs hK
  have hsumT : Summable (fun k : ℕ => 1 / ((k + K : ℕ) : ℂ) ^ s) := by
    have := (summable_nat_add_iff K).mpr hsumZ
    simpa using this
  have hemc : ∀ k : ℕ, emc (k + K) s = (s - 1) * (1 / ((k + K : ℕ) : ℂ) ^ s) +
      (((k + 1 + K : ℕ) : ℂ) ^ (1 - s) - ((k + K : ℕ) : ℂ) ^ (1 - s)) := by
    intro k
    unfold emc
    rw [natCast_cpow_neg, one_div, show k + K + 1 = k + 1 + K by ring]
    ring
  have hE : HasSum (fun k => emc (k + K) s)
      ((s - 1) * ∑' k : ℕ, 1 / ((k + K : ℕ) : ℂ) ^ s + -((K : ℂ) ^ (1 - s))) := by
    simp_rw [hemc]
    exact (hsumT.hasSum.mul_left (s - 1)).add htel
  rw [hE.tsum_eq]
  have e : ∀ i : ℕ, (1 / ((i + K : ℕ) : ℂ) ^ s) = 1 / ((i + K : ℕ) : ℂ) ^ s := fun _ => rfl
  push_cast
  ring

def Zrep (K : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * ∑ n ∈ range K, (if n = 0 then 0 else (n : ℂ) ^ (-s)) +
    (K : ℂ) ^ (1 - s) + ∑' k : ℕ, emc (k + K) s

theorem zeta₁_eq_Zrep {K : ℕ} (hK : 1 ≤ K) {s : ℂ} (hs : 1 / 4 < s.re) :
    riemannZeta₁ s = Zrep K s := by
  set R : ℝ := ‖s‖ + 3 with hR
  set U : Set ℂ := {z | 1 / 4 < z.re} ∩ Metric.ball 0 R with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt (1 / 4)).inter (convex_ball 0 R)).isPreconnected
  have h2U : (2 : ℂ) ∈ U := ⟨by simp; norm_num, by
    simp only [Metric.mem_ball, dist_zero_right]; simp [hR]; linarith [norm_nonneg s]⟩
  have hsU : s ∈ U := ⟨hs, by simp only [Metric.mem_ball, dist_zero_right, hR]; linarith⟩
  have hL : AnalyticOnNhd ℂ riemannZeta₁ U :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hH : AnalyticOnNhd ℂ (Zrep K) U := by
    apply DifferentiableOn.analyticOnNhd _ hUo
    apply DifferentiableOn.add
    · apply DifferentiableOn.add
      · refine ((differentiable_id.sub_const 1).mul (Differentiable.fun_sum fun n _ => ?_)).differentiableOn
        by_cases hn : n = 0
        · simp only [hn, ite_true]; exact differentiable_const _
        · simp only [hn, ite_false]
          exact differentiable_natCast_cpow_neg n hn
      · exact (fun z _ => (((differentiableAt_const _).sub differentiableAt_id).const_cpow
          (Or.inl hK0)).differentiableWithinAt)
    · have hsum := (tsum_rpow_tail_le (σ := 1 / 4) hK (by norm_num)).1
      refine differentiableOn_tsum_of_summable_norm (u := fun k : ℕ =>
          (R + 1) * R * ((k + K : ℕ) : ℝ) ^ (-(1 / 4 : ℝ) - 1)) (hsum.mul_left _)
        (fun k => (emc_differentiable (by omega)).differentiableOn) hUo ?_
      intro k z hz
      have hz1 : 1 / 4 < z.re := hz.1
      have hz0 : 0 ≤ z.re := by linarith
      have hzR : ‖z‖ ≤ R := by
        have := hz.2; simp only [Metric.mem_ball, dist_zero_right] at this; exact this.le
      have hkK : (1 : ℝ) ≤ ((k + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + K)
      refine le_trans (emc_norm_le hz0 (by omega)) ?_
      have h1 : ‖z - 1‖ ≤ R + 1 := by
        have := norm_sub_le z 1; simp at this; linarith
      have h2 : ((k + K : ℕ) : ℝ) ^ (-z.re - 1) ≤ ((k + K : ℕ) : ℝ) ^ (-(1 / 4 : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_le hkK (by linarith)
      exact mul_le_mul (mul_le_mul h1 hzR (norm_nonneg _) (by positivity)) h2
        (Real.rpow_nonneg (by positivity) _) (by positivity)
  have hV : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have hEq : riemannZeta₁ =ᶠ[nhds 2] Zrep K := by
    filter_upwards [hV] with z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
    have hzs : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have e : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp
    rw [e, zeta_rep_of_one_lt hz hK, Zrep]
  exact hL.eqOn_of_preconnected_of_eventuallyEq hH hUc h2U hEq hsU

/-- **Growth of `(s-1)ζ(s)`** (the entire `riemannZeta₁`), `1/2 ≤ σ ≤ 2`, `K = ⌈|t|⌉ + 3`. -/
theorem zeta₁_norm_le {s : ℂ} (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖riemannZeta₁ s‖ ≤ (‖s - 1‖ + 1) * ((⌈|s.im|⌉₊ + 3 : ℕ) : ℝ) ^ max (1 - s.re) 0 *
      (Real.log ((⌈|s.im|⌉₊ + 3 : ℕ) : ℝ) + 4) := by
  set K : ℕ := ⌈|s.im|⌉₊ + 3 with hK
  set σ := s.re with hσ
  have hK1 : 1 ≤ K := by omega
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hσ0 : 0 < σ := by linarith
  rw [zeta₁_eq_Zrep hK1 (by linarith), Zrep]
  set A : ℝ := (K : ℝ) ^ max (1 - σ) 0 with hA
  have hA1 : 1 ≤ A := Real.one_le_rpow hKr (le_max_right _ _)
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hKr
  -- finite part
  have hfin : ‖∑ n ∈ range K, (if n = 0 then 0 else (n : ℂ) ^ (-s))‖ ≤ A * (1 + Real.log K) := by
    refine le_trans (norm_sum_le _ _) ?_
    have hle : ∀ n ∈ range K, ‖(if n = 0 then 0 else (n : ℂ) ^ (-s))‖ ≤
        if n ≠ 0 then (n : ℝ) ^ (-σ) else 0 := by
      intro n _
      by_cases hn : n = 0
      · simp [hn]
      · rw [ite_eq_right hn, if_pos hn, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        simp [hσ]
    refine le_trans (Finset.sum_le_sum hle) ?_
    rw [← Finset.sum_filter]
    refine le_trans ?_ (sum_rpow_neg_le K hσ0.le)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_Icc]; omega
    · intro _ _ _; positivity
  -- `K^{1-s}`
  have hKs : ‖(K : ℂ) ^ (1 - s)‖ ≤ A := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    simp only [sub_re, one_re]
    exact Real.rpow_le_rpow_of_exponent_le hKr (le_max_left _ _)
  -- tail
  obtain ⟨hsumK, htailK⟩ := tsum_rpow_tail_le hK1 hσ0
  have hbd : ∀ k : ℕ, ‖emc (k + K) s‖ ≤ ‖s - 1‖ * ‖s‖ * ((k + K : ℕ) : ℝ) ^ (-σ - 1) :=
    fun k => emc_norm_le hσ0.le (by omega)
  have hsumN : Summable (fun k : ℕ => ‖emc (k + K) s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd (hsumK.mul_left _)
  have hs_le : ‖s‖ ≤ K := by
    have : ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
    have hc := Nat.le_ceil |s.im|
    rw [hK]; push_cast
    have : |s.re| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    linarith
  have htail : ‖∑' k : ℕ, emc (k + K) s‖ ≤ 3 * ‖s - 1‖ * A := by
    refine le_trans (norm_tsum_le_tsum_norm hsumN) ?_
    refine le_trans (hsumN.tsum_le_tsum hbd (hsumK.mul_left _)) ?_
    rw [tsum_mul_left]
    have hinv : 1 + 1 / σ ≤ 3 := by
      have : 1 / σ ≤ 2 := by rw [div_le_iff₀ hσ0]; linarith
      linarith
    have hKpow : (K : ℝ) * (K : ℝ) ^ (-σ) = (K : ℝ) ^ (1 - σ) := by
      rw [show 1 - σ = 1 + (-σ) by ring, Real.rpow_add (by positivity), Real.rpow_one]
    have hmax : (K : ℝ) ^ (1 - σ) ≤ A := Real.rpow_le_rpow_of_exponent_le hKr (le_max_left _ _)
    calc ‖s - 1‖ * ‖s‖ * ∑' k : ℕ, ((k + K : ℕ) : ℝ) ^ (-σ - 1)
        ≤ ‖s - 1‖ * ‖s‖ * ((1 + 1 / σ) * (K : ℝ) ^ (-σ)) :=
          mul_le_mul_of_nonneg_left htailK (by positivity)
      _ ≤ ‖s - 1‖ * K * (3 * (K : ℝ) ^ (-σ)) := by gcongr
      _ = 3 * ‖s - 1‖ * ((K : ℝ) * (K : ℝ) ^ (-σ)) := by ring
      _ ≤ 3 * ‖s - 1‖ * A := by rw [hKpow]; gcongr
  have hn1 : 0 ≤ ‖s - 1‖ := norm_nonneg _
  calc _ ≤ ‖(s - 1) * ∑ n ∈ range K, (if n = 0 then 0 else (n : ℂ) ^ (-s))‖ +
        ‖(K : ℂ) ^ (1 - s)‖ + ‖∑' k : ℕ, emc (k + K) s‖ := norm_add₃_le
    _ ≤ ‖s - 1‖ * (A * (1 + Real.log K)) + A + 3 * ‖s - 1‖ * A := by
        rw [norm_mul]; gcongr
    _ ≤ (‖s - 1‖ + 1) * A * (Real.log K + 4) := by nlinarith

end Zeta

end

end SignedOne

#print axioms SignedOne.LFunction_norm_le
#print axioms SignedOne.zeta₁_norm_le
