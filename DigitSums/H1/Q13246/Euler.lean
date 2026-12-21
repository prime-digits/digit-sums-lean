import Mathlib
import DigitSums.H1.Q13206.Spec
import DigitSums.H1.Q13246.Defs

open Real
noncomputable section
namespace DigitSums.H1.Q13246

lemma mem_intcompl (x : ℝ) (hx : ∀ k : ℤ, x ≠ k) : (x : ℂ) ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  exact hx n (by exact_mod_cast hn.symm)

lemma real_cot_series (x : ℝ) (hx : ∀ k : ℤ, x ≠ k) :
    π * Real.cos (π * x) / Real.sin (π * x) - 1 / x =
      ∑' n : ℕ, (1 / (x - (n + 1)) + 1 / (x + (n + 1))) := by
  have h := cot_series_rep' (mem_intcompl x hx)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_tsum]
  push_cast
  rw [← h, Complex.cot]
  ring

lemma real_cot_summable (x : ℝ) (hx : ∀ k : ℤ, x ≠ k) :
    Summable (fun n : ℕ => (1 / (x - (n + 1)) + 1 / (x + (n + 1)))) := by
  have h := summable_cotTerm (mem_intcompl x hx)
  rw [← Complex.summable_ofReal]
  convert h using 2
  push_cast
  rfl

/-- gap to the integers -/
lemma gap (x : ℝ) (hx : ∀ k : ℤ, x ≠ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℤ, c ≤ |x - k| := by
  have h0 : 0 < Int.fract x := Int.fract_pos.mpr (fun h => hx _ (by rw [h]))
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  refine ⟨min (Int.fract x) (1 - Int.fract x), lt_min h0 (by linarith), fun k => ?_⟩
  have hf : Int.fract x = x - ⌊x⌋ := rfl
  by_cases hk : k ≤ ⌊x⌋
  · have : (k : ℝ) ≤ ⌊x⌋ := by exact_mod_cast hk
    calc min (Int.fract x) (1 - Int.fract x) ≤ Int.fract x := min_le_left _ _
      _ ≤ x - k := by linarith
      _ ≤ |x - k| := le_abs_self _
  · have : (⌊x⌋ : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : ⌊x⌋ + 1 ≤ k)
    calc min (Int.fract x) (1 - Int.fract x) ≤ 1 - Int.fract x := min_le_right _ _
      _ ≤ k - x := by linarith
      _ ≤ |x - k| := by rw [abs_sub_comm]; exact le_abs_self _

lemma summable_sq_int (a : ℝ) : Summable (fun k : ℤ => 1 / (a + k) ^ 2) := by
  have := (Real.summable_one_div_int_add_rpow a 2).mpr (by norm_num)
  refine this.congr (fun k => ?_)
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, add_comm]

lemma summable_sq_nat_pos (a : ℝ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    Summable (fun n : ℕ => 1 / (a + s * ((n : ℝ) + 1)) ^ 2) := by
  have h := (summable_sq_int a).comp_injective
    (i := fun n : ℕ => s * ((n : ℤ) + 1)) (by
      intro m n hmn
      rcases hs with rfl | rfl <;> simp at hmn <;> omega)
  refine h.congr (fun n => ?_)
  simp

lemma bound_aux (A B : ℝ) (hA : 0 < A) (h : A ≤ 2 * B) : 1 / B ^ 2 ≤ 4 * (1 / A ^ 2) := by
  have hB : 0 < B := by linarith
  rw [div_le_iff₀ (by positivity)]
  have h3 : A ^ 2 ≤ 4 * B ^ 2 := by nlinarith
  field_simp
  linarith

lemma euler_sq (x : ℝ) (hx : ∀ k : ℤ, x ≠ k) :
    HasSum (fun m : ℤ => 1 / (x + m) ^ 2) (π ^ 2 / Real.sin (π * x) ^ 2) := by
  obtain ⟨c, hc, hgap⟩ := gap x hx
  set t : Set ℝ := Metric.ball x (c / 2) with ht
  have hball : ∀ y ∈ t, ∀ k : ℤ, |x - k| / 2 ≤ |y - k| := by
    intro y hy k
    rw [ht, Metric.mem_ball, Real.dist_eq] at hy
    have h1 := hgap k
    have h2 : |x - k| ≤ |y - k| + |x - y| := by
      calc |x - k| = |(y - k) + (x - y)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_sub_comm] at hy
    linarith
  have hne : ∀ y ∈ t, ∀ k : ℤ, y - k ≠ 0 := by
    intro y hy k h
    have := hball y hy k
    rw [h, abs_zero] at this
    have := hgap k
    have : 0 < |x - k| := lt_of_lt_of_le hc this
    linarith
  have hball1 : ∀ y ∈ t, ∀ n : ℕ, |x - ((n : ℝ) + 1)| / 2 ≤ |y - ((n : ℝ) + 1)| := by
    intro y hy n
    have := hball y hy ((n : ℤ) + 1)
    push_cast at this
    exact this
  have hball2 : ∀ y ∈ t, ∀ n : ℕ, |x - (-((n : ℝ) + 1))| / 2 ≤ |y + ((n : ℝ) + 1)| := by
    intro y hy n
    have := hball y hy (-((n : ℤ) + 1))
    have c : (((-((n : ℤ) + 1) : ℤ)) : ℝ) = -((n : ℝ) + 1) := by push_cast; ring
    rw [c, sub_neg_eq_add y] at this
    exact this
  let g : ℕ → ℝ → ℝ := fun n y => 1 / (y - (n + 1)) + 1 / (y + (n + 1))
  let g' : ℕ → ℝ → ℝ := fun n y => -(1 / (y - (n + 1)) ^ 2) - 1 / (y + (n + 1)) ^ 2
  have sA : Summable (fun n : ℕ => 1 / (x - ((n : ℝ) + 1)) ^ 2) :=
    (summable_sq_nat_pos x (-1) (by simp)).congr (fun n => by simp [sub_eq_add_neg])
  have sB : Summable (fun n : ℕ => 1 / (x + ((n : ℝ) + 1)) ^ 2) :=
    (summable_sq_nat_pos x 1 (by simp)).congr (fun n => by simp)
  let u : ℕ → ℝ := fun n => 4 * (1 / (x - ((n : ℝ) + 1)) ^ 2) + 4 * (1 / (x + ((n : ℝ) + 1)) ^ 2)
  have hu : Summable u := (sA.mul_left 4).add (sB.mul_left 4)
  have hg : ∀ n y, y ∈ t → HasDerivAt (g n) (g' n y) y := by
    intro n y hy
    have h1 : y - ((n : ℝ) + 1) ≠ 0 := by
      intro h; apply hne y hy ((n : ℤ) + 1); push_cast; linarith
    have h2' : y + ((n : ℝ) + 1) ≠ 0 := by
      intro h; apply hne y hy (-((n : ℤ) + 1)); push_cast; linarith
    have d1 : HasDerivAt (fun y : ℝ => y - ((n : ℝ) + 1)) 1 y := (hasDerivAt_id y).sub_const _
    have d2 : HasDerivAt (fun y : ℝ => y + ((n : ℝ) + 1)) 1 y := (hasDerivAt_id y).add_const _
    have := (d1.inv h1).add (d2.inv h2')
    simp only [g, one_div]
    refine this.congr_deriv ?_
    simp only [g', one_div]
    ring
  have hg' : ∀ n y, y ∈ t → ‖g' n y‖ ≤ u n := by
    intro n y hy
    have e1 := hball1 y hy n
    have e2 := hball2 y hy n
    have p1 : 0 < |x - ((n : ℝ) + 1)| := lt_of_lt_of_le hc (by simpa using hgap ((n : ℤ) + 1))
    have p2 : 0 < |x - (-((n : ℝ) + 1))| :=
      lt_of_lt_of_le hc (by simpa using hgap (-((n : ℤ) + 1)))
    have b1 := bound_aux _ _ p1 (by linarith : |x - ((n : ℝ) + 1)| ≤ 2 * |y - ((n : ℝ) + 1)|)
    have b2 := bound_aux _ _ p2 (by linarith : |x - (-((n : ℝ) + 1))| ≤ 2 * |y + ((n : ℝ) + 1)|)
    rw [sq_abs, sq_abs] at b1 b2
    have r2 : (x - (-((n : ℝ) + 1))) ^ 2 = (x + ((n : ℝ) + 1)) ^ 2 := by ring
    rw [r2] at b2
    simp only [g', u]
    rw [Real.norm_eq_abs, abs_le]
    have q1 : 0 ≤ 1 / (y - ((n : ℝ) + 1)) ^ 2 := by positivity
    have q2 : 0 ≤ 1 / (y + ((n : ℝ) + 1)) ^ 2 := by positivity
    constructor <;> linarith
  have hx0 : x ∈ t := Metric.mem_ball_self (by linarith)
  have hder := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball x (c / 2)).isPreconnected hg hg' hx0 (real_cot_summable x hx) hx0
  have hsin : Real.sin (π * x) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
    have h3 : π * (n : ℝ) = π * x := by rw [mul_comm]; exact hn
    exact hx n (mul_left_cancel₀ Real.pi_ne_zero h3).symm
  have hF : HasDerivAt (fun z : ℝ => π * Real.cos (π * z) / Real.sin (π * z) - 1 / z)
      (-(π ^ 2 / Real.sin (π * x) ^ 2) + 1 / x ^ 2) x := by
    have hx0' : x ≠ 0 := by simpa using hx 0
    have a1 : HasDerivAt (fun z : ℝ => π * Real.cos (π * z)) (π * (-Real.sin (π * x) * π)) x := by
      have := ((hasDerivAt_id x).const_mul π).cos
      simpa using this.const_mul π
    have a2 : HasDerivAt (fun z : ℝ => Real.sin (π * z)) (Real.cos (π * x) * π) x := by
      have := ((hasDerivAt_id x).const_mul π).sin
      simpa using this
    have a3 := (a1.div a2 hsin).sub (hasDerivAt_inv hx0')
    simp only [one_div]
    refine a3.congr_deriv ?_
    field_simp
    linear_combination (-(π ^ 2 * x ^ 2)) * Real.sin_sq_add_cos_sq (π * x)
  have hF' : HasDerivAt (fun z : ℝ => ∑' n, g n z)
      (-(π ^ 2 / Real.sin (π * x) ^ 2) + 1 / x ^ 2) x := by
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx0] with z hz
    have hz' : ∀ k : ℤ, z ≠ k := fun k h => hne z hz k (by rw [h]; ring)
    exact (real_cot_series z hz').symm
  have heq := hder.unique hF'
  have hsum : ∑' n, g' n x = -(∑' n : ℕ, 1 / (x - ((n : ℝ) + 1)) ^ 2) -
      ∑' n : ℕ, 1 / (x + ((n : ℝ) + 1)) ^ 2 :=
    (sA.neg.hasSum.sub sB.hasSum).tsum_eq.trans (by rw [tsum_neg])
  rw [hsum] at heq
  set A := ∑' n : ℕ, 1 / (x - ((n : ℝ) + 1)) ^ 2
  set B := ∑' n : ℕ, 1 / (x + ((n : ℝ) + 1)) ^ 2
  have hf2 : HasSum (fun n : ℕ => 1 / (x + ((-((n : ℤ) + 1) : ℤ) : ℝ)) ^ 2) A := by
    have e : ∀ n : ℕ, 1 / (x + ((-((n : ℤ) + 1) : ℤ) : ℝ)) ^ 2 = 1 / (x - ((n : ℝ) + 1)) ^ 2 := by
      intro n; push_cast; ring
    simp only [e]
    exact sA.hasSum
  let F : ℕ → ℝ := fun n => 1 / (x + ((n : ℤ) : ℝ)) ^ 2
  have hf1' : HasSum (fun n : ℕ => F (n + 1)) B := by
    have e : ∀ n : ℕ, F (n + 1) = 1 / (x + ((n : ℝ) + 1)) ^ 2 := by
      intro n; simp only [F]; push_cast; ring
    simp only [e]
    exact sB.hasSum
  have hf1 : HasSum F (B + ∑ i ∈ Finset.range 1, F i) := (hasSum_nat_add_iff 1).mp hf1'
  have hall : HasSum (fun m : ℤ => 1 / (x + m) ^ 2) ((B + ∑ i ∈ Finset.range 1, F i) + A) :=
    HasSum.of_nat_of_neg_add_one hf1 hf2
  have hval : π ^ 2 / Real.sin (π * x) ^ 2 = (B + ∑ i ∈ Finset.range 1, F i) + A := by
    simp only [Finset.sum_range_one, F]
    push_cast
    simp only [add_zero]
    linarith
  rw [hval]
  exact hall

lemma wgt_sq_eq (b : ℕ) (hb : 1 ≤ b) (j : ℕ) (y : ℝ) (hy : ∀ k : ℤ, y ≠ k) :
    DigitSums.H1.Q13206.Spec.wgt b j y ^ 2 = Real.sin (π * y) ^ 2 / ((b : ℝ) ^ 2 * Real.sin (π * ((y + j) / b)) ^ 2) := by
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hxj : ∀ k : ℤ, (y + j) / b ≠ k := by
    intro k hk
    apply hy (b * k - j)
    push_cast
    field_simp at hk
    linarith
  have hs : Real.sin (π * ((y + j) / b)) ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h
    have h3 : π * (n : ℝ) = π * ((y + j) / b) := by rw [mul_comm]; exact hn
    exact hxj n (mul_left_cancel₀ Real.pi_ne_zero h3).symm
  rw [DigitSums.H1.Q13206.Spec.wgt, if_neg hs, DigitSums.H1.Q13206.Spec.zf,
    DigitSums.H1.Q13206.Spec.zf]
  rw [div_pow, mul_pow, sq_abs, sq_abs]

lemma wgt_sq_hasSum_unit (b : ℕ) (hb : 1 ≤ b) (j : ℕ) (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) :
    HasSum (fun m : ℤ => qk y ((j : ℤ) + m * b)) (DigitSums.H1.Q13206.Spec.wgt b j y ^ 2) := by
  have hy : ∀ k : ℤ, y ≠ k := by
    intro k hk
    have h1 : (0 : ℝ) < k := by rw [← hk]; exact hy0
    have h2 : (k : ℝ) < 1 := by rw [← hk]; exact hy1
    have h1' : 0 < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    omega
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hbpos : (0 : ℝ) < b := by positivity
  have hxj : ∀ k : ℤ, (y + j) / b ≠ k := by
    intro k hk
    apply hy (b * k - j)
    push_cast
    field_simp at hk
    linarith
  have h := euler_sq ((y + j) / b) hxj
  have h2 := h.mul_left (Real.sin (π * y) ^ 2 / (π ^ 2 * (b : ℝ) ^ 2))
  rw [wgt_sq_eq b hb j y hy]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hsx : Real.sin (π * ((y + j) / b)) ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h0
    have h3 : π * (n : ℝ) = π * ((y + j) / b) := by rw [mul_comm]; exact hn
    exact hxj n (mul_left_cancel₀ Real.pi_ne_zero h3).symm
  convert h2 using 1
  · ext m
    have hne : y + j + m * b ≠ 0 := by
      intro h0
      apply hy (-(j : ℤ) - m * b)
      push_cast
      linarith
    have hne' : y + (j + m * b) ≠ 0 := by rwa [← add_assoc]
    have : (y + j) / b + m = (y + (j + m * b)) / b := by field_simp; ring
    simp only [qk]
    push_cast
    rw [this]
    field_simp
  · field_simp

lemma sin_sq_add_int (x : ℝ) (n : ℤ) : Real.sin (π * (x + n)) ^ 2 = Real.sin (π * x) ^ 2 := by
  have : π * (x + n) = π * x + n * π := by ring
  rw [this, Real.sin_add_int_mul_pi, mul_pow]
  rcases Int.even_or_odd n with h | h <;> simp [h.neg_one_zpow]

lemma fract_nonint (y : ℝ) (hy : ∀ k : ℤ, y ≠ k) : ∀ k : ℤ, Int.fract y ≠ k := by
  intro k hk
  apply hy (⌊y⌋ + k)
  have : Int.fract y = y - ⌊y⌋ := rfl
  push_cast
  linarith

lemma wgt_sq_shift (b : ℕ) (hb : 1 ≤ b) (j j' : ℕ) (t : ℤ) (y : ℝ) (hy : ∀ k : ℤ, y ≠ k)
    (h : (j : ℤ) + ⌊y⌋ = j' + b * t) :
    DigitSums.H1.Q13206.Spec.wgt b j y ^ 2 =
      DigitSums.H1.Q13206.Spec.wgt b j' (Int.fract y) ^ 2 := by
  rw [wgt_sq_eq b hb j y hy, wgt_sq_eq b hb j' _ (fract_nonint y hy)]
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hf : y = Int.fract y + ⌊y⌋ := by have : Int.fract y = y - ⌊y⌋ := rfl; linarith
  have hh : (j : ℝ) + ⌊y⌋ = j' + b * t := by exact_mod_cast h
  have e1 : (y + j) / b = (Int.fract y + j') / b + t := by
    field_simp
    linarith
  have e2 : Real.sin (π * y) ^ 2 = Real.sin (π * Int.fract y) ^ 2 := by
    conv_lhs => rw [hf]
    exact sin_sq_add_int _ _
  rw [e1, e2, sin_sq_add_int]

lemma wgt_sq_perm (b : ℕ) (hb : 1 ≤ b) (y : ℝ) (hy : ∀ k : ℤ, y ≠ k) :
    ∃ σ : Equiv.Perm (Fin b), ∀ j : Fin b,
      DigitSums.H1.Q13206.Spec.wgt b (j : ℕ) y ^ 2 =
        DigitSums.H1.Q13206.Spec.wgt b ((σ j : Fin b) : ℕ) (Int.fract y) ^ 2 := by
  haveI : NeZero b := ⟨by omega⟩
  have hbZ : (0 : ℤ) < b := by exact_mod_cast hb
  have hr0 : 0 ≤ ⌊y⌋ % (b : ℤ) := Int.emod_nonneg _ hbZ.ne'
  have hr1 : ⌊y⌋ % (b : ℤ) < b := Int.emod_lt_of_pos _ hbZ
  have hrN : ((⌊y⌋ % (b : ℤ)).toNat : ℤ) = ⌊y⌋ % (b : ℤ) := Int.toNat_of_nonneg hr0
  let r : Fin b := ⟨(⌊y⌋ % (b : ℤ)).toNat, by omega⟩
  refine ⟨Equiv.addRight r, fun j => ?_⟩
  have hv : ((Equiv.addRight r j : Fin b) : ℕ) = ((j : ℕ) + r.val) % b := by
    simp [Fin.val_add]
  apply wgt_sq_shift b hb _ _ (((j : ℤ) + r.val) / b + ⌊y⌋ / b) y hy
  rw [hv]
  have hrv : (r.val : ℤ) = ⌊y⌋ % (b : ℤ) := hrN
  have e1 := Int.emod_add_mul_ediv ((j : ℤ) + r.val) b
  have e2 := Int.emod_add_mul_ediv ⌊y⌋ b
  have hc : ((((j : ℕ) + r.val) % b : ℕ) : ℤ) = ((j : ℤ) + r.val) % b := by push_cast; rfl
  rw [hc]
  nlinarith [e1, e2, hrv]

end DigitSums.H1.Q13246
end
