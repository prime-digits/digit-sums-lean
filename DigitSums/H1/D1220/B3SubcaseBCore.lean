import Mathlib
open Finset
noncomputable section
namespace D1220.B3

/-- distance to the nearest integer -/
def d1 (x : ℝ) : ℝ := |x - round x|

/-- `e(t) = exp(2π i t)` (same expression as `SpecB1B5.ePhase`). -/
def ep (t : ℝ) : ℂ := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

theorem d1_nonneg (x : ℝ) : 0 ≤ d1 x := abs_nonneg _
theorem d1_le_half (x : ℝ) : d1 x ≤ 1 / 2 := by
  unfold d1; exact abs_sub_round x
theorem d1_le_abs (x : ℝ) (k : ℤ) : d1 x ≤ |x - k| := round_le x k
theorem d1_add_int (x : ℝ) (k : ℤ) : d1 (x + k) = d1 x := by
  unfold d1; rw [round_add_intCast]; push_cast; congr 1; ring
theorem d1_neg_le (x : ℝ) : d1 (-x) ≤ d1 x := by
  have := d1_le_abs (-x) (-(round x))
  refine this.trans (le_of_eq ?_)
  unfold d1; push_cast; rw [← abs_neg]; ring_nf
theorem d1_neg (x : ℝ) : d1 (-x) = d1 x := by
  refine le_antisymm (d1_neg_le x) ?_
  simpa using d1_neg_le (-x)
theorem d1_le_add (x y : ℝ) : d1 x ≤ d1 (x + y) + |y| := by
  have h := d1_le_abs x (round (x + y))
  have h2 : |x - round (x + y)| ≤ |x + y - round (x + y)| + |y| := by
    have : x - round (x + y) = (x + y - round (x + y)) + (-y) := by ring
    rw [this]; exact (abs_add_le _ _).trans (by rw [abs_neg])
  exact h.trans h2
theorem d1_sub_le (x y : ℝ) : d1 x - |y| ≤ d1 (x + y) := by linarith [d1_le_add x y]

theorem ep_add (x y : ℝ) : ep (x + y) = ep x * ep y := by
  unfold ep; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem ep_int (k : ℤ) : ep (k : ℝ) = 1 := by
  unfold ep
  have : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]
theorem ep_sub_round (x : ℝ) : ep x = ep (x - round x) := by
  have : x = (x - round x) + ((round x : ℤ) : ℝ) := by ring
  conv_lhs => rw [this]
  rw [ep_add, ep_int, mul_one]
theorem norm_ep (t : ℝ) : ‖ep t‖ = 1 := by
  unfold ep; rw [Complex.norm_exp_ofReal_mul_I]

/-- `|e(x) - 1| ≥ 4 ‖x‖`. -/
theorem four_d1_le_norm_ep_sub_one (x : ℝ) : 4 * d1 x ≤ ‖ep x - 1‖ := by
  set y := x - round x with hy
  have hyd : d1 x = |y| := rfl
  rw [ep_sub_round, hyd]
  have hy2 : |y| ≤ 1 / 2 := by rw [← hyd]; exact d1_le_half x
  unfold ep
  have e1 : ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I = Complex.I * ((2 * Real.pi * y : ℝ) : ℂ) := mul_comm _ _
  rw [e1, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [Real.norm_eq_abs, abs_mul, abs_two]
  have h3 : 2 * |y| ≤ |Real.sin (2 * Real.pi * y / 2)| := by
    have e2 : 2 * Real.pi * y / 2 = Real.pi * y := by ring
    rw [e2]
    have hp := Real.pi_pos
    have hz0 : 0 ≤ |y| := abs_nonneg y
    have hs : |Real.sin (Real.pi * y)| = Real.sin (Real.pi * |y|) := by
      rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by rw [← h]; positivity)
          (by rw [← h]; nlinarith [abs_le.mp hy2]))]
      · rw [h, mul_neg, Real.sin_neg]
        have hs0 : 0 ≤ Real.sin (Real.pi * -y) := Real.sin_nonneg_of_nonneg_of_le_pi
          (by rw [← h]; positivity) (by rw [← h]; nlinarith [abs_le.mp hy2])
        rw [mul_neg, Real.sin_neg] at hs0
        rw [abs_of_nonpos (by linarith)]
    rw [hs]
    have := Real.mul_le_sin (x := Real.pi * |y|) (by positivity) (by nlinarith [abs_le.mp hy2])
    have e5 : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by field_simp
    linarith
  linarith

/-- Geometric sum: `2 ‖γ‖ · |Σ_{t<k} e(γ t)| ≤ 1`, and trivially `≤ k`. -/
theorem geom_sum_ep (γ : ℝ) (k : ℕ) :
    2 * d1 γ * ‖∑ t ∈ range k, ep (γ * t)‖ ≤ 1 ∧ ‖∑ t ∈ range k, ep (γ * t)‖ ≤ k := by
  constructor
  · rcases (d1_nonneg γ).eq_or_lt with h | h
    · rw [← h]; simp
    · have hne : ep γ ≠ 1 := by
        intro h1
        have := four_d1_le_norm_ep_sub_one γ
        rw [h1, sub_self, norm_zero] at this; linarith
      have hz : ∀ t : ℕ, ep (γ * t) = ep γ ^ t := by
        intro t
        induction t with
        | zero => simp [ep]
        | succ t ih =>
          rw [Nat.cast_succ, mul_add, mul_one, ep_add, ih, pow_succ]
      simp_rw [hz]
      rw [geom_sum_eq hne, norm_div, norm_sub_rev (ep γ ^ k) 1]
      have h4 := four_d1_le_norm_ep_sub_one γ
      have hn : 0 < ‖ep γ - 1‖ := by linarith
      have h5 : ‖1 - ep γ ^ k‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow, norm_ep, one_pow, norm_one]; norm_num
      rw [← mul_div_assoc, div_le_one hn]
      have hd := d1_nonneg γ
      nlinarith
  · refine (norm_sum_le _ _).trans ?_
    simp [norm_ep]

/-- tail of `Σ 1/j²`: `Σ_{j=m+1}^{J} 1/j² ≤ 1/m - 1/J` for `1 ≤ m ≤ J`. -/
theorem tail_inv_sq (m : ℕ) (hm : 1 ≤ m) (J : ℕ) (hJ : m ≤ J) :
    ∑ j ∈ Finset.Ioc m J, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / (J : ℝ) := by
  induction J, hJ using Nat.le_induction with
  | base => simp
  | succ J hJ ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
    have h : (1 : ℝ) / ((J + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (J : ℝ) - 1 / ((J + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- The layer sum: for `B > 0`, `δ > 0`, `Σ_{j=1}^{J} min(B, 1/(2 j δ))² ≤ B² + B/δ`... -/
theorem layer_sum (B δ : ℝ) (hB : 0 < B) (hδ : 0 < δ) (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, (min B (1 / (2 * j * δ))) ^ 2 ≤ B ^ 2 + B / δ := by
  set j0 : ℕ := ⌈1 / (2 * δ * B)⌉₊ with hj0
  have hj0r : (j0 : ℝ) < 1 / (2 * δ * B) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hj0ge : 1 / (2 * δ * B) ≤ j0 := Nat.le_ceil _
  have hj0pos : 0 < j0 := Nat.ceil_pos.2 (by positivity)
  have hj0R : (0 : ℝ) < j0 := by exact_mod_cast hj0pos
  set G : ℕ → ℝ := fun j => (min B (1 / (2 * j * δ))) ^ 2 with hG
  have hG0 : ∀ j, 0 ≤ G j := fun j => sq_nonneg _
  have hG1 : ∀ j, G j ≤ B ^ 2 := fun j => by
    simp only [hG]
    rcases le_total B (1 / (2 * j * δ)) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      have h0 : 0 ≤ 1 / (2 * (j : ℝ) * δ) := by positivity
      exact pow_le_pow_left₀ h0 h 2 |>.trans (by nlinarith)
  have hG2 : ∀ j : ℕ, 1 ≤ j → G j ≤ (1 / (4 * δ ^ 2)) * (1 / (j : ℝ) ^ 2) := fun j hj => by
    simp only [hG]
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have h0 : 0 ≤ min B (1 / (2 * j * δ)) := le_min hB.le (by positivity)
    calc (min B (1 / (2 * j * δ))) ^ 2 ≤ (1 / (2 * j * δ)) ^ 2 :=
          pow_le_pow_left₀ h0 (min_le_right _ _) 2
      _ = _ := by field_simp; ring
  have hsub : Finset.Icc 1 J ⊆ Finset.Icc 1 j0 ∪ Finset.Ioc j0 J := by
    intro j hj
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc] at hj ⊢
    by_cases h : j ≤ j0
    · left; exact ⟨hj.1, h⟩
    · right; exact ⟨by omega, hj.2⟩
  have hs1 : ∑ j ∈ Finset.Icc 1 j0, G j ≤ B ^ 2 / (2 * δ * B) + B ^ 2 := by
    calc ∑ j ∈ Finset.Icc 1 j0, G j ≤ ∑ j ∈ Finset.Icc 1 j0, B ^ 2 := Finset.sum_le_sum fun j _ => hG1 j
      _ = j0 * B ^ 2 := by simp
      _ ≤ (1 / (2 * δ * B) + 1) * B ^ 2 := mul_le_mul_of_nonneg_right hj0r.le (by positivity)
      _ = _ := by ring
  have hs2 : ∑ j ∈ Finset.Ioc j0 J, G j ≤ B / (2 * δ) := by
    by_cases hJ : j0 ≤ J
    · calc ∑ j ∈ Finset.Ioc j0 J, G j
          ≤ ∑ j ∈ Finset.Ioc j0 J, (1 / (4 * δ ^ 2)) * (1 / (j : ℝ) ^ 2) :=
            Finset.sum_le_sum fun j hj => hG2 j (by simp only [Finset.mem_Ioc] at hj; omega)
        _ = (1 / (4 * δ ^ 2)) * ∑ j ∈ Finset.Ioc j0 J, (1 : ℝ) / (j : ℝ) ^ 2 := by rw [Finset.mul_sum]
        _ ≤ (1 / (4 * δ ^ 2)) * (1 / (j0 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have := tail_inv_sq j0 hj0pos J hJ
            have : 0 ≤ 1 / (J : ℝ) := by positivity
            linarith
        _ ≤ (1 / (4 * δ ^ 2)) * (2 * δ * B) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ hj0R]
            have := hj0ge
            rw [div_le_iff₀ (by positivity)] at this
            nlinarith
        _ = _ := by field_simp; ring
    · rw [Finset.Ioc_eq_empty (by omega)]; simp; positivity
  calc ∑ j ∈ Finset.Icc 1 J, G j
      ≤ ∑ j ∈ Finset.Icc 1 j0 ∪ Finset.Ioc j0 J, G j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hG0 j
    _ = ∑ j ∈ Finset.Icc 1 j0, G j + ∑ j ∈ Finset.Ioc j0 J, G j :=
        Finset.sum_union (by
          rw [Finset.disjoint_left]; intro j h1 h2
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega)
    _ ≤ _ := by
        have e : B ^ 2 / (2 * δ * B) = B / (2 * δ) := by field_simp
        rw [e] at hs1
        have e2 : B / δ = B / (2 * δ) + B / (2 * δ) := by field_simp; ring
        linarith

theorem floor_bounds (d δ : ℝ) (hd : 0 ≤ d) (hδ : 0 < δ) :
    (⌊d / δ⌋₊ : ℝ) * δ ≤ d ∧ d < ((⌊d / δ⌋₊ : ℝ) + 1) * δ := by
  constructor
  · have := Nat.floor_le (div_nonneg hd hδ.le)
    rwa [le_div_iff₀ hδ] at this
  · have := Nat.lt_floor_add_one (d / δ)
    rwa [div_lt_iff₀ hδ] at this

theorem d1_sub_le_abs (x y : ℝ) : d1 (x - y) ≤ |(x - round x) - (y - round y)| := by
  have := d1_le_abs (x - y) (round x - round y)
  refine this.trans (le_of_eq ?_)
  push_cast; congr 1; ring

/-- **Separated points** (ℓ² sum): if the points `x_i` are `δ`-separated modulo `1`, `f_i ≤ B`
and `‖x_i‖ f_i ≤ 1/2`, then `Σ f_i² ≤ 4B² + 2B/δ`. -/
theorem sep_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (x f : ι → ℝ) (B δ : ℝ) (hB : 0 < B) (hδ : 0 < δ)
    (hf0 : ∀ i, 0 ≤ f i) (hfB : ∀ i ∈ s, f i ≤ B) (hfd : ∀ i ∈ s, d1 (x i) * f i ≤ 1 / 2)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ d1 (x i - x j)) :
    ∑ i ∈ s, f i ^ 2 ≤ 4 * B ^ 2 + 2 * B / δ := by
  classical
  set J : ℕ := ⌊(1 / 2) / δ⌋₊ with hJ
  let φ : ι → ℕ × Bool := fun i => (⌊d1 (x i) / δ⌋₊, decide (0 ≤ x i - round (x i)))
  let G : ℕ × Bool → ℝ := fun p => if p.1 = 0 then B ^ 2 else (min B (1 / (2 * p.1 * δ))) ^ 2
  have hφinj : Set.InjOn φ s := by
    intro i hi j hj hij
    by_contra hne
    have h1 := hsep i hi j hj hne
    have h2 := d1_sub_le_abs (x i) (x j)
    simp only [φ, Prod.mk.injEq] at hij
    obtain ⟨hfl, hsg⟩ := hij
    set yi := x i - round (x i)
    set yj := x j - round (x j)
    have hdi : d1 (x i) = |yi| := rfl
    have hdj : d1 (x j) = |yj| := rfl
    have hb1 := floor_bounds (d1 (x i)) δ (d1_nonneg _) hδ
    have hb2 := floor_bounds (d1 (x j)) δ (d1_nonneg _) hδ
    rw [hfl] at hb1
    have e1 : |yi| - |yj| < δ := by linarith [hb1.2, hb2.1, hdi, hdj]
    have e2 : |yj| - |yi| < δ := by linarith [hb1.1, hb2.2, hdi, hdj]
    have hlt : |yi - yj| < δ := by
      by_cases hs : 0 ≤ yi
      · have hs' : 0 ≤ yj := by simpa [hs] using hsg.symm
        rw [abs_of_nonneg hs, abs_of_nonneg hs'] at e1 e2
        rw [abs_lt]; constructor <;> linarith
      · have hs' : ¬ 0 ≤ yj := by
          intro h; simp [h, hs] at hsg
        push Not at hs hs'
        rw [abs_of_neg hs, abs_of_neg hs'] at e1 e2
        rw [abs_lt]; constructor <;> linarith
    linarith
  have hbd : ∀ i ∈ s, f i ^ 2 ≤ G (φ i) := by
    intro i hi
    simp only [G, φ]
    split_ifs with h0
    · exact pow_le_pow_left₀ (hf0 i) (hfB i hi) 2
    · have hj : 1 ≤ ⌊d1 (x i) / δ⌋₊ := Nat.one_le_iff_ne_zero.2 h0
      have hjR : (1 : ℝ) ≤ ⌊d1 (x i) / δ⌋₊ := by exact_mod_cast hj
      have hd : (⌊d1 (x i) / δ⌋₊ : ℝ) * δ ≤ d1 (x i) :=
        (floor_bounds _ δ (d1_nonneg _) hδ).1
      have hdpos : 0 < d1 (x i) := lt_of_lt_of_le (by positivity) hd
      refine pow_le_pow_left₀ (hf0 i) (le_min (hfB i hi) ?_) 2
      have := hfd i hi
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hd (hf0 i)]
  have hJb : ∀ i ∈ s, ⌊d1 (x i) / δ⌋₊ ≤ J := by
    intro i hi
    exact Nat.floor_le_floor (by
      rw [div_le_div_iff_of_pos_right hδ]; exact d1_le_half _)
  have hGnn : ∀ p, 0 ≤ G p := fun p => by
    simp only [G]; split_ifs
    · positivity
    · exact sq_nonneg _
  calc ∑ i ∈ s, f i ^ 2 ≤ ∑ i ∈ s, G (φ i) := Finset.sum_le_sum hbd
    _ = ∑ p ∈ s.image φ, G p := (Finset.sum_image hφinj).symm
    _ ≤ ∑ p ∈ (Finset.range (J + 1)) ×ˢ (Finset.univ : Finset Bool), G p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hGnn p
        intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
        exact Nat.lt_succ_of_le (hJb i hi)
    _ = 2 * (B ^ 2 + ∑ j ∈ Finset.Icc 1 J, (min B (1 / (2 * j * δ))) ^ 2) := by
        set g : ℕ → ℝ := fun j => if j = 0 then B ^ 2 else (min B (1 / (2 * (j : ℝ) * δ))) ^ 2 with hg
        have hsplit : ∀ K : ℕ, ∑ j ∈ Finset.range (K + 1), g j =
            B ^ 2 + ∑ j ∈ Finset.Icc 1 K, (min B (1 / (2 * (j : ℝ) * δ))) ^ 2 := by
          intro K
          induction K with
          | zero => simp [hg]
          | succ K ih =>
            rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
            simp [hg]; ring
        have : ∑ p ∈ (Finset.range (J + 1)) ×ˢ (Finset.univ : Finset Bool), G p =
            ∑ p ∈ (Finset.range (J + 1)) ×ˢ (Finset.univ : Finset Bool), g p.1 := rfl
        rw [this, Finset.sum_product]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
        rw [← Finset.mul_sum, hsplit]; push_cast; ring
    _ ≤ _ := by
        have := layer_sum B δ hB hδ J
        have e : B / δ * 2 = 2 * B / δ := by ring
        nlinarith


/-- Dirichlet separation: if `|α - a/v| ≤ 1/(v X)`, `v ≤ X`, `(a,v) = 1` and `0 < |k| < v/2`,
then `1/(2v) ≤ ‖α k‖`. -/
theorem dirichlet_sep (α X : ℝ) (a : ℤ) (v : ℕ) (hv : 1 ≤ v) (hX : (v : ℝ) ≤ X)
    (hcop : Nat.Coprime a.natAbs v) (happ : |α - (a : ℝ) / v| ≤ 1 / ((v : ℝ) * X))
    (k : ℤ) (hk0 : k ≠ 0) (hk : 2 * |(k : ℝ)| < v) :
    1 / (2 * (v : ℝ)) ≤ d1 (α * k) := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hXp : 0 < X := lt_of_lt_of_le hvR hX
  set δ := α - (a : ℝ) / v with hδ
  have e : α * k = ((a * k : ℤ) : ℝ) / v + δ * k := by
    rw [hδ]; push_cast; field_simp; ring
  have h1 : 1 / (v : ℝ) ≤ d1 (((a * k : ℤ) : ℝ) / v) := by
    unfold d1
    set m := round (((a * k : ℤ) : ℝ) / v)
    have hne : (a * k : ℤ) - m * v ≠ 0 := by
      intro h0
      have hd : (v : ℤ) ∣ a * k := ⟨m, by linarith⟩
      have hcopZ : IsCoprime (v : ℤ) a := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        rw [Int.gcd_comm]; simpa [Int.gcd, Int.natAbs_natCast] using hcop
      have hdk : (v : ℤ) ∣ k := hcopZ.dvd_of_dvd_mul_left hd
      have := Int.le_of_dvd (abs_pos.2 hk0) ((dvd_abs _ _).2 hdk)
      have : (v : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast this
      linarith
    have hge : (1 : ℝ) ≤ |(((a * k : ℤ) : ℝ) - m * v)| := by
      have : (1 : ℤ) ≤ |(a * k : ℤ) - m * v| := Int.one_le_abs hne
      exact_mod_cast this
    have : |((a * k : ℤ) : ℝ) / v - m| = |((a * k : ℤ) : ℝ) - m * v| / v := by
      rw [← abs_of_pos hvR, ← abs_div, abs_of_pos hvR]; congr 1; field_simp
    rw [this]; exact div_le_div_of_nonneg_right hge hvR.le
  have h2 : |δ * k| ≤ 1 / (2 * (v : ℝ)) := by
    rw [abs_mul]
    have hd : |δ| ≤ 1 / ((v : ℝ) * X) := happ
    calc |δ| * |(k : ℝ)| ≤ 1 / ((v : ℝ) * X) * ((v : ℝ) / 2) :=
          mul_le_mul hd (by linarith) (abs_nonneg _) (by positivity)
      _ = 1 / (2 * X) := by field_simp
      _ ≤ 1 / (2 * (v : ℝ)) := by
          apply one_div_le_one_div_of_le (by positivity); linarith
  have h3 := d1_sub_le (((a * k : ℤ) : ℝ) / v) (δ * k)
  rw [← e] at h3
  have : 1 / (v : ℝ) = 2 * (1 / (2 * (v : ℝ))) := by field_simp
  linarith

/-- The ℓ² sum over a block of `ℓ ≤ v/2` consecutive integers. -/
theorem block_sum (α X : ℝ) (a : ℤ) (v : ℕ) (hv : 1 ≤ v) (hX : (v : ℝ) ≤ X)
    (hcop : Nat.Coprime a.natAbs v) (happ : |α - (a : ℝ) / v| ≤ 1 / ((v : ℝ) * X))
    (w0 ℓ : ℕ) (hℓ : 2 * ℓ ≤ v) (f : ℕ → ℝ) (B : ℝ) (hB : 0 < B) (hf0 : ∀ w, 0 ≤ f w)
    (hfB : ∀ w, f w ≤ B) (hfd : ∀ w : ℕ, d1 (α * w) * f w ≤ 1 / 2) :
    ∑ w ∈ Finset.Ico w0 (w0 + ℓ), f w ^ 2 ≤ 4 * B ^ 2 + 4 * B * v := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have h := sep_sum (Finset.Ico w0 (w0 + ℓ)) (fun w : ℕ => α * w) f B (1 / (2 * (v : ℝ))) hB
    (by positivity) hf0 (fun w _ => hfB w) (fun w _ => hfd w) (by
      intro i hi j hj hij
      simp only [Finset.mem_Ico] at hi hj
      have hk0 : ((i : ℤ) - j) ≠ 0 := by omega
      have := dirichlet_sep α X a v hv hX hcop happ ((i : ℤ) - j) hk0 (by
        have h2 : |((i : ℤ) - j)| ≤ (ℓ : ℤ) - 1 := by rw [abs_le]; omega
        have h3 : ((|((i : ℤ) - j)| : ℤ) : ℝ) ≤ (((ℓ : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast h2
        rw [Int.cast_abs] at h3
        push_cast at h3
        have : (2 * ℓ : ℝ) ≤ v := by exact_mod_cast hℓ
        push_cast
        linarith)
      have e : α * ((i : ℤ) - j : ℤ) = α * i - α * j := by push_cast; ring
      rw [e] at this
      simpa using this)
  have e : 2 * B / (1 / (2 * (v : ℝ))) = 4 * B * v := by field_simp; ring
  rw [e] at h; exact h

/-- Range version: `K` consecutive integers need `⌈K/ℓ⌉` blocks. -/
theorem range_sum (α X : ℝ) (a : ℤ) (v : ℕ) (hv : 2 ≤ v) (hX : (v : ℝ) ≤ X)
    (hcop : Nat.Coprime a.natAbs v) (happ : |α - (a : ℝ) / v| ≤ 1 / ((v : ℝ) * X))
    (w0 K : ℕ) (f : ℕ → ℝ) (B : ℝ) (hB : 0 < B) (hf0 : ∀ w, 0 ≤ f w)
    (hfB : ∀ w, f w ≤ B) (hfd : ∀ w : ℕ, d1 (α * w) * f w ≤ 1 / 2) :
    ∑ w ∈ Finset.Ico w0 (w0 + K), f w ^ 2 ≤ (3 * K / v + 1) * (4 * B ^ 2 + 4 * B * v) := by
  set ℓ := v / 2 with hℓ
  have hℓ1 : 1 ≤ ℓ := by omega
  have hvR : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  set E := 4 * B ^ 2 + 4 * B * v with hE
  have hE0 : 0 ≤ E := by positivity
  have hblk : ∀ c : ℕ, ∑ w ∈ Finset.Ico w0 (w0 + c * ℓ), f w ^ 2 ≤ c * E := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [show w0 + (c + 1) * ℓ = (w0 + c * ℓ) + ℓ by ring,
        ← Finset.sum_Ico_consecutive _ (show w0 ≤ w0 + c * ℓ by omega) (show w0 + c * ℓ ≤ w0 + c * ℓ + ℓ by omega)]
      have := block_sum α X a v (by omega) hX hcop happ (w0 + c * ℓ) ℓ (by omega) f B hB hf0 hfB hfd
      push_cast; linarith
  set c := K / ℓ + 1 with hc
  have hKc : K ≤ c * ℓ := by
    have := Nat.lt_div_mul_add (a := K) (b := ℓ) (by omega)
    rw [hc]; nlinarith [Nat.div_add_mod K ℓ, Nat.mod_lt K (show 0 < ℓ by omega)]
  calc ∑ w ∈ Finset.Ico w0 (w0 + K), f w ^ 2 ≤ ∑ w ∈ Finset.Ico w0 (w0 + c * ℓ), f w ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
          fun w _ _ => sq_nonneg _
    _ ≤ c * E := hblk c
    _ ≤ (3 * K / v + 1) * E := by
        refine mul_le_mul_of_nonneg_right ?_ hE0
        rw [hc]; push_cast
        have h1 : ((K / ℓ : ℕ) : ℝ) ≤ (K : ℝ) / ℓ := Nat.cast_div_le
        have h2 : (v : ℝ) ≤ 3 * ℓ := by
          have : v ≤ 3 * ℓ := by omega
          exact_mod_cast this
        have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
        have h3 : (K : ℝ) / ℓ ≤ 3 * K / v := by
          rw [div_le_div_iff₀ hℓR hvR]; nlinarith [Nat.cast_nonneg (α := ℝ) K]
        linarith


/-- Algebra of the main dyadic range (Subcase B): with `p ≥ t²/2`, `v ≥ t⁴`, `v t⁸ ≤ Y`,
`p t⁴ ≤ Y`: `2p (3p/v+1)(4B²+4Bv) ≤ 208 Y²/t²`, `B = Y/p+1`. -/
theorem dyadic_alg (p v Y t : ℝ) (ht : 2 ≤ t) (hp : t ^ 2 ≤ 2 * p) (hv : t ^ 4 ≤ v)
    (hvY : v * t ^ 8 ≤ Y) (hpY : p * t ^ 4 ≤ Y) :
    (2 * p) * (3 * p / v + 1) * (4 * (Y / p + 1) ^ 2 + 4 * (Y / p + 1) * v) ≤ 208 * Y ^ 2 / t ^ 2 := by
  have ht0 : 0 < t := by linarith
  have ht2 : 4 ≤ t ^ 2 := by nlinarith
  have ht4 : 16 ≤ t ^ 4 := by nlinarith
  have ht2pos : 0 < t ^ 2 := by linarith
  have hp0 : 0 < p := by linarith
  have hv0 : 0 < v := by linarith
  have hY0 : 0 < Y := by nlinarith [pow_pos ht0 8]
  set B := Y / p + 1 with hB
  have e1 : (2 * p) * (3 * p / v + 1) * (4 * B ^ 2 + 4 * B * v) =
      8 * (Y + p) * ((3 * Y / v + Y / p) + (3 * p / v + 3 * p + 1 + v)) := by
    rw [hB]; field_simp; ring
  rw [e1]
  have hYt4 : Y / t ^ 4 * t ^ 4 = Y := by field_simp
  -- pieces
  have hpY' : p ≤ Y / t ^ 4 := by rw [le_div_iff₀ (by positivity)]; linarith
  have hY1 : 16 ≤ Y := by nlinarith [pow_pos ht0 8, hvY]
  have hvY' : v ≤ Y / t ^ 8 := by rw [le_div_iff₀ (by positivity)]; linarith
  have hA : Y + p ≤ 2 * Y := by
    have : Y / t ^ 4 ≤ Y := div_le_self hY0.le (by nlinarith)
    linarith
  have hB1 : 3 * Y / v + Y / p ≤ 5 * Y / t ^ 2 := by
    have h1 : 3 * Y / v ≤ 3 * Y / t ^ 4 := div_le_div_of_nonneg_left (by positivity) (by positivity) hv
    have h2 : Y / p ≤ 2 * Y / t ^ 2 := by
      rw [div_le_div_iff₀ hp0 ht2pos]; nlinarith
    have h3 : 3 * Y / t ^ 4 ≤ 3 * Y / t ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) ht2pos (by nlinarith)
    have : 5 * Y / t ^ 2 = 3 * Y / t ^ 2 + 2 * Y / t ^ 2 := by ring
    linarith
  have hB2 : 3 * p / v + 3 * p + 1 + v ≤ 8 * Y / t ^ 2 := by
    have h1 : 3 * p / v ≤ 3 * p := by
      rw [div_le_iff₀ hv0]; nlinarith
    have h2 : 1 ≤ Y / t ^ 4 := by rw [le_div_iff₀ (by positivity)]; nlinarith [pow_pos ht0 8]
    have h3 : Y / t ^ 8 ≤ Y / t ^ 4 := div_le_div_of_nonneg_left hY0.le (by positivity) (by nlinarith [pow_pos ht0 4])
    have h4 : Y / t ^ 4 ≤ Y / t ^ 2 :=
      div_le_div_of_nonneg_left hY0.le ht2pos (by nlinarith)
    have h5 : 8 * Y / t ^ 2 = 8 * (Y / t ^ 2) := by ring
    nlinarith
  have hsum : (3 * Y / v + Y / p) + (3 * p / v + 3 * p + 1 + v) ≤ 13 * Y / t ^ 2 := by
    have : 13 * Y / t ^ 2 = 5 * Y / t ^ 2 + 8 * Y / t ^ 2 := by ring
    linarith
  calc 8 * (Y + p) * ((3 * Y / v + Y / p) + (3 * p / v + 3 * p + 1 + v))
      ≤ 8 * (2 * Y) * (13 * Y / t ^ 2) := by
        apply mul_le_mul (by linarith) hsum (by positivity) (by positivity)
    _ = 208 * Y ^ 2 / t ^ 2 := by ring

end D1220.B3
