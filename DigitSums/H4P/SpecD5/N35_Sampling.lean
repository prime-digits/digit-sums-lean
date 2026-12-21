import Mathlib

namespace H4P.SpecD5.N35
noncomputable section
open Finset MeasureTheory Real

def ee (t : ℝ) : ℂ := Complex.exp (2 * (π : ℂ) * Complex.I * (t : ℂ))

def trig (n : ℕ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * ee ((k : ℝ) * x)

def trigD (n : ℕ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * (2 * (π : ℂ) * Complex.I * (k : ℂ)) * ee ((k : ℝ) * x)

lemma hasDerivAt_ee (k : ℤ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => ee ((k : ℝ) * x)) (2 * (π : ℂ) * Complex.I * (k : ℂ) * ee ((k : ℝ) * x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => ((k : ℝ) * x : ℝ)) (k : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (k : ℝ)
  have h2 := (h1.ofReal_comp).const_mul (2 * (π : ℂ) * Complex.I)
  have h3 := h2.cexp
  unfold ee
  convert h3 using 1
  simp [mul_comm, mul_left_comm, mul_assoc]

lemma hasDerivAt_trig (n : ℕ) (c : ℤ → ℂ) (x : ℝ) : HasDerivAt (trig n c) (trigD n c x) x := by
  unfold trig trigD
  have := HasDerivAt.sum (u := Finset.Icc (-(n : ℤ)) n)
    (A := fun k x => c k * ee ((k : ℝ) * x)) (x := x)
    (fun k _ => (hasDerivAt_ee k x).const_mul (c k))
  convert this using 1
  · ext y; simp
  · simp [mul_assoc, mul_comm, mul_left_comm]

lemma ee_periodic (k : ℤ) (x : ℝ) : ee ((k : ℝ) * (x + 1)) = ee ((k : ℝ) * x) := by
  unfold ee
  have : (2 * (π : ℂ) * Complex.I * (((k : ℝ) * (x + 1) : ℝ) : ℂ)) =
      2 * (π : ℂ) * Complex.I * (((k : ℝ) * x : ℝ) : ℂ) + (k : ℂ) * (2 * π * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma trig_periodic (n : ℕ) (c : ℤ → ℂ) (x : ℝ) : trig n c (x + 1) = trig n c x := by
  unfold trig; simp_rw [ee_periodic]

lemma trigD_periodic (n : ℕ) (c : ℤ → ℂ) (x : ℝ) : trigD n c (x + 1) = trigD n c x := by
  unfold trigD; simp_rw [ee_periodic]


/-- the regularised power `ψ_ε = (‖T‖² + ε)^(p/2)` has the bound `|ψ_ε'| ≤ p (‖T‖²+ε)^((p-1)/2) ‖T'‖`
and an explicit continuous derivative. -/
lemma psi_deriv (T T' : ℝ → ℂ) (hT : ∀ x, HasDerivAt T (T' x) x) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε)
    (x : ℝ) :
    HasDerivAt (fun s => (‖T s‖ ^ 2 + ε) ^ (p / 2))
      (2 * inner ℝ (T x) (T' x) * (p / 2) * (‖T x‖ ^ 2 + ε) ^ (p / 2 - 1)) x := by
  have h1 := (hT x).norm_sq
  have h2 := (h1.add_const ε).rpow_const (p := p / 2) (Or.inl (by positivity))
  exact h2

lemma psi_deriv_abs_le (z w : ℂ) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) :
    |2 * inner ℝ z w * (p / 2) * (‖z‖ ^ 2 + ε) ^ (p / 2 - 1)| ≤
      p * ((‖z‖ ^ 2 + ε) ^ ((p - 1) / 2) * ‖w‖) := by
  have hu : 0 < ‖z‖ ^ 2 + ε := by positivity
  have hi : |inner ℝ z w| ≤ ‖z‖ * ‖w‖ := abs_real_inner_le_norm z w
  have hz : ‖z‖ ≤ (‖z‖ ^ 2 + ε) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hpow : (‖z‖ ^ 2 + ε) ^ ((1 : ℝ) / 2) * (‖z‖ ^ 2 + ε) ^ (p / 2 - 1) =
      (‖z‖ ^ 2 + ε) ^ ((p - 1) / 2) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  have hpos : 0 ≤ (‖z‖ ^ 2 + ε) ^ (p / 2 - 1) := by positivity
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hpos, abs_of_nonneg (by linarith : 0 ≤ p / 2)]
  calc 2 * |inner ℝ z w| * (p / 2) * (‖z‖ ^ 2 + ε) ^ (p / 2 - 1)
      ≤ 2 * (‖z‖ * ‖w‖) * (p / 2) * (‖z‖ ^ 2 + ε) ^ (p / 2 - 1) := by
        gcongr
    _ ≤ 2 * ((‖z‖ ^ 2 + ε) ^ ((1 : ℝ) / 2) * ‖w‖) * (p / 2) * (‖z‖ ^ 2 + ε) ^ (p / 2 - 1) := by
        gcongr
    _ = p * ((‖z‖ ^ 2 + ε) ^ ((p - 1) / 2) * ‖w‖) := by
        rw [← hpow]; ring

lemma step_eps (T T' : ℝ → ℂ) (hT : ∀ x, HasDerivAt T (T' x) x) (hT' : Continuous T')
    {p ε a b x : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) (hab : a < b) (hx : x ∈ Set.Icc a b) :
    (‖T x‖ ^ 2 + ε) ^ (p / 2) ≤
      (b - a)⁻¹ * (∫ s in a..b, (‖T s‖ ^ 2 + ε) ^ (p / 2)) +
      ∫ s in a..b, p * ((‖T s‖ ^ 2 + ε) ^ ((p - 1) / 2) * ‖T' s‖) := by
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun x => (hT x).continuousAt
  set ψ : ℝ → ℝ := fun s => (‖T s‖ ^ 2 + ε) ^ (p / 2) with hψ
  set D : ℝ → ℝ := fun s => 2 * inner ℝ (T s) (T' s) * (p / 2) * (‖T s‖ ^ 2 + ε) ^ (p / 2 - 1) with hD
  set Φ : ℝ → ℝ := fun s => p * ((‖T s‖ ^ 2 + ε) ^ ((p - 1) / 2) * ‖T' s‖) with hΦ
  have hu : ∀ s, 0 < ‖T s‖ ^ 2 + ε := fun s => by positivity
  have hψc : Continuous ψ := by
    apply Continuous.rpow_const (by fun_prop)
    intro s; exact Or.inr (by linarith)
  have hDc : Continuous D := by
    have h1 : Continuous fun s => (‖T s‖ ^ 2 + ε) ^ (p / 2 - 1) :=
      Continuous.rpow_const (by fun_prop) (fun s => Or.inl (hu s).ne')
    have h2 : Continuous fun s => inner ℝ (T s) (T' s) := hTc.inner hT'
    simp only [hD]; fun_prop
  have hΦc : Continuous Φ := by
    have h1 : Continuous fun s => (‖T s‖ ^ 2 + ε) ^ ((p - 1) / 2) :=
      Continuous.rpow_const (by fun_prop) (fun s => Or.inr (by linarith))
    simp only [hΦ]; fun_prop
  have hder : ∀ s, HasDerivAt ψ (D s) s := fun s => psi_deriv T T' hT hp hε s
  have hDΦ : ∀ s, |D s| ≤ Φ s := fun s => psi_deriv_abs_le (T s) (T' s) hp hε
  have hΦnn : ∀ s, 0 ≤ Φ s := fun s => le_trans (abs_nonneg _) (hDΦ s)
  -- pointwise: ψ x ≤ ψ t + ∫_a^b Φ
  have key : ∀ t ∈ Set.Icc a b, ψ x ≤ ψ t + ∫ s in a..b, Φ s := by
    intro t ht
    have hftc : ∫ s in t..x, D s = ψ x - ψ t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s) (hDc.intervalIntegrable _ _)
    have hbd : ψ x - ψ t ≤ ∫ s in a..b, Φ s := by
      rcases le_total t x with h | h
      · calc ψ x - ψ t = ∫ s in t..x, D s := hftc.symm
          _ ≤ ∫ s in t..x, Φ s := intervalIntegral.integral_mono_on h
              (hDc.intervalIntegrable _ _) (hΦc.intervalIntegrable _ _) (fun s _ => (le_abs_self _).trans (hDΦ s))
          _ ≤ ∫ s in a..b, Φ s := intervalIntegral.integral_mono_interval ht.1 h hx.2
              (Filter.Eventually.of_forall hΦnn) (hΦc.intervalIntegrable _ _)
      · have : ψ x - ψ t = -∫ s in x..t, D s := by
          rw [intervalIntegral.integral_symm, hftc]; ring
        calc ψ x - ψ t = -∫ s in x..t, D s := this
          _ = ∫ s in x..t, -D s := by rw [intervalIntegral.integral_neg]
          _ ≤ ∫ s in x..t, Φ s := intervalIntegral.integral_mono_on h
              (hDc.neg.intervalIntegrable _ _) (hΦc.intervalIntegrable _ _)
              (fun s _ => (neg_le_abs _).trans (hDΦ s))
          _ ≤ ∫ s in a..b, Φ s := intervalIntegral.integral_mono_interval hx.1 h ht.2
              (Filter.Eventually.of_forall hΦnn) (hΦc.intervalIntegrable _ _)
    linarith
  have hba : 0 < b - a := sub_pos.2 hab
  have hint : (b - a) * ψ x ≤ (∫ s in a..b, ψ s) + (b - a) * ∫ s in a..b, Φ s := by
    have := intervalIntegral.integral_mono_on (f := fun _ => ψ x)
      (g := fun t => ψ t + ∫ s in a..b, Φ s) hab.le
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := ψ x))
      ((hψc.add continuous_const).intervalIntegrable a b) (fun t ht => key t ht)
    rw [intervalIntegral.integral_add (hψc.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := MeasureTheory.volume))] at this
    simpa [mul_comm] using this
  have h3 : ψ x ≤ (b - a)⁻¹ * (∫ s in a..b, ψ s) + ∫ s in a..b, Φ s := by
    calc ψ x = (b - a)⁻¹ * ((b - a) * ψ x) := by field_simp
      _ ≤ (b - a)⁻¹ * ((∫ s in a..b, ψ s) + (b - a) * ∫ s in a..b, Φ s) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hba.le)
      _ = _ := by field_simp
  exact h3

lemma rpow_sq_half (z : ℝ) (hz : 0 ≤ z) {q : ℝ} : (z ^ 2) ^ (q / 2) = z ^ q := by
  rw [← Real.rpow_natCast z 2, ← Real.rpow_mul hz]; congr 1; push_cast; ring

/-- Single-interval sup estimate (no regularisation). -/
lemma step0 (T T' : ℝ → ℂ) (hT : ∀ x, HasDerivAt T (T' x) x) (hT' : Continuous T')
    {p a b x : ℝ} (hp : 1 ≤ p) (hab : a < b) (hx : x ∈ Set.Icc a b) :
    ‖T x‖ ^ p ≤ (b - a)⁻¹ * (∫ s in a..b, ‖T s‖ ^ p) +
      ∫ s in a..b, p * (‖T s‖ ^ (p - 1) * ‖T' s‖) := by
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun x => (hT x).continuousAt
  let L : ℝ → ℝ := fun ε => (‖T x‖ ^ 2 + |ε|) ^ (p / 2)
  let R : ℝ → ℝ := fun ε => (b - a)⁻¹ * (∫ s in a..b, (‖T s‖ ^ 2 + |ε|) ^ (p / 2)) +
      ∫ s in a..b, p * ((‖T s‖ ^ 2 + |ε|) ^ ((p - 1) / 2) * ‖T' s‖)
  have hLc : Continuous L := by
    apply Continuous.rpow_const (by fun_prop); intro ε; exact Or.inr (by linarith)
  have hRc : Continuous R := by
    have h1 : Continuous (Function.uncurry fun (ε s : ℝ) => (‖T s‖ ^ 2 + |ε|) ^ (p / 2)) := by
      apply Continuous.rpow_const (by fun_prop); intro q; exact Or.inr (by linarith)
    have h2 : Continuous (Function.uncurry fun (ε s : ℝ) =>
        p * ((‖T s‖ ^ 2 + |ε|) ^ ((p - 1) / 2) * ‖T' s‖)) := by
      have : Continuous (Function.uncurry fun (ε s : ℝ) => (‖T s‖ ^ 2 + |ε|) ^ ((p - 1) / 2)) := by
        apply Continuous.rpow_const (by fun_prop); intro q; exact Or.inr (by linarith)
      fun_prop
    have h3 : Continuous fun ε : ℝ => ∫ s in a..b, (‖T s‖ ^ 2 + |ε|) ^ (p / 2) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 a b
    have h4 : Continuous fun ε : ℝ => ∫ s in a..b, p * ((‖T s‖ ^ 2 + |ε|) ^ ((p - 1) / 2) * ‖T' s‖) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 a b
    exact (continuous_const.mul h3).add h4
  have hle : ∀ ε, 0 < ε → L ε ≤ R ε := by
    intro ε hε
    have := step_eps T T' hT hT' hp hε hab hx
    simpa [L, R, abs_of_pos hε] using this
  have hmem : ∀ q : ℝ, ∀ y : ℝ, 0 ≤ y → ((y ^ 2 + |0|) ^ (q / 2)) = y ^ q := by
    intro q y hy; simp [rpow_sq_half y hy]
  have hlim : L 0 ≤ R 0 :=
    le_of_tendsto_of_tendsto (hLc.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
      (hRc.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun ε (hε : ε ∈ Set.Ioi (0:ℝ)) => hle ε hε)
  have hL0 : L 0 = ‖T x‖ ^ p := by simp [L, rpow_sq_half _ (norm_nonneg _)]
  have hR0 : R 0 = (b - a)⁻¹ * (∫ s in a..b, ‖T s‖ ^ p) +
      ∫ s in a..b, p * (‖T s‖ ^ (p - 1) * ‖T' s‖) := by
    simp only [R, abs_zero, add_zero]
    have e1 : ∫ s in a..b, (‖T s‖ ^ 2) ^ (p / 2) = ∫ s in a..b, ‖T s‖ ^ p :=
      intervalIntegral.integral_congr fun s _ => by simp [rpow_sq_half _ (norm_nonneg _)]
    have e2 : ∫ s in a..b, p * ((‖T s‖ ^ 2) ^ ((p - 1) / 2) * ‖T' s‖) =
        ∫ s in a..b, p * (‖T s‖ ^ (p - 1) * ‖T' s‖) :=
      intervalIntegral.integral_congr fun s _ => by simp [rpow_sq_half _ (norm_nonneg _)]
    rw [e1, e2]
  rw [← hL0, ← hR0]; exact hlim

/-- left endpoint of the unit-reduced interval -/
def lft (δ yi : ℝ) : ℝ := Int.fract (yi - δ / 2)

lemma pack_pointwise {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → ℝ) {δ : ℝ} (hδ1 : δ ≤ 1)
    (hsep : ∀ i j, i ≠ j → ∀ m : ℤ, δ ≤ |y i - y j - m|) (t : ℝ) :
    ∑ i, ∑ m ∈ Finset.range 2,
      (Set.Ioc (lft δ (y i)) (lft δ (y i) + δ)).indicator (fun _ => (1 : ℝ)) (t + m) ≤ 1 := by
  classical
  simp only [Set.indicator_apply]
  rw [← Finset.sum_product' (f := fun (i : ι) (m : ℕ) => if t + (m : ℝ) ∈ Set.Ioc (lft δ (y i)) (lft δ (y i) + δ) then (1:ℝ) else 0)]
  rw [Finset.sum_boole]
  have hc : (Finset.filter (fun p : ι × ℕ => t + (p.2 : ℝ) ∈ Set.Ioc (lft δ (y p.1)) (lft δ (y p.1) + δ))
      (Finset.univ ×ˢ Finset.range 2)).card ≤ 1 := by
    apply Finset.card_le_one.2
    rintro ⟨i, m⟩ hm ⟨j, m'⟩ hm'
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and,
      Set.mem_Ioc] at hm hm'
    obtain ⟨hmlt, h1, h2⟩ := hm
    obtain ⟨hmlt', h1', h2'⟩ := hm'
    have hk : ∀ i, lft δ (y i) = y i - δ / 2 - (⌊y i - δ / 2⌋ : ℤ) := fun i => by
      unfold lft; rw [Int.fract]
    -- |(a_i - m) - (a_j - m')| < δ
    have hlt : |(lft δ (y i) - m) - (lft δ (y j) - m')| < δ := by
      rw [abs_lt]; constructor <;> linarith
    by_cases hij : i = j
    · subst hij
      have : |((m : ℝ) - m')| < δ := by
        have : (lft δ (y i) - m) - (lft δ (y i) - m') = -((m : ℝ) - m') := by ring
        rw [this, abs_neg] at hlt; exact hlt
      have hmm : (m : ℤ) = m' := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |((m : ℤ) : ℝ) - ((m' : ℤ) : ℝ)| := by
          rw [← Int.cast_sub, ← Int.cast_abs]
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
        push_cast at h1
        linarith
      simp [show m = m' by exact_mod_cast hmm]
    · exfalso
      have := hsep i j hij (⌊y i - δ / 2⌋ - ⌊y j - δ / 2⌋ + m - m')
      rw [hk i, hk j] at hlt
      have e : y i - δ / 2 - ((⌊y i - δ / 2⌋ : ℤ) : ℝ) - (m : ℝ) - (y j - δ / 2 - ((⌊y j - δ / 2⌋ : ℤ) : ℝ) - (m' : ℝ))
          = y i - y j - ((⌊y i - δ / 2⌋ - ⌊y j - δ / 2⌋ + m - m' : ℤ) : ℝ) := by
        push_cast; ring
      rw [e] at hlt
      linarith
  exact_mod_cast hc

lemma unit_reduce (f : ℝ → ℝ) (hper : Function.Periodic f 1) (a δ : ℝ) :
    ∫ s in a..(a + δ), f s = ∫ s in (Int.fract a)..(Int.fract a + δ), f s := by
  have ha : a = Int.fract a + (⌊a⌋ : ℤ) := by rw [Int.fract]; ring
  conv_lhs => rw [ha]
  rw [show Int.fract a + (⌊a⌋ : ℤ) + δ = (Int.fract a + δ) + (⌊a⌋ : ℤ) by ring]
  rw [← intervalIntegral.integral_comp_add_right]
  apply intervalIntegral.integral_congr
  intro u _
  have := (hper.int_mul ⌊a⌋) u
  simpa using this

lemma indicator_split (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    I.indicator f x = f x * I.indicator (fun _ => (1 : ℝ)) x := by
  by_cases h : x ∈ I <;> simp [Set.indicator_apply, h]

lemma interval_unfold (f : ℝ → ℝ) (hf : Continuous f) (hper : Function.Periodic f 1) {a δ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ s in a..(a + δ), f s =
      ∫ t in (0 : ℝ)..1, ((Set.Ioc a (a + δ)).indicator f t + (Set.Ioc a (a + δ)).indicator f (t + 1)) := by
  set I := Set.Ioc a (a + δ) with hI
  have hint : MeasureTheory.Integrable (I.indicator f) := by
    apply MeasureTheory.IntegrableOn.integrable_indicator _ measurableSet_Ioc
    exact (hf.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hsub : I ⊆ Set.Ioc (0 : ℝ) 2 := by
    intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 : ∫ s in a..(a + δ), f s = ∫ s in (0 : ℝ)..2, I.indicator f s := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by norm_num),
      MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub]
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (hint.intervalIntegrable) (hint.intervalIntegrable)]
  have h2 : ∫ x in (0 : ℝ)..1, I.indicator f (x + 1) = ∫ x in (1 : ℝ)..2, I.indicator f x := by
    rw [intervalIntegral.integral_comp_add_right]; norm_num
  rw [← h2, intervalIntegral.integral_add (hint.intervalIntegrable)
    ((hint.comp_add_right 1).intervalIntegrable)]

lemma pack_int {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (hper : Function.Periodic f 1) (y : ι → ℝ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hsep : ∀ i j, i ≠ j → ∀ m : ℤ, δ ≤ |y i - y j - m|) :
    ∑ i, ∫ s in (y i - δ / 2)..(y i + δ / 2), f s ≤ ∫ s in (0 : ℝ)..1, f s := by
  let I : ι → Set ℝ := fun i => Set.Ioc (lft δ (y i)) (lft δ (y i) + δ)
  have hint : ∀ i, MeasureTheory.Integrable ((I i).indicator f) := fun i => by
    apply MeasureTheory.IntegrableOn.integrable_indicator _ measurableSet_Ioc
    exact (hf.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hrew : ∀ i, ∫ s in (y i - δ / 2)..(y i + δ / 2), f s =
      ∫ t in (0 : ℝ)..1, ((I i).indicator f t + (I i).indicator f (t + 1)) := by
    intro i
    rw [show y i + δ / 2 = (y i - δ / 2) + δ by ring, unit_reduce f hper]
    exact interval_unfold f hf hper (Int.fract_nonneg _) (Int.fract_lt_one _) hδ0 hδ1
  simp_rw [hrew]
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_mono_on (by norm_num)
    · have := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := (0:ℝ)) (b := 1) Finset.univ
        (f := fun i t => (I i).indicator f t + (I i).indicator f (t + 1))
        (fun i _ => (hint i).intervalIntegrable.add ((hint i).comp_add_right 1).intervalIntegrable)
      convert this using 1; ext t; simp [Finset.sum_apply]
    · exact hf.intervalIntegrable _ _
    · intro t _
      have hpt := pack_pointwise y hδ1 hsep t
      have : ∑ i, ((I i).indicator f t + (I i).indicator f (t + 1)) =
          f t * ∑ i, ∑ m ∈ Finset.range 2, (I i).indicator (fun _ => (1 : ℝ)) (t + m) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        simp [Finset.sum_range_succ, indicator_split f (I i), hper t]
      rw [this]
      calc f t * _ ≤ f t * 1 := mul_le_mul_of_nonneg_left hpt (hf0 t)
        _ = f t := mul_one _
  · intro i _
    exact (hint i).intervalIntegrable.add ((hint i).comp_add_right 1).intervalIntegrable

/-- **Named literature input.** Bernstein's inequality in `L^p(𝕋)`, `p ≥ 1`, period-1 normalisation.
Source: A. Zygmund, *Trigonometric Series*, 3rd ed., Cambridge Univ. Press 2002, Vol. II, Ch. X,
§3, Theorem (3.13): `‖T'‖_p ≤ n ‖T‖_p` for a trigonometric polynomial of order `n` and `p ≥ 1`
(period `2π`); rescaling `x ↦ 2π x` gives the constant `2π n`. -/
def Lit_Zyg02_LpBernstein : Prop :=
  ∀ (n : ℕ) (c : ℤ → ℂ) (p : ℝ), 1 ≤ p →
    ∫ s in (0 : ℝ)..1, ‖trigD n c s‖ ^ p ≤
      (2 * π * n) ^ p * ∫ s in (0 : ℝ)..1, ‖trig n c s‖ ^ p

lemma continuous_ee_mul (k : ℤ) : Continuous fun x : ℝ => ee ((k : ℝ) * x) := by
  unfold ee; fun_prop

lemma continuous_trig (n : ℕ) (c : ℤ → ℂ) : Continuous (trig n c) := by
  unfold trig; exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_ee_mul k)

lemma continuous_trigD (n : ℕ) (c : ℤ → ℂ) : Continuous (trigD n c) := by
  unfold trigD
  exact continuous_finsetSum _ fun k _ => (continuous_const.mul continuous_const).mul (continuous_ee_mul k)

lemma trigD_zero (c : ℤ → ℂ) : trigD 0 c = fun _ => 0 := by
  funext x; simp [trigD]

/-- Hölder + Bernstein: `∫ |T|^{p-1}|T'| ≤ 2πn ∫ |T|^p`. -/
lemma holder_bern (hB : Lit_Zyg02_LpBernstein) (n : ℕ) (c : ℤ → ℂ) {p : ℝ} (hp : 1 ≤ p) :
    ∫ s in (0 : ℝ)..1, ‖trig n c s‖ ^ (p - 1) * ‖trigD n c s‖ ≤
      (2 * π * n) * ∫ s in (0 : ℝ)..1, ‖trig n c s‖ ^ p := by
  have hTc := continuous_trig n c
  have hDc := continuous_trigD n c
  set K : ℝ := 2 * π * n with hK
  have hK0 : 0 ≤ K := by positivity
  have hB' := hB n c p hp
  rcases eq_or_lt_of_le hp with hp1 | hp1
  · subst hp1
    simpa using hB'
  rcases eq_or_lt_of_le hK0 with hK00 | hKpos
  · -- n = 0
    have hn : n = 0 := by
      have : (n : ℝ) = 0 := by
        have h : 2 * π * (n : ℝ) = 0 := hK00.symm
        rcases mul_eq_zero.1 h with h | h
        · exact absurd h (by positivity)
        · exact h
      exact_mod_cast this
    subst hn
    simp [trigD_zero]
    rw [← hK00]; simp
  · -- Young with λ = K^(1/q)
    have hpq := Real.HolderConjugate.conjExponent hp1
    set q := Real.conjExponent p with hq
    have hq1 : 1 < q := hpq.symm.lt
    have hinv : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
    have hpq' : q.HolderConjugate p := hpq.symm
    set lam : ℝ := K ^ (1 / q) with hlam
    have hlam0 : 0 < lam := Real.rpow_pos_of_pos hKpos _
    have hlamq : lam ^ q = K := by
      rw [hlam, ← Real.rpow_mul hKpos.le]; simp [one_div, inv_mul_cancel₀ (by linarith : q ≠ 0)]
    have hqp : (p - 1) * q = p := by
      have : q = p / (p - 1) := rfl
      rw [this]; field_simp
    have hpt : ∀ s, ‖trig n c s‖ ^ (p - 1) * ‖trigD n c s‖ ≤
        K / q * ‖trig n c s‖ ^ p + (lam ^ p)⁻¹ / p * ‖trigD n c s‖ ^ p := by
      intro s
      have hy := Real.young_inequality_of_nonneg
        (mul_nonneg hlam0.le (Real.rpow_nonneg (norm_nonneg (trig n c s)) (p - 1)))
        (div_nonneg (norm_nonneg (trigD n c s)) hlam0.le) hpq'
      have e1 : lam * ‖trig n c s‖ ^ (p - 1) * (‖trigD n c s‖ / lam) =
          ‖trig n c s‖ ^ (p - 1) * ‖trigD n c s‖ := by field_simp
      rw [e1] at hy
      have e2 : (lam * ‖trig n c s‖ ^ (p - 1)) ^ q = K * ‖trig n c s‖ ^ p := by
        rw [Real.mul_rpow hlam0.le (Real.rpow_nonneg (norm_nonneg _) _), hlamq,
          ← Real.rpow_mul (norm_nonneg _), hqp]
      have e3 : (‖trigD n c s‖ / lam) ^ p = (lam ^ p)⁻¹ * ‖trigD n c s‖ ^ p := by
        rw [Real.div_rpow (norm_nonneg _) hlam0.le]; ring
      rw [e2, e3] at hy
      calc _ ≤ _ := hy
        _ = _ := by ring
    have hc1 : Continuous fun s => ‖trig n c s‖ ^ (p - 1) * ‖trigD n c s‖ :=
      (Continuous.rpow_const hTc.norm (fun _ => Or.inr (by linarith))).mul hDc.norm
    have hc2 : Continuous fun s => ‖trig n c s‖ ^ p := Continuous.rpow_const hTc.norm (fun _ => Or.inr (by linarith))
    have hc3 : Continuous fun s => ‖trigD n c s‖ ^ p := Continuous.rpow_const hDc.norm (fun _ => Or.inr (by linarith))
    calc ∫ s in (0 : ℝ)..1, ‖trig n c s‖ ^ (p - 1) * ‖trigD n c s‖
        ≤ ∫ s in (0 : ℝ)..1, (K / q * ‖trig n c s‖ ^ p + (lam ^ p)⁻¹ / p * ‖trigD n c s‖ ^ p) :=
          intervalIntegral.integral_mono_on (by norm_num) (hc1.intervalIntegrable _ _)
            (((continuous_const.mul hc2).add (continuous_const.mul hc3)).intervalIntegrable _ _)
            (fun s _ => hpt s)
      _ = K / q * (∫ s in (0 : ℝ)..1, ‖trig n c s‖ ^ p) +
            (lam ^ p)⁻¹ / p * ∫ s in (0 : ℝ)..1, ‖trigD n c s‖ ^ p := by
          rw [intervalIntegral.integral_add
            (f := fun s => K / q * ‖trig n c s‖ ^ p)
            (g := fun s => (lam ^ p)⁻¹ / p * ‖trigD n c s‖ ^ p)
            ((continuous_const.mul hc2).intervalIntegrable _ _)
            ((continuous_const.mul hc3).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ K / q * (∫ s in (0 : ℝ)..1, ‖trig n c s‖ ^ p) +
            (lam ^ p)⁻¹ / p * (K ^ p * ∫ s in (0 : ℝ)..1, ‖trig n c s‖ ^ p) := by
          gcongr
      _ = K * ∫ s in (0 : ℝ)..1, ‖trig n c s‖ ^ p := by
          have hlp : (lam ^ p)⁻¹ * K ^ p = K := by
            rw [hlam, ← Real.rpow_mul hKpos.le, ← Real.rpow_neg hKpos.le,
              ← Real.rpow_add hKpos]
            have : -(1 / q * p) + p = 1 := by
              have h1 : p * (p⁻¹ + q⁻¹) = p := by rw [hinv]; ring
              have h2 : p * p⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
              have h3 : p * (p⁻¹ + q⁻¹) = p * p⁻¹ + p * q⁻¹ := by ring
              have : 1 / q * p = p * q⁻¹ := by ring
              linarith
            rw [this, Real.rpow_one]
          set A := ∫ s in (0 : ℝ)..1, ‖trig n c s‖ ^ p
          calc K / q * A + (lam ^ p)⁻¹ / p * (K ^ p * A)
              = K / q * A + ((lam ^ p)⁻¹ * K ^ p) / p * A := by ring
            _ = K / q * A + K / p * A := by rw [hlp]
            _ = K * A * (p⁻¹ + q⁻¹) := by ring
            _ = K * A := by rw [hinv]; ring

/-- the sum estimate at chosen near-maximisers -/
theorem sampling_at {ι : Type*} [Fintype ι] [DecidableEq ι] (hB : Lit_Zyg02_LpBernstein)
    (n : ℕ) (c : ℤ → ℂ) {p : ℝ} (hp : 1 ≤ p) (y x : ι → ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ i j, i ≠ j → ∀ m : ℤ, δ ≤ |y i - y j - m|)
    (hx : ∀ i, |x i - y i| ≤ δ / 2) :
    ∑ i, ‖trig n c (x i)‖ ^ p ≤
      (δ⁻¹ + 2 * π * p * n) * ∫ s in (0 : ℝ)..1, ‖trig n c s‖ ^ p := by
  have hTc := continuous_trig n c
  have hDc := continuous_trigD n c
  have hT : ∀ x, HasDerivAt (trig n c) (trigD n c x) x := hasDerivAt_trig n c
  have hG : Continuous fun s => ‖trig n c s‖ ^ p :=
    Continuous.rpow_const hTc.norm (fun _ => Or.inr (by linarith))
  have hH : Continuous fun s => ‖trig n c s‖ ^ (p - 1) * ‖trigD n c s‖ :=
    (Continuous.rpow_const hTc.norm (fun _ => Or.inr (by linarith))).mul hDc.norm
  have hGp : Function.Periodic (fun s => ‖trig n c s‖ ^ p) 1 := fun s => by simp [trig_periodic]
  have hHp : Function.Periodic (fun s => ‖trig n c s‖ ^ (p - 1) * ‖trigD n c s‖) 1 := fun s => by
    simp [trig_periodic, trigD_periodic]
  have h1 := pack_int (fun s => ‖trig n c s‖ ^ p) hG (fun s => by positivity) hGp y hδ0 hδ1 hsep
  have h2 := pack_int (fun s => ‖trig n c s‖ ^ (p - 1) * ‖trigD n c s‖) hH
    (fun s => by positivity) hHp y hδ0 hδ1 hsep
  have hi : ∀ i, ‖trig n c (x i)‖ ^ p ≤
      δ⁻¹ * (∫ s in (y i - δ / 2)..(y i + δ / 2), ‖trig n c s‖ ^ p) +
      p * ∫ s in (y i - δ / 2)..(y i + δ / 2), ‖trig n c s‖ ^ (p - 1) * ‖trigD n c s‖ := by
    intro i
    have := step0 (trig n c) (trigD n c) hT hDc hp (a := y i - δ / 2) (b := y i + δ / 2)
      (x := x i) (by linarith) ⟨by linarith [(abs_le.1 (hx i)).1], by linarith [(abs_le.1 (hx i)).2]⟩
    rw [show y i + δ / 2 - (y i - δ / 2) = δ by ring] at this
    rw [intervalIntegral.integral_const_mul] at this
    exact this
  calc ∑ i, ‖trig n c (x i)‖ ^ p
      ≤ ∑ i, (δ⁻¹ * (∫ s in (y i - δ / 2)..(y i + δ / 2), ‖trig n c s‖ ^ p) +
        p * ∫ s in (y i - δ / 2)..(y i + δ / 2), ‖trig n c s‖ ^ (p - 1) * ‖trigD n c s‖) :=
        Finset.sum_le_sum fun i _ => hi i
    _ = δ⁻¹ * ∑ i, (∫ s in (y i - δ / 2)..(y i + δ / 2), ‖trig n c s‖ ^ p) +
        p * ∑ i, ∫ s in (y i - δ / 2)..(y i + δ / 2), ‖trig n c s‖ ^ (p - 1) * ‖trigD n c s‖ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ δ⁻¹ * (∫ s in (0 : ℝ)..1, ‖trig n c s‖ ^ p) +
        p * ∫ s in (0 : ℝ)..1, ‖trig n c s‖ ^ (p - 1) * ‖trigD n c s‖ := by
        gcongr
    _ ≤ δ⁻¹ * (∫ s in (0 : ℝ)..1, ‖trig n c s‖ ^ p) +
        p * ((2 * π * n) * ∫ s in (0 : ℝ)..1, ‖trig n c s‖ ^ p) := by
        gcongr; exact holder_bern hB n c hp
    _ = _ := by ring

/-- **N3.5 `lem:sampling`** (sup form). `ι` finite, `y i` pairwise `δ`-separated modulo `1`,
`0 < δ ≤ 1`, `p ≥ 1`, `T` a trigonometric polynomial of degree `≤ n`:
`∑ᵢ sup_{|x - yᵢ| ≤ δ/2} |T x|^p ≤ (δ⁻¹ + 2π p n) ∫₀¹ |T|^p`. Input: `Lit_Zyg02_LpBernstein`. -/
theorem lem_sampling {ι : Type*} [Fintype ι] [DecidableEq ι] (hB : Lit_Zyg02_LpBernstein)
    (n : ℕ) (c : ℤ → ℂ) {p : ℝ} (hp : 1 ≤ p) (y : ι → ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ i j, i ≠ j → ∀ m : ℤ, δ ≤ |y i - y j - m|) :
    ∑ i, sSup ((fun x => ‖trig n c x‖ ^ p) '' Set.Icc (y i - δ / 2) (y i + δ / 2)) ≤
      (δ⁻¹ + 2 * π * p * n) * ∫ s in (0 : ℝ)..1, ‖trig n c s‖ ^ p := by
  have hG : Continuous fun s => ‖trig n c s‖ ^ p :=
    Continuous.rpow_const (continuous_trig n c).norm (fun _ => Or.inr (by linarith))
  have hex : ∀ i, ∃ xi ∈ Set.Icc (y i - δ / 2) (y i + δ / 2),
      IsMaxOn (fun s => ‖trig n c s‖ ^ p) (Set.Icc (y i - δ / 2) (y i + δ / 2)) xi := fun i =>
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (by linarith)) hG.continuousOn
  choose x hxm hxmax using hex
  have hsup : ∀ i, sSup ((fun x => ‖trig n c x‖ ^ p) '' Set.Icc (y i - δ / 2) (y i + δ / 2)) =
      ‖trig n c (x i)‖ ^ p := fun i => by
    apply IsGreatest.csSup_eq
    refine ⟨⟨x i, hxm i, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hxmax i hz
  simp_rw [hsup]
  exact sampling_at hB n c hp y x hδ0 hδ1 hsep fun i => by
    have := hxm i
    rw [abs_le]; constructor <;> linarith [this.1, this.2]

end
end H4P.SpecD5.N35
