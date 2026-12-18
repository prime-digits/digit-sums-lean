import DigitSums.H4P.HL.D.G8_StatCount
import DigitSums.H4P.HL.D.G0_Assembly
import DigitSums.H4P.HL.D.G9_Fejer

/-!
# Node G9 (Case 1 of `lem:grh-L2`, v7.1 l.240–251): `L²` of the stationary main term

We prove `Case1.G9_MainL2` from the local zero count `Inputs.RvM_LocalCount` (the input already
used for G8; no new input).

Route (differs from the paper's in one point, see below):
1. `mainTerm` depends on `ξ` only through `|ξ|`, so the window `|ξ − λ| ≤ 1/(2V)` may be taken with
   `λ > 0`; on it `|ξ| ∈ [a, b]`, `a = |λ| − 1/(2V) ≥ |λ|/2`, `b = |λ| + 1/(2V)`.
2. `ξ = e^v` (l.244: `v = log(|ξ|/|λ|)` up to a shift): `∫_a^b |M(ξ)|² dξ = ∫_α^β |∑_ρ m_ρ B_γ(v)|² dv`
   with `α = log a`, `β = log b`, `β − α ≤ 2/U ≤ 1`, and
   `B_γ(v) = e^{iγ(c_γ − v)} w(|γ|/(2π e^v))`, `c_γ = log(|γ|/(2πe))` (`statMain_exp`).
3. Expanding the square (`expand_sq`): `≤ ∑_{ρ,ρ'} m_ρ m_ρ' |∫_α^β e^{-i(γ−γ')v} g(v) dv|` with
   `g = w(|γ|/(2πe^v)) w(|γ'|/(2πe^v))`, which is `Λ`-Lipschitz on `[α, ∞)`, `Λ ≪ X/X₁ = L^{A+10}`.
4. The kernel `osc_kernel` (`G9_Fejer.lean`): `|∫…| ≤ π(1 + Λ)/max(⌊|γ − γ'|⌋, 1)`.
5. Shells `⌊|γ − γ'|⌋ = k` contain `≪ log(r(|γ| + k + 2)) ≪ L` zeros (`RvM_LocalCount`), so
   `∑_{ρ'} m_ρ' / max(k, 1) ≪ L · (2 + log N) ≪ L²` (`shell_sum`), and `∑_ρ m_ρ ≪ T L` (G8).
   Total: `≪ T L³ · L^{A+10} = |λ| X L^{A+13} ≤ |λ| X L^{2A+22}`.

Difference from the paper (l.242–250): the paper first removes the weight `w(|γ|/(2π|ξ|))` by
Mellin inversion and Cauchy–Schwarz in `τ` (losing `L^{2A+20}`), then uses a Fejér majorant of the
window. We keep the weight inside the integral and use its Lipschitz bound `|w'| ≪ X₁^{-1}`
(`cutoffW_deriv_bound`, node G3) in the shift form of the first-derivative test; this avoids Mellin
inversion entirely and gives the stronger `|λ| X L^{A+13}`. The stated bound `|λ| X L^{2A+22}`
follows since `L ≥ 1`.
-/

open MeasureTheory Set Complex
open H4P.SpecHL
open scoped Real

namespace H4P.HL.D.Case1

open H4P.HL.C3

/-! ### The cutoff in the `v`-variable -/

/-- `w(|γ|/(2π e^v))`. -/
noncomputable def W (A X γ v : ℝ) : ℝ := wc A X (|γ| / (2 * π * Real.exp v))

/-- `c_γ = log(|γ|/(2πe))`. -/
noncomputable def cγ (γ : ℝ) : ℝ := Real.log (|γ| / (2 * π * Real.exp 1))

/-- `B_γ(v) = e^{iγ(c_γ − v)} w(|γ|/(2π e^v))`. -/
noncomputable def Bv (A X γ v : ℝ) : ℂ :=
  Complex.exp (((γ * (cγ γ - v) : ℝ) : ℂ) * I) * (W A X γ v : ℂ)

lemma W_cont (A X γ : ℝ) : Continuous (W A X γ) := by
  unfold W wc
  exact (DigitSums.H4P.HL.C.cutoffW_contDiff X (X1 A X)).continuous.comp
    (continuous_const.div (continuous_const.mul Real.continuous_exp)
      (fun v => show (2 * π * Real.exp v : ℝ) ≠ 0 by have := Real.exp_pos v; positivity))

lemma W_abs_le (A X γ v : ℝ) : |W A X γ v| ≤ 1 := by
  unfold W wc
  rw [abs_of_nonneg (DigitSums.H4P.HL.C.cutoffW_nonneg _ _ _)]
  exact DigitSums.H4P.HL.C.cutoffW_le_one _ _ _

lemma Bv_cont (A X γ : ℝ) : Continuous (Bv A X γ) := by
  unfold Bv
  exact (Complex.continuous_exp.comp (by fun_prop)).mul
    (Complex.continuous_ofReal.comp (W_cont A X γ))

/-- `w` is Lipschitz with constant `≪ X₁^{-1}` (from node G3). -/
theorem wc_lip : ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ A X : ℝ, 0 < X1 A X → ∀ x y : ℝ,
    |wc A X x - wc A X y| ≤ C1 * (X1 A X)⁻¹ * |x - y| := by
  obtain ⟨C, hC0, hC⟩ := DigitSums.H4P.HL.C.cutoffW_deriv_bound 1
  refine ⟨C, hC0, fun A X hX1 x y => ?_⟩
  have hd : Differentiable ℝ (DigitSums.H4P.HL.C.cutoffW X (X1 A X)) :=
    (DigitSums.H4P.HL.C.cutoffW_contDiff X (X1 A X)).differentiable (by simp)
  have hb : ∀ z ∈ (univ : Set ℝ), ‖deriv (DigitSums.H4P.HL.C.cutoffW X (X1 A X)) z‖ ≤
      C * (X1 A X)⁻¹ := by
    intro z _
    have := hC X (X1 A X) hX1 z
    rw [iteratedDeriv_one, pow_one] at this
    rwa [Real.norm_eq_abs]
  have := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hd z) hb convex_univ (mem_univ y)
    (mem_univ x)
  simpa [wc, Real.norm_eq_abs] using this

lemma exp_neg_lip {α u v : ℝ} (hu : α ≤ u) (hv : α ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ Real.exp (-α) * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u]; exact this hv hu (le_of_not_ge huv)
  have h1 : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by
    rw [← Real.exp_add]; ring_nf
  have h2 := Real.add_one_le_exp (-(v - u))
  have h3 : Real.exp (-(v - u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h4 : Real.exp (-u) ≤ Real.exp (-α) := Real.exp_le_exp.mpr (by linarith)
  have h5 := Real.exp_pos (-u)
  rw [h1, abs_of_nonneg (by nlinarith), abs_of_nonpos (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h2 h5.le,
    mul_le_mul_of_nonneg_right h4 (by linarith : 0 ≤ v - u)]

/-- `v ↦ w(|γ|/(2π e^v))` is Lipschitz on `[α, ∞)` with constant `C₁ X₁^{-1} (|γ|/2π) e^{-α}`. -/
lemma W_lip {C1 A X : ℝ} (hC1 : ∀ x y : ℝ, |wc A X x - wc A X y| ≤ C1 * (X1 A X)⁻¹ * |x - y|)
    (hC10 : 0 ≤ C1 * (X1 A X)⁻¹) (γ : ℝ) {α u v : ℝ} (hu : α ≤ u) (hv : α ≤ v) :
    |W A X γ u - W A X γ v| ≤ C1 * (X1 A X)⁻¹ * (|γ| / (2 * π) * Real.exp (-α)) * |u - v| := by
  unfold W
  refine (hC1 _ _).trans ?_
  have e : ∀ t, |γ| / (2 * π * Real.exp t) = |γ| / (2 * π) * Real.exp (-t) := fun t => by
    rw [Real.exp_neg]; field_simp
  rw [e u, e v, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ |γ| / (2 * π)),
    mul_assoc (C1 * (X1 A X)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ hC10
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_neg_lip hu hv) (by positivity)

/-- The stationary main term at `ξ = e^v`. -/
lemma statMain_exp (A X lam γ v : ℝ) (hγ : γ ≠ 0) :
    statMain A X lam (Real.exp v) γ =
      cpm lam * ((Real.exp v ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Bv A X γ v := by
  have hev : |Real.exp v| = Real.exp v := abs_of_pos (Real.exp_pos v)
  have hg : 0 < |γ| := abs_pos.mpr hγ
  unfold statMain Bv W
  rw [hev]
  have hx : 0 < |γ| / (2 * π * Real.exp 1 * Real.exp v) := by positivity
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le]
  have hlog : Real.log (|γ| / (2 * π * Real.exp 1 * Real.exp v)) = cγ γ - v := by
    rw [← div_div, Real.log_div (by positivity) (Real.exp_pos v).ne', Real.log_exp]; rfl
  rw [hlog, show ((cγ γ - v : ℝ) : ℂ) * ((γ : ℂ) * I) = ((γ * (cγ γ - v) : ℝ) : ℂ) * I by
    push_cast; ring]
  ring

lemma Bv_pair (A X γ γ' v : ℝ) :
    Bv A X γ v * (starRingEnd ℂ) (Bv A X γ' v) =
      Complex.exp (((γ * cγ γ - γ' * cγ γ' : ℝ) : ℂ) * I) *
        (ph (γ - γ') v * ((W A X γ v * W A X γ' v : ℝ) : ℂ)) := by
  unfold Bv ph
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I]
  have h : Complex.exp (((γ * (cγ γ - v) : ℝ) : ℂ) * I) *
      Complex.exp (((γ' * (cγ γ' - v) : ℝ) : ℂ) * -I) =
      Complex.exp (((γ * cγ γ - γ' * cγ γ' : ℝ) : ℂ) * I) *
        Complex.exp (-(((γ - γ' : ℝ) : ℂ) * (v : ℂ)) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  calc _ = (Complex.exp (((γ * (cγ γ - v) : ℝ) : ℂ) * I) *
        Complex.exp (((γ' * (cγ γ' - v) : ℝ) : ℂ) * -I)) * ((W A X γ v : ℂ) * (W A X γ' v : ℂ)) := by
        ring
    _ = _ := by rw [h]; push_cast; ring

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e; rw [Complex.norm_exp]; simp

lemma norm_cpm (lam : ℝ) : ‖cpm lam‖ = 1 := by
  unfold cpm; split_ifs <;> exact norm_e _

/-! ### Expanding the square -/

theorem expand_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (hf : ∀ i, Continuous (f i))
    {α β : ℝ} (hαβ : α ≤ β) :
    ∫ v in α..β, ‖∑ i ∈ s, f i v‖ ^ 2 ≤
      ∑ i ∈ s, ∑ j ∈ s, ‖∫ v in α..β, f i v * (starRingEnd ℂ) (f j v)‖ := by
  have hpt : ∀ v, ((‖∑ i ∈ s, f i v‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, f i v * (starRingEnd ℂ) (f j v) := by
    intro v
    rw [← Finset.sum_mul_sum, ← map_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hc : ∀ i j, Continuous (fun v => f i v * (starRingEnd ℂ) (f j v)) := fun i j =>
    (hf i).mul (Complex.continuous_conj.comp (hf j))
  have hint : ((∫ v in α..β, ‖∑ i ∈ s, f i v‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, ∫ v in α..β, f i v * (starRingEnd ℂ) (f j v) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      (continuous_finsetSum s (fun j _ => hc i j)).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hc i j).intervalIntegrable _ _)]
  have h0 : 0 ≤ ∫ v in α..β, ‖∑ i ∈ s, f i v‖ ^ 2 :=
    intervalIntegral.integral_nonneg hαβ (fun _ _ => by positivity)
  calc ∫ v in α..β, ‖∑ i ∈ s, f i v‖ ^ 2
      = ‖((∫ v in α..β, ‖∑ i ∈ s, f i v‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg h0]
    _ = ‖∑ i ∈ s, ∑ j ∈ s, ∫ v in α..β, f i v * (starRingEnd ℂ) (f j v)‖ := by rw [hint]
    _ ≤ ∑ i ∈ s, ‖∑ j ∈ s, ∫ v in α..β, f i v * (starRingEnd ℂ) (f j v)‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun i _ => norm_sum_le _ _)

/-! ### Shells of zeros -/

lemma harmonic_max (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / max (k : ℝ) 1 ≤ 2 + Real.log N := by
  rw [Finset.sum_range_succ']
  have h1 : ∑ k ∈ Finset.range N, (1 : ℝ) / max ((k + 1 : ℕ) : ℝ) 1 = (harmonic N : ℝ) := by
    rw [harmonic]; push_cast
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [max_eq_left (by have := k.cast_nonneg (α := ℝ); linarith), one_div]
  rw [h1]
  have := harmonic_le_one_add_log N
  simp only [Nat.cast_zero, zero_le_one, max_eq_right, ne_eq, one_ne_zero, not_false_eq_true,
    div_self]
  linarith

/-- **Shell sum.** For a finite set `Z` of nontrivial zeros and a height `γ`, if every `ρ' ∈ Z` has
`⌊|γ − γ'|⌋ ≤ N` and `log(r(|γ ± k| + 2)) ≤ Lg` for `k ≤ N`, then
`∑_{ρ' ∈ Z} m_ρ' / max(⌊|γ − γ'|⌋, 1) ≤ C Lg (2 + log N)`. -/
theorem shell_sum (hR : Inputs.RvM_LocalCount) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
      ∀ (Z : Finset ℂ), (∀ ρ ∈ Z, ρ ∈ NTZ χ) → ∀ (γ Lg : ℝ) (N : ℕ),
        (∀ ρ ∈ Z, ⌊|γ - ρ.im|⌋₊ ≤ N) →
        (∀ k : ℕ, k ≤ N → Real.log (r * (|γ + k| + 2)) ≤ Lg ∧
          Real.log (r * (|γ - k| + 2)) ≤ Lg) →
        ∑ ρ ∈ Z, (mult χ ρ : ℝ) / max (⌊|γ - ρ.im|⌋₊ : ℝ) 1 ≤ C * Lg * (2 + Real.log N) := by
  obtain ⟨C₀, hC₀⟩ := hR
  refine ⟨2 * |C₀|, by positivity, ?_⟩
  intro r _ χ hχ Z hZ γ Lg N hN hLg
  classical
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hlogpos : ∀ t : ℝ, 0 ≤ Real.log ((r : ℝ) * (|t| + 2)) := fun t =>
    Real.log_nonneg (by have := abs_nonneg t; nlinarith)
  have hLg0 : 0 ≤ Lg := le_trans (hlogpos _) (hLg 0 (Nat.zero_le _)).1
  -- window count, as a Finset bound
  have hwin : ∀ (t : ℝ) (P : Finset ℂ), (∀ ρ ∈ P, ρ ∈ NTZ χ ∧ |ρ.im - t| < 1) →
      ∑ ρ ∈ P, (mult χ ρ : ℝ) ≤ |C₀| * Real.log ((r : ℝ) * (|t| + 2)) := by
    intro t P hP
    obtain ⟨hfin, hsum⟩ := hC₀ r χ hχ t
    refine le_trans ?_ (hsum.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hlogpos t)))
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ρ hρ; rw [Set.Finite.mem_toFinset]; exact hP ρ hρ
    · intro _ _ _; positivity
  -- each shell
  have hshell : ∀ k ∈ Finset.range (N + 1),
      ∑ ρ ∈ Z with ⌊|γ - ρ.im|⌋₊ = k, (mult χ ρ : ℝ) ≤ 2 * |C₀| * Lg := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun ρ : ℂ => γ ≤ ρ.im)]
    have hA := hwin (γ + k) ((Z.filter fun ρ => ⌊|γ - ρ.im|⌋₊ = k).filter fun ρ => γ ≤ ρ.im)
      (by
        intro ρ hρ
        simp only [Finset.mem_filter] at hρ
        obtain ⟨⟨hρZ, hfl⟩, hle⟩ := hρ
        refine ⟨hZ ρ hρZ, ?_⟩
        have habs : |γ - ρ.im| = ρ.im - γ := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
        rw [habs] at hfl
        have h1 := Nat.floor_le (show 0 ≤ ρ.im - γ by linarith)
        have h2 := Nat.lt_floor_add_one (ρ.im - γ)
        rw [hfl] at h1 h2
        rw [abs_lt]; constructor <;> linarith)
    have hB := hwin (γ - k) ((Z.filter fun ρ => ⌊|γ - ρ.im|⌋₊ = k).filter fun ρ => ¬ γ ≤ ρ.im)
      (by
        intro ρ hρ
        simp only [Finset.mem_filter] at hρ
        obtain ⟨⟨hρZ, hfl⟩, hle⟩ := hρ
        push Not at hle
        refine ⟨hZ ρ hρZ, ?_⟩
        have habs : |γ - ρ.im| = γ - ρ.im := abs_of_nonneg (by linarith)
        rw [habs] at hfl
        have h1 := Nat.floor_le (show 0 ≤ γ - ρ.im by linarith)
        have h2 := Nat.lt_floor_add_one (γ - ρ.im)
        rw [hfl] at h1 h2
        rw [abs_lt]; constructor <;> linarith)
    have := hLg k hkN
    have hA' : |C₀| * Real.log ((r : ℝ) * (|γ + k| + 2)) ≤ |C₀| * Lg :=
      mul_le_mul_of_nonneg_left this.1 (abs_nonneg _)
    have hB' : |C₀| * Real.log ((r : ℝ) * (|γ - k| + 2)) ≤ |C₀| * Lg :=
      mul_le_mul_of_nonneg_left this.2 (abs_nonneg _)
    linarith
  rw [← Finset.sum_fiberwise_of_maps_to (s := Z) (t := Finset.range (N + 1))
    (g := fun ρ => ⌊|γ - ρ.im|⌋₊) (fun ρ hρ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hN ρ hρ)))]
  have hfib : ∀ k ∈ Finset.range (N + 1),
      ∑ ρ ∈ Z with ⌊|γ - ρ.im|⌋₊ = k, (mult χ ρ : ℝ) / max (⌊|γ - ρ.im|⌋₊ : ℝ) 1 ≤
        2 * |C₀| * Lg * (1 / max (k : ℝ) 1) := by
    intro k hk
    have : ∑ ρ ∈ Z with ⌊|γ - ρ.im|⌋₊ = k, (mult χ ρ : ℝ) / max (⌊|γ - ρ.im|⌋₊ : ℝ) 1 =
        (∑ ρ ∈ Z with ⌊|γ - ρ.im|⌋₊ = k, (mult χ ρ : ℝ)) * (1 / max (k : ℝ) 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun ρ hρ => ?_)
      rw [(Finset.mem_filter.mp hρ).2]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (hshell k hk) (by positivity)
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (harmonic_max N) (by positivity)

/-! ### The positive window -/

/-- `log(r(t + 2)) ≤ (B + 105) L` for `0 ≤ t ≤ 30πT`, `r ≤ L^B`, `T ≤ X`. -/
lemma log_bound {A X T t : ℝ} {r : ℕ} (hX : 2 ≤ X) (hL1 : 1 ≤ Real.log X) (hr1 : (1 : ℝ) ≤ r)
    (hrB : (r : ℝ) ≤ Real.log X ^ expB A) (hB : 0 < expB A) (hTX : T ≤ X) (ht0 : 0 ≤ t)
    (ht : t ≤ 30 * π * T) :
    Real.log ((r : ℝ) * (t + 2)) ≤ (expB A + 105) * Real.log X := by
  set L := Real.log X
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < L := by linarith
  have hpi : π < 3.2 := by linarith [Real.pi_lt_d2]
  have hX7 : 100 * X ≤ X ^ 8 := by
    have : (128 : ℝ) ≤ X ^ 7 := by
      calc (128 : ℝ) = 2 ^ 7 := by norm_num
        _ ≤ X ^ 7 := pow_le_pow_left₀ (by norm_num) hX 7
    have e : X ^ 8 = X * X ^ 7 := by ring
    rw [e]; nlinarith
  have hLB : 0 < L ^ expB A := Real.rpow_pos_of_pos hLpos _
  have h1 : (r : ℝ) * (t + 2) ≤ L ^ expB A * X ^ 8 := by
    apply mul_le_mul hrB _ (by linarith) hLB.le
    have h1 : π * T ≤ π * X := mul_le_mul_of_nonneg_left hTX Real.pi_pos.le
    have h2 : π * X ≤ 3.2 * X := by nlinarith
    linarith
  have hlogL : Real.log L ≤ L := by have := Real.log_le_sub_one_of_pos hLpos; linarith
  calc Real.log ((r : ℝ) * (t + 2)) ≤ Real.log (L ^ expB A * X ^ 8) :=
        Real.log_le_log (by positivity) h1
    _ = expB A * Real.log L + 8 * L := by
        rw [Real.log_mul hLB.ne' (by positivity), Real.log_rpow hLpos, Real.log_pow]; push_cast; ring
    _ ≤ expB A * L + 105 * L := by nlinarith
    _ = (expB A + 105) * L := by ring

lemma mainTerm_neg {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (A X lam y : ℝ) :
    mainTerm χ A X lam (-y) = mainTerm χ A X lam y := by
  unfold mainTerm statMain; simp only [abs_neg]

set_option maxHeartbeats 1600000 in
/-- **G9 on the positive window `[|λ| − 1/(2V), |λ| + 1/(2V)]`.** -/
theorem posWin_bound (hR : Inputs.RvM_LocalCount) : ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ K : ℝ,
    ∀ (X V : ℝ) (q : ℕ) (lam : ℝ), FarRegime A δ X V q lam →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive → r ≤ q →
        IntervalIntegrable (fun y => ‖mainTerm χ A X lam y‖ ^ 2) volume
            (|lam| - 1 / (2 * V)) (|lam| + 1 / (2 * V)) ∧
          ∫ y in (|lam| - 1 / (2 * V))..(|lam| + 1 / (2 * V)), ‖mainTerm χ A X lam y‖ ^ 2 ≤
            K * |lam| * X * Real.log X ^ (2 * A + 22) := by
  intro A hA δ hδ
  obtain ⟨C8, hC8⟩ := g8_statCount hR A hA δ hδ
  obtain ⟨Cs, hCs0, hCs⟩ := shell_sum hR
  obtain ⟨C1, hC10, hC1⟩ := wc_lip
  have hB := expB_pos (by linarith : (0 : ℝ) ≤ A)
  refine ⟨|C8| * (π * (1 + 20 * C1)) * Cs * (expB A + 105) * 10, ?_⟩
  intro X V q lam hF r _ χ hχ hrq
  obtain ⟨hL1, hVpos, hU, hT, hlam1, -⟩ := far_facts hA hF
  have hX : 2 ≤ X := hF.1
  have hXpos : 0 < X := by linarith
  set L := Real.log X with hLdef
  have hLpos : 0 < L := by linarith
  set T := X * |lam| with hTdef
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
  have hTpos : 0 < T := lt_of_lt_of_le hsX hT
  have hlampos : 0 < |lam| := by
    by_contra hc; push Not at hc
    have : T ≤ 0 := by rw [hTdef]; exact mul_nonpos_of_nonneg_of_nonpos hXpos.le hc
    linarith
  have hTX : T ≤ X := by
    rw [hTdef]; calc X * |lam| ≤ X * 1 := mul_le_mul_of_nonneg_left hlam1 hXpos.le
      _ = X := mul_one X
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hrB : (r : ℝ) ≤ L ^ expB A := le_trans (by exact_mod_cast hrq) hF.2.2.2.2.1
  have hpi := Real.pi_pos
  -- the window in `y = |ξ|` and in `v = log y`
  set a := |lam| - 1 / (2 * V) with hadef
  set b := |lam| + 1 / (2 * V) with hbdef
  have h2V : 1 / (2 * V) < |lam| / 4 := by
    have : 1 / (2 * V) = (1 / V) / 2 := by field_simp
    rw [this]; linarith
  have h2V0 : 0 < 1 / (2 * V) := by positivity
  have ha : |lam| / 2 ≤ a := by rw [hadef]; linarith
  have hapos : 0 < a := by linarith
  have hab : a ≤ b := by rw [hadef, hbdef]; linarith
  set α := Real.log a with hαdef
  set β := Real.log b with hβdef
  have hea : Real.exp α = a := Real.exp_log hapos
  have heb : Real.exp β = b := Real.exp_log (by linarith)
  have hαβ : α ≤ β := Real.log_le_log hapos hab
  have hℓ : β - α ≤ 1 := by
    have h1 : β - α = Real.log (b / a) := by rw [Real.log_div (by linarith) hapos.ne']
    have h2 := Real.log_le_sub_one_of_pos (show 0 < b / a by positivity)
    have h3 : b / a ≤ 2 := by rw [div_le_iff₀ hapos]; rw [hadef, hbdef]; linarith
    linarith
  -- the zeros
  obtain ⟨hfin, hcnt⟩ := hC8 X V q lam hF r χ hχ hrq
  set Z := hfin.toFinset with hZdef
  have hZ : ∀ ρ ∈ Z, ρ ∈ NTZ χ ∧ π / 2 * T ≤ |ρ.im| ∧ |ρ.im| ≤ 10 * π * T := by
    intro ρ hρ
    rw [hZdef, Set.Finite.mem_toFinset] at hρ
    exact ⟨hρ.1, hρ.2.2.1, hρ.2.2.2⟩
  have hne : ∀ ρ ∈ Z, ρ.im ≠ 0 := by
    intro ρ hρ h0
    have := (hZ ρ hρ).2.1
    rw [h0, abs_zero] at this
    have : 0 < π / 2 * T := by positivity
    linarith
  -- the `v`-side sum
  set S : ℝ → ℂ := fun v => ∑ ρ ∈ Z, (mult χ ρ : ℂ) * Bv A X ρ.im v with hSdef
  have hScont : Continuous S :=
    continuous_finsetSum _ (fun ρ _ => continuous_const.mul (Bv_cont A X ρ.im))
  set G : ℝ → ℝ := fun y => ‖mainTerm χ A X lam y‖ ^ 2 with hGdef
  have hpt : ∀ v, (G ∘ Real.exp) v * Real.exp v = ‖S v‖ ^ 2 := by
    intro v
    have hm : mainTerm χ A X lam (Real.exp v) =
        (cpm lam * ((Real.exp v ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * S v := by
      unfold mainTerm
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin, hSdef, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ρ hρ => ?_)
      rw [statMain_exp A X lam ρ.im v (hne ρ hρ)]; ring
    have hs : (Real.exp v ^ (-(1 / 2 : ℝ))) ^ 2 * Real.exp v = 1 := by
      rw [← Real.exp_mul, sq, ← Real.exp_add, ← Real.exp_add,
        show v * -(1 / 2 : ℝ) + v * -(1 / 2) + v = 0 by ring, Real.exp_zero]
    simp only [Function.comp, hGdef]
    rw [hm, norm_mul, norm_mul, norm_cpm, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Real.exp_pos v).le _)]
    calc (1 * Real.exp v ^ (-(1 / 2 : ℝ)) * ‖S v‖) ^ 2 * Real.exp v
        = ((Real.exp v ^ (-(1 / 2 : ℝ))) ^ 2 * Real.exp v) * ‖S v‖ ^ 2 := by ring
      _ = ‖S v‖ ^ 2 := by rw [hs, one_mul]
  have hcov : IntervalIntegrable (fun v => (G ∘ Real.exp) v * Real.exp v) volume α β := by
    have : (fun v => (G ∘ Real.exp) v * Real.exp v) = fun v => ‖S v‖ ^ 2 := funext hpt
    rw [this]; exact (hScont.norm.pow 2).intervalIntegrable _ _
  have hexp1 : ContinuousOn Real.exp (uIcc α β) := Real.continuous_exp.continuousOn
  have hexp2 : ∀ x ∈ Ioo (min α β) (max α β), HasDerivAt Real.exp (Real.exp x) x :=
    fun x _ => Real.hasDerivAt_exp x
  have hexp3 : ∀ x ∈ Ioo (min α β) (max α β), 0 ≤ Real.exp x := fun x _ => (Real.exp_pos x).le
  have hint : IntervalIntegrable G volume a b := by
    have := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (g := G) hexp1 hexp2
      hexp3).mp hcov
    rwa [hea, heb] at this
  refine ⟨hint, ?_⟩
  have hcv : ∫ y in a..b, G y = ∫ v in α..β, ‖S v‖ ^ 2 := by
    have := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := G) hexp1 hexp2 hexp3
    rw [hea, heb] at this
    rw [← this]
    exact intervalIntegral.integral_congr (fun v _ => hpt v)
  show ∫ y in a..b, G y ≤ _
  rw [hcv]
  -- expanding the square
  have hexp := expand_sq Z (fun ρ v => (mult χ ρ : ℂ) * Bv A X ρ.im v)
    (fun ρ => continuous_const.mul (Bv_cont A X ρ.im)) hαβ
  refine hexp.trans ?_
  -- the kernel
  have hX1pos : 0 < X1 A X := by unfold X1; exact mul_pos hXpos (Real.rpow_pos_of_pos hLpos _)
  set Λ := 2 * (C1 * (X1 A X)⁻¹ * (10 * X)) with hΛdef
  have hΛ0 : 0 ≤ Λ := by positivity
  have hea' : Real.exp (-α) = a⁻¹ := by rw [Real.exp_neg, hea]
  have hγX : ∀ ρ ∈ Z, |ρ.im| / (2 * π) * Real.exp (-α) ≤ 10 * X := by
    intro ρ hρ
    rw [hea', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 := (hZ ρ hρ).2.2
    rw [mul_inv_le_iff₀ hapos]
    have : T ≤ 2 * X * a := by rw [hTdef]; nlinarith
    nlinarith
  set κ := π * (1 + (β - α) * Λ) with hκdef
  have hker : ∀ ρ ∈ Z, ∀ ρ' ∈ Z,
      ‖∫ v in α..β, (mult χ ρ : ℂ) * Bv A X ρ.im v *
          (starRingEnd ℂ) ((mult χ ρ' : ℂ) * Bv A X ρ'.im v)‖ ≤
        (mult χ ρ : ℝ) * ((mult χ ρ' : ℝ) * (κ / max (⌊|ρ.im - ρ'.im|⌋₊ : ℝ) 1)) := by
    intro ρ hρ ρ' hρ'
    set γ := ρ.im
    set γ' := ρ'.im
    set g : ℝ → ℂ := fun v => ((W A X γ v * W A X γ' v : ℝ) : ℂ) with hgdef
    have hfun : (fun v => (mult χ ρ : ℂ) * Bv A X γ v *
        (starRingEnd ℂ) ((mult χ ρ' : ℂ) * Bv A X γ' v)) = fun v =>
        ((mult χ ρ : ℂ) * (mult χ ρ' : ℂ) *
          Complex.exp (((γ * cγ γ - γ' * cγ γ' : ℝ) : ℂ) * I)) * (ph (γ - γ') v * g v) := by
      funext v
      rw [map_mul, Complex.conj_natCast,
        show (mult χ ρ : ℂ) * Bv A X γ v * ((mult χ ρ' : ℂ) * (starRingEnd ℂ) (Bv A X γ' v)) =
          ((mult χ ρ : ℂ) * (mult χ ρ' : ℂ)) * (Bv A X γ v * (starRingEnd ℂ) (Bv A X γ' v)) by
          ring, Bv_pair]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_natCast, Complex.norm_natCast, mul_one,
      mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hgc : Continuous g :=
      Complex.continuous_ofReal.comp ((W_cont A X γ).mul (W_cont A X γ'))
    have hgb : ∀ u, ‖g u‖ ≤ 1 := by
      intro u
      rw [hgdef, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc |W A X γ u| * |W A X γ' u| ≤ 1 * 1 :=
            mul_le_mul (W_abs_le _ _ _ _) (W_abs_le _ _ _ _) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hC1' : 0 ≤ C1 * (X1 A X)⁻¹ := by positivity
    have hlipW : ∀ γ₀ : ℝ, |γ₀| / (2 * π) * Real.exp (-α) ≤ 10 * X → ∀ u v, α ≤ u → α ≤ v →
        |W A X γ₀ u - W A X γ₀ v| ≤ C1 * (X1 A X)⁻¹ * (10 * X) * |u - v| := by
      intro γ₀ hγ₀ u v hu hv
      refine (W_lip (hC1 A X hX1pos) hC1' γ₀ hu hv).trans ?_
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left hγ₀ hC1'
    have hgl : ∀ u v, α ≤ u → α ≤ v → ‖g u - g v‖ ≤ Λ * |u - v| := by
      intro u v hu hv
      rw [hgdef]; simp only
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have e : W A X γ u * W A X γ' u - W A X γ v * W A X γ' v =
          (W A X γ u - W A X γ v) * W A X γ' u + W A X γ v * (W A X γ' u - W A X γ' v) := by ring
      rw [e]
      have h1 := hlipW γ (hγX ρ hρ) u v hu hv
      have h2 := hlipW γ' (hγX ρ' hρ') u v hu hv
      have h3 := W_abs_le A X γ' u
      have h4 := W_abs_le A X γ v
      calc |(W A X γ u - W A X γ v) * W A X γ' u + W A X γ v * (W A X γ' u - W A X γ' v)|
          ≤ |W A X γ u - W A X γ v| * |W A X γ' u| + |W A X γ v| * |W A X γ' u - W A X γ' v| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |W A X γ u - W A X γ v| * 1 + 1 * |W A X γ' u - W A X γ' v| := by
            gcongr
        _ ≤ Λ * |u - v| := by rw [hΛdef]; linarith
    exact osc_kernel g hgc hgb hαβ hℓ hΛ0 hgl (γ - γ')
  -- the double sum
  set N := ⌊20 * π * T⌋₊ with hNdef
  set Lg := (expB A + 105) * L with hLgdef
  have hshell : ∀ ρ ∈ Z, ∑ ρ' ∈ Z, (mult χ ρ' : ℝ) / max (⌊|ρ.im - ρ'.im|⌋₊ : ℝ) 1 ≤
      Cs * Lg * (2 + Real.log N) := by
    intro ρ hρ
    apply hCs r χ hχ Z (fun ρ' h => (hZ ρ' h).1) ρ.im Lg N
    · intro ρ' hρ'
      apply Nat.floor_mono
      have h1 := (hZ ρ hρ).2.2
      have h2 := (hZ ρ' hρ').2.2
      calc |ρ.im - ρ'.im| ≤ |ρ.im| + |ρ'.im| := abs_sub _ _
        _ ≤ 20 * π * T := by linarith
    · intro k hk
      have hkN : (k : ℝ) ≤ 20 * π * T := by
        have : (k : ℝ) ≤ N := by exact_mod_cast hk
        exact this.trans (Nat.floor_le (by positivity))
      have h1 := (hZ ρ hρ).2.2
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      constructor
      · apply log_bound hX hL1 hr1 hrB hB hTX (abs_nonneg _)
        calc |ρ.im + k| ≤ |ρ.im| + |(k : ℝ)| := abs_add_le _ _
          _ ≤ 30 * π * T := by rw [abs_of_nonneg hk0]; linarith
      · apply log_bound hX hL1 hr1 hrB hB hTX (abs_nonneg _)
        calc |ρ.im - k| ≤ |ρ.im| + |(k : ℝ)| := abs_sub _ _
          _ ≤ 30 * π * T := by rw [abs_of_nonneg hk0]; linarith
  have hκ0 : 0 ≤ κ := by have := mul_nonneg (by linarith : 0 ≤ β - α) hΛ0; positivity
  set H := Cs * Lg * (2 + Real.log N) with hHdef
  have hrow : ∀ ρ ∈ Z, ∑ ρ' ∈ Z,
      ‖∫ v in α..β, (mult χ ρ : ℂ) * Bv A X ρ.im v *
          (starRingEnd ℂ) ((mult χ ρ' : ℂ) * Bv A X ρ'.im v)‖ ≤ (mult χ ρ : ℝ) * (κ * H) := by
    intro ρ hρ
    refine (Finset.sum_le_sum (fun ρ' hρ' => hker ρ hρ ρ' hρ')).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have : ∑ ρ' ∈ Z, (mult χ ρ' : ℝ) * (κ / max (⌊|ρ.im - ρ'.im|⌋₊ : ℝ) 1) =
        κ * ∑ ρ' ∈ Z, (mult χ ρ' : ℝ) / max (⌊|ρ.im - ρ'.im|⌋₊ : ℝ) 1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun ρ' _ => by ring)
    rw [this]
    exact mul_le_mul_of_nonneg_left (hshell ρ hρ) hκ0
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [← Finset.sum_mul]
  -- the final arithmetic
  have hM : ∑ ρ ∈ Z, (mult χ ρ : ℝ) ≤ |C8| * T * L := by
    have := hcnt
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at this
    refine this.trans ?_
    rw [← hTdef]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hTpos.le)
      hLpos.le
  set P := L ^ (A + 10) with hPdef
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 (by linarith)
  have hX1X : (X1 A X)⁻¹ * X = P := by
    unfold X1
    rw [mul_inv, mul_comm X⁻¹, mul_assoc, inv_mul_cancel₀ hXpos.ne', mul_one,
      show -A - 10 = -(A + 10) by ring, Real.rpow_neg hLpos.le, inv_inv]
  have hΛP : Λ = 20 * C1 * P := by rw [hΛdef, ← hX1X]; ring
  have hκ : κ ≤ π * (1 + 20 * C1) * P := by
    rw [hκdef, hΛP]
    have hy : 0 ≤ 20 * C1 * P := by positivity
    have h1 : (β - α) * (20 * C1 * P) ≤ 20 * C1 * P := mul_le_of_le_one_left hy hℓ
    have h2 : (1 + 20 * C1) * P = P + 20 * C1 * P := by ring
    calc π * (1 + (β - α) * (20 * C1 * P)) ≤ π * (1 + 20 * C1 * P) :=
          mul_le_mul_of_nonneg_left (by linarith) hpi.le
      _ ≤ π * ((1 + 20 * C1) * P) := mul_le_mul_of_nonneg_left (by rw [h2]; linarith) hpi.le
      _ = π * (1 + 20 * C1) * P := by ring
  have hlogN : 2 + Real.log N ≤ 10 * L := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0]; simp; linarith
    · have hN1 : (N : ℝ) ≤ 20 * π * T := Nat.floor_le (by positivity)
      have hX7 : 100 * X ≤ X ^ 8 := by
        have : (128 : ℝ) ≤ X ^ 7 := by
          calc (128 : ℝ) = 2 ^ 7 := by norm_num
            _ ≤ X ^ 7 := pow_le_pow_left₀ (by norm_num) hX 7
        have e : X ^ 8 = X * X ^ 7 := by ring
        rw [e]; nlinarith
      have hpi' : π < 3.2 := by linarith [Real.pi_lt_d2]
      have hpT : π * T ≤ π * X := mul_le_mul_of_nonneg_left hTX hpi.le
      have hpX : π * X ≤ 3.2 * X := by nlinarith
      have : Real.log N ≤ Real.log (X ^ 8) :=
        Real.log_le_log (by exact_mod_cast hpos) (by linarith)
      rw [Real.log_pow] at this; push_cast at this
      linarith
  have hH : H ≤ Cs * ((expB A + 105) * L) * (10 * L) := by
    rw [hHdef, hLgdef]
    exact mul_le_mul_of_nonneg_left hlogN (by positivity)
  have hH0 : 0 ≤ H := by
    rw [hHdef]
    have : 0 ≤ 2 + Real.log N := by
      rcases Nat.eq_zero_or_pos N with h0 | hpos
      · rw [h0]; simp
      · have := Real.log_natCast_nonneg N; linarith
    positivity
  have hLpow : L * P * L * L ≤ L ^ (2 * A + 22) := by
    have : L * P * L * L = L ^ ((A + 10) + ((3 : ℕ) : ℝ)) := by
      rw [Real.rpow_add hLpos, Real.rpow_natCast, hPdef]; ring
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  calc (∑ ρ ∈ Z, (mult χ ρ : ℝ)) * (κ * H)
      ≤ (|C8| * T * L) * ((π * (1 + 20 * C1) * P) * (Cs * ((expB A + 105) * L) * (10 * L))) := by
        apply mul_le_mul hM (mul_le_mul hκ hH hH0 (by positivity)) (by positivity) (by positivity)
    _ = (|C8| * (π * (1 + 20 * C1)) * Cs * (expB A + 105) * 10) * T * (L * P * L * L) := by ring
    _ ≤ (|C8| * (π * (1 + 20 * C1)) * Cs * (expB A + 105) * 10) * T * L ^ (2 * A + 22) := by
        apply mul_le_mul_of_nonneg_left hLpow
        have : 0 ≤ 1 + 20 * C1 := by linarith
        positivity
    _ = (|C8| * (π * (1 + 20 * C1)) * Cs * (expB A + 105) * 10) * |lam| * X *
          L ^ (2 * A + 22) := by rw [hTdef]; ring

/-- **Node G9 (l.240–251), PROVED from the local zero count.** -/
theorem g9_mainL2 (hR : Inputs.RvM_LocalCount) : G9_MainL2 := by
  intro A hA δ hδ
  obtain ⟨K, hK⟩ := posWin_bound hR A hA δ hδ
  refine ⟨K, ?_⟩
  intro X V q lam hF r _ χ hχ hrq
  obtain ⟨hint, hbd⟩ := hK X V q lam hF r χ hχ hrq
  obtain ⟨-, hVpos, -, -, -, -⟩ := far_facts hA hF
  set G : ℝ → ℝ := fun y => ‖mainTerm χ A X lam y‖ ^ 2 with hGdef
  have hGneg : (fun y => G (-y)) = G := by
    funext y; simp only [hGdef]; rw [mainTerm_neg]
  set h := 1 / (2 * V) with hhdef
  have hh0 : 0 ≤ h := by positivity
  have hab : |lam| - h ≤ |lam| + h := by linarith
  suffices key : IntegrableOn G (Win lam V) ∧
      ∫ ξ in Win lam V, G ξ = ∫ y in (|lam| - h)..(|lam| + h), G y by
    exact ⟨key.1, key.2 ▸ hbd⟩
  rcases le_or_gt 0 lam with hl | hl
  · have hW : Win lam V = Icc (|lam| - h) (|lam| + h) := by rw [abs_of_nonneg hl]; rfl
    rw [hW]
    refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hint, ?_⟩
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  · have hW : Win lam V = Icc (-(|lam| + h)) (-(|lam| - h)) := by
      rw [abs_of_neg hl]; unfold Win; congr 1 <;> ring
    have hab' : -(|lam| + h) ≤ -(|lam| - h) := by linarith
    rw [hW]
    have hint' : IntervalIntegrable G volume (-(|lam| + h)) (-(|lam| - h)) := by
      have := (IntervalIntegrable.iff_comp_neg (f := G)).mp hint
      rw [hGneg] at this
      exact this.symm
    refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab').mp hint', ?_⟩
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab',
      ← intervalIntegral.integral_comp_neg]
    rw [hGneg]


/-! ### Consequences: G9 discharged in the assemblies -/

/-- The per-character bound from GRH, the local zero count and G5, G6, G7 (G8, G9 proved). -/
theorem perChar_of_G567 (hGRH : Inputs.DirichletGRH) (hR : Inputs.RvM_LocalCount)
    (h5 : G5_ExplicitFormula) (h6 : G6_NonStationary) (h7 : G7_StationaryPhase) :
    PerCharBound :=
  perChar_of_nodes hGRH h5 h6 h7 (g8_statCount hR) (g9_mainL2 hR)

/-- Case 1 of `lem:grh-L2` from GRH, the local zero count and the open nodes G5, G6, G7. -/
theorem case1_of_grh_G567 (hGRH : Inputs.DirichletGRH) (hR : Inputs.RvM_LocalCount)
    (h5 : G5_ExplicitFormula) (h6 : G6_NonStationary) (h7 : G7_StationaryPhase) : C3.Case1 :=
  case1_of_grh_nodes hGRH hR h5 h6 h7 (g9_mainL2 hR)

end H4P.HL.D.Case1

namespace H4P.HL.D

/-- **G0 without G9.** `lem:grh-L2` from the local zero count and the open children G5, G6, G7
and `LiftMeanSquare`, each under GRH. -/
theorem grhL2_of_nodes_G567 (hR : Case1.Inputs.RvM_LocalCount)
    (h5 : Inputs.DirichletGRH → Case1.G5_ExplicitFormula)
    (h6 : Inputs.DirichletGRH → Case1.G6_NonStationary)
    (h7 : Inputs.DirichletGRH → Case1.G7_StationaryPhase)
    (hL : Inputs.DirichletGRH → Case2.LiftMeanSquare) :
    H4P.HL.C2.Stmt.GrhL2 :=
  grhL2_of_nodes hR h5 h6 h7 (fun _ => Case1.g9_mainL2 hR) hL

end H4P.HL.D

#print axioms H4P.HL.D.Case1.expand_sq
#print axioms H4P.HL.D.Case1.shell_sum
#print axioms H4P.HL.D.Case1.statMain_exp
#print axioms H4P.HL.D.Case1.posWin_bound
#print axioms H4P.HL.D.Case1.g9_mainL2
#print axioms H4P.HL.D.Case1.perChar_of_G567
#print axioms H4P.HL.D.Case1.case1_of_grh_G567
#print axioms H4P.HL.D.grhL2_of_nodes_G567
