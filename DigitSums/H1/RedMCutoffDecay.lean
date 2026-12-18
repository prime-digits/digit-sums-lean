import Mathlib

/-!
# Decay of the Fourier transform of a product of shifted cutoffs (`prop:both`, ll. 2152–2153)

Source: `/tmp/final/P1.tex`, proof of `prop:both`, ll. 2152–2153: "The remaining product of four
smooth cutoffs is a periodic function of `t` with Fourier coefficients
`≪_J L^{-1}(1 + |j|/L)^{-J}`, uniformly in the lifts and the moduli."

Here a cutoff is `V(L(t + a))` with `V` smooth of compact support, `L > 0` the common scale
(`l/B ≍ L`) and `a` the lift. `cutoff_prod_decay`: for every `J` there is `C` (depending on
`V`, `J` and the number `k` of factors only) with
`|𝓕[∏_{i<k} V(L(· + a_i))](ξ)| · (1 + |ξ/L|^J) ≤ C / L` for all `L > 0`, all shifts `a_i` and
all real `ξ`. Since `(1 + |ξ|/L)^J ≤ 2^J (1 + |ξ/L|^J)`, this is the text's bound. The `j`-th
Fourier coefficient of the periodization `Σ_k G(t + k)` is `𝓕 G (j)` (Mathlib,
`Real.fourierCoeff_tsum_comp_add`), so this is the claimed bound on the coefficients.

Rigor: proved in Lean (standard axioms).
-/

open Real MeasureTheory Finset
open scoped FourierTransform BigOperators

noncomputable section

namespace DigitSums.H1.RedM

/-- Fourier transform under the scaling `t ↦ L t`. -/
lemma fourier_scale (g : ℝ → ℂ) (L : ℝ) (hL : 0 < L) (ξ : ℝ) :
    𝓕 (fun t => g (L * t)) ξ = (L⁻¹ : ℂ) * 𝓕 g (ξ / L) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  have h := Measure.integral_comp_mul_left (fun u : ℝ => 𝐞 (-(u * (ξ / L))) • g u) L
  have e : ∀ v : ℝ, 𝐞 (-(v * ξ)) • g (L * v) = 𝐞 (-(L * v * (ξ / L))) • g (L * v) := by
    intro v; congr 3; field_simp
  simp_rw [e]
  rw [h, abs_of_pos (inv_pos.2 hL)]
  simp [Complex.real_smul]

/-- The product of shifted copies `u ↦ ∏_i V(u + c_i)`. -/
def shiftProd {k : ℕ} (V : ℝ → ℂ) (c : Fin k → ℝ) : ℝ → ℂ := fun u => ∏ i, V (u + c i)

lemma contDiff_shiftProd {k : ℕ} (V : ℝ → ℂ) (n : ℕ) (hV : ContDiff ℝ n V) (c : Fin k → ℝ) :
    ContDiff ℝ n (shiftProd V c) := by
  unfold shiftProd
  exact contDiff_prod fun i _ => hV.comp (contDiff_id.add contDiff_const)

/-- Uniform bounds for the derivatives of `V`. -/
lemma deriv_bound (V : ℝ → ℂ) (hV : ∀ n : ℕ, ContDiff ℝ n V) (hVc : HasCompactSupport V)
    (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖iteratedFDeriv ℝ n V y‖ ≤ B := by
  obtain ⟨C, hC⟩ := ((hV n).continuous_iteratedFDeriv (le_refl _)).bounded_above_of_compact_support
    (hVc.iteratedFDeriv n)
  exact ⟨max C 0, le_max_right _ _, fun y => (hC y).trans (le_max_left _ _)⟩

/-- One bound for all derivatives of order `≤ n`. -/
lemma deriv_bound_le (V : ℝ → ℂ) (hV : ∀ n : ℕ, ContDiff ℝ n V) (hVc : HasCompactSupport V)
    (n : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ j ≤ n, ∀ y, ‖iteratedFDeriv ℝ j V y‖ ≤ M := by
  induction n with
  | zero =>
    obtain ⟨B, hB0, hB⟩ := deriv_bound V hV hVc 0
    refine ⟨B + 1, by linarith, fun j hj y => ?_⟩
    have : j = 0 := by omega
    subst this; linarith [hB y]
  | succ n ih =>
    obtain ⟨M, hM1, hM⟩ := ih
    obtain ⟨B, hB0, hB⟩ := deriv_bound V hV hVc (n + 1)
    refine ⟨M + B, by linarith, fun j hj y => ?_⟩
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · linarith [hM j (by omega) y]
    · have : j = n + 1 := by omega
      subst this; linarith [hB y]

/-- **Uniform derivative bound** for products of shifted copies: the `n`-th derivative of
`u ↦ ∏_{i<k} V(u + c_i)` is bounded independently of the shifts `c`.
Rigor: proved in Lean (standard axioms). -/
theorem shiftProd_deriv_bound {k : ℕ} (V : ℝ → ℂ) (hV : ∀ n : ℕ, ContDiff ℝ n V)
    (hVc : HasCompactSupport V) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : Fin k → ℝ) (x : ℝ), ‖iteratedFDeriv ℝ n (shiftProd V c) x‖ ≤ B := by
  classical
  obtain ⟨M, hM1, hM⟩ := deriv_bound_le V hV hVc n
  refine ⟨∑ p ∈ (univ : Finset (Fin k)).sym n, ((p : Multiset (Fin k)).countPerms : ℝ) * M ^ k,
    Finset.sum_nonneg fun p _ => by positivity, fun c x => ?_⟩
  have hf : ∀ i ∈ (univ : Finset (Fin k)), ContDiff ℝ n (fun u => V (u + c i)) :=
    fun i _ => (hV n).comp (contDiff_id.add contDiff_const)
  have h := norm_iteratedFDeriv_prod_le (𝕜 := ℝ) (u := univ) (f := fun i u => V (u + c i))
    (N := n) hf (x := x) (n := n) le_rfl
  refine (le_of_eq_of_le ?_ h).trans (Finset.sum_le_sum fun p hp => ?_)
  · rfl
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ∏ j ∈ (univ : Finset (Fin k)),
        ‖iteratedFDeriv ℝ ((p : Multiset (Fin k)).count j) (fun u => V (u + c j)) x‖
      ≤ ∏ _j ∈ (univ : Finset (Fin k)), M := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
        rw [iteratedFDeriv_comp_add_right]
        refine hM _ ?_ _
        calc (p : Multiset (Fin k)).count j ≤ Multiset.card (p : Multiset (Fin k)) :=
              Multiset.count_le_card _ _
          _ = n := Sym.card_coe
    _ = M ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Support of the shifted product: inside `[-R - c₀, R - c₀]`. -/
lemma support_shiftProd {k : ℕ} (hk : 0 < k) (V : ℝ → ℂ) (R : ℝ)
    (hR : Function.support V ⊆ Set.Icc (-R) R) (c : Fin k → ℝ) :
    Function.support (shiftProd V c) ⊆ Set.Icc (-R - c ⟨0, hk⟩) (R - c ⟨0, hk⟩) := by
  intro u hu
  have h0 : V (u + c ⟨0, hk⟩) ≠ 0 := by
    intro h
    apply hu
    unfold shiftProd
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) h
  have := hR h0
  rw [Set.mem_Icc] at this ⊢
  constructor <;> linarith [this.1, this.2]

lemma hasCompactSupport_shiftProd {k : ℕ} (hk : 0 < k) (V : ℝ → ℂ) (R : ℝ)
    (hR : Function.support V ⊆ Set.Icc (-R) R) (c : Fin k → ℝ) :
    HasCompactSupport (shiftProd V c) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    (closure_minimal (support_shiftProd hk V R hR c) isClosed_Icc)

/-- `∫ ‖h‖ ≤ B (b - a)` for `h` supported in `[a, b]` with `‖h‖ ≤ B`. -/
lemma integral_norm_le_of_support (h : ℝ → ℂ) (a b B : ℝ) (hab : a ≤ b)
    (hs : Function.support h ⊆ Set.Icc a b) (hB : ∀ x, ‖h x‖ ≤ B) :
    ∫ x, ‖h x‖ ≤ B * (b - a) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB a)
  have hle : ∀ x, ‖h x‖ ≤ (Set.Icc a b).indicator (fun _ => B) x := by
    intro x
    by_cases hx : x ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hx]; exact hB x
    · rw [Set.indicator_of_notMem hx]
      have : h x = 0 := by
        by_contra hne; exact hx (hs hne)
      simp [this]
  calc ∫ x, ‖h x‖ ≤ ∫ x, (Set.Icc a b).indicator (fun _ => B) x := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _) ?_
          (Filter.Eventually.of_forall hle)
        exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
    _ = B * (b - a) := by
        rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hab,
          smul_eq_mul, mul_comm]

/-- **Fourier decay of a product of shifted cutoffs** (`prop:both`, ll. 2152–2153). Let `V` be
smooth with support in `[-R, R]` and `k ≥ 1`. For every `J` there is `C` such that for all
`L > 0`, all shifts `a_0, …, a_{k-1}` and all real `ξ`:
`|𝓕[t ↦ ∏_i V(L(t + a_i))](ξ)| · (1 + |ξ/L|^J) ≤ C / L`.
Rigor: proved in Lean (standard axioms). -/
theorem cutoff_prod_decay {k : ℕ} (hk : 0 < k) (V : ℝ → ℂ) (hV : ∀ n : ℕ, ContDiff ℝ n V)
    (R : ℝ) (hR0 : 0 ≤ R) (hR : Function.support V ⊆ Set.Icc (-R) R) (J : ℕ) :
    ∃ C : ℝ, ∀ L : ℝ, 0 < L → ∀ (a : Fin k → ℝ) (ξ : ℝ),
      ‖𝓕 (fun t => ∏ i, V (L * (t + a i))) ξ‖ * (1 + |ξ / L| ^ J) ≤ C / L := by
  have hVc : HasCompactSupport V :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hR isClosed_Icc)
  obtain ⟨B0, hB00, hB0⟩ := shiftProd_deriv_bound (k := k) V hV hVc 0
  obtain ⟨BJ, hBJ0, hBJ⟩ := shiftProd_deriv_bound (k := k) V hV hVc J
  refine ⟨B0 * (2 * R) + ((2 * π) ^ J)⁻¹ * (BJ * (2 * R)), fun L hL a ξ => ?_⟩
  set c : Fin k → ℝ := fun i => L * a i with hc
  set g := shiftProd V c with hg
  have hG : (fun t => ∏ i, V (L * (t + a i))) = fun t => g (L * t) := by
    funext t; simp only [hg, shiftProd, hc]; congr 1; funext i; ring_nf
  rw [hG, fourier_scale g L hL ξ, norm_mul]
  have hgc : HasCompactSupport g := hasCompactSupport_shiftProd hk V R hR c
  have hgd : ∀ n : ℕ, ContDiff ℝ n g := fun n => contDiff_shiftProd V n (hV n) c
  have hint : ∀ m ≤ J, Integrable (iteratedDeriv m g) := by
    intro m _
    refine Continuous.integrable_of_hasCompactSupport ((hgd m).continuous_iteratedDeriv m le_rfl) ?_
    have he : iteratedDeriv m g = fun x => (iteratedFDeriv ℝ m g x) (fun _ => 1) :=
      funext fun x => iteratedDeriv_eq_iteratedFDeriv
    rw [he]
    show HasCompactSupport ((fun T : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ) ℂ =>
      T (fun _ => 1)) ∘ iteratedFDeriv ℝ m g)
    exact (hgc.iteratedFDeriv m).comp_left rfl
  have hmain := one_add_pow_mul_norm_fourier_le (hgd J) hint (ξ / L)
  have hsupp := support_shiftProd hk V R hR c
  set a0 := -R - c ⟨0, hk⟩
  set b0 := R - c ⟨0, hk⟩
  have hab : a0 ≤ b0 := by simp only [a0, b0]; linarith
  have hba : b0 - a0 = 2 * R := by simp only [a0, b0]; ring
  have hI0 : ∫ v, ‖g v‖ ≤ B0 * (2 * R) := by
    rw [← hba]
    refine integral_norm_le_of_support g a0 b0 B0 hab hsupp fun x => ?_
    have := hB0 c x
    rwa [norm_iteratedFDeriv_zero] at this
  have hIJ : ∫ v, ‖iteratedDeriv J g v‖ ≤ BJ * (2 * R) := by
    rw [← hba]
    refine integral_norm_le_of_support _ a0 b0 BJ hab ?_ fun x => ?_
    · intro x hx
      have h1 : x ∈ Function.support (iteratedFDeriv ℝ J g) := by
        intro h0; apply hx
        rw [iteratedDeriv_eq_iteratedFDeriv, h0]; simp
      have h2 := support_iteratedFDeriv_subset J h1
      exact closure_minimal hsupp isClosed_Icc h2
    · rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hBJ c x
  have hL' : ‖((L : ℂ))⁻¹‖ = L⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
  set K0 := B0 * (2 * R) + ((2 * π) ^ J)⁻¹ * (BJ * (2 * R))
  have key : (1 + |ξ / L| ^ J) * ‖𝓕 g (ξ / L)‖ ≤ K0 := by
    have h2 : 0 ≤ ((2 * π) ^ J)⁻¹ := by positivity
    linarith [mul_le_mul_of_nonneg_left hIJ h2]
  rw [hL']
  have hLi : 0 < L⁻¹ := inv_pos.2 hL
  calc L⁻¹ * ‖𝓕 g (ξ / L)‖ * (1 + |ξ / L| ^ J)
      = L⁻¹ * ((1 + |ξ / L| ^ J) * ‖𝓕 g (ξ / L)‖) := by ring
    _ ≤ L⁻¹ * K0 := mul_le_mul_of_nonneg_left key hLi.le
    _ = K0 / L := by rw [div_eq_inv_mul]

end DigitSums.H1.RedM
