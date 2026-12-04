import Mathlib

/-!
# Two classical finite inequalities with explicit constants (work package W6c)

Part 1 (van der Corput / Weyl differencing):
* `vdc_step`, `vdc_step_nonneg`: D10, Lemma `pvw3-lem:vdc-step` exactly:
  `|Σ_j w_j|² ≤ ((J + K(S-1))/S) Σ_{|s|<S} (1 - |s|/S) Σ_j w_{j+Ks} \bar w_j`, the double sum
  being real and non-negative.
* `vdc_iter`, `vdc_iter_additive`: the `k`-fold iterated form behind D11 §5 (15) (`eq:weyl_cube`)
  and D12 §5 `eq:weyl`, with Fejér weights and an explicit boundary factor.

Part 2 (large sieve, additive form), with a fully finite proof (duality + a Fejér-type majorant):
* `large_sieve_spaced`: `Σ_r |Σ_{n<N} a_n e(nα_r)|² ≤ (N + H - 1 + 1/(Hδ²)) Σ|a_n|²` for
  `δ`-spaced points and every integer `H ≥ 1`; `large_sieve_spaced'`: constant `N + 2/δ`.
* `large_sieve_farey`: `Σ_{q≤Q} Σ*_{h mod q} |Σ_{n<N} a_n e(hn/q)|² ≤ (N - 1 + 2Q²) Σ|a_n|²`;
  `large_sieve_D2`: the same with `2(N + Q²)`, i.e. D2's `C₃ = 2`.
Not proved: the Montgomery–Vaughan constant `N - 1 + δ⁻¹`, the multiplicative large sieve, and
the multidimensional form of D6.
-/

namespace DigitSums.ClassicalIneq

open Finset ComplexConjugate

/-! ## Part 1: van der Corput's inequality -/

/-- Shifting a sum whose summand vanishes off `I`. -/
theorem sum_shift_of_support {f : ℤ → ℂ} {I U : Finset ℤ} (c : ℤ)
    (hf : ∀ j, j ∉ I → f j = 0) (hU : ∀ j ∈ I, j - c ∈ U) :
    ∑ k ∈ U, f (k + c) = ∑ j ∈ I, f j := by
  have h1 : ∑ k ∈ U, f (k + c) = ∑ k ∈ I.image (fun j => j - c), f (k + c) := by
    symm
    apply Finset.sum_subset
    · intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      exact hU j hj
    · intro k _ hk
      apply hf
      intro hkI
      exact hk (Finset.mem_image.mpr ⟨k + c, hkI, by ring⟩)
  rw [h1, Finset.sum_image (fun x _ y _ h => by simpa using h)]
  simp

/-- The number of pairs `(t, t') ∈ [0, S)²` with `t - t' = s` is `S - |s|`. -/
theorem card_diff_fiber (S : ℕ) (s : ℤ) (hs : s ∈ Ioo (-(S : ℤ)) S) :
    ((((range S ×ˢ range S).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = s)).card : ℕ) : ℤ)
      = S - |s| := by
  rw [Finset.mem_Ioo] at hs
  rcases le_or_gt 0 s with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have hfil : (range S ×ˢ range S).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = n) =
        (range (S - n)).image (fun t => (t + n, t)) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, he⟩
        exact ⟨y, by omega, by omega, rfl⟩
      · rintro ⟨t, ht, rfl, rfl⟩
        push_cast
        omega
    rw [hfil, card_image_of_injective _ (fun x y h => by simpa using h)]
    rw [abs_of_nonneg h]
    simp only [card_range]
    omega
  · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat h.le
    subst hn
    have hfil : (range S ×ˢ range S).filter (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = -(n : ℤ)) =
        (range (S - n)).image (fun t => (t, t + n)) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, he⟩
        exact ⟨x, by omega, rfl, by omega⟩
      · rintro ⟨t, ht, rfl, rfl⟩
        push_cast
        omega
    rw [hfil, card_image_of_injective _ (fun x y h => by simpa using h)]
    rw [abs_of_neg h]
    simp only [card_range]
    omega

/-- Grouping a double sum by the difference: `Σ_{t,t' < S} g(t - t') = Σ_{|s| < S} (S - |s|) g(s)`. -/
theorem sum_sum_sub_eq (S : ℕ) (g : ℤ → ℂ) :
    ∑ t ∈ range S, ∑ t' ∈ range S, g ((t : ℤ) - t') =
      ∑ s ∈ Ioo (-(S : ℤ)) S, (((S : ℝ) - |(s : ℝ)| : ℝ) : ℂ) * g s := by
  rw [← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to (s := range S ×ˢ range S) (t := Ioo (-(S : ℤ)) S)
    (g := fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)]
  · apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.sum_congr rfl (g := fun _ => g s)]
    · rw [Finset.sum_const, nsmul_eq_mul]
      congr 1
      have := card_diff_fiber S s hs
      have h2 : ((((range S ×ˢ range S).filter
          (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = s)).card : ℕ) : ℝ) = (S : ℝ) - |(s : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast this
      exact_mod_cast h2
    · intro p hp
      rw [(Finset.mem_filter.mp hp).2]
  · intro p hp
    simp only [mem_product, mem_range] at hp
    simp only [mem_Ioo]
    omega

/-- The correlation `Σ_{j ∈ I} w(j + h) \overline{w(j)}`. When `w` is supported in `I` this is the
full sum over `ℤ` of the paper. -/
noncomputable def corr (w : ℤ → ℂ) (I : Finset ℤ) (h : ℤ) : ℂ := ∑ j ∈ I, w (j + h) * conj (w j)

/-- The Fejér-weighted correlation sum `Σ_{|s| < S} (1 - |s|/S) Σ_j w_{j + K s} \overline{w_j}`. -/
noncomputable def fejerCorr (w : ℤ → ℂ) (I : Finset ℤ) (K S : ℕ) : ℂ :=
  ∑ s ∈ Ioo (-(S : ℤ)) S, ((1 - |(s : ℝ)| / S : ℝ) : ℂ) * corr w I (K * s)

/-- Core identities behind van der Corput's inequality: with `U = [a - K(S-1), a + J)` and
`B_k = Σ_{t < S} w(k + K t)`, one has `Σ_k B_k = S Σ_j w_j` and
`fejerCorr = (1/S) Σ_k |B_k|²`. -/
theorem vdc_core (w : ℤ → ℂ) (a : ℤ) (J K S : ℕ) (hS : 1 ≤ S)
    (hw : ∀ j, j ∉ Ico a (a + J) → w j = 0) :
    let U := Ico (a - ((K * (S - 1) : ℕ) : ℤ)) (a + J)
    let B := fun k : ℤ => ∑ t ∈ range S, w (k + K * t)
    ∑ k ∈ U, B k = (S : ℂ) * ∑ j ∈ Ico a (a + J), w j ∧
      fejerCorr w (Ico a (a + J)) K S = (((∑ k ∈ U, ‖B k‖ ^ 2) / S : ℝ) : ℂ) := by
  intro U B
  have hmem : ∀ t ∈ range S, ∀ j ∈ Ico a (a + J), j - (K : ℤ) * t ∈ U := by
    intro t ht j hj
    simp only [mem_range] at ht
    simp only [U, mem_Ico] at hj ⊢
    have h1 : K * t ≤ K * (S - 1) := Nat.mul_le_mul_left K (by omega)
    have h2 : ((K * t : ℕ) : ℤ) ≤ ((K * (S - 1) : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h2 ⊢
    constructor <;> nlinarith [Int.natCast_nonneg (K * t)]
  constructor
  · simp only [B]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (g := fun _ => ∑ j ∈ Ico a (a + J), w j)]
    · simp
    · intro t ht
      exact sum_shift_of_support (f := w) ((K : ℤ) * t) hw (hmem t ht)
  · -- expand Σ_k |B_k|²
    have hBB : ∀ k, ((‖B k‖ : ℂ)) ^ 2 =
        ∑ t ∈ range S, ∑ t' ∈ range S, w (k + K * t) * conj (w (k + K * t')) := by
      intro k
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    have hsum : ((∑ k ∈ U, ‖B k‖ ^ 2 : ℝ) : ℂ) =
        ∑ t ∈ range S, ∑ t' ∈ range S, corr w (Ico a (a + J)) (K * ((t : ℤ) - t')) := by
      push_cast
      rw [Finset.sum_congr rfl (fun k _ => hBB k)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t' ht'
      unfold corr
      rw [← sum_shift_of_support (f := fun j => w (j + K * ((t : ℤ) - t')) * conj (w j))
        ((K : ℤ) * t') _ (hmem t' ht')]
      · apply Finset.sum_congr rfl
        intro k _
        congr 2
        ring
      · intro j hj
        simp [hw j hj]
    have hgroup := sum_sum_sub_eq S (fun s => corr w (Ico a (a + J)) (K * s))
    unfold fejerCorr
    have hSpos : (0 : ℝ) < S := by exact_mod_cast hS
    rw [Complex.ofReal_div, hsum, hgroup, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_div_right_comm]
    congr 1
    have hSC : (S : ℂ) ≠ 0 := by exact_mod_cast hSpos.ne'
    push_cast
    field_simp

/-- **Van der Corput's inequality along a step.**

Paper: D10, Lemma `pvw3-lem:vdc-step` (also quoted as Lemma W3CNR.4 in D10's appendix).
For `w : ℤ → ℂ` supported on the `J` consecutive integers `[a, a + J)` and integers `K ≥ 0`,
`S ≥ 1`:
`|Σ_j w_j|² ≤ ((J + K(S-1))/S) · Σ_{|s|<S} (1 - |s|/S) Σ_j w_{j+Ks} \overline{w_j}`,
and the double sum on the right is real and non-negative (`vdc_step_nonneg`).
With `K = 1`, `S = H`, `J = N` this is the standard form with factor `(N + H - 1)/H ≤ (N + H)/H`.
Fully covered (the paper takes `K ≥ 1`; `K = 0` is allowed here). -/
theorem vdc_step (w : ℤ → ℂ) (a : ℤ) (J K S : ℕ) (hS : 1 ≤ S)
    (hw : ∀ j, j ∉ Ico a (a + J) → w j = 0) :
    ‖∑ j ∈ Ico a (a + J), w j‖ ^ 2 ≤
      ((J + K * (S - 1) : ℕ) : ℝ) / S * (fejerCorr w (Ico a (a + J)) K S).re := by
  obtain ⟨hA, hD⟩ := vdc_core w a J K S hS hw
  set U := Ico (a - ((K * (S - 1) : ℕ) : ℤ)) (a + J) with hU
  set B := fun k : ℤ => ∑ t ∈ range S, w (k + K * t) with hB
  have hcard : U.card = J + K * (S - 1) := by
    rw [hU, Int.card_Ico]; omega
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS
  rw [hD, Complex.ofReal_re]
  have hCS : ‖∑ k ∈ U, B k‖ ^ 2 ≤ U.card * ∑ k ∈ U, ‖B k‖ ^ 2 := by
    calc ‖∑ k ∈ U, B k‖ ^ 2 ≤ (∑ k ∈ U, ‖B k‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
      _ ≤ U.card * ∑ k ∈ U, ‖B k‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [hA, norm_mul, mul_pow, Complex.norm_natCast, hcard] at hCS
  rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
  push_cast at hCS ⊢
  nlinarith [hCS]

/-- The Fejér-weighted correlation sum of `vdc_step` is a non-negative real number. -/
theorem vdc_step_nonneg (w : ℤ → ℂ) (a : ℤ) (J K S : ℕ) (hS : 1 ≤ S)
    (hw : ∀ j, j ∉ Ico a (a + J) → w j = 0) :
    (fejerCorr w (Ico a (a + J)) K S).im = 0 ∧ 0 ≤ (fejerCorr w (Ico a (a + J)) K S).re := by
  obtain ⟨-, hD⟩ := vdc_core w a J K S hS hw
  rw [hD, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, by positivity⟩

/-! ### Iterated (`k`-fold) van der Corput differencing, as in D11 (15) and D12 (eq:weyl) -/

/-- The multiplicative derivative `(Δ_h f)(t) = f(t + h) \overline{f(t)}`. -/
noncomputable def mdiff (h : ℤ) (f : ℤ → ℂ) : ℤ → ℂ := fun t => f (t + h) * conj (f t)

/-- The normalized Fejér weight `(1 - |r|/R)/R`; these weights sum to `1` over `|r| < R`. -/
noncomputable def fejW (R : ℕ) (r : ℤ) : ℝ := (1 - |(r : ℝ)| / R) / R

/-- The iterated Fejér-weighted average. For `ps = [(K₁, R₁), …, (K_k, R_k)]` it is
`Σ_{|r₁|<R₁} … Σ_{|r_k|<R_k} Π_i fejW R_i r_i · (1/T) Σ_{t ∈ [a, a+T)} (Δ_{K_k r_k} ⋯ Δ_{K₁ r₁} Φ)(t)`,
and the innermost function is `t ↦ Π_{ε ∈ {0,1}^k} C^{|ε|} Φ(t + Σ_i ε_i K_i r_i)`. -/
noncomputable def iterG (a : ℤ) (T : ℕ) : List (ℕ × ℕ) → (ℤ → ℂ) → ℂ
  | [], Φ => ((1 / T : ℝ) : ℂ) * ∑ j ∈ Ico a (a + T), Φ j
  | p :: ps, Φ => ∑ r ∈ Ioo (-(p.2 : ℤ)) p.2, (fejW p.2 r : ℂ) * iterG a T ps (mdiff (p.1 * r) Φ)

/-- The boundary factor `λ = 1 + K(R-1)/T` of one differencing step `(K, R)`. -/
noncomputable def lam (T : ℕ) (p : ℕ × ℕ) : ℝ := 1 + ((p.1 * (p.2 - 1) : ℕ) : ℝ) / T

/-- The total boundary factor `Π_i λ_i^{2^{k-i}}` (the first step gets the largest power). -/
noncomputable def iterConst (T : ℕ) : List (ℕ × ℕ) → ℝ
  | [] => 1
  | p :: ps => lam T p ^ (2 ^ ps.length) * iterConst T ps

theorem fejW_nonneg (R : ℕ) (r : ℤ) (hr : r ∈ Ioo (-(R : ℤ)) R) : 0 ≤ fejW R r := by
  unfold fejW
  rw [mem_Ioo] at hr
  have hR : (0 : ℝ) < R := by
    have : (0 : ℤ) < R := by omega
    exact_mod_cast this
  have : |(r : ℝ)| ≤ R := by
    rw [abs_le]; constructor <;> [exact_mod_cast hr.1.le; exact_mod_cast hr.2.le]
  apply div_nonneg _ hR.le
  rw [sub_nonneg, div_le_one hR]; exact this

theorem fejW_sum (R : ℕ) (hR : 1 ≤ R) : ∑ r ∈ Ioo (-(R : ℤ)) R, fejW R r = 1 := by
  have h := sum_sum_sub_eq R (fun _ => 1)
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h
  have h2 : ∑ s ∈ Ioo (-(R : ℤ)) R, ((R : ℝ) - |(s : ℝ)|) = (R : ℝ) * R := by
    have : ((∑ s ∈ Ioo (-(R : ℤ)) R, ((R : ℝ) - |(s : ℝ)|) : ℝ) : ℂ) = (((R : ℝ) * R : ℝ) : ℂ) := by
      push_cast at h ⊢; linear_combination -h
    exact_mod_cast this
  have hRp : (0 : ℝ) < R := by exact_mod_cast hR
  have : ∀ s ∈ Ioo (-(R : ℤ)) R, fejW R s = ((R : ℝ) - |(s : ℝ)|) / (R * R) := by
    intro s _; unfold fejW; field_simp
  rw [sum_congr rfl this, ← sum_div, h2, div_self (by positivity)]

theorem mdiff_support {Φ : ℤ → ℂ} {I : Finset ℤ} (hΦ : ∀ j, j ∉ I → Φ j = 0) (h : ℤ) :
    ∀ j, j ∉ I → mdiff h Φ j = 0 := by
  intro j hj; simp [mdiff, hΦ j hj]

theorem iterG_single (a : ℤ) (T K R : ℕ) (Φ : ℤ → ℂ) :
    iterG a T [(K, R)] Φ = ((1 / (R * T) : ℝ) : ℂ) * fejerCorr Φ (Ico a (a + T)) K R := by
  simp only [iterG, fejerCorr, corr, mdiff, fejW, Finset.mul_sum]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro j _
  push_cast
  ring

/-- Normalized single step: `|(1/T) Σ Φ|² ≤ λ · Re iterG [(K,R)] Φ`. -/
theorem vdc_step_normalized (Φ : ℤ → ℂ) (a : ℤ) (T K R : ℕ) (hT : 1 ≤ T) (hR : 1 ≤ R)
    (hΦ : ∀ j, j ∉ Ico a (a + T) → Φ j = 0) :
    ‖((1 / T : ℝ) : ℂ) * ∑ j ∈ Ico a (a + T), Φ j‖ ^ 2 ≤
      lam T (K, R) * (iterG a T [(K, R)] Φ).re := by
  have h := vdc_step Φ a T K R hR hΦ
  rw [iterG_single, Complex.re_ofReal_mul]
  set y := (fejerCorr Φ (Ico a (a + T)) K R).re
  set x := ‖∑ j ∈ Ico a (a + T), Φ j‖
  have hTp : (0 : ℝ) < T := by exact_mod_cast hT
  have hRp : (0 : ℝ) < R := by exact_mod_cast hR
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
  unfold lam
  simp only
  have e : (1 + ((K * (R - 1) : ℕ) : ℝ) / T) * (1 / (R * T) * y) =
      (1 / T) ^ 2 * (((T + K * (R - 1) : ℕ) : ℝ) / R * y) := by
    push_cast; field_simp
  rw [e]
  gcongr

/-- **Iterated van der Corput / Weyl differencing** (`k = ps.length` steps).

Paper: D11 §5, display (15) = `eq:weyl_cube` (with the Fejér-weight remark directly below it), and
D12 §5, display `eq:weyl`. For `Φ : ℤ → ℂ` supported on `[a, a + T)` and steps
`ps = [(K₁, R₁), …, (K_k, R_k)]` (applied in this order, `R_i ≥ 1`, `k ≥ 1`):
`|(1/T) Σ_t Φ(t)|^{2^k} ≤ (Π_i (1 + K_i(R_i - 1)/T)^{2^{k-i}}) · E_{r}[(1/T) Σ_t Π_ε C^{|ε|} Φ(t + Σ ε_i K_i r_i)]`,
where `E_r` is the expectation over the normalized Fejér weights `(1 - |r_i|/R_i)/R_i`, `|r_i| < R_i`,
and the expectation is real and non-negative (`iterG_real_nonneg`). The papers write the factor as
`1 + O(Σ K_i R_i / T)`, absorbed into the additive error `O_s(X^{-0.6δ})` (since the expectation is
`≤ 1` for `|Φ| ≤ 1`, see `vdc_iter_additive`). This is the exact finite inequality behind (15). -/
theorem vdc_iter (a : ℤ) (T : ℕ) (hT : 1 ≤ T) :
    ∀ (ps : List (ℕ × ℕ)), ps ≠ [] → (∀ p ∈ ps, 1 ≤ p.2) →
    ∀ Φ : ℤ → ℂ, (∀ j, j ∉ Ico a (a + T) → Φ j = 0) →
      ((iterG a T ps Φ).im = 0 ∧ 0 ≤ (iterG a T ps Φ).re) ∧
      ‖((1 / T : ℝ) : ℂ) * ∑ j ∈ Ico a (a + T), Φ j‖ ^ (2 ^ ps.length) ≤
        iterConst T ps * (iterG a T ps Φ).re := by
  intro ps
  induction ps with
  | nil => intro h; exact absurd rfl h
  | cons p qs ih =>
    intro _ hR Φ hΦ
    obtain ⟨K, R⟩ := p
    have hR1 : 1 ≤ R := hR (K, R) (List.mem_cons_self ..)
    rcases eq_or_ne qs [] with hqs | hqs
    · subst hqs
      refine ⟨?_, ?_⟩
      · rw [iterG_single, Complex.im_ofReal_mul, Complex.re_ofReal_mul]
        obtain ⟨h1, h2⟩ := vdc_step_nonneg Φ a T K R hR1 hΦ
        refine ⟨by rw [h1, mul_zero], ?_⟩
        apply mul_nonneg _ h2
        positivity
      · simp only [List.length_cons, List.length_nil, zero_add, pow_one, iterConst, pow_zero,
          pow_one, mul_one]
        exact vdc_step_normalized Φ a T K R hT hR1 hΦ
    · have hRq : ∀ p ∈ qs, 1 ≤ p.2 := fun p hp => hR p (List.mem_cons_of_mem _ hp)
      have IH := fun r : ℤ => ih hqs hRq (mdiff (K * r) Φ) (mdiff_support hΦ _)
      have hsplit : iterG a T ((K, R) :: qs) Φ =
          ∑ r ∈ Ioo (-(R : ℤ)) R, (fejW R r : ℂ) * iterG a T qs (mdiff (K * r) Φ) := rfl
      have hre : (iterG a T ((K, R) :: qs) Φ).re =
          ∑ r ∈ Ioo (-(R : ℤ)) R, fejW R r * (iterG a T qs (mdiff (K * r) Φ)).re := by
        rw [hsplit, Complex.re_sum]
        simp only [Complex.re_ofReal_mul]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hsplit, Complex.im_sum]
        apply sum_eq_zero
        intro r _
        rw [Complex.im_ofReal_mul, (IH r).1.1, mul_zero]
      · rw [hre]
        apply sum_nonneg
        intro r hr
        exact mul_nonneg (fejW_nonneg R r hr) (IH r).1.2
      · -- outer step, then Jensen, then the inductive hypothesis
        set m := 2 ^ qs.length
        set x : ℤ → ℝ := fun r =>
          ‖((1 / T : ℝ) : ℂ) * ∑ j ∈ Ico a (a + T), mdiff (K * r) Φ j‖ with hx
        have h1 := vdc_step_normalized Φ a T K R hT hR1 hΦ
        have hG1 : (iterG a T [(K, R)] Φ).re ≤ ∑ r ∈ Ioo (-(R : ℤ)) R, fejW R r * x r := by
          show (∑ r ∈ Ioo (-(R : ℤ)) R,
            (fejW R r : ℂ) * iterG a T [] (mdiff (K * r) Φ)).re ≤ _
          rw [Complex.re_sum]
          apply sum_le_sum
          intro r hr
          rw [Complex.re_ofReal_mul]
          apply mul_le_mul_of_nonneg_left _ (fejW_nonneg R r hr)
          exact (Complex.re_le_norm (iterG a T [] (mdiff (K * r) Φ)))
        have hlam : 0 ≤ lam T (K, R) := by unfold lam; positivity
        have hJ : (∑ r ∈ Ioo (-(R : ℤ)) R, fejW R r * x r) ^ m ≤
            ∑ r ∈ Ioo (-(R : ℤ)) R, fejW R r * x r ^ m :=
          Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun r hr => fejW_nonneg R r hr)
            (fejW_sum R hR1) (fun r _ => norm_nonneg _) m
        have hxm : ∀ r, x r ^ m ≤ iterConst T qs * (iterG a T qs (mdiff (K * r) Φ)).re :=
          fun r => (IH r).2
        calc ‖((1 / T : ℝ) : ℂ) * ∑ j ∈ Ico a (a + T), Φ j‖ ^ (2 ^ ((K, R) :: qs).length)
            = (‖((1 / T : ℝ) : ℂ) * ∑ j ∈ Ico a (a + T), Φ j‖ ^ 2) ^ m := by
              rw [← pow_mul]
              congr 1
              rw [List.length_cons, pow_succ, mul_comm]
          _ ≤ (lam T (K, R) * ∑ r ∈ Ioo (-(R : ℤ)) R, fejW R r * x r) ^ m := by
              gcongr
              exact h1.trans (mul_le_mul_of_nonneg_left hG1 hlam)
          _ = lam T (K, R) ^ m * (∑ r ∈ Ioo (-(R : ℤ)) R, fejW R r * x r) ^ m := mul_pow _ _ _
          _ ≤ lam T (K, R) ^ m * ∑ r ∈ Ioo (-(R : ℤ)) R, fejW R r * x r ^ m := by
              gcongr
          _ ≤ lam T (K, R) ^ m * ∑ r ∈ Ioo (-(R : ℤ)) R,
                fejW R r * (iterConst T qs * (iterG a T qs (mdiff (K * r) Φ)).re) := by
              gcongr with r hr
              · exact fejW_nonneg R r hr
              · exact hxm r
          _ = iterConst T ((K, R) :: qs) * (iterG a T ((K, R) :: qs) Φ).re := by
              simp only [hre, iterConst, mul_sum, m]
              apply sum_congr rfl
              intro r _
              ring

theorem norm_iterG_le_one (a : ℤ) (T : ℕ) (hT : 1 ≤ T) :
    ∀ (ps : List (ℕ × ℕ)), (∀ p ∈ ps, 1 ≤ p.2) →
    ∀ Φ : ℤ → ℂ, (∀ j, ‖Φ j‖ ≤ 1) → ‖iterG a T ps Φ‖ ≤ 1 := by
  intro ps
  induction ps with
  | nil =>
    intro _ Φ hΦ
    simp only [iterG]
    have hTp : (0 : ℝ) < T := by exact_mod_cast hT
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc 1 / (T : ℝ) * ‖∑ j ∈ Ico a (a + T), Φ j‖ ≤ 1 / T * ∑ j ∈ Ico a (a + T), ‖Φ j‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ 1 / T * ∑ j ∈ Ico a (a + T), (1 : ℝ) := by gcongr with j; exact hΦ j
      _ = 1 := by simp; field_simp
  | cons p qs ih =>
    intro hR Φ hΦ
    obtain ⟨K, R⟩ := p
    have hR1 : 1 ≤ R := hR (K, R) (List.mem_cons_self ..)
    have hRq : ∀ p ∈ qs, 1 ≤ p.2 := fun p hp => hR p (List.mem_cons_of_mem _ hp)
    have hm : ∀ r : ℤ, ∀ j, ‖mdiff (K * r) Φ j‖ ≤ 1 := by
      intro r j
      simp only [mdiff, norm_mul, Complex.norm_conj]
      calc ‖Φ (j + K * r)‖ * ‖Φ j‖ ≤ 1 * 1 :=
            mul_le_mul (hΦ _) (hΦ _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    simp only [iterG]
    calc ‖∑ r ∈ Ioo (-(R : ℤ)) R, (fejW R r : ℂ) * iterG a T qs (mdiff (K * r) Φ)‖
        ≤ ∑ r ∈ Ioo (-(R : ℤ)) R, ‖(fejW R r : ℂ) * iterG a T qs (mdiff (K * r) Φ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ r ∈ Ioo (-(R : ℤ)) R, fejW R r := by
          apply sum_le_sum
          intro r hr
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fejW_nonneg R r hr)]
          calc fejW R r * ‖iterG a T qs (mdiff (K * r) Φ)‖ ≤ fejW R r * 1 := by
                gcongr
                · exact fejW_nonneg R r hr
                · exact ih hRq _ (hm r)
            _ = fejW R r := mul_one _
      _ = 1 := fejW_sum R hR1

theorem one_le_iterConst (T : ℕ) (ps : List (ℕ × ℕ)) : 1 ≤ iterConst T ps := by
  induction ps with
  | nil => simp [iterConst]
  | cons p qs ih =>
    simp only [iterConst]
    have : 1 ≤ lam T p := by unfold lam; simp only [le_add_iff_nonneg_right]; positivity
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ this) ih

/-- **Iterated differencing, additive form** (the shape of D11 (15) / D12 `eq:weyl`): for
`|Φ| ≤ 1` supported on `[a, a + T)`,
`|(1/T) Σ Φ|^{2^k} ≤ E_r[(1/T) Σ_t Π_ε C^{|ε|} Φ(t + Σ ε_i K_i r_i)] + (iterConst T ps - 1)`,
where `iterConst T ps - 1 = Π_i (1 + K_i(R_i-1)/T)^{2^{k-i}} - 1` is the explicit boundary error
(the papers' `O_s(X^{-0.6δ})`, from `R K_i ≤ X^{9.4δ}`, `T ≥ X^{10δ}`). -/
theorem vdc_iter_additive (a : ℤ) (T : ℕ) (hT : 1 ≤ T) (ps : List (ℕ × ℕ)) (hps : ps ≠ [])
    (hR : ∀ p ∈ ps, 1 ≤ p.2) (Φ : ℤ → ℂ) (hΦ : ∀ j, j ∉ Ico a (a + T) → Φ j = 0)
    (h1 : ∀ j, ‖Φ j‖ ≤ 1) :
    ‖((1 / T : ℝ) : ℂ) * ∑ j ∈ Ico a (a + T), Φ j‖ ^ (2 ^ ps.length) ≤
      (iterG a T ps Φ).re + (iterConst T ps - 1) := by
  obtain ⟨⟨_, hnn⟩, hle⟩ := vdc_iter a T hT ps hps hR Φ hΦ
  have hG : (iterG a T ps Φ).re ≤ 1 :=
    (Complex.re_le_norm _).trans (norm_iterG_le_one a T hT ps hR Φ h1)
  have hC : 1 ≤ iterConst T ps := one_le_iterConst T ps
  nlinarith

/-! ## Part 2: the large sieve inequality (additive form) -/

/-- `e(x) = exp(2πix)` (the same formula as `DigitSums.ee`). -/
noncomputable def eC (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- `‖x‖`, the distance to the nearest integer (the same formula as `DigitSums.dnorm`). -/
noncomputable def dn (x : ℝ) : ℝ := |x - round x|

theorem eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem eC_zero : eC 0 = 1 := by simp [eC]

theorem norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  rw [Complex.norm_exp]
  simp

theorem conj_eC (x : ℝ) : conj (eC x) = eC (-x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

theorem eC_intCast (k : ℤ) : eC k = 1 := by
  unfold eC
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℝ) = k * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem eC_natMul (k : ℕ) (θ : ℝ) : eC (k * θ) = eC θ ^ k := by
  induction k with
  | zero => simp [eC_zero]
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, eC_add, ih, pow_succ]

theorem dn_nonneg (x : ℝ) : 0 ≤ dn x := abs_nonneg _

/-- `|e(θ) - 1| = 2|sin πθ| ≥ 4‖θ‖` (Jordan's inequality). -/
theorem four_dn_le (θ : ℝ) : 4 * dn θ ≤ ‖eC θ - 1‖ := by
  set β := θ - round θ with hβ
  have hθ : eC θ = eC β := by
    rw [show θ = β + (round θ : ℤ) by rw [hβ]; ring, eC_add, eC_intCast, mul_one]
  have hb : |β| ≤ 1 / 2 := abs_sub_round θ
  rw [hθ]
  have he : eC β = Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) := by
    unfold eC; congr 1; push_cast; ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    show 2 * Real.pi * β / 2 = Real.pi * β by ring]
  unfold dn
  rw [← hβ]
  have key : 2 * |β| ≤ |Real.sin (Real.pi * β)| := by
    rcases le_total 0 β with h | h
    · have h1 := Real.mul_le_sin (x := Real.pi * β) (by positivity)
        (by rw [abs_of_nonneg h] at hb; nlinarith [Real.pi_pos])
      have : 2 / Real.pi * (Real.pi * β) = 2 * β := by field_simp
      rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
      linarith
    · have h1 := Real.mul_le_sin (x := Real.pi * (-β)) (by nlinarith [Real.pi_pos])
        (by rw [abs_of_nonpos h] at hb; nlinarith [Real.pi_pos])
      have : 2 / Real.pi * (Real.pi * (-β)) = 2 * (-β) := by field_simp
      rw [mul_neg, Real.sin_neg] at h1
      rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]
      linarith
  norm_num
  linarith

/-- Geometric-sum bound: `|Σ_{p ≤ x < q} e(xθ)| ≤ 1/(2‖θ‖)` for `‖θ‖ > 0`. -/
theorem norm_sum_eC_le (θ : ℝ) (hθ : 0 < dn θ) (p q : ℤ) :
    ‖∑ x ∈ Ico p q, eC (x * θ)‖ ≤ 1 / (2 * dn θ) := by
  rcases le_or_gt q p with hqp | hpq
  · rw [Ico_eq_empty_of_le hqp, sum_empty, norm_zero]; positivity
  set L := (q - p).toNat
  have hq : q = p + L := by omega
  have hconv : ∑ x ∈ Ico p q, eC (x * θ) = eC (p * θ) * ∑ k ∈ range L, eC θ ^ k := by
    rw [mul_sum]
    apply Finset.sum_nbij' (fun x => (x - p).toNat) (fun k => p + k)
    · intro x hx; simp only [mem_Ico] at hx; simp only [mem_range]; omega
    · intro k hk; simp only [mem_range] at hk; simp only [mem_Ico]; omega
    · intro x hx; simp only [mem_Ico] at hx; omega
    · intro k hk; omega
    · intro x hx
      simp only [mem_Ico] at hx
      rw [← eC_natMul, ← eC_add]
      congr 1
      have : (((x - p).toNat : ℕ) : ℝ) = (x : ℝ) - p := by
        have h0 : (((x - p).toNat : ℕ) : ℤ) = x - p := by omega
        exact_mod_cast h0
      rw [this]; ring
  rw [hconv, norm_mul, norm_eC, one_mul]
  have hz : 0 < ‖eC θ - 1‖ := lt_of_lt_of_le (by linarith) (four_dn_le θ)
  have hgeom : ‖∑ k ∈ range L, eC θ ^ k‖ * ‖eC θ - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    calc ‖eC θ ^ L - 1‖ ≤ ‖eC θ ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_eC, one_pow, norm_one]; norm_num
  have h4 := four_dn_le θ
  rw [le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (∑ k ∈ range L, eC θ ^ k)]

theorem sum_inv_sq_le_two (M : ℕ) : ∑ k ∈ Icc 1 M, 1 / ((k : ℝ) ^ 2) ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (M + 1)
  have he : Icc 1 M = Ioo 0 (M + 1) := by ext k; simp only [mem_Icc, mem_Ioo]; omega
  rw [he]
  simp only [one_div]
  simpa using h

/-- **Packing.** If the points `γ_s` (`s ∈ T`) are at distance `≥ δ` from `0` and from each other
(distances modulo `1`), then `Σ_s ‖γ_s‖^{-2} ≤ 4/δ²`. -/
theorem packing {ι : Type*} (T : Finset ι) (γ : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (h1 : ∀ s ∈ T, δ ≤ dn (γ s))
    (h2 : ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → δ ≤ dn (γ s - γ s')) :
    ∑ s ∈ T, 1 / dn (γ s) ^ 2 ≤ 4 / δ ^ 2 := by
  classical
  set β : ι → ℝ := fun s => γ s - round (γ s) with hβdef
  have hdn : ∀ s, dn (γ s) = |β s| := fun s => rfl
  set M := ⌊1 / δ⌋₊
  set f : ι → Bool × ℕ := fun s => (decide (0 ≤ β s), ⌊|β s| / δ⌋₊) with hf
  have hk1 : ∀ s ∈ T, 1 ≤ ⌊|β s| / δ⌋₊ := by
    intro s hs
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hδ, one_mul, ← hdn]
    exact h1 s hs
  have hkle : ∀ s, (⌊|β s| / δ⌋₊ : ℝ) * δ ≤ |β s| := by
    intro s
    have := Nat.floor_le (div_nonneg (abs_nonneg (β s)) hδ.le)
    rwa [le_div_iff₀ hδ] at this
  have hklt : ∀ s, |β s| < ((⌊|β s| / δ⌋₊ : ℝ) + 1) * δ := by
    intro s
    have := Nat.lt_floor_add_one (|β s| / δ)
    rwa [div_lt_iff₀ hδ] at this
  have hinj : Set.InjOn f T := by
    intro s hs s' hs' hss
    by_contra hne
    have hsp := h2 s hs s' hs' hne
    have hround : dn (γ s - γ s') ≤ |β s - β s'| := by
      have := round_le (γ s - γ s') (round (γ s) - round (γ s'))
      unfold dn
      simp only [hβdef]
      push_cast at this
      calc |γ s - γ s' - round (γ s - γ s')| ≤ |γ s - γ s' - (round (γ s) - round (γ s'))| := this
        _ = |γ s - round (γ s) - (γ s' - round (γ s'))| := by ring_nf
    simp only [hf, Prod.mk.injEq] at hss
    obtain ⟨hsg, hfl⟩ := hss
    have a1 := hkle s; have a2 := hkle s'; have b1 := hklt s; have b2 := hklt s'
    rw [hfl] at a1 b1
    generalize ((⌊|β s'| / δ⌋₊ : ℕ) : ℝ) = k at a1 a2 b1 b2
    have hclose : |β s - β s'| < δ := by
      rcases le_or_gt 0 (β s) with h | h
      · have h' : 0 ≤ β s' := by simpa [h] using hsg.symm
        rw [abs_of_nonneg h] at a1 b1
        rw [abs_of_nonneg h'] at a2 b2
        rw [abs_lt]; constructor <;> nlinarith
      · have h' : β s' < 0 := by
          have : ¬ (0 ≤ β s') := by simpa [not_le.mpr h] using hsg.symm
          exact not_le.mp this
        rw [abs_of_neg h] at a1 b1
        rw [abs_of_neg h'] at a2 b2
        rw [abs_lt]; constructor <;> nlinarith
    linarith
  have hbound : ∀ s ∈ T, 1 / dn (γ s) ^ 2 ≤ 1 / δ ^ 2 * (1 / (((f s).2 : ℕ) : ℝ) ^ 2) := by
    intro s hs
    simp only [hf]
    rw [hdn]
    have hk : (1 : ℝ) ≤ (⌊|β s| / δ⌋₊ : ℝ) := by exact_mod_cast hk1 s hs
    rw [div_mul_div_comm, one_mul, ← mul_pow]
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    linarith [hkle s]
  have himg : T.image f ⊆ (univ : Finset Bool) ×ˢ Icc 1 M := by
    intro p hp
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hp
    simp only [mem_product, mem_univ, true_and, mem_Icc, hf]
    refine ⟨hk1 s hs, ?_⟩
    apply Nat.floor_le_floor
    apply div_le_div_of_nonneg_right _ hδ.le
    have := abs_sub_round (γ s)
    linarith
  calc ∑ s ∈ T, 1 / dn (γ s) ^ 2 ≤ ∑ s ∈ T, 1 / δ ^ 2 * (1 / (((f s).2 : ℕ) : ℝ) ^ 2) :=
        sum_le_sum hbound
    _ = 1 / δ ^ 2 * ∑ p ∈ T.image f, 1 / ((p.2 : ℕ) : ℝ) ^ 2 := by
        rw [mul_sum, sum_image hinj]
    _ ≤ 1 / δ ^ 2 * ∑ p ∈ (univ : Finset Bool) ×ˢ Icc 1 M, 1 / ((p.2 : ℕ) : ℝ) ^ 2 := by
        gcongr
    _ = 1 / δ ^ 2 * (2 * ∑ k ∈ Icc 1 M, 1 / ((k : ℕ) : ℝ) ^ 2) := by
        rw [sum_product]
        simp only [Fintype.sum_bool]
        ring
    _ ≤ 1 / δ ^ 2 * (2 * 2) := by
        gcongr
        exact sum_inv_sq_le_two M
    _ = 4 / δ ^ 2 := by ring

/-- Off-diagonal Schur bound: for a non-negative kernel `k` with all row and column sums `≤ C`,
`Σ_{r,s} u_r u_s k(r,s) ≤ C Σ_r u_r²`. -/
theorem schur_bound {ι : Type*} (R : Finset ι) (u : ι → ℝ) (k : ι → ι → ℝ) (C : ℝ)
    (hk : ∀ r ∈ R, ∀ s ∈ R, 0 ≤ k r s)
    (hrow : ∀ r ∈ R, ∑ s ∈ R, k r s ≤ C) (hcol : ∀ s ∈ R, ∑ r ∈ R, k r s ≤ C) :
    ∑ r ∈ R, ∑ s ∈ R, u r * u s * k r s ≤ C * ∑ r ∈ R, u r ^ 2 := by
  calc ∑ r ∈ R, ∑ s ∈ R, u r * u s * k r s
      ≤ ∑ r ∈ R, ∑ s ∈ R, ((u r ^ 2 + u s ^ 2) / 2) * k r s := by
        apply sum_le_sum; intro r hr; apply sum_le_sum; intro s hs
        apply mul_le_mul_of_nonneg_right _ (hk r hr s hs)
        nlinarith [sq_nonneg (u r - u s)]
    _ = (1 / 2) * ∑ r ∈ R, u r ^ 2 * ∑ s ∈ R, k r s +
          (1 / 2) * ∑ s ∈ R, u s ^ 2 * ∑ r ∈ R, k r s := by
        have e1 : ∑ r ∈ R, ∑ s ∈ R, ((u r ^ 2 + u s ^ 2) / 2) * k r s =
            ∑ r ∈ R, ∑ s ∈ R, u r ^ 2 / 2 * k r s + ∑ r ∈ R, ∑ s ∈ R, u s ^ 2 / 2 * k r s := by
          rw [← sum_add_distrib]; apply sum_congr rfl; intro r _
          rw [← sum_add_distrib]; apply sum_congr rfl; intro s _; ring
        have e2 : ∑ r ∈ R, ∑ s ∈ R, u s ^ 2 / 2 * k r s =
            ∑ s ∈ R, ∑ r ∈ R, u s ^ 2 / 2 * k r s := Finset.sum_comm
        rw [e1, e2]
        simp only [mul_sum]
        congr 1 <;> (apply sum_congr rfl; intro _ _; apply sum_congr rfl; intro _ _; ring)
    _ ≤ (1 / 2) * ∑ r ∈ R, u r ^ 2 * C + (1 / 2) * ∑ s ∈ R, u s ^ 2 * C := by
        gcongr with r hr s hs
        · exact hrow r hr
        · exact hcol s hs
    _ = C * ∑ r ∈ R, u r ^ 2 := by rw [← sum_mul]; ring

/-- Swapping two pairs of finite sums. -/
theorem sum4_swap {α β γ δ' : Type*} (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ')
    (G : α → β → γ → δ' → ℂ) :
    ∑ x ∈ A, ∑ y ∈ B, ∑ r ∈ C, ∑ s ∈ D, G x y r s = ∑ r ∈ C, ∑ s ∈ D, ∑ x ∈ A, ∑ y ∈ B, G x y r s := by
  calc ∑ x ∈ A, ∑ y ∈ B, ∑ r ∈ C, ∑ s ∈ D, G x y r s
      = ∑ x ∈ A, ∑ r ∈ C, ∑ y ∈ B, ∑ s ∈ D, G x y r s := by
        apply sum_congr rfl; intro x _; exact Finset.sum_comm
    _ = ∑ x ∈ A, ∑ r ∈ C, ∑ s ∈ D, ∑ y ∈ B, G x y r s := by
        apply sum_congr rfl; intro x _; apply sum_congr rfl; intro r _; exact Finset.sum_comm
    _ = ∑ r ∈ C, ∑ x ∈ A, ∑ s ∈ D, ∑ y ∈ B, G x y r s := Finset.sum_comm
    _ = ∑ r ∈ C, ∑ s ∈ D, ∑ x ∈ A, ∑ y ∈ B, G x y r s := by
        apply sum_congr rfl; intro r _; exact Finset.sum_comm

/-- The expansion of the smoothed dual sum:
`Σ_{x∈A} Σ_{y∈B} |c(x+y)|² = Σ_{r,s} \bar b_r b_s Â(α_r - α_s) B̂(α_r - α_s)`
for `c(m) = Σ_r \bar b_r e(m α_r)`. -/
theorem dual_expand {ι : Type*} (R : Finset ι) (α : ι → ℝ) (b : ι → ℂ) (A B : Finset ℤ)
    (c : ℤ → ℂ) (hc : ∀ m, c m = ∑ r ∈ R, conj (b r) * eC (m * α r)) :
    ((∑ x ∈ A, ∑ y ∈ B, ‖c (x + y)‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ R, ∑ s ∈ R, conj (b r) * b s *
        ((∑ x ∈ A, eC (x * (α r - α s))) * (∑ y ∈ B, eC (y * (α r - α s)))) := by
  have hm : ∀ m : ℤ, ((‖c m‖ : ℂ)) ^ 2 =
      ∑ r ∈ R, ∑ s ∈ R, conj (b r) * b s * eC (m * (α r - α s)) := by
    intro m
    rw [← Complex.mul_conj', hc m, map_sum, sum_mul_sum]
    apply sum_congr rfl; intro r _; apply sum_congr rfl; intro s _
    rw [map_mul, conj_eC, Complex.conj_conj,
      show (m : ℝ) * (α r - α s) = m * α r + -(m * α s) by ring, eC_add]
    ring
  push_cast
  simp only [hm]
  simp only [sum_mul_sum]
  simp only [mul_sum]
  rw [← sum4_swap]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro r _; apply sum_congr rfl; intro s _
  rw [← eC_add]
  push_cast
  ring_nf

/-- **The large sieve inequality for `δ`-spaced points** (explicit constant, any `H ≥ 1`).

For points `α_r` (`r ∈ R`) with `‖α_r - α_s‖ ≥ δ > 0` for `r ≠ s` (distance mod 1), any `N`, any
integer `H ≥ 1` and complex `a_0, …, a_{N-1}`:
`Σ_r |Σ_{n<N} a_n e(n α_r)|² ≤ (N + H - 1 + 1/(H δ²)) Σ_n |a_n|²`.
Proof (fully finite): duality, the majorant `(1/H) 1_{[1-H, N)} * 1_{[0, H)}` of `1_{[0,N)}`,
the geometric-sum bound `|Σ e(xθ)| ≤ 1/(2‖θ‖)`, a packing bound `Σ_{s≠r} ‖α_r-α_s‖^{-2} ≤ 4/δ²`
and Schur's test. With `H = ⌈1/δ⌉` the constant is `≤ N + 2/δ` (`large_sieve_spaced'`). This is
weaker than the Montgomery–Vaughan constant `N - 1 + 1/δ`. -/
theorem large_sieve_spaced {ι : Type*} [DecidableEq ι] (R : Finset ι) (α : ι → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hsp : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → δ ≤ dn (α r - α s))
    (N H : ℕ) (hH : 1 ≤ H) (a : ℕ → ℂ) :
    ∑ r ∈ R, ‖∑ n ∈ range N, a n * eC (n * α r)‖ ^ 2 ≤
      ((N : ℝ) + H - 1 + 1 / (H * δ ^ 2)) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  obtain ⟨b, hb⟩ : ∃ b : ι → ℂ, ∀ r, b r = ∑ n ∈ range N, a n * eC (n * α r) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ → ℂ, ∀ m, c m = ∑ r ∈ R, conj (b r) * eC (m * α r) :=
    ⟨_, fun _ => rfl⟩
  rw [sum_congr rfl (fun r _ => by rw [← hb r])]
  set X := ∑ r ∈ R, ‖b r‖ ^ 2 with hX
  set Aa := ∑ n ∈ range N, ‖a n‖ ^ 2 with hAa
  set Δ := (N : ℝ) + H - 1 + 1 / (H * δ ^ 2) with hΔ
  have hHp : (0 : ℝ) < H := by exact_mod_cast hH
  have hX0 : 0 ≤ X := by positivity
  have hA0 : 0 ≤ Aa := by positivity
  have hΔ0 : 0 ≤ Δ := by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have h2 : 0 ≤ 1 / ((H : ℝ) * δ ^ 2) := by positivity
    rw [hΔ]; linarith [Nat.cast_nonneg (α := ℝ) N]
  -- (i) duality: X = Σ_n a_n c_n
  have hXc : (X : ℂ) = ∑ n ∈ range N, a n * c n := by
    have h1 : ∀ r, ((‖b r‖ : ℂ)) ^ 2 = ∑ n ∈ range N, conj (b r) * (a n * eC (n * α r)) := by
      intro r
      rw [← Complex.mul_conj', mul_comm]
      nth_rewrite 2 [hb r]
      rw [mul_sum]
    rw [hX]; push_cast
    simp only [h1]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro n _
    rw [hc, mul_sum]
    apply sum_congr rfl; intro r _
    push_cast; ring
  -- (ii) Cauchy–Schwarz: X² ≤ Aa · Σ_n |c_n|²
  have hCS : X ^ 2 ≤ Aa * ∑ n ∈ range N, ‖c n‖ ^ 2 := by
    have h1 : X ≤ ∑ n ∈ range N, ‖a n‖ * ‖c n‖ := by
      calc X = ‖(X : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX0]
        _ = ‖∑ n ∈ range N, a n * c n‖ := by rw [hXc]
        _ ≤ ∑ n ∈ range N, ‖a n * c n‖ := norm_sum_le _ _
        _ = ∑ n ∈ range N, ‖a n‖ * ‖c n‖ := by simp only [norm_mul]
    calc X ^ 2 ≤ (∑ n ∈ range N, ‖a n‖ * ‖c n‖) ^ 2 := by gcongr
      _ ≤ Aa * ∑ n ∈ range N, ‖c n‖ ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
  -- (iii) the smoothed dual sum
  set A : Finset ℤ := Ico (1 - (H : ℤ)) N with hAdef
  set B : Finset ℤ := Ico (0 : ℤ) H with hBdef
  have hcardA : A.card = N + H - 1 := by rw [hAdef, Int.card_Ico]; omega
  have hcardB : B.card = H := by rw [hBdef, Int.card_Ico]; omega
  have hlow : (H : ℝ) * ∑ n ∈ range N, ‖c n‖ ^ 2 ≤ ∑ x ∈ A, ∑ y ∈ B, ‖c (x + y)‖ ^ 2 := by
    rw [Finset.sum_comm]
    have hy : ∀ y ∈ B, ∑ n ∈ range N, ‖c n‖ ^ 2 ≤ ∑ x ∈ A, ‖c (x + y)‖ ^ 2 := by
      intro y hy
      rw [hBdef, mem_Ico] at hy
      have himg : (range N).image (fun n : ℕ => (n : ℤ) - y) ⊆ A := by
        intro x hx
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
        rw [mem_range] at hn
        rw [hAdef, mem_Ico]; omega
      calc ∑ n ∈ range N, ‖c n‖ ^ 2
          = ∑ x ∈ (range N).image (fun n : ℕ => (n : ℤ) - y), ‖c (x + y)‖ ^ 2 := by
            rw [sum_image (fun n _ m _ h => by simpa using h)]
            simp
        _ ≤ ∑ x ∈ A, ‖c (x + y)‖ ^ 2 :=
            sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    calc (H : ℝ) * ∑ n ∈ range N, ‖c n‖ ^ 2 = ∑ y ∈ B, ∑ n ∈ range N, ‖c n‖ ^ 2 := by
          rw [sum_const, hcardB, nsmul_eq_mul]
      _ ≤ ∑ y ∈ B, ∑ x ∈ A, ‖c (x + y)‖ ^ 2 := sum_le_sum hy
  -- the kernel bound
  set κ : ι → ι → ℝ := fun r s =>
    if r = s then ((N + H - 1 : ℕ) : ℝ) * H else 1 / (4 * dn (α r - α s) ^ 2) with hκ
  have hker : ∀ r ∈ R, ∀ s ∈ R,
      ‖(∑ x ∈ A, eC (x * (α r - α s))) * (∑ y ∈ B, eC (y * (α r - α s)))‖ ≤ κ r s := by
    intro r hr s hs
    by_cases hrs : r = s
    · subst hrs
      simp only [hκ, ite_true, sub_self, mul_zero, eC_zero, sum_const, nsmul_eq_mul, mul_one,
        norm_mul, Complex.norm_natCast, hcardA, hcardB]
      rfl
    · simp only [hκ, hrs, ite_false]
      have hd := hsp r hr s hs hrs
      have hdp : 0 < dn (α r - α s) := lt_of_lt_of_le hδ hd
      rw [norm_mul]
      calc ‖∑ x ∈ A, eC (x * (α r - α s))‖ * ‖∑ y ∈ B, eC (y * (α r - α s))‖
          ≤ (1 / (2 * dn (α r - α s))) * (1 / (2 * dn (α r - α s))) := by
            gcongr
            · exact norm_sum_eC_le _ hdp _ _
            · exact norm_sum_eC_le _ hdp _ _
        _ = 1 / (4 * dn (α r - α s) ^ 2) := by field_simp; ring
  have hup : ∑ x ∈ A, ∑ y ∈ B, ‖c (x + y)‖ ^ 2 ≤ ((N + H - 1 : ℕ) : ℝ) * H * X + 1 / δ ^ 2 * X := by
    have hid := dual_expand R α b A B c hc
    have h1 : ∑ x ∈ A, ∑ y ∈ B, ‖c (x + y)‖ ^ 2 ≤
        ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * κ r s := by
      calc ∑ x ∈ A, ∑ y ∈ B, ‖c (x + y)‖ ^ 2
          = ‖((∑ x ∈ A, ∑ y ∈ B, ‖c (x + y)‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        _ = ‖∑ r ∈ R, ∑ s ∈ R, conj (b r) * b s *
              ((∑ x ∈ A, eC (x * (α r - α s))) * (∑ y ∈ B, eC (y * (α r - α s))))‖ := by
            rw [hid]
        _ ≤ ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * κ r s := by
            refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
            refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
            rw [norm_mul, norm_mul, Complex.norm_conj]
            gcongr
            exact hker r hr s hs
    -- split diagonal and off-diagonal
    set k : ι → ι → ℝ := fun r s => if r = s then 0 else 1 / (4 * dn (α r - α s) ^ 2) with hk
    have hsplit : ∀ r s, κ r s = (if r = s then ((N + H - 1 : ℕ) : ℝ) * H else 0) + k r s := by
      intro r s; simp only [hκ, hk]; split_ifs <;> simp
    have hdiag : ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * (if r = s then ((N + H - 1 : ℕ) : ℝ) * H else 0)
        = ((N + H - 1 : ℕ) : ℝ) * H * X := by
      rw [hX, mul_sum]
      apply sum_congr rfl; intro r hr
      simp only [mul_ite, mul_zero, sum_ite_eq, hr, ite_true]
      ring
    have hrowk : ∀ r ∈ R, ∑ s ∈ R, k r s ≤ 1 / δ ^ 2 := by
      intro r hr
      have hpk := packing (R.erase r) (fun s => α r - α s) δ hδ
        (fun s hs => hsp r hr s (mem_of_mem_erase hs) (ne_of_mem_erase hs).symm)
        (fun s hs s' hs' hne => by
          have := hsp s' (mem_of_mem_erase hs') s (mem_of_mem_erase hs) (Ne.symm hne)
          simpa [sub_sub_sub_cancel_left] using this)
      rw [← sum_erase_add _ _ hr]
      simp only [hk, ite_true, add_zero]
      rw [sum_congr rfl (g := fun s => (1 / 4) * (1 / dn (α r - α s) ^ 2))]
      · rw [← mul_sum]
        calc 1 / 4 * ∑ s ∈ R.erase r, 1 / dn (α r - α s) ^ 2 ≤ 1 / 4 * (4 / δ ^ 2) := by gcongr
          _ = 1 / δ ^ 2 := by ring
      · intro s hs
        simp only [(ne_of_mem_erase hs).symm, ite_false]
        ring
    have hcolk : ∀ s ∈ R, ∑ r ∈ R, k r s ≤ 1 / δ ^ 2 := by
      intro s hs
      have hpk := packing (R.erase s) (fun r => α r - α s) δ hδ
        (fun r hr => hsp r (mem_of_mem_erase hr) s hs (ne_of_mem_erase hr))
        (fun r hr r' hr' hne => by
          have := hsp r (mem_of_mem_erase hr) r' (mem_of_mem_erase hr') hne
          simpa [sub_sub_sub_cancel_right] using this)
      rw [← sum_erase_add _ _ hs]
      simp only [hk, ite_true, add_zero]
      rw [sum_congr rfl (g := fun r => (1 / 4) * (1 / dn (α r - α s) ^ 2))]
      · rw [← mul_sum]
        calc 1 / 4 * ∑ r ∈ R.erase s, 1 / dn (α r - α s) ^ 2 ≤ 1 / 4 * (4 / δ ^ 2) := by gcongr
          _ = 1 / δ ^ 2 := by ring
      · intro r hr
        simp only [ne_of_mem_erase hr, ite_false]
        ring
    have hoff := schur_bound R (fun r => ‖b r‖) k (1 / δ ^ 2)
      (fun r _ s _ => by simp only [hk]; split_ifs <;> positivity) hrowk hcolk
    calc ∑ x ∈ A, ∑ y ∈ B, ‖c (x + y)‖ ^ 2 ≤ ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * κ r s := h1
      _ = ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * (if r = s then ((N + H - 1 : ℕ) : ℝ) * H else 0) +
          ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * k r s := by
            rw [← sum_add_distrib]; apply sum_congr rfl; intro r _
            rw [← sum_add_distrib]; apply sum_congr rfl; intro s _
            rw [hsplit]; ring
      _ ≤ ((N + H - 1 : ℕ) : ℝ) * H * X + 1 / δ ^ 2 * X := by
            rw [hdiag]; gcongr
  have hcN : ((N + H - 1 : ℕ) : ℝ) = N + H - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hc2 : ∑ n ∈ range N, ‖c n‖ ^ 2 ≤ Δ * X := by
    have := hlow.trans hup
    rw [hcN] at this
    rw [hΔ]
    have e : ((N : ℝ) + H - 1) * H * X + 1 / δ ^ 2 * X = H * (((N : ℝ) + H - 1 + 1 / (H * δ ^ 2)) * X) := by
      field_simp
    rw [e] at this
    exact le_of_mul_le_mul_left this hHp
  -- conclude
  have hfin : X ^ 2 ≤ (Δ * Aa) * X := by
    calc X ^ 2 ≤ Aa * ∑ n ∈ range N, ‖c n‖ ^ 2 := hCS
      _ ≤ Aa * (Δ * X) := by gcongr
      _ = (Δ * Aa) * X := by ring
  rcases eq_or_lt_of_le hX0 with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

/-- `large_sieve_spaced` with `H = ⌈1/δ⌉`: constant `N + 2/δ`. -/
theorem large_sieve_spaced' {ι : Type*} [DecidableEq ι] (R : Finset ι) (α : ι → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hsp : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → δ ≤ dn (α r - α s)) (N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ R, ‖∑ n ∈ range N, a n * eC (n * α r)‖ ^ 2 ≤
      ((N : ℝ) + 2 / δ) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  set H := ⌈1 / δ⌉₊ with hHdef
  have hH1 : 1 ≤ H := by
    rw [hHdef, Nat.one_le_ceil_iff]; positivity
  have hHge : 1 / δ ≤ H := Nat.le_ceil _
  have hHlt : (H : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  refine (large_sieve_spaced R α δ hδ hsp N H hH1 a).trans ?_
  have hHp : (0 : ℝ) < H := by exact_mod_cast hH1
  have : 1 / (H * δ ^ 2) ≤ 1 / δ := by
    rw [div_le_div_iff₀ (by positivity) hδ, one_mul]
    have : 1 ≤ H * δ := by rwa [div_le_iff₀ hδ] at hHge
    nlinarith
  have hle : (N : ℝ) + H - 1 + 1 / (H * δ ^ 2) ≤ N + 2 / δ := by
    have : 2 / δ = 1 / δ + 1 / δ := by ring
    linarith
  exact mul_le_mul_of_nonneg_right hle (by positivity)

/-- Farey fractions `h/q`, `1 ≤ q ≤ Q`, `0 ≤ h < q`, `(h, q) = 1`, are `1/Q²`-spaced. -/
theorem farey_spacing (Q q q' h h' : ℕ) (hq : 1 ≤ q) (hqQ : q ≤ Q) (hq' : 1 ≤ q') (hqQ' : q' ≤ Q)
    (hh : h < q) (hh' : h' < q') (hc : Nat.Coprime h q) (hc' : Nat.Coprime h' q')
    (hne : ¬ (q = q' ∧ h = h')) :
    1 / (Q : ℝ) ^ 2 ≤ dn ((h : ℝ) / q - (h' : ℝ) / q') := by
  set m : ℤ := h * q' - h' * q with hm
  set D : ℕ := q * q' with hD
  have hDpos : (0 : ℝ) < D := by rw [hD]; push_cast; positivity
  have hval : (h : ℝ) / q - (h' : ℝ) / q' = (m : ℝ) / D := by
    rw [hm, hD]; push_cast
    have : (0 : ℝ) < q := by exact_mod_cast hq
    have : (0 : ℝ) < q' := by exact_mod_cast hq'
    field_simp
  set k := round ((m : ℝ) / D) with hk
  have hnz : m - D * k ≠ 0 := by
    intro h0
    have heq : (h : ℤ) * q' - h' * q = q * q' * k := by
      have : m = D * k := by linarith
      rw [hm] at this; rw [this, hD]; push_cast; ring
    have hdiv1 : (q : ℤ) ∣ ((q' * h : ℕ) : ℤ) := ⟨h' + q' * k, by push_cast; linarith⟩
    have hdiv2 : (q' : ℤ) ∣ ((q * h' : ℕ) : ℤ) := ⟨h - q * k, by push_cast; linarith⟩
    have d1 : q ∣ q' := (Nat.Coprime.symm hc).dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.mp hdiv1)
    have d2 : q' ∣ q := (Nat.Coprime.symm hc').dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.mp hdiv2)
    have hqq : q = q' := Nat.dvd_antisymm d1 d2
    subst hqq
    have hqpos : (0 : ℤ) < q := by exact_mod_cast hq
    have h2 : (h : ℤ) - h' = q * k := by
      have : (q : ℤ) * ((h : ℤ) - h' - q * k) = 0 := by linarith
      rcases mul_eq_zero.mp this with h3 | h3
      · omega
      · linarith
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with h3 | h3 | h3
      · have : (q : ℤ) * k ≤ -q := by nlinarith
        omega
      · exact h3
      · have : (q : ℤ) ≤ q * k := by nlinarith
        omega
    apply hne
    refine ⟨rfl, ?_⟩
    rw [hk0, mul_zero] at h2
    omega
  have h1 : (1 : ℝ) ≤ |((m - D * k : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hnz
  have hDQ : (D : ℝ) ≤ (Q : ℝ) ^ 2 := by
    rw [hD]; push_cast
    have : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
    have : (0 : ℝ) ≤ q := by positivity
    nlinarith
  unfold dn
  rw [hval, ← hk]
  have e : (m : ℝ) / D - k = ((m - D * k : ℤ) : ℝ) / D := by
    push_cast; field_simp
  rw [e, abs_div, abs_of_pos hDpos]
  calc 1 / (Q : ℝ) ^ 2 ≤ 1 / D := one_div_le_one_div_of_le hDpos hDQ
    _ ≤ |((m - D * k : ℤ) : ℝ)| / D := by gcongr

/-- The index set `{(q, h) : 1 ≤ q ≤ Q, 0 ≤ h < q, (h, q) = 1}`. -/
def fareySet (Q : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 Q).sigma (fun q => (range q).filter (fun h => Nat.Coprime h q))

/-- The Farey point `h/q`. -/
noncomputable def fareyPt (p : Σ _ : ℕ, ℕ) : ℝ := (p.2 : ℝ) / p.1

theorem farey_spacing_sigma (Q : ℕ) (r : Σ _ : ℕ, ℕ) (hr : r ∈ fareySet Q) (s : Σ _ : ℕ, ℕ)
    (hs : s ∈ fareySet Q) (hne : r ≠ s) : 1 / (Q : ℝ) ^ 2 ≤ dn (fareyPt r - fareyPt s) := by
  obtain ⟨q, h⟩ := r
  obtain ⟨q', h'⟩ := s
  unfold fareySet at hr hs
  rw [mem_sigma, mem_Icc, mem_filter, mem_range] at hr hs
  apply farey_spacing Q q q' h h' hr.1.1 hr.1.2 hs.1.1 hs.1.2 hr.2.1 hs.2.1 hr.2.2 hs.2.2
  rintro ⟨rfl, rfl⟩
  exact hne rfl

/-- **The large sieve inequality, additive form, at Farey fractions.**

Paper: D2, the inequality quoted before Proposition `prop:R` (from [Davenport, Ch. 27]): for
`N ≥ 1`, complex `a_0, …, a_{N-1}`, `Q ≥ 1`,
`Σ_{q≤Q} Σ*_{h mod q} |Σ_{x<N} a_x e(hx/q)|² ≤ C₃ (N + Q²) Σ_x |a_x|²`.
Proved here with the explicit constant `N - 1 + 2Q²` in place of `C₃(N + Q²)`, so `C₃ = 2` works
(`large_sieve_D2`). The Montgomery–Vaughan constant is `N - 1 + Q²`; it is not proved here. -/
theorem large_sieve_farey (N Q : ℕ) (hQ : 1 ≤ Q) (a : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q),
        ‖∑ n ∈ range N, a n * eC (h * n / q)‖ ^ 2 ≤
      ((N : ℝ) - 1 + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  have hQp : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hsp : ∀ r ∈ fareySet Q, ∀ s ∈ fareySet Q, r ≠ s →
      1 / (Q : ℝ) ^ 2 ≤ dn (fareyPt r - fareyPt s) := fun r hr s hs hne =>
    farey_spacing_sigma Q r hr s hs hne
  have hH : 1 ≤ Q ^ 2 := Nat.one_le_pow _ _ hQ
  have main := large_sieve_spaced (fareySet Q) fareyPt (1 / (Q : ℝ) ^ 2) (by positivity) hsp N
    (Q ^ 2) hH a
  have e : ((N : ℝ) + ((Q ^ 2 : ℕ) : ℝ) - 1 + 1 / (((Q ^ 2 : ℕ) : ℝ) * (1 / (Q : ℝ) ^ 2) ^ 2)) =
      (N : ℝ) - 1 + 2 * (Q : ℝ) ^ 2 := by
    push_cast; field_simp; ring
  rw [e] at main
  have hL : ∑ q ∈ Icc 1 Q, ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q),
        ‖∑ n ∈ range N, a n * eC (h * n / q)‖ ^ 2 =
      ∑ p ∈ fareySet Q, ‖∑ n ∈ range N, a n * eC (n * fareyPt p)‖ ^ 2 := by
    rw [fareySet, sum_sigma]
    refine sum_congr rfl (fun q _ => sum_congr rfl (fun h _ => ?_))
    have : ∀ n : ℕ, eC ((h : ℝ) * n / q) = eC (n * fareyPt ⟨q, h⟩) := by
      intro n; unfold fareyPt; ring_nf
    simp only [this]
  rw [hL]
  exact main

/-- D2's form with `C₃ = 2`: `Σ_{q≤Q} Σ*_h |Σ_{x<N} a_x e(hx/q)|² ≤ 2 (N + Q²) Σ |a_x|²`. -/
theorem large_sieve_D2 (N Q : ℕ) (hQ : 1 ≤ Q) (a : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q),
        ‖∑ n ∈ range N, a n * eC (h * n / q)‖ ^ 2 ≤
      2 * ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  refine (large_sieve_farey N Q hQ a).trans ?_
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) N]

end DigitSums.ClassicalIneq

#print axioms DigitSums.ClassicalIneq.vdc_step
#print axioms DigitSums.ClassicalIneq.vdc_step_nonneg
#print axioms DigitSums.ClassicalIneq.vdc_iter
#print axioms DigitSums.ClassicalIneq.vdc_iter_additive
#print axioms DigitSums.ClassicalIneq.large_sieve_spaced
#print axioms DigitSums.ClassicalIneq.large_sieve_spaced'
#print axioms DigitSums.ClassicalIneq.large_sieve_farey
#print axioms DigitSums.ClassicalIneq.large_sieve_D2
