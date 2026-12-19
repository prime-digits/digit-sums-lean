import DigitSums.H1.SH.Defs
/-!
# `lem:fixed-twist-ls` (Paper 1 v4.3): the large sieve with a fixed twist

For `s, R, M ≥ 1`, `T ≥ 1` and `b_n` supported on `M < n ≤ 2M`,
`∑_{r≤R, (r,s)=1} (r/φ(r)) ∑*_{χ mod r} ∑_{ψ mod s} ∫_{-T}^{T} |∑_n b_n χ(n) ψ(n) n^{-it}|² dt
  ≪ (M + s R² T) ∑ |b_n|²`, with an absolute implied constant
(here `C = π² (π e^π + 1)`).

Inputs: (C1) `C1_LargeSieve` and (C2) `C2_Gallagher` from `DigitSums.H1.SH.Defs`, taken as
hypotheses. Gauss sums and orthogonality of Dirichlet characters come from Mathlib.

Proof (as in the paper): orthogonality modulo `s` splits `n` into classes `c mod s`; Gauss sums
for primitive `χ` and orthogonality modulo `r` turn the `χ`-sum into the additive sum over reduced
`a/r`; `n^{-it} = e(ν_n t)` with `ν_n = -(log n)/(2π)` and Gallagher (C2) reduces the `t`-integral
to windows `x < ν_n ≤ x + 1/(2T)`; inside a window the `n ≡ c (mod s)` form a progression of
length `≤ 2M(e^{π/T}-1)/s + 1`, and (C1) at `a s/r` (a permutation of the reduced residues as
`(r,s) = 1`) bounds the window sum; integrating the window mass in `x` gives the factor `1/(2T)`.
-/

open Finset MeasureTheory Complex

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec (e)

/-! Helper lemmas live in `DigitSums.H1.SH.FixedTwist` to avoid name clashes. -/
namespace FixedTwist

/-! ## Characters -/

lemma sum_inv_mul_eq (q : ℕ) [NeZero q] (u : ZMod q) (hu : IsUnit u) (c : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, χ⁻¹ c * χ u = if c = u then (q.totient : ℂ) else 0 := by
  have h1 : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ c * χ u = χ (Ring.inverse c * u) := by
    intro χ; rw [MulChar.inv_apply]; exact (map_mul χ _ _).symm
  simp_rw [h1]
  rw [DirichletCharacter.sum_characters_eq]
  congr 1
  apply propext
  constructor
  · intro h
    by_cases hc : IsUnit c
    · obtain ⟨c', rfl⟩ := hc
      rw [Ring.inverse_unit] at h
      have := congrArg (fun z => (c' : ZMod q) * z) h
      simp only [mul_one, ← mul_assoc, Units.mul_inv, one_mul] at this
      exact this.symm
    · rw [Ring.inverse_non_unit _ hc, zero_mul] at h
      have : Subsingleton (ZMod q) := subsingleton_of_zero_eq_one h
      exact Subsingleton.elim _ _
  · rintro rfl; exact Ring.inverse_mul_cancel _ hu

/-- Orthogonality: `∑_χ |∑_a χ(a) X(a)|² = φ(N) ∑_{a unit} |X(a)|²`. -/
lemma orth_sum (N : ℕ) [NeZero N] (X : ZMod N → ℂ) :
    ∑ χ : DirichletCharacter ℂ N, ‖∑ a, χ a * X a‖ ^ 2
      = (N.totient : ℝ) * ∑ a ∈ univ.filter (fun a : ZMod N => IsUnit a), ‖X a‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hc : ∀ z : ℂ, ((‖z‖ : ℂ)) ^ 2 = z * (starRingEnd ℂ) z := fun z => (Complex.mul_conj' z).symm
  simp_rw [hc]
  have hconj : ∀ χ : DirichletCharacter ℂ N,
      (starRingEnd ℂ) (∑ a, χ a * X a) = ∑ b, χ⁻¹ b * (starRingEnd ℂ) (X b) := by
    intro χ
    rw [map_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [map_mul, ← MulChar.star_apply', RCLike.star_def]
  simp_rw [hconj]
  have hexp : ∑ χ : DirichletCharacter ℂ N, (∑ a, χ a * X a) * ∑ b, χ⁻¹ b * (starRingEnd ℂ) (X b)
      = ∑ b, ∑ a, X a * (starRingEnd ℂ) (X b) * ∑ χ : DirichletCharacter ℂ N, χ⁻¹ b * χ a := by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    refine sum_congr rfl fun χ _ => ?_
    ring
  rw [hexp, sum_comm]
  have hinner : ∀ a : ZMod N, ∑ b, X a * (starRingEnd ℂ) (X b) *
      ∑ χ : DirichletCharacter ℂ N, χ⁻¹ b * χ a =
      if IsUnit a then (N.totient : ℂ) * (X a * (starRingEnd ℂ) (X a)) else 0 := by
    intro a
    split_ifs with hu
    · simp_rw [sum_inv_mul_eq N a hu, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
      ring
    · apply sum_eq_zero; intro b _
      rw [sum_eq_zero, mul_zero]
      intro χ _
      rw [MulChar.map_nonunit χ hu, mul_zero]
  simp_rw [hinner]
  rw [← sum_filter, mul_sum]

lemma sum_zmod_eq_sum_range {β : Type*} [AddCommMonoid β] (r : ℕ) [NeZero r] (g : ZMod r → β) :
    ∑ x : ZMod r, g x = ∑ a ∈ range r, g (a : ZMod r) := by
  symm
  refine Finset.sum_nbij' (fun a => (a : ZMod r)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro a _; exact mem_univ _
  · intro x _; simpa using ZMod.val_lt x
  · intro a ha
    rw [mem_range] at ha
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt ha]
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro a _; rfl



lemma stdAddChar_nat (r : ℕ) [NeZero r] (a n : ℕ) :
    (ZMod.stdAddChar ((a : ZMod r) * (n : ZMod r)) : ℂ) = e ((a : ℝ) * n / r) := by
  rw [← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, DigitSums.H1.Spec.e]
  congr 1; push_cast; ring

open Classical in
lemma gauss_step (r : ℕ) [NeZero r] (S : Finset ℕ) (v : ℕ → ℂ) :
    ((r : ℝ) / r.totient) * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun χ => χ.IsPrimitive), ‖∑ n ∈ S, v n * χ (n : ZMod r)‖ ^ 2
      ≤ ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
          ‖∑ n ∈ S, v n * e ((a : ℝ) * n / r)‖ ^ 2 := by
  set X : ZMod r → ℂ := fun x => ∑ n ∈ S, v n * ZMod.stdAddChar (x * (n : ZMod r)) with hX
  have htot : (0 : ℝ) < r.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne r))
  -- Step 1: Gauss sums
  have h1 : ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
      (r : ℝ) * ‖∑ n ∈ S, v n * χ (n : ZMod r)‖ ^ 2 = ‖∑ x, χ⁻¹ x * X x‖ ^ 2 := by
    intro χ hχ
    have hχi := hχ.inv
    have key : ∑ x, χ⁻¹ x * X x =
        gaussSum χ⁻¹ ZMod.stdAddChar * ∑ n ∈ S, v n * χ (n : ZMod r) := by
      have hg : ∀ n : ℕ, ∑ x, χ⁻¹ x * ZMod.stdAddChar (x * (n : ZMod r))
          = χ (n : ZMod r) * gaussSum χ⁻¹ ZMod.stdAddChar := by
        intro n
        have := gaussSum_mulShift_of_isPrimitive (e := ZMod.stdAddChar) hχi (n : ZMod r)
        rw [inv_inv] at this
        rw [← this, gaussSum]
        refine sum_congr rfl fun x _ => ?_
        rw [AddChar.mulShift_apply, mul_comm (n : ZMod r) x]
      simp only [hX, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      have := hg n
      calc ∑ x, χ⁻¹ x * (v n * ZMod.stdAddChar (x * (n : ZMod r)))
          = v n * ∑ x, χ⁻¹ x * ZMod.stdAddChar (x * (n : ZMod r)) := by
            rw [mul_sum]; refine sum_congr rfl fun x _ => ?_; ring
        _ = _ := by rw [this]; ring
    rw [key, norm_mul, mul_pow, DirichletCharacter.norm_gaussSum_stdAddChar hχi,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  -- Step 2: extend to all characters and use orthogonality
  have h2 : ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
        ‖∑ x, χ⁻¹ x * X x‖ ^ 2
      ≤ (r.totient : ℝ) * ∑ x ∈ univ.filter (fun x : ZMod r => IsUnit x), ‖X x‖ ^ 2 := by
    calc _ ≤ ∑ χ : DirichletCharacter ℂ r, ‖∑ x, χ⁻¹ x * X x‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = ∑ χ : DirichletCharacter ℂ r, ‖∑ x, χ x * X x‖ ^ 2 :=
          Fintype.sum_bijective (·⁻¹) inv_involutive.bijective _ _ (fun _ => rfl)
      _ = _ := orth_sum r X
  -- Step 3: back to `range r`
  have h3 : ∑ x ∈ univ.filter (fun x : ZMod r => IsUnit x), ‖X x‖ ^ 2
      = ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
          ‖∑ n ∈ S, v n * e ((a : ℝ) * n / r)‖ ^ 2 := by
    rw [sum_filter, sum_filter, sum_zmod_eq_sum_range]
    refine sum_congr rfl fun a _ => ?_
    by_cases hc : a.Coprime r
    · rw [ite_eq_left ((ZMod.isUnit_iff_coprime a r).2 hc), ite_eq_left hc]
      simp only [hX, stdAddChar_nat]
    · rw [ite_eq_right (fun h => hc ((ZMod.isUnit_iff_coprime a r).1 h)), ite_eq_right hc]
  calc ((r : ℝ) / r.totient) * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun χ => χ.IsPrimitive), ‖∑ n ∈ S, v n * χ (n : ZMod r)‖ ^ 2
      = (r.totient : ℝ)⁻¹ * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun χ => χ.IsPrimitive), ‖∑ x, χ⁻¹ x * X x‖ ^ 2 := by
        rw [div_eq_inv_mul, mul_assoc, mul_sum]
        congr 1
        refine sum_congr rfl fun χ hχ => h1 χ (mem_filter.1 hχ).2
    _ ≤ (r.totient : ℝ)⁻¹ * ((r.totient : ℝ) *
          ∑ x ∈ univ.filter (fun x : ZMod r => IsUnit x), ‖X x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ htot.ne', one_mul, h3]


lemma orth_s (s : ℕ) [NeZero s] (S : Finset ℕ) (z : ℕ → ℂ) :
    ∑ ψ : DirichletCharacter ℂ s, ‖∑ n ∈ S, z n * ψ (n : ZMod s)‖ ^ 2
      = (s.totient : ℝ) * ∑ c ∈ univ.filter (fun c : ZMod s => IsUnit c),
          ‖∑ n ∈ S.filter (fun n : ℕ => (n : ZMod s) = c), z n‖ ^ 2 := by
  rw [← orth_sum s (fun c => ∑ n ∈ S.filter (fun n : ℕ => (n : ZMod s) = c), z n)]
  refine sum_congr rfl fun ψ _ => ?_
  congr 2
  rw [← sum_fiberwise S (fun n => (n : ZMod s)) (fun n => z n * ψ (n : ZMod s))]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [(mem_filter.1 hn).2]; ring

open Classical in
lemma pointwise_char (r s : ℕ) [NeZero r] [NeZero s] (S : Finset ℕ) (w : ℕ → ℂ) :
    ((r : ℝ) / r.totient) * ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter
        (fun χ => χ.IsPrimitive), ∑ ψ : DirichletCharacter ℂ s,
          ‖∑ n ∈ S, w n * χ (n : ZMod r) * ψ (n : ZMod s)‖ ^ 2
      ≤ (s.totient : ℝ) * ∑ c ∈ univ.filter (fun c : ZMod s => IsUnit c),
          ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
            ‖∑ n ∈ S.filter (fun n : ℕ => (n : ZMod s) = c), w n * e ((a : ℝ) * n / r)‖ ^ 2 := by
  calc _ = ∑ ψ : DirichletCharacter ℂ s, ((r : ℝ) / r.totient) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ S, (w n * ψ (n : ZMod s)) * χ (n : ZMod r)‖ ^ 2 := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun ψ _ => sum_congr rfl fun χ _ => ?_
        congr 3
        refine sum_congr rfl fun n _ => ?_
        ring
    _ ≤ ∑ ψ : DirichletCharacter ℂ s, ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
          ‖∑ n ∈ S, (w n * ψ (n : ZMod s)) * e ((a : ℝ) * n / r)‖ ^ 2 :=
        sum_le_sum fun ψ _ => gauss_step r S _
    _ = ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r), ∑ ψ : DirichletCharacter ℂ s,
          ‖∑ n ∈ S, (w n * e ((a : ℝ) * n / r)) * ψ (n : ZMod s)‖ ^ 2 := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => sum_congr rfl fun ψ _ => ?_
        congr 2
        refine sum_congr rfl fun n _ => ?_
        ring
    _ = _ := by
        simp_rw [orth_s s S]
        rw [← mul_sum, sum_comm]


/-! ## Analysis -/

lemma window_iff (x a δ : ℝ) : (x < a ∧ a ≤ x + δ) ↔ x ∈ Set.Ico (a - δ) a := by
  simp only [Set.mem_Ico]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma window_sum_eq {E : Type*} [AddCommMonoid E] (W : Finset ℕ) (ν : ℕ → ℝ) (δ : ℝ)
    (g : ℕ → E) (x : ℝ) :
    ∑ i ∈ W.filter (fun i => x < ν i ∧ ν i ≤ x + δ), g i
      = ∑ i ∈ W, (Set.Ico (ν i - δ) (ν i)).indicator (fun _ => g i) x := by
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : x ∈ Set.Ico (ν i - δ) (ν i)
  · rw [Set.indicator_of_mem h, ite_eq_left ((window_iff _ _ _).2 h)]
  · rw [Set.indicator_of_notMem h, ite_eq_right (fun h' => h ((window_iff _ _ _).1 h'))]

lemma integrable_Ico_const (a b C : ℝ) :
    Integrable ((Set.Ico a b).indicator (fun _ => C)) := by
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by simp [Real.volume_Ico]) (by simp)

lemma integrable_window_mass (W : Finset ℕ) (ν : ℕ → ℝ) (δ : ℝ) (f : ℕ → ℝ) :
    Integrable (fun x => ∑ i ∈ W.filter (fun i => x < ν i ∧ ν i ≤ x + δ), f i) := by
  simp_rw [window_sum_eq]
  exact integrable_finsetSum _ (fun i _ => integrable_Ico_const _ _ _)

lemma integral_window_mass (W : Finset ℕ) (ν : ℕ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (f : ℕ → ℝ) :
    ∫ x, ∑ i ∈ W.filter (fun i => x < ν i ∧ ν i ≤ x + δ), f i = δ * ∑ i ∈ W, f i := by
  simp_rw [window_sum_eq]
  rw [integral_finsetSum _ (fun i _ => integrable_Ico_const _ _ _), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico, smul_eq_mul]
  congr 1
  rw [max_eq_left] <;> linarith

lemma integrable_window (W : Finset ℕ) (ν : ℕ → ℝ) (δ : ℝ) (c : ℕ → ℂ) :
    Integrable (fun x => ‖∑ i ∈ W.filter (fun i => x < ν i ∧ ν i ≤ x + δ), c i‖ ^ 2) := by
  refine Integrable.mono' ((integrable_window_mass W ν δ (fun i => ‖c i‖ ^ 2)).const_mul
    (W.card : ℝ)) ?_ (Filter.Eventually.of_forall fun x => ?_)
  · simp_rw [window_sum_eq]
    refine (Measurable.pow_const (Measurable.norm ?_) _).aestronglyMeasurable
    exact Finset.measurable_sum _ (fun i _ => measurable_const.indicator measurableSet_Ico)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    set V : Finset ℕ := W.filter (fun i : ℕ => x < ν i ∧ ν i ≤ x + δ)
    calc ‖∑ i ∈ V, c i‖ ^ 2 ≤ (∑ i ∈ V, ‖c i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (V.card : ℝ) * ∑ i ∈ V, ‖c i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (W.card : ℝ) * ∑ i ∈ V, ‖c i‖ ^ 2 := by
          have : V.card ≤ W.card := card_le_card (filter_subset _ _)
          gcongr

/-- `n^{-it} = e(ν_n t)` with `ν_n = -log n / (2π)`. -/
lemma cpow_eq_e (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
    (n : ℂ) ^ (-((t : ℂ) * I)) = e ((-Real.log n / (2 * Real.pi)) * t) := by
  rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.2 hn), ← natCast_log, DigitSums.H1.Spec.e]
  congr 1
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

lemma continuous_dirichlet (W : Finset ℕ) (hW : ∀ n ∈ W, n ≠ 0) (c : ℕ → ℂ) :
    Continuous (fun t : ℝ => ‖∑ n ∈ W, c n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2) := by
  refine (Continuous.norm ?_).pow 2
  refine continuous_finsetSum _ fun n hn => continuous_const.mul ?_
  exact Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.2 (hW n hn)))

lemma gallagher_apply (h2 : C2_Gallagher) (T : ℝ) (hT : 0 < T) (W : Finset ℕ)
    (hW : ∀ n ∈ W, n ≠ 0) (c : ℕ → ℂ) :
    ∫ t in (-T)..T, ‖∑ n ∈ W, c n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2
      ≤ Real.pi ^ 2 * T ^ 2 * ∫ x : ℝ, ‖∑ n ∈ W.filter (fun n : ℕ =>
          x < -Real.log (n : ℝ) / (2 * Real.pi) ∧ -Real.log (n : ℝ) / (2 * Real.pi) ≤ x + 1 / (2 * T)),
            c n‖ ^ 2 := by
  have : ∀ t : ℝ, ‖∑ n ∈ W, c n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2
      = ‖∑ n ∈ W, c n * e ((-Real.log (n : ℝ) / (2 * Real.pi)) * t)‖ ^ 2 := by
    intro t
    congr 2
    exact sum_congr rfl fun n hn => by rw [cpow_eq_e n (hW n hn)]
  simp_rw [this]
  exact h2 T hT W (fun n : ℕ => -Real.log (n : ℝ) / (2 * Real.pi)) c

/-- `T (e^{π/T} - 1) ≤ π e^π` for `T ≥ 1`. -/
lemma T_exp_bound (T : ℝ) (hT : 1 ≤ T) :
    T * (Real.exp (Real.pi / T) - 1) ≤ Real.pi * Real.exp Real.pi := by
  have hT0 : 0 < T := by linarith
  set u := Real.pi / T with hu
  have hu0 : 0 ≤ u := by positivity
  have hule : u ≤ Real.pi := by rw [hu, div_le_iff₀ hT0]; nlinarith [Real.pi_pos]
  have h1 : Real.exp u - 1 ≤ u * Real.exp u := by
    have := Real.add_one_le_exp (-u)
    have he : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos u]
  have hTu : T * u = Real.pi := by rw [hu]; field_simp
  calc T * (Real.exp u - 1) ≤ T * (u * Real.exp u) := by gcongr
    _ = Real.pi * Real.exp u := by rw [← mul_assoc, hTu]
    _ ≤ Real.pi * Real.exp Real.pi := by gcongr


/-! ## Large sieve on a progression -/

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [DigitSums.H1.Spec.e]; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_int_add (m : ℤ) (x : ℝ) : e (m + x) = e x := by
  rw [e_add]
  have : e m = 1 := by
    simp only [DigitSums.H1.Spec.e]
    rw [Complex.exp_eq_one_iff]
    exact ⟨m, by push_cast; ring⟩
  rw [this, one_mul]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  simp only [DigitSums.H1.Spec.e]
  have : 2 * (Real.pi : ℂ) * I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma reindex_prog {E : Type*} [AddCommMonoid E] (s m0 L : ℕ) (hs : 0 < s) (W : Finset ℕ)
    (hW : ∀ n ∈ W, m0 ≤ n ∧ n % s = m0 % s ∧ n - m0 ≤ L) (g : ℕ → E) :
    ∑ k ∈ Icc 1 (L / s + 1), (if m0 + s * (k - 1) ∈ W then g (m0 + s * (k - 1)) else 0)
      = ∑ n ∈ W, g n := by
  rw [← sum_filter]
  have hback : ∀ n ∈ W, m0 + s * ((n - m0) / s + 1 - 1) = n := by
    intro n hn
    obtain ⟨h1, h2, _⟩ := hW n hn
    have hdvd : s ∣ n - m0 := (Nat.modEq_iff_dvd' h1).1 h2.symm
    rw [Nat.add_sub_cancel, Nat.mul_div_cancel' hdvd]; omega
  refine sum_nbij' (fun k => m0 + s * (k - 1)) (fun n => (n - m0) / s + 1) ?_ ?_ ?_ ?_ ?_
  · intro k hk; exact (mem_filter.1 hk).2
  · intro n hn
    obtain ⟨_, _, h3⟩ := hW n hn
    rw [mem_filter, mem_Icc]
    refine ⟨⟨Nat.le_add_left _ _, Nat.add_le_add_right (Nat.div_le_div_right h3) 1⟩, ?_⟩
    rw [hback n hn]; exact hn
  · intro k hk
    have hk1 := (mem_Icc.1 (mem_filter.1 hk).1).1
    show (m0 + s * (k - 1) - m0) / s + 1 = k
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hs]; omega
  · intro n hn; exact hback n hn
  · intro k _; rfl

lemma phase_split (r s m0 a k : ℕ) (hr : 0 < r) (hk : 1 ≤ k) :
    e ((a : ℝ) * ((m0 + s * (k - 1) : ℕ) : ℝ) / r)
      = e ((a : ℝ) * ((m0 : ℝ) - s) / r) * e (((a * s % r : ℕ) : ℝ) * k / r) := by
  have hdm := Nat.div_add_mod (a * s) r
  generalize a * s / r = q at hdm ⊢
  generalize a * s % r = q' at hdm ⊢
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have hcast : ((a * s : ℕ) : ℝ) = r * (q : ℝ) + (q' : ℝ) := by
    exact_mod_cast hdm.symm
  have : (a : ℝ) * ((m0 + s * (k - 1) : ℕ) : ℝ) / r
      = (((q * k : ℕ) : ℤ) : ℝ) + ((a : ℝ) * ((m0 : ℝ) - s) / r
          + (q' : ℝ) * k / r) := by
    push_cast [Nat.cast_sub hk] at hcast ⊢
    field_simp
    linear_combination (k : ℝ) * hcast
  rw [this, e_int_add, e_add]

lemma sum_mul_perm_le (r s : ℕ) (hr : 0 < r) (hrs : Nat.Coprime r s) (G : ℕ → ℝ)
    (hG : ∀ a, 0 ≤ G a) :
    ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r), G (a * s % r)
      ≤ ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r), G a := by
  rw [← sum_image (g := fun a => a * s % r) (f := G)]
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => hG _)
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
    rw [mem_filter, mem_range] at ha ⊢
    refine ⟨Nat.mod_lt _ hr, ?_⟩
    have hcop : Nat.Coprime r (a * s) := Nat.Coprime.mul_right ha.2.symm hrs
    show Nat.gcd (a * s % r) r = 1
    rw [← Nat.gcd_rec]; exact hcop
  · intro a1 h1 a2 h2 heq
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at h1 h2
    have hm : a1 * s ≡ a2 * s [MOD r] := heq
    have := Nat.ModEq.cancel_right_of_coprime hrs hm
    rwa [Nat.ModEq, Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at this


/-- Large sieve (C1) for a set lying in one progression modulo `s` of length `≤ Lr`,
at the reduced fractions `a/r`, `r ≤ R`, `(r,s) = 1`. -/
lemma ls_prog (h1 : C1_LargeSieve) (s R : ℕ) (hs : 0 < s) (W : Finset ℕ) (m0 : ℕ) (Lr : ℝ)
    (hW : ∀ n ∈ W, m0 ≤ n ∧ n % s = m0 % s ∧ ((n : ℝ) - m0) ≤ Lr) (b : ℕ → ℂ) :
    ∑ r ∈ (Icc 1 R).filter (fun r => Nat.Coprime r s),
        ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
          ‖∑ n ∈ W, b n * e ((a : ℝ) * n / r)‖ ^ 2
      ≤ (Lr / s + 1 + (R : ℝ) ^ 2) * ∑ n ∈ W, ‖b n‖ ^ 2 := by
  rcases W.eq_empty_or_nonempty with rfl | hne
  · simp
  set L := W.sup (fun n => n - m0) with hLdef
  have hL : ∀ n ∈ W, n - m0 ≤ L := fun n hn => Finset.le_sup (f := fun n => n - m0) hn
  have hLr : (L : ℝ) ≤ Lr := by
    obtain ⟨n, hn, hnL⟩ := Finset.exists_mem_eq_sup W hne (fun n => n - m0)
    rw [← hLdef] at hnL
    rw [hnL]
    have := hW n hn
    push_cast [Nat.cast_sub this.1]
    linarith [this.2.2]
  have hW' : ∀ n ∈ W, m0 ≤ n ∧ n % s = m0 % s ∧ n - m0 ≤ L :=
    fun n hn => ⟨(hW n hn).1, (hW n hn).2.1, hL n hn⟩
  set K := L / s + 1 with hK
  set β : ℕ → ℂ := fun k => if m0 + s * (k - 1) ∈ W then b (m0 + s * (k - 1)) else 0 with hβ
  have key : ∀ r ∈ (Icc 1 R).filter (fun r => Nat.Coprime r s), ∀ a : ℕ,
      ‖∑ n ∈ W, b n * e ((a : ℝ) * n / r)‖
        = ‖∑ k ∈ Icc 1 K, β k * e (((a * s % r : ℕ) : ℝ) * (k : ℝ) / r)‖ := by
    intro r hr a
    have hr0 : 0 < r := (mem_Icc.1 (mem_filter.1 hr).1).1
    rw [← reindex_prog s m0 L hs W hW' (fun n => b n * e ((a : ℝ) * n / r))]
    have : ∑ k ∈ Icc 1 K, (if m0 + s * (k - 1) ∈ W then
          b (m0 + s * (k - 1)) * e ((a : ℝ) * ((m0 + s * (k - 1) : ℕ) : ℝ) / r) else 0)
        = e ((a : ℝ) * ((m0 : ℝ) - s) / r) *
            ∑ k ∈ Icc 1 K, β k * e (((a * s % r : ℕ) : ℝ) * (k : ℝ) / r) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hk1 := (mem_Icc.1 hk).1
      simp only [hβ]
      split_ifs
      · rw [phase_split r s m0 a k hr0 hk1]; ring
      · ring
    rw [this, norm_mul, norm_e, one_mul]
  have hβnorm : ∑ k ∈ Icc 1 K, ‖β k‖ ^ 2 = ∑ n ∈ W, ‖b n‖ ^ 2 := by
    rw [← reindex_prog s m0 L hs W hW' (fun n => ‖b n‖ ^ 2)]
    refine sum_congr rfl fun k _ => ?_
    simp only [hβ]
    split_ifs <;> simp
  have hKR : (K : ℝ) ≤ Lr / s + 1 := by
    rw [hK]
    push_cast
    have : ((L / s : ℕ) : ℝ) ≤ (L : ℝ) / s := Nat.cast_div_le
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have : (L : ℝ) / s ≤ Lr / s := div_le_div_of_nonneg_right hLr hs'.le
    linarith
  calc ∑ r ∈ (Icc 1 R).filter (fun r => Nat.Coprime r s),
        ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
          ‖∑ n ∈ W, b n * e ((a : ℝ) * n / r)‖ ^ 2
      = ∑ r ∈ (Icc 1 R).filter (fun r => Nat.Coprime r s),
          ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
            ‖∑ k ∈ Icc 1 K, β k * e (((a * s % r : ℕ) : ℝ) * (k : ℝ) / r)‖ ^ 2 := by
        refine sum_congr rfl fun r hr => sum_congr rfl fun a _ => ?_
        rw [key r hr a]
    _ ≤ ∑ r ∈ (Icc 1 R).filter (fun r => Nat.Coprime r s),
          ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
            ‖∑ k ∈ Icc 1 K, β k * e ((a : ℝ) * (k : ℝ) / r)‖ ^ 2 := by
        refine sum_le_sum fun r hr => ?_
        have hr0 : 0 < r := (mem_Icc.1 (mem_filter.1 hr).1).1
        exact sum_mul_perm_le r s hr0 (mem_filter.1 hr).2
          (fun a => ‖∑ k ∈ Icc 1 K, β k * e ((a : ℝ) * (k : ℝ) / r)‖ ^ 2)
          (fun _ => by positivity)
    _ ≤ ∑ r ∈ Icc 1 R, ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
            ‖∑ k ∈ Icc 1 K, β k * e ((a : ℝ) * (k : ℝ) / r)‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ ((K : ℝ) + (R : ℝ) ^ 2) * ∑ k ∈ Icc 1 K, ‖β k‖ ^ 2 := h1 K R β
    _ ≤ (Lr / s + 1 + (R : ℝ) ^ 2) * ∑ n ∈ W, ‖b n‖ ^ 2 := by
        rw [hβnorm]
        gcongr


/-- Window geometry: two points of one Gallagher window differ by `≤ 2M(e^{π/T} - 1)`. -/
lemma window_spread (M n m : ℕ) (T x : ℝ) (hT : 0 < T) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * M)
    (hn1 : 1 ≤ n)
    (hn : x < -Real.log (n : ℝ) / (2 * Real.pi))
    (hm : -Real.log (m : ℝ) / (2 * Real.pi) ≤ x + 1 / (2 * T)) :
    (n : ℝ) - m ≤ 2 * M * (Real.exp (Real.pi / T) - 1) := by
  have hpi := Real.pi_pos
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog : Real.log n < Real.log m + Real.pi / T := by
    have h3 : -Real.log (m : ℝ) / (2 * Real.pi) - -Real.log (n : ℝ) / (2 * Real.pi)
        < 1 / (2 * T) := by linarith
    have h4 : -Real.log (m : ℝ) / (2 * Real.pi) - -Real.log (n : ℝ) / (2 * Real.pi)
        = (Real.log n - Real.log m) / (2 * Real.pi) := by ring
    rw [h4, div_lt_div_iff₀ (by positivity) (by positivity)] at h3
    have h5 : Real.pi / T * (2 * Real.pi * T) = 2 * Real.pi * Real.pi := by
      field_simp
    have h6 : (Real.log n - Real.log m) * (2 * T) < 1 * (2 * Real.pi) := h3
    have : Real.log n - Real.log m < Real.pi / T := by
      rw [lt_div_iff₀ hT]; nlinarith
    linarith
  have hexp : (n : ℝ) < m * Real.exp (Real.pi / T) := by
    rw [← Real.exp_log hn0, ← Real.exp_log hm0, ← Real.exp_add]
    exact Real.exp_lt_exp.2 hlog
  have hE : 1 ≤ Real.exp (Real.pi / T) := Real.one_le_exp (by positivity)
  have hm2' : (m : ℝ) ≤ 2 * M := by exact_mod_cast hm2
  nlinarith

end FixedTwist

open FixedTwist

open Classical in
/-- **Paper 1 v4.3, `lem:fixed-twist-ls`.** -/
theorem fixed_twist_ls (h1 : C1_LargeSieve) (h2 : C2_Gallagher) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s R M : ℕ) (T : ℝ), 1 ≤ s → 1 ≤ R → 1 ≤ M → 1 ≤ T → ∀ b : ℕ → ℂ,
      ∑ r ∈ (Finset.Icc 1 R).filter (fun r => Nat.Coprime r s),
        ((r : ℝ) / (Nat.totient r : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
            ∑ ψ : DirichletCharacter ℂ s,
              ∫ t in (-T)..T, ‖∑ n ∈ Finset.Ioc M (2 * M),
                  b n * χ (n : ZMod r) * ψ (n : ZMod s) * ((n : ℂ) ^ (-((t : ℂ) * Complex.I)))‖ ^ 2
        ≤ C * ((M : ℝ) + s * (R : ℝ) ^ 2 * T) * ∑ n ∈ Finset.Ioc M (2 * M), ‖b n‖ ^ 2 := by
  refine ⟨Real.pi ^ 2 * (Real.pi * Real.exp Real.pi + 1), by positivity, ?_⟩
  intro s R M T hs hR hM hT b
  have : NeZero s := ⟨by omega⟩
  have hT0 : 0 < T := by linarith
  have hs0 : 0 < s := hs
  have hS0 : ∀ n ∈ Ioc M (2 * M), n ≠ 0 := fun n hn => by rw [mem_Ioc] at hn; omega
  -- notation
  set S := Ioc M (2 * M) with hS
  set Sc : ZMod s → Finset ℕ := fun c => S.filter (fun n : ℕ => (n : ZMod s) = c) with hSc
  have hSc0 : ∀ c, ∀ n ∈ Sc c, n ≠ 0 := fun c n hn => hS0 n (mem_filter.1 hn).1
  set U := univ.filter (fun c : ZMod s => IsUnit c) with hU
  set Rs := (Icc 1 R).filter (fun r => Nat.Coprime r s) with hRs
  set Lr : ℝ := 2 * M * (Real.exp (Real.pi / T) - 1) with hLr
  set G : ℕ → ZMod s → ℕ → ℝ → ℝ := fun r c a t =>
    ‖∑ n ∈ Sc c, (b n * e ((a : ℝ) * n / r)) * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2 with hG
  set H : ℕ → ZMod s → ℕ → ℝ → ℝ := fun r c a x =>
    ‖∑ n ∈ (Sc c).filter (fun n : ℕ => x < -Real.log (n : ℝ) / (2 * Real.pi) ∧
        -Real.log (n : ℝ) / (2 * Real.pi) ≤ x + 1 / (2 * T)),
      b n * e ((a : ℝ) * n / r)‖ ^ 2 with hH
  have hGc : ∀ r c a, Continuous (G r c a) := fun r c a =>
    continuous_dirichlet (Sc c) (hSc0 c) (fun n => b n * e ((a : ℝ) * n / r))
  -- Steps 1–2: characters, pointwise in `t`, then integrate
  have step12 : ∀ r ∈ Rs, ((r : ℝ) / (Nat.totient r : ℝ)) *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
        ∑ ψ : DirichletCharacter ℂ s,
          ∫ t in (-T)..T, ‖∑ n ∈ S,
            b n * χ (n : ZMod r) * ψ (n : ZMod s) * ((n : ℂ) ^ (-((t : ℂ) * Complex.I)))‖ ^ 2
      ≤ (s.totient : ℝ) * ∑ c ∈ U, ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
          ∫ t in (-T)..T, G r c a t := by
    intro r hr
    have : NeZero r := ⟨by have := (mem_Icc.1 (mem_filter.1 hr).1).1; omega⟩
    have hFc : ∀ (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s), Continuous
        (fun t : ℝ => ‖∑ n ∈ S, b n * χ (n : ZMod r) * ψ (n : ZMod s) *
          ((n : ℂ) ^ (-((t : ℂ) * Complex.I)))‖ ^ 2) := fun χ ψ =>
      continuous_dirichlet S hS0 (fun n => b n * χ (n : ZMod r) * ψ (n : ZMod s))
    have eL : ((r : ℝ) / (Nat.totient r : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ s,
            ∫ t in (-T)..T, ‖∑ n ∈ S,
              b n * χ (n : ZMod r) * ψ (n : ZMod s) * ((n : ℂ) ^ (-((t : ℂ) * Complex.I)))‖ ^ 2
        = ∫ t in (-T)..T, ((r : ℝ) / (Nat.totient r : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
            ∑ ψ : DirichletCharacter ℂ s, ‖∑ n ∈ S,
              b n * χ (n : ZMod r) * ψ (n : ZMod s) * ((n : ℂ) ^ (-((t : ℂ) * Complex.I)))‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      · congr 1
        refine sum_congr rfl fun χ _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        exact fun ψ _ => (hFc χ ψ).intervalIntegrable _ _
      · exact fun χ _ => (continuous_finsetSum _ fun ψ _ => hFc χ ψ).intervalIntegrable _ _
    have eR : (s.totient : ℝ) * ∑ c ∈ U, ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
          ∫ t in (-T)..T, G r c a t
        = ∫ t in (-T)..T, (s.totient : ℝ) * ∑ c ∈ U,
            ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r), G r c a t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      · congr 1
        refine sum_congr rfl fun c _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        exact fun a _ => (hGc r c a).intervalIntegrable _ _
      · exact fun c _ => (continuous_finsetSum _ fun a _ => hGc r c a).intervalIntegrable _ _
    rw [eL, eR]
    refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun t _ => ?_
    · exact (continuous_const.mul (continuous_finsetSum _ fun χ _ =>
        continuous_finsetSum _ fun ψ _ => hFc χ ψ)).intervalIntegrable _ _
    · exact (continuous_const.mul (continuous_finsetSum _ fun c _ =>
        continuous_finsetSum _ fun a _ => hGc r c a)).intervalIntegrable _ _
    have hp := pointwise_char r s S (fun n => b n * (n : ℂ) ^ (-((t : ℂ) * I)))
    refine le_of_eq_of_le ?_ (hp.trans_eq ?_)
    · refine congrArg (HMul.hMul _) (sum_congr rfl fun χ _ => sum_congr rfl fun ψ _ => ?_)
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (sum_congr rfl fun n _ => by ring)
    · refine congrArg (HMul.hMul _) (sum_congr rfl fun c _ => sum_congr rfl fun a _ => ?_)
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (sum_congr rfl fun n _ => by ring)
  -- Step 3: Gallagher
  have step3 : ∀ r c a, ∫ t in (-T)..T, G r c a t
      ≤ Real.pi ^ 2 * T ^ 2 * ∫ x : ℝ, H r c a x := fun r c a =>
    gallagher_apply h2 T hT0 (Sc c) (hSc0 c) (fun n => b n * e ((a : ℝ) * n / r))
  -- Step 4: large sieve inside the `x`-integral
  have step4 : ∀ c ∈ U, ∑ r ∈ Rs, ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
        ∫ x : ℝ, H r c a x
      ≤ (Lr / s + 1 + (R : ℝ) ^ 2) * (1 / (2 * T)) * ∑ n ∈ Sc c, ‖b n‖ ^ 2 := by
    intro c _
    have hHi : ∀ r a, Integrable (H r c a) := fun r a =>
      integrable_window (Sc c) _ _ (fun n => b n * e ((a : ℝ) * n / r))
    rw [mul_assoc, ← integral_window_mass (Sc c) (fun n : ℕ => -Real.log (n : ℝ) / (2 * Real.pi))
      (1 / (2 * T)) (by positivity) (fun n => ‖b n‖ ^ 2), ← integral_const_mul]
    have eswap : ∑ r ∈ Rs, ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
        ∫ x : ℝ, H r c a x
        = ∫ x : ℝ, ∑ r ∈ Rs, ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r), H r c a x := by
      rw [integral_finsetSum]
      · refine sum_congr rfl fun r _ => ?_
        rw [integral_finsetSum]
        exact fun a _ => hHi r a
      · exact fun r _ => integrable_finsetSum _ fun a _ => hHi r a
    rw [eswap]
    refine integral_mono (integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun a _ =>
      hHi r a) ((integrable_window_mass _ _ _ _).const_mul _) fun x => ?_
    -- pointwise large sieve
    set W := (Sc c).filter (fun n : ℕ => x < -Real.log (n : ℝ) / (2 * Real.pi) ∧
        -Real.log (n : ℝ) / (2 * Real.pi) ≤ x + 1 / (2 * T)) with hW
    show ∑ r ∈ Rs, ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
        ‖∑ n ∈ W, b n * e ((a : ℝ) * n / r)‖ ^ 2 ≤ (Lr / s + 1 + (R : ℝ) ^ 2) * ∑ n ∈ W, ‖b n‖ ^ 2
    rcases W.eq_empty_or_nonempty with hWe | hne
    · rw [hWe]; simp
    refine ls_prog h1 s R hs0 W (W.min' hne) Lr (fun n hn => ?_) b
    have hm := W.min'_mem hne
    have hnW := mem_filter.1 hn
    have hmW := mem_filter.1 hm
    have hnS := mem_filter.1 hnW.1
    have hmS := mem_filter.1 hmW.1
    refine ⟨W.min'_le n hn, ?_, ?_⟩
    · have : ((n : ℕ) : ZMod s) = ((W.min' hne : ℕ) : ZMod s) := by rw [hnS.2, hmS.2]
      exact (ZMod.natCast_eq_natCast_iff' n _ s).1 this
    · have hn1 := mem_Ioc.1 hnS.1
      have hm1 := mem_Ioc.1 hmS.1
      exact window_spread M n (W.min' hne) T x hT0 (by omega) hm1.2 (by omega) hnW.2.1 hmW.2.2
  -- Assembly
  have hfib : ∑ c ∈ U, ∑ n ∈ Sc c, ‖b n‖ ^ 2 ≤ ∑ n ∈ S, ‖b n‖ ^ 2 := by
    calc ∑ c ∈ U, ∑ n ∈ Sc c, ‖b n‖ ^ 2 ≤ ∑ c : ZMod s, ∑ n ∈ Sc c, ‖b n‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ = ∑ n ∈ S, ‖b n‖ ^ 2 := sum_fiberwise S (fun n => (n : ZMod s)) (fun n => ‖b n‖ ^ 2)
  have hphi : (s.totient : ℝ) ≤ s := by exact_mod_cast Nat.totient_le s
  have hLrT : T * Lr ≤ 2 * M * (Real.pi * Real.exp Real.pi) := by
    have := T_exp_bound T hT
    rw [hLr]
    have hM0 : (0 : ℝ) ≤ M := by positivity
    nlinarith
  have hB : 0 ≤ ∑ n ∈ S, ‖b n‖ ^ 2 := by positivity
  have hLr0 : 0 ≤ Lr := by
    rw [hLr]
    have : 1 ≤ Real.exp (Real.pi / T) := Real.one_le_exp (by positivity)
    have hM0 : (0 : ℝ) ≤ M := by positivity
    nlinarith
  calc _ ≤ ∑ r ∈ Rs, (s.totient : ℝ) * ∑ c ∈ U,
          ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r), ∫ t in (-T)..T, G r c a t :=
        sum_le_sum step12
    _ ≤ ∑ r ∈ Rs, (s.totient : ℝ) * ∑ c ∈ U,
          ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
            Real.pi ^ 2 * T ^ 2 * ∫ x : ℝ, H r c a x := by
        gcongr with r _ c _ a _
        exact step3 r c a
    _ = (s.totient : ℝ) * (Real.pi ^ 2 * T ^ 2) * ∑ c ∈ U, ∑ r ∈ Rs,
          ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r), ∫ x : ℝ, H r c a x := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun c _ => sum_congr rfl fun r _ => sum_congr rfl fun a _ => by ring
    _ ≤ (s.totient : ℝ) * (Real.pi ^ 2 * T ^ 2) * ∑ c ∈ U,
          (Lr / s + 1 + (R : ℝ) ^ 2) * (1 / (2 * T)) * ∑ n ∈ Sc c, ‖b n‖ ^ 2 := by
        gcongr with c hc
        exact step4 c hc
    _ = (s.totient : ℝ) * (Real.pi ^ 2 * T ^ 2) * ((Lr / s + 1 + (R : ℝ) ^ 2) * (1 / (2 * T))) *
          ∑ c ∈ U, ∑ n ∈ Sc c, ‖b n‖ ^ 2 := by rw [← mul_sum]; ring
    _ ≤ (s : ℝ) * (Real.pi ^ 2 * T ^ 2) * ((Lr / s + 1 + (R : ℝ) ^ 2) * (1 / (2 * T))) *
          ∑ n ∈ S, ‖b n‖ ^ 2 := by
        gcongr
    _ ≤ Real.pi ^ 2 * (Real.pi * Real.exp Real.pi + 1) * ((M : ℝ) + s * (R : ℝ) ^ 2 * T) *
          ∑ n ∈ S, ‖b n‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ hB
        have hs' : (0 : ℝ) < s := by exact_mod_cast hs0
        have e1 : (s : ℝ) * (Real.pi ^ 2 * T ^ 2) * ((Lr / s + 1 + (R : ℝ) ^ 2) * (1 / (2 * T)))
            = Real.pi ^ 2 / 2 * (T * Lr + s * T + s * (R : ℝ) ^ 2 * T) := by
          field_simp
        rw [e1]
        have hpi2 : 0 ≤ Real.pi ^ 2 := by positivity
        have hpe : 0 ≤ Real.pi * Real.exp Real.pi := by positivity
        have hsRT : 0 ≤ (s : ℝ) * (R : ℝ) ^ 2 * T := by positivity
        have hM0 : (0 : ℝ) ≤ M := by positivity
        -- the extra `+1` of the printed constant `N + δ⁻¹` is absorbed using `R ≥ 1`
        have hR2 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ R := by exact_mod_cast hR
          nlinarith
        have hsT : (s : ℝ) * T ≤ s * (R : ℝ) ^ 2 * T := by
          have : (0 : ℝ) ≤ s * T := by positivity
          nlinarith
        have : T * Lr + s * T + s * (R : ℝ) ^ 2 * T
            ≤ 2 * ((Real.pi * Real.exp Real.pi + 1) * ((M : ℝ) + s * (R : ℝ) ^ 2 * T)) := by
          nlinarith
        nlinarith

end DigitSums.H1.SH

#print axioms DigitSums.H1.SH.fixed_twist_ls
