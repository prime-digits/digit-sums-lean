import DigitSums.H4P.HL.E.R13_MinorParts
import DigitSums.H4P.HL.E.R13_MajorKernel

/-!
# R13.5a (seat r13): `KernelCover` — covering the Fejér kernel by arcs

Paper: `H4-final-v7.3.tex`, proof of `lem:parseval-sharp`, l.274 (`K ≤ min(1,(4L₀²‖qξ‖²)⁻¹)`) and
l.281 ("Covering each `I_a` by arcs of length `1/(qL₀)` (weighted by `(1+m)^{-2}`), each covered
by … arcs of length `1/H^k`").

We prove the named child `H4P.HL.E.R13.Minor.KernelCover` with `C₀ = 128`:
for `q, L ≥ 1`, `1 ≤ V ≤ qL`, measurable bounded `G ≥ 0` with `∫_{[t,t+1/V]} G ≤ M` for all `t`,
`∫₀¹ G(x) K_{q,L}(x-γ) dx ≤ 128 q M`.

Proof. Dyadic layers: `K(ξ) ≤ ∑_{m ≤ L} 4^{1-m} 1[‖qξ‖ ≤ 2^m/L]` (from `K ≤ 1` and
`K ≤ (4L²‖qξ‖²)⁻¹`). The layer `{x ∈ [0,1] : ‖q(x-γ)‖ ≤ s}` lies in `q + 3` intervals of length
`2s/q`, each covered by `⌈2sV/q⌉ ≤ 2^{m+1} + 1` arcs of length `1/V`. Summing,
`∑_m 4^{1-m}(q+3)(2^{m+1}+1) M ≤ 16 (q+3) M ∑_m 2^{-m} ≤ 128 q M`.
-/

open Finset MeasureTheory Filter

namespace H4P.HL.E.R13.KCover

open H4P.SpecHL H4P.HL H4P.HL.E.R13

/-! ### Integrals of a bounded nonnegative function over unions -/

section Cover

theorem subset_ae {s t : Set ℝ} (h : s ⊆ t) : s ≤ᵐ[volume] t :=
  Filter.Eventually.of_forall fun _ hx => h hx

variable (G : ℝ → ℝ) (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (CG : ℝ) (hGb : ∀ x, G x ≤ CG)
include hGm hG0 hGb

theorem integrableOn_of_bdd (s : Set ℝ) (hs : volume s ≠ ⊤) : IntegrableOn G s :=
  Measure.integrableOn_of_bounded (M := CG) hs hGm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hG0 x)]; exact hGb x)

theorem setIntegral_union_le (s t : Set ℝ) (hs : volume s ≠ ⊤) (ht : volume t ≠ ⊤) :
    ∫ x in s ∪ t, G x ≤ (∫ x in s, G x) + ∫ x in t, G x := by
  have hi : Integrable G (volume.restrict s + volume.restrict t) :=
    Integrable.add_measure (integrableOn_of_bdd G hGm hG0 CG hGb s hs)
      (integrableOn_of_bdd G hGm hG0 CG hGb t ht)
  calc ∫ x in s ∪ t, G x ≤ ∫ x, G x ∂(volume.restrict s + volume.restrict t) :=
        integral_mono_measure (Measure.restrict_union_le s t) (ae_of_all _ hG0) hi
    _ = _ := integral_add_measure (integrableOn_of_bdd G hGm hG0 CG hGb s hs)
        (integrableOn_of_bdd G hGm hG0 CG hGb t ht)

theorem setIntegral_biUnion_le {ι : Type*} (J : Finset ι) (t : ι → Set ℝ)
    (ht : ∀ j, volume (t j) ≠ ⊤) :
    ∫ x in ⋃ j ∈ J, t j, G x ≤ ∑ j ∈ J, ∫ x in t j, G x := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.set_biUnion_insert, sum_insert hj]
    have hU : volume (⋃ i ∈ J, t i) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_biUnion_finset_le J t)
      exact (ENNReal.sum_lt_top.2 fun i _ => (ht i).lt_top).ne
    exact (setIntegral_union_le G hGm hG0 CG hGb _ _ (ht j) hU).trans (by linarith)

theorem setIntegral_le_of_subset_biUnion {ι : Type*} (J : Finset ι) (t : ι → Set ℝ)
    (ht : ∀ j, volume (t j) ≠ ⊤) (s : Set ℝ) (hs : s ⊆ ⋃ j ∈ J, t j) :
    ∫ x in s, G x ≤ ∑ j ∈ J, ∫ x in t j, G x := by
  have hU : volume (⋃ i ∈ J, t i) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_biUnion_finset_le J t)
    exact (ENNReal.sum_lt_top.2 fun i _ => (ht i).lt_top).ne
  exact (setIntegral_mono_set (integrableOn_of_bdd G hGm hG0 CG hGb _ hU)
    (ae_of_all _ hG0) (subset_ae hs)).trans (setIntegral_biUnion_le G hGm hG0 CG hGb J t ht)

/-- `∫_{[a, a + n/V]} G ≤ n M`. -/
theorem integral_Icc_nat_le (V : ℝ) (hV : 0 < V) (M : ℝ)
    (hM : ∀ t : ℝ, ∫ x in Set.Icc t (t + 1 / V), G x ≤ M) (n : ℕ) (a : ℝ) :
    ∫ x in Set.Icc a (a + n / V), G x ≤ n * M := by
  have hM0 : 0 ≤ M := (setIntegral_nonneg measurableSet_Icc fun x _ => hG0 x).trans (hM 0)
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_div, add_zero, zero_mul, Set.Icc_self]
    rw [setIntegral_measure_zero _ (by simp)]
  | succ n ih =>
    have hsub : Set.Icc a (a + ((n + 1 : ℕ) : ℝ) / V) ⊆
        Set.Icc a (a + n / V) ∪ Set.Icc (a + n / V) (a + n / V + 1 / V) := by
      intro x hx
      rw [Set.mem_Icc] at hx
      by_cases h : x ≤ a + n / V
      · exact Or.inl ⟨hx.1, h⟩
      · refine Or.inr ⟨by linarith, ?_⟩
        have : a + ((n + 1 : ℕ) : ℝ) / V = a + n / V + 1 / V := by push_cast; ring
        linarith [hx.2]
    have h1 := setIntegral_mono_set (μ := volume)
      (integrableOn_of_bdd G hGm hG0 CG hGb _ (measure_union_lt_top measure_Icc_lt_top
        measure_Icc_lt_top).ne) (ae_of_all _ hG0) (subset_ae hsub)
    have h2 := setIntegral_union_le G hGm hG0 CG hGb (Set.Icc a (a + n / V))
      (Set.Icc (a + n / V) (a + n / V + 1 / V)) measure_Icc_lt_top.ne measure_Icc_lt_top.ne
    have h3 := hM (a + n / V)
    push_cast at h1 ⊢
    linarith

/-- `∫_{[a, a + ℓ]} G ≤ (ℓ V + 1) M` for `ℓ ≥ 0`. -/
theorem integral_Icc_le (V : ℝ) (hV : 0 < V) (M : ℝ)
    (hM : ∀ t : ℝ, ∫ x in Set.Icc t (t + 1 / V), G x ≤ M) (a ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∫ x in Set.Icc a (a + ℓ), G x ≤ (ℓ * V + 1) * M := by
  have hM0 : 0 ≤ M := (setIntegral_nonneg measurableSet_Icc fun x _ => hG0 x).trans (hM 0)
  set n := ⌈ℓ * V⌉₊
  have hn : ℓ ≤ n / V := by
    rw [le_div_iff₀ hV]; exact Nat.le_ceil _
  have hn1 : (n : ℝ) ≤ ℓ * V + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  calc ∫ x in Set.Icc a (a + ℓ), G x ≤ ∫ x in Set.Icc a (a + n / V), G x :=
        setIntegral_mono_set (integrableOn_of_bdd G hGm hG0 CG hGb _ measure_Icc_lt_top.ne)
          (ae_of_all _ hG0) (subset_ae (Set.Icc_subset_Icc le_rfl (by linarith)))
    _ ≤ n * M := integral_Icc_nat_le G hGm hG0 CG hGb V hV M hM n a
    _ ≤ (ℓ * V + 1) * M := mul_le_mul_of_nonneg_right hn1 hM0

end Cover

/-! ### The layers `{x : ‖q(x - γ)‖ ≤ s}` -/

/-- **One layer**: `∫_{(0,1]} G 1[‖q(x-γ)‖ ≤ s] ≤ (q+3)(2sV/q + 1) M`. -/
theorem layer_le (G : ℝ → ℝ) (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (CG : ℝ)
    (hGb : ∀ x, G x ≤ CG) (q : ℕ) (hq : 1 ≤ q) (V : ℝ) (hV : 0 < V) (M : ℝ)
    (hM : ∀ t : ℝ, ∫ x in Set.Icc t (t + 1 / V), G x ≤ M) (γ s : ℝ) (hs : 0 ≤ s) :
    ∫ x in Set.Ioc (0 : ℝ) 1, {x | distZ ((q : ℝ) * (x - γ)) ≤ s}.indicator G x ≤
      ((q : ℝ) + 3) * ((2 * s / q) * V + 1) * M := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hmeas : MeasurableSet {x : ℝ | distZ ((q : ℝ) * (x - γ)) ≤ s} :=
    measurableSet_le (measurable_distZ.comp (measurable_const.mul (measurable_id.sub_const γ)))
      measurable_const
  rw [setIntegral_indicator hmeas]
  set j₀ : ℤ := ⌊-((q : ℝ) * γ)⌋
  set J : Finset ℤ := Finset.Icc j₀ (j₀ + q + 2)
  set t : ℤ → Set ℝ := fun j => Set.Icc (γ + ((j : ℝ) - s) / q) (γ + ((j : ℝ) - s) / q + 2 * s / q)
  have hcover : Set.Ioc (0 : ℝ) 1 ∩ {x | distZ ((q : ℝ) * (x - γ)) ≤ s} ⊆ ⋃ j ∈ J, t j := by
    rintro x ⟨hx, hd⟩
    rw [Set.mem_Ioc] at hx
    simp only [Set.mem_setOf_eq] at hd
    set y := (q : ℝ) * (x - γ)
    have hy1 : -((q : ℝ) * γ) ≤ y := by
      have : 0 ≤ (q : ℝ) * x := mul_nonneg hq0.le hx.1.le
      simp only [y]; nlinarith
    have hy2 : y ≤ (q : ℝ) - (q : ℝ) * γ := by
      simp only [y]; nlinarith
    have hr : |y - round y| ≤ s := hd
    have hfl := Int.floor_le (y + 1 / 2)
    have hfl2 := Int.lt_floor_add_one (y + 1 / 2)
    have hj₀ := Int.floor_le (-((q : ℝ) * γ))
    have hj₀' := Int.lt_floor_add_one (-((q : ℝ) * γ))
    have hround : round y = ⌊y + 1 / 2⌋ := round_eq y
    rw [Set.mem_iUnion₂]
    refine ⟨round y, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      constructor
      · have : ((j₀ - 1 : ℤ) : ℝ) < ((round y : ℤ) : ℝ) := by
          rw [hround]; push_cast; linarith
        have := (Int.cast_lt (R := ℝ)).1 this
        omega
      · have : ((round y : ℤ) : ℝ) < ((j₀ + q + 3 : ℤ) : ℝ) := by
          rw [hround]; push_cast; linarith
        have := (Int.cast_lt (R := ℝ)).1 this
        omega
    · rw [abs_le] at hr
      have hx' : x = γ + y / q := by simp only [y]; field_simp; ring
      simp only [t, Set.mem_Icc]
      constructor
      · rw [hx']
        have : ((round y : ℝ) - s) / q ≤ y / q :=
          div_le_div_of_nonneg_right (by linarith [hr.1]) hq0.le
        linarith
      · rw [hx']
        have : y / q ≤ ((round y : ℝ) - s) / q + 2 * s / q := by
          rw [← add_div, div_le_div_iff_of_pos_right hq0]; linarith [hr.2]
        linarith
  have hbd : ∀ j ∈ J, ∫ x in t j, G x ≤ ((2 * s / q) * V + 1) * M := fun j _ =>
    integral_Icc_le G hGm hG0 CG hGb V hV M hM _ _ (by positivity)
  have hJ : (J.card : ℝ) = (q : ℝ) + 3 := by
    simp only [J, Int.card_Icc]
    have : (j₀ + q + 2 + 1 - j₀).toNat = q + 3 := by omega
    rw [this]; push_cast; ring
  calc ∫ x in Set.Ioc (0 : ℝ) 1 ∩ {x | distZ ((q : ℝ) * (x - γ)) ≤ s}, G x
      ≤ ∑ j ∈ J, ∫ x in t j, G x :=
        setIntegral_le_of_subset_biUnion G hGm hG0 CG hGb J t
          (fun j => measure_Icc_lt_top.ne) _ hcover
    _ ≤ ∑ j ∈ J, ((2 * s / q) * V + 1) * M := sum_le_sum hbd
    _ = ((q : ℝ) + 3) * ((2 * s / q) * V + 1) * M := by
        rw [sum_const, nsmul_eq_mul, hJ]; ring

/-! ### The kernel as a sum of layers -/

/-- **Dyadic layers of the kernel**: `K_{q,L}(ξ) ≤ ∑_{m ≤ L} 4/4^m · 1[‖qξ‖ ≤ 2^m/L]`. -/
theorem Kq_le_layers (q L : ℕ) (hL : 1 ≤ L) (ξ : ℝ) :
    Kq q L ξ ≤ ∑ m ∈ range (L + 1),
      (4 / (4 : ℝ) ^ m) * (if distZ ((q : ℝ) * ξ) ≤ (2 : ℝ) ^ m / L then 1 else 0) := by
  classical
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set δ := distZ ((q : ℝ) * ξ) with hδ
  have hterm0 : ∀ m ∈ range (L + 1), 0 ≤
      (4 / (4 : ℝ) ^ m) * (if δ ≤ (2 : ℝ) ^ m / L then 1 else 0) := fun m _ => by
    split_ifs <;> positivity
  by_cases h0 : δ ≤ 1 / L
  · have h1 := single_le_sum hterm0 (mem_range.2 (Nat.succ_pos L))
    simp only [pow_zero, div_one] at h1
    rw [if_pos (by simpa using h0), mul_one] at h1
    have := Kq_le_one q L ξ
    linarith
  push_neg at h0
  have hδ0 : 0 < δ := lt_of_le_of_lt (by positivity) h0
  have hex : ∃ m : ℕ, δ ≤ (2 : ℝ) ^ m / L := by
    refine ⟨L, ?_⟩
    have h2 : (L : ℝ) ≤ 2 ^ L := by exact_mod_cast (Nat.lt_two_pow_self).le
    rw [le_div_iff₀ hL0]
    have hh : δ ≤ 1 / 2 := abs_sub_round _
    nlinarith
  set m := Nat.find hex with hm
  have hmspec : δ ≤ (2 : ℝ) ^ m / L := Nat.find_spec hex
  have hmL : m ≤ L := Nat.find_min' hex (by
    have h2 : (L : ℝ) ≤ 2 ^ L := by exact_mod_cast (Nat.lt_two_pow_self).le
    rw [le_div_iff₀ hL0]
    have hh : δ ≤ 1 / 2 := abs_sub_round _
    nlinarith)
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, pow_zero] at hmspec
    linarith
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hlt : (2 : ℝ) ^ m' / L < δ := by
    have := Nat.find_min hex (show m' < m by omega)
    push_neg at this
    exact this
  have hK := R13Major.Kq_le_of_distZ q L hL ξ hδ0
  rw [← hδ] at hK
  have hLδ : (2 : ℝ) ^ m' < L * δ := by
    rw [div_lt_iff₀ hL0] at hlt; linarith
  have hsq : ((2 : ℝ) ^ m') ^ 2 < (L * δ) ^ 2 := pow_lt_pow_left₀ hLδ (by positivity) two_ne_zero
  have h4 : (4 : ℝ) ^ m = 4 * ((2 : ℝ) ^ m') ^ 2 := by
    rw [hm', ← pow_mul, pow_succ, mul_comm (4:ℝ)]
    congr 1
    rw [show m' * 2 = 2 * m' by ring, pow_mul]; norm_num
  have hKm : Kq q L ξ ≤ 4 / (4 : ℝ) ^ m := by
    refine hK.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 4 * ((2 : ℝ) ^ m') ^ 2 ≤ 4 * (L * δ) ^ 2 := by linarith
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 4) m]
  have h1 := single_le_sum hterm0 (mem_range.2 (Nat.lt_succ_of_le hmL))
  rw [if_pos hmspec, mul_one] at h1
  linarith

/-- **R13.5a: `KernelCover` (PROVED here), with `C₀ = 128`.** -/
theorem kernelCover : Minor.KernelCover := by
  refine ⟨128, by norm_num, ?_⟩
  intro q L hq hL V hV1 hVqL G hGm hG0 CG hGb M hM γ
  have hV0 : 0 < V := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hM0 : 0 ≤ M := (setIntegral_nonneg measurableSet_Icc fun x _ => hG0 x).trans (hM 0)
  have hCG : 0 ≤ CG := (hG0 0).trans (hGb 0)
  set A : ℕ → Set ℝ := fun m => {x | distZ ((q : ℝ) * (x - γ)) ≤ (2 : ℝ) ^ m / L} with hA
  have hAm : ∀ m, MeasurableSet (A m) := fun m =>
    measurableSet_le (measurable_distZ.comp (measurable_const.mul (measurable_id.sub_const γ)))
      measurable_const
  have hpt : ∀ x, G x * Kq q L (x - γ) ≤
      ∑ m ∈ range (L + 1), (4 / (4 : ℝ) ^ m) * (A m).indicator G x := by
    intro x
    have hK := Kq_le_layers q L hL (x - γ)
    calc G x * Kq q L (x - γ)
        ≤ G x * ∑ m ∈ range (L + 1), (4 / (4 : ℝ) ^ m) *
            (if distZ ((q : ℝ) * (x - γ)) ≤ (2 : ℝ) ^ m / L then 1 else 0) :=
          mul_le_mul_of_nonneg_left hK (hG0 x)
      _ = _ := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ => ?_
          simp only [Set.indicator_apply, hA, Set.mem_setOf_eq]
          split_ifs <;> ring
  have hfin : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hKc := continuous_Kq q L
  have hint1 : IntegrableOn (fun x => G x * Kq q L (x - γ)) (Set.Ioc (0 : ℝ) 1) := by
    refine Measure.integrableOn_of_bounded (M := CG * 1) hfin
      (hGm.mul (hKc.measurable.comp (measurable_id.sub_const γ))).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG0 x) (Kq_nonneg _ _ _))]
    exact mul_le_mul (hGb x) (Kq_le_one _ _ _) (Kq_nonneg _ _ _) hCG
  have hintm : ∀ m, IntegrableOn (fun x => (4 / (4 : ℝ) ^ m) * (A m).indicator G x)
      (Set.Ioc (0 : ℝ) 1) := by
    intro m
    refine Integrable.const_mul ?_ _
    exact (integrableOn_of_bdd G hGm hG0 CG hGb _ hfin).indicator (hAm m)
  have hint2 : IntegrableOn (fun x => ∑ m ∈ range (L + 1), (4 / (4 : ℝ) ^ m) * (A m).indicator G x)
      (Set.Ioc (0 : ℝ) 1) := integrable_finsetSum _ fun m _ => hintm m
  have hlay : ∀ m ∈ range (L + 1), ∫ x in Set.Ioc (0 : ℝ) 1, (4 / (4 : ℝ) ^ m) * (A m).indicator G x
      ≤ 16 * ((q : ℝ) + 3) * M * (1 / 2) ^ m := by
    intro m _
    rw [integral_const_mul]
    have h1 := layer_le G hGm hG0 CG hGb q hq V hV0 M hM γ ((2 : ℝ) ^ m / L) (by positivity)
    have h2 : (2 * ((2 : ℝ) ^ m / L) / q) * V + 1 ≤ 4 * 2 ^ m := by
      have : (2 * ((2 : ℝ) ^ m / L) / q) * V ≤ 2 * 2 ^ m := by
        rw [show (2 * ((2 : ℝ) ^ m / L) / q) * V = 2 * 2 ^ m * (V / (q * L)) by
          field_simp]
        have : V / (q * L) ≤ 1 := by rw [div_le_one (by positivity)]; exact hVqL
        nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) m]
      have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      linarith
    have h3 : ((q : ℝ) + 3) * ((2 * ((2 : ℝ) ^ m / L) / q) * V + 1) * M ≤
        ((q : ℝ) + 3) * (4 * 2 ^ m) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) hM0
    have h4 : (4 / (4 : ℝ) ^ m) * (((q : ℝ) + 3) * (4 * 2 ^ m) * M) =
        16 * ((q : ℝ) + 3) * M * (1 / 2) ^ m := by
      have : (4 : ℝ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
      rw [this, one_div_pow]
      field_simp
      ring
    calc (4 / (4 : ℝ) ^ m) * ∫ x in Set.Ioc (0 : ℝ) 1, (A m).indicator G x
        ≤ (4 / (4 : ℝ) ^ m) * (((q : ℝ) + 3) * (4 * 2 ^ m) * M) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
      _ = _ := h4
  calc ∫ x in (0 : ℝ)..1, G x * Kq q L (x - γ)
      = ∫ x in Set.Ioc (0 : ℝ) 1, G x * Kq q L (x - γ) :=
        intervalIntegral.integral_of_le zero_le_one
    _ ≤ ∫ x in Set.Ioc (0 : ℝ) 1, ∑ m ∈ range (L + 1), (4 / (4 : ℝ) ^ m) * (A m).indicator G x :=
        setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun x _ => hpt x
    _ = ∑ m ∈ range (L + 1), ∫ x in Set.Ioc (0 : ℝ) 1, (4 / (4 : ℝ) ^ m) * (A m).indicator G x :=
        integral_finsetSum _ fun m _ => hintm m
    _ ≤ ∑ m ∈ range (L + 1), 16 * ((q : ℝ) + 3) * M * (1 / 2) ^ m := sum_le_sum hlay
    _ = 16 * ((q : ℝ) + 3) * M * ∑ m ∈ range (L + 1), (1 / 2 : ℝ) ^ m := by rw [mul_sum]
    _ ≤ 16 * ((q : ℝ) + 3) * M * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ ≤ 128 * q * M := by
        have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
        have : (q : ℝ) + 3 ≤ 4 * q := by linarith
        nlinarith

end H4P.HL.E.R13.KCover
