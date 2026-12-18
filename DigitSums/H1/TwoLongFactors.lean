import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.TwoFactorMean
import DigitSums.H1.FreeFactor
import DigitSums.H1.Step4Bound

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace TwoLongFactorsAux

lemma dnint_neg (x : ℝ) : Spec.dnint (-x) = Spec.dnint x := by
  unfold Spec.dnint
  apply le_antisymm
  · have h := round_le (-x) (-(round x))
    refine h.trans (le_of_eq ?_)
    push_cast
    rw [show -x - -(round x : ℝ) = -(x - round x) by ring, abs_neg]
  · have h := round_le x (-(round (-x)))
    refine h.trans (le_of_eq ?_)
    push_cast
    rw [show x - -(round (-x) : ℝ) = -(-x - round (-x)) by ring, abs_neg]

lemma sawMin_neg (J x : ℝ) : sawMin J (-x) = sawMin J x := by
  unfold sawMin; rw [dnint_neg]

lemma sawMin_le_one (J x : ℝ) : sawMin J x ≤ 1 := by
  unfold sawMin; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma e_conj (y : ℝ) : (starRingEnd ℂ) (Spec.e y) = Spec.e (-y) := by
  unfold Spec.e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

lemma dy_eq_dyadic (V : ℝ) (hV : 0 ≤ V) : Spec.dy V = Spec.dyadic V := by
  ext x
  unfold Spec.dy Spec.dyadic
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.floor_lt hV]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩

lemma card_dy_le (V : ℝ) (hV : 1 ≤ V) : ((Spec.dy V).card : ℝ) ≤ 2 * V := by
  rw [dy_eq_dyadic V (by linarith)]
  exact TwoFactorMeanAux.card_dyadic_le V hV

/-- Injective comparison of sums. -/
lemma sum_le_of_inj {s t : Finset ℕ} (i : ℕ → ℕ) (f G : ℕ → ℝ) (hG : ∀ y ∈ t, 0 ≤ G y)
    (hi : ∀ x ∈ s, i x ∈ t) (hinj : Set.InjOn i s) (hf : ∀ x ∈ s, f x ≤ G (i x)) :
    ∑ x ∈ s, f x ≤ ∑ y ∈ t, G y := by
  classical
  calc ∑ x ∈ s, f x ≤ ∑ x ∈ s, G (i x) := Finset.sum_le_sum hf
    _ = ∑ y ∈ s.image i, G y := (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ t, G y := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          exact hi x hx
        · intro y hy _; exact hG y hy

/-- The row bound: for fixed `u`, the `u'` with `u' ≡ u (q)` differ from `u` by `q h`,
`1 ≤ |h| ≤ U/Q`. -/
lemma row (D : Finset ℕ) (U Q ξ : ℝ) (hQ : 0 < Q) (q : ℕ) (hq : Q < q)
    (hD : ∀ u ∈ D, U < u ∧ (u : ℝ) ≤ 2 * U) (u : ℕ) (hu : u ∈ D) (g : ℝ → ℝ)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (hgev : ∀ x, g (-x) = g x) :
    ∑ u' ∈ D, (if u ≡ u' [MOD q] then g ((q : ℝ) * ξ * ((u : ℝ) - u')) else 0)
      ≤ 1 + 2 * ∑ h ∈ Finset.Icc 1 ⌊U / Q⌋₊, g ((q : ℝ) ^ 2 * h * ξ) := by
  classical
  set F : ℕ → ℝ := fun u' => if u ≡ u' [MOD q] then g ((q : ℝ) * ξ * ((u : ℝ) - u')) else 0
    with hF
  have hF0 : ∀ x, 0 ≤ F x := by
    intro x; simp only [hF]; split_ifs
    · exact hg0 _
    · exact le_rfl
  set H := ⌊U / Q⌋₊ with hH
  set G : ℕ → ℝ := fun h => g ((q : ℝ) ^ 2 * h * ξ) with hG
  have hG0 : ∀ y ∈ Finset.Icc 1 H, 0 ≤ G y := fun y _ => hg0 _
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := lt_trans hQ hq
    exact_mod_cast this
  have huR := hD u hu
  -- bound for k with q k = difference
  have hkH : ∀ x ∈ D, ∀ k : ℕ, (q : ℝ) * k < U → k ≤ H := by
    intro x _ k hk
    rw [hH]
    apply Nat.le_floor
    rw [le_div_iff₀ hQ]
    have : (k : ℝ) * Q ≤ k * q := mul_le_mul_of_nonneg_left hq.le (Nat.cast_nonneg _)
    nlinarith
  -- piece 1: u' < u
  have p1 : ∑ x ∈ D.filter (fun x => x < u), F x ≤ ∑ h ∈ Finset.Icc 1 H, G h := by
    rw [hF, ← Finset.sum_filter, Finset.filter_filter]
    apply sum_le_of_inj (fun x => (u - x) / q) _ G hG0
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxD, hxu, hmod⟩ := hx
      have hd : q ∣ u - x := (Nat.modEq_iff_dvd' hxu.le).1 hmod.symm
      obtain ⟨k, hk⟩ := hd
      have hk' : (u - x) / q = k := by rw [hk, Nat.mul_div_cancel_left _ hq0]
      simp only [hk']
      rw [Finset.mem_Icc]
      have hxR := hD x hxD
      refine ⟨?_, hkH x hxD k ?_⟩
      · rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0] at hk; omega
        · exact h0
      · have : ((u - x : ℕ) : ℝ) = (q : ℝ) * k := by rw [hk]; push_cast; ring
        rw [Nat.cast_sub hxu.le] at this
        linarith [huR.2, hxR.1]
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy hxy
      have hdx : q ∣ u - x := (Nat.modEq_iff_dvd' hx.2.1.le).1 hx.2.2.symm
      have hdy : q ∣ u - y := (Nat.modEq_iff_dvd' hy.2.1.le).1 hy.2.2.symm
      have e1 := Nat.div_mul_cancel hdx
      have e2 := Nat.div_mul_cancel hdy
      rw [hxy] at e1
      omega
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨_, hxu, hmod⟩ := hx
      have hd : q ∣ u - x := (Nat.modEq_iff_dvd' hxu.le).1 hmod.symm
      obtain ⟨k, hk⟩ := hd
      have hk' : (u - x) / q = k := by rw [hk, Nat.mul_div_cancel_left _ hq0]
      simp only [hk', hG]
      have : ((u - x : ℕ) : ℝ) = (q : ℝ) * k := by rw [hk]; push_cast; ring
      rw [Nat.cast_sub hxu.le] at this
      rw [this]
      exact le_of_eq (congrArg g (by ring))
  -- piece 3: u' > u
  have p3 : ∑ x ∈ D.filter (fun x => u < x), F x ≤ ∑ h ∈ Finset.Icc 1 H, G h := by
    rw [hF, ← Finset.sum_filter, Finset.filter_filter]
    apply sum_le_of_inj (fun x => (x - u) / q) _ G hG0
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxD, hxu, hmod⟩ := hx
      have hd : q ∣ x - u := (Nat.modEq_iff_dvd' hxu.le).1 hmod
      obtain ⟨k, hk⟩ := hd
      have hk' : (x - u) / q = k := by rw [hk, Nat.mul_div_cancel_left _ hq0]
      simp only [hk']
      rw [Finset.mem_Icc]
      have hxR := hD x hxD
      refine ⟨?_, hkH x hxD k ?_⟩
      · rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0] at hk; omega
        · exact h0
      · have : ((x - u : ℕ) : ℝ) = (q : ℝ) * k := by rw [hk]; push_cast; ring
        rw [Nat.cast_sub hxu.le] at this
        linarith [huR.1, hxR.2]
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy hxy
      have hdx : q ∣ x - u := (Nat.modEq_iff_dvd' hx.2.1.le).1 hx.2.2
      have hdy : q ∣ y - u := (Nat.modEq_iff_dvd' hy.2.1.le).1 hy.2.2
      have e1 := Nat.div_mul_cancel hdx
      have e2 := Nat.div_mul_cancel hdy
      rw [hxy] at e1
      omega
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨_, hxu, hmod⟩ := hx
      have hd : q ∣ x - u := (Nat.modEq_iff_dvd' hxu.le).1 hmod
      obtain ⟨k, hk⟩ := hd
      have hk' : (x - u) / q = k := by rw [hk, Nat.mul_div_cancel_left _ hq0]
      simp only [hk', hG]
      have : ((x - u : ℕ) : ℝ) = (q : ℝ) * k := by rw [hk]; push_cast; ring
      rw [Nat.cast_sub hxu.le] at this
      rw [← hgev]
      rw [show (u : ℝ) - x = -((q : ℝ) * k) by linarith]
      exact le_of_eq (congrArg g (by ring))
  -- piece 2: u' = u
  have p2 : ∑ x ∈ (D.filter (fun x => ¬ x < u)).filter (fun x => ¬ u < x), F x ≤ 1 := by
    have hcard : ((D.filter (fun x => ¬ x < u)).filter (fun x => ¬ u < x)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      simp only [Finset.mem_filter] at hx hy
      omega
    have hF1 : ∀ x, F x ≤ 1 := by
      intro x; simp only [hF]; split_ifs
      · exact hg1 _
      · exact zero_le_one
    calc _ ≤ ((D.filter (fun x => ¬ x < u)).filter (fun x => ¬ u < x)).card • (1 : ℝ) :=
          Finset.sum_le_card_nsmul _ _ _ (fun x _ => hF1 x)
      _ ≤ 1 := by rw [nsmul_eq_mul, mul_one]; exact_mod_cast hcard
  have split1 := Finset.sum_filter_add_sum_filter_not D (fun x => x < u) F
  have split2 := Finset.sum_filter_add_sum_filter_not (D.filter (fun x => ¬ x < u))
    (fun x => ¬ u < x) F
  have hsub : ∑ x ∈ (D.filter (fun x => ¬ x < u)).filter (fun x => ¬ ¬ u < x), F x
      ≤ ∑ x ∈ D.filter (fun x => u < x), F x := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1.1, by omega⟩
    · intro x _ _; exact hF0 x
  show ∑ u' ∈ D, F u' ≤ 1 + 2 * ∑ h ∈ Finset.Icc 1 H, G h
  linarith

/-- Cauchy–Schwarz in `v` and expansion of the square. -/
lemma expand (Du Dv : Finset ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] (α β : ℕ → ℂ)
    (φ : ℕ → ℕ → ℂ) (hα : ∀ u, ‖α u‖ ≤ 1) (hβ : ∀ v, ‖β v‖ ≤ 1) :
    ‖∑ u ∈ Du, ∑ v ∈ Dv, if P u v then α u * β v * φ u v else 0‖ ^ 2 ≤
      (Dv.card : ℝ) * ∑ u ∈ Du, ∑ u' ∈ Du,
        ‖∑ v ∈ Dv, if P u v ∧ P u' v then φ u v * (starRingEnd ℂ) (φ u' v) else 0‖ := by
  set w : ℕ → ℂ := fun v => ∑ u ∈ Du, if P u v then α u * φ u v else 0 with hw
  set T : ℕ → ℕ → ℂ := fun u u' =>
    ∑ v ∈ Dv, if P u v ∧ P u' v then φ u v * (starRingEnd ℂ) (φ u' v) else 0 with hT
  have h1 : (∑ u ∈ Du, ∑ v ∈ Dv, if P u v then α u * β v * φ u v else 0)
      = ∑ v ∈ Dv, β v * w v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [hw, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    split_ifs
    · ring
    · simp
  have h2 : ‖∑ v ∈ Dv, β v * w v‖ ≤ ∑ v ∈ Dv, ‖w v‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun v _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hβ v)
  have h3 : (∑ v ∈ Dv, ‖w v‖) ^ 2 ≤ (Dv.card : ℝ) * ∑ v ∈ Dv, ‖w v‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hc : (((∑ v ∈ Dv, ‖w v‖ ^ 2 : ℝ)) : ℂ)
      = ∑ u ∈ Du, ∑ u' ∈ Du, α u * (starRingEnd ℂ) (α u') * T u u' := by
    calc (((∑ v ∈ Dv, ‖w v‖ ^ 2 : ℝ)) : ℂ) = ∑ v ∈ Dv, w v * (starRingEnd ℂ) (w v) := by
          push_cast
          exact Finset.sum_congr rfl (fun v _ => (Complex.mul_conj' _).symm)
      _ = ∑ v ∈ Dv, ∑ u ∈ Du, ∑ u' ∈ Du, (if P u v ∧ P u' v then
            α u * (starRingEnd ℂ) (α u') * (φ u v * (starRingEnd ℂ) (φ u' v)) else 0) := by
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [hw, map_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun u' _ => ?_))
          by_cases hu : P u v <;> by_cases hu' : P u' v <;> simp [hu, hu', map_mul] <;> ring
      _ = ∑ u ∈ Du, ∑ u' ∈ Du, ∑ v ∈ Dv, (if P u v ∧ P u' v then
            α u * (starRingEnd ℂ) (α u') * (φ u v * (starRingEnd ℂ) (φ u' v)) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun u' _ => ?_))
          rw [hT, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          split_ifs <;> simp
  have h4 : ∑ v ∈ Dv, ‖w v‖ ^ 2 ≤ ∑ u ∈ Du, ∑ u' ∈ Du, ‖T u u'‖ := by
    have hnn : 0 ≤ ∑ v ∈ Dv, ‖w v‖ ^ 2 := Finset.sum_nonneg (fun v _ => by positivity)
    have : ∑ v ∈ Dv, ‖w v‖ ^ 2 = ‖(((∑ v ∈ Dv, ‖w v‖ ^ 2 : ℝ)) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [this, hc]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun u _ => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun u' _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have h1 := hα u
    have h2 := hα u'
    have h3 := norm_nonneg (T u u')
    have h4 := norm_nonneg (α u)
    have h5 := norm_nonneg (α u')
    nlinarith [mul_le_mul h1 h2 h5 zero_le_one]
  rw [h1]
  calc ‖∑ v ∈ Dv, β v * w v‖ ^ 2 ≤ (∑ v ∈ Dv, ‖w v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ ≤ (Dv.card : ℝ) * ∑ v ∈ Dv, ‖w v‖ ^ 2 := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)

/-- The pair sum over `v`: zero unless `u ≡ u' (q)`, and then a geometric sum in one class. -/
lemma pair (V Q ξ L R : ℝ) (q a u u' : ℕ) (hQ : 0 < Q) (hQq : Q < q) (hVQ : Q ≤ V)
    (ha : Nat.Coprime a q) (hu : 0 < u) (hu' : 0 < u') :
    ‖∑ v ∈ Spec.dy V,
        (if (L ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R ∧ u * v ≡ a [MOD q]) ∧
            (L ≤ ((u' * v : ℕ) : ℝ) ∧ ((u' * v : ℕ) : ℝ) ≤ R ∧ u' * v ≡ a [MOD q])
          then Spec.e (ξ * ((u * v : ℕ) : ℝ)) * (starRingEnd ℂ) (Spec.e (ξ * ((u' * v : ℕ) : ℝ)))
          else 0)‖
      ≤ if u ≡ u' [MOD q] then (2 * (V / Q)) * sawMin (V / Q) ((q : ℝ) * ξ * ((u : ℝ) - u'))
        else 0 := by
  have hur : (0 : ℝ) < u := by exact_mod_cast hu
  have hur' : (0 : ℝ) < u' := by exact_mod_cast hu'
  split_ifs with huu
  · set L' := max L (u * L / u') with hL'
    set R' := min R (u * R / u') with hR'
    set x := ξ * ((u : ℝ) - u') / u with hx
    have hcongr : ∀ v ∈ Spec.dy V,
        (if (L ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R ∧ u * v ≡ a [MOD q]) ∧
            (L ≤ ((u' * v : ℕ) : ℝ) ∧ ((u' * v : ℕ) : ℝ) ≤ R ∧ u' * v ≡ a [MOD q])
          then Spec.e (ξ * ((u * v : ℕ) : ℝ)) * (starRingEnd ℂ) (Spec.e (ξ * ((u' * v : ℕ) : ℝ)))
          else 0)
        = (if L' ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R' ∧ u * v ≡ a [MOD q]
          then Spec.e (x * ((u * v : ℕ) : ℝ)) else 0) := by
      intro v _
      have hiff : ((L ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R ∧ u * v ≡ a [MOD q]) ∧
            (L ≤ ((u' * v : ℕ) : ℝ) ∧ ((u' * v : ℕ) : ℝ) ≤ R ∧ u' * v ≡ a [MOD q])) ↔
          (L' ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R' ∧ u * v ≡ a [MOD q]) := by
        have hm : u' * v ≡ u * v [MOD q] := (Nat.ModEq.mul_right v huu).symm
        simp only [Nat.cast_mul]
        rw [hL', hR', max_le_iff, le_min_iff, div_le_iff₀ hur', le_div_iff₀ hur']
        constructor
        · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, h5, _⟩⟩
          refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩, h3⟩
          · nlinarith [mul_le_mul_of_nonneg_left h4 hur.le]
          · nlinarith [mul_le_mul_of_nonneg_left h5 hur.le]
        · rintro ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, h3⟩
          refine ⟨⟨h1, h2, h3⟩, ⟨?_, ?_, hm.trans h3⟩⟩
          · have : (u : ℝ) * L ≤ u * (u' * v) := by nlinarith
            exact le_of_mul_le_mul_left this hur
          · have : (u : ℝ) * (u' * v) ≤ u * R := by nlinarith
            exact le_of_mul_le_mul_left this hur
      have hph : Spec.e (ξ * ((u * v : ℕ) : ℝ)) * (starRingEnd ℂ) (Spec.e (ξ * ((u' * v : ℕ) : ℝ)))
          = Spec.e (x * ((u * v : ℕ) : ℝ)) := by
        rw [e_conj, ← FreeFactorAux.e_add]
        congr 1
        rw [hx]
        push_cast
        field_simp
        ring
      by_cases hc : L' ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R' ∧ u * v ≡ a [MOD q]
      · rw [if_pos (hiff.2 hc), if_pos hc, hph]
      · rw [if_neg (mt hiff.1 hc), if_neg hc]
    rw [Finset.sum_congr rfl hcongr]
    refine (FreeFactorAux.inner V Q x L' R' q u a hQ hQq hVQ ha).trans (le_of_eq ?_)
    congr 2
    rw [hx]
    push_cast
    field_simp
  · rw [Finset.sum_eq_zero, norm_zero]
    intro v _
    rw [if_neg]
    rintro ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩
    have hcop : Nat.Coprime (u * v) q := by
      unfold Nat.Coprime; rw [Nat.ModEq.gcd_eq h1]; exact ha
    have hv : Nat.Coprime v q := Nat.Coprime.coprime_dvd_left (dvd_mul_left v u) hcop
    exact huu (Nat.ModEq.cancel_right_of_coprime (by rw [Nat.gcd_comm]; exact hv)
      (h1.trans h2.symm))

end TwoLongFactorsAux


open TwoLongFactorsAux in
theorem two_long_factors (σ η κ : ℝ) (hσ : 0 < σ) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ (N ξ Q U V : ℝ), 2 ≤ N → Spec.heightAtLeast N ξ (N ^ σ) →
      N ^ κ ≤ Q → Q * N ^ η ≤ U → Q * N ^ η ≤ V → N ≤ U * V → U * V ≤ 4 * N →
    ∀ (α β : ℕ → ℂ), (∀ u, ‖α u‖ ≤ 1) → (∀ v, ‖β v‖ ≤ 1) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L R : ℕ → ℝ),
      ∑ q ∈ Spec.dyadic Q,
          ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
              if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
              then α u * β v * Spec.e (ξ * (u * v : ℕ)) else 0‖
        ≤ C * N ^ (1 - c) := by
  obtain ⟨c0, hc0, C0, hTF⟩ := two_factor_mean σ η κ hσ hη hκ
  set C0' := max C0 0 with hC0'
  have hC0'nn : 0 ≤ C0' := le_max_right _ _
  set m := min η c0 with hm
  have hmpos : 0 < m := lt_min hη hc0
  refine ⟨m / 2, by positivity, 512 * (1 + C0'), ?_⟩
  intro N ξ Q U V hN hH hQ hU hV hUV1 hUV2 α β hα hβ a ha L R
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hNκ : 1 ≤ N ^ κ := Real.one_le_rpow hN1 hκ.le
  have hQ1 : 1 ≤ Q := hNκ.trans hQ
  have hQpos : 0 < Q := by linarith
  have hNη1 : 1 ≤ N ^ η := Real.one_le_rpow hN1 hη.le
  have hQU : Q ≤ U := by nlinarith
  have hQV : Q ≤ V := by nlinarith
  have hU1 : 1 ≤ U := hQ1.trans hQU
  have hV1 : 1 ≤ V := hQ1.trans hQV
  set J := V / Q with hJ
  have hJpos : 0 < J := div_pos (by linarith) hQpos
  set G : ℕ → ℝ := fun q => ∑ h ∈ Finset.Icc 1 ⌊U / Q⌋₊, sawMin J ((q : ℝ) ^ 2 * h * ξ)
    with hGdef
  have hG0 : ∀ q, 0 ≤ G q := fun q =>
    Finset.sum_nonneg (fun h _ => FreeFactorAux.sawMin_nonneg _ _ hJpos.le)
  have hTF' : ∑ q ∈ Spec.dyadic Q, G q ≤ C0' * N ^ (-c0) * U := by
    refine (hTF N ξ Q U V hN hH hQ hU hV hUV1 hUV2).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN0.le _)
  set S : ℕ → ℝ := fun q => ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
              if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
              then α u * β v * Spec.e (ξ * (u * v : ℕ)) else 0‖ with hSdef
  have hper : ∀ q ∈ Spec.dyadic Q, S q ^ 2 ≤ (2 * V) * ((2 * U) * (2 * J * (1 + 2 * G q))) := by
    intro q hq
    have hqr := (FreeFactorAux.mem_dyadic_real Q hQpos.le q hq).1
    have hex := expand (Spec.dy U) (Spec.dy V)
      (fun u v => L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q])
      α β (fun u v => Spec.e (ξ * ((u * v : ℕ) : ℝ))) hα hβ
    refine hex.trans ?_
    have hupos : ∀ u ∈ Spec.dy U, 0 < u := by
      intro u hu
      have := (FreeFactorAux.mem_dy_real U (by linarith) u hu).1
      have h0 : (0 : ℝ) < u := by linarith
      exact_mod_cast h0
    have hrow : ∀ u ∈ Spec.dy U, ∑ u' ∈ Spec.dy U,
        ‖∑ v ∈ Spec.dy V,
          (if (L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]) ∧
              (L q ≤ ((u' * v : ℕ) : ℝ) ∧ ((u' * v : ℕ) : ℝ) ≤ R q ∧ u' * v ≡ a q [MOD q])
            then Spec.e (ξ * ((u * v : ℕ) : ℝ)) *
              (starRingEnd ℂ) (Spec.e (ξ * ((u' * v : ℕ) : ℝ)))
            else 0)‖ ≤ 2 * J * (1 + 2 * G q) := by
      intro u hu
      calc _ ≤ ∑ u' ∈ Spec.dy U, (if u ≡ u' [MOD q] then
              (2 * J) * sawMin J ((q : ℝ) * ξ * ((u : ℝ) - u')) else 0) :=
            Finset.sum_le_sum (fun u' hu' =>
              pair V Q ξ (L q) (R q) q (a q) u u' hQpos hqr hQV (ha q) (hupos u hu) (hupos u' hu'))
        _ = 2 * J * ∑ u' ∈ Spec.dy U, (if u ≡ u' [MOD q] then
              sawMin J ((q : ℝ) * ξ * ((u : ℝ) - u')) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun u' _ => ?_)
            split_ifs <;> simp
        _ ≤ 2 * J * (1 + 2 * G q) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            exact row (Spec.dy U) U Q ξ hQpos q hqr
              (fun u hu => FreeFactorAux.mem_dy_real U (by linarith) u hu) u hu (sawMin J)
              (fun x => FreeFactorAux.sawMin_nonneg _ _ hJpos.le) (sawMin_le_one J)
              (sawMin_neg J)
    have hsum : ∑ u ∈ Spec.dy U, ∑ u' ∈ Spec.dy U,
        ‖∑ v ∈ Spec.dy V,
          (if (L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]) ∧
              (L q ≤ ((u' * v : ℕ) : ℝ) ∧ ((u' * v : ℕ) : ℝ) ≤ R q ∧ u' * v ≡ a q [MOD q])
            then Spec.e (ξ * ((u * v : ℕ) : ℝ)) *
              (starRingEnd ℂ) (Spec.e (ξ * ((u' * v : ℕ) : ℝ)))
            else 0)‖ ≤ (2 * U) * (2 * J * (1 + 2 * G q)) := by
      refine (Finset.sum_le_sum hrow).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right (card_dy_le U hU1)
      have := hG0 q
      positivity
    have hcV := card_dy_le V hV1
    have hsum0 : 0 ≤ (2 * U) * (2 * J * (1 + 2 * G q)) := by
      have := hG0 q; positivity
    calc _ ≤ ((Spec.dy V).card : ℝ) * ((2 * U) * (2 * J * (1 + 2 * G q))) :=
          mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcV hsum0
  -- Cauchy over q
  have hS0 : ∀ q, 0 ≤ S q := fun q => norm_nonneg _
  have hcQ := TwoFactorMeanAux.card_dyadic_le Q hQ1
  have hX0 : 0 ≤ ∑ q ∈ Spec.dyadic Q, S q := Finset.sum_nonneg (fun q _ => hS0 q)
  have hCS : (∑ q ∈ Spec.dyadic Q, S q) ^ 2 ≤
      ((Spec.dyadic Q).card : ℝ) * ∑ q ∈ Spec.dyadic Q, S q ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsq : ∑ q ∈ Spec.dyadic Q, S q ^ 2
      ≤ (8 * U * V * J) * (((Spec.dyadic Q).card : ℝ) + 2 * ∑ q ∈ Spec.dyadic Q, G q) := by
    refine (Finset.sum_le_sum hper).trans (le_of_eq ?_)
    have e1 : ∑ q ∈ Spec.dyadic Q, (2 * V) * ((2 * U) * (2 * J * (1 + 2 * G q)))
        = ∑ q ∈ Spec.dyadic Q, (8 * U * V * J) * (1 + 2 * G q) :=
      Finset.sum_congr rfl (fun q _ => by ring)
    rw [e1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
      nsmul_eq_mul, mul_one]
  have hQJ : Q * J = V := by rw [hJ]; field_simp
  have hX2 : (∑ q ∈ Spec.dyadic Q, S q) ^ 2
      ≤ 16 * U * V ^ 2 * (2 * Q + 2 * (C0' * N ^ (-c0) * U)) := by
    have hA : 0 ≤ 8 * U * V * J := by positivity
    have hB : ((Spec.dyadic Q).card : ℝ) + 2 * ∑ q ∈ Spec.dyadic Q, G q
        ≤ 2 * Q + 2 * (C0' * N ^ (-c0) * U) := by linarith
    have hB0 : 0 ≤ ((Spec.dyadic Q).card : ℝ) + 2 * ∑ q ∈ Spec.dyadic Q, G q := by
      have := Finset.sum_nonneg (fun q (_ : q ∈ Spec.dyadic Q) => hG0 q)
      positivity
    calc _ ≤ ((Spec.dyadic Q).card : ℝ) * ∑ q ∈ Spec.dyadic Q, S q ^ 2 := hCS
      _ ≤ (2 * Q) * ((8 * U * V * J) *
            (((Spec.dyadic Q).card : ℝ) + 2 * ∑ q ∈ Spec.dyadic Q, G q)) :=
          mul_le_mul hcQ hsq (Finset.sum_nonneg (fun q _ => by positivity)) (by linarith)
      _ ≤ (2 * Q) * ((8 * U * V * J) * (2 * Q + 2 * (C0' * N ^ (-c0) * U))) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_left hB hA
      _ = 16 * U * V * (Q * J) * (2 * Q + 2 * (C0' * N ^ (-c0) * U)) := by ring
      _ = _ := by rw [hQJ]; ring
  have hNη : N ^ η * N ^ (-η) = 1 := by
    rw [← Real.rpow_add hN0]; simp
  have hQle : Q ≤ U * N ^ (-η) := by
    have hp : 0 ≤ N ^ (-η) := Real.rpow_nonneg hN0.le _
    calc Q = (Q * N ^ η) * N ^ (-η) := by rw [mul_assoc, hNη, mul_one]
      _ ≤ U * N ^ (-η) := mul_le_mul_of_nonneg_right hU hp
  have hme : N ^ (-η) ≤ N ^ (-m) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg (min_le_left _ _))
  have hmc : N ^ (-c0) ≤ N ^ (-m) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg (min_le_right _ _))
  have hNm0 : 0 ≤ N ^ (-m) := Real.rpow_nonneg hN0.le _
  have hUV0 : 0 ≤ U * V := by positivity
  have hUV16 : (U * V) ^ 2 ≤ 16 * N ^ 2 := by nlinarith
  have hX3 : (∑ q ∈ Spec.dyadic Q, S q) ^ 2 ≤ 512 * (1 + C0') * (N ^ 2 * N ^ (-m)) := by
    refine hX2.trans ?_
    have h1 : 16 * U * V ^ 2 * (2 * Q + 2 * (C0' * N ^ (-c0) * U))
        = 32 * (U * V ^ 2) * Q + 32 * C0' * (U * V) ^ 2 * N ^ (-c0) := by ring
    have hUV2' : 0 ≤ U * V ^ 2 := by positivity
    have h2 : (U * V ^ 2) * Q ≤ (U * V) ^ 2 * N ^ (-m) := by
      calc (U * V ^ 2) * Q ≤ (U * V ^ 2) * (U * N ^ (-η)) :=
            mul_le_mul_of_nonneg_left hQle hUV2'
        _ = (U * V) ^ 2 * N ^ (-η) := by ring
        _ ≤ (U * V) ^ 2 * N ^ (-m) := mul_le_mul_of_nonneg_left hme (by positivity)
    have h3 : C0' * (U * V) ^ 2 * N ^ (-c0) ≤ C0' * (U * V) ^ 2 * N ^ (-m) :=
      mul_le_mul_of_nonneg_left hmc (by positivity)
    have h4 : (U * V) ^ 2 * N ^ (-m) ≤ 16 * N ^ 2 * N ^ (-m) :=
      mul_le_mul_of_nonneg_right hUV16 hNm0
    have h5 : C0' * ((U * V) ^ 2 * N ^ (-m)) ≤ C0' * (16 * N ^ 2 * N ^ (-m)) :=
      mul_le_mul_of_nonneg_left h4 hC0'nn
    rw [h1]
    nlinarith
  have hpow : (N ^ (1 - m / 2)) ^ 2 = N ^ 2 * N ^ (-m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_natCast N 2,
      ← Real.rpow_add hN0]
    congr 1; push_cast; ring
  have hK : 1 ≤ 512 * (1 + C0') := by linarith
  have hR0 : 0 ≤ 512 * (1 + C0') * N ^ (1 - m / 2) := by positivity
  rw [← pow_le_pow_iff_left₀ hX0 hR0 two_ne_zero]
  rw [mul_pow, hpow]
  have hP0 : 0 ≤ N ^ 2 * N ^ (-m) := by positivity
  have hKK : 512 * (1 + C0') ≤ (512 * (1 + C0')) ^ 2 := by nlinarith
  calc _ ≤ 512 * (1 + C0') * (N ^ 2 * N ^ (-m)) := hX3
    _ ≤ _ := mul_le_mul_of_nonneg_right hKK hP0

end DigitSums.H1
