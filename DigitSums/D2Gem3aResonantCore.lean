import Mathlib
import DigitSums.D2Gem3aCore
import DigitSums.D2Gem3aBernstein
import DigitSums.D2Gem3aAnorm

/-!
# Paper D2, Section `sec:gem3a-level` — Core Inequalities for `prop:gem3a-resonant` (L014 Follow-Up)

Provides the explicit finite-`L` inequalities underlying **Proposition `prop:gem3a-resonant`**:
1. `sum_finset_separated_gallagher`: Gallagher–Sobolev summed over a `δ`-separated `Finset ℝ`.
2. `Ebeta_sum_le_dyadic`: reduction of `∑_{q ≤ 2^M, q odd} ‖E_β(q, a q)‖` to dyadic blocks `S_dyadic`.
3. `S_dyadic_small_bound`: small-`κ` bound `(2 t) (4 + 4 π t) (9 / 10)^{2t - 2}` via block-max +
   Gallagher + Parseval.
4. `I_L_iter_bound` & `S_dyadic_large_bound`: large-`κ` bound `(4 Q / 2^L + π / Q) * 2^{B₀} * (6 B₀)^{L / B₀}`
   via Gallagher + `L¹` Bernstein (`bernstein_L1`) + shifted `L¹` norm (`anorm_exp_digitSum_le`).

All theorems are proved unconditionally with standard Mathlib axioms only.
-/

namespace DigitSums.D2Gem3aResonantCore

open scoped BigOperators
open Complex Real Finset MeasureTheory DigitSums.D2Gem3aCore

/-! ## Section 0: Small reusable helpers -/

lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga (ih hfs hgs) (Finset.prod_nonneg hfs) (hfa.trans hga)

lemma prod_le_one_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    (∏ i ∈ s, f i) ≤ 1 := by
  calc (∏ i ∈ s, f i) ≤ ∏ _i ∈ s, (1 : ℝ) := prod_le_prod_nonneg s hf h1
    _ = 1 := by simp

lemma continuous_SL (L : ℕ) (β : ℝ) : Continuous (SL L β) := by
  unfold SL D2Gem3aCore.ee; fun_prop

lemma continuous_GammaL (L : ℕ) (β : ℝ) : Continuous (GammaL L β) := by
  unfold GammaL; fun_prop

lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-! ## Section 1: Gallagher–Sobolev on `δ`-separated finite sets -/

/-- Sum of integrals over disjoint `[y - δ/2, y + δ/2] ⊆ [a, b]` for a sorted `δ`-separated list. -/
lemma sum_intervalIntegral_separated_le {δ : ℝ} (_hδ : 0 < δ) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x) :
    ∀ (l : List ℝ) (a b : ℝ), a ≤ b →
      l.Pairwise (fun x y => x + δ ≤ y) →
      (∀ y ∈ l, a ≤ y - δ / 2 ∧ y + δ / 2 ≤ b) →
      (l.map (fun y => ∫ t in (y - δ / 2)..(y + δ / 2), g t)).sum ≤ ∫ t in a..b, g t := by
  intro l
  induction l with
  | nil =>
    intro a b hab _ _
    simp only [List.map_nil, List.sum_nil]
    exact intervalIntegral.integral_nonneg hab (fun x _ => hg_nn x)
  | cons y ys ih =>
    intro a b hab hpw hmem
    rw [List.pairwise_cons] at hpw
    have hy := hmem y (List.mem_cons_self ..)
    have hys_mem : ∀ z ∈ ys, y + δ / 2 ≤ z - δ / 2 ∧ z + δ / 2 ≤ b := by
      intro z hz
      exact ⟨by linarith [hpw.1 z hz], (hmem z (List.mem_cons_of_mem y hz)).2⟩
    have htail := ih (y + δ / 2) b hy.2 hpw.2 hys_mem
    have hsplit1 : (∫ t in a..b, g t) =
        (∫ t in a..(y - δ / 2), g t) + ∫ t in (y - δ / 2)..b, g t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable a (y - δ / 2))
        (hg_cont.intervalIntegrable (y - δ / 2) b)).symm
    have hsplit2 : (∫ t in (y - δ / 2)..b, g t) =
        (∫ t in (y - δ / 2)..(y + δ / 2), g t) + ∫ t in (y + δ / 2)..b, g t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (y - δ / 2) (y + δ / 2))
        (hg_cont.intervalIntegrable (y + δ / 2) b)).symm
    have hleft_nn : 0 ≤ ∫ t in a..(y - δ / 2), g t :=
      intervalIntegral.integral_nonneg hy.1 (fun x _ => hg_nn x)
    simp only [List.map_cons, List.sum_cons]
    linarith

lemma list_map_sum_eq_toFinset_sum {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup) (g : α → ℝ) :
    (l.map g).sum = ∑ y ∈ l.toFinset, g y := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa [List.mem_toFinset] using hl.1), ih hl.2]

/-- Gallagher–Sobolev inequality summed over a `δ`-separated `Finset ℝ` inside `[a + δ/2, b - δ/2]`. -/
lemma sum_finset_separated_gallagher {δ a b : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (S : Finset ℝ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|)
    (hmem : ∀ y ∈ S, a ≤ y - δ / 2 ∧ y + δ / 2 ≤ b)
    {f f' : ℝ → ℂ} (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hf'_cont : Continuous f') :
    (∑ y ∈ S, ‖f y‖) ≤
      δ⁻¹ * (∫ t in a..b, ‖f t‖) + (1 / 2 : ℝ) * (∫ t in a..b, ‖f' t‖) := by
  classical
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hderiv x).continuousAt)
  have hpt : ∀ y ∈ S, ‖f y‖ ≤
      δ⁻¹ * (∫ t in (y - δ / 2)..(y + δ / 2), ‖f t‖) +
      (1 / 2 : ℝ) * (∫ t in (y - δ / 2)..(y + δ / 2), ‖f' t‖) := by
    intro y _
    exact gallagher_sobolev hδ (fun x _ => hderiv x) (hf'_cont.continuousOn)
  set l : List ℝ := S.sort (· ≤ ·)
  have hpw : l.Pairwise (fun x y => x + δ ≤ y) := by
    have hsorted : l.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have hnodup : l.Nodup := Finset.sort_nodup S (· ≤ ·)
    have hstrict : l.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem] at hsorted ⊢
      intro i j hi hj hij
      have hle := hsorted i j hi hj hij
      have hne : l[i] ≠ l[j] := by
        intro heq
        have hinj := List.nodup_iff_injective_getElem.mp hnodup
        have hfin : (⟨i, hi⟩ : Fin l.length) = ⟨j, hj⟩ := hinj heq
        cases hfin
        omega
      exact lt_of_le_of_ne hle hne
    refine List.Pairwise.imp_of_mem ?_ hstrict
    intro x y hx hy hlt
    have hxS : x ∈ S := (Finset.mem_sort (· ≤ ·)).mp hx
    have hyS : y ∈ S := (Finset.mem_sort (· ≤ ·)).mp hy
    have hgap := hsep x hxS y hyS (ne_of_lt hlt)
    rw [abs_of_neg (by linarith)] at hgap
    linarith
  have hl_mem : ∀ y ∈ l, a ≤ y - δ / 2 ∧ y + δ / 2 ≤ b :=
    fun y hy => hmem y ((Finset.mem_sort (· ≤ ·)).mp hy)
  have hsum_eq : ∀ g : ℝ → ℝ, (∑ y ∈ S, g y) = (l.map g).sum := by
    intro g
    rw [list_map_sum_eq_toFinset_sum l (Finset.sort_nodup S (· ≤ ·)) g]
    congr 1; ext y; simp [l]
  have hI1 : (∑ y ∈ S, ∫ t in (y - δ / 2)..(y + δ / 2), ‖f t‖) ≤ ∫ t in a..b, ‖f t‖ := by
    rw [hsum_eq]
    exact sum_intervalIntegral_separated_le hδ hf_cont.norm (fun _ => norm_nonneg _) l a b hab hpw hl_mem
  have hI2 : (∑ y ∈ S, ∫ t in (y - δ / 2)..(y + δ / 2), ‖f' t‖) ≤ ∫ t in a..b, ‖f' t‖ := by
    rw [hsum_eq]
    exact sum_intervalIntegral_separated_le hδ hf'_cont.norm (fun _ => norm_nonneg _) l a b hab hpw hl_mem
  calc (∑ y ∈ S, ‖f y‖)
      ≤ ∑ y ∈ S, (δ⁻¹ * (∫ t in (y - δ / 2)..(y + δ / 2), ‖f t‖) +
          (1 / 2 : ℝ) * (∫ t in (y - δ / 2)..(y + δ / 2), ‖f' t‖)) := Finset.sum_le_sum hpt
    _ = δ⁻¹ * (∑ y ∈ S, ∫ t in (y - δ / 2)..(y + δ / 2), ‖f t‖) +
          (1 / 2 : ℝ) * (∑ y ∈ S, ∫ t in (y - δ / 2)..(y + δ / 2), ‖f' t‖) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ δ⁻¹ * (∫ t in a..b, ‖f t‖) + (1 / 2 : ℝ) * (∫ t in a..b, ‖f' t‖) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hI1 (by positivity))
          (mul_le_mul_of_nonneg_left hI2 (by norm_num))

/-! ## Section 2: Dyadic blocks `S_dyadic` and reduction of `∑ ‖E_β(q, a q)‖` -/

/-- Dyadic sum of `GammaL` over reduced fractions `h / q` with `2^κ ≤ q < 2^{κ+1}` odd. -/
noncomputable def S_dyadic (L : ℕ) (β : ℝ) (κ : ℕ) : ℝ :=
  ∑ q ∈ (Finset.Ico (2 ^ κ : ℕ) (2 * 2 ^ κ)).filter Odd,
    ((q : ℝ))⁻¹ * ∑ h ∈ (Finset.Ico (1 : ℕ) q).filter (fun h => Nat.Coprime h q),
      GammaL L β ((h : ℝ) / (q : ℝ))

lemma S_dyadic_nonneg (L : ℕ) (β : ℝ) (κ : ℕ) : 0 ≤ S_dyadic L β κ := by
  unfold S_dyadic
  apply Finset.sum_nonneg; intro q _
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg; intro h _
  unfold GammaL
  exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)

/-- Set of reduced fractions `h / q` with `2^κ ≤ q < 2^{κ+1}` odd, `1 ≤ h < q`, `(h, q) = 1`. -/
noncomputable def dyadicFracs (κ : ℕ) : Finset ℝ :=
  (((Finset.Ico (2 ^ κ : ℕ) (2 * 2 ^ κ)).filter Odd).sigma
    (fun q => (Finset.Ico (1 : ℕ) q).filter (fun h => Nat.Coprime h q))).image
    (fun p => (p.2 : ℝ) / (p.1 : ℝ))

lemma dyadicFracs_sum_eq {κ : ℕ} (hκ : 1 ≤ κ) (F : ℝ → ℝ) :
    (∑ q ∈ (Finset.Ico (2 ^ κ : ℕ) (2 * 2 ^ κ)).filter Odd,
      ∑ h ∈ (Finset.Ico (1 : ℕ) q).filter (fun h => Nat.Coprime h q), F ((h : ℝ) / (q : ℝ))) =
    ∑ y ∈ dyadicFracs κ, F y := by
  unfold dyadicFracs
  rw [Finset.sum_image]
  · rw [Finset.sum_sigma]
  · intro ⟨q₁, h₁⟩ hm₁ ⟨q₂, h₂⟩ hm₂ heq
    simp only [Finset.mem_coe, Finset.mem_sigma] at hm₁ hm₂
    have hq₁ : 1 ≤ q₁ := by
      have hlo : 2 ^ κ ≤ q₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₁.1).1).1
      have h2 : 2 ≤ 2 ^ κ := Nat.le_self_pow (by omega) 2
      omega
    have hq₂ : 1 ≤ q₂ := by
      have hlo : 2 ^ κ ≤ q₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm₂.1).1).1
      have h2 : 2 ≤ 2 ^ κ := Nat.le_self_pow (by omega) 2
      omega
    have hcop₁ : Nat.Coprime h₁ q₁ := (Finset.mem_filter.mp hm₁.2).2
    have hcop₂ : Nat.Coprime h₂ q₂ := (Finset.mem_filter.mp hm₂.2).2
    have hmulR : (h₁ : ℝ) * (q₂ : ℝ) = (h₂ : ℝ) * (q₁ : ℝ) := by
      have hq₁ne : (q₁ : ℝ) ≠ 0 := by positivity
      have hq₂ne : (q₂ : ℝ) ≠ 0 := by positivity
      dsimp only at heq
      rwa [div_eq_div_iff hq₁ne hq₂ne] at heq
    have hmulN : h₁ * q₂ = h₂ * q₁ := by exact_mod_cast hmulR
    have hq₁_dvd : q₁ ∣ q₂ := hcop₁.symm.dvd_of_dvd_mul_left ⟨h₂, by rw [hmulN, mul_comm]⟩
    have hq₂_dvd : q₂ ∣ q₁ := hcop₂.symm.dvd_of_dvd_mul_left ⟨h₁, by rw [← hmulN, mul_comm]⟩
    have hqeq : q₁ = q₂ := Nat.dvd_antisymm hq₁_dvd hq₂_dvd
    subst hqeq
    have hheq : h₁ = h₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q₁) hmulN
    subst hheq; rfl

lemma dyadicFracs_separated {κ : ℕ} (_hκ : 1 ≤ κ) :
    ∀ x ∈ dyadicFracs κ, ∀ y ∈ dyadicFracs κ, x ≠ y →
      (4 * ((2 : ℝ) ^ κ) ^ 2)⁻¹ ≤ |x - y| := by
  intro x hx y hy hne
  unfold dyadicFracs at hx hy
  rw [Finset.mem_image] at hx hy
  obtain ⟨⟨q₁, h₁⟩, hm₁, rfl⟩ := hx
  obtain ⟨⟨q₂, h₂⟩, hm₂, rfl⟩ := hy
  rw [Finset.mem_sigma] at hm₁ hm₂
  have hq₁I : 2 ^ κ ≤ q₁ ∧ q₁ < 2 * 2 ^ κ := Finset.mem_Ico.mp (Finset.mem_filter.mp hm₁.1).1
  have hq₂I : 2 ^ κ ≤ q₂ ∧ q₂ < 2 * 2 ^ κ := Finset.mem_Ico.mp (Finset.mem_filter.mp hm₂.1).1
  have hpow1 : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  have hq₁pos : (0 : ℝ) < q₁ := by exact_mod_cast (by omega : 0 < q₁)
  have hq₂pos : (0 : ℝ) < q₂ := by exact_mod_cast (by omega : 0 < q₂)
  have hdiff_ne : (h₁ : ℤ) * (q₂ : ℤ) - (h₂ : ℤ) * (q₁ : ℤ) ≠ 0 := by
    intro h0
    apply hne
    dsimp only
    rw [div_eq_div_iff hq₁pos.ne' hq₂pos.ne']
    have h0R : (h₁ : ℝ) * (q₂ : ℝ) - (h₂ : ℝ) * (q₁ : ℝ) = 0 := by exact_mod_cast h0
    linarith
  have hnum_ge1 : (1 : ℝ) ≤ |(h₁ : ℝ) * (q₂ : ℝ) - (h₂ : ℝ) * (q₁ : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(h₁ : ℤ) * (q₂ : ℤ) - (h₂ : ℤ) * (q₁ : ℤ)| := by
      rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt
      · rw [abs_of_neg hlt]; omega
      · rw [abs_of_pos hgt]; omega
    exact_mod_cast h1
  have hden_le : (q₁ : ℝ) * (q₂ : ℝ) ≤ 4 * ((2 : ℝ) ^ κ) ^ 2 := by
    have h1 : (q₁ : ℝ) ≤ 2 * (2 : ℝ) ^ κ := by exact_mod_cast hq₁I.2.le
    have h2 : (q₂ : ℝ) ≤ 2 * (2 : ℝ) ^ κ := by exact_mod_cast hq₂I.2.le
    nlinarith
  have hsub : (h₁ : ℝ) / (q₁ : ℝ) - (h₂ : ℝ) / (q₂ : ℝ) =
      ((h₁ : ℝ) * (q₂ : ℝ) - (h₂ : ℝ) * (q₁ : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
    field_simp [hq₁pos.ne', hq₂pos.ne']
  dsimp only
  rw [hsub, abs_div, abs_of_pos (mul_pos hq₁pos hq₂pos)]
  calc (4 * ((2 : ℝ) ^ κ) ^ 2)⁻¹
      = 1 / (4 * ((2 : ℝ) ^ κ) ^ 2) := (one_div _).symm
    _ ≤ 1 / ((q₁ : ℝ) * (q₂ : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos hq₁pos hq₂pos) hden_le
    _ ≤ |(h₁ : ℝ) * (q₂ : ℝ) - (h₂ : ℝ) * (q₁ : ℝ)| / ((q₁ : ℝ) * (q₂ : ℝ)) :=
        div_le_div_of_nonneg_right hnum_ge1 (mul_pos hq₁pos hq₂pos).le

lemma dyadicFracs_mem_IQ {κ : ℕ} (hκ : 1 ≤ κ) :
    ∀ y ∈ dyadicFracs κ,
      (4 * (2 : ℝ) ^ κ)⁻¹ ≤ y - (4 * ((2 : ℝ) ^ κ) ^ 2)⁻¹ / 2 ∧
      y + (4 * ((2 : ℝ) ^ κ) ^ 2)⁻¹ / 2 ≤ 1 - (4 * (2 : ℝ) ^ κ)⁻¹ := by
  intro y hy
  unfold dyadicFracs at hy
  rw [Finset.mem_image] at hy
  obtain ⟨⟨q, h⟩, hm, rfl⟩ := hy
  rw [Finset.mem_sigma] at hm
  have hqI : 2 ^ κ ≤ q ∧ q < 2 * 2 ^ κ := Finset.mem_Ico.mp (Finset.mem_filter.mp hm.1).1
  have hhI : 1 ≤ h ∧ h < q := Finset.mem_Ico.mp (Finset.mem_filter.mp hm.2).1
  set Q : ℝ := (2 : ℝ) ^ κ
  have hQ2 : (2 : ℝ) ≤ Q := by
    have h2 : (2 : ℕ) ≤ 2 ^ κ := Nat.le_self_pow (by omega) 2
    change (2 : ℝ) ≤ (2 : ℝ) ^ κ
    exact_mod_cast h2
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq_le : (q : ℝ) ≤ 2 * Q := by
    change (q : ℝ) ≤ 2 * (2 : ℝ) ^ κ
    exact_mod_cast hqI.2.le
  have hy_lo : (2 * Q)⁻¹ ≤ (h : ℝ) / (q : ℝ) := by
    calc (2 * Q)⁻¹ = 1 / (2 * Q) := (one_div _).symm
      _ ≤ 1 / (q : ℝ) := div_le_div_of_nonneg_left (by norm_num) hq_pos hq_le
      _ ≤ (h : ℝ) / (q : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hhI.1) hq_pos.le
  have hy_hi : (h : ℝ) / (q : ℝ) ≤ 1 - (2 * Q)⁻¹ := by
    have hh_le : (h : ℝ) ≤ (q : ℝ) - 1 := by
      have h1 : (h : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (by omega : h + 1 ≤ q)
      linarith
    calc (h : ℝ) / (q : ℝ) ≤ ((q : ℝ) - 1) / (q : ℝ) := div_le_div_of_nonneg_right hh_le hq_pos.le
      _ = 1 - 1 / (q : ℝ) := by rw [sub_div, div_self hq_pos.ne']
      _ ≤ 1 - (2 * Q)⁻¹ := by
          have : (2 * Q)⁻¹ ≤ 1 / (q : ℝ) := by
            rw [one_div]; exact inv_anti₀ hq_pos hq_le
          linarith
  have hgap : (4 * Q ^ 2)⁻¹ / 2 ≤ (4 * Q)⁻¹ := by
    rw [div_eq_mul_inv, ← mul_inv]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hhalf : (4 * Q)⁻¹ + (4 * Q)⁻¹ = (2 * Q)⁻¹ := by
    field_simp [(by positivity : Q ≠ 0)]; ring
  dsimp only
  constructor <;> linarith

/-- Reduction of `∑_{q ≤ 2^M, q odd} ‖E_β(q, a q)‖` to dyadic sums `S_dyadic L β κ`. -/
theorem Ebeta_sum_le_dyadic {L M : ℕ} (hM : 1 ≤ M) (β : ℝ) (a : ℕ → ℕ) :
    (∑ q ∈ (Finset.Icc (1 : ℕ) (2 ^ M)).filter Odd, ‖Ebeta L β q (a q)‖) ≤
      (2 : ℝ) ^ L * ((M : ℝ) + 2) * ∑ κ ∈ Finset.Icc (1 : ℕ) M, S_dyadic L β κ := by
  have hterm : ∀ q ∈ (Finset.Icc (1 : ℕ) (2 ^ M)).filter Odd,
      ‖Ebeta L β q (a q)‖ ≤
      (2 : ℝ) ^ L * (((q : ℝ))⁻¹ * ∑ h ∈ Finset.Ico (1 : ℕ) q, GammaL L β ((h : ℝ) / (q : ℝ))) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have h := abs_E_beta_le_gamma_sum L β hq1 (a q)
    calc ‖Ebeta L β q (a q)‖
        ≤ (2 : ℝ) ^ L / (q : ℝ) * ∑ h ∈ Finset.Ico (1 : ℕ) q, GammaL L β ((h : ℝ) / (q : ℝ)) := h
      _ = (2 : ℝ) ^ L * (((q : ℝ))⁻¹ * ∑ h ∈ Finset.Ico (1 : ℕ) q, GammaL L β ((h : ℝ) / (q : ℝ))) := by
          rw [div_eq_mul_inv, mul_assoc]
  set pairs := ((Finset.Icc (1 : ℕ) (2 ^ M)).filter Odd).sigma (fun q => Finset.Ico (1 : ℕ) q)
  set target :=
    ((Finset.Icc (1 : ℕ) (2 ^ M)).filter Odd) ×ˢ
      (((Finset.Ico (2 : ℕ) (2 * 2 ^ M)).filter Odd).sigma
        (fun q' => (Finset.Ico (1 : ℕ) q').filter (fun h' => Nat.Coprime h' q')))
  have hsum_pairs :
      (∑ q ∈ (Finset.Icc (1 : ℕ) (2 ^ M)).filter Odd,
        ((q : ℝ))⁻¹ * ∑ h ∈ Finset.Ico (1 : ℕ) q, GammaL L β ((h : ℝ) / (q : ℝ))) =
      ∑ p ∈ pairs, ((p.1 : ℝ))⁻¹ * GammaL L β ((p.2 : ℝ) / (p.1 : ℝ)) := by
    simp_rw [Finset.mul_sum]
    exact (Finset.sum_sigma ((Finset.Icc (1 : ℕ) (2 ^ M)).filter Odd)
      (fun q => Finset.Ico (1 : ℕ) q)
      (fun p => ((p.1 : ℝ))⁻¹ * GammaL L β ((p.2 : ℝ) / (p.1 : ℝ)))).symm
  let φ : (Σ _ : ℕ, ℕ) → ℕ × (Σ _ : ℕ, ℕ) :=
    fun p => (Nat.gcd p.2 p.1, ⟨p.1 / Nat.gcd p.2 p.1, p.2 / Nat.gcd p.2 p.1⟩)
  have hφ_maps : ∀ p ∈ pairs, φ p ∈ target := by
    intro ⟨q, h⟩ hp
    rw [Finset.mem_sigma] at hp
    have hqI : 1 ≤ q ∧ q ≤ 2 ^ M := Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1
    have hqodd : Odd q := (Finset.mem_filter.mp hp.1).2
    have hhI : 1 ≤ h ∧ h < q := Finset.mem_Ico.mp hp.2
    set g := Nat.gcd h q
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q (by omega)
    have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right h q
    have hg_dvd_h : g ∣ h := Nat.gcd_dvd_left h q
    have hg_odd : Odd g := Odd.of_dvd_nat hqodd hg_dvd_q
    have hq'_odd : Odd (q / g) := Odd.of_dvd_nat hqodd (Nat.div_dvd_of_dvd hg_dvd_q)
    have hq'_gt1 : 2 ≤ q / g := by
      have h1 : 1 ≤ h / g := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_h) hg_pos
      have h2 : h / g < q / g := Nat.div_lt_div_of_lt_of_dvd hg_dvd_q hhI.2
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
    have hq'_le : q / g < 2 * 2 ^ M := by
      calc q / g ≤ q := Nat.div_le_self q g
        _ ≤ 2 ^ M := hqI.2
        _ < 2 * 2 ^ M := by have : 1 ≤ 2 ^ M := Nat.one_le_two_pow; omega
    have hg_le : g ≤ 2 ^ M := (Nat.le_of_dvd (by omega) hg_dvd_q).trans hqI.2
    have hhpos : 0 < h := by omega
    have hh_ge_g : g ≤ h := Nat.le_of_dvd hhpos hg_dvd_h
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, Finset.mem_sigma,
      Finset.mem_filter, Finset.mem_Ico, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨⟨hg_pos, hg_le⟩, hg_odd⟩, ⟨⟨hq'_gt1, hq'_le⟩, hq'_odd⟩,
      ⟨Nat.div_pos hh_ge_g hg_pos,
       Nat.div_lt_div_of_lt_of_dvd hg_dvd_q hhI.2⟩,
      Nat.coprime_div_gcd_div_gcd hg_pos⟩
  have hφ_inj : Set.InjOn φ pairs := by
    intro ⟨q₁, h₁⟩ _ ⟨q₂, h₂⟩ _ heq
    simp only [φ, Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq] at heq
    obtain ⟨hg, hq', hh'⟩ := heq
    have hq₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right h₁ q₁)
    have hh₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left h₁ q₁)
    have hq₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right h₂ q₂)
    have hh₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left h₂ q₂)
    have hqe : q₁ = q₂ := by rw [← hq₁, ← hq₂, hq', hg]
    have hhe : h₁ = h₂ := by rw [← hh₁, ← hh₂, hh', hg]
    subst hqe; subst hhe; rfl
  have hφ_val : ∀ p ∈ pairs,
      ((p.1 : ℝ))⁻¹ * GammaL L β ((p.2 : ℝ) / (p.1 : ℝ)) =
      (((φ p).1 : ℝ))⁻¹ * (((φ p).2.1 : ℝ))⁻¹ * GammaL L β (((φ p).2.2 : ℝ) / ((φ p).2.1 : ℝ)) := by
    intro ⟨q, h⟩ hp
    rw [Finset.mem_sigma] at hp
    have hhI : 1 ≤ h ∧ h < q := Finset.mem_Ico.mp hp.2
    set g := Nat.gcd h q
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q (by omega)
    have hq_eq : (q : ℝ) = (g : ℝ) * ((q / g : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right h q)).symm
    have hh_eq : (h : ℝ) = (g : ℝ) * ((h / g : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left h q)).symm
    have hgne : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    simp only [φ]
    rw [hq_eq, hh_eq, mul_inv, mul_div_mul_left _ _ hgne]
  have hsub_le :
      (∑ p ∈ pairs, ((p.1 : ℝ))⁻¹ * GammaL L β ((p.2 : ℝ) / (p.1 : ℝ))) ≤
      (∑ g ∈ (Finset.Icc (1 : ℕ) (2 ^ M)).filter Odd, ((g : ℝ))⁻¹) *
        (∑ q' ∈ (Finset.Ico (2 : ℕ) (2 * 2 ^ M)).filter Odd,
          ((q' : ℝ))⁻¹ * ∑ h' ∈ (Finset.Ico (1 : ℕ) q').filter (fun h' => Nat.Coprime h' q'),
            GammaL L β ((h' : ℝ) / (q' : ℝ))) := by
    have h1 : (∑ p ∈ pairs, ((p.1 : ℝ))⁻¹ * GammaL L β ((p.2 : ℝ) / (p.1 : ℝ))) =
        ∑ t ∈ pairs.image φ, ((t.1 : ℝ))⁻¹ * ((t.2.1 : ℝ))⁻¹ * GammaL L β ((t.2.2 : ℝ) / (t.2.1 : ℝ)) := by
      rw [Finset.sum_image (fun a ha b hb h => hφ_inj ha hb h)]
      exact Finset.sum_congr rfl hφ_val
    rw [h1]
    have hsub : pairs.image φ ⊆ target := Finset.image_subset_iff.mpr hφ_maps
    calc (∑ t ∈ pairs.image φ, ((t.1 : ℝ))⁻¹ * ((t.2.1 : ℝ))⁻¹ * GammaL L β ((t.2.2 : ℝ) / (t.2.1 : ℝ)))
        ≤ ∑ t ∈ target, ((t.1 : ℝ))⁻¹ * ((t.2.1 : ℝ))⁻¹ * GammaL L β ((t.2.2 : ℝ) / (t.2.1 : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro t _ _
          have : 0 ≤ GammaL L β ((t.2.2 : ℝ) / (t.2.1 : ℝ)) :=
            Finset.prod_nonneg (fun _ _ => abs_nonneg _)
          positivity
      _ = (∑ g ∈ (Finset.Icc (1 : ℕ) (2 ^ M)).filter Odd, ((g : ℝ))⁻¹) *
            (∑ q' ∈ (Finset.Ico (2 : ℕ) (2 * 2 ^ M)).filter Odd,
              ((q' : ℝ))⁻¹ * ∑ h' ∈ (Finset.Ico (1 : ℕ) q').filter (fun h' => Nat.Coprime h' q'),
                GammaL L β ((h' : ℝ) / (q' : ℝ))) := by
          dsimp only [target]
          rw [Finset.sum_product, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro g _
          rw [Finset.sum_sigma, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro q' _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro h' _; ring
  have hg_sum_le : (∑ g ∈ (Finset.Icc (1 : ℕ) (2 ^ M)).filter Odd, ((g : ℝ))⁻¹) ≤ (M : ℝ) + 2 := by
    have hsub : (Finset.Icc (1 : ℕ) (2 ^ M)).filter Odd ⊆ Finset.Ico (1 : ℕ) (2 ^ (M + 1)) := by
      intro g hg
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1
      rw [Finset.mem_Ico]; exact ⟨hI.1, by rw [pow_succ']; omega⟩
    calc (∑ g ∈ (Finset.Icc (1 : ℕ) (2 ^ M)).filter Odd, ((g : ℝ))⁻¹)
        ≤ ∑ g ∈ Finset.Ico (1 : ℕ) (2 ^ (M + 1)), ((g : ℝ))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ((M + 1 : ℕ) : ℝ) := DigitSums.D2Gem3aAnorm.harmonic_two_pow_le (M + 1)
      _ ≤ (M : ℝ) + 2 := by push_cast; linarith
  have hdyad_eq :
      (∑ q' ∈ (Finset.Ico (2 : ℕ) (2 * 2 ^ M)).filter Odd,
        ((q' : ℝ))⁻¹ * ∑ h' ∈ (Finset.Ico (1 : ℕ) q').filter (fun h' => Nat.Coprime h' q'),
          GammaL L β ((h' : ℝ) / (q' : ℝ))) =
      ∑ κ ∈ Finset.Icc (1 : ℕ) M, S_dyadic L β κ := by
    have hpart : ∀ k : ℕ, 1 ≤ k →
        (Finset.Ico (2 : ℕ) (2 * 2 ^ k)).filter Odd =
        (Finset.Icc (1 : ℕ) k).biUnion (fun κ => (Finset.Ico (2 ^ κ : ℕ) (2 * 2 ^ κ)).filter Odd) := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; simp
        · have hm1 : 1 ≤ m := by omega
          have h1 : Finset.Icc (1 : ℕ) (m + 1) = insert (m + 1) (Finset.Icc (1 : ℕ) m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.biUnion_insert, ← ih hm1]
          ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
          have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          have hge2 : 2 ≤ 2 ^ (m + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          constructor
          · rintro ⟨⟨h2, hlt⟩, hodd⟩
            by_cases hlt' : q < 2 ^ (m + 1)
            · right; exact ⟨⟨h2, by omega⟩, hodd⟩
            · left; exact ⟨⟨by omega, hlt⟩, hodd⟩
          · rintro (⟨⟨hlo, hhi⟩, hodd⟩ | ⟨⟨hlo, hhi⟩, hodd⟩)
            · exact ⟨⟨by omega, hhi⟩, hodd⟩
            · exact ⟨⟨hlo, by omega⟩, hodd⟩
    rw [hpart M hM, Finset.sum_biUnion]
    · rfl
    · intro κ₁ _ κ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro q h1 h2
      have hI1 := Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1
      have hI2 := Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 * 2 ^ κ₁ ≤ 2 ^ κ₂ := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 2 * 2 ^ κ₂ ≤ 2 ^ κ₁ := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
  calc (∑ q ∈ (Finset.Icc (1 : ℕ) (2 ^ M)).filter Odd, ‖Ebeta L β q (a q)‖)
      ≤ ∑ q ∈ (Finset.Icc (1 : ℕ) (2 ^ M)).filter Odd,
          (2 : ℝ) ^ L * (((q : ℝ))⁻¹ * ∑ h ∈ Finset.Ico (1 : ℕ) q, GammaL L β ((h : ℝ) / (q : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ L * ∑ q ∈ (Finset.Icc (1 : ℕ) (2 ^ M)).filter Odd,
          ((q : ℝ))⁻¹ * ∑ h ∈ Finset.Ico (1 : ℕ) q, GammaL L β ((h : ℝ) / (q : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ L * (((M : ℝ) + 2) * ∑ κ ∈ Finset.Icc (1 : ℕ) M, S_dyadic L β κ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hsum_pairs]
        refine hsub_le.trans ?_
        rw [hdyad_eq]
        exact mul_le_mul_of_nonneg_right hg_sum_le
          (Finset.sum_nonneg (fun κ _ => S_dyadic_nonneg L β κ))
    _ = (2 : ℝ) ^ L * ((M : ℝ) + 2) * ∑ κ ∈ Finset.Icc (1 : ℕ) M, S_dyadic L β κ := by ring

/-! ## Section 3: Small-`κ` bound (`S_dyadic_small_bound`) -/

lemma GammaL_nonneg (L : ℕ) (β φ : ℝ) : 0 ≤ GammaL L β φ :=
  Finset.prod_nonneg (fun _ _ => abs_nonneg _)

lemma GammaL_le_one (L : ℕ) (β φ : ℝ) : GammaL L β φ ≤ 1 := by
  unfold GammaL
  exact prod_le_one_nonneg (Finset.range L) (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)

lemma GammaL_add_int (L : ℕ) (β φ : ℝ) (k : ℤ) : GammaL L β (φ + (k : ℝ)) = GammaL L β φ := by
  unfold GammaL
  apply Finset.prod_congr rfl; intro i _
  rw [show Real.pi * (β + (2 : ℝ) ^ i * (φ + (k : ℝ))) =
    Real.pi * (β + (2 : ℝ) ^ i * φ) + (((2 ^ i : ℕ) * k : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

lemma GammaL_split (a b : ℕ) (β φ : ℝ) :
    GammaL (a + b) β φ = GammaL a β φ * GammaL b β ((2 : ℝ) ^ a * φ) := by
  unfold GammaL
  rw [Finset.prod_range_add]
  exact congrArg (fun x => (∏ i ∈ Finset.range a, |Real.cos (Real.pi * (β + (2 : ℝ) ^ i * φ))|) * x)
    (Finset.prod_congr rfl fun i _ => by
      have hpow : (2 : ℝ) ^ (a + i) * φ = (2 : ℝ) ^ i * ((2 : ℝ) ^ a * φ) := by rw [pow_add]; ring
      rw [hpow])

lemma GammaL_mono {a b : ℕ} (hab : a ≤ b) (β φ : ℝ) : GammaL b β φ ≤ GammaL a β φ := by
  rw [show b = a + (b - a) by omega, GammaL_split]
  exact mul_le_of_le_one_right (GammaL_nonneg a β φ) (GammaL_le_one (b - a) β _)

lemma prod_range_le_sum_pow {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) :
    (∏ u ∈ Finset.range m, f u) ≤ ∑ u ∈ Finset.range m, (f u) ^ m := by
  have hne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨u₀, hu₀, hmax⟩ := Finset.exists_max_image (Finset.range m) f hne
  have h2 : (∏ u ∈ Finset.range m, f u) ≤ (f u₀) ^ m := by
    calc (∏ u ∈ Finset.range m, f u)
        ≤ ∏ _u ∈ Finset.range m, f u₀ :=
          prod_le_prod_nonneg (Finset.range m) (fun u _ => hf u) (fun u hu => hmax u hu)
      _ = (f u₀) ^ m := by rw [Finset.prod_const, Finset.card_range]
  have h3 : (f u₀) ^ m ≤ ∑ u ∈ Finset.range m, (f u) ^ m :=
    Finset.single_le_sum (fun u _ => pow_nonneg (hf u) _) hu₀
  exact h2.trans h3

lemma GammaL_mul_eq_prod (W : ℕ) (β φ : ℝ) :
    ∀ m : ℕ, GammaL (m * W) β φ = ∏ u ∈ Finset.range m, GammaL W β ((2 : ℝ) ^ (u * W) * φ)
  | 0 => by simp [GammaL]
  | k + 1 => by
    rw [show (k + 1) * W = k * W + W by ring, GammaL_split, GammaL_mul_eq_prod W β φ k,
      Finset.prod_range_succ]

lemma GammaL_block_max {L W t : ℕ} (h2tW : 2 * t * W ≤ L) (ht : 1 ≤ t) (β φ : ℝ) :
    GammaL L β φ ≤ ∑ u ∈ Finset.range (2 * t), (GammaL W β ((2 : ℝ) ^ (u * W) * φ)) ^ (2 * t) := by
  have h1 : GammaL L β φ ≤ GammaL (2 * t * W) β φ := GammaL_mono h2tW β φ
  rw [GammaL_mul_eq_prod W β φ (2 * t)] at h1
  exact h1.trans (prod_range_le_sum_pow (by omega) (fun u => GammaL W β ((2 : ℝ) ^ (u * W) * φ))
    (fun u => GammaL_nonneg W β _))

lemma sum_GammaL_pow_perm (W t q u : ℕ) (hqodd : Odd q) (β : ℝ) :
    (∑ h ∈ (Finset.Ico (1 : ℕ) q).filter (fun h => Nat.Coprime h q),
      (GammaL W β ((2 : ℝ) ^ (u * W) * ((h : ℝ) / (q : ℝ)))) ^ (2 * t)) =
    ∑ h ∈ (Finset.Ico (1 : ℕ) q).filter (fun h => Nat.Coprime h q),
      (GammaL W β ((h : ℝ) / (q : ℝ))) ^ (2 * t) := by
  have hqpos : 0 < q := by rcases hqodd with ⟨k, rfl⟩; omega
  have hcop2 : Nat.Coprime (2 ^ (u * W)) q :=
    (Nat.coprime_two_left.mpr hqodd).pow_left (u * W)
  let f : ℕ → ℕ := fun h => (2 ^ (u * W) * h) % q
  have hsub : ((Finset.Ico (1 : ℕ) q).filter (fun h => Nat.Coprime h q)).image f ⊆
      (Finset.Ico (1 : ℕ) q).filter (fun h => Nat.Coprime h q) := by
    intro y hy
    rw [Finset.mem_image] at hy; obtain ⟨h, hh, rfl⟩ := hy
    have hh' := Finset.mem_filter.mp hh
    have hcop_y : Nat.Coprime (f h) q := by
      have hgcd : Nat.gcd (f h) q = Nat.gcd (2 ^ (u * W) * h) q := by
        simp only [f]
        rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact hgcd.trans (hcop2.mul_left hh'.2)
    have hlt : f h < q := Nat.mod_lt _ hqpos
    have hne0 : f h ≠ 0 := by
      intro h0
      have h1 : Nat.gcd (f h) q = q := by rw [h0]; simp
      have h2 : Nat.gcd (f h) q = 1 := hcop_y
      have hqgt1 : 1 < q := by have := Finset.mem_Ico.mp hh'.1; omega
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hlt⟩, hcop_y⟩
  have hinj : Set.InjOn f ((Finset.Ico (1 : ℕ) q).filter (fun h => Nat.Coprime h q)) := by
    intro h₁ hh₁ h₂ hh₂ heq
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hh₁).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hh₂).1
    have hmod : h₁ ≡ h₂ [MOD q] := Nat.ModEq.cancel_left_of_coprime hcop2.symm heq
    rw [Nat.ModEq, Nat.mod_eq_of_lt h1.2, Nat.mod_eq_of_lt h2.2] at hmod
    exact hmod
  have heq_set : ((Finset.Ico (1 : ℕ) q).filter (fun h => Nat.Coprime h q)).image f =
      (Finset.Ico (1 : ℕ) q).filter (fun h => Nat.Coprime h q) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])
  have hval : ∀ h ∈ (Finset.Ico (1 : ℕ) q).filter (fun h => Nat.Coprime h q),
      (GammaL W β ((2 : ℝ) ^ (u * W) * ((h : ℝ) / (q : ℝ)))) ^ (2 * t) =
      (GammaL W β (((f h : ℕ) : ℝ) / (q : ℝ))) ^ (2 * t) := by
    intro h _
    apply congrArg (fun x => x ^ (2 * t))
    have hdiv : 2 ^ (u * W) * h = q * ((2 ^ (u * W) * h) / q) + f h :=
      (Nat.div_add_mod (2 ^ (u * W) * h) q).symm
    have hR : (2 : ℝ) ^ (u * W) * ((h : ℝ) / (q : ℝ)) =
        ((f h : ℝ) / (q : ℝ)) + (((2 ^ (u * W) * h) / q : ℕ) : ℤ) := by
      have h1 : (2 : ℝ) ^ (u * W) * (h : ℝ) =
          (q : ℝ) * (((2 ^ (u * W) * h) / q : ℕ) : ℝ) + (f h : ℝ) := by exact_mod_cast hdiv
      have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
      rw [← mul_div_assoc, h1, add_div, mul_div_cancel_left₀ _ hqne, Int.cast_natCast, add_comm]
    rw [hR, GammaL_add_int]
  rw [Finset.sum_congr rfl hval,
    ← Finset.sum_image (f := fun y : ℕ => (GammaL W β ((y : ℝ) / (q : ℝ))) ^ (2 * t)) hinj, heq_set]

lemma integral_ee_int_zero_one (m : ℤ) :
    (∫ ψ in (0 : ℝ)..1, D2Gem3aCore.ee (ψ * (m : ℝ))) = if m = 0 then 1 else 0 := by
  have hper : Function.Periodic (fun ψ : ℝ => D2Gem3aCore.ee (ψ * (m : ℝ))) 1 := by
    intro ψ; dsimp only
    have : (ψ + 1) * (m : ℝ) = ψ * (m : ℝ) + (m : ℝ) := by ring
    rw [this, D2Gem3aCore.ee_add, D2Gem3aCore.ee_int, mul_one]
  have hshift : (∫ ψ in (0 : ℝ)..1, D2Gem3aCore.ee (ψ * (m : ℝ))) =
      ∫ ψ in (-1 / 2 : ℝ)..(1 / 2), D2Gem3aCore.ee (ψ * (m : ℝ)) := by
    have h1 := hper.intervalIntegral_add_eq (t := (0 : ℝ)) (s := (-1 / 2 : ℝ))
    simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using h1
  rw [hshift, integral_ee_int]

/-- Parseval identity for `GammaL`: `∫_0^1 (GammaL κ β ψ)² dψ = (2^κ)⁻¹`. -/
lemma integral_GammaL_sq (κ : ℕ) (β : ℝ) :
    (∫ ψ in (0 : ℝ)..1, (GammaL κ β ψ) ^ 2) = ((2 : ℝ) ^ κ)⁻¹ := by
  have hpt : ∀ ψ : ℝ, (GammaL κ β ψ) ^ 2 = ((2 : ℝ) ^ κ)⁻¹ ^ 2 * ‖SL κ β ψ‖ ^ 2 := by
    intro ψ
    rw [norm_SL_eq, mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  have hparseval : (∫ ψ in (0 : ℝ)..1, ‖SL κ β ψ‖ ^ 2) = (2 : ℝ) ^ κ := by
    suffices hC : ((∫ ψ in (0 : ℝ)..1, ‖SL κ β ψ‖ ^ 2 : ℝ) : ℂ) = ((2 : ℝ) ^ κ : ℂ) by
      exact Complex.ofReal_injective (by simpa using hC)
    rw [← intervalIntegral.integral_ofReal]
    have hnorm_sq : ∀ ψ : ℝ, ((‖SL κ β ψ‖ ^ 2 : ℝ) : ℂ) =
        ∑ x ∈ Finset.range (2 ^ κ), ∑ y ∈ Finset.range (2 ^ κ),
          D2Gem3aCore.ee (β * ((s x : ℝ) - (s y : ℝ))) * D2Gem3aCore.ee ((((x : ℤ) - (y : ℤ) : ℤ) : ℝ) * ψ) := by
      intro ψ
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      have hconj : starRingEnd ℂ (SL κ β ψ) =
          ∑ y ∈ Finset.range (2 ^ κ), D2Gem3aCore.ee (-(β * (s y : ℝ) + ψ * (y : ℝ))) := by
        unfold SL
        rw [map_sum]
        apply Finset.sum_congr rfl; intro y _
        unfold D2Gem3aCore.ee; rw [← Complex.exp_conj]; congr 1
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      rw [hconj]
      unfold SL
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      rw [← D2Gem3aCore.ee_add, ← D2Gem3aCore.ee_add]
      congr 1; push_cast; ring
    simp_rw [hnorm_sq]
    rw [intervalIntegral_finset_sum]
    · have hinner : ∀ x ∈ Finset.range (2 ^ κ),
          (∫ ψ in (0 : ℝ)..1, ∑ y ∈ Finset.range (2 ^ κ),
            D2Gem3aCore.ee (β * ((s x : ℝ) - (s y : ℝ))) * D2Gem3aCore.ee ((((x : ℤ) - (y : ℤ) : ℤ) : ℝ) * ψ)) = 1 := by
        intro x hx
        rw [intervalIntegral_finset_sum]
        · have hterm : ∀ y ∈ Finset.range (2 ^ κ),
              (∫ ψ in (0 : ℝ)..1, D2Gem3aCore.ee (β * ((s x : ℝ) - (s y : ℝ))) * D2Gem3aCore.ee ((((x : ℤ) - (y : ℤ) : ℤ) : ℝ) * ψ)) =
              if y = x then 1 else 0 := by
            intro y _
            rw [intervalIntegral.integral_const_mul]
            have hcomm : (∫ ψ in (0 : ℝ)..1, D2Gem3aCore.ee ((((x : ℤ) - (y : ℤ) : ℤ) : ℝ) * ψ)) =
                ∫ ψ in (0 : ℝ)..1, D2Gem3aCore.ee (ψ * (((x : ℤ) - (y : ℤ) : ℤ) : ℝ)) := by
              exact intervalIntegral.integral_congr (fun ψ _ => by rw [mul_comm])
            rw [hcomm, integral_ee_int_zero_one]
            by_cases hyx : y = x
            · subst hyx; simp [D2Gem3aCore.ee_zero]
            · have hne : (x : ℤ) - (y : ℤ) ≠ 0 := by omega
              simp [hne, hyx]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          simp [hx]
        · intro y _
          have hc : Continuous (fun ψ : ℝ => D2Gem3aCore.ee (β * ((s x : ℝ) - (s y : ℝ))) *
              D2Gem3aCore.ee ((((x : ℤ) - (y : ℤ) : ℤ) : ℝ) * ψ)) := by unfold D2Gem3aCore.ee; fun_prop
          exact hc.intervalIntegrable 0 1
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast; rfl
    · intro x _
      have hc : Continuous (fun ψ : ℝ => ∑ y ∈ Finset.range (2 ^ κ),
          D2Gem3aCore.ee (β * ((s x : ℝ) - (s y : ℝ))) * D2Gem3aCore.ee ((((x : ℤ) - (y : ℤ) : ℤ) : ℝ) * ψ)) := by
        unfold D2Gem3aCore.ee; fun_prop
      exact hc.intervalIntegrable 0 1
  rw [hparseval]
  have h2pos : (2 : ℝ) ^ κ ≠ 0 := by positivity
  field_simp [h2pos]

/-- Doubling lemma for `distInt`: if `distInt x < 1 / 4`, then `distInt (2 * x) = 2 * distInt x`. -/
lemma distInt_two_mul {x : ℝ} (hx : distInt x < 1 / 4) : distInt (2 * x) = 2 * distInt x := by
  set m : ℤ := round x
  set δ : ℝ := x - (m : ℝ)
  have hδ : |δ| = distInt x := rfl
  have h2x : 2 * x = 2 * δ + ((2 * m : ℤ) : ℝ) := by simp only [δ]; push_cast; ring
  rw [h2x, distInt_add_int]
  have h2δ_lt : |2 * δ| < 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hδ]; linarith
  have hround : round (2 * δ) = 0 := by
    rw [round_eq, Int.floor_eq_zero_iff]
    rw [abs_lt] at h2δ_lt
    constructor <;> linarith
  unfold distInt
  rw [hround]; simp only [Int.cast_zero, sub_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hδ]
  rfl

/-- For `φ ∈ [1/(4 * 2^κ), 1 - 1/(4 * 2^κ)]` and `|β| ≤ 1/100`,
`GammaL (κ + 3) β φ ≤ 9 / 10`. -/
lemma GammaL_le_nine_tenths_on_IQ {κ : ℕ} (_hκ : 1 ≤ κ) {β φ : ℝ}
    (hβ : |β| ≤ 1 / 100)
    (hφ1 : (4 * (2 : ℝ) ^ κ)⁻¹ ≤ φ) (hφ2 : φ ≤ 1 - (4 * (2 : ℝ) ^ κ)⁻¹) :
    GammaL (κ + 3) β φ ≤ 9 / 10 := by
  have hdist_lb : (4 * (2 : ℝ) ^ κ)⁻¹ ≤ distInt φ := by
    have hφ0 : 0 ≤ φ := le_trans (by positivity) hφ1
    have hφ1' : φ ≤ 1 := le_trans hφ2 (by linarith [(by positivity : (0 : ℝ) ≤ (4 * (2 : ℝ) ^ κ)⁻¹)])
    by_cases hhalf : φ < 1 / 2
    · have hround : round φ = 0 := by
        rw [round_eq, Int.floor_eq_zero_iff]; constructor <;> linarith
      unfold distInt; rw [hround]; simpa [abs_of_nonneg hφ0, mul_inv, mul_comm] using hφ1
    · have hround : round φ = 1 := by
        rw [round_eq, Int.floor_eq_iff]; norm_num; constructor <;> linarith
      unfold distInt; rw [hround]; push_cast; rw [abs_of_nonpos (by linarith)]; linarith
  have hex : ∃ i < κ + 3, (1 / 4 : ℝ) ≤ distInt ((2 : ℝ) ^ i * φ) := by
    by_contra hall
    push Not at hall
    have hdoub : ∀ i ≤ κ + 2, distInt ((2 : ℝ) ^ i * φ) = (2 : ℝ) ^ i * distInt φ := by
      intro i hi
      induction i with
      | zero => simp
      | succ j ih =>
        have hjlt : j < κ + 3 := by omega
        have hlt : distInt ((2 : ℝ) ^ j * φ) < 1 / 4 := hall j hjlt
        rw [pow_succ', mul_assoc, distInt_two_mul hlt, ih (by omega), ← mul_assoc]
    have hκ2 := hdoub (κ + 2) le_rfl
    have hlt := hall (κ + 2) (by omega)
    have hmul : (2 : ℝ) ^ (κ + 2) * (4 * (2 : ℝ) ^ κ)⁻¹ = 1 := by
      rw [pow_add]; norm_num; field_simp [(by positivity : (2 : ℝ) ^ κ ≠ 0)]
    have hge1 : 1 ≤ (2 : ℝ) ^ (κ + 2) * distInt φ := by
      calc (1 : ℝ) = (2 : ℝ) ^ (κ + 2) * (4 * (2 : ℝ) ^ κ)⁻¹ := hmul.symm
        _ ≤ (2 : ℝ) ^ (κ + 2) * distInt φ := mul_le_mul_of_nonneg_left hdist_lb (by positivity)
    linarith
  obtain ⟨i₀, hi₀_lt, hi₀_ge⟩ := hex
  have hdist_shift : (1 / 6 : ℝ) ≤ distInt (β + (2 : ℝ) ^ i₀ * φ) := by
    have htri : distInt ((2 : ℝ) ^ i₀ * φ) ≤ distInt (β + (2 : ℝ) ^ i₀ * φ) + |β| := by
      set m : ℤ := round (β + (2 : ℝ) ^ i₀ * φ)
      have h1 : distInt ((2 : ℝ) ^ i₀ * φ) ≤ |(2 : ℝ) ^ i₀ * φ - (m : ℝ)| :=
        distInt_le_abs_sub_int _ m
      have h2 : |(2 : ℝ) ^ i₀ * φ - (m : ℝ)| = |(β + (2 : ℝ) ^ i₀ * φ - (m : ℝ)) - β| := by ring_nf
      have h3 : |(β + (2 : ℝ) ^ i₀ * φ - (m : ℝ)) - β| ≤
          |β + (2 : ℝ) ^ i₀ * φ - (m : ℝ)| + |β| := abs_sub _ _
      exact h1.trans (h2 ▸ h3)
    linarith
  have hcos_le : |Real.cos (Real.pi * (β + (2 : ℝ) ^ i₀ * φ))| ≤ 9 / 10 := by
    rw [abs_cos_pi_eq_cos_pi_distInt]
    have hle1 : Real.cos (Real.pi * distInt (β + (2 : ℝ) ^ i₀ * φ)) ≤ Real.cos (Real.pi / 6) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi
      · positivity
      · have := distInt_le_half (β + (2 : ℝ) ^ i₀ * φ); nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    rw [Real.cos_pi_div_six] at hle1
    have hsq3 : Real.sqrt 3 / 2 ≤ 9 / 10 := by
      have : Real.sqrt 3 ≤ 9 / 5 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    exact hle1.trans hsq3
  have hprod_le : GammaL (κ + 3) β φ ≤ |Real.cos (Real.pi * (β + (2 : ℝ) ^ i₀ * φ))| := by
    unfold GammaL
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hi₀_lt)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (prod_le_one_nonneg ((Finset.range (κ + 3)).erase i₀)
        (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _))
  exact hprod_le.trans hcos_le

/-- Derivative bound for `G(φ) = (GammaL W β φ)² = ∏_{i < W} cos²(π (β + 2^i φ))`. -/
lemma hasDerivAt_GammaL_sq (W : ℕ) (β : ℝ) :
    ∃ G' : ℝ → ℝ, Continuous G' ∧
      (∀ φ, HasDerivAt (fun x => (GammaL W β x) ^ 2) (G' φ) φ) ∧
      (∀ φ, |G' φ| ≤ Real.pi * (2 : ℝ) ^ W) := by
  let g : ℕ → ℝ → ℝ := fun i x => (Real.cos (Real.pi * (β + (2 : ℝ) ^ i * x))) ^ 2
  let g' : ℕ → ℝ → ℝ := fun i x =>
    -(Real.pi * (2 : ℝ) ^ i * Real.sin (2 * Real.pi * (β + (2 : ℝ) ^ i * x)))
  have hG_eq : (fun x => (GammaL W β x) ^ 2) = fun x => ∏ i ∈ Finset.range W, g i x := by
    ext x; unfold GammaL
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl; intro i _
    simp [g, sq_abs]
  have hdg : ∀ i x, HasDerivAt (g i) (g' i x) x := by
    intro i x
    have h1 : HasDerivAt (fun t : ℝ => Real.pi * (β + (2 : ℝ) ^ i * t)) (Real.pi * (2 : ℝ) ^ i) x := by
      have h0 : HasDerivAt (fun t : ℝ => β + (2 : ℝ) ^ i * t) ((2 : ℝ) ^ i) x := by
        simpa using ((hasDerivAt_id x).const_mul ((2 : ℝ) ^ i)).const_add β
      simpa using h0.const_mul Real.pi
    have h2 : HasDerivAt (fun t : ℝ => Real.cos (Real.pi * (β + (2 : ℝ) ^ i * t)))
        (-Real.sin (Real.pi * (β + (2 : ℝ) ^ i * x)) * (Real.pi * (2 : ℝ) ^ i)) x :=
      h1.cos
    have h3 := h2.pow 2
    convert h3 using 1
    simp only [g']
    rw [show 2 * Real.pi * (β + (2 : ℝ) ^ i * x) = 2 * (Real.pi * (β + (2 : ℝ) ^ i * x)) by ring,
      Real.sin_two_mul]
    ring
  have hprod_deriv : ∀ (S : Finset ℕ) (φ : ℝ),
      HasDerivAt (fun x => ∏ i ∈ S, g i x)
        (∑ i ∈ S, g' i φ * ∏ j ∈ S.erase i, g j φ) φ := by
    intro S φ
    classical
    induction S using Finset.induction_on with
    | empty => simpa using hasDerivAt_const φ (1 : ℝ)
    | @insert a s ha ih =>
      have hfun : (fun x => ∏ i ∈ insert a s, g i x) = fun x => g a x * ∏ i ∈ s, g i x := by
        ext x; exact Finset.prod_insert ha
      rw [hfun]
      convert (hdg a φ).mul ih using 1
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro i hi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      have herase : (insert a s).erase i = insert a (s.erase i) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨h1, rfl | h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, h2⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨hne, Or.inl rfl⟩
          · exact ⟨h1, Or.inr h2⟩
      rw [herase, Finset.prod_insert (by simp [ha])]
      ring
  refine ⟨fun x => ∑ i ∈ Finset.range W, g' i x * ∏ j ∈ (Finset.range W).erase i, g j x,
    by unfold g g'; fun_prop, ?_, ?_⟩
  · intro φ
    rw [hG_eq]
    exact hprod_deriv (Finset.range W) φ
  · intro φ
    calc |∑ i ∈ Finset.range W, g' i φ * ∏ j ∈ (Finset.range W).erase i, g j φ|
        ≤ ∑ i ∈ Finset.range W, |g' i φ * ∏ j ∈ (Finset.range W).erase i, g j φ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range W, Real.pi * (2 : ℝ) ^ i := by
          apply Finset.sum_le_sum; intro i _
          rw [abs_mul]
          have h1 : |g' i φ| ≤ Real.pi * (2 : ℝ) ^ i := by
            simp only [g', abs_neg, abs_mul, abs_of_pos Real.pi_pos,
              abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ i)]
            exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
          have h2 : |∏ j ∈ (Finset.range W).erase i, g j φ| ≤ 1 := by
            rw [Finset.abs_prod]
            apply prod_le_one_nonneg ((Finset.range W).erase i) (fun _ _ => abs_nonneg _)
            intro j _
            simp only [g]
            rw [abs_of_nonneg (sq_nonneg _)]
            have hc := abs_le.mp (Real.abs_cos_le_one (Real.pi * (β + (2 : ℝ) ^ j * φ)))
            nlinarith
          exact mul_le_of_le_one_right (by positivity) h2 |>.trans h1
      _ = Real.pi * ∑ i ∈ Finset.range W, (2 : ℝ) ^ i := by rw [← Finset.mul_sum]
      _ ≤ Real.pi * (2 : ℝ) ^ W := by
          apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
          have hgeom : (∑ i ∈ Finset.range W, (2 : ℝ) ^ i) = (2 : ℝ) ^ W - 1 := by
            rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
          linarith

/-- Period-scaling identity for `1`-periodic continuous functions:
`∫_0^1 f(N * φ) dφ = ∫_0^1 f(ψ) dψ` for `N ≥ 1`. -/
lemma integral_comp_nat_mul_periodic {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f 1) :
    (∫ φ in (0 : ℝ)..1, f ((N : ℝ) * φ)) = ∫ ψ in (0 : ℝ)..1, f ψ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub := intervalIntegral.integral_comp_mul_left (f := f) (a := (0 : ℝ)) (b := 1) hNpos.ne'
  rw [mul_zero, mul_one] at hsub
  have hperN : ∀ k : ℕ, (∫ ψ in (0 : ℝ)..(k : ℝ), f ψ) = (k : ℝ) * ∫ ψ in (0 : ℝ)..1, f ψ := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf_cont.intervalIntegrable (0 : ℝ) (m : ℝ))
        (hf_cont.intervalIntegrable (m : ℝ) ((m + 1 : ℕ) : ℝ))).symm
      rw [hsplit, ih]
      have hshift : (∫ ψ in (m : ℝ)..((m + 1 : ℕ) : ℝ), f ψ) = ∫ ψ in (0 : ℝ)..1, f ψ := by
        have h1 := hf_per.intervalIntegral_add_eq (m : ℝ) 0
        simpa [Nat.cast_add, Nat.cast_one] using h1
      rw [hshift]; push_cast; ring
  rw [hsub, hperN N, smul_eq_mul, inv_mul_cancel_left₀ hNpos.ne']

/-- **Small-`κ` bound** for `S_dyadic L β κ`:
For `κ ≥ 1`, `|β| ≤ 1 / 100`, `W = 2 κ + 3`, `t = L / (2 W)`, `2 ≤ t`,
`S_dyadic L β κ ≤ (2 t) * (4 + 4 π t) * (9 / 10)^{2 t - 2}`. -/
theorem S_dyadic_small_bound {L κ : ℕ} (hκ : 1 ≤ κ) {β : ℝ} (hβ : |β| ≤ 1 / 100)
    (ht : 2 ≤ L / (2 * (2 * κ + 3))) :
    S_dyadic L β κ ≤
      (2 * ((L / (2 * (2 * κ + 3)) : ℕ) : ℝ)) *
        (4 + 4 * Real.pi * ((L / (2 * (2 * κ + 3)) : ℕ) : ℝ)) *
        (9 / 10 : ℝ) ^ (2 * (L / (2 * (2 * κ + 3))) - 2) := by
  set W₁ : ℕ := κ + 3
  set W : ℕ := 2 * κ + 3
  set t : ℕ := L / (2 * W)
  set Q : ℕ := 2 ^ κ
  have hQpos : (0 : ℝ) < Q := by positivity
  have h2tW_le : 2 * t * W ≤ L := by
    have h1 : t * (2 * W) ≤ L := Nat.div_mul_le_self L (2 * W)
    calc 2 * t * W = t * (2 * W) := by ring
      _ ≤ L := h1
  -- Step 1: Reduce S_dyadic to (2 * t) / Q * ∑_{y ∈ dyadicFracs κ} (GammaL W β y)^{2 t}
  have hS_le : S_dyadic L β κ ≤
      (2 * (t : ℝ)) * (Q : ℝ)⁻¹ * ∑ y ∈ dyadicFracs κ, (GammaL W β y) ^ (2 * t) := by
    unfold S_dyadic
    calc (∑ q ∈ (Finset.Ico Q (2 * Q)).filter Odd,
            ((q : ℝ))⁻¹ * ∑ h ∈ (Finset.Ico (1 : ℕ) q).filter (fun h => Nat.Coprime h q),
              GammaL L β ((h : ℝ) / (q : ℝ)))
        ≤ ∑ q ∈ (Finset.Ico Q (2 * Q)).filter Odd,
            ((Q : ℝ))⁻¹ * ∑ h ∈ (Finset.Ico (1 : ℕ) q).filter (fun h => Nat.Coprime h q),
              ∑ u ∈ Finset.range (2 * t), (GammaL W β ((2 : ℝ) ^ (u * W) * ((h : ℝ) / (q : ℝ)))) ^ (2 * t) := by
          apply Finset.sum_le_sum; intro q hq
          have hqge : Q ≤ q := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
          apply mul_le_mul (inv_anti₀ hQpos (by exact_mod_cast hqge))
            (Finset.sum_le_sum (fun h _ => GammaL_block_max h2tW_le (by omega) β _))
            (Finset.sum_nonneg (fun _ _ => GammaL_nonneg _ _ _)) (by positivity)
      _ = ((Q : ℝ))⁻¹ * ∑ q ∈ (Finset.Ico Q (2 * Q)).filter Odd,
            ∑ u ∈ Finset.range (2 * t),
              ∑ h ∈ (Finset.Ico (1 : ℕ) q).filter (fun h => Nat.Coprime h q),
                (GammaL W β ((2 : ℝ) ^ (u * W) * ((h : ℝ) / (q : ℝ)))) ^ (2 * t) := by
          rw [← Finset.mul_sum]
          apply congrArg (fun x => ((Q : ℝ))⁻¹ * x)
          apply Finset.sum_congr rfl; intro q _; exact Finset.sum_comm
      _ = ((Q : ℝ))⁻¹ * ∑ q ∈ (Finset.Ico Q (2 * Q)).filter Odd,
            (2 * (t : ℝ)) * ∑ h ∈ (Finset.Ico (1 : ℕ) q).filter (fun h => Nat.Coprime h q),
              (GammaL W β ((h : ℝ) / (q : ℝ))) ^ (2 * t) := by
          apply congrArg (fun x => ((Q : ℝ))⁻¹ * x)
          apply Finset.sum_congr rfl; intro q hq
          have hqodd := (Finset.mem_filter.mp hq).2
          simp_rw [sum_GammaL_pow_perm W t q _ hqodd β]
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
      _ = (2 * (t : ℝ)) * (Q : ℝ)⁻¹ * ∑ y ∈ dyadicFracs κ, (GammaL W β y) ^ (2 * t) := by
          rw [← Finset.mul_sum, dyadicFracs_sum_eq hκ (fun y => (GammaL W β y) ^ (2 * t))]; ring
  -- Step 2: Gallagher Sobolev on H(φ) = (GammaL W β φ)^{2 t} over I_Q
  obtain ⟨G', hG'_cont, hG'_deriv, hG'_le⟩ := hasDerivAt_GammaL_sq W β
  let H : ℝ → ℝ := fun φ => ((GammaL W β φ) ^ 2) ^ t
  let H' : ℝ → ℝ := fun φ => (t : ℝ) * ((GammaL W β φ) ^ 2) ^ (t - 1) * G' φ
  have hH_eq : ∀ φ, H φ = (GammaL W β φ) ^ (2 * t) := by
    intro φ; simp only [H, ← pow_mul]
  have hH_deriv : ∀ φ, HasDerivAt (fun x => (H x : ℂ)) ((H' φ : ℂ)) φ := by
    intro φ
    have h1 : HasDerivAt H (H' φ) φ := by
      have hd := (hG'_deriv φ).pow t
      convert hd using 1
    exact h1.ofReal_comp
  have hH'_cont : Continuous (fun φ => (H' φ : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((continuous_const.mul (((continuous_GammaL W β).pow 2).pow (t - 1))).mul hG'_cont)
  have hQ_ge2 : (2 : ℝ) ≤ Q := by
    have : 2 ≤ 2 ^ κ := Nat.le_self_pow (by omega) 2
    exact_mod_cast this
  have hIQ_le : (4 * (Q : ℝ))⁻¹ ≤ 1 - (4 * (Q : ℝ))⁻¹ := by
    have : (4 * (Q : ℝ))⁻¹ ≤ 1 / 8 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  have hgall := sum_finset_separated_gallagher
    (δ := (4 * ((2 : ℝ) ^ κ) ^ 2)⁻¹) (a := (4 * (Q : ℝ))⁻¹) (b := 1 - (4 * (Q : ℝ))⁻¹)
    (by positivity) hIQ_le (dyadicFracs κ)
    (dyadicFracs_separated hκ)
    (by simpa [Q] using dyadicFracs_mem_IQ hκ)
    hH_deriv hH'_cont
  have hnorm_H : ∀ φ, ‖(H φ : ℂ)‖ = (GammaL W β φ) ^ (2 * t) := by
    intro φ
    rw [Complex.norm_real, Real.norm_eq_abs, hH_eq, abs_of_nonneg (pow_nonneg (GammaL_nonneg W β φ) _)]
  have hnorm_H' : ∀ φ, ‖(H' φ : ℂ)‖ ≤ Real.pi * (t : ℝ) * (2 : ℝ) ^ W * (GammaL W β φ) ^ (2 * t - 2) := by
    intro φ
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hnn1 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hnn2 : (0 : ℝ) ≤ ((GammaL W β φ) ^ 2) ^ (t - 1) := pow_nonneg (sq_nonneg _) _
    dsimp only [H']
    rw [abs_mul, abs_mul, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
    have hpow : ((GammaL W β φ) ^ 2) ^ (t - 1) = (GammaL W β φ) ^ (2 * t - 2) := by
      rw [← pow_mul]; congr 1; omega
    rw [hpow]
    have hnn3 : 0 ≤ (t : ℝ) * (GammaL W β φ) ^ (2 * t - 2) := by
      exact mul_nonneg hnn1 (pow_nonneg (GammaL_nonneg W β φ) _)
    calc (t : ℝ) * (GammaL W β φ) ^ (2 * t - 2) * |G' φ|
        ≤ (t : ℝ) * (GammaL W β φ) ^ (2 * t - 2) * (Real.pi * (2 : ℝ) ^ W) :=
          mul_le_mul_of_nonneg_left (hG'_le φ) hnn3
      _ = Real.pi * (t : ℝ) * (2 : ℝ) ^ W * (GammaL W β φ) ^ (2 * t - 2) := by ring
  have hH_le_pow : ∀ φ, (GammaL W β φ) ^ (2 * t) ≤ (GammaL W β φ) ^ (2 * t - 2) := by
    intro φ
    exact pow_le_pow_of_le_one (GammaL_nonneg W β φ) (GammaL_le_one W β φ) (by omega)
  have hcont_pow : Continuous (fun φ => (GammaL W β φ) ^ (2 * t - 2)) :=
    (continuous_GammaL W β).pow (2 * t - 2)
  have hcont_H : Continuous (fun φ => (GammaL W β φ) ^ (2 * t)) :=
    (continuous_GammaL W β).pow (2 * t)
  have hI_sum : (∑ y ∈ dyadicFracs κ, (GammaL W β y) ^ (2 * t)) ≤
      (4 * (Q : ℝ) ^ 2 + (Real.pi / 2) * (t : ℝ) * (2 : ℝ) ^ W) *
        ∫ φ in (4 * (Q : ℝ))⁻¹..(1 - (4 * (Q : ℝ))⁻¹), (GammaL W β φ) ^ (2 * t - 2) := by
    simp_rw [hnorm_H] at hgall
    have h1 : (∫ φ in (4 * (Q : ℝ))⁻¹..(1 - (4 * (Q : ℝ))⁻¹), (GammaL W β φ) ^ (2 * t)) ≤
        ∫ φ in (4 * (Q : ℝ))⁻¹..(1 - (4 * (Q : ℝ))⁻¹), (GammaL W β φ) ^ (2 * t - 2) :=
      intervalIntegral.integral_mono_on hIQ_le (hcont_H.intervalIntegrable _ _)
        (hcont_pow.intervalIntegrable _ _) (fun φ _ => hH_le_pow φ)
    have h2 : (∫ φ in (4 * (Q : ℝ))⁻¹..(1 - (4 * (Q : ℝ))⁻¹), ‖(H' φ : ℂ)‖) ≤
        Real.pi * (t : ℝ) * (2 : ℝ) ^ W *
          ∫ φ in (4 * (Q : ℝ))⁻¹..(1 - (4 * (Q : ℝ))⁻¹), (GammaL W β φ) ^ (2 * t - 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hIQ_le (hH'_cont.norm.intervalIntegrable _ _)
        ((continuous_const.mul hcont_pow).intervalIntegrable _ _) (fun φ _ => hnorm_H' φ)
    have hinv_inv : ((4 * ((2 : ℝ) ^ κ) ^ 2)⁻¹)⁻¹ = 4 * (Q : ℝ) ^ 2 := by simp [Q]
    rw [hinv_inv] at hgall
    have hstep := hgall.trans (add_le_add
      (mul_le_mul_of_nonneg_left h1 (by positivity))
      (mul_le_mul_of_nonneg_left h2 (by norm_num)))
    linarith
  -- Step 3: Bound the integral over I_Q using GammaL W₁ ≤ 9/10 and Parseval
  have hI_IQ :
      (∫ φ in (4 * (Q : ℝ))⁻¹..(1 - (4 * (Q : ℝ))⁻¹), (GammaL W β φ) ^ (2 * t - 2)) ≤
      (9 / 10 : ℝ) ^ (2 * t - 2) * (Q : ℝ)⁻¹ := by
    have hpt_IQ : ∀ φ ∈ Set.Icc ((4 * (Q : ℝ))⁻¹) (1 - (4 * (Q : ℝ))⁻¹),
        (GammaL W β φ) ^ (2 * t - 2) ≤
        (9 / 10 : ℝ) ^ (2 * t - 2) * (GammaL κ β ((2 : ℝ) ^ W₁ * φ)) ^ 2 := by
      intro φ hφ
      have hW_split : W = W₁ + κ := by omega
      rw [hW_split, GammaL_split, mul_pow]
      have h1 : (GammaL W₁ β φ) ^ (2 * t - 2) ≤ (9 / 10 : ℝ) ^ (2 * t - 2) :=
        pow_le_pow_left₀ (GammaL_nonneg W₁ β φ)
          (GammaL_le_nine_tenths_on_IQ hκ hβ (by simpa [Q] using hφ.1) (by simpa [Q] using hφ.2)) _
      have h2 : (GammaL κ β ((2 : ℝ) ^ W₁ * φ)) ^ (2 * t - 2) ≤ (GammaL κ β ((2 : ℝ) ^ W₁ * φ)) ^ 2 :=
        pow_le_pow_of_le_one (GammaL_nonneg κ β _) (GammaL_le_one κ β _) (by omega)
      exact mul_le_mul h1 h2 (pow_nonneg (GammaL_nonneg κ β _) _) (by positivity)
    have hcont_gk : Continuous (fun φ => (GammaL κ β ((2 : ℝ) ^ W₁ * φ)) ^ 2) :=
      ((continuous_GammaL κ β).comp (continuous_const.mul continuous_id)).pow 2
    have hle1 : (∫ φ in (4 * (Q : ℝ))⁻¹..(1 - (4 * (Q : ℝ))⁻¹), (GammaL W β φ) ^ (2 * t - 2)) ≤
        ∫ φ in (4 * (Q : ℝ))⁻¹..(1 - (4 * (Q : ℝ))⁻¹),
          (9 / 10 : ℝ) ^ (2 * t - 2) * (GammaL κ β ((2 : ℝ) ^ W₁ * φ)) ^ 2 :=
      intervalIntegral.integral_mono_on hIQ_le (hcont_pow.intervalIntegrable _ _)
        ((continuous_const.mul hcont_gk).intervalIntegrable _ _) hpt_IQ
    have hle2 : (∫ φ in (4 * (Q : ℝ))⁻¹..(1 - (4 * (Q : ℝ))⁻¹),
          (GammaL κ β ((2 : ℝ) ^ W₁ * φ)) ^ 2) ≤
        ∫ φ in (0 : ℝ)..1, (GammaL κ β ((2 : ℝ) ^ W₁ * φ)) ^ 2 := by
      have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont_gk.intervalIntegrable 0 (4 * (Q : ℝ))⁻¹)
        (hcont_gk.intervalIntegrable (4 * (Q : ℝ))⁻¹ 1)).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont_gk.intervalIntegrable (4 * (Q : ℝ))⁻¹ (1 - (4 * (Q : ℝ))⁻¹))
        (hcont_gk.intervalIntegrable (1 - (4 * (Q : ℝ))⁻¹) 1)).symm
      have hnn1 : 0 ≤ ∫ φ in (0 : ℝ)..(4 * (Q : ℝ))⁻¹, (GammaL κ β ((2 : ℝ) ^ W₁ * φ)) ^ 2 :=
        intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
      have hnn2 : 0 ≤ ∫ φ in (1 - (4 * (Q : ℝ))⁻¹)..1, (GammaL κ β ((2 : ℝ) ^ W₁ * φ)) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith [(by positivity : (0 : ℝ) ≤ (4 * (Q : ℝ))⁻¹)])
          (fun _ _ => sq_nonneg _)
      linarith
    have hper : Function.Periodic (fun ψ => (GammaL κ β ψ) ^ 2) 1 := by
      intro ψ; simp only [show ψ + 1 = ψ + ((1 : ℤ) : ℝ) by norm_num, GammaL_add_int]
    have hscale : (∫ φ in (0 : ℝ)..1, (GammaL κ β ((2 : ℝ) ^ W₁ * φ)) ^ 2) =
        ∫ ψ in (0 : ℝ)..1, (GammaL κ β ψ) ^ 2 := by
      have h := integral_comp_nat_mul_periodic (N := 2 ^ W₁) Nat.one_le_two_pow
        ((continuous_GammaL κ β).pow 2) hper
      simpa using h
    rw [intervalIntegral.integral_const_mul] at hle1
    calc (∫ φ in (4 * (Q : ℝ))⁻¹..(1 - (4 * (Q : ℝ))⁻¹), (GammaL W β φ) ^ (2 * t - 2))
        ≤ (9 / 10 : ℝ) ^ (2 * t - 2) *
            ∫ φ in (4 * (Q : ℝ))⁻¹..(1 - (4 * (Q : ℝ))⁻¹), (GammaL κ β ((2 : ℝ) ^ W₁ * φ)) ^ 2 := hle1
      _ ≤ (9 / 10 : ℝ) ^ (2 * t - 2) * ∫ φ in (0 : ℝ)..1, (GammaL κ β ((2 : ℝ) ^ W₁ * φ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hle2 (by positivity)
      _ = (9 / 10 : ℝ) ^ (2 * t - 2) * (Q : ℝ)⁻¹ := by
            rw [hscale, integral_GammaL_sq]; simp [Q]
  -- Step 4: Combine all pieces
  have h2W : (2 : ℝ) ^ W = 8 * (Q : ℝ) ^ 2 := by
    simp only [W, Q, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_add, mul_comm 2 κ, pow_mul]; norm_num; ring
  have hcomb : (Q : ℝ)⁻¹ * ((4 * (Q : ℝ) ^ 2 + (Real.pi / 2) * (t : ℝ) * (2 : ℝ) ^ W) * (Q : ℝ)⁻¹) =
      4 + 4 * Real.pi * (t : ℝ) := by
    rw [h2W]; field_simp [hQpos.ne']; ring
  calc S_dyadic L β κ
      ≤ (2 * (t : ℝ)) * (Q : ℝ)⁻¹ * ∑ y ∈ dyadicFracs κ, (GammaL W β y) ^ (2 * t) := hS_le
    _ ≤ (2 * (t : ℝ)) * (Q : ℝ)⁻¹ *
          ((4 * (Q : ℝ) ^ 2 + (Real.pi / 2) * (t : ℝ) * (2 : ℝ) ^ W) *
            ((9 / 10 : ℝ) ^ (2 * t - 2) * (Q : ℝ)⁻¹)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hI_sum.trans (mul_le_mul_of_nonneg_left hI_IQ (by positivity))
    _ = (2 * (t : ℝ)) *
          ((Q : ℝ)⁻¹ * ((4 * (Q : ℝ) ^ 2 + (Real.pi / 2) * (t : ℝ) * (2 : ℝ) ^ W) * (Q : ℝ)⁻¹)) *
          (9 / 10 : ℝ) ^ (2 * t - 2) := by ring
    _ = (2 * (t : ℝ)) * (4 + 4 * Real.pi * (t : ℝ)) * (9 / 10 : ℝ) ^ (2 * t - 2) := by rw [hcomb]

/-! ## Section 4: Large-`κ` bound (`I_L_iter_bound` and `S_dyadic_large_bound`) -/

/-- `L¹` norm `I_L(β) = ∫_0^1 ‖S_L(β, φ)‖ dφ`. -/
noncomputable def I_L (L : ℕ) (β : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..1, ‖SL L β φ‖

lemma I_L_nonneg (L : ℕ) (β : ℝ) : 0 ≤ I_L L β :=
  intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)

lemma SL_eq_trigPoly (L : ℕ) (β : ℝ) :
    SL L β = DigitSums.D2Gem3aBernstein.trigPoly (2 ^ L)
      (fun m => if 0 ≤ m ∧ m < (2 ^ L : ℤ) then D2Gem3aCore.ee (β * (s m.toNat : ℝ)) else 0) := by
  ext φ
  unfold SL DigitSums.D2Gem3aBernstein.trigPoly
  have hsub : (Finset.range (2 ^ L)).image (fun x : ℕ => (x : ℤ)) ⊆ Finset.Icc (-((2 ^ L : ℕ) : ℤ)) ((2 ^ L : ℕ) : ℤ) := by
    intro m hm; rw [Finset.mem_image] at hm; obtain ⟨x, hx, rfl⟩ := hm
    rw [Finset.mem_range] at hx; rw [Finset.mem_Icc]
    have hxZ : (x : ℤ) < ((2 ^ L : ℕ) : ℤ) := by exact_mod_cast hx
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)]
    apply Finset.sum_congr rfl; intro x hx
    have hxlt : (x : ℤ) < (2 ^ L : ℤ) := by
      have : (x : ℤ) < ((2 ^ L : ℕ) : ℤ) := by exact_mod_cast Finset.mem_range.mp hx
      simpa using this
    have hcond : 0 ≤ (x : ℤ) ∧ (x : ℤ) < (2 ^ L : ℤ) := ⟨by omega, hxlt⟩
    simp only [hcond, and_self, ↓reduceIte, Int.toNat_natCast]
    change D2Gem3aCore.ee (β * (s x : ℝ) + φ * (x : ℝ)) =
      D2Gem3aCore.ee (β * (s x : ℝ)) * D2Gem3aCore.ee (((x : ℤ) : ℝ) * φ)
    rw [← D2Gem3aCore.ee_add]
    congr 1; push_cast; ring
  · intro m _ hnot
    have hneg : ¬ (0 ≤ m ∧ m < (2 ^ L : ℤ)) := by
      rintro ⟨h1, h2⟩
      apply hnot
      rw [Finset.mem_image]
      refine ⟨m.toNat, Finset.mem_range.mpr ?_, Int.toNat_of_nonneg h1⟩
      have h2' : m < ((2 ^ L : ℕ) : ℤ) := by simpa using h2
      omega
    simp only [hneg, ↓reduceIte, zero_mul]

/-- Large-`κ` Gallagher + Bernstein bound:
`S_dyadic L β κ ≤ (4 * 2^κ / 2^L + π / 2^κ) * I_L L β`. -/
theorem S_dyadic_large_bound {L κ : ℕ} (hκ : 1 ≤ κ) (β : ℝ) :
    S_dyadic L β κ ≤ (4 * (2 : ℝ) ^ κ / (2 : ℝ) ^ L + Real.pi / (2 : ℝ) ^ κ) * I_L L β := by
  set Q : ℝ := (2 : ℝ) ^ κ
  have hQpos : 0 < Q := by positivity
  let c : ℤ → ℂ := fun m => if 0 ≤ m ∧ m < (2 ^ L : ℤ) then D2Gem3aCore.ee (β * (s m.toNat : ℝ)) else 0
  have hSL_eq : ∀ φ, SL L β φ = DigitSums.D2Gem3aBernstein.trigPoly (2 ^ L) c φ :=
    fun φ => congrFun (SL_eq_trigPoly L β) φ
  have hS_le : S_dyadic L β κ ≤ Q⁻¹ * ((2 : ℝ) ^ L)⁻¹ * ∑ y ∈ dyadicFracs κ, ‖DigitSums.D2Gem3aBernstein.trigPoly (2 ^ L) c y‖ := by
    unfold S_dyadic
    calc (∑ q ∈ (Finset.Ico (2 ^ κ : ℕ) (2 * 2 ^ κ)).filter Odd,
            ((q : ℝ))⁻¹ * ∑ h ∈ (Finset.Ico (1 : ℕ) q).filter (fun h => Nat.Coprime h q),
              GammaL L β ((h : ℝ) / (q : ℝ)))
        ≤ ∑ q ∈ (Finset.Ico (2 ^ κ : ℕ) (2 * 2 ^ κ)).filter Odd,
            Q⁻¹ * ∑ h ∈ (Finset.Ico (1 : ℕ) q).filter (fun h => Nat.Coprime h q),
              ((2 : ℝ) ^ L)⁻¹ * ‖DigitSums.D2Gem3aBernstein.trigPoly (2 ^ L) c ((h : ℝ) / (q : ℝ))‖ := by
          apply Finset.sum_le_sum; intro q hq
          have hqge : 2 ^ κ ≤ q := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
          have hQq : Q ≤ (q : ℝ) := by change (2 : ℝ) ^ κ ≤ (q : ℝ); exact_mod_cast hqge
          apply mul_le_mul (inv_anti₀ hQpos hQq) _
            (Finset.sum_nonneg (fun _ _ => GammaL_nonneg _ _ _)) (by positivity)
          apply Finset.sum_le_sum; intro h _
          rw [← hSL_eq, norm_SL_eq, inv_mul_cancel_left₀ (by positivity)]
      _ = Q⁻¹ * ((2 : ℝ) ^ L)⁻¹ * ∑ y ∈ dyadicFracs κ, ‖DigitSums.D2Gem3aBernstein.trigPoly (2 ^ L) c y‖ := by
          simp_rw [← Finset.mul_sum]
          rw [← mul_assoc]
          congr 1
          exact dyadicFracs_sum_eq hκ (fun y => ‖DigitSums.D2Gem3aBernstein.trigPoly (2 ^ L) c y‖)
  have hmem01 : ∀ y ∈ dyadicFracs κ,
      (0 : ℝ) ≤ y - (4 * Q ^ 2)⁻¹ / 2 ∧ y + (4 * Q ^ 2)⁻¹ / 2 ≤ 1 := by
    intro y hy
    have h := dyadicFracs_mem_IQ hκ y hy
    constructor <;> linarith [(by positivity : (0 : ℝ) ≤ (4 * Q)⁻¹)]
  have hgall := sum_finset_separated_gallagher
    (δ := (4 * Q ^ 2)⁻¹) (a := (0 : ℝ)) (b := 1)
    (by positivity) (by norm_num) (dyadicFracs κ)
    (dyadicFracs_separated hκ) hmem01
    (DigitSums.D2Gem3aBernstein.hasDerivAt_trigPoly (2 ^ L) c)
    (by unfold DigitSums.D2Gem3aBernstein.trigPolyDeriv ee; fun_prop)
  have hbern := DigitSums.D2Gem3aBernstein.bernstein_L1 (N := 2 ^ L) Nat.one_le_two_pow c
  have hI_eq : (∫ φ in (0 : ℝ)..1, ‖DigitSums.D2Gem3aBernstein.trigPoly (2 ^ L) c φ‖) = I_L L β := by
    unfold I_L; exact intervalIntegral.integral_congr (fun φ _ => by rw [hSL_eq])
  rw [hI_eq] at hgall hbern
  have hbern' : (∫ φ in (0 : ℝ)..1, ‖DigitSums.D2Gem3aBernstein.trigPolyDeriv (2 ^ L) c φ‖) ≤
      2 * Real.pi * (2 : ℝ) ^ L * I_L L β := by
    simpa [Nat.cast_pow, Nat.cast_ofNat] using hbern
  have hinv_inv : ((4 * Q ^ 2)⁻¹)⁻¹ = 4 * Q ^ 2 := by simp
  rw [hinv_inv] at hgall
  calc S_dyadic L β κ
      ≤ Q⁻¹ * ((2 : ℝ) ^ L)⁻¹ * ∑ y ∈ dyadicFracs κ, ‖DigitSums.D2Gem3aBernstein.trigPoly (2 ^ L) c y‖ := hS_le
    _ ≤ Q⁻¹ * ((2 : ℝ) ^ L)⁻¹ * (4 * Q ^ 2 * I_L L β + (1 / 2 : ℝ) * (2 * Real.pi * (2 : ℝ) ^ L * I_L L β)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hgall.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbern' (by norm_num)))
    _ = (4 * Q / (2 : ℝ) ^ L + Real.pi / Q) * I_L L β := by
        field_simp [hQpos.ne', (by positivity : (2 : ℝ) ^ L ≠ 0)]

/-- Split `I_L L β` into `2^{B₀}` subintervals of `[0, 1]`. -/
lemma I_L_split_step {L B₀ : ℕ} (hge : B₀ ≤ L) (β : ℝ) :
    I_L L β =
      ∫ ψ in (0 : ℝ)..1,
        ((((2 ^ B₀ : ℕ) : ℝ))⁻¹ * ∑ c ∈ Finset.range (2 ^ B₀),
          ‖SL B₀ β (((c : ℝ) + ψ) / ((2 ^ B₀ : ℕ) : ℝ))‖) *
        ‖SL (L - B₀) β ψ‖ := by
  set N₀ : ℕ := 2 ^ B₀
  have hN₀pos : (0 : ℝ) < N₀ := by positivity
  have hSL_split : ∀ φ : ℝ, ‖SL L β φ‖ = ‖SL B₀ β φ‖ * ‖SL (L - B₀) β ((N₀ : ℝ) * φ)‖ := by
    intro φ
    rw [norm_SL_eq, norm_SL_eq, norm_SL_eq]
    conv_lhs => rw [show L = B₀ + (L - B₀) by omega]
    rw [GammaL_split, pow_add]
    simp only [N₀, Nat.cast_pow, Nat.cast_ofNat]; ring
  have hcont_SL : Continuous (fun φ => ‖SL L β φ‖) := (continuous_SL L β).norm
  have hsub_sum : ∀ k : ℕ,
      (∫ φ in (0 : ℝ)..((k : ℝ) / (N₀ : ℝ)), ‖SL L β φ‖) =
      ∑ c ∈ Finset.range k, ∫ φ in ((c : ℝ) / (N₀ : ℝ))..(((c + 1 : ℕ) : ℝ) / (N₀ : ℝ)), ‖SL L β φ‖ := by
    intro k
    induction k with
    | zero => simp
    | succ m ihk =>
      rw [Finset.sum_range_succ, ← ihk]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont_SL.intervalIntegrable _ _) (hcont_SL.intervalIntegrable _ _)).symm
  unfold I_L
  have h1 : (1 : ℝ) = (N₀ : ℝ) / (N₀ : ℝ) := (div_self hN₀pos.ne').symm
  conv_lhs => rw [h1]
  rw [hsub_sum N₀]
  have hsub_each : ∀ c ∈ Finset.range N₀,
      (∫ φ in ((c : ℝ) / (N₀ : ℝ))..(((c + 1 : ℕ) : ℝ) / (N₀ : ℝ)), ‖SL L β φ‖) =
      ∫ ψ in (0 : ℝ)..1, ((N₀ : ℝ))⁻¹ * ‖SL B₀ β (((c : ℝ) + ψ) / (N₀ : ℝ))‖ * ‖SL (L - B₀) β ψ‖ := by
    intro c _
    have hsub_aff := intervalIntegral.integral_comp_add_right
      (f := fun u => ‖SL L β (u / (N₀ : ℝ))‖) (a := (0 : ℝ)) (b := 1) (c : ℝ)
    have hsub_div := intervalIntegral.integral_comp_div
      (f := fun φ => ‖SL L β φ‖) (a := (c : ℝ)) (b := (c : ℝ) + 1) hN₀pos.ne'
    have hcomb : (∫ φ in ((c : ℝ) / (N₀ : ℝ))..(((c + 1 : ℕ) : ℝ) / (N₀ : ℝ)), ‖SL L β φ‖) =
        ((N₀ : ℝ))⁻¹ * ∫ ψ in (0 : ℝ)..1, ‖SL L β (((c : ℝ) + ψ) / (N₀ : ℝ))‖ := by
      have h1' : ((c + 1 : ℕ) : ℝ) = (c : ℝ) + 1 := by push_cast; ring
      rw [h1']
      have h3' : (∫ x in (c : ℝ)..((c : ℝ) + 1), ‖SL L β (x / (N₀ : ℝ))‖) =
          ∫ ψ in (0 : ℝ)..1, ‖SL L β (((c : ℝ) + ψ) / (N₀ : ℝ))‖ := by
        rw [zero_add, add_comm (1 : ℝ) (c : ℝ)] at hsub_aff
        rw [← hsub_aff]
        exact intervalIntegral.integral_congr (fun ψ _ => by rw [add_comm])
      rw [← h3']
      have h4' : (N₀ : ℝ) * (∫ φ in ((c : ℝ) / (N₀ : ℝ))..(((c : ℝ) + 1) / (N₀ : ℝ)), ‖SL L β φ‖) =
          ∫ x in (c : ℝ)..((c : ℝ) + 1), ‖SL L β (x / (N₀ : ℝ))‖ := by
        simpa [smul_eq_mul] using hsub_div.symm
      calc (∫ φ in ((c : ℝ) / (N₀ : ℝ))..(((c : ℝ) + 1) / (N₀ : ℝ)), ‖SL L β φ‖)
          = (N₀ : ℝ)⁻¹ * ((N₀ : ℝ) * ∫ φ in ((c : ℝ) / (N₀ : ℝ))..(((c : ℝ) + 1) / (N₀ : ℝ)), ‖SL L β φ‖) := by
            rw [inv_mul_cancel_left₀ hN₀pos.ne']
        _ = (N₀ : ℝ)⁻¹ * ∫ x in (c : ℝ)..((c : ℝ) + 1), ‖SL L β (x / (N₀ : ℝ))‖ := by rw [h4']
    rw [hcomb, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro ψ _; dsimp only
    rw [hSL_split, mul_assoc]
    have harg : (N₀ : ℝ) * (((c : ℝ) + ψ) / (N₀ : ℝ)) = ψ + ((c : ℤ) : ℝ) := by
      field_simp [hN₀pos.ne']; push_cast; ring
    have hperSL : ‖SL (L - B₀) β ((N₀ : ℝ) * (((c : ℝ) + ψ) / (N₀ : ℝ)))‖ = ‖SL (L - B₀) β ψ‖ := by
      rw [harg, norm_SL_eq, norm_SL_eq, GammaL_add_int]
    rw [hperSL]
  rw [Finset.sum_congr rfl hsub_each]
  have hsum_int : ∀ (S : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ c ∈ S, IntervalIntegrable (f c) volume 0 1) →
      (∑ c ∈ S, ∫ ψ in (0 : ℝ)..1, f c ψ) = ∫ ψ in (0 : ℝ)..1, ∑ c ∈ S, f c ψ := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert c s hc ihs =>
      intro hf
      simp_rw [Finset.sum_insert hc]
      have h1 := hf c (Finset.mem_insert_self c s)
      have h2 : IntervalIntegrable (fun ψ => ∑ j ∈ s, f j ψ) volume 0 1 := by
        have h2' := IntervalIntegrable.sum s (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        convert h2' using 1; ext ψ; simp [Finset.sum_apply]
      rw [intervalIntegral.integral_add h1 h2, ihs (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
  rw [hsum_int]
  · apply intervalIntegral.integral_congr; intro ψ _; dsimp only
    rw [Finset.mul_sum, Finset.sum_mul]
  · intro c _
    have hc1 : Continuous (fun ψ : ℝ => ‖SL B₀ β (((c : ℝ) + ψ) / (N₀ : ℝ))‖) :=
      (continuous_SL B₀ β).norm.comp ((continuous_const.add continuous_id).div_const _)
    have hc2 : Continuous (fun ψ : ℝ => ‖SL (L - B₀) β ψ‖) := (continuous_SL (L - B₀) β).norm
    exact ((continuous_const.mul hc1).mul hc2).intervalIntegrable 0 1

/-- Bound the shifted `L¹` average of `SL B₀ β` by `6 * B₀`. -/
lemma avg_SL_le_six_B0 {B₀ : ℕ} (hB₀ : 2 ≤ B₀) {β η : ℝ} (hβ : |β| ≤ η)
    (hη : 16 * η * (B₀ : ℝ) ^ 2 ≤ 1) {ψ : ℝ} (hψ : ψ ∈ Set.Icc (0 : ℝ) 1) :
    (((2 ^ B₀ : ℕ) : ℝ))⁻¹ * ∑ c ∈ Finset.range (2 ^ B₀),
      ‖SL B₀ β (((c : ℝ) + ψ) / ((2 ^ B₀ : ℕ) : ℝ))‖ ≤ 6 * (B₀ : ℝ) := by
  set N₀ : ℕ := 2 ^ B₀
  have hN₀pos : (0 : ℝ) < N₀ := by positivity
  have hψ' : ∀ ψ₀ : ℝ, 0 ≤ ψ₀ → ψ₀ < 1 →
      (((N₀ : ℝ))⁻¹ * ∑ c ∈ Finset.range N₀, ‖SL B₀ β (((c : ℝ) + ψ₀) / (N₀ : ℝ))‖) ≤ 6 * (B₀ : ℝ) := by
    intro ψ₀ h0 h1
    have heq : (((N₀ : ℝ))⁻¹ * ∑ c ∈ Finset.range N₀, ‖SL B₀ β (((c : ℝ) + ψ₀) / (N₀ : ℝ))‖) =
        anorm B₀ ψ₀ (fun x => D2Gem3aCore.ee (β * (s x : ℝ))) := by
      unfold anorm SL
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
      have hN₀eq : (N₀ : ℝ) = (2 : ℝ) ^ B₀ := by simp [N₀]
      rw [hN₀eq]
      congr 2
      apply Finset.sum_congr rfl; intro x _
      dsimp only
      rw [← D2Gem3aCore.ee_add]
      congr 1; ring
    rw [heq]
    have hbound := DigitSums.D2Gem3aAnorm.anorm_exp_digitSum_le hB₀ h0 h1 β
    have hexp_le : Real.exp (4 * Real.pi * |β| * (B₀ : ℝ) ^ 2) ≤ 3 := by
      have harg : 4 * Real.pi * |β| * (B₀ : ℝ) ^ 2 ≤ 1 := by
        have h1' : 4 * Real.pi * |β| * (B₀ : ℝ) ^ 2 ≤ 4 * Real.pi * η * (B₀ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ (by positivity)) (by positivity)
        have h2' : 4 * Real.pi * η * (B₀ : ℝ) ^ 2 ≤ 16 * η * (B₀ : ℝ) ^ 2 := by
          have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
          have hηnn : 0 ≤ η := le_trans (abs_nonneg β) hβ
          have hB2 : 0 ≤ η * (B₀ : ℝ) ^ 2 := by positivity
          calc 4 * Real.pi * η * (B₀ : ℝ) ^ 2 = (4 * Real.pi) * (η * (B₀ : ℝ) ^ 2) := by ring
            _ ≤ 16 * (η * (B₀ : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by linarith) hB2
            _ = 16 * η * (B₀ : ℝ) ^ 2 := by ring
        linarith
      exact (Real.exp_le_exp.mpr harg).trans (by linarith [Real.exp_one_lt_d9])
    have hB₀R : (2 : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hB₀
    calc anorm B₀ ψ₀ (fun x => D2Gem3aCore.ee (β * (s x : ℝ)))
        ≤ ((B₀ : ℝ) + 2) * Real.exp (4 * Real.pi * |β| * (B₀ : ℝ) ^ 2) := hbound
      _ ≤ ((B₀ : ℝ) + 2) * 3 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ 6 * (B₀ : ℝ) := by linarith
  by_cases hlt1 : ψ < 1
  · exact hψ' ψ hψ.1 hlt1
  · have hψ1 : ψ = 1 := le_antisymm hψ.2 (not_lt.mp hlt1)
    subst hψ1
    have hshift0 : (∑ c ∈ Finset.range N₀, ‖SL B₀ β (((c : ℝ) + 1) / (N₀ : ℝ))‖) =
        ∑ c ∈ Finset.range N₀, ‖SL B₀ β (((c : ℝ) + 0) / (N₀ : ℝ))‖ := by
      refine Finset.sum_bij (fun c _ => (c + 1) % N₀) ?_ ?_ ?_ ?_
      · intro c _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
      · intro c₁ hc₁ c₂ hc₂ heq
        have h1 := Finset.mem_range.mp hc₁; have h2 := Finset.mem_range.mp hc₂
        by_cases hc1' : c₁ + 1 = N₀ <;> by_cases hc2' : c₂ + 1 = N₀
        · omega
        · rw [hc1', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [hc2', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
      · intro d hd
        have hdlt := Finset.mem_range.mp hd
        by_cases hd0 : d = 0
        · subst hd0
          refine ⟨N₀ - 1, Finset.mem_range.mpr (by have : 1 ≤ N₀ := Nat.one_le_two_pow; omega), ?_⟩
          rw [Nat.sub_add_cancel (Nat.one_le_two_pow), Nat.mod_self]
        · exact ⟨d - 1, Finset.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hdlt]⟩
      · intro c hc
        have hclt := Finset.mem_range.mp hc
        by_cases hc1' : c + 1 = N₀
        · rw [hc1', Nat.mod_self]
          have harg : (((c : ℝ) + 1) / (N₀ : ℝ)) = ((0 : ℝ) + 0) / (N₀ : ℝ) + ((1 : ℤ) : ℝ) := by
            have : (c : ℝ) + 1 = (N₀ : ℝ) := by exact_mod_cast hc1'
            rw [this, div_self hN₀pos.ne']; norm_num
          rw [harg, norm_SL_eq, norm_SL_eq, GammaL_add_int]; simp
        · rw [Nat.mod_eq_of_lt (by omega)]; push_cast; simp
    rw [hshift0]
    exact hψ' 0 le_rfl (by norm_num)

/-- Iterative `L¹` norm bound: if `B₀ ≥ 2`, `|β| ≤ η`, and `16 η B₀² ≤ 1`, then
`I_L L β ≤ 2^{B₀} * (6 B₀)^{L / B₀}`. -/
theorem I_L_iter_bound {B₀ : ℕ} (hB₀ : 2 ≤ B₀) {β η : ℝ} (hβ : |β| ≤ η)
    (hη : 16 * η * (B₀ : ℝ) ^ 2 ≤ 1) :
    ∀ L : ℕ, I_L L β ≤ (2 : ℝ) ^ B₀ * (6 * (B₀ : ℝ)) ^ (L / B₀) := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    by_cases hlt : L < B₀
    · rw [Nat.div_eq_of_lt hlt, pow_zero, mul_one]
      unfold I_L
      calc (∫ φ in (0 : ℝ)..1, ‖SL L β φ‖)
          ≤ ∫ _φ in (0 : ℝ)..1, (2 : ℝ) ^ L := by
            apply intervalIntegral.integral_mono_on (by norm_num)
            · exact (continuous_SL L β).norm.intervalIntegrable 0 1
            · exact continuous_const.intervalIntegrable 0 1
            · intro φ _
              rw [norm_SL_eq]
              exact mul_le_of_le_one_right (by positivity) (GammaL_le_one L β φ)
        _ = (2 : ℝ) ^ L := by simp
        _ ≤ (2 : ℝ) ^ B₀ := pow_le_pow_right₀ (by norm_num) hlt.le
    · have hge : B₀ ≤ L := by omega
      have hstep_div : L / B₀ = (L - B₀) / B₀ + 1 := by
        have hB₀pos : 0 < B₀ := by omega
        have := Nat.div_eq_sub_div hB₀pos hge
        omega
      have hI_step : I_L L β ≤ 6 * (B₀ : ℝ) * I_L (L - B₀) β := by
        rw [I_L_split_step hge β]
        unfold I_L
        rw [← intervalIntegral.integral_const_mul]
        have hc_avg : Continuous (fun ψ : ℝ =>
            (((2 ^ B₀ : ℕ) : ℝ))⁻¹ * ∑ c ∈ Finset.range (2 ^ B₀),
              ‖SL B₀ β (((c : ℝ) + ψ) / ((2 ^ B₀ : ℕ) : ℝ))‖) :=
          continuous_const.mul (continuous_finset_sum_real (Finset.range (2 ^ B₀))
            (fun c ψ => ‖SL B₀ β (((c : ℝ) + ψ) / ((2 ^ B₀ : ℕ) : ℝ))‖) fun c _ =>
            (continuous_SL B₀ β).norm.comp ((continuous_const.add continuous_id).div_const _))
        have hc_tail : Continuous (fun ψ : ℝ => ‖SL (L - B₀) β ψ‖) := (continuous_SL (L - B₀) β).norm
        apply intervalIntegral.integral_mono_on (by norm_num)
        · exact (hc_avg.mul hc_tail).intervalIntegrable 0 1
        · exact (continuous_const.mul hc_tail).intervalIntegrable 0 1
        · intro ψ hψ
          exact mul_le_mul_of_nonneg_right (avg_SL_le_six_B0 hB₀ hβ hη hψ) (norm_nonneg _)
      have hih := ih (L - B₀) (by omega)
      rw [hstep_div, pow_succ]
      calc I_L L β ≤ 6 * (B₀ : ℝ) * I_L (L - B₀) β := hI_step
        _ ≤ 6 * (B₀ : ℝ) * ((2 : ℝ) ^ B₀ * (6 * (B₀ : ℝ)) ^ ((L - B₀) / B₀)) :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ = (2 : ℝ) ^ B₀ * ((6 * (B₀ : ℝ)) ^ ((L - B₀) / B₀) * (6 * (B₀ : ℝ))) := by ring

/-! ## Axiom audit -/

#print axioms sum_finset_separated_gallagher
#print axioms Ebeta_sum_le_dyadic
#print axioms S_dyadic_small_bound
#print axioms S_dyadic_large_bound
#print axioms I_L_iter_bound

end DigitSums.D2Gem3aResonantCore
