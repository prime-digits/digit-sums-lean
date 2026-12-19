import Mathlib
import DigitSums.H1A.ColumnOperand

/-!
# Per-coordinate slopes and exceptional slope pairs (`ColumnTwoSlope`)
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators ComplexConjugate

noncomputable section

lemma prog_avg_bound_gen {t₀ s L : ℕ} (hs : 0 < s) (hL : 0 < L) (Θ ε₀ : ℝ)
    (hε₀ : 0 < ε₀) (hd : ε₀ ≤ distInt ((s : ℝ) * Θ)) :
    ‖(∑ t ∈ progPiece t₀ s L, eC ((t : ℝ) * Θ)) / (progPiece t₀ s L).card‖ ≤
      1 / (2 * L * ε₀) := by
  rw [progPiece_card hs]
  have hinj : Set.InjOn (fun k => t₀ + s * k) (range L : Set ℕ) := fun k _ k' _ h => by
    have : s * k = s * k' := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left hs this
  unfold progPiece
  rw [sum_image (fun k hk k' hk' h => hinj hk hk' h)]
  have e : ∀ k ∈ range L, eC (((t₀ + s * k : ℕ) : ℝ) * Θ) =
      eC ((t₀ : ℝ) * Θ) * eC ((k : ℝ) * ((s : ℝ) * Θ)) := by
    intro k _; rw [← eC_add]; congr 1; push_cast; ring
  rw [sum_congr rfl e, ← mul_sum, norm_div, norm_mul, eC_norm, one_mul, Complex.norm_natCast]
  have hdne : distInt ((s : ℝ) * Θ) ≠ 0 := (lt_of_lt_of_le hε₀ hd).ne'
  have hb := (geom_sum_eC_bound L ((s : ℝ) * Θ)).2 hdne
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  rw [div_le_div_iff₀ hLr (by positivity)]
  calc ‖∑ k ∈ range L, eC ((k : ℝ) * ((s : ℝ) * Θ))‖ * (2 * L * ε₀)
      ≤ 1 / (2 * distInt ((s : ℝ) * Θ)) * (2 * L * ε₀) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
    _ ≤ 1 / (2 * ε₀) * (2 * L * ε₀) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = 1 * L := by field_simp

/-- **Equidistribution with per-coordinate multipliers** (component `j` observes `c_j t`). -/
theorem prog_binned_tv_gen {m : ℕ} (p q H H' ρ : Fin m → ℕ) (hpq : ∀ j, p j ≤ q j)
    (hH : ∀ j, 0 < H j) (hHQ : ∀ j, H j < 2 ^ q j)
    (hH' : ∀ j, 0 < H' j) (hH'R : ∀ j, H' j * 2 ^ (q j - p j) ≤ H j)
    (hρ : ∀ j, 0 < ρ j) (hρ7 : ∀ j, 7 * H' j * ρ j ≤ 2 ^ p j)
    {t₀ s L : ℕ} (hs : 0 < s) (hL : 0 < L) (c : Fin m → ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hgood : ∀ d : Fin m → ℤ, d ≠ 0 → (∀ j, |d j| < H j) →
      ε₀ ≤ distInt ((s : ℝ) * ∑ j, (d j : ℝ) * c j / 2 ^ q j)) :
    ∑ y ∈ Fintype.piFinset (fun j => range (2 ^ (q j - p j))),
      |(((progPiece t₀ s L).filter (fun t =>
          binVec (fun j => 2 ^ q j) (fun j => 2 ^ p j) (fun j => c j * t) = y)).card : ℝ) /
          (progPiece t₀ s L).card - ∏ j, (1 / ((2 ^ (q j - p j) : ℕ) : ℝ))| ≤
      tvBound (fun j => 2 ^ q j) H H' ρ (1 / (2 * L * ε₀)) := by
  unfold tvBound
  refine binned_tv_le (fun j => 2 ^ q j) (fun j => 2 ^ p j) (fun j => 2 ^ (q j - p j)) H H' ρ
    (fun j => show 2 ^ q j = 2 ^ p j * 2 ^ (q j - p j) by rw [← pow_add, Nat.add_sub_cancel' (hpq j)])
    (fun j => by positivity) (fun j => by positivity) hH hHQ hH' hH'R hρ hρ7
    (progPiece t₀ s L) (progPiece_nonempty hL) (fun t j => c j * t) _ (by positivity) ?_
  intro d hd hdH
  have e : ∀ t ∈ progPiece t₀ s L, eC (∑ j, (d j : ℝ) * ((c j * t : ℕ) : ℝ) / ((2 ^ q j : ℕ) : ℝ)) =
      eC ((t : ℝ) * ∑ j, (d j : ℝ) * c j / 2 ^ q j) := by
    intro t _; congr 1; rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; push_cast; ring
  rw [sum_congr rfl e]
  exact prog_avg_bound_gen hs hL _ ε₀ hε₀ (hgood d hd hdH)

/-- **Assigned block word with per-coordinate multipliers.** -/
theorem operand_condTV_gen {m : ℕ} (p q H H' ρ : Fin m → ℕ) (hpq : ∀ j, p j ≤ q j)
    (hH : ∀ j, 0 < H j) (hHQ : ∀ j, H j < 2 ^ q j)
    (hH' : ∀ j, 0 < H' j) (hH'R : ∀ j, H' j * 2 ^ (q j - p j) ≤ H j)
    (hρ : ∀ j, 0 < ρ j) (hρ7 : ∀ j, 7 * H' j * ρ j ≤ 2 ^ p j)
    {t₀ s L : ℕ} (hs : 0 < s) (hL : 0 < L) (c : Fin m → ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hgood : ∀ d : Fin m → ℤ, d ≠ 0 → (∀ j, |d j| < H j) →
      ε₀ ≤ distInt ((s : ℝ) * ∑ j, (d j : ℝ) * c j / 2 ^ q j))
    (j₀ : Fin m) {lo' hi' : ℕ} (hp : p j₀ ≤ lo') (hlh : lo' ≤ hi') (hq : hi' ≤ q j₀) :
    condTV (progPiece t₀ s L)
        (fun t => encZ j₀ (lo' - p j₀) (hi' - lo')
          (binVec (fun j => 2 ^ q j) (fun j => 2 ^ p j) (fun j => c j * t)))
        (fun t => ((((c j₀ * t) / 2 ^ lo') % 2 ^ (hi' - lo') : ℕ) : ZMod (2 ^ (hi' - lo')))) ≤
      2 * tvBound (fun j => 2 ^ q j) H H' ρ (1 / (2 * L * ε₀)) := by
  classical
  have : NeZero (2 ^ (hi' - lo')) := ⟨by positivity⟩
  set Y := Fintype.piFinset (fun j => range (2 ^ (q j - p j))) with hY
  have henc := encoding_ok (fun j => q j - p j) j₀ (lo' - p j₀) (hi' - lo') (by omega)
  have hV : ∀ t ∈ progPiece t₀ s L,
      binVec (fun j => 2 ^ q j) (fun j => 2 ^ p j) (fun j => c j * t) ∈ Y := by
    intro t _
    exact Fintype.mem_piFinset.2 fun j => mem_range.2 (binOf_lt (Q := 2 ^ q j) (P := 2 ^ p j)
      (R := 2 ^ (q j - p j)) (by rw [← pow_add, Nat.add_sub_cancel' (hpq j)]) (by positivity)
      (by positivity) _)
  have h1 := condTV_le_two_tv (progPiece t₀ s L) (progPiece_nonempty hL) Y
    (fun t => binVec (fun j => 2 ^ q j) (fun j => 2 ^ p j) (fun j => c j * t)) hV
    (encX j₀ (lo' - p j₀) (hi' - lo')) (encZ j₀ (lo' - p j₀) (hi' - lo'))
    (encW j₀ (lo' - p j₀) (hi' - lo')) henc.1 henc.2
  have h2 := prog_binned_tv_gen p q H H' ρ hpq hH hHQ hH' hH'R hρ hρ7 hs hL (t₀ := t₀) c ε₀ hε₀ hgood
  have hYc : (1 : ℝ) / Y.card = ∏ j, (1 / ((2 ^ (q j - p j) : ℕ) : ℝ)) := by
    rw [hY, Fintype.card_piFinset]; simp only [card_range]; push_cast
    rw [one_div, ← prod_inv_distrib]; simp
  rw [hYc] at h1
  have hX : (fun t => encX j₀ (lo' - p j₀) (hi' - lo')
      (binVec (fun j => 2 ^ q j) (fun j => 2 ^ p j) (fun j => c j * t))) =
      (fun t => ((((c j₀ * t) / 2 ^ lo') % 2 ^ (hi' - lo') : ℕ) : ZMod (2 ^ (hi' - lo')))) := by
    funext t
    unfold encX binVec binOf bget
    congr 1
    show (c j₀ * t) % 2 ^ q j₀ / 2 ^ p j₀ / 2 ^ (lo' - p j₀) % 2 ^ (hi' - lo') =
      (c j₀ * t) / 2 ^ lo' % 2 ^ (hi' - lo')
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hp]
    have e : 2 ^ q j₀ = 2 ^ lo' * 2 ^ (q j₀ - lo') := by rw [← pow_add]; congr 1; omega
    rw [e, Nat.mod_mul_right_div_self]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))
  rw [hX] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))

/-! ## Exceptional slope pairs -/

/-- Row count on `[A, 2A)` with an offset. -/
lemma exceptional_ico_count {A : ℕ} (hA : 1 ≤ A) {γ β ε₀ γlo γhi : ℝ} (hlo : 0 < γlo)
    (hl : γlo ≤ |γ|) (hh : |γ| ≤ γhi) (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1 / 2) :
    (((Ico A (2 * A)).filter (fun a : ℕ => distInt ((a : ℝ) * γ + β) ≤ ε₀)).card : ℝ) ≤
      6 * A * (γhi + 1 / A + ε₀ + ε₀ / (A * γlo)) := by
  have hγ0 : γ ≠ 0 := fun h => by rw [h, abs_zero] at hl; linarith
  have hcount := exceptional_row_count hA (β := γ * A + β) hγ0 hε0 hε1
  have himg : (Ico A (2 * A)).filter (fun a : ℕ => distInt ((a : ℝ) * γ + β) ≤ ε₀) =
      ((range A).filter (fun r : ℕ => distInt (γ * (r : ℝ) + (γ * A + β)) ≤ ε₀)).image
        (fun r => A + r) := by
    ext a
    simp only [mem_filter, mem_Ico, mem_image, mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨a - A, ⟨by omega, ?_⟩, by omega⟩
      have : ((a - A : ℕ) : ℝ) = (a : ℝ) - A := by rw [Nat.cast_sub h1]
      rw [this]; convert h3 using 2; ring
    · rintro ⟨r, ⟨hr, h3⟩, rfl⟩
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      convert h3 using 2; push_cast; ring
  rw [himg, card_image_of_injective _ (fun r r' h => by simpa using h)]
  have hAr0 : (0 : ℝ) < A := by exact_mod_cast hA
  rw [div_le_iff₀ hAr0] at hcount
  have hmono : 6 * (|γ| + 1 / (A : ℝ) + ε₀ + ε₀ / ((A : ℝ) * |γ|)) ≤
      6 * (γhi + 1 / A + ε₀ + ε₀ / (A * γlo)) := by
    have : ε₀ / ((A : ℝ) * |γ|) ≤ ε₀ / (A * γlo) :=
      div_le_div_of_nonneg_left hε0 (by positivity) (mul_le_mul_of_nonneg_left hl hAr0.le)
    linarith
  nlinarith

lemma card_filter_prod_le_left {P : ℕ × ℕ → Prop} [DecidablePred P] (I : Finset ℕ) (K : ℝ)
    (h : ∀ a' ∈ I, (((I.filter (fun a => P (a, a'))).card : ℕ) : ℝ) ≤ K) :
    ((((I ×ˢ I).filter P).card : ℕ) : ℝ) ≤ I.card * K := by
  rw [card_filter, sum_product_right]
  push_cast
  calc ∑ a' ∈ I, ∑ a ∈ I, (if P (a, a') then (1 : ℝ) else 0)
      ≤ ∑ _a' ∈ I, K := sum_le_sum fun a' ha' => by
        have := h a' ha'; rw [card_filter] at this; push_cast at this; exact this
    _ = I.card * K := by rw [sum_const, nsmul_eq_mul]

lemma card_filter_prod_le_right {P : ℕ × ℕ → Prop} [DecidablePred P] (I : Finset ℕ) (K : ℝ)
    (h : ∀ a ∈ I, (((I.filter (fun a' => P (a, a'))).card : ℕ) : ℝ) ≤ K) :
    ((((I ×ˢ I).filter P).card : ℕ) : ℝ) ≤ I.card * K := by
  rw [card_filter, sum_product]
  push_cast
  calc ∑ a ∈ I, ∑ a' ∈ I, (if P (a, a') then (1 : ℝ) else 0)
      ≤ ∑ _a ∈ I, K := sum_le_sum fun a ha => by
        have := h a ha; rw [card_filter] at this; push_cast at this; exact this
    _ = I.card * K := by rw [sum_const, nsmul_eq_mul]

/-- The two slope-frequencies of `d`: slope-`a` coordinates are those with `σ j`. -/
def slopeFreq {m : ℕ} (σ : Fin m → Bool) (q : Fin m → ℕ) (b : Bool) (d : Fin m → ℤ) : ℝ :=
  ∑ j, (if σ j = b then (d j : ℝ) / 2 ^ q j else 0)

lemma slopeFreq_bounds {m : ℕ} (σ : Fin m → Bool) (q H : Fin m → ℕ) (b : Bool)
    (hq : ∀ i j, σ i = σ j → q i = q j → i = j)
    (hsep : ∀ i j, σ i = σ j → q i < q j → 2 * m * H j * 2 ^ q i ≤ 2 ^ q j) (qmax : ℕ)
    (hqmax : ∀ j, q j ≤ qmax) (d : Fin m → ℤ) (hdH : ∀ j, |d j| < H j)
    (hdb : ∃ j, σ j = b ∧ d j ≠ 0) :
    1 / (2 : ℝ) ^ (qmax + 1) ≤ |slopeFreq σ q b d| ∧
      |slopeFreq σ q b d| ≤ ∑ j, (H j : ℝ) / 2 ^ q j := by
  set d' : Fin m → ℤ := fun j => if σ j = b then d j else 0 with hd'
  have hsum : slopeFreq σ q b d = ∑ j, (d' j : ℝ) / 2 ^ q j := by
    unfold slopeFreq; refine sum_congr rfl fun j _ => ?_
    simp only [hd']; split_ifs <;> simp
  have hd'H : ∀ j, |d' j| < H j := fun j => by
    simp only [hd']; split_ifs
    · exact hdH j
    · rw [abs_zero]; exact lt_of_le_of_lt (abs_nonneg _) (hdH j)
  have hsupp : ∀ j, d' j ≠ 0 → σ j = b := fun j h => by
    simp only [hd'] at h; split_ifs at h with hj
    · exact hj
    · exact absurd rfl h
  rw [hsum]
  refine ⟨freq_lower_supp q H d' (fun i j hi hj h => hq i j ((hsupp i hi).trans (hsupp j hj).symm) h)
    (fun i j hi hj h => hsep i j ((hsupp i hi).trans (hsupp j hj).symm) h) qmax hqmax ?_ hd'H,
    freq_upper q H d' hd'H⟩
  obtain ⟨j, hj, hdj⟩ := hdb
  intro h; have := congrFun h j; simp only [hd', hj, ite_true, Pi.zero_apply] at this
  exact hdj this

lemma sum_mul_slopes {m : ℕ} (σ : Fin m → Bool) (q : Fin m → ℕ) (a a' gg : ℕ) (d : Fin m → ℤ) :
    ∑ j, (d j : ℝ) * ((if σ j then a else a') * gg : ℕ) / 2 ^ q j =
      (gg : ℝ) * ((a : ℝ) * slopeFreq σ q true d + (a' : ℝ) * slopeFreq σ q false d) := by
  unfold slopeFreq
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  cases σ j <;> simp <;> ring

/-- **Exceptional slope pairs.**  Components `j` with `σ j` observe slope `a`, the others slope
`a'`; within each slope class the tops are distinct and separated.  The pairs
`(a, a') ∈ [A,2A)²` that are bad for some nonzero frequency of the box number at most
`∏_j 2H_j · A · 6A (γhi + 1/A + ε₀ + ε₀/(A γlo))`, `γlo = s·gg·2^{-(q_max+1)}`,
`γhi = s·gg·∑_j H_j 2^{-q_j}`. -/
theorem exceptional_pairs_box {m : ℕ} (σ : Fin m → Bool) (q H : Fin m → ℕ)
    (hq : ∀ i j, σ i = σ j → q i = q j → i = j)
    (hsep : ∀ i j, σ i = σ j → q i < q j → 2 * m * H j * 2 ^ q i ≤ 2 ^ q j) (qmax : ℕ)
    (hqmax : ∀ j, q j ≤ qmax) {A : ℕ} (hA : 1 ≤ A) (gg s : ℕ) (hg : 0 < gg) (hs : 0 < s)
    {ε₀ : ℝ} (hε0 : 0 ≤ ε₀) (hε1 : ε₀ ≤ 1 / 2) :
    ((((Ico A (2 * A) ×ˢ Ico A (2 * A)).filter (fun aa : ℕ × ℕ => ∃ d ∈ freqBox H,
        distInt ((s : ℝ) * ∑ j, (d j : ℝ) * ((if σ j then aa.1 else aa.2) * gg : ℕ) / 2 ^ q j)
          ≤ ε₀)).card : ℕ) : ℝ) ≤
      (∏ j, (2 * (H j : ℝ))) * (A * (6 * A * ((s : ℝ) * gg * ∑ j, (H j : ℝ) / 2 ^ q j + 1 / A +
        ε₀ + ε₀ / (A * ((s : ℝ) * gg / 2 ^ (qmax + 1)))))) := by
  classical
  set I := Ico A (2 * A)
  have hIc : I.card = A := by simp [I]; omega
  set K : ℝ := 6 * A * ((s : ℝ) * gg * ∑ j, (H j : ℝ) / 2 ^ q j + 1 / A + ε₀ +
    ε₀ / (A * ((s : ℝ) * gg / 2 ^ (qmax + 1))))
  have hsg : (0 : ℝ) < (s : ℝ) * gg := by positivity
  have hsub : (I ×ˢ I).filter (fun aa : ℕ × ℕ => ∃ d ∈ freqBox H,
        distInt ((s : ℝ) * ∑ j, (d j : ℝ) * ((if σ j then aa.1 else aa.2) * gg : ℕ) / 2 ^ q j)
          ≤ ε₀) ⊆
      (freqBox H).biUnion (fun d => (I ×ˢ I).filter (fun aa : ℕ × ℕ =>
        distInt ((s : ℝ) * ∑ j, (d j : ℝ) * ((if σ j then aa.1 else aa.2) * gg : ℕ) / 2 ^ q j)
          ≤ ε₀)) := by
    intro aa ha
    obtain ⟨ha1, d, hd, hd2⟩ := mem_filter.1 ha
    exact mem_biUnion.2 ⟨d, hd, mem_filter.2 ⟨ha1, hd2⟩⟩
  have hone : ∀ d ∈ freqBox H, ((((I ×ˢ I).filter (fun aa : ℕ × ℕ =>
        distInt ((s : ℝ) * ∑ j, (d j : ℝ) * ((if σ j then aa.1 else aa.2) * gg : ℕ) / 2 ^ q j)
          ≤ ε₀)).card : ℕ) : ℝ) ≤ A * K := by
    intro d hd
    obtain ⟨hd0, hdH⟩ := mem_freqBox.1 hd
    simp_rw [sum_mul_slopes]
    by_cases htrue : ∃ j, σ j = true ∧ d j ≠ 0
    · obtain ⟨hl, hh⟩ := slopeFreq_bounds σ q H true hq hsep qmax hqmax d hdH htrue
      have hl' : (s : ℝ) * gg / 2 ^ (qmax + 1) ≤ |(s : ℝ) * gg * slopeFreq σ q true d| := by
        rw [abs_mul, abs_of_pos hsg, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hl hsg.le
      have hh' : |(s : ℝ) * gg * slopeFreq σ q true d| ≤ (s : ℝ) * gg * ∑ j, (H j : ℝ) / 2 ^ q j := by
        rw [abs_mul, abs_of_pos hsg]; exact mul_le_mul_of_nonneg_left hh hsg.le
      rw [← hIc]
      refine card_filter_prod_le_left I K fun a' _ => ?_
      have := exceptional_ico_count hA (γ := (s : ℝ) * gg * slopeFreq σ q true d)
        (β := (s : ℝ) * gg * (a' * slopeFreq σ q false d))
        (γlo := (s : ℝ) * gg / 2 ^ (qmax + 1)) (γhi := (s : ℝ) * gg * ∑ j, (H j : ℝ) / 2 ^ q j)
        (by positivity) hl' hh' hε0 hε1
      refine le_of_eq_of_le ?_ this
      congr 2; ext a; simp only [mem_filter]
      rw [show (s : ℝ) * (gg * (a * slopeFreq σ q true d + a' * slopeFreq σ q false d)) =
        a * (s * gg * slopeFreq σ q true d) + s * gg * (a' * slopeFreq σ q false d) by ring]
    · have hfalse : ∃ j, σ j = false ∧ d j ≠ 0 := by
        by_contra hf; push Not at htrue hf
        exact hd0 (funext fun j => by
          cases h : σ j
          · exact hf j h
          · exact htrue j h)
      have hzero : slopeFreq σ q true d = 0 := by
        unfold slopeFreq; refine sum_eq_zero fun j _ => ?_
        split_ifs with h
        · push Not at htrue; rw [htrue j h]; simp
        · rfl
      obtain ⟨hl, hh⟩ := slopeFreq_bounds σ q H false hq hsep qmax hqmax d hdH hfalse
      have hl' : (s : ℝ) * gg / 2 ^ (qmax + 1) ≤ |(s : ℝ) * gg * slopeFreq σ q false d| := by
        rw [abs_mul, abs_of_pos hsg, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hl hsg.le
      have hh' : |(s : ℝ) * gg * slopeFreq σ q false d| ≤ (s : ℝ) * gg * ∑ j, (H j : ℝ) / 2 ^ q j := by
        rw [abs_mul, abs_of_pos hsg]; exact mul_le_mul_of_nonneg_left hh hsg.le
      rw [← hIc]
      refine card_filter_prod_le_right I K fun a _ => ?_
      have := exceptional_ico_count hA (γ := (s : ℝ) * gg * slopeFreq σ q false d) (β := 0)
        (γlo := (s : ℝ) * gg / 2 ^ (qmax + 1)) (γhi := (s : ℝ) * gg * ∑ j, (H j : ℝ) / 2 ^ q j)
        (by positivity) hl' hh' hε0 hε1
      refine le_of_eq_of_le ?_ this
      congr 2; ext a'; simp only [mem_filter, hzero]
      rw [show (s : ℝ) * (gg * (a * 0 + a' * slopeFreq σ q false d)) =
        a' * (s * gg * slopeFreq σ q false d) + 0 by ring]
  have hK : 0 ≤ K := by
    have : 0 ≤ (s : ℝ) * gg * ∑ j, (H j : ℝ) / 2 ^ q j := by positivity
    positivity
  calc _ ≤ (((freqBox H).biUnion (fun d => (I ×ˢ I).filter (fun aa : ℕ × ℕ =>
        distInt ((s : ℝ) * ∑ j, (d j : ℝ) * ((if σ j then aa.1 else aa.2) * gg : ℕ) / 2 ^ q j)
          ≤ ε₀))).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ d ∈ freqBox H, ((((I ×ˢ I).filter (fun aa : ℕ × ℕ =>
        distInt ((s : ℝ) * ∑ j, (d j : ℝ) * ((if σ j then aa.1 else aa.2) * gg : ℕ) / 2 ^ q j)
          ≤ ε₀)).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _d ∈ freqBox H, (A : ℝ) * K := sum_le_sum hone
    _ = (freqBox H).card * (A * K) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_freqBox_le H) (by positivity)

/-! ## Dyadic choice of the smoothing parameters -/

/-- With `H_j = 2^{2w_j+3g+3}`, `H'_j = 2^g`, `ρ_j = 2^{q_j-w_j-g-3}` (component `j` of width
`w_j` and top `q_j ≥ w_j+g+3`), the total-variation bound is
`m (10·2^{-g} + 8ε) + 2^{∑_j (2w_j+3g+3)} ε`. -/
lemma tvBound_pow2 {m : ℕ} (q w : Fin m → ℕ) (g : ℕ) (hq : ∀ j, w j + g + 3 ≤ q j) (ε : ℝ) :
    tvBound (fun j => 2 ^ q j) (fun j => 2 ^ (2 * w j + 3 * g + 3)) (fun _ => 2 ^ g)
        (fun j => 2 ^ (q j - w j - g - 3)) ε =
      m * (10 / 2 ^ g + 8 * ε) + 2 ^ (∑ j, (2 * w j + 3 * g + 3)) * ε := by
  unfold tvBound
  have hterm : ∀ j : Fin m, (((2 ^ q j : ℕ) : ℝ) ^ 2 /
      (8 * ((2 ^ (2 * w j + 3 * g + 3) : ℕ) : ℝ) * ((2 ^ (q j - w j - g - 3) : ℕ) : ℝ) ^ 2)) =
        1 / 2 ^ g := by
    intro j
    have e : q j = (q j - w j - g - 3) + w j + g + 3 := by have := hq j; omega
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    conv_lhs => rw [e]
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num]
    simp only [← pow_mul, ← pow_add]
    ring
  simp_rw [hterm]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [prod_pow_eq_pow_sum]
  ring

/-! ## One product on one progression piece -/

/-- **Column bound for one product on one piece**, from uniform conditional-TV bounds:
`|E F ∏ H| ≤ u + (2 (k+1) δ)^{1/2^{k+1}}`. -/
theorem column_piece_bound {t : ℕ} (mw : Fin t → ℕ) (k smax : ℕ) (asg : Fin (k + 1) → Fin t)
    (hcount : ∀ r, 2 ≤ sCount asg r ∧ sCount asg r ≤ smax)
    (S : Fin (k + 1) → Finset ℕ) (hS : ∀ i, (S i).Nonempty)
    (Z : Fin (k + 1) → ℕ → ℕ) (X : (i : Fin (k + 1)) → ℕ → ZMod (2 ^ mw (asg i)))
    (y : (Fin (k + 1) → ℕ) → Cyc mw)
    (hy : ∀ ω ω' : Fin (k + 1) → ℕ, (∀ i, Z i (ω i) = Z i (ω' i)) → y ω = y ω')
    (G : Cyc mw → ℂ) (hG : ∀ Y, ‖G Y‖ ≤ 1) (u : ℝ)
    (hu : ∀ s : Fin t → ℕ, (∀ r, 2 ≤ s r ∧ s r ≤ smax) → cartesianBoxNorm mw s G ≤ u)
    (H : Fin (k + 1) → (Fin (k + 1) → ℕ) → ℂ) (hH : NuisanceOK Z H) (δ : ℝ)
    (hδ : ∀ i, condTV (S i) (Z i) (X i) ≤ δ) :
    opAvgNorm S (specF mw asg X y G) H ≤
      u + (2 * ((k + 1 : ℕ) * δ)) ^ ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) := by
  have h := column_decoupling_u mw k smax asg hcount S hS Z X y hy G hG u hu H hH
  refine h.trans (add_le_add_right ?_ _)
  apply Real.rpow_le_rpow (mul_nonneg (by norm_num) (sum_nonneg fun i _ => condTV_nonneg _ _ _))
    _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc ∑ i, condTV (S i) (Z i) (X i) ≤ ∑ _i : Fin (k + 1), δ := sum_le_sum fun i _ => hδ i
    _ = (k + 1 : ℕ) * δ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end

end ColumnCS
