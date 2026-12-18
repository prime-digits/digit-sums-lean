import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.TypeIIDefs
import DigitSums.H1.AdditiveOrthogonality
import DigitSums.H1.HolderTwo

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace Step2GroupAux

/-- Convolution sum rewritten as a double sum over the supports. -/
theorem conv_sum (N : ℕ) (A B : Finset ℕ) (α β : ℕ → ℂ) (F : ℕ → ℂ)
    (hA : ∀ p, p ∉ A → α p = 0) (hB : ∀ m, m ∉ B → β m = 0)
    (hAB : ∀ p ∈ A, ∀ m ∈ B, p * m ∈ Finset.Icc 1 N) :
    ∑ n ∈ Finset.Icc 1 N, Spec.conv α β n * F n
      = ∑ p ∈ A, ∑ m ∈ B, α p * β m * F (p * m) := by
  rw [← Finset.sum_product' (f := fun p m => α p * β m * F (p * m))]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 * x.2)
    (t := Finset.Icc 1 N) (fun x hx => by
      rw [Finset.mem_product] at hx; exact hAB _ hx.1 _ hx.2)]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := by simp at hn; omega
  have hfib : ∀ x ∈ (A ×ˢ B).filter (fun x : ℕ × ℕ => x.1 * x.2 = n),
      α x.1 * β x.2 * F (x.1 * x.2) = α x.1 * β x.2 * F n := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [hx.2]
  rw [Finset.sum_congr rfl hfib, ← Finset.sum_mul]
  congr 1
  unfold Spec.conv
  rw [← Nat.sum_divisorsAntidiagonal (fun p m => α p * β m)]
  symm
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨hx.2, hn0⟩
  · intro x hx hx'
    rw [Nat.mem_divisorsAntidiagonal] at hx
    rw [Finset.mem_filter, Finset.mem_product] at hx'
    by_cases h1 : x.1 ∈ A
    · have h2 : x.2 ∉ B := fun h2 => hx' ⟨⟨h1, h2⟩, hx.1⟩
      rw [hB _ h2]; ring
    · rw [hA _ h1]; ring

theorem mem_dyadic_of (P : ℝ) (hP : 0 ≤ P) (p : ℕ) (h : P < p ∧ (p : ℝ) ≤ 2 * P) :
    p ∈ Spec.dyadic P := by
  unfold Spec.dyadic
  rw [Finset.mem_Ioc]
  exact ⟨(Nat.floor_lt hP).mpr h.1, Nat.le_floor h.2⟩

theorem dyadic_bounds (P : ℝ) (hP : 0 ≤ P) (p : ℕ) (hp : p ∈ Spec.dyadic P) :
    P < p ∧ (p : ℝ) ≤ 2 * P := by
  unfold Spec.dyadic at hp
  rw [Finset.mem_Ioc] at hp
  refine ⟨(Nat.floor_lt hP).mp hp.1, ?_⟩
  have h2 : (0 : ℝ) ≤ 2 * P := by linarith
  exact (Nat.le_floor_iff h2).mp hp.2

/-- Restricted sums of `twistG` as double sums over the dyadic supports. -/
theorem twist_sum (x P M : ℝ) (hP : 1 ≤ P) (hM : 1 ≤ M) (hPM : P * M ≤ x)
    (s : ℕ) (h : ℤ) (α β : ℕ → ℂ)
    (hα : ∀ p : ℕ, ¬ (P < p ∧ (p : ℝ) ≤ 2 * P) → α p = 0)
    (hβ : ∀ m : ℕ, ¬ (M < m ∧ (m : ℝ) ≤ 2 * M) → β m = 0)
    (c : ℕ → Prop) [DecidablePred c] :
    ∑ n ∈ Finset.Icc 1 ⌊4 * x⌋₊, (if c n then twistG α β h s n else 0)
      = ∑ p ∈ Spec.dyadic P, ∑ m ∈ Spec.dyadic M,
          if c (p * m) then α p * β m * Spec.e ((p : ℝ) * m * ((h : ℝ) / s)) else 0 := by
  have e1 : ∀ n ∈ Finset.Icc 1 ⌊4 * x⌋₊, (if c n then twistG α β h s n else 0)
      = Spec.conv α β n * (if c n then Spec.e ((h : ℝ) * n / s) else 0) := by
    intro n _
    unfold twistG
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e1]
  rw [conv_sum ⌊4 * x⌋₊ (Spec.dyadic P) (Spec.dyadic M) α β]
  · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · congr 2
      push_cast
      ring
    · simp
  · intro p hp
    exact hα p (fun h' => hp (mem_dyadic_of P (by linarith) p h'))
  · intro m hm
    exact hβ m (fun h' => hm (mem_dyadic_of M (by linarith) m h'))
  · intro p hp m hm
    have hp' := dyadic_bounds P (by linarith) p hp
    have hm' := dyadic_bounds M (by linarith) m hm
    rw [Finset.mem_Icc]
    have hp1 : 1 ≤ p := by
      have : (1 : ℝ) < p := by linarith [hp'.1]
      exact_mod_cast this.le
    have hm1 : 1 ≤ m := by
      have : (1 : ℝ) < m := by linarith [hm'.1]
      exact_mod_cast this.le
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    apply Nat.le_floor
    push_cast
    have h0p : (0 : ℝ) ≤ p := by positivity
    have h0m : (0 : ℝ) ≤ m := by positivity
    nlinarith [mul_le_mul hp'.2 hm'.2 h0m (by linarith)]

/-- The summand of `Ld`. -/
def W (α β : ℕ → ℂ) (P M : ℝ) (h : ℤ) (s : ℕ) (d q' j : ℕ) : ℝ :=
  ‖∑ m ∈ Spec.dyadic M, β m *
        ∑ p ∈ (Spec.dyadic P).filter (fun p : ℕ => Nat.Coprime p q' ∧ Nat.Coprime p d),
          α p * Spec.e ((p : ℝ) * m * ((h : ℝ) / s + (j : ℝ) / q'))‖

theorem W_nonneg (α β : ℕ → ℂ) (P M : ℝ) (h : ℤ) (s : ℕ) (d q' j : ℕ) :
    0 ≤ W α β P M h s d q' j := norm_nonneg _

theorem swap_eq (A B : Finset ℕ) (α β : ℕ → ℂ) (E : ℕ → ℕ → ℂ) :
    ∑ p ∈ A, α p * ∑ m ∈ B, β m * E p m = ∑ m ∈ B, β m * ∑ p ∈ A, α p * E p m := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => ?_
  ring

theorem inner_eq_gen (α β : ℕ → ℂ) (P M : ℝ) (h : ℤ) (s : ℕ) (d q' j : ℕ) (hd : 0 < d) :
    ‖∑ p ∈ (Spec.dyadic P).filter (fun p : ℕ => Nat.Coprime p (d * q')),
        α p * ∑ m ∈ Spec.dyadic M, β m *
          Spec.e ((p : ℝ) * m * ((h : ℝ) / s + ((d * j : ℕ) : ℝ) / ((d * q' : ℕ) : ℝ)))‖
      = W α β P M h s d q' j := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hfrac : ((d * j : ℕ) : ℝ) / ((d * q' : ℕ) : ℝ) = (j : ℝ) / q' := by
    push_cast
    exact mul_div_mul_left _ _ hd0
  have hfilt : (Spec.dyadic P).filter (fun p : ℕ => Nat.Coprime p (d * q'))
      = (Spec.dyadic P).filter (fun p : ℕ => Nat.Coprime p q' ∧ Nat.Coprime p d) := by
    apply Finset.filter_congr
    intro p _
    rw [Nat.coprime_mul_iff_right, and_comm]
  rw [hfilt, hfrac, swap_eq]
  rfl

/-- The `k`-th inner sum, in reduced form. -/
theorem inner_eq (α β : ℕ → ℂ) (P M : ℝ) (h : ℤ) (s : ℕ) (q k : ℕ) (hq : 1 ≤ q) :
    ‖∑ p ∈ (Spec.dyadic P).filter (fun p : ℕ => Nat.Coprime p q),
        α p * ∑ m ∈ Spec.dyadic M, β m * Spec.e ((p : ℝ) * m * ((h : ℝ) / s + (k : ℝ) / q))‖
      = W α β P M h s (Nat.gcd k q) (q / Nat.gcd k q) (k / Nat.gcd k q) := by
  have hdpos : 0 < Nat.gcd k q := Nat.gcd_pos_of_pos_right _ (by omega)
  have hq_eq : Nat.gcd k q * (q / Nat.gcd k q) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right k q)
  have hk_eq : Nat.gcd k q * (k / Nat.gcd k q) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k q)
  have H := inner_eq_gen α β P M h s (Nat.gcd k q) (q / Nat.gcd k q) (k / Nat.gcd k q) hdpos
  rw [hq_eq, hk_eq] at H
  exact H

/-- Per-modulus bound. -/
theorem per_q (x P M Q : ℝ) (hP : 1 ≤ P) (hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (hPM : P * M ≤ x) (s : ℕ) (h : ℤ) (α β : ℕ → ℂ)
    (hα : ∀ p : ℕ, ¬ (P < p ∧ (p : ℝ) ≤ 2 * P) → α p = 0)
    (hβ : ∀ m : ℕ, ¬ (M < m ∧ (m : ℝ) ≤ 2 * M) → β m = 0)
    (q a : ℕ) (hqQ : q ∈ Spec.dyadic Q) (ha : Nat.Coprime a q) :
    ‖Spec.Delta (twistG α β h s) 1 ⌊4 * x⌋₊ q a‖
      ≤ 2 / Q * ∑ k ∈ Finset.Ico 1 q,
          W α β P M h s (Nat.gcd k q) (q / Nat.gcd k q) (k / Nat.gcd k q) := by
  have hqb := dyadic_bounds Q (by linarith) q hqQ
  have hqR : (1 : ℝ) < q := by linarith [hqb.1]
  have hq : 1 ≤ q := by exact_mod_cast hqR.le
  have hD : Spec.Delta (twistG α β h s) 1 ⌊4 * x⌋₊ q a
      = (1 / (q : ℂ)) * ∑ k ∈ Finset.Ico 1 q,
        (Spec.e (-((k : ℝ) * a / q)) - ramanujan q k / (Nat.totient q : ℂ)) *
          ∑ p ∈ (Spec.dyadic P).filter (fun p : ℕ => Nat.Coprime p q),
            α p * ∑ m ∈ Spec.dyadic M, β m *
              Spec.e ((p : ℝ) * m * ((h : ℝ) / s + (k : ℝ) / q)) := by
    unfold Spec.Delta
    rw [twist_sum x P M hP hM hPM s h α β hα hβ (fun n => n ≡ a [MOD q]),
      twist_sum x P M hP hM hPM s h α β hα hβ (fun n => Nat.Coprime n q)]
    exact additive_orthogonality q hq a ha _ _ α β _
  have hnq : ‖(1 / (q : ℂ))‖ = 1 / (q : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  have hWnn : 0 ≤ ∑ k ∈ Finset.Ico 1 q,
      W α β P M h s (Nat.gcd k q) (q / Nat.gcd k q) (k / Nat.gcd k q) :=
    Finset.sum_nonneg fun k _ => W_nonneg _ _ _ _ _ _ _ _ _
  rw [hD, norm_mul, hnq]
  calc 1 / (q : ℝ) * ‖∑ k ∈ Finset.Ico 1 q,
        (Spec.e (-((k : ℝ) * a / q)) - ramanujan q k / (Nat.totient q : ℂ)) *
          ∑ p ∈ (Spec.dyadic P).filter (fun p : ℕ => Nat.Coprime p q),
            α p * ∑ m ∈ Spec.dyadic M, β m *
              Spec.e ((p : ℝ) * m * ((h : ℝ) / s + (k : ℝ) / q))‖
      ≤ 1 / (q : ℝ) * ∑ k ∈ Finset.Ico 1 q,
          2 * W α β P M h s (Nat.gcd k q) (q / Nat.gcd k q) (k / Nat.gcd k q) := by
        gcongr
        apply norm_sum_le_of_le
        intro k _
        rw [norm_mul]
        have hh := holder_two q hq k a
        rw [Int.cast_natCast, Int.cast_natCast] at hh
        exact mul_le_mul hh (le_of_eq (inner_eq α β P M h s q k hq)) (norm_nonneg _)
          (by norm_num)
    _ = 2 / (q : ℝ) * ∑ k ∈ Finset.Ico 1 q,
          W α β P M h s (Nat.gcd k q) (q / Nat.gcd k q) (k / Nat.gcd k q) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 2 / Q * ∑ k ∈ Finset.Ico 1 q,
          W α β P M h s (Nat.gcd k q) (q / Nat.gcd k q) (k / Nat.gcd k q) := by
        gcongr
        linarith [hqb.1]

/-- The reindexing `(q, k) ↦ (gcd k q, q / gcd, k / gcd)`. -/
theorem reindex (α β : ℕ → ℂ) (P M Q : ℝ) (hQ : 1 ≤ Q) (h : ℤ) (s : ℕ) :
    ∑ q ∈ Spec.dyadic Q, ∑ k ∈ Finset.Ico 1 q,
        W α β P M h s (Nat.gcd k q) (q / Nat.gcd k q) (k / Nat.gcd k q)
      ≤ ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊, Ld α β P M Q d h s := by
  set B := ⌊2 * Q⌋₊ with hB
  set U := Finset.range (B + 1) with hU
  have hQ0 : (0 : ℝ) ≤ Q := by linarith
  let C : ℕ → Finset ℕ := fun q' => (Finset.Ico 1 q').filter (fun j : ℕ => Nat.Coprime j q')
  let R : ℕ → Finset (ℕ × ℕ) := fun d =>
    (U ×ˢ U).filter (fun y => y.1 ∈ Spec.dyadic (Q / d) ∧ y.2 ∈ C y.1)
  let S : Finset (ℕ × ℕ) := (Spec.dyadic Q ×ˢ U).filter (fun x => x.2 ∈ Finset.Ico 1 x.1)
  let T : Finset (ℕ × ℕ × ℕ) := (Finset.Icc 1 B ×ˢ (U ×ˢ U)).filter (fun z => z.2 ∈ R z.1)
  let g : ℕ × ℕ → ℕ × ℕ × ℕ := fun x =>
    (Nat.gcd x.2 x.1, x.1 / Nat.gcd x.2 x.1, x.2 / Nat.gcd x.2 x.1)
  have hdyQ : ∀ q ∈ Spec.dyadic Q, q ≤ B := by
    intro q hq
    unfold Spec.dyadic at hq
    exact (Finset.mem_Ioc.mp hq).2
  have hLHS : ∑ q ∈ Spec.dyadic Q, ∑ k ∈ Finset.Ico 1 q,
        W α β P M h s (Nat.gcd k q) (q / Nat.gcd k q) (k / Nat.gcd k q)
      = ∑ x ∈ S, W α β P M h s (g x).1 (g x).2.1 (g x).2.2 := by
    symm
    apply Finset.sum_finset_product' S (Spec.dyadic Q) (fun q => Finset.Ico 1 q)
      (f := fun q k => W α β P M h s (Nat.gcd k q) (q / Nat.gcd k q) (k / Nat.gcd k q))
    intro x
    simp only [S, Finset.mem_filter, Finset.mem_product, U, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      have := hdyQ _ h1
      exact ⟨⟨h1, by omega⟩, h3⟩
  have hRHS : ∑ d ∈ Finset.Icc 1 B, Ld α β P M Q d h s
      = ∑ z ∈ T, W α β P M h s z.1 z.2.1 z.2.2 := by
    have step : ∀ d ∈ Finset.Icc 1 B, Ld α β P M Q d h s
        = ∑ y ∈ R d, W α β P M h s d y.1 y.2 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      symm
      apply Finset.sum_finset_product' (R d) (Spec.dyadic (Q / d)) C
        (f := fun q' j => W α β P M h s d q' j)
      intro y
      simp only [R, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨_, h2⟩; exact h2
      · rintro ⟨h1, h2⟩
        refine ⟨⟨?_, ?_⟩, h1, h2⟩
        · have hq' : y.1 ≤ ⌊2 * (Q / d)⌋₊ := by
            unfold Spec.dyadic at h1; exact (Finset.mem_Ioc.mp h1).2
          have hmono : ⌊2 * (Q / d)⌋₊ ≤ B := by
            apply Nat.floor_le_floor
            have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
            have : Q / d ≤ Q := div_le_self hQ0 hd1'
            linarith
          simp only [U, Finset.mem_range]; omega
        · have hq' : y.1 ≤ ⌊2 * (Q / d)⌋₊ := by
            unfold Spec.dyadic at h1; exact (Finset.mem_Ioc.mp h1).2
          have hmono : ⌊2 * (Q / d)⌋₊ ≤ B := by
            apply Nat.floor_le_floor
            have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
            have : Q / d ≤ Q := div_le_self hQ0 hd1'
            linarith
          have : y.2 < y.1 := by
            simp only [C, Finset.mem_filter, Finset.mem_Ico] at h2; exact h2.1.2
          simp only [U, Finset.mem_range]; omega
    rw [Finset.sum_congr rfl step]
    symm
    apply Finset.sum_finset_product' T (Finset.Icc 1 B) R
      (f := fun d y => W α β P M h s d y.1 y.2)
    intro z
    simp only [T, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      have h3' := h3
      simp only [R, Finset.mem_filter, Finset.mem_product] at h3'
      exact ⟨⟨h1, h3'.1⟩, h3⟩
  have hinj : Set.InjOn g S := by
    intro x _ y _ hxy
    simp only [g, Prod.mk.injEq] at hxy
    obtain ⟨h1, h2, h3⟩ := hxy
    have ex1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right x.2 x.1)
    have ex2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left x.2 x.1)
    have ey1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right y.2 y.1)
    have ey2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left y.2 y.1)
    apply Prod.ext
    · rw [← ex1, ← ey1, h2, h1]
    · rw [← ex2, ← ey2, h3, h1]
  have hsub : S.image g ⊆ T := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨q, k⟩ := x
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx
    obtain ⟨⟨hqQ, _⟩, hk1, hkq⟩ := hx
    have hqB := hdyQ q hqQ
    have hqb := dyadic_bounds Q hQ0 q hqQ
    have hq0 : 0 < q := by omega
    set d := Nat.gcd k q with hd
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ hq0
    have hdq : d ≤ q := Nat.gcd_le_right _ hq0
    have hdk : d ≤ k := Nat.gcd_le_left _ (by omega)
    have hq_eq : d * (q / d) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right k q)
    have hk_eq : d * (k / d) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k q)
    have hjq : k / d < q / d := by
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      rw [hq_eq, hk_eq]; exact hkq
    have hj1 : 1 ≤ k / d := Nat.div_pos hdk hdpos
    have hq'le : q / d ≤ q := Nat.div_le_self _ _
    have hcop : Nat.Coprime (k / d) (q / d) := Nat.coprime_div_gcd_div_gcd hdpos
    have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
    have hdR' : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hcast : ((q / d : ℕ) : ℝ) = (q : ℝ) / d := Nat.cast_div (Nat.gcd_dvd_right k q) hdR
    have hdy : q / d ∈ Spec.dyadic (Q / d) := by
      apply mem_dyadic_of (Q / d) (div_nonneg hQ0 hdR'.le)
      rw [hcast]
      constructor
      · exact div_lt_div_of_pos_right hqb.1 hdR'
      · rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hqb.2 hdR'.le
    simp only [g, T, R, C, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, U,
      Finset.mem_range, Finset.mem_Ico, ← hd]
    refine ⟨⟨⟨hdpos, by omega⟩, by omega, by omega⟩, ⟨by omega, by omega⟩, hdy, ⟨hj1, hjq⟩, hcop⟩
  rw [hLHS, hRHS, ← Finset.sum_image (f := fun z => W α β P M h s z.1 z.2.1 z.2.2) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun z _ _ => W_nonneg _ _ _ _ _ _ _ _ _)

end Step2GroupAux

theorem step2_group (x P M Q : ℝ) (hx : 2 ≤ x) (hP : 1 ≤ P) (hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (hPM : P * M ≤ x) (s : ℕ) (hs : 1 ≤ s) (h : ℤ) (α β : ℕ → ℂ)
    (hα : ∀ p : ℕ, ¬ (P < p ∧ (p : ℝ) ≤ 2 * P) → α p = 0)
    (hβ : ∀ m : ℕ, ¬ (M < m ∧ (m : ℝ) ≤ 2 * M) → β m = 0)
    (a : ℕ → ℕ) (ha : ∀ q, Nat.Coprime (a q) q) :
    ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (twistG α β h s) 1 ⌊4 * x⌋₊ q (a q)‖
      ≤ 2 / Q * ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊, Ld α β P M Q d h s := by
  calc ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (twistG α β h s) 1 ⌊4 * x⌋₊ q (a q)‖
      ≤ ∑ q ∈ Spec.dyadic Q, 2 / Q * ∑ k ∈ Finset.Ico 1 q,
          Step2GroupAux.W α β P M h s (Nat.gcd k q) (q / Nat.gcd k q) (k / Nat.gcd k q) :=
        Finset.sum_le_sum fun q hq =>
          Step2GroupAux.per_q x P M Q hP hM hQ hPM s h α β hα hβ q (a q) hq (ha q)
    _ = 2 / Q * ∑ q ∈ Spec.dyadic Q, ∑ k ∈ Finset.Ico 1 q,
          Step2GroupAux.W α β P M h s (Nat.gcd k q) (q / Nat.gcd k q) (k / Nat.gcd k q) := by
        rw [Finset.mul_sum]
    _ ≤ 2 / Q * ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊, Ld α β P M Q d h s := by
        have hQ0 : (0 : ℝ) ≤ 2 / Q := by positivity
        exact mul_le_mul_of_nonneg_left (Step2GroupAux.reindex α β P M Q hQ h s) hQ0

end DigitSums.H1
