import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace SelbergAPAux

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma mu_sum_divisors (n : ℕ) :
    ∑ i ∈ n.divisors, ((μ i : ℤ) : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  apply sum_congr rfl
  intro i _
  simp

lemma mu_sum_multiples {l n : ℕ} (hl : l ∣ n) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => l ∣ d), ((μ (n / d) : ℤ) : ℝ)
      = if n = l then 1 else 0 := by
  obtain ⟨m, rfl⟩ := hl
  have hl0 : l ≠ 0 := by rintro rfl; simp at hn
  have hm0 : m ≠ 0 := by rintro rfl; simp at hn
  have hlpos : 0 < l := Nat.pos_of_ne_zero hl0
  have hset : (l * m).divisors.filter (fun d => l ∣ d) = m.divisors.image (fun e => l * e) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_image]
    constructor
    · rintro ⟨⟨hd, -⟩, ⟨e, rfl⟩⟩
      exact ⟨e, ⟨Nat.dvd_of_mul_dvd_mul_left hlpos hd, hm0⟩, rfl⟩
    · rintro ⟨e, ⟨he, -⟩, rfl⟩
      exact ⟨⟨Nat.mul_dvd_mul_left l he, Nat.mul_ne_zero hl0 hm0⟩, dvd_mul_right l e⟩
  rw [hset, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hlpos h)]
  have h2 : ∀ e ∈ m.divisors, ((μ (l * m / (l * e)) : ℤ) : ℝ) = ((μ (m / e) : ℤ) : ℝ) := by
    intro e _
    rw [Nat.mul_div_mul_left _ _ hlpos]
  rw [sum_congr rfl h2, Nat.sum_div_divisors m (fun x => ((μ x : ℤ) : ℝ)), mu_sum_divisors]
  by_cases hm : m = 1
  · simp [hm]
  · have : l * m ≠ l := by
      intro h
      exact hm (Nat.eq_of_mul_eq_mul_left hlpos (h.trans (mul_one l).symm))
    simp [hm, this]

lemma inner_mu (P l l' : ℕ) (hP : P ≠ 0) (hl' : l' ∣ P) (c : ℝ) :
    ∑ d ∈ P.divisors, (if l ∣ d ∧ d ∣ l' then ((μ (l' / d) : ℤ) : ℝ) * c else 0)
      = c * (if l' = l then 1 else 0) := by
  rw [← sum_filter]
  have hl'0 : l' ≠ 0 := by rintro rfl; exact hP (Nat.eq_zero_of_zero_dvd hl')
  by_cases h : l ∣ l'
  · have hs : P.divisors.filter (fun d => l ∣ d ∧ d ∣ l') = l'.divisors.filter (fun d => l ∣ d) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨-, h1, h2⟩
        exact ⟨⟨h2, hl'0⟩, h1⟩
      · rintro ⟨⟨h2, -⟩, h1⟩
        exact ⟨⟨h2.trans hl', hP⟩, h1, h2⟩
    rw [hs, ← sum_mul, mu_sum_multiples h hl'0, mul_comm]
  · have hs : P.divisors.filter (fun d => l ∣ d ∧ d ∣ l') = ∅ := by
      rw [filter_eq_empty_iff]
      rintro d - ⟨h1, h2⟩
      exact h (h1.trans h2)
    have hne : l' ≠ l := by rintro rfl; exact h dvd_rfl
    simp [hs, hne]

variable (s : BoundingSieve)

/-- The support of the Selberg weights. -/
def Tset (D : ℝ) : Finset ℕ := s.prodPrimes.divisors.filter (fun l => (l : ℝ) ≤ D)

def Gs (D : ℝ) : ℝ := ∑ l ∈ Tset s D, s.selbergTerms l

def ys (D : ℝ) (l : ℕ) : ℝ :=
  if (l : ℝ) ≤ D then ((μ l : ℤ) : ℝ) * s.selbergTerms l / Gs s D else 0

def ws (D : ℝ) (d : ℕ) : ℝ :=
  (s.nu d)⁻¹ * ∑ l ∈ s.prodPrimes.divisors,
    if d ∣ l then ((μ (l / d) : ℤ) : ℝ) * ys s D l else 0

lemma g_pos {l : ℕ} (hl : l ∈ s.prodPrimes.divisors) : 0 < s.selbergTerms l :=
  BoundingSieve.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)

lemma one_mem_T {D : ℝ} (hD : 1 ≤ D) : 1 ∈ Tset s D := by
  simp only [Tset, mem_filter, Nat.mem_divisors, Nat.cast_one]
  exact ⟨⟨one_dvd _, BoundingSieve.prodPrimes_ne_zero⟩, hD⟩

lemma G_pos {D : ℝ} (hD : 1 ≤ D) : 0 < Gs s D := by
  apply sum_pos
  · intro l hl
    exact g_pos s (mem_filter.mp hl).1
  · exact ⟨1, one_mem_T s hD⟩

lemma nu_w {D : ℝ} {d : ℕ} (hd : d ∈ s.prodPrimes.divisors) :
    s.nu d * ws s D d = ∑ l ∈ s.prodPrimes.divisors,
      if d ∣ l then ((μ (l / d) : ℤ) : ℝ) * ys s D l else 0 := by
  rw [ws, ← mul_assoc, mul_inv_cancel₀ (BoundingSieve.nu_ne_zero (Nat.dvd_of_mem_divisors hd)),
    one_mul]

lemma claimA (D : ℝ) {l : ℕ} (hl : l ∈ s.prodPrimes.divisors) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * ws s D d else 0) = ys s D l := by
  have hP : s.prodPrimes ≠ 0 := BoundingSieve.prodPrimes_ne_zero
  calc (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * ws s D d else 0)
      = ∑ d ∈ s.prodPrimes.divisors, ∑ l' ∈ s.prodPrimes.divisors,
          (if l ∣ d ∧ d ∣ l' then ((μ (l' / d) : ℤ) : ℝ) * ys s D l' else 0) := by
        apply sum_congr rfl
        intro d hd
        by_cases h : l ∣ d
        · simp only [h, ite_true, true_and]
          rw [nu_w s hd]
        · simp [h]
    _ = ∑ l' ∈ s.prodPrimes.divisors, ∑ d ∈ s.prodPrimes.divisors,
          (if l ∣ d ∧ d ∣ l' then ((μ (l' / d) : ℤ) : ℝ) * ys s D l' else 0) := sum_comm
    _ = ∑ l' ∈ s.prodPrimes.divisors, ys s D l' * (if l' = l then 1 else 0) := by
        apply sum_congr rfl
        intro l' hl'
        exact inner_mu _ l l' hP (Nat.dvd_of_mem_divisors hl') _
    _ = ys s D l := by
        simp only [mul_ite, mul_one, mul_zero]
        rw [sum_ite_eq' _ _ _]
        simp [hl]

lemma mu_sq_real {l : ℕ} (hl : Squarefree l) : ((μ l : ℤ) : ℝ) ^ 2 = 1 := by
  exact_mod_cast moebius_sq_eq_one_of_squarefree hl

lemma mainSum_eq {D : ℝ} (hD : 1 ≤ D) :
    s.mainSum (BoundingSieve.lambdaSquared (ws s D)) = 1 / Gs s D := by
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hG := G_pos s hD
  calc ∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
        (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * ws s D d else 0) ^ 2
      = ∑ l ∈ s.prodPrimes.divisors,
          (if (l : ℝ) ≤ D then s.selbergTerms l / Gs s D ^ 2 else 0) := by
        apply sum_congr rfl
        intro l hl
        rw [claimA s D hl, ys]
        have hg := (g_pos s hl).ne'
        have hsq := BoundingSieve.squarefree_of_mem_divisors_prodPrimes hl
        split_ifs
        · rw [div_pow, mul_pow, mu_sq_real hsq]
          field_simp
        · simp
    _ = Gs s D / Gs s D ^ 2 := by
        rw [← sum_filter, ← sum_div]
        rfl
    _ = 1 / Gs s D := by
        field_simp

lemma ws_one {D : ℝ} (hD : 1 ≤ D) : ws s D 1 = 1 := by
  have hG := (G_pos s hD).ne'
  rw [ws, s.nu_mult.map_one, inv_one, one_mul]
  calc (∑ l ∈ s.prodPrimes.divisors,
        if 1 ∣ l then ((μ (l / 1) : ℤ) : ℝ) * ys s D l else 0)
      = ∑ l ∈ s.prodPrimes.divisors,
          (if (l : ℝ) ≤ D then s.selbergTerms l / Gs s D else 0) := by
        apply sum_congr rfl
        intro l hl
        have hsq := BoundingSieve.squarefree_of_mem_divisors_prodPrimes hl
        simp only [one_dvd, ite_true, Nat.div_one, ys]
        split_ifs
        · rw [← mul_div_assoc, ← mul_assoc, ← sq, mu_sq_real hsq, one_mul]
        · simp
    _ = Gs s D / Gs s D := by
        rw [← sum_filter, ← sum_div]
        rfl
    _ = 1 := div_self hG

lemma ws_zero_of_gt {D : ℝ} {d : ℕ} (hd : ¬ (d : ℝ) ≤ D) : ws s D d = 0 := by
  rw [ws]
  have : ∀ l ∈ s.prodPrimes.divisors,
      (if d ∣ l then ((μ (l / d) : ℤ) : ℝ) * ys s D l else 0) = 0 := by
    intro l hl
    split_ifs with h
    · have hl0 : l ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hl)
      have hdl : (d : ℝ) ≤ l := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hl0) h
      have : ¬ (l : ℝ) ≤ D := fun h' => hd (hdl.trans h')
      simp [ys, this]
    · rfl
  rw [sum_congr rfl this, sum_const_zero, mul_zero]

lemma ws_abs_le {D : ℝ} (hD : 1 ≤ D) {d : ℕ} (hd : d ∈ s.prodPrimes.divisors) :
    |ws s D d| ≤ 1 := by
  have hG := G_pos s hD
  have hP : s.prodPrimes ≠ 0 := BoundingSieve.prodPrimes_ne_zero
  have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
  have hnu := BoundingSieve.nu_pos_of_dvd_prodPrimes hdP
  set L := s.prodPrimes.divisors.filter (fun l => d ∣ l ∧ (l : ℝ) ≤ D) with hL
  set E := s.prodPrimes.divisors.filter (fun e => e ∣ d) with hE
  have h1 : |ws s D d| ≤ (s.nu d)⁻¹ * ∑ l ∈ L, s.selbergTerms l / Gs s D := by
    rw [ws, abs_mul, abs_inv, abs_of_pos hnu]
    gcongr
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [hL, sum_filter]
    apply sum_le_sum
    intro l hl
    have hg := (g_pos s hl).le
    by_cases h : d ∣ l
    · simp only [h, ite_true, true_and, ys]
      split_ifs
      · rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hg, abs_of_pos hG]
        have h1 : |((μ (l / d) : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        have h2 : |((μ l : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        have h3 : 0 ≤ s.selbergTerms l / Gs s D := div_nonneg hg hG.le
        calc |((μ (l / d) : ℤ) : ℝ)| * (|((μ l : ℤ) : ℝ)| * s.selbergTerms l / Gs s D)
            ≤ 1 * (1 * (s.selbergTerms l / Gs s D)) := by
              rw [mul_div_assoc]
              gcongr
          _ = s.selbergTerms l / Gs s D := by ring
      · simp
    · simp [h]
  have hcop : ∀ l ∈ L, Nat.Coprime (l / d) d := by
    intro l hl
    have hl' := mem_filter.mp hl
    have hsq := BoundingSieve.squarefree_of_mem_divisors_prodPrimes hl'.1
    apply Nat.coprime_of_squarefree_mul
    rwa [Nat.div_mul_cancel hl'.2.1]
  have h2 : ∀ l ∈ L, s.selbergTerms l = s.selbergTerms d * s.selbergTerms (l / d) := by
    intro l hl
    have := (BoundingSieve.selbergTerms_isMultiplicative (s := s)).map_mul_of_coprime (hcop l hl)
    rw [Nat.div_mul_cancel (mem_filter.mp hl).2.1] at this
    rw [this, mul_comm]
  have h3 : (s.nu d)⁻¹ * s.selbergTerms d = ∑ e ∈ E, s.selbergTerms e := by
    rw [hE, sum_filter, BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP,
      mul_comm]
  have h4 : ∑ e ∈ E, ∑ l ∈ L, s.selbergTerms e * s.selbergTerms (l / d) ≤ Gs s D := by
    have hmul : ∀ x ∈ E ×ˢ L, s.selbergTerms x.1 * s.selbergTerms (x.2 / d)
        = s.selbergTerms (x.1 * (x.2 / d)) := by
      rintro ⟨e, l⟩ hx
      rw [mem_product] at hx
      have he : e ∣ d := (mem_filter.mp hx.1).2
      have hc : Nat.Coprime e (l / d) := ((hcop l hx.2).coprime_dvd_right he).symm
      rw [(BoundingSieve.selbergTerms_isMultiplicative (s := s)).map_mul_of_coprime hc]
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * (x.2 / d)) (E ×ˢ L : Finset (ℕ × ℕ)) := by
      rintro ⟨e1, l1⟩ hx1 ⟨e2, l2⟩ hx2 hfx
      simp only [coe_product, Set.mem_prod, mem_coe] at hx1 hx2
      simp only at hfx
      have he1 : e1 ∣ d := (mem_filter.mp hx1.1).2
      have he2 : e2 ∣ d := (mem_filter.mp hx2.1).2
      have hg1 : Nat.gcd (e1 * (l1 / d)) d = e1 := by
        rw [Nat.Coprime.gcd_mul_right_cancel e1 (hcop l1 hx1.2), Nat.gcd_eq_left he1]
      have hg2 : Nat.gcd (e2 * (l2 / d)) d = e2 := by
        rw [Nat.Coprime.gcd_mul_right_cancel e2 (hcop l2 hx2.2), Nat.gcd_eq_left he2]
      have hee : e1 = e2 := by rw [← hg1, ← hg2, hfx]
      subst hee
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
      have he0 : 0 < e1 := Nat.pos_of_dvd_of_pos he1 hd0
      have hk : l1 / d = l2 / d := Nat.eq_of_mul_eq_mul_left he0 hfx
      have hl1 := (mem_filter.mp hx1.2).2.1
      have hl2 := (mem_filter.mp hx2.2).2.1
      rw [Prod.mk.injEq]
      refine ⟨rfl, ?_⟩
      rw [← Nat.div_mul_cancel hl1, ← Nat.div_mul_cancel hl2, hk]
    have hsub : (E ×ˢ L).image (fun x : ℕ × ℕ => x.1 * (x.2 / d)) ⊆ Tset s D := by
      intro n hn
      rw [mem_image] at hn
      obtain ⟨⟨e, l⟩, hx, rfl⟩ := hn
      rw [mem_product] at hx
      have he : e ∣ d := (mem_filter.mp hx.1).2
      have hl := mem_filter.mp hx.2
      have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl.1
      have hdvd : e * (l / d) ∣ l := by
        calc e * (l / d) ∣ d * (l / d) := Nat.mul_dvd_mul_right he _
          _ = l := Nat.mul_div_cancel' hl.2.1
      have hl0 : 0 < l := Nat.pos_of_mem_divisors hl.1
      simp only [Tset, mem_filter, Nat.mem_divisors]
      refine ⟨⟨hdvd.trans hlP, hP⟩, ?_⟩
      have : ((e * (l / d) : ℕ) : ℝ) ≤ l := by exact_mod_cast Nat.le_of_dvd hl0 hdvd
      exact this.trans hl.2.2
    calc ∑ e ∈ E, ∑ l ∈ L, s.selbergTerms e * s.selbergTerms (l / d)
        = ∑ x ∈ E ×ˢ L, s.selbergTerms (x.1 * (x.2 / d)) := by
          rw [sum_product]
          exact sum_congr rfl (fun e he => sum_congr rfl
            (fun l hl => hmul (e, l) (mem_product.mpr ⟨he, hl⟩)))
      _ = ∑ n ∈ (E ×ˢ L).image (fun x : ℕ × ℕ => x.1 * (x.2 / d)), s.selbergTerms n :=
          (sum_image hinj).symm
      _ ≤ Gs s D := by
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro i hi _
          exact (g_pos s (mem_filter.mp hi).1).le
  have h5 : (s.nu d)⁻¹ * ∑ l ∈ L, s.selbergTerms l / Gs s D
      = (∑ e ∈ E, ∑ l ∈ L, s.selbergTerms e * s.selbergTerms (l / d)) / Gs s D := by
    rw [← sum_mul_sum, ← h3, ← sum_div, sum_congr rfl h2, ← mul_sum]
    ring
  rw [h5] at h1
  exact h1.trans ((div_le_one hG).mpr h4)

lemma errSum_le (hrem : ∀ d ∈ s.prodPrimes.divisors, |s.rem d| ≤ 1) (w : ℕ → ℝ) :
    s.errSum (BoundingSieve.lambdaSquared w) ≤ (∑ d ∈ s.prodPrimes.divisors, |w d|) ^ 2 := by
  have hP : s.prodPrimes ≠ 0 := BoundingSieve.prodPrimes_ne_zero
  set DP := s.prodPrimes.divisors with hDP
  have hlam : ∀ d ∈ DP, |BoundingSieve.lambdaSquared w d| ≤
      ∑ d1 ∈ DP, ∑ d2 ∈ DP, if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
    intro d hd
    have hsub : d.divisors ⊆ DP := Nat.divisors_subset_of_dvd hP (Nat.dvd_of_mem_divisors hd)
    have hnn : ∀ d1 d2 : ℕ, 0 ≤ (if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0) := by
      intro d1 d2; split_ifs <;> positivity
    calc |BoundingSieve.lambdaSquared w d|
        ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
            if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
          unfold BoundingSieve.lambdaSquared
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d1 _ => ?_)
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d2 _ => ?_)
          split_ifs <;> simp [abs_mul]
      _ ≤ ∑ d1 ∈ DP, ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sum_nonneg fun _ _ => hnn _ _)
      _ ≤ _ := sum_le_sum fun d1 _ => sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hnn _ _)
  calc s.errSum (BoundingSieve.lambdaSquared w)
      ≤ ∑ d ∈ DP, |BoundingSieve.lambdaSquared w d| := by
        unfold BoundingSieve.errSum
        apply sum_le_sum
        intro d hd
        have := hrem d hd
        have h0 := abs_nonneg (BoundingSieve.lambdaSquared w d)
        nlinarith [abs_nonneg (s.rem d)]
    _ ≤ ∑ d ∈ DP, ∑ d1 ∈ DP, ∑ d2 ∈ DP, if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 :=
        sum_le_sum hlam
    _ = ∑ d1 ∈ DP, ∑ d2 ∈ DP, ∑ d ∈ DP, if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
        rw [sum_comm]; apply sum_congr rfl; intro _ _; rw [sum_comm]
    _ ≤ ∑ d1 ∈ DP, ∑ d2 ∈ DP, |w d1| * |w d2| := by
        apply sum_le_sum; intro d1 _; apply sum_le_sum; intro d2 _
        rw [sum_ite_eq']
        split_ifs
        · exact le_rfl
        · positivity
    _ = (∑ d ∈ DP, |w d|) ^ 2 := by rw [sq, sum_mul_sum]

theorem abstract_bound {D : ℝ} (hD : 1 ≤ D)
    (hrem : ∀ d ∈ s.prodPrimes.divisors, |s.rem d| ≤ 1) :
    s.siftedSum ≤ s.totalMass * (1 / Gs s D) + (⌊D⌋₊ : ℝ) ^ 2 := by
  have h := BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius (s := s)
    (BoundingSieve.lambdaSquared (ws s D))
    (BoundingSieve.upperMoebius_lambdaSquared _ (ws_one s hD))
  rw [mainSum_eq s hD] at h
  have hsum : ∑ d ∈ s.prodPrimes.divisors, |ws s D d| ≤ (⌊D⌋₊ : ℝ) := by
    calc ∑ d ∈ s.prodPrimes.divisors, |ws s D d| = ∑ d ∈ Tset s D, |ws s D d| := by
          rw [Tset, sum_filter]
          apply sum_congr rfl
          intro d _
          split_ifs with h
          · rfl
          · rw [ws_zero_of_gt s h, abs_zero]
      _ ≤ ∑ d ∈ Tset s D, (1:ℝ) := sum_le_sum fun d hd => ws_abs_le s hD (mem_filter.mp hd).1
      _ = ((Tset s D).card : ℝ) := by simp
      _ ≤ ((Finset.Icc 1 ⌊D⌋₊).card : ℝ) := by
          exact_mod_cast card_le_card (by
            intro d hd
            have hd' := mem_filter.mp hd
            rw [mem_Icc]
            exact ⟨Nat.pos_of_mem_divisors hd'.1, Nat.le_floor hd'.2⟩)
      _ = ⌊D⌋₊ := by simp
  have h0 : 0 ≤ ∑ d ∈ s.prodPrimes.divisors, |ws s D d| := sum_nonneg fun _ _ => abs_nonneg _
  have herr := (errSum_le s hrem (ws s D)).trans (pow_le_pow_left₀ h0 hsum 2)
  linarith

/-! ## The concrete sieve in an arithmetic progression -/

def Fset (q : ℕ) (D : ℝ) : Finset ℕ :=
  (range (⌊D⌋₊ + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ q)

def Pp (q : ℕ) (D : ℝ) : ℕ := ∏ p ∈ Fset q D, p

lemma Pp_squarefree (q : ℕ) (D : ℝ) : Squarefree (Pp q D) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp p' hp' hne
    have h1 := (mem_filter.mp hp).2.1
    have h2 := (mem_filter.mp hp').2.1
    show IsRelPrime p p'
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes h1 h2).mpr hne)
  · intro p hp
    exact (mem_filter.mp hp).2.1.prime.squarefree

lemma mem_F_of_prime_dvd {q : ℕ} {D : ℝ} {p : ℕ} (hp : p.Prime) (h : p ∣ Pp q D) :
    p ∈ Fset q D := by
  obtain ⟨a, ha, hpa⟩ := hp.prime.exists_mem_finset_dvd h
  have ha' := (mem_filter.mp ha).2.1
  rw [(Nat.prime_dvd_prime_iff_eq hp ha').mp hpa]
  exact ha

lemma coprime_of_dvd_P {q : ℕ} {D : ℝ} {d : ℕ} (hd : d ∣ Pp q D) : Nat.Coprime d q := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpq
  have := mem_F_of_prime_dvd hp (hpd.trans hd)
  exact (mem_filter.mp this).2.2 hpq

def nuInv : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩

lemma nuInv_apply (n : ℕ) : nuInv n = (n : ℝ)⁻¹ := rfl

lemma nuInv_mult : nuInv.IsMultiplicative := by
  constructor
  · simp [nuInv_apply]
  · intro m n _
    simp [nuInv_apply, mul_comm]

def sieve (X : ℝ) (q b : ℕ) (D : ℝ) : BoundingSieve where
  support := (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun m => m ≡ b [MOD q])
  prodPrimes := Pp q D
  prodPrimes_squarefree := Pp_squarefree q D
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := X / q
  nu := nuInv
  nu_mult := nuInv_mult
  nu_pos_of_prime := fun p hp _ => by
    rw [nuInv_apply]; exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp _ => by
    rw [nuInv_apply]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

lemma floor_bounds (Y : ℝ) (hY : 0 ≤ Y) (c N : ℕ) (hN : 0 < N) :
    ((⌊(((⌊Y⌋₊ : ℕ) : ℚ) - (c : ℚ)) / (N : ℚ)⌋ : ℤ) : ℝ) ≤ (Y - c) / N ∧
    (Y - c) / N - 1 < ((⌊(((⌊Y⌋₊ : ℕ) : ℚ) - (c : ℚ)) / (N : ℚ)⌋ : ℤ) : ℝ) := by
  set t : ℤ := ⌊(((⌊Y⌋₊ : ℕ) : ℚ) - (c : ℚ)) / (N : ℚ)⌋ with ht
  have hN' : (0:ℚ) < N := by exact_mod_cast hN
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hM : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY
  have hM2 : Y < ⌊Y⌋₊ + 1 := Nat.lt_floor_add_one Y
  have ht1 : (t : ℚ) ≤ ((⌊Y⌋₊:ℚ) - c) / N := Int.floor_le _
  have ht2 : ((⌊Y⌋₊:ℚ) - c) / N < t + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hN'] at ht1
  rw [div_lt_iff₀ hN'] at ht2
  have ht1z : t * (N : ℤ) ≤ ((⌊Y⌋₊ : ℕ) : ℤ) - (c : ℤ) := by exact_mod_cast ht1
  have ht2z : ((⌊Y⌋₊ : ℕ) : ℤ) - (c : ℤ) < (t + 1) * (N : ℤ) := by exact_mod_cast ht2
  have ht2z' : ((⌊Y⌋₊ : ℕ) : ℤ) - (c : ℤ) + 1 ≤ (t + 1) * (N : ℤ) := ht2z
  have ht1r : (t : ℝ) * N ≤ (⌊Y⌋₊ : ℝ) - c := by exact_mod_cast ht1z
  have ht2r : (⌊Y⌋₊ : ℝ) - c + 1 ≤ ((t : ℝ) + 1) * N := by exact_mod_cast ht2z'
  constructor
  · rw [le_div_iff₀ hNr]; linarith
  · rw [div_sub_one hNr.ne', div_lt_iff₀ hNr]; linarith

lemma count_ap (X : ℝ) (hX : 0 ≤ X) (c N : ℕ) (hN : 0 < N) :
    |(((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun m => m ≡ c [MOD N])).card : ℝ) - X / N| ≤ 1 := by
  have h := Nat.Ioc_filter_modEq_card ⌊X⌋₊ ⌊2 * X⌋₊ hN c
  obtain ⟨hu1, hu2⟩ := floor_bounds (2 * X) (by linarith) c N hN
  obtain ⟨hv1, hv2⟩ := floor_bounds X hX c N hN
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have key : (2 * X - c) / N - (X - c) / N = X / N := by field_simp; ring
  have hXN : 0 ≤ X / N := div_nonneg hX hNr.le
  have hc : (((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun m => m ≡ c [MOD N])).card : ℝ)
      = max (((⌊(((⌊2 * X⌋₊ : ℕ) : ℚ) - (c : ℚ)) / (N : ℚ)⌋ : ℤ) : ℝ)
          - ((⌊(((⌊X⌋₊ : ℕ) : ℚ) - (c : ℚ)) / (N : ℚ)⌋ : ℤ) : ℝ)) 0 := by
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    simp only [Int.cast_natCast] at h'
    rw [h']
    push_cast
    rfl
  rw [hc, abs_le]
  constructor
  · have := le_max_left (((⌊(((⌊2 * X⌋₊ : ℕ) : ℚ) - (c : ℚ)) / (N : ℚ)⌋ : ℤ) : ℝ)
          - ((⌊(((⌊X⌋₊ : ℕ) : ℚ) - (c : ℚ)) / (N : ℚ)⌋ : ℤ) : ℝ)) 0
    linarith
  · have : max (((⌊(((⌊2 * X⌋₊ : ℕ) : ℚ) - (c : ℚ)) / (N : ℚ)⌋ : ℤ) : ℝ)
          - ((⌊(((⌊X⌋₊ : ℕ) : ℚ) - (c : ℚ)) / (N : ℚ)⌋ : ℤ) : ℝ)) 0 ≤ X / N + 1 :=
      max_le (by linarith) (by linarith)
    linarith

lemma rem_le (X : ℝ) (hX : 0 ≤ X) (q b : ℕ) (hq : 1 ≤ q) (D : ℝ) :
    ∀ d ∈ (sieve X q b D).prodPrimes.divisors, |(sieve X q b D).rem d| ≤ 1 := by
  intro d hd
  have hdP : d ∣ Pp q D := Nat.dvd_of_mem_divisors hd
  have hcop : Nat.Coprime q d := (coprime_of_dvd_P hdP).symm
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  obtain ⟨c, hc⟩ : ∃ c, ∀ m, (m ≡ b [MOD q] ∧ d ∣ m) ↔ m ≡ c [MOD q * d] := by
    let k := Nat.chineseRemainder hcop b 0
    refine ⟨k, fun m => ?_⟩
    have hk1 : (k : ℕ) ≡ b [MOD q] := k.2.1
    have hk2 : (k : ℕ) ≡ 0 [MOD d] := k.2.2
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans hk1.symm, (Nat.modEq_zero_iff_dvd.mpr h2).trans hk2.symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans hk1, Nat.modEq_zero_iff_dvd.mp (h2.trans hk2)⟩
  have hset : ((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun m => m ≡ b [MOD q])).filter (fun m => d ∣ m)
      = (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun m => m ≡ c [MOD q * d]) := by
    rw [filter_filter]
    exact filter_congr (fun m _ => hc m)
  have hms : (sieve X q b D).multSum d
      = (((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun m => m ≡ c [MOD q * d])).card : ℝ) := by
    rw [← hset]
    simp only [BoundingSieve.multSum, sieve]
    rw [sum_boole]
  have hcnt := count_ap X hX c (q * d) (Nat.mul_pos hq hd0)
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  have heq : (sieve X q b D).rem d
      = (((Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun m => m ≡ c [MOD q * d])).card : ℝ)
        - X / ((q * d : ℕ) : ℝ) := by
    rw [BoundingSieve.rem, hms]
    have : (sieve X q b D).nu d * (sieve X q b D).totalMass = X / ((q * d : ℕ) : ℝ) := by
      show nuInv d * (X / q) = _
      rw [nuInv_apply, Nat.cast_mul]
      field_simp
    rw [this]
  rw [heq]
  exact hcnt

open Classical in
lemma card_le_sifted (X : ℝ) (q b : ℕ) (D z : ℝ) (hD0 : 0 ≤ D) (hDz : D ≤ z) :
    (((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter
        (fun m : ℕ => m ≡ b [MOD q] ∧ ∀ p : ℕ, p.Prime → p ∣ m → z < p)).card : ℝ)
      ≤ (sieve X q b D).siftedSum := by
  unfold BoundingSieve.siftedSum
  show _ ≤ ∑ d ∈ (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun m => m ≡ b [MOD q]),
    if Nat.Coprime (Pp q D) d then (1:ℝ) else 0
  rw [sum_boole, filter_filter]
  exact_mod_cast card_le_card (by
    intro m hm
    simp only [mem_filter] at hm ⊢
    refine ⟨hm.1, hm.2.1, ?_⟩
    apply Nat.coprime_of_dvd
    intro p hp hpP hpm
    have hF := mem_filter.mp (mem_F_of_prime_dvd hp hpP)
    have hpN : p ≤ ⌊D⌋₊ := Nat.lt_succ_iff.mp (mem_range.mp hF.1)
    have hpD : (p : ℝ) ≤ D := (Nat.cast_le.mpr hpN).trans (Nat.floor_le hD0)
    have := hm.2.2 p hp hpm
    linarith)

lemma inv_lt_one_prime {p : ℕ} (hp : p.Prime) : (p : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

lemma euler_bound (S W : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hW : ∀ w ∈ W, ∀ p, p.Prime → p ∣ w → p ∈ S) :
    ∑ w ∈ W, (w : ℝ)⁻¹ ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
  classical
  have hf1 : (fun n : ℕ => (n : ℝ)⁻¹) 1 = 1 := by simp
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n →
      (fun n : ℕ => (n : ℝ)⁻¹) (m * n)
        = (fun n : ℕ => (n : ℝ)⁻¹) m * (fun n : ℕ => (n : ℝ)⁻¹) n := by
    intro m n _; simp [mul_comm]
  have hsum : ∀ {p : ℕ}, p.Prime →
      Summable (fun n : ℕ => ‖(fun n : ℕ => (n : ℝ)⁻¹) (p ^ n)‖) := by
    intro p hp
    have h1 := inv_lt_one_prime hp
    have h0 : (0:ℝ) ≤ (p:ℝ)⁻¹ := by positivity
    simp only [Nat.cast_pow, norm_inv, norm_pow, Real.norm_natCast, ← inv_pow]
    exact summable_geometric_of_lt_one h0 h1
  obtain ⟨-, hHas⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (R := ℝ) (f := fun n : ℕ => (n : ℝ)⁻¹) hf1 hmul hsum S
  have hprod : ∏ p ∈ S with p.Prime, ∑' n : ℕ, (fun n : ℕ => (n : ℝ)⁻¹) (p ^ n)
      = ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [filter_true_of_mem hS]
    apply prod_congr rfl
    intro p hp
    have h1 := inv_lt_one_prime (hS p hp)
    have h0 : (0:ℝ) ≤ (p:ℝ)⁻¹ := by positivity
    simp only [Nat.cast_pow, ← inv_pow]
    exact tsum_geometric_of_lt_one h0 h1
  rw [hprod] at hHas
  have hW' : ∀ w ∈ W, w ∈ Nat.factoredNumbers S :=
    fun w hw => Nat.mem_factoredNumbers'.mpr (hW w hw)
  calc ∑ w ∈ W, (w : ℝ)⁻¹
      = ∑ w ∈ W.subtype (· ∈ Nat.factoredNumbers S), (fun n : ℕ => (n : ℝ)⁻¹) (w : ℕ) :=
        (sum_subtype_of_mem (fun n : ℕ => (n : ℝ)⁻¹) hW').symm
    _ ≤ _ := sum_le_hasSum _ (fun _ _ => by positivity) hHas

lemma totient_mul_A (q : ℕ) :
    (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ = q := by
  have h := Nat.totient_eq_mul_prod_factors q
  have hR : (Nat.totient q : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) h
    push_cast at this
    exact this
  have hne : ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro p hp
    exact (sub_pos.mpr (inv_lt_one_prime (Nat.prime_of_mem_primeFactors hp))).ne'
  rw [hR, prod_inv_distrib, mul_assoc, mul_inv_cancel₀ hne, mul_one]

lemma g_formula (X : ℝ) (q b : ℕ) (D : ℝ) (l : ℕ) :
    (sieve X q b D).selbergTerms l
      = (l : ℝ)⁻¹ * ∏ p ∈ l.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
  rw [BoundingSieve.selbergTerms_apply]
  rfl

lemma harmonic_cover (X : ℝ) (q b : ℕ) (hq : 1 ≤ q) (D : ℝ) (hD0 : 0 ≤ D) :
    ∑ n ∈ Icc 1 ⌊D⌋₊, (n : ℝ)⁻¹ ≤ ∑ l ∈ Tset (sieve X q b D) D,
      ∑ w ∈ (Icc 1 ⌊D⌋₊).filter (fun w => w.primeFactors ⊆ (q * l).primeFactors),
        ((l * w : ℕ) : ℝ)⁻¹ := by
  classical
  set N := ⌊D⌋₊ with hN
  set T := Tset (sieve X q b D) D with hT
  set W : ℕ → Finset ℕ := fun l =>
    (Icc 1 N).filter (fun w => w.primeFactors ⊆ (q * l).primeFactors) with hW
  have hcov : Icc 1 N ⊆ (T.sigma W).image (fun x : (_ : ℕ) × ℕ => (x.1 * x.2 : ℕ)) := by
    intro n hn
    rw [mem_Icc] at hn
    have hn0 : 0 < n := hn.1
    set l := ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ q), p with hl
    have hln : l ∣ n :=
      (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
    have hl0 : 0 < l := Nat.pos_of_dvd_of_pos hln hn0
    have hlP : l ∣ Pp q D := by
      apply prod_dvd_prod_of_subset
      intro p hp
      rw [mem_filter, Nat.mem_primeFactors] at hp
      rw [Fset, mem_filter, mem_range]
      have := Nat.le_of_dvd hn0 hp.1.2.1
      exact ⟨by omega, hp.1.1, hp.2⟩
    have hlT : l ∈ T := by
      rw [hT, Tset, mem_filter, Nat.mem_divisors]
      refine ⟨⟨hlP, (Pp_squarefree q D).ne_zero⟩, ?_⟩
      have h1 : l ≤ N := (Nat.le_of_dvd hn0 hln).trans hn.2
      have h2 : (N : ℝ) ≤ D := Nat.floor_le hD0
      exact (Nat.cast_le.mpr h1).trans h2
    set w := n / l with hw
    have hwn : w ∣ n := Nat.div_dvd_of_dvd hln
    have hwW : w ∈ W l := by
      rw [hW, mem_filter, mem_Icc]
      refine ⟨⟨Nat.div_pos (Nat.le_of_dvd hn0 hln) hl0, (Nat.div_le_self n l).trans hn.2⟩, ?_⟩
      intro p hpw'
      obtain ⟨hp, hpw, -⟩ := Nat.mem_primeFactors.mp hpw'
      rw [Nat.mem_primeFactors]
      refine ⟨hp, ?_, Nat.mul_ne_zero (by omega) hl0.ne'⟩
      by_cases hpq : p ∣ q
      · exact hpq.mul_right l
      · have hpl : p ∣ l := by
          rw [hl]
          apply dvd_prod_of_mem (fun p => p)
          rw [mem_filter, Nat.mem_primeFactors]
          exact ⟨⟨hp, hpw.trans hwn, hn0.ne'⟩, hpq⟩
        exact Dvd.dvd.mul_left hpl q
    rw [mem_image]
    exact ⟨⟨l, w⟩, mem_sigma.mpr ⟨hlT, hwW⟩, Nat.mul_div_cancel' hln⟩
  calc ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹
      ≤ ∑ n ∈ (T.sigma W).image (fun x : (_ : ℕ) × ℕ => (x.1 * x.2 : ℕ)), ((n : ℕ) : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
    _ ≤ ∑ x ∈ T.sigma W, (((x.1 * x.2 : ℕ) : ℕ) : ℝ)⁻¹ :=
        sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = _ := by rw [sum_sigma]

lemma inner_bound (X : ℝ) (q b : ℕ) (D : ℝ) {l : ℕ}
    (hl : l ∈ Tset (sieve X q b D) D) :
    ∑ w ∈ (Icc 1 ⌊D⌋₊).filter (fun w => w.primeFactors ⊆ (q * l).primeFactors),
        ((l * w : ℕ) : ℝ)⁻¹
      ≤ (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) * (sieve X q b D).selbergTerms l := by
  have hlP : l ∣ Pp q D := Nat.dvd_of_mem_divisors (mem_filter.mp hl).1
  have hcop : Nat.Coprime q l := (coprime_of_dvd_P hlP).symm
  have hE := euler_bound (q * l).primeFactors
    ((Icc 1 ⌊D⌋₊).filter (fun w => w.primeFactors ⊆ (q * l).primeFactors))
    (fun p hp => Nat.prime_of_mem_primeFactors hp) (fun w hw p hp hpw => by
      have hw' := mem_filter.mp hw
      have hw0 : w ≠ 0 := by have := (mem_Icc.mp hw'.1).1; omega
      exact hw'.2 (Nat.mem_primeFactors.mpr ⟨hp, hpw, hw0⟩))
  have hprod : ∏ p ∈ (q * l).primeFactors, (1 - (p : ℝ)⁻¹)⁻¹
      = (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) * ∏ p ∈ l.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [Nat.Coprime.primeFactors_mul hcop, prod_union (Nat.Coprime.disjoint_primeFactors hcop)]
  rw [g_formula]
  have hsplit : ∑ w ∈ (Icc 1 ⌊D⌋₊).filter
        (fun w => w.primeFactors ⊆ (q * l).primeFactors), ((l * w : ℕ) : ℝ)⁻¹
      = (l : ℝ)⁻¹ * ∑ w ∈ (Icc 1 ⌊D⌋₊).filter
        (fun w => w.primeFactors ⊆ (q * l).primeFactors), (w : ℝ)⁻¹ := by
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    push_cast
    rw [mul_inv]
  rw [hsplit]
  have hl0 : (0:ℝ) ≤ (l:ℝ)⁻¹ := by positivity
  calc (l : ℝ)⁻¹ * _
      ≤ (l : ℝ)⁻¹ * ((∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹)
          * ∏ p ∈ l.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) :=
        mul_le_mul_of_nonneg_left (hE.trans hprod.le) hl0
    _ = _ := by ring

end SelbergAPAux

open Classical in
theorem selberg_ap (X : ℝ) (hX : 2 ≤ X) (q : ℕ) (hq : 1 ≤ q) (b : ℕ) (hb : Nat.Coprime b q)
    (D z : ℝ) (hD : 2 ≤ D) (hDz : D ≤ z) :
    (((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter
        (fun m : ℕ => m ≡ b [MOD q] ∧ ∀ p : ℕ, p.Prime → p ∣ m → z < p)).card : ℝ)
      ≤ X / ((Nat.totient q : ℝ) * Real.log D) + D ^ 2 := by
  have hX0 : 0 ≤ X := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hD1 : 1 ≤ D := by linarith
  have h1 := SelbergAPAux.card_le_sifted X q b D z hD0 hDz
  have h2 := SelbergAPAux.abstract_bound (SelbergAPAux.sieve X q b D) hD1
    (SelbergAPAux.rem_le X hX0 q b hq D)
  have hG := SelbergAPAux.G_pos (SelbergAPAux.sieve X q b D) hD1
  have hlog : Real.log D ≤ ∑ n ∈ Icc 1 ⌊D⌋₊, (n : ℝ)⁻¹ := by
    have := log_le_harmonic_floor D hD0
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    exact this
  have hcov := SelbergAPAux.harmonic_cover X q b hq D hD0
  have hinner : ∑ l ∈ SelbergAPAux.Tset (SelbergAPAux.sieve X q b D) D,
      ∑ w ∈ (Icc 1 ⌊D⌋₊).filter
        (fun w => w.primeFactors ⊆ (q * l).primeFactors), ((l * w : ℕ) : ℝ)⁻¹
      ≤ (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹)
          * SelbergAPAux.Gs (SelbergAPAux.sieve X q b D) D := by
    rw [SelbergAPAux.Gs, mul_sum]
    exact sum_le_sum fun l hl => SelbergAPAux.inner_bound X q b D hl
  have hAq := SelbergAPAux.totient_mul_A q
  have hGl : (Nat.totient q : ℝ) * Real.log D
      ≤ q * SelbergAPAux.Gs (SelbergAPAux.sieve X q b D) D := by
    calc (Nat.totient q : ℝ) * Real.log D
        ≤ (Nat.totient q : ℝ) * ((∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹)
          * SelbergAPAux.Gs (SelbergAPAux.sieve X q b D) D) :=
          mul_le_mul_of_nonneg_left (hlog.trans (hcov.trans hinner)) (Nat.cast_nonneg _)
      _ = q * SelbergAPAux.Gs (SelbergAPAux.sieve X q b D) D := by rw [← mul_assoc, hAq]
  have hphi : (0:ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hlogpos : 0 < Real.log D := Real.log_pos (by linarith)
  have hmain : (SelbergAPAux.sieve X q b D).totalMass
      * (1 / SelbergAPAux.Gs (SelbergAPAux.sieve X q b D) D)
      ≤ X / ((Nat.totient q : ℝ) * Real.log D) := by
    show X / q * (1 / SelbergAPAux.Gs (SelbergAPAux.sieve X q b D) D) ≤ _
    rw [div_mul_div_comm, mul_one]
    exact div_le_div_of_nonneg_left hX0 (by positivity) hGl
  have hfl : ((⌊D⌋₊ : ℕ) : ℝ) ^ 2 ≤ D ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hD0) 2
  linarith

end DigitSums.H1
