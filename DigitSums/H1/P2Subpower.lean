import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.PlBound
import DigitSums.H1.GcdOfGcds

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace P2SubpowerAux

/-! ### Divisor bound (copied from H4/DivisorBound.lean, fresh namespace) -/

lemma divisor_factor (ε : ℝ) (hε : 0 < ε) (p k : ℕ) (hp : 2 ≤ p) :
    ((k : ℝ) + 1) ≤ (if (p : ℝ) < (2 : ℝ) ^ (1 / ε) then (1 + 1 / (ε * Real.log 2)) else 1)
      * (p : ℝ) ^ ((k : ℝ) * ε) := by
  have hp0 : (0 : ℝ) < p := by positivity
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < ε * Real.log 2 := mul_pos hε hl
  split_ifs with h
  · have h1 : (2 : ℝ) ^ ((k : ℝ) * ε) ≤ (p : ℝ) ^ ((k : ℝ) * ε) :=
      Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
    have h2 : (2 : ℝ) ^ ((k : ℝ) * ε) = Real.exp ((k : ℝ) * ε * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
    have h3 : 1 + (k : ℝ) * ε * Real.log 2 ≤ Real.exp ((k : ℝ) * ε * Real.log 2) := by
      have := Real.add_one_le_exp ((k : ℝ) * ε * Real.log 2); linarith
    have hk : (0 : ℝ) ≤ k := by positivity
    have h4 : ((k : ℝ) + 1) ≤ (1 + 1 / (ε * Real.log 2)) * (1 + (k : ℝ) * ε * Real.log 2) := by
      have : (1 + 1 / (ε * Real.log 2)) * (1 + (k : ℝ) * ε * Real.log 2)
          = 1 + (k : ℝ) * ε * Real.log 2 + 1 / (ε * Real.log 2) + k := by
        field_simp
        ring
      rw [this]
      have : 0 ≤ 1 / (ε * Real.log 2) := by positivity
      have : 0 ≤ (k : ℝ) * ε * Real.log 2 := by positivity
      linarith
    calc ((k : ℝ) + 1) ≤ (1 + 1 / (ε * Real.log 2)) * (1 + (k : ℝ) * ε * Real.log 2) := h4
      _ ≤ (1 + 1 / (ε * Real.log 2)) * (p : ℝ) ^ ((k : ℝ) * ε) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
  · push_neg at h
    have h1 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      have := Real.rpow_le_rpow (by positivity) h hε.le
      rwa [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one] at this
    have h2 : (p : ℝ) ^ ((k : ℝ) * ε) = ((p : ℝ) ^ ε) ^ k := by
      rw [mul_comm, Real.rpow_mul hp0.le, Real.rpow_natCast]
    have h3 : (2 : ℝ) ^ k ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) h1 k
    have h4 : ((k : ℝ) + 1) ≤ 2 ^ k := by
      have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      exact_mod_cast this
    rw [one_mul, h2]; linarith

lemma prod_rpow_aux (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self _ _))
        (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma tau_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ C * (n : ℝ) ^ ε := by
  set A : ℝ := 1 + 1 / (ε * Real.log 2) with hA
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA1 : 1 ≤ A := by
    have : 0 < 1 / (ε * Real.log 2) := by positivity
    linarith
  set P : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊ with hP
  refine ⟨A ^ P, by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  rw [Nat.card_divisors hn0]
  push_cast
  set g : ℕ → ℝ := fun p => if (p : ℝ) < (2 : ℝ) ^ (1 / ε) then A else 1 with hg
  have key : ∀ p ∈ n.primeFactors,
      ((n.factorization p : ℝ) + 1) ≤ g p * (p : ℝ) ^ ((n.factorization p : ℝ) * ε) := by
    intro p hp
    exact divisor_factor ε hε p _ (Nat.prime_of_mem_primeFactors hp).two_le
  calc (∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1))
      ≤ ∏ p ∈ n.primeFactors, (g p * (p : ℝ) ^ ((n.factorization p : ℝ) * ε)) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p hp => key p hp)
    _ = (∏ p ∈ n.primeFactors, g p) * ∏ p ∈ n.primeFactors, (p : ℝ) ^ ((n.factorization p : ℝ) * ε) :=
        Finset.prod_mul_distrib
    _ ≤ A ^ P * (n : ℝ) ^ ε := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · have h1 : ∏ p ∈ n.primeFactors, g p
            = A ^ (n.primeFactors.filter (fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ (1 / ε))).card := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        rw [h1]
        apply pow_le_pow_right₀ hA1
        calc (n.primeFactors.filter (fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ (1 / ε))).card
            ≤ (Finset.range P).card := by
              apply Finset.card_le_card
              intro p hp
              rw [Finset.mem_filter] at hp
              rw [Finset.mem_range]
              have : (p : ℝ) < P := lt_of_lt_of_le hp.2 (Nat.le_ceil _)
              exact_mod_cast this
          _ = P := Finset.card_range P
      · have h2 : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) := by
          conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
          rw [Nat.prod_factorization_eq_prod_primeFactors]
          push_cast; rfl
        rw [h2, prod_rpow_aux _ _ (fun p _ => by positivity)]
        apply le_of_eq
        apply Finset.prod_congr rfl
        intro p hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
        push_cast
        rw [mul_comm, Real.rpow_mul hp0.le, Real.rpow_natCast]
        rw [← Real.rpow_mul_natCast hp0.le, ← Real.rpow_natCast_mul hp0.le, mul_comm]

/-! ### Counting helpers -/

/-- `(n, v) / v` as a real number. -/
def f (n : ℤ) (v : ℕ) : ℝ := (Int.gcd n (v : ℤ) : ℝ) / (v : ℝ)

lemma f_nonneg (n : ℤ) (v : ℕ) : 0 ≤ f n v := by
  unfold f; positivity

lemma dy_sub (A X : ℝ) (hA : 0 < A) (hAX : A ≤ X) :
    Spec.dy A ⊆ Finset.Icc 1 ⌊2 * X⌋₊ := by
  intro x hx
  unfold Spec.dy at hx
  rw [Finset.mem_filter, Finset.mem_range] at hx
  rw [Finset.mem_Icc]
  constructor
  · have h : (0 : ℝ) < x := lt_trans hA hx.2
    have : 0 < x := by exact_mod_cast h
    omega
  · have : ⌊2 * A⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_le_floor (by linarith)
    omega

lemma sum_div_le (S : Finset ℕ) (U d : ℕ) (hd : 1 ≤ d) (hS : S ⊆ Finset.Icc 1 U)
    (g : ℕ → ℝ) (hg : ∀ u, 0 ≤ g u) :
    ∑ x ∈ S, (if d ∣ x then g (x / d) else 0) ≤ ∑ u ∈ Finset.Icc 1 U, g u := by
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun x => x / d) (S.filter (fun x => d ∣ x) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    exact (Nat.div_left_inj ha.2 hb.2).1 hab
  rw [← Finset.sum_image (f := g) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    rw [Finset.mem_filter] at hx
    have h1 := Finset.mem_Icc.1 (hS hx.1)
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hx.2) (by omega)
    · exact le_trans (Nat.div_le_self _ _) h1.2
  · intro i _ _; exact hg i

lemma harm_le (U : ℕ) : ∑ v ∈ Finset.Icc 1 U, (1 : ℝ) / (v : ℝ) ≤ 1 + Real.log U := by
  have h := harmonic_le_one_add_log U
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

lemma gcd_sum_le (n : ℤ) (hn : n ≠ 0) (U : ℕ) :
    ∑ u ∈ Finset.Icc 1 U, f n u ≤ (n.natAbs.divisors.card : ℝ) * (1 + Real.log U) := by
  have hpt : ∀ u ∈ Finset.Icc 1 U, f n u ≤
      ∑ e ∈ n.natAbs.divisors, (if e ∣ u then (1 : ℝ) / ((u / e : ℕ) : ℝ) else 0) := by
    intro u hu
    have hu1 : 1 ≤ u := (Finset.mem_Icc.1 hu).1
    have he_n : Int.gcd n (u : ℤ) ∣ n.natAbs :=
      Int.ofNat_dvd_left.1 (Int.gcd_dvd_left n (u : ℤ))
    have he_u : Int.gcd n (u : ℤ) ∣ u :=
      Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right n (u : ℤ))
    have hmem : Int.gcd n (u : ℤ) ∈ n.natAbs.divisors :=
      Nat.mem_divisors.2 ⟨he_n, Int.natAbs_ne_zero.2 hn⟩
    have he0 : Int.gcd n (u : ℤ) ≠ 0 := by
      intro h0; rw [h0] at he_u; simp at he_u; omega
    have hterm : f n u = (if Int.gcd n (u : ℤ) ∣ u then
        (1 : ℝ) / ((u / Int.gcd n (u : ℤ) : ℕ) : ℝ) else 0) := by
      rw [if_pos he_u]
      have he0' : ((Int.gcd n (u : ℤ) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast he0
      have hu0 : (u : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ u := by exact_mod_cast hu1
        linarith
      unfold f
      rw [Nat.cast_div he_u he0']
      field_simp
    rw [hterm]
    exact Finset.single_le_sum
      (f := fun e => if e ∣ u then (1 : ℝ) / ((u / e : ℕ) : ℝ) else 0)
      (fun i _ => by split_ifs <;> positivity) hmem
  calc _ ≤ ∑ u ∈ Finset.Icc 1 U, ∑ e ∈ n.natAbs.divisors,
          (if e ∣ u then (1 : ℝ) / ((u / e : ℕ) : ℝ) else 0) := Finset.sum_le_sum hpt
    _ = ∑ e ∈ n.natAbs.divisors, ∑ u ∈ Finset.Icc 1 U,
          (if e ∣ u then (1 : ℝ) / ((u / e : ℕ) : ℝ) else 0) := Finset.sum_comm
    _ ≤ ∑ e ∈ n.natAbs.divisors, (1 + Real.log U) := by
        apply Finset.sum_le_sum
        intro e he
        have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
        exact (sum_div_le _ U e he1 subset_rfl (fun v => (1 : ℝ) / (v : ℝ))
          (fun v => by positivity)).trans (harm_le U)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ### The per-pair bound -/

lemma core_nat (g u u' a b a1 b1 e e1 G m : ℕ) (hGe : G * e = a * b) (he : 1 ≤ e)
    (ha : a ≤ e1 * a1) (hb : b ≤ e * b1) (he1 : e1 ≤ g) (hm : m = g * u * u') :
    G * (u * u') ≤ m * (a1 * b1) := by
  have h1 : G * e ≤ (e1 * a1 * b1) * e := by
    rw [hGe]
    calc a * b ≤ (e1 * a1) * (e * b1) := Nat.mul_le_mul ha hb
      _ = (e1 * a1 * b1) * e := by ring
  have hG : G ≤ e1 * a1 * b1 := Nat.le_of_mul_le_mul_right h1 he
  calc G * (u * u') ≤ (e1 * a1 * b1) * (u * u') := Nat.mul_le_mul_right _ hG
    _ ≤ (g * a1 * b1) * (u * u') := by gcongr
    _ = m * (a1 * b1) := by rw [hm]; ring

lemma gcd_mul_dvd (n : ℤ) (g u : ℕ) :
    Int.gcd n ((g * u : ℕ) : ℤ) ∣ Int.gcd n (g : ℤ) * Int.gcd n (u : ℤ) := by
  simp only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
  exact gcd_mul_dvd_mul_gcd (α := ℕ) _ _ _

lemma term_bound (l w : ℤ) (x x' : ℕ) (hx : 1 ≤ x) (hx' : 1 ≤ x')
    (hg : ((Nat.gcd x x' : ℕ) : ℤ) ∣ l) :
    ((Nat.lcm x x').divisors.card : ℝ) *
        (∑ d ∈ (Nat.lcm (Int.gcd (w + l) x) (Int.gcd w x')).divisors, (d : ℝ)) / (Nat.lcm x x')
      ≤ ((Nat.lcm x x').divisors.card : ℝ) ^ 2 *
        (f (w + l) (x / Nat.gcd x x') * f w (x' / Nat.gcd x x')) := by
  have hg1 : 1 ≤ Nat.gcd x x' := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨u, hxu⟩ : Nat.gcd x x' ∣ x := Nat.gcd_dvd_left x x'
  obtain ⟨u', hxu'⟩ : Nat.gcd x x' ∣ x' := Nat.gcd_dvd_right x x'
  have hdiv : x / Nat.gcd x x' = u := Nat.div_eq_of_eq_mul_right hg1 hxu
  have hdiv' : x' / Nat.gcd x x' = u' := Nat.div_eq_of_eq_mul_right hg1 hxu'
  rw [hdiv, hdiv']
  have hGG := gcd_gcds x x' l w hg
  have hmg := Nat.gcd_mul_lcm x x'
  generalize Nat.gcd x x' = g at hGG hmg hg hg1 hxu hxu'
  subst hxu hxu'
  have hu1 : 1 ≤ u := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  have hu1' : 1 ≤ u' := Nat.pos_of_ne_zero (by rintro rfl; simp at hx')
  have hm : Nat.lcm (g * u) (g * u') = g * u * u' := by
    apply Nat.eq_of_mul_eq_mul_left hg1
    rw [hmg]; ring
  have hm0 : Nat.lcm (g * u) (g * u') ≠ 0 := by
    rw [hm]; positivity
  set a := Int.gcd (w + l) ((g * u : ℕ) : ℤ) with ha_def
  set b := Int.gcd w ((g * u' : ℕ) : ℤ) with hb_def
  set m := Nat.lcm (g * u) (g * u') with hm_def
  set G := Nat.lcm a b with hG_def
  have hg0 : ((g : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  have hu0 : ((u : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  have hu0' : ((u' : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (show u' ≠ 0 by omega)
  have he : 1 ≤ Int.gcd w (g : ℤ) := Int.gcd_pos_of_ne_zero_right w hg0
  have ha1 : 1 ≤ Int.gcd (w + l) (u : ℤ) := Int.gcd_pos_of_ne_zero_right _ hu0
  have hb1 : 1 ≤ Int.gcd w (u' : ℤ) := Int.gcd_pos_of_ne_zero_right _ hu0'
  have he1p : 1 ≤ Int.gcd (w + l) (g : ℤ) := Int.gcd_pos_of_ne_zero_right _ hg0
  have hGe : G * Nat.gcd a b = a * b := by
    rw [mul_comm]; exact Nat.gcd_mul_lcm a b
  have ha : a ≤ Int.gcd (w + l) (g : ℤ) * Int.gcd (w + l) (u : ℤ) :=
    Nat.le_of_dvd (by positivity) (gcd_mul_dvd (w + l) g u)
  have hb : b ≤ Nat.gcd a b * Int.gcd w (u' : ℤ) := by
    rw [hGG]
    exact Nat.le_of_dvd (by positivity) (gcd_mul_dvd w g u')
  have he1 : Int.gcd (w + l) (g : ℤ) ≤ g :=
    Nat.le_of_dvd hg1 (Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right _ _))
  have hcore := core_nat g u u' a b (Int.gcd (w + l) (u : ℤ)) (Int.gcd w (u' : ℤ))
    (Nat.gcd a b) (Int.gcd (w + l) (g : ℤ)) G m hGe (by rw [hGG]; exact he) ha hb he1 hm
  have haD : a ∣ g * u := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right _ _)
  have hbD : b ∣ g * u' := Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right _ _)
  have hGm : G ∣ m :=
    Nat.lcm_dvd (haD.trans (Nat.dvd_lcm_left _ _)) (hbD.trans (Nat.dvd_lcm_right _ _))
  have hσ : (∑ d ∈ G.divisors, (d : ℝ)) ≤ (G.divisors.card : ℝ) * G := by
    have := Finset.sum_le_card_nsmul G.divisors (fun d => (d : ℝ)) (G : ℝ)
      (fun d hd => by exact_mod_cast Nat.divisor_le hd)
    rwa [nsmul_eq_mul] at this
  have hτ : (G.divisors.card : ℝ) ≤ (m.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hm0 hGm)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hupos : (0 : ℝ) < (u : ℝ) * u' := by
    have : (1 : ℝ) ≤ u := by exact_mod_cast hu1
    have : (1 : ℝ) ≤ u' := by exact_mod_cast hu1'
    positivity
  have hq : (G : ℝ) / m ≤ f (w + l) u * f w u' := by
    unfold f
    rw [div_mul_div_comm, div_le_div_iff₀ hmpos hupos]
    have : G * (u * u') ≤ (Int.gcd (w + l) (u : ℤ) * Int.gcd w (u' : ℤ)) * m := by
      rw [mul_comm _ m]; exact hcore
    exact_mod_cast this
  have hσ0 : (0 : ℝ) ≤ ∑ d ∈ G.divisors, (d : ℝ) := by positivity
  calc (m.divisors.card : ℝ) * (∑ d ∈ G.divisors, (d : ℝ)) / m
      ≤ (m.divisors.card : ℝ) * ((m.divisors.card : ℝ) * G) / m := by
        gcongr
        exact hσ.trans (by gcongr)
    _ = (m.divisors.card : ℝ) ^ 2 * ((G : ℝ) / m) := by ring
    _ ≤ (m.divisors.card : ℝ) ^ 2 * (f (w + l) u * f w u') := by gcongr

end P2SubpowerAux

theorem Pl_subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (X A Kp N ω : ℝ), 2 ≤ X → 0 < A → A ≤ X → ∀ l w : ℤ, l ≠ 0 → 1 ≤ w → 1 ≤ w + l →
      (|l| : ℝ) ≤ X → (w : ℝ) ≤ X →
      ‖Spec.Pl A Kp N ω l w‖ ≤ C * X ^ ε := by
  set δ : ℝ := ε / 14 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C0, hC0, hτ⟩ := P2SubpowerAux.tau_bound δ hδ0
  set K : ℝ := 1 + 2 / δ with hK
  refine ⟨C0 ^ 5 * K ^ 2, ?_⟩
  intro X A Kp N ω hX hA hAX l w hl hw hwl hlX hwX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set Y : ℝ := X ^ δ with hY
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 hδ0.le
  have hτX : ∀ (n k : ℕ), 1 ≤ n → (n : ℝ) ≤ X ^ k →
      ((n.divisors.card : ℕ) : ℝ) ≤ C0 * Y ^ k := by
    intro n k hn hnk
    refine (hτ n hn).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC0.le
    calc (n : ℝ) ^ δ ≤ (X ^ k) ^ δ := Real.rpow_le_rpow (by positivity) hnk hδ0.le
      _ = Y ^ k := by
        rw [hY, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le,
          ← Real.rpow_mul hX0.le, mul_comm]
  set U : ℕ := ⌊2 * X⌋₊ with hU
  have hUX : (U : ℝ) ≤ X ^ 2 := (Nat.floor_le (by positivity)).trans (by nlinarith)
  have hU1 : 1 ≤ U := Nat.le_floor (by push_cast; linarith)
  have hH0 : 0 ≤ 1 + Real.log U := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ U by exact_mod_cast hU1); linarith
  have hH : 1 + Real.log U ≤ K * Y := by
    have h1 : Real.log U ≤ Real.log (X ^ 2) :=
      Real.log_le_log (by exact_mod_cast hU1) hUX
    rw [Real.log_pow] at h1
    have h2 : Real.log X ≤ X ^ δ / δ := Real.log_le_rpow_div hX0.le hδ0
    have h3 : 2 / δ * Y = 2 * (X ^ δ / δ) := by rw [hY]; ring
    rw [hK, add_mul, one_mul, h3]
    push_cast at h1
    linarith
  set L := l.natAbs with hL
  have hL1 : 1 ≤ L := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 hl)
  have hLX : (L : ℝ) ≤ X ^ 1 := by
    rw [pow_one, hL, Nat.cast_natAbs, Int.cast_abs]
    have := hlX
    push_cast at this ⊢
    linarith
  have hn1_1 : 1 ≤ (w + l).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 (by omega))
  have hn2_1 : 1 ≤ w.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 (by omega))
  have hn1X : (((w + l).natAbs : ℕ) : ℝ) ≤ X ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast (show (0 : ℤ) < w + l by omega))]
    have h1 : (l : ℝ) ≤ |(l : ℝ)| := le_abs_self _
    have := hlX
    push_cast at this ⊢
    nlinarith
  have hn2X : ((w.natAbs : ℕ) : ℝ) ≤ X ^ 1 := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast (show (0 : ℤ) < w by omega)),
      pow_one]
    exact hwX
  have hdy := P2SubpowerAux.dy_sub A X hA hAX
  have hpt : ∀ x ∈ Spec.dy A, ∀ x' ∈ Spec.dy A,
      (if ((Nat.gcd x x' : ℕ) : ℤ) ∣ l then
        ((Nat.lcm x x').divisors.card : ℝ) *
          (∑ d ∈ (Nat.lcm (Int.gcd (w + l) x) (Int.gcd w x')).divisors, (d : ℝ)) / (Nat.lcm x x')
      else 0) ≤ ∑ d ∈ L.divisors, (if d ∣ x ∧ d ∣ x' then
          (C0 * Y ^ 4) ^ 2 * (P2SubpowerAux.f (w + l) (x / d) * P2SubpowerAux.f w (x' / d))
          else 0) := by
    intro x hx x' hx'
    have hxI := Finset.mem_Icc.1 (hdy hx)
    have hxI' := Finset.mem_Icc.1 (hdy hx')
    have hnn : ∀ d ∈ L.divisors, 0 ≤ (if d ∣ x ∧ d ∣ x' then
          (C0 * Y ^ 4) ^ 2 * (P2SubpowerAux.f (w + l) (x / d) * P2SubpowerAux.f w (x' / d))
          else 0) := by
      intro d _
      split_ifs
      · have := P2SubpowerAux.f_nonneg (w + l) (x / d)
        have := P2SubpowerAux.f_nonneg w (x' / d)
        positivity
      · exact le_refl 0
    split_ifs with hg
    · have hgL : Nat.gcd x x' ∈ L.divisors :=
        Nat.mem_divisors.2 ⟨Int.ofNat_dvd_left.1 hg, by omega⟩
      refine le_trans ?_ (Finset.single_le_sum hnn hgL)
      rw [if_pos ⟨Nat.gcd_dvd_left x x', Nat.gcd_dvd_right x x'⟩]
      refine (P2SubpowerAux.term_bound l w x x' hxI.1 hxI'.1 hg).trans ?_
      have hf0 := mul_nonneg (P2SubpowerAux.f_nonneg (w + l) (x / Nat.gcd x x'))
        (P2SubpowerAux.f_nonneg w (x' / Nat.gcd x x'))
      apply mul_le_mul_of_nonneg_right _ hf0
      have hm1 : 1 ≤ Nat.lcm x x' := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have hmle : Nat.lcm x x' ≤ x * x' := by
        have := Nat.gcd_mul_lcm x x'
        have hg1 : 1 ≤ Nat.gcd x x' := Nat.gcd_pos_of_pos_left _ (by omega)
        nlinarith
      have hmX : ((Nat.lcm x x' : ℕ) : ℝ) ≤ X ^ 4 := by
        have h1 : ((Nat.lcm x x' : ℕ) : ℝ) ≤ (x : ℝ) * x' := by exact_mod_cast hmle
        have h2 : (x : ℝ) ≤ X ^ 2 := le_trans (by exact_mod_cast hxI.2) hUX
        have h3 : (x' : ℝ) ≤ X ^ 2 := le_trans (by exact_mod_cast hxI'.2) hUX
        calc _ ≤ (x : ℝ) * x' := h1
          _ ≤ X ^ 2 * X ^ 2 := by gcongr
          _ = X ^ 4 := by ring
      have := hτX _ 4 hm1 hmX
      exact pow_le_pow_left₀ (by positivity) this 2
    · exact Finset.sum_nonneg hnn
  have hS1 : ∀ d ∈ L.divisors,
      ∑ x ∈ Spec.dy A, (if d ∣ x then P2SubpowerAux.f (w + l) (x / d) else 0)
        ≤ ((w + l).natAbs.divisors.card : ℝ) * (1 + Real.log U) := fun d hd =>
    (P2SubpowerAux.sum_div_le _ U d (Nat.pos_of_mem_divisors hd) hdy _
      (P2SubpowerAux.f_nonneg _)).trans (P2SubpowerAux.gcd_sum_le (w + l) (by omega) U)
  have hS2 : ∀ d ∈ L.divisors,
      ∑ x ∈ Spec.dy A, (if d ∣ x then P2SubpowerAux.f w (x / d) else 0)
        ≤ (w.natAbs.divisors.card : ℝ) * (1 + Real.log U) := fun d hd =>
    (P2SubpowerAux.sum_div_le _ U d (Nat.pos_of_mem_divisors hd) hdy _
      (P2SubpowerAux.f_nonneg _)).trans (P2SubpowerAux.gcd_sum_le w (by omega) U)
  have b1 := hτX L 1 hL1 hLX
  have b2 := hτX _ 2 hn1_1 hn1X
  have b3 := hτX _ 1 hn2_1 hn2X
  have hYe : Y ^ 14 = X ^ ε := by
    rw [hY, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    congr 1
    rw [hδ]; push_cast; ring
  calc ‖Spec.Pl A Kp N ω l w‖ ≤ _ := Pl_norm_le A Kp N ω hA l w
    _ ≤ ∑ x ∈ Spec.dy A, ∑ x' ∈ Spec.dy A, ∑ d ∈ L.divisors, (if d ∣ x ∧ d ∣ x' then
          (C0 * Y ^ 4) ^ 2 * (P2SubpowerAux.f (w + l) (x / d) * P2SubpowerAux.f w (x' / d))
          else 0) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun x' hx' => hpt x hx x' hx'
    _ = ∑ d ∈ L.divisors, (C0 * Y ^ 4) ^ 2 *
          ((∑ x ∈ Spec.dy A, (if d ∣ x then P2SubpowerAux.f (w + l) (x / d) else 0)) *
           (∑ x' ∈ Spec.dy A, (if d ∣ x' then P2SubpowerAux.f w (x' / d) else 0))) := by
        rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x' _
        by_cases h1 : d ∣ x <;> by_cases h2 : d ∣ x' <;> simp [h1, h2]
    _ ≤ ∑ d ∈ L.divisors, (C0 * Y ^ 4) ^ 2 *
          ((((w + l).natAbs.divisors.card : ℝ) * (1 + Real.log U)) *
           ((w.natAbs.divisors.card : ℝ) * (1 + Real.log U))) := by
        apply Finset.sum_le_sum
        intro d hd
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul (hS1 d hd) (hS2 d hd)
        · exact Finset.sum_nonneg fun x _ => by
            split_ifs
            · exact P2SubpowerAux.f_nonneg _ _
            · exact le_refl 0
        · exact mul_nonneg (by positivity) hH0
    _ = (L.divisors.card : ℝ) * ((C0 * Y ^ 4) ^ 2 *
          ((((w + l).natAbs.divisors.card : ℝ) * (1 + Real.log U)) *
           ((w.natAbs.divisors.card : ℝ) * (1 + Real.log U)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C0 * Y ^ 1) * ((C0 * Y ^ 4) ^ 2 *
          (((C0 * Y ^ 2) * (K * Y)) * ((C0 * Y ^ 1) * (K * Y)))) := by
        apply mul_le_mul b1 _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul (mul_le_mul b2 hH hH0 (by positivity))
          (mul_le_mul b3 hH hH0 (by positivity)) (mul_nonneg (by positivity) hH0)
          (by positivity)
    _ = C0 ^ 5 * K ^ 2 * Y ^ 14 := by ring
    _ = C0 ^ 5 * K ^ 2 * X ^ ε := by rw [hYe]

end DigitSums.H1
