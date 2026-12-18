import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.MuLambdaDefs
import DigitSums.H1.TypeIIAssembly
import DigitSums.H1.WeightedALS
import DigitSums.H1.PerronKernel

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

/-!
Route (Ramaré-type identity instead of the sine-kernel separation of the plan): for `n ∈ (x, 2x]`
with no `p² | n` for a prime `p ≥ Y0`,
`f(n) 1_{A3}(n) = Σ_{p | n, p prime, Y0 ≤ p ≤ Pmax} f(p) β(n/p)`,
`β(m) = f(m) 1[1 < m ≤ 2x, s_{Y0}(m) ≤ Pmax] / (ω_{[Y0,Pmax]}(m) + 1)` (exact, separable);
the remaining `n` (divisible by `p²`, `p ≥ Y0`) number `≪ x/Y0` and go to `w_als`;
the separable part is split into dyadic boxes in `p` and `m` and each box goes to `typeII_proved`.
-/

namespace PieceA3Aux

open Classical

/-! ### Discrepancy algebra -/

def cw (q a n : ℕ) : ℂ :=
  (if n ≡ a [MOD q] then 1 else 0) - (1 / (Nat.totient q : ℂ)) * (if Nat.Coprime n q then 1 else 0)

lemma Delta_eq (g : ℕ → ℂ) (L U q a : ℕ) :
    Spec.Delta g L U q a = ∑ n ∈ Finset.Icc L U, cw q a n * g n := by
  unfold Spec.Delta cw
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  split_ifs <;> ring

lemma Delta_add (g g' : ℕ → ℂ) (L U q a : ℕ) :
    Spec.Delta (fun n => g n + g' n) L U q a = Spec.Delta g L U q a + Spec.Delta g' L U q a := by
  simp only [Delta_eq, mul_add, Finset.sum_add_distrib]

lemma Delta_fsum {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℂ) (L U q a : ℕ) :
    Spec.Delta (fun n => ∑ i ∈ s, g i n) L U q a = ∑ i ∈ s, Spec.Delta (g i) L U q a := by
  simp only [Delta_eq, Finset.mul_sum]
  exact Finset.sum_comm

lemma Delta_congr (g g' : ℕ → ℂ) (L U q a : ℕ) (h : ∀ n, L ≤ n → n ≤ U → g n = g' n) :
    Spec.Delta g L U q a = Spec.Delta g' L U q a := by
  simp only [Delta_eq]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  rw [h n (Finset.mem_Icc.1 hn).1 (Finset.mem_Icc.1 hn).2]

lemma Delta_zero (L U q a : ℕ) : Spec.Delta (fun _ => 0) L U q a = 0 := by
  simp [Delta_eq]

lemma Delta_restrict (g : ℕ → ℂ) (L U N q a : ℕ) (hL : 1 ≤ L) (hU : U ≤ N) :
    Spec.Delta (fun n => if L ≤ n ∧ n ≤ U then g n else 0) 1 N q a = Spec.Delta g L U q a := by
  have h1 : ∀ n, cw q a n * (if L ≤ n ∧ n ≤ U then g n else 0)
      = if L ≤ n ∧ n ≤ U then cw q a n * g n else 0 := by
    intro n; split_ifs <;> simp
  simp only [Delta_eq, h1]
  rw [← Finset.sum_filter]
  congr 1
  ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega

/-! ### Dyadic telescoping and bilinearity of `conv` -/

lemma tele (p J : ℕ) (c : ℂ) :
    ∑ j ∈ Finset.range J, (if 2 ^ j < p ∧ p ≤ 2 ^ (j + 1) then c else 0)
      = if 1 < p ∧ p ≤ 2 ^ J then c else 0 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    have h2 : 2 ^ (J + 1) = 2 * 2 ^ J := by ring
    rw [h2]
    generalize 2 ^ J = A at h1 ⊢
    split_ifs <;> first | omega | simp

lemma conv_sum (sα sβ : Finset ℕ) (α β : ℕ → ℕ → ℂ) (n : ℕ) :
    Spec.conv (fun p => ∑ j ∈ sα, α j p) (fun m => ∑ k ∈ sβ, β k m) n
      = ∑ j ∈ sα, ∑ k ∈ sβ, Spec.conv (α j) (β k) n := by
  unfold Spec.conv
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_comm)

lemma box_cast (j p : ℕ) : ((2:ℝ) ^ j < p ∧ (p:ℝ) ≤ 2 * 2 ^ j) ↔ (2 ^ j < p ∧ p ≤ 2 ^ (j + 1)) := by
  have e1 : ((2:ℝ) ^ j < p) ↔ 2 ^ j < p := by norm_cast
  have e2 : ((p:ℝ) ≤ 2 * 2 ^ j) ↔ p ≤ 2 ^ (j + 1) := by
    rw [pow_succ, mul_comm]; norm_cast
  rw [e1, e2]

/-! ### Smooth parts -/

/-- primes `p | n` with `Y ≤ p ≤ Pm`. -/
def Sset (Y Pm : ℝ) (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ Pm)

lemma rough_dvd_iff (Y : ℝ) (n : ℕ) (hn : n ≠ 0) (q : ℕ) (hq : q.Prime) :
    q ∣ n / smoothPart Y n ↔ q ∣ n ∧ Y ≤ q := by
  have hsplit := Nat.prod_primeFactors_pow_factorization hn
  set R := ∏ p ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) < Y), p ^ n.factorization p with hR
  have hnR : n = smoothPart Y n * R := by
    unfold smoothPart
    rw [hR, Finset.prod_filter_mul_prod_filter_not]; exact hsplit
  have hspos : 0 < smoothPart Y n := by
    unfold smoothPart; apply Finset.prod_pos; intro p hp
    exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos _
  have hdiv : n / smoothPart Y n = R := by
    have := Nat.mul_div_cancel_left R hspos
    rwa [← hnR] at this
  rw [hdiv]
  constructor
  · intro hqR
    rw [hR] at hqR
    obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).1 hqR
    have hp' := Finset.mem_filter.1 hp
    have hpp := Nat.prime_of_mem_primeFactors hp'.1
    have := (Nat.prime_dvd_prime_iff_eq hq hpp).1 (hq.dvd_of_dvd_pow hqp)
    subst this
    exact ⟨Nat.dvd_of_mem_primeFactors hp'.1, not_lt.1 hp'.2⟩
  · rintro ⟨hqn, hqY⟩
    have hmem : q ∈ n.primeFactors.filter (fun p : ℕ => ¬ (p : ℝ) < Y) :=
      Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hq, hqn, hn⟩, not_lt.2 hqY⟩
    have hfac : 1 ≤ n.factorization q := (hq.dvd_iff_one_le_factorization hn).1 hqn
    exact (dvd_pow_self q (by omega)).trans (Finset.dvd_prod_of_mem _ hmem)

lemma pf_div (n p : ℕ) (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) (hp2 : ¬ p ^ 2 ∣ n) :
    (n / p).primeFactors = n.primeFactors.erase p := by
  have hnp : n / p ≠ 0 := by
    have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpn) hp.pos; omega
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_erase]
  constructor
  · rintro ⟨hq, hqd, -⟩
    refine ⟨?_, hq, hqd.trans (Nat.div_dvd_of_dvd hpn), hn⟩
    rintro rfl
    exact hp2 (by rw [pow_two]; exact Nat.mul_dvd_of_dvd_div hpn hqd)
  · rintro ⟨hqp, hq, hqd, -⟩
    refine ⟨hq, ?_, hnp⟩
    have h1 : q ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' hpn]
    rcases (Nat.Prime.dvd_mul hq).1 h1 with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).1 h) hqp
    · exact h

lemma smooth_div (Y : ℝ) (n p : ℕ) (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) (hp2 : ¬ p ^ 2 ∣ n)
    (hpY : Y ≤ p) : smoothPart Y (n / p) = smoothPart Y n := by
  unfold smoothPart
  rw [pf_div n p hn hp hpn hp2, Finset.filter_erase,
    Finset.erase_eq_of_notMem (by simp only [Finset.mem_filter, not_and, not_lt]; intro _; exact hpY)]
  apply Finset.prod_congr rfl
  intro q hq
  have hqY := (Finset.mem_filter.1 hq).2
  have hqp : q ≠ p := by rintro rfl; linarith
  rw [Nat.factorization_div hpn, hp.factorization]
  simp [Ne.symm hqp]

lemma S_div (Y Pm : ℝ) (n p : ℕ) (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) (hp2 : ¬ p ^ 2 ∣ n)
    (hpS : p ∈ Sset Y Pm n) : (Sset Y Pm (n / p)).card + 1 = (Sset Y Pm n).card := by
  unfold Sset at hpS ⊢
  rw [pf_div n p hn hp hpn hp2, Finset.filter_erase, Finset.card_erase_add_one hpS]

lemma notRough_iff (Y Pm : ℝ) (n : ℕ) (hn : n ≠ 0) :
    ¬ roughGt Pm (n / smoothPart Y n) ↔ (Sset Y Pm n).Nonempty := by
  unfold roughGt
  constructor
  · intro h; push_neg at h
    obtain ⟨p, hp, hpd, hpP⟩ := h
    have := (rough_dvd_iff Y n hn p hp).1 hpd
    exact ⟨p, Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, this.1, hn⟩, this.2, hpP⟩⟩
  · rintro ⟨p, hpS⟩ h
    have h1 := Finset.mem_filter.1 hpS
    have hp := Nat.prime_of_mem_primeFactors h1.1
    have := h p hp ((rough_dvd_iff Y n hn p hp).2 ⟨Nat.dvd_of_mem_primeFactors h1.1, h1.2.1⟩)
    linarith [h1.2.2]

lemma card_pf_le (n : ℕ) (hn : n ≠ 0) : (n.primeFactors.card : ℝ) ≤ Real.log n / Real.log 2 := by
  have h1 : 2 ^ n.primeFactors.card ≤ n := by
    calc 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  have h2 : ((2:ℝ) ^ n.primeFactors.card) ≤ n := by exact_mod_cast h1
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]; exact h3

/-! ### The Ramaré-type decomposition -/

def alA (f : ArithmeticFunction ℂ) (Y Pm : ℝ) (p : ℕ) : ℂ :=
  if p.Prime ∧ Y ≤ (p:ℝ) ∧ (p:ℝ) ≤ Pm then f p else 0

def beB (f : ArithmeticFunction ℂ) (Y Pm X : ℝ) (m : ℕ) : ℂ :=
  if 1 < m ∧ (m:ℝ) ≤ X ∧ (smoothPart Y m : ℝ) ≤ Pm then
    f m / (((Sset Y Pm m).card : ℂ) + 1) else 0

def alJ (f : ArithmeticFunction ℂ) (Y Pm : ℝ) (j p : ℕ) : ℂ :=
  if 2 ^ j < p ∧ p ≤ 2 ^ (j + 1) then alA f Y Pm p else 0

def beK (f : ArithmeticFunction ℂ) (Y Pm X : ℝ) (k m : ℕ) : ℂ :=
  if 2 ^ k < m ∧ m ≤ 2 ^ (k + 1) then beB f Y Pm X m else 0

def errF (f : ArithmeticFunction ℂ) (x Y Pm : ℝ) (n : ℕ) : ℂ :=
  (if inA3 x Y Pm n then f n else 0) - Spec.conv (alA f Y Pm) (beB f Y Pm (2 * x)) n

lemma alA_norm (f : ArithmeticFunction ℂ) (hf1 : ∀ n, ‖f n‖ ≤ 1) (Y Pm : ℝ) (p : ℕ) :
    ‖alA f Y Pm p‖ ≤ 1 := by
  unfold alA; split_ifs
  · exact hf1 p
  · simp

lemma beB_norm (f : ArithmeticFunction ℂ) (hf1 : ∀ n, ‖f n‖ ≤ 1) (Y Pm X : ℝ) (m : ℕ) :
    ‖beB f Y Pm X m‖ ≤ 1 := by
  unfold beB; split_ifs
  · rw [norm_div]
    have h1 : (1:ℝ) ≤ ‖((Sset Y Pm m).card : ℂ) + 1‖ := by
      have : ((Sset Y Pm m).card : ℂ) + 1 = (((Sset Y Pm m).card + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos _
    exact (div_le_self (norm_nonneg _) h1).trans (hf1 m)
  · simp

lemma alJ_norm (f : ArithmeticFunction ℂ) (hf1 : ∀ n, ‖f n‖ ≤ 1) (Y Pm : ℝ) (j p : ℕ) :
    ‖alJ f Y Pm j p‖ ≤ 1 := by
  unfold alJ; split_ifs
  · exact alA_norm f hf1 Y Pm p
  · simp

lemma beK_norm (f : ArithmeticFunction ℂ) (hf1 : ∀ n, ‖f n‖ ≤ 1) (Y Pm X : ℝ) (k m : ℕ) :
    ‖beK f Y Pm X k m‖ ≤ 1 := by
  unfold beK; split_ifs
  · exact beB_norm f hf1 Y Pm X m
  · simp

lemma conv_eq_S (f : ArithmeticFunction ℂ) (Y Pm : ℝ) (β : ℕ → ℂ) (n : ℕ) (hn : n ≠ 0) :
    Spec.conv (alA f Y Pm) β n = ∑ p ∈ Sset Y Pm n, f p * β (n / p) := by
  unfold Spec.conv
  have hsub : Sset Y Pm n ⊆ n.divisors := by
    intro p hp
    have := (Finset.mem_filter.1 hp).1
    exact Nat.mem_divisors.2 ⟨Nat.dvd_of_mem_primeFactors this, hn⟩
  have h0 : ∀ p ∈ n.divisors, p ∉ Sset Y Pm n → alA f Y Pm p * β (n / p) = 0 := by
    intro p hpd hpS
    unfold alA; rw [if_neg, zero_mul]
    rintro ⟨hpp, h1, h2⟩
    exact hpS (Finset.mem_filter.2
      ⟨Nat.mem_primeFactors.2 ⟨hpp, Nat.dvd_of_mem_divisors hpd, hn⟩, h1, h2⟩)
  rw [← Finset.sum_subset hsub h0]
  apply Finset.sum_congr rfl; intro p hp
  have h1 := Finset.mem_filter.1 hp
  unfold alA; rw [if_pos ⟨Nat.prime_of_mem_primeFactors h1.1, h1.2⟩]

lemma ramare (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative) (x Y Pm : ℝ) (hx : 0 ≤ x)
    (hPm : Pm ≤ x) (n : ℕ) (hn1 : x < n) (hn2 : (n:ℝ) ≤ 2 * x)
    (hgood : ∀ p : ℕ, p.Prime → Y ≤ p → ¬ p ^ 2 ∣ n) :
    Spec.conv (alA f Y Pm) (beB f Y Pm (2 * x)) n = if inA3 x Y Pm n then f n else 0 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1; linarith
  rw [conv_eq_S f Y Pm _ n hn0]
  have hterm : ∀ p ∈ Sset Y Pm n, f p * beB f Y Pm (2 * x) (n / p)
      = if (smoothPart Y n : ℝ) ≤ Pm then f n / ((Sset Y Pm n).card : ℂ) else 0 := by
    intro p hp
    have h1 := Finset.mem_filter.1 hp
    have hpp := Nat.prime_of_mem_primeFactors h1.1
    have hpn := Nat.dvd_of_mem_primeFactors h1.1
    have hp2 := hgood p hpp h1.2.1
    have hpltn : p < n := by
      have : (p:ℝ) < n := by linarith [h1.2.2]
      exact_mod_cast this
    have hm1 : 1 < n / p := by
      by_contra hc; push_neg at hc
      have : n ≤ p := by
        calc n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
          _ ≤ p * 1 := Nat.mul_le_mul_left p hc
          _ = p := mul_one p
      omega
    have hm2 : ((n / p : ℕ) : ℝ) ≤ 2 * x := by
      have : n / p ≤ n := Nat.div_le_self n p
      have : ((n / p : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      linarith
    have hsm := smooth_div Y n p hn0 hpp hpn hp2 h1.2.1
    have hcard := S_div Y Pm n p hn0 hpp hpn hp2 hp
    have hcop : Nat.Coprime p (n / p) := (Nat.Prime.coprime_iff_not_dvd hpp).2
      (fun h => hp2 (by rw [pow_two]; exact Nat.mul_dvd_of_dvd_div hpn h))
    have hfm : f n = f p * f (n / p) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hpn]
      exact hf.map_mul_of_coprime hcop
    unfold beB
    rw [hsm]
    by_cases hc : (smoothPart Y n : ℝ) ≤ Pm
    · rw [if_pos ⟨hm1, hm2, hc⟩, if_pos hc]
      have hc' : ((Sset Y Pm (n / p)).card : ℂ) + 1 = ((Sset Y Pm n).card : ℂ) := by
        exact_mod_cast hcard
      rw [hc', hfm]; ring
    · rw [if_neg (fun h => hc h.2.2), if_neg hc, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hiff : inA3 x Y Pm n ↔ (smoothPart Y n : ℝ) ≤ Pm ∧ (Sset Y Pm n).Nonempty := by
    unfold inA3; rw [notRough_iff Y Pm n hn0]
    exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨hn1, hn2, h.1, h.2⟩⟩
  by_cases hc : (smoothPart Y n : ℝ) ≤ Pm
  · by_cases hne : (Sset Y Pm n).Nonempty
    · rw [if_pos hc, if_pos (hiff.2 ⟨hc, hne⟩)]
      have : ((Sset Y Pm n).card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hne).ne'
      field_simp
    · rw [if_neg (fun h => hne (hiff.1 h).2)]
      rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  · rw [if_neg hc, if_neg (fun h => hc (hiff.1 h).1), mul_zero]

lemma err_bound (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative) (hf1 : ∀ n, ‖f n‖ ≤ 1)
    (x Y Pm : ℝ) (hx : 0 ≤ x) (hPm : Pm ≤ x) (n : ℕ) (hn1 : x < n) (hn2 : (n:ℝ) ≤ 2 * x) :
    ‖errF f x Y Pm n‖ ≤ 1 + Real.log (2 * x) / Real.log 2 ∧
    (errF f x Y Pm n ≠ 0 → ∃ p : ℕ, p.Prime ∧ Y ≤ p ∧ p ^ 2 ∣ n) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1; linarith
  have hnpos : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  constructor
  · unfold errF
    have hG : ‖(if inA3 x Y Pm n then f n else 0)‖ ≤ 1 := by
      split_ifs
      · exact hf1 n
      · simp
    have hC : ‖Spec.conv (alA f Y Pm) (beB f Y Pm (2 * x)) n‖
        ≤ Real.log (2 * x) / Real.log 2 := by
      rw [conv_eq_S f Y Pm _ n hn0]
      calc _ ≤ ∑ p ∈ Sset Y Pm n, ‖f p * beB f Y Pm (2 * x) (n / p)‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ Sset Y Pm n, (1:ℝ) := by
            apply Finset.sum_le_sum; intro p _
            rw [norm_mul]
            exact mul_le_one₀ (hf1 p) (norm_nonneg _) (beB_norm f hf1 Y Pm _ _)
        _ = (Sset Y Pm n).card := by simp
        _ ≤ n.primeFactors.card := by exact_mod_cast Finset.card_filter_le _ _
        _ ≤ Real.log n / Real.log 2 := card_pf_le n hn0
        _ ≤ Real.log (2 * x) / Real.log 2 :=
            div_le_div_of_nonneg_right (Real.log_le_log hnpos hn2) (Real.log_nonneg (by norm_num))
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add hG hC
  · intro hne
    by_contra hc
    push_neg at hc
    apply hne
    unfold errF
    rw [ramare f hf x Y Pm hx hPm n hn1 hn2 hc, sub_self]

/-! ### Counting `n ≤ N` divisible by `p²`, `p ≥ Y` -/

lemma bad_card (Y : ℝ) (hY : 0 < Y) (N : ℕ) :
    (((Finset.Icc 1 N).filter (fun n => ∃ p : ℕ, p.Prime ∧ Y ≤ p ∧ p ^ 2 ∣ n)).card : ℝ)
      ≤ 2 * N / Y := by
  set K0 := ⌈Y⌉₊ - 1 with hK0
  have hceil : 0 < ⌈Y⌉₊ := Nat.ceil_pos.2 hY
  have hsub : (Finset.Icc 1 N).filter (fun n => ∃ p : ℕ, p.Prime ∧ Y ≤ p ∧ p ^ 2 ∣ n)
      ⊆ (Finset.Ioo K0 (N + 1)).biUnion (fun k => (Finset.Ioc 0 N).filter (fun n => k ^ 2 ∣ n)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, p, hp, hpY, hpd⟩ := hn
    rw [Finset.mem_biUnion]
    refine ⟨p, ?_, ?_⟩
    · rw [Finset.mem_Ioo]
      have h1 : ⌈Y⌉₊ ≤ p := Nat.ceil_le.2 hpY
      have h2 : p ≤ n := Nat.le_of_dvd (by omega) (dvd_trans (dvd_pow_self p (by norm_num)) hpd)
      omega
    · rw [Finset.mem_filter, Finset.mem_Ioc]; exact ⟨⟨by omega, hnN⟩, hpd⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  simp only [Nat.Ioc_filter_dvd_card_eq_div] at hcard
  have hcast : (((Finset.Icc 1 N).filter (fun n => ∃ p : ℕ, p.Prime ∧ Y ≤ p ∧ p ^ 2 ∣ n)).card : ℝ)
      ≤ ∑ k ∈ Finset.Ioo K0 (N + 1), ((N / k ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  have h2 : ∑ k ∈ Finset.Ioo K0 (N + 1), ((N / k ^ 2 : ℕ) : ℝ) ≤ N * (2 / ((K0:ℝ) + 1)) := by
    calc _ ≤ ∑ k ∈ Finset.Ioo K0 (N + 1), (N:ℝ) * ((k:ℝ) ^ 2)⁻¹ := by
          apply Finset.sum_le_sum; intro k _
          calc ((N / k ^ 2 : ℕ) : ℝ) ≤ (N:ℝ) / ((k ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
            _ = _ := by push_cast; ring
      _ = N * ∑ k ∈ Finset.Ioo K0 (N + 1), ((k:ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ N * (2 / ((K0:ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le K0 (N + 1)) (Nat.cast_nonneg _)
  have h3 : (K0:ℝ) + 1 = (⌈Y⌉₊ : ℝ) := by
    rw [hK0, Nat.cast_sub hceil]; push_cast; ring
  have h4 : Y ≤ (⌈Y⌉₊ : ℝ) := Nat.le_ceil Y
  have h5 : 2 / ((K0:ℝ) + 1) ≤ 2 / Y := by
    rw [h3]; exact div_le_div_of_nonneg_left (by norm_num) hY h4
  calc _ ≤ _ := hcast
    _ ≤ _ := h2
    _ ≤ (N:ℝ) * (2 / Y) := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
    _ = 2 * N / Y := by ring


/-! ### Real-power bookkeeping for one dyadic box -/

lemma logpow (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ 25 ≤ c * x ^ ε := by
  refine ⟨(25 / ε) ^ 25, by positivity, fun x hx => ?_⟩
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x ^ (ε / 25) / (ε / 25) :=
    Real.log_le_rpow_div (by linarith) (by positivity)
  have h2 : x ^ (ε / 25) / (ε / 25) = (25 / ε) * x ^ (ε / 25) := by field_simp
  rw [h2] at h1
  calc (Real.log x) ^ 25 ≤ ((25 / ε) * x ^ (ε / 25)) ^ 25 := pow_le_pow_left₀ hl0 h1 25
    _ = (25 / ε) ^ 25 * x ^ ε := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (ε / 25)), ← Real.rpow_mul (by linarith)]
      congr 2; push_cast; ring

lemma T1 (x P Q η : ℝ) (hx : 1 ≤ x) (hP : 0 < P) (hQ : 1 ≤ Q) (hη : 0 < η)
    (hPP : P ≤ x ^ (1 - 2 * η) / Q ^ 2) :
    (2 * x) ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q ≤ 2 * x ^ (1 - η / 2) := by
  have hx0 : 0 < x := by linarith
  have hPQ : P * Q ^ 2 ≤ x ^ (1 - 2 * η) := by
    rwa [le_div_iff₀ (by positivity)] at hPP
  have h1 : P ^ (1 / 2 : ℝ) * Q ≤ x ^ (1 / 2 - η) := by
    have ha : 0 ≤ P ^ (1 / 2 : ℝ) * Q := by positivity
    have hb : 0 ≤ x ^ (1 / 2 - η) := by positivity
    have hsq : (P ^ (1 / 2 : ℝ) * Q) ^ 2 ≤ (x ^ (1 / 2 - η)) ^ 2 := by
      rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hP.le,
        ← Real.rpow_natCast (x ^ (1 / 2 - η)) 2, ← Real.rpow_mul hx0.le]
      have : (1 / 2 - η) * ((2:ℕ):ℝ) = 1 - 2 * η := by push_cast; ring
      rw [this]; exact hPQ
    nlinarith
  have h2 : (2 * x) ^ (1 / 2 : ℝ) = 2 ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
    Real.mul_rpow (by norm_num) hx0.le
  have h3 : (2:ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    calc (2:ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h4 : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 - η) ≤ x ^ (1 - η / 2) := by
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc (2 * x) ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q
        = 2 ^ (1 / 2 : ℝ) * (x ^ (1 / 2 : ℝ) * (P ^ (1 / 2 : ℝ) * Q)) := by rw [h2]; ring
    _ ≤ 2 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 - η)) :=
        mul_le_mul h3 (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity) (by norm_num)
    _ ≤ 2 * x ^ (1 - η / 2) := by linarith

lemma T2 (x P ℓ : ℝ) (hx : 0 < x) (hℓ : 1 ≤ ℓ) (hP : ℓ ^ 100 / 2 ≤ P) :
    2 * x * P ^ (-(1 / 4 : ℝ)) ≤ 4 * (x / ℓ ^ 25) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have h1 : ℓ ^ 25 / 2 ≤ P ^ (1 / 4 : ℝ) := by
    have h4 : (ℓ ^ 25 / 2) ^ (4:ℕ) ≤ P := by
      have : (ℓ ^ 25 / 2) ^ 4 = ℓ ^ 100 / 16 := by ring
      rw [this]
      have : 0 ≤ ℓ ^ 100 := by positivity
      linarith
    calc ℓ ^ 25 / 2 = ((ℓ ^ 25 / 2) ^ (4:ℕ)) ^ ((4:ℕ)⁻¹ : ℝ) :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ P ^ ((4:ℕ)⁻¹ : ℝ) := Real.rpow_le_rpow (by positivity) h4 (by positivity)
      _ = P ^ (1 / 4 : ℝ) := by norm_num
  have hpos : 0 < P ^ (1 / 4 : ℝ) := by positivity
  rw [Real.rpow_neg hP0.le, ← div_eq_mul_inv, div_le_iff₀ hpos]
  calc 2 * x = 4 * (x / ℓ ^ 25) * (ℓ ^ 25 / 2) := by field_simp; ring
    _ ≤ 4 * (x / ℓ ^ 25) * P ^ (1 / 4 : ℝ) := by gcongr

lemma T3 (x s η : ℝ) (hx : 1 ≤ x) (hs : x ^ (2 * η) ≤ s) :
    2 * x * s ^ (-(1 / 4 : ℝ)) ≤ 2 * x ^ (1 - η / 2) := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h1 : x ^ (η / 2) ≤ s ^ (1 / 4 : ℝ) := by
    calc x ^ (η / 2) = (x ^ (2 * η)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul hx0.le]; congr 1; ring
      _ ≤ s ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hs (by norm_num)
  have hpos : 0 < s ^ (1 / 4 : ℝ) := by positivity
  rw [Real.rpow_neg hs0.le, ← div_eq_mul_inv, div_le_iff₀ hpos]
  calc 2 * x = 2 * (x ^ (1 - η / 2) * x ^ (η / 2)) := by
        rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
    _ ≤ 2 * (x ^ (1 - η / 2) * s ^ (1 / 4 : ℝ)) := by gcongr
    _ = 2 * x ^ (1 - η / 2) * s ^ (1 / 4 : ℝ) := by ring

lemma T4 (x s η : ℝ) (hx : 1 ≤ x) (hs0 : 0 ≤ s) (hs : s ≤ x ^ (1 - 2 * η)) :
    (2 * x) ^ (3 / 4 : ℝ) * s ^ (1 / 4 : ℝ) ≤ 2 * x ^ (1 - η / 2) := by
  have hx0 : 0 < x := by linarith
  have h1 : s ^ (1 / 4 : ℝ) ≤ x ^ ((1 - 2 * η) / 4) := by
    calc s ^ (1 / 4 : ℝ) ≤ (x ^ (1 - 2 * η)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hs0 hs (by norm_num)
      _ = x ^ ((1 - 2 * η) / 4) := by rw [← Real.rpow_mul hx0.le]; congr 1; ring
  have h2 : (2 * x) ^ (3 / 4 : ℝ) = 2 ^ (3 / 4 : ℝ) * x ^ (3 / 4 : ℝ) :=
    Real.mul_rpow (by norm_num) hx0.le
  have h3 : (2:ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
    calc (2:ℝ) ^ (3 / 4 : ℝ) ≤ 2 ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h4 : x ^ (3 / 4 : ℝ) * x ^ ((1 - 2 * η) / 4) = x ^ (1 - η / 2) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  calc (2 * x) ^ (3 / 4 : ℝ) * s ^ (1 / 4 : ℝ)
        = 2 ^ (3 / 4 : ℝ) * (x ^ (3 / 4 : ℝ) * s ^ (1 / 4 : ℝ)) := by rw [h2]; ring
    _ ≤ 2 * (x ^ (3 / 4 : ℝ) * x ^ ((1 - 2 * η) / 4)) :=
        mul_le_mul h3 (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity) (by norm_num)
    _ = 2 * x ^ (1 - η / 2) := by rw [h4]

lemma T5 (x Q P M A1 B1 η : ℝ) (hx : 1 ≤ x) (hη : η < 1) (hQ : 0 ≤ Q)
    (hQx : Q ≤ x ^ (1 / 2 : ℝ)) (hPM : P * M ≤ 2 * x) (hA : A1 ≤ 3 * P) (hB : B1 ≤ 3 * M)
    (hA0 : 0 ≤ A1) (hB0 : 0 ≤ B1) :
    Q / (2 * x) * A1 * B1 ≤ 9 * x ^ (1 - η / 2) := by
  have hx0 : 0 < x := by linarith
  have h1 : A1 * B1 ≤ 18 * x := by nlinarith
  have h2 : Q / (2 * x) * A1 * B1 ≤ 9 * Q := by
    rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 hQ
    nlinarith
  have h3 : x ^ (1 / 2 : ℝ) ≤ x ^ (1 - η / 2) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  linarith

/-- One dyadic box `p ∈ (P, 2P]`, `m ∈ (M, 2M]`, through `typeII_proved`. -/
lemma box_bound (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) : ∃ Kt : ℝ, 0 ≤ Kt ∧
    ∀ (x Q : ℝ), 10 ≤ x → 1 ≤ Q → Q ≤ x ^ (1 / 2 - 2 * η) →
    ∀ (s : ℕ) (h : ℤ), x ^ (2 * η) ≤ s → (s : ℝ) ≤ x ^ (1 - 2 * η) → IsCoprime h (s : ℤ) →
    ∀ (P M : ℝ), 1 ≤ P → 1 ≤ M → P * M ≤ 2 * x → (Real.log x) ^ 100 / 2 ≤ P →
      P ≤ x ^ (1 - 2 * η) / Q ^ 2 →
    ∀ (α β : ℕ → ℂ), (∀ p, ‖α p‖ ≤ 1) → (∀ m, ‖β m‖ ≤ 1) →
      (∀ p : ℕ, ¬ (P < p ∧ (p : ℝ) ≤ 2 * P) → α p = 0) →
      (∀ m : ℕ, ¬ (M < m ∧ (m : ℝ) ≤ 2 * M) → β m = 0) →
    ∀ (L U : ℕ), x < L → (U : ℝ) ≤ 2 * x →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => Spec.conv α β n * Spec.e (h * n / s)) L U q (a q)‖
        ≤ Kt * (x / (Real.log x) ^ 6) := by
  obtain ⟨K2, hK2⟩ := typeII_proved 0 le_rfl
  obtain ⟨c, hc, hcx⟩ := logpow (η / 2) (by positivity)
  refine ⟨|K2| * (Real.sqrt 2 * 4 ^ 19 * (6 * c + 4) + 9 * c), by positivity, ?_⟩
  intro x Q hx hQ hQx s h hs1 hs2 hhs P M hP hM hPM hPY hPP α β hα1 hβ1 hαs hβs L U hL hU a ha
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hP0 : 0 < P := by linarith
  have hM0 : 0 < M := by linarith
  set ℓ := Real.log x with hℓdef
  have hℓ1 : 1 ≤ ℓ := by
    have : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith
    calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ ℓ := Real.log_le_log (Real.exp_pos 1) this
  have hℓ0 : 0 < ℓ := by linarith
  have hsR1 : (1:ℝ) ≤ s := le_trans (Real.one_le_rpow hx1 (by linarith)) hs1
  have hs1' : 1 ≤ s := by exact_mod_cast hsR1
  have hL1 : 1 ≤ L := by
    have : (1:ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hβ2 : (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖ ^ 2)
      ≤ 2 * M * (Real.log (2 * (2 * x))) ^ (0:ℝ) := by
    rw [Real.rpow_zero, mul_one]
    calc _ ≤ ∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), (if M < (m:ℝ) then (1:ℝ) else 0) := by
          apply Finset.sum_le_sum; intro m _
          split_ifs with hm
          · have h0 := norm_nonneg (β m)
            calc ‖β m‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ h0 (hβ1 m) 2
              _ = 1 := one_pow 2
          · rw [hβs m (fun h' => hm h'.1)]; simp
      _ = (((Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M < m)).card : ℝ) := by
          rw [Finset.sum_boole]
      _ ≤ ((Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊).card : ℝ) := by
          apply Nat.cast_le.2
          apply Finset.card_le_card
          intro m hm
          rw [Finset.mem_filter, Finset.mem_range] at hm
          rw [Finset.mem_Ioc]
          exact ⟨(Nat.floor_lt hM0.le).2 hm.2, by omega⟩
      _ ≤ 2 * M := by
          rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_le_floor (by linarith))]
          have h1 := Nat.floor_le (show (0:ℝ) ≤ 2 * M by linarith)
          have h2 := Nat.sub_one_lt_floor M
          linarith
  have hA1 : (∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖) ≤ 3 * P := by
    calc _ ≤ ∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), (1:ℝ) := Finset.sum_le_sum (fun p _ => hα1 p)
      _ = (⌊2 * P⌋₊ : ℝ) + 1 := by simp
      _ ≤ 3 * P := by
          have := Nat.floor_le (show (0:ℝ) ≤ 2 * P by linarith); linarith
  have hB1 : (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖) ≤ 3 * M := by
    calc _ ≤ ∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), (1:ℝ) := Finset.sum_le_sum (fun m _ => hβ1 m)
      _ = (⌊2 * M⌋₊ : ℝ) + 1 := by simp
      _ ≤ 3 * M := by
          have := Nat.floor_le (show (0:ℝ) ≤ 2 * M by linarith); linarith
  have key := hK2 (2 * x) P M Q 2 (by linarith) hP hM hQ hPM (by norm_num) s h hs1' hhs α β
    hα1 hαs hβs hβ2 L U hL1 (by linarith) a ha
  have he : ((19:ℝ) + 0 / 2) = ((19:ℕ):ℝ) := by norm_num
  rw [he, Real.rpow_natCast] at key
  have hlog40 : 0 ≤ Real.log (2 * (2 * x)) := Real.log_nonneg (by linarith)
  have hS0 : 0 ≤ (2 * x) ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q + 2 * x * P ^ (-(1 / 4 : ℝ))
      + 2 * x * (s:ℝ) ^ (-(1 / 4 : ℝ)) + (2 * x) ^ (3 / 4 : ℝ) * (s:ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hBr0 : 0 ≤ Real.sqrt 2 * Real.log (2 * (2 * x)) ^ 19 *
      ((2 * x) ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * Q + 2 * x * P ^ (-(1 / 4 : ℝ))
      + 2 * x * (s:ℝ) ^ (-(1 / 4 : ℝ)) + (2 * x) ^ (3 / 4 : ℝ) * (s:ℝ) ^ (1 / 4 : ℝ))
      + Q / (2 * x) * (∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖)
        * (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖) := by
    have h1 : 0 ≤ (∑ p ∈ Finset.range (⌊2 * P⌋₊ + 1), ‖α p‖) :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have h2 : 0 ≤ (∑ m ∈ Finset.range (⌊2 * M⌋₊ + 1), ‖β m‖) :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    positivity
  refine le_trans key ?_
  refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self K2) hBr0) ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (?_ : _ ≤ (Real.sqrt 2 * 4 ^ 19 * (6 * c + 4) + 9 * c) * (x / ℓ ^ 6)) (abs_nonneg K2))
    (le_of_eq (by ring))
  -- the bracket
  set V := x / ℓ ^ 25 with hV
  have hV0 : 0 ≤ V := by positivity
  have hW : x ^ (1 - η / 2) ≤ c * V := by
    rw [hV, mul_div_assoc', le_div_iff₀ (by positivity)]
    calc x ^ (1 - η / 2) * ℓ ^ 25 ≤ x ^ (1 - η / 2) * (c * x ^ (η / 2)) := by
          gcongr; exact hcx x hx1
      _ = c * (x ^ (1 - η / 2) * x ^ (η / 2)) := by ring
      _ = c * x := by rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
  have hl19 : ℓ ^ 19 * V = x / ℓ ^ 6 := by rw [hV]; field_simp
  have hV6 : V ≤ x / ℓ ^ 6 :=
    div_le_div_of_nonneg_left hx0.le (by positivity) (pow_le_pow_right₀ hℓ1 (by norm_num))
  have hlog4 : Real.log (2 * (2 * x)) ≤ 4 * ℓ := by
    rw [show (2:ℝ) * (2 * x) = 4 * x by ring, Real.log_mul (by norm_num) hx0.ne']
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
    linarith
  have hL : Real.log (2 * (2 * x)) ^ 19 ≤ 4 ^ 19 * ℓ ^ 19 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hlog40 hlog4 19
  have hT1 := T1 x P Q η hx1 hP0 hQ hη hPP
  have hT2 := T2 x P ℓ hx0 hℓ1 hPY
  have hT3 := T3 x s η hx1 hs1
  have hT4 := T4 x s η hx1 (by positivity) hs2
  have hQhalf : Q ≤ x ^ (1 / 2 : ℝ) :=
    hQx.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hT5 := T5 x Q P M _ _ η hx1 (by linarith) hQ0 hQhalf hPM hA1 hB1
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  calc _ ≤ Real.sqrt 2 * (4 ^ 19 * ℓ ^ 19) * (6 * (c * V) + 4 * V) + 9 * (c * V) := by
        refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hL (Real.sqrt_nonneg 2)) ?_
          (by positivity) (by positivity)) ?_
        · linarith
        · linarith
    _ = Real.sqrt 2 * 4 ^ 19 * (6 * c + 4) * (ℓ ^ 19 * V) + 9 * c * V := by ring
    _ ≤ Real.sqrt 2 * 4 ^ 19 * (6 * c + 4) * (x / ℓ ^ 6) + 9 * c * (x / ℓ ^ 6) := by
        rw [hl19]
        have := mul_le_mul_of_nonneg_left hV6 (by positivity : (0:ℝ) ≤ 9 * c)
        linarith
    _ = _ := by ring

/-! ### Assembly -/

def DJK (f : ArithmeticFunction ℂ) (Y Pm X : ℝ) (s : ℕ) (h : ℤ) (L U : ℕ) (a : ℕ → ℕ)
    (j k q : ℕ) : ℂ :=
  Spec.Delta (fun n => Spec.conv (alJ f Y Pm j) (beK f Y Pm X k) n * Spec.e (h * n / s)) L U q (a q)

def DE (f : ArithmeticFunction ℂ) (x Y Pm : ℝ) (s : ℕ) (h : ℤ) (L U : ℕ) (a : ℕ → ℕ)
    (q : ℕ) : ℂ :=
  Spec.Delta (fun n => errF f x Y Pm n * Spec.e (h * n / s)) L U q (a q)

lemma Jbound (x ℓ : ℝ) (hx : 10 ≤ x) (hℓ : Real.log x = ℓ) :
    ((Nat.log 2 ⌊2 * x⌋₊ + 1 : ℕ) : ℝ) ≤ 5 * ℓ := by
  have hx0 : 0 < x := by linarith
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hN1 : (1:ℝ) ≤ (⌊2 * x⌋₊ : ℕ) := by
    have : (1:ℕ) ≤ ⌊2 * x⌋₊ := Nat.le_floor (by push_cast; linarith)
    exact_mod_cast this
  have h1 : (Nat.log 2 ⌊2 * x⌋₊ : ℝ) ≤ Real.logb 2 (⌊2 * x⌋₊ : ℕ) := Real.natLog_le_logb _ 2
  have hl0 : 0 ≤ Real.log (⌊2 * x⌋₊ : ℕ) := Real.log_nonneg hN1
  have h2 : Real.logb 2 (⌊2 * x⌋₊ : ℕ) ≤ 2 * Real.log (⌊2 * x⌋₊ : ℕ) := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hl2.le hl0
    linarith
  have h3 : Real.log (⌊2 * x⌋₊ : ℕ) ≤ Real.log (2 * x) :=
    Real.log_le_log (by linarith) (Nat.floor_le (by linarith))
  have h4 : Real.log (2 * x) = Real.log 2 + ℓ := by rw [Real.log_mul (by norm_num) hx0.ne', hℓ]
  have h5 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h6 : 1 ≤ ℓ := by
    rw [← hℓ]
    have : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith
    calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) this
  push_cast
  linarith

theorem pieceA3_aux : PieceBound inA3 (fun x => x * (Real.log x) ^ (-(4 : ℝ))) := by
  intro η hη hη'
  obtain ⟨Kt, hKt0, hKt⟩ := box_bound η hη hη'
  obtain ⟨Cw, hCw, hw⟩ := w_als
  refine ⟨25 * Kt + 20 * Cw, ?_⟩
  intro f hf hf1 x Q hx hQ hQx s h hs1 hs2 hhs L U hL hU a ha
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hJℓ0 := Jbound x (Real.log x) hx rfl
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, Real.log x = ℓ := ⟨_, rfl⟩
  rw [hℓdef] at hJℓ0
  have hℓ1 : 1 ≤ ℓ := by
    rw [← hℓdef]
    have : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith
    calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) this
  have hℓ0 : 0 < ℓ := by linarith
  have hPmeq0 : Pmaxof x Q η = x ^ (1 - 2 * η) / Q ^ 2 := rfl
  have hY0eq : Y0of x = ℓ ^ 100 := by rw [← hℓdef]; rfl
  generalize hYd : Y0of x = Y at hY0eq ⊢
  generalize hPd : Pmaxof x Q η = Pm at hPmeq0 ⊢
  have hY0 : 0 < Y := by rw [hY0eq]; positivity
  have hPmx : Pm ≤ x := by
    rw [hPmeq0]
    have h1 : x ^ (1 - 2 * η) ≤ x := by
      calc x ^ (1 - 2 * η) ≤ x ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := Real.rpow_one x
    have h2 : x ^ (1 - 2 * η) / Q ^ 2 ≤ x ^ (1 - 2 * η) :=
      div_le_self (by positivity) (one_le_pow₀ hQ)
    linarith
  have hQhalf : Q ≤ x ^ (1 / 2 : ℝ) :=
    hQx.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hhalfx : x ^ (1 / 2 : ℝ) ≤ x := by
    calc x ^ (1 / 2 : ℝ) ≤ x ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hQ2 : Q ^ 2 ≤ x := by
    calc Q ^ 2 ≤ (x ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) hQhalf 2
      _ = x := by rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hx0.le]
  have hQx' : Q ≤ x := hQhalf.trans hhalfx
  have hlog2x : Real.log (2 * x) ≤ 2 * ℓ := by
    rw [Real.log_mul (by norm_num) hx0.ne', hℓdef]
    have := Real.log_two_lt_d9
    linarith
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  -- the number of dyadic boxes
  obtain ⟨J, hJdef⟩ : ∃ J, Nat.log 2 ⌊2 * x⌋₊ + 1 = J := ⟨_, rfl⟩
  have hJℓ : (J:ℝ) ≤ 5 * ℓ := by rw [← hJdef]; exact hJℓ0
  have hJ : ∀ m : ℕ, (m:ℝ) ≤ 2 * x → m ≤ 2 ^ J := by
    intro m hm
    have h1 : m ≤ ⌊2 * x⌋₊ := Nat.le_floor hm
    have h2 : ⌊2 * x⌋₊ < 2 ^ (Nat.log 2 ⌊2 * x⌋₊).succ := Nat.lt_pow_succ_log_self (by norm_num) _
    rw [← hJdef]
    exact (h1.trans h2.le)
  -- the decomposition
  have hαsum : alA f Y Pm = fun p => ∑ j ∈ Finset.range J, alJ f Y Pm j p := by
    funext p
    simp only [alJ]
    rw [tele]
    by_cases h0 : alA f Y Pm p = 0
    · rw [h0]; simp
    · have hc : p.Prime ∧ Y ≤ p ∧ (p:ℝ) ≤ Pm := by
        by_contra hc; exact h0 (by unfold alA; rw [if_neg hc])
      have hpx : (p:ℝ) ≤ 2 * x := by linarith [hc.2.2]
      rw [if_pos ⟨hc.1.one_lt, hJ p hpx⟩]
  have hβsum : beB f Y Pm (2 * x) = fun m => ∑ k ∈ Finset.range J, beK f Y Pm (2 * x) k m := by
    funext m
    simp only [beK]
    rw [tele]
    by_cases h0 : beB f Y Pm (2 * x) m = 0
    · rw [h0]; simp
    · have hc : 1 < m ∧ (m:ℝ) ≤ 2 * x ∧ (smoothPart Y m : ℝ) ≤ Pm := by
        by_contra hc; exact h0 (by unfold beB; rw [if_neg hc])
      rw [if_pos ⟨hc.1, hJ m hc.2.1⟩]
  have hconv : ∀ n, Spec.conv (alA f Y Pm) (beB f Y Pm (2 * x)) n * Spec.e (h * n / s)
      = ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
          Spec.conv (alJ f Y Pm j) (beK f Y Pm (2 * x) k) n * Spec.e (h * n / s) := by
    intro n
    rw [hαsum, hβsum, conv_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_mul _ _ _)
  have hF : (fun n : ℕ => (if inA3 x Y Pm n then f n else 0) * Spec.e (h * n / s))
      = fun n => (∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
          Spec.conv (alJ f Y Pm j) (beK f Y Pm (2 * x) k) n * Spec.e (h * n / s))
        + errF f x Y Pm n * Spec.e (h * n / s) := by
    funext n
    rw [← hconv n]
    unfold errF
    ring
  have hsplit : ∀ q, Spec.Delta (fun n : ℕ => (if inA3 x Y Pm n then f n else 0)
        * Spec.e (h * n / s)) L U q (a q)
      = (∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J, DJK f Y Pm (2 * x) s h L U a j k q)
        + DE f x Y Pm s h L U a q := by
    intro q
    rw [hF, Delta_add, Delta_fsum]
    have e1 : ∀ j ∈ Finset.range J, Spec.Delta (fun n => ∑ k ∈ Finset.range J,
        Spec.conv (alJ f Y Pm j) (beK f Y Pm (2 * x) k) n * Spec.e (h * n / s)) L U q (a q)
        = ∑ k ∈ Finset.range J, DJK f Y Pm (2 * x) s h L U a j k q := by
      intro j _
      rw [Delta_fsum]
      rfl
    rw [Finset.sum_congr rfl e1]
    rfl
  -- each box
  have hjk : ∀ j k : ℕ, ∑ q ∈ Spec.dyadic Q, ‖DJK f Y Pm (2 * x) s h L U a j k q‖
      ≤ Kt * (x / ℓ ^ 6) := by
    intro j k
    unfold DJK
    have hzero : (∀ n, L ≤ n → n ≤ U →
          Spec.conv (alJ f Y Pm j) (beK f Y Pm (2 * x) k) n = 0) →
        ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => Spec.conv (alJ f Y Pm j)
          (beK f Y Pm (2 * x) k) n * Spec.e (h * n / s)) L U q (a q)‖
          ≤ Kt * (x / ℓ ^ 6) := by
      intro hz
      have : ∀ q, Spec.Delta (fun n => Spec.conv (alJ f Y Pm j)
          (beK f Y Pm (2 * x) k) n * Spec.e (h * n / s)) L U q (a q) = 0 := by
        intro q
        rw [Delta_congr _ (fun _ => 0) L U q (a q) (fun n h1 h2 => by rw [hz n h1 h2, zero_mul]),
          Delta_zero]
      simp only [this, norm_zero, Finset.sum_const_zero]
      positivity
    by_cases hA : ∃ p, alJ f Y Pm j p ≠ 0
    · obtain ⟨p0, hp0⟩ := hA
      have hb : 2 ^ j < p0 ∧ p0 ≤ 2 ^ (j + 1) := by
        by_contra hc; apply hp0; unfold alJ; rw [if_neg hc]
      have hc : p0.Prime ∧ Y ≤ p0 ∧ (p0:ℝ) ≤ Pm := by
        by_contra hc; apply hp0; unfold alJ alA; rw [if_neg hc]; simp
      have hb' := (box_cast j p0).2 hb
      by_cases hPM : (2:ℝ) ^ j * 2 ^ k ≤ 2 * x
      · have hres := hKt x Q hx hQ hQx s h hs1 hs2 hhs ((2:ℝ) ^ j) ((2:ℝ) ^ k)
          (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) hPM ?_ ?_
          (alJ f Y Pm j) (beK f Y Pm (2 * x) k)
          (alJ_norm f hf1 _ _ j) (beK_norm f hf1 _ _ _ k) ?_ ?_ L U hL hU a ha
        · rw [hℓdef] at hres; exact hres
        · have : Y ≤ 2 * 2 ^ j := le_trans hc.2.1 hb'.2
          rw [hY0eq] at this
          rw [hℓdef]
          linarith
        · have : (2:ℝ) ^ j ≤ Pm := le_trans hb'.1.le hc.2.2
          rw [← hPmeq0]; exact this
        · intro p hp
          unfold alJ; rw [if_neg (fun h' => hp ((box_cast j p).2 h'))]
        · intro m hm
          unfold beK; rw [if_neg (fun h' => hm ((box_cast k m).2 h'))]
      · apply hzero
        intro n hn1 hn2
        unfold Spec.conv
        apply Finset.sum_eq_zero
        intro d hd
        by_contra hne
        have ha' := left_ne_zero_of_mul hne
        have hb'' := right_ne_zero_of_mul hne
        have h1 : 2 ^ j < d := by
          by_contra hc; apply ha'; unfold alJ; rw [if_neg (fun h' => hc h'.1)]
        have h2 : 2 ^ k < n / d := by
          by_contra hc; apply hb''; unfold beK; rw [if_neg (fun h' => hc h'.1)]
        have hdn : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        have h3 : 2 ^ j * 2 ^ k < n := by
          calc 2 ^ j * 2 ^ k < d * (n / d) := Nat.mul_lt_mul'' h1 h2
            _ = n := hdn
        have h4 : (2:ℝ) ^ j * 2 ^ k < n := by exact_mod_cast h3
        have h5 : (n:ℝ) ≤ 2 * x := le_trans (by exact_mod_cast hn2) hU
        exact hPM (by linarith)
    · push_neg at hA
      apply hzero; intro n _ _
      unfold Spec.conv; apply Finset.sum_eq_zero; intro d _; rw [hA d, zero_mul]
  -- the exceptional set
  have hB0 : 1 + Real.log (2 * x) / Real.log 2 ≤ 5 * ℓ := by
    have hl0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
    have : Real.log (2 * x) / Real.log 2 ≤ 4 * ℓ := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hl2.le (by linarith : (0:ℝ) ≤ 4 * ℓ)
      linarith
    linarith
  have hE : ∑ q ∈ Spec.dyadic Q, ‖DE f x Y Pm s h L U a q‖ ≤ 20 * Cw * (x / ℓ ^ 4) := by
    unfold DE
    obtain ⟨E', hE'⟩ : ∃ E' : ℕ → ℂ,
        E' = fun n => if L ≤ n ∧ n ≤ U then errF f x Y Pm n else 0 := ⟨_, rfl⟩
    have hsupp : ∀ n : ℕ, ¬ (x < n ∧ (n : ℝ) ≤ 2 * x) → E' n = 0 := by
      intro n hn
      rw [hE']
      simp only
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply hn
      constructor
      · have : (L:ℝ) ≤ n := by exact_mod_cast h1
        linarith
      · have : (n:ℝ) ≤ U := by exact_mod_cast h2
        linarith
    have hw' := hw Q x ((h:ℝ) / (s:ℝ)) hQ (by linarith) E' hsupp a ha
    have hL1 : 1 ≤ L := by
      have : (1:ℝ) ≤ L := by linarith
      exact_mod_cast this
    have hUN : U ≤ ⌊2 * x⌋₊ := Nat.le_floor hU
    have hrw : ∀ q, Spec.Delta (fun n => E' n * Spec.e ((h:ℝ) / (s:ℝ) * n)) 1 ⌊2 * x⌋₊ q (a q)
        = Spec.Delta (fun n => errF f x Y Pm n * Spec.e (h * n / s)) L U q (a q) := by
      intro q
      rw [← Delta_restrict _ L U _ q (a q) hL1 hUN]
      have hfun : (fun n => E' n * Spec.e ((h:ℝ) / (s:ℝ) * n))
          = (fun n => if L ≤ n ∧ n ≤ U then errF f x Y Pm n * Spec.e (h * n / s) else 0) := by
        funext n
        rw [hE']
        simp only
        split_ifs
        · rw [show ((h:ℝ) / (s:ℝ) * n) = h * n / s by ring]
        · simp
      rw [hfun]
    simp only [hrw] at hw'
    refine hw'.trans ?_
    have hc1 : (∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1), ‖E' n‖ ^ 2)
        ≤ 25 * ℓ ^ 2 * (4 * x / ℓ ^ 100) := by
      obtain ⟨bad, hbad⟩ : ∃ bad : Finset ℕ, bad = (Finset.Icc 1 ⌊2 * x⌋₊).filter
        (fun n => ∃ p : ℕ, p.Prime ∧ Y ≤ p ∧ p ^ 2 ∣ n) := ⟨_, rfl⟩
      have hpt : ∀ n ∈ Finset.range (⌊2 * x⌋₊ + 1),
          ‖E' n‖ ^ 2 ≤ if n ∈ bad then (5 * ℓ) ^ 2 else 0 := by
        intro n _
        rw [hE']
        simp only
        by_cases h1 : L ≤ n ∧ n ≤ U
        · rw [if_pos h1]
          have hn1 : x < n := by
            have : (L:ℝ) ≤ n := by exact_mod_cast h1.1
            linarith
          have hn2 : (n:ℝ) ≤ 2 * x := by
            have : (n:ℝ) ≤ U := by exact_mod_cast h1.2
            linarith
          have heb := err_bound f hf hf1 x Y Pm hx0.le hPmx n hn1 hn2
          by_cases h2 : n ∈ bad
          · rw [if_pos h2]
            exact pow_le_pow_left₀ (norm_nonneg _) (heb.1.trans hB0) 2
          · rw [if_neg h2]
            have hz : errF f x Y Pm n = 0 := by
              by_contra hne
              obtain ⟨p, hp, hpY, hpd⟩ := heb.2 hne
              apply h2
              rw [hbad, Finset.mem_filter, Finset.mem_Icc]
              refine ⟨⟨?_, Nat.le_floor hn2⟩, p, hp, hpY, hpd⟩
              have : (1:ℝ) ≤ n := by linarith
              exact_mod_cast this
            rw [hz]; simp
        · rw [if_neg h1]
          split_ifs
          · have : (0:ℝ) ≤ (5 * ℓ) ^ 2 := by positivity
            simpa using this
          · simp
      have hbc := bad_card Y hY0 ⌊2 * x⌋₊
      rw [← hbad] at hbc
      have hNx : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
      calc _ ≤ ∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1), (if n ∈ bad then (5 * ℓ) ^ 2 else 0) :=
            Finset.sum_le_sum hpt
        _ = ((Finset.range (⌊2 * x⌋₊ + 1) ∩ bad).card : ℝ) * (5 * ℓ) ^ 2 := by
            rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (bad.card : ℝ) * (5 * ℓ) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) (by positivity)
        _ ≤ (2 * ⌊2 * x⌋₊ / Y) * (5 * ℓ) ^ 2 :=
            mul_le_mul_of_nonneg_right hbc (by positivity)
        _ ≤ (4 * x / Y) * (5 * ℓ) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith) hY0.le) (by positivity)
        _ = 25 * ℓ ^ 2 * (4 * x / ℓ ^ 100) := by rw [hY0eq]; ring
    have ha0 : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith)
    have ha1 : Real.log (2 * Q) ≤ 2 * ℓ :=
      (Real.log_le_log (by linarith) (by linarith)).trans hlog2x
    have hb1 : x + Q ^ 2 ≤ 2 * x := by linarith
    have hc0 : 0 ≤ (∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1), ‖E' n‖ ^ 2) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hk : ℓ ^ 3 * ℓ ^ 8 ≤ ℓ ^ 100 := by
      rw [← pow_add]; exact pow_le_pow_right₀ hℓ1 (by norm_num)
    have hmain : Real.log (2 * Q) * (x + Q ^ 2)
        * (∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1), ‖E' n‖ ^ 2) ≤ (20 * (x / ℓ ^ 4)) ^ 2 := by
      calc _ ≤ (2 * ℓ) * (2 * x) * (25 * ℓ ^ 2 * (4 * x / ℓ ^ 100)) :=
            mul_le_mul (mul_le_mul ha1 hb1 (by positivity) (by positivity)) hc1 hc0 (by positivity)
        _ = 400 * x ^ 2 * ℓ ^ 3 / ℓ ^ 100 := by ring
        _ ≤ 400 * x ^ 2 / ℓ ^ 8 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc 400 * x ^ 2 * ℓ ^ 3 * ℓ ^ 8 = 400 * x ^ 2 * (ℓ ^ 3 * ℓ ^ 8) := by ring
              _ ≤ 400 * x ^ 2 * ℓ ^ 100 := by gcongr
        _ = (20 * (x / ℓ ^ 4)) ^ 2 := by ring
    have hprod : Real.sqrt (Real.log (2 * Q)) * Real.sqrt (x + Q ^ 2)
        * Real.sqrt (∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1), ‖E' n‖ ^ 2) ≤ 20 * (x / ℓ ^ 4) := by
      rw [← Real.sqrt_mul ha0, ← Real.sqrt_mul (by positivity)]
      calc _ ≤ Real.sqrt ((20 * (x / ℓ ^ 4)) ^ 2) := Real.sqrt_le_sqrt hmain
        _ = 20 * (x / ℓ ^ 4) := Real.sqrt_sq (by positivity)
    calc Cw * Real.sqrt (Real.log (2 * Q)) * Real.sqrt (x + Q ^ 2)
          * Real.sqrt (∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1), ‖E' n‖ ^ 2)
          = Cw * (Real.sqrt (Real.log (2 * Q)) * Real.sqrt (x + Q ^ 2)
            * Real.sqrt (∑ n ∈ Finset.range (⌊2 * x⌋₊ + 1), ‖E' n‖ ^ 2)) := by ring
      _ ≤ Cw * (20 * (x / ℓ ^ 4)) := mul_le_mul_of_nonneg_left hprod hCw.le
      _ = 20 * Cw * (x / ℓ ^ 4) := by ring
  -- final summation
  have hfin : x * (Real.log x) ^ (-(4 : ℝ)) = x / ℓ ^ 4 := by
    rw [hℓdef, Real.rpow_neg hℓ0.le, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
  show _ ≤ (25 * Kt + 20 * Cw) * (x * (Real.log x) ^ (-(4 : ℝ)))
  rw [hfin]
  have hJ2 : (J:ℝ) ^ 2 ≤ 25 * ℓ ^ 2 := by
    have : (0:ℝ) ≤ J := Nat.cast_nonneg J
    calc (J:ℝ) ^ 2 ≤ (5 * ℓ) ^ 2 := pow_le_pow_left₀ this hJℓ 2
      _ = 25 * ℓ ^ 2 := by ring
  have hV0 : (0:ℝ) ≤ Kt * (x / ℓ ^ 6) := by positivity
  calc _ = ∑ q ∈ Spec.dyadic Q, ‖(∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
              DJK f Y Pm (2 * x) s h L U a j k q) + DE f x Y Pm s h L U a q‖ := by
          apply Finset.sum_congr rfl; intro q _; rw [hsplit q]
    _ ≤ ∑ q ∈ Spec.dyadic Q, ((∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J,
              ‖DJK f Y Pm (2 * x) s h L U a j k q‖) + ‖DE f x Y Pm s h L U a q‖) := by
          apply Finset.sum_le_sum; intro q _
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ = (∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J, ∑ q ∈ Spec.dyadic Q,
              ‖DJK f Y Pm (2 * x) s h L U a j k q‖)
            + ∑ q ∈ Spec.dyadic Q, ‖DE f x Y Pm s h L U a q‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          rw [Finset.sum_congr rfl (fun j _ => Finset.sum_comm)]
    _ ≤ (∑ j ∈ Finset.range J, ∑ k ∈ Finset.range J, Kt * (x / ℓ ^ 6)) + 20 * Cw * (x / ℓ ^ 4) :=
          add_le_add (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hjk j k) hE
    _ = (J:ℝ) ^ 2 * (Kt * (x / ℓ ^ 6)) + 20 * Cw * (x / ℓ ^ 4) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ (25 * ℓ ^ 2) * (Kt * (x / ℓ ^ 6)) + 20 * Cw * (x / ℓ ^ 4) := by
          have := mul_le_mul_of_nonneg_right hJ2 hV0
          linarith
    _ = (25 * Kt + 20 * Cw) * (x / ℓ ^ 4) := by field_simp

end PieceA3Aux

theorem pieceA3 : PieceBound inA3 (fun x => x * (Real.log x) ^ (-(4 : ℝ))) :=
  PieceA3Aux.pieceA3_aux


end DigitSums.H1
