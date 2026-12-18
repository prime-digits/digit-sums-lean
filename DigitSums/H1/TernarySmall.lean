import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.DivisorFourier
import DigitSums.H1.RamanujanFormula
import DigitSums.H1.TernaryDefs
import DigitSums.H1.TernaryExpand
import DigitSums.H1.TernaryDenGroup
import DigitSums.H1.TernarySplit

/-!
# `thm:quarter`, step (c): the small denominators, reduced to progression sums

Source: `Paper1-v2.5-final.tex`, proof of `thm:quarter`: "For `d ≤ D₀`, including `d = 1`, expand
`S`. For these d sum the primitive characters first, obtaining `Σ_{k|d} μ(d/k) k 1_{wz≡b_q (k)}`.
The congruence in z is empty or a single unit class modulo k. To remove `(z,q)=1` expand by
divisors `e | q`. A nonempty term needs `(e,k)=1`, and then `m=ke | q`."

For one modulus `q`, one shift `l` and `|f| ≤ G`, with `Bnd m` any bound for the progression sums
`Σ_{z ∈ (C,2C], z ≡ z₀ (m)} e(ξlz)`:
`|Σ_{z∼C,(z,q)=1} e((ξz+θ)l) (1/q) Σ_{d|q, d ≤ D₀} Σ*_j e(-j z̄ b/d) S(l, j/d)|`
`≤ (1/q) M' G² Σ_{d|q, d≤D₀} Σ_{k|d} Σ_{e|q, (e,k)=1} k Bnd(ek)`.
Rigor: proved.
-/

open Finset

noncomputable section

namespace DigitSums.H1

namespace TernarySmallAux

open TernaryDenGroupAux

lemma norm_e (y : ℝ) : ‖Spec.e y‖ = 1 := by
  unfold Spec.e
  rw [show (2 * Real.pi * Complex.I * (y : ℂ)) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `k | w - z̄ b ↔ k | zw - b` for `k | q` and `z z̄ ≡ 1 (q)`. -/
lemma dvd_iff (q z b k : ℕ) (hq : 1 ≤ q) (hz : Nat.Coprime z q) (hk : k ∣ q) (w : ℤ) :
    (k : ℤ) ∣ w - (zinv q z : ℤ) * b ↔ (k : ℤ) ∣ (z : ℤ) * w - b := by
  have hs := Nat.modEq_iff_dvd.1 (zinv_spec q z hq hz)
  push_cast at hs
  have hs' : (k : ℤ) ∣ 1 - (z : ℤ) * zinv q z := dvd_trans (Int.natCast_dvd_natCast.2 hk) hs
  constructor
  · intro h
    have e : (z : ℤ) * w - b = z * (w - zinv q z * b) - (1 - z * zinv q z) * b := by ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hs' _)
  · intro h
    have e : w - (zinv q z : ℤ) * b = zinv q z * (z * w - b) + (1 - z * zinv q z) * w := by ring
    rw [e]; exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hs' _)

/-- Step 1: the small part as a divisor sum, for one `z` coprime to `q`. -/
lemma denPart_expand (f : ℤ → ℂ) (M' q z b : ℕ) (l : ℤ) (hq : 1 ≤ q) (hz : Nat.Coprime z q)
    (P : ℕ → Prop) [DecidablePred P] :
    denPart f M' q z b l P = (1 / (q : ℂ)) * ∑ d ∈ q.divisors.filter P, ∑ w ∈ Icc (1 : ℤ) M',
      ∑ k ∈ d.divisors, (if (k : ℤ) ∣ (z : ℤ) * w - b then
        f (w + l) * (starRingEnd ℂ) (f w) * ((k : ℂ) * (ArithmeticFunction.moebius (d / k) : ℂ))
        else 0) := by
  unfold denPart
  congr 1
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdq : d ∣ q := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdq (by omega)
  unfold corrS
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hram := ramanujan_eq d hd1 (w - (zinv q z : ℤ) * b)
  unfold ramanujan at hram
  have hl : ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d),
      Spec.e (-((j : ℝ) * zinv q z * b / d)) *
        (f (w + l) * (starRingEnd ℂ) (f w) * Spec.e ((j : ℝ) / d * w))
      = f (w + l) * (starRingEnd ℂ) (f w) * ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d),
          Spec.e ((j : ℝ) * ((w - (zinv q z : ℤ) * b : ℤ) : ℝ) / d) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have : Spec.e ((j : ℝ) * ((w - (zinv q z : ℤ) * b : ℤ) : ℝ) / d)
        = Spec.e (-((j : ℝ) * zinv q z * b / d)) * Spec.e ((j : ℝ) / d * w) := by
      rw [← e_add]; congr 1; push_cast; ring
    rw [this]; ring
  rw [hl, hram, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hkq : k ∣ q := dvd_trans (Nat.dvd_of_mem_divisors hk) hdq
  simp only [dvd_iff q z b k hq hz hkq w]

/-- The structure of `{z : e | z, k | zw - b}` once it has a point `z₀`. -/
lemma prog_eq (q b e k : ℕ) (hb : Nat.Coprime b q) (hk : k ∣ q) (w : ℤ) (z0 : ℕ)
    (he0 : e ∣ z0) (hk0 : (k : ℤ) ∣ (z0 : ℤ) * w - b) :
    Nat.Coprime e k ∧ ∀ z : ℕ, (e ∣ z ∧ (k : ℤ) ∣ (z : ℤ) * w - b) ↔
      ((e * k : ℕ) : ℤ) ∣ (z : ℤ) - z0 := by
  have hbk : IsCoprime (b : ℤ) (k : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.Coprime.coprime_dvd_right hk hb)
  have hwk : IsCoprime w (k : ℤ) := by
    obtain ⟨c, hc⟩ := hk0
    obtain ⟨u, v, huv⟩ := hbk
    refine ⟨u * z0, v - u * c, ?_⟩
    have hb' : (b : ℤ) = z0 * w - k * c := by linarith
    rw [hb'] at huv; linarith
  have hek : Nat.Coprime e k := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd e k with hg
    have hge : (g : ℤ) ∣ (z0 : ℤ) := Int.natCast_dvd_natCast.2 (dvd_trans (Nat.gcd_dvd_left e k) he0)
    have hgk : (g : ℤ) ∣ (z0 : ℤ) * w - b :=
      dvd_trans (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right e k)) hk0
    have hgb : (g : ℤ) ∣ (b : ℤ) := by
      have := dvd_sub (dvd_mul_of_dvd_left hge w) hgk
      simpa using this
    have hgk' : (g : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right e k)
    have hu := hbk.isUnit_of_dvd' hgb hgk'
    rw [Int.isUnit_iff] at hu
    omega
  refine ⟨hek, fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨hez, hkz⟩
    have h1 : (e : ℤ) ∣ (z : ℤ) - z0 :=
      dvd_sub (Int.natCast_dvd_natCast.2 hez) (Int.natCast_dvd_natCast.2 he0)
    have h2 : (k : ℤ) ∣ ((z : ℤ) - z0) * w := by
      have := dvd_sub hkz hk0; convert this using 1; ring
    have h2' : (k : ℤ) ∣ (z : ℤ) - z0 := hwk.symm.dvd_of_dvd_mul_right h2
    have hc : IsCoprime (e : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.2 hek
    push_cast
    exact hc.mul_dvd h1 h2'
  · intro h
    push_cast at h
    have h1 : (e : ℤ) ∣ (z : ℤ) - z0 := dvd_trans (dvd_mul_right _ _) h
    have h2 : (k : ℤ) ∣ (z : ℤ) - z0 := dvd_trans (dvd_mul_left _ _) h
    refine ⟨?_, ?_⟩
    · have : (e : ℤ) ∣ (z : ℤ) := by
        have := dvd_add h1 (Int.natCast_dvd_natCast.2 he0); simpa using this
      exact Int.natCast_dvd_natCast.1 this
    · have e' : (z : ℤ) * w - b = ((z : ℤ) - z0) * w + ((z0 : ℤ) * w - b) := by ring
      rw [e']; exact dvd_add (dvd_mul_of_dvd_left h2 _) hk0

end TernarySmallAux

open TernarySmallAux TernaryDenGroupAux in
/-- The small-denominator part for one `q` and one shift `l`, bounded by progression sums. -/
theorem small_le (f : ℤ → ℂ) (G : ℝ) (hf : ∀ w, ‖f w‖ ≤ G) (M' q b : ℕ) (hq : 1 ≤ q)
    (hb : Nat.Coprime b q) (C ξ θ D0 : ℝ) (l : ℤ) (Bnd : ℕ → ℝ) (hB0 : ∀ m, 0 ≤ Bnd m)
    (hB : ∀ m z0 : ℕ, 1 ≤ m →
      ‖∑ z ∈ (Spec.dy C).filter (fun z : ℕ => (m : ℤ) ∣ (z : ℤ) - z0), Spec.e ((ξ * l) * z)‖
        ≤ Bnd m) :
    ‖∑ z ∈ (Spec.dy C).filter (fun z => Nat.Coprime z q),
        Spec.e ((ξ * z + θ) * l) * denPart f M' q z b l (fun d => (d : ℝ) ≤ D0)‖
      ≤ (1 / (q : ℝ)) * (M' * G ^ 2) * ∑ d ∈ q.divisors.filter (fun d : ℕ => (d : ℝ) ≤ D0),
          ∑ k ∈ d.divisors, ∑ e ∈ q.divisors,
            (k : ℝ) * (if Nat.Coprime e k then Bnd (e * k) else 0) := by
  have hG : 0 ≤ G := le_trans (norm_nonneg _) (hf 0)
  set Zq := (Spec.dy C).filter (fun z => Nat.Coprime z q) with hZq
  set Ds := q.divisors.filter (fun d : ℕ => (d : ℝ) ≤ D0) with hDs
  set F : ℤ → ℂ := fun w => f (w + l) * (starRingEnd ℂ) (f w) with hF
  have hFn : ∀ w, ‖F w‖ ≤ G ^ 2 := by
    intro w
    simp only [hF, norm_mul, Complex.norm_conj]
    nlinarith [hf w, hf (w + l), norm_nonneg (f w), norm_nonneg (f (w + l))]
  -- the inner `z`-sums
  set T : ℕ → ℤ → ℂ := fun k w => ∑ z ∈ Zq,
    (if (k : ℤ) ∣ (z : ℤ) * w - b then Spec.e ((ξ * z + θ) * l) else 0) with hT
  -- step 2: rearrangement
  have hre : ∑ z ∈ Zq, Spec.e ((ξ * z + θ) * l) * denPart f M' q z b l (fun d => (d : ℝ) ≤ D0)
      = (1 / (q : ℂ)) * ∑ d ∈ Ds, ∑ w ∈ Icc (1 : ℤ) M', ∑ k ∈ d.divisors,
          F w * ((k : ℂ) * (ArithmeticFunction.moebius (d / k) : ℂ)) * T k w := by
    have h1 : ∀ z ∈ Zq, Spec.e ((ξ * z + θ) * l) * denPart f M' q z b l (fun d => (d : ℝ) ≤ D0)
        = (1 / (q : ℂ)) * ∑ d ∈ Ds, ∑ w ∈ Icc (1 : ℤ) M', ∑ k ∈ d.divisors,
          F w * ((k : ℂ) * (ArithmeticFunction.moebius (d / k) : ℂ)) *
            (if (k : ℤ) ∣ (z : ℤ) * w - b then Spec.e ((ξ * z + θ) * l) else 0) := by
      intro z hz
      have hzc : Nat.Coprime z q := (Finset.mem_filter.1 hz).2
      rw [denPart_expand f M' q z b l hq hzc]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl
        (fun w _ => Finset.sum_congr rfl (fun k _ => ?_)))
      split_ifs <;> simp only [hF] <;> ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hT, Finset.mul_sum]
  -- step 4: the bound for one `T k w`
  have hTb : ∀ k w, k ∣ q → ‖T k w‖ ≤ ∑ e ∈ q.divisors,
      (if Nat.Coprime e k then Bnd (e * k) else 0) := by
    intro k w hkq
    have hT1 : T k w = ∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℂ) *
        (Spec.e (θ * l) * ∑ z ∈ (Spec.dy C).filter
          (fun z : ℕ => e ∣ z ∧ (k : ℤ) ∣ (z : ℤ) * w - b), Spec.e ((ξ * l) * z)) := by
      simp only [hT, hZq]
      rw [Finset.sum_filter]
      have hci : ∀ z : ℕ, (if Nat.Coprime z q then
          (if (k : ℤ) ∣ (z : ℤ) * w - b then Spec.e ((ξ * z + θ) * l) else 0) else 0)
          = ∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℂ) *
            (if e ∣ z ∧ (k : ℤ) ∣ (z : ℤ) * w - b then
              Spec.e (θ * l) * Spec.e ((ξ * l) * z) else 0) := by
        intro z
        have hc := RamanujanFormulaAux.coprime_ind q z hq
        have hsplit : Spec.e ((ξ * z + θ) * l) = Spec.e (θ * l) * Spec.e ((ξ * l) * z) := by
          rw [← e_add]; congr 1; ring
        rw [hsplit]
        have : (if Nat.Coprime z q then
            (if (k : ℤ) ∣ (z : ℤ) * w - b then Spec.e (θ * l) * Spec.e ((ξ * l) * z) else 0) else 0)
            = (if Nat.Coprime z q then (1 : ℂ) else 0) *
              (if (k : ℤ) ∣ (z : ℤ) * w - b then Spec.e (θ * l) * Spec.e ((ξ * l) * z) else 0) := by
          split_ifs <;> simp
        rw [this, hc, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        by_cases he : e ∣ z <;> by_cases hk' : (k : ℤ) ∣ (z : ℤ) * w - b <;> simp [he, hk']
      simp only [hci]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      split_ifs <;> simp
    rw [hT1]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun e he => ?_))
    rw [norm_mul, norm_mul, norm_e, one_mul]
    have hmu : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    by_cases hne : ((Spec.dy C).filter
        (fun z : ℕ => e ∣ z ∧ (k : ℤ) ∣ (z : ℤ) * w - b)).Nonempty
    · obtain ⟨z0, hz0⟩ := hne
      have hz0' := (Finset.mem_filter.1 hz0).2
      obtain ⟨hek, hiff⟩ := prog_eq q b e k hb hkq w z0 hz0'.1 hz0'.2
      have hset : (Spec.dy C).filter (fun z : ℕ => e ∣ z ∧ (k : ℤ) ∣ (z : ℤ) * w - b)
          = (Spec.dy C).filter (fun z : ℕ => ((e * k : ℕ) : ℤ) ∣ (z : ℤ) - z0) := by
        ext z; simp only [Finset.mem_filter, hiff]
      rw [hset, if_pos hek]
      have hek1 : 1 ≤ e * k := by
        have he1 : 1 ≤ e := Nat.pos_of_mem_divisors he
        have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hkq (by omega)
        exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
      have := hB (e * k) z0 hek1
      have hn0 := norm_nonneg (∑ z ∈ (Spec.dy C).filter
        (fun z : ℕ => ((e * k : ℕ) : ℤ) ∣ (z : ℤ) - z0), Spec.e ((ξ * l) * z))
      nlinarith [norm_nonneg ((ArithmeticFunction.moebius e : ℂ))]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty, norm_zero, mul_zero]
      split_ifs <;> [exact hB0 _; exact le_refl _]
  rw [hre, norm_mul]
  have hn : ‖(1 / (q : ℂ))‖ = 1 / (q : ℝ) := by simp
  rw [hn, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- step 3/5
  calc ‖∑ d ∈ Ds, ∑ w ∈ Icc (1 : ℤ) M', ∑ k ∈ d.divisors,
          F w * ((k : ℂ) * (ArithmeticFunction.moebius (d / k) : ℂ)) * T k w‖
      ≤ ∑ d ∈ Ds, ∑ w ∈ Icc (1 : ℤ) M', ∑ k ∈ d.divisors, G ^ 2 * ((k : ℝ) *
          ∑ e ∈ q.divisors, (if Nat.Coprime e k then Bnd (e * k) else 0)) := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun d hd => ?_))
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun w _ => ?_))
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k hk => ?_))
        have hdq : d ∣ q := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
        have hkq : k ∣ q := dvd_trans (Nat.dvd_of_mem_divisors hk) hdq
        rw [norm_mul (F w * _) (T k w), norm_mul (F w) _, norm_mul (k : ℂ) _]
        have hmu : ‖(ArithmeticFunction.moebius (d / k) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have hk : ‖(k : ℂ)‖ = k := by simp
        rw [hk]
        have h1 := hFn w
        have h2 := hTb k w hkq
        have h3 : 0 ≤ ∑ e ∈ q.divisors, (if Nat.Coprime e k then Bnd (e * k) else 0) :=
          Finset.sum_nonneg (fun e _ => by split_ifs <;> [exact hB0 _; exact le_refl _])
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        calc ‖F w‖ * ((k : ℝ) * ‖(ArithmeticFunction.moebius (d / k) : ℂ)‖) * ‖T k w‖
            ≤ G ^ 2 * ((k : ℝ) * 1) * ∑ e ∈ q.divisors,
                (if Nat.Coprime e k then Bnd (e * k) else 0) := by
              gcongr
          _ = G ^ 2 * ((k : ℝ) * ∑ e ∈ q.divisors,
                (if Nat.Coprime e k then Bnd (e * k) else 0)) := by ring
    _ = (M' * G ^ 2) * ∑ d ∈ Ds, ∑ k ∈ d.divisors, ∑ e ∈ q.divisors,
          (k : ℝ) * (if Nat.Coprime e k then Bnd (e * k) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        have : ((M' : ℤ) + 1 - 1).toNat = M' := by simp
        rw [this]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun e _ => by ring))

end DigitSums.H1
