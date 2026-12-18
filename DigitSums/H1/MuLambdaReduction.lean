import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.MuLambdaDefs
import DigitSums.H1.Spec

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace MuLambdaReductionAux

open Classical

lemma Y0of_eq (x : ℝ) : Y0of x = (Real.log x) ^ (100 : ℕ) := rfl

attribute [local irreducible] Y0of

lemma Delta_add (g g' : ℕ → ℂ) (L U q a : ℕ) :
    Spec.Delta (fun n => g n + g' n) L U q a = Spec.Delta g L U q a + Spec.Delta g' L U q a := by
  unfold Spec.Delta
  have h1 : ∀ (c : Prop) [Decidable c] (u v : ℂ),
      (if c then u + v else 0) = (if c then u else 0) + (if c then v else 0) := by
    intro c _ u v; split_ifs <;> simp
  simp only [h1, Finset.sum_add_distrib]
  ring

lemma Delta_congr (g g' : ℕ → ℂ) (L U q a : ℕ) (h : ∀ n, L ≤ n → n ≤ U → g n = g' n) :
    Spec.Delta g L U q a = Spec.Delta g' L U q a := by
  unfold Spec.Delta
  have : ∀ n ∈ Finset.Icc L U, g n = g' n :=
    fun n hn => h n (Finset.mem_Icc.1 hn).1 (Finset.mem_Icc.1 hn).2
  congr 1
  · exact Finset.sum_congr rfl (fun n hn => by rw [this n hn])
  · congr 1; exact Finset.sum_congr rfl (fun n hn => by rw [this n hn])

lemma Delta_norm_le (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (L U q a : ℕ) :
    ‖Spec.Delta g L U q a‖ ≤ 2 * ((Finset.Icc L U).card : ℝ) := by
  unfold Spec.Delta
  have hs : ∀ (p : ℕ → Prop) [DecidablePred p],
      ‖∑ n ∈ Finset.Icc L U, if p n then g n else 0‖ ≤ ((Finset.Icc L U).card : ℝ) := by
    intro p _
    calc _ ≤ ∑ n ∈ Finset.Icc L U, ‖if p n then g n else 0‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc L U, (1:ℝ) := by
          apply Finset.sum_le_sum; intro n _; split_ifs <;> simp [hg n]
      _ = _ := by simp
  have ht : ‖(1 / (Nat.totient q : ℂ))‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos (Nat.totient q) with h | h
    · simp [h]
    · rw [norm_div, norm_one, Complex.norm_natCast]
      have h' : (1:ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast h
      exact (div_le_one (by linarith)).2 h'
  have h2 := hs (fun n => n ≡ a [MOD q])
  have h3 := hs (fun n => Nat.Coprime n q)
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ ((Finset.Icc L U).card : ℝ) + ((Finset.Icc L U).card : ℝ) := by
        rw [norm_mul]
        have : ‖(1 / (Nat.totient q : ℂ))‖ * ‖∑ n ∈ Finset.Icc L U, if Nat.Coprime n q then g n else 0‖
            ≤ 1 * ((Finset.Icc L U).card : ℝ) :=
          mul_le_mul ht h3 (norm_nonneg _) (by norm_num)
        linarith
    _ = _ := by ring

lemma norm_e (t : ℝ) : ‖Spec.e t‖ = 1 := by
  have : Spec.e t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    unfold Spec.e; push_cast; ring_nf
  rw [this]; exact Complex.norm_exp_ofReal_mul_I _

lemma bounded_X0_aux (η : ℝ) (hη : 0 < η) :
    ∃ X0 : ℝ, ∀ x : ℝ, 10 ≤ x → x ^ (2 * η) ≤ Y0of x → x ≤ X0 := by
  set ε := η / 100 with hε
  have hεpos : 0 < ε := by positivity
  refine ⟨((1 / ε ^ 100)) ^ (1 / η), ?_⟩
  intro x hx hle0
  have hle : x ^ (2 * η) ≤ (Real.log x) ^ (100 : ℕ) := by rwa [Y0of_eq] at hle0
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have h1 : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx0.le hεpos
  have h2 : (Real.log x) ^ (100 : ℕ) ≤ (x ^ ε / ε) ^ (100 : ℕ) := pow_le_pow_left₀ hlog0 h1 _
  have h5 : (x ^ ε) ^ (100 : ℕ) = x ^ η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1; rw [hε]; push_cast; ring
  have h3 : (x ^ ε / ε) ^ (100 : ℕ) = x ^ η / ε ^ 100 := by rw [div_pow, h5]
  have h4 : x ^ (2 * η) = x ^ η * x ^ η := by
    rw [← Real.rpow_add hx0]; ring_nf
  have hp : 0 < x ^ η := Real.rpow_pos_of_pos hx0 η
  have h6 : x ^ η * x ^ η ≤ x ^ η / ε ^ 100 := by
    rw [← h4, ← h3]; exact hle.trans h2
  have h7 : x ^ η ≤ 1 / ε ^ 100 := by
    calc x ^ η = x ^ η * x ^ η / x ^ η := by field_simp
      _ ≤ (x ^ η / ε ^ 100) / x ^ η := by gcongr
      _ = 1 / ε ^ 100 := by field_simp
  have h8 : (x ^ η) ^ (1 / η) ≤ (1 / ε ^ 100) ^ (1 / η) :=
    Real.rpow_le_rpow hp.le h7 (by positivity)
  have h9 : (x ^ η) ^ (1 / η) = x := by
    rw [← Real.rpow_mul hx0.le]; field_simp; simp
  rw [h9] at h8; exact h8

lemma trivial_bound (f : ArithmeticFunction ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (x Q η : ℝ)
    (hx : 10 ≤ x) (hQ : Q ≤ x ^ (1 / 2 - 2 * η)) (hη : 0 < η) (s : ℕ) (h : ℤ)
    (L U : ℕ) (hL : x < L) (hU : (U : ℝ) ≤ 2 * x) (a : ℕ → ℕ) (hQ0 : 0 ≤ Q) :
    ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => f n * Spec.e (h * n / s)) L U q (a q)‖
      ≤ 12 * x ^ 2 := by
  have hx1 : (1:ℝ) ≤ x := by linarith
  have hQx : Q ≤ x := by
    refine hQ.trans ?_
    calc x ^ (1 / 2 - 2 * η) ≤ x ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  have hg : ∀ n, ‖f n * Spec.e (h * n / s)‖ ≤ 1 := by
    intro n; rw [norm_mul, norm_e, mul_one]; exact hf n
  have hN : ((Finset.Icc L U).card : ℝ) ≤ 3 * x := by
    rw [Nat.card_Icc]
    have : (L:ℝ) ≥ 0 := Nat.cast_nonneg _
    have h1 : ((U + 1 - L : ℕ) : ℝ) ≤ (U : ℝ) + 1 := by
      have : U + 1 - L ≤ U + 1 := Nat.sub_le _ _
      exact_mod_cast this
    linarith
  have hcard : ((Spec.dyadic Q).card : ℝ) ≤ 2 * x := by
    unfold Spec.dyadic
    rw [Nat.card_Ioc]
    have : ((⌊2 * Q⌋₊ - ⌊Q⌋₊ : ℕ) : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by
      exact_mod_cast Nat.sub_le _ _
    have h2 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
    linarith
  calc _ ≤ ∑ q ∈ Spec.dyadic Q, 2 * ((Finset.Icc L U).card : ℝ) :=
        Finset.sum_le_sum (fun q _ => Delta_norm_le _ hg _ _ _ _)
    _ = ((Spec.dyadic Q).card : ℝ) * (2 * ((Finset.Icc L U).card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * x) * (2 * (3 * x)) := by
        apply mul_le_mul hcard (by linarith) (by positivity) (by linarith)
    _ = 12 * x ^ 2 := by ring

lemma partition_sum (f : ArithmeticFunction ℂ) (x Y0 Pmax : ℝ) (n : ℕ) (c : ℂ)
    (hxn : x < n) (hn2 : (n : ℝ) ≤ 2 * x) (hY : Y0 ≤ Pmax) :
    ((if inA1 x Y0 Pmax n then c else 0) + (if inA2 x Y0 Pmax n then c else 0)
      + (if inA3 x Y0 Pmax n then c else 0) + (if inR x Y0 Pmax n then c else 0)) = c := by
  unfold inA1 inA2 inA3 inR
  by_cases hs : Pmax < (smoothPart Y0 n : ℝ)
  · have h1 : ¬ ((smoothPart Y0 n : ℝ) ≤ Pmax) := not_le.2 hs
    have h2 : ¬ ((smoothPart Y0 n : ℝ) < Y0) := by push_neg; linarith
    simp [hxn, hn2, hs, h1, h2]
  · have hs' : (smoothPart Y0 n : ℝ) ≤ Pmax := not_lt.1 hs
    by_cases hr : roughGt Pmax (n / smoothPart Y0 n)
    · by_cases hy : Y0 ≤ (smoothPart Y0 n : ℝ)
      · have h2 : ¬ ((smoothPart Y0 n : ℝ) < Y0) := not_lt.2 hy
        simp [hxn, hn2, hs, hs', hr, hy, h2]
      · have hy' : (smoothPart Y0 n : ℝ) < Y0 := not_le.1 hy
        simp [hxn, hn2, hs, hs', hr, hy, hy']
    · simp [hxn, hn2, hs, hs', hr]

lemma loglog_pos : 0 < Real.log (Real.log 10) := by
  have : 1 < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  exact Real.log_pos this

lemma log_ge_one (x : ℝ) (hx : 10 ≤ x) : 1 ≤ Real.log x := by
  have : 1 < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have := Real.log_le_log (by norm_num) hx
  linarith

lemma loglog_ge (x : ℝ) (hx : 10 ≤ x) : Real.log (Real.log 10) ≤ Real.log (Real.log x) :=
  Real.log_le_log (by have := loglog_pos; have := Real.log_pos (show (1:ℝ) < 10 by norm_num); linarith)
    (Real.log_le_log (by norm_num) hx)

lemma compare (x : ℝ) (hx : 10 ≤ x) (k : ℝ) (hk : k = 4 ∨ k = 5) :
    x * (Real.log x) ^ (-k) ≤ (1 / Real.log (Real.log 10)) * (x * Real.log (Real.log x) / Real.log x) := by
  have hl := log_ge_one x hx
  have hL0 := loglog_pos
  have hll := loglog_ge x hx
  have hx0 : 0 < x := by linarith
  have hk1 : 1 ≤ k := by rcases hk with h | h <;> rw [h] <;> norm_num
  have h1 : (Real.log x) ^ (-k) ≤ (Real.log x) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  have h2 : (Real.log x) ^ (-1 : ℝ) = 1 / Real.log x := by
    rw [Real.rpow_neg_one]; simp
  rw [h2] at h1
  have h3 : 1 ≤ Real.log (Real.log x) / Real.log (Real.log 10) := by
    rw [le_div_iff₀ hL0]; linarith
  calc x * (Real.log x) ^ (-k) ≤ x * (1 / Real.log x) := by gcongr
    _ = x * (1 / Real.log x) * 1 := by ring
    _ ≤ x * (1 / Real.log x) * (Real.log (Real.log x) / Real.log (Real.log 10)) := by
        gcongr
    _ = _ := by field_simp

lemma Pmax_ge (x Q η : ℝ) (hx : 10 ≤ x) (hQ1 : 1 ≤ Q) (hQ : Q ≤ x ^ (1 / 2 - 2 * η)) :
    x ^ (2 * η) ≤ Pmaxof x Q η := by
  have hx0 : 0 < x := by linarith
  unfold Pmaxof
  have hQ0 : 0 ≤ Q := by linarith
  have hQ2 : Q ^ 2 ≤ x ^ (1 - 4 * η) := by
    calc Q ^ 2 ≤ (x ^ (1 / 2 - 2 * η)) ^ 2 := by gcongr
      _ = x ^ (1 - 4 * η) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  have hQ2pos : 0 < Q ^ 2 := by positivity
  rw [le_div_iff₀ hQ2pos]
  calc x ^ (2 * η) * Q ^ 2 ≤ x ^ (2 * η) * x ^ (1 - 4 * η) := by gcongr
    _ = x ^ (1 - 2 * η) := by rw [← Real.rpow_add hx0]; congr 1; ring

lemma bounded_X0 (η : ℝ) (hη : 0 < η) :
    ∃ X0 : ℝ, ∀ x Q : ℝ, 10 ≤ x → 1 ≤ Q → Q ≤ x ^ (1 / 2 - 2 * η) →
      ¬ (Y0of x ≤ Pmaxof x Q η) → x ≤ X0 := by
  obtain ⟨X0, hX0⟩ := bounded_X0_aux η hη
  exact ⟨X0, fun x Q hx hQ1 hQ hov => hX0 x hx (le_trans (Pmax_ge x Q η hx hQ1 hQ) (not_le.1 hov).le)⟩

lemma M_lower (x : ℝ) (hx : 10 ≤ x) :
    Real.log (Real.log 10) ≤ x * Real.log (Real.log x) / Real.log x := by
  have hlx0 : 0 < Real.log x := by have := log_ge_one x hx; linarith
  have hx0 : 0 < x := by linarith
  have hll := loglog_ge x hx
  have hL0 := loglog_pos
  have hxl : 1 ≤ x / Real.log x := by
    rw [le_div_iff₀ hlx0]
    have := Real.log_le_sub_one_of_pos hx0
    linarith
  have : x * Real.log (Real.log x) / Real.log x = (x / Real.log x) * Real.log (Real.log x) := by ring
  rw [this]
  nlinarith

lemma sq_le_sq' (x X0 : ℝ) (hx : 10 ≤ x) (h : x ≤ X0) : x ^ 2 ≤ X0 ^ 2 := by
  have : 0 ≤ x := by linarith
  gcongr

lemma exact_case (f : ArithmeticFunction ℂ) (x Q η : ℝ) (s : ℕ) (h : ℤ) (L U : ℕ)
    (hx : 10 ≤ x) (hL : x < L) (hU : (U : ℝ) ≤ 2 * x) (a : ℕ → ℕ)
    (hov' : Y0of x ≤ Pmaxof x Q η) (K1 K2 K3 K4 Cc M : ℝ)
    (hCc : Cc = 1 / Real.log (Real.log 10) + 1) (hM : M = x * Real.log (Real.log x) / Real.log x)
    (hM0 : 0 ≤ M)
    (b1 : ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => (if inA1 x (Y0of x) (Pmaxof x Q η) n then f n else 0) * Spec.e (h * n / s)) L U q (a q)‖ ≤ K1 * (x * (Real.log x) ^ (-(4:ℝ))))
    (b2 : ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => (if inA2 x (Y0of x) (Pmaxof x Q η) n then f n else 0) * Spec.e (h * n / s)) L U q (a q)‖ ≤ K2 * (x * (Real.log x) ^ (-(5:ℝ))))
    (b3 : ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => (if inA3 x (Y0of x) (Pmaxof x Q η) n then f n else 0) * Spec.e (h * n / s)) L U q (a q)‖ ≤ K3 * (x * (Real.log x) ^ (-(4:ℝ))))
    (b4 : ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => (if inR x (Y0of x) (Pmaxof x Q η) n then f n else 0) * Spec.e (h * n / s)) L U q (a q)‖ ≤ K4 * M) :
    ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => f n * Spec.e (h * n / s)) L U q (a q)‖
      ≤ (|K1| + |K2| + |K3| + |K4|) * Cc * M := by
  have hlx0 : 0 < Real.log x := by have := log_ge_one x hx; linarith
  have hx0 : 0 < x := by linarith
  have hdec : ∀ q, Spec.Delta (fun n => f n * Spec.e (h * n / s)) L U q (a q)
      = Spec.Delta (fun n => (if inA1 x (Y0of x) (Pmaxof x Q η) n then f n else 0) * Spec.e (h * n / s)) L U q (a q)
      + Spec.Delta (fun n => (if inA2 x (Y0of x) (Pmaxof x Q η) n then f n else 0) * Spec.e (h * n / s)) L U q (a q)
      + Spec.Delta (fun n => (if inA3 x (Y0of x) (Pmaxof x Q η) n then f n else 0) * Spec.e (h * n / s)) L U q (a q)
      + Spec.Delta (fun n => (if inR x (Y0of x) (Pmaxof x Q η) n then f n else 0) * Spec.e (h * n / s)) L U q (a q) := by
    intro q
    rw [← Delta_add, ← Delta_add, ← Delta_add]
    apply Delta_congr
    intro n hLn hnU
    have hxn : x < n := lt_of_lt_of_le hL (by exact_mod_cast hLn)
    have hn2 : (n : ℝ) ≤ 2 * x := le_trans (by exact_mod_cast hnU) hU
    have := partition_sum f x (Y0of x) (Pmaxof x Q η) n (f n * Spec.e (h * n / s)) hxn hn2 hov'
    rw [← this]
    simp only [ite_mul, zero_mul]
  have c1 := compare x hx 4 (Or.inl rfl)
  have c2 := compare x hx 5 (Or.inr rfl)
  rw [← hM] at c1 c2
  have e4 : M ≤ Cc * M := by
    have : 1 ≤ Cc := by rw [hCc]; have : 0 < 1 / Real.log (Real.log 10) := one_div_pos.2 loglog_pos
                        linarith
    nlinarith
  have d1 : x * Real.log x ^ (-(4:ℝ)) ≤ Cc * M := by
    refine le_trans c1 ?_; rw [hCc]; nlinarith
  have d2 : x * Real.log x ^ (-(5:ℝ)) ≤ Cc * M := by
    refine le_trans c2 ?_; rw [hCc]; nlinarith
  have hsum : ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => f n * Spec.e (h * n / s)) L U q (a q)‖
      ≤ ∑ q ∈ Spec.dyadic Q, (‖Spec.Delta (fun n => (if inA1 x (Y0of x) (Pmaxof x Q η) n then f n else 0) * Spec.e (h * n / s)) L U q (a q)‖
      + ‖Spec.Delta (fun n => (if inA2 x (Y0of x) (Pmaxof x Q η) n then f n else 0) * Spec.e (h * n / s)) L U q (a q)‖
      + ‖Spec.Delta (fun n => (if inA3 x (Y0of x) (Pmaxof x Q η) n then f n else 0) * Spec.e (h * n / s)) L U q (a q)‖
      + ‖Spec.Delta (fun n => (if inR x (Y0of x) (Pmaxof x Q η) n then f n else 0) * Spec.e (h * n / s)) L U q (a q)‖) := by
    apply Finset.sum_le_sum
    intro q _
    rw [hdec q]
    refine (norm_add_le _ _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    gcongr
    exact norm_add_le _ _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have k1 : K1 * (x * Real.log x ^ (-(4:ℝ))) ≤ |K1| * (Cc * M) :=
    (mul_le_mul_of_nonneg_right (le_abs_self K1) (by
      have := Real.rpow_nonneg hlx0.le (-(4:ℝ)); positivity)).trans
      (mul_le_mul_of_nonneg_left d1 (abs_nonneg _))
  have k2 : K2 * (x * Real.log x ^ (-(5:ℝ))) ≤ |K2| * (Cc * M) :=
    (mul_le_mul_of_nonneg_right (le_abs_self K2) (by
      have := Real.rpow_nonneg hlx0.le (-(5:ℝ)); positivity)).trans
      (mul_le_mul_of_nonneg_left d2 (abs_nonneg _))
  have k3 : K3 * (x * Real.log x ^ (-(4:ℝ))) ≤ |K3| * (Cc * M) :=
    (mul_le_mul_of_nonneg_right (le_abs_self K3) (by
      have := Real.rpow_nonneg hlx0.le (-(4:ℝ)); positivity)).trans
      (mul_le_mul_of_nonneg_left d1 (abs_nonneg _))
  have k4 : K4 * M ≤ |K4| * (Cc * M) :=
    (mul_le_mul_of_nonneg_right (le_abs_self K4) hM0).trans
      (mul_le_mul_of_nonneg_left e4 (abs_nonneg _))
  have : (|K1| + |K2| + |K3| + |K4|) * Cc * M = |K1| * (Cc * M) + |K2| * (Cc * M) + |K3| * (Cc * M) + |K4| * (Cc * M) := by
    ring
  linarith

lemma triv_case (f : ArithmeticFunction ℂ) (hf1 : ∀ n, ‖f n‖ ≤ 1) (x Q η : ℝ) (hη : 0 < η)
    (hx : 10 ≤ x) (hQ1 : 1 ≤ Q) (hQ : Q ≤ x ^ (1 / 2 - 2 * η)) (s : ℕ) (h : ℤ) (L U : ℕ)
    (hL : x < L) (hU : (U : ℝ) ≤ 2 * x) (a : ℕ → ℕ) (X0 T M : ℝ)
    (hxX : x ≤ X0)
    (hT : T = 12 * X0 ^ 2 / Real.log (Real.log 10)) (hT0 : 0 ≤ T)
    (hM : M = x * Real.log (Real.log x) / Real.log x) (hM0 : 0 ≤ M)
    :
    ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => f n * Spec.e (h * n / s)) L U q (a q)‖ ≤ T * M := by
  have hL0 := loglog_pos
  have hx0 : 0 < x := by linarith
  have htriv := trivial_bound f hf1 x Q η hx hQ hη s h L U hL hU a (by linarith)
  have hM1 : Real.log (Real.log 10) ≤ M := by rw [hM]; exact M_lower x hx
  have hx2 : x ^ 2 ≤ X0 ^ 2 := sq_le_sq' x X0 hx hxX
  have hTM : 12 * X0 ^ 2 ≤ T * M := by
    calc 12 * X0 ^ 2 = T * Real.log (Real.log 10) := by rw [hT]; field_simp
      _ ≤ T * M := mul_le_mul_of_nonneg_left hM1 hT0
  calc _ ≤ 12 * x ^ 2 := htriv
    _ ≤ 12 * X0 ^ 2 := by linarith
    _ ≤ T * M := hTM

end MuLambdaReductionAux

open MuLambdaReductionAux

open Classical in
theorem muLambda_of_pieces
    (h1 : PieceBound inA1 (fun x => x * (Real.log x) ^ (-(4 : ℝ))))
    (h2 : PieceBound inA2 (fun x => x * (Real.log x) ^ (-(5 : ℝ))))
    (h3 : PieceBound inA3 (fun x => x * (Real.log x) ^ (-(4 : ℝ))))
    (hR : PieceBound inR (fun x => x * Real.log (Real.log x) / Real.log x)) :
    Spec.muLambdaHalfStatement := by
  intro η hη hη1
  obtain ⟨K1, hK1⟩ := h1 η hη hη1
  obtain ⟨K2, hK2⟩ := h2 η hη hη1
  obtain ⟨K3, hK3⟩ := h3 η hη hη1
  obtain ⟨K4, hK4⟩ := hR η hη hη1
  obtain ⟨X0, hX0⟩ := bounded_X0 η hη
  have hL0 := loglog_pos
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = 1 / Real.log (Real.log 10) + 1 := ⟨_, rfl⟩
  have hCcpos : 0 < Cc := by rw [hCc]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |K1| + |K2| + |K3| + |K4| := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 12 * X0 ^ 2 / Real.log (Real.log 10) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  refine ⟨max (D * Cc) T, ?_⟩
  intro f hf hf1 x Q hx hQ1 hQ s h hs1 hs2 hcop L U hL hU a ha
  have hlx := log_ge_one x hx
  have hlx0 : 0 < Real.log x := by linarith
  have hx0 : 0 < x := by linarith
  have hll := loglog_ge x hx
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = x * Real.log (Real.log x) / Real.log x := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    have : 0 ≤ Real.log (Real.log x) := by linarith
    rw [hM]; positivity
  have hrhs : max (D * Cc) T * x * Real.log (Real.log x) / Real.log x = max (D * Cc) T * M := by
    rw [hM]; ring
  rw [hrhs]
  by_cases hov : Y0of x ≤ Pmaxof x Q η
  · -- exact partition (no overlap A1 / R)
    have b1 := hK1 f hf hf1 x Q hx hQ1 hQ s h hs1 hs2 hcop L U hL hU a ha
    have b2 := hK2 f hf hf1 x Q hx hQ1 hQ s h hs1 hs2 hcop L U hL hU a ha
    have b3 := hK3 f hf hf1 x Q hx hQ1 hQ s h hs1 hs2 hcop L U hL hU a ha
    have b4 : ∑ q ∈ Spec.dyadic Q, ‖Spec.Delta (fun n => (if inR x (Y0of x) (Pmaxof x Q η) n then f n else 0) * Spec.e (h * n / s)) L U q (a q)‖ ≤ K4 * M := by
      rw [hM]; exact hK4 f hf hf1 x Q hx hQ1 hQ s h hs1 hs2 hcop L U hL hU a ha
    have := exact_case f x Q η s h L U hx hL hU a hov K1 K2 K3 K4 Cc M hCc hM hM0 b1 b2 b3 b4
    have hDM : D * Cc * M ≤ max (D * Cc) T * M :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hM0
    rw [← hD] at this
    linarith
  · have hxX : x ≤ X0 := hX0 x Q hx hQ1 hQ hov
    have htc := triv_case f hf1 x Q η hη hx hQ1 hQ s h L U hL hU a X0 T M hxX hT hT0 hM hM0
    have hmx : T * M ≤ max (D * Cc) T * M := mul_le_mul_of_nonneg_right (le_max_right _ _) hM0
    exact le_trans htc hmx

end DigitSums.H1
