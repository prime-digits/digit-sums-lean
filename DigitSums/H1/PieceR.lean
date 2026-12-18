import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.MuLambdaDefs
import DigitSums.H1.LandauPhi
import DigitSums.H1.SelbergAP

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace PieceRAux

open Classical in
/-- The statement of `selberg_ap` (used as a hypothesis while developing). -/
def SelStmt : Prop := ∀ (X : ℝ) (_hX : 2 ≤ X) (q : ℕ) (_hq : 1 ≤ q) (b : ℕ) (_hb : Nat.Coprime b q)
    (D z : ℝ) (_hD : 2 ≤ D) (_hDz : D ≤ z),
    (((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter
        (fun m : ℕ => m ≡ b [MOD q] ∧ ∀ p : ℕ, p.Prime → p ∣ m → z < p)).card : ℝ)
      ≤ X / ((Nat.totient q : ℝ) * Real.log D) + D ^ 2

lemma norm_e (t : ℝ) : ‖Spec.e t‖ = 1 := by
  unfold Spec.e
  have : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma smoothPart_dvd (Y : ℝ) (n : ℕ) (hn : n ≠ 0) : smoothPart Y n ∣ n := by
  unfold smoothPart
  have h := Nat.prod_factorization_pow_eq_self hn
  calc _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    _ = n := by
        conv_rhs => rw [← h]
        rw [Finsupp.prod, Nat.support_factorization]

open Classical in
lemma delta_le (P : ℕ → Prop) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (t : ℕ → ℝ) (L U q a : ℕ) :
    ‖Spec.Delta (fun n => (if P n then f n else 0) * Spec.e (t n)) L U q a‖
      ≤ (((Finset.Icc L U).filter (fun n => n ≡ a [MOD q] ∧ P n)).card : ℝ)
        + (1 / (Nat.totient q : ℝ)) * (((Finset.Icc L U).filter P).card : ℝ) := by
  have hg1 : ∀ n, P n → ‖(if P n then f n else 0) * Spec.e (t n)‖ ≤ 1 := by
    intro n hn; rw [if_pos hn, norm_mul, norm_e, mul_one]; exact hf n
  have hg0 : ∀ n, ¬ P n → (if P n then f n else 0) * Spec.e (t n) = 0 := by
    intro n hn; rw [if_neg hn, zero_mul]
  unfold Spec.Delta
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    dsimp only
    by_cases h1 : n ≡ a [MOD q]
    · by_cases h2 : P n
      · rw [if_pos h1, if_pos (show n ≡ a [MOD q] ∧ P n from ⟨h1, h2⟩), Nat.cast_one]
        exact hg1 n h2
      · rw [if_pos h1, if_neg (show ¬ (n ≡ a [MOD q] ∧ P n) from fun h => h2 h.2), hg0 n h2]
        simp
    · rw [if_neg h1, if_neg (show ¬ (n ≡ a [MOD q] ∧ P n) from fun h => h1 h.1)]; simp
  · rw [norm_mul]
    have h1 : ‖(1 / (Nat.totient q : ℂ))‖ = 1 / (Nat.totient q : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    dsimp only
    by_cases h1 : Nat.Coprime n q
    · rw [if_pos h1]; by_cases h2 : P n <;> simp [h2, norm_e, hf]
    · rw [if_neg h1]; simp only [norm_zero]; split_ifs <;> simp

open Classical in
lemma filter_sub (x Y0 Pm : ℝ) (hx : 0 ≤ x) (L U : ℕ) (R : ℕ → Prop) :
    ((Finset.Icc L U).filter (fun n => R n ∧ inR x Y0 Pm n)).card
      ≤ ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n => R n ∧ inR x Y0 Pm n)).card := by
  apply Finset.card_le_card
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn ⊢
  obtain ⟨_, hR, h1, h2, h3⟩ := hn
  exact ⟨⟨(Nat.floor_lt hx).mpr h1, Nat.le_floor h2⟩, hR, h1, h2, h3⟩

open Classical in
lemma fiber_le (hSel : SelStmt) (x Y0 Pm D : ℝ) (hx : 0 ≤ x) (q a : ℕ) (hq : 1 ≤ q)
    (ha : Nat.Coprime a q) (hD : 2 ≤ D) (hDP : D ≤ Pm) (d : ℕ) (hd1 : 1 ≤ d) (hX : 2 ≤ x / d) :
    ((((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n => n ≡ a [MOD q] ∧ inR x Y0 Pm n)).filter
        (fun n => smoothPart Y0 n = d)).card : ℝ)
      ≤ x / d / ((Nat.totient q : ℝ) * Real.log D) + D ^ 2 := by
  set F := ((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n => n ≡ a [MOD q] ∧ inR x Y0 Pm n)).filter
        (fun n => smoothPart Y0 n = d) with hF
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hφ : (0:ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  have hdpos : (0:ℝ) < d := by exact_mod_cast hd1
  have key : ∀ n ∈ F, n = d * (n / d) ∧ x < n ∧ (n : ℝ) ≤ 2 * x ∧ n ≡ a [MOD q] ∧
      roughGt Pm (n / d) := by
    intro n hn
    rw [hF] at hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨_, hmod, h1, h2, _, h4⟩, hs⟩ := hn
    have hn0 : n ≠ 0 := by
      rintro rfl; simp at h1; linarith
    have hdv := smoothPart_dvd Y0 n hn0
    rw [hs] at hdv h4
    exact ⟨(Nat.mul_div_cancel' hdv).symm, h1, h2, hmod, h4⟩
  rcases F.eq_empty_or_nonempty with hE | ⟨n0, hn0⟩
  · rw [hE]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  · obtain ⟨h0eq, _, _, h0mod, _⟩ := key n0 hn0
    set b := n0 / d with hb
    have hcopn0 : Nat.Coprime n0 q := by
      have := Nat.ModEq.gcd_eq h0mod
      unfold Nat.Coprime; rw [this]; exact ha
    have hcopdb : Nat.Coprime (d * b) q := by rw [← h0eq]; exact hcopn0
    have hcop_b : Nat.Coprime b q := Nat.Coprime.coprime_mul_left hcopdb
    have hcop_d : Nat.Coprime d q := Nat.Coprime.coprime_mul_right hcopdb
    refine le_trans ?_ (hSel (x / d) hX q hq b hcop_b D D hD le_rfl)
    norm_cast
    apply Finset.card_le_card_of_injOn (fun n => n / d)
    · intro n hn
      obtain ⟨heq, h1, h2, hmod, hR⟩ := key n hn
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_Ioc, Set.mem_setOf_eq]
      have hm : ((n / d : ℕ) : ℝ) * d = n := by
        conv_rhs => rw [heq]
        push_cast; ring
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [Nat.floor_lt (by positivity)]
        rw [div_lt_iff₀ hdpos, hm]; exact h1
      · apply Nat.le_floor
        rw [← mul_div_assoc, le_div_iff₀ hdpos, hm]; exact h2
      · apply Nat.ModEq.cancel_left_of_coprime (c := d) hcop_d.symm
        rw [← heq, ← h0eq]
        exact hmod.trans h0mod.symm
      · intro p hp hpd
        exact lt_of_le_of_lt hDP (hR p hp hpd)
    · intro n hn n' hn' hnn
      obtain ⟨heq, -⟩ := key n hn
      obtain ⟨heq', -⟩ := key n' hn'
      simp only at hnn
      rw [heq, heq', hnn]

open Classical in
lemma count_le (hSel : SelStmt) (x Y0 Pm D : ℝ) (hx : 0 ≤ x) (q a : ℕ) (hq : 1 ≤ q)
    (ha : Nat.Coprime a q) (hD : 2 ≤ D) (hDP : D ≤ Pm)
    (hX : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Y0 → 2 ≤ x / d) :
    (((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n => n ≡ a [MOD q] ∧ inR x Y0 Pm n)).card : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 ⌊Y0⌋₊, (x / d / ((Nat.totient q : ℝ) * Real.log D) + D ^ 2) := by
  set T := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun n => n ≡ a [MOD q] ∧ inR x Y0 Pm n) with hT
  have hmaps : (T : Set ℕ).MapsTo (smoothPart Y0) (Finset.Icc 1 ⌊Y0⌋₊) := by
    intro n hn
    rw [Finset.mem_coe, hT, Finset.mem_filter] at hn
    obtain ⟨_, _, hxn, _, hsY, _⟩ := hn
    have hn0 : n ≠ 0 := by rintro rfl; simp at hxn; linarith
    have hdv := smoothPart_dvd Y0 n hn0
    have hpos : 0 < smoothPart Y0 n := Nat.pos_of_dvd_of_pos hdv (Nat.pos_of_ne_zero hn0)
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨hpos, Nat.le_floor hsY.le⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  rw [Finset.mem_Icc] at hd
  have hY : (d : ℝ) ≤ Y0 := by
    have h1 : (d : ℝ) ≤ (⌊Y0⌋₊ : ℝ) := by exact_mod_cast hd.2
    have h0 : (0 : ℝ) < ⌊Y0⌋₊ := by
      have : 0 < ⌊Y0⌋₊ := lt_of_lt_of_le hd.1 hd.2
      exact_mod_cast this
    exact h1.trans (Nat.floor_le (by
      by_contra hneg; push_neg at hneg
      rw [Nat.floor_of_nonpos hneg.le] at h0; simp at h0))
  exact fiber_le hSel x Y0 Pm D hx q a hq ha hD hDP d hd.1 (hX d hd.1 hY)

lemma sum_id (x c E : ℝ) (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (x / d / c + E)
      = x * (∑ d ∈ Finset.Icc 1 N, 1 / (d : ℝ)) / c + N * E := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Finset.mul_sum, Finset.sum_div]
  simp only [nsmul_eq_mul, Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

lemma H_le (N : ℕ) : ∑ d ∈ Finset.Icc 1 N, 1 / (d : ℝ) ≤ 1 + Real.log N := by
  have := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at this
  push_cast at this
  simpa [one_div] using this

lemma log_ge_one (x : ℝ) (hx : 10 ≤ x) : 1 ≤ Real.log x := by
  have he : Real.exp 1 ≤ x := by
    have := Real.exp_one_lt_d9; linarith
  have := Real.log_le_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at this

lemma loglog10_pos : 0 < Real.log (Real.log 10) := by
  apply Real.log_pos
  have h1 := log_ge_one 10 le_rfl
  have : Real.log 10 ≠ 1 := by
    intro h
    have h2 : Real.exp (Real.log 10) = 10 := Real.exp_log (by norm_num)
    rw [h] at h2
    have := Real.exp_one_lt_d9; linarith
  exact lt_of_le_of_ne h1 (Ne.symm this)

lemma card_dyadic_le (Q : ℝ) (hQ : 0 ≤ Q) : ((Spec.dyadic Q).card : ℝ) ≤ 2 * Q := by
  unfold Spec.dyadic
  rw [Nat.card_Ioc]
  have h1 : ((⌊2 * Q⌋₊ - ⌊Q⌋₊ : ℕ) : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast Nat.sub_le _ _
  exact h1.trans (Nat.floor_le (by linarith))

lemma eventually_big (η : ℝ) (hη : 0 < η) (C : ℝ) : ∃ x0 : ℝ, ∀ x, x0 ≤ x →
    2 ≤ x ^ η ∧ 2 * Y0of x ≤ x ∧ 1 ≤ Real.log (Real.log x) ∧
      C * Real.log x ^ (101 : ℕ) ≤ x ^ (3 / 8 : ℝ) := by
  have e1 : ∀ᶠ x in Filter.atTop, (2 : ℝ) ≤ x ^ η :=
    (tendsto_rpow_atTop hη).eventually_ge_atTop 2
  have e0 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 1 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have e2 := (isLittleO_log_rpow_rpow_atTop (100 : ℝ) one_pos).bound
    (show (0:ℝ) < 1 / 2 by norm_num)
  have e4 := (isLittleO_log_rpow_rpow_atTop (101 : ℝ) (show (0:ℝ) < 3 / 8 by norm_num)).bound
    (show (0:ℝ) < 1 / (|C| + 1) by positivity)
  have e5 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ x := Filter.eventually_ge_atTop 1
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp (e1.and (e0.and (e2.and (e4.and e5))))
  refine ⟨x0, fun x hx => ?_⟩
  obtain ⟨h1, h0, h2, h4, h5⟩ := hx0 x hx
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg h5
  have hxpos : 0 < x := by linarith
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0 _),
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _), Real.rpow_one] at h2
    have : Real.log x ^ (100:ℝ) = Real.log x ^ (100:ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log x) 100
    unfold Y0of; rw [← this]; linarith
  · have := Real.log_le_log (Real.exp_pos 1) h0
    rwa [Real.log_exp] at this
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog0 _),
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] at h4
    have : Real.log x ^ (101:ℝ) = Real.log x ^ (101:ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log x) 101
    rw [this] at h4
    have hL : 0 ≤ Real.log x ^ (101:ℕ) := pow_nonneg hlog0 _
    have hX : 0 ≤ x ^ (3 / 8 : ℝ) := Real.rpow_nonneg hxpos.le _
    have hC1 : 0 < |C| + 1 := by positivity
    calc C * Real.log x ^ (101 : ℕ) ≤ (|C| + 1) * Real.log x ^ (101 : ℕ) := by
          apply mul_le_mul_of_nonneg_right _ hL
          have := le_abs_self C; linarith
      _ ≤ (|C| + 1) * (1 / (|C| + 1) * x ^ (3 / 8 : ℝ)) := mul_le_mul_of_nonneg_left h4 hC1.le
      _ = x ^ (3 / 8 : ℝ) := by field_simp

open Classical in
lemma small_bound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (S : ℕ → Prop) (x Q : ℝ) (hx : 1 ≤ x)
    (hQ0 : 0 ≤ Q) (hQx : Q ≤ x) (t : ℕ → ℝ) (L U : ℕ) (hU : (U : ℝ) ≤ 2 * x) (a : ℕ → ℕ) :
    ∑ q ∈ Spec.dyadic Q,
        ‖Spec.Delta (fun n => (if S n then f n else 0) * Spec.e (t n)) L U q (a q)‖
      ≤ 12 * x * x := by
  have hIcc : ∀ T : Finset ℕ, T ⊆ Finset.Icc L U → (T.card : ℝ) ≤ 2 * x + 1 := by
    intro T hT
    have h1 : T.card ≤ U + 1 := by
      refine (Finset.card_le_card hT).trans ?_
      rw [Nat.card_Icc]; omega
    have h2 : (T.card : ℝ) ≤ (U : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hper : ∀ q ∈ Spec.dyadic Q,
      ‖Spec.Delta (fun n => (if S n then f n else 0) * Spec.e (t n)) L U q (a q)‖ ≤ 6 * x := by
    intro q _
    refine (delta_le S f hf t L U q (a q)).trans ?_
    have hφ : 1 / (Nat.totient q : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos (Nat.totient q) with h | h
      · simp [h]
      · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast h
    have hφ0 : 0 ≤ 1 / (Nat.totient q : ℝ) := by positivity
    refine le_trans (add_le_add (hIcc _ (Finset.filter_subset _ _))
      ((mul_le_mul_of_nonneg_left (hIcc _ (Finset.filter_subset _ _)) hφ0).trans
        (mul_le_of_le_one_left (by linarith) hφ))) ?_
    linarith
  calc _ ≤ ∑ q ∈ Spec.dyadic Q, 6 * x := Finset.sum_le_sum hper
    _ = ((Spec.dyadic Q).card : ℝ) * (6 * x) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q) * (6 * x) := mul_le_mul_of_nonneg_right (card_dyadic_le Q hQ0) (by linarith)
    _ ≤ 12 * x * x := by nlinarith

lemma numeric_final (η CL x Q H Y0 D : ℝ) (N : ℕ) (hη : 0 < η) (hη2 : η < 1 / 16) (hCL0 : 0 ≤ CL)
    (hx1 : 1 ≤ x) (hlogx : 1 ≤ Real.log x) (hLL : 1 ≤ Real.log (Real.log x))
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ x ^ (1 / 2 : ℝ))
    (hH : H ≤ 101 * Real.log (Real.log x)) (hNY : (N : ℝ) ≤ Y0)
    (hY0 : Y0 * Real.log x = Real.log x ^ (101 : ℕ))
    (hlogD : Real.log D = η * Real.log x) (hD2 : D ^ 2 = x ^ (2 * η))
    (hc4 : (CL + 2) * Real.log x ^ (101 : ℕ) ≤ x ^ (3 / 8 : ℝ)) :
    CL * (2 * x * H / Real.log D + N * D ^ 2) + 2 * Q * (N * D ^ 2)
      ≤ (202 * CL / η + 1) * (x * Real.log (Real.log x) / Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := by linarith
  set LL := Real.log (Real.log x) with hLLdef
  set B := x * LL / Real.log x with hB
  have hD2nn : 0 ≤ D ^ 2 := sq_nonneg D
  have hH0 : 0 ≤ H ∨ H < 0 := le_or_gt 0 H
  -- f1
  have f1 : 2 * x * H / Real.log D ≤ (202 / η) * B := by
    rw [hlogD, div_le_iff₀ (by positivity)]
    have : (202 / η) * B * (η * Real.log x) = 202 * x * LL := by
      rw [hB]; field_simp
    rw [this]; nlinarith
  -- f2
  have hsq : (1 : ℝ) ≤ x ^ (1 / 2 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hY0nn : 0 ≤ Y0 := by
    have : 0 ≤ Y0 * Real.log x := by rw [hY0]; positivity
    exact nonneg_of_mul_nonneg_left this hlx
  have hE : (N : ℝ) * D ^ 2 ≤ Y0 * x ^ (2 * η) := by
    rw [hD2]; exact mul_le_mul_of_nonneg_right hNY (by positivity)
  have hCQ : CL + 2 * Q ≤ (CL + 2) * x ^ (1 / 2 : ℝ) := by nlinarith
  have hpow : x ^ (3 / 8 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (2 * η) ≤ x := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    calc x ^ (3 / 8 + 1 / 2 + 2 * η) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  have f2 : (CL + 2 * Q) * (N * D ^ 2) ≤ B := by
    have hA : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
    have hB2 : 0 ≤ x ^ (2 * η) := by positivity
    calc (CL + 2 * Q) * (N * D ^ 2) ≤ ((CL + 2) * x ^ (1 / 2 : ℝ)) * (Y0 * x ^ (2 * η)) :=
          mul_le_mul hCQ hE (by positivity) (by positivity)
      _ ≤ B := by
        rw [hB, le_div_iff₀ hlx]
        have e1 : ((CL + 2) * x ^ (1 / 2 : ℝ)) * (Y0 * x ^ (2 * η)) * Real.log x
            = ((CL + 2) * (Y0 * Real.log x)) * x ^ (1 / 2 : ℝ) * x ^ (2 * η) := by ring
        rw [e1, hY0]
        calc (CL + 2) * Real.log x ^ (101 : ℕ) * x ^ (1 / 2 : ℝ) * x ^ (2 * η)
            ≤ x ^ (3 / 8 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (2 * η) := by
              apply mul_le_mul_of_nonneg_right _ hB2
              exact mul_le_mul_of_nonneg_right hc4 hA
          _ ≤ x := hpow
          _ ≤ x * LL := by nlinarith
  have f1' : CL * (2 * x * H / Real.log D) ≤ CL * ((202 / η) * B) :=
    mul_le_mul_of_nonneg_left f1 hCL0
  have e2 : CL * (2 * x * H / Real.log D + N * D ^ 2) + 2 * Q * (N * D ^ 2)
      = CL * (2 * x * H / Real.log D) + (CL + 2 * Q) * (N * D ^ 2) := by ring
  have e3 : (202 * CL / η + 1) * B = CL * ((202 / η) * B) + B := by ring
  rw [e2, e3]
  linarith

open Classical in
lemma big_bound (hSel : SelStmt) (η : ℝ) (hη : 0 < η) (hη2 : η < 1 / 16)
    (CL : ℝ) (hCL0 : 0 ≤ CL) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (x Q : ℝ) (hx : 10 ≤ x)
    (hQ1 : 1 ≤ Q) (hQ : Q ≤ x ^ (1 / 2 - 2 * η))
    (hCL : (∑ q ∈ Spec.dyadic Q, 1 / (Nat.totient q : ℝ)) ≤ CL)
    (t : ℕ → ℝ) (L U : ℕ) (a : ℕ → ℕ) (ha : ∀ q, Nat.Coprime (a q) q)
    (hc1 : 2 ≤ x ^ η) (hc2 : 2 * Y0of x ≤ x) (hc3 : 1 ≤ Real.log (Real.log x))
    (hc4 : (CL + 2) * Real.log x ^ (101 : ℕ) ≤ x ^ (3 / 8 : ℝ)) :
    ∑ q ∈ Spec.dyadic Q,
        ‖Spec.Delta (fun n => (if inR x (Y0of x) (Pmaxof x Q η) n then f n else 0) * Spec.e (t n))
          L U q (a q)‖
      ≤ (202 * CL / η + 1) * (x * Real.log (Real.log x) / Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlogx : 1 ≤ Real.log x := log_ge_one x hx
  set Y0 := Y0of x with hY0def
  set P := Pmaxof x Q η with hPdef
  set D := x ^ η with hDdef
  set N := ⌊Y0⌋₊ with hNdef
  set H := ∑ d ∈ Finset.Icc 1 N, 1 / (d : ℝ) with hHdef
  have hY0ge : 1 ≤ Y0 := one_le_pow₀ hlogx
  have hlogD : Real.log D = η * Real.log x := Real.log_rpow hx0 η
  have hlogDpos : 0 < Real.log D := by rw [hlogD]; positivity
  have hD2 : D ^ 2 = x ^ (2 * η) := by
    rw [hDdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
      show η * ((2 : ℕ) : ℝ) = 2 * η by push_cast; ring]
  -- P ≥ x^{2η} ≥ D
  have hQ2 : Q ^ 2 ≤ x ^ (1 - 4 * η) := by
    calc Q ^ 2 ≤ (x ^ (1 / 2 - 2 * η)) ^ 2 := pow_le_pow_left₀ (by linarith) hQ 2
      _ = x ^ (1 - 4 * η) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
          show (1 / 2 - 2 * η) * ((2 : ℕ) : ℝ) = 1 - 4 * η by push_cast; ring]
  have hP : x ^ (2 * η) ≤ P := by
    rw [hPdef, Pmaxof, le_div_iff₀ (by positivity)]
    calc x ^ (2 * η) * Q ^ 2 ≤ x ^ (2 * η) * x ^ (1 - 4 * η) :=
          mul_le_mul_of_nonneg_left hQ2 (by positivity)
      _ = x ^ (1 - 2 * η) := by rw [← Real.rpow_add hx0, show 2 * η + (1 - 4 * η) = 1 - 2 * η by ring]
  have hDP : D ≤ P := le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) hP
  have hX : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Y0 → 2 ≤ x / d := by
    intro d hd hdY
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    rw [le_div_iff₀ hdpos]; linarith
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun d _ => by positivity
  set M := 2 * x * H / Real.log D + N * D ^ 2 with hM
  set E := (N : ℝ) * D ^ 2 with hE
  have hM0 : 0 ≤ M := by positivity
  have hE0 : 0 ≤ E := by positivity
  have hper : ∀ q ∈ Spec.dyadic Q,
      ‖Spec.Delta (fun n => (if inR x Y0 P n then f n else 0) * Spec.e (t n)) L U q (a q)‖
        ≤ (1 / (Nat.totient q : ℝ)) * M + E := by
    intro q hq
    have hq1 : 1 ≤ q := by
      rw [Spec.dyadic, Finset.mem_Ioc] at hq; omega
    have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq1
    have hφ0 : 0 ≤ 1 / (Nat.totient q : ℝ) := by positivity
    refine (delta_le (inR x Y0 P) f hf t L U q (a q)).trans ?_
    have k1 := count_le hSel x Y0 P D hx0.le q (a q) hq1 (ha q) hc1 hDP hX
    have k2 := count_le hSel x Y0 P D hx0.le 1 0 le_rfl (Nat.coprime_one_right 0) hc1 hDP hX
    rw [sum_id] at k1 k2
    rw [Nat.totient_one, Nat.cast_one, one_mul] at k2
    have s1 : (((Finset.Icc L U).filter (fun n => n ≡ a q [MOD q] ∧ inR x Y0 P n)).card : ℝ)
        ≤ (((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
            (fun n => n ≡ a q [MOD q] ∧ inR x Y0 P n)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn ⊢
        exact ⟨⟨(Nat.floor_lt hx0.le).mpr hn.2.2.1, Nat.le_floor hn.2.2.2.1⟩, hn.2⟩)
    have s2 : (((Finset.Icc L U).filter (inR x Y0 P)).card : ℝ)
        ≤ (((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter
            (fun n => n ≡ 0 [MOD 1] ∧ inR x Y0 P n)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn ⊢
        exact ⟨⟨(Nat.floor_lt hx0.le).mpr hn.2.1, Nat.le_floor hn.2.2.1⟩, Nat.modEq_one, hn.2⟩)
    have e1 : x * H / ((Nat.totient q : ℝ) * Real.log D)
        = (1 / (Nat.totient q : ℝ)) * (x * H / Real.log D) := by
      field_simp
    rw [e1] at k1
    have k2' := mul_le_mul_of_nonneg_left (s2.trans k2) hφ0
    have e2 : (1 / (Nat.totient q : ℝ)) * (x * H / Real.log D)
        + (1 / (Nat.totient q : ℝ)) * (x * H / Real.log D + N * D ^ 2)
        = (1 / (Nat.totient q : ℝ)) * M := by
      rw [hM]; ring
    rw [← hE] at k1 k2'
    linarith
  have hQx : Q ≤ x ^ (1 / 2 : ℝ) :=
    hQ.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hHle : H ≤ 101 * Real.log (Real.log x) := by
    have h1 := H_le N
    have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hY0ge)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have h2 : Real.log N ≤ Real.log Y0 :=
      Real.log_le_log hNpos (Nat.floor_le (by linarith))
    have h3 : Real.log Y0 = 100 * Real.log (Real.log x) := by
      rw [hY0def, Y0of, Real.log_pow]; norm_num
    linarith
  have hNY : (N : ℝ) ≤ Y0 := Nat.floor_le (by linarith)
  have hY0 : Y0 * Real.log x = Real.log x ^ (101 : ℕ) := by
    rw [hY0def, Y0of]; ring
  calc _ ≤ ∑ q ∈ Spec.dyadic Q, ((1 / (Nat.totient q : ℝ)) * M + E) := Finset.sum_le_sum hper
    _ = (∑ q ∈ Spec.dyadic Q, 1 / (Nat.totient q : ℝ)) * M + ((Spec.dyadic Q).card : ℝ) * E := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    _ ≤ CL * M + (2 * Q) * E :=
        add_le_add (mul_le_mul_of_nonneg_right hCL hM0)
          (mul_le_mul_of_nonneg_right (card_dyadic_le Q (by linarith)) hE0)
    _ ≤ _ := numeric_final η CL x Q H Y0 D N hη hη2 hCL0 hx1 hlogx hc3 (by linarith) hQx hHle
          hNY hY0 hlogD hD2 hc4

theorem pieceR_of (hSel : SelStmt) :
    PieceBound inR (fun x => x * Real.log (Real.log x) / Real.log x) := by
  intro η hη hη2
  obtain ⟨C, hC⟩ := landau_dyadic
  obtain ⟨x0, hx0⟩ := eventually_big η hη (max C 0 + 2)
  set X0 := max x0 10 with hX0
  have hl10 := loglog10_pos
  refine ⟨max (202 * max C 0 / η + 1) (12 * X0 * Real.log X0 / Real.log (Real.log 10)), ?_⟩
  intro f hfm hf1 x Q hx hQ1 hQ s h hs1 hs2 hhs L U hL hU a ha
  have hlogx : 1 ≤ Real.log x := log_ge_one x hx
  have hx0' : 0 < x := by linarith
  have hLLpos : 0 < Real.log (Real.log x) := by
    have := Real.log_le_log (by norm_num) hx
    exact lt_of_lt_of_le hl10 (Real.log_le_log (by linarith [log_ge_one 10 le_rfl]) this)
  have hB : 0 ≤ x * Real.log (Real.log x) / Real.log x := by positivity
  by_cases hbig : x0 ≤ x
  · obtain ⟨c1, c2, c3, c4⟩ := hx0 x hbig
    refine le_trans (big_bound hSel η hη hη2 (max C 0) (le_max_right _ _) (fun n => f n) hf1 x Q hx
      hQ1 hQ ((hC Q hQ1).trans (le_max_left _ _)) (fun n => (h : ℝ) * n / s) L U a ha
      c1 c2 c3 c4) ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hB
  · push_neg at hbig
    have hQx : Q ≤ x := hQ.trans (by
      calc x ^ (1 / 2 - 2 * η) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = x := Real.rpow_one x)
    refine le_trans (small_bound (fun n => f n) hf1 (inR x (Y0of x) (Pmaxof x Q η)) x Q
      (by linarith) (by linarith) hQx (fun n => (h : ℝ) * n / s) L U hU a) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)
    have hX0x : x ≤ X0 := le_trans hbig.le (le_max_left _ _)
    have hX010 : 10 ≤ X0 := le_max_right _ _
    have hlX0 : Real.log x ≤ Real.log X0 := Real.log_le_log hx0' hX0x
    have hLL : Real.log (Real.log 10) ≤ Real.log (Real.log x) :=
      Real.log_le_log (by linarith [log_ge_one 10 le_rfl])
        (Real.log_le_log (by norm_num) hx)
    have hlx : 0 < Real.log x := by linarith
    have e : 12 * X0 * Real.log X0 / Real.log (Real.log 10) *
        (x * Real.log (Real.log x) / Real.log x)
        = (12 * X0 * x) * ((Real.log X0 * Real.log (Real.log x)) /
            (Real.log (Real.log 10) * Real.log x)) := by
      field_simp
    rw [e]
    have hr : 1 ≤ (Real.log X0 * Real.log (Real.log x)) / (Real.log (Real.log 10) * Real.log x) := by
      rw [one_le_div (by positivity)]
      calc Real.log (Real.log 10) * Real.log x ≤ Real.log (Real.log x) * Real.log x :=
            mul_le_mul_of_nonneg_right hLL hlx.le
        _ ≤ Real.log (Real.log x) * Real.log X0 := mul_le_mul_of_nonneg_left hlX0 hLLpos.le
        _ = _ := by ring
    calc 12 * x * x ≤ 12 * X0 * x := by nlinarith
      _ ≤ (12 * X0 * x) * ((Real.log X0 * Real.log (Real.log x)) /
            (Real.log (Real.log 10) * Real.log x)) := le_mul_of_one_le_right (by positivity) hr

end PieceRAux

theorem pieceR : PieceBound inR (fun x => x * Real.log (Real.log x) / Real.log x) :=
  PieceRAux.pieceR_of (fun X hX q hq b hb D z hD hDz => by
    convert selberg_ap X hX q hq b hb D z hD hDz)

end DigitSums.H1
