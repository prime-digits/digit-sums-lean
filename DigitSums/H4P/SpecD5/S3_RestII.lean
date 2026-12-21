import DigitSums.H4P.SpecD5.S3_RestStmt
import DigitSums.H4P.SpecD5.S3_Bucket
import DigitSums.H4P.SpecD5.S3_Phi
import DigitSums.H4P.SpecD5.S3_Parseval

/-!
# Q13168: eq:arc-ii of Step 3 for the explicit model `Mvec`

`Σ_h ‖W_h − M_h‖² ≤ C₄ X Q U log 4X`.  Pieces: Parseval for `Σ_h ‖W_h‖²` (Chebyshev `ψ`),
a squared-spacing bucket lemma (no logarithm), the fibre grouping by the chosen pair `(q,a)`,
the count of admissible `a` (`≤ φ(q)+1`), and `Σ_{q ≤ D} 1/φ(q) ≪ 1 + log D`.
-/

open Finset
open H4P.SpecHL H4P.SpecD5 H4P.SpecD5.LMS

namespace H4P.SpecD5.LMS.S3

open H4P.HL.D.G10 (Gw)

/-- telescoping: `∑_{k<K} 1/(k+1+s)² ≤ 1/s`. -/
lemma tele_sq (s : ℝ) (hs : 0 < s) (K : ℕ) :
    ∑ k ∈ range K, 1 / ((k : ℝ) + 1 + s) ^ 2 ≤ 1 / s - 1 / ((K : ℝ) + s) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have h1 : 1 / (((K : ℝ) + 1 + s)) ^ 2 ≤ 1 / ((K : ℝ) + s) - 1 / (((K + 1 : ℕ) : ℝ) + s) := by
      push_cast
      have h0 : 0 < (K : ℝ) + s := by positivity
      have h2 : 0 < (K : ℝ) + 1 + s := by positivity
      rw [div_sub_div _ _ h0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- squared bucket bound, with no logarithm: `∑ v² ≤ 12 U Q` for `1/Q`-separated points,
`v ≤ U`, `v ≤ 1/(2|r|)`, `1 ≤ U ≤ Q`. -/
theorem bucket_sq {ι : Type*} [DecidableEq ι] (T : Finset ι) (r v : ι → ℝ) (Q : ℕ) (hQ : 1 ≤ Q)
    (U : ℝ) (hU1 : 1 ≤ U) (hUQ : U ≤ Q)
    (hr : ∀ i ∈ T, |r i| ≤ 1) (hv0 : ∀ i ∈ T, 0 ≤ v i) (hvU : ∀ i ∈ T, v i ≤ U)
    (hvr : ∀ i ∈ T, 0 < |r i| → v i ≤ 1 / (2 * |r i|))
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 1 / (Q : ℝ) ≤ |r i - r j|) :
    ∑ i ∈ T, v i ^ 2 ≤ 12 * U * Q := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hU0 : 0 < U := by linarith
  set s : ℝ := Q / (2 * U) with hs
  have hs0 : 0 < s := by positivity
  set F : ℕ → ℝ := fun k => (Q : ℝ) ^ 2 / ((k : ℝ) + s) ^ 2 with hF
  have hF0 : ∀ k, 0 ≤ F k := fun k => by simp only [hF]; positivity
  have hK : ∀ i ∈ T, |r i| * Q < ((Q + 1 : ℕ) : ℝ) := fun i hi => by
    push_cast
    have := mul_le_mul_of_nonneg_right (hr i hi) hQ0.le
    linarith
  have h := bucket_gen T r (fun i => v i ^ 2) hQ0 (Q + 1) hK hsep F hF0 (fun i hi => by
    set k := ⌊|r i| * Q⌋₊ with hk
    have hkle : (k : ℝ) ≤ |r i| * Q := Nat.floor_le (mul_nonneg (abs_nonneg _) hQ0.le)
    -- v (k + s) ≤ Q
    have hvk : v i * ((k : ℝ) + s) ≤ Q := by
      have h1 : v i * s ≤ Q / 2 := by
        calc v i * s ≤ U * s := mul_le_mul_of_nonneg_right (hvU i hi) hs0.le
          _ = Q / 2 := by rw [hs]; field_simp
      have h2 : v i * k ≤ Q / 2 := by
        by_cases h0 : k = 0
        · rw [h0]; simp; positivity
        · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
          have hrpos : 0 < |r i| := by
            by_contra hnp
            have : |r i| = 0 := le_antisymm (not_lt.mp hnp) (abs_nonneg _)
            rw [this, zero_mul] at hkle; linarith
          have h3 := hvr i hi hrpos
          calc v i * k ≤ (1 / (2 * |r i|)) * (|r i| * Q) :=
                mul_le_mul h3 hkle (by positivity) (by positivity)
            _ = Q / 2 := by field_simp
      nlinarith
    have : v i ^ 2 ≤ F k := by
      simp only [hF]
      rw [le_div_iff₀ (by positivity)]
      have h0 : 0 ≤ v i * ((k : ℝ) + s) := mul_nonneg (hv0 i hi) (by positivity)
      calc v i ^ 2 * ((k : ℝ) + s) ^ 2 = (v i * ((k : ℝ) + s)) ^ 2 := by ring
        _ ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ h0 hvk 2
    exact this) (fun i hi => by positivity)
  refine h.trans ?_
  rw [sum_range_succ' _ Q]
  have h2 : ∑ k ∈ range Q, F (k + 1) ≤ (Q : ℝ) ^ 2 / s := by
    have : ∑ k ∈ range Q, F (k + 1) = (Q : ℝ) ^ 2 * ∑ k ∈ range Q, 1 / ((k : ℝ) + 1 + s) ^ 2 := by
      rw [mul_sum]; refine sum_congr rfl (fun k _ => ?_)
      simp only [hF]; push_cast; ring_nf
    rw [this]
    have h3 := tele_sq s hs0 Q
    have h4 : 0 ≤ 1 / ((Q : ℝ) + s) := by positivity
    calc (Q : ℝ) ^ 2 * ∑ k ∈ range Q, 1 / ((k : ℝ) + 1 + s) ^ 2 ≤ (Q : ℝ) ^ 2 * (1 / s) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (Q : ℝ) ^ 2 / s := by ring
  have h0 : F 0 = (Q : ℝ) ^ 2 / s ^ 2 := by simp [hF]
  have e1 : (Q : ℝ) ^ 2 / s ^ 2 = 4 * U ^ 2 := by rw [hs]; field_simp; ring
  have e2 : (Q : ℝ) ^ 2 / s = 2 * U * Q := by rw [hs]; field_simp
  have : 2 * (∑ k ∈ range Q, F (k + 1) + F 0) ≤ 2 * (2 * U * Q + 4 * U ^ 2) := by
    rw [h0, e1]; rw [e2] at h2; linarith
  nlinarith

/-! ### `t^{(η)}` window bound -/

/-- `B(η) = min(U, 1/(2|η|))` (equal to `U` at `η = 0`). -/
noncomputable def Bf (U : ℕ) (η : ℝ) : ℝ := if η = 0 then (U : ℝ) else min (U : ℝ) (1 / (2 * |η|))

lemma Bf_nonneg (U : ℕ) (η : ℝ) : 0 ≤ Bf U η := by
  unfold Bf; split_ifs
  · exact Nat.cast_nonneg _
  · exact le_min (Nat.cast_nonneg _) (by positivity)

lemma Bf_le_U (U : ℕ) (η : ℝ) : Bf U η ≤ U := by
  unfold Bf; split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma Bf_le_inv (U : ℕ) (η : ℝ) (h : 0 < |η|) : Bf U η ≤ 1 / (2 * |η|) := by
  have : η ≠ 0 := abs_pos.mp h
  unfold Bf; rw [if_neg this]; exact min_le_right _ _

lemma nd_eq_abs (η : ℝ) (h : |η| < 1 / 2) : nd η = |η| := by
  unfold nd
  have : round η = 0 := by
    rw [round_eq_zero_iff]
    rw [abs_lt] at h; constructor <;> linarith [h.1, h.2]
  rw [this]; simp

lemma Gw_t_le_Bf (X η : ℝ) (U m : ℕ) (h : |η| < 1 / 2) :
    ‖Gw (lmsSet X) (tseq η) U m‖ ≤ Bf U η := by
  by_cases h0 : η = 0
  · unfold Bf; rw [if_pos h0]; exact Gw_t_le_U X η U m
  · have hpos : 0 < |η| := abs_pos.mpr h0
    have hnd : 0 < nd η := by rw [nd_eq_abs η h]; exact hpos
    have h1 := Gw_t_le_inv X η U m hnd
    rw [nd_eq_abs η h] at h1
    have h2 := Gw_t_le_U X η U m
    unfold Bf; rw [if_neg h0]; exact le_min h2 h1

/-! ### Part A: Parseval for `∑_h ‖W_h‖²` -/

lemma vM_sq_le (X : ℝ) (n : ℕ) (hn : n ∈ lmsSet X) (hX : 1 ≤ X) :
    (vM n) ^ 2 ≤ Real.log (4 * X) * vM n := by
  unfold vM
  have h0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  have hn' : n ≤ ⌊4 * X⌋₊ := (mem_Ioc.mp hn).2
  have hn4 : (n : ℝ) ≤ 4 * X := le_trans (by exact_mod_cast hn') (Nat.floor_le (by linarith))
  have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
  have h2 : Real.log n ≤ Real.log (4 * X) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hn4
  nlinarith

lemma sum_vM_sq_le (X : ℝ) (hX : 1 ≤ X) :
    ∑ n ∈ lmsSet X, (vM n) ^ 2 ≤ 24 * X * Real.log (4 * X) := by
  have h1 : ∑ n ∈ lmsSet X, (vM n) ^ 2 ≤ ∑ n ∈ lmsSet X, Real.log (4 * X) * vM n :=
    sum_le_sum (fun n hn => vM_sq_le X n hn hX)
  rw [← mul_sum] at h1
  have h2 : ∑ n ∈ lmsSet X, vM n ≤ Chebyshev.psi (4 * X) := by
    unfold Chebyshev.psi
    have hsub : lmsSet X ⊆ Ioc 0 ⌊4 * X⌋₊ := by
      intro n hn
      simp only [lmsSet, mem_Ioc] at hn ⊢
      exact ⟨by omega, hn.2⟩
    unfold vM
    exact sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have h3 := Chebyshev.psi_le_const_mul_self (x := 4 * X) (by linarith)
  have hl4 : Real.log 4 + 4 ≤ 6 := by
    have : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9; push_cast; linarith
    linarith
  have hL : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
  have h4 : Chebyshev.psi (4 * X) ≤ 24 * X := by nlinarith
  calc _ ≤ _ := h1
    _ ≤ Real.log (4 * X) * (24 * X) := mul_le_mul_of_nonneg_left (h2.trans h4) hL
    _ = _ := by ring

lemma sum_window_swap (X : ℝ) (U N : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ m ∈ range N, ∑ n ∈ (lmsSet X).filter (fun n => n ≤ m ∧ m < n + U), f n ≤
      U * ∑ n ∈ lmsSet X, f n := by
  classical
  have h1 : ∀ m, ∑ n ∈ (lmsSet X).filter (fun n => n ≤ m ∧ m < n + U), f n =
      ∑ n ∈ lmsSet X, if (n ≤ m ∧ m < n + U) then f n else 0 := fun m => sum_filter _ _
  simp_rw [h1]
  rw [sum_comm]
  rw [mul_sum]
  refine sum_le_sum (fun n _ => ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : ((range N).filter (fun m => n ≤ m ∧ m < n + U)).card ≤ U := by
    calc _ ≤ (Ico n (n + U)).card := by
          apply card_le_card
          intro m hm
          simp only [mem_filter, mem_Ico] at hm ⊢
          exact ⟨hm.2.1, hm.2.2⟩
      _ = U := by simp
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (hf n)

lemma Gw_coefA_sq_sum (X : ℝ) (U Q m : ℕ) (hU : U ≤ Q) (hQ : 0 < Q) (θ : ℝ) :
    ∑ h ∈ range Q, ‖Gw (lmsSet X) (coefA (θ + (h : ℝ) / (Q : ℝ))) U m‖ ^ 2 =
      Q * ∑ n ∈ (lmsSet X).filter (fun n => n ≤ m ∧ m < n + U), (vM n) ^ 2 := by
  classical
  set S := (lmsSet X).filter (fun n => n ≤ m ∧ m < n + U) with hS
  have hSQ : ∀ n ∈ S, ∀ n' ∈ S, n < n' + Q := by
    intro n hn n' hn'
    simp only [hS, mem_filter] at hn hn'
    omega
  have key := parseval_h Q hQ S (fun n => (vM n : ℂ) * e ((n : ℝ) * θ)) hSQ
  have h1 : ∀ h : ℕ, Gw (lmsSet X) (coefA (θ + (h : ℝ) / (Q : ℝ))) U m =
      ∑ n ∈ S, (vM n : ℂ) * e ((n : ℝ) * θ) * e ((n : ℝ) * h / Q) := by
    intro h
    unfold Gw coefA
    refine sum_congr rfl (fun n _ => ?_)
    rw [mul_assoc, ← e_add']
    congr 2
    ring
  simp_rw [h1]
  rw [key]
  congr 1
  refine sum_congr rfl (fun n _ => ?_)
  simp [norm_e, vM, abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg)]

/-- `∑_h ‖W_h‖² ≤ 24 X Q U log 4X`. -/
theorem sumW_le (X : ℝ) (hX : 2 ≤ X) (U Q : ℕ) (hUQ : U ≤ Q) (hQ : 0 < Q) (θ : ℝ) :
    ∑ h ∈ range Q, ‖wv (lmsSet X) (coefA (θ + (h : ℝ) / (Q : ℝ))) U (⌊4 * X⌋₊ + 1 + U)‖ ^ 2 ≤
      24 * X * Q * U * Real.log (4 * X) := by
  simp_rw [norm_sq_wv]
  rw [sum_comm]
  simp_rw [Gw_coefA_sq_sum X U Q _ hUQ hQ θ]
  rw [← mul_sum]
  have h1 := sum_window_swap X U (⌊4 * X⌋₊ + 1 + U) (fun n => (vM n) ^ 2) (fun n => sq_nonneg _)
  have h2 := sum_vM_sq_le X (by linarith)
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  calc (Q : ℝ) * ∑ m ∈ range (⌊4 * X⌋₊ + 1 + U), ∑ n ∈ (lmsSet X).filter (fun n => n ≤ m ∧ m < n + U), (vM n) ^ 2
      ≤ Q * (U * ∑ n ∈ lmsSet X, (vM n) ^ 2) := mul_le_mul_of_nonneg_left h1 hQ0
    _ ≤ Q * (U * (24 * X * Real.log (4 * X))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) hQ0
    _ = _ := by ring
lemma coprime_window_card (q : ℕ) (hq : 1 ≤ q) (m : ℤ) :
    ((Finset.Ico m (m + q)).filter (fun a : ℤ => IsCoprime a (q : ℤ))).card ≤ Nat.totient q := by
  rw [Nat.totient_eq_card_coprime]
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hqpos : (0 : ℤ) < q := by exact_mod_cast hq
  apply Finset.card_le_card_of_injOn (fun a : ℤ => (a % q).toNat)
  · intro a ha
    simp only [coe_filter, mem_Ico, Set.mem_setOf_eq, mem_range] at ha ⊢
    have h0 : 0 ≤ a % q := Int.emod_nonneg _ hq0
    have h1 : a % q < q := Int.emod_lt_of_pos _ hqpos
    refine ⟨by omega, ?_⟩
    have h := Int.isCoprime_iff_gcd_eq_one.mp ha.2
    rw [← Int.gcd_emod] at h
    have e : ((a % q).toNat : ℤ) = a % q := Int.toNat_of_nonneg h0
    rw [← e] at h
    have h2 : Nat.gcd (a % q).toNat q = 1 := by rw [← Int.gcd_natCast_natCast]; exact h
    exact (Nat.coprime_comm.mp h2)
  · intro a ha a' ha' hh
    simp only [coe_filter, mem_Ico, Set.mem_setOf_eq] at ha ha'
    have h0 : 0 ≤ a % q := Int.emod_nonneg _ hq0
    have h0' : 0 ≤ a' % q := Int.emod_nonneg _ hq0
    have hh' : a % q = a' % q := by simp only at hh; omega
    have hd : (q : ℤ) ∣ a - a' := (Int.emod_emod_of_dvd _ (dvd_refl _) ▸ (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hh') |> Int.dvd_of_emod_eq_zero)
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega

/-! ### Part B: the major-arc model -/

lemma majP_bounds (U : ℕ) (hU : 16 ≤ U) (ϑ : ℝ) (p : ℕ × ℤ) (hp : MajP U ϑ p) :
    (p.1 : ℝ) * |ϑ - (p.2 : ℝ) / p.1| ≤ 1 / 4 ∧ |ϑ - (p.2 : ℝ) / p.1| ≤ 1 / 4 := by
  obtain ⟨hq1, hq4, _, hη⟩ := hp
  set η := |ϑ - (p.2 : ℝ) / p.1| with hη0
  have hq1r : (1 : ℝ) ≤ p.1 := by exact_mod_cast hq1
  have hU16 : (16 : ℝ) ≤ U := by exact_mod_cast hU
  have hη0' : 0 ≤ η := abs_nonneg _
  have h1 : (p.1 : ℝ) * η ≤ 1 / 4 := by
    by_contra h
    push_neg at h
    have h2 : (1 / 4 : ℝ) ^ 4 < ((p.1 : ℝ) * η) ^ 4 :=
      pow_lt_pow_left₀ h (by norm_num) (by norm_num)
    have h3 : ((p.1 : ℝ) * η) ^ 4 = (p.1 : ℝ) ^ 4 * η ^ 4 := by ring
    have h4 : (p.1 : ℝ) ^ 4 * η ^ 4 ≤ U * η ^ 4 :=
      mul_le_mul_of_nonneg_right hq4 (by positivity)
    have h5 : (U : ℝ) * η ^ 4 * U ^ 2 = η ^ 4 * U ^ 3 := by ring
    have h6 : (U : ℝ) ^ 2 ≥ 256 := by nlinarith
    have h7 : (1 / 256 : ℝ) < U * η ^ 4 := by
      have : (1 / 4 : ℝ) ^ 4 = 1 / 256 := by norm_num
      linarith
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 256) (by norm_num : (0 : ℝ) < 1),
      mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ U * η ^ 4)]
  refine ⟨h1, ?_⟩
  nlinarith

lemma Mvec_sq_le (X : ℝ) (U : ℕ) (ϑ : ℝ) (hU : 16 ≤ U) (hUX : (U : ℝ) ≤ X) (hX : 1 ≤ X)
    (hex : ∃ p : ℕ × ℤ, MajP U ϑ p) :
    ‖Mvec X U ϑ‖ ^ 2 ≤ 6 * X * (1 / (Nat.totient (Classical.choose hex).1 : ℝ)) ^ 2 *
      Bf U (ϑ - ((Classical.choose hex).2 : ℝ) / (Classical.choose hex).1) ^ 2 := by
  have hp := Classical.choose_spec hex
  have hb := majP_bounds U hU ϑ _ hp
  set p := Classical.choose hex with hpdef
  set η := ϑ - ((p.2 : ℝ)) / p.1 with hηdef
  have hη2 : |η| < 1 / 2 := by linarith [hb.2]
  have hw : ∀ m, ‖Gw (lmsSet X) (tseq η) U m‖ ≤ Bf U η := fun m => Gw_t_le_Bf X η U m hη2
  have h1 := wt_sq_le X U η (Bf U η) (Bf_nonneg U η) hUX hX hw
  unfold Mvec
  rw [dif_pos hex]
  rw [norm_smul, mul_pow]
  have hc := norm_c_le_inv p.1 hp.1
  have hc2 : ‖(ArithmeticFunction.moebius p.1 : ℂ) / (Nat.totient p.1 : ℂ)‖ ^ 2 ≤
      (1 / (Nat.totient p.1 : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  calc _ ≤ (1 / (Nat.totient p.1 : ℝ)) ^ 2 * (6 * X * Bf U η ^ 2) :=
        mul_le_mul hc2 h1 (by positivity) (by positivity)
    _ = _ := by ring

lemma Mvec_eq_zero (X : ℝ) (U : ℕ) (ϑ : ℝ) (hno : ¬ ∃ p : ℕ × ℤ, MajP U ϑ p) :
    Mvec X U ϑ = 0 := by
  unfold Mvec; rw [dif_neg hno]

/-- number of admissible numerators for a fixed denominator `q`: `≤ 2 φ(q)`. -/
lemma count_pairs (U Q : ℕ) (hU : 16 ≤ U) (hQ : 0 < Q) (θ : ℝ) (q : ℕ) (hq : 1 ≤ q)
    (A : Finset (ℕ × ℤ))
    (hA : ∀ p ∈ A, ∃ h : ℕ, h < Q ∧ MajP U (θ + (h : ℝ) / Q) p) :
    (A.filter (fun p => p.1 = q)).card ≤ 2 * Nat.totient q := by
  classical
  set m : ℤ := ⌈(q : ℝ) * θ - 1 / 4⌉ with hm
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hmem : ∀ p ∈ A.filter (fun p => p.1 = q), p.2 ∈
      (Finset.Icc m (m + q)).filter (fun a : ℤ => IsCoprime a (q : ℤ)) := by
    intro p hp
    obtain ⟨hpA, hpq⟩ := mem_filter.mp hp
    obtain ⟨h, hhQ, hMaj⟩ := hA p hpA
    have hb := (majP_bounds U hU _ p hMaj).1
    have hcop := hMaj.2.2.1
    rw [hpq] at hb hcop
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨?_, ?_⟩, hcop⟩
    · -- m ≤ a
      rw [hm, Int.ceil_le]
      have h1 : (q : ℝ) * |θ + (h : ℝ) / Q - (p.2 : ℝ) / q| ≤ 1 / 4 := hb
      have h2 : |(q : ℝ) * (θ + (h : ℝ) / Q) - p.2| ≤ 1 / 4 := by
        have : (q : ℝ) * (θ + (h : ℝ) / Q) - p.2 = q * (θ + (h : ℝ) / Q - (p.2 : ℝ) / q) := by
          field_simp
        rw [this, abs_mul, abs_of_pos hqpos]; exact h1
      have h3 := (abs_le.mp h2).2
      have h4 : (0 : ℝ) ≤ (q : ℝ) * ((h : ℝ) / Q) := by positivity
      nlinarith
    · have h1 : (q : ℝ) * |θ + (h : ℝ) / Q - (p.2 : ℝ) / q| ≤ 1 / 4 := hb
      have h2 : |(q : ℝ) * (θ + (h : ℝ) / Q) - p.2| ≤ 1 / 4 := by
        have : (q : ℝ) * (θ + (h : ℝ) / Q) - p.2 = q * (θ + (h : ℝ) / Q - (p.2 : ℝ) / q) := by
          field_simp
        rw [this, abs_mul, abs_of_pos hqpos]; exact h1
      have h3 := (abs_le.mp h2).1
      have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
      have h4 : (h : ℝ) / Q < 1 := by
        rw [div_lt_one hQr]; exact_mod_cast hhQ
      have h5 : (q : ℝ) * ((h : ℝ) / Q) < q := by nlinarith
      have h6 : (m : ℝ) ≥ (q : ℝ) * θ - 1 / 4 := by rw [hm]; exact Int.le_ceil _
      have h7 : (p.2 : ℝ) < m + q + 1 := by nlinarith
      have : p.2 < m + q + 1 := by exact_mod_cast h7
      omega
  have hinj : Set.InjOn (fun p : ℕ × ℤ => p.2) (↑(A.filter (fun p => p.1 = q))) := by
    intro p hp p' hp' hh
    have h1 := (mem_filter.mp hp).2
    have h2 := (mem_filter.mp hp').2
    exact Prod.ext (h1.trans h2.symm) hh
  have hc := Finset.card_le_card_of_injOn (fun p : ℕ × ℤ => p.2) hmem hinj
  refine hc.trans ?_
  have hsub : (Finset.Icc m (m + q)).filter (fun a : ℤ => IsCoprime a (q : ℤ)) ⊆
      insert (m + q) ((Finset.Ico m (m + q)).filter (fun a : ℤ => IsCoprime a (q : ℤ))) := by
    intro a ha
    simp only [mem_filter, mem_Icc, mem_Ico, mem_insert] at ha ⊢
    by_cases h : a = m + q
    · exact Or.inl h
    · exact Or.inr ⟨⟨ha.1.1, by omega⟩, ha.2⟩
  have h1 := card_le_card hsub
  have h2 := card_insert_le (m + (q : ℤ)) ((Finset.Ico m (m + q)).filter (fun a : ℤ => IsCoprime a (q : ℤ)))
  have h3 := coprime_window_card q hq m
  have h4 : 1 ≤ Nat.totient q := Nat.totient_pos.2 (by omega)
  omega

/-- `∑_h ‖M_h‖² ≤ 1728 X Q U log 4X`. -/
theorem MSum_le (X : ℝ) (hX : 2 ≤ X) (U Q : ℕ) (hU : 16 ≤ U) (hUX : (U : ℝ) ≤ X) (hUQ : U ≤ Q)
    (θ : ℝ) :
    ∑ h ∈ range Q, ‖Mvec X U (θ + (h : ℝ) / Q)‖ ^ 2 ≤ 1728 * X * Q * U * Real.log (4 * X) := by
  classical
  have hQ0 : 0 < Q := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hU16 : (16 : ℝ) ≤ U := by exact_mod_cast hU
  have hUQr : (U : ℝ) ≤ Q := by exact_mod_cast hUQ
  set ϑ : ℕ → ℝ := fun h => θ + (h : ℝ) / Q with hϑ
  set T : Finset ℕ := (range Q).filter (fun h => ∃ p : ℕ × ℤ, MajP U (ϑ h) p) with hT
  have hzero : ∑ h ∈ range Q, ‖Mvec X U (ϑ h)‖ ^ 2 = ∑ h ∈ T, ‖Mvec X U (ϑ h)‖ ^ 2 := by
    rw [hT, sum_filter]
    refine sum_congr rfl (fun h _ => ?_)
    split_ifs with hh
    · rfl
    · rw [Mvec_eq_zero X U _ hh]; simp
  set PP : ℕ → ℕ × ℤ := fun h =>
    if hh : ∃ p : ℕ × ℤ, MajP U (ϑ h) p then Classical.choose hh else (0, 0) with hPP
  have hPPeq : ∀ h ∈ T, ∃ hex : ∃ p : ℕ × ℤ, MajP U (ϑ h) p, PP h = Classical.choose hex := by
    intro h hh
    have hex := (mem_filter.mp hh).2
    exact ⟨hex, by simp only [hPP, dif_pos hex]⟩
  have hPPspec : ∀ h ∈ T, MajP U (ϑ h) (PP h) := by
    intro h hh
    obtain ⟨hex, he⟩ := hPPeq h hh
    rw [he]; exact Classical.choose_spec hex
  have hMle : ∀ h ∈ T, ‖Mvec X U (ϑ h)‖ ^ 2 ≤
      6 * X * (1 / (Nat.totient (PP h).1 : ℝ)) ^ 2 *
        Bf U (ϑ h - ((PP h).2 : ℝ) / (PP h).1) ^ 2 := by
    intro h hh
    obtain ⟨hex, he⟩ := hPPeq h hh
    have := Mvec_sq_le X U (ϑ h) hU hUX (by linarith) hex
    rw [he]; exact this
  have hfib : ∀ p ∈ T.image PP,
      ∑ h ∈ T.filter (fun h => PP h = p), ‖Mvec X U (ϑ h)‖ ^ 2 ≤
        72 * X * Q * U * (1 / (Nat.totient p.1 : ℝ)) ^ 2 := by
    intro p _
    have hsum : ∑ h ∈ T.filter (fun h => PP h = p), ‖Mvec X U (ϑ h)‖ ^ 2 ≤
        ∑ h ∈ T.filter (fun h => PP h = p),
          6 * X * (1 / (Nat.totient p.1 : ℝ)) ^ 2 * Bf U (ϑ h - (p.2 : ℝ) / p.1) ^ 2 := by
      refine sum_le_sum (fun h hh => ?_)
      have hh' := mem_filter.mp hh
      have := hMle h hh'.1
      rw [hh'.2] at this; exact this
    refine hsum.trans ?_
    rw [← mul_sum]
    have hb := bucket_sq (T.filter (fun h => PP h = p)) (fun h => ϑ h - (p.2 : ℝ) / p.1)
      (fun h => Bf U (ϑ h - (p.2 : ℝ) / p.1)) Q (by omega) (U : ℝ) (by linarith) hUQr
      (fun h hh => by
        have hh' := mem_filter.mp hh
        have := (majP_bounds U hU _ _ (hPPspec h hh'.1)).2
        rw [hh'.2] at this; linarith)
      (fun h _ => Bf_nonneg _ _) (fun h _ => Bf_le_U _ _)
      (fun h _ hpos => Bf_le_inv _ _ hpos)
      (fun h hh h' hh' hne => by
        have e : ϑ h - (p.2 : ℝ) / p.1 - (ϑ h' - (p.2 : ℝ) / p.1) = ((h : ℝ) - h') / Q := by
          simp only [hϑ]; ring
        rw [e, abs_div, abs_of_pos hQr]
        apply div_le_div_of_nonneg_right _ hQr.le
        have : (1 : ℤ) ≤ |(h : ℤ) - h'| := by
          have : (h : ℤ) - h' ≠ 0 := by omega
          exact Int.one_le_abs this
        have h2 : (1 : ℝ) ≤ |((h : ℤ) - h' : ℤ)| := by exact_mod_cast this
        simpa using h2)
    have h6 : (0 : ℝ) ≤ 6 * X * (1 / (Nat.totient p.1 : ℝ)) ^ 2 := by positivity
    calc _ ≤ 6 * X * (1 / (Nat.totient p.1 : ℝ)) ^ 2 * (12 * U * Q) :=
          mul_le_mul_of_nonneg_left hb h6
      _ = _ := by ring
  have hmaps : ∀ h ∈ T, PP h ∈ T.image PP := fun h hh => mem_image_of_mem _ hh
  have hdecomp := Finset.sum_fiberwise_of_maps_to (s := T) (t := T.image PP) (g := PP)
    (f := fun h => ‖Mvec X U (ϑ h)‖ ^ 2) hmaps
  have hstep1 : ∑ h ∈ T, ‖Mvec X U (ϑ h)‖ ^ 2 ≤
      ∑ p ∈ T.image PP, 72 * X * Q * U * (1 / (Nat.totient p.1 : ℝ)) ^ 2 := by
    rw [← hdecomp]
    exact sum_le_sum hfib
  rw [← mul_sum] at hstep1
  -- the pairs
  have hD : ∀ p ∈ T.image PP, p.1 ∈ Icc 1 U := by
    intro p hp
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hp
    have hm := hPPspec h hh
    simp only [mem_Icc]
    refine ⟨hm.1, ?_⟩
    have h4 : (((PP h).1 : ℕ) : ℝ) ^ 4 ≤ U := hm.2.1
    have h4' : (PP h).1 ^ 4 ≤ U := by exact_mod_cast h4
    have : (PP h).1 ≤ (PP h).1 ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have hdec2 := Finset.sum_fiberwise_of_maps_to (s := T.image PP) (t := Icc 1 U) (g := Prod.fst)
    (f := fun p => (1 / (Nat.totient p.1 : ℝ)) ^ 2) hD
  have hcnt : ∀ q ∈ Icc 1 U,
      ∑ p ∈ (T.image PP).filter (fun p => p.1 = q), (1 / (Nat.totient p.1 : ℝ)) ^ 2 ≤
        2 / (Nat.totient q : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hc := count_pairs U Q hU hQ0 θ q hq1 (T.image PP) (by
      intro p hp
      obtain ⟨h, hh, rfl⟩ := mem_image.mp hp
      exact ⟨h, mem_range.mp (mem_filter.mp hh).1, hPPspec h hh⟩)
    have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
    have e : ∑ p ∈ (T.image PP).filter (fun p => p.1 = q), (1 / (Nat.totient p.1 : ℝ)) ^ 2 =
        ((T.image PP).filter (fun p => p.1 = q)).card * (1 / (Nat.totient q : ℝ)) ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl (fun p hp => ?_)
      rw [(mem_filter.mp hp).2]
    rw [e]
    have hc' : (((T.image PP).filter (fun p => p.1 = q)).card : ℝ) ≤ 2 * Nat.totient q := by
      exact_mod_cast hc
    calc _ ≤ (2 * (Nat.totient q : ℝ)) * (1 / (Nat.totient q : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = 2 / (Nat.totient q : ℝ) := by field_simp
  have hstep2 : ∑ p ∈ T.image PP, (1 / (Nat.totient p.1 : ℝ)) ^ 2 ≤
      2 * (6 * (1 + Real.log U)) := by
    rw [← hdec2]
    calc _ ≤ ∑ q ∈ Icc 1 U, 2 / (Nat.totient q : ℝ) := sum_le_sum hcnt
      _ = 2 * ∑ q ∈ Icc 1 U, 1 / (Nat.totient q : ℝ) := by
          rw [mul_sum]; refine sum_congr rfl (fun q _ => by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_totient_le U (by omega)) (by norm_num)
  have hL4 : 1 ≤ Real.log (4 * X) := by
    have : Real.log 8 ≤ Real.log (4 * X) := Real.log_le_log (by norm_num) (by linarith)
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have hLU : Real.log U ≤ Real.log (4 * X) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [hzero]
  refine hstep1.trans ?_
  have hpos : 0 ≤ 72 * X * Q * U := by positivity
  calc 72 * X * Q * U * ∑ p ∈ T.image PP, (1 / (Nat.totient p.1 : ℝ)) ^ 2
      ≤ 72 * X * Q * U * (2 * (6 * (1 + Real.log U))) := mul_le_mul_of_nonneg_left hstep2 hpos
    _ ≤ 72 * X * Q * U * (2 * (6 * (2 * Real.log (4 * X)))) := by
        apply mul_le_mul_of_nonneg_left _ hpos
        nlinarith
    _ = _ := by ring

lemma sq_sub_le_two {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have := sq_add_le_two x (-y)
  simpa [sub_eq_add_neg] using this

/-- **eq:arc-ii** for the explicit model `Mvec`, with `C₄ = 3504`. -/
theorem step3RestII : Step3RestII := by
  intro b hb
  refine ⟨3504, by norm_num, ?_⟩
  intro X U L θ hX hU hUX hUQ hQ hL
  have hQ0 : 0 < b ^ L := by positivity
  have hU16 : 16 ≤ U := by nlinarith [sq_nonneg b, hb]
  have hcast : ((b : ℝ) ^ L) = ((b ^ L : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast]
  set Q := b ^ L with hQdef
  have hA := sumW_le X hX U Q hUQ hQ0 θ
  have hM := MSum_le X hX U Q hU16 hUX hUQ θ
  have hpt : ∀ h ∈ range Q,
      ‖wv (lmsSet X) (coefA (θ + (h : ℝ) / (Q : ℝ))) U (⌊4 * X⌋₊ + 1 + U) -
          Mvec X U (θ + (h : ℝ) / (Q : ℝ))‖ ^ 2 ≤
        2 * ‖wv (lmsSet X) (coefA (θ + (h : ℝ) / (Q : ℝ))) U (⌊4 * X⌋₊ + 1 + U)‖ ^ 2 +
          2 * ‖Mvec X U (θ + (h : ℝ) / (Q : ℝ))‖ ^ 2 := fun h _ => sq_sub_le_two _ _
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have hLpos : 0 ≤ X * Q * U * Real.log (4 * X) := by
    have : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
    have : (0 : ℝ) ≤ X := by linarith
    positivity
  calc _ ≤ _ := hsum
    _ ≤ 2 * (24 * X * Q * U * Real.log (4 * X)) + 2 * (1728 * X * Q * U * Real.log (4 * X)) := by
        linarith
    _ = 3504 * X * (Q : ℝ) * U * Real.log (4 * X) := by ring

end H4P.SpecD5.LMS.S3

#print axioms H4P.SpecD5.LMS.S3.step3RestII
