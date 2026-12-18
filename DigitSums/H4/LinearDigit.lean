import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.GowersDefs
import DigitSums.H4.GowersCS
import DigitSums.H4.PolyCube
import DigitSums.H4.IntervalFourier
import DigitSums.H4.CarryAutomaton
import DigitSums.H4.FiniteFourierCount
import DigitSums.H4.SbMod

open Finset

namespace H4

lemma ld_sum_reindex (b : ℕ) (L : ℕ) [NeZero L] (A A' : ℕ) (hA' : A' ≤ L) (Q : Polynomial ℝ)
    (γ : ℝ) :
    ∑ v ∈ Ico A A', Spec.e (γ * ((Nat.digits b v).sum : ℝ) + Q.eval (v : ℝ)) =
      ∑ y : ZMod L, (if (A ≤ y.val ∧ y.val < A') then
        Spec.e (Q.eval (y.val : ℝ)) * Spec.e (γ * ((Nat.digits b y.val).sum : ℝ)) else 0) := by
  refine Eq.trans ?_ (sum_zmod_eq_range L (fun j : ℕ => if (A ≤ j ∧ j < A') then
        Spec.e (Q.eval (j : ℝ)) * Spec.e (γ * ((Nat.digits b j).sum : ℝ)) else 0)).symm
  rw [← Finset.sum_filter]
  have hfilt : Ico A A' = (range L).filter (fun j => A ≤ j ∧ j < A') := by
    ext j; simp only [mem_Ico, mem_filter, mem_range]; omega
  rw [hfilt]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [e_add, mul_comm]

lemma ld_main (b : ℕ) (γ : ℝ) (s : ℕ) (hs : 2 ≤ s) (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (A A' : ℕ) (hA' : (s + 1) * A' ≤ L) (Q : Polynomial ℝ) (hQ : Q.natDegree < s) :
    ‖∑ v ∈ Ico A A', Spec.e (γ * ((Nat.digits b v).sum : ℝ) + Q.eval (v : ℝ))‖
      ≤ L * ((3 + Real.log L) *
        gnorm s L (fun y : ZMod L => Spec.e (γ * ((Nat.digits b y.val).sum : ℝ)))) := by
  have hs1 : 1 ≤ s := by omega
  have hA'L : A' ≤ L := le_trans (by nlinarith) hA'
  rw [ld_sum_reindex b L A A' hA'L Q γ]
  set f : ZMod L → ℂ := fun y => Spec.e (γ * ((Nat.digits b y.val).sum : ℝ)) with hf
  have h1 : ‖∑ y : ZMod L, (if (A ≤ y.val ∧ y.val < A') then
        Spec.e (Q.eval (y.val : ℝ)) * f y else 0)‖
      ≤ L * gnorm s L (fun y => if (A ≤ y.val ∧ y.val < A') then
        Spec.e (Q.eval (y.val : ℝ)) * f y else 0) := by
    have h := mean_le_gnorm s L hs1 (fun y => if (A ≤ y.val ∧ y.val < A') then
        Spec.e (Q.eval (y.val : ℝ)) * f y else 0)
    have hL0 : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    calc _ = (L:ℝ) * ‖((L : ℂ))⁻¹ * ∑ y : ZMod L, (if (A ≤ y.val ∧ y.val < A') then
        Spec.e (Q.eval (y.val : ℝ)) * f y else 0)‖ := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]; field_simp
      _ ≤ _ := by gcongr
  have h2 : gnorm s L (fun y => if (A ≤ y.val ∧ y.val < A') then
        Spec.e (Q.eval (y.val : ℝ)) * f y else 0)
      = gnorm s L (fun y => if (A ≤ y.val ∧ y.val < A') then f y else 0) := by
    unfold gnorm
    rw [gcube_poly_twist s L A' hs1 hA' (fun y => A ≤ y.val ∧ y.val < A') (fun y hy => hy.2) Q hQ f]
  obtain ⟨a, ha1, ha2⟩ := interval_fourier L hL A A' hA'L
  have h3 : (fun y : ZMod L => if (A ≤ y.val ∧ y.val < A') then f y else 0)
      = fun y => ∑ ξ ∈ (univ : Finset (ZMod L)), a ξ *
          (Spec.e ((((ξ.val : ℤ)) : ℝ) * (y.val : ℝ) / L) * f y) := by
    funext y
    have : ∑ ξ ∈ (univ : Finset (ZMod L)), a ξ *
          (Spec.e ((((ξ.val : ℤ)) : ℝ) * (y.val : ℝ) / L) * f y)
        = (∑ ξ : ZMod L, a ξ * Spec.e ((ξ.val : ℝ) * (y.val : ℝ) / L)) * f y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun ξ _ => ?_)
      rw [Int.cast_natCast, mul_assoc]
    rw [this, ← ha1 y]
    split_ifs <;> simp
  have h4 : gnorm s L (fun y => if (A ≤ y.val ∧ y.val < A') then f y else 0)
      ≤ (3 + Real.log L) * gnorm s L f := by
    rw [h3]
    refine (gnorm_sum_le s L hs (univ : Finset (ZMod L)) a
      (fun ξ y => Spec.e ((((ξ.val : ℤ)) : ℝ) * (y.val : ℝ) / L) * f y)).trans ?_
    have : ∀ ξ : ZMod L, gnorm s L (fun y => Spec.e ((((ξ.val : ℤ)) : ℝ) * (y.val : ℝ) / L) * f y)
        = gnorm s L f := fun ξ => gnorm_char_mul s L hs (ξ.val : ℤ) f
    simp_rw [this]
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ha2 (GCSAux.gnorm_nonneg' hs1 f)
  calc _ ≤ _ := h1
    _ ≤ _ := by rw [h2]; gcongr

lemma ld_gnorm_bound (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (s : ℕ) (hs : 2 ≤ s) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ l : ℕ, ∀ [NeZero (b ^ l)],
      gnorm s (b ^ l) (fun y : ZMod (b ^ l) => Spec.e (γ * ((Nat.digits b y.val).sum : ℝ)))
        ≤ K * (((b ^ l : ℕ) : ℝ)) ^ (-c) := by
  obtain ⟨c₀, hc₀, C₀, hC₀⟩ := carry_automaton b hb γ hγ s (by omega)
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0:ℝ) < b := by linarith
  set c₁ := min c₀ 1 with hc₁
  have hc₁0 : 0 < c₁ := lt_min hc₀ one_pos
  have hc₁le : c₁ ≤ c₀ := min_le_left _ _
  have he : (0:ℝ) < 1 / 2 ^ s := by positivity
  have h2s : (1:ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  refine ⟨c₁ / 2 ^ s, by positivity, ?_, |C₀| ^ ((1:ℝ)/2^s), by positivity, ?_⟩
  · rw [div_le_one (by positivity)]
    exact le_trans (min_le_right _ _) h2s
  intro l _
  have h1 := hC₀ l
  have h2 : ‖cubeAvg (b ^ l) s (fun v : ZMod (b ^ l) => Spec.e (γ * ((Nat.digits b v.val).sum : ℝ)))‖
      ≤ |C₀| * (b:ℝ) ^ (-(c₁ * l)) := by
    refine h1.trans ?_
    have : (b:ℝ) ^ (-(c₀ * l)) ≤ (b:ℝ) ^ (-(c₁ * l)) :=
      Real.rpow_le_rpow_of_exponent_le hb1 (by
        have : (0:ℝ) ≤ l := Nat.cast_nonneg l
        nlinarith)
    calc C₀ * (b:ℝ) ^ (-(c₀ * l)) ≤ |C₀| * (b:ℝ) ^ (-(c₀ * l)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ _ := by gcongr
  have hcube : gcube s (b ^ l) (fun v : ZMod (b ^ l) => Spec.e (γ * ((Nat.digits b v.val).sum : ℝ)))
      = cubeAvg (b ^ l) s (fun v : ZMod (b ^ l) => Spec.e (γ * ((Nat.digits b v.val).sum : ℝ))) :=
    rfl
  have h3 := le_trans (Complex.re_le_norm _) (hcube ▸ h2)
  have h4 := (gcube_real_nonneg s (b ^ l) (by omega)
    (fun v : ZMod (b ^ l) => Spec.e (γ * ((Nat.digits b v.val).sum : ℝ)))).2
  unfold gnorm
  have e1 : (((b ^ l : ℕ) : ℝ)) ^ (-(c₁ / 2 ^ s)) = (b:ℝ) ^ (-(c₁ * l) * (1 / 2 ^ s)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    congr 1; ring
  rw [e1]
  calc _ ≤ (|C₀| * (b:ℝ) ^ (-(c₁ * l))) ^ ((1:ℝ) / 2 ^ s) := Real.rpow_le_rpow h4 h3 he.le
    _ = _ := by
      rw [Real.mul_rpow (abs_nonneg _) (by positivity), ← Real.rpow_mul hb0.le]

lemma digit_poly_interval_aux (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ C : ℝ, ∀ A A' : ℕ, ∀ Q : Polynomial ℝ, Q.natDegree ≤ D →
      ‖∑ v ∈ Ico A A', Spec.e (γ * ((Nat.digits b v).sum : ℝ) + Q.eval (v : ℝ))‖
        ≤ C * ((A' : ℝ) + 1) ^ (1 - c) := by
  obtain ⟨c₂, hc₂, hc₂1, K, hK, hKb⟩ := ld_gnorm_bound b hb γ hγ (D + 2) (by omega)
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hK2 : (0:ℝ) ≤ (3 + 2 / c₂) * K := by positivity
  refine ⟨c₂ / 2, by positivity, by linarith, (3 + 2 / c₂) * K * ((b:ℝ) * (((D + 2 : ℕ) : ℝ) + 1)), ?_⟩
  intro A A' Q hQ
  set s := D + 2 with hs
  set T := (s + 1) * (A' + 1) with hT
  have hT3 : 3 ≤ T := by nlinarith
  set l := Nat.clog b T with hl
  have hL1 : T ≤ b ^ l := Nat.le_pow_clog (by omega) T
  have hl1 : 1 ≤ l := Nat.clog_pos (by omega) (by omega)
  have hL2 : b ^ l < b * T := by
    have h := Nat.pow_pred_clog_lt_self (b := b) (x := T) (by omega)
    rw [Nat.pred_eq_sub_one] at h
    calc b ^ l = b * b ^ (l - 1) := by rw [← pow_succ']; congr 1; omega
      _ < b * T := Nat.mul_lt_mul_of_pos_left h (by omega)
  haveI : NeZero (b ^ l) := ⟨by positivity⟩
  have hLge2 : 2 ≤ b ^ l := by omega
  have hmain := ld_main b γ s (by omega) (b ^ l) hLge2 A A'
    (le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) hL1) Q (by omega)
  have hg := hKb l
  set L : ℝ := ((b ^ l : ℕ) : ℝ) with hLdef
  have hL1r : (1:ℝ) ≤ L := by rw [hLdef]; exact_mod_cast (by omega : 1 ≤ b ^ l)
  have hLpos : 0 < L := by linarith
  have hLle : L ≤ (b:ℝ) * (T : ℝ) := by
    rw [hLdef]; exact_mod_cast hL2.le
  have hlog : Real.log L ≤ L ^ (c₂ / 2) / (c₂ / 2) := Real.log_le_rpow_div hLpos.le (by positivity)
  have hp1 : (1:ℝ) ≤ L ^ (c₂ / 2) := Real.one_le_rpow hL1r (by positivity)
  have hb' : 3 + Real.log L ≤ (3 + 2 / c₂) * L ^ (c₂ / 2) := by
    have : L ^ (c₂ / 2) / (c₂ / 2) = 2 / c₂ * L ^ (c₂ / 2) := by field_simp
    rw [this] at hlog
    nlinarith [hp1, hlog, show (0:ℝ) ≤ 3 by norm_num]
  have hlogn : 0 ≤ 3 + Real.log L := by
    have := Real.log_nonneg hL1r; linarith
  have hexp : L * L ^ (c₂ / 2) * L ^ (-c₂) = L ^ (1 - c₂ / 2) := by
    have : L ^ (1 - c₂ / 2) = L ^ (1:ℝ) * L ^ (c₂ / 2) * L ^ (-c₂) := by
      rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; congr 1; ring
    rw [this, Real.rpow_one]
  have hc : (0:ℝ) ≤ 1 - c₂ / 2 := by linarith
  have hLe : L ^ (1 - c₂ / 2) ≤ ((b:ℝ) * ((s : ℝ) + 1)) * ((A' : ℝ) + 1) ^ (1 - c₂ / 2) := by
    have h1 : L ^ (1 - c₂ / 2) ≤ ((b:ℝ) * (T : ℝ)) ^ (1 - c₂ / 2) :=
      Real.rpow_le_rpow hLpos.le hLle hc
    have hTc : ((b:ℝ) * (T : ℝ)) = ((b:ℝ) * ((s : ℝ) + 1)) * ((A' : ℝ) + 1) := by
      rw [hT]; push_cast; ring
    rw [hTc, Real.mul_rpow (by positivity) (by positivity)] at h1
    refine h1.trans ?_
    gcongr
    calc ((b:ℝ) * ((s : ℝ) + 1)) ^ (1 - c₂ / 2) ≤ ((b:ℝ) * ((s : ℝ) + 1)) ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by
            have : (1:ℝ) ≤ (s:ℝ) + 1 := by linarith [(Nat.cast_nonneg s : (0:ℝ) ≤ s)]
            nlinarith) (by linarith)
      _ = _ := Real.rpow_one _
  calc _ ≤ _ := hmain
    _ ≤ L * ((3 + Real.log L) * (K * L ^ (-c₂))) := by gcongr
    _ ≤ L * ((3 + 2 / c₂) * L ^ (c₂ / 2) * (K * L ^ (-c₂))) := by gcongr
    _ = (3 + 2 / c₂) * K * L ^ (1 - c₂ / 2) := by rw [← hexp]; ring
    _ ≤ (3 + 2 / c₂) * K * (((b:ℝ) * ((s : ℝ) + 1)) * ((A' : ℝ) + 1) ^ (1 - c₂ / 2)) := by gcongr
    _ = _ := by ring

/-- digit phase with a polynomial twist on any interval of naturals (PR "Linear polynomials",
single case with `P(n) = n`; the cyclic digit norm of INT §8). -/
theorem digit_poly_interval (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ A A' : ℕ, ∀ Q : Polynomial ℝ, Q.natDegree ≤ D →
      ‖∑ v ∈ Ico A A', Spec.e (γ * ((Nat.digits b v).sum : ℝ) + Q.eval (v : ℝ))‖
        ≤ C * ((A' : ℝ) + 1) ^ (1 - c) := by
  obtain ⟨c, hc, -, C, h⟩ := digit_poly_interval_aux b hb γ hγ D
  exact ⟨c, hc, C, h⟩

/-! ### the linear case -/

lemma ld_reindex2 (a₁ : ℕ) (ha : 1 ≤ a₁) (a₀ : ℤ) (a a' : ℕ) (haa : a ≤ a')
    (h0 : 0 ≤ (a₁ : ℤ) * a + a₀) (G : ℕ → ℂ) :
    ∑ n ∈ Ico a a', G ((a₁ * (n : ℤ) + a₀).toNat) =
      ∑ v ∈ Ico ((a₁ : ℤ) * a + a₀).toNat ((a₁ : ℤ) * a' + a₀).toNat,
        (if (v : ℤ) ≡ a₀ [ZMOD (a₁ : ℤ)] then G v else 0) := by
  rw [← Finset.sum_filter]
  have ha1 : (0:ℤ) < a₁ := by exact_mod_cast ha
  have h1 : (a₁ : ℤ) * a ≤ a₁ * a' := mul_le_mul_of_nonneg_left (by exact_mod_cast haa) ha1.le
  have himg : (Ico ((a₁ : ℤ) * a + a₀).toNat ((a₁ : ℤ) * a' + a₀).toNat).filter
      (fun v : ℕ => (v : ℤ) ≡ a₀ [ZMOD (a₁ : ℤ)])
      = (Ico a a').image (fun n : ℕ => ((a₁ : ℤ) * n + a₀).toNat) := by
    ext v
    simp only [mem_filter, mem_Ico, mem_image]
    constructor
    · rintro ⟨⟨hv0, hv1⟩, hcong⟩
      obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.1 hcong.symm)
      have hk0 : (a₁ : ℤ) * a ≤ (a₁ : ℤ) * k := by omega
      have hk1 : (a₁ : ℤ) * k < (a₁ : ℤ) * a' := by omega
      have hka : (a : ℤ) ≤ k := le_of_mul_le_mul_left hk0 ha1
      have hka' : k < (a' : ℤ) := lt_of_mul_lt_mul_left hk1 ha1.le
      refine ⟨k.toNat, ⟨by omega, by omega⟩, ?_⟩
      have hnk : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
      have : (a₁ : ℤ) * ((k.toNat : ℕ) : ℤ) + a₀ = (v : ℤ) := by rw [hnk]; linarith
      rw [this]; simp
    · rintro ⟨n, ⟨hn0, hn1⟩, rfl⟩
      have hm0 : (a₁ : ℤ) * a ≤ (a₁ : ℤ) * n := mul_le_mul_of_nonneg_left (by exact_mod_cast hn0) ha1.le
      have hm1 : (a₁ : ℤ) * n < (a₁ : ℤ) * a' := mul_lt_mul_of_pos_left (by exact_mod_cast hn1) ha1
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hnn : 0 ≤ (a₁ : ℤ) * n + a₀ := by omega
      have : (((a₁ : ℤ) * n + a₀).toNat : ℤ) = (a₁ : ℤ) * n + a₀ := Int.toNat_of_nonneg hnn
      refine (Int.modEq_iff_dvd.2 ⟨n, ?_⟩).symm
      rw [this]; ring
  rw [himg, Finset.sum_image]
  intro n hn n' hn' hnn
  have hn0 : 0 ≤ (a₁ : ℤ) * n + a₀ := by
    have : (a₁ : ℤ) * a ≤ (a₁ : ℤ) * n := mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_Ico.1 hn).1) ha1.le
    omega
  have hn0' : 0 ≤ (a₁ : ℤ) * n' + a₀ := by
    have : (a₁ : ℤ) * a ≤ (a₁ : ℤ) * n' := mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_Ico.1 hn').1) ha1.le
    omega
  simp only at hnn
  have h2 : (a₁ : ℤ) * n = (a₁ : ℤ) * n' := by omega
  exact_mod_cast mul_left_cancel₀ ha1.ne' h2

lemma ld_expand (a₁ : ℕ) (ha : 1 ≤ a₁) (a₀ : ℤ) (V0 V1 : ℕ) (G : ℕ → ℂ) :
    ∑ v ∈ Ico V0 V1, (if (v : ℤ) ≡ a₀ [ZMOD (a₁ : ℤ)] then G v else 0)
      = (1 / (a₁ : ℂ)) * ∑ j ∈ range a₁, ∑ v ∈ Ico V0 V1,
          Spec.e ((j : ℝ) * (((v : ℤ) - a₀ : ℤ) : ℝ) / a₁) * G v := by
  have : ∀ v ∈ Ico V0 V1, (if (v : ℤ) ≡ a₀ [ZMOD (a₁ : ℤ)] then G v else 0)
      = (1 / (a₁ : ℂ)) * ∑ j ∈ range a₁, Spec.e ((j : ℝ) * (((v : ℤ) - a₀ : ℤ) : ℝ) / a₁) * G v := by
    intro v _
    have h := indicator_modEq_eq_sum a₁ ha (v : ℤ) a₀
    calc (if (v : ℤ) ≡ a₀ [ZMOD (a₁ : ℤ)] then G v else 0)
        = (if (v : ℤ) ≡ a₀ [ZMOD (a₁ : ℤ)] then (1 : ℂ) else 0) * G v := by split_ifs <;> simp
      _ = _ := by rw [h, mul_assoc, Finset.sum_mul]
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_comm]

lemma ld_polyQ_deg (a₁ : ℕ) (a₀ : ℤ) (D : ℕ) (R : Polynomial ℝ) (hR : R.natDegree ≤ D) (j : ℕ) :
    (R.comp (Polynomial.C (1 / (a₁ : ℝ)) * (Polynomial.X - Polynomial.C (a₀ : ℝ)))
      + (Polynomial.C ((j : ℝ) / a₁) * Polynomial.X - Polynomial.C ((j : ℝ) * a₀ / a₁))).natDegree
      ≤ D + 1 := by
  have h1 : (Polynomial.C (1 / (a₁ : ℝ)) * (Polynomial.X - Polynomial.C (a₀ : ℝ))).natDegree ≤ 1 := by
    compute_degree
  have h2 : (R.comp (Polynomial.C (1 / (a₁ : ℝ)) * (Polynomial.X - Polynomial.C (a₀ : ℝ)))).natDegree
      ≤ D := by
    refine (Polynomial.natDegree_comp_le).trans ?_
    calc R.natDegree * _ ≤ D * 1 := Nat.mul_le_mul hR h1
      _ = D := mul_one D
  have h3 : (Polynomial.C ((j : ℝ) / a₁) * Polynomial.X
      - Polynomial.C ((j : ℝ) * a₀ / a₁)).natDegree ≤ 1 := by
    compute_degree
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) (by omega))

theorem primes_one_linear (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', ((Spec.Weight.one).f n : ℂ)
            * Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) := by
  have hP := Polynomial.eq_X_add_C_of_natDegree_le_one hd.le
  have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hd]
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℕ, (a₁ : ℤ) = P.coeff 1 :=
    ⟨(P.coeff 1).toNat, Int.toNat_of_nonneg (by omega)⟩
  set a₀ : ℤ := P.coeff 0 with ha₀
  have ha₁pos : 1 ≤ a₁ := by omega
  have hev : ∀ n : ℕ, P.eval (n : ℤ) = (a₁ : ℤ) * n + a₀ := by
    intro n
    have := congrArg (Polynomial.eval (n : ℤ)) hP
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_C] at this
    rw [ha₁]; exact this
  obtain ⟨c, hc, hc1, C₀, hC₀⟩ := digit_poly_interval_aux b hb γ hγ (D + 1)
  set C₁ := max C₀ 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  have ha₁R : (1:ℝ) ≤ a₁ := by exact_mod_cast ha₁pos
  refine ⟨c, hc, C₁ * (2 * a₁ + 1), a₀.natAbs + 1, ?_⟩
  intro N hN a a' haN ha'N R hR
  have hw : ∀ n : ℕ, (((Spec.Weight.one).f n : ℝ) : ℂ) = 1 := by
    intro n; simp [Spec.Weight.f]
  simp only [hw, one_mul]
  have hNR : (0:ℝ) ≤ (N : ℝ) ^ (1 - c) := by positivity
  by_cases haa : a' ≤ a
  · rw [Finset.Ico_eq_empty (by omega)]
    simp only [Finset.sum_empty, norm_zero]
    positivity
  replace haa := not_le.mp haa
  have ha1z : (0:ℤ) < a₁ := by exact_mod_cast ha₁pos
  have haz : (a : ℤ) ≤ (a₁ : ℤ) * a := by nlinarith [(by exact_mod_cast ha₁pos : (1:ℤ) ≤ a₁)]
  have h0 : 0 ≤ (a₁ : ℤ) * a + a₀ := by omega
  set Q₀ : Polynomial ℝ := R.comp (Polynomial.C (1 / (a₁ : ℝ)) *
    (Polynomial.X - Polynomial.C (a₀ : ℝ))) with hQ₀
  set G : ℕ → ℂ := fun v => Spec.e (γ * ((Nat.digits b v).sum : ℝ) + Q₀.eval (v : ℝ)) with hG
  have hsum1 : ∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))
      = ∑ n ∈ Ico a a', G (((a₁ : ℤ) * n + a₀).toNat) := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn0 := (mem_Ico.1 hn).1
    have hm0 : (a₁ : ℤ) * a ≤ (a₁ : ℤ) * n :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hn0) ha1z.le
    have hnn : 0 ≤ (a₁ : ℤ) * n + a₀ := by omega
    have hcast : ((((a₁ : ℤ) * n + a₀).toNat : ℕ) : ℝ) = (a₁ : ℝ) * n + a₀ := by
      have : ((((a₁ : ℤ) * n + a₀).toNat : ℕ) : ℤ) = (a₁ : ℤ) * n + a₀ := Int.toNat_of_nonneg hnn
      have h2 := congrArg (Int.cast (R := ℝ)) this
      push_cast at h2
      exact h2
    simp only [hG, hQ₀, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, hcast, Spec.sb, hev]
    have : 1 / (a₁ : ℝ) * ((a₁ : ℝ) * n + a₀ - a₀) = n := by field_simp; ring
    rw [this]
  rw [hsum1, ld_reindex2 a₁ ha₁pos a₀ a a' haa.le h0 G, ld_expand a₁ ha₁pos a₀ _ _ G]
  set V0 := ((a₁ : ℤ) * a + a₀).toNat
  set V1 := ((a₁ : ℤ) * a' + a₀).toNat
  have hterm : ∀ j ∈ range a₁, ‖∑ v ∈ Ico V0 V1,
      Spec.e ((j : ℝ) * (((v : ℤ) - a₀ : ℤ) : ℝ) / a₁) * G v‖ ≤ C₀ * ((V1 : ℝ) + 1) ^ (1 - c) := by
    intro j _
    have := hC₀ V0 V1 (Q₀ + (Polynomial.C ((j : ℝ) / a₁) * Polynomial.X
      - Polynomial.C ((j : ℝ) * a₀ / a₁))) (ld_polyQ_deg a₁ a₀ D R hR j)
    refine le_trans (le_of_eq ?_) this
    congr 1
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [hG]
    simp only
    rw [← e_add]
    congr 1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub]
    push_cast
    field_simp
    ring
  have hV1 : ((V1 : ℤ)) = (a₁ : ℤ) * a' + a₀ := by
    have : 0 ≤ (a₁ : ℤ) * a' + a₀ := by
      have : (a₁ : ℤ) * a ≤ (a₁ : ℤ) * a' :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast haa.le) ha1z.le
      omega
    exact Int.toNat_of_nonneg this
  have hV1le : (V1 : ℝ) + 1 ≤ ((2 * a₁ + 1 : ℕ) : ℝ) * N := by
    have h1 : (a₁ : ℤ) * a' ≤ (a₁ : ℤ) * (2 * N) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast ha'N) ha1z.le
    have h2 : (V1 : ℤ) + 1 ≤ ((2 * a₁ + 1 : ℕ) : ℤ) * N := by
      have h3 : a₀ + 1 ≤ (N : ℤ) := by omega
      rw [hV1]; push_cast; nlinarith [h1, h3]
    exact_mod_cast h2
  have hx0 : (0:ℝ) ≤ (V1 : ℝ) + 1 := by positivity
  have hce : 0 ≤ 1 - c := by linarith
  have hM : (1:ℝ) ≤ ((2 * a₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * a₁ + 1)
  calc _ ≤ ‖(1 / (a₁ : ℂ))‖ * ‖∑ j ∈ range a₁, ∑ v ∈ Ico V0 V1,
          Spec.e ((j : ℝ) * (((v : ℤ) - a₀ : ℤ) : ℝ) / a₁) * G v‖ := norm_mul_le _ _ |>.trans_eq' rfl
    _ ≤ ‖(1 / (a₁ : ℂ))‖ * (a₁ * (C₀ * ((V1 : ℝ) + 1) ^ (1 - c))) := by
        gcongr
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum hterm).trans ?_
        simp
    _ = C₀ * ((V1 : ℝ) + 1) ^ (1 - c) := by
        rw [norm_div, norm_one, Complex.norm_natCast]
        field_simp
    _ ≤ C₁ * ((V1 : ℝ) + 1) ^ (1 - c) := by gcongr; exact le_max_left _ _
    _ ≤ C₁ * ((((2 * a₁ + 1 : ℕ) : ℝ) * N) ^ (1 - c)) := by
        gcongr
    _ = C₁ * ((((2 * a₁ + 1 : ℕ) : ℝ)) ^ (1 - c) * (N : ℝ) ^ (1 - c)) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ C₁ * (((2 * a₁ + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - c)) := by
        gcongr
        calc (((2 * a₁ + 1 : ℕ) : ℝ)) ^ (1 - c) ≤ (((2 * a₁ + 1 : ℕ) : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hM (by linarith)
          _ = _ := Real.rpow_one _
    _ = _ := by push_cast; ring

end H4
