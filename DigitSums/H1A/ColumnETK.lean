import Mathlib
import DigitSums.H1A.ColumnFourier
import DigitSums.H1A.ColumnArith

/-!
# A discrete Erdős–Turán inequality for binned block words (`ColumnETK`)
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators ComplexConjugate

noncomputable section

/-- Orthogonality on `ℤ/Q` for integer frequencies `|d| < Q`. -/
lemma eC_orth_int {Q : ℕ} (hQ : 0 < Q) (d : ℤ) (hd : |d| < Q) :
    ∑ k ∈ range Q, eC ((d : ℝ) * k / Q) = if d = 0 then (Q : ℂ) else 0 := by
  rcases le_or_gt 0 d with h0 | h0
  · obtain ⟨h, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hh : h < Q := by rw [abs_of_nonneg h0] at hd; exact_mod_cast hd
    have := eC_orthogonality_nat hQ h hh
    simp only [Int.cast_natCast, Nat.cast_eq_zero]
    rw [← this]
    refine sum_congr rfl fun k _ => ?_
    congr 1; ring
  · obtain ⟨h, hh'⟩ := Int.exists_eq_neg_ofNat h0.le
    subst hh'
    have hh : h < Q := by
      rw [abs_of_neg h0] at hd; simpa using hd
    have := eC_orthogonality_nat hQ h hh
    have hne : -(h : ℤ) ≠ 0 := h0.ne
    rw [if_neg hne]
    have hh0 : h ≠ 0 := by intro e; apply hne; simp [e]
    rw [if_neg hh0] at this
    have e2 : ∑ k ∈ range Q, eC ((((-(h : ℤ)) : ℤ) : ℝ) * k / Q) =
        conj (∑ k ∈ range Q, eC (((k : ℝ) * (h : ℝ)) / (Q : ℝ))) := by
      rw [map_sum]; refine sum_congr rfl fun k _ => ?_
      rw [← eC_neg]; congr 1; push_cast; ring
    rw [e2, this, map_zero]

/-- `‖∑_{r<H} e(rθ)‖² = ∑_{r,r'} e((r-r')θ)`. -/
lemma sq_norm_sum_eC (H : ℕ) (θ : ℝ) :
    ((‖∑ r ∈ range H, eC ((r : ℝ) * θ)‖ : ℝ) : ℂ) ^ 2 =
      ∑ r ∈ range H, ∑ r' ∈ range H, eC (((r : ℝ) - r') * θ) := by
  rw [← Complex.mul_conj', map_sum, sum_mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
  rw [← eC_neg, ← eC_add]; congr 1; ring

/-- The Fejér weight of order `H` on `ℤ/Q`. -/
def fejer (H Q k : ℕ) : ℝ := ‖∑ r ∈ range H, eC ((r : ℝ) * ((k : ℝ) / Q))‖ ^ 2 / ((H : ℝ) * Q)

lemma fejer_nonneg (H Q k : ℕ) : 0 ≤ fejer H Q k := by unfold fejer; positivity

lemma fejer_C (H Q k : ℕ) : (fejer H Q k : ℂ) =
    (∑ r ∈ range H, ∑ r' ∈ range H, eC (((r : ℤ) - r' : ℤ) * (k : ℝ) / Q)) / ((H : ℂ) * Q) := by
  unfold fejer
  rw [Complex.ofReal_div, Complex.ofReal_pow, sq_norm_sum_eC]
  push_cast
  refine congrArg (· / ((H : ℂ) * Q)) (sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_)
  congr 1; ring

/-- Sum of Fejér weights against a frequency-`f` character. -/
lemma sum_fejer_eC {H Q : ℕ} (hQ : 0 < Q) (f : ℤ) (hf : ∀ r r' : ℕ, r < H → r' < H →
      |(r : ℤ) - r' + f| < Q) :
    ∑ k ∈ range Q, (fejer H Q k : ℂ) * eC ((f : ℝ) * k / Q) =
      (Q : ℂ) * (∑ r ∈ range H, ∑ r' ∈ range H, if (r : ℤ) - r' + f = 0 then (1 : ℂ) else 0) /
        ((H : ℂ) * Q) := by
  simp_rw [fejer_C, div_mul_eq_mul_div, sum_mul]
  rw [← sum_div]
  congr 1
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun r' hr' => ?_
  have e : ∀ k ∈ range Q, eC ((((r : ℤ) - r' : ℤ) : ℝ) * (k : ℝ) / Q) * eC ((f : ℝ) * k / Q) =
      eC ((((r : ℤ) - r' + f : ℤ) : ℝ) * k / Q) := by
    intro k _; rw [← eC_add]; congr 1; push_cast; ring
  rw [sum_congr rfl e, eC_orth_int hQ _ (hf r r' (mem_range.1 hr) (mem_range.1 hr'))]
  split_ifs <;> simp

lemma sum_fejer {H Q : ℕ} (hH : 0 < H) (hHQ : H ≤ Q) : ∑ k ∈ range Q, fejer H Q k = 1 := by
  have hQ : 0 < Q := lt_of_lt_of_le hH hHQ
  have h := sum_fejer_eC (H := H) hQ 0 (fun r r' hr hr' => by
    rw [add_zero, abs_lt]; constructor <;> omega)
  simp only [Int.cast_zero, zero_mul, zero_div, eC_zero, mul_one, add_zero] at h
  have hc : ∑ r ∈ range H, ∑ r' ∈ range H, (if (r : ℤ) - r' = 0 then (1 : ℂ) else 0) = H := by
    have : ∀ r ∈ range H, ∑ r' ∈ range H, (if (r : ℤ) - r' = 0 then (1 : ℂ) else 0) = 1 := by
      intro r hr
      rw [sum_eq_single r]
      · simp
      · intro b _ hb; rw [if_neg]; omega
      · intro h; exact absurd hr h
    rw [sum_congr rfl this]; simp
  rw [hc] at h
  have hH0 : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [show (Q : ℂ) * H / (H * Q) = 1 by field_simp] at h
  exact_mod_cast h

lemma sum_fejer_eC_one {H Q : ℕ} (hH : 0 < H) (hHQ : H < Q) :
    ∑ k ∈ range Q, (fejer H Q k : ℂ) * eC ((1 : ℝ) * k / Q) = ((H : ℂ) - 1) / H := by
  have hQ : 0 < Q := by omega
  have h := sum_fejer_eC (H := H) hQ 1 (fun r r' hr hr' => by
    rw [abs_lt]; constructor <;> omega)
  simp only [Int.cast_one] at h
  rw [h]
  have hc : ∑ r ∈ range H, ∑ r' ∈ range H, (if (r : ℤ) - r' + 1 = 0 then (1 : ℂ) else 0) =
      ((H - 1 : ℕ) : ℂ) := by
    have : ∀ r ∈ range H, ∑ r' ∈ range H, (if (r : ℤ) - r' + 1 = 0 then (1 : ℂ) else 0) =
        if r + 1 < H then 1 else 0 := by
      intro r _
      split_ifs with h1
      · rw [sum_eq_single (r + 1)]
        · simp
        · intro b _ hb; rw [if_neg]; omega
        · intro h; exact absurd (mem_range.2 h1) h
      · refine sum_eq_zero fun b hb => ?_
        rw [if_neg]; have := mem_range.1 hb; omega
    rw [sum_congr rfl this, sum_boole]
    congr 1
    have : (range H).filter (fun r => r + 1 < H) = range (H - 1) := by
      ext r; simp only [mem_filter, mem_range]; omega
    rw [this, card_range]
  rw [hc]
  have hH0 : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  rw [Nat.cast_sub (by omega)]
  field_simp
  push_cast; ring

/-- `1 - Re e(θ) ≥ 8 ‖θ‖²`. -/
lemma one_sub_re_eC_ge (θ : ℝ) : 8 * distInt θ ^ 2 ≤ 1 - (eC θ).re := by
  have h1 := norm_one_sub_eC_ge θ
  have h2 : ‖(1 : ℂ) - eC θ‖ ^ 2 = 2 - 2 * (eC θ).re := by
    rw [Complex.sq_norm, Complex.normSq_sub]
    have : Complex.normSq (eC θ) = 1 := by
      rw [← Complex.sq_norm, eC_norm]; norm_num
    rw [this]; simp; norm_num
  have h0 : 0 ≤ 4 * distInt θ := by have := distInt_nonneg θ; linarith
  nlinarith [pow_le_pow_left₀ h0 h1 2]

/-- The far part of the Fejér kernel: `∑_{ρ<k<Q-ρ} fejer ≤ Q²/(8Hρ²)`. -/
lemma fejer_tail {H Q ρ : ℕ} (hH : 0 < H) (hHQ : H < Q) (hρ : 0 < ρ) :
    ∑ k ∈ (range Q).filter (fun k => ρ < k ∧ k + ρ < Q), fejer H Q k ≤
      (Q : ℝ) ^ 2 / (8 * H * (ρ : ℝ) ^ 2) := by
  have hQ : 0 < Q := by omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hρr : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  -- second moment identity
  have hmom : ∑ k ∈ range Q, fejer H Q k * (1 - (eC ((1 : ℝ) * k / Q)).re) = 1 / H := by
    have h := congrArg Complex.re (sum_fejer_eC_one hH hHQ)
    rw [Complex.re_sum] at h
    have e1 : ∀ k ∈ range Q, ((fejer H Q k : ℂ) * eC ((1 : ℝ) * k / Q)).re =
        fejer H Q k * (eC ((1 : ℝ) * k / Q)).re := by
      intro k _; rw [Complex.re_ofReal_mul]
    rw [sum_congr rfl e1] at h
    have e2 : (((H : ℂ) - 1) / H).re = 1 - 1 / H := by
      rw [show ((H : ℂ) - 1) / H = ((1 - 1 / (H : ℝ) : ℝ) : ℂ) by
        push_cast; rw [sub_div, div_self (by exact_mod_cast hH.ne')]]
      exact Complex.ofReal_re _
    rw [e2] at h
    simp_rw [mul_sub, mul_one, sum_sub_distrib, sum_fejer hH hHQ.le, h]; ring
  have hfar : ∀ k ∈ (range Q).filter (fun k => ρ < k ∧ k + ρ < Q),
      fejer H Q k ≤ fejer H Q k * (1 - (eC ((1 : ℝ) * k / Q)).re) * ((Q : ℝ) ^ 2 / (8 * ρ ^ 2)) := by
    intro k hk
    obtain ⟨hkQ, hk1, hk2⟩ := by simpa only [mem_filter, mem_range] using hk
    have hk1r : (ρ : ℝ) < k := by exact_mod_cast hk1
    have hk2r : (k : ℝ) + ρ < Q := by exact_mod_cast hk2
    have hθ0 : 0 ≤ (k : ℝ) / Q := by positivity
    have hθ1 : (k : ℝ) / Q ≤ 1 := by rw [div_le_one hQr]; linarith
    have hd : (ρ : ℝ) / Q ≤ distInt ((k : ℝ) / Q) := by
      rw [distInt_eq_min hθ0 hθ1]
      apply le_min
      · exact div_le_div_of_nonneg_right hk1r.le hQr.le
      · rw [le_sub_iff_add_le, ← add_div, div_le_one hQr]; linarith
    have hge := one_sub_re_eC_ge ((k : ℝ) / Q)
    rw [show (1 : ℝ) * k / Q = (k : ℝ) / Q by ring]
    have hdd : 8 * ((ρ : ℝ) / Q) ^ 2 ≤ 1 - (eC ((k : ℝ) / Q)).re := by
      have := pow_le_pow_left₀ (by positivity) hd 2
      linarith
    have hf := fejer_nonneg H Q k
    have : 1 ≤ (1 - (eC ((k : ℝ) / Q)).re) * ((Q : ℝ) ^ 2 / (8 * ρ ^ 2)) := by
      calc (1 : ℝ) = 8 * ((ρ : ℝ) / Q) ^ 2 * ((Q : ℝ) ^ 2 / (8 * ρ ^ 2)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hdd (by positivity)
    calc fejer H Q k = fejer H Q k * 1 := (mul_one _).symm
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this hf
  calc _ ≤ ∑ k ∈ (range Q).filter (fun k => ρ < k ∧ k + ρ < Q),
        fejer H Q k * (1 - (eC ((1 : ℝ) * k / Q)).re) * ((Q : ℝ) ^ 2 / (8 * ρ ^ 2)) :=
        sum_le_sum hfar
    _ ≤ ∑ k ∈ range Q, fejer H Q k * (1 - (eC ((1 : ℝ) * k / Q)).re) * ((Q : ℝ) ^ 2 / (8 * ρ ^ 2)) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro k _ _
        have : 0 ≤ 1 - (eC ((1 : ℝ) * k / Q)).re := by
          have := one_sub_re_eC_ge ((1 : ℝ) * k / Q); nlinarith [distInt_nonneg ((1 : ℝ) * k / Q)]
        have := fejer_nonneg H Q k
        positivity
    _ = (Q : ℝ) ^ 2 / (8 * H * (ρ : ℝ) ^ 2) := by
        rw [← sum_mul, hmom]; field_simp

/-! ## Bins and their Fejér smoothing -/

/-- Bin index of `x` on `ℤ/Q` at bin width `P`: `(x mod Q) / P`. -/
def binOf (Q P x : ℕ) : ℕ := x % Q / P

lemma binOf_lt {Q P R : ℕ} (hQ : Q = P * R) (hP : 0 < P) (hR : 0 < R) (x : ℕ) :
    binOf Q P x < R := by
  unfold binOf
  rw [Nat.div_lt_iff_lt_mul hP]
  have h : x % Q < Q := Nat.mod_lt _ (by rw [hQ]; positivity)
  calc x % Q < Q := h
    _ = R * P := by rw [hQ, mul_comm]

lemma binOf_decomp {Q P R : ℕ} (hQ : Q = P * R) (hP : 0 < P) (a b c : ℕ) (hb : b < R) (hc : c < P) :
    binOf Q P (Q * a + (P * b + c)) = b := by
  unfold binOf
  have hlt : P * b + c < Q := by
    rw [hQ]
    calc P * b + c < P * b + P := by omega
      _ = P * (b + 1) := by ring
      _ ≤ P * R := Nat.mul_le_mul_left _ hb
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, Nat.mul_add_div hP, Nat.div_eq_of_lt hc, add_zero]

lemma decomp_x {Q P R : ℕ} (hQ : Q = P * R) (hP : 0 < P) (hR : 0 < R) (x : ℕ) :
    x = Q * (x / Q) + (P * binOf Q P x + x % P) ∧ binOf Q P x < R ∧ x % P < P := by
  refine ⟨?_, binOf_lt hQ hP hR x, Nat.mod_lt _ hP⟩
  unfold binOf
  have h1 : (x % Q) % P = x % P := Nat.mod_mod_of_dvd x ⟨R, hQ⟩
  have h2 := Nat.div_add_mod (x % Q) P
  have h3 := Nat.div_add_mod x Q
  rw [h1] at h2
  omega

/-- `x` is within `ρ` of a bin boundary. -/
def nearB (P ρ x : ℕ) : Prop := x % P < ρ ∨ P ≤ x % P + ρ

instance (P ρ x : ℕ) : Decidable (nearB P ρ x) := by unfold nearB; infer_instance

/-- A shift by `k ∈ [0,ρ] ∪ [Q-ρ,Q)` keeps the bin of a point away from the boundaries. -/
lemma binOf_add_stable {Q P R ρ x k : ℕ} (hQ : Q = P * R) (hP : 0 < P) (hR : 0 < R)
    (hk : k < Q) (hfar : ¬(ρ < k ∧ k + ρ < Q)) (hnear : ¬nearB P ρ x) :
    binOf Q P (x + k) = binOf Q P x := by
  obtain ⟨hx, hb, hc⟩ := decomp_x hQ hP hR x
  unfold nearB at hnear
  push Not at hnear hfar
  set b := binOf Q P x
  set c := x % P
  set a := x / Q
  by_cases hkρ : k ≤ ρ
  · have e : x + k = Q * a + (P * b + (c + k)) := by omega
    rw [e]; exact binOf_decomp hQ hP a b (c + k) hb (by omega)
  · have hk2 := hfar (by omega)
    have e : x + k = Q * (a + 1) + (P * b + (c - (Q - k))) := by
      have : Q * (a + 1) = Q * a + Q := by ring
      omega
    rw [e]; exact binOf_decomp hQ hP (a + 1) b _ hb (by omega)

/-- Fejér smoothing of the bin-`c` indicator, evaluated at `x`. -/
def smooth (H Q P c x : ℕ) : ℝ :=
  ∑ k ∈ range Q, fejer H Q k * (if binOf Q P (x + k) = c then 1 else 0)

lemma smooth_nonneg (H Q P c x : ℕ) : 0 ≤ smooth H Q P c x :=
  sum_nonneg fun k _ => mul_nonneg (fejer_nonneg _ _ _) (by split_ifs <;> norm_num)

lemma sum_smooth {H Q P R : ℕ} (hQ : Q = P * R) (hP : 0 < P) (hR : 0 < R) (hH : 0 < H)
    (hHQ : H ≤ Q) (x : ℕ) : ∑ c ∈ range R, smooth H Q P c x = 1 := by
  unfold smooth
  rw [sum_comm]
  calc _ = ∑ k ∈ range Q, fejer H Q k := sum_congr rfl fun k _ => by
        rw [← mul_sum, sum_ite_eq, if_pos (mem_range.2 (binOf_lt hQ hP hR _)), mul_one]
    _ = 1 := sum_fejer hH hHQ

lemma smooth_le_one {H Q P R : ℕ} (hQ : Q = P * R) (hP : 0 < P) (hR : 0 < R) (hH : 0 < H)
    (hHQ : H ≤ Q) (c x : ℕ) (hc : c < R) : smooth H Q P c x ≤ 1 := by
  rw [← sum_smooth hQ hP hR hH hHQ x]
  exact single_le_sum (fun c _ => smooth_nonneg H Q P c x) (mem_range.2 hc)

/-- Mass lost by smoothing at the true bin: far kernel tail plus boundary proximity. -/
lemma one_sub_smooth_le {H Q P R ρ : ℕ} (hQ : Q = P * R) (hP : 0 < P) (hR : 0 < R) (hH : 0 < H)
    (hHQ : H ≤ Q) (x : ℕ) :
    1 - smooth H Q P (binOf Q P x) x ≤
      ∑ k ∈ (range Q).filter (fun k => ρ < k ∧ k + ρ < Q), fejer H Q k +
        (if nearB P ρ x then 1 else 0) := by
  have hsum := sum_fejer hH hHQ
  have e : 1 - smooth H Q P (binOf Q P x) x =
      ∑ k ∈ range Q, fejer H Q k * (1 - if binOf Q P (x + k) = binOf Q P x then 1 else 0) := by
    unfold smooth; simp_rw [mul_sub, mul_one, sum_sub_distrib, hsum]
  rw [e]
  have hpt : ∀ k ∈ range Q, fejer H Q k * (1 - if binOf Q P (x + k) = binOf Q P x then 1 else 0) ≤
      fejer H Q k * (if ρ < k ∧ k + ρ < Q then 1 else 0) +
        fejer H Q k * (if nearB P ρ x then 1 else 0) := by
    intro k hk
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (fejer_nonneg _ _ _)
    by_cases heq : binOf Q P (x + k) = binOf Q P x
    · rw [if_pos heq, sub_self]; positivity
    · rw [if_neg heq]
      by_cases h1 : ρ < k ∧ k + ρ < Q
      · rw [if_pos h1]; split_ifs <;> norm_num
      · have h2 : nearB P ρ x := by
          by_contra h2; exact heq (binOf_add_stable hQ hP hR (mem_range.1 hk) h1 h2)
        rw [if_neg h1, if_pos h2]; norm_num
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, ← sum_mul, hsum, one_mul, sum_filter]
  simp_rw [mul_ite, mul_one, mul_zero]
  rfl

/-- `S_c(d) = ∑_{z<Q, z/P = c} e(dz/Q)`. -/
def binSum (Q P c : ℕ) (d : ℤ) : ℂ :=
  ∑ z ∈ range Q, (if z / P = c then (1 : ℂ) else 0) * eC ((d : ℝ) * z / Q)

lemma shift_sum {Q : ℕ} (hQ : 0 < Q) (P c x : ℕ) (d : ℤ) :
    ∑ k ∈ range Q, eC ((d : ℝ) * k / Q) * (if binOf Q P (x + k) = c then (1 : ℂ) else 0) =
      eC (-((d : ℝ) * x / Q)) * binSum Q P c d := by
  unfold binSum
  rw [mul_sum]
  have hsh := sum_range_add_mod Q x (fun z => eC (-((d : ℝ) * x / Q)) *
    ((if z / P = c then (1 : ℂ) else 0) * eC ((d : ℝ) * z / Q)))
  rw [← hsh]
  refine sum_congr rfl fun k _ => ?_
  unfold binOf
  rw [add_comm k x]
  have hdiv := Nat.div_add_mod (x + k) Q
  generalize (x + k) / Q = qq at hdiv
  generalize (x + k) % Q = rr at hdiv ⊢
  have e : ((d : ℝ) * k / Q) = (-((d : ℝ) * x / Q) + (d : ℝ) * (rr : ℝ) / Q) +
      (((d * (qq : ℤ) : ℤ)) : ℝ) := by
    have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
    have : ((x + k : ℕ) : ℝ) = (Q : ℝ) * (qq : ℝ) + (rr : ℝ) := by
      exact_mod_cast hdiv.symm
    push_cast at this ⊢
    field_simp
    linear_combination (d : ℝ) * this
  rw [e, eC_add, eC_int, mul_one, eC_add]
  ring

lemma ofReal_ite_one (p : Prop) [Decidable p] :
    (((if p then (1 : ℝ) else 0 : ℝ)) : ℂ) = if p then (1 : ℂ) else 0 := by
  split_ifs <;> simp

lemma smooth_expand {H Q : ℕ} (hQ : 0 < Q) (P c x : ℕ) :
    (smooth H Q P c x : ℂ) = ∑ r ∈ range H, ∑ r' ∈ range H,
      binSum Q P c ((r : ℤ) - r') / ((H : ℂ) * Q) * eC (-((((r : ℤ) - r' : ℤ) : ℝ) * x / Q)) := by
  unfold smooth
  push_cast
  simp_rw [ofReal_ite_one, fejer_C, div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  rw [sum_div]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun r' _ => ?_
  rw [shift_sum hQ P c x]
  push_cast; ring

lemma sum_norm_binSum_le {Q P R : ℕ} (d : ℤ) :
    ∑ c ∈ range R, ‖binSum Q P c d‖ ≤ Q := by
  unfold binSum
  calc ∑ c ∈ range R, ‖∑ z ∈ range Q, (if z / P = c then (1 : ℂ) else 0) * eC ((d : ℝ) * z / Q)‖
      ≤ ∑ c ∈ range R, ∑ z ∈ range Q, (if z / P = c then (1 : ℝ) else 0) := by
        refine sum_le_sum fun c _ => (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
        rw [norm_mul, eC_norm, mul_one]; split_ifs <;> simp
    _ = ∑ z ∈ range Q, ∑ c ∈ range R, (if z / P = c then (1 : ℝ) else 0) := sum_comm
    _ ≤ ∑ _z ∈ range Q, (1 : ℝ) := by
        refine sum_le_sum fun z _ => ?_
        rw [sum_ite_eq]; split_ifs <;> norm_num
    _ = Q := by simp

lemma binSum_zero {Q P R : ℕ} (hQ : Q = P * R) (hP : 0 < P) {c : ℕ} (hc : c < R) :
    binSum Q P c 0 = P := by
  unfold binSum
  simp only [Int.cast_zero, zero_mul, zero_div, eC_zero, mul_one]
  rw [sum_boole]
  have : (range Q).filter (fun z => z / P = c) = Ico (c * P) (c * P + P) := by
    ext z
    simp only [mem_filter, mem_range, mem_Ico]
    have h1 := (Nat.le_div_iff_mul_le hP (x := c) (y := z))
    have h2 := (Nat.div_lt_iff_lt_mul hP (x := z) (y := c + 1))
    have h3 : c * P + P ≤ Q := by
      rw [hQ]; nlinarith
    constructor
    · rintro ⟨_, hz⟩; constructor
      · exact h1.1 hz.ge
      · have := h2.1 (by omega); nlinarith
    · rintro ⟨ha, hb⟩
      refine ⟨by omega, ?_⟩
      have := h1.2 ha
      have := h2.2 (by nlinarith)
      omega
  rw [this, Nat.card_Ico]; simp

/-! ## Boundary proximity, by a Fejér majorant -/

lemma re_eC (y : ℝ) : (eC y).re = Real.cos (2 * Real.pi * y) := by
  unfold eC
  rw [show 2 * Real.pi * Complex.I * (y : ℂ) = ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _

/-- Near a bin boundary, the Dirichlet kernel of order `H'` is at least `H'/2`. -/
lemma near_dirichlet_ge {P ρ H' z : ℕ} (hP : 0 < P) (hρ7 : 7 * H' * ρ ≤ P)
    (hz : nearB P ρ z) :
    (H' : ℝ) / 2 ≤ ‖∑ r ∈ range H', eC ((r : ℝ) * ((z : ℝ) / P))‖ := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  -- the offset δ with `e(r z/P) = e(r δ)` and `|δ| ≤ ρ/P`
  obtain ⟨δ, hδ, hshift⟩ : ∃ δ : ℝ, |δ| ≤ (ρ : ℝ) / P ∧
      ∀ r : ℕ, eC ((r : ℝ) * ((z : ℝ) / P)) = eC ((r : ℝ) * δ) := by
    have hzd := Nat.div_add_mod z P
    have hzr : (z : ℝ) = (P : ℝ) * ((z / P : ℕ) : ℝ) + ((z % P : ℕ) : ℝ) := by exact_mod_cast hzd.symm
    generalize z / P = qz at hzr
    unfold nearB at hz
    rcases hz with h1 | h1
    · refine ⟨((z % P : ℕ) : ℝ) / P, ?_, fun r => ?_⟩
      · rw [abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (by exact_mod_cast h1.le) hPr.le
      · have : (r : ℝ) * ((z : ℝ) / P) = (r : ℝ) * (((z % P : ℕ) : ℝ) / P) +
            (((r * qz : ℕ) : ℤ) : ℝ) := by
          rw [hzr]; push_cast; field_simp; ring
        rw [this, eC_add, eC_int, mul_one]
    · refine ⟨((z % P : ℕ) : ℝ) / P - 1, ?_, fun r => ?_⟩
      · have hlt : ((z % P : ℕ) : ℝ) < P := by exact_mod_cast Nat.mod_lt z hP
        have hge : (P : ℝ) ≤ ((z % P : ℕ) : ℝ) + ρ := by exact_mod_cast h1
        rw [abs_of_nonpos (by rw [sub_nonpos, div_le_one hPr]; exact hlt.le)]
        rw [neg_sub, le_div_iff₀ hPr, sub_mul, one_mul, div_mul_cancel₀ _ hPr.ne']
        linarith
      · have : (r : ℝ) * ((z : ℝ) / P) = (r : ℝ) * (((z % P : ℕ) : ℝ) / P - 1) +
            (((r * (qz + 1) : ℕ) : ℤ) : ℝ) := by
          rw [hzr]; push_cast; field_simp; ring
        rw [this, eC_add, eC_int, mul_one]
  have hre : ∀ r ∈ range H', (1 : ℝ) / 2 ≤ (eC ((r : ℝ) * δ)).re := by
    intro r hr
    have hrH : (r : ℝ) + 1 ≤ H' := by exact_mod_cast mem_range.1 hr
    rw [re_eC]
    have hsmall : |2 * Real.pi * ((r : ℝ) * δ)| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos,
        abs_of_nonneg (Nat.cast_nonneg r)]
      have h7 : 7 * (H' : ℝ) * ρ ≤ P := by exact_mod_cast hρ7
      have hrδ : (r : ℝ) * |δ| ≤ (H' : ℝ) * ((ρ : ℝ) / P) :=
        mul_le_mul (by linarith) hδ (abs_nonneg _) (Nat.cast_nonneg _)
      have hHρ : (H' : ℝ) * ((ρ : ℝ) / P) ≤ 1 / 7 := by
        rw [← mul_div_assoc, div_le_iff₀ hPr]; linarith
      have h17 : (r : ℝ) * |δ| ≤ 1 / 7 := hrδ.trans hHρ
      have := mul_le_mul_of_nonneg_left h17 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      have := Real.pi_lt_d2
      linarith
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * ((r : ℝ) * δ))
    have hsq : (2 * Real.pi * ((r : ℝ) * δ)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (2 * Real.pi * ((r : ℝ) * δ))]
    linarith
  calc (H' : ℝ) / 2 = ∑ _r ∈ range H', (1 : ℝ) / 2 := by simp; ring
    _ ≤ ∑ r ∈ range H', (eC ((r : ℝ) * δ)).re := sum_le_sum hre
    _ = (∑ r ∈ range H', eC ((r : ℝ) * ((z : ℝ) / P))).re := by
        rw [Complex.re_sum]; exact sum_congr rfl fun r _ => by rw [hshift]
    _ ≤ _ := Complex.re_le_norm _

/-- **Boundary proximity bound**: the fraction of points within `ρ` of a bin boundary is at most
`4/H' + 4ε` when all nonzero frequencies `|e| < H'` of `z/P` have averages at most `ε`. -/
lemma near_avg_le {P ρ H' : ℕ} (hP : 0 < P) (hH' : 0 < H') (hρ7 : 7 * H' * ρ ≤ P)
    (T : Finset ℕ) (hT : T.Nonempty) (z : ℕ → ℕ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ e : ℤ, e ≠ 0 → |e| < H' →
      ‖(∑ t ∈ T, eC ((e : ℝ) * z t / P)) / T.card‖ ≤ ε) :
    (∑ t ∈ T, (if nearB P ρ (z t) then (1 : ℝ) else 0)) / T.card ≤ 4 / H' + 4 * ε := by
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hH'r : (0 : ℝ) < H' := by exact_mod_cast hH'
  -- pointwise majorant
  have hpt : ∀ t ∈ T, (if nearB P ρ (z t) then (1 : ℝ) else 0) ≤
      4 / (H' : ℝ) ^ 2 * (∑ r ∈ range H', ∑ r' ∈ range H',
        eC ((((r : ℤ) - r' : ℤ) : ℝ) * z t / P)).re := by
    intro t _
    have hsq := sq_norm_sum_eC H' ((z t : ℝ) / P)
    have hre : (∑ r ∈ range H', ∑ r' ∈ range H', eC ((((r : ℤ) - r' : ℤ) : ℝ) * z t / P)).re =
        ‖∑ r ∈ range H', eC ((r : ℝ) * ((z t : ℝ) / P))‖ ^ 2 := by
      have : ∑ r ∈ range H', ∑ r' ∈ range H', eC ((((r : ℤ) - r' : ℤ) : ℝ) * z t / P) =
          ∑ r ∈ range H', ∑ r' ∈ range H', eC (((r : ℝ) - r') * ((z t : ℝ) / P)) := by
        refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
        congr 1; push_cast; ring
      rw [this, ← hsq]; norm_cast
    rw [hre]
    split_ifs with hn
    · have := near_dirichlet_ge hP hρ7 hn
      have h2 : ((H' : ℝ) / 2) ^ 2 ≤ ‖∑ r ∈ range H', eC ((r : ℝ) * ((z t : ℝ) / P))‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) this 2
      calc (1 : ℝ) = 4 / (H' : ℝ) ^ 2 * ((H' : ℝ) / 2) ^ 2 := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
            have := pow_le_pow_left₀ (by positivity) (near_dirichlet_ge hP hρ7 hn) 2
            linarith) (by positivity)
    · positivity
  have hsum : (∑ t ∈ T, (∑ r ∈ range H', ∑ r' ∈ range H',
      eC ((((r : ℤ) - r' : ℤ) : ℝ) * z t / P)).re) / T.card ≤ H' + (H' : ℝ) ^ 2 * ε := by
    have e1 : (∑ t ∈ T, (∑ r ∈ range H', ∑ r' ∈ range H',
        eC ((((r : ℤ) - r' : ℤ) : ℝ) * z t / P)).re) / T.card =
        ∑ r ∈ range H', ∑ r' ∈ range H',
          ((∑ t ∈ T, eC ((((r : ℤ) - r' : ℤ) : ℝ) * z t / P)) / (T.card : ℂ)).re := by
      simp only [Complex.div_natCast_re, Complex.re_sum]
      rw [sum_div]; simp_rw [sum_div]
      rw [sum_comm]; exact sum_congr rfl fun r _ => sum_comm
    rw [e1]
    have hterm : ∀ r ∈ range H', ∀ r' ∈ range H',
        ((∑ t ∈ T, eC ((((r : ℤ) - r' : ℤ) : ℝ) * z t / P)) / (T.card : ℂ)).re ≤
          (if r' = r then (1 : ℝ) else 0) + ε := by
      intro r hr r' hr'
      have hr1 := mem_range.1 hr
      have hr2 := mem_range.1 hr'
      by_cases hy : r' = r
      · subst hy
        simp only [sub_self, Int.cast_zero, zero_mul, zero_div, eC_zero, sum_const, if_true,
          nsmul_eq_mul, mul_one, Complex.div_natCast_re, Complex.natCast_re]
        rw [div_self hTc.ne']; linarith
      · rw [if_neg hy, zero_add]
        have hne : ((r : ℤ) - r') ≠ 0 := by omega
        have hlt : |((r : ℤ) - r')| < H' := by rw [abs_lt]; constructor <;> omega
        exact (Complex.re_le_norm _).trans (hε _ hne hlt)
    calc _ ≤ ∑ r ∈ range H', ∑ r' ∈ range H', ((if r' = r then (1 : ℝ) else 0) + ε) :=
          sum_le_sum fun r hr => sum_le_sum fun r' hr' => hterm r hr r' hr'
      _ = ∑ _r ∈ range H', (1 + (H' : ℝ) * ε) := by
          refine sum_congr rfl fun r hr => ?_
          rw [sum_add_distrib, sum_ite_eq', if_pos hr, sum_const, card_range, nsmul_eq_mul]
      _ = H' + (H' : ℝ) ^ 2 * ε := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
  calc (∑ t ∈ T, (if nearB P ρ (z t) then (1 : ℝ) else 0)) / T.card
      ≤ (∑ t ∈ T, 4 / (H' : ℝ) ^ 2 * (∑ r ∈ range H', ∑ r' ∈ range H',
          eC ((((r : ℤ) - r' : ℤ) : ℝ) * z t / P)).re) / T.card :=
        div_le_div_of_nonneg_right (sum_le_sum hpt) hTc.le
    _ = 4 / (H' : ℝ) ^ 2 * ((∑ t ∈ T, (∑ r ∈ range H', ∑ r' ∈ range H',
          eC ((((r : ℤ) - r' : ℤ) : ℝ) * z t / P)).re) / T.card) := by
        rw [← mul_sum, mul_div_assoc]
    _ ≤ 4 / (H' : ℝ) ^ 2 * (H' + (H' : ℝ) ^ 2 * ε) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 / H' + 4 * ε := by field_simp

/-! ## The multi-dimensional smoothed distribution -/

/-- Fourier coefficient of the smoothed bin `c` at the frequency pair `p`. -/
def sCoef (H Q P c : ℕ) (p : ℕ × ℕ) : ℂ := binSum Q P c ((p.1 : ℤ) - p.2) / ((H : ℂ) * Q)

/-- The character at the frequency pair `p`. -/
def sPh (Q : ℕ) (p : ℕ × ℕ) (v : ℕ) : ℂ := eC (-((((p.1 : ℤ) - p.2 : ℤ) : ℝ) * v / Q))

lemma smooth_expand' {H Q : ℕ} (hQ : 0 < Q) (P c v : ℕ) :
    (smooth H Q P c v : ℂ) = ∑ p ∈ range H ×ˢ range H, sCoef H Q P c p * sPh Q p v := by
  rw [smooth_expand hQ, sum_product]; rfl

lemma sum_norm_sCoef_le {H Q P R : ℕ} (hH : 0 < H) (hQ : 0 < Q) (p : ℕ × ℕ) :
    ∑ c ∈ range R, ‖sCoef H Q P c p‖ ≤ 1 / H := by
  unfold sCoef
  have hHQ : (0 : ℝ) < (H : ℝ) * Q := by positivity
  simp_rw [norm_div, norm_mul, Complex.norm_natCast]
  rw [← sum_div, div_le_div_iff₀ hHQ (by exact_mod_cast hH)]
  have := sum_norm_binSum_le (Q := Q) (P := P) (R := R) ((p.1 : ℤ) - p.2)
  nlinarith

lemma sum_sCoef_diag {H Q P R : ℕ} (hQ : Q = P * R) (hP : 0 < P) (hR : 0 < R) (hH : 0 < H)
    {c : ℕ} (hc : c < R) :
    ∑ p ∈ range H ×ˢ range H, sCoef H Q P c p * (if p.1 = p.2 then (1 : ℂ) else 0) =
      ((1 / (R : ℝ) : ℝ) : ℂ) := by
  rw [sum_product]
  have : ∀ r ∈ range H, ∑ r' ∈ range H, sCoef H Q P c (r, r') * (if r = r' then (1 : ℂ) else 0) =
      sCoef H Q P c (r, r) := by
    intro r hr
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, if_pos hr]
  rw [sum_congr rfl this]
  unfold sCoef
  simp only [sub_self, binSum_zero hQ hP hc, sum_const, card_range, nsmul_eq_mul]
  have hH0 : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have hP0 : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [hQ]; push_cast; field_simp

/-- **Smoothed multi-dimensional distribution vs uniform.** -/
theorem smoothed_tv_le {m : ℕ} (Q P R H : Fin m → ℕ)
    (hQ : ∀ j, Q j = P j * R j) (hP : ∀ j, 0 < P j) (hR : ∀ j, 0 < R j)
    (hH : ∀ j, 0 < H j)
    (T : Finset ℕ) (hT : T.Nonempty) (x : ℕ → Fin m → ℕ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ d : Fin m → ℤ, d ≠ 0 → (∀ j, |d j| < H j) →
      ‖(∑ t ∈ T, eC (∑ j, (d j : ℝ) * x t j / Q j)) / T.card‖ ≤ ε) :
    ∑ y ∈ Fintype.piFinset (fun j => range (R j)),
      |(∑ t ∈ T, ∏ j, smooth (H j) (Q j) (P j) (y j) (x t j)) / T.card - ∏ j, (1 / (R j : ℝ))| ≤
      (∏ j, (H j : ℝ)) * ε := by
  classical
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hQpos : ∀ j, 0 < Q j := fun j => by rw [hQ j]; exact Nat.mul_pos (hP j) (hR j)
  set PP : Fin m → Finset (ℕ × ℕ) := fun j => range (H j) ×ˢ range (H j) with hPP
  set A : (Fin m → ℕ × ℕ) → ℂ := fun ρ => (∑ t ∈ T, ∏ j, sPh (Q j) (ρ j) (x t j)) / T.card
  set D : (Fin m → ℕ × ℕ) → ℂ := fun ρ => ∏ j, (if (ρ j).1 = (ρ j).2 then (1 : ℂ) else 0)
  -- (b) expansion of the smoothed distribution
  have hb : ∀ y : Fin m → ℕ, (((∑ t ∈ T, ∏ j, smooth (H j) (Q j) (P j) (y j) (x t j)) / T.card : ℝ) : ℂ) =
      ∑ ρ ∈ Fintype.piFinset PP, (∏ j, sCoef (H j) (Q j) (P j) (y j) (ρ j)) * A ρ := by
    intro y
    push_cast
    simp_rw [smooth_expand' (hQpos _), prod_univ_sum, prod_mul_distrib]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun ρ _ => ?_
    simp only [A]
    rw [← mul_sum, mul_div_assoc]
  -- (c) the uniform law
  have hc : ∀ y ∈ Fintype.piFinset (fun j => range (R j)), ((∏ j, (1 / (R j : ℝ)) : ℝ) : ℂ) =
      ∑ ρ ∈ Fintype.piFinset PP, (∏ j, sCoef (H j) (Q j) (P j) (y j) (ρ j)) * D ρ := by
    intro y hy
    simp only [D]
    simp_rw [← prod_mul_distrib]
    rw [← prod_univ_sum PP (fun j p => sCoef (H j) (Q j) (P j) (y j) p *
      (if p.1 = p.2 then (1 : ℂ) else 0))]
    push_cast
    refine prod_congr rfl fun j _ => ?_
    have := sum_sCoef_diag (hQ j) (hP j) (hR j) (hH j) (mem_range.1 (Fintype.mem_piFinset.1 hy j))
    push_cast at this
    rw [this]
  -- (d) each frequency pair
  have hd : ∀ ρ ∈ Fintype.piFinset PP, ‖A ρ - D ρ‖ ≤ ε := by
    intro ρ hρ
    have hρj : ∀ j, (ρ j).1 < H j ∧ (ρ j).2 < H j := fun j => by
      have := Fintype.mem_piFinset.1 hρ j
      simpa [PP, mem_product] using this
    by_cases hdiag : ∀ j, (ρ j).1 = (ρ j).2
    · have hD : D ρ = 1 := by simp only [D]; rw [prod_eq_one]; intro j _; rw [if_pos (hdiag j)]
      have hA : A ρ = 1 := by
        simp only [A]
        have : ∀ t ∈ T, ∏ j, sPh (Q j) (ρ j) (x t j) = 1 := by
          intro t _; rw [prod_eq_one]; intro j _
          simp only [sPh, hdiag j, sub_self, Int.cast_zero, zero_mul, zero_div, neg_zero, eC_zero]
        rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one]
        exact div_self (by exact_mod_cast hTc.ne')
      rw [hA, hD, sub_self, norm_zero]; exact hε0
    · have hD : D ρ = 0 := by
        simp only [D]; push Not at hdiag; obtain ⟨j, hj⟩ := hdiag
        exact prod_eq_zero (mem_univ j) (if_neg hj)
      rw [hD, sub_zero]
      set d : Fin m → ℤ := fun j => ((ρ j).2 : ℤ) - (ρ j).1
      have hdne : d ≠ 0 := by
        push Not at hdiag; obtain ⟨j, hj⟩ := hdiag
        intro h; have := congrFun h j; simp only [d, Pi.zero_apply] at this; omega
      have hdlt : ∀ j, |d j| < H j := fun j => by
        simp only [d]; rw [abs_lt]; have := hρj j; constructor <;> omega
      have := hε d hdne hdlt
      refine le_of_eq_of_le ?_ this
      simp only [A]
      congr 2
      refine sum_congr rfl fun t _ => ?_
      rw [eC_sum]
      refine prod_congr rfl fun j _ => ?_
      simp only [sPh, d]; congr 1; push_cast; ring
  -- (e) pointwise bound
  have he : ∀ y ∈ Fintype.piFinset (fun j => range (R j)),
      |(∑ t ∈ T, ∏ j, smooth (H j) (Q j) (P j) (y j) (x t j)) / T.card - ∏ j, (1 / (R j : ℝ))| ≤
        ε * ∑ ρ ∈ Fintype.piFinset PP, ∏ j, ‖sCoef (H j) (Q j) (P j) (y j) (ρ j)‖ := by
    intro y hy
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hb y, hc y hy, ← sum_sub_distrib, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun ρ hρ => ?_)
    rw [← mul_sub, norm_mul, norm_prod, mul_comm]
    exact mul_le_mul_of_nonneg_right (hd ρ hρ) (by positivity)
  -- (f) summing over bins
  calc _ ≤ ∑ y ∈ Fintype.piFinset (fun j => range (R j)),
        ε * ∑ ρ ∈ Fintype.piFinset PP, ∏ j, ‖sCoef (H j) (Q j) (P j) (y j) (ρ j)‖ := sum_le_sum he
    _ = ε * ∑ ρ ∈ Fintype.piFinset PP, ∏ j, ∑ c ∈ range (R j), ‖sCoef (H j) (Q j) (P j) c (ρ j)‖ := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun ρ _ => ?_
        rw [prod_univ_sum]
    _ ≤ ε * ∑ ρ ∈ Fintype.piFinset PP, ∏ j, (1 / (H j : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun ρ _ => ?_) hε0
        exact prod_le_prod₀ (fun j _ => sum_nonneg fun c _ => norm_nonneg _)
          (fun j _ => sum_norm_sCoef_le (hH j) (hQpos j) _)
    _ = (∏ j, (H j : ℝ)) * ε := by
        rw [← prod_univ_sum (t := PP) (f := fun j _ => 1 / (H j : ℝ)), mul_comm]
        congr 1
        refine prod_congr rfl fun j _ => ?_
        simp only [PP, sum_const, card_product, card_range, nsmul_eq_mul]
        have : (H j : ℝ) ≠ 0 := by exact_mod_cast (hH j).ne'
        push_cast; field_simp

/-! ## The binned total variation bound -/

lemma one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have ha0 := h0 i (mem_insert_self _ _)
    have ha1 := h1 i (mem_insert_self _ _)
    have h0' : ∀ j ∈ s, 0 ≤ a j := fun j hj => h0 j (mem_insert_of_mem hj)
    have h1' : ∀ j ∈ s, a j ≤ 1 := fun j hj => h1 j (mem_insert_of_mem hj)
    have hP0 : 0 ≤ ∏ j ∈ s, a j := prod_nonneg h0'
    have hP1 : ∏ j ∈ s, a j ≤ 1 := prod_le_one₀ h0' h1'
    have := ih h0' h1'
    nlinarith

lemma sum_abs_dirac_sub {ι : Type*} [DecidableEq ι] (Y : Finset ι) {b : ι} (hb : b ∈ Y)
    (F : ι → ℝ) (hF : ∀ y ∈ Y, 0 ≤ F y) (hsum : ∑ y ∈ Y, F y = 1) :
    ∑ y ∈ Y, |(if y = b then (1 : ℝ) else 0) - F y| = 2 * (1 - F b) := by
  rw [← add_sum_erase Y _ hb, if_pos rfl]
  have hb1 : F b ≤ 1 := hsum ▸ single_le_sum hF hb
  have e : ∑ y ∈ Y.erase b, |(if y = b then (1 : ℝ) else 0) - F y| = ∑ y ∈ Y.erase b, F y :=
    sum_congr rfl fun y hy => by
      rw [if_neg (ne_of_mem_erase hy), zero_sub, abs_neg, abs_of_nonneg (hF y (mem_of_mem_erase hy))]
  have e2 : ∑ y ∈ Y.erase b, F y = 1 - F b := by
    rw [← hsum, ← add_sum_erase Y F hb]; ring
  rw [e, e2, abs_of_nonneg (by linarith)]; ring

/-- Vector of bins. -/
def binVec {m : ℕ} (Q P : Fin m → ℕ) (v : Fin m → ℕ) : Fin m → ℕ :=
  fun j => binOf (Q j) (P j) (v j)

lemma single_freq_bound {m : ℕ} (Q P R H H' : Fin m → ℕ)
    (hQ : ∀ j, Q j = P j * R j) (hR : ∀ j, 0 < R j) (hH : ∀ j, 0 < H j)
    (hH'R : ∀ j, H' j * R j ≤ H j)
    (T : Finset ℕ) (x : ℕ → Fin m → ℕ) (ε : ℝ)
    (hε : ∀ d : Fin m → ℤ, d ≠ 0 → (∀ j, |d j| < H j) →
      ‖(∑ t ∈ T, eC (∑ j, (d j : ℝ) * x t j / Q j)) / T.card‖ ≤ ε) (j : Fin m) :
    ∀ e : ℤ, e ≠ 0 → |e| < H' j →
      ‖(∑ t ∈ T, eC ((e : ℝ) * x t j / P j)) / T.card‖ ≤ ε := by
  intro e he hle
  have hRj : (0 : ℤ) < R j := by exact_mod_cast hR j
  have hne : Pi.single j (e * R j) ≠ (0 : Fin m → ℤ) := by
    intro h; have := congrFun h j; simp only [Pi.single_eq_same, Pi.zero_apply] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact he h1
    · exact hRj.ne' h1
  have hlt : ∀ i, |(Pi.single j (e * R j) : Fin m → ℤ) i| < H i := by
    intro i
    by_cases hij : i = j
    · subst hij; rw [Pi.single_eq_same, abs_mul, abs_of_pos hRj]
      have h1 : |e| + 1 ≤ (H' i : ℤ) := by linarith
      have h2 : (|e| + 1) * (R i : ℤ) ≤ H i :=
        calc (|e| + 1) * (R i : ℤ) ≤ (H' i : ℤ) * R i := mul_le_mul_of_nonneg_right h1 hRj.le
          _ ≤ H i := by exact_mod_cast hH'R i
      nlinarith
    · rw [Pi.single_eq_of_ne hij, abs_zero]; exact_mod_cast hH i
  have hd := hε _ hne hlt
  refine le_of_eq_of_le ?_ hd
  have hsum : ∀ t, ∑ i, ((Pi.single j (e * R j) : Fin m → ℤ) i : ℝ) * x t i / Q i =
      (e : ℝ) * x t j / P j := by
    intro t
    rw [Fintype.sum_eq_single j (fun i hij => by rw [Pi.single_eq_of_ne hij]; simp),
      Pi.single_eq_same, hQ j]
    have hR0 : (R j : ℝ) ≠ 0 := by exact_mod_cast (hR j).ne'
    push_cast; field_simp
  simp_rw [hsum]

lemma coord_loss_le {m : ℕ} (Q P R H H' ρ : Fin m → ℕ)
    (hQ : ∀ j, Q j = P j * R j) (hP : ∀ j, 0 < P j) (hR : ∀ j, 0 < R j)
    (hH : ∀ j, 0 < H j) (hHQ : ∀ j, H j < Q j)
    (hH' : ∀ j, 0 < H' j) (hH'R : ∀ j, H' j * R j ≤ H j)
    (hρ : ∀ j, 0 < ρ j) (hρ7 : ∀ j, 7 * H' j * ρ j ≤ P j)
    (T : Finset ℕ) (hT : T.Nonempty) (x : ℕ → Fin m → ℕ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ d : Fin m → ℤ, d ≠ 0 → (∀ j, |d j| < H j) →
      ‖(∑ t ∈ T, eC (∑ j, (d j : ℝ) * x t j / Q j)) / T.card‖ ≤ ε) (j : Fin m) :
    (∑ t ∈ T, (1 - smooth (H j) (Q j) (P j) (binVec Q P (x t) j) (x t j))) / T.card ≤
      (Q j : ℝ) ^ 2 / (8 * H j * (ρ j : ℝ) ^ 2) + (4 / H' j + 4 * ε) := by
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hloss : ∀ t ∈ T, 1 - smooth (H j) (Q j) (P j) (binVec Q P (x t) j) (x t j) ≤
      ∑ k ∈ (range (Q j)).filter (fun k => ρ j < k ∧ k + ρ j < Q j), fejer (H j) (Q j) k +
        (if nearB (P j) (ρ j) (x t j) then 1 else 0) :=
    fun t _ => one_sub_smooth_le (hQ j) (hP j) (hR j) (hH j) (hHQ j).le _
  have htail := fejer_tail (hH j) (hHQ j) (hρ j)
  have hnear := near_avg_le (hP j) (hH' j) (hρ7 j) T hT (fun t => x t j) ε hε0
    (single_freq_bound Q P R H H' hQ hR hH hH'R T x ε hε j)
  calc _ ≤ (∑ t ∈ T, (∑ k ∈ (range (Q j)).filter (fun k => ρ j < k ∧ k + ρ j < Q j),
          fejer (H j) (Q j) k + (if nearB (P j) (ρ j) (x t j) then 1 else 0))) / T.card :=
        div_le_div_of_nonneg_right (sum_le_sum hloss) hTc.le
    _ = ∑ k ∈ (range (Q j)).filter (fun k => ρ j < k ∧ k + ρ j < Q j), fejer (H j) (Q j) k +
          (∑ t ∈ T, (if nearB (P j) (ρ j) (x t j) then (1 : ℝ) else 0)) / T.card := by
        rw [sum_add_distrib, add_div, sum_const, nsmul_eq_mul]
        congr 1; field_simp
    _ ≤ _ := add_le_add htail hnear

/-- **Discrete Erdős–Turán inequality for binned words.**  Points `x t ∈ ℕ^m` (`t ∈ T`) are
binned coordinatewise, coordinate `j` into `R j` bins of width `P j` of `ℤ/Q j`.  If every
nonzero frequency vector `d` with `|d j| < H j` has empirical exponential sum at most `ε`, then
the empirical law of the bin vector is within total variation
`∑_j (Q_j²/(4H_jρ_j²) + 8/H'_j + 8ε) + (∏_j H_j) ε` of the uniform law. -/
theorem binned_tv_le {m : ℕ} (Q P R H H' ρ : Fin m → ℕ)
    (hQ : ∀ j, Q j = P j * R j) (hP : ∀ j, 0 < P j) (hR : ∀ j, 0 < R j)
    (hH : ∀ j, 0 < H j) (hHQ : ∀ j, H j < Q j)
    (hH' : ∀ j, 0 < H' j) (hH'R : ∀ j, H' j * R j ≤ H j)
    (hρ : ∀ j, 0 < ρ j) (hρ7 : ∀ j, 7 * H' j * ρ j ≤ P j)
    (T : Finset ℕ) (hT : T.Nonempty) (x : ℕ → Fin m → ℕ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ∀ d : Fin m → ℤ, d ≠ 0 → (∀ j, |d j| < H j) →
      ‖(∑ t ∈ T, eC (∑ j, (d j : ℝ) * x t j / Q j)) / T.card‖ ≤ ε) :
    ∑ y ∈ Fintype.piFinset (fun j => range (R j)),
      |((T.filter (fun t => binVec Q P (x t) = y)).card : ℝ) / T.card - ∏ j, (1 / (R j : ℝ))| ≤
    ∑ j, (2 * ((Q j : ℝ) ^ 2 / (8 * H j * (ρ j : ℝ) ^ 2)) + 2 * (4 / H' j + 4 * ε)) +
      (∏ j, (H j : ℝ)) * ε := by
  classical
  set Y := Fintype.piFinset (fun j => range (R j)) with hY
  have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hQpos : ∀ j, 0 < Q j := fun j => by rw [hQ j]; exact Nat.mul_pos (hP j) (hR j)
  set φ : ℕ → Fin m → ℕ → ℝ := fun t j c => smooth (H j) (Q j) (P j) c (x t j) with hφ
  set Ps : (Fin m → ℕ) → ℝ := fun y => (∑ t ∈ T, ∏ j, φ t j (y j)) / T.card with hPs
  set b : ℕ → Fin m → ℕ := fun t => binVec Q P (x t) with hbdef
  have hbY : ∀ t, b t ∈ Y := fun t => Fintype.mem_piFinset.2 fun j =>
    mem_range.2 (binOf_lt (hQ j) (hP j) (hR j) _)
  have hφ0 : ∀ t j c, 0 ≤ φ t j c := fun t j c => smooth_nonneg _ _ _ _ _
  have hφ1 : ∀ t j c, c < R j → φ t j c ≤ 1 := fun t j c hc =>
    smooth_le_one (hQ j) (hP j) (hR j) (hH j) (hHQ j).le c _ hc
  -- S2: empirical vs smoothed
  have hPr : ∀ y, ((T.filter (fun t => binVec Q P (x t) = y)).card : ℝ) =
      ∑ t ∈ T, (if y = b t then (1 : ℝ) else 0) := by
    intro y; rw [card_filter]; push_cast
    exact sum_congr rfl fun t _ => by simp only [hbdef, eq_comm]
  have S2 : ∑ y ∈ Y, |((T.filter (fun t => binVec Q P (x t) = y)).card : ℝ) / T.card - Ps y| ≤
      ∑ j, 2 * ((∑ t ∈ T, (1 - φ t j (b t j))) / T.card) := by
    have hpt : ∀ t ∈ T, ∑ y ∈ Y, |(if y = b t then (1 : ℝ) else 0) - ∏ j, φ t j (y j)| ≤
        2 * ∑ j, (1 - φ t j (b t j)) := by
      intro t _
      have hsum : ∑ y ∈ Y, ∏ j, φ t j (y j) = 1 := by
        rw [hY, ← prod_univ_sum]
        exact prod_eq_one fun j _ => sum_smooth (hQ j) (hP j) (hR j) (hH j) (hHQ j).le _
      rw [sum_abs_dirac_sub Y (hbY t) _ (fun y _ => prod_nonneg fun j _ => hφ0 _ _ _) hsum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine one_sub_prod_le_sum _ _ (fun j _ => hφ0 _ _ _) (fun j _ => hφ1 _ _ _ ?_)
      exact binOf_lt (hQ j) (hP j) (hR j) _
    calc _ = ∑ y ∈ Y, |∑ t ∈ T, ((if y = b t then (1 : ℝ) else 0) - ∏ j, φ t j (y j))| / T.card := by
          refine sum_congr rfl fun y _ => ?_
          rw [hPr, hPs, ← sub_div, abs_div, abs_of_pos hTc, sum_sub_distrib]
      _ ≤ ∑ y ∈ Y, (∑ t ∈ T, |(if y = b t then (1 : ℝ) else 0) - ∏ j, φ t j (y j)|) / T.card :=
          sum_le_sum fun y _ => div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hTc.le
      _ = (∑ t ∈ T, ∑ y ∈ Y, |(if y = b t then (1 : ℝ) else 0) - ∏ j, φ t j (y j)|) / T.card := by
          rw [← sum_div, sum_comm]
      _ ≤ (∑ t ∈ T, 2 * ∑ j, (1 - φ t j (b t j))) / T.card :=
          div_le_div_of_nonneg_right (sum_le_sum hpt) hTc.le
      _ = ∑ j, 2 * ((∑ t ∈ T, (1 - φ t j (b t j))) / T.card) := by
          rw [← mul_sum, sum_comm, mul_div_assoc, sum_div, mul_sum]
  -- S3: loss of each coordinate
  have S3 : ∀ j, (∑ t ∈ T, (1 - φ t j (b t j))) / T.card ≤
      (Q j : ℝ) ^ 2 / (8 * H j * (ρ j : ℝ) ^ 2) + (4 / H' j + 4 * ε) := fun j =>
    coord_loss_le Q P R H H' ρ hQ hP hR hH hHQ hH' hH'R hρ hρ7 T hT x ε hε0 hε j
  -- S4: smoothed vs uniform
  have S4 := smoothed_tv_le Q P R H hQ hP hR hH T hT x ε hε0 hε
  -- combine
  calc _ ≤ ∑ y ∈ Y, (|((T.filter (fun t => binVec Q P (x t) = y)).card : ℝ) / T.card - Ps y| +
        |Ps y - ∏ j, (1 / (R j : ℝ))|) := sum_le_sum fun y _ => abs_sub_le _ _ _
    _ = ∑ y ∈ Y, |((T.filter (fun t => binVec Q P (x t) = y)).card : ℝ) / T.card - Ps y| +
        ∑ y ∈ Y, |Ps y - ∏ j, (1 / (R j : ℝ))| := sum_add_distrib
    _ ≤ ∑ j, 2 * ((∑ t ∈ T, (1 - φ t j (b t j))) / T.card) + (∏ j, (H j : ℝ)) * ε :=
        add_le_add S2 S4
    _ ≤ _ := by
        have h : ∑ j, 2 * ((∑ t ∈ T, (1 - φ t j (b t j))) / T.card) ≤
            ∑ j, (2 * ((Q j : ℝ) ^ 2 / (8 * H j * (ρ j : ℝ) ^ 2)) + 2 * (4 / H' j + 4 * ε)) :=
          sum_le_sum fun j _ => by have := S3 j; linarith
        linarith

end

end ColumnCS
