import Mathlib
import DigitSums.H1A.LetterRedMinorC
/-!
# `MinorAPBound` proved (short-interval Vinogradov bound on progressions)
-/

namespace LetterRed

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
  H1AVaughan H1ADivisor
open scoped BigOperators

noncomputable section

lemma Hs_le_log' (K : ℕ) : Hs K ≤ 1 + Real.log ((K : ℝ) + 1) := by
  have e : Hs K = ∑ k ∈ range K, (1 : ℝ) / ((k : ℝ) + 1) := by
    unfold Hs
    induction K with
    | zero => simp
    | succ k ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]; push_cast; ring
  rw [e]; exact harmonic_sum_le K

lemma Hv_le (v : ℕ) : Hv v ≤ 1 + Real.log ((v : ℝ) + 2) := by
  unfold Hv
  have := harmonic_sum_le (v + 1)
  push_cast at this
  rwa [show (v : ℝ) + 1 + 1 = v + 2 by ring] at this

lemma natlog_le {N : ℕ} (hN : 1 ≤ N) : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by
  have h1 : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
  have := Real.log_two_gt_d9
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]

lemma log_le_log_succ {x : ℝ} (hx : 1 ≤ x) (c : ℝ) (hc : 0 ≤ c) (hc2 : c ≤ x) :
    Real.log (x + c) ≤ Real.log x + 1 := by
  have h1 : Real.log (x + c) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  have := Real.log_two_lt_d9; linarith

lemma brk_bound (n u b k v H L r : ℝ) (hn : 0 < n) (hu : 0 ≤ u) (hun : u ≤ n) (hb : 0 < b)
    (hr : 0 < r) (hrb : r < 2 * b) (hbr : b * r ≤ n) (hrn : r ≤ n) (hk : 0 ≤ k) (hv : 2 ≤ v)
    (hkv : k * v ≤ 24 * b * u / n) (hH : 0 ≤ H) (hHL : H ≤ L) :
    2 * n * ((u / b + 3) + 2 * (k + 1) * (2 * (u / b + 3) + 4 * v * H)) ≤
      192 * u ^ 2 / v + (338 + 384 * L) * (n ^ 2 / r) + 16 * n * v * L := by
  have hv0 : 0 < v := by linarith
  have hk' : k ≤ 24 * b * u / (n * v) := by
    rw [le_div_iff₀ (by positivity)]
    have := hkv; rw [le_div_iff₀ hn] at this
    calc k * (n * v) = k * v * n := by ring
      _ ≤ _ := this
  have hinvb : 1 / b ≤ 2 / r := by rw [div_le_div_iff₀ hb hr]; linarith
  have hbn : b ≤ n / r := by rw [le_div_iff₀ hr]; exact hbr
  have hnr : n ≤ n ^ 2 / r := by
    rw [le_div_iff₀ hr]; nlinarith
  have ha : n * (u / b) ≤ 2 * (n ^ 2 / r) := by
    have : u / b ≤ n * (2 / r) := by
      calc u / b = u * (1 / b) := by ring
        _ ≤ n * (2 / r) := mul_le_mul hun hinvb (by positivity) hn.le
    calc n * (u / b) ≤ n * (n * (2 / r)) := mul_le_mul_of_nonneg_left this hn.le
      _ = 2 * (n ^ 2 / r) := by ring
  have hb2 : n * (k * (u / b)) ≤ 24 * u ^ 2 / v := by
    calc n * (k * (u / b)) ≤ n * (24 * b * u / (n * v) * (u / b)) := by
          gcongr
      _ = 24 * u ^ 2 / v := by field_simp
  have hk12 : k ≤ 12 * b := by
    calc k ≤ 24 * b * u / (n * v) := hk'
      _ ≤ 24 * b * n / (n * 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ 24 * b := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hun this, mul_le_mul_of_nonneg_left hv this,
            mul_nonneg (mul_nonneg this hu) hn.le, mul_nonneg this hn.le]
      _ = 12 * b := by field_simp; ring
  have hc : n * k ≤ 12 * (n ^ 2 / r) := by
    calc n * k ≤ n * (12 * b) := mul_le_mul_of_nonneg_left hk12 hn.le
      _ ≤ n * (12 * (n / r)) := by gcongr
      _ = 12 * (n ^ 2 / r) := by ring
  have hd : n * (k * v * H) ≤ 24 * L * (n ^ 2 / r) := by
    have hkvn : n * (k * v) ≤ 24 * b * u := by
      have := hkv; rw [le_div_iff₀ hn] at this; linarith
    have hL0 : 0 ≤ L := le_trans hH hHL
    calc n * (k * v * H) = n * (k * v) * H := by ring
      _ ≤ (24 * b * u) * L := mul_le_mul hkvn hHL hH (by positivity)
      _ ≤ (24 * (n / r) * n) * L := by gcongr
      _ = 24 * L * (n ^ 2 / r) := by ring
  have he : n * v * H ≤ n * v * L := mul_le_mul_of_nonneg_left hHL (by positivity)
  have hexp : 2 * n * ((u / b + 3) + 2 * (k + 1) * (2 * (u / b + 3) + 4 * v * H)) =
      10 * (n * (u / b)) + 30 * n + 8 * (n * (k * (u / b))) + 24 * (n * k) +
        16 * (n * (k * v * H)) + 16 * (n * v * H) := by ring
  rw [hexp]
  have : 192 * u ^ 2 / v = 8 * (24 * u ^ 2 / v) := by ring
  rw [this]
  nlinarith

lemma Hs_nonneg (K : ℕ) : 0 ≤ Hs K := by
  unfold Hs; exact sum_nonneg fun k _ => by positivity

lemma log3_le (N : ℕ) (hN : 1 ≤ N) (z : ℝ) (hz0 : 0 < z) (hz : z ≤ 3 * N) :
    1 + Real.log z ≤ Real.log N + 3 := by
  have h1 : Real.log z ≤ Real.log (3 * N) := Real.log_le_log hz0 hz
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  have h3 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  linarith

lemma sq_rpow_bound {N R : ℕ} (hN : 1 ≤ N) (hR5 : N ≤ R ^ 5) (hR : 1 ≤ R) :
    (N : ℝ) ^ 2 / R ≤ ((N : ℝ) ^ (9 / 10 : ℝ)) ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hR' : (N : ℝ) ^ (1 / 5 : ℝ) ≤ R := by
    calc (N : ℝ) ^ (1 / 5 : ℝ) ≤ ((R : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) :=
          Real.rpow_le_rpow hN0.le (by exact_mod_cast hR5) (by norm_num)
      _ = R := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; norm_num
  rw [div_le_iff₀ hR0]
  have e1 : ((N : ℝ) ^ (9 / 10 : ℝ)) ^ 2 = (N : ℝ) ^ (9 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have e2 : (N : ℝ) ^ 2 = (N : ℝ) ^ (9 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) := by
    rw [← Real.rpow_add hN0]; norm_num
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hR' (by positivity)

set_option maxHeartbeats 1000000 in
/-- One nonzero Type II block. -/
lemma block_le {N Y q v B K R : ℕ} (hN : 1 ≤ N) (hR1 : 1 ≤ R) (hY : Y ≤ N) (hq : 1 ≤ q) (hv : 2 ≤ v)
    (hvN : v < N) (hRB : R < 2 * B) (hRK : R < K) (hK : K = N / B) (hBN : B ≤ N)
    (hR5 : N ≤ R ^ 5) :
    Real.sqrt ((K : ℝ) * Real.log K ^ 2 * (((2 * B : ℕ) : ℝ) * Hs (2 * B) ^ 3) *
        bracketII N Y q B v) ≤
      (Real.log N + 3) ^ 3 * (14 * ((Y : ℝ) / (q * Real.sqrt v)) +
        27 * (N : ℝ) ^ (9 / 10 : ℝ) + 4 * Real.sqrt (N * v)) := by
  have hB1 : 1 ≤ B := by omega
  have hK1 : 1 ≤ K := by omega
  have hKB : K * B ≤ N := by rw [hK]; exact Nat.div_mul_le_self N B
  have hRB' : R * B ≤ N := le_trans (Nat.mul_le_mul_right B hRK.le) hKB
  have hRN : R ≤ N := le_trans (Nat.le_mul_of_pos_right R (by omega)) hRB'
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hv2 : (2 : ℝ) ≤ v := by exact_mod_cast hv
  set L := Real.log N + 3 with hLdef
  have hL1 : 1 ≤ L := by have := Real.log_nonneg hn1; linarith
  have hHs : Hs (2 * B) ≤ L := by
    refine le_trans (Hs_le_log' _) (log3_le N hN _ (by positivity) ?_)
    have : (B : ℝ) ≤ N := by exact_mod_cast hBN
    push_cast; linarith
  have hHv : Hv v ≤ L := by
    refine le_trans (Hv_le _) (log3_le N hN _ (by positivity) ?_)
    have : (v : ℝ) ≤ N := by exact_mod_cast hvN.le
    linarith
  have hHv0 : 0 ≤ Hv v := le_trans zero_le_one (one_le_Hv v)
  have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hK1'
  have hlogK : Real.log K ≤ L := by
    have : (K : ℝ) ≤ N := by exact_mod_cast (le_trans (Nat.le_mul_of_pos_right K (by omega)) hKB)
    have := Real.log_le_log (by linarith) this
    linarith
  set u : ℝ := (Y : ℝ) / q with hu
  have hu0 : 0 ≤ u := by positivity
  have hun : u ≤ N := by
    rw [hu, div_le_iff₀ hq0]
    have : (Y : ℝ) ≤ N := by exact_mod_cast hY
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith
  set k : ℝ := ((⌊8 * B * (Y : ℝ) / (N * q)⌋₊ / (v / 2) : ℕ) : ℝ) with hk
  have hk0 : 0 ≤ k := by positivity
  have hkv : k * v ≤ 24 * B * u / N := by
    have h1 : (⌊8 * B * (Y : ℝ) / (N * q)⌋₊ / (v / 2)) * (v / 2) ≤ ⌊8 * B * (Y : ℝ) / (N * q)⌋₊ :=
      Nat.div_mul_le_self _ _
    have h2 : v ≤ 3 * (v / 2) := by omega
    have h3 : (⌊8 * B * (Y : ℝ) / (N * q)⌋₊ : ℝ) ≤ 8 * B * (Y : ℝ) / (N * q) :=
      Nat.floor_le (by positivity)
    have h4 : k * v ≤ 3 * ((⌊8 * B * (Y : ℝ) / (N * q)⌋₊ : ℕ) : ℝ) := by
      have : (⌊8 * B * (Y : ℝ) / (N * q)⌋₊ / (v / 2)) * v ≤
          3 * ⌊8 * B * (Y : ℝ) / (N * q)⌋₊ := by
        calc (⌊8 * B * (Y : ℝ) / (N * q)⌋₊ / (v / 2)) * v
            ≤ (⌊8 * B * (Y : ℝ) / (N * q)⌋₊ / (v / 2)) * (3 * (v / 2)) :=
              Nat.mul_le_mul_left _ h2
          _ = 3 * ((⌊8 * B * (Y : ℝ) / (N * q)⌋₊ / (v / 2)) * (v / 2)) := by ring
          _ ≤ 3 * ⌊8 * B * (Y : ℝ) / (N * q)⌋₊ := Nat.mul_le_mul_left _ h1
      rw [hk]; exact_mod_cast this
    have e : 8 * (B : ℝ) * Y / (N * q) = 8 * B * u / N := by rw [hu]; field_simp
    calc k * v ≤ 3 * ((⌊8 * B * (Y : ℝ) / (N * q)⌋₊ : ℕ) : ℝ) := h4
      _ ≤ 3 * (8 * B * u / N) := by rw [← e]; gcongr
      _ = 24 * B * u / N := by ring
  have hbr_eq : bracketII N Y q B v =
      (u / B + 3) + 2 * (k + 1) * (2 * (u / B + 3) + 4 * v * Hv v) := by
    unfold bracketII
    have e : (Y : ℝ) / (B * q) = u / B := by rw [hu]; field_simp
    rw [e]
  have hbr0 : 0 ≤ bracketII N Y q B v := by rw [hbr_eq]; positivity
  have hRb : (R : ℝ) < 2 * B := by exact_mod_cast hRB
  have hbR : (B : ℝ) * R ≤ N := by rw [mul_comm]; exact_mod_cast hRB'
  have hRn : (R : ℝ) ≤ N := by exact_mod_cast hRN
  have hbrk := brk_bound (N : ℝ) u B k v (Hv v) L R hn hu0 hun hb hr hRb hbR hRn hk0 hv2 hkv
    hHv0 hHv
  rw [← hbr_eq] at hbrk
  have hKBr : (K : ℝ) * B ≤ N := by exact_mod_cast hKB
  have hQ1 : (K : ℝ) * Real.log K ^ 2 * (((2 * B : ℕ) : ℝ) * Hs (2 * B) ^ 3) *
        bracketII N Y q B v ≤ L ^ 5 * (2 * N * bracketII N Y q B v) := by
    have : (K : ℝ) * Real.log K ^ 2 * (((2 * B : ℕ) : ℝ) * Hs (2 * B) ^ 3) *
        bracketII N Y q B v ≤ (K : ℝ) * L ^ 2 * (((2 * B : ℕ) : ℝ) * L ^ 3) *
        bracketII N Y q B v := by
      have := Hs_nonneg (2 * B)
      gcongr
    refine le_trans this ?_
    calc (K : ℝ) * L ^ 2 * (((2 * B : ℕ) : ℝ) * L ^ 3) * bracketII N Y q B v
        = L ^ 5 * (2 * ((K : ℝ) * B) * bracketII N Y q B v) := by push_cast; ring
      _ ≤ L ^ 5 * (2 * N * bracketII N Y q B v) := by gcongr
  set P : ℝ := (N : ℝ) ^ (9 / 10 : ℝ) with hP
  have hP0 : 0 ≤ P := by positivity
  have hNR : (N : ℝ) ^ 2 / R ≤ P ^ 2 := sq_rpow_bound hN hR5 hR1
  set a : ℝ := (Y : ℝ) / (q * Real.sqrt v) with ha
  have hv0 : (0 : ℝ) < v := by linarith
  have ha0 : 0 ≤ a := by positivity
  have ha2 : a ^ 2 = u ^ 2 / v := by
    rw [ha, hu, div_pow, div_pow, mul_pow, Real.sq_sqrt hv0.le]; field_simp
  set c : ℝ := Real.sqrt (N * v) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = N * v := Real.sq_sqrt (by positivity)
  have hQ2 : (K : ℝ) * Real.log K ^ 2 * (((2 * B : ℕ) : ℝ) * Hs (2 * B) ^ 3) *
        bracketII N Y q B v ≤ (L ^ 3 * (14 * a + 27 * P + 4 * c)) ^ 2 := by
    refine le_trans hQ1 ?_
    have hL5 : 0 ≤ L ^ 5 := by positivity
    have h1 : 2 * N * bracketII N Y q B v ≤ L * (192 * (u ^ 2 / v) + 722 * P ^ 2 + 16 * (N * v)) := by
      have hx0 : 0 ≤ u ^ 2 / v := by positivity
      have hy0 : 0 ≤ (N : ℝ) ^ 2 / R := by positivity
      have hz0 : 0 ≤ (N : ℝ) * v := by positivity
      have e1 : 192 * u ^ 2 / v = 192 * (u ^ 2 / v) := by ring
      have e2 : 16 * (N : ℝ) * v * L = 16 * (N * v) * L := by ring
      rw [e1, e2] at hbrk
      nlinarith [mul_le_mul_of_nonneg_left hNR (show (0:ℝ) ≤ 722 * L by positivity)]
    calc L ^ 5 * (2 * N * bracketII N Y q B v)
        ≤ L ^ 5 * (L * (192 * (u ^ 2 / v) + 722 * P ^ 2 + 16 * (N * v))) :=
          mul_le_mul_of_nonneg_left h1 hL5
      _ = L ^ 6 * (192 * a ^ 2 + 722 * P ^ 2 + 16 * c ^ 2) := by rw [ha2, hc2]; ring
      _ ≤ L ^ 6 * (14 * a + 27 * P + 4 * c) ^ 2 := by
          gcongr; nlinarith [mul_nonneg ha0 hP0, mul_nonneg ha0 hc0, mul_nonneg hP0 hc0]
      _ = (L ^ 3 * (14 * a + 27 * P + 4 * c)) ^ 2 := by ring
  have hT : 0 ≤ L ^ 3 * (14 * a + 27 * P + 4 * c) :=
    mul_nonneg (pow_nonneg (by linarith) 3) (by linarith)
  have := le_trans (Real.sqrt_le_sqrt hQ2) (le_of_eq (Real.sqrt_sq hT))
  exact this

/-- A Type I column sum over `a ≤ M`. -/
lemma typeI_part {N X Y q x M : ℕ} (hX : 1 ≤ X) (hXY : X + Y ≤ N) (hq : 1 ≤ q)
    (hx : Nat.Coprime x q) (hM : M ≤ N) (θ : ℝ) (w : ℕ → ℝ) (hw : Monotone w) (hw0 : 0 ≤ w 0)
    (c : ℕ → ℝ) (cb : ℝ) (hc0 : ∀ a, M < a → c a = 0) (hcb : ∀ a, |c a| ≤ cb) :
    ∑ a ∈ Icc 1 N, |c a| * ‖∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ apS X Y q x),
        ((w b : ℝ) : ℂ) * eC (θ * ((a * b : ℕ) : ℝ))‖ ≤
      cb * (2 * w N) * ∑ a ∈ Icc 1 M,
        kern (((Y : ℝ) / q) / a + 3) (distInt ((a : ℝ) * ((q : ℝ) * θ))) := by
  have hsub : Icc 1 M ⊆ Icc 1 N := Icc_subset_Icc le_rfl hM
  rw [← sum_subset hsub (fun a ha hna => by
    have : M < a := by simp only [mem_Icc] at ha hna; omega
    rw [hc0 a this, abs_zero, zero_mul])]
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  have ha1 : 1 ≤ a := (mem_Icc.1 ha).1
  have hcol := colI (N := N) (X := X) (Y := Y) (q := q) (x := x) (a := a) hX hXY ha1 hq hx w hw
    hw0 ((a : ℝ) * θ)
  have e : ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ apS X Y q x),
      ((w b : ℝ) : ℂ) * eC (θ * ((a * b : ℕ) : ℝ)) =
      ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ apS X Y q x),
      ((w b : ℝ) : ℂ) * eC (((a : ℝ) * θ) * b) := by
    refine sum_congr rfl fun b _ => ?_
    congr 2; push_cast; ring
  rw [e]
  have e2 : (Y : ℝ) / (a * q) = ((Y : ℝ) / q) / a := by rw [div_div, mul_comm]
  have e3 : (q : ℝ) * ((a : ℝ) * θ) = (a : ℝ) * ((q : ℝ) * θ) := by ring
  rw [e2, e3] at hcol
  have hwN : 0 ≤ w N := le_trans hw0 (hw (Nat.zero_le N))
  have hk0 : 0 ≤ kern (((Y : ℝ) / q) / a + 3) (distInt ((a : ℝ) * ((q : ℝ) * θ))) :=
    kern_nonneg (by positivity) (D40dSampler.distInt_nonneg _)
  have hcb0 : 0 ≤ cb := le_trans (abs_nonneg _) (hcb 0)
  calc |c a| * ‖_‖ ≤ cb * (2 * w N * kern (((Y : ℝ) / q) / a + 3)
        (distInt ((a : ℝ) * ((q : ℝ) * θ)))) :=
        mul_le_mul (hcb a) hcol (norm_nonneg _) hcb0
    _ = _ := by ring

end

end LetterRed
