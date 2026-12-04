import DigitSums.D8RowB2j

/-!
# D8 Row 3 (`L002`): Swapped Type II Steps 1–3 and `Fw` local constancy

Proves:
* `Fw_const_near`: `Fw n ν1 μ2 c` is locally constant on `|t| < 2^{ν1 - ρ}` whenever
  `dn(y / 2^{ν1}) > 2^{-ρ}` and `dn((y - n) / 2^{ν1}) > 2^{-ρ}`.
* `typeII_step1`: Step 1 of Lemma `pviv-lem:typeII` (Cauchy–Schwarz in `b` + van der Corput in `a`).
* `typeII_step2`: Step 2 of Lemma `pviv-lem:typeII` (borrow truncation `f → V_{μ2}` via
  `parity_trunc_c_prod` and `D8DivMoments.sum_tau_sq_le`).
* `typeII_step3`: Step 3 of Lemma `pviv-lem:typeII` (van der Corput in `b` along step `q = 2^{ν1}`).
-/

namespace DigitSums.D8RowB2k

open Finset BigOperators ClassicalIneq
open DigitSums.D8Analytic
open DigitSums.D8Analytic5
open DigitSums.D8RowB2b
open DigitSums.D8RowB2e
open DigitSums.D8RowB2g
open DigitSums.D8RowB2h
open DigitSums.D8RowB2i
open DigitSums.D8RowB2j
open DigitSums.D8Windows2
open DigitSums.D8DivMoments

private abbrev conj (z : ℂ) : ℂ := starRingEnd ℂ z

/-! ## Part 1: Local constancy of `Fw n ν1 μ2 c` outside the boundary layer -/

theorem bor_eq_of_mod_eq (n j u v : ℕ) (h : u % 2 ^ j = v % 2 ^ j) :
    bor n j u = bor n j v := by
  unfold bor; rw [h]

/-- For `j ≥ ν1`, `bor n j u` depends only on `u / 2^ν1` and `bor n ν1 u`. -/
theorem bor_ge_eq_of_div_and_bor (n ν1 j u v : ℕ) (hj : ν1 ≤ j)
    (hdiv : u / 2 ^ ν1 = v / 2 ^ ν1) (hbor : bor n ν1 u = bor n ν1 v) :
    bor n j u = bor n j v := by
  set q := 2 ^ ν1
  have hqpos : 0 < q := by positivity
  have hpow : 2 ^ j = q * 2 ^ (j - ν1) := by
    rw [← pow_add, show ν1 + (j - ν1) = j by omega]
  have hmod : ∀ w, w % 2 ^ j = w % q + q * ((w / q) % 2 ^ (j - ν1)) := by
    intro w
    rw [hpow, Nat.mod_mul]
  have hlt : ∀ w, w % q < q := fun w => Nat.mod_lt w hqpos
  have hbor_iff : n % q < u % q ↔ n % q < v % q := by
    unfold bor at hbor
    change (if n % q < u % q then 1 else 0) = (if n % q < v % q then 1 else 0) at hbor
    by_cases h1 : n % q < u % q <;> by_cases h2 : n % q < v % q <;> simp [h1, h2] at hbor ⊢
  unfold bor
  have hiff : n % 2 ^ j < u % 2 ^ j ↔ n % 2 ^ j < v % 2 ^ j := by
    rw [hmod n, hmod u, hmod v, hdiv]
    have hnu := hlt n; have hu := hlt u; have hv := hlt v
    constructor <;> intro h
    · by_cases hqeq : (n / q) % 2 ^ (j - ν1) = (v / q) % 2 ^ (j - ν1)
      · rw [hqeq] at h ⊢
        have : n % q < u % q := by nlinarith
        have : n % q < v % q := hbor_iff.1 this
        linarith
      · have hltq : (n / q) % 2 ^ (j - ν1) < (v / q) % 2 ^ (j - ν1) := by
          by_contra hge
          have hgt : (v / q) % 2 ^ (j - ν1) + 1 ≤ (n / q) % 2 ^ (j - ν1) := by omega
          have hmul : q * ((v / q) % 2 ^ (j - ν1) + 1) ≤ q * ((n / q) % 2 ^ (j - ν1)) := Nat.mul_le_mul_left q hgt
          rw [mul_add, mul_one] at hmul; omega
        have hgt : (n / q) % 2 ^ (j - ν1) + 1 ≤ (v / q) % 2 ^ (j - ν1) := by omega
        have hmul : q * ((n / q) % 2 ^ (j - ν1) + 1) ≤ q * ((v / q) % 2 ^ (j - ν1)) := Nat.mul_le_mul_left q hgt
        rw [mul_add, mul_one] at hmul; omega
    · by_cases hqeq : (n / q) % 2 ^ (j - ν1) = (v / q) % 2 ^ (j - ν1)
      · rw [hqeq] at h ⊢
        have : n % q < v % q := by nlinarith
        have : n % q < u % q := hbor_iff.2 this
        linarith
      · have hltq : (n / q) % 2 ^ (j - ν1) < (v / q) % 2 ^ (j - ν1) := by
          by_contra hge
          have hgt : (v / q) % 2 ^ (j - ν1) + 1 ≤ (n / q) % 2 ^ (j - ν1) := by omega
          have hmul : q * ((v / q) % 2 ^ (j - ν1) + 1) ≤ q * ((n / q) % 2 ^ (j - ν1)) := Nat.mul_le_mul_left q hgt
          rw [mul_add, mul_one] at hmul; omega
        have hgt : (n / q) % 2 ^ (j - ν1) + 1 ≤ (v / q) % 2 ^ (j - ν1) := by omega
        have hmul : q * ((n / q) % 2 ^ (j - ν1) + 1) ≤ q * ((v / q) % 2 ^ (j - ν1)) := Nat.mul_le_mul_left q hgt
        rw [mul_add, mul_one] at hmul; omega
  by_cases h1 : n % 2 ^ j < u % 2 ^ j <;> by_cases h2 : n % 2 ^ j < v % 2 ^ j
  · simp [h1, h2]
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · simp [h1, h2]

/-- `Fw n ν1 μ2 c u` depends only on `u / 2^ν1` (for `u < 2^μ2`) and `bor n ν1 u`. -/
theorem Fw_eq_of_div_and_bor (n ν1 μ2 : ℕ) (hνμ : ν1 ≤ μ2) (c : ℤ) (u v : ℕ)
    (hdiv : u / 2 ^ ν1 = v / 2 ^ ν1) (hbor : bor n ν1 u = bor n ν1 v) :
    Fw n ν1 μ2 c u = Fw n ν1 μ2 c v := by
  unfold Fw Vl
  set N0 := 2 ^ μ2
  set q := 2 ^ ν1
  set u' := (((u : ℤ) + (q : ℤ) * c) % (N0 : ℤ)).toNat
  set v' := (((v : ℤ) + (q : ℤ) * c) % (N0 : ℤ)).toNat
  have hqpos : 0 < q := by positivity
  have hN0pos : 0 < N0 := by positivity
  have hqN0 : q ∣ N0 := pow_dvd_pow 2 hνμ
  have hmod_shift : ∀ w : ℕ, ((((w : ℤ) + (q : ℤ) * c) % (N0 : ℤ)).toNat) % q = w % q := by
    intro w
    have hnn : 0 ≤ ((w : ℤ) + (q : ℤ) * c) % (N0 : ℤ) := Int.emod_nonneg _ (by omega)
    have h1 : ((((w : ℤ) + (q : ℤ) * c) % (N0 : ℤ)).toNat : ℤ) =
        ((w : ℤ) + (q : ℤ) * c) % (N0 : ℤ) := Int.toNat_of_nonneg hnn
    have hqN0Z : (q : ℤ) ∣ (N0 : ℤ) := Int.natCast_dvd_natCast.2 hqN0
    have h2 : (((((w : ℤ) + (q : ℤ) * c) % (N0 : ℤ)).toNat : ℤ)) % (q : ℤ) = (w : ℤ) % (q : ℤ) := by
      rw [h1, Int.emod_emod_of_dvd _ hqN0Z, Int.add_mul_emod_self_left]
    exact_mod_cast h2
  have hdiv_shift : u' / q = v' / q := by
    have hnn_u : 0 ≤ ((u : ℤ) + (q : ℤ) * c) % (N0 : ℤ) := Int.emod_nonneg _ (by omega)
    have hnn_v : 0 ≤ ((v : ℤ) + (q : ℤ) * c) % (N0 : ℤ) := Int.emod_nonneg _ (by omega)
    have hu'Z : (u' : ℤ) = ((u : ℤ) + (q : ℤ) * c) % (N0 : ℤ) := Int.toNat_of_nonneg hnn_u
    have hv'Z : (v' : ℤ) = ((v : ℤ) + (q : ℤ) * c) % (N0 : ℤ) := Int.toNat_of_nonneg hnn_v
    have hQ : N0 = q * 2 ^ (μ2 - ν1) := by rw [← pow_add, show ν1 + (μ2 - ν1) = μ2 by omega]
    -- Write `u = u % q + q * (u / q)` and `v = v % q + q * (v / q)`
    have hdiv_eq : ∀ w : ℕ, ((((w : ℤ) + (q : ℤ) * c) % (N0 : ℤ)).toNat) / q =
        ((((w / q : ℕ) : ℤ) + c) % (2 ^ (μ2 - ν1) : ℤ)).toNat := by
      intro w
      set r := w % q
      set k := w / q
      have hw : (w : ℤ) = (r : ℤ) + (q : ℤ) * (k : ℤ) := by
        have h1 : q * k + r = w := Nat.div_add_mod w q
        have h2 : w = r + q * k := by omega
        exact_mod_cast h2
      set M := (2 ^ (μ2 - ν1) : ℤ)
      have hN0M : (N0 : ℤ) = (q : ℤ) * M := by simp only [M]; exact_mod_cast hQ
      have hMpos : 0 < M := by positivity
      set m := ((k : ℤ) + c) % M
      set d := ((k : ℤ) + c) / M
      have hm0 : 0 ≤ m := Int.emod_nonneg _ hMpos.ne'
      have hmM : m < M := Int.emod_lt_of_pos _ hMpos
      have hkc : (k : ℤ) + c = m + M * d := by
        have := Int.emod_add_mul_ediv ((k : ℤ) + c) M; linarith
      have hmodN : ((w : ℤ) + (q : ℤ) * c) % (N0 : ℤ) = (r : ℤ) + (q : ℤ) * m := by
        have hrew : (w : ℤ) + (q : ℤ) * c = ((r : ℤ) + (q : ℤ) * m) + (N0 : ℤ) * d := by
          rw [hw, hN0M]; linear_combination (q : ℤ) * hkc
        rw [hrew, Int.add_mul_emod_self_left, Int.emod_eq_of_lt]
        · have : 0 ≤ (r : ℤ) := by positivity
          have : 0 ≤ (q : ℤ) * m := by positivity
          linarith
        · have hrq : (r : ℤ) < (q : ℤ) := by exact_mod_cast Nat.mod_lt w hqpos
          rw [hN0M]; nlinarith
      have hnn' : 0 ≤ ((w : ℤ) + (q : ℤ) * c) % (N0 : ℤ) := Int.emod_nonneg _ (by omega)
      have hnat : (((w : ℤ) + (q : ℤ) * c) % (N0 : ℤ)).toNat = r + q * m.toNat := by
        have : ((((w : ℤ) + (q : ℤ) * c) % (N0 : ℤ)).toNat : ℤ) = (r : ℤ) + (q : ℤ) * (m.toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hnn', hmodN, Int.toNat_of_nonneg hm0]
        exact_mod_cast this
      rw [hnat, Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt (Nat.mod_lt w hqpos), zero_add]
    rw [hdiv_eq u, hdiv_eq v, hdiv]
  have hbor_u' : bor n ν1 u' = bor n ν1 u := bor_eq_of_mod_eq n ν1 u' u (hmod_shift u)
  have hbor_v' : bor n ν1 v' = bor n ν1 v := bor_eq_of_mod_eq n ν1 v' v (hmod_shift v)
  -- Split `Ico 1 μ2` into `Ico 1 ν1` (cancels in `Vl * Vl`) and `Ico ν1 μ2` (equal termwise!)
  have hcancel : ∀ w w' : ℕ, (∀ j ∈ Ico 1 ν1, bor n j w' = bor n j w) →
      ((-1 : ℂ) ^ (∑ j ∈ Ico 1 μ2, bor n j w')) * ((-1 : ℂ) ^ (∑ j ∈ Ico 1 μ2, bor n j w)) =
        (-1 : ℂ) ^ (∑ j ∈ Ico (max 1 ν1) μ2, (bor n j w' + bor n j w)) := by
    intro w w' hlow
    rw [← pow_add, ← sum_add_distrib]
    by_cases hν0 : ν1 = 0
    · simp [hν0]
    · have h1ν : 1 ≤ ν1 := by omega
      rw [max_eq_right h1ν]
      have hspl : Ico 1 μ2 = Ico 1 ν1 ∪ Ico ν1 μ2 := by
        ext j; simp only [mem_Ico, mem_union]; omega
      rw [hspl, sum_union (by rw [disjoint_left]; intro j h1 h2; simp only [mem_Ico] at h1 h2; omega)]
      rw [pow_add]
      have heven : (-1 : ℂ) ^ (∑ j ∈ Ico 1 ν1, (bor n j w' + bor n j w)) = 1 := by
        have h2 : ∑ j ∈ Ico 1 ν1, (bor n j w' + bor n j w) = 2 * ∑ j ∈ Ico 1 ν1, bor n j w := by
          rw [mul_sum]; apply sum_congr rfl; intro j hj; rw [hlow j hj]; ring
        rw [h2, pow_mul]; norm_num
      rw [heven, one_mul]
  have hlow_u : ∀ j ∈ Ico 1 ν1, bor n j u' = bor n j u := by
    intro j hj
    have hjν : j ≤ ν1 := by simp only [mem_Ico] at hj; omega
    apply bor_eq_of_mod_eq
    have h1 := hmod_shift u
    have hd : 2 ^ j ∣ q := pow_dvd_pow 2 hjν
    calc u' % 2 ^ j = (u' % q) % 2 ^ j := (Nat.mod_mod_of_dvd u' hd).symm
      _ = (u % q) % 2 ^ j := by rw [h1]
      _ = u % 2 ^ j := Nat.mod_mod_of_dvd u hd
  have hlow_v : ∀ j ∈ Ico 1 ν1, bor n j v' = bor n j v := by
    intro j hj
    have hjν : j ≤ ν1 := by simp only [mem_Ico] at hj; omega
    apply bor_eq_of_mod_eq
    have h1 := hmod_shift v
    have hd : 2 ^ j ∣ q := pow_dvd_pow 2 hjν
    calc v' % 2 ^ j = (v' % q) % 2 ^ j := (Nat.mod_mod_of_dvd v' hd).symm
      _ = (v % q) % 2 ^ j := by rw [h1]
      _ = v % 2 ^ j := Nat.mod_mod_of_dvd v hd
  change ((-1 : ℂ) ^ (∑ j ∈ Ico 1 μ2, bor n j u')) * ((-1 : ℂ) ^ (∑ j ∈ Ico 1 μ2, bor n j u)) =
      ((-1 : ℂ) ^ (∑ j ∈ Ico 1 μ2, bor n j v')) * ((-1 : ℂ) ^ (∑ j ∈ Ico 1 μ2, bor n j v))
  rw [hcancel u u' hlow_u, hcancel v v' hlow_v]
  congr 1
  apply sum_congr rfl; intro j hj
  have hjν : ν1 ≤ j := by simp only [mem_Ico] at hj; omega
  rw [bor_ge_eq_of_div_and_bor n ν1 j u' v' hjν hdiv_shift (by rw [hbor_u', hbor_v', hbor]),
      bor_ge_eq_of_div_and_bor n ν1 j u v hjν hdiv hbor]

/-- If `dn(y / 2^ν1) > 2^{-ρ}` and `dn((y - n) / 2^ν1) > 2^{-ρ}`, then `Fw n ν1 μ2 c` is
constant on `(y - T, y + T)` mod `2^μ2` for `T = 2^{ν1 - ρ}`. -/
theorem Fw_const_near (n ν1 μ2 ρ : ℕ) (hνμ : ν1 ≤ μ2) (hρ : 2 ≤ ρ) (hρν : ρ ≤ ν1) (c : ℤ)
    (y : ℕ) (hy1 : (2 : ℝ)⁻¹ ^ ρ < dn ((y : ℝ) / 2 ^ ν1))
    (hy2 : (2 : ℝ)⁻¹ ^ ρ < dn (((y : ℤ) - n : ℝ) / 2 ^ ν1))
    (t : ℕ) (ht : t < 2 ^ μ2) (htT : t < 2 ^ (ν1 - ρ) ∨ 2 ^ μ2 - t < 2 ^ (ν1 - ρ)) :
    Fw n ν1 μ2 c ((y % 2 ^ μ2 + 2 ^ μ2 - t) % 2 ^ μ2) = Fw n ν1 μ2 c (y % 2 ^ μ2) := by
  set N0 := 2 ^ μ2
  set q := 2 ^ ν1
  set T := 2 ^ (ν1 - ρ)
  have hqpos : 0 < q := by positivity
  have hqposR : (0 : ℝ) < q := by positivity
  have hTmul : T * 2 ^ ρ = q := by rw [← pow_add, show ν1 - ρ + ρ = ν1 by omega]
  have hTq : (T : ℝ) / q = (2 : ℝ)⁻¹ ^ ρ := by
    have h1 : (T : ℝ) * (2 : ℝ) ^ ρ = q := by exact_mod_cast hTmul
    rw [inv_pow, ← one_div, div_eq_div_iff hqposR.ne' (by positivity)]
    linarith
  have hqN0 : q ∣ N0 := pow_dvd_pow 2 hνμ
  set y0 := y % N0
  have hy0_mod : y0 % q = y % q := Nat.mod_mod_of_dvd y hqN0
  -- From `dn(y / q) > T / q`: `T < y % q` and `y % q + T < q`
  have hy_bounds : T < y0 % q ∧ y0 % q + T < q := by
    rw [hy0_mod]
    have hdn : dn ((y : ℝ) / q) = dn (((y % q : ℕ) : ℝ) / q) := by
      have hdecomp : (y : ℝ) / q = ((y % q : ℕ) : ℝ) / q + ((y / q : ℕ) : ℤ) := by
        have h1 : y = y % q + q * (y / q) := by have := Nat.div_add_mod y q; omega
        have h2 : (y : ℝ) = ((y % q : ℕ) : ℝ) + (q : ℝ) * ((y / q : ℕ) : ℝ) := by exact_mod_cast h1
        have hqne : (q : ℝ) ≠ 0 := hqposR.ne'
        rw [h2, Int.cast_natCast]; field_simp
      rw [hdecomp, dn_add_int]
    have hqR : (q : ℝ) = (2 : ℝ) ^ ν1 := by simp [q]
    rw [← hqR] at hy1
    rw [hdn, dn_of_div_eq_min q (y % q) (by omega) (Nat.mod_lt y hqpos), lt_min_iff, ← hTq] at hy1
    rw [div_lt_div_iff_of_pos_right hqposR, div_lt_div_iff_of_pos_right hqposR] at hy1
    have h1 : T < y % q := by exact_mod_cast hy1.1
    have h2 : T < q - y % q := by exact_mod_cast hy1.2
    omega
  -- Signed shift `δ` with `|δ| < T`
  set z := (y0 + N0 - t) % N0
  have hz_eq : ∃ δ : ℤ, -((T : ℤ) - 1) ≤ δ ∧ δ ≤ (T : ℤ) - 1 ∧ (z : ℤ) = (y0 : ℤ) + δ := by
    rcases htT with h1 | h2
    · refine ⟨-(t : ℤ), by omega, by omega, ?_⟩
      have hty0 : t ≤ y0 := by
        have : y0 % q ≤ y0 := Nat.mod_le y0 q
        omega
      have hz1 : y0 + N0 - t = (y0 - t) + N0 := by omega
      have hz2 : z = y0 - t := by
        have hltN : y0 - t < N0 := by have := Nat.mod_lt y (show 0 < N0 by positivity); omega
        simp only [z]; rw [hz1, Nat.add_mod_right, Nat.mod_eq_of_lt hltN]
      rw [hz2]; omega
    · refine ⟨((N0 - t : ℕ) : ℤ), by omega, by omega, ?_⟩
      have hy0_lt : y0 + (N0 - t) < N0 := by
        -- `y0 < N0` and `y0 % q + T < q`, so `y0 + T < N0`!
        have h1 : y0 = y0 % q + q * (y0 / q) := by have := Nat.div_add_mod y0 q; omega
        have h2 : y0 / q + 1 ≤ N0 / q := by
          have : y0 < N0 := Nat.mod_lt y (by positivity)
          have h3 : N0 = q * (N0 / q) := (Nat.mul_div_cancel' hqN0).symm
          nlinarith [Nat.mod_lt y0 hqpos]
        have h3 : N0 = q * (N0 / q) := (Nat.mul_div_cancel' hqN0).symm
        nlinarith [hy_bounds.2]
      have hz1 : y0 + N0 - t = y0 + (N0 - t) := by omega
      have hz2 : z = y0 + (N0 - t) := by
        simp only [z, hz1, Nat.mod_eq_of_lt hy0_lt]
      rw [hz2]; push_cast; ring
  obtain ⟨δ, hδ1, hδ2, hzδ⟩ := hz_eq
  -- Same quotient `z / q = y0 / q` and `z % q = y0 % q + δ`
  have hy0_eq : (y0 : ℤ) = (y0 % q : ℤ) + (q : ℤ) * (y0 / q : ℤ) := by
    have h1 : y0 = y0 % q + q * (y0 / q) := by have := Nat.div_add_mod y0 q; omega
    exact_mod_cast h1
  have hdiv : z / q = y0 / q := by
    have hz_eq' : (z : ℤ) = ((y0 % q : ℤ) + δ) + (q : ℤ) * (y0 / q : ℤ) := by linarith
    have hrem1 : 0 ≤ (y0 % q : ℤ) + δ := by omega
    have hrem2 : (y0 % q : ℤ) + δ < q := by omega
    have hdivZ : (z : ℤ) / (q : ℤ) = (y0 / q : ℤ) := by
      rw [hz_eq', Int.add_mul_ediv_left _ _ (by omega : (q : ℤ) ≠ 0),
        Int.ediv_eq_zero_of_lt hrem1 hrem2, zero_add]
    exact_mod_cast hdivZ
  have hzmod : (z % q : ℤ) = (y0 % q : ℤ) + δ := by
    have hz_eq' : (z : ℤ) = (z % q : ℤ) + (q : ℤ) * (y0 / q : ℤ) := by
      have h1 : z = z % q + q * (y0 / q) := by
        have := Nat.div_add_mod z q; rw [hdiv] at this; omega
      exact_mod_cast h1
    linarith
  -- Same borrow `bor n ν1 z = bor n ν1 y0` from `hy2 : dn((y - n)/q) > T/q`
  have hbor : bor n ν1 z = bor n ν1 y0 := by
    -- `|(y0 % q - n % q)| ≥ T` (otherwise `dn((y - n)/q) ≤ |y0 % q - n % q| / q < T / q`!)
    have hsep : T ≤ ((y0 % q : ℤ) - (n % q : ℤ)).natAbs := by
      by_contra hlt
      push Not at hlt
      set diff : ℤ := (y0 % q : ℤ) - (n % q : ℤ)
      have hdn_le : dn (((y : ℤ) - n : ℝ) / q) ≤ (diff.natAbs : ℝ) / q := by
        have hdvd : (q : ℤ) ∣ (((y : ℤ) - n) - diff) := by
          have hy' : (y : ℤ) % (q : ℤ) = (y0 % q : ℤ) := by exact_mod_cast hy0_mod.symm
          have hn' : (n : ℤ) % (q : ℤ) = (n % q : ℤ) := by exact_mod_cast rfl
          have h1 : (((y : ℤ) - n) - diff) % (q : ℤ) = 0 := by
            simp only [diff]
            have ha : ((y : ℤ) - n) % (q : ℤ) = ((y0 % q : ℤ) - (n % q : ℤ)) % (q : ℤ) := by
              rw [Int.sub_emod, hy', hn', ← Int.sub_emod]
            rw [Int.sub_emod, ha, sub_self, Int.zero_emod]
          exact Int.dvd_iff_emod_eq_zero.2 h1
        obtain ⟨k, hk⟩ := hdvd
        have harg : (((y : ℤ) - n : ℝ) / q) = (diff : ℝ) / q + (k : ℤ) := by
          have hkR : ((y : ℤ) - n : ℝ) - (diff : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
          have hqne : (q : ℝ) ≠ 0 := hqposR.ne'
          have hadd : ((y : ℤ) - n : ℝ) = (diff : ℝ) + (q : ℝ) * (k : ℝ) := by linarith
          push_cast at hadd ⊢; rw [hadd]; field_simp
        rw [harg, dn_add_int]
        have hle : dn ((diff : ℝ) / q) ≤ |(diff : ℝ) / q| := by
          unfold dn
          have hdiff_half : |(diff : ℝ) / q| < 1 / 2 := by
            rw [abs_div, abs_of_pos hqposR, div_lt_div_iff₀ hqposR (by norm_num)]
            have hT2 : 2 * T ≤ q := by
              calc 2 * T ≤ 2 ^ ρ * T := Nat.mul_le_mul_right T (by
                    calc 2 = 2 ^ 1 := by norm_num
                      _ ≤ 2 ^ ρ := Nat.pow_le_pow_right (by norm_num) (by omega))
                _ = q := by rw [mul_comm, hTmul]
            have h1 : (diff.natAbs : ℝ) < T := by exact_mod_cast hlt
            have h2 : |(diff : ℝ)| = (diff.natAbs : ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
            have h3 : (2 * T : ℝ) ≤ q := by exact_mod_cast hT2
            linarith
          have habs := abs_lt.1 hdiff_half
          have hr : round ((diff : ℝ) / q) = 0 := by
            rw [round_eq, Int.floor_eq_iff]; norm_num; constructor <;> linarith
          rw [hr]; simp
        refine hle.trans (le_of_eq ?_)
        rw [abs_div, abs_of_pos hqposR]
        congr 1
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have hltR : (diff.natAbs : ℝ) / q < (T : ℝ) / q :=
        div_lt_div_of_pos_right (by exact_mod_cast hlt) hqposR
      rw [hTq] at hltR
      have hqR : (q : ℝ) = (2 : ℝ) ^ ν1 := by simp [q]
      rw [← hqR] at hy2
      linarith
    unfold bor
    have hiff : n % q < z % q ↔ n % q < y0 % q := by
      have : (T : ℤ) ≤ |(y0 % q : ℤ) - (n % q : ℤ)| := by
        have h1 : (T : ℤ) ≤ (((y0 % q : ℤ) - (n % q : ℤ)).natAbs : ℤ) := by exact_mod_cast hsep
        rwa [Int.natCast_natAbs] at h1
      rcases le_or_gt (n % q : ℤ) (y0 % q : ℤ) with h | h
      · rw [abs_of_nonneg (by omega)] at this
        constructor <;> intro _ <;> omega
      · rw [abs_of_nonpos (by omega)] at this
        constructor <;> intro h' <;> omega
    by_cases h1 : n % q < z % q <;> by_cases h2 : n % q < y0 % q
    · rw [if_pos h1, if_pos h2]
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · rw [if_neg h1, if_neg h2]
  exact Fw_eq_of_div_and_bor n ν1 μ2 hνμ c z y0 hdiv hbor

/-! ## Part 2: Step 1 of Lemma `pviv-lem:typeII` (Cauchy–Schwarz in `b` + van der Corput in `a`) -/

/-- **Step 1 of Lemma `pviv-lem:typeII`**: Cauchy–Schwarz in `b`, van der Corput in `a` along
step `d` and length `R`, interchange, Cauchy–Schwarz in `(r, a)`, and square. -/
theorem typeII_step1 (A B R d x : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hR : 1 ≤ R) (hdR : d * R ≤ A)
    (α β f : ℕ → ℂ) (hf : ∀ u, ‖f u‖ ≤ 1) :
    ‖∑ a ∈ Ioc A (2 * A), α a *
        ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), β b * f (a * b)‖ ^ 4 ≤
      8 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 / (R : ℝ) ^ 2 *
          (∑ b ∈ Ioc B (2 * B), ‖β b‖ ^ 2) ^ 2 * (∑ a ∈ Ioc A (2 * A), ‖α a‖ ^ 2) ^ 2 +
      32 * (A : ℝ) ^ 2 / (R : ℝ) *
          (∑ b ∈ Ioc B (2 * B), ‖β b‖ ^ 2) ^ 2 * (∑ a ∈ Ioc A (2 * A), ‖α a‖ ^ 4) *
          ∑ r ∈ Ico 1 R, ∑ a ∈ Ioc A (2 * A),
            ‖∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
              f (a * b + b * d * r) * conj (f (a * b))‖ ^ 2 := by
  set SII := ∑ a ∈ Ioc A (2 * A), α a *
      ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), β b * f (a * b)
  set B2 := ∑ b ∈ Ioc B (2 * B), ‖β b‖ ^ 2
  set A2 := ∑ a ∈ Ioc A (2 * A), ‖α a‖ ^ 2
  set A4 := ∑ a ∈ Ioc A (2 * A), ‖α a‖ ^ 4
  set Isum := ∑ r ∈ Ico 1 R, ∑ a ∈ Ioc A (2 * A),
      ‖∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
        f (a * b + b * d * r) * conj (f (a * b))‖ ^ 2
  have hB2 : 0 ≤ B2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hA2 : 0 ≤ A2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hA4 : 0 ≤ A4 := sum_nonneg (fun _ _ => by positivity)
  have hIsum : 0 ≤ Isum := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  -- Swap sums in `SII`: `SII = ∑ b ∈ Ioc B (2B), β b * ∑ a ∈ I_b, α a * f(ab)`
  have hswap : SII = ∑ b ∈ Ioc B (2 * B), β b *
      ∑ a ∈ (Ioc A (2 * A)).filter (fun a => a * b ≤ x), α a * f (a * b) := by
    simp only [SII]
    simp_rw [mul_sum, ← mul_assoc]
    trans ∑ a ∈ Ioc A (2 * A), ∑ b ∈ Ioc B (2 * B),
        if a * b ≤ x then α a * β b * f (a * b) else 0
    · apply sum_congr rfl; intro a _
      rw [sum_filter]
    · rw [sum_comm]
      apply sum_congr rfl; intro b _
      rw [sum_filter]
      apply sum_congr rfl; intro a _
      split_ifs <;> ring
  -- Cauchy–Schwarz in `b`
  have hCS_b : ‖SII‖ ^ 2 ≤ B2 * ∑ b ∈ Ioc B (2 * B),
      ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => a * b ≤ x), α a * f (a * b)‖ ^ 2 := by
    rw [hswap]
    have h1 : ‖∑ b ∈ Ioc B (2 * B), β b *
          ∑ a ∈ (Ioc A (2 * A)).filter (fun a => a * b ≤ x), α a * f (a * b)‖ ≤
        ∑ b ∈ Ioc B (2 * B), ‖β b‖ *
          ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => a * b ≤ x), α a * f (a * b)‖ :=
      (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl (fun b _ => norm_mul _ _)))
    calc ‖∑ b ∈ Ioc B (2 * B), β b *
            ∑ a ∈ (Ioc A (2 * A)).filter (fun a => a * b ≤ x), α a * f (a * b)‖ ^ 2
        ≤ (∑ b ∈ Ioc B (2 * B), ‖β b‖ *
            ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => a * b ≤ x), α a * f (a * b)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ B2 * ∑ b ∈ Ioc B (2 * B),
            ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => a * b ≤ x), α a * f (a * b)‖ ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
  -- Van der Corput in `a` for each `b`
  set w : ℕ → ℤ → ℂ := fun b k =>
    if A < k ∧ k ≤ 2 * A ∧ k.toNat * b ≤ x then α k.toNat * f (k.toNat * b) else 0
  have hvdc : ∀ b ∈ Ioc B (2 * B),
      ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => a * b ≤ x), α a * f (a * b)‖ ^ 2 ≤
        2 * (A : ℝ) / R * (∑ k ∈ Ico ((A : ℤ) + 1) ((A : ℤ) + 1 + A), ‖w b k‖ ^ 2 +
          2 * ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
            (∑ k ∈ Ico ((A : ℤ) + 1) ((A : ℤ) + 1 + A), w b (k + d * r) * conj (w b k)).re) := by
    intro b _
    have hEq : ∑ a ∈ (Ioc A (2 * A)).filter (fun a => a * b ≤ x), α a * f (a * b) =
        ∑ k ∈ Ico ((A : ℤ) + 1) ((A : ℤ) + 1 + A), w b k := by
      rw [sum_filter]
      apply Finset.sum_bij (fun (a : ℕ) _ => (a : ℤ))
      · intro a ha; simp only [mem_Ioc, mem_Ico] at ha ⊢; omega
      · intro a1 _ a2 _ h; omega
      · intro k hk; simp only [mem_Ico] at hk
        refine ⟨k.toNat, by simp only [mem_Ioc]; omega, by omega⟩
      · intro a ha
        simp only [mem_Ioc] at ha
        simp only [w, Int.toNat_natCast]
        by_cases hax : a * b ≤ x
        · rw [if_pos hax, if_pos ⟨by omega, by omega, hax⟩]
        · rw [if_neg hax, if_neg (by omega)]
    rw [hEq]
    have hw0 : ∀ k, k ∉ Ico ((A : ℤ) + 1) ((A : ℤ) + 1 + A) → w b k = 0 := by
      intro k hk; simp only [mem_Ico] at hk; simp only [w]; rw [if_neg (by omega)]
    exact lemma_wg15_V (w b) ((A : ℤ) + 1) A d R hR hdR hw0
  -- Sum over `b`
  have hsum_b : ∑ b ∈ Ioc B (2 * B),
      ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => a * b ≤ x), α a * f (a * b)‖ ^ 2 ≤
      2 * (A : ℝ) / R * (B * A2 + 2 * Real.sqrt ((R : ℝ) * A4) * Real.sqrt Isum) := by
    have h1 := sum_le_sum hvdc
    rw [← mul_sum, sum_add_distrib, ← mul_sum] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    -- Diagonal `r = 0`: `∑_b ∑_k ‖w b k‖^2 ≤ B * A2`
    have hdiag : ∑ b ∈ Ioc B (2 * B), ∑ k ∈ Ico ((A : ℤ) + 1) ((A : ℤ) + 1 + A), ‖w b k‖ ^ 2 ≤
        (B : ℝ) * A2 := by
      calc ∑ b ∈ Ioc B (2 * B), ∑ k ∈ Ico ((A : ℤ) + 1) ((A : ℤ) + 1 + A), ‖w b k‖ ^ 2
          ≤ ∑ _b ∈ Ioc B (2 * B), A2 := by
            apply sum_le_sum; intro b _
            have hbi : ∑ k ∈ Ico ((A : ℤ) + 1) ((A : ℤ) + 1 + A), ‖w b k‖ ^ 2 =
                ∑ a ∈ Ioc A (2 * A), ‖w b a‖ ^ 2 := by
              apply Finset.sum_bij (fun k _ => k.toNat)
              · intro k hk; simp only [mem_Ico, mem_Ioc] at hk ⊢; omega
              · intro k1 hk1 k2 hk2 h; simp only [mem_Ico] at hk1 hk2; omega
              · intro a ha; simp only [mem_Ioc] at ha
                refine ⟨(a : ℤ), by simp only [mem_Ico]; omega, by omega⟩
              · intro k hk; simp only [mem_Ico] at hk; rw [Int.toNat_of_nonneg (by omega)]
            rw [hbi]
            apply sum_le_sum; intro a ha
            simp only [w, Int.toNat_natCast]
            split_ifs
            · rw [norm_mul, mul_pow]
              exact mul_le_of_le_one_right (sq_nonneg _) (by
                have := hf (a * b); nlinarith [norm_nonneg (f (a * b))])
            · simp [sq_nonneg]
        _ = (B : ℝ) * A2 := by simp [Nat.card_Ioc, show 2 * B - B = B by omega]
    -- Off-diagonal `1 ≤ r < R`: swap `∑_b` and `∑_r`, then swap `∑_b` and `∑_k`
    have hoff : ∑ b ∈ Ioc B (2 * B), ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
          (∑ k ∈ Ico ((A : ℤ) + 1) ((A : ℤ) + 1 + A), w b (k + d * r) * conj (w b k)).re ≤
        Real.sqrt ((R : ℝ) * A4) * Real.sqrt Isum := by
      rw [sum_comm]
      calc ∑ r ∈ Ico 1 R, ∑ b ∈ Ioc B (2 * B), (1 - (r : ℝ) / R) *
            (∑ k ∈ Ico ((A : ℤ) + 1) ((A : ℤ) + 1 + A), w b (k + d * r) * conj (w b k)).re
          = ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
              (∑ b ∈ Ioc B (2 * B), ∑ k ∈ Ico ((A : ℤ) + 1) ((A : ℤ) + 1 + A),
                w b (k + d * r) * conj (w b k)).re := by
            apply sum_congr rfl; intro r _
            rw [← mul_sum, Complex.re_sum]
        _ ≤ ∑ r ∈ Ico 1 R, ‖∑ b ∈ Ioc B (2 * B), ∑ k ∈ Ico ((A : ℤ) + 1) ((A : ℤ) + 1 + A),
              w b (k + d * r) * conj (w b k)‖ := by
            apply sum_le_sum; intro r hr
            have hr' := mem_Ico.1 hr
            have h1 : 0 ≤ 1 - (r : ℝ) / R := by
              have : (r : ℝ) / R ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hr'.2.le
              linarith
            have h2 : 1 - (r : ℝ) / R ≤ 1 := by
              have : 0 ≤ (r : ℝ) / R := by positivity
              linarith
            calc (1 - (r : ℝ) / R) * (∑ b ∈ Ioc B (2 * B), ∑ k ∈ Ico ((A : ℤ) + 1) ((A : ℤ) + 1 + A),
                    w b (k + d * r) * conj (w b k)).re
                ≤ (1 - (r : ℝ) / R) * ‖∑ b ∈ Ioc B (2 * B), ∑ k ∈ Ico ((A : ℤ) + 1) ((A : ℤ) + 1 + A),
                    w b (k + d * r) * conj (w b k)‖ :=
                  mul_le_mul_of_nonneg_left (Complex.re_le_norm _) h1
              _ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
              _ = _ := one_mul _
        _ ≤ ∑ r ∈ Ico 1 R, ∑ a ∈ Ioc A (2 * A),
              (if a + d * r ≤ 2 * A then ‖α (a + d * r)‖ * ‖α a‖ else 0) *
                ‖∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
                  f (a * b + b * d * r) * conj (f (a * b))‖ := by
            apply sum_le_sum; intro r hr
            rw [sum_comm]
            have hreidx : ∑ k ∈ Ico ((A : ℤ) + 1) ((A : ℤ) + 1 + A),
                ∑ b ∈ Ioc B (2 * B), w b (k + d * r) * conj (w b k) =
                ∑ a ∈ Ioc A (2 * A),
                  (if a + d * r ≤ 2 * A then α (a + d * r) * conj (α a) else 0) *
                    ∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
                      f (a * b + b * d * r) * conj (f (a * b)) := by
              apply Finset.sum_bij (fun k _ => k.toNat)
              · intro k hk; simp only [mem_Ico, mem_Ioc] at hk ⊢; omega
              · intro k1 hk1 k2 hk2 h; simp only [mem_Ico] at hk1 hk2; omega
              · intro a ha; simp only [mem_Ioc] at ha
                refine ⟨(a : ℤ), by simp only [mem_Ico]; omega, by omega⟩
              · intro k hk
                simp only [mem_Ico] at hk
                set a := k.toNat
                have ha : A < a ∧ a ≤ 2 * A := by omega
                have hk_eq : k = (a : ℤ) := by omega
                rw [hk_eq]
                by_cases hadr : a + d * r ≤ 2 * A
                · rw [if_pos hadr, mul_sum, sum_filter]
                  apply sum_congr rfl; intro b _
                  simp only [w]
                  have htoNat : ((a : ℤ) + (d : ℤ) * (r : ℤ)).toNat = a + d * r := by omega
                  rw [htoNat, Int.toNat_natCast]
                  by_cases hbx : (a + d * r) * b ≤ x
                  · have habx : a * b ≤ x := Nat.le_trans (Nat.mul_le_mul_right b (by omega)) hbx
                    rw [if_pos hbx, if_pos ⟨by omega, by omega, hbx⟩, if_pos ⟨by omega, by omega, habx⟩]
                    simp only [conj, map_mul]; rw [show (a + d * r) * b = a * b + b * d * r by ring]; ring
                  · rw [if_neg hbx, if_neg (by omega), zero_mul]
                · rw [if_neg hadr, zero_mul]
                  apply sum_eq_zero; intro b _
                  simp only [w]; rw [if_neg (by omega), zero_mul]
            rw [hreidx]
            refine (norm_sum_le _ _).trans (sum_le_sum (fun a _ => ?_))
            rw [norm_mul]
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            split_ifs
            · rw [norm_mul, Complex.norm_conj]
            · simp
        _ ≤ Real.sqrt (∑ r ∈ Ico 1 R, ∑ a ∈ Ioc A (2 * A),
              (if a + d * r ≤ 2 * A then ‖α (a + d * r)‖ * ‖α a‖ else 0) ^ 2) *
            Real.sqrt Isum := by
            -- Cauchy–Schwarz over `(r, a) ∈ Ico 1 R ×ˢ Ioc A (2 * A)`
            have hCS := sum_mul_sq_le_sq_mul_sq ((Ico 1 R) ×ˢ (Ioc A (2 * A)))
              (fun p => if p.2 + d * p.1 ≤ 2 * A then ‖α (p.2 + d * p.1)‖ * ‖α p.2‖ else 0)
              (fun p => ‖∑ b ∈ (Ioc B (2 * B)).filter (fun b => (p.2 + d * p.1) * b ≤ x),
                f (p.2 * b + b * d * p.1) * conj (f (p.2 * b))‖)
            rw [sum_product, sum_product, sum_product] at hCS
            have hnn : 0 ≤ ∑ r ∈ Ico 1 R, ∑ a ∈ Ioc A (2 * A),
                (if a + d * r ≤ 2 * A then ‖α (a + d * r)‖ * ‖α a‖ else 0) *
                  ‖∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
                    f (a * b + b * d * r) * conj (f (a * b))‖ :=
              sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => mul_nonneg (by split_ifs <;> positivity) (norm_nonneg _)))
            have hsq := Real.sqrt_le_sqrt hCS
            rwa [Real.sqrt_sq hnn, Real.sqrt_mul (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)))] at hsq
        _ ≤ Real.sqrt ((R : ℝ) * A4) * Real.sqrt Isum := by
            apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
            apply Real.sqrt_le_sqrt
            -- `∑_{1 ≤ r < R} ∑_{a} (if a+dr ≤ 2A then ‖α(a+dr)‖² ‖α(a)‖² else 0) ≤ R * A4`
            calc ∑ r ∈ Ico 1 R, ∑ a ∈ Ioc A (2 * A),
                  (if a + d * r ≤ 2 * A then ‖α (a + d * r)‖ * ‖α a‖ else 0) ^ 2
                ≤ ∑ _r ∈ Ico 1 R, A4 := by
                  apply sum_le_sum; intro r _
                  have hhalf : ∑ a ∈ Ioc A (2 * A),
                      (if a + d * r ≤ 2 * A then ‖α (a + d * r)‖ * ‖α a‖ else 0) ^ 2 ≤
                      (1 / 2 : ℝ) * (∑ a ∈ Ioc A (2 * A), (if a + d * r ≤ 2 * A then ‖α (a + d * r)‖ ^ 4 else 0) +
                        ∑ a ∈ Ioc A (2 * A), ‖α a‖ ^ 4) := by
                    rw [← sum_add_distrib, mul_sum]
                    apply sum_le_sum; intro a _
                    split_ifs
                    · have hsq0 : 0 ≤ (‖α (a + d * r)‖ ^ 2 - ‖α a‖ ^ 2) ^ 2 := sq_nonneg _
                      linarith [show (‖α (a + d * r)‖ * ‖α a‖) ^ 2 = ‖α (a + d * r)‖ ^ 2 * ‖α a‖ ^ 2 by ring,
                                show (‖α (a + d * r)‖ ^ 2 - ‖α a‖ ^ 2) ^ 2 =
                                  ‖α (a + d * r)‖ ^ 4 - 2 * (‖α (a + d * r)‖ ^ 2 * ‖α a‖ ^ 2) + ‖α a‖ ^ 4 by ring]
                    · simp
                  have hshift : ∑ a ∈ Ioc A (2 * A), (if a + d * r ≤ 2 * A then ‖α (a + d * r)‖ ^ 4 else 0) ≤ A4 := by
                    rw [← sum_filter]
                    have hinj : Set.InjOn (fun a => a + d * r) (((Ioc A (2 * A)).filter (fun a => a + d * r ≤ 2 * A)) : Set ℕ) := by
                      intro a1 _ a2 _ h; exact Nat.add_right_cancel h
                    rw [← Finset.sum_image (f := fun a => ‖α a‖ ^ 4) hinj]
                    apply sum_le_sum_of_subset_of_nonneg
                    · intro a' ha'; rw [mem_image] at ha'
                      obtain ⟨a, ha, rfl⟩ := ha'
                      simp only [mem_filter, mem_Ioc] at ha ⊢; omega
                    · intro _ _ _; positivity
                  linarith
              _ = ((R - 1 : ℕ) : ℝ) * A4 := by simp [Nat.card_Ico]
              _ ≤ (R : ℝ) * A4 := mul_le_mul_of_nonneg_right (by exact_mod_cast (show R - 1 ≤ R by omega)) hA4
    linarith
  -- Square `hCS_b` combined with `hsum_b`, using `(ξ + ζ)^2 ≤ 2 ξ^2 + 2 ζ^2`
  have hS2 : ‖SII‖ ^ 2 ≤ 2 * (A : ℝ) / R * B2 * ((B : ℝ) * A2 + 2 * Real.sqrt ((R : ℝ) * A4) * Real.sqrt Isum) := by
    calc ‖SII‖ ^ 2 ≤ B2 * ∑ b ∈ Ioc B (2 * B),
            ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => a * b ≤ x), α a * f (a * b)‖ ^ 2 := hCS_b
      _ ≤ B2 * (2 * (A : ℝ) / R * ((B : ℝ) * A2 + 2 * Real.sqrt ((R : ℝ) * A4) * Real.sqrt Isum)) :=
          mul_le_mul_of_nonneg_left hsum_b hB2
      _ = _ := by ring
  have hS4 : ‖SII‖ ^ 4 ≤ (2 * (A : ℝ) / R * B2) ^ 2 *
      ((B : ℝ) * A2 + 2 * Real.sqrt ((R : ℝ) * A4) * Real.sqrt Isum) ^ 2 := by
    calc ‖SII‖ ^ 4 = (‖SII‖ ^ 2) ^ 2 := by ring
      _ ≤ (2 * (A : ℝ) / R * B2 * ((B : ℝ) * A2 + 2 * Real.sqrt ((R : ℝ) * A4) * Real.sqrt Isum)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hS2 2
      _ = _ := by ring
  have h2sq : ((B : ℝ) * A2 + 2 * Real.sqrt ((R : ℝ) * A4) * Real.sqrt Isum) ^ 2 ≤
      2 * ((B : ℝ) * A2) ^ 2 + 8 * ((R : ℝ) * A4) * Isum := by
    have h0 : 0 ≤ ((B : ℝ) * A2 - 2 * Real.sqrt ((R : ℝ) * A4) * Real.sqrt Isum) ^ 2 := sq_nonneg _
    have hsqR : (Real.sqrt ((R : ℝ) * A4)) ^ 2 = (R : ℝ) * A4 := Real.sq_sqrt (by positivity)
    have hsqI : (Real.sqrt Isum) ^ 2 = Isum := Real.sq_sqrt hIsum
    nlinarith
  calc ‖SII‖ ^ 4
      ≤ (2 * (A : ℝ) / R * B2) ^ 2 * (2 * ((B : ℝ) * A2) ^ 2 + 8 * ((R : ℝ) * A4) * Isum) :=
        hS4.trans (mul_le_mul_of_nonneg_left h2sq (sq_nonneg _))
    _ = 8 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 / (R : ℝ) ^ 2 * B2 ^ 2 * A2 ^ 2 +
        32 * (A : ℝ) ^ 2 / (R : ℝ) * B2 ^ 2 * A4 * Isum := by
        have hRne : (R : ℝ) ≠ 0 := by positivity
        field_simp; ring

/-! ## Part 3: Step 2 of Lemma `pviv-lem:typeII` (borrow truncation `f → V_{μ2}`) -/

set_option maxHeartbeats 600000 in
/-- **Step 2 of Lemma `pviv-lem:typeII`**: replacing `f(ab + bdr) * conj(f(ab))` by
`e(ϑ bdr) * Vl n μ2 (ab + bdr) * Vl n μ2 (ab)` changes `I_sum` by at most
`48 * R * A * B^2 * L^{3/2} * 2^{-ρ/2}`. -/
theorem typeII_step2 (L n ρ σ2 μ ν x : ℕ) (ϑ : ℝ)
    (hL : 200 ≤ L) (hρ : 24 ≤ ρ) (hμ1 : 1 ≤ μ) (hν1 : 1 ≤ ν)
    (hνσ : ν ≤ σ2) (hμν_lo : σ2 + 2 * ρ + 2 ≤ μ + ν) (hμνL : μ + ν ≤ L + 1) (hE' : σ2 + ρ + 40 * ρ ≤ L) :
    let A := 2 ^ (μ - 1)
    let B := 2 ^ (ν - 1)
    let R := 2 ^ ρ
    let d := 2 ^ (σ2 - ν)
    let μ2 := σ2 + 2 * ρ + 2
    let f : ℕ → ℂ := fun u => (-1 : ℂ) ^ Cb n L u * eC (ϑ * (u : ℝ))
    |∑ r ∈ Ico 1 R, ∑ a ∈ Ioc A (2 * A),
        ‖∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
          f (a * b + b * d * r) * conj (f (a * b))‖ ^ 2 -
     ∑ r ∈ Ico 1 R, ∑ a ∈ Ioc A (2 * A),
        ‖∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
          eC (ϑ * ((b * d * r : ℕ) : ℝ)) * Vl n μ2 (a * b + b * d * r) * Vl n μ2 (a * b)‖ ^ 2| ≤
      48 * (R : ℝ) * (A : ℝ) * (B : ℝ) ^ 2 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
  intro A B R d μ2 f
  set H := 2 ^ (μ2 - ρ - 2)
  set N0 := 2 ^ μ2
  set Bad : ℕ → Prop := fun k => N0 - H ≤ k % N0 ∨ (n + N0 - k % N0) % N0 < H
  classical
  -- Pointwise: if `¬ Bad (a * b)`, then `f(ab + bdr) * conj(f(ab)) = e(ϑ bdr) * Vl(ab + bdr) * Vl(ab)`
  have hgood : ∀ r ∈ Ico 1 R, ∀ a ∈ Ioc A (2 * A), ∀ b ∈ Ioc B (2 * B),
      ¬ Bad (a * b) →
      f (a * b + b * d * r) * conj (f (a * b)) =
        eC (ϑ * ((b * d * r : ℕ) : ℝ)) * Vl n μ2 (a * b + b * d * r) * Vl n μ2 (a * b) := by
    intro r hr a _ b hb hnb
    have hr' := mem_Ico.1 hr
    have hb' := mem_Ioc.1 hb
    have hbdr_lt : b * d * r < H := by
      have h1 : b ≤ 2 ^ ν := by
        have : 2 * B = 2 ^ ν := by simp only [B]; rw [← pow_succ', show ν - 1 + 1 = ν by omega]
        omega
      have h2 : b * d ≤ 2 ^ σ2 := by
        calc b * d ≤ 2 ^ ν * 2 ^ (σ2 - ν) := Nat.mul_le_mul_right _ h1
          _ = 2 ^ σ2 := by rw [← pow_add, show ν + (σ2 - ν) = σ2 by omega]
      have h3 : b * d * r < 2 ^ σ2 * 2 ^ ρ := by
        calc b * d * r ≤ 2 ^ σ2 * r := Nat.mul_le_mul_right _ h2
          _ < 2 ^ σ2 * 2 ^ ρ := Nat.mul_lt_mul_of_pos_left hr'.2 (by positivity)
      rw [← pow_add] at h3
      have hH : H = 2 ^ (σ2 + ρ) := by simp only [H, μ2]; congr 1; omega
      omega
    have hnb1 : a * b % N0 + b * d * r < N0 := by
      have : ¬ (N0 - H ≤ a * b % N0) := fun h => hnb (Or.inl h)
      omega
    have hnb2 : b * d * r ≤ (n + N0 - a * b % N0) % N0 := by
      have : ¬ ((n + N0 - a * b % N0) % N0 < H) := fun h => hnb (Or.inr h)
      omega
    have hnb2Z : (H : ℤ) ≤ ((n : ℤ) - (a * b : ℕ)) % (2 ^ μ2 : ℤ) := by
      have hmod_eq : (((n + N0 - a * b % N0) % N0 : ℕ) : ℤ) = ((n : ℤ) - (a * b : ℕ)) % (2 ^ μ2 : ℤ) := by
        have hablt : a * b % N0 < N0 := Nat.mod_lt _ (by positivity)
        have h1 : (n + N0 - a * b % N0 : ℕ) = n + (N0 - a * b % N0) := by omega
        have h2 : (((n + N0 - a * b % N0 : ℕ) : ℤ)) % (N0 : ℤ) = ((n : ℤ) - (a * b : ℕ)) % (N0 : ℤ) := by
          rw [h1, Nat.cast_add, Nat.cast_sub hablt.le]
          have h3 : (n : ℤ) + ((N0 : ℤ) - (a * b % N0 : ℕ)) = ((n : ℤ) - (a * b : ℕ)) + (N0 : ℤ) * ((a * b / N0 : ℕ) + 1) := by
            have hd := Nat.div_add_mod (a * b) N0
            have hdZ : (N0 : ℤ) * (a * b / N0 : ℕ) + (a * b % N0 : ℕ) = (a * b : ℕ) := by exact_mod_cast hd
            linarith
          rw [h3, Int.add_mul_emod_self_left]
        exact_mod_cast h2
      rw [← hmod_eq]
      exact_mod_cast (show H ≤ (n + N0 - a * b % N0) % N0 by omega)
    have hnb1' : (a * b) % 2 ^ μ2 + H < 2 ^ μ2 := by
      have h1 : ¬ (N0 - H ≤ a * b % N0) := fun h => hnb (Or.inl h)
      have hHle : H ≤ N0 := Nat.pow_le_pow_right (by norm_num) (by omega)
      change (a * b) % N0 + H < N0
      omega
    have hpt := parity_trunc_c_prod (Finset.univ : Finset (Fin 2)) (by decide) n L μ2 H (a * b)
      (fun i => if i = 0 then b * d * r else 0)
      (fun i _ => by fin_cases i <;> simp [hbdr_lt]; positivity)
      (by omega) (by omega) hnb1' hnb2Z
    norm_num [Fin.prod_univ_two] at hpt
    simp only [f]
    have hconj : conj ((-1 : ℂ) ^ Cb n L (a * b) * eC (ϑ * ((a * b : ℕ) : ℝ))) =
        (-1 : ℂ) ^ Cb n L (a * b) * eC (-(ϑ * ((a * b : ℕ) : ℝ))) := by
      simp only [conj, map_mul, map_pow, map_neg, map_one, D8RowB2e.conj_eC]
    rw [hconj]
    have heC : eC (ϑ * ((a * b + b * d * r : ℕ) : ℝ)) * eC (-(ϑ * ((a * b : ℕ) : ℝ))) =
        eC (ϑ * ((b * d * r : ℕ) : ℝ)) := by
      rw [← eC_add]; congr 1; push_cast; ring
    calc (-1 : ℂ) ^ Cb n L (a * b + b * d * r) * eC (ϑ * ((a * b + b * d * r : ℕ) : ℝ)) *
          ((-1 : ℂ) ^ Cb n L (a * b) * eC (-(ϑ * ((a * b : ℕ) : ℝ))))
        = ((-1 : ℂ) ^ Cb n L (a * b + b * d * r) * (-1 : ℂ) ^ Cb n L (a * b)) *
          (eC (ϑ * ((a * b + b * d * r : ℕ) : ℝ)) * eC (-(ϑ * ((a * b : ℕ) : ℝ)))) := by ring
      _ = (Vl n μ2 (a * b + b * d * r) * Vl n μ2 (a * b)) * eC (ϑ * ((b * d * r : ℕ) : ℝ)) := by
          rw [hpt, heC]
      _ = _ := by ring
  -- Difference of squares for each `(r, a)` is at most `4 * B * #{b ∈ Ioc B (2B) : Bad (a*b)}`
  have hdiff_ra : ∀ r ∈ Ico 1 R, ∀ a ∈ Ioc A (2 * A),
      |‖∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
          f (a * b + b * d * r) * conj (f (a * b))‖ ^ 2 -
       ‖∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
          eC (ϑ * ((b * d * r : ℕ) : ℝ)) * Vl n μ2 (a * b + b * d * r) * Vl n μ2 (a * b)‖ ^ 2| ≤
        4 * (B : ℝ) * ∑ b ∈ Ioc B (2 * B), if Bad (a * b) then (1 : ℝ) else 0 := by
    intro r hr a ha
    set S1 := ∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
        f (a * b + b * d * r) * conj (f (a * b))
    set S2 := ∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
        eC (ϑ * ((b * d * r : ℕ) : ℝ)) * Vl n μ2 (a * b + b * d * r) * Vl n μ2 (a * b)
    have hS1 : ‖S1‖ ≤ B := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
              ‖f (a * b + b * d * r) * conj (f (a * b))‖
          ≤ ∑ _b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x), (1 : ℝ) := by
            apply sum_le_sum; intro b _
            simp only [f, norm_mul, Complex.norm_conj, norm_neg_one_pow, norm_eC]; norm_num
        _ ≤ ∑ _b ∈ Ioc B (2 * B), (1 : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by norm_num)
        _ = B := by simp [Nat.card_Ioc, show 2 * B - B = B by omega]
    have hS2 : ‖S2‖ ≤ B := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
              ‖eC (ϑ * ((b * d * r : ℕ) : ℝ)) * Vl n μ2 (a * b + b * d * r) * Vl n μ2 (a * b)‖
          ≤ ∑ _b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x), (1 : ℝ) := by
            apply sum_le_sum; intro b _
            simp only [Vl, norm_mul, norm_eC, norm_neg_one_pow]; norm_num
        _ ≤ ∑ _b ∈ Ioc B (2 * B), (1 : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by norm_num)
        _ = B := by simp [Nat.card_Ioc, show 2 * B - B = B by omega]
    have hsub : ‖S1 - S2‖ ≤ 2 * ∑ b ∈ Ioc B (2 * B), if Bad (a * b) then (1 : ℝ) else 0 := by
      rw [show S1 - S2 = ∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
          (f (a * b + b * d * r) * conj (f (a * b)) -
            eC (ϑ * ((b * d * r : ℕ) : ℝ)) * Vl n μ2 (a * b + b * d * r) * Vl n μ2 (a * b)) by
        rw [← sum_sub_distrib]]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
              if Bad (a * b) then (2 : ℝ) else 0 := by
            apply sum_le_sum; intro b hb
            have hb' := (mem_filter.1 hb).1
            by_cases hbad : Bad (a * b)
            · rw [if_pos hbad]
              refine (norm_sub_le _ _).trans ?_
              simp only [f, Vl, norm_mul, Complex.norm_conj, norm_neg_one_pow, norm_eC]; norm_num
            · rw [if_neg hbad, hgood r hr a ha b hb' hbad, sub_self, norm_zero]
        _ ≤ ∑ b ∈ Ioc B (2 * B), if Bad (a * b) then (2 : ℝ) else 0 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by split_ifs <;> norm_num)
        _ = 2 * ∑ b ∈ Ioc B (2 * B), if Bad (a * b) then (1 : ℝ) else 0 := by
            rw [mul_sum]; apply sum_congr rfl; intro b _; split_ifs <;> ring
    have hsq : |‖S1‖ ^ 2 - ‖S2‖ ^ 2| = |‖S1‖ - ‖S2‖| * (‖S1‖ + ‖S2‖) := by
      rw [show ‖S1‖ ^ 2 - ‖S2‖ ^ 2 = (‖S1‖ - ‖S2‖) * (‖S1‖ + ‖S2‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [hsq]
    calc |‖S1‖ - ‖S2‖| * (‖S1‖ + ‖S2‖)
        ≤ ‖S1 - S2‖ * (2 * B) :=
          mul_le_mul (abs_norm_sub_norm_le S1 S2) (by linarith)
            (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (2 * ∑ b ∈ Ioc B (2 * B), if Bad (a * b) then (1 : ℝ) else 0) * (2 * B) :=
          mul_le_mul_of_nonneg_right hsub (by positivity)
      _ = _ := by ring
  -- Sum `hdiff_ra` over `r, a` and bound `∑_{a, b} 1[Bad (ab)] ≤ ∑_{k ≤ 4AB, Bad k} τ(k)`
  have htot : |∑ r ∈ Ico 1 R, ∑ a ∈ Ioc A (2 * A),
        ‖∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
          f (a * b + b * d * r) * conj (f (a * b))‖ ^ 2 -
     ∑ r ∈ Ico 1 R, ∑ a ∈ Ioc A (2 * A),
        ‖∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
          eC (ϑ * ((b * d * r : ℕ) : ℝ)) * Vl n μ2 (a * b + b * d * r) * Vl n μ2 (a * b)‖ ^ 2| ≤
      4 * (B : ℝ) * (R : ℝ) * ∑ k ∈ (Ioc 0 (4 * A * B)).filter Bad, (tauk 2 k : ℝ) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ r ∈ Ico 1 R, ∑ a ∈ Ioc A (2 * A),
            4 * (B : ℝ) * ∑ b ∈ Ioc B (2 * B), if Bad (a * b) then (1 : ℝ) else 0 := by
          apply sum_le_sum; intro r hr
          rw [← sum_sub_distrib]
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun a ha => hdiff_ra r hr a ha))
      _ = ((R - 1 : ℕ) : ℝ) * (4 * (B : ℝ) * ∑ a ∈ Ioc A (2 * A),
            ∑ b ∈ Ioc B (2 * B), if Bad (a * b) then (1 : ℝ) else 0) := by
          simp only [← mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
      _ ≤ (R : ℝ) * (4 * (B : ℝ) * ∑ a ∈ Ioc A (2 * A),
            ∑ b ∈ Ioc B (2 * B), if Bad (a * b) then (1 : ℝ) else 0) := by
          have hR1 : 1 ≤ R := Nat.one_le_two_pow
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast (show R - 1 ≤ R by omega))
          exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
      _ ≤ 4 * (B : ℝ) * (R : ℝ) * ∑ k ∈ (Ioc 0 (4 * A * B)).filter Bad, (tauk 2 k : ℝ) := by
          rw [show (R : ℝ) * (4 * (B : ℝ) * ∑ a ∈ Ioc A (2 * A), ∑ b ∈ Ioc B (2 * B), if Bad (a * b) then (1 : ℝ) else 0) =
            4 * (B : ℝ) * (R : ℝ) * ∑ a ∈ Ioc A (2 * A), ∑ b ∈ Ioc B (2 * B), if Bad (a * b) then (1 : ℝ) else 0 by ring]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hfiber : ∑ a ∈ Ioc A (2 * A), ∑ b ∈ Ioc B (2 * B), (if Bad (a * b) then (1 : ℝ) else 0) =
              ∑ p ∈ ((Ioc A (2 * A)) ×ˢ (Ioc B (2 * B))).filter (fun p => Bad (p.1 * p.2)), (1 : ℝ) := by
            rw [sum_filter, sum_product]
          rw [hfiber]
          have hgroup := Finset.sum_fiberwise_of_maps_to
            (s := ((Ioc A (2 * A)) ×ˢ (Ioc B (2 * B))).filter (fun p => Bad (p.1 * p.2)))
            (t := (Ioc 0 (4 * A * B)).filter Bad)
            (g := fun p : ℕ × ℕ => p.1 * p.2)
            (f := fun _ => (1 : ℝ))
            (by
              intro p hp
              simp only [mem_filter, mem_product, mem_Ioc] at hp ⊢
              exact ⟨⟨by nlinarith, by nlinarith⟩, hp.2⟩)
          rw [← hgroup]
          apply sum_le_sum; intro k hk
          simp only [sum_const, nsmul_eq_mul, mul_one]
          rw [tauk_two_eq_sigma_zero]
          -- Each `(a, b)` in the fiber has `a ∈ k.divisors`, and `a` determines `b = k / a`
          have hkpos : 0 < k := by simp only [mem_filter, mem_Ioc] at hk; omega
          have hcard : (((((Ioc A (2 * A)) ×ˢ (Ioc B (2 * B))).filter (fun p => Bad (p.1 * p.2))).filter
              (fun p => p.1 * p.2 = k)).card : ℝ) ≤ (ArithmeticFunction.sigma 0 k : ℝ) := by
            rw [ArithmeticFunction.sigma_zero_apply]
            exact_mod_cast Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
              (by
                intro p hp
                simp only [mem_coe, mem_filter, mem_product, mem_Ioc] at hp
                exact Nat.mem_divisors.2 ⟨⟨p.2, hp.2.symm⟩, hkpos.ne'⟩)
              (by
                intro p1 hp1 p2 hp2 heq
                simp only [mem_coe, mem_filter, mem_product, mem_Ioc] at hp1 hp2
                have ha1 : 0 < p1.1 := by omega
                dsimp only at heq
                have hb : p1.2 = p2.2 := Nat.eq_of_mul_eq_mul_left ha1 (by rw [hp1.2, ← hp2.2, heq])
                exact Prod.ext heq hb)
          exact hcard
  -- Cauchy–Schwarz on `∑_{k ≤ 4AB, Bad k} τ(k) ≤ √(∑ τ(k)^2) * √(#{k ≤ 4AB : Bad k})`
  have hCS_bad : ∑ k ∈ (Ioc 0 (4 * A * B)).filter Bad, (tauk 2 k : ℝ) ≤
      Real.sqrt (∑ k ∈ Ioc 0 (4 * A * B), (tauk 2 k : ℝ) ^ 2) *
      Real.sqrt (((Ioc 0 (4 * A * B)).filter Bad).card : ℝ) := by
    have h1 := sum_mul_sq_le_sq_mul_sq ((Ioc 0 (4 * A * B)).filter Bad)
      (fun k => (tauk 2 k : ℝ)) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ k ∈ (Ioc 0 (4 * A * B)).filter Bad, (tauk 2 k : ℝ) ^ 2 ≤
        ∑ k ∈ Ioc 0 (4 * A * B), (tauk 2 k : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    have h3 : (∑ k ∈ (Ioc 0 (4 * A * B)).filter Bad, (tauk 2 k : ℝ)) ^ 2 ≤
        (∑ k ∈ Ioc 0 (4 * A * B), (tauk 2 k : ℝ) ^ 2) * (((Ioc 0 (4 * A * B)).filter Bad).card : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hsq := Real.sqrt_le_sqrt h3
    rw [Real.sqrt_sq (sum_nonneg (fun _ _ => by positivity)),
        Real.sqrt_mul (sum_nonneg (fun _ _ => sq_nonneg _))] at hsq
    exact hsq
  -- Bound `∑_{k=1}^{4AB} τ(k)^2 ≤ 4 * A * B * L^3` via `D8DivMoments.sum_tau_sq_le`
  have htau2 : ∑ k ∈ Ioc 0 (4 * A * B), (tauk 2 k : ℝ) ^ 2 ≤ 4 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 3 := by
    have hX1 : (1 : ℝ) ≤ ((4 * A * B : ℕ) : ℝ) := by
      have hA1 : 1 ≤ A := Nat.one_le_two_pow
      have hB1 : 1 ≤ B := Nat.one_le_two_pow
      have : 1 ≤ 4 * A * B := by nlinarith
      exact_mod_cast this
    have hdm := D8DivMoments.sum_tau_sq_le hX1
    rw [Nat.floor_natCast] at hdm
    refine hdm.trans ?_
    -- `log(4AB) + 3 ≤ L` since `4AB = 2^{μ + ν} ≤ 2^{L + 1}` and `L ≥ 200`
    have h4AB : 4 * A * B ≤ 2 ^ (L + 1) := by
      have h1 : 4 * A * B = 2 ^ (μ + ν) := by
        simp only [A, B]
        rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
        congr 1; omega
      rw [h1]; exact Nat.pow_le_pow_right (by norm_num) hμνL
    have hlog : Real.log ((4 * A * B : ℕ) : ℝ) + 3 ≤ L := by
      have h1 : Real.log ((4 * A * B : ℕ) : ℝ) ≤ ((L : ℝ) + 1) * Real.log 2 := by
        calc Real.log ((4 * A * B : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (L + 1)) :=
              Real.log_le_log (by positivity) (by exact_mod_cast h4AB)
          _ = ((L : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      have hlog2 := Real.log_two_lt_d9
      have hL200 : (200 : ℝ) ≤ L := by exact_mod_cast hL
      nlinarith
    have hcube : (Real.log ((4 * A * B : ℕ) : ℝ) + 3) ^ 3 ≤ (L : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by have := Real.log_nonneg hX1; linarith) hlog 3
    calc (1 / 6 : ℝ) * ((4 * A * B : ℕ) : ℝ) * (Real.log ((4 * A * B : ℕ) : ℝ) + 3) ^ 3
        ≤ (1 / 6 : ℝ) * ((4 * A * B : ℕ) : ℝ) * (L : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left hcube (by positivity)
      _ ≤ 4 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 3 := by
          push_cast
          have : 0 ≤ (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 3 := by positivity
          linarith
  -- Bound `#{k ∈ Ioc 0 (4AB) : Bad k} ≤ 36 * A * B * 2^{-ρ}` (even tighter: `≤ 4 * (4AB / N0 + 1) * H`)
  have hbad_card : (((Ioc 0 (4 * A * B)).filter Bad).card : ℝ) ≤ 36 * (A : ℝ) * (B : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    -- Split `Ioc 0 (4AB)` into `(4AB / N0 + 1)` blocks of length `N0`; each block has at most `2 * H` bad `k`
    set Q := 4 * A * B / N0 + 1
    have hsub : (Ioc 0 (4 * A * B)).filter Bad ⊆ (range (Q * N0)).filter Bad := by
      intro k hk
      simp only [mem_filter, mem_Ioc, mem_range] at hk ⊢
      have h1 : 4 * A * B < Q * N0 := by
        have := Nat.div_add_mod (4 * A * B) N0
        have := Nat.mod_lt (4 * A * B) (show 0 < N0 by positivity)
        simp only [Q]; nlinarith
      exact ⟨by omega, hk.2⟩
    have hblock_bad : ∀ q0 : ℕ, ((Ico (q0 * N0) (q0 * N0 + N0)).filter Bad).card ≤ 2 * H := by
      intro q0
      have hbij : ((Ico (q0 * N0) (q0 * N0 + N0)).filter Bad).card = ((range N0).filter Bad).card := by
        apply Finset.card_bij (fun k _ => k % N0)
        · intro k hk
          simp only [mem_filter, mem_Ico, mem_range] at hk ⊢
          refine ⟨Nat.mod_lt k (by positivity), ?_⟩
          simpa only [Bad, Nat.mod_mod] using hk.2
        · intro k1 hk1 k2 hk2 h
          simp only [mem_filter, mem_Ico] at hk1 hk2
          have h1 : k1 = q0 * N0 + k1 % N0 := by
            have hd : k1 / N0 = q0 := by
              apply Nat.div_eq_of_lt_le <;> nlinarith
            have := Nat.div_add_mod k1 N0; nlinarith
          have h2 : k2 = q0 * N0 + k2 % N0 := by
            have hd : k2 / N0 = q0 := by
              apply Nat.div_eq_of_lt_le <;> nlinarith
            have := Nat.div_add_mod k2 N0; nlinarith
          omega
        · intro r hr
          simp only [mem_filter, mem_range] at hr
          refine ⟨q0 * N0 + r, ?_, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]⟩
          simp only [mem_filter, mem_Ico]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have hmod : (q0 * N0 + r) % N0 = r := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]
          simpa only [Bad, hmod, Nat.mod_eq_of_lt hr.1] using hr.2
      rw [hbij]
      have hunion : (range N0).filter Bad ⊆
          (range N0).filter (fun r => N0 - H ≤ r) ∪
          (range N0).filter (fun r => (n + N0 - r) % N0 < H) := by
        intro r hr
        simp only [mem_filter, mem_range, mem_union, Bad] at hr ⊢
        rw [Nat.mod_eq_of_lt hr.1] at hr
        rcases hr.2 with h1 | h2
        · exact Or.inl ⟨hr.1, h1⟩
        · exact Or.inr ⟨hr.1, h2⟩
      refine (card_le_card hunion).trans ((card_union_le _ _).trans ?_)
      have hc1 : ((range N0).filter (fun r => N0 - H ≤ r)).card ≤ H := by
        have hsub1 : (range N0).filter (fun r => N0 - H ≤ r) ⊆ Ico (N0 - H) N0 := by
          intro r hr; simp only [mem_filter, mem_range, mem_Ico] at hr ⊢; omega
        have hHN0 : H ≤ N0 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hsub_eq : N0 - (N0 - H) = H := Nat.sub_sub_self hHN0
        exact (card_le_card hsub1).trans (by rw [Nat.card_Ico, hsub_eq])
      have hc2 : ((range N0).filter (fun r => (n + N0 - r) % N0 < H)).card ≤ H := by
        have hinj : Set.InjOn (fun r => (n + N0 - r) % N0)
            (((range N0).filter (fun r => (n + N0 - r) % N0 < H)) : Set ℕ) := by
          intro r1 hr1 r2 hr2 heq
          simp only [mem_coe, mem_filter, mem_range] at hr1 hr2
          have h1 : (n + N0 - r1 + r1) % N0 = (n + N0 - r2 + r2) % N0 := by
            rw [show n + N0 - r1 + r1 = n + N0 by omega, show n + N0 - r2 + r2 = n + N0 by omega]
          have h2 : ((n + N0 - r1) % N0 + r1) % N0 = ((n + N0 - r2) % N0 + r2) % N0 := by
            simpa [Nat.add_mod] using h1
          dsimp only at heq; rw [heq] at h2
          set c := (n + N0 - r2) % N0
          have hc : c < N0 := Nat.mod_lt _ (by positivity)
          -- `(c + r1) % N0 = (c + r2) % N0` with `r1, r2 < N0` implies `r1 = r2`
          have hZ : ((c + r1 : ℕ) : ℤ) % (N0 : ℤ) = ((c + r2 : ℕ) : ℤ) % (N0 : ℤ) := by exact_mod_cast h2
          have hdvd : (N0 : ℤ) ∣ ((r1 : ℤ) - (r2 : ℤ)) := by
            have := Int.dvd_iff_emod_eq_zero.2 (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hZ)
            simpa [show ((c + r1 : ℕ) : ℤ) - ((c + r2 : ℕ) : ℤ) = (r1 : ℤ) - (r2 : ℤ) by push_cast; ring] using this
          have hnat : N0 ∣ ((r1 : ℤ) - (r2 : ℤ)).natAbs := Int.natCast_dvd.1 hdvd
          have hzero : ((r1 : ℤ) - (r2 : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hnat (by omega)
          omega
        calc ((range N0).filter (fun r => (n + N0 - r) % N0 < H)).card
            = (((range N0).filter (fun r => (n + N0 - r) % N0 < H)).image (fun r => (n + N0 - r) % N0)).card :=
              (card_image_of_injOn hinj).symm
          _ ≤ (range H).card := card_le_card (by
              intro y hy; rw [mem_image] at hy
              obtain ⟨r, hr, rfl⟩ := hy; exact mem_range.2 (mem_filter.1 hr).2)
          _ = H := card_range H
      omega
    have hcard_Q : ((range (Q * N0)).filter Bad).card ≤ Q * (2 * H) := by
      clear hsub
      induction Q with
      | zero => simp
      | succ q ih =>
        have hspl : range ((q + 1) * N0) = range (q * N0) ∪ Ico (q * N0) (q * N0 + N0) := by
          rw [show (q + 1) * N0 = q * N0 + N0 by ring]
          have hle : q * N0 ≤ q * N0 + N0 := Nat.le_add_right _ _
          ext k; simp only [mem_range, mem_union, mem_Ico]; omega
        rw [hspl, filter_union]
        calc _ ≤ ((range (q * N0)).filter Bad).card + ((Ico (q * N0) (q * N0 + N0)).filter Bad).card :=
              card_union_le _ _
          _ ≤ q * (2 * H) + 2 * H := Nat.add_le_add ih (hblock_bad q)
          _ = (q + 1) * (2 * H) := by ring
    have hle : (((Ioc 0 (4 * A * B)).filter Bad).card : ℝ) ≤ (Q : ℝ) * (2 * (H : ℝ)) := by
      exact_mod_cast (card_le_card hsub).trans hcard_Q
    have hN0_le : N0 ≤ 4 * A * B := by
      have h1 : 4 * A * B = 2 ^ (μ + ν) := by
        simp only [A, B]
        rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
      rw [h1]; exact Nat.pow_le_pow_right (by norm_num) hμν_lo
    have hQN0 : Q * N0 ≤ 8 * A * B := by
      have hdiv : 4 * A * B / N0 * N0 ≤ 4 * A * B := Nat.div_mul_le_self _ _
      simp only [Q]; nlinarith
    have hHN0 : N0 = H * 2 ^ (ρ + 2) := by
      simp only [N0, H, μ2]; rw [← pow_add]; congr 1; omega
    have hQH : Q * (2 * H) * 2 ^ ρ ≤ 4 * A * B := by
      have h1 : Q * (2 * H) * 2 ^ ρ * 2 = Q * N0 := by
        rw [hHN0, show 2 ^ (ρ + 2) = 2 ^ ρ * 4 by rw [pow_add]; norm_num]; ring
      nlinarith
    have hQHR : (Q : ℝ) * (2 * (H : ℝ)) ≤ 4 * (A : ℝ) * (B : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact_mod_cast hQH
    have hAB0 : 0 ≤ (A : ℝ) * (B : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by positivity
    linarith
  -- Combine `htot`, `hCS_bad`, `htau2`, `hbad_card`
  have hprod : Real.sqrt (∑ k ∈ Ioc 0 (4 * A * B), (tauk 2 k : ℝ) ^ 2) *
      Real.sqrt (((Ioc 0 (4 * A * B)).filter Bad).card : ℝ) ≤
      12 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
    have h1 : Real.sqrt (∑ k ∈ Ioc 0 (4 * A * B), (tauk 2 k : ℝ) ^ 2) ≤
        Real.sqrt (4 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 3) := Real.sqrt_le_sqrt htau2
    have h2 : Real.sqrt (((Ioc 0 (4 * A * B)).filter Bad).card : ℝ) ≤
        Real.sqrt (36 * (A : ℝ) * (B : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) := Real.sqrt_le_sqrt hbad_card
    calc _ ≤ Real.sqrt (4 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 3) *
            Real.sqrt (36 * (A : ℝ) * (B : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((12 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2)) ^ 2) := by
          rw [← Real.sqrt_mul (by positivity)]
          congr 1
          have hL3 : ((L : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (L : ℝ) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          have h2r : ((2 : ℝ) ^ (-(ρ : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (-(ρ : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
          calc 4 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 3 * (36 * (A : ℝ) * (B : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)))
              = 144 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * ((L : ℝ) ^ (3 / 2 : ℝ)) ^ 2 * ((2 : ℝ) ^ (-(ρ : ℝ) / 2)) ^ 2 := by
                rw [hL3, h2r]; ring
            _ = _ := by ring
      _ = 12 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) :=
          Real.sqrt_sq (by positivity)
  calc _ ≤ 4 * (B : ℝ) * (R : ℝ) * ∑ k ∈ (Ioc 0 (4 * A * B)).filter Bad, (tauk 2 k : ℝ) := htot
    _ ≤ 4 * (B : ℝ) * (R : ℝ) * (12 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (hCS_bad.trans hprod) (by positivity)
    _ = _ := by ring


/-! ## Part 4: Step 3 of Lemma `pviv-lem:typeII` (van der Corput in `b` along `q = 2^ν1`) -/

set_option maxHeartbeats 800000 in
/-- **Step 3 of Lemma `pviv-lem:typeII`**: applying van der Corput in `b` along step `q = 2^{ν1}`
and length `S = 2^{ρ / 2}` eliminates the linear phase `e(ϑ b d r)` and expresses the inner
correlations via `Fw n ν1 μ2`. -/
theorem typeII_step3 (L n ρ σ2 μ ν x : ℕ) (ϑ : ℝ)
    (hρ : 24 ≤ ρ) (hμ1 : 1 ≤ μ) (hν1 : 1 ≤ ν) (h2ρν : 2 * ρ ≤ ν) (hνσ : ν ≤ σ2) :
    let A := 2 ^ (μ - 1)
    let B := 2 ^ (ν - 1)
    let R := 2 ^ ρ
    let S := 2 ^ (ρ / 2)
    let d := 2 ^ (σ2 - ν)
    let ν1 := ν - 2 * ρ
    let q := 2 ^ ν1
    let μ2 := σ2 + 2 * ρ + 2
    let Q0 := 2 ^ (μ2 - ν1)
    ∑ r ∈ Ico 1 R, ∑ a ∈ Ioc A (2 * A),
        ‖∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
          eC (ϑ * ((b * d * r : ℕ) : ℝ)) * Vl n μ2 (a * b + b * d * r) * Vl n μ2 (a * b)‖ ^ 2 ≤
      (2 * (B : ℝ) / S) * ∑ r ∈ Ico 1 R, ((A : ℝ) * B +
        2 * ∑ s ∈ Ico 1 S, ∑ b ∈ Ioc B (2 * B - q * s),
          ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
            Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ))) (a * b + b * d * r) *
            Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ)) (a * b)‖) := by
  intro A B R S d ν1 q μ2 Q0
  have hS1 : 1 ≤ S := Nat.one_le_two_pow
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  have hqS : q * S ≤ B := by
    simp only [q, S, B, ν1]
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hqQ0 : q * Q0 = 2 ^ μ2 := by
    simp only [q, Q0, μ2, ν1]
    rw [← pow_add]; congr 1; omega
  -- Key identity: `Vl n μ2 (y + q * s * m) * Vl n μ2 y = Fw n ν1 μ2 (s * (m % Q0)) y`
  have hVl_Fw : ∀ (y s m : ℕ),
      Vl n μ2 (y + q * s * m) * Vl n μ2 y = Fw n ν1 μ2 ((s : ℤ) * (m % Q0 : ℕ)) y := by
    intro y s m
    unfold Fw
    congr 1
    -- Show `y + q * s * m ≡ y + q * (s * (m % Q0)) (mod 2^μ2)`
    have hN0pos : 0 < 2 ^ μ2 := by positivity
    have hmod : (y + q * s * m) % 2 ^ μ2 =
        (((y : ℤ) + (2 ^ ν1 : ℤ) * ((s : ℤ) * (m % Q0 : ℕ))) % (2 ^ μ2 : ℤ)).toNat := by
      have h1 : (y + q * s * m) % 2 ^ μ2 = (y + q * (s * (m % Q0))) % 2 ^ μ2 := by
        have hm : m = m % Q0 + Q0 * (m / Q0) := by have := Nat.div_add_mod m Q0; omega
        conv_lhs => rw [hm]
        have hrew : y + q * s * (m % Q0 + Q0 * (m / Q0)) =
            (y + q * (s * (m % Q0))) + 2 ^ μ2 * (s * (m / Q0)) := by
          rw [← hqQ0]; ring
        rw [hrew, Nat.add_mul_mod_self_left]
      rw [h1]
      have hnn : 0 ≤ ((y : ℤ) + (2 ^ ν1 : ℤ) * ((s : ℤ) * (m % Q0 : ℕ))) % (2 ^ μ2 : ℤ) :=
        Int.emod_nonneg _ (by positivity)
      have hcast : (((y + q * (s * (m % Q0)) : ℕ) : ℤ) % (2 ^ μ2 : ℤ)) =
          ((y : ℤ) + (2 ^ ν1 : ℤ) * ((s : ℤ) * (m % Q0 : ℕ))) % (2 ^ μ2 : ℤ) := by
        simp only [q]; push_cast; ring_nf
      have hnat : (((y + q * (s * (m % Q0))) % 2 ^ μ2 : ℕ) : ℤ) =
          ((y : ℤ) + (2 ^ ν1 : ℤ) * ((s : ℤ) * (m % Q0 : ℕ))) % (2 ^ μ2 : ℤ) := by
        rw [← hcast]; exact_mod_cast rfl
      rw [← Int.toNat_of_nonneg hnn] at hnat
      exact_mod_cast hnat
    have hper : ∀ u : ℕ, Vl n μ2 u = Vl n μ2 (u % 2 ^ μ2) := by
      intro u; unfold Vl; congr 1; apply sum_congr rfl; intro j hj
      have hjμ : j ≤ μ2 := by simp only [mem_Ico] at hj; omega
      exact bor_eq_of_mod_eq n j u (u % 2 ^ μ2) (Nat.mod_mod_of_dvd u (pow_dvd_pow 2 hjμ)).symm
    rw [hper (y + q * s * m), hmod]
  -- Apply van der Corput for each `(r, a)`
  rw [mul_sum]
  apply sum_le_sum; intro r hr
  set w : ℕ → ℤ → ℂ := fun a k =>
    if B < k ∧ k ≤ 2 * B ∧ (a + d * r) * k.toNat ≤ x then
      eC (ϑ * ((k.toNat * d * r : ℕ) : ℝ)) * Vl n μ2 (a * k.toNat + k.toNat * d * r) * Vl n μ2 (a * k.toNat)
    else 0
  have hvdc : ∀ a ∈ Ioc A (2 * A),
      ‖∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
        eC (ϑ * ((b * d * r : ℕ) : ℝ)) * Vl n μ2 (a * b + b * d * r) * Vl n μ2 (a * b)‖ ^ 2 ≤
      (2 * (B : ℝ) / S) * (∑ k ∈ Ico ((B : ℤ) + 1) ((B : ℤ) + 1 + B), ‖w a k‖ ^ 2 +
        2 * ∑ s ∈ Ico 1 S, (1 - (s : ℝ) / S) *
          (∑ k ∈ Ico ((B : ℤ) + 1) ((B : ℤ) + 1 + B), w a (k + q * s) * conj (w a k)).re) := by
    intro a _
    have hEq : ∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
          eC (ϑ * ((b * d * r : ℕ) : ℝ)) * Vl n μ2 (a * b + b * d * r) * Vl n μ2 (a * b) =
        ∑ k ∈ Ico ((B : ℤ) + 1) ((B : ℤ) + 1 + B), w a k := by
      rw [sum_filter]
      apply Finset.sum_bij (fun (b : ℕ) _ => (b : ℤ))
      · intro b hb; simp only [mem_Ioc, mem_Ico] at hb ⊢; omega
      · intro b1 _ b2 _ h; omega
      · intro k hk; simp only [mem_Ico] at hk
        refine ⟨k.toNat, by simp only [mem_Ioc]; omega, by omega⟩
      · intro b hb
        simp only [mem_Ioc] at hb
        simp only [w, Int.toNat_natCast]
        by_cases hbx : (a + d * r) * b ≤ x
        · rw [if_pos hbx, if_pos ⟨by omega, by omega, hbx⟩]
        · rw [if_neg hbx, if_neg (by omega)]
    rw [hEq]
    have hw0 : ∀ k, k ∉ Ico ((B : ℤ) + 1) ((B : ℤ) + 1 + B) → w a k = 0 := by
      intro k hk; simp only [mem_Ico] at hk; simp only [w]; rw [if_neg (by omega)]
    exact lemma_wg15_V (w a) ((B : ℤ) + 1) B q S hS1 hqS hw0
  have hsum := sum_le_sum hvdc
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  -- Diagonal `s = 0`: `∑_a ∑_k ‖w a k‖^2 ≤ A * B`
  have hdiag : ∑ a ∈ Ioc A (2 * A), ∑ k ∈ Ico ((B : ℤ) + 1) ((B : ℤ) + 1 + B), ‖w a k‖ ^ 2 ≤
      (A : ℝ) * B := by
    calc ∑ a ∈ Ioc A (2 * A), ∑ k ∈ Ico ((B : ℤ) + 1) ((B : ℤ) + 1 + B), ‖w a k‖ ^ 2
        ≤ ∑ _a ∈ Ioc A (2 * A), ∑ _k ∈ Ico ((B : ℤ) + 1) ((B : ℤ) + 1 + B), (1 : ℝ) := by
          apply sum_le_sum; intro a _; apply sum_le_sum; intro k _
          simp only [w]; split_ifs
          · simp only [Vl, norm_mul, norm_eC, norm_neg_one_pow]; norm_num
          · norm_num
      _ = (A : ℝ) * B := by
          simp [Nat.card_Ioc, show 2 * A - A = A by omega]
  -- Off-diagonal `1 ≤ s < S`: swap `∑_a` and `∑_s`, then swap `∑_a` and `∑_k`, pull out constant phase `eC (ϑ * q * s * d * r)`
  have hoff : ∑ a ∈ Ioc A (2 * A), ∑ s ∈ Ico 1 S, (1 - (s : ℝ) / S) *
        (∑ k ∈ Ico ((B : ℤ) + 1) ((B : ℤ) + 1 + B), w a (k + q * s) * conj (w a k)).re ≤
      ∑ s ∈ Ico 1 S, ∑ b ∈ Ioc B (2 * B - q * s),
        ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
          Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ))) (a * b + b * d * r) *
          Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ)) (a * b)‖ := by
    rw [sum_comm]
    apply sum_le_sum; intro s hs
    have hs' := mem_Ico.1 hs
    have h1 : 0 ≤ 1 - (s : ℝ) / S := by
      have : (s : ℝ) / S ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hs'.2.le
      linarith
    have h2 : 1 - (s : ℝ) / S ≤ 1 := by
      have : 0 ≤ (s : ℝ) / S := by positivity
      linarith
    rw [← mul_sum, ← Complex.re_sum]
    have hstep1 : (1 - (s : ℝ) / S) * (∑ a ∈ Ioc A (2 * A), ∑ k ∈ Ico ((B : ℤ) + 1) ((B : ℤ) + 1 + B),
            w a (k + q * s) * conj (w a k)).re ≤
        ‖∑ a ∈ Ioc A (2 * A), ∑ k ∈ Ico ((B : ℤ) + 1) ((B : ℤ) + 1 + B),
            w a (k + q * s) * conj (w a k)‖ :=
      calc (1 - (s : ℝ) / S) * (∑ a ∈ Ioc A (2 * A), ∑ k ∈ Ico ((B : ℤ) + 1) ((B : ℤ) + 1 + B),
              w a (k + q * s) * conj (w a k)).re
          ≤ (1 - (s : ℝ) / S) * ‖∑ a ∈ Ioc A (2 * A), ∑ k ∈ Ico ((B : ℤ) + 1) ((B : ℤ) + 1 + B),
              w a (k + q * s) * conj (w a k)‖ :=
            mul_le_mul_of_nonneg_left (Complex.re_le_norm _) h1
        _ ≤ 1 * ‖_‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = _ := one_mul _
    refine hstep1.trans ?_
    rw [sum_comm]
    -- Reindex `k ∈ Ico (B + 1) (B + 1 + B)` to `b ∈ Ioc B (2 * B)` and drop `b > 2B - qs`
    have hreidx : ∑ k ∈ Ico ((B : ℤ) + 1) ((B : ℤ) + 1 + B), ∑ a ∈ Ioc A (2 * A),
          w a (k + q * s) * conj (w a k) =
        ∑ b ∈ Ioc B (2 * B - q * s), eC (ϑ * ((q * s * d * r : ℕ) : ℝ)) *
          ∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
            Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ))) (a * b + b * d * r) *
            Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ)) (a * b) := by
      have hbi : ∑ k ∈ Ico ((B : ℤ) + 1) ((B : ℤ) + 1 + B), ∑ a ∈ Ioc A (2 * A),
            w a (k + q * s) * conj (w a k) =
          ∑ b ∈ Ioc B (2 * B), ∑ a ∈ Ioc A (2 * A), w a ((b : ℤ) + q * s) * conj (w a b) := by
        apply Finset.sum_bij (fun k _ => k.toNat)
        · intro k hk; simp only [mem_Ico, mem_Ioc] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 h; simp only [mem_Ico] at hk1 hk2; omega
        · intro b hb; simp only [mem_Ioc] at hb
          refine ⟨(b : ℤ), by simp only [mem_Ico]; omega, by omega⟩
        · intro k hk; simp only [mem_Ico] at hk; rw [Int.toNat_of_nonneg (by omega)]
      rw [hbi]
      symm
      rw [← sum_subset (by intro b hb; simp only [mem_Ioc] at hb ⊢; omega : Ioc B (2 * B - q * s) ⊆ Ioc B (2 * B))]
      · apply sum_congr rfl; intro b hb
        simp only [mem_Ioc] at hb
        rw [mul_sum, sum_filter]
        apply sum_congr rfl; intro a ha
        simp only [w]
        have htoNat : ((b : ℤ) + (q : ℤ) * (s : ℤ)).toNat = b + q * s := by omega
        rw [htoNat, Int.toNat_natCast]
        by_cases hbx : (a + d * r) * (b + q * s) ≤ x
        · have habx : (a + d * r) * b ≤ x := Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) hbx
          rw [if_pos hbx, if_pos ⟨by omega, by omega, hbx⟩, if_pos ⟨by omega, by omega, habx⟩]
          have hconj : conj (eC (ϑ * ((b * d * r : ℕ) : ℝ)) * Vl n μ2 (a * b + b * d * r) * Vl n μ2 (a * b)) =
              eC (-(ϑ * ((b * d * r : ℕ) : ℝ))) * Vl n μ2 (a * b + b * d * r) * Vl n μ2 (a * b) := by
            simp only [conj, Vl, map_mul, map_pow, map_neg, map_one, D8RowB2e.conj_eC]
          rw [hconj]
          have heC : eC (ϑ * (((b + q * s) * d * r : ℕ) : ℝ)) * eC (-(ϑ * ((b * d * r : ℕ) : ℝ))) =
              eC (ϑ * ((q * s * d * r : ℕ) : ℝ)) := by
            rw [← eC_add]; congr 1; push_cast; ring
          have hFw1 : Vl n μ2 (a * (b + q * s) + (b + q * s) * d * r) * Vl n μ2 (a * b + b * d * r) =
              Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ))) (a * b + b * d * r) := by
            have harg : a * (b + q * s) + (b + q * s) * d * r = (a * b + b * d * r) + q * s * (a + d * r) := by ring
            rw [harg, hVl_Fw (a * b + b * d * r) s (a + d * r)]
            -- `(a + d * r) % Q0` vs `a % Q0 + d * r`: both give the same `Fw` mod `2^μ2`!
            unfold Fw; congr 1
            have hN0pos : 0 < 2 ^ μ2 := by positivity
            have hmod : (((((a * b + b * d * r : ℕ) : ℤ) + 2 ^ ν1 * ((s : ℤ) * ((a + d * r) % Q0 : ℕ))) % (2 ^ μ2 : ℤ))) =
                ((((a * b + b * d * r : ℕ) : ℤ) + 2 ^ ν1 * ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ)))) % (2 ^ μ2 : ℤ)) := by
              have hdvd : (Q0 : ℤ) ∣ (((a + d * r) % Q0 : ℕ) : ℤ) - (((a % Q0 : ℕ) : ℤ) + ((d * r : ℕ) : ℤ)) := by
                rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
                have h1 : (((a + d * r) % Q0 : ℕ) : ℤ) % (Q0 : ℤ) = (((a : ℤ) + (d * r : ℤ)) % (Q0 : ℤ)) := by
                  exact_mod_cast Nat.mod_mod (a + d * r) Q0
                have h2 : ((((a % Q0 : ℕ) : ℤ) + (d * r : ℤ)) % (Q0 : ℤ)) = (((a : ℤ) + (d * r : ℤ)) % (Q0 : ℤ)) := by
                  rw [Int.add_emod, show (((a % Q0 : ℕ) : ℤ) % (Q0 : ℤ)) = (a : ℤ) % (Q0 : ℤ) by
                    exact_mod_cast Nat.mod_mod a Q0, ← Int.add_emod]
                push_cast at h1 h2 ⊢; rw [h1, h2, sub_self, Int.zero_emod]
              obtain ⟨k, hk⟩ := hdvd
              have hqQ0Z : (2 ^ μ2 : ℤ) = (2 ^ ν1 : ℤ) * (Q0 : ℤ) := by exact_mod_cast hqQ0.symm
              have hdiff : (((a * b + b * d * r : ℕ) : ℤ) + 2 ^ ν1 * ((s : ℤ) * ((a + d * r) % Q0 : ℕ))) =
                  (((a * b + b * d * r : ℕ) : ℤ) + 2 ^ ν1 * ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ)))) +
                  (2 ^ μ2 : ℤ) * ((s : ℤ) * k) := by
                rw [hqQ0Z]; linear_combination (2 ^ ν1 : ℤ) * (s : ℤ) * hk
              rw [hdiff, Int.add_mul_emod_self_left]
            rw [hmod]
          have hFw0 : Vl n μ2 (a * (b + q * s)) * Vl n μ2 (a * b) =
              Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ)) (a * b) := by
            rw [show a * (b + q * s) = a * b + q * s * a by ring]
            exact hVl_Fw (a * b) s a
          have hrearr :
              eC (ϑ * (((b + q * s) * d * r : ℕ) : ℝ)) * Vl n μ2 (a * (b + q * s) + (b + q * s) * d * r) *
                Vl n μ2 (a * (b + q * s)) *
                (eC (-(ϑ * ((b * d * r : ℕ) : ℝ))) * Vl n μ2 (a * b + b * d * r) * Vl n μ2 (a * b)) =
              (eC (ϑ * (((b + q * s) * d * r : ℕ) : ℝ)) * eC (-(ϑ * ((b * d * r : ℕ) : ℝ)))) *
                ((Vl n μ2 (a * (b + q * s) + (b + q * s) * d * r) * Vl n μ2 (a * b + b * d * r)) *
                 (Vl n μ2 (a * (b + q * s)) * Vl n μ2 (a * b))) := by ring
          rw [hrearr, heC, hFw1, hFw0]
        · rw [if_neg hbx, if_neg (by omega), zero_mul]
      · intro b hb hnot
        simp only [mem_Ioc] at hb hnot
        apply sum_eq_zero; intro a _
        simp only [w]; rw [if_neg (by omega), zero_mul]
    rw [hreidx]
    refine (norm_sum_le _ _).trans (sum_le_sum (fun b _ => ?_))
    rw [norm_mul, norm_eC, one_mul]
  linarith

end DigitSums.D8RowB2k

#print axioms DigitSums.D8RowB2k.Fw_const_near
#print axioms DigitSums.D8RowB2k.typeII_step1
#print axioms DigitSums.D8RowB2k.typeII_step2
#print axioms DigitSums.D8RowB2k.typeII_step3
