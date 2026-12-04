import DigitSums.D5SmallFreqMoments
import DigitSums.D5TheoremG
import DigitSums.PublishedInputs

/-!
# D3 `lem:transferprime`, (eq:midprime), (eq:momprime) and the link to `D5TheoremG`

Paper: `papers/D3-pascal/primes_in_pascals_triangle.tex`, Section 4 (`sec:smallfreq`):
Lemma `lem:transferprime`, inequalities (eq:midprime) and (eq:momprime), Proposition
`prop:smallfreq`; quoted as Proposition F (F1)–(F3) in
`papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex`, Section 5.2.

Input P2 is the hypothesis `P2C C₂` (the body of `PublishedInputs.VinogradovDavenport` with its
constant named: `VinogradovDavenport ↔ ∃ C₂, P2C C₂`, `vinogradov_iff`).

* `minor_arc`: P2 with `q = 2^k` gives `|Σ_{u ≤ n-1} Λ(u) e(d u / 2^λ)| ≤ B₁ = 3C₂L⁴X2^{-μ/8}`
  when `0 < |d|`, `|d| 2^{μ/4} ≤ 2^λ`, `λ + μ ≤ L`, `n ≤ X = 2^L` and `P = 2^{μ/8} ≤ X^{1/5}`.
* `transfer_Lambda` (`lem:transferprime`): the family `Λ(u)` on `u + v = n` has the transfer
  property with constant `B₁` for numerators `R` with `2R · 2^{μ/4} ≤ 2^λ` (this is how the
  paper's `2KH2^{-μ} < 2^{-μ/4-2}`, from (E0), is used) and `μ ≥ 1`.
* `F2_bound` (eq:midprime), `F3_bound` (eq:momprime), stated with `D5TheoremG`'s definitions.
* `Phi_link`, `N1_link`: `D5TheoremG.Phi` / `D5TheoremG.N1` (through the chain of carries of
  IIa, `DigitSums.carry`) agree with this development's `Phi` / `N1`.
-/

namespace DigitSums.D5SmallFreq

open Finset Real ArithmeticFunction DigitSums

/-- **P2** (Vinogradov's estimate in Vaughan's form, Davenport Ch. 25) with the constant `C₂`:
the body of `PublishedInputs.VinogradovDavenport`. -/
def P2C (C₂ : ℝ) : Prop :=
  ∀ α : ℝ, ∀ a : ℤ, ∀ q : ℕ, 1 ≤ q → IsCoprime a (q : ℤ) →
    |α - a / q| ≤ 1 / (q : ℝ) ^ 2 → ∀ N : ℝ, 2 ≤ N →
      ‖∑ n ∈ Icc 1 ⌊N⌋₊, (Λ n : ℂ) * ee (α * n)‖ ≤
        C₂ * Real.log N ^ 4 * (N / Real.sqrt q + N ^ (4 / 5 : ℝ) + Real.sqrt N * Real.sqrt q)

theorem vinogradov_iff : PublishedInputs.VinogradovDavenport ↔ ∃ C₂, P2C C₂ := Iff.rfl

/-- `B₁ = 3 C₂ L⁴ X 2^{-μ/8}`. -/
noncomputable def B1v (C₂ : ℝ) (L μ : ℕ) : ℝ := 3 * C₂ * (L : ℝ) ^ 4 * 2 ^ L * (2 : ℝ) ^ (-(μ : ℝ) / 8)

theorem sum_Lambda_small {n : ℕ} (hn : n - 1 < 2) (f : ℕ → ℂ) :
    ∑ u ∈ Icc 1 (n - 1), (Λ u : ℂ) * f u = 0 := by
  apply sum_eq_zero
  intro u hu
  rw [mem_Icc] at hu
  have : u = 1 := by omega
  subst this; simp

theorem rpow_div_eq (μ : ℕ) (c : ℝ) (hc : c ≠ 0) :
    (2 : ℝ) ^ ((μ : ℝ) / c) = ((2 : ℝ) ^ ((μ : ℝ) / (2 * c))) ^ (2 : ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1; push_cast; field_simp

/-- **Minor arcs** (from P2 with `q = 2^k`, as in the proof of `lem:transferprime`). -/
theorem minor_arc {C₂ : ℝ} (hP2 : P2C C₂) (hC : 0 ≤ C₂) {L lam μ n : ℕ} {d : ℤ}
    (hd0 : d ≠ 0) (hq : (|d| : ℝ) * 2 ^ ((μ : ℝ) / 4) ≤ 2 ^ lam) (hlam : lam + μ ≤ L)
    (hn : n ≤ 2 ^ L) (hP : (2 : ℝ) ^ ((μ : ℝ) / 8) ≤ ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 5)) :
    ‖∑ u ∈ Icc 1 (n - 1), (Λ u : ℂ) * ee ((d : ℝ) * u / 2 ^ lam)‖ ≤ B1v C₂ L μ := by
  set w : ℝ := (2 : ℝ) ^ ((μ : ℝ) / 8) with hw
  set X : ℝ := (2 : ℝ) ^ L with hX
  have hw0 : 0 < w := by positivity
  have hX0 : 0 < X := by positivity
  have hB : B1v C₂ L μ = 3 * C₂ * (L : ℝ) ^ 4 * (X / w) := by
    rw [B1v, hX, hw, neg_div, Real.rpow_neg (by norm_num)]; ring
  have hB0 : 0 ≤ B1v C₂ L μ := by rw [hB]; positivity
  rcases lt_or_ge (n - 1) 2 with hsmall | hbig
  · rw [sum_Lambda_small hsmall]; simpa using hB0
  -- write `d = ± 2^t m`, `m` odd
  obtain ⟨t, m, hm, hdm⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.2 hd0)
  have hm1 : 1 ≤ m := hm.pos
  have hdabs : |(d : ℝ)| = 2 ^ t * m := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, hdm]; push_cast; ring
  have h2t : (2 : ℝ) ^ t ≤ |(d : ℝ)| := by
    rw [hdabs]; have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    nlinarith [pow_pos (two_pos (α := ℝ)) t]
  have hw2 : w ^ 2 = (2 : ℝ) ^ ((μ : ℝ) / 4) := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have h1w : 1 ≤ w ^ 2 := by rw [hw2]; exact Real.one_le_rpow (by norm_num) (by positivity)
  have htl : t ≤ lam := by
    have : (2 : ℝ) ^ t ≤ 2 ^ lam := by nlinarith [abs_nonneg (d : ℝ)]
    exact (pow_le_pow_iff_right₀ (by norm_num)).1 this
  set q : ℕ := 2 ^ (lam - t) with hqdef
  have hqR : (q : ℝ) = 2 ^ lam / 2 ^ t := by
    rw [hqdef]; push_cast; rw [eq_div_iff (by positivity), ← pow_add]; congr 1; omega
  have hq1 : 1 ≤ q := Nat.one_le_two_pow
  have hqw : w ^ 2 ≤ q := by
    rw [hqR, le_div_iff₀ (by positivity), hw2]
    calc 2 ^ ((μ : ℝ) / 4) * (2 : ℝ) ^ t ≤ 2 ^ ((μ : ℝ) / 4) * |(d : ℝ)| := by gcongr
      _ ≤ _ := by linarith
  have hqle : (q : ℝ) ≤ 2 ^ lam := by
    rw [hqR]; exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  -- the sign and the coprimality
  set a : ℤ := d.sign * m with ha
  have hda : (d : ℝ) / 2 ^ lam = (a : ℝ) / q := by
    rw [hqR, ha]
    have hd : (d : ℝ) = (d.sign : ℝ) * |(d : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_mul, Int.sign_mul_abs]
    rw [hd, hdabs]; push_cast; field_simp
  have hcop : IsCoprime a (q : ℤ) := by
    have h2 : IsCoprime (m : ℤ) 2 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have : Nat.Coprime m 2 := Nat.coprime_two_right.2 hm
      exact_mod_cast this
    have hq' : ((q : ℕ) : ℤ) = 2 ^ (lam - t) := by rw [hqdef]; push_cast; rfl
    rw [hq', ha]
    rcases Int.sign_trichotomy d with h | h | h
    · rw [h, one_mul]; exact h2.pow_right
    · exact absurd (Int.sign_eq_zero_iff_zero.1 h) hd0
    · rw [h, neg_one_mul]; exact h2.pow_right.neg_left
  -- apply P2
  set N : ℝ := ((n - 1 : ℕ) : ℝ) with hN
  have hN2 : (2 : ℝ) ≤ N := by rw [hN]; exact_mod_cast hbig
  have hNX : N ≤ X := by
    rw [hN, hX]; have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    exact this.trans (by exact_mod_cast hn)
  have hP2' := hP2 ((a : ℝ) / q) a q hq1 hcop (by simp) N hN2
  rw [hN, Nat.floor_natCast] at hP2'
  have hsum : ∑ u ∈ Icc 1 (n - 1), (Λ u : ℂ) * ee ((d : ℝ) * u / 2 ^ lam) =
      ∑ u ∈ Icc 1 (n - 1), (Λ u : ℂ) * ee ((a : ℝ) / q * u) := by
    refine sum_congr rfl fun u _ => ?_
    rw [← hda]; congr 2; ring
  rw [hsum]
  refine hP2'.trans ?_
  rw [← hN, hB]
  -- the three terms
  have hlogN : Real.log N ≤ L := by
    have h1 : Real.log N ≤ Real.log X := Real.log_le_log (by linarith) hNX
    rw [hX, Real.log_pow] at h1
    have : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hsq : Real.sqrt q ≥ w := by
    rw [ge_iff_le, Real.le_sqrt hw0.le (by positivity)]; exact hqw
  have t1 : N / Real.sqrt q ≤ X / w :=
    div_le_div₀ hX0.le hNX hw0 hsq
  have t2 : N ^ (4 / 5 : ℝ) ≤ X / w := by
    rw [le_div_iff₀ hw0]
    calc N ^ (4 / 5 : ℝ) * w ≤ X ^ (4 / 5 : ℝ) * X ^ ((1 : ℝ) / 5) := by
          gcongr
      _ = X := by rw [← Real.rpow_add hX0]; norm_num
  have t3 : Real.sqrt N * Real.sqrt q ≤ X / w := by
    rw [← Real.sqrt_mul (by linarith)]
    rw [Real.sqrt_le_left (by positivity)]
    rw [div_pow, le_div_iff₀ (by positivity)]
    have hwμ : w ^ 2 ≤ 2 ^ μ := by
      rw [hw2, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ; linarith)
    calc N * q * w ^ 2 ≤ X * 2 ^ lam * 2 ^ μ := by gcongr
      _ ≤ X * X := by
          rw [mul_assoc, ← pow_add, hX]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hlam) (by positivity)
      _ = X ^ 2 := by ring
  have hL4 : Real.log N ^ 4 ≤ (L : ℝ) ^ 4 := pow_le_pow_left₀ hlog0 hlogN 4
  calc C₂ * Real.log N ^ 4 * (N / Real.sqrt q + N ^ (4 / 5 : ℝ) + Real.sqrt N * Real.sqrt q)
      ≤ C₂ * (L : ℝ) ^ 4 * (X / w + X / w + X / w) := by
        have : 0 ≤ N / Real.sqrt q + N ^ (4 / 5 : ℝ) + Real.sqrt N * Real.sqrt q := by positivity
        gcongr
    _ = _ := by ring

theorem ee_intCast (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  rw [show 2 * (π : ℂ) * Complex.I * ((k : ℝ) : ℂ) = k * (2 * π * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem ph_V' (lam n v : ℕ) (k : ℤ × ℤ) (hv : v < 2 ^ lam) :
    ph lam k v (V' lam n v) =
      ee ((k.2 : ℝ) * n / 2 ^ lam) * ee ((((k.1 - k.2 : ℤ)) : ℝ) * v / 2 ^ lam) := by
  have hmod := pt_modEq (m := n) (c := 0) hv (Nat.zero_le _)
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd.1 hmod)
  unfold ph
  rw [← ee_add]
  have hj' : ((V' lam n v : ℕ) : ℝ) = n - v - 2 ^ lam * j := by
    have : ((n : ℤ) - ((pt lam n 0 v + v + 0 : ℕ) : ℤ) : ℝ) = (((2 ^ lam : ℕ) : ℤ) * j : ℤ) := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) hj
    push_cast at this
    unfold V'
    linarith
  rw [hj', show ((k.1 : ℝ) * v + (k.2 : ℝ) * (n - v - 2 ^ lam * j)) / 2 ^ lam =
    ((k.2 : ℝ) * n / 2 ^ lam + (((k.1 - k.2 : ℤ)) : ℝ) * v / 2 ^ lam) + ((-(k.2 * j) : ℤ) : ℝ) by
    push_cast; field_simp; ring, ee_add (_ + _), ee_intCast, mul_one]

theorem Om_ph (lam n : ℕ) (k : ℤ × ℤ) :
    Om (fun u => Λ u) n (ph lam k) = ee ((k.2 : ℝ) * n / 2 ^ lam) *
      ∑ u ∈ Icc 1 (n - 1), (Λ u : ℂ) * ee ((((k.1 - k.2 : ℤ)) : ℝ) * u / 2 ^ lam) := by
  unfold Om ph
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_Icc] at hu
  rw [Nat.cast_sub (by omega), mul_left_comm, ← ee_add]
  congr 2
  push_cast; ring

theorem En_ph (lam n : ℕ) (k : ℤ × ℤ) :
    En lam n (ph lam k) = ee ((k.2 : ℝ) * n / 2 ^ lam) *
      (if ((2 ^ lam : ℕ) : ℤ) ∣ (k.1 - k.2) then 1 else 0) := by
  unfold En
  rw [sum_congr rfl fun v hv => ph_V' lam n v k (mem_range.1 hv), ← mul_sum]
  have hs := sum_ee_div (N := 2 ^ lam) (by positivity) (k.1 - k.2)
  rw [show ∑ v ∈ range (2 ^ lam), ee ((((k.1 - k.2 : ℤ)) : ℝ) * (v : ℝ) / 2 ^ lam) =
      ∑ v ∈ range (2 ^ lam), ee ((v : ℝ) * (((k.1 - k.2 : ℤ)) : ℝ) / ((2 ^ lam : ℕ) : ℝ)) from
      sum_congr rfl fun v _ => by push_cast; ring_nf, hs]
  split_ifs
  · push_cast; field_simp
  · simp

/-- **Lemma `lem:transferprime`** (D3 §4): the family with the single index `n ≤ X = 2^L`,
weights `Λ(u)` on `u + v = n`, total weight `ψ(n-1)` and seminorm `|F(n)|`, has the transfer
property with constant `B₁ = 3C₂L⁴X2^{-μ/8}`, for the numerators `R` with `2R · 2^{μ/4} ≤ 2^λ`,
given P2 (`P2C C₂`, `C₂ ≥ 0`), `μ ≥ 1`, `λ + μ ≤ L` and `P = 2^{μ/8} ≤ X^{1/5}` (part of (E4)). -/
theorem transfer_Lambda {C₂ : ℝ} (hP2 : P2C C₂) (hC : 0 ≤ C₂) {L lam μ R n : ℕ} (hμ : 1 ≤ μ)
    (hR : (2 * R : ℝ) * 2 ^ ((μ : ℝ) / 4) ≤ 2 ^ lam) (hlam : lam + μ ≤ L) (hn : n ≤ 2 ^ L)
    (hP : (2 : ℝ) ^ ((μ : ℝ) / 8) ≤ ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 5)) :
    Transfer lam R n (fun u => Λ u) (B1v C₂ L μ) := by
  intro F M ⟨S, c, hS, hF, hM⟩
  have hFe : F = fun u v => ∑ k ∈ S, c k * ph lam k u v := by funext u v; exact hF u v
  have hB0 : 0 ≤ B1v C₂ L μ := by unfold B1v; positivity
  have h1μ : (1 : ℝ) < 2 ^ ((μ : ℝ) / 4) :=
    Real.one_lt_rpow (by norm_num) (by
      have : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
      linarith)
  have hk : ∀ k ∈ S, ‖Dl lam (fun u => Λ u) n (ph lam k)‖ ≤ B1v C₂ L μ := by
    intro k hkS
    unfold Dl
    rw [Om_ph, En_ph]
    by_cases h : k.1 = k.2
    · rw [h, sub_self]
      simp only [Int.cast_zero, zero_mul, zero_div, ee_zero, mul_one, dvd_zero, if_true]
      unfold Sig
      push_cast
      rw [sub_eq_zero.2 (by ring), norm_zero]; exact hB0
    · have hd0 : k.1 - k.2 ≠ 0 := sub_ne_zero.2 h
      have hkR := hS k hkS
      have hdR : (|((k.1 - k.2 : ℤ) : ℝ)|) ≤ 2 * R := by
        rw [← Int.cast_abs]
        have : |k.1 - k.2| ≤ 2 * (R : ℤ) := by
          have := abs_sub k.1 k.2; linarith [hkR.1, hkR.2]
        exact_mod_cast this
      have hq : (|((k.1 - k.2 : ℤ) : ℝ)|) * 2 ^ ((μ : ℝ) / 4) ≤ 2 ^ lam :=
        (mul_le_mul_of_nonneg_right hdR (by positivity)).trans hR
      have hnd : ¬ ((2 ^ lam : ℕ) : ℤ) ∣ (k.1 - k.2) := by
        intro hdv
        have h1 : (1 : ℝ) ≤ |((k.1 - k.2 : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hd0
        have h2 : ((2 ^ lam : ℕ) : ℤ) ≤ |k.1 - k.2| :=
          Int.le_of_dvd (abs_pos.2 hd0) ((dvd_abs _ _).2 hdv)
        have h3 : (2 : ℝ) ^ lam ≤ |((k.1 - k.2 : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast h2
        nlinarith
      rw [if_neg hnd, mul_zero, mul_zero, sub_zero, norm_mul, norm_ee, one_mul]
      exact minor_arc hP2 hC hd0 hq hlam hn hP
  rw [hFe, Dl_sum]
  simp_rw [Dl_smul]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ S, ‖c k * Dl lam (fun u => Λ u) n (ph lam k)‖
      ≤ ∑ k ∈ S, ‖c k‖ * B1v C₂ L μ := by
        refine sum_le_sum fun k hkS => ?_
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hk k hkS) (norm_nonneg _)
    _ = B1v C₂ L μ * ∑ k ∈ S, ‖c k‖ := by rw [← sum_mul, mul_comm]
    _ ≤ B1v C₂ L μ * M := mul_le_mul_of_nonneg_left hM hB0

/-! ## The link with `D5TheoremG`'s definitions -/

theorem RQ_eq_V' {lam n v : ℕ} (hv : v < 2 ^ lam) : RQ lam n v = V' lam n v := by
  apply pt_unique hv (Nat.zero_le _)
  · have h := RQ_cast lam n v
    have hlt : ((n : ℤ) - v) % 2 ^ lam < 2 ^ lam := Int.emod_lt_of_pos _ (by positivity)
    rw [← h] at hlt; exact_mod_cast hlt
  · rw [Nat.modEq_iff_dvd]
    have h := RQ_cast lam n v
    refine ⟨((n : ℤ) - v) / 2 ^ lam, ?_⟩
    push_cast
    rw [h]
    have := Int.mul_ediv_add_emod ((n : ℤ) - v) (2 ^ lam)
    linarith

theorem bit_ychain (M x : ℕ) : ∀ L j, j < L → bit (ychain M x L) j = ybit M x j := by
  intro L
  induction L with
  | zero => intro j hj; omega
  | succ L ih =>
    intro j hj
    have hy : ychain M x (L + 1) = ychain M x L + 2 ^ L * ybit M x L := by
      rw [ychain, sum_range_succ, ← ychain]; ring
    rw [hy]
    rcases Nat.lt_or_ge j L with hjL | hjL
    · rw [bit_add_mul_lt hjL, ih j hjL]
    · have : j = L := by omega
      subst this
      rw [bit_add_mul_ge (ychain_lt M x j) le_rfl, Nat.sub_self, bit_zero_eq]
      have := ybit_le_one M x j; omega

theorem V'_eq_ychain {lam n v : ℕ} (hv : v < 2 ^ lam) :
    V' lam n v = ychain (n % 2 ^ lam) v lam := by
  symm
  apply pt_unique hv (Nat.zero_le _) (ychain_lt _ _ _)
  have ha := chain_a hv (Nat.mod_lt n (by positivity : 0 < 2 ^ lam))
  rw [add_zero]
  show (ychain (n % 2 ^ lam) v lam + v) % 2 ^ lam = n % 2 ^ lam
  rw [add_comm, ha, Nat.add_mul_mod_self_left, Nat.mod_mod]

/-- `D5TheoremG.N1` (stuck positions of the chain of carries of IIa) is this development's `N1`
(positions where the digits of `V` and `V'` differ). -/
theorem N1_link (L n V : ℕ) (hV : V < 2 ^ D5TheoremG.lam0 L) :
    D5TheoremG.N1 L n V = N1 (D5TheoremG.mu L) (D5TheoremG.lam0 L) n V := by
  unfold D5TheoremG.N1 N1 D5TheoremG.Iset
  congr 1
  apply filter_congr
  intro j hj
  rw [mem_Ico] at hj
  rw [V'_eq_ychain hV, bit_ychain _ _ _ _ hj.2]
  unfold ybit
  have := bit_le_one V j
  split_ifs with h <;> omega

theorem sI_link (L u : ℕ) : D5TheoremG.sI L u = sI (D5TheoremG.mu L) (D5TheoremG.lam0 L) u := rfl

/-- `D5TheoremG.Phi` is this development's `Phi`. -/
theorem Phi_link (L n : ℕ) (γ : ℝ) :
    D5TheoremG.Phi L n γ = Phi (D5TheoremG.mu L) (D5TheoremG.lam0 L) n γ := by
  unfold D5TheoremG.Phi Phi En
  rw [one_div]
  refine congrArg₂ (· * ·) rfl (sum_congr rfl fun v hv => ?_)
  rw [sI_link, sI_link, RQ_eq_V' (mem_range.1 hv)]

theorem psi_link (n : ℕ) : Chebyshev.psi ((n : ℝ) - 1) = Sig (fun u => Λ u) n := by
  rw [D5TheoremG.psi_eq_range, Sig]
  symm
  apply sum_subset
  · intro u hu; rw [mem_Icc] at hu; rw [mem_range]; omega
  · intro u hu hu'
    rw [mem_range] at hu; rw [mem_Icc] at hu'
    have : u = 0 := by omega
    subst this; simp

theorem Ioo_eq_Icc (n : ℕ) : Ioo 0 n = Icc 1 (n - 1) := by
  ext u; simp only [mem_Ioo, mem_Icc]; omega

theorem Xi_neg (μ lam : ℕ) (γ : ℝ) (u v : ℕ) :
    Xi μ lam γ (-γ) u v = γ * ((sI μ lam u : ℝ) - sI μ lam v) := by
  unfold Xi Yf sI gR
  push_cast
  rw [sum_sub_distrib, sum_sub_distrib]
  ring

theorem NI_link (L n : ℕ) (γ : ℝ) :
    D5TheoremG.NI L n γ = Om (fun u => Λ u) n
      (fun u v => ee (Xi (D5TheoremG.mu L) (D5TheoremG.lam0 L) γ (-γ) u v)) := by
  unfold D5TheoremG.NI Om
  rw [Ioo_eq_Icc]
  refine sum_congr rfl fun u _ => ?_
  dsimp only
  rw [Xi_neg, sI_link, sI_link]

theorem En_Xi_link (μ lam n : ℕ) (γ : ℝ) :
    En lam n (fun u v => ee (Xi μ lam γ (-γ) u v)) = Phi μ lam n γ := by
  unfold Phi
  congr 1; funext u v; rw [Xi_neg]

/-! ## (F1), (F2), (F3) for one `L`, under explicit conditions -/

/-- **(F1)** (D3 `lem:carries` (ii), (iv)) with `D5TheoremG`'s definitions, for one `L`, given
`ℓ ≥ 1` and `1/(2π√ℓ) ≤ η ≤ 1/4` (part of (E0)). -/
theorem F1_of {K₂ : ℝ} {L : ℕ} (hℓ : 1 ≤ D5TheoremG.ell L)
    (hη1 : 1 / (2 * π * Real.sqrt (D5TheoremG.ell L)) ≤ D5TheoremG.eta K₂ L)
    (hη2 : D5TheoremG.eta K₂ L ≤ 1 / 4) : D5TheoremG.F1 K₂ L := by
  have hell : D5TheoremG.ell L = D5TheoremG.lam0 L - D5TheoremG.mu L := by
    unfold D5TheoremG.ell D5TheoremG.lam0; omega
  intro n
  have hP : ∀ γ, D5TheoremG.Phi L n γ =
      (PhiR (D5TheoremG.mu L) (D5TheoremG.lam0 L) n γ : ℂ) := fun γ => by
    rw [Phi_link, Phi_eq_cos]
  refine ⟨fun γ => ?_, fun γ hγ => ?_, ?_⟩
  · rw [hP]
    unfold PhiR
    congr 1
    rw [one_div]
    congr 1
    refine sum_congr rfl fun V hV => ?_
    rw [N1_link L n V (mem_range.1 hV)]
  · rw [hP, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, PhiR_nonneg _ _ _ hγ⟩
  · simp_rw [hP, Complex.ofReal_re]
    rw [hell] at hℓ hη1 ⊢
    exact integral_PhiR_ge _ _ n hℓ hη1 hη2

/-- `0 ≤ s(u) - s_I(u) ≤ 2μ` for `u < 2^L`, `2μ ≤ L`. -/
theorem s_sub_sI {L u : ℕ} (hu : u < 2 ^ L) (hL : 2 * D5TheoremG.mu L ≤ L) :
    D5TheoremG.sI L u ≤ s u ∧ s u - D5TheoremG.sI L u ≤ 2 * D5TheoremG.mu L := by
  have hsub : D5TheoremG.Iset L ⊆ range L := by
    intro j hj; unfold D5TheoremG.Iset D5TheoremG.lam0 at hj; simp at hj ⊢; omega
  have hs := s_eq_sum_bit hu
  have hsplit := sum_sdiff hsub (f := fun j => bit u j)
  unfold D5TheoremG.sI
  rw [hs, ← hsplit]
  refine ⟨Nat.le_add_left _ _, ?_⟩
  rw [Nat.add_sub_cancel]
  calc ∑ j ∈ range L \ D5TheoremG.Iset L, bit u j ≤ ∑ j ∈ range L \ D5TheoremG.Iset L, 1 :=
        sum_le_sum fun j _ => bit_le_one u j
    _ = (range L \ D5TheoremG.Iset L).card := by simp
    _ = 2 * D5TheoremG.mu L := by
        rw [card_sdiff_of_subset hsub, card_range]
        unfold D5TheoremG.Iset D5TheoremG.lam0
        rw [Nat.card_Ico]; omega

/-- **(F2)** (D3 (eq:midprime)) with `D5TheoremG`'s definitions, for `L` with `2μ ≤ L`. -/
theorem F2_of {K₂ : ℝ} {L : ℕ} (hL : 2 * D5TheoremG.mu L ≤ L) : D5TheoremG.F2 K₂ L := by
  intro γ hγ n hn
  set η := D5TheoremG.eta K₂ L
  set μ := D5TheoremG.mu L
  have hη : 0 ≤ η := (abs_nonneg _).trans hγ
  unfold D5TheoremG.NN D5TheoremG.NI
  rw [← sum_sub_distrib, D5TheoremG.psi_eq_range]
  have hterm : ∀ u ∈ Ioo 0 n, ‖(Λ u : ℂ) * ee (γ * ((s u : ℝ) - s (n - u))) -
      (Λ u : ℂ) * ee (γ * ((D5TheoremG.sI L u : ℝ) - D5TheoremG.sI L (n - u)))‖ ≤
      8 * π * η * μ * Λ u := by
    intro u hu
    rw [mem_Ioo] at hu
    have hu2 : u < 2 ^ L := by omega
    have hv2 : n - u < 2 ^ L := by omega
    obtain ⟨a1, a2⟩ := s_sub_sI hu2 hL
    obtain ⟨b1, b2⟩ := s_sub_sI hv2 hL
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    have hdiff : ‖ee (γ * ((s u : ℝ) - s (n - u))) -
        ee (γ * ((D5TheoremG.sI L u : ℝ) - D5TheoremG.sI L (n - u)))‖ ≤ 8 * π * η * μ := by
      set A : ℝ := (s u : ℝ) - D5TheoremG.sI L u
      set B : ℝ := (s (n - u) : ℝ) - D5TheoremG.sI L (n - u)
      have hA0 : 0 ≤ A := by
        have : (D5TheoremG.sI L u : ℝ) ≤ s u := by exact_mod_cast a1
        simp only [A]; linarith
      have hB0 : 0 ≤ B := by
        have : (D5TheoremG.sI L (n - u) : ℝ) ≤ s (n - u) := by exact_mod_cast b1
        simp only [B]; linarith
      have hA1 : A ≤ 2 * μ := by
        simp only [A]; rw [← Nat.cast_sub a1]; exact_mod_cast a2
      have hB1 : B ≤ 2 * μ := by
        simp only [B]; rw [← Nat.cast_sub b1]; exact_mod_cast b2
      have e : ee (γ * ((s u : ℝ) - s (n - u))) =
          ee (γ * ((D5TheoremG.sI L u : ℝ) - D5TheoremG.sI L (n - u))) * ee (γ * (A - B)) := by
        rw [← ee_add]; congr 1; simp only [A, B]; ring
      rw [e, show ∀ z w : ℂ, z * w - z = z * (w - 1) from fun z w => by ring, norm_mul, norm_ee,
        one_mul]
      refine (norm_ee_sub_one_le' _).trans ?_
      rw [abs_mul]
      have hAB : |A - B| ≤ 2 * μ := abs_le.2 ⟨by linarith, by linarith⟩
      have : |γ| * |A - B| ≤ η * (2 * μ) := mul_le_mul hγ hAB (abs_nonneg _) hη
      have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
      calc 2 * π * (|γ| * |A - B|) ≤ 2 * π * (η * (2 * μ)) := by gcongr
        _ ≤ 8 * π * η * μ := by nlinarith [Real.pi_pos, mul_nonneg hη hμ0]
    calc Λ u * ‖_‖ ≤ Λ u * (8 * π * η * μ) := mul_le_mul_of_nonneg_left hdiff vonMangoldt_nonneg
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans (le_of_eq ?_))
  rw [← mul_sum]
  congr 1
  apply sum_subset
  · intro u hu; rw [mem_Ioo] at hu; rw [mem_range]; omega
  · intro u hu hu'
    rw [mem_range] at hu; rw [mem_Ioo] at hu'
    have : u = 0 := by omega
    subst this; simp

/-- `H = 2^{⌈μ/4⌉}` as a natural number. -/
noncomputable def Hn (L : ℕ) : ℕ := 2 ^ ⌈(D5TheoremG.mu L : ℝ) / 4⌉₊

theorem Hn_cast (L : ℕ) : ((Hn L : ℕ) : ℝ) = D5TheoremG.Hpar L := by
  unfold Hn D5TheoremG.Hpar; push_cast; rfl

theorem astar_link (L : ℕ) : astar (Hn L) = D5TheoremG.astar L := by
  unfold astar D5TheoremG.astar; rw [Hn_cast]

theorem ell_link (L : ℕ) : D5TheoremG.lam0 L - D5TheoremG.mu L = D5TheoremG.ell L := by
  unfold D5TheoremG.lam0 D5TheoremG.ell; omega

theorem Zp_link (K₂ : ℝ) (L : ℕ) :
    Zp (Hn L) (D5TheoremG.lam0 L) (D5TheoremG.mu L) (D5TheoremG.eta K₂ L) = D5TheoremG.Zpar K₂ L := by
  unfold Zp D5TheoremG.Zpar; rw [astar_link, ell_link]

theorem B1_link (C₂ : ℝ) (L : ℕ) : B1v C₂ L (D5TheoremG.mu L) = D5TheoremG.B1 C₂ L := rfl

/-- (M3) holds for every `L`. -/
theorem M3_of (L : ℕ) :
    (2 : ℝ) ^ ((D5TheoremG.mu L : ℝ) / 4) < Hn L + 1 ∧ Hn L ≤ 2 ^ D5TheoremG.mu L := by
  constructor
  · rw [Hn_cast, D5TheoremG.Hpar]
    have : (2 : ℝ) ^ ((D5TheoremG.mu L : ℝ) / 4) ≤ (2 : ℝ) ^ ⌈(D5TheoremG.mu L : ℝ) / 4⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    linarith
  · unfold Hn
    apply Nat.pow_le_pow_right (by norm_num)
    apply Nat.ceil_le.2
    have : (0 : ℝ) ≤ D5TheoremG.mu L := Nat.cast_nonneg _
    linarith

/-- **(F3)** (D3 (eq:momprime)) with `D5TheoremG`'s definitions, for one `L`, given P2 and the
conditions on `L` that its proof uses: `μ ≥ 1`, `2μ < L`, the frequency bound
`2KH2^{λ-μ} · 2^{μ/4} ≤ 2^λ` (from (E0)), `P ≤ X^{1/5}` (E4), `K ≥ 1`, (M1) and (M2). -/
theorem F3_of {C₂ K₂ : ℝ} {L : ℕ} (hP2 : P2C C₂) (hC : 0 ≤ C₂)
    (hμ1 : 1 ≤ D5TheoremG.mu L) (hμL : 2 * D5TheoremG.mu L < L)
    (hR : (2 * ((D5TheoremG.Kpar K₂ L * Hn L * 2 ^ (D5TheoremG.lam0 L - D5TheoremG.mu L) : ℕ) : ℝ)) *
      2 ^ ((D5TheoremG.mu L : ℝ) / 4) ≤ 2 ^ D5TheoremG.lam0 L)
    (hP : (2 : ℝ) ^ ((D5TheoremG.mu L : ℝ) / 8) ≤ ((2 : ℝ) ^ L) ^ ((1 : ℝ) / 5))
    (hK : 1 ≤ D5TheoremG.Kpar K₂ L)
    (hM1 : 4 * π ^ 2 * Real.exp 1 ^ 2 * (D5TheoremG.ell L : ℕ) * D5TheoremG.eta K₂ L ^ 2 ≤
      D5TheoremG.Kpar K₂ L ∧ 3 * Real.log L ≤ D5TheoremG.Kpar K₂ L)
    (hM2 : 1 ≤ D5TheoremG.Zpar K₂ L ∧ 3 / 2 ≤ D5TheoremG.astar L) : D5TheoremG.F3 C₂ K₂ L := by
  intro γ hγ n hn
  have hL : 1 ≤ L := by omega
  have hlam : D5TheoremG.lam0 L + D5TheoremG.mu L ≤ L := by unfold D5TheoremG.lam0; omega
  have hml : D5TheoremG.mu L < D5TheoremG.lam0 L := by unfold D5TheoremG.lam0; omega
  have hT := transfer_Lambda hP2 hC hμ1 hR hlam hn hP
  have hM1' : 4 * π ^ 2 * Real.exp 1 ^ 2 * ((D5TheoremG.lam0 L - D5TheoremG.mu L : ℕ) : ℝ) *
      D5TheoremG.eta K₂ L ^ 2 ≤ D5TheoremG.Kpar K₂ L ∧ 3 * Real.log L ≤ D5TheoremG.Kpar K₂ L := by
    rw [ell_link]; exact hM1
  have hM2' : 1 ≤ Zp (Hn L) (D5TheoremG.lam0 L) (D5TheoremG.mu L) (D5TheoremG.eta K₂ L) ∧
      3 / 2 ≤ astar (Hn L) := by rw [Zp_link, astar_link]; exact hM2
  have h2 : |-γ| ≤ D5TheoremG.eta K₂ L := by rw [abs_neg]; exact hγ
  have := prop_moments (fun u => vonMangoldt_nonneg) hT hml hK hL hM1' hM2' (M3_of L) hγ h2
  rw [Zp_link, B1_link] at this
  rw [NI_link, Phi_link, ← En_Xi_link, psi_link]
  refine this.trans (le_of_eq ?_)
  rw [div_eq_mul_inv]

end DigitSums.D5SmallFreq

#print axioms DigitSums.D5SmallFreq.F3_of
#print axioms DigitSums.D5SmallFreq.minor_arc
#print axioms DigitSums.D5SmallFreq.transfer_Lambda
#print axioms DigitSums.D5SmallFreq.F1_of
#print axioms DigitSums.D5SmallFreq.F2_of
