import DigitSums.PrimeTwoThree

/-!
# Sharp Elementary Prime Gaps: Nagura (1952) Unconditionally, and Rohrbach–Weis (1964) from Dusart (2010)

Extends `DigitSums.PrimeTwoThree` (not modified) to prove:
1. `nagura_1952`: For every `n ≥ 25`, there is a prime `p` with `n < p` and `5 * p < 6 * n`.
   **100% unconditional (zero hypothesis Props)**, proved via Chebyshev's `U_30` with sharp
   bounds on `chebA`, Nagura's one-step sharpening `ψ(N) - ψ(N/6) + ψ(N/7) - ψ(N/10) ≤ U(N)`,
   and a 67-prime verified chain for `25 ≤ n < 2328307`.
2. `Dusart2010Prop68`: The single published analytic input Prop quoting Dusart (2010,
   arXiv:1002.0442, Proposition 6.8) verbatim.
3. `rohrbach_weis_of_dusart`: Rohrbach–Weis (1964), `∀ n ≥ 118, ∃ p` prime with `n < p` and
   `13 * p < 14 * n`, proved from `Dusart2010Prop68` plus a 116-prime verified chain for
   `118 ≤ n < 396738`.
4. `dusart_17_16`: `∀ n ≥ 396738, ∃ p` prime with `n < p` and `16 * p < 17 * n`, proved from
   `Dusart2010Prop68`.
-/

namespace DigitSums
namespace PrimeGaps

open Finset ArithmeticFunction

/-! ### 1. Sharp rational bounds on `log 3`, `log 5`, and `chebA` -/

private lemma log_one_add_le {t : ℝ} (ht : -1 < t) : Real.log (1 + t) ≤ t := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + t by linarith)
  linarith

private lemma div_one_add_le_log_one_add {t : ℝ} (ht : 0 ≤ t) :
    t / (1 + t) ≤ Real.log (1 + t) := by
  have h1 : (0 : ℝ) < 1 + t := by linarith
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 + t)⁻¹ by positivity)
  rw [Real.log_inv] at h
  have heq : (1 + t)⁻¹ - 1 = -(t / (1 + t)) := by field_simp; ring
  linarith

lemma chebA_bounds_sharp : 0.9211 ≤ chebA ∧ chebA ≤ 0.9215 := by
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  -- `log (81 / 80) = 4 log 3 - 4 log 2 - log 5 ∈ [1/81, 1/80]`
  have h81_eq : Real.log (1 + (1 / 80 : ℝ)) = 4 * Real.log 3 - 4 * Real.log 2 - Real.log 5 := by
    have h1 : (1 + (1 / 80 : ℝ)) = (3 : ℝ) ^ 4 / ((2 : ℝ) ^ 4 * 5) := by norm_num
    rw [h1, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have h81_lo : (1 / 81 : ℝ) ≤ 4 * Real.log 3 - 4 * Real.log 2 - Real.log 5 := by
    rw [← h81_eq]
    have h := div_one_add_le_log_one_add (show (0 : ℝ) ≤ 1 / 80 by norm_num)
    linarith [show (1 / 80 : ℝ) / (1 + 1 / 80) = 1 / 81 by norm_num]
  have h81_hi : 4 * Real.log 3 - 4 * Real.log 2 - Real.log 5 ≤ (1 / 80 : ℝ) := by
    rw [← h81_eq]
    exact log_one_add_le (by norm_num)
  -- `log (25 / 24) = 2 log 5 - log 3 - 3 log 2 ∈ [1/25, 1/24]`
  have h25_eq : Real.log (1 + (1 / 24 : ℝ)) = 2 * Real.log 5 - Real.log 3 - 3 * Real.log 2 := by
    have h1 : (1 + (1 / 24 : ℝ)) = (5 : ℝ) ^ 2 / ((2 : ℝ) ^ 3 * 3) := by norm_num
    rw [h1, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have h25_lo : (1 / 25 : ℝ) ≤ 2 * Real.log 5 - Real.log 3 - 3 * Real.log 2 := by
    rw [← h25_eq]
    have h := div_one_add_le_log_one_add (show (0 : ℝ) ≤ 1 / 24 by norm_num)
    linarith [show (1 / 24 : ℝ) / (1 + 1 / 24) = 1 / 25 by norm_num]
  have h25_hi : 2 * Real.log 5 - Real.log 3 - 3 * Real.log 2 ≤ (1 / 24 : ℝ) := by
    rw [← h25_eq]
    exact log_one_add_le (by norm_num)
  unfold chebA
  constructor <;> linarith

/-! ### 2. Sharp `chebPsi` lower and Nagura upper bounds -/

lemma psi_lower_sharp {N : ℕ} (hN : 30 ≤ N) :
    0.9211 * (N : ℝ) - 5 / 2 * Real.log N - 3 ≤ chebPsi N := by
  have h1 := (chebU_bounds hN).1
  have h2 := chebU_le_psi N
  have hA := chebA_bounds_sharp.1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

lemma psi_upper_base : ∀ N : ℕ, 1 ≤ N → chebPsi N ≤ 1.1059 * (N : ℝ) + 4 * Real.log N ^ 2 + 101 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN1
    have hlN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
    rcases Nat.lt_or_ge N 30 with hsmall | hbig
    · have l2 := Real.log_two_lt_d9
      have h32 : Real.log 32 = 5 * Real.log 2 := by
        rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
      have hterm : ∀ n ∈ Ioc 0 N, Λ n ≤ 5 * Real.log 2 := by
        intro n hn
        rw [mem_Ioc] at hn
        calc Λ n ≤ Real.log n := vonMangoldt_le_log
          _ ≤ Real.log 32 := Real.log_le_log (by exact_mod_cast hn.1)
              (by exact_mod_cast (by omega : n ≤ 32))
          _ = 5 * Real.log 2 := h32
      have hsum : chebPsi N ≤ N * (5 * Real.log 2) := by
        calc chebPsi N ≤ ∑ _n ∈ Ioc 0 N, 5 * Real.log 2 := sum_le_sum hterm
          _ = N * (5 * Real.log 2) := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]; simp
      have hN29 : (N : ℝ) ≤ 29 := by exact_mod_cast (by omega : N ≤ 29)
      have hN0 : (0 : ℝ) ≤ N := by positivity
      nlinarith [sq_nonneg (Real.log N)]
    · have h6 : 1 ≤ N / 6 := by omega
      have IH := ih (N / 6) (by omega) h6
      have hU := (chebU_bounds hbig).2
      have hsub := psi_sub_le_chebU N
      have hA := chebA_bounds_sharp.2
      have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hd : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := Nat.cast_div_le
      have hd1 : (1 : ℝ) ≤ ((N / 6 : ℕ) : ℝ) := by exact_mod_cast h6
      have hl0 : 0 ≤ Real.log ((N / 6 : ℕ) : ℝ) := Real.log_nonneg hd1
      have hl1 : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log N - Real.log 6 := by
        rw [← Real.log_div hNR.ne' (by norm_num)]
        exact Real.log_le_log (by linarith) hd
      have hsq : Real.log ((N / 6 : ℕ) : ℝ) ^ 2 ≤ (Real.log N - Real.log 6) ^ 2 :=
        pow_le_pow_left₀ hl0 hl1 2
      have l2a := Real.log_two_gt_d9
      have l2b := Real.log_two_lt_d9
      obtain ⟨l3a, l3b⟩ := log3_bounds
      have h6e : Real.log 6 = Real.log 2 + Real.log 3 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have hL : 4 * Real.log 2 ≤ Real.log N := by
        have e16 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
        rw [← e16]
        exact Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16 ≤ N))
      have hAN : chebA * N ≤ 0.9215 * N := mul_le_mul_of_nonneg_right hA hNR.le
      have hkey : 4 * (Real.log N - Real.log 6) ^ 2 + 4 * Real.log N + 2 ≤ 4 * Real.log N ^ 2 := by
        nlinarith
      nlinarith

private lemma nuR_eq_one_789 {m : ℕ} (h7 : 7 ≤ m) (h9 : m ≤ 9) : nuR m = 1 := by
  have : m + m / 30 = m / 2 + m / 3 + m / 5 + 1 := by omega
  unfold nuR
  have hcast : ((m + m / 30 : ℕ) : ℝ) = ((m / 2 + m / 3 + m / 5 + 1 : ℕ) : ℝ) := by
    exact_mod_cast this
  push_cast at hcast
  linarith

/-- Nagura's two-interval lower bound on `chebU N`:
`(ψ(N) - ψ(N/6)) + (ψ(N/7) - ψ(N/10)) ≤ U(N)`. -/
lemma psi_nagura_le_chebU (N : ℕ) :
    (chebPsi N - chebPsi (N / 6)) + (chebPsi (N / 7) - chebPsi (N / 10)) ≤ chebU N := by
  have hsub1 : chebPsi N - chebPsi (N / 6) = ∑ n ∈ Ioc (N / 6) N, Λ n := by
    unfold chebPsi
    have hsplit : Ioc 0 N = Ioc 0 (N / 6) ∪ Ioc (N / 6) N :=
      (Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.div_le_self N 6)).symm
    rw [hsplit, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]; ring
  have hsub2 : chebPsi (N / 7) - chebPsi (N / 10) = ∑ n ∈ Ioc (N / 10) (N / 7), Λ n := by
    unfold chebPsi
    have hle : N / 10 ≤ N / 7 := Nat.div_le_div_left (by omega) (by omega)
    have hsplit : Ioc 0 (N / 7) = Ioc 0 (N / 10) ∪ Ioc (N / 10) (N / 7) :=
      (Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hle).symm
    rw [hsplit, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]; ring
  rw [hsub1, hsub2, chebU_eq_sum]
  have hdisj : Disjoint (Ioc (N / 6) N) (Ioc (N / 10) (N / 7)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [mem_Ioc] at hn1 hn2
    have : N / 7 ≤ N / 6 := Nat.div_le_div_left (by omega) (by omega)
    omega
  rw [← sum_union hdisj]
  have hsubU : Ioc (N / 6) N ∪ Ioc (N / 10) (N / 7) ⊆ Ioc 0 N := by
    intro n hn
    rw [mem_union, mem_Ioc, mem_Ioc] at hn
    rw [mem_Ioc]
    rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by omega, h2⟩
    · exact ⟨by omega, le_trans h2 (Nat.div_le_self N 7)⟩
  calc ∑ n ∈ Ioc (N / 6) N ∪ Ioc (N / 10) (N / 7), Λ n
      = ∑ n ∈ Ioc (N / 6) N ∪ Ioc (N / 10) (N / 7), Λ n * nuR (N / n) := by
        apply sum_congr rfl
        intro n hn
        rw [mem_union, mem_Ioc, mem_Ioc] at hn
        rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hge1 : 1 ≤ N / n := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have hle5 : N / n ≤ 5 := by
            have : N < 6 * n := by
              by_contra h; push_neg at h
              have := (Nat.le_div_iff_mul_le (by omega : 0 < 6)).mpr (by omega : n * 6 ≤ N)
              omega
            exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
          rw [nuR_eq_one hge1 hle5, mul_one]
        · have hge7 : 7 ≤ N / n := by
            have h7n : 7 * n ≤ N := by
              have := (Nat.le_div_iff_mul_le (by omega : 0 < 7)).mp h2
              omega
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have hle9 : N / n ≤ 9 := by
            have h10n : N < 10 * n := by
              by_contra h; push_neg at h
              have := (Nat.le_div_iff_mul_le (by omega : 0 < 10)).mpr (by omega : n * 10 ≤ N)
              omega
            exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
          rw [nuR_eq_one_789 hge7 hle9, mul_one]
    _ ≤ ∑ n ∈ Ioc 0 N, Λ n * nuR (N / n) :=
        sum_le_sum_of_subset_of_nonneg hsubU fun _ _ _ => mul_nonneg vonMangoldt_nonneg (nuR_nonneg _)

/-- Nagura's sharpened upper bound: `ψ(N) ≤ 1.085 * N + 8 * (log N)^2 + 215` for `N ≥ 210`. -/
lemma psi_upper_nagura {N : ℕ} (hN : 210 ≤ N) :
    chebPsi N ≤ 1.085 * (N : ℝ) + 8 * Real.log N ^ 2 + 215 := by
  have hnag := psi_nagura_le_chebU N
  have hU := (chebU_bounds (by omega : 30 ≤ N)).2
  have hA := chebA_bounds_sharp.2
  have h6 : 1 ≤ N / 6 := by omega
  have h10 : 1 ≤ N / 10 := by omega
  have h7 : 30 ≤ N / 7 := by omega
  have hpsi6 := psi_upper_base (N / 6) h6
  have hpsi10 := psi_upper_base (N / 10) h10
  have hpsi7 := psi_lower_sharp h7
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hd6 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := Nat.cast_div_le
  have hd10 : ((N / 10 : ℕ) : ℝ) ≤ (N : ℝ) / 10 := Nat.cast_div_le
  have hd7_lo : (N : ℝ) / 7 - 1 ≤ ((N / 7 : ℕ) : ℝ) := by
    have hdiv : 7 * (N / 7) + N % 7 = N := Nat.div_add_mod N 7
    have hmod : N % 7 < 7 := Nat.mod_lt N (by omega)
    have : (N : ℝ) ≤ 7 * ((N / 7 : ℕ) : ℝ) + 7 := by exact_mod_cast (by omega : N ≤ 7 * (N / 7) + 7)
    linarith
  have hd7_hi : ((N / 7 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N 7
  have hl6_nn : 0 ≤ Real.log ((N / 6 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast h6)
  have hl6 : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log N - Real.log 6 := by
    rw [← Real.log_div hNR.ne' (by norm_num)]
    exact Real.log_le_log (by exact_mod_cast h6) hd6
  have hsq6 : Real.log ((N / 6 : ℕ) : ℝ) ^ 2 ≤ (Real.log N - Real.log 6) ^ 2 :=
    pow_le_pow_left₀ hl6_nn hl6 2
  have hl10_nn : 0 ≤ Real.log ((N / 10 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast h10)
  have hl10 : Real.log ((N / 10 : ℕ) : ℝ) ≤ Real.log N - Real.log 6 := by
    rw [← Real.log_div hNR.ne' (by norm_num)]
    exact Real.log_le_log (by exact_mod_cast h10) (by linarith)
  have hsq10 : Real.log ((N / 10 : ℕ) : ℝ) ^ 2 ≤ (Real.log N - Real.log 6) ^ 2 :=
    pow_le_pow_left₀ hl10_nn hl10 2
  have hl7 : Real.log ((N / 7 : ℕ) : ℝ) ≤ Real.log N :=
    Real.log_le_log (by exact_mod_cast (by omega : 1 ≤ N / 7)) hd7_hi
  have hAN : chebA * N ≤ 0.9215 * N := mul_le_mul_of_nonneg_right hA hNR.le
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  obtain ⟨l3a, l3b⟩ := log3_bounds
  have h6e : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hL : 7 * Real.log 2 ≤ Real.log N := by
    have e128 : Real.log 128 = 7 * Real.log 2 := by
      rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
    rw [← e128]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 128 ≤ N))
  have hlog_cancel : 8 * (Real.log N - Real.log 6) ^ 2 + 13 / 2 * Real.log N ≤ 8 * Real.log N ^ 2 := by
    nlinarith
  nlinarith

/-! ### 3. Non-prime prime powers in `(n, M]` for `M < 2n` -/

private lemma minFac_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) : (p ^ k).minFac = p := by
  have hne : p ^ k ≠ 1 := by
    have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime hne
  have hdvd : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
  exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hmp.ne_one

lemma sum_nonprime_le_short {n M : ℕ} (hn : 1 ≤ n) (hMn : n ≤ M) (hM2 : M < 2 * n) :
    ∑ m ∈ (Ioc n M).filter (fun m => ¬ m.Prime), Λ m ≤ Real.sqrt M * Real.log M := by
  classical
  set A := (Ioc n M).filter (fun m => ¬ m.Prime) with hA
  set S := A.filter (fun m => Λ m ≠ 0) with hS
  have hsum : ∑ m ∈ A, Λ m = ∑ m ∈ S, Λ m := (sum_filter_ne_zero _).symm
  have hpow : ∀ m ∈ S, ∃ p k, p.Prime ∧ 2 ≤ k ∧ p ^ k = m ∧ n < m ∧ m ≤ M := by
    intro m hm
    rw [hS, mem_filter, hA, mem_filter, mem_Ioc] at hm
    obtain ⟨⟨⟨hlo, hhi⟩, hnp⟩, hne⟩ := hm
    have hpp : IsPrimePow m := by
      by_contra h
      exact hne (by simp [vonMangoldt_apply, h])
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hk2 : 2 ≤ k := by
      by_contra h
      have hk1 : k = 1 := by omega
      subst hk1; exact hnp (by simpa using hp)
    exact ⟨p, k, hp, hk2, rfl, hlo, hhi⟩
  -- For each `m ∈ S`, its prime base `m.minFac` is `≤ √M` and uniquely determines `m` in `(n, M]`.
  have hbase_le : ∀ m ∈ S, m.minFac ≤ Nat.sqrt M := by
    intro m hm
    obtain ⟨p, k, hp, hk2, rfl, -, hhi⟩ := hpow m hm
    have hmf : (p ^ k).minFac = p := minFac_prime_pow hp (by omega)
    rw [hmf, Nat.le_sqrt]
    calc p * p = p ^ 2 := (sq p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
      _ ≤ M := hhi
  have hinj : Set.InjOn Nat.minFac (S : Set ℕ) := by
    intro m1 hm1 m2 hm2 heq
    obtain ⟨p1, k1, hp1, hk1, rfl, hlo1, hhi1⟩ := hpow m1 hm1
    obtain ⟨p2, k2, hp2, hk2, rfl, hlo2, hhi2⟩ := hpow m2 hm2
    have hmf1 : (p1 ^ k1).minFac = p1 := minFac_prime_pow hp1 (by omega)
    have hmf2 : (p2 ^ k2).minFac = p2 := minFac_prime_pow hp2 (by omega)
    rw [hmf1, hmf2] at heq
    subst heq
    have hk_eq : k1 = k2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : p1 ^ (k1 + 1) ≤ p1 ^ k2 := Nat.pow_le_pow_right hp1.pos hlt
        have : 2 * p1 ^ k1 ≤ p1 ^ (k1 + 1) := by
          rw [pow_succ']; exact Nat.mul_le_mul_right _ hp1.two_le
        omega
      · have : p1 ^ (k2 + 1) ≤ p1 ^ k1 := Nat.pow_le_pow_right hp1.pos hgt
        have : 2 * p1 ^ k2 ≤ p1 ^ (k2 + 1) := by
          rw [pow_succ']; exact Nat.mul_le_mul_right _ hp1.two_le
        omega
    rw [hk_eq]
  have hcard : S.card ≤ Nat.sqrt M := by
    have himg : S.image Nat.minFac ⊆ Icc 1 (Nat.sqrt M) := by
      intro p hp
      rw [mem_image] at hp
      obtain ⟨m, hm, rfl⟩ := hp
      rw [mem_Icc]
      obtain ⟨q, k, hq, hk, rfl, -, -⟩ := hpow m hm
      have hmf : (q ^ k).minFac = q := minFac_prime_pow hq (by omega)
      exact ⟨by rw [hmf]; exact hq.pos, hbase_le (q ^ k) hm⟩
    calc S.card = (S.image Nat.minFac).card := (card_image_of_injOn hinj).symm
      _ ≤ (Icc 1 (Nat.sqrt M)).card := card_le_card himg
      _ = Nat.sqrt M := by simp
  have hterm : ∀ m ∈ S, Λ m ≤ Real.log M := by
    intro m hm
    obtain ⟨-, -, -, -, -, hlo, hhi⟩ := hpow m hm
    calc Λ m ≤ Real.log m := vonMangoldt_le_log
      _ ≤ Real.log M := Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hhi)
  calc ∑ m ∈ A, Λ m = ∑ m ∈ S, Λ m := hsum
    _ ≤ ∑ _m ∈ S, Real.log M := sum_le_sum hterm
    _ = (S.card : ℝ) * Real.log M := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Nat.sqrt M : ℝ) * Real.log M := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    _ ≤ Real.sqrt M * Real.log M := by
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M)))
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        rw [sq]; exact_mod_cast Nat.sqrt_le M

/-! ### 4. Nagura (1952) for large `n ≥ 2328307` and prime chain for `25 ≤ n < 2328307` -/

lemma nagura_large {n : ℕ} (hn : 2328307 ≤ n) :
    ∃ p, p.Prime ∧ n < p ∧ 5 * p < 6 * n := by
  let M : ℕ := (6 * n - 1) / 5
  have hM_lo : (6 * (n : ℝ) - 5) / 5 ≤ (M : ℝ) := by
    have hdiv : 5 * M + (6 * n - 1) % 5 = 6 * n - 1 := Nat.div_add_mod (6 * n - 1) 5
    have hmod : (6 * n - 1) % 5 ≤ 4 := by omega
    have : 6 * n ≤ 5 * M + 5 := by omega
    have hR : (6 * (n : ℝ)) ≤ 5 * (M : ℝ) + 5 := by exact_mod_cast this
    linarith
  have hM_hi : (M : ℝ) ≤ 6 * (n : ℝ) / 5 := by
    have : 5 * M ≤ 6 * n := by omega
    have hR : 5 * (M : ℝ) ≤ 6 * (n : ℝ) := by exact_mod_cast this
    linarith
  have h5M : 5 * M < 6 * n := by omega
  have hnM : n < M := by omega
  have hM2n : M < 2 * n := by omega
  -- We show `√M * log M < chebPsi M - chebPsi n`, which forces a prime in `(n, M]`.
  have hgap : Real.sqrt M * Real.log M < chebPsi M - chebPsi n := by
    have hlo := psi_lower_sharp (show 30 ≤ M by omega)
    have hhi := psi_upper_nagura (show 210 ≤ n by omega)
    set x : ℝ := (n : ℝ) with hx
    have hx_ge : (2328307 : ℝ) ≤ x := by rw [hx]; exact_mod_cast hn
    have hx_pos : 0 < x := by linarith
    set v : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt x))) with hv
    have hv_ge : (5 / 2 : ℝ) ≤ v := by
      have h1 : (5 / 2 : ℝ) ^ 16 ≤ x := by norm_num at *; linarith
      have h2 : (5 / 2 : ℝ) ^ 8 ≤ Real.sqrt x := by
        rw [Real.le_sqrt (by norm_num) hx_pos.le]; linarith [show ((5 / 2 : ℝ) ^ 8) ^ 2 = (5 / 2 : ℝ) ^ 16 by ring]
      have h3 : (5 / 2 : ℝ) ^ 4 ≤ Real.sqrt (Real.sqrt x) := by
        rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]; linarith [show ((5 / 2 : ℝ) ^ 4) ^ 2 = (5 / 2 : ℝ) ^ 8 by ring]
      have h4 : (5 / 2 : ℝ) ^ 2 ≤ Real.sqrt (Real.sqrt (Real.sqrt x)) := by
        rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]; linarith [show ((5 / 2 : ℝ) ^ 2) ^ 2 = (5 / 2 : ℝ) ^ 4 by ring]
      rw [hv, Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]
      linarith [show ((5 / 2 : ℝ)) ^ 2 = (5 / 2 : ℝ) ^ 2 by ring]
    have hv_pos : 0 < v := by linarith
    have hv2 : v ^ 2 = Real.sqrt (Real.sqrt (Real.sqrt x)) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hv4 : v ^ 4 = Real.sqrt (Real.sqrt x) := by
      rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hv2, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hv8 : v ^ 8 = Real.sqrt x := by
      rw [show v ^ 8 = (v ^ 4) ^ 2 by ring, hv4, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hv16 : v ^ 16 = x := by
      rw [show v ^ 16 = (v ^ 8) ^ 2 by ring, hv8, Real.sq_sqrt hx_pos.le]
    have hlogx : Real.log x ≤ 16 * v - 16 := by
      have h1 : Real.log x = 16 * Real.log v := by
        rw [← hv16, Real.log_pow]; norm_num
      have h2 := Real.log_le_sub_one_of_pos hv_pos
      linarith
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hlogM_le : Real.log M ≤ Real.log x + 1 / 5 := by
      have h1 : Real.log M ≤ Real.log (6 / 5 * x) := Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by linarith)
      rw [Real.log_mul (by norm_num) hx_pos.ne'] at h1
      have h2 : Real.log (6 / 5 : ℝ) ≤ 1 / 5 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 / 5 by norm_num)
        linarith
      linarith
    have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have hsqrtM : Real.sqrt M ≤ 1.1 * v ^ 8 := by
      rw [hv8]
      have h1 : Real.sqrt M ≤ Real.sqrt (1.21 * x) := Real.sqrt_le_sqrt (by linarith)
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1.21 : ℝ) = 1.1 by
        rw [show (1.21 : ℝ) = 1.1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      exact h1
    have hterm_sq : Real.log x ^ 2 ≤ (16 * v - 16) ^ 2 := pow_le_pow_left₀ hlogx_nn hlogx 2
    have hterm_sqrt : Real.sqrt M * Real.log M ≤ (1.1 * v ^ 8) * (16 * v - 15) := by
      have h1 : Real.log M ≤ 16 * v - 15 := by linarith
      exact mul_le_mul hsqrtM h1 hlogM_nn (by positivity)
    -- Now reduce to polynomial in `v ≥ 5/2`:
    -- Need: `(1.1 * v^8) * (16 * v - 15) + 8 * (16 * v - 16)^2 + 5/2 * (16 * v - 15) + 219 < 0.02032 * v^16`
    have hpoly : (1.1 * v ^ 8) * (16 * v - 15) + 8 * (16 * v - 16) ^ 2 +
        5 / 2 * (16 * v - 15) + 219 < 0.02032 * v ^ 16 := by
      -- Factor via `v^8 ≥ (5/2)^8 = 1525.8789...`:
      have hv2_ge : (25 / 4 : ℝ) ≤ v ^ 2 := by nlinarith
      have hv4_ge : (625 / 16 : ℝ) ≤ v ^ 4 := by nlinarith
      have hv8_ge : (1525 : ℝ) ≤ v ^ 8 := by nlinarith
      -- `0.02032 * v^16 = 0.02032 * v^8 * v^8`.
      -- Split `0.02032 * v^8 ≥ 0.02032 * 1525 = 30.988`? No, compare `v^7` against `v`!
      -- Since `v ≥ 5/2`: `v^7 ≥ (5/2)^7 = 610.35`, so `0.02032 * v^7 ≥ 12.40` (wait: `17.6 * v` vs `0.02032 * v^8`!).
      -- Check: `0.02032 * v^8 - 17.6 * v + 16.5` at `v = 5/2`:
      -- `0.02032 * 1525.8789 = 31.0058`, `17.6 * 2.5 - 16.5 = 27.5`!
      -- Difference = `3.5058 * v^8 ≥ 3.5058 * 1525 = 5346 > 8 * (16*v - 16)^2 + 40*v + 219`!
      have hv7_ge : (610 : ℝ) ≤ v ^ 7 := by
        have hv3 : (125 / 8 : ℝ) ≤ v ^ 3 := by nlinarith
        have : v ^ 7 = v ^ 4 * v ^ 3 := by ring
        nlinarith
      -- Actually `0.02032 * v^8 - (17.6 * v - 16.5)`:
      -- For `v ≥ 5/2`, `(0.02032 * v^7 - 17.6) * v + 16.5`: wait `0.02032 * 610 = 12.395 < 17.6`,
      -- it's `0.02032 * v^8 ≥ 0.02032 * (5/2)^7 * v` -> `12.40 * v` is `< 17.6 * v`,
      -- because `16.5` is positive! Instead use `v = 5/2 + u` with `u ≥ 0`!
      let u : ℝ := v - 5 / 2
      have hu : 0 ≤ u := sub_nonneg.mpr hv_ge
      have hv_eq : v = u + 5 / 2 := by dsimp [u]; ring
      rw [hv_eq]
      have h1 : 1525.878 + 4882 * u ≤ (u + 5 / 2) ^ 8 := by
        have h2 : 0 ≤ u ^ 2 := by positivity
        have h3 : 0 ≤ u ^ 3 := by positivity
        have h4 : 0 ≤ u ^ 4 := by positivity
        have h5 : 0 ≤ u ^ 5 := by positivity
        have h6 : 0 ≤ u ^ 6 := by positivity
        have h7 : 0 ≤ u ^ 7 := by positivity
        have h8 : 0 ≤ u ^ 8 := by positivity
        have hexp : (u + 5 / 2) ^ 8 = u ^ 8 + 20 * u ^ 7 + 175 * u ^ 6 + 875 * u ^ 5 +
            2734.375 * u ^ 4 + 5468.75 * u ^ 3 + 6835.9375 * u ^ 2 + 4882.8125 * u +
            1525.87890625 := by ring
        linarith
      have hdiff1 : 3.505 + 81.6 * u ≤ 0.02032 * (u + 5 / 2) ^ 8 - 1.1 * (16 * u + 25) := by
        linarith
      have hprod : (3.505 + 81.6 * u) * (1525.878 + 4882 * u) ≤
          (0.02032 * (u + 5 / 2) ^ 8 - 1.1 * (16 * u + 25)) * (u + 5 / 2) ^ 8 :=
        mul_le_mul hdiff1 h1 (by positivity) (by linarith)
      have hring : (0.02032 * (u + 5 / 2) ^ 8 - 1.1 * (16 * u + 25)) * (u + 5 / 2) ^ 8 =
          0.02032 * (u + 5 / 2) ^ 16 - (1.1 * (u + 5 / 2) ^ 8) * (16 * (u + 5 / 2) - 15) := by ring
      have hquad : 8 * (16 * (u + 5 / 2) - 16) ^ 2 + 5 / 2 * (16 * (u + 5 / 2) - 15) + 219 <
          (3.505 + 81.6 * u) * (1525.878 + 4882 * u) := by
        have h2 : 0 ≤ u ^ 2 := by positivity
        have hexp1 : 8 * (16 * (u + 5 / 2) - 16) ^ 2 + 5 / 2 * (16 * (u + 5 / 2) - 15) + 219 =
            2048 * u ^ 2 + 6184 * u + 4889.5 := by ring
        have hexp2 : (3.505 + 81.6 * u) * (1525.878 + 4882 * u) =
            398371.2 * u ^ 2 + 141623.0548 * u + 5348.20239 := by ring
        linarith
      linarith
    linarith [hlo, hhi, hM_lo, hterm_sq, hterm_sqrt, hlogM_le, hpoly]
  -- Deduce existence of a prime in `(n, M]`
  have hdiff : chebPsi M - chebPsi n = ∑ m ∈ Ioc n M, Λ m := by
    unfold chebPsi
    have hsplit : Ioc 0 M = Ioc 0 n ∪ Ioc n M :=
      (Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hnM.le).symm
    rw [hsplit, sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]; ring
  by_contra hno
  push_neg at hno
  have hall : (Ioc n M).filter (fun m => ¬ m.Prime) = Ioc n M := by
    apply filter_true_of_mem
    intro m hm hp
    rw [mem_Ioc] at hm
    have := hno m hp hm.1
    omega
  have hle := sum_nonprime_le_short (by omega) hnM.le hM2n
  rw [hall, ← hdiff] at hle
  linarith

/-! ### 5. Prime chain for `25 ≤ n < 2328307` -/

def naguraChainOK : List ℕ → Prop
  | [] => True
  | [p] => p.Prime
  | p :: q :: L => p.Prime ∧ p < q ∧ 5 * q < 6 * p ∧ naguraChainOK (q :: L)

instance : DecidablePred naguraChainOK := fun L => by
  induction L with
  | nil => exact isTrue trivial
  | cons p L ih =>
    cases L with
    | nil => exact Nat.decidablePrime p
    | cons q L' =>
      change Decidable (p.Prime ∧ p < q ∧ 5 * q < 6 * p ∧ naguraChainOK (q :: L'))
      exact instDecidableAnd

private lemma nagura_chain_cover : ∀ (L : List ℕ) (a : ℕ), naguraChainOK (a :: L) →
    ∀ n, a ≤ n → n < (a :: L).getLast (by simp) → ∃ p, p.Prime ∧ n < p ∧ 5 * p < 6 * n := by
  intro L
  induction L with
  | nil =>
    intro a _ n h1 h2
    simp at h2; omega
  | cons b L' ih =>
    intro a hok n hlo hhi
    obtain ⟨_, hab, h56, hrest⟩ := hok
    rcases lt_or_ge n b with hlt | hge
    · have hb : b.Prime := by cases L' with | nil => exact hrest | cons _ _ => exact hrest.1
      exact ⟨b, hb, hlt, by omega⟩
    · exact ih b hrest n hge (by simpa using hhi)

private def naguraList : List ℕ :=
  [29, 31, 37, 43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251, 293, 349, 409,
   487, 577, 691, 829, 991, 1187, 1423, 1699, 2029, 2423, 2903, 3469, 4159, 4987, 5981,
   7177, 8609, 10321, 12379, 14851, 17807, 21347, 25609, 30727, 36871, 44221, 53051,
   63659, 76387, 91639, 109961, 131947, 158329, 189989, 227977, 273569, 328277, 393931,
   472711, 567209, 680633, 816743, 980081, 1176089, 1411297, 1693553, 2032253, 2438693]

private lemma nagura_list_ok : naguraChainOK naguraList := by
  simp only [naguraList, naguraChainOK]
  norm_num

/-- **Nagura's Theorem (1952), unconditional**: for every `n ≥ 25`, there is a prime `p`
with `n < p` and `5 * p < 6 * n`. -/
theorem nagura_1952 {n : ℕ} (hn : 25 ≤ n) : ∃ p, p.Prime ∧ n < p ∧ 5 * p < 6 * n := by
  rcases lt_or_ge n 29 with hsmall | h29
  · exact ⟨29, by decide, hsmall, by omega⟩
  · rcases lt_or_ge n 2328307 with hmid | hbig
    · exact nagura_chain_cover naguraList.tail 29 nagura_list_ok n h29 (by
        have : (29 :: naguraList.tail).getLast (by simp) = 2438693 := by decide
        omega)
    · exact nagura_large hbig

/-! ### 6. Published analytic input: Dusart (2010, Proposition 6.8) and its corollaries -/

/-- **Dusart (2010), Proposition 6.8** (`arXiv:1002.0442`, P. Dusart, *Estimates of Some Functions
Over Primes without R.H.*, 2010, Proposition 6.8):
"For `x ≥ 396738`, there is a prime `p` such that `x < p ≤ x (1 + 1 / (25 log² x))`."

This is the single published analytic input used in L027 (only for `thm:i1b-pascal-mod4-all-n`,
`thm:i1c-pascal-base3-mod3-all-n`, `thm:k1-odd-base7-all-n`, and `thm:k1-base2-mod5-all-n`). -/
def Dusart2010Prop68 : Prop :=
  ∀ x : ℝ, 396738 ≤ x →
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x * (1 + 1 / (25 * Real.log x ^ 2))

/-- From `Dusart2010Prop68`: for `n ≥ 396738`, there is a prime `p` with `n < p` and
`16 * p < 17 * n`. -/
theorem dusart_17_16 (hD : Dusart2010Prop68) {n : ℕ} (hn : 396738 ≤ n) :
    ∃ p, p.Prime ∧ n < p ∧ 16 * p < 17 * n := by
  have hx : (396738 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨p, hp, hlo, hhi⟩ := hD (n : ℝ) hx
  refine ⟨p, hp, by exact_mod_cast hlo, ?_⟩
  have hl2 := Real.log_two_gt_d9
  have hlog : (10 : ℝ) < Real.log (n : ℝ) := by
    have h1 : (2 ^ 18 : ℝ) ≤ (n : ℝ) := by linarith [show (2 ^ 18 : ℝ) = 262144 by norm_num]
    have h2 : Real.log ((2 ^ 18 : ℝ)) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2; push_cast at h2; linarith
  have hden : (16 : ℝ) < 25 * Real.log (n : ℝ) ^ 2 := by nlinarith
  have hfrac : 1 / (25 * Real.log (n : ℝ) ^ 2) < 1 / 16 :=
    one_div_lt_one_div_of_lt (by norm_num) hden
  have h16 : (16 : ℝ) * (p : ℝ) < 17 * (n : ℝ) := by nlinarith
  exact_mod_cast h16

def rwChainOK : List ℕ → Prop
  | [] => True
  | [p] => p.Prime
  | p :: q :: L => p.Prime ∧ p < q ∧ 13 * q < 14 * p ∧ rwChainOK (q :: L)

instance : DecidablePred rwChainOK := fun L => by
  induction L with
  | nil => exact isTrue trivial
  | cons p L ih =>
    cases L with
    | nil => exact Nat.decidablePrime p
    | cons q L' =>
      change Decidable (p.Prime ∧ p < q ∧ 13 * q < 14 * p ∧ rwChainOK (q :: L'))
      exact instDecidableAnd

private lemma rw_chain_cover : ∀ (L : List ℕ) (a : ℕ), rwChainOK (a :: L) →
    ∀ n, a ≤ n → n < (a :: L).getLast (by simp) → ∃ p, p.Prime ∧ n < p ∧ 13 * p < 14 * n := by
  intro L
  induction L with
  | nil =>
    intro a _ n h1 h2
    simp at h2; omega
  | cons b L' ih =>
    intro a hok n hlo hhi
    obtain ⟨_, hab, h13, hrest⟩ := hok
    rcases lt_or_ge n b with hlt | hge
    · have hb : b.Prime := by cases L' with | nil => exact hrest | cons _ _ => exact hrest.1
      exact ⟨b, hb, hlt, by omega⟩
    · exact ih b hrest n hge (by simpa using hhi)

private def rwList : List ℕ :=
  [127, 131, 139, 149, 157, 167, 179, 191, 199, 211, 227, 241, 257, 271, 283, 293, 313, 337,
   359, 383, 409, 439, 467, 499, 523, 563, 601, 647, 691, 743, 797, 857, 919, 983, 1051, 1129,
   1213, 1303, 1399, 1499, 1613, 1733, 1861, 2003, 2153, 2311, 2477, 2663, 2861, 3079, 3313,
   3559, 3823, 4111, 4423, 4759, 5119, 5507, 5927, 6379, 6869, 7393, 7951, 8543, 9199, 9901,
   10657, 11471, 12347, 13291, 14303, 15401, 16573, 17839, 19211, 20681, 22271, 23981, 25819,
   27803, 29927, 32213, 34687, 37339, 40193, 43283, 46601, 50177, 54013, 58153, 62617, 67433,
   72617, 78193, 84199, 90659, 97613, 105107, 113189, 121889, 131251, 141319, 152189, 163883,
   176489, 190063, 204679, 220421, 237373, 255617, 275269, 296441, 319237, 343787, 370217, 398693]

set_option maxRecDepth 2000 in
private lemma rw_list_ok : rwChainOK rwList := by
  simp only [rwList, rwChainOK]
  norm_num

/-- **Rohrbach–Weis (1964) derived from `Dusart2010Prop68`**: for every `n ≥ 118`, there is a
prime `p` with `n < p` and `13 * p < 14 * n`. -/
theorem rohrbach_weis_of_dusart (hD : Dusart2010Prop68) {n : ℕ} (hn : 118 ≤ n) :
    ∃ p, p.Prime ∧ n < p ∧ 13 * p < 14 * n := by
  rcases lt_or_ge n 127 with hsmall | h127
  · exact ⟨127, by decide, hsmall, by omega⟩
  · rcases lt_or_ge n 396738 with hmid | hbig
    · exact rw_chain_cover rwList.tail 127 rw_list_ok n h127 (by
        have : (127 :: rwList.tail).getLast (by simp) = 398693 := by decide
        omega)
    · obtain ⟨p, hp, hlo, h16⟩ := dusart_17_16 hD hbig
      exact ⟨p, hp, hlo, by omega⟩

end PrimeGaps
end DigitSums

#print axioms DigitSums.PrimeGaps.nagura_1952
#print axioms DigitSums.PrimeGaps.dusart_17_16
#print axioms DigitSums.PrimeGaps.rohrbach_weis_of_dusart
