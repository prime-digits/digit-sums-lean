import DigitSums.H4P.SpecD5.WinAC_Core

/-!
# H4P.SpecD5.WinAC_Asymp — parameter choice and asymptotics for `thm:window-autocorr`
(Paper 4 v8, App. L, l.1546–1569). Main result `regime`. No `sorry`.
-/

open Finset Filter

namespace H4P.SpecD5.WinAC

open H4P.SpecHL H4P.SpecD5

/-- `(b-1)γ ∉ ℤ ⇒ σ^* > 0`. -/
lemma sigma_pos (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : NonRes b γ) : 0 < sigmaStar b γ := by
  have hd : 0 < distZ (((b : ℝ) - 1) * γ) := by
    rcases (distZ_nonneg' (((b : ℝ) - 1) * γ)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : (((b : ℝ) - 1) * γ) - round (((b : ℝ) - 1) * γ) = 0 := by
        unfold distZ at h; exact abs_eq_zero.1 h.symm
      exact hγ (round (((b : ℝ) - 1) * γ)) (by linarith)
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hρ1 : rhoStar b γ < 1 := by
    unfold rhoStar
    have : 0 < 8 * distZ (((b : ℝ) - 1) * γ) ^ 2 / ((b : ℝ) * ((b : ℝ) + 1) ^ 2) := by positivity
    linarith
  have hρ0 : 0 < rhoStar b γ := by linarith [WindowSup.rhoStar_ge b hb γ]
  unfold sigmaStar
  apply Real.logb_pos (by exact_mod_cast (show 1 < b by omega))
  rw [lt_one_div (by norm_num) hρ0]; simpa using hρ1
where
  distZ_nonneg' (x : ℝ) : 0 ≤ distZ x := abs_nonneg _

/-- `σ^* log b ≤ 1/8` (from `ρ^* ≥ 8/9`, `log(9/8) ≤ 1/8`). -/
lemma sigma_log_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) : sigmaStar b γ * Real.log b ≤ 1 / 8 := by
  have hρ := WindowSup.rhoStar_ge b hb γ
  have hρ0 : 0 < rhoStar b γ := by linarith
  have hlb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  unfold sigmaStar
  rw [Real.logb, div_mul_cancel₀ _ hlb.ne']
  have h1 : Real.log (1 / rhoStar b γ) ≤ 1 / rhoStar b γ - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : 1 / rhoStar b γ ≤ 9 / 8 := by
    rw [div_le_iff₀ hρ0]; linarith
  linarith

/-- `τ(b^L) ≤ (Lb + 1)^{b+1}`. -/
lemma tau_pow_le (b : ℕ) (hb : 2 ≤ b) (L : ℕ) : (b ^ L).divisors.card ≤ (L * b + 1) ^ (b + 1) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  have hb0 : b ≠ 0 := by omega
  rw [Nat.card_divisors (pow_ne_zero _ hb0), Nat.primeFactors_pow _ hL.ne']
  calc ∏ p ∈ b.primeFactors, ((b ^ L).factorization p + 1)
      ≤ ∏ _p ∈ b.primeFactors, (L * b + 1) := by
        apply Finset.prod_le_prod' ; intro p _
        rw [Nat.factorization_pow]
        simp only [Finsupp.smul_apply, smul_eq_mul]
        have := Nat.factorization_lt p hb0
        have : L * b.factorization p ≤ L * b := Nat.mul_le_mul_left _ this.le
        omega
    _ = (L * b + 1) ^ b.primeFactors.card := Finset.prod_const _
    _ ≤ (L * b + 1) ^ (b + 1) := by
        apply Nat.pow_le_pow_right (by omega)
        have : b.primeFactors ⊆ Finset.range (b + 1) := by
          intro p hp
          exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp))
        simpa using Finset.card_le_card this

/-- `gcd(2A, n²) ∣ n` for `n = b^L` when `0 < 2A < 2^L`. -/
lemma gcd_cond (b : ℕ) (hb : 2 ≤ b) (L : ℕ) (A : ℤ) (hA : 1 ≤ A) (h2A : 2 * A < 2 ^ L) :
    (Int.gcd (2 * A) (((b ^ L : ℕ) : ℤ) * ((b ^ L : ℕ) : ℤ)) : ℤ) ∣ ((b ^ L : ℕ) : ℤ) := by
  set g : ℕ := Int.gcd (2 * A) (((b ^ L : ℕ) : ℤ) * ((b ^ L : ℕ) : ℤ)) with hg
  have hb0 : b ≠ 0 := by omega
  have hgdvd : g ∣ b ^ L * b ^ L := by
    have : (g : ℤ) ∣ ((b ^ L : ℕ) : ℤ) * ((b ^ L : ℕ) : ℤ) := Int.gcd_dvd_right _ _
    exact_mod_cast this
  have hgA : (g : ℤ) ∣ 2 * A := Int.gcd_dvd_left _ _
  have hg0 : g ≠ 0 := by
    intro h; rw [h] at hgA; simp at hgA; omega
  have hgle : g < 2 ^ L := by
    have h1 : (g : ℤ) ≤ 2 * A := Int.le_of_dvd (by omega) hgA
    have : (g : ℤ) < 2 ^ L := lt_of_le_of_lt h1 h2A
    exact_mod_cast this
  suffices h : g ∣ b ^ L by exact_mod_cast h
  rw [← Nat.factorization_le_iff_dvd hg0 (pow_ne_zero _ hb0)]
  intro p
  by_cases hp : p.Prime
  · by_cases hpb : p ∣ b
    · have h1 : p ^ g.factorization p ≤ g := Nat.ordProj_le p hg0
      have h2 : g.factorization p < L := by
        by_contra hc; push_neg at hc
        have : 2 ^ L ≤ p ^ g.factorization p :=
          le_trans (Nat.pow_le_pow_left hp.two_le L) (Nat.pow_le_pow_right hp.pos hc)
        omega
      rw [Nat.factorization_pow]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      have : 1 ≤ b.factorization p := (hp.dvd_iff_one_le_factorization hb0).1 hpb
      nlinarith
    · have : g.factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hpg
        have := (hp.dvd_mul.1 (dvd_trans hpg hgdvd))
        rcases this with h | h <;> exact hpb (hp.dvd_of_dvd_pow h)
      rw [this]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

/-- Polylogarithms are eventually below any power: `(K(log X + 2) + 1)^k ≤ X^s` for large `X`. -/
lemma polylog_le (s : ℝ) (hs : 0 < s) (K k : ℕ) :
    ∃ X1 : ℝ, ∀ X : ℝ, X1 ≤ X → ((K : ℝ) * (Real.log X + 2) + 1) ^ k ≤ X ^ s := by
  set q : ℝ := s / (k + 1) with hq
  have hq0 : 0 < q := by positivity
  have h1 := (isLittleO_log_rpow_atTop hq0).bound (c := 1 / (2 * (K + 1))) (by positivity)
  have h2 := (tendsto_rpow_atTop hq0).eventually_ge_atTop (2 * (2 * K + 1))
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1 (h1.and (h2.and (eventually_ge_atTop 1)))
  refine ⟨X1, fun X hX => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hX1 X hX
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg a3
  have hXq0 : 0 ≤ X ^ q := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hXq0] at a1
  have hK : (K : ℝ) * (Real.log X + 2) + 1 ≤ X ^ q := by
    have hKr : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have : (K : ℝ) * Real.log X ≤ X ^ q / 2 := by
      calc (K : ℝ) * Real.log X ≤ K * (1 / (2 * (K + 1)) * X ^ q) :=
            mul_le_mul_of_nonneg_left a1 hKr
        _ ≤ X ^ q / 2 := by
            have hfrac : (K : ℝ) * (1 / (2 * (K + 1))) ≤ 1 / 2 := by
              rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
            calc (K : ℝ) * (1 / (2 * (K + 1)) * X ^ q) = ((K : ℝ) * (1 / (2 * (K + 1)))) * X ^ q := by
                  ring
              _ ≤ 1 / 2 * X ^ q := mul_le_mul_of_nonneg_right hfrac hXq0
              _ = X ^ q / 2 := by ring
    nlinarith
  have hbase0 : 0 ≤ (K : ℝ) * (Real.log X + 2) + 1 := by positivity
  calc ((K : ℝ) * (Real.log X + 2) + 1) ^ k ≤ (X ^ q) ^ k := pow_le_pow_left₀ hbase0 hK k
    _ = X ^ (q * k) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    _ ≤ X ^ s := by
        apply Real.rpow_le_rpow_of_exponent_le a3
        rw [hq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

/-- Power comparison: for `a > b'` and `K > 0`, `K X^{b'} ≤ X^a` for large `X`. -/
lemma pow_dom (a b' K : ℝ) (hab : b' < a) (hK : 0 < K) :
    ∃ X1 : ℝ, 1 ≤ X1 ∧ ∀ X : ℝ, X1 ≤ X → K * X ^ b' ≤ X ^ a := by
  refine ⟨max 1 (K ^ (1 / (a - b'))), le_max_left _ _, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hX0 : 0 < X := by linarith
  have hK2 : K ^ (1 / (a - b')) ≤ X := le_trans (le_max_right _ _) hX
  have hab' : 0 < a - b' := by linarith
  have : K ≤ X ^ (a - b') := by
    calc K = (K ^ (1 / (a - b'))) ^ (a - b') := by
            rw [← Real.rpow_mul hK.le, one_div_mul_cancel hab'.ne', Real.rpow_one]
      _ ≤ X ^ (a - b') := Real.rpow_le_rpow (by positivity) hK2 hab'.le
  calc K * X ^ b' ≤ X ^ (a - b') * X ^ b' := mul_le_mul_of_nonneg_right this (by positivity)
    _ = X ^ a := by rw [← Real.rpow_add hX0]; ring_nf

lemma rpow_nat_eq (b : ℕ) (k : ℕ) : ((b : ℝ) ^ (k : ℝ)) = (b : ℝ) ^ k := Real.rpow_natCast _ _

/-- Choice of `L`: `X^{(1+δ₀)/4} ≤ b^L ≤ 2b X^{(1+δ₀)/4}`, `5X^{1+δ₀} ≤ b^{4L}`, `L ≥ 1`,
`L ≤ log X + 2`, and `2^L ≥ X^{log 2 (1+δ₀)/(4 log b)}`. -/
lemma choose_L (b : ℕ) (hb : 2 ≤ b) (δ0 X : ℝ) (hδ0 : 0 ≤ δ0) (hδ0' : δ0 ≤ 1) (hX : 2 ≤ X) :
    ∃ L : ℕ, 1 ≤ L ∧ X ^ ((1 + δ0) / 4) ≤ (b : ℝ) ^ L ∧ (b : ℝ) ^ L ≤ 2 * b * X ^ ((1 + δ0) / 4) ∧
      5 * X ^ (1 + δ0) ≤ ((b : ℝ) ^ L) ^ 4 ∧ (L : ℝ) ≤ Real.log X + 2 ∧
      Real.exp (Real.log 2 * ((1 + δ0) * Real.log X / (4 * Real.log b))) ≤ (2 : ℝ) ^ L := by
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) < b := by linarith
  have hlb : 0 < Real.log b := Real.log_pos hb1
  have hlb2 : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) hbr
  have hX0 : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  set y : ℝ := (Real.log 5 + (1 + δ0) * Real.log X) / (4 * Real.log b) with hy
  have hl5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hy0 : 0 < y := by rw [hy]; positivity
  set L : ℕ := ⌈y⌉₊ with hL
  have hyL : y ≤ L := Nat.le_ceil y
  have hLy : (L : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0.le
  have hL1 : 1 ≤ L := by
    have : 0 < L := Nat.ceil_pos.2 hy0
    omega
  -- `b^y = 5^{1/4} X^{(1+δ0)/4}`
  have hby : (b : ℝ) ^ y = Real.exp (Real.log 5 / 4) * X ^ ((1 + δ0) / 4) := by
    rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hX0, ← Real.exp_add]
    congr 1; rw [hy]; field_simp
  have hl516 : Real.log 5 ≤ 4 * Real.log 2 := by
    have : Real.log ((2 : ℝ) ^ 4) = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
    rw [← this]; exact Real.log_le_log (by norm_num) (by norm_num)
  have h54 : Real.exp (Real.log 5 / 4) ≤ 2 := by
    calc Real.exp (Real.log 5 / 4) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = 2 := Real.exp_log (by norm_num)
  have h54' : 1 ≤ Real.exp (Real.log 5 / 4) := Real.one_le_exp (by positivity)
  have hXp : 0 ≤ X ^ ((1 + δ0) / 4) := Real.rpow_nonneg hX0.le _
  have hbL : (b : ℝ) ^ y ≤ (b : ℝ) ^ L := by
    rw [← rpow_nat_eq]; exact Real.rpow_le_rpow_of_exponent_le hb1.le hyL
  have hbL' : (b : ℝ) ^ L ≤ b * (b : ℝ) ^ y := by
    rw [← rpow_nat_eq]
    calc (b : ℝ) ^ (L : ℝ) ≤ (b : ℝ) ^ (y + 1) := Real.rpow_le_rpow_of_exponent_le hb1.le hLy.le
      _ = b * (b : ℝ) ^ y := by rw [Real.rpow_add (by linarith), Real.rpow_one]; ring
  refine ⟨L, hL1, ?_, ?_, ?_, ?_, ?_⟩
  · calc X ^ ((1 + δ0) / 4) ≤ Real.exp (Real.log 5 / 4) * X ^ ((1 + δ0) / 4) :=
          le_mul_of_one_le_left hXp h54'
      _ = (b : ℝ) ^ y := hby.symm
      _ ≤ _ := hbL
  · calc (b : ℝ) ^ L ≤ b * (b : ℝ) ^ y := hbL'
      _ = b * (Real.exp (Real.log 5 / 4) * X ^ ((1 + δ0) / 4)) := by rw [hby]
      _ ≤ b * (2 * X ^ ((1 + δ0) / 4)) := by gcongr
      _ = 2 * b * X ^ ((1 + δ0) / 4) := by ring
  · have h4 : ((b : ℝ) ^ y) ^ 4 = 5 * X ^ (1 + δ0) := by
      rw [hby, mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
      push_cast
      rw [show (4 : ℝ) * (Real.log 5 / 4) = Real.log 5 by ring, Real.exp_log (by norm_num)]
      congr 2; ring
    rw [← h4]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hbL 4
  · have : y ≤ Real.log X + 1 := by
      rw [hy, div_le_iff₀ (by positivity)]
      have h2 : (1 / 2 : ℝ) ≤ Real.log b := by linarith [Real.log_two_gt_d9]
      have h3 : (1 / 2 : ℝ) * Real.log X ≤ Real.log b * Real.log X :=
        mul_le_mul_of_nonneg_right h2 hlX.le
      have h4 : δ0 * Real.log X ≤ Real.log X := by nlinarith
      nlinarith
    linarith
  · calc Real.exp (Real.log 2 * ((1 + δ0) * Real.log X / (4 * Real.log b)))
        ≤ Real.exp (Real.log 2 * L) := by
          apply Real.exp_le_exp.2
          apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by norm_num))
          refine le_trans ?_ hyL
          rw [hy]; apply div_le_div_of_nonneg_right _ (by positivity); linarith
      _ = (2 : ℝ) ^ L := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]

/-- Choice of `T = b^{L₁}`: `L₁ ≤ L`, `b^{L₁} ≤ X^e < b·b^{L₁}`, for `0 ≤ e ≤ 1/4`. -/
lemma choose_T (b : ℕ) (hb : 2 ≤ b) (e X : ℝ) (he : 0 ≤ e) (he' : e ≤ 1 / 4) (hX : 2 ≤ X)
    (L : ℕ) (hL : X ^ (1 / 4 : ℝ) ≤ (b : ℝ) ^ L) :
    ∃ L1 : ℕ, L1 ≤ L ∧ (b : ℝ) ^ L1 ≤ X ^ e ∧ X ^ e < b * (b : ℝ) ^ L1 := by
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) < b := by linarith
  have hlb : 0 < Real.log b := Real.log_pos hb1
  have hX0 : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  set y : ℝ := e * Real.log X / Real.log b with hy
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  set L1 : ℕ := ⌊y⌋₊ with hL1
  have h1 : (L1 : ℝ) ≤ y := Nat.floor_le hy0
  have h2 : y < L1 + 1 := Nat.lt_floor_add_one y
  have hby : (b : ℝ) ^ y = X ^ e := by
    rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hX0]
    congr 1; rw [hy]; field_simp
  have hA : (b : ℝ) ^ L1 ≤ X ^ e := by
    rw [← rpow_nat_eq, ← hby]; exact Real.rpow_le_rpow_of_exponent_le hb1.le h1
  have hB : X ^ e < b * (b : ℝ) ^ L1 := by
    rw [← hby, ← rpow_nat_eq]
    calc (b : ℝ) ^ y < (b : ℝ) ^ ((L1 : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt hb1 h2
      _ = b * (b : ℝ) ^ (L1 : ℝ) := by rw [Real.rpow_add (by linarith), Real.rpow_one]; ring
  refine ⟨L1, ?_, hA, hB⟩
  have : (b : ℝ) ^ L1 ≤ (b : ℝ) ^ L := by
    calc (b : ℝ) ^ L1 ≤ X ^ e := hA
      _ ≤ X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) he'
      _ ≤ _ := hL
  exact (pow_le_pow_iff_right₀ hb1).1 this

lemma divisors_card_mono {a n : ℕ} (h : a ∣ n) (hn : n ≠ 0) : a.divisors.card ≤ n.divisors.card :=
  Finset.card_le_card (Nat.divisors_subset_of_dvd hn h)

/-- The hypotheses of `core_bound` on `I` from `QuadHyp` and the parameter choices. -/
lemma core_hyps (X : ℝ) (hX0 : 0 < X) (δ0 δ1 : ℝ) (A B C' r : ℤ) (hA1 : 1 ≤ A)
    (h2A : 2 * (A : ℝ) ≤ X ^ δ1) (hBX : |(B : ℝ)| ≤ (A : ℝ) * X)
    (hpos : ∀ t : ℝ, X ≤ t → t ≤ 4 * X → 0 < (A : ℝ) * t ^ 2 + (B : ℝ) * t + (C' : ℝ))
    (hr1 : 1 ≤ r) (hrX : (r : ℝ) ≤ X ^ δ1) (hXc : 2 * X ^ δ1 ≤ X) (Tn N4 : ℤ)
    (hT0 : (0 : ℝ) ≤ Tn) (hT1 : (Tn : ℝ) ≤ X ^ (δ0 - 2 * δ1)) (hN4 : 5 * X ^ (1 + δ0) ≤ (N4 : ℝ))
    (x : ℤ) (hx1 : X ≤ x) (hx2 : (x : ℝ) < 7 * X / 2) :
    0 < quadZ A B C' x ∧ 0 < quadZ A B C' (x + r) ∧
      0 ≤ quadZ A B C' (x + r) - quadZ A B C' x ∧
      (quadZ A B C' (x + r) - quadZ A B C' x) * Tn ≤ N4 := by
  have hXd0 : 0 < X ^ δ1 := by positivity
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have hrr : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hBX' := abs_le.1 hBX
  have hpow1 : X ^ δ1 * X ^ δ1 * X * X ^ (δ0 - 2 * δ1) = X ^ (1 + δ0) := by
    calc X ^ δ1 * X ^ δ1 * X * X ^ (δ0 - 2 * δ1) = X ^ (δ1 + δ1 + 1 + (δ0 - 2 * δ1)) := by
          rw [Real.rpow_add hX0, Real.rpow_add_one hX0.ne', Real.rpow_add hX0]
      _ = X ^ (1 + δ0) := by congr 1; ring
  have hcastQ : ∀ y : ℤ, ((quadZ A B C' y : ℤ) : ℝ) = (A : ℝ) * (y : ℝ) ^ 2 + (B : ℝ) * y + C' := by
    intro y; unfold quadZ; push_cast; ring
  have hq1 : 0 < quadZ A B C' x := by
    have h := hpos x hx1 (by linarith)
    have : (0 : ℝ) < ((quadZ A B C' x : ℤ) : ℝ) := by rw [hcastQ]; exact h
    exact_mod_cast this
  have hq2 : 0 < quadZ A B C' (x + r) := by
    have h := hpos ((x : ℝ) + r) (by linarith) (by linarith)
    have : (0 : ℝ) < ((quadZ A B C' (x + r) : ℤ) : ℝ) := by rw [hcastQ]; push_cast; exact h
    exact_mod_cast this
  have hDe : ((quadZ A B C' (x + r) - quadZ A B C' x : ℤ) : ℝ) =
      (r : ℝ) * (2 * A * x + A * r + B) := by
    rw [Int.cast_sub, hcastQ, hcastQ]; push_cast; ring
  have hfac0 : 0 ≤ 2 * (A : ℝ) * x + A * r + B := by nlinarith
  have hfac1 : 2 * (A : ℝ) * x + A * r + B ≤ 8.5 * A * X := by nlinarith
  have hD0 : (0 : ℝ) ≤ ((quadZ A B C' (x + r) - quadZ A B C' x : ℤ) : ℝ) := by
    rw [hDe]; exact mul_nonneg (by linarith) hfac0
  refine ⟨hq1, hq2, by exact_mod_cast hD0, ?_⟩
  have hD : ((quadZ A B C' (x + r) - quadZ A B C' x : ℤ) : ℝ) ≤ 4.25 * (X ^ δ1 * X ^ δ1 * X) := by
    rw [hDe]
    calc (r : ℝ) * (2 * A * x + A * r + B) ≤ (r : ℝ) * (8.5 * A * X) :=
          mul_le_mul_of_nonneg_left hfac1 (by linarith)
      _ ≤ X ^ δ1 * (8.5 * (X ^ δ1 / 2) * X) := by
          apply mul_le_mul hrX _ (by positivity) hXd0.le
          have : (A : ℝ) ≤ X ^ δ1 / 2 := by linarith
          nlinarith
      _ = _ := by ring
  have hR : (((quadZ A B C' (x + r) - quadZ A B C' x) * Tn : ℤ) : ℝ) ≤ (N4 : ℝ) := by
    rw [Int.cast_mul]
    calc ((quadZ A B C' (x + r) - quadZ A B C' x : ℤ) : ℝ) * (Tn : ℝ)
        ≤ (4.25 * (X ^ δ1 * X ^ δ1 * X)) * X ^ (δ0 - 2 * δ1) :=
          mul_le_mul hD hT1 hT0 (by positivity)
      _ = 4.25 * X ^ (1 + δ0) := by rw [← hpow1]; ring
      _ ≤ 5 * X ^ (1 + δ0) := by nlinarith [Real.rpow_nonneg hX0.le (1 + δ0)]
      _ ≤ _ := hN4
  exact_mod_cast hR

/-- `gcd(2A, n²) ∣ n` from `2A ≤ X^{δ₁}` and the choice of `L`. -/
lemma gcd_from_X (b : ℕ) (hb : 2 ≤ b) (L : ℕ) (X : ℝ) (hX2 : 2 ≤ X) (δ0 δ1 : ℝ) (hδ0 : 0 ≤ δ0)
    (hδ1 : 0 < δ1) (H3 : δ1 * Real.log b < Real.log 2 / 4) (A : ℤ) (hA1 : 1 ≤ A)
    (h2A : 2 * (A : ℝ) ≤ X ^ δ1)
    (h2L : Real.exp (Real.log 2 * ((1 + δ0) * Real.log X / (4 * Real.log b))) ≤ (2 : ℝ) ^ L) :
    (Int.gcd (2 * A) (((b ^ L : ℕ) : ℤ) * ((b ^ L : ℕ) : ℤ)) : ℤ) ∣ ((b ^ L : ℕ) : ℤ) := by
  apply gcd_cond b hb L A hA1
  have hX0 : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have hlt : δ1 * Real.log X < Real.log 2 * ((1 + δ0) * Real.log X / (4 * Real.log b)) := by
    have h1 : δ1 < Real.log 2 / (4 * Real.log b) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have h2 : Real.log 2 * ((1 + δ0) * Real.log X / (4 * Real.log b)) =
        (Real.log 2 / (4 * Real.log b)) * ((1 + δ0) * Real.log X) := by ring
    rw [h2]
    have h3 : Real.log X ≤ (1 + δ0) * Real.log X := by nlinarith
    have h4 : 0 < Real.log 2 / (4 * Real.log b) := by
      have := Real.log_pos (show (1:ℝ) < 2 by norm_num); positivity
    nlinarith
  have hR : ((2 * A : ℤ) : ℝ) < (2 : ℝ) ^ L := by
    calc ((2 * A : ℤ) : ℝ) = 2 * (A : ℝ) := by push_cast; ring
      _ ≤ X ^ δ1 := h2A
      _ = Real.exp (δ1 * Real.log X) := by rw [Real.rpow_def_of_pos hX0]; ring_nf
      _ < Real.exp (Real.log 2 * ((1 + δ0) * Real.log X / (4 * Real.log b))) := Real.exp_lt_exp.2 hlt
      _ ≤ _ := h2L
  have : ((2 * A : ℤ) : ℝ) < (((2 : ℤ) ^ L : ℤ) : ℝ) := by
    rw [show (((2 : ℤ) ^ L : ℤ) : ℝ) = (2 : ℝ) ^ L by push_cast; rfl]; exact hR
  exact_mod_cast this

/-- Bound for the variance quantity `V` in terms of its ingredients. -/
lemma Vq_le (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (L : ℕ) (A r : ℤ) (J : ℕ) (X s δ1 P1 P2 : ℝ)
    (hX0 : 0 < X) (hA1 : 1 ≤ A) (hr1 : 1 ≤ r)
    (h2A : 2 * (A : ℝ) ≤ X ^ δ1) (hrX : (r : ℝ) ≤ X ^ δ1)
    (hτ : ((b ^ L).divisors.card : ℝ) ≤ X ^ s) (hJ1 : 1 / (J : ℝ) ≤ P1)
    (hJ2 : ((b ^ L : ℕ) : ℝ) / J ≤ P2) (hn : X ^ (1 / 4 : ℝ) ≤ (b : ℝ) ^ L) :
    Vq b γ L A r J ≤ P1 + X ^ δ1 * X ^ s * (X ^ δ1 * X ^ δ1 + P2) *
      (9 / 8 * X ^ (-(sigmaStar b γ) / 4)) := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hσ0 : 0 ≤ sigmaStar b γ := by
    have hρ := WindowSup.rhoStar_ge b hb γ
    have hρ1 := WindowSup.rhoStar_le_one b hb γ
    unfold sigmaStar
    apply Real.logb_nonneg (by exact_mod_cast (show 1 < b by omega))
    rw [le_div_iff₀ (by linarith)]; linarith
  have hnpos : 0 < b ^ L := by positivity
  -- `g₁ ≤ 2A`
  have hg1 : ((Int.gcd (2 * A) ((b ^ L : ℕ) : ℤ) : ℕ) : ℝ) ≤ X ^ δ1 := by
    have h : ((Int.gcd (2 * A) ((b ^ L : ℕ) : ℤ) : ℕ) : ℤ) ≤ 2 * A :=
      Int.le_of_dvd (by omega) (Int.gcd_dvd_left _ _)
    have : ((Int.gcd (2 * A) ((b ^ L : ℕ) : ℤ) : ℕ) : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast h
    linarith
  -- `τ(n/g₁) ≤ τ(n)`
  have hτm : ((b ^ L / Int.gcd (2 * A) ((b ^ L : ℕ) : ℤ)).divisors.card : ℝ) ≤ X ^ s := by
    refine le_trans ?_ hτ
    exact_mod_cast divisors_card_mono (Nat.div_dvd_of_dvd (by
      have : ((Int.gcd (2 * A) ((b ^ L : ℕ) : ℤ) : ℕ) : ℤ) ∣ ((b ^ L : ℕ) : ℤ) := Int.gcd_dvd_right _ _
      exact_mod_cast this)) hnpos.ne'
  -- `gcd(2Ar, n) ≤ 2Ar ≤ X^{2δ₁}`
  have hgc : ((Int.gcd (2 * A * r) ((b ^ L : ℕ) : ℤ) : ℕ) : ℝ) ≤ X ^ δ1 * X ^ δ1 := by
    have hpos : 0 < 2 * A * r := by positivity
    have h : ((Int.gcd (2 * A * r) ((b ^ L : ℕ) : ℤ) : ℕ) : ℤ) ≤ 2 * A * r :=
      Int.le_of_dvd hpos (Int.gcd_dvd_left _ _)
    have : ((Int.gcd (2 * A * r) ((b ^ L : ℕ) : ℤ) : ℕ) : ℝ) ≤ 2 * (A : ℝ) * r := by exact_mod_cast h
    have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast (show (0 : ℤ) ≤ r by omega)
    nlinarith [Real.rpow_nonneg hX0.le δ1]
  -- `n^{-σ} ≤ X^{-σ/4}`
  have hns : ((b : ℝ) ^ L) ^ (-(sigmaStar b γ)) ≤ X ^ (-(sigmaStar b γ) / 4) := by
    calc ((b : ℝ) ^ L) ^ (-(sigmaStar b γ)) ≤ (X ^ (1 / 4 : ℝ)) ^ (-(sigmaStar b γ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hn (by linarith)
      _ = _ := by rw [← Real.rpow_mul hX0.le]; ring_nf
  unfold Vq
  have h0 : (0 : ℝ) ≤ ((b ^ L / Int.gcd (2 * A) ((b ^ L : ℕ) : ℤ)).divisors.card : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ ((Int.gcd (2 * A) ((b ^ L : ℕ) : ℤ) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ ((b : ℝ) ^ L) ^ (-(sigmaStar b γ)) := Real.rpow_nonneg (by positivity) _
  have h4 : (0 : ℝ) ≤ ((Int.gcd (2 * A * r) ((b ^ L : ℕ) : ℤ) : ℕ) : ℝ) + ((b ^ L : ℕ) : ℝ) / J := by
    positivity
  apply add_le_add hJ1
  apply mul_le_mul _ (mul_le_mul_of_nonneg_left hns (by norm_num)) (by positivity)
    (by have := Real.rpow_nonneg hX0.le δ1; have := Real.rpow_nonneg hX0.le s
        have : 0 ≤ P2 := le_trans (by positivity) hJ2
        positivity)
  apply mul_le_mul (mul_le_mul hg1 hτm h0 (Real.rpow_nonneg hX0.le _)) (add_le_add hgc hJ2) h4
    (mul_nonneg (Real.rpow_nonneg hX0.le _) (Real.rpow_nonneg hX0.le _))

/-- The final numerical estimate of the proof of `thm:window-autocorr`, in abstract real
variables: `U/|I| + √((1+4τ)(2Ar+2)V) + 2(1+4τ)/T ≤ 82 b³ X^{-c}`. -/
lemma final_bound (b X η δ0 δ1 c s σ e1 : ℝ) (hb1 : 1 ≤ b) (hX1 : 1 ≤ X)
    (he1 : e1 = 1 / 4 - η - 3 * δ0 / 4) (hs0 : 0 < s) (hs1 : s ≤ δ0 - 2 * δ1 - c)
    (hs2 : s ≤ e1 - 2 * δ1 - 2 * c) (hs3 : 2 * s ≤ σ / 4 - 3 * δ1 - δ0 - η - 2 * c)
    (h01 : 2 * δ1 ≤ δ0) (hη : 0 ≤ η) (hc : 0 < c) (hδ1 : 0 ≤ δ1)
    (U IR N3R J n T τ AR2 V : ℝ)
    (hIR0 : 0 < IR) (hU : U ≤ 2 * N3R) (hN3R0 : 0 < N3R)
    (hN3le : N3R ≤ 8 * b ^ 3 * X ^ (3 * (1 + δ0) / 4)) (hlen : X ^ (1 - η) / 2 ≤ IR)
    (hJR : IR ≤ 2 * N3R * J) (hJ0 : 0 < J) (hn0 : 0 < n)
    (hnN : n * N3R ≤ 16 * b ^ 4 * X ^ (1 + δ0)) (hT0 : 0 < T) (hT : X ^ (δ0 - 2 * δ1) < b * T)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ X ^ s) (hAR0 : 0 ≤ AR2) (hAR : AR2 ≤ 3 * X ^ (2 * δ1))
    (hV0 : 0 ≤ V)
    (hV : ∀ P1 P2 : ℝ, 1 / J ≤ P1 → n / J ≤ P2 →
      V ≤ P1 + X ^ δ1 * X ^ s * (X ^ δ1 * X ^ δ1 + P2) * (9 / 8 * X ^ (-σ / 4))) :
    U / IR + Real.sqrt ((1 + 4 * τ) * AR2 * V) + 2 * (1 + 4 * τ) / T ≤ 82 * b ^ 3 * X ^ (-c) := by
  have hX0 : 0 < X := by linarith
  have hm : ∀ a a' : ℝ, X ^ a * X ^ a' = X ^ (a + a') := fun a a' => (Real.rpow_add hX0 a a').symm
  have hle : ∀ a a' : ℝ, a ≤ a' → X ^ a ≤ X ^ a' :=
    fun a a' h => Real.rpow_le_rpow_of_exponent_le hX1 h
  have hp : ∀ a : ℝ, 0 < X ^ a := fun a => Real.rpow_pos_of_pos hX0 a
  have hb0 : 0 < b := by linarith
  -- `2N3 ≤ P1 |I|` with `P1 = 32 b³ X^{-e₁}`
  have he1X : X ^ (-e1) * X ^ (1 - η) = X ^ (3 * (1 + δ0) / 4) := by rw [hm, he1]; congr 1; ring
  have h2N3 : 2 * N3R ≤ 32 * b ^ 3 * X ^ (-e1) * IR := by
    have h1 : 2 * N3R ≤ 16 * b ^ 3 * (X ^ (-e1) * X ^ (1 - η)) := by rw [he1X]; linarith
    have h2 : 16 * b ^ 3 * (X ^ (-e1) * X ^ (1 - η)) ≤ 32 * b ^ 3 * X ^ (-e1) * IR := by
      have := hp (-e1); have := pow_pos hb0 3
      have : X ^ (1 - η) ≤ 2 * IR := by linarith
      calc 16 * b ^ 3 * (X ^ (-e1) * X ^ (1 - η)) = (16 * b ^ 3 * X ^ (-e1)) * X ^ (1 - η) := by ring
        _ ≤ (16 * b ^ 3 * X ^ (-e1)) * (2 * IR) := by
            apply mul_le_mul_of_nonneg_left this; positivity
        _ = _ := by ring
    linarith
  have hT1 : U / IR ≤ 32 * b ^ 3 * X ^ (-e1) := by
    rw [div_le_iff₀ hIR0]; linarith
  have hJ1 : 1 / J ≤ 32 * b ^ 3 * X ^ (-e1) := by
    rw [div_le_iff₀ hJ0]
    have : IR * 1 ≤ 2 * N3R * J := by linarith
    have h3 : 2 * N3R * J ≤ 32 * b ^ 3 * X ^ (-e1) * IR * J := mul_le_mul_of_nonneg_right h2N3 hJ0.le
    have h4 : 1 ≤ 32 * b ^ 3 * X ^ (-e1) * J := by
      by_contra hcon; push_neg at hcon
      have : 32 * b ^ 3 * X ^ (-e1) * IR * J < IR := by
        calc 32 * b ^ 3 * X ^ (-e1) * IR * J = (32 * b ^ 3 * X ^ (-e1) * J) * IR := by ring
          _ < 1 * IR := mul_lt_mul_of_pos_right hcon hIR0
          _ = IR := one_mul _
      linarith
    linarith
  have hJ2 : n / J ≤ 64 * b ^ 4 * X ^ (δ0 + η) := by
    rw [div_le_iff₀ hJ0]
    have hsplitX : X ^ (1 + δ0) = X ^ (δ0 + η) * X ^ (1 - η) := by rw [hm]; congr 1; ring
    have k1 : n * (2 * N3R) ≤ 64 * b ^ 4 * X ^ (δ0 + η) * IR := by
      calc n * (2 * N3R) = 2 * (n * N3R) := by ring
        _ ≤ 2 * (16 * b ^ 4 * X ^ (1 + δ0)) := by linarith
        _ = (32 * b ^ 4 * X ^ (δ0 + η)) * X ^ (1 - η) := by rw [hsplitX]; ring
        _ ≤ (32 * b ^ 4 * X ^ (δ0 + η)) * (2 * IR) := by
            apply mul_le_mul_of_nonneg_left (by linarith)
            have := hp (δ0 + η); positivity
        _ = _ := by ring
    have k2 : 64 * b ^ 4 * X ^ (δ0 + η) * IR ≤ 64 * b ^ 4 * X ^ (δ0 + η) * (2 * N3R * J) := by
      apply mul_le_mul_of_nonneg_left hJR; have := hp (δ0 + η); positivity
    have k3 : n * (2 * N3R) ≤ (64 * b ^ 4 * X ^ (δ0 + η) * J) * (2 * N3R) := by nlinarith
    exact le_of_mul_le_mul_right k3 (by positivity)
  have hVb := hV _ _ hJ1 hJ2
  -- simplify the second term of `V`
  have hδsum : X ^ δ1 * X ^ δ1 ≤ b ^ 4 * X ^ (δ0 + η) := by
    rw [hm]
    have := hle (δ1 + δ1) (δ0 + η) (by linarith)
    have : (1 : ℝ) ≤ b ^ 4 := one_le_pow₀ hb1
    nlinarith [hp (δ0 + η)]
  have hVsec : X ^ δ1 * X ^ s * (X ^ δ1 * X ^ δ1 + 64 * b ^ 4 * X ^ (δ0 + η)) *
      (9 / 8 * X ^ (-σ / 4)) ≤ 74 * b ^ 4 * X ^ (δ1 + s + (δ0 + η) + -σ / 4) := by
    have e : X ^ (δ1 + s + (δ0 + η) + -σ / 4) = X ^ δ1 * X ^ s * X ^ (δ0 + η) * X ^ (-σ / 4) := by
      rw [hm, hm, hm]
    rw [e]
    have := hp δ1; have := hp s; have := hp (δ0 + η); have := hp (-σ / 4)
    have h1 : X ^ δ1 * X ^ δ1 + 64 * b ^ 4 * X ^ (δ0 + η) ≤ 65 * b ^ 4 * X ^ (δ0 + η) := by linarith
    calc X ^ δ1 * X ^ s * (X ^ δ1 * X ^ δ1 + 64 * b ^ 4 * X ^ (δ0 + η)) * (9 / 8 * X ^ (-σ / 4))
        ≤ X ^ δ1 * X ^ s * (65 * b ^ 4 * X ^ (δ0 + η)) * (9 / 8 * X ^ (-σ / 4)) := by
          gcongr
      _ = (585 / 8) * b ^ 4 * (X ^ δ1 * X ^ s * X ^ (δ0 + η) * X ^ (-σ / 4)) := by ring
      _ ≤ 74 * b ^ 4 * (X ^ δ1 * X ^ s * X ^ (δ0 + η) * X ^ (-σ / 4)) := by
          gcongr; norm_num
  -- the square-root term
  have hτ5 : 1 + 4 * τ ≤ 5 * X ^ s := by
    have : 1 ≤ X ^ s := Real.one_le_rpow hX1 hs0.le
    linarith
  have hW : (1 + 4 * τ) * AR2 * V ≤ (40 * b ^ 2 * X ^ (-c)) ^ 2 := by
    have hVb' : V ≤ 32 * b ^ 3 * X ^ (-e1) + 74 * b ^ 4 * X ^ (δ1 + s + (δ0 + η) + -σ / 4) := by
      linarith
    have hpre : (1 + 4 * τ) * AR2 ≤ 15 * X ^ (s + 2 * δ1) := by
      calc (1 + 4 * τ) * AR2 ≤ (5 * X ^ s) * (3 * X ^ (2 * δ1)) :=
            mul_le_mul hτ5 hAR hAR0 (by have := hp s; positivity)
        _ = 15 * X ^ (s + 2 * δ1) := by rw [← hm]; ring
    have hb34 : b ^ 3 ≤ b ^ 4 := pow_le_pow_right₀ hb1 (by norm_num)
    have hx1 : X ^ (s + 2 * δ1) * X ^ (-e1) ≤ X ^ (-2 * c) := by rw [hm]; exact hle _ _ (by linarith)
    have hx2 : X ^ (s + 2 * δ1) * X ^ (δ1 + s + (δ0 + η) + -σ / 4) ≤ X ^ (-2 * c) := by
      rw [hm]; exact hle _ _ (by linarith)
    have hsq : (40 * b ^ 2 * X ^ (-c)) ^ 2 = 1600 * b ^ 4 * X ^ (-2 * c) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (X ^ (-c)), ← Real.rpow_mul hX0.le]; push_cast; ring_nf
    rw [hsq]
    have := hp (s + 2 * δ1); have := hp (-e1); have := hp (δ1 + s + (δ0 + η) + -σ / 4)
    have := hp (-2 * c)
    calc (1 + 4 * τ) * AR2 * V ≤ (15 * X ^ (s + 2 * δ1)) *
          (32 * b ^ 3 * X ^ (-e1) + 74 * b ^ 4 * X ^ (δ1 + s + (δ0 + η) + -σ / 4)) :=
          mul_le_mul hpre hVb' hV0 (by positivity)
      _ = 480 * b ^ 3 * (X ^ (s + 2 * δ1) * X ^ (-e1)) +
          1110 * b ^ 4 * (X ^ (s + 2 * δ1) * X ^ (δ1 + s + (δ0 + η) + -σ / 4)) := by ring
      _ ≤ 480 * b ^ 4 * X ^ (-2 * c) + 1110 * b ^ 4 * X ^ (-2 * c) := by
          have h4 : (0 : ℝ) ≤ b ^ 4 := by positivity
          gcongr
      _ ≤ 1600 * b ^ 4 * X ^ (-2 * c) := by nlinarith [pow_pos hb0 4]
  have hsqrt : Real.sqrt ((1 + 4 * τ) * AR2 * V) ≤ 40 * b ^ 2 * X ^ (-c) := by
    rw [show 40 * b ^ 2 * X ^ (-c) = Real.sqrt ((40 * b ^ 2 * X ^ (-c)) ^ 2) by
      rw [Real.sqrt_sq (by have := hp (-c); positivity)]]
    exact Real.sqrt_le_sqrt hW
  -- the exceptional term
  have hT3 : 2 * (1 + 4 * τ) / T ≤ 10 * b * X ^ (-c) := by
    rw [div_le_iff₀ hT0]
    have h1 : X ^ s ≤ X ^ (-c) * X ^ (δ0 - 2 * δ1) := by rw [hm]; exact hle _ _ (by linarith)
    have := hp (-c)
    calc 2 * (1 + 4 * τ) ≤ 10 * X ^ s := by linarith
      _ ≤ 10 * (X ^ (-c) * X ^ (δ0 - 2 * δ1)) := by linarith
      _ ≤ 10 * (X ^ (-c) * (b * T)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hT.le this.le
      _ = 10 * b * X ^ (-c) * T := by ring
  have hec : X ^ (-e1) ≤ X ^ (-c) := hle _ _ (by linarith)
  have hb23 : b ^ 2 ≤ b ^ 3 := pow_le_pow_right₀ hb1 (by norm_num)
  have hb13 : b ≤ b ^ 3 := by
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ 3 := pow_le_pow_right₀ hb1 (by norm_num)
  have hc0 := hp (-c)
  have hb30 : 0 ≤ b ^ 3 := by positivity
  calc U / IR + Real.sqrt ((1 + 4 * τ) * AR2 * V) + 2 * (1 + 4 * τ) / T
      ≤ 32 * b ^ 3 * X ^ (-e1) + 40 * b ^ 2 * X ^ (-c) + 10 * b * X ^ (-c) := by linarith
    _ ≤ 32 * b ^ 3 * X ^ (-c) + 40 * b ^ 3 * X ^ (-c) + 10 * b ^ 3 * X ^ (-c) := by gcongr
    _ = 82 * b ^ 3 * X ^ (-c) := by ring

set_option maxHeartbeats 1000000 in
/-- **One regime** of `thm:window-autocorr`: under the exponent conditions of l.1550–1569
(`c < δ₀ - 2δ₁`, `2c < σ^*/4 - 3δ₁ - δ₀ - η`, `δ₁ log b < (log 2)/4`, all small), the bound
`AutoCorrBound` holds with ceiling `δ₁`, saving `c` and length `ℓ(X) = X^{1-η}/2`. -/
theorem regime (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (η δ0 δ1 c : ℝ)
    (hη : 0 ≤ η) (hδ1 : 0 < δ1) (hc : 0 < c) (h01 : 2 * δ1 < δ0) (hsmall : δ0 + η ≤ 1 / 16)
    (H1 : c < δ0 - 2 * δ1) (H2 : 2 * c < sigmaStar b γ / 4 - 3 * δ1 - δ0 - η)
    (H3 : δ1 * Real.log b < Real.log 2 / 4) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∃ K : ℝ, AutoCorrBound b γ δ1 c (fun X => X ^ (1 - η) / 2) X₀ K := by
  set σ := sigmaStar b γ with hσ
  set e1 : ℝ := 1 / 4 - η - 3 * δ0 / 4 with he1
  set s : ℝ := min (min (δ0 - 2 * δ1 - c) (e1 - 2 * δ1 - 2 * c))
    ((σ / 4 - 3 * δ1 - δ0 - η - 2 * c) / 2) with hs
  have hs1 : s ≤ δ0 - 2 * δ1 - c := le_trans (min_le_left _ _) (min_le_left _ _)
  have hs2 : s ≤ e1 - 2 * δ1 - 2 * c := le_trans (min_le_left _ _) (min_le_right _ _)
  have hs3 : 2 * s ≤ σ / 4 - 3 * δ1 - δ0 - η - 2 * c := by
    have := min_le_right (min (δ0 - 2 * δ1 - c) (e1 - 2 * δ1 - 2 * c))
      ((σ / 4 - 3 * δ1 - δ0 - η - 2 * c) / 2)
    linarith
  have hs0 : 0 < s := by
    apply lt_min (lt_min (by linarith) (by rw [he1]; linarith)) (by linarith)
  have hbr : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  obtain ⟨Xa, hXa⟩ := polylog_le s hs0 b (b + 1)
  obtain ⟨Xb, hXb1, hXb⟩ := pow_dom (1 - η) (3 * (1 + δ0) / 4) (512 * (b : ℝ) ^ 3)
    (by linarith) (by positivity)
  obtain ⟨Xc, hXc1, hXc⟩ := pow_dom 1 δ1 2 (by linarith) (by norm_num)
  refine ⟨max (max 2 Xa) (max Xb Xc), le_trans (le_max_left _ _) (le_max_left _ _),
    82 * (b : ℝ) ^ 3, ?_⟩
  intro X hX lo hi hIX hlen A B C' hQ r hr1 hrX
  have hX2 : 2 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXa' : Xa ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXb' : Xb ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXc' : Xc ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  obtain ⟨hA1, h2A, hBX, hpos⟩ := hQ
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hδ0 : 0 ≤ δ0 := by linarith
  -- choose `L`, `n = b^L`
  obtain ⟨L, hL1, hn1, hn2, hn4, hLlog, h2L⟩ := choose_L b hb δ0 X hδ0 (by linarith) hX2
  haveI : NeZero (b ^ L) := ⟨by positivity⟩
  set nR : ℝ := (b : ℝ) ^ L with hnR
  have hnR0 : 0 < nR := by positivity
  have hn14 : X ^ (1 / 4 : ℝ) ≤ nR :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) hn1
  -- choose `T = b^{L₁}`
  obtain ⟨L1, hL1L, hT1, hT2⟩ := choose_T b hb (δ0 - 2 * δ1) X (by linarith) (by linarith) hX2 L hn14
  have hTdvd : b ^ L1 ∣ b ^ L := pow_dvd_pow b hL1L
  have hT0 : 0 < b ^ L1 := by positivity
  -- divisor bound `τ(n) ≤ X^s`
  have hτ : ((b ^ L).divisors.card : ℝ) ≤ X ^ s := by
    have h1 := tau_pow_le b hb L
    have h2 : ((L * b + 1 : ℕ) : ℝ) ≤ (b : ℝ) * (Real.log X + 2) + 1 := by
      push_cast; nlinarith
    calc ((b ^ L).divisors.card : ℝ) ≤ (((L * b + 1) ^ (b + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = ((L * b + 1 : ℕ) : ℝ) ^ (b + 1) := by push_cast; ring
      _ ≤ ((b : ℝ) * (Real.log X + 2) + 1) ^ (b + 1) := pow_le_pow_left₀ (by positivity) h2 _
      _ ≤ X ^ s := hXa X hXa'
  have hXs1 : 1 ≤ X ^ s := Real.one_le_rpow hX1 hs0.le
  -- the interval
  have hIpos : 0 < hi - lo := by
    by_contra hc'
    push_neg at hc'
    have : (Ico lo hi).card = 0 := by simp [Int.card_Ico, Int.toNat_eq_zero.2 (by linarith : hi - lo ≤ 0)]
    rw [this] at hlen
    have : 0 < X ^ (1 - η) / 2 := by positivity
    simp at hlen; linarith
  have hcardI : ((Ico lo hi).card : ℝ) = ((hi - lo : ℤ) : ℝ) := by
    rw [Int.card_Ico]; exact toNat_cast_real _ hIpos.le
  rw [hcardI] at hlen
  have hN3R : ((b ^ (3 * L) : ℕ) : ℝ) = nR ^ 3 := by rw [hnR]; push_cast; ring
  have hX3 : (X ^ ((1 + δ0) / 4)) ^ 3 = X ^ (3 * (1 + δ0) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; congr 1; push_cast; ring
  have hN3le : ((b ^ (3 * L) : ℕ) : ℝ) ≤ 8 * (b : ℝ) ^ 3 * X ^ (3 * (1 + δ0) / 4) := by
    rw [hN3R, ← hX3]
    calc nR ^ 3 ≤ (2 * b * X ^ ((1 + δ0) / 4)) ^ 3 := pow_le_pow_left₀ hnR0.le hn2 3
      _ = _ := by ring
  have hXb'' := hXb X hXb'
  have hIbig : 32 * ((b ^ (3 * L) : ℕ) : ℝ) ≤ ((hi - lo : ℤ) : ℝ) := by nlinarith
  set N3z : ℤ := ((b ^ (3 * L) : ℕ) : ℤ) with hN3z
  have hN3pos : 0 < N3z := by positivity
  have hIbigz : 32 * N3z ≤ hi - lo := by
    have h' : ((32 * N3z : ℤ) : ℝ) = 32 * ((b ^ (3 * L) : ℕ) : ℝ) := by
      rw [hN3z]; push_cast; ring
    have : ((32 * N3z : ℤ) : ℝ) ≤ ((hi - lo : ℤ) : ℝ) := by rw [h']; exact hIbig
    exact_mod_cast this
  set t0 : ℤ := -((-lo) / N3z) with ht0
  set t1 : ℤ := hi / N3z with ht1
  have e0 := Int.mul_ediv_add_emod (-lo) N3z
  have e0a := Int.emod_nonneg (-lo) hN3pos.ne'
  have e0b := Int.emod_lt_of_pos (-lo) hN3pos
  have e1' := Int.mul_ediv_add_emod hi N3z
  have e1a := Int.emod_nonneg hi hN3pos.ne'
  have e1b := Int.emod_lt_of_pos hi hN3pos
  have ht0lo : lo ≤ N3z * t0 := by rw [ht0]; linarith
  have ht0hi : N3z * t0 < lo + N3z := by rw [ht0]; linarith
  have ht1lo : N3z * t1 ≤ hi := by rw [ht1]; linarith
  have ht1hi : hi < N3z * t1 + N3z := by rw [ht1]; linarith
  have hJpos : 0 < t1 - t0 := by
    by_contra hc'; push_neg at hc'
    have : N3z * t1 ≤ N3z * t0 := by nlinarith
    linarith
  set J : ℕ := (t1 - t0).toNat with hJ
  have hJz : (J : ℤ) = t1 - t0 := Int.toNat_of_nonneg hJpos.le
  have hJ0 : 0 < J := by omega
  have hhi' : N3z * (t0 + J) ≤ hi := by rw [hJz]; linarith
  have hunc : (N3z * t0 - lo) + (hi - N3z * (t0 + J)) < 2 * N3z := by rw [hJz]; linarith
  have hNJ : hi - lo ≤ N3z * J + 2 * N3z := by rw [hJz]; linarith
  -- hypotheses of `core_bound`
  have hXc'' : 2 * X ^ δ1 ≤ X := by have := hXc X hXc'; rwa [Real.rpow_one] at this
  have hI : ∀ x ∈ Ico lo hi, 0 < quadZ A B C' x ∧ 0 < quadZ A B C' (x + r) ∧
      0 ≤ quadZ A B C' (x + r) - quadZ A B C' x ∧
      (quadZ A B C' (x + r) - quadZ A B C' x) * ((b ^ L1 : ℕ) : ℤ) ≤ ((b ^ (3 * L + L) : ℕ) : ℤ) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hIX x hx
    have hN4 : 5 * X ^ (1 + δ0) ≤ (((b ^ (3 * L + L) : ℕ) : ℤ) : ℝ) := by
      refine le_trans hn4 (le_of_eq ?_); rw [hnR]; push_cast; ring
    exact core_hyps X hX0 δ0 δ1 A B C' r hA1 h2A hBX hpos hr1 hrX hXc'' _ _
      (by positivity) (by push_cast; exact hT1) hN4 x hx1 hx2
  have hg := gcd_from_X b hb L X hX2 δ0 δ1 hδ0 hδ1 H3 A hA1 h2A h2L
  have hcore := core_bound b hb γ L (b ^ L1) hTdvd hT0 A B C' r (by omega) (by omega) lo hi t0 J hJ0
    ht0lo hhi' hI hg
  refine le_trans hcore ?_
  have hIR0 : (0 : ℝ) < ((hi - lo : ℤ) : ℝ) := by exact_mod_cast hIpos
  have hN3R0 : (0 : ℝ) < ((b ^ (3 * L) : ℕ) : ℝ) := by positivity
  have hU : (((((b ^ (3 * L) : ℕ) : ℤ) * t0 - lo : ℤ) + (hi - ((b ^ (3 * L) : ℕ) : ℤ) * (t0 + J) : ℤ)
      : ℝ)) ≤ 2 * ((b ^ (3 * L) : ℕ) : ℝ) := by
    have h' : ((((b ^ (3 * L) : ℕ) : ℤ) * t0 - lo + (hi - ((b ^ (3 * L) : ℕ) : ℤ) * (t0 + J)) : ℤ) : ℝ)
        ≤ ((2 * ((b ^ (3 * L) : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast hunc.le
    push_cast at h' ⊢; linarith
  have hJR : ((hi - lo : ℤ) : ℝ) ≤ 2 * ((b ^ (3 * L) : ℕ) : ℝ) * J := by
    have h1 : (((hi - lo : ℤ)) : ℝ) ≤ ((N3z * J + 2 * N3z : ℤ) : ℝ) := by exact_mod_cast hNJ
    have h2 : ((N3z * J + 2 * N3z : ℤ) : ℝ) = ((b ^ (3 * L) : ℕ) : ℝ) * J + 2 * ((b ^ (3 * L) : ℕ) : ℝ) := by
      rw [hN3z]; push_cast; ring
    rw [h2] at h1
    have h3 : (30 : ℝ) * ((b ^ (3 * L) : ℕ) : ℝ) ≤ ((b ^ (3 * L) : ℕ) : ℝ) * J := by linarith
    nlinarith
  have hJ0R : (0 : ℝ) < J := by exact_mod_cast hJ0
  have hn0 : (0 : ℝ) < ((b ^ L : ℕ) : ℝ) := by positivity
  have hnN : ((b ^ L : ℕ) : ℝ) * ((b ^ (3 * L) : ℕ) : ℝ) ≤ 16 * (b : ℝ) ^ 4 * X ^ (1 + δ0) := by
    have hnN' : ((b ^ L : ℕ) : ℝ) * ((b ^ (3 * L) : ℕ) : ℝ) = nR ^ 4 := by rw [hnR]; push_cast; ring
    have hX4 : (X ^ ((1 + δ0) / 4)) ^ 4 = X ^ (1 + δ0) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; congr 1; push_cast; ring
    rw [hnN', ← hX4]
    calc nR ^ 4 ≤ (2 * b * X ^ ((1 + δ0) / 4)) ^ 4 := pow_le_pow_left₀ hnR0.le hn2 4
      _ = _ := by ring
  have hT0R : (0 : ℝ) < ((b ^ L1 : ℕ) : ℝ) := by positivity
  have hTR : X ^ (δ0 - 2 * δ1) < (b : ℝ) * ((b ^ L1 : ℕ) : ℝ) := by push_cast; exact hT2
  have hAR : (((2 * A * r + 2 : ℤ)) : ℝ) ≤ 3 * X ^ (2 * δ1) := by
    have hrr : (0 : ℝ) ≤ r := by exact_mod_cast (show (0 : ℤ) ≤ r by omega)
    have h1 : 2 * (A : ℝ) * r ≤ X ^ δ1 * X ^ δ1 := mul_le_mul h2A hrX hrr (by positivity)
    have h2 : X ^ δ1 * X ^ δ1 = X ^ (2 * δ1) := by rw [← Real.rpow_add hX0]; ring_nf
    have h3 : (1 : ℝ) ≤ X ^ (2 * δ1) := Real.one_le_rpow hX1 (by linarith)
    push_cast; linarith
  have hAR0 : (0 : ℝ) ≤ (((2 * A * r + 2 : ℤ)) : ℝ) := by
    have : (0 : ℤ) ≤ 2 * A * r + 2 := by
      have : 0 ≤ A * r := mul_nonneg (by omega) (by omega)
      linarith
    exact_mod_cast this
  have hV : ∀ P1 P2 : ℝ, 1 / (J : ℝ) ≤ P1 → ((b ^ L : ℕ) : ℝ) / J ≤ P2 →
      Vq b γ L A r J ≤ P1 + X ^ δ1 * X ^ s * (X ^ δ1 * X ^ δ1 + P2) * (9 / 8 * X ^ (-σ / 4)) :=
    fun P1 P2 h1 h2 => Vq_le b hb γ L A r J X s δ1 P1 P2 hX0 hA1 hr1 h2A hrX hτ h1 h2 hn14
  have hτ0 : (0 : ℝ) ≤ ((b ^ L).divisors.card : ℝ) := Nat.cast_nonneg _
  have hfin := final_bound (b : ℝ) X η δ0 δ1 c s σ e1 (by linarith) hX1 he1 hs0 hs1 hs2 hs3 h01.le hη hc
    hδ1.le _ _ _ _ _ _ _ _ _ hIR0 hU hN3R0 hN3le hlen hJR hJ0R hn0 hnN hT0R hTR hτ0 hτ hAR0 hAR
    (Vq_nonneg b γ L A r J) hV
  exact hfin

end H4P.SpecD5.WinAC
