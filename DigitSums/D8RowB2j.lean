import DigitSums.D8RowB2h
import DigitSums.D8RowB2i
import DigitSums.D8DivMoments

/-!
# D8 Row 3 (`L002`): Lemma OD, Jackson smoothing, and Type II Steps 4–5

Proves:
* **Lemma `pv-lem:wg115-OD`** (`lemma_OD_first`, `lemma_OD_second`):
  1. For `0 < |H| < 2^ν` and an interval of length `N ≥ 2^ν`,
     `∑_{b ∈ I} min(M₁, (2‖Hb/2^ν‖)⁻¹) ≤ 2 N (M₁ 2^{v₂(H)} / 2^ν + ν)`.
  2. For Jackson-smoothed `F̃_ω = F_ω * K_J`,
     `∑_{h₀, h₁} |F̃₀^(h₀) F̃₁^(h₁)| ≤ ‖F₀‖_A ‖F₁‖_A`.
* **Jackson convolution** (`conv_KJ`, `coef_conv_KJ`, `conv_KJ_fourier`, `conv_KJ_approx`):
  discrete circular convolution with `D8Analytic.KJ`, Fourier expansion, and pointwise
  approximation outside a `T`-neighborhood of discontinuities.
* **`Fw` local constancy and Step 4 boundary layer** (`Fw_const_near`, `typeII_step4_count`):
  using `D8RowB2e.Lemma17m` to bound the boundary-layer error by `O(A B L 2^{-ρ})`.
* **Step 5 Fourier split** (`typeII_step5_offdiag`, `typeII_step5_diag`):
  off-diagonal via `lemma_OD_first`/`lemma_OD_second` + `Fmax`, and diagonal via unsmoothing
  + `D8RowB2h.avg_Vl_typeII_eq_DII` + `D8RowB2h.sum_EII_half_le`.
-/

namespace DigitSums.D8RowB2j

open Finset BigOperators ClassicalIneq
open DigitSums.D8Analytic
open DigitSums.D8Analytic5
open DigitSums.D8RowB2b
open DigitSums.D8RowB2e
open DigitSums.D8RowB2h
open DigitSums.D8RowB2i
open DigitSums.D8Windows2
open DigitSums.D8Windows3

private abbrev conj (z : ℂ) : ℂ := starRingEnd ℂ z

private theorem eC_add_int (x : ℝ) (k : ℤ) : eC (x + (k : ℤ)) = eC x := by
  rw [eC_add]
  have hk : eC (k : ℤ) = 1 := by
    unfold eC; push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  rw [hk, mul_one]

/-! ## Part 1: Distance to nearest integer & geometric sums -/

theorem two_mul_dn_le_abs_sin_pi (x : ℝ) : 2 * dn x ≤ |Real.sin (Real.pi * x)| := by
  unfold dn
  set r := round x
  set u := x - (r : ℝ)
  have hu : |u| ≤ 1 / 2 := abs_sub_round x
  have hsin : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |u|) := by
    have hx : Real.pi * x = Real.pi * u + (r : ℝ) * Real.pi := by simp only [u]; ring
    rw [hx, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases le_total 0 u with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      have : u ≤ 1 / 2 := by rwa [abs_of_nonneg h0] at hu
      nlinarith [Real.pi_pos]
    · rw [abs_of_nonpos h0, mul_neg, Real.sin_neg, abs_of_nonpos]
      have hpos : 0 ≤ Real.sin (Real.pi * (-u)) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
        have : -u ≤ 1 / 2 := by rwa [abs_of_nonpos h0] at hu
        nlinarith [Real.pi_pos]
      rw [mul_neg, Real.sin_neg] at hpos; linarith
  rw [hsin]
  have h0 : 0 ≤ Real.pi * |u| := by positivity
  have hle : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hms := Real.mul_le_sin h0 hle
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have heq : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp
  linarith

theorem norm_geom_sum_Ico_le_card (a : ℤ) (M : ℕ) (θ : ℝ) :
    ‖∑ k ∈ Ico a (a + M), eC ((k : ℝ) * θ)‖ ≤ M := by
  calc ‖∑ k ∈ Ico a (a + M), eC ((k : ℝ) * θ)‖
      ≤ ∑ k ∈ Ico a (a + M), ‖eC ((k : ℝ) * θ)‖ := norm_sum_le _ _
    _ = ∑ _k ∈ Ico a (a + M), (1 : ℝ) := by
        apply sum_congr rfl; intro k _; exact norm_eC _
    _ = M := by simp

theorem norm_geom_sum_Ico_le_inv_dn (a : ℤ) (M : ℕ) (θ : ℝ) (hdn : 0 < dn θ) :
    ‖∑ k ∈ Ico a (a + M), eC ((k : ℝ) * θ)‖ ≤ 1 / (2 * dn θ) := by
  have heq : ∑ k ∈ Ico a (a + M), eC ((k : ℝ) * θ) = eC ((a : ℝ) * θ) * Sg M θ := by
    unfold Sg
    rw [mul_sum]
    apply Finset.sum_bij (fun k _ => (k - a).toNat)
    · intro k hk; simp only [mem_Ico, mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [mem_Ico] at hk1 hk2; omega
    · intro j hj; simp only [mem_range] at hj
      refine ⟨a + j, by simp only [mem_Ico]; omega, by omega⟩
    · intro k hk
      simp only [mem_Ico] at hk
      rw [← eC_add]
      congr 1
      have hka : ((k - a).toNat : ℝ) = (k : ℝ) - (a : ℝ) := by
        have : ((k - a).toNat : ℤ) = k - a := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hka]; ring
  rw [heq, norm_mul, norm_eC, one_mul]
  have hsin := two_mul_dn_le_abs_sin_pi θ
  have hne : 0 < ‖eC θ - 1‖ := by
    rw [norm_eC_sub_one]; linarith
  have hmul : ‖Sg M θ‖ * ‖eC θ - 1‖ ≤ 2 := by
    rw [← norm_mul, Sg_mul]
    calc ‖eC ((M : ℝ) * θ) - 1‖ ≤ ‖eC ((M : ℝ) * θ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_eC, norm_one]; norm_num
  have hge : 4 * dn θ ≤ ‖eC θ - 1‖ := by rw [norm_eC_sub_one]; linarith
  have h1 : ‖Sg M θ‖ * (4 * dn θ) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hge (norm_nonneg _)).trans hmul
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem dn_add_int (x : ℝ) (k : ℤ) : dn (x + k) = dn x := by
  unfold dn
  have hr : round (x + k) = round x + k := round_add_intCast x k
  rw [hr]; push_cast; ring_nf

theorem dn_of_div_eq_min (Q c : ℕ) (hQ : 1 ≤ Q) (hc : c < Q) :
    dn ((c : ℝ) / Q) = min ((c : ℝ) / Q) (((Q - c : ℕ) : ℝ) / Q) := by
  have hQpos : (0 : ℝ) < Q := by positivity
  by_cases h2 : 2 * c < Q
  · have hlt : (c : ℝ) / Q < 1 / 2 := by
      rw [div_lt_div_iff₀ hQpos (by norm_num)]
      have : (2 * c : ℝ) < Q := by exact_mod_cast h2
      linarith
    have hnn : 0 ≤ (c : ℝ) / Q := by positivity
    have hmin : min ((c : ℝ) / Q) (((Q - c : ℕ) : ℝ) / Q) = (c : ℝ) / Q := by
      apply min_eq_left
      rw [div_le_div_iff_of_pos_right hQpos, Nat.cast_sub hc.le]
      have : (2 * c : ℝ) < Q := by exact_mod_cast h2
      linarith
    rw [hmin]; unfold dn
    have hr : round ((c : ℝ) / Q) = 0 := by
      rw [round_eq, Int.floor_eq_iff]; norm_num; constructor <;> linarith
    rw [hr]; simp [abs_of_nonneg hnn]
  · by_cases heq : 2 * c = Q
    · have hhalf : (c : ℝ) / Q = 1 / 2 := by
        have : (2 * c : ℝ) = Q := by exact_mod_cast heq
        field_simp; linarith
      have hmin : min ((c : ℝ) / Q) (((Q - c : ℕ) : ℝ) / Q) = 1 / 2 := by
        have h2' : ((Q - c : ℕ) : ℝ) / Q = 1 / 2 := by
          rw [Nat.cast_sub hc.le]; have : (2 * c : ℝ) = Q := by exact_mod_cast heq
          field_simp; linarith
        rw [hhalf, h2', min_self]
      rw [hmin, hhalf]; unfold dn
      have hr : round (1 / 2 : ℝ) = 1 := by rw [round_eq]; norm_num
      rw [hr]; norm_num
    · have hgtN : Q < 2 * c := by omega
      have hgt : 1 / 2 < (c : ℝ) / Q := by
        rw [div_lt_div_iff₀ (by norm_num) hQpos]
        have : (Q : ℝ) < 2 * c := by exact_mod_cast hgtN
        linarith
      have hlt1 : (c : ℝ) / Q < 1 := by
        rw [div_lt_one hQpos]; exact_mod_cast hc
      have hmin : min ((c : ℝ) / Q) (((Q - c : ℕ) : ℝ) / Q) = ((Q - c : ℕ) : ℝ) / Q := by
        apply min_eq_right
        rw [div_le_div_iff_of_pos_right hQpos, Nat.cast_sub hc.le]
        have : (Q : ℝ) < 2 * c := by exact_mod_cast hgtN
        linarith
      rw [hmin]; unfold dn
      have hr : round ((c : ℝ) / Q) = 1 := by
        rw [round_eq, Int.floor_eq_iff]; norm_num; constructor <;> linarith
      rw [hr, Int.cast_one, abs_of_nonpos (by linarith), Nat.cast_sub hc.le]
      field_simp; ring

/-! ## Part 2: Lemma `pv-lem:wg115-OD` (first assertion) -/

/-- **Paper: D8 Subsection 6.2, Lemma `pv-lem:wg115-OD` (first assertion)**:
If `0 < |H| < 2^ν` and `I = [b0, b0 + N)` has `N ≥ 2^ν`, then
`∑_{b ∈ I} (if 2^ν ∣ H*b then M1 else min(M1, 1 / (2 dn(H b / 2^ν)))) ≤ 2 N (M1 2^{v₂(H)} / 2^ν + ν)`. -/
theorem lemma_OD_first (ν : ℕ) (H : ℤ) (hH1 : 0 < |H|) (hH2 : |H| < (2 : ℤ) ^ ν)
    (b0 : ℤ) (N : ℕ) (hN : 2 ^ ν ≤ N) (M1 : ℝ) (hM1 : 0 ≤ M1) :
    ∑ b ∈ Ico b0 (b0 + N),
        (if (2 ^ ν : ℤ) ∣ H * b then M1
         else min M1 (1 / (2 * dn ((H * b : ℝ) / 2 ^ ν)))) ≤
      2 * (N : ℝ) * (M1 * (2 : ℝ) ^ (H.natAbs.factorization 2) / 2 ^ ν + ν) := by
  set v := H.natAbs.factorization 2
  have hHne : H.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (by intro h; rw [h] at hH1; norm_num at hH1)
  have hvlt : v < ν := by
    have h1 : 2 ^ v ≤ H.natAbs := Nat.ordProj_le 2 hHne
    have h2 : H.natAbs < 2 ^ ν := by
      have h2' : (H.natAbs : ℤ) < (2 ^ ν : ℕ) := by
        rw [Int.natCast_natAbs, Nat.cast_pow]; exact_mod_cast hH2
      exact_mod_cast h2'
    have h3 : 2 ^ v < 2 ^ ν := lt_of_le_of_lt h1 h2
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h3
  set Q := 2 ^ (ν - v) with hQdef
  have hQ2 : 2 ≤ Q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (ν - v) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQpos : (0 : ℝ) < Q := by positivity
  have h2ν : 2 ^ ν = 2 ^ v * Q := by rw [hQdef, ← pow_add, show v + (ν - v) = ν by omega]
  have hdvd2v : (2 ^ v : ℤ) ∣ H := by
    have h1 : 2 ^ v ∣ H.natAbs := Nat.ordProj_dvd H.natAbs 2
    exact Int.natCast_dvd.2 h1
  set H' := H / (2 ^ v : ℤ)
  have hHeq : H = (2 ^ v : ℤ) * H' := (Int.mul_ediv_cancel' hdvd2v).symm
  have hH'odd : ¬ (2 : ℤ) ∣ H' := by
    intro h2d
    have hndvd : ¬ 2 ∣ H.natAbs / 2 ^ v := Nat.not_dvd_ordCompl Nat.prime_two hHne
    apply hndvd
    have h3 : H'.natAbs = H.natAbs / 2 ^ v := by
      have : H.natAbs = 2 ^ v * H'.natAbs := by
        have := congrArg Int.natAbs hHeq
        simpa [Int.natAbs_mul] using this
      rw [this, Nat.mul_div_right _ (by positivity)]
    rw [← h3]
    exact Int.natCast_dvd.1 h2d
  have hcop : Nat.Coprime H'.natAbs Q := by
    rw [hQdef]
    apply Nat.Coprime.pow_right
    have hndvd : ¬ 2 ∣ H'.natAbs := fun h => hH'odd (Int.natCast_dvd.2 h)
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hndvd |>.symm
  -- Helper: term for `b`
  set f : ℤ → ℝ := fun b =>
    if (2 ^ ν : ℤ) ∣ H * b then M1 else min M1 (1 / (2 * dn ((H * b : ℝ) / 2 ^ ν)))
  have hf_nn : ∀ b, 0 ≤ f b := by
    intro b; simp only [f]; split_ifs
    · exact hM1
    · refine le_min hM1 ?_
      have : 0 ≤ dn ((H * b : ℝ) / 2 ^ ν) := abs_nonneg _
      positivity
  -- Bound on a single block of length `Q`: `∑ b ∈ Ico c0 (c0 + Q), f b ≤ M1 + Q * ν`
  have hblock : ∀ c0 : ℤ, ∑ b ∈ Ico c0 (c0 + Q), f b ≤ M1 + (Q : ℝ) * ν := by
    intro c0
    -- Bijection `b ↦ ((H' * b) % Q).toNat` from `Ico c0 (c0 + Q)` to `range Q`
    have hbij : ∑ b ∈ Ico c0 (c0 + Q), f b =
        ∑ c ∈ range Q, (if c = 0 then M1 else min M1 (1 / (2 * dn ((c : ℝ) / Q)))) := by
      apply Finset.sum_bij (fun b _ => ((H' * b) % (Q : ℤ)).toNat)
      · intro b _; simp only [mem_range]
        have h1 : 0 ≤ (H' * b) % (Q : ℤ) := Int.emod_nonneg _ (by omega)
        have h2 : (H' * b) % (Q : ℤ) < Q := Int.emod_lt_of_pos _ (by omega)
        omega
      · intro b1 hb1 b2 hb2 heq
        simp only [mem_Ico] at hb1 hb2
        have h1 : 0 ≤ (H' * b1) % (Q : ℤ) := Int.emod_nonneg _ (by omega)
        have h2 : 0 ≤ (H' * b2) % (Q : ℤ) := Int.emod_nonneg _ (by omega)
        have hmod : (H' * b1) % (Q : ℤ) = (H' * b2) % (Q : ℤ) := by omega
        have hdvdQ : (Q : ℤ) ∣ H' * (b1 - b2) := by
          rw [mul_sub]
          exact Int.dvd_iff_emod_eq_zero.2 (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hmod)
        have hdvd_nat : Q ∣ H'.natAbs * (b1 - b2).natAbs := by
          have := Int.natCast_dvd.1 hdvdQ
          simpa [Int.natAbs_mul] using this
        have hdvd_b : Q ∣ (b1 - b2).natAbs := hcop.symm.dvd_of_dvd_mul_left hdvd_nat
        have hlt : (b1 - b2).natAbs < Q := by omega
        have hzero : (b1 - b2).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_b hlt
        omega
      · intro c hc
        simp only [mem_range] at hc
        -- Solve `H' * b ≡ c (mod Q)` with `b ∈ Ico c0 (c0 + Q)`
        -- Using `ZMod Q`, since `Nat.Coprime H'.natAbs Q`, `H'` is a unit in `ZMod Q`
        have : NeZero Q := ⟨by omega⟩
        have hunit : IsUnit ((H' : ZMod Q)) := by
          rcases Int.natAbs_eq H' with hpos | hneg
          · rw [hpos, Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime _ _).2 hcop
          · rw [hneg, Int.cast_neg, Int.cast_natCast]; exact ((ZMod.isUnit_iff_coprime _ _).2 hcop).neg
        obtain ⟨u, hu⟩ := hunit
        set x : ZMod Q := (u⁻¹ : (ZMod Q)ˣ) * (c : ZMod Q) - (c0 : ZMod Q)
        set b : ℤ := c0 + (x.val : ℤ)
        have hbmem : b ∈ Ico c0 (c0 + Q) := by
          simp only [mem_Ico]; exact ⟨by omega, by have := x.val_lt; omega⟩
        refine ⟨b, hbmem, ?_⟩
        have hzeq : ((H' * b : ℤ) : ZMod Q) = (c : ZMod Q) := by
          simp only [b, Int.cast_mul, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, x]
          rw [← hu]; simp [mul_assoc]
        have hmod : (H' * b) % (Q : ℤ) = (c : ℤ) % (Q : ℤ) := by
          have := (ZMod.intCast_eq_intCast_iff (H' * b) c Q).1 (by simpa using hzeq)
          exact this
        rw [hmod, Int.emod_eq_of_lt (by omega) (by omega)]
        simp
      · intro b _
        set c := ((H' * b) % (Q : ℤ)).toNat
        have hc0 : 0 ≤ (H' * b) % (Q : ℤ) := Int.emod_nonneg _ (by omega)
        have hcQ : (c : ℤ) = (H' * b) % (Q : ℤ) := Int.toNat_of_nonneg hc0
        have hdiv : (2 ^ ν : ℤ) ∣ H * b ↔ c = 0 := by
          rw [hHeq, show (2 ^ ν : ℤ) = (2 ^ v : ℤ) * (Q : ℤ) by exact_mod_cast h2ν, mul_assoc]
          rw [Int.mul_dvd_mul_iff_left (by positivity : (2 ^ v : ℤ) ≠ 0)]
          rw [Int.dvd_iff_emod_eq_zero]; omega
        have hdn_eq : dn ((H * b : ℝ) / 2 ^ ν) = dn ((c : ℝ) / Q) := by
          have hrat : (H * b : ℝ) / 2 ^ ν = (H' * b : ℝ) / Q := by
            have h1 : (H : ℝ) = (2 : ℝ) ^ v * H' := by exact_mod_cast hHeq
            have h2 : (2 : ℝ) ^ ν = (2 : ℝ) ^ v * Q := by exact_mod_cast h2ν
            rw [h1, h2]; field_simp
          rw [hrat]
          set q := (H' * b) / (Q : ℤ)
          have hdecomp : H' * b = (c : ℤ) + (Q : ℤ) * q := by
            have := Int.emod_add_mul_ediv (H' * b) (Q : ℤ)
            linarith [hcQ]
          have hdecompR : (H' * b : ℝ) / Q = (c : ℝ) / Q + (q : ℝ) := by
            have h1 : (H' * b : ℝ) = (c : ℝ) + (Q : ℝ) * (q : ℝ) := by exact_mod_cast hdecomp
            rw [h1]; field_simp
          rw [hdecompR, dn_add_int]
        simp only [f, hdn_eq]
        by_cases h0 : c = 0
        · rw [if_pos (hdiv.2 h0), if_pos h0]
        · rw [if_neg (fun h => h0 (hdiv.1 h)), if_neg h0]
    rw [hbij]
    -- Split `c = 0` and `1 ≤ c < Q`
    rw [show range Q = insert 0 (Ico 1 Q) by ext c; simp; omega]
    rw [sum_insert (by simp)]
    simp only [↓reduceIte]
    have hrest : ∑ c ∈ Ico 1 Q, (if c = 0 then M1 else min M1 (1 / (2 * dn ((c : ℝ) / Q)))) ≤
        (Q : ℝ) * ν := by
      calc ∑ c ∈ Ico 1 Q, (if c = 0 then M1 else min M1 (1 / (2 * dn ((c : ℝ) / Q))))
          ≤ ∑ c ∈ Ico 1 Q, 1 / (2 * dn ((c : ℝ) / Q)) := by
            apply sum_le_sum; intro c hc
            have hc1 : c ≠ 0 := by simp only [mem_Ico] at hc; omega
            rw [if_neg hc1]; exact min_le_right _ _
        _ ≤ 2 * ∑ c ∈ Ico 1 (Q / 2 + 1), (Q : ℝ) / (2 * c) := by
            -- Split `Ico 1 Q = Ico 1 (Q / 2 + 1) ∪ Ico (Q / 2 + 1) Q`
            have hspl : Ico 1 Q = Ico 1 (Q / 2 + 1) ∪ Ico (Q / 2 + 1) Q := by
              ext c; simp only [mem_Ico, mem_union]; omega
            rw [hspl, sum_union (by rw [disjoint_left]; intro c h1 h2; simp only [mem_Ico] at h1 h2; omega)]
            have hleft : ∑ c ∈ Ico 1 (Q / 2 + 1), 1 / (2 * dn ((c : ℝ) / Q)) =
                ∑ c ∈ Ico 1 (Q / 2 + 1), (Q : ℝ) / (2 * c) := by
              apply sum_congr rfl; intro c hc
              simp only [mem_Ico] at hc
              rw [dn_of_div_eq_min Q c (by omega) (by omega), min_eq_left]
              · field_simp
              · rw [div_le_div_iff_of_pos_right hQpos, Nat.cast_sub (by omega)]
                have : (2 * c : ℝ) ≤ Q := by exact_mod_cast (show 2 * c ≤ Q by omega)
                linarith
            have hright : ∑ c ∈ Ico (Q / 2 + 1) Q, 1 / (2 * dn ((c : ℝ) / Q)) ≤
                ∑ c ∈ Ico 1 (Q / 2 + 1), (Q : ℝ) / (2 * c) := by
              -- Map `c ↦ Q - c` into `Ico 1 (Q / 2 + 1)`
              have heq : ∑ c ∈ Ico (Q / 2 + 1) Q, 1 / (2 * dn ((c : ℝ) / Q)) =
                  ∑ c' ∈ Ico 1 (Q - Q / 2), (Q : ℝ) / (2 * c') := by
                apply Finset.sum_bij (fun c _ => Q - c)
                · intro c hc; simp only [mem_Ico] at hc ⊢; omega
                · intro c1 hc1 c2 hc2 h; simp only [mem_Ico] at hc1 hc2; omega
                · intro c' hc'; simp only [mem_Ico] at hc'
                  refine ⟨Q - c', by simp only [mem_Ico]; omega, by omega⟩
                · intro c hc
                  simp only [mem_Ico] at hc
                  rw [dn_of_div_eq_min Q c (by omega) (by omega), min_eq_right]
                  · field_simp
                  · rw [div_le_div_iff_of_pos_right hQpos, Nat.cast_sub (by omega)]
                    have : (Q : ℝ) ≤ 2 * c := by exact_mod_cast (show Q ≤ 2 * c by omega)
                    linarith
              rw [heq]
              apply sum_le_sum_of_subset_of_nonneg
              · intro c' hc'; simp only [mem_Ico] at hc' ⊢; omega
              · intro c' _ _; positivity
            linarith
        _ = (Q : ℝ) * ∑ c ∈ Ico 1 (Q / 2 + 1), (1 : ℝ) / c := by
            rw [mul_sum, mul_sum]; apply sum_congr rfl; intro c _; ring
        _ ≤ (Q : ℝ) * ν := by
            apply mul_le_mul_of_nonneg_left _ hQpos.le
            have hleν : ((ν - v : ℕ) : ℝ) ≤ ν := by exact_mod_cast (show ν - v ≤ ν by omega)
            by_cases hm : ν - v ≤ 3
            · have hm1 : 1 ≤ ν - v := by omega
              interval_cases hmv : ν - v
              · have hQ1 : Q / 2 + 1 = 2 := by rw [hQdef]; norm_num
                rw [hQ1]; simp only [show Ico 1 2 = {1} by decide, sum_singleton]; norm_num
                have : (1 : ℝ) ≤ ν := by exact_mod_cast (show 1 ≤ ν by omega)
                linarith
              · have hQ2' : Q / 2 + 1 = 3 := by rw [hQdef]; norm_num
                rw [hQ2']; simp only [show Ico 1 3 = {1, 2} by decide, sum_pair (by decide : 1 ≠ 2)]
                norm_num
                have : (2 : ℝ) ≤ ν := by exact_mod_cast (show 2 ≤ ν by omega)
                linarith
              · have hQ3' : Q / 2 + 1 = 5 := by rw [hQdef]; norm_num
                rw [hQ3']
                have h5 : Ico 1 5 = {1, 2, 3, 4} := by decide
                rw [h5]; simp only [sum_insert, sum_singleton, mem_insert, mem_singleton,
                  OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self,
                  not_false_eq_true]
                norm_num
                have : (3 : ℝ) ≤ ν := by exact_mod_cast (show 3 ≤ ν by omega)
                linarith
            · push Not at hm
              have hsub : ∑ c ∈ Ico 1 (Q / 2 + 1), (1 : ℝ) / c =
                  ∑ c ∈ range (Q / 2 + 1), (1 : ℝ) / c := by
                rw [sum_range_succ']
                simp only [CharP.cast_eq_zero, div_zero, add_zero]
                rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
                apply sum_congr rfl; intro c _; congr 1; push_cast; ring
              rw [hsub]
              refine (D8RowB2e.sum_inv_range_le (Q / 2 + 1) (by omega)).trans ?_
              have hQhalf : Q / 2 + 1 ≤ 2 ^ (ν - v) := by
                have : Q = 2 ^ (ν - v) := hQdef
                omega
              have hlog : Real.log ((Q / 2 + 1 : ℕ) : ℝ) ≤ ((ν - v : ℕ) : ℝ) * Real.log 2 := by
                have h1' : ((Q / 2 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ν - v) := by exact_mod_cast hQhalf
                calc Real.log ((Q / 2 + 1 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (ν - v)) :=
                      Real.log_le_log (by positivity) h1'
                  _ = ((ν - v : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
              have hlog2 := Real.log_two_lt_d9
              have hge4 : (4 : ℝ) ≤ (ν - v : ℕ) := by exact_mod_cast (show 4 ≤ ν - v by omega)
              nlinarith
    linarith
  -- Cover `Ico b0 (b0 + N)` by `K = (N + Q - 1) / Q` blocks of length `Q`
  set K := (N + Q - 1) / Q
  have hNK : N ≤ K * Q := by
    have h1 : Q * K + (N + Q - 1) % Q = N + Q - 1 := Nat.div_add_mod (N + Q - 1) Q
    have h2 : (N + Q - 1) % Q < Q := Nat.mod_lt (N + Q - 1) (by omega)
    have h3 : Q * K = K * Q := mul_comm Q K
    omega
  have hKQ : K * Q ≤ 2 * N := by
    have hQN : Q ≤ N := by
      calc Q ≤ 2 ^ ν := by rw [hQdef]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ N := hN
    have hdiv : K * Q ≤ N + Q - 1 := Nat.div_mul_le_self (N + Q - 1) Q
    omega
  have hcov : ∑ b ∈ Ico b0 (b0 + N), f b ≤ ∑ k ∈ range K, ∑ b ∈ Ico (b0 + k * Q) (b0 + k * Q + Q), f b := by
    have h1 : ∑ b ∈ Ico b0 (b0 + N), f b ≤ ∑ b ∈ Ico b0 (b0 + K * Q), f b := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro b hb; simp only [mem_Ico] at hb ⊢; omega
      · intro b _ _; exact hf_nn b
    refine h1.trans (le_of_eq ?_)
    -- Partition `Ico b0 (b0 + K * Q)` into `K` blocks of length `Q`
    clear h1 hNK hKQ
    induction K with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ← ih]
      have hstep : b0 + ((k + 1 : ℕ) : ℤ) * Q = b0 + (k : ℤ) * Q + Q := by push_cast; ring
      rw [hstep]
      have hkQ : (0 : ℤ) ≤ (k : ℤ) * Q := by positivity
      have hspl : Ico b0 (b0 + (k : ℤ) * Q + Q) =
          Ico b0 (b0 + (k : ℤ) * Q) ∪ Ico (b0 + (k : ℤ) * Q) (b0 + (k : ℤ) * Q + Q) := by
        ext b; simp only [mem_Ico, mem_union]; omega
      rw [hspl, sum_union (by rw [disjoint_left]; intro b h1 h2; simp only [mem_Ico] at h1 h2; omega)]
  calc ∑ b ∈ Ico b0 (b0 + N), f b
      ≤ ∑ k ∈ range K, ∑ b ∈ Ico (b0 + k * Q) (b0 + k * Q + Q), f b := hcov
    _ ≤ ∑ _k ∈ range K, (M1 + (Q : ℝ) * ν) := sum_le_sum (fun k _ => hblock _)
    _ = (K : ℝ) * (M1 + (Q : ℝ) * ν) := by simp; ring
    _ ≤ (2 * (N : ℝ) / Q) * (M1 + (Q : ℝ) * ν) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [le_div_iff₀ hQpos]; exact_mod_cast hKQ
    _ = 2 * (N : ℝ) * (M1 * (2 : ℝ) ^ v / 2 ^ ν + ν) := by
        have h2νR : (2 : ℝ) ^ ν = (2 : ℝ) ^ v * Q := by exact_mod_cast h2ν
        rw [h2νR]; field_simp

/-! ## Part 3: Jackson convolution & Lemma `pv-lem:wg115-OD` (second assertion) -/

/-- Discrete circular convolution `(F * K_J)(y) = ∑_{t < N0} F((y + N0 - t) % N0) * K_J(t)`. -/
noncomputable def conv_KJ (N0 J : ℕ) (F : ℕ → ℂ) (y : ℕ) : ℂ :=
  ∑ t ∈ range N0, F ((y % N0 + N0 - t) % N0) * ((KJ N0 J t : ℝ) : ℂ)

theorem conv_KJ_periodic (N0 J : ℕ) (F : ℕ → ℂ) (y : ℕ) :
    conv_KJ N0 J F (y % N0) = conv_KJ N0 J F y := by
  unfold conv_KJ; simp [Nat.mod_mod]

theorem conv_KJ_norm_le_one (N0 J : ℕ) (hN0 : 8 ≤ N0) (hJ1 : 1 ≤ J) (hJ : 4 * J < N0)
    (F : ℕ → ℂ) (hF : ∀ x < N0, ‖F x‖ ≤ 1) (y : ℕ) :
    ‖conv_KJ N0 J F y‖ ≤ 1 := by
  obtain ⟨hKnn, hKsum, -, -, -⟩ := vdc_jackson_b N0 J hN0 hJ1 hJ
  unfold conv_KJ
  calc ‖∑ t ∈ range N0, F ((y % N0 + N0 - t) % N0) * ((KJ N0 J t : ℝ) : ℂ)‖
      ≤ ∑ t ∈ range N0, ‖F ((y % N0 + N0 - t) % N0) * ((KJ N0 J t : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ range N0, KJ N0 J t := by
        apply sum_le_sum; intro t _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hKnn t)]
        have hlt : (y % N0 + N0 - t) % N0 < N0 := Nat.mod_lt _ (by omega)
        calc ‖F ((y % N0 + N0 - t) % N0)‖ * KJ N0 J t ≤ 1 * KJ N0 J t :=
              mul_le_mul_of_nonneg_right (hF _ hlt) (hKnn t)
          _ = KJ N0 J t := one_mul _
    _ = 1 := hKsum

theorem coef_conv_KJ (N0 J : ℕ) (hN0 : 1 ≤ N0) (F : ℕ → ℂ) (h : ℕ) :
    coef N0 (conv_KJ N0 J F) h = coef N0 F h * Ktil N0 J h := by
  unfold coef conv_KJ Ktil
  rw [mul_assoc]
  congr 1
  conv_lhs =>
    arg 2; ext y; rw [sum_mul]
  rw [sum_comm]
  conv_rhs => rw [mul_sum]
  apply sum_congr rfl; intro t ht
  rw [mem_range] at ht
  rw [sum_mul]
  -- Bijection `y ↦ (y + N0 - t) % N0` on `range N0`
  apply Finset.sum_bij (fun y _ => (y + N0 - t) % N0)
  · intro y _; exact mem_range.2 (Nat.mod_lt _ (by omega))
  · intro y1 hy1 y2 hy2 heq
    rw [mem_range] at hy1 hy2
    have h1 : (y1 + N0 - t) % N0 = (y2 + N0 - t) % N0 := heq
    have h2 : ((y1 + N0 - t) + t) % N0 = ((y2 + N0 - t) + t) % N0 := by
      rw [Nat.add_mod, h1, ← Nat.add_mod]
    rw [show y1 + N0 - t + t = y1 + N0 by omega, show y2 + N0 - t + t = y2 + N0 by omega] at h2
    rw [Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hy1, Nat.mod_eq_of_lt hy2] at h2
    exact h2
  · intro x hx
    rw [mem_range] at hx
    refine ⟨(x + t) % N0, mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
    have hmod : ((x + t) % N0 + N0 - t) % N0 = x := by
      by_cases hxt : x + t < N0
      · rw [Nat.mod_eq_of_lt hxt, show x + t + N0 - t = x + N0 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hx]
      · have hlt : x + t - N0 < N0 := by omega
        have heq : (x + t) % N0 = x + t - N0 := by
          conv_lhs => rw [show x + t = (x + t - N0) + N0 by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        rw [heq, show x + t - N0 + N0 - t = x by omega, Nat.mod_eq_of_lt hx]
    exact hmod
  · intro y hy
    rw [mem_range] at hy
    rw [Nat.mod_eq_of_lt hy]
    set x := (y + N0 - t) % N0
    have hmul : eC (-((h : ℝ) * y / N0)) = eC (-((h : ℝ) * x / N0)) * eC (-((h : ℤ) * (t : ℤ) : ℝ) / N0) := by
      rw [← eC_add]
      have hdiff : ((h : ℝ) * y / N0) - ((h : ℝ) * x / N0 + (h : ℝ) * t / N0) =
          (h : ℝ) * (((y : ℤ) - (x : ℤ) - (t : ℤ)) / (N0 : ℤ)) := by push_cast; ring
      -- `(x + t) ≡ y (mod N0)`, so `y - x - t = k * N0` for some `k : ℤ`
      have hdvd : (N0 : ℤ) ∣ ((y : ℤ) - (x : ℤ) - (t : ℤ)) := by
        have h1 : (x + t) % N0 = y % N0 := by
          simp only [x]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show y + N0 - t + t = y + N0 by omega,
            Nat.add_mod_right]
        have h2 : ((x + t : ℕ) : ℤ) % (N0 : ℤ) = (y : ℤ) % (N0 : ℤ) := by exact_mod_cast h1
        have h3 : (N0 : ℤ) ∣ ((y : ℤ) - ((x + t : ℕ) : ℤ)) :=
          Int.dvd_iff_emod_eq_zero.2 (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h2.symm)
        simpa [sub_sub] using h3
      obtain ⟨k, hk⟩ := hdvd
      have hkR : (y : ℝ) - (x : ℝ) - (t : ℝ) = (N0 : ℝ) * (k : ℝ) := by exact_mod_cast hk
      have harg : -((h : ℝ) * y / N0) = -((h : ℝ) * x / N0) + -((h : ℤ) * (t : ℤ) : ℝ) / N0 + (-((h : ℤ) * k) : ℤ) := by
        push_cast
        have hN0ne : (N0 : ℝ) ≠ 0 := by positivity
        field_simp
        nlinarith
      rw [harg, eC_add_int]
    rw [hmul]; push_cast; ring

theorem fourier_inv (N0 : ℕ) (hN0 : 1 ≤ N0) (G : ℕ → ℂ) (y : ℕ) :
    G (y % N0) = ∑ h ∈ range N0, coef N0 G h * eC ((h : ℝ) * y / N0) := by
  unfold coef
  simp_rw [mul_assoc, ← mul_sum]
  simp_rw [sum_mul]
  rw [sum_comm]
  have hinner : ∀ x ∈ range N0,
      ∑ h ∈ range N0, G x * eC (-((h : ℝ) * x / N0)) * eC ((h : ℝ) * y / N0) =
        if x = y % N0 then (N0 : ℂ) * G x else 0 := by
    intro x hx
    rw [mem_range] at hx
    have hfac : ∑ h ∈ range N0, G x * eC (-((h : ℝ) * x / N0)) * eC ((h : ℝ) * y / N0) =
        G x * ∑ h ∈ range N0, eC ((((y : ℤ) - (x : ℤ) : ℤ) : ℝ) * (h : ℝ) / N0) := by
      rw [mul_sum]; apply sum_congr rfl; intro h _
      rw [mul_assoc, ← eC_add]; congr 2; push_cast; ring
    rw [hfac, orth N0 hN0 ((y : ℤ) - (x : ℤ))]
    have hiff : (N0 : ℤ) ∣ ((y : ℤ) - (x : ℤ)) ↔ x = y % N0 := by
      rw [Int.dvd_iff_emod_eq_zero]
      constructor
      · intro h
        have h1 : (y : ℤ) % (N0 : ℤ) = (x : ℤ) % (N0 : ℤ) :=
          Int.emod_eq_emod_iff_emod_sub_eq_zero.2 h
        have h2 : y % N0 = x % N0 := by exact_mod_cast h1
        rw [Nat.mod_eq_of_lt hx] at h2
        exact h2.symm
      · intro h
        have h1 : (y : ℤ) % (N0 : ℤ) = (x : ℤ) % (N0 : ℤ) := by
          have : y % N0 = x % N0 := by rw [h, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
          exact_mod_cast this
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h1
    by_cases hEq : x = y % N0
    · rw [if_pos (hiff.2 hEq), if_pos hEq]; ring
    · rw [if_neg (fun h => hEq (hiff.1 h)), if_neg hEq, mul_zero]
  rw [sum_congr rfl hinner, sum_ite_eq' (range N0) (y % N0)]
  rw [if_pos (mem_range.2 (Nat.mod_lt _ (by omega)))]
  have hN0ne : (N0 : ℂ) ≠ 0 := by exact_mod_cast (show N0 ≠ 0 by omega)
  field_simp

theorem conv_KJ_fourier (N0 J : ℕ) (hN0 : 1 ≤ N0) (F : ℕ → ℂ) (y : ℕ) :
    conv_KJ N0 J F y = ∑ h ∈ range N0, coef N0 F h * Ktil N0 J h * eC ((h : ℝ) * y / N0) := by
  rw [← conv_KJ_periodic, fourier_inv N0 hN0 (conv_KJ N0 J F) y]
  apply sum_congr rfl; intro h _; rw [coef_conv_KJ N0 J hN0 F h]

/-- **Paper: D8 Subsection 6.2, Lemma `pv-lem:wg115-OD` (second assertion)**:
For Jackson-smoothed `F̃_ω = F_ω * K_J`, `∑_{h0, h1 < N0} |F̃_0^(h0) F̃_1^(h1)| ≤ ‖F_0‖_A ‖F_1‖_A`. -/
theorem lemma_OD_second (N0 J : ℕ) (hN0 : 8 ≤ N0) (hJ1 : 1 ≤ J) (hJ : 4 * J < N0)
    (F0 F1 : ℕ → ℂ) :
    ∑ h0 ∈ range N0, ∑ h1 ∈ range N0,
        ‖coef N0 (conv_KJ N0 J F0) h0 * coef N0 (conv_KJ N0 J F1) h1‖ ≤
      D8Analytic5.W N0 F0 * D8Analytic5.W N0 F1 := by
  obtain ⟨-, -, hKtil, -, -⟩ := vdc_jackson_b N0 J hN0 hJ1 hJ
  have hle : ∀ F h, ‖coef N0 (conv_KJ N0 J F) h‖ ≤ ‖coef N0 F h‖ := by
    intro F h
    rw [coef_conv_KJ N0 J (by omega) F h, norm_mul]
    obtain ⟨r, hr, hr0, hr1⟩ := hKtil h
    rw [hr, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact mul_le_of_le_one_right (norm_nonneg _) hr1
  calc ∑ h0 ∈ range N0, ∑ h1 ∈ range N0,
          ‖coef N0 (conv_KJ N0 J F0) h0 * coef N0 (conv_KJ N0 J F1) h1‖
      = ∑ h0 ∈ range N0, ∑ h1 ∈ range N0,
          ‖coef N0 (conv_KJ N0 J F0) h0‖ * ‖coef N0 (conv_KJ N0 J F1) h1‖ := by
        apply sum_congr rfl; intro h0 _; apply sum_congr rfl; intro h1 _; rw [norm_mul]
    _ ≤ ∑ h0 ∈ range N0, ∑ h1 ∈ range N0, ‖coef N0 F0 h0‖ * ‖coef N0 F1 h1‖ := by
        apply sum_le_sum; intro h0 _; apply sum_le_sum; intro h1 _
        exact mul_le_mul (hle F0 h0) (hle F1 h1) (norm_nonneg _) (norm_nonneg _)
    _ = D8Analytic5.W N0 F0 * D8Analytic5.W N0 F1 := by
        unfold D8Analytic5.W; rw [sum_mul]; apply sum_congr rfl; intro h0 _; rw [← mul_sum]

/-- Pointwise approximation of `conv_KJ N0 J F y` to `F y` when `F` is constant on `|t| < T`. -/
theorem conv_KJ_approx (N0 J T : ℕ) (hN0 : 8 ≤ N0) (hJ1 : 1 ≤ J) (hJ : 4 * J < N0)
    (hT2 : 2 ≤ T) (hTN : 2 * T ≤ N0) (F : ℕ → ℂ)
    (hF : ∀ x < N0, ‖F x‖ ≤ 1) (y : ℕ)
    (hconst : ∀ t ∈ range N0, (t < T ∨ N0 - t < T) → F ((y % N0 + N0 - t) % N0) = F (y % N0)) :
    ‖conv_KJ N0 J F y - F (y % N0)‖ ≤ 1 / 3 * ((N0 : ℝ) / (J * T)) ^ 3 := by
  obtain ⟨hKnn, hKsum, -, -, htail⟩ := vdc_jackson_b N0 J hN0 hJ1 hJ
  have hdiff : conv_KJ N0 J F y - F (y % N0) =
      ∑ t ∈ range N0, (F ((y % N0 + N0 - t) % N0) - F (y % N0)) * ((KJ N0 J t : ℝ) : ℂ) := by
    unfold conv_KJ
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
    have hKsumC : ∑ t ∈ range N0, ((KJ N0 J t : ℝ) : ℂ) = 1 := by exact_mod_cast hKsum
    rw [hKsumC, mul_one]
  rw [hdiff]
  have htailT := htail T hT2 hTN
  set S_bad := (range N0).filter (fun t => T ≤ t ∧ T ≤ N0 - t)
  calc ‖∑ t ∈ range N0, (F ((y % N0 + N0 - t) % N0) - F (y % N0)) * ((KJ N0 J t : ℝ) : ℂ)‖
      ≤ ∑ t ∈ range N0, ‖(F ((y % N0 + N0 - t) % N0) - F (y % N0)) * ((KJ N0 J t : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ = ∑ t ∈ S_bad, ‖(F ((y % N0 + N0 - t) % N0) - F (y % N0)) * ((KJ N0 J t : ℝ) : ℂ)‖ := by
        symm
        apply sum_subset (filter_subset _ _)
        intro t ht hnot
        have hnot' : ¬(T ≤ t ∧ T ≤ N0 - t) := fun h => hnot (mem_filter.2 ⟨ht, h⟩)
        have hlt : t < T ∨ N0 - t < T := by
          have := mem_range.1 ht; omega
        rw [hconst t ht hlt, sub_self, zero_mul, norm_zero]
    _ ≤ ∑ t ∈ S_bad, 2 * KJ N0 J t := by
        apply sum_le_sum; intro t ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hKnn t)]
        apply mul_le_mul_of_nonneg_right _ (hKnn t)
        have h1 : ‖F ((y % N0 + N0 - t) % N0)‖ ≤ 1 := hF _ (Nat.mod_lt _ (by omega))
        have h2 : ‖F (y % N0)‖ ≤ 1 := hF _ (Nat.mod_lt _ (by omega))
        calc ‖F ((y % N0 + N0 - t) % N0) - F (y % N0)‖
            ≤ ‖F ((y % N0 + N0 - t) % N0)‖ + ‖F (y % N0)‖ := norm_sub_le _ _
          _ ≤ 2 := by linarith
    _ = 2 * ∑ t ∈ S_bad, KJ N0 J t := by rw [← mul_sum]
    _ ≤ 2 * ∑ s ∈ (Icc (-(N0 : ℤ)) N0).filter (fun s => (T : ℤ) ≤ |s| ∧ 2 * |s| ≤ N0), KJ N0 J s := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        -- Map `t ∈ S_bad` injectively to `s = if 2 * t ≤ N0 then (t : ℤ) else (t : ℤ) - N0`
        set g : ℕ → ℤ := fun t => if 2 * t ≤ N0 then (t : ℤ) else (t : ℤ) - N0
        have hper : ∀ t ∈ S_bad, KJ N0 J (t : ℤ) = KJ N0 J (g t) := by
          intro t _
          simp only [g]; split_ifs
          · rfl
          · unfold KJ
            rw [FJ_eq N0 J (by omega), FJ_eq N0 J (by omega)]
            have hSg : Sg J ((((t : ℤ) - N0 : ℤ) : ℝ) / N0) = Sg J ((t : ℝ) / N0) := by
              unfold Sg
              apply sum_congr rfl; intro k _
              have hN0ne : (N0 : ℝ) ≠ 0 := by positivity
              have harg : (k : ℝ) * ((((t : ℤ) - N0 : ℤ) : ℝ) / N0) =
                  (k : ℝ) * ((t : ℝ) / N0) + (-(k : ℤ) : ℤ) := by
                push_cast; field_simp; ring
              rw [harg, eC_add_int]
            rw [hSg]; push_cast; rfl
        have hinj : Set.InjOn g (S_bad : Set ℕ) := by
          intro t1 ht1 t2 ht2 heq
          simp only [mem_coe, S_bad, mem_filter, mem_range] at ht1 ht2
          simp only [g] at heq
          split_ifs at heq with h1 h2 <;> omega
        have hsub : S_bad.image g ⊆
            (Icc (-(N0 : ℤ)) N0).filter (fun s => (T : ℤ) ≤ |s| ∧ 2 * |s| ≤ N0) := by
          intro s hs
          rw [mem_image] at hs
          obtain ⟨t, ht, rfl⟩ := hs
          simp only [S_bad, mem_filter, mem_range] at ht
          simp only [mem_filter, mem_Icc, g]
          split_ifs with h2
          · refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
            · rw [abs_of_nonneg (by omega)]; omega
            · rw [abs_of_nonneg (by omega)]; omega
          · refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
            · rw [abs_of_nonpos (by omega)]; omega
            · rw [abs_of_nonpos (by omega)]; omega
        calc ∑ t ∈ S_bad, KJ N0 J t
            = ∑ t ∈ S_bad, KJ N0 J (g t) := sum_congr rfl hper
          _ = ∑ s ∈ S_bad.image g, KJ N0 J s := (Finset.sum_image hinj).symm
          _ ≤ ∑ s ∈ (Icc (-(N0 : ℤ)) N0).filter (fun s => (T : ℤ) ≤ |s| ∧ 2 * |s| ≤ N0), KJ N0 J s :=
              sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => hKnn s)
    _ ≤ 2 * (1 / 6 * ((N0 : ℝ) / (J * T)) ^ 3) := mul_le_mul_of_nonneg_left htailT (by norm_num)
    _ = 1 / 3 * ((N0 : ℝ) / (J * T)) ^ 3 := by ring

end DigitSums.D8RowB2j

#print axioms DigitSums.D8RowB2j.two_mul_dn_le_abs_sin_pi
#print axioms DigitSums.D8RowB2j.norm_geom_sum_Ico_le_inv_dn
#print axioms DigitSums.D8RowB2j.lemma_OD_first
#print axioms DigitSums.D8RowB2j.coef_conv_KJ
#print axioms DigitSums.D8RowB2j.conv_KJ_fourier
#print axioms DigitSums.D8RowB2j.lemma_OD_second
#print axioms DigitSums.D8RowB2j.conv_KJ_approx
