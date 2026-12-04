import DigitSums.D8RowB2l

/-!
# D8 Row 3 (`L002`): Swapped Type II Step 5 (Fourier split: off-diagonal + diagonal)

Proves:
* `parseval_shift`: discrete Parseval identity with shift `s` on `ℤ/N₀`.
* `diag_Fw_eq_DII`: `(1/N₀) ∑_{y < N₀} F₁(y + b d r) F₀(y) = DII (1/2) μ₂ n (b d r) (q s a₀) (q s d r)`.
* `unsmooth_diag_err`: unsmoothing `G_ω = conv_KJ F_ω → F_ω` in `L¹(ℤ/N₀)` costs at most `32 · 2^{-ρ}`.
* `typeII_step5`: Step 5 of Lemma `pviv-lem:typeII`, bounding the smoothed double sum over `r, s, b`
  by off-diagonal (`Fmax` via `lemma_OD_first` + `lemma_OD_second`) + diagonal (`sum_EII_half_le`).
-/

namespace DigitSums.D8RowB2m

open Finset BigOperators ClassicalIneq
open DigitSums.D8Analytic
open DigitSums.D8Analytic5
open DigitSums.D8Coverage
open DigitSums.D8RowB2b
open DigitSums.D8RowB2e
open DigitSums.D8RowB2h
open DigitSums.D8RowB2i
open DigitSums.D8RowB2j
open DigitSums.D8RowB2k
open DigitSums.D8RowB2l
open DigitSums.D8Windows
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

/-! ## Part 1: Discrete Parseval with shift & diagonal unsmoothing -/

/-- Discrete Parseval with shift `s`:
`∑_{h1 < N0} G1^(h1) * G0^((N0 - h1) % N0) * e(h1 * s / N0) = (1/N0) ∑_{y < N0} G1((y + s) % N0) * G0(y)`. -/
theorem parseval_shift (N0 : ℕ) (hN0 : 1 ≤ N0) (G0 G1 : ℕ → ℂ) (s : ℕ) :
    ∑ h1 ∈ range N0, coef N0 G1 h1 * coef N0 G0 ((N0 - h1) % N0) * eC ((h1 : ℝ) * s / N0) =
      (1 / (N0 : ℂ)) * ∑ y ∈ range N0, G1 ((y + s) % N0) * G0 y := by
  have h1 : ∀ y ∈ range N0, G1 ((y + s) % N0) * G0 y =
      ∑ h1 ∈ range N0, coef N0 G1 h1 * eC ((h1 : ℝ) * s / N0) * (G0 y * eC ((h1 : ℝ) * y / N0)) := by
    intro y _
    rw [fourier_inv N0 hN0 G1 (y + s), sum_mul]
    apply sum_congr rfl; intro h1 _
    have he : eC ((h1 : ℝ) * ((y + s : ℕ) : ℝ) / N0) = eC ((h1 : ℝ) * s / N0) * eC ((h1 : ℝ) * y / N0) := by
      rw [← eC_add]; congr 1; push_cast; ring
    rw [he]; ring
  rw [sum_congr rfl h1, sum_comm, mul_sum]
  apply sum_congr rfl; intro h1 hh1
  rw [mem_range] at hh1
  rw [← mul_sum, ← mul_assoc]
  have hG0 : (1 / (N0 : ℂ)) * ∑ y ∈ range N0, G0 y * eC ((h1 : ℝ) * y / N0) =
      coef N0 G0 ((N0 - h1) % N0) := by
    unfold coef
    refine congrArg ((1 / (N0 : ℂ)) * ·) ?_
    apply sum_congr rfl; intro y _
    congr 1
    by_cases h0 : h1 = 0
    · subst h0; simp
    · have hmod : (N0 - h1) % N0 = N0 - h1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have harg : -((((N0 - h1 : ℕ) : ℝ) * y / N0)) = (h1 : ℝ) * y / N0 + (-(y : ℤ) : ℤ) := by
        rw [Nat.cast_sub hh1.le]; push_cast
        have hN0ne : (N0 : ℝ) ≠ 0 := by positivity
        field_simp; ring
      rw [harg, eC_add_int]
  rw [← hG0]; ring

/-- The diagonal average `(1 / 2^μ2) ∑_{y < 2^μ2} F1(y + h1) F0(y)` equals `DII (1/2) μ2 n h1 (q*s*a0) (q*s*d*r)`. -/
theorem diag_Fw_eq_DII (n ν1 μ2 s a0 d r b : ℕ) (hμ2 : 1 ≤ μ2) (_hνμ : ν1 ≤ μ2) :
    ((1 / (2 ^ μ2 : ℕ) : ℝ) : ℂ) * ∑ y ∈ range (2 ^ μ2),
        Fw n ν1 μ2 ((s : ℤ) * ((a0 : ℕ) + (d * r : ℕ))) ((y + b * d * r) % 2 ^ μ2) *
        Fw n ν1 μ2 ((s : ℤ) * (a0 : ℕ)) y =
      DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r) := by
  rw [← avg_Vl_typeII_eq_DII n μ2 (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r) hμ2]
  congr 1
  apply sum_congr rfl; intro y _
  rw [Fw_periodic]
  have hper : ∀ u : ℕ, Vl n μ2 (u % 2 ^ μ2) = Vl n μ2 u := by
    intro u; unfold Vl; congr 1; apply sum_congr rfl; intro j hj
    have hjμ : j ≤ μ2 := by simp only [mem_Ico] at hj; omega
    exact bor_eq_of_mod_eq n j (u % 2 ^ μ2) u (Nat.mod_mod_of_dvd u (pow_dvd_pow 2 hjμ))
  have h1 : Fw n ν1 μ2 ((s : ℤ) * ((a0 : ℕ) + (d * r : ℕ))) (y + b * d * r) =
      Vl n μ2 (y + (b * d * r + 2 ^ ν1 * s * a0 + 2 ^ ν1 * s * d * r)) * Vl n μ2 (y + b * d * r) := by
    unfold Fw; congr 1
    rw [← hper (y + (b * d * r + 2 ^ ν1 * s * a0 + 2 ^ ν1 * s * d * r))]
    congr 1
    have hnn : 0 ≤ (((y + b * d * r : ℕ) : ℤ) + 2 ^ ν1 * ((s : ℤ) * ((a0 : ℕ) + (d * r : ℕ)))) % (2 ^ μ2 : ℤ) :=
      Int.emod_nonneg _ (by positivity)
    have hcast : (((y + (b * d * r + 2 ^ ν1 * s * a0 + 2 ^ ν1 * s * d * r) : ℕ) : ℤ) % (2 ^ μ2 : ℤ)) =
        (((y + b * d * r : ℕ) : ℤ) + 2 ^ ν1 * ((s : ℤ) * ((a0 : ℕ) + (d * r : ℕ)))) % (2 ^ μ2 : ℤ) := by
      congr 1; push_cast; ring
    have hnat : (((y + (b * d * r + 2 ^ ν1 * s * a0 + 2 ^ ν1 * s * d * r)) % 2 ^ μ2 : ℕ) : ℤ) =
        (((y + b * d * r : ℕ) : ℤ) + 2 ^ ν1 * ((s : ℤ) * ((a0 : ℕ) + (d * r : ℕ)))) % (2 ^ μ2 : ℤ) := by
      rw [← hcast]; exact_mod_cast rfl
    rw [← Int.toNat_of_nonneg hnn] at hnat
    exact_mod_cast hnat.symm
  have h0 : Fw n ν1 μ2 ((s : ℤ) * (a0 : ℕ)) y = Vl n μ2 (y + 2 ^ ν1 * s * a0) * Vl n μ2 y := by
    unfold Fw; congr 1
    rw [← hper (y + 2 ^ ν1 * s * a0)]
    congr 1
    have hnn : 0 ≤ ((y : ℤ) + 2 ^ ν1 * ((s : ℤ) * (a0 : ℕ))) % (2 ^ μ2 : ℤ) :=
      Int.emod_nonneg _ (by positivity)
    have hcast : (((y + 2 ^ ν1 * s * a0 : ℕ) : ℤ) % (2 ^ μ2 : ℤ)) =
        ((y : ℤ) + 2 ^ ν1 * ((s : ℤ) * (a0 : ℕ))) % (2 ^ μ2 : ℤ) := by
      congr 1; push_cast; ring
    have hnat : (((y + 2 ^ ν1 * s * a0) % 2 ^ μ2 : ℕ) : ℤ) =
        ((y : ℤ) + 2 ^ ν1 * ((s : ℤ) * (a0 : ℕ))) % (2 ^ μ2 : ℤ) := by
      rw [← hcast]; exact_mod_cast rfl
    rw [← Int.toNat_of_nonneg hnn] at hnat
    exact_mod_cast hnat.symm
  rw [h1, h0]; ring

/-- Count of `y ∈ range (2^μ2)` in the boundary layer `dn((y - c) / 2^ν1) ≤ 2^{-ρ}` is at most
`4 * 2^μ2 * 2^{-ρ}` (when `ρ + 2 ≤ ν1 ≤ μ2`). -/
theorem card_Lbad_shift_le (ν1 μ2 ρ : ℕ) (hρ : 2 ≤ ρ) (hρν : ρ + 2 ≤ ν1) (hνμ : ν1 ≤ μ2) (c : ℤ) :
    (((range (2 ^ μ2)).filter (fun y : ℕ => dn (((y : ℤ) - c : ℝ) / 2 ^ ν1) ≤ (2 : ℝ)⁻¹ ^ ρ)).card : ℝ) ≤
      4 * (2 : ℝ) ^ μ2 * (2 : ℝ) ^ (-(ρ : ℝ)) := by
  classical
  set q := 2 ^ ν1
  set Q0 := 2 ^ (μ2 - ν1)
  set T := 2 ^ (ν1 - ρ)
  have hqpos : 0 < q := by positivity
  have hqQ0 : Q0 * q = 2 ^ μ2 := by rw [← pow_add, show μ2 - ν1 + ν1 = μ2 by omega]
  have hTmul : T * 2 ^ ρ = q := by rw [← pow_add, show ν1 - ρ + ρ = ν1 by omega]
  have hTq : (T : ℝ) / q = (2 : ℝ)⁻¹ ^ ρ := by
    have h1 : (T : ℝ) * (2 : ℝ) ^ ρ = q := by exact_mod_cast hTmul
    rw [inv_pow, ← one_div, div_eq_div_iff (by positivity) (by positivity)]; linarith
  -- In any block `Ico (k * q) (k * q + q)`, at most `2 * T + 1` elements satisfy `dn((y - c) / q) ≤ T / q`
  have hblk : ∀ k : ℕ, ((Ico (k * q) (k * q + q)).filter (fun y : ℕ => dn (((y : ℤ) - c : ℝ) / q) ≤ (2 : ℝ)⁻¹ ^ ρ)).card ≤ 2 * T + 1 := by
    intro k
    -- Map `y ↦ (((y : ℤ) - c) % q).toNat` injectively into `{r < q | r ≤ T ∨ q - T ≤ r}`
    set g : ℕ → ℕ := fun y => (((y : ℤ) - c) % (q : ℤ)).toNat
    have hinj : Set.InjOn g ((Ico (k * q) (k * q + q)) : Set ℕ) := by
      intro y1 hy1 y2 hy2 heq
      simp only [mem_coe, mem_Ico] at hy1 hy2
      have h1 : 0 ≤ ((y1 : ℤ) - c) % (q : ℤ) := Int.emod_nonneg _ (by positivity)
      have h2 : 0 ≤ ((y2 : ℤ) - c) % (q : ℤ) := Int.emod_nonneg _ (by positivity)
      have hmod : ((y1 : ℤ) - c) % (q : ℤ) = ((y2 : ℤ) - c) % (q : ℤ) := by
        have : (g y1 : ℤ) = (g y2 : ℤ) := by exact_mod_cast heq
        simpa only [g, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] using this
      have hdvd : (q : ℤ) ∣ ((y1 : ℤ) - (y2 : ℤ)) := by
        have := Int.dvd_iff_emod_eq_zero.2 (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hmod)
        simpa [show ((y1 : ℤ) - c) - ((y2 : ℤ) - c) = (y1 : ℤ) - (y2 : ℤ) by ring] using this
      have hnat : q ∣ ((y1 : ℤ) - (y2 : ℤ)).natAbs := Int.natCast_dvd.1 hdvd
      have hzero : ((y1 : ℤ) - (y2 : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hnat (by omega)
      omega
    have hsub : ((Ico (k * q) (k * q + q)).filter (fun y : ℕ => dn (((y : ℤ) - c : ℝ) / q) ≤ (2 : ℝ)⁻¹ ^ ρ)).image g ⊆
        range (T + 1) ∪ Ico (q - T) q := by
      intro r hr
      rw [mem_image] at hr
      obtain ⟨y, hy, rfl⟩ := hr
      simp only [mem_filter, mem_Ico] at hy
      have hnn : 0 ≤ ((y : ℤ) - c) % (q : ℤ) := Int.emod_nonneg _ (by positivity)
      have hltq : ((y : ℤ) - c) % (q : ℤ) < q := Int.emod_lt_of_pos _ (by positivity)
      have hglt : g y < q := by simp only [g]; omega
      have hdn_eq : dn (((y : ℤ) - c : ℝ) / q) = dn ((g y : ℝ) / q) := by
        set m := ((y : ℤ) - c) / (q : ℤ)
        have hdec : (y : ℤ) - c = (g y : ℤ) + (q : ℤ) * m := by
          have := Int.emod_add_mul_ediv ((y : ℤ) - c) (q : ℤ)
          simp only [g]; linarith [Int.toNat_of_nonneg hnn]
        have hdecR : ((y : ℤ) - c : ℝ) / q = (g y : ℝ) / q + (m : ℤ) := by
          have h1 : ((y : ℤ) - c : ℝ) = (g y : ℝ) + (q : ℝ) * (m : ℝ) := by exact_mod_cast hdec
          have hqne : (q : ℝ) ≠ 0 := by positivity
          push_cast at h1 ⊢; rw [h1]; field_simp
        rw [hdecR, dn_add_int]
      have hle := hy.2
      rw [hdn_eq, dn_of_div_eq_min q (g y) (by omega) hglt, ← hTq, min_le_iff,
          div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < q),
          div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < q)] at hle
      simp only [mem_union, mem_range, mem_Ico]
      rcases hle with h1 | h2
      · left
        have : g y ≤ T := by exact_mod_cast h1
        omega
      · right
        have : q - g y ≤ T := by exact_mod_cast h2
        omega
    calc ((Ico (k * q) (k * q + q)).filter (fun y : ℕ => dn (((y : ℤ) - c : ℝ) / q) ≤ (2 : ℝ)⁻¹ ^ ρ)).card
        = (((Ico (k * q) (k * q + q)).filter (fun y : ℕ => dn (((y : ℤ) - c : ℝ) / q) ≤ (2 : ℝ)⁻¹ ^ ρ)).image g).card :=
          (card_image_of_injOn (hinj.mono (filter_subset _ _))).symm
      _ ≤ (range (T + 1) ∪ Ico (q - T) q).card := card_le_card hsub
      _ ≤ (range (T + 1)).card + (Ico (q - T) q).card := card_union_le _ _
      _ = 2 * T + 1 := by
          have hTq' : T ≤ q := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [card_range, Nat.card_Ico, Nat.sub_sub_self hTq']; omega
  have hcard : ((range (2 ^ μ2)).filter (fun y : ℕ => dn (((y : ℤ) - c : ℝ) / q) ≤ (2 : ℝ)⁻¹ ^ ρ)).card ≤
      Q0 * (2 * T + 1) := by
    rw [← hqQ0]
    induction Q0 with
    | zero => simp
    | succ k ih =>
      have hspl : range ((k + 1) * q) = range (k * q) ∪ Ico (k * q) (k * q + q) := by
        rw [show (k + 1) * q = k * q + q by ring]
        have hle : k * q ≤ k * q + q := Nat.le_add_right _ _
        ext y; simp only [mem_range, mem_union, mem_Ico]; omega
      rw [hspl, filter_union]
      calc _ ≤ ((range (k * q)).filter _).card + ((Ico (k * q) (k * q + q)).filter _).card := card_union_le _ _
        _ ≤ k * (2 * T + 1) + (2 * T + 1) := Nat.add_le_add ih (hblk k)
        _ = (k + 1) * (2 * T + 1) := by ring
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have hcard' : ((range (2 ^ μ2)).filter (fun y : ℕ => dn (((y : ℤ) - c : ℝ) / q) ≤ (2 : ℝ)⁻¹ ^ ρ)).card * 2 ^ ρ ≤
      4 * 2 ^ μ2 := by
    calc _ ≤ Q0 * (2 * T + 1) * 2 ^ ρ := Nat.mul_le_mul_right _ hcard
      _ ≤ Q0 * (4 * T) * 2 ^ ρ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 4 * (Q0 * (T * 2 ^ ρ)) := by ring
      _ = 4 * 2 ^ μ2 := by rw [hTmul, hqQ0]
  have hqR : (q : ℝ) = (2 : ℝ) ^ ν1 := by simp [q]
  rw [← hqR]
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact_mod_cast hcard'

/-- Unsmoothing the diagonal average `G1 * G0 → F1 * F0` in `L¹(ℤ/N₀)` costs at most `40 · 2^{-ρ}`. -/
theorem unsmooth_diag_err (n ρ σ2 μ ν r s b a0 : ℕ)
    (hρ : 24 ≤ ρ) (hμν : μ ≤ ν) (hνσ : ν ≤ σ2) (hμ38 : 38 * ρ ≤ μ) :
    let d := 2 ^ (σ2 - ν)
    let ν1 := ν - 2 * ρ
    let μ2 := σ2 + 2 * ρ + 2
    let N0 : ℕ := 2 ^ μ2
    let Q0 := 2 ^ (μ2 - ν1)
    let J := Q0 * 2 ^ (2 * ρ - 1)
    let F0 := Fw n ν1 μ2 ((s : ℤ) * (a0 : ℕ))
    let F1 := Fw n ν1 μ2 ((s : ℤ) * ((a0 : ℕ) + (d * r : ℕ)))
    ‖(1 / (N0 : ℂ)) * ∑ y ∈ range N0,
        conv_KJ N0 J F1 ((y + b * d * r) % N0) * conv_KJ N0 J F0 y -
      DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r)‖ ≤
      40 * (2 : ℝ) ^ (-(ρ : ℝ)) := by
  intro d ν1 μ2 N0 Q0 J F0 F1
  set T := 2 ^ (ν1 - ρ)
  have hν1_ge : 36 * ρ ≤ ν1 := by omega
  have hN0_8 : 8 ≤ N0 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ μ2 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hJ1 : 1 ≤ J := Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow
  have h4J : 4 * J < N0 := by
    have h1 : 4 * J = 2 ^ (μ2 - ν1 + 2 * ρ + 1) := by
      simp only [J, Q0]
      rw [show 4 = 2 ^ 2 by norm_num, mul_comm (2 ^ 2), mul_assoc, ← pow_add, ← pow_add]
      congr 1; omega
    rw [h1]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hT2 : 2 ≤ T := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (ν1 - ρ) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2TN : 2 * T ≤ N0 := by
    have h1 : 2 * T = 2 ^ (ν1 - ρ + 1) := by simp only [T]; rw [← pow_succ']
    rw [h1]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hNJT : (N0 : ℝ) / ((J : ℝ) * (T : ℝ)) = (2 : ℝ) ^ (1 - (ρ : ℝ)) := by
    have hJT : N0 * 2 ^ (ρ - 1) = J * T := by
      simp only [J, Q0, T, N0]
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have hJTR : (N0 : ℝ) * (2 : ℝ) ^ (ρ - 1) = (J : ℝ) * (T : ℝ) := by exact_mod_cast hJT
    have hpow : (2 : ℝ) ^ (1 - (ρ : ℝ)) = ((2 : ℝ) ^ (ρ - 1))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
      congr 1; rw [Nat.cast_sub (by omega : 1 ≤ ρ)]; push_cast; ring
    rw [hpow, ← one_div, div_eq_div_iff (by positivity) (by positivity), one_mul]
    linarith
  have htail_le : 1 / 3 * ((N0 : ℝ) / ((J : ℝ) * (T : ℝ))) ^ 3 ≤ 4 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := by
    rw [hNJT, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h3 : (2 : ℝ) ^ ((1 - (ρ : ℝ)) * (3 : ℕ)) = 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := by
      push_cast
      rw [show (1 - (ρ : ℝ)) * 3 = 3 + -(3 * (ρ : ℝ)) by ring, Real.rpow_add (by norm_num)]
      norm_num
    rw [h3]
    have : 0 ≤ (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := by positivity
    linarith
  -- Rewrite `DII` via `diag_Fw_eq_DII`
  rw [← diag_Fw_eq_DII n ν1 μ2 s a0 d r b (by omega) (by omega)]
  have hcast : ((1 / (2 ^ μ2 : ℕ) : ℝ) : ℂ) = (1 / (N0 : ℂ)) := by simp [N0]
  rw [hcast, ← mul_sub, ← sum_sub_distrib, norm_mul]
  have hnormN : ‖(1 / (N0 : ℂ))‖ = 1 / (N0 : ℝ) := by simp
  rw [hnormN]
  -- Boundary layer `Lbad y`
  set Lbad : ℕ → Prop := fun y =>
    dn ((y : ℝ) / 2 ^ ν1) ≤ (2 : ℝ)⁻¹ ^ ρ ∨ dn (((y : ℤ) - n : ℝ) / 2 ^ ν1) ≤ (2 : ℝ)⁻¹ ^ ρ
  classical
  have hpt : ∀ (c : ℤ) (y : ℕ), ¬ Lbad y →
      ‖conv_KJ N0 J (Fw n ν1 μ2 c) y - Fw n ν1 μ2 c y‖ ≤ 4 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := by
    intro c y hnb
    have h1 : (2 : ℝ)⁻¹ ^ ρ < dn ((y : ℝ) / 2 ^ ν1) := by
      by_contra hle; push Not at hle; exact hnb (Or.inl hle)
    have h2 : (2 : ℝ)⁻¹ ^ ρ < dn (((y : ℤ) - n : ℝ) / 2 ^ ν1) := by
      by_contra hle; push Not at hle; exact hnb (Or.inr hle)
    rw [← Fw_periodic n ν1 μ2 c y]
    refine (conv_KJ_approx N0 J T hN0_8 hJ1 h4J hT2 h2TN (Fw n ν1 μ2 c)
      (fun u _ => Fw_norm_le_one n ν1 μ2 c u) y (fun t ht htT =>
        Fw_const_near n ν1 μ2 ρ (by omega) (by omega) (by omega) c y h1 h2 t (mem_range.1 ht) htT)).trans htail_le
  have hsum_err : ‖∑ y ∈ range N0,
        (conv_KJ N0 J F1 ((y + b * d * r) % N0) * conv_KJ N0 J F0 y - F1 ((y + b * d * r) % N0) * F0 y)‖ ≤
      8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) * (N0 : ℝ) +
      2 * (((range N0).filter Lbad).card : ℝ) +
      2 * (((range N0).filter (fun y => Lbad ((y + b * d * r) % N0))).card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ y ∈ range N0,
            (8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) +
              (if Lbad y then (2 : ℝ) else 0) +
              (if Lbad ((y + b * d * r) % N0) then (2 : ℝ) else 0)) := by
          apply sum_le_sum; intro y _
          have hF1 : ‖F1 ((y + b * d * r) % N0)‖ ≤ 1 := Fw_norm_le_one _ _ _ _ _
          have hF0 : ‖F0 y‖ ≤ 1 := Fw_norm_le_one _ _ _ _ _
          have hG1 : ‖conv_KJ N0 J F1 ((y + b * d * r) % N0)‖ ≤ 1 :=
            conv_KJ_norm_le_one N0 J hN0_8 hJ1 h4J F1 (fun u _ => Fw_norm_le_one _ _ _ _ _) _
          have hG0 : ‖conv_KJ N0 J F0 y‖ ≤ 1 :=
            conv_KJ_norm_le_one N0 J hN0_8 hJ1 h4J F0 (fun u _ => Fw_norm_le_one _ _ _ _ _) _
          by_cases hb0 : Lbad y
          · simp only [hb0, ↓reduceIte]
            have h2 : ‖conv_KJ N0 J F1 ((y + b * d * r) % N0) * conv_KJ N0 J F0 y - F1 ((y + b * d * r) % N0) * F0 y‖ ≤ 2 := by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_mul, norm_mul]
              nlinarith [norm_nonneg (conv_KJ N0 J F1 ((y + b * d * r) % N0)),
                norm_nonneg (conv_KJ N0 J F0 y), norm_nonneg (F1 ((y + b * d * r) % N0)), norm_nonneg (F0 y)]
            have h0 : 0 ≤ 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := by positivity
            have h3 : 0 ≤ (if Lbad ((y + b * d * r) % N0) then (2 : ℝ) else 0) := by split_ifs <;> norm_num
            linarith
          · by_cases hb1 : Lbad ((y + b * d * r) % N0)
            · simp only [hb0, hb1, ↓reduceIte]
              have h2 : ‖conv_KJ N0 J F1 ((y + b * d * r) % N0) * conv_KJ N0 J F0 y - F1 ((y + b * d * r) % N0) * F0 y‖ ≤ 2 := by
                refine (norm_sub_le _ _).trans ?_
                rw [norm_mul, norm_mul]
                nlinarith [norm_nonneg (conv_KJ N0 J F1 ((y + b * d * r) % N0)),
                  norm_nonneg (conv_KJ N0 J F0 y), norm_nonneg (F1 ((y + b * d * r) % N0)), norm_nonneg (F0 y)]
              have h0 : 0 ≤ 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := by positivity
              linarith
            · simp only [hb0, hb1, ↓reduceIte, add_zero]
              have he1 := hpt ((s : ℤ) * ((a0 : ℕ) + (d * r : ℕ))) ((y + b * d * r) % N0) hb1
              have he0 := hpt ((s : ℤ) * (a0 : ℕ)) y hb0
              rw [show conv_KJ N0 J F1 ((y + b * d * r) % N0) * conv_KJ N0 J F0 y - F1 ((y + b * d * r) % N0) * F0 y =
                (conv_KJ N0 J F1 ((y + b * d * r) % N0) - F1 ((y + b * d * r) % N0)) * conv_KJ N0 J F0 y +
                F1 ((y + b * d * r) % N0) * (conv_KJ N0 J F0 y - F0 y) by ring]
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul]
              have h1' : ‖conv_KJ N0 J F1 ((y + b * d * r) % N0) - F1 ((y + b * d * r) % N0)‖ * ‖conv_KJ N0 J F0 y‖ ≤
                  4 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := (mul_le_of_le_one_right (norm_nonneg _) hG0).trans he1
              have h0' : ‖F1 ((y + b * d * r) % N0)‖ * ‖conv_KJ N0 J F0 y - F0 y‖ ≤
                  4 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) := (mul_le_of_le_one_left (norm_nonneg _) hF1).trans he0
              linarith
      _ = 8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) * (N0 : ℝ) +
          2 * (((range N0).filter Lbad).card : ℝ) +
          2 * (((range N0).filter (fun y => Lbad ((y + b * d * r) % N0))).card : ℝ) := by
          simp_rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_ite, sum_const_zero, add_zero,
            sum_const, nsmul_eq_mul]
          ring
  -- Bound `((range N0).filter Lbad).card ≤ 8 * N0 * 2^{-ρ}` (and same for the shifted filter by bijection)
  have hcard_Lbad : (((range N0).filter Lbad).card : ℝ) ≤ 8 * (N0 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    have hunion : (range N0).filter Lbad ⊆
        (range N0).filter (fun y : ℕ => dn (((y : ℤ) - (0 : ℤ) : ℝ) / 2 ^ ν1) ≤ (2 : ℝ)⁻¹ ^ ρ) ∪
        (range N0).filter (fun y : ℕ => dn (((y : ℤ) - (n : ℤ) : ℝ) / 2 ^ ν1) ≤ (2 : ℝ)⁻¹ ^ ρ) := by
      intro y hy; simp only [mem_filter, mem_union, Lbad] at hy ⊢
      rcases hy.2 with h1 | h2
      · left; exact ⟨hy.1, by simpa using h1⟩
      · right; exact ⟨hy.1, h2⟩
    have hle : (((range N0).filter Lbad).card : ℝ) ≤
        (((range N0).filter (fun y : ℕ => dn (((y : ℤ) - (0 : ℤ) : ℝ) / 2 ^ ν1) ≤ (2 : ℝ)⁻¹ ^ ρ)).card : ℝ) +
        (((range N0).filter (fun y : ℕ => dn (((y : ℤ) - (n : ℤ) : ℝ) / 2 ^ ν1) ≤ (2 : ℝ)⁻¹ ^ ρ)).card : ℝ) := by
      exact_mod_cast (card_le_card hunion).trans (card_union_le _ _)
    have h0 := card_Lbad_shift_le ν1 μ2 ρ (by omega) (by omega) (by omega) 0
    have hn := card_Lbad_shift_le ν1 μ2 ρ (by omega) (by omega) (by omega) n
    have hN0R : (N0 : ℝ) = (2 : ℝ) ^ μ2 := by simp [N0]
    rw [hN0R]; linarith
  have hcard_shift : ((range N0).filter (fun y => Lbad ((y + b * d * r) % N0))).card =
      ((range N0).filter Lbad).card := by
    apply Finset.card_bij (fun y _ => (y + b * d * r) % N0)
    · intro y hy; simp only [mem_filter, mem_range] at hy ⊢
      exact ⟨Nat.mod_lt _ (by positivity), hy.2⟩
    · intro y1 hy1 y2 hy2 heq
      simp only [mem_filter, mem_range] at hy1 hy2
      have hZ : (((y1 + b * d * r : ℕ) : ℤ) % (N0 : ℤ)) = (((y2 + b * d * r : ℕ) : ℤ) % (N0 : ℤ)) := by
        exact_mod_cast heq
      have hdvd : (N0 : ℤ) ∣ ((y1 : ℤ) - (y2 : ℤ)) := by
        have := Int.dvd_iff_emod_eq_zero.2 (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hZ)
        simpa [show ((y1 + b * d * r : ℕ) : ℤ) - ((y2 + b * d * r : ℕ) : ℤ) = (y1 : ℤ) - (y2 : ℤ) by push_cast; ring] using this
      have hnat : N0 ∣ ((y1 : ℤ) - (y2 : ℤ)).natAbs := Int.natCast_dvd.1 hdvd
      have hzero : ((y1 : ℤ) - (y2 : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hnat (by omega)
      omega
    · intro z hz; simp only [mem_filter, mem_range] at hz
      have hback : ((z + N0 - (b * d * r) % N0) % N0 + b * d * r) % N0 = z := by
        have hlt : (b * d * r) % N0 < N0 := Nat.mod_lt _ (by positivity)
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_add_mod,
          show z + N0 - (b * d * r) % N0 + (b * d * r) % N0 = z + N0 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hz.1]
      exact ⟨(z + N0 - (b * d * r) % N0) % N0, by simp only [mem_filter, mem_range]; exact ⟨Nat.mod_lt _ (by positivity), by rw [hback]; exact hz.2⟩, hback⟩
  have h3ρ : (2 : ℝ) ^ (-(3 * (ρ : ℝ))) ≤ (2 : ℝ) ^ (-(ρ : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : (0 : ℝ) ≤ ρ := by positivity
      linarith)
  calc (1 / (N0 : ℝ)) * ‖∑ y ∈ range N0,
          (conv_KJ N0 J F1 ((y + b * d * r) % N0) * conv_KJ N0 J F0 y - F1 ((y + b * d * r) % N0) * F0 y)‖
      ≤ (1 / (N0 : ℝ)) * (8 * (2 : ℝ) ^ (-(3 * (ρ : ℝ))) * (N0 : ℝ) +
          2 * (((range N0).filter Lbad).card : ℝ) +
          2 * (((range N0).filter (fun y => Lbad ((y + b * d * r) % N0))).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_err (by positivity)
    _ ≤ (1 / (N0 : ℝ)) * (8 * (2 : ℝ) ^ (-(ρ : ℝ)) * (N0 : ℝ) +
          2 * (8 * (N0 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) +
          2 * (8 * (N0 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hcard_shift]
        have hN0nn : (0 : ℝ) ≤ N0 := by positivity
        nlinarith
    _ = 40 * (2 : ℝ) ^ (-(ρ : ℝ)) := by
        have hN0ne : (N0 : ℝ) ≠ 0 := by positivity
        field_simp; ring



/-! ## Part 2: Step 5 (Fourier split: off-diagonal + diagonal) -/

/-- Centered representative of `h ∈ [0, N0)` in `(-N0/2, N0/2]`. -/
private def symRep (N0 h : ℕ) : ℤ :=
  if 2 * h ≤ N0 then (h : ℤ) else (h : ℤ) - (N0 : ℤ)

private theorem symRep_eq_mod (N0 h : ℕ) (hN0 : 1 ≤ N0) :
    (symRep N0 h : ℝ) / N0 = (h : ℝ) / N0 + (if 2 * h ≤ N0 then (0 : ℤ) else (-1 : ℤ)) := by
  unfold symRep
  by_cases hle : 2 * h ≤ N0
  · simp [hle]
  · simp only [hle, ↓reduceIte, Int.cast_sub, Int.cast_natCast, Int.cast_neg, Int.cast_one]
    have hN0ne : (N0 : ℝ) ≠ 0 := by positivity
    field_simp; ring

private theorem Ktil_symRep (N0 J h : ℕ) (hN0 : 1 ≤ N0) :
    Ktil N0 J (symRep N0 h) = Ktil N0 J (h : ℤ) := by
  unfold Ktil
  apply sum_congr rfl; intro t _
  congr 1
  have hN0ne : (N0 : ℝ) ≠ 0 := by positivity
  unfold symRep
  by_cases hle : 2 * h ≤ N0
  · simp [hle]
  · simp only [hle, ↓reduceIte, Int.cast_sub, Int.cast_natCast]
    have harg : -(((h : ℝ) - (N0 : ℝ)) * (t : ℝ)) / (N0 : ℝ) = -((h : ℝ) * (t : ℝ)) / (N0 : ℝ) + ((t : ℤ) : ℝ) := by
      push_cast; field_simp; ring
    rw [harg, eC_add_int]

private theorem symRep_abs_lt_twoJ (N0 J h : ℕ) (hN0 : 8 ≤ N0) (hJ1 : 1 ≤ J) (h4J : 4 * J < N0)
    (hh : h < N0) (hK : Ktil N0 J (h : ℤ) ≠ 0) :
    |symRep N0 h| < 2 * (J : ℤ) := by
  obtain ⟨-, -, -, hsupp, -⟩ := vdc_jackson_b N0 J hN0 hJ1 h4J
  have hKs : Ktil N0 J (symRep N0 h) ≠ 0 := by rwa [Ktil_symRep N0 J h (by omega)]
  have h2le : 2 * |symRep N0 h| ≤ (N0 : ℤ) := by
    unfold symRep
    split_ifs with hle
    · rw [abs_of_nonneg (by positivity)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  by_contra hge
  push Not at hge
  exact hKs (hsupp (symRep N0 h) hge h2le)

private theorem exp_decay_of_Gcount (n L σ2 ρ M : ℕ)
    (hM : M ≤ fT n L σ2 (σ2 + ρ)) :
    ∃ o < 8, 2 * (1 - (2 : ℝ)⁻¹ ^ 23) ^ Gcount n σ2 ρ o ≤
      4 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) := by
  obtain ⟨o, ho, hG⟩ := D8Windows2.lemma_wg15_G n L σ2 ρ
  refine ⟨o, ho, ?_⟩
  have hTW : M ≤ TW n L σ2 ρ := hM.trans (fT_le_TW n L σ2 ρ)
  have hMG : M ≤ 8 * Gcount n σ2 ρ o + 24 := hTW.trans hG
  set E : ℝ := Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ)))
  by_cases hM48 : M < 48
  · have h1 : (1 - (2 : ℝ)⁻¹ ^ 23) ^ Gcount n σ2 ρ o ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (1 / 2 : ℝ) ≤ E := by
      have hMle : (M : ℝ) ≤ 48 := by exact_mod_cast hM48.le
      have hexp : -((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ)) + 1 ≤ E :=
        Real.add_one_le_exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ)))
      have h27 : (2 : ℝ) ^ (-27 : ℤ) = 1 / 2 ^ 27 := by norm_num
      rw [h27] at hexp
      linarith
    linarith
  · push Not at hM48
    have hG_ge : (M : ℝ) / 16 ≤ (Gcount n σ2 ρ o : ℝ) := by
      have h1 : (M : ℝ) ≤ 8 * (Gcount n σ2 ρ o : ℝ) + 24 := by exact_mod_cast hMG
      have h2 : (48 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM48
      linarith
    have hbase : 1 - (2 : ℝ)⁻¹ ^ 23 ≤ Real.exp (-((2 : ℝ)⁻¹ ^ 23)) := by
      linarith [Real.add_one_le_exp (-((2 : ℝ)⁻¹ ^ 23))]
    have hpow : (1 - (2 : ℝ)⁻¹ ^ 23) ^ Gcount n σ2 ρ o ≤ E := by
      calc (1 - (2 : ℝ)⁻¹ ^ 23) ^ Gcount n σ2 ρ o
          ≤ (Real.exp (-((2 : ℝ)⁻¹ ^ 23))) ^ Gcount n σ2 ρ o :=
            pow_le_pow_left₀ (by norm_num) hbase _
        _ = Real.exp ((Gcount n σ2 ρ o : ℝ) * -((2 : ℝ)⁻¹ ^ 23)) := by
            rw [← Real.exp_natCast_mul]
        _ ≤ E := by
            apply Real.exp_le_exp.2
            have h23 : (2 : ℝ)⁻¹ ^ 23 = 16 * (2 : ℝ) ^ (-27 : ℤ) := by norm_num
            rw [h23]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-27 : ℤ) by positivity]
    have hEnn : 0 ≤ E := by positivity
    linarith

/-- Partition of `(Ioc (Q0 * M1) (2 * Q0 * M1)).filter (fun a => (a + c) * d ≤ x)` by `a % Q0` into
intervals `Ico m0 mHi` of length `≤ M1`. -/
private theorem sum_filter_mod_decomp (Q0 M1 c d x : ℕ) (hQ0 : 1 ≤ Q0) (hM1 : 1 ≤ M1)
    (g : ℕ → ℂ) :
    ∃ mHi : ℕ → ℕ,
      (∀ a0, M1 + (if a0 = 0 then 1 else 0) ≤ mHi a0 ∧ mHi a0 ≤ 2 * M1 + (if a0 = 0 then 1 else 0)) ∧
      ∑ a ∈ (Ioc (Q0 * M1) (2 * (Q0 * M1))).filter (fun a => (a + c) * d ≤ x), g a =
        ∑ a0 ∈ range Q0, ∑ m ∈ Ico (M1 + (if a0 = 0 then 1 else 0)) (mHi a0), g (a0 + Q0 * m) := by
  classical
  let m0 : ℕ → ℕ := fun a0 => M1 + (if a0 = 0 then 1 else 0)
  let S : ℕ → Finset ℕ := fun a0 =>
    (Ico (m0 a0) (m0 a0 + M1)).filter (fun m => (a0 + Q0 * m + c) * d ≤ x)
  let mHi : ℕ → ℕ := fun a0 => m0 a0 + (S a0).card
  refine ⟨mHi, ?_, ?_⟩
  · intro a0
    have hcard : (S a0).card ≤ M1 := by
      calc (S a0).card ≤ (Ico (m0 a0) (m0 a0 + M1)).card := card_le_card (filter_subset _ _)
        _ = M1 := by rw [Nat.card_Ico]; omega
    constructor <;> dsimp only [mHi, m0] <;> omega
  · have hSeq : ∀ a0, S a0 = Ico (m0 a0) (mHi a0) := by
      intro a0
      have hdown : ∀ m1 m2, m0 a0 ≤ m1 → m1 ≤ m2 → m2 ∈ S a0 → m1 ∈ S a0 := by
        intro m1 m2 h1 h12 h2
        simp only [S, mem_filter, mem_Ico] at h2 ⊢
        refine ⟨⟨h1, by omega⟩, le_trans ?_ h2.2⟩
        exact Nat.mul_le_mul_right d (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left Q0 h12) a0) c)
      have hsub1 : S a0 ⊆ Ico (m0 a0) (mHi a0) := by
        intro m hm
        have hm0 : m0 a0 ≤ m := (mem_Ico.1 (mem_filter.1 hm).1).1
        have hinc : Ico (m0 a0) (m + 1) ⊆ S a0 := by
          intro k hk; rw [mem_Ico] at hk; exact hdown k m hk.1 (by omega) hm
        have hcard : m + 1 - m0 a0 ≤ (S a0).card := by
          have := card_le_card hinc; rw [Nat.card_Ico] at this; exact this
        rw [mem_Ico]; dsimp only [mHi]; omega
      exact eq_of_subset_of_card_le hsub1 (by rw [Nat.card_Ico]; dsimp only [mHi]; omega)
    change _ = ∑ a0 ∈ range Q0, ∑ m ∈ Ico (m0 a0) (mHi a0), g (a0 + Q0 * m)
    simp_rw [← hSeq]
    have hsig : ∑ a0 ∈ range Q0, ∑ m ∈ S a0, g (a0 + Q0 * m) = ∑ p ∈ (range Q0).sigma S, g (p.1 + Q0 * p.2) := (Finset.sum_sigma (range Q0) S (fun p => g (p.1 + Q0 * p.2))).symm
    rw [hsig]
    refine Finset.sum_bij (fun a _ => ⟨a % Q0, a / Q0⟩) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [mem_filter, mem_Ioc] at ha
      simp only [mem_sigma, mem_range, S, mem_filter, mem_Ico, m0]
      have hlt : a % Q0 < Q0 := Nat.mod_lt a (by omega)
      have hdiv : a % Q0 + Q0 * (a / Q0) = a := Nat.mod_add_div a Q0
      refine ⟨hlt, ⟨?_, ?_⟩, ?_⟩
      · by_cases h0 : a % Q0 = 0
        · simp only [h0, ↓reduceIte]; rw [h0, zero_add] at hdiv
          have : M1 < a / Q0 := by nlinarith
          omega
        · simp only [h0, ↓reduceIte]
          have : M1 ≤ a / Q0 := by nlinarith
          omega
      · by_cases h0 : a % Q0 = 0
        · simp only [h0, ↓reduceIte]; rw [h0, zero_add] at hdiv
          have : a / Q0 ≤ 2 * M1 := by nlinarith
          omega
        · simp only [h0, ↓reduceIte]
          have hpos : 1 ≤ a % Q0 := by omega
          have : a / Q0 < 2 * M1 := by nlinarith
          omega
      · rw [hdiv]; exact ha.2
    · intro a1 _ a2 _ heq
      have h1 : a1 % Q0 = a2 % Q0 := congrArg Sigma.fst heq
      have h2 : a1 / Q0 = a2 / Q0 := by simpa using congrArg Sigma.snd heq
      have h3 := Nat.mod_add_div a1 Q0
      have h4 := Nat.mod_add_div a2 Q0
      rw [← h3, ← h4, h1, h2]
    · intro p hp
      simp only [mem_sigma, mem_range, S, mem_filter, mem_Ico, m0] at hp
      refine ⟨p.1 + Q0 * p.2, ?_, ?_⟩
      · simp only [mem_filter, mem_Ioc]
        refine ⟨⟨?_, ?_⟩, hp.2.2⟩
        · by_cases h0 : p.1 = 0
          · simp only [h0, ↓reduceIte] at hp; rw [h0, zero_add]; nlinarith
          · simp only [h0, ↓reduceIte] at hp
            have : 1 ≤ p.1 := by omega
            nlinarith
        · by_cases h0 : p.1 = 0
          · simp only [h0, ↓reduceIte] at hp; rw [h0, zero_add]; nlinarith
          · simp only [h0, ↓reduceIte] at hp; nlinarith
      · ext
        · dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
        · dsimp only; rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hp.1, zero_add]
    · intro a _; dsimp only; rw [Nat.mod_add_div]

/-- Abstract Fourier expansion of `∑_{m ∈ Ico m0 mHi} G1((a0 + Q0*m)*b + sft) * G0((a0 + Q0*m)*b)`
for `N0`-periodic functions `G1, G0`, separated from `Fw`/`conv_KJ` to avoid `whnf` blowup. -/
private theorem fourier_prod_mod_decomp (N0 Q0 q a0 b sft m0 mHi : ℕ)
    (hN0 : 1 ≤ N0) (hq : 1 ≤ q) (hQ0q : Q0 * q = N0)
    (G1 G0 : ℕ → ℂ)
    (hG1 : ∀ y, G1 y = ∑ h ∈ range N0, coef N0 G1 h * eC ((h : ℝ) * (y : ℝ) / N0))
    (hG0 : ∀ y, G0 y = ∑ h ∈ range N0, coef N0 G0 h * eC ((h : ℝ) * (y : ℝ) / N0)) :
    ∑ m ∈ Ico m0 mHi, G1 ((a0 + Q0 * m) * b + sft) * G0 ((a0 + Q0 * m) * b) =
      ∑ h1 ∈ range N0, ∑ h0 ∈ range N0,
        coef N0 G1 h1 * coef N0 G0 h0 *
          eC (((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + h0) * (a0 * b : ℕ)) / N0) *
          ∑ m ∈ Ico m0 mHi, eC ((((symRep N0 h1 + symRep N0 h0) * (b : ℤ) : ℤ) : ℝ) / q * (m : ℝ)) := by
  have hterm : ∀ m ∈ Ico m0 mHi,
      G1 ((a0 + Q0 * m) * b + sft) * G0 ((a0 + Q0 * m) * b) =
      ∑ h1 ∈ range N0, ∑ h0 ∈ range N0,
        coef N0 G1 h1 * coef N0 G0 h0 *
          eC (((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + h0) * (a0 * b : ℕ)) / N0) *
          eC ((((symRep N0 h1 + symRep N0 h0) * (b : ℤ) : ℤ) : ℝ) / q * (m : ℝ)) := by
    intro m _
    rw [hG1 _, hG0 _, sum_mul]
    apply sum_congr rfl; intro h1 _
    rw [mul_sum]
    apply sum_congr rfl; intro h0 _
    have he : eC ((h1 : ℝ) * (((a0 + Q0 * m) * b + sft : ℕ) : ℝ) / N0) *
        eC ((h0 : ℝ) * (((a0 + Q0 * m) * b : ℕ) : ℝ) / N0) =
        eC (((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + h0) * (a0 * b : ℕ)) / N0) *
        eC ((((symRep N0 h1 + symRep N0 h0) * (b : ℤ) : ℤ) : ℝ) / q * (m : ℝ)) := by
      rw [← eC_add, ← eC_add]
      have hQ0qR : (Q0 : ℝ) * (q : ℝ) = (N0 : ℝ) := by exact_mod_cast hQ0q
      have hqne : (q : ℝ) ≠ 0 := by positivity
      have hN0ne : (N0 : ℝ) ≠ 0 := by positivity
      have hsr1 := symRep_eq_mod N0 h1 hN0
      have hsr0 := symRep_eq_mod N0 h0 hN0
      set k1 : ℤ := if 2 * h1 ≤ N0 then 0 else -1
      set k0 : ℤ := if 2 * h0 ≤ N0 then 0 else -1
      have hs1 : (symRep N0 h1 : ℝ) = (h1 : ℝ) + (k1 : ℝ) * (N0 : ℝ) := by
        have := congrArg (· * (N0 : ℝ)) hsr1
        field_simp at this; linarith
      have hs0 : (symRep N0 h0 : ℝ) = (h0 : ℝ) + (k0 : ℝ) * (N0 : ℝ) := by
        have := congrArg (· * (N0 : ℝ)) hsr0
        field_simp at this; linarith
      have hdiff : ((h1 : ℝ) * (((a0 + Q0 * m) * b + sft : ℕ) : ℝ) / N0 +
          (h0 : ℝ) * (((a0 + Q0 * m) * b : ℕ) : ℝ) / N0) =
          (((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + h0) * (a0 * b : ℕ)) / N0 +
          (((symRep N0 h1 + symRep N0 h0) * (b : ℤ) : ℤ) : ℝ) / q * (m : ℝ)) +
          ((-(k1 + k0) * (Q0 : ℤ) * (b : ℤ) * (m : ℤ) : ℤ) : ℝ) := by
        have hQ0ne : (Q0 : ℝ) ≠ 0 := by
          have : 0 < Q0 := by nlinarith
          positivity
        push_cast
        rw [hs1, hs0, ← hQ0qR]
        field_simp; ring
      rw [hdiff, eC_add_int]
    calc coef N0 G1 h1 * eC ((h1 : ℝ) * (((a0 + Q0 * m) * b + sft : ℕ) : ℝ) / N0) *
          (coef N0 G0 h0 * eC ((h0 : ℝ) * (((a0 + Q0 * m) * b : ℕ) : ℝ) / N0))
        = coef N0 G1 h1 * coef N0 G0 h0 *
          (eC ((h1 : ℝ) * (((a0 + Q0 * m) * b + sft : ℕ) : ℝ) / N0) *
           eC ((h0 : ℝ) * (((a0 + Q0 * m) * b : ℕ) : ℝ) / N0)) := by ring
      _ = _ := by rw [he]; ring
  rw [sum_congr rfl hterm, sum_comm]
  apply sum_congr rfl; intro h1 _
  rw [sum_comm]
  apply sum_congr rfl; intro h0 _
  rw [← mul_sum]


/-- Abstract diagonal (`h0 = (N0 - h1) % N0`) vs off-diagonal split after `fourier_prod_mod_decomp`,
separated from `Fw`/`conv_KJ` so `typeII_step5` does not unfold `conv_KJ` during rewriting. -/
private theorem fourier_diag_offdiag_split (N0 Q0 q a0 b sft m0 mHi : ℕ)
    (hN0 : 1 ≤ N0) (hq : 1 ≤ q) (hQ0q : Q0 * q = N0)
    (G1 G0 : ℕ → ℂ) :
    ∑ h1 ∈ range N0, ∑ h0 ∈ range N0,
      coef N0 G1 h1 * coef N0 G0 h0 *
        eC (((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + h0) * (a0 * b : ℕ)) / N0) *
        ∑ m ∈ Ico m0 mHi, eC ((((symRep N0 h1 + symRep N0 h0) * (b : ℤ) : ℤ) : ℝ) / q * (m : ℝ)) =
    ((mHi - m0 : ℕ) : ℂ) *
      ((1 / (N0 : ℂ)) * ∑ y ∈ range N0, G1 ((y + sft) % N0) * G0 y) +
    ∑ h1 ∈ range N0, ∑ h0 ∈ range N0,
      if h0 = (N0 - h1) % N0 then 0 else
      coef N0 G1 h1 * coef N0 G0 h0 *
        eC (((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + h0) * (a0 * b : ℕ)) / N0) *
        ∑ m ∈ Ico m0 mHi, eC ((((symRep N0 h1 + symRep N0 h0) * (b : ℤ) : ℤ) : ℝ) / q * (m : ℝ)) := by
  rw [← parseval_shift N0 hN0 G0 G1 sft, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro h1 hh1
  have hh1lt : h1 < N0 := mem_range.1 hh1
  have hmem : (N0 - h1) % N0 ∈ range N0 := mem_range.2 (Nat.mod_lt _ (by omega))
  rw [← add_sum_erase _ _ hmem]
  have hrest : ∑ h0 ∈ range N0,
        (if h0 = (N0 - h1) % N0 then (0 : ℂ) else
          coef N0 G1 h1 * coef N0 G0 h0 *
            eC (((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + h0) * (a0 * b : ℕ)) / N0) *
            ∑ m ∈ Ico m0 mHi, eC ((((symRep N0 h1 + symRep N0 h0) * (b : ℤ) : ℤ) : ℝ) / q * (m : ℝ))) =
      ∑ h0 ∈ (range N0).erase ((N0 - h1) % N0),
        coef N0 G1 h1 * coef N0 G0 h0 *
          eC (((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + h0) * (a0 * b : ℕ)) / N0) *
          ∑ m ∈ Ico m0 mHi, eC ((((symRep N0 h1 + symRep N0 h0) * (b : ℤ) : ℤ) : ℝ) / q * (m : ℝ)) := by
    rw [← add_sum_erase _ _ hmem]; simp only [↓reduceIte, zero_add]
    apply sum_congr rfl; intro h0 hh0
    have hne : h0 ≠ (N0 - h1) % N0 := ne_of_mem_erase hh0
    simp only [hne, ↓reduceIte]
  rw [hrest]; congr 1
  have hdvd : (N0 : ℤ) ∣ ((h1 : ℤ) + ((N0 - h1) % N0 : ℕ)) := by
    by_cases h0 : h1 = 0
    · subst h0; simp
    · rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨1, by omega⟩
  obtain ⟨kz, hkz⟩ := hdvd
  have he1 : eC (((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + ((N0 - h1) % N0 : ℕ)) * (a0 * b : ℕ)) / N0) =
      eC ((h1 : ℝ) * (sft : ℕ) / N0) := by
    have hkzR : ((h1 : ℝ) + ((N0 - h1) % N0 : ℕ)) = (N0 : ℝ) * (kz : ℝ) := by
      have h1' : (((h1 : ℤ) + ((N0 - h1) % N0 : ℕ) : ℤ) : ℝ) = (((N0 : ℤ) * kz : ℤ) : ℝ) := by exact_mod_cast hkz
      push_cast at h1'; exact h1'
    have hN0ne : (N0 : ℝ) ≠ 0 := by positivity
    have harg : ((h1 : ℝ) * (sft : ℕ) + ((h1 : ℝ) + ((N0 - h1) % N0 : ℕ)) * (a0 * b : ℕ)) / N0 =
        (h1 : ℝ) * (sft : ℕ) / N0 + ((kz * (a0 * b : ℕ) : ℤ) : ℝ) := by
      rw [hkzR]; push_cast; field_simp
    rw [harg, eC_add_int]
  have he2 : ∀ m ∈ Ico m0 mHi,
      eC ((((symRep N0 h1 + symRep N0 ((N0 - h1) % N0)) * (b : ℤ) : ℤ) : ℝ) / q * (m : ℝ)) = 1 := by
    intro m _
    have hq_dvd : (q : ℤ) ∣ (symRep N0 h1 + symRep N0 ((N0 - h1) % N0)) := by
      have hN0_dvd : (N0 : ℤ) ∣ (symRep N0 h1 + symRep N0 ((N0 - h1) % N0)) := by
        have h1' : (N0 : ℤ) ∣ (symRep N0 h1 - (h1 : ℤ)) := by
          unfold symRep; split_ifs <;> [exact ⟨0, by ring⟩; exact ⟨-1, by ring⟩]
        have h2' : (N0 : ℤ) ∣ (symRep N0 ((N0 - h1) % N0) - (((N0 - h1) % N0 : ℕ) : ℤ)) := by
          unfold symRep; split_ifs <;> [exact ⟨0, by ring⟩; exact ⟨-1, by ring⟩]
        have hsum := dvd_add (dvd_add h1' h2') ⟨kz, hkz⟩
        have heq : (symRep N0 h1 - (h1 : ℤ)) + (symRep N0 ((N0 - h1) % N0) - (((N0 - h1) % N0 : ℕ) : ℤ)) +
            ((h1 : ℤ) + (((N0 - h1) % N0 : ℕ) : ℤ)) = symRep N0 h1 + symRep N0 ((N0 - h1) % N0) := by ring
        rwa [heq] at hsum
      exact dvd_trans ⟨(Q0 : ℤ), by rw [← hQ0q]; push_cast; ring⟩ hN0_dvd
    obtain ⟨kt, hkt⟩ := hq_dvd
    have hqne : (q : ℝ) ≠ 0 := by positivity
    have harg : ((((symRep N0 h1 + symRep N0 ((N0 - h1) % N0)) * (b : ℤ) : ℤ) : ℝ) / q * (m : ℝ)) =
        (0 : ℝ) + ((kt * (b : ℤ) * (m : ℤ) : ℤ) : ℝ) := by
      have hktR : ((symRep N0 h1 + symRep N0 ((N0 - h1) % N0) : ℤ) : ℝ) = (q : ℝ) * (kt : ℝ) := by
        exact_mod_cast hkt
      push_cast at hktR ⊢
      rw [hktR]; field_simp; ring
    rw [harg, eC_add_int]; simp [eC]
  rw [he1, sum_congr rfl he2, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  ring

private theorem norm_geom_sum_Ico_nat_le_card (m0 mHi : ℕ) (_hm : m0 ≤ mHi) (θ : ℝ) :
    ‖∑ m ∈ Ico m0 mHi, eC (θ * (m : ℝ))‖ ≤ ((mHi - m0 : ℕ) : ℝ) := by
  calc ‖∑ m ∈ Ico m0 mHi, eC (θ * (m : ℝ))‖
      ≤ ∑ m ∈ Ico m0 mHi, ‖eC (θ * (m : ℝ))‖ := norm_sum_le _ _
    _ = ∑ _m ∈ Ico m0 mHi, (1 : ℝ) := by apply sum_congr rfl; intro m _; exact norm_eC _
    _ = ((mHi - m0 : ℕ) : ℝ) := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]

private theorem norm_geom_sum_Ico_nat_le_inv_dn (m0 mHi : ℕ) (hm : m0 ≤ mHi) (θ : ℝ) (hdn : 0 < dn θ) :
    ‖∑ m ∈ Ico m0 mHi, eC (θ * (m : ℝ))‖ ≤ 1 / (2 * dn θ) := by
  have heq : ∑ m ∈ Ico m0 mHi, eC (θ * (m : ℝ)) =
      ∑ k ∈ Ico (m0 : ℤ) ((m0 : ℤ) + ((mHi - m0 : ℕ) : ℤ)), eC ((k : ℝ) * θ) := by
    refine Finset.sum_bij (fun m _ => (m : ℤ)) ?_ ?_ ?_ ?_
    · intro m hm'; simp only [mem_Ico] at hm' ⊢; omega
    · intro m1 _ m2 _ h; exact_mod_cast h
    · intro k hk; simp only [mem_Ico] at hk
      refine ⟨k.toNat, ?_, Int.toNat_of_nonneg (by omega)⟩
      simp only [mem_Ico]; omega
    · intro m _; push_cast; rw [mul_comm]
  rw [heq]
  exact norm_geom_sum_Ico_le_inv_dn (m0 : ℤ) (mHi - m0) θ hdn

set_option maxHeartbeats 800000 in
theorem typeII_step5 (L n τ ρ σ2 M μ ν x : ℕ) (Fmax : ℝ)
    (hL : 200 ≤ L) (hρ : 24 ≤ ρ) (hτ : 4 ≤ τ) (h2τ : 2 * τ + 2 ≤ ρ)
    (hμν : μ ≤ ν) (hνσ : ν ≤ σ2) (hμ38 : 38 * ρ ≤ μ)
    (hμν_lo : L - τ - 2 ≤ μ + ν) (hμν_hi : μ + ν ≤ L + 1)
    (hE' : σ2 + ρ + 40 * ρ ≤ L) (hM : M ≤ fT n L σ2 (σ2 + ρ))
    (hFmax0 : 0 ≤ Fmax)
    (hFmax : ∀ c : ℤ, wien (σ2 + 2 * ρ + 2) (Fw n (ν - 2 * ρ) (σ2 + 2 * ρ + 2) c) ≤
      (2 : ℝ) ^ ((max 0 ((cL2 L : ℤ) - 2 * ρ - (ν - 2 * ρ : ℕ)) : ℤ) / (2 : ℝ)) * Fmax) :
    let A := 2 ^ (μ - 1)
    let B := 2 ^ (ν - 1)
    let R := 2 ^ ρ
    let S := 2 ^ (ρ / 2)
    let d := 2 ^ (σ2 - ν)
    let ν1 := ν - 2 * ρ
    let q := 2 ^ ν1
    let μ2 := σ2 + 2 * ρ + 2
    let N0 := 2 ^ μ2
    let Q0 := 2 ^ (μ2 - ν1)
    let J := Q0 * 2 ^ (2 * ρ - 1)
    let j : ℕ := L - (μ + ν)
    let Off0 : ℝ := Fmax ^ 2 * (4 * (L : ℝ)) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + 7 * ρ + 6)
    ∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S, ∑ b ∈ Ioc B (2 * B - q * s),
        ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
            conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ)))) (a * b + b * d * r) *
            conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ))) (a * b)‖ ≤
      (R : ℝ) * (S : ℝ) * (A : ℝ) * (B : ℝ) *
        (4 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) + 40 * (2 : ℝ) ^ (-(ρ : ℝ)) +
          (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0) := by
  intro A B R S d ν1 q μ2 N0 Q0 J j Off0
  have hQ0leA : μ2 - ν1 ≤ μ - 1 := by omega
  set M1 := 2 ^ (μ - 1 - (μ2 - ν1))
  have hA_eq : Q0 * M1 = A := by
    simp only [Q0, M1, A]; rw [← pow_add]; congr 1; omega
  have hQ0_pos : 1 ≤ Q0 := Nat.one_le_two_pow
  have hM1_pos : 1 ≤ M1 := Nat.one_le_two_pow
  have hN0_8 : 8 ≤ N0 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ μ2 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hJ1 : 1 ≤ J := Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow
  have h4J : 4 * J < N0 := by
    have h1 : 4 * J = 2 ^ (μ2 - ν1 + 2 * ρ + 1) := by
      simp only [J, Q0]
      rw [show 4 = 2 ^ 2 by norm_num, mul_comm (2 ^ 2), mul_assoc, ← pow_add, ← pow_add]
      congr 1; omega
    rw [h1]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h4J_lt_q : 4 * J < q := by
    have h1 : 4 * J = 2 ^ (μ2 - ν1 + 2 * ρ + 1) := by
      simp only [J, Q0]
      rw [show 4 = 2 ^ 2 by norm_num, mul_comm (2 ^ 2), mul_assoc, ← pow_add, ← pow_add]
      congr 1; omega
    rw [h1]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hQ0q : Q0 * q = N0 := by
    simp only [Q0, q, N0]; rw [← pow_add]; congr 1; omega
  -- Per `(r, s)` Fourier split: bound `∑ b ‖∑ a ...‖ ≤ Diag(r, s) + OffDiag(r, s)`
  have hsplit_rs : ∀ r ∈ Ico 1 R, ∀ s ∈ Ico 1 S,
      ∑ b ∈ Ioc B (2 * B - q * s),
          ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
              conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ)))) (a * b + b * d * r) *
              conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ))) (a * b)‖ ≤
        (∑ b ∈ Ioc B (2 * B), (M1 : ℝ) * ∑ a0 ∈ range Q0,
            (‖DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r)‖ +
              40 * (2 : ℝ) ^ (-(ρ : ℝ)))) +
        (A : ℝ) * (B : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0 := by
    intro r hr s hs
    have hr1 : 1 ≤ r ∧ r < R := by simpa [mem_Ico] using hr
    have hs1 : 1 ≤ s ∧ s < S := by simpa [mem_Ico] using hs
    have hqs_le : q * s ≤ B / 2 := by
      have h1 : q * s ≤ q * S := Nat.mul_le_mul_left q hs1.2.le
      have h2 : q * S = 2 ^ (ν1 + ρ / 2) := by simp only [q, S, ← pow_add]
      have h3 : B / 2 = 2 ^ (ν - 2) := by
        simp only [B]
        rw [show ν - 1 = (ν - 2) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
      rw [h3]; exact h1.trans (by rw [h2]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
    have hNb_ge : q ≤ B - q * s := by
      have h1 : q ≤ B / 2 := by
        have h3 : B / 2 = 2 ^ (ν - 2) := by
          simp only [B]
          rw [show ν - 1 = (ν - 2) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
        rw [h3]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    -- Define the off-diagonal weight per `(b, a0)`
    let G1 : ℕ → ℕ → ℂ := fun a0 => conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * ((a0 : ℕ) + (d * r : ℕ))))
    let G0 : ℕ → ℕ → ℂ := fun a0 => conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * (a0 : ℕ)))
    let odTerm : ℕ → ℕ → ℕ → ℕ → ℝ := fun b a0 h1 h0 =>
      if h0 = (N0 - h1) % N0 ∨ Ktil N0 J h1 = 0 ∨ Ktil N0 J h0 = 0 then 0
      else ‖coef N0 (G1 a0) h1 * coef N0 (G0 a0) h0‖ *
        (if (q : ℤ) ∣ (symRep N0 h1 + symRep N0 h0) * (b : ℤ) then (M1 : ℝ)
         else min (M1 : ℝ) (1 / (2 * dn ((((symRep N0 h1 + symRep N0 h0) * (b : ℤ) : ℤ) : ℝ) / q))))
    -- Pointwise bound for each `b ∈ Ioc B (2 * B - q * s)`
    have hpt_b : ∀ b ∈ Ioc B (2 * B - q * s),
        ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
            conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ)))) (a * b + b * d * r) *
            conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ))) (a * b)‖ ≤
          (M1 : ℝ) * ∑ a0 ∈ range Q0,
              (‖DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r)‖ +
                40 * (2 : ℝ) ^ (-(ρ : ℝ))) +
          ∑ a0 ∈ range Q0, ∑ h1 ∈ range N0, ∑ h0 ∈ range N0, odTerm b a0 h1 h0 := by
      intro b _
      rw [← hA_eq]
      obtain ⟨mHi, hmHi, hdecomp⟩ := sum_filter_mod_decomp Q0 M1 (d * r) (b + q * s) x hQ0_pos hM1_pos
        (fun a => conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ)))) (a * b + b * d * r) *
          conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ))) (a * b))
      rw [hdecomp]
      refine (norm_sum_le _ _).trans ?_
      rw [mul_sum, ← sum_add_distrib]
      apply sum_le_sum; intro a0 ha0
      have ha0lt : a0 < Q0 := mem_range.1 ha0
      let m0 := M1 + (if a0 = 0 then 1 else 0)
      have hm_len : mHi a0 - m0 ≤ M1 := by have := hmHi a0; omega
      -- Simplify `(a0 + Q0 * m) % Q0 = a0` and expand both `G1, G0` via `conv_KJ_fourier`
      have hmod : ∀ m, (a0 + Q0 * m) % Q0 = a0 := fun m => by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha0lt]
      have hstep : ∑ m ∈ Ico m0 (mHi a0),
          conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * (((a0 + Q0 * m) % Q0 : ℕ) + (d * r : ℕ))))
            ((a0 + Q0 * m) * b + b * d * r) *
          conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * ((a0 + Q0 * m) % Q0 : ℕ))) ((a0 + Q0 * m) * b) =
          ∑ m ∈ Ico m0 (mHi a0), G1 a0 ((a0 + Q0 * m) * b + b * d * r) * G0 a0 ((a0 + Q0 * m) * b) := by
        apply sum_congr rfl; intro m _; dsimp only [G1, G0]; rw [hmod m]
      have hN0_1 : 1 ≤ N0 := Nat.one_le_two_pow
      have hG1f : ∀ y, G1 a0 y = ∑ h ∈ range N0, coef N0 (G1 a0) h * eC ((h : ℝ) * (y : ℝ) / N0) :=
        fun y => by dsimp only [G1]; rw [← conv_KJ_periodic]; exact fourier_inv N0 hN0_1 (G1 a0) y
      have hG0f : ∀ y, G0 a0 y = ∑ h ∈ range N0, coef N0 (G0 a0) h * eC ((h : ℝ) * (y : ℝ) / N0) :=
        fun y => by dsimp only [G0]; rw [← conv_KJ_periodic]; exact fourier_inv N0 hN0_1 (G0 a0) y
      have hcomb := hstep.trans
        ((fourier_prod_mod_decomp N0 Q0 q a0 b (b * d * r) m0 (mHi a0) hN0_1 Nat.one_le_two_pow hQ0q
          (G1 a0) (G0 a0) hG1f hG0f).trans
        (fourier_diag_offdiag_split N0 Q0 q a0 b (b * d * r) m0 (mHi a0) hN0_1 Nat.one_le_two_pow hQ0q (G1 a0) (G0 a0)))
      refine (le_of_eq (congrArg (‖·‖) hcomb)).trans ?_
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · -- Diagonal norm bound via `unsmooth_diag_err`
        rw [norm_mul, Complex.norm_natCast]
        have hlenR : ((mHi a0 - m0 : ℕ) : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast hm_len
        have hdiag_le : ‖(1 / (N0 : ℂ)) * ∑ y ∈ range N0, G1 a0 ((y + b * d * r) % N0) * G0 a0 y‖ ≤
            ‖DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r)‖ +
              40 * (2 : ℝ) ^ (-(ρ : ℝ)) := by
          have herr := unsmooth_diag_err n ρ σ2 μ ν r s b a0 hρ hμν hνσ hμ38
          have htri := norm_sub_norm_le
            ((1 / (N0 : ℂ)) * ∑ y ∈ range N0, G1 a0 ((y + b * d * r) % N0) * G0 a0 y)
            (DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r))
          linarith
        calc ((mHi a0 - m0 : ℕ) : ℝ) * ‖(1 / (N0 : ℂ)) * ∑ y ∈ range N0, G1 a0 ((y + b * d * r) % N0) * G0 a0 y‖
            ≤ (M1 : ℝ) * ‖(1 / (N0 : ℂ)) * ∑ y ∈ range N0, G1 a0 ((y + b * d * r) % N0) * G0 a0 y‖ :=
              mul_le_mul_of_nonneg_right hlenR (norm_nonneg _)
          _ ≤ (M1 : ℝ) * (‖DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r)‖ +
                40 * (2 : ℝ) ^ (-(ρ : ℝ))) :=
              mul_le_mul_of_nonneg_left hdiag_le (by positivity)
      · -- Off-diagonal norm bound via `norm_geom_sum_Ico_le_card` + `norm_geom_sum_Ico_le_inv_dn`
        refine (norm_sum_le _ _).trans (sum_le_sum fun h1 hh1 => (norm_sum_le _ _).trans (sum_le_sum fun h0 hh0 => ?_))
        dsimp only [odTerm]
        by_cases hdiag : h0 = (N0 - h1) % N0
        · simp [hdiag]
        · by_cases hK1 : Ktil N0 J h1 = 0
          · have hc1 : coef N0 (G1 a0) h1 = 0 := by
              rw [coef_conv_KJ N0 J (by omega), hK1, mul_zero]
            simp [hdiag, hK1, hc1]
          · by_cases hK0 : Ktil N0 J h0 = 0
            · have hc0 : coef N0 (G0 a0) h0 = 0 := by
                rw [coef_conv_KJ N0 J (by omega), hK0, mul_zero]
              simp [hdiag, hK1, hK0, hc0]
            · simp only [hdiag, hK1, hK0, or_self, ↓reduceIte]
              rw [norm_mul, norm_mul, norm_eC, mul_one]
              apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
              set θ : ℝ := (((symRep N0 h1 + symRep N0 h0) * (b : ℤ) : ℤ) : ℝ) / q
              have hm_le : m0 ≤ mHi a0 := (hmHi a0).1
              have hcard : ‖∑ m ∈ Ico m0 (mHi a0), eC (θ * (m : ℝ))‖ ≤ (M1 : ℝ) := by
                have h1 := norm_geom_sum_Ico_nat_le_card m0 (mHi a0) hm_le θ
                have h2 : ((mHi a0 - m0 : ℕ) : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast hm_len
                exact h1.trans h2
              by_cases hdvd : (q : ℤ) ∣ (symRep N0 h1 + symRep N0 h0) * (b : ℤ)
              · simp only [hdvd, ↓reduceIte]; exact hcard
              · simp only [hdvd, ↓reduceIte]
                refine le_min hcard ?_
                have hdn_pos : 0 < dn θ := by
                  have hnonint : ∀ k : ℤ, θ ≠ (k : ℝ) := by
                    intro k heq
                    have hqne : (q : ℝ) ≠ 0 := by positivity
                    have hZ : (((symRep N0 h1 + symRep N0 h0) * (b : ℤ) : ℤ) : ℝ) = (k : ℝ) * (q : ℝ) := by
                      have := congrArg (· * (q : ℝ)) heq
                      simpa [θ, div_mul_cancel₀ _ hqne] using this
                    have hZ' : (symRep N0 h1 + symRep N0 h0) * (b : ℤ) = (q : ℤ) * k := by
                      have : (((symRep N0 h1 + symRep N0 h0) * (b : ℤ) : ℤ) : ℝ) = (((q : ℤ) * k : ℤ) : ℝ) := by
                        push_cast at hZ ⊢; linarith
                      exact_mod_cast this
                    exact hdvd ⟨k, hZ'⟩
                  have hge : 0 ≤ dn θ := by unfold dn; exact abs_nonneg _
                  rcases eq_or_lt_of_le hge with heq | hlt
                  · exfalso
                    have h0 : θ - (round θ : ℝ) = 0 := abs_eq_zero.1 heq.symm
                    exact hnonint (round θ) (by linarith)
                  · exact hlt
                exact norm_geom_sum_Ico_nat_le_inv_dn m0 (mHi a0) hm_le θ hdn_pos
    -- Sum `hpt_b` over `b ∈ Ioc B (2 * B - q * s)`
    calc ∑ b ∈ Ioc B (2 * B - q * s),
            ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
                conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ)))) (a * b + b * d * r) *
                conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ))) (a * b)‖
        ≤ ∑ b ∈ Ioc B (2 * B - q * s),
            ((M1 : ℝ) * ∑ a0 ∈ range Q0,
                (‖DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r)‖ +
                  40 * (2 : ℝ) ^ (-(ρ : ℝ))) +
            ∑ a0 ∈ range Q0, ∑ h1 ∈ range N0, ∑ h0 ∈ range N0, odTerm b a0 h1 h0) :=
          sum_le_sum hpt_b
      _ = (∑ b ∈ Ioc B (2 * B - q * s), (M1 : ℝ) * ∑ a0 ∈ range Q0,
              (‖DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r)‖ +
                40 * (2 : ℝ) ^ (-(ρ : ℝ)))) +
          ∑ b ∈ Ioc B (2 * B - q * s), ∑ a0 ∈ range Q0, ∑ h1 ∈ range N0, ∑ h0 ∈ range N0, odTerm b a0 h1 h0 :=
          sum_add_distrib
      _ ≤ (∑ b ∈ Ioc B (2 * B), (M1 : ℝ) * ∑ a0 ∈ range Q0,
              (‖DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r)‖ +
                40 * (2 : ℝ) ^ (-(ρ : ℝ)))) +
          (A : ℝ) * (B : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0 := by
          apply add_le_add
          · refine sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (Nat.sub_le _ _)) ?_
            intro b _ _; positivity
          · -- Bound the off-diagonal sum via `lemma_OD_first` + `lemma_OD_second` + `hFmax`
            rw [sum_comm]
            have hOD_a0 : ∀ a0 ∈ range Q0,
                ∑ b ∈ Ioc B (2 * B - q * s), ∑ h1 ∈ range N0, ∑ h0 ∈ range N0, odTerm b a0 h1 h0 ≤
                  (M1 : ℝ) * (B : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0 := by
              intro a0 _
              rw [sum_comm]
              -- For each `(h1, h0)`, swap `∑ b` inside and apply `lemma_OD_first`
              have hOD_h : ∀ h1 ∈ range N0, ∀ h0 ∈ range N0,
                  ∑ b ∈ Ioc B (2 * B - q * s), odTerm b a0 h1 h0 ≤
                    ‖coef N0 (G1 a0) h1 * coef N0 (G0 a0) h0‖ *
                      ((M1 : ℝ) * (B : ℝ) * (4 * (L : ℝ)) *
                        (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 3)) := by
                intro h1 hh1 h0 hh0
                by_cases hskip : h0 = (N0 - h1) % N0 ∨ Ktil N0 J h1 = 0 ∨ Ktil N0 J h0 = 0
                · simp only [odTerm, if_pos hskip, sum_const_zero]
                  positivity
                · push Not at hskip
                  obtain ⟨hdiag, hK1, hK0⟩ := hskip
                  simp only [odTerm, hdiag, hK1, hK0, or_self, ↓reduceIte, ← mul_sum]
                  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
                  set H : ℤ := symRep N0 h1 + symRep N0 h0
                  have hH_abs_le : |H| ≤ (4 * J : ℕ) := by
                    have h1' := symRep_abs_lt_twoJ N0 J h1 hN0_8 hJ1 h4J (mem_range.1 hh1) hK1
                    have h0' := symRep_abs_lt_twoJ N0 J h0 hN0_8 hJ1 h4J (mem_range.1 hh0) hK0
                    have htri := abs_add_le (symRep N0 h1) (symRep N0 h0)
                    push_cast; linarith
                  have hH2 : |H| < (2 : ℤ) ^ ν1 := by
                    have : ((4 * J : ℕ) : ℤ) < (2 : ℤ) ^ ν1 := by exact_mod_cast h4J_lt_q
                    linarith
                  have hH1 : 0 < |H| := by
                    by_contra hle
                    have hH0 : H = 0 := by
                      have : |H| = 0 := le_antisymm (not_lt.1 hle) (abs_nonneg H)
                      exact abs_eq_zero.1 this
                    -- If `symRep N0 h1 + symRep N0 h0 = 0`, then `h0 = (N0 - h1) % N0`, contradicting `hdiag`
                    have h1lt : h1 < N0 := mem_range.1 hh1
                    have h0lt : h0 < N0 := mem_range.1 hh0
                    have hdvdN : (N0 : ℤ) ∣ ((h1 : ℤ) + (h0 : ℤ)) := by
                      have ha : (N0 : ℤ) ∣ ((h1 : ℤ) - symRep N0 h1) := by
                        unfold symRep; split_ifs <;> [exact ⟨0, by ring⟩; exact ⟨1, by ring⟩]
                      have hb : (N0 : ℤ) ∣ ((h0 : ℤ) - symRep N0 h0) := by
                        unfold symRep; split_ifs <;> [exact ⟨0, by ring⟩; exact ⟨1, by ring⟩]
                      have hs := dvd_add ha hb
                      have : ((h1 : ℤ) - symRep N0 h1) + ((h0 : ℤ) - symRep N0 h0) = (h1 : ℤ) + (h0 : ℤ) := by
                        dsimp only [H] at hH0; linarith
                      rwa [this] at hs
                    have hsum_eq : h1 + h0 = 0 ∨ h1 + h0 = N0 := by
                      obtain ⟨k, hk⟩ := hdvdN
                      have hN0pos : (0 : ℤ) < (N0 : ℤ) := by omega
                      have hk0 : 0 ≤ k := by nlinarith
                      have hk1 : k ≤ 1 := by nlinarith
                      have : k = 0 ∨ k = 1 := by omega
                      rcases this with rfl | rfl <;> omega
                    rcases hsum_eq with h00 | hNN
                    · apply hdiag
                      have : h1 = 0 ∧ h0 = 0 := by omega
                      rcases this with ⟨rfl, rfl⟩; simp
                    · apply hdiag
                      have : h1 ≠ 0 := by omega
                      rw [Nat.mod_eq_of_lt (by omega)]; omega
                  -- Reindex `b ∈ Ioc B (2 * B - q * s)` as `bz ∈ Ico ((B + 1 : ℕ) : ℤ) (((B + 1 : ℕ) : ℤ) + (B - q * s))`
                  have hreidx : ∑ b ∈ Ioc B (2 * B - q * s),
                        (if (q : ℤ) ∣ H * (b : ℤ) then (M1 : ℝ)
                         else min (M1 : ℝ) (1 / (2 * dn (((H * (b : ℤ) : ℤ) : ℝ) / q)))) =
                      ∑ bz ∈ Ico ((B + 1 : ℕ) : ℤ) (((B + 1 : ℕ) : ℤ) + ((B - q * s : ℕ) : ℤ)),
                        (if ((2 : ℤ) ^ ν1) ∣ H * bz then (M1 : ℝ)
                         else min (M1 : ℝ) (1 / (2 * dn ((H * bz : ℝ) / 2 ^ ν1)))) := by
                    refine Finset.sum_bij (fun b _ => (b : ℤ)) ?_ ?_ ?_ ?_
                    · intro b hb; simp only [mem_Ioc] at hb; simp only [mem_Ico]; omega
                    · intro b1 _ b2 _ heq; exact_mod_cast heq
                    · intro bz hbz; simp only [mem_Ico] at hbz
                      refine ⟨bz.toNat, ?_, Int.toNat_of_nonneg (by omega)⟩
                      simp only [mem_Ioc]; omega
                    · intro b _
                      have hqZ : (q : ℤ) = (2 : ℤ) ^ ν1 := by simp [q]
                      have hqR : (q : ℝ) = (2 : ℝ) ^ ν1 := by simp [q]
                      simp only [hqZ, hqR, Int.cast_mul, Int.cast_natCast]
                  rw [hreidx]
                  have hOD1 := lemma_OD_first ν1 H hH1 hH2 ((B + 1 : ℕ) : ℤ) (B - q * s) hNb_ge (M1 : ℝ) (by positivity)
                  refine hOD1.trans ?_
                  have hB_le : ((B - q * s : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.sub_le B (q * s)
                  have hv_le : (2 : ℝ) ^ (H.natAbs.factorization 2) ≤ (4 * J : ℝ) := by
                    have hne : H.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (by intro h; rw [h] at hH1; norm_num at hH1)
                    have h1 : 2 ^ (H.natAbs.factorization 2) ≤ H.natAbs := Nat.ordProj_le 2 hne
                    have h2 : H.natAbs ≤ 4 * J := by
                      have : (H.natAbs : ℤ) = |H| := Int.natCast_natAbs H
                      omega
                    exact_mod_cast h1.trans h2
                  -- Bound `4 * J / 2^ν1 ≤ 2^(-(L - σ2 - ρ) + j + 7ρ + 3)`
                  have hJ_bound : (4 * J : ℝ) / (2 : ℝ) ^ ν1 ≤ (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 3) := by
                    have h4JR : (4 * J : ℝ) = (2 : ℝ) ^ (μ2 - ν1 + 2 * ρ + 1) := by
                      have : 4 * J = 2 ^ (μ2 - ν1 + 2 * ρ + 1) := by
                        simp only [J, Q0]
                        rw [show 4 = 2 ^ 2 by norm_num, mul_comm (2 ^ 2), mul_assoc, ← pow_add, ← pow_add]
                        congr 1; omega
                      exact_mod_cast this
                    rw [h4JR, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub (by norm_num)]
                    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                    have h2ν : L - j ≤ 2 * ν := by omega
                    have h2νR : (L : ℝ) - (j : ℝ) ≤ 2 * (ν : ℝ) := by
                      have hLj : j ≤ L := Nat.sub_le L (μ + ν)
                      have : ((L - j : ℕ) : ℝ) ≤ (2 * ν : ℕ) := by exact_mod_cast h2ν
                      rw [Nat.cast_sub hLj] at this; push_cast at this; linarith
                    have hμ2ν1 : ((μ2 - ν1 + 2 * ρ + 1 : ℕ) : ℝ) = (σ2 : ℝ) - (ν : ℝ) + 6 * (ρ : ℝ) + 3 := by
                      have : μ2 - ν1 + 2 * ρ + 1 = σ2 + 6 * ρ + 3 - ν := by omega
                      rw [this, Nat.cast_sub (by omega)]; push_cast; ring
                    have hν1R : (ν1 : ℝ) = (ν : ℝ) - 2 * (ρ : ℝ) := by
                      rw [Nat.cast_sub (by omega)]; push_cast; ring
                    rw [hμ2ν1, hν1R]; linarith
                  -- Bound `ν1 / M1 ≤ L * 2^(-(L - σ2 - ρ) + j + 7ρ + 2)`
                  have hν1_bound : (ν1 : ℝ) ≤ (M1 : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 2) := by
                    have hν1L : (ν1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : ν1 ≤ L)
                    have hM1_ge : (2 : ℝ) ^ ((L : ℝ) - (j : ℝ) - (σ2 : ℝ) - 4 * (ρ : ℝ) - 3) ≤ (M1 : ℝ) := by
                      have h1 : (M1 : ℝ) = (2 : ℝ) ^ ((μ - 1 - (μ2 - ν1) : ℕ) : ℝ) := by
                        simp only [M1, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
                      rw [h1]
                      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                      have hLj : j ≤ L := Nat.sub_le L (μ + ν)
                      have hμνj : L - j ≤ μ + ν := by omega
                      have hμνjR : (L : ℝ) - (j : ℝ) ≤ (μ : ℝ) + (ν : ℝ) := by
                        have : ((L - j : ℕ) : ℝ) ≤ (μ + ν : ℕ) := by exact_mod_cast hμνj
                        rw [Nat.cast_sub hLj] at this; push_cast at this; linarith
                      have hexp : ((μ - 1 - (μ2 - ν1) : ℕ) : ℝ) = (μ : ℝ) + (ν : ℝ) - (σ2 : ℝ) - 4 * (ρ : ℝ) - 3 := by
                        have : μ - 1 - (μ2 - ν1) = μ + ν - (σ2 + 4 * ρ + 3) := by omega
                        rw [this, Nat.cast_sub (by omega)]; push_cast; ring
                      rw [hexp]; linarith
                    have hprod : 1 ≤ (M1 : ℝ) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 2) := by
                      calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by norm_num
                        _ ≤ (2 : ℝ) ^ (((L : ℝ) - (j : ℝ) - (σ2 : ℝ) - 4 * (ρ : ℝ) - 3) +
                              (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 2)) := by
                            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                            have hρR : (24 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
                            linarith
                        _ = (2 : ℝ) ^ ((L : ℝ) - (j : ℝ) - (σ2 : ℝ) - 4 * (ρ : ℝ) - 3) *
                              (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 2) :=
                            Real.rpow_add (by norm_num) _ _
                        _ ≤ (M1 : ℝ) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 2) :=
                            mul_le_mul_of_nonneg_right hM1_ge (by positivity)
                    calc (ν1 : ℝ) ≤ (L : ℝ) := hν1L
                      _ = (L : ℝ) * 1 := (mul_one _).symm
                      _ ≤ (L : ℝ) * ((M1 : ℝ) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 2)) :=
                          mul_le_mul_of_nonneg_left hprod (by positivity)
                      _ = _ := by ring
                  have hinner : (M1 : ℝ) * (2 : ℝ) ^ (H.natAbs.factorization 2) / 2 ^ ν1 + (ν1 : ℝ) ≤
                      (M1 : ℝ) * (2 * (L : ℝ)) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 3) := by
                    have h1 : (M1 : ℝ) * (2 : ℝ) ^ (H.natAbs.factorization 2) / 2 ^ ν1 ≤
                        (M1 : ℝ) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 3) := by
                      rw [mul_div_assoc]
                      exact mul_le_mul_of_nonneg_left
                        ((div_le_div_of_nonneg_right hv_le (by positivity)).trans hJ_bound) (by positivity)
                    have h23 : (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 2) ≤
                        (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 3) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
                    have hν1' : (ν1 : ℝ) ≤ (M1 : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 3) :=
                      hν1_bound.trans (mul_le_mul_of_nonneg_left h23 (by positivity))
                    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
                    have hM1p : 0 ≤ (M1 : ℝ) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 3) := by positivity
                    nlinarith
                  calc 2 * ((B - q * s : ℕ) : ℝ) * ((M1 : ℝ) * (2 : ℝ) ^ (H.natAbs.factorization 2) / 2 ^ ν1 + (ν1 : ℝ))
                      ≤ 2 * (B : ℝ) * ((M1 : ℝ) * (2 * (L : ℝ)) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 3)) :=
                        mul_le_mul (mul_le_mul_of_nonneg_left hB_le (by norm_num)) hinner (by positivity) (by positivity)
                    _ = (M1 : ℝ) * (B : ℝ) * (4 * (L : ℝ)) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 3) := by ring
              -- Sum `hOD_h` over `h1, h0 ∈ range N0` and apply `lemma_OD_second` + `hFmax`
              calc ∑ h1 ∈ range N0, ∑ b ∈ Ioc B (2 * B - q * s), ∑ h0 ∈ range N0, odTerm b a0 h1 h0
                  = ∑ h1 ∈ range N0, ∑ h0 ∈ range N0, ∑ b ∈ Ioc B (2 * B - q * s), odTerm b a0 h1 h0 := by
                    apply sum_congr rfl; intro h1 _; rw [sum_comm]
                _ ≤ ∑ h1 ∈ range N0, ∑ h0 ∈ range N0,
                      ‖coef N0 (G1 a0) h1 * coef N0 (G0 a0) h0‖ *
                        ((M1 : ℝ) * (B : ℝ) * (4 * (L : ℝ)) *
                          (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 3)) :=
                    sum_le_sum fun h1 hh1 => sum_le_sum fun h0 hh0 => hOD_h h1 hh1 h0 hh0
                _ = (∑ h1 ∈ range N0, ∑ h0 ∈ range N0, ‖coef N0 (G1 a0) h1 * coef N0 (G0 a0) h0‖) *
                      ((M1 : ℝ) * (B : ℝ) * (4 * (L : ℝ)) *
                        (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 3)) := by
                    simp_rw [← sum_mul]
                _ ≤ (D8Analytic5.W N0 (Fw n ν1 μ2 ((s : ℤ) * ((a0 : ℕ) + (d * r : ℕ)))) *
                      D8Analytic5.W N0 (Fw n ν1 μ2 ((s : ℤ) * (a0 : ℕ)))) *
                      ((M1 : ℝ) * (B : ℝ) * (4 * (L : ℝ)) *
                        (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 3)) := by
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    have h2 := lemma_OD_second N0 J hN0_8 hJ1 h4J
                      (Fw n ν1 μ2 ((s : ℤ) * (a0 : ℕ))) (Fw n ν1 μ2 ((s : ℤ) * ((a0 : ℕ) + (d * r : ℕ))))
                    calc ∑ h1 ∈ range N0, ∑ h0 ∈ range N0, ‖coef N0 (G1 a0) h1 * coef N0 (G0 a0) h0‖
                        = ∑ h0 ∈ range N0, ∑ h1 ∈ range N0, ‖coef N0 (G0 a0) h0 * coef N0 (G1 a0) h1‖ := by
                          rw [sum_comm]; apply sum_congr rfl; intro h0 _; apply sum_congr rfl; intro h1 _; rw [mul_comm]
                      _ ≤ D8Analytic5.W N0 (Fw n ν1 μ2 ((s : ℤ) * (a0 : ℕ))) *
                            D8Analytic5.W N0 (Fw n ν1 μ2 ((s : ℤ) * ((a0 : ℕ) + (d * r : ℕ)))) := h2
                      _ = _ := mul_comm _ _
                _ ≤ (2 : ℝ) ^ ((j : ℝ) / 2 + 1) * Fmax ^ 2 *
                      ((M1 : ℝ) * (B : ℝ) * (4 * (L : ℝ)) *
                        (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 3)) := by
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    have hW1 := hFmax ((s : ℤ) * ((a0 : ℕ) + (d * r : ℕ)))
                    have hW0 := hFmax ((s : ℤ) * (a0 : ℕ))
                    have hW0_nn : 0 ≤ D8Analytic5.W N0 (Fw n ν1 μ2 ((s : ℤ) * (a0 : ℕ))) := by
                      unfold D8Analytic5.W; exact sum_nonneg (fun _ _ => norm_nonneg _)
                    have hW1_nn : 0 ≤ D8Analytic5.W N0 (Fw n ν1 μ2 ((s : ℤ) * ((a0 : ℕ) + (d * r : ℕ)))) := by
                      unfold D8Analytic5.W; exact sum_nonneg (fun _ _ => norm_nonneg _)
                    have hmul := mul_le_mul hW1 hW0 hW0_nn (by positivity)
                    refine hmul.trans ?_
                    set e : ℤ := max 0 ((cL2 L : ℤ) - 2 * ρ - (ν - 2 * ρ : ℕ))
                    have he_le : (e : ℝ) ≤ (j : ℝ) / 2 + 1 := by
                      have hLj : j ≤ L := Nat.sub_le L (μ + ν)
                      have h2ν : L - j ≤ 2 * ν := by omega
                      have h2νR : (L : ℝ) - (j : ℝ) ≤ 2 * (ν : ℝ) := by
                        have : ((L - j : ℕ) : ℝ) ≤ (2 * ν : ℕ) := by exact_mod_cast h2ν
                        rw [Nat.cast_sub hLj] at this; push_cast at this; linarith
                      have hcL2 : (cL2 L : ℝ) ≤ (L : ℝ) / 2 + 1 := by
                        unfold cL2
                        exact (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (L : ℝ) / 2)).le
                      have hν1R : ((ν - 2 * ρ : ℕ) : ℝ) = (ν : ℝ) - 2 * (ρ : ℝ) := by
                        rw [Nat.cast_sub (by omega)]; push_cast; ring
                      have he_eq : (e : ℝ) = max (0 : ℝ) ((cL2 L : ℝ) - 2 * (ρ : ℝ) - ((ν - 2 * ρ : ℕ) : ℝ)) := by
                        dsimp only [e]; push_cast; rfl
                      rw [he_eq, hν1R]
                      exact max_le (by positivity) (by linarith)
                    calc ((2 : ℝ) ^ ((e : ℝ) / 2) * Fmax) * ((2 : ℝ) ^ ((e : ℝ) / 2) * Fmax)
                        = ((2 : ℝ) ^ ((e : ℝ) / 2) * (2 : ℝ) ^ ((e : ℝ) / 2)) * Fmax ^ 2 := by ring
                      _ = (2 : ℝ) ^ ((e : ℝ) / 2 + (e : ℝ) / 2) * Fmax ^ 2 := by rw [← Real.rpow_add (by norm_num)]
                      _ = (2 : ℝ) ^ (e : ℝ) * Fmax ^ 2 := by congr 2; ring
                      _ ≤ (2 : ℝ) ^ ((j : ℝ) / 2 + 1) * Fmax ^ 2 :=
                          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) he_le) (sq_nonneg _)
                _ ≤ (M1 : ℝ) * (B : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0 := by
                    dsimp only [Off0]
                    have hpow : (2 : ℝ) ^ ((j : ℝ) / 2 + 1) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 3) ≤
                        (2 : ℝ) ^ ((3 : ℝ) * j / 2) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + 7 * ρ + 6) := by
                      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
                      apply Real.rpow_le_rpow_of_exponent_le (by norm_num); linarith
                    have hfac : 0 ≤ (M1 : ℝ) * (B : ℝ) * Fmax ^ 2 * (4 * (L : ℝ)) := by positivity
                    calc (2 : ℝ) ^ ((j : ℝ) / 2 + 1) * Fmax ^ 2 *
                            ((M1 : ℝ) * (B : ℝ) * (4 * (L : ℝ)) *
                              (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 3))
                        = ((M1 : ℝ) * (B : ℝ) * Fmax ^ 2 * (4 * (L : ℝ))) *
                            ((2 : ℝ) ^ ((j : ℝ) / 2 + 1) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + (j : ℝ) + 7 * ρ + 3)) := by ring
                      _ ≤ ((M1 : ℝ) * (B : ℝ) * Fmax ^ 2 * (4 * (L : ℝ))) *
                            ((2 : ℝ) ^ ((3 : ℝ) * j / 2) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + 7 * ρ + 6)) :=
                          mul_le_mul_of_nonneg_left hpow hfac
                      _ = _ := by ring
            calc ∑ a0 ∈ range Q0, ∑ b ∈ Ioc B (2 * B - q * s), ∑ h1 ∈ range N0, ∑ h0 ∈ range N0, odTerm b a0 h1 h0
                ≤ ∑ a0 ∈ range Q0, ((M1 : ℝ) * (B : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0) := sum_le_sum hOD_a0
              _ = (Q0 : ℝ) * ((M1 : ℝ) * (B : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0) := by
                  rw [sum_const, card_range, nsmul_eq_mul]
              _ = (A : ℝ) * (B : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0 := by
                  have hAR : (Q0 : ℝ) * (M1 : ℝ) = (A : ℝ) := by exact_mod_cast hA_eq
                  rw [← hAR]; ring
  -- Now sum `hsplit_rs` over `r ∈ Ico 1 R` and `s ∈ Ico 1 S`, and apply `sum_EII_half_le` to the diagonal!
  obtain ⟨o, ho, hGexp⟩ := exp_decay_of_Gcount n L σ2 ρ M hM
  have hcardR : ((Ico 1 R).card : ℝ) ≤ (R : ℝ) := by
    rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le R 1
  have hcardS : ((Ico 1 S).card : ℝ) ≤ (S : ℝ) := by
    rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le S 1
  have hcardB : ((Ioc B (2 * B)).card : ℝ) = (B : ℝ) := by
    rw [Nat.card_Ioc]; exact_mod_cast (show 2 * B - B = B by omega)
  calc ∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S, ∑ b ∈ Ioc B (2 * B - q * s),
          ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
              conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ)))) (a * b + b * d * r) *
              conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ))) (a * b)‖
      ≤ ∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S,
          ((∑ b ∈ Ioc B (2 * B), (M1 : ℝ) * ∑ a0 ∈ range Q0,
              (‖DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r)‖ +
                40 * (2 : ℝ) ^ (-(ρ : ℝ)))) +
            (A : ℝ) * (B : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0) :=
        sum_le_sum fun r hr => sum_le_sum fun s hs => hsplit_rs r hr s hs
    _ = (∑ s ∈ Ico 1 S, ∑ b ∈ Ioc B (2 * B), (M1 : ℝ) *
            ∑ r ∈ Ico 1 R, ∑ a0 ∈ range Q0,
              (‖DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r)‖ +
                40 * (2 : ℝ) ^ (-(ρ : ℝ)))) +
        ∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S, (A : ℝ) * (B : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0 := by
        have h1 : ∀ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S,
            ((∑ b ∈ Ioc B (2 * B), (M1 : ℝ) * ∑ a0 ∈ range Q0,
                (‖DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r)‖ +
                  40 * (2 : ℝ) ^ (-(ρ : ℝ)))) +
              (A : ℝ) * (B : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0) =
            (∑ s ∈ Ico 1 S, ∑ b ∈ Ioc B (2 * B), (M1 : ℝ) * ∑ a0 ∈ range Q0,
                (‖DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r)‖ +
                  40 * (2 : ℝ) ^ (-(ρ : ℝ)))) +
            ∑ s ∈ Ico 1 S, (A : ℝ) * (B : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0 := fun r _ => sum_add_distrib
        rw [sum_congr rfl h1, sum_add_distrib]
        congr 1
        rw [sum_comm]
        apply sum_congr rfl; intro s _
        rw [sum_comm]
        apply sum_congr rfl; intro b _
        rw [← mul_sum]
    _ ≤ (R : ℝ) * (S : ℝ) * (A : ℝ) * (B : ℝ) *
          (4 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) + 40 * (2 : ℝ) ^ (-(ρ : ℝ))) +
        (R : ℝ) * (S : ℝ) * (A : ℝ) * (B : ℝ) * ((2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0) := by
        apply add_le_add
        · -- Diagonal sum via `sum_EII_half_le`
          have hsb : ∀ s ∈ Ico 1 S, ∀ b ∈ Ioc B (2 * B),
              (M1 : ℝ) * ∑ r ∈ Ico 1 R, ∑ a0 ∈ range Q0,
                (‖DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r)‖ +
                  40 * (2 : ℝ) ^ (-(ρ : ℝ))) ≤
                (R : ℝ) * (A : ℝ) * (4 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) + 40 * (2 : ℝ) ^ (-(ρ : ℝ))) := by
            intro s hs b hb
            simp only [mem_Ico] at hs
            simp only [mem_Ioc] at hb
            have hb1 : 2 ^ ν < 2 * b := by
              have : 2 * B = 2 ^ ν := by simp only [B]; rw [← pow_succ', show ν - 1 + 1 = ν by omega]
              omega
            have hb2 : b ≤ 2 ^ ν := by
              have : 2 * B = 2 ^ ν := by simp only [B]; rw [← pow_succ', show ν - 1 + 1 = ν by omega]
              omega
            have hEII := sum_EII_half_le μ2 n σ2 ρ ν o b s (μ2 - ν1)
              (by omega) ho hνσ (by omega) (by omega) hb1 hb2 hs.1 hs.2 (by omega)
            have hEII' : ∑ r ∈ Ico 1 R, ∑ a0 ∈ range Q0,
                ‖DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r)‖ ≤
                4 * (R : ℝ) * (Q0 : ℝ) * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) := by
              calc ∑ r ∈ Ico 1 R, ∑ a0 ∈ range Q0,
                    ‖DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r)‖
                  ≤ 2 * 2 ^ ρ * 2 ^ (μ2 - ν1) * (1 - (2 : ℝ)⁻¹ ^ 23) ^ Gcount n σ2 ρ o := hEII
                _ = (R : ℝ) * (Q0 : ℝ) * (2 * (1 - (2 : ℝ)⁻¹ ^ 23) ^ Gcount n σ2 ρ o) := by
                    simp only [R, Q0]; push_cast; ring
                _ ≤ (R : ℝ) * (Q0 : ℝ) * (4 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ)))) :=
                    mul_le_mul_of_nonneg_left hGexp (by positivity)
                _ = _ := by ring
            have herr_sum : ∑ r ∈ Ico 1 R, ∑ a0 ∈ range Q0, (40 * (2 : ℝ) ^ (-(ρ : ℝ))) ≤
                (R : ℝ) * (Q0 : ℝ) * (40 * (2 : ℝ) ^ (-(ρ : ℝ))) := by
              rw [sum_const, nsmul_eq_mul]
              simp_rw [sum_const, card_range, nsmul_eq_mul]
              calc ((Ico 1 R).card : ℝ) * ((Q0 : ℝ) * (40 * (2 : ℝ) ^ (-(ρ : ℝ))))
                  ≤ (R : ℝ) * ((Q0 : ℝ) * (40 * (2 : ℝ) ^ (-(ρ : ℝ)))) :=
                    mul_le_mul_of_nonneg_right hcardR (by positivity)
                _ = _ := by ring
            have hAR : (Q0 : ℝ) * (M1 : ℝ) = (A : ℝ) := by exact_mod_cast hA_eq
            calc (M1 : ℝ) * ∑ r ∈ Ico 1 R, ∑ a0 ∈ range Q0,
                    (‖DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r)‖ +
                      40 * (2 : ℝ) ^ (-(ρ : ℝ)))
                = (M1 : ℝ) * ((∑ r ∈ Ico 1 R, ∑ a0 ∈ range Q0,
                    ‖DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r)‖) +
                    ∑ r ∈ Ico 1 R, ∑ a0 ∈ range Q0, (40 * (2 : ℝ) ^ (-(ρ : ℝ)))) := by
                  simp_rw [sum_add_distrib]
              _ ≤ (M1 : ℝ) * (4 * (R : ℝ) * (Q0 : ℝ) * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) +
                    (R : ℝ) * (Q0 : ℝ) * (40 * (2 : ℝ) ^ (-(ρ : ℝ)))) :=
                  mul_le_mul_of_nonneg_left (add_le_add hEII' herr_sum) (by positivity)
              _ = (R : ℝ) * ((Q0 : ℝ) * (M1 : ℝ)) *
                    (4 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) + 40 * (2 : ℝ) ^ (-(ρ : ℝ))) := by ring
              _ = _ := by rw [hAR]
          calc ∑ s ∈ Ico 1 S, ∑ b ∈ Ioc B (2 * B), (M1 : ℝ) *
                  ∑ r ∈ Ico 1 R, ∑ a0 ∈ range Q0,
                    (‖DII (1 / 2) μ2 n (b * d * r) (2 ^ ν1 * s * a0) (2 ^ ν1 * s * d * r)‖ +
                      40 * (2 : ℝ) ^ (-(ρ : ℝ)))
              ≤ ∑ s ∈ Ico 1 S, ∑ b ∈ Ioc B (2 * B),
                  ((R : ℝ) * (A : ℝ) * (4 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) + 40 * (2 : ℝ) ^ (-(ρ : ℝ)))) :=
                sum_le_sum fun s hs => sum_le_sum fun b hb => hsb s hs b hb
            _ = ((Ico 1 S).card : ℝ) * ((Ioc B (2 * B)).card : ℝ) *
                  ((R : ℝ) * (A : ℝ) * (4 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) + 40 * (2 : ℝ) ^ (-(ρ : ℝ)))) := by
                simp_rw [sum_const, nsmul_eq_mul]; ring
            _ ≤ (S : ℝ) * (B : ℝ) *
                  ((R : ℝ) * (A : ℝ) * (4 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) + 40 * (2 : ℝ) ^ (-(ρ : ℝ)))) := by
                rw [hcardB]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcardS (by positivity)) (by positivity)
            _ = _ := by ring
        · -- Off-diagonal constant sum over `r, s`
          simp_rw [sum_const, nsmul_eq_mul]
          calc ((Ico 1 R).card : ℝ) * (((Ico 1 S).card : ℝ) *
                  ((A : ℝ) * (B : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0))
              ≤ (R : ℝ) * ((S : ℝ) * ((A : ℝ) * (B : ℝ) * (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0)) :=
                mul_le_mul hcardR (mul_le_mul_of_nonneg_right hcardS (by positivity)) (by positivity) (by positivity)
            _ = _ := by ring
    _ = _ := by ring

/-! ## Part 3: Step 6 (Assembly of Lemma `pviv-lem:typeII`) -/

set_option maxHeartbeats 600000 in
/-- Full **Lemma `pviv-lem:typeII`** (swapped Type II bilinear bound) in D8, conditional only on
`D8RowB2e.Lemma17m`. Combines Steps 1–5 (`typeII_step1`–`typeII_step5`) and takes fourth roots. -/
theorem lemma_typeII (h17m : Lemma17m) (L n τ ρ σ2 M μ ν x : ℕ) (ϑ Fmax : ℝ)
    (α β : ℕ → ℂ)
    (hL : 200 ≤ L) (hρ : 24 ≤ ρ) (hτ : 4 ≤ τ) (h2τ : 2 * τ + 2 ≤ ρ)
    (hμν : μ ≤ ν) (hνσ : ν ≤ σ2) (hμ38 : 38 * ρ ≤ μ)
    (hμν_lo : L - τ - 2 ≤ μ + ν) (hμν_hi : μ + ν ≤ L + 1)
    (hE' : σ2 + ρ + 40 * ρ ≤ L) (hM : M ≤ fT n L σ2 (σ2 + ρ))
    (hFmax0 : 0 ≤ Fmax)
    (hFmax : ∀ c : ℤ, wien (σ2 + 2 * ρ + 2) (Fw n (ν - 2 * ρ) (σ2 + 2 * ρ + 2) c) ≤
      (2 : ℝ) ^ ((max 0 ((cL2 L : ℤ) - 2 * ρ - (ν - 2 * ρ : ℕ)) : ℤ) / (2 : ℝ)) * Fmax) :
    let A := 2 ^ (μ - 1)
    let B := 2 ^ (ν - 1)
    let j : ℕ := L - (μ + ν)
    let Off0 : ℝ := Fmax ^ 2 * (4 * (L : ℝ)) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + 7 * ρ + 6)
    let B2 := ∑ b ∈ Ioc B (2 * B), ‖β b‖ ^ 2
    let A2 := ∑ a ∈ Ioc A (2 * A), ‖α a‖ ^ 2
    let A4 := ∑ a ∈ Ioc A (2 * A), ‖α a‖ ^ 4
    ‖∑ a ∈ Ioc A (2 * A), α a *
        ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x),
          β b * ((-1 : ℂ) ^ Cb n L (a * b) * eC (ϑ * ((a * b : ℕ) : ℝ)))‖ ≤
      2 * ((A : ℝ) * (B : ℝ) * B2 * A2) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) +
      12 * ((A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4) ^ (1 / 4 : ℝ) *
        (Real.exp (-((2 : ℝ) ^ (-29 : ℤ) * (M : ℝ))) +
          (L : ℝ) ^ (3 / 8 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 8) +
          (2 : ℝ) ^ (3 * (j : ℝ) / 8) * Off0 ^ (1 / 4 : ℝ)) := by
  intro A B j Off0 B2 A2 A4
  set R := 2 ^ ρ
  set S := 2 ^ (ρ / 2)
  set d := 2 ^ (σ2 - ν)
  set ν1 := ν - 2 * ρ
  set q := 2 ^ ν1
  set μ2 := σ2 + 2 * ρ + 2
  set N0 := 2 ^ μ2
  set Q0 := 2 ^ (μ2 - ν1)
  set J := Q0 * 2 ^ (2 * ρ - 1)
  set f : ℕ → ℂ := fun u => (-1 : ℂ) ^ Cb n L u * eC (ϑ * (u : ℝ))
  have hf : ∀ u, ‖f u‖ ≤ 1 := fun u => by
    simp only [f, norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_eC, mul_one, le_refl]
  have hdR : d * R ≤ A := by
    simp only [d, R, A, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 := typeII_step1 A B R d x Nat.one_le_two_pow Nat.one_le_two_pow Nat.one_le_two_pow hdR α β f hf
  have h2 := typeII_step2 L n ρ σ2 μ ν x ϑ hL hρ (by omega) (by omega) hνσ (by omega) hμν_hi hE'
  have h3 := typeII_step3 L n ρ σ2 μ ν x ϑ hρ (by omega) (by omega) (by omega) hνσ
  have h5 := typeII_step5 L n τ ρ σ2 M μ ν x Fmax hL hρ hτ h2τ hμν hνσ hμ38 hμν_lo hμν_hi hE' hM hFmax0 hFmax
  -- Combine Steps 4 and 5
  have h45 : ∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S, ∑ b ∈ Ioc B (2 * B - q * s),
        ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
            Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ))) (a * b + b * d * r) *
            Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ)) (a * b)‖ ≤
      (R : ℝ) * (S : ℝ) * (A : ℝ) * (B : ℝ) *
        (4 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) +
          (80 * (L : ℝ) + 40) * (2 : ℝ) ^ (-(ρ : ℝ)) +
          (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0) := by
    have h4sum : ∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S, ∑ b ∈ Ioc B (2 * B - q * s),
          ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
              Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ))) (a * b + b * d * r) *
              Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ)) (a * b)‖ ≤
        (∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S, ∑ b ∈ Ioc B (2 * B - q * s),
          ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
              conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ)))) (a * b + b * d * r) *
              conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ))) (a * b)‖) +
        (R : ℝ) * (S : ℝ) * (80 * (A : ℝ) * (B : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) := by
      have hcardR : ((Ico 1 R).card : ℝ) ≤ (R : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le R 1
      have hcardS : ((Ico 1 S).card : ℝ) ≤ (S : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le S 1
      have hper : ∀ r ∈ Ico 1 R, ∀ s ∈ Ico 1 S,
          ∑ b ∈ Ioc B (2 * B - q * s),
            ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
                Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ))) (a * b + b * d * r) *
                Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ)) (a * b)‖ ≤
          (∑ b ∈ Ioc B (2 * B - q * s),
            ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
                conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ)))) (a * b + b * d * r) *
                conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ))) (a * b)‖) +
          80 * (A : ℝ) * (B : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
        intro r hr s hs
        have h4 := typeII_step4 h17m L n τ ρ σ2 μ ν x r s hL hρ hτ h2τ hμν hνσ hμ38 hμν_lo hμν_hi hE' hr hs
        have hle : ∑ b ∈ Ioc B (2 * B - q * s),
              (‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
                  Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ))) (a * b + b * d * r) *
                  Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ)) (a * b)‖ -
               ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
                  conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ)))) (a * b + b * d * r) *
                  conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ))) (a * b)‖) ≤
            80 * (A : ℝ) * (B : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) :=
          (sum_le_sum fun b _ => le_abs_self _).trans h4
        rw [sum_sub_distrib] at hle; linarith
      calc ∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S, ∑ b ∈ Ioc B (2 * B - q * s),
              ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
                  Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ))) (a * b + b * d * r) *
                  Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ)) (a * b)‖
          ≤ ∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S,
              ((∑ b ∈ Ioc B (2 * B - q * s),
                ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
                    conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ)))) (a * b + b * d * r) *
                    conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ))) (a * b)‖) +
              80 * (A : ℝ) * (B : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) :=
            sum_le_sum fun r hr => sum_le_sum fun s hs => hper r hr s hs
        _ = (∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S, ∑ b ∈ Ioc B (2 * B - q * s),
                ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
                    conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ)))) (a * b + b * d * r) *
                    conv_KJ N0 J (Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ))) (a * b)‖) +
            ((Ico 1 R).card : ℝ) * (((Ico 1 S).card : ℝ) * (80 * (A : ℝ) * (B : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)))) := by
            simp_rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        _ ≤ _ := add_le_add le_rfl (by
            have h1' : ((Ico 1 R).card : ℝ) * (((Ico 1 S).card : ℝ) * (80 * (A : ℝ) * (B : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)))) ≤
                (R : ℝ) * ((S : ℝ) * (80 * (A : ℝ) * (B : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)))) :=
              mul_le_mul hcardR (mul_le_mul_of_nonneg_right hcardS (by positivity)) (by positivity) (by positivity)
            linarith)
    linarith
  -- Combine Steps 2, 3, 4, 5 into a single bound on `Isum`
  set Isum := ∑ r ∈ Ico 1 R, ∑ a ∈ Ioc A (2 * A),
      ‖∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
        f (a * b + b * d * r) * conj (f (a * b))‖ ^ 2
  have hIsum : Isum ≤ (R : ℝ) * (A : ℝ) * (B : ℝ) ^ 2 *
      (16 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) +
        532 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) +
        4 * (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0) := by
    have h2' : Isum ≤ (∑ r ∈ Ico 1 R, ∑ a ∈ Ioc A (2 * A),
          ‖∑ b ∈ (Ioc B (2 * B)).filter (fun b => (a + d * r) * b ≤ x),
            eC (ϑ * ((b * d * r : ℕ) : ℝ)) * Vl n μ2 (a * b + b * d * r) * Vl n μ2 (a * b)‖ ^ 2) +
        48 * (R : ℝ) * (A : ℝ) * (B : ℝ) ^ 2 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
      linarith [(abs_le.1 h2).2]
    have hcardR : ((Ico 1 R).card : ℝ) ≤ (R : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le R 1
    set T_F : ℝ := ∑ r ∈ Ico 1 R, ∑ s ∈ Ico 1 S, ∑ b ∈ Ioc B (2 * B - q * s),
        ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
          Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ))) (a * b + b * d * r) *
          Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ)) (a * b)‖
    have h3' : (2 * (B : ℝ) / S) * ∑ r ∈ Ico 1 R, ((A : ℝ) * B +
          2 * ∑ s ∈ Ico 1 S, ∑ b ∈ Ioc B (2 * B - q * s),
            ‖∑ a ∈ (Ioc A (2 * A)).filter (fun a => (a + d * r) * (b + q * s) ≤ x),
              Fw n ν1 μ2 ((s : ℤ) * ((a % Q0 : ℕ) + (d * r : ℕ))) (a * b + b * d * r) *
              Fw n ν1 μ2 ((s : ℤ) * (a % Q0 : ℕ)) (a * b)‖) ≤
        2 * (R : ℝ) * (A : ℝ) * (B : ℝ) ^ 2 / (S : ℝ) +
        4 * (R : ℝ) * (A : ℝ) * (B : ℝ) ^ 2 *
          (4 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) +
            (80 * (L : ℝ) + 40) * (2 : ℝ) ^ (-(ρ : ℝ)) +
            (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      change (2 * (B : ℝ) / S) * (((Ico 1 R).card : ℝ) * ((A : ℝ) * B) + 2 * T_F) ≤ _
      have hSne : (S : ℝ) ≠ 0 := by positivity
      have h1' : (2 * (B : ℝ) / S) * (((Ico 1 R).card : ℝ) * ((A : ℝ) * B) + 2 * T_F) ≤
          (2 * (B : ℝ) / S) * ((R : ℝ) * ((A : ℝ) * B) +
            2 * ((R : ℝ) * (S : ℝ) * (A : ℝ) * (B : ℝ) *
              (4 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) +
                (80 * (L : ℝ) + 40) * (2 : ℝ) ^ (-(ρ : ℝ)) +
                (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hcardR (by positivity))
            (mul_le_mul_of_nonneg_left h45 (by norm_num))) (by positivity)
      have h2'' : (2 * (B : ℝ) / S) * ((R : ℝ) * ((A : ℝ) * B) +
            2 * ((R : ℝ) * (S : ℝ) * (A : ℝ) * (B : ℝ) *
              (4 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) +
                (80 * (L : ℝ) + 40) * (2 : ℝ) ^ (-(ρ : ℝ)) +
                (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0))) =
          2 * (R : ℝ) * (A : ℝ) * (B : ℝ) ^ 2 / (S : ℝ) +
          4 * (R : ℝ) * (A : ℝ) * (B : ℝ) ^ 2 *
            (4 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) +
              (80 * (L : ℝ) + 40) * (2 : ℝ) ^ (-(ρ : ℝ)) +
              (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0) := by field_simp; ring
      linarith
    -- Compare `1 / S ≤ 2 * 2^(-ρ/2)` and `(80*L + 40) * 2^(-ρ) ≤ 120 * L^(3/2) * 2^(-ρ/2)`
    have hinvS : 1 / (S : ℝ) ≤ 2 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
      have hS_ge : (2 : ℝ) ^ ((ρ : ℝ) / 2 - 1) ≤ (S : ℝ) := by
        have h1 : (S : ℝ) = (2 : ℝ) ^ ((ρ / 2 : ℕ) : ℝ) := by
          simp only [S, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
        rw [h1]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : ρ ≤ 2 * (ρ / 2) + 1 := by omega
        have : (ρ : ℝ) ≤ 2 * ((ρ / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      calc 1 / (S : ℝ) ≤ 1 / (2 : ℝ) ^ ((ρ : ℝ) / 2 - 1) :=
            one_div_le_one_div_of_le (by positivity) hS_ge
        _ = (2 : ℝ) ^ (-((ρ : ℝ) / 2 - 1)) := by rw [one_div, ← Real.rpow_neg (by norm_num)]
        _ = 2 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
            rw [show -((ρ : ℝ) / 2 - 1) = 1 + -(ρ : ℝ) / 2 by ring, Real.rpow_add (by norm_num), Real.rpow_one]
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have hL32 : (L : ℝ) ≤ (L : ℝ) ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (L : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h1L32 : (1 : ℝ) ≤ (L : ℝ) ^ (3 / 2 : ℝ) := hL1.trans hL32
    have h2ρ : (2 : ℝ) ^ (-(ρ : ℝ)) ≤ (2 : ℝ) ^ (-(ρ : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (0 : ℝ) ≤ (ρ : ℝ) := by positivity
        linarith)
    have hcomb : 48 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) + 2 / (S : ℝ) +
          4 * ((80 * (L : ℝ) + 40) * (2 : ℝ) ^ (-(ρ : ℝ))) ≤
        532 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
      have hterm1 : 2 / (S : ℝ) ≤ 4 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
        have h1 : 2 / (S : ℝ) ≤ 4 * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
          rw [show 2 / (S : ℝ) = 2 * (1 / (S : ℝ)) by ring]; linarith
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (-(ρ : ℝ) / 2) by positivity]
      have hterm2 : 4 * ((80 * (L : ℝ) + 40) * (2 : ℝ) ^ (-(ρ : ℝ))) ≤
          480 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
        have h1 : 80 * (L : ℝ) + 40 ≤ 120 * (L : ℝ) ^ (3 / 2 : ℝ) := by linarith
        have h2 := mul_le_mul h1 h2ρ (by positivity) (by positivity)
        linarith
      linarith
    have hRAB2 : 0 ≤ (R : ℝ) * (A : ℝ) * (B : ℝ) ^ 2 := by positivity
    have h23 : Isum ≤
        (2 * (R : ℝ) * (A : ℝ) * (B : ℝ) ^ 2 / (S : ℝ) +
          4 * (R : ℝ) * (A : ℝ) * (B : ℝ) ^ 2 *
            (4 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) +
              (80 * (L : ℝ) + 40) * (2 : ℝ) ^ (-(ρ : ℝ)) +
              (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0)) +
          48 * (R : ℝ) * (A : ℝ) * (B : ℝ) ^ 2 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) :=
      h2'.trans (add_le_add (h3.trans h3') le_rfl)
    calc Isum
        ≤ (2 * (R : ℝ) * (A : ℝ) * (B : ℝ) ^ 2 / (S : ℝ) +
            4 * (R : ℝ) * (A : ℝ) * (B : ℝ) ^ 2 *
              (4 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) +
                (80 * (L : ℝ) + 40) * (2 : ℝ) ^ (-(ρ : ℝ)) +
                (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0)) +
            48 * (R : ℝ) * (A : ℝ) * (B : ℝ) ^ 2 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := h23
      _ = (R : ℝ) * (A : ℝ) * (B : ℝ) ^ 2 *
            (16 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) +
              (48 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) + 2 / (S : ℝ) +
                4 * ((80 * (L : ℝ) + 40) * (2 : ℝ) ^ (-(ρ : ℝ)))) +
              4 * (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hRAB2
  -- Plug `hIsum` into `h1` and take fourth roots via `le_of_pow_le_pow_left₀`!
  set T0 : ℝ := 2 * ((A : ℝ) * (B : ℝ) * B2 * A2) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2)
  set K4 : ℝ := ((A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4) ^ (1 / 4 : ℝ)
  set E1 : ℝ := Real.exp (-((2 : ℝ) ^ (-29 : ℤ) * (M : ℝ)))
  set E2 : ℝ := (L : ℝ) ^ (3 / 8 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 8)
  set E3 : ℝ := (2 : ℝ) ^ (3 * (j : ℝ) / 8) * Off0 ^ (1 / 4 : ℝ)
  have hB2nn : 0 ≤ B2 := sum_nonneg fun _ _ => sq_nonneg _
  have hA2nn : 0 ≤ A2 := sum_nonneg fun _ _ => sq_nonneg _
  have hA4nn : 0 ≤ A4 := sum_nonneg fun _ _ => by positivity
  have hT0nn : 0 ≤ T0 := by positivity
  have hK4nn : 0 ≤ K4 := by positivity
  have hE1nn : 0 ≤ E1 := by positivity
  have hE2nn : 0 ≤ E2 := by positivity
  have hE3nn : 0 ≤ E3 := by positivity
  -- Compute `T0^4`, `K4^4`, `E1^4`, `E2^4`, `E3^4`
  have hT0_4 : T0 ^ 4 = 16 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 / (R : ℝ) ^ 2 * B2 ^ 2 * A2 ^ 2 := by
    have h1' : (((A : ℝ) * (B : ℝ) * B2 * A2) ^ (1 / 2 : ℝ)) ^ 4 = ((A : ℝ) * (B : ℝ) * B2 * A2) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have h2' : ((2 : ℝ) ^ (-(ρ : ℝ) / 2)) ^ 4 = 1 / (R : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have : -(ρ : ℝ) / 2 * (4 : ℕ) = -((2 * ρ : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div]
      congr 1; simp only [R]; push_cast; rw [← pow_mul, mul_comm]
    dsimp only [T0]
    rw [mul_pow, mul_pow, h1', h2']; ring
  have hK4_4 : K4 ^ 4 = (A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4 := by
    dsimp only [K4]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hE1_4 : E1 ^ 4 = Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) := by
    dsimp only [E1]; rw [← Real.exp_natCast_mul]; congr 1; norm_num; ring
  have hE2_4 : E2 ^ 4 = (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) := by
    dsimp only [E2]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  have hE3_4 : E3 ^ 4 = (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0 := by
    dsimp only [E3]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have h1' : (3 * (j : ℝ) / 8) * (4 : ℕ) = (3 : ℝ) * j / 2 := by push_cast; ring
    have h2' : (1 / 4 : ℝ) * (4 : ℕ) = 1 := by norm_num
    rw [h1', h2', Real.rpow_one]
  -- Apply `le_of_pow_le_pow_left₀`
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
  have hpow4_sum : T0 ^ 4 + (12 * K4 * E1) ^ 4 + (12 * K4 * E2) ^ 4 + (12 * K4 * E3) ^ 4 ≤
      (T0 + 12 * K4 * (E1 + E2 + E3)) ^ 4 := by
    have hsplit : T0 + 12 * K4 * (E1 + E2 + E3) = T0 + 12 * K4 * E1 + 12 * K4 * E2 + 12 * K4 * E3 := by ring
    rw [hsplit]
    have hpair : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 4 + y ^ 4 ≤ (x + y) ^ 4 := fun x y hx hy => by
      have : (x + y) ^ 4 - (x ^ 4 + y ^ 4) = 4 * x ^ 3 * y + 6 * x ^ 2 * y ^ 2 + 4 * x * y ^ 3 := by ring
      nlinarith [pow_nonneg hx 2, pow_nonneg hy 2, pow_nonneg hx 3, pow_nonneg hy 3]
    have ha := hpair T0 (12 * K4 * E1) hT0nn (by positivity)
    have hb := hpair (T0 + 12 * K4 * E1) (12 * K4 * E2) (by positivity) (by positivity)
    have hc := hpair (T0 + 12 * K4 * E1 + 12 * K4 * E2) (12 * K4 * E3) (by positivity) (by positivity)
    linarith
  refine h1.trans (le_trans ?_ hpow4_sum)
  have hRne : (R : ℝ) ≠ 0 := by positivity
  have hstep1' : 8 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 / (R : ℝ) ^ 2 * B2 ^ 2 * A2 ^ 2 +
        32 * (A : ℝ) ^ 2 / (R : ℝ) * B2 ^ 2 * A4 * Isum ≤
      8 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 / (R : ℝ) ^ 2 * B2 ^ 2 * A2 ^ 2 +
        32 * (A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4 *
          (16 * E1 ^ 4 + 532 * E2 ^ 4 + 4 * E3 ^ 4) := by
    apply add_le_add le_rfl
    calc 32 * (A : ℝ) ^ 2 / (R : ℝ) * B2 ^ 2 * A4 * Isum
        ≤ 32 * (A : ℝ) ^ 2 / (R : ℝ) * B2 ^ 2 * A4 *
            ((R : ℝ) * (A : ℝ) * (B : ℝ) ^ 2 *
              (16 * Real.exp (-((2 : ℝ) ^ (-27 : ℤ) * (M : ℝ))) +
                532 * (L : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) +
                4 * (2 : ℝ) ^ ((3 : ℝ) * j / 2) * Off0)) :=
          mul_le_mul_of_nonneg_left hIsum (by positivity)
      _ = 32 * (A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4 *
            (16 * E1 ^ 4 + 532 * E2 ^ 4 + 4 * E3 ^ 4) := by
          rw [hE1_4, hE2_4, hE3_4]; field_simp
  refine hstep1'.trans ?_
  have hE1p : (12 * K4 * E1) ^ 4 = 20736 * K4 ^ 4 * E1 ^ 4 := by ring
  have hE2p : (12 * K4 * E2) ^ 4 = 20736 * K4 ^ 4 * E2 ^ 4 := by ring
  have hE3p : (12 * K4 * E3) ^ 4 = 20736 * K4 ^ 4 * E3 ^ 4 := by ring
  rw [hT0_4, hE1p, hE2p, hE3p, hK4_4]
  have hX : 0 ≤ (A : ℝ) ^ 2 * (B : ℝ) ^ 2 / (R : ℝ) ^ 2 * B2 ^ 2 * A2 ^ 2 := by positivity
  have hY1 : 0 ≤ (A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4 * E1 ^ 4 := by positivity
  have hY2 : 0 ≤ (A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4 * E2 ^ 4 := by positivity
  have hY3 : 0 ≤ (A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4 * E3 ^ 4 := by positivity
  have hLHS : 8 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 / (R : ℝ) ^ 2 * B2 ^ 2 * A2 ^ 2 +
      32 * (A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4 * (16 * E1 ^ 4 + 532 * E2 ^ 4 + 4 * E3 ^ 4) =
      8 * ((A : ℝ) ^ 2 * (B : ℝ) ^ 2 / (R : ℝ) ^ 2 * B2 ^ 2 * A2 ^ 2) +
      512 * ((A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4 * E1 ^ 4) +
      17024 * ((A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4 * E2 ^ 4) +
      128 * ((A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4 * E3 ^ 4) := by ring
  have hRHS : 16 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 / (R : ℝ) ^ 2 * B2 ^ 2 * A2 ^ 2 +
      20736 * ((A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4) * E1 ^ 4 +
      20736 * ((A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4) * E2 ^ 4 +
      20736 * ((A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4) * E3 ^ 4 =
      16 * ((A : ℝ) ^ 2 * (B : ℝ) ^ 2 / (R : ℝ) ^ 2 * B2 ^ 2 * A2 ^ 2) +
      20736 * ((A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4 * E1 ^ 4) +
      20736 * ((A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4 * E2 ^ 4) +
      20736 * ((A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4 * E3 ^ 4) := by ring
  linarith

#print axioms parseval_shift
#print axioms diag_Fw_eq_DII
#print axioms card_Lbad_shift_le
#print axioms unsmooth_diag_err
#print axioms typeII_step5
#print axioms lemma_typeII

end DigitSums.D8RowB2m
