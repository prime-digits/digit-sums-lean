import DigitSums.ParityCarries

/-!
# Paper I, the class (3) step in a finite model (ROADMAP D2 / U1)

Roadmap: `ROADMAP.md`, items D2 and 12.3 ("One equation"), work package U1; Paper I
(`papers/paper-I-three-summands/digit_sums_three_primes.tex`), class (3) in the proof of
Proposition `prop:main`: one coefficient small, two square-summable.

Let `N = 2^λ`, `s` the binary digit sum on `{0, …, N - 1}`, `β₁, β₂, β₃` real, `n` a natural
number. `E` is the average of `e(β₁ s(u₁) + β₂ s(u₂) + β₃ s(u₃))` over the solutions of
`u₁ + u₂ + u₃ ≡ n (mod N)` in `{0, …, N - 1}³` (`Eavg`, over `sol3`), and
`P = ∏_i ((1 + e(β_i))/2)^λ` (`Pprod`). Then

  `|E - P| ≤ min_i |sin π β_i|`   (`class3_finite`).

With `c_β(h) = N^{-1} Σ_{u < N} e(β s(u) - h u / N)` (`cβ`):
* `E = Σ_{h mod N} e(h n / N) ∏_i c_{β_i}(h)` (`Eavg_eq`); the term `h = 0` is `P`;
* `Σ_h |c_β(h)|² = 1` (`sum_norm_cβ_sq`, discrete Parseval);
* `|c_β(h)| ≤ |sin π β|` for `h ≢ 0` (`norm_cβ_le`): `c_β(h) = ∏_{j < λ} (1 + e(β - 2^j h/N))/2`
  (`cβ_prod`) and the factor at `j = λ - 1 - v₂(h)` is `(1 - e(β))/2`.
For `h ≢ 0`, `|∏_i c_{β_i}(h)| ≤ |sin π β_{i₀}| |c_{β_j}(h)| |c_{β_k}(h)|`, and Cauchy–Schwarz with
Parseval bounds the sum over `h` of the last two factors by `1`; this for each `i₀`.

The roadmap's sketch for systems (12.3) writes the identity with `e(-h·n/N)`; with its `c_β` the
sign is `e(+h·n/N)` (`Eavg_eq`, here for one equation). The sign does not affect the inequality.
Nothing about primes is formalized here.
-/

namespace DigitSums

open Finset

/-! ### The digit product formula and `c_β` -/

/-- `Σ_{u < 2^k} e(β s(u) + θ u) = ∏_{j < k} (1 + e(β + 2^j θ))`. -/
theorem sum_ee_digit (β θ : ℝ) (k : ℕ) :
    ∑ u ∈ range (2 ^ k), ee (β * s u + θ * u) = ∏ j ∈ range k, (1 + ee (β + 2 ^ j * θ)) := by
  induction k with
  | zero => simp [s]
  | succ k ih =>
    rw [prod_range_succ, ← ih, pow_succ, mul_two, sum_range_add, mul_add, mul_one, sum_mul,
      add_right_inj]
    apply sum_congr rfl
    intro v hv
    have hv' : v < 2 ^ k := mem_range.1 hv
    have hs : s (2 ^ k + v) = s v + 1 := by
      have := s_add_two_pow_mul hv' 1
      rw [mul_one, s_one] at this
      rw [add_comm]; exact this
    rw [hs, ← ee_add]
    exact congrArg ee (by push_cast; ring)

/-- `c_β(h) = N^{-1} Σ_{u < N} e(β s(u) - h u / N)`. -/
noncomputable def cβ (N : ℕ) (β : ℝ) (h : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ u ∈ range N, ee (β * s u - (h : ℝ) * u / N)

/-- `c_β(h) = ∏_{j < λ} (1 + e(β - 2^j h / 2^λ))/2`. -/
theorem cβ_prod (lam : ℕ) (β : ℝ) (h : ℕ) :
    cβ (2 ^ lam) β h = ∏ j ∈ range lam, ((1 + ee (β - 2 ^ j * ((h : ℝ) / 2 ^ lam))) / 2) := by
  unfold cβ
  have e : ∀ u : ℕ, ee (β * s u - (h : ℝ) * u / ((2 ^ lam : ℕ) : ℝ)) =
      ee (β * s u + (-((h : ℝ) / 2 ^ lam)) * u) := by
    intro u; congr 1; push_cast; ring
  simp only [e]
  rw [sum_ee_digit, prod_div_distrib, prod_const, card_range, Nat.cast_pow, Nat.cast_ofNat,
    inv_mul_eq_div]
  refine congrArg (· / (2 : ℂ) ^ lam) (prod_congr rfl fun j _ => ?_)
  rw [mul_neg, ← sub_eq_add_neg]

theorem norm_half_one_add_ee (x : ℝ) : ‖(1 + ee x) / 2‖ = |Real.cos (Real.pi * x)| := by
  have h := norm_ee_add_ee 0 x
  rw [ee_zero, sub_zero] at h
  rw [norm_div, h]
  norm_num

/-- `|c_β(h)| ≤ |sin π β|` for `1 ≤ h < 2^λ`. -/
theorem norm_cβ_le (lam : ℕ) (β : ℝ) {h : ℕ} (h1 : 1 ≤ h) (h2 : h < 2 ^ lam) :
    ‖cβ (2 ^ lam) β h‖ ≤ |Real.sin (Real.pi * β)| := by
  rw [cβ_prod, norm_prod]
  obtain ⟨v, o, ho, hvo⟩ := Nat.exists_eq_two_pow_mul_odd (show h ≠ 0 by omega)
  have hv : v < lam := by
    by_contra hc
    push Not at hc
    have h3 : 2 ^ lam ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hc
    have h4 : 2 ^ v ≤ h := by rw [hvo]; exact Nat.le_mul_of_pos_right _ ho.pos
    omega
  set j₀ := lam - 1 - v with hj₀def
  have hj₀ : j₀ ∈ range lam := mem_range.2 (by omega)
  rw [← mul_prod_erase _ _ hj₀]
  have hfac : ‖(1 + ee (β - 2 ^ j₀ * ((h : ℝ) / 2 ^ lam))) / 2‖ = |Real.sin (Real.pi * β)| := by
    obtain ⟨m, hm⟩ := ho
    have hpow : (2 : ℝ) ^ lam = 2 ^ j₀ * 2 ^ v * 2 := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    have hx : β - 2 ^ j₀ * ((h : ℝ) / 2 ^ lam) =
        (β + 1 / 2) + (((-((m : ℤ) + 1)) : ℤ) : ℝ) := by
      rw [hvo, hm, hpow]; push_cast; field_simp; ring
    rw [hx, ee_add, (ee_eq_one_iff _).2 ⟨_, rfl⟩, mul_one, norm_half_one_add_ee,
      show Real.pi * (β + 1 / 2) = Real.pi * β + Real.pi / 2 by ring, Real.cos_add_pi_div_two,
      abs_neg]
  rw [hfac]
  have hrest : ∏ j ∈ (range lam).erase j₀,
      ‖(1 + ee (β - 2 ^ j * ((h : ℝ) / 2 ^ lam))) / 2‖ ≤ 1 := by
    apply prod_le_one₀ (fun j _ => norm_nonneg _)
    intro j _; rw [norm_half_one_add_ee]; exact Real.abs_cos_le_one _
  calc |Real.sin (Real.pi * β)| * ∏ j ∈ (range lam).erase j₀,
        ‖(1 + ee (β - 2 ^ j * ((h : ℝ) / 2 ^ lam))) / 2‖
      ≤ |Real.sin (Real.pi * β)| * 1 := mul_le_mul_of_nonneg_left hrest (abs_nonneg _)
    _ = |Real.sin (Real.pi * β)| := mul_one _

/-- `c_β(0) = ((1 + e(β))/2)^λ`. -/
theorem cβ_zero (lam : ℕ) (β : ℝ) : cβ (2 ^ lam) β 0 = ((1 + ee β) / 2) ^ lam := by
  rw [cβ_prod]
  simp only [Nat.cast_zero, zero_div, mul_zero, sub_zero]
  rw [prod_const, card_range]

/-- **Parseval**: `Σ_{h < N} |c_β(h)|² = 1`. -/
theorem sum_norm_cβ_sq (lam : ℕ) (β : ℝ) :
    ∑ h ∈ range (2 ^ lam), ‖cβ (2 ^ lam) β h‖ ^ 2 = 1 := by
  set N := 2 ^ lam with hNdef
  have hN : 0 < N := by positivity
  have hpar := parseval hN (range N) subset_rfl (fun m => (starRingEnd ℂ) (ee (β * s m)))
  have hc : ∀ h : ℕ, ‖cβ N β h‖ = (N : ℝ)⁻¹ *
      ‖∑ m ∈ range N, (starRingEnd ℂ) (ee (β * s m)) * ee ((h : ℝ) / N * m)‖ := by
    intro h
    unfold cβ
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    congr 1
    have : ∑ u ∈ range N, ee (β * s u - (h : ℝ) * u / N) = (starRingEnd ℂ)
        (∑ m ∈ range N, (starRingEnd ℂ) (ee (β * s m)) * ee ((h : ℝ) / N * m)) := by
      rw [map_sum]; apply sum_congr rfl; intro m _
      rw [map_mul, Complex.conj_conj, conj_ee, ← ee_add]; congr 1; ring
    rw [this, Complex.norm_conj]
  simp only [hc, mul_pow, ← mul_sum, hpar]
  have h1 : ∀ m ∈ range N, ‖(starRingEnd ℂ) (ee (β * s m))‖ ^ 2 = 1 := by
    intro m _; rw [Complex.norm_conj, norm_ee]; norm_num
  rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul, mul_one]
  have hNR : (N : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### The solutions and the Fourier expansion -/

/-- The solutions of `u₁ + u₂ + u₃ ≡ n (mod N)` in `{0, …, N - 1}³`. -/
def sol3 (N n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range N ×ˢ range N ×ˢ range N).filter (fun u => u.1 + u.2.1 + u.2.2 ≡ n [MOD N])

/-- `E`: the average of `e(β₁ s(u₁) + β₂ s(u₂) + β₃ s(u₃))` over the solutions. -/
noncomputable def Eavg (N n : ℕ) (β₁ β₂ β₃ : ℝ) : ℂ :=
  (∑ u ∈ sol3 N n, ee (β₁ * s u.1 + β₂ * s u.2.1 + β₃ * s u.2.2)) / (sol3 N n).card

/-- `P = ∏_i ((1 + e(β_i))/2)^λ`. -/
noncomputable def Pprod (lam : ℕ) (β₁ β₂ β₃ : ℝ) : ℂ :=
  ((1 + ee β₁) / 2) ^ lam * ((1 + ee β₂) / 2) ^ lam * ((1 + ee β₃) / 2) ^ lam

theorem sum_prod3 (S : Finset ℕ) (f₁ f₂ f₃ : ℕ → ℂ) :
    ∑ u ∈ S ×ˢ S ×ˢ S, f₁ u.1 * f₂ u.2.1 * f₃ u.2.2 =
      (∑ a ∈ S, f₁ a) * (∑ b ∈ S, f₂ b) * (∑ c ∈ S, f₃ c) := by
  rw [sum_mul_sum, sum_mul, sum_product]
  apply sum_congr rfl; intro a _
  rw [sum_mul_sum, sum_product]

/-- The indicator of `x ≡ n (mod N)` as an average of characters. -/
theorem ind_modEq_ee {N : ℕ} (hN : 0 < N) (n x : ℕ) :
    (if x ≡ n [MOD N] then (1 : ℂ) else 0) =
      (N : ℂ)⁻¹ * ∑ h ∈ range N, ee ((h : ℝ) * n / N) * ee (-((h : ℝ) * x / N)) := by
  have hsum := sum_ee_div hN ((n : ℤ) - x)
  have e : ∀ h : ℕ, ee ((h : ℝ) * n / N) * ee (-((h : ℝ) * x / N)) =
      ee ((h : ℝ) * (((n : ℤ) - x : ℤ) : ℝ) / N) := by
    intro h; rw [← ee_add]; congr 1; push_cast; ring
  simp only [e, hsum]
  have hiff : x ≡ n [MOD N] ↔ (N : ℤ) ∣ (n : ℤ) - x := Nat.modEq_iff_dvd
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  by_cases hc : x ≡ n [MOD N]
  · simp only [hc, hiff.1 hc, ↓reduceIte]; field_simp
  · have hc' : ¬ (N : ℤ) ∣ (n : ℤ) - x := fun h' => hc (hiff.2 h')
    simp only [hc, hc', ↓reduceIte, mul_zero]

/-- **The Fourier expansion of a sum over the solutions.** -/
theorem sum_sol3 {N : ℕ} (hN : 0 < N) (n : ℕ) (g₁ g₂ g₃ : ℕ → ℂ) :
    ∑ u ∈ sol3 N n, g₁ u.1 * g₂ u.2.1 * g₃ u.2.2 =
      (N : ℂ)⁻¹ * ∑ h ∈ range N, ee ((h : ℝ) * n / N) *
        ((∑ u ∈ range N, g₁ u * ee (-((h : ℝ) * u / N))) *
          (∑ u ∈ range N, g₂ u * ee (-((h : ℝ) * u / N))) *
          (∑ u ∈ range N, g₃ u * ee (-((h : ℝ) * u / N)))) := by
  rw [sol3, sum_filter]
  have hterm : ∀ u : ℕ × ℕ × ℕ, (if u.1 + u.2.1 + u.2.2 ≡ n [MOD N] then
      g₁ u.1 * g₂ u.2.1 * g₃ u.2.2 else 0) = (N : ℂ)⁻¹ * ∑ h ∈ range N, ee ((h : ℝ) * n / N) *
        ((g₁ u.1 * ee (-((h : ℝ) * u.1 / N))) * (g₂ u.2.1 * ee (-((h : ℝ) * u.2.1 / N))) *
          (g₃ u.2.2 * ee (-((h : ℝ) * u.2.2 / N)))) := by
    intro u
    rw [show (if u.1 + u.2.1 + u.2.2 ≡ n [MOD N] then g₁ u.1 * g₂ u.2.1 * g₃ u.2.2 else 0) =
        g₁ u.1 * g₂ u.2.1 * g₃ u.2.2 *
          (if u.1 + u.2.1 + u.2.2 ≡ n [MOD N] then (1 : ℂ) else 0) by split_ifs <;> simp,
      ind_modEq_ee hN, mul_sum, mul_sum, mul_sum]
    apply sum_congr rfl; intro h _
    have : ee (-((h : ℝ) * ((u.1 + u.2.1 + u.2.2 : ℕ) : ℝ) / N)) =
        ee (-((h : ℝ) * u.1 / N)) * ee (-((h : ℝ) * u.2.1 / N)) *
          ee (-((h : ℝ) * u.2.2 / N)) := by
      rw [← ee_add, ← ee_add]; congr 1; push_cast; ring
    rw [this]; ring
  rw [sum_congr rfl (fun u _ => hterm u), ← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl; intro h _
  rw [← sum_prod3, mul_sum]

/-- `Σ_{u < N} e(-h u / N) = N [h = 0]` for `h < N`. -/
theorem sum_ee_neg {N : ℕ} (hN : 0 < N) {h : ℕ} (hh : h < N) :
    ∑ u ∈ range N, (1 : ℂ) * ee (-((h : ℝ) * u / N)) = if h = 0 then (N : ℂ) else 0 := by
  have e : ∀ u : ℕ, (1 : ℂ) * ee (-((h : ℝ) * u / N)) =
      ee ((u : ℝ) * (((-(h : ℤ)) : ℤ) : ℝ) / N) := by
    intro u; rw [one_mul]; congr 1; push_cast; ring
  simp only [e, sum_ee_div hN]
  have hiff : (N : ℤ) ∣ -(h : ℤ) ↔ h = 0 := by
    rw [Int.dvd_neg]
    constructor
    · intro hd
      by_contra hne
      have hpos : (0 : ℤ) < h := by exact_mod_cast Nat.pos_of_ne_zero hne
      have := Int.le_of_dvd hpos hd
      omega
    · rintro rfl; simp
  by_cases h0 : h = 0
  · subst h0; simp
  · have hnd : ¬ (N : ℤ) ∣ -(h : ℤ) := fun hd => h0 (hiff.1 hd)
    simp only [h0, hnd, ↓reduceIte]

/-- The number of solutions is `N²`. -/
theorem card_sol3 {N : ℕ} (hN : 0 < N) (n : ℕ) : ((sol3 N n).card : ℂ) = (N : ℂ) ^ 2 := by
  have h := sum_sol3 hN n (fun _ => 1) (fun _ => 1) (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  rw [h]
  rw [sum_congr rfl (fun k hk => by rw [sum_ee_neg hN (mem_range.1 hk)])]
  rw [sum_eq_single 0]
  · simp; field_simp
  · intro k _ hk; simp [hk]
  · intro h0; exact absurd (mem_range.2 hN) h0

/-- `Σ_{u < N} e(β s(u)) e(-h u / N) = N c_β(h)`. -/
theorem sum_eq_N_cβ {N : ℕ} (hN : 0 < N) (β : ℝ) (h : ℕ) :
    ∑ u ∈ range N, ee (β * s u) * ee (-((h : ℝ) * u / N)) = (N : ℂ) * cβ N β h := by
  unfold cβ
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hN', one_mul]
  apply sum_congr rfl; intro u _
  rw [← ee_add]; exact congrArg ee (by ring)

/-- **The identity**: `E = Σ_{h < N} e(h n / N) c_{β₁}(h) c_{β₂}(h) c_{β₃}(h)`. -/
theorem Eavg_eq {N : ℕ} (hN : 0 < N) (n : ℕ) (β₁ β₂ β₃ : ℝ) :
    Eavg N n β₁ β₂ β₃ =
      ∑ h ∈ range N, ee ((h : ℝ) * n / N) * (cβ N β₁ h * cβ N β₂ h * cβ N β₃ h) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold Eavg
  rw [card_sol3 hN]
  have hsplit : ∀ u : ℕ × ℕ × ℕ, ee (β₁ * s u.1 + β₂ * s u.2.1 + β₃ * s u.2.2) =
      ee (β₁ * s u.1) * ee (β₂ * s u.2.1) * ee (β₃ * s u.2.2) := by
    intro u; rw [← ee_add, ← ee_add]
  rw [sum_congr rfl (fun u _ => hsplit u),
    sum_sol3 hN n (fun u => ee (β₁ * s u)) (fun u => ee (β₂ * s u)) (fun u => ee (β₃ * s u))]
  simp only [sum_eq_N_cβ hN]
  rw [mul_sum, sum_div]
  apply sum_congr rfl; intro h _
  field_simp

/-- **Cauchy–Schwarz with Parseval**: if `a ≤ A` on `T ⊆ R` and `Σ_R b² = Σ_R c² = 1`, then
`Σ_T a b c ≤ A`. -/
theorem tri_bound {T R : Finset ℕ} (hTR : T ⊆ R) (a b c : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ h ∈ T, a h ≤ A) (hb : ∀ h, 0 ≤ b h) (hc : ∀ h, 0 ≤ c h)
    (hb2 : ∑ h ∈ R, b h ^ 2 = 1) (hc2 : ∑ h ∈ R, c h ^ 2 = 1) :
    ∑ h ∈ T, a h * b h * c h ≤ A := by
  have hbc : ∑ h ∈ R, b h * c h ≤ 1 := by
    have cs := sum_mul_sq_le_sq_mul_sq R b c
    rw [hb2, hc2, one_mul] at cs
    have h0 : 0 ≤ ∑ h ∈ R, b h * c h := sum_nonneg (fun h _ => mul_nonneg (hb h) (hc h))
    nlinarith
  calc ∑ h ∈ T, a h * b h * c h ≤ ∑ h ∈ T, A * (b h * c h) := by
        apply sum_le_sum; intro h hh
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (ha h hh) (mul_nonneg (hb h) (hc h))
    _ = A * ∑ h ∈ T, b h * c h := by rw [mul_sum]
    _ ≤ A * ∑ h ∈ R, b h * c h := by
        apply mul_le_mul_of_nonneg_left _ hA
        exact sum_le_sum_of_subset_of_nonneg hTR (fun h _ _ => mul_nonneg (hb h) (hc h))
    _ ≤ A * 1 := mul_le_mul_of_nonneg_left hbc hA
    _ = A := mul_one A

/-- `|E - P| ≤ Σ_{h ≢ 0} |c_{β₁}(h)| |c_{β₂}(h)| |c_{β₃}(h)|`. -/
theorem norm_E_sub_P_le (lam n : ℕ) (β₁ β₂ β₃ : ℝ) :
    ‖Eavg (2 ^ lam) n β₁ β₂ β₃ - Pprod lam β₁ β₂ β₃‖ ≤
      ∑ h ∈ (range (2 ^ lam)).erase 0,
        ‖cβ (2 ^ lam) β₁ h‖ * ‖cβ (2 ^ lam) β₂ h‖ * ‖cβ (2 ^ lam) β₃ h‖ := by
  have hN : 0 < 2 ^ lam := by positivity
  rw [Eavg_eq hN, ← add_sum_erase _ _ (mem_range.2 hN)]
  have h0 : ee (((0 : ℕ) : ℝ) * n / ((2 ^ lam : ℕ) : ℝ)) *
      (cβ (2 ^ lam) β₁ 0 * cβ (2 ^ lam) β₂ 0 * cβ (2 ^ lam) β₃ 0) = Pprod lam β₁ β₂ β₃ := by
    rw [cβ_zero, cβ_zero, cβ_zero, Pprod]; simp
  rw [h0, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun h _ => ?_))
  rw [norm_mul, norm_ee, one_mul, norm_mul, norm_mul]

/-- **The class (3) inequality in the finite model** (ROADMAP D2, U1): for `N = 2^λ`, every `n`
and all real `β₁, β₂, β₃`, the average `E` of `e(β₁ s(u₁) + β₂ s(u₂) + β₃ s(u₃))` over the
solutions of `u₁ + u₂ + u₃ ≡ n (mod N)` satisfies `|E - P| ≤ min_i |sin π β_i|`,
`P = ∏_i ((1 + e(β_i))/2)^λ`. -/
theorem class3_finite (lam n : ℕ) (β₁ β₂ β₃ : ℝ) :
    ‖Eavg (2 ^ lam) n β₁ β₂ β₃ - Pprod lam β₁ β₂ β₃‖ ≤
      min (min |Real.sin (Real.pi * β₁)| |Real.sin (Real.pi * β₂)|)
        |Real.sin (Real.pi * β₃)| := by
  have hmain := norm_E_sub_P_le lam n β₁ β₂ β₃
  have hTR : (range (2 ^ lam)).erase 0 ⊆ range (2 ^ lam) := erase_subset _ _
  have hle : ∀ β : ℝ, ∀ h ∈ (range (2 ^ lam)).erase 0,
      ‖cβ (2 ^ lam) β h‖ ≤ |Real.sin (Real.pi * β)| := by
    intro β h hh
    rw [mem_erase, mem_range] at hh
    exact norm_cβ_le lam β (by omega) hh.2
  have hpar := sum_norm_cβ_sq lam
  have b1 : ∑ h ∈ (range (2 ^ lam)).erase 0,
      ‖cβ (2 ^ lam) β₁ h‖ * ‖cβ (2 ^ lam) β₂ h‖ * ‖cβ (2 ^ lam) β₃ h‖ ≤
        |Real.sin (Real.pi * β₁)| :=
    tri_bound hTR (fun h => ‖cβ (2 ^ lam) β₁ h‖) (fun h => ‖cβ (2 ^ lam) β₂ h‖)
      (fun h => ‖cβ (2 ^ lam) β₃ h‖) (abs_nonneg _) (hle β₁) (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _) (hpar β₂) (hpar β₃)
  have b2 : ∑ h ∈ (range (2 ^ lam)).erase 0,
      ‖cβ (2 ^ lam) β₁ h‖ * ‖cβ (2 ^ lam) β₂ h‖ * ‖cβ (2 ^ lam) β₃ h‖ ≤
        |Real.sin (Real.pi * β₂)| := by
    have := tri_bound hTR (fun h => ‖cβ (2 ^ lam) β₂ h‖) (fun h => ‖cβ (2 ^ lam) β₁ h‖)
      (fun h => ‖cβ (2 ^ lam) β₃ h‖) (abs_nonneg _) (hle β₂) (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _) (hpar β₁) (hpar β₃)
    refine le_of_eq_of_le (sum_congr rfl fun h _ => ?_) this
    ring
  have b3 : ∑ h ∈ (range (2 ^ lam)).erase 0,
      ‖cβ (2 ^ lam) β₁ h‖ * ‖cβ (2 ^ lam) β₂ h‖ * ‖cβ (2 ^ lam) β₃ h‖ ≤
        |Real.sin (Real.pi * β₃)| := by
    have := tri_bound hTR (fun h => ‖cβ (2 ^ lam) β₃ h‖) (fun h => ‖cβ (2 ^ lam) β₁ h‖)
      (fun h => ‖cβ (2 ^ lam) β₂ h‖) (abs_nonneg _) (hle β₃) (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _) (hpar β₁) (hpar β₂)
    refine le_of_eq_of_le (sum_congr rfl fun h _ => ?_) this
    ring
  exact le_min (le_min (hmain.trans b1) (hmain.trans b2)) (hmain.trans b3)

/-- The number of solutions is `N²`, in `ℕ`. -/
theorem card_sol3_nat {N : ℕ} (hN : 0 < N) (n : ℕ) : (sol3 N n).card = N ^ 2 := by
  exact_mod_cast card_sol3 hN n

end DigitSums

#print axioms DigitSums.class3_finite
#print axioms DigitSums.sum_norm_cβ_sq
#print axioms DigitSums.norm_cβ_le
#print axioms DigitSums.card_sol3_nat
#print axioms DigitSums.Eavg_eq
#print axioms DigitSums.card_sol3
