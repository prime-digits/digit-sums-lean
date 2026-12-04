import DigitSums.FewRunsFourier

/-!
# Paper III, Section 9 (Theorem R): the published inputs, and Lemma `lem:transfer2`

Paper: `papers/paper-III-every-n/prime_plus_integer_every_n.tex`, Section `sec:fr-inputs` and
Lemma `lem:transfer2` (Section `sec:fr-transfer`).

The published inputs are hypotheses, stated as propositions for natural `x ≥ 2` (the published
statements are for real `x ≥ 2`, so these are weaker):
* `P1` ([MMR14, Théorème 1], `q = 2`): `|Σ_{u ≤ x} Λ(u) e(γ s(u) + ϑ u)| ≤ K₁ (log x)^4 x^{1 - c₁‖γ‖²}`.
* `P2` (Vinogradov–Vaughan): `|Σ_{u ≤ x} Λ(u) e(a u/q)| ≤ C₂ (log x)^4 (x q^{-1/2} + x^{4/5} +
  x^{1/2} q^{1/2})` for `(a, q) = 1`.
* `PNT2`: the prime number theorem for the progressions modulo `2^k`, `k ≥ 1`, with the error
  `x exp(-c₄ √(log x))` for `2^k ≤ exp(c₃ √(log x))`. The paper derives this from [D, Ch. 20]
  and an argument that no real character modulo `2^k` has an exceptional zero; that argument is not
  formalized here: it is inside the hypothesis.
P5 (`ψ(x) ≤ 1.04 x`) is replaced by Mathlib's `ψ(x) ≤ (log 4 + 4) x`.

`EV λ₀ F` is the expectation of `F(V)` for `V` uniform on the odd residues modulo `2^{λ₀}`.
`transfer`: for `F` with an expansion modulo `2^{λ₀}` of norm `M` and an interval `J = (y, x]`
with `x ≤ X = 2^L`: `|Σ_{u ∈ J} Λ(u) F(u) - ψ(J) E F(V)| ≤ M B`, for every `B` that bounds the
three cases of the paper's proof (`k = 1`; `2 ≤ k ≤ μ`, from `PNT2`; `k > μ`, from `P2`).
-/

namespace DigitSums

open Finset Real ArithmeticFunction

/-- **P1** with the constants `c₁`, `K₁`. -/
def P1K (c₁ K₁ : ℝ) : Prop :=
  ∀ γ ϑ : ℝ, ∀ x : ℕ, 2 ≤ x →
    ‖∑ u ∈ Icc 1 x, (Λ u : ℂ) * ee (γ * s u + ϑ * u)‖ ≤
      K₁ * Real.log x ^ 4 * (x : ℝ) ^ (1 - c₁ * dnorm γ ^ 2)

/-- **P1** ([MMR14, Théorème 1] with `q = 2`). -/
def P1 : Prop := ∃ c₁ K₁ : ℝ, 0 < c₁ ∧ c₁ < 1 ∧ 1 ≤ K₁ ∧ P1K c₁ K₁

/-- **P2** with the constant `C₂`. -/
def P2K (C₂ : ℝ) : Prop :=
  ∀ a q x : ℕ, Nat.Coprime a q → 1 ≤ q → 2 ≤ x →
    ‖∑ u ∈ Icc 1 x, (Λ u : ℂ) * ee ((a : ℝ) * u / q)‖ ≤
      C₂ * Real.log x ^ 4 * (x / Real.sqrt q + (x : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt x * Real.sqrt q)

/-- **P2** (Vinogradov's estimate in Vaughan's form). -/
def P2 : Prop := ∃ C₂ : ℝ, 1 ≤ C₂ ∧ P2K C₂

/-- `ψ(x; q, c) = Σ_{u ≤ x, u ≡ c (q)} Λ(u)`. -/
noncomputable def psiAP (x q c : ℕ) : ℝ := ∑ u ∈ (Ioc 0 x).filter (fun u => u % q = c % q), Λ u

/-- **PNT** for the moduli `2^k`, with the constants `c₃`, `c₄`, `C`. -/
def PNT2K (c₃ c₄ C : ℝ) : Prop :=
  ∀ x : ℕ, 2 ≤ x → ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ^ k ≤ Real.exp (c₃ * Real.sqrt (Real.log x)) →
    ∀ c : ℕ, c % 2 = 1 →
      |psiAP x (2 ^ k) c - x / 2 ^ (k - 1)| ≤ C * x * Real.exp (-(c₄ * Real.sqrt (Real.log x)))

/-- **PNT** for the moduli `2^k`, `k ≥ 1` (no exceptional zero). -/
def PNT2 : Prop := ∃ c₃ c₄ C : ℝ, 0 < c₃ ∧ 0 < c₄ ∧ 0 ≤ C ∧ PNT2K c₃ c₄ C

/-- `ψ(J)` for `J = (y, x]`. -/
noncomputable def psiJ (y x : ℕ) : ℝ := ∑ u ∈ Ioc y x, Λ u

/-- The expectation over `V` uniform on the odd residues modulo `2^{λ₀}`. -/
noncomputable def EV (lam0 : ℕ) (F : ℕ → ℂ) : ℂ :=
  (1 / 2 ^ (lam0 - 1) : ℂ) * ∑ w ∈ range (2 ^ (lam0 - 1)), F (2 * w + 1)

/-! ### Chebyshev's bound and the powers of `2` -/

theorem sum_vonMangoldt_le_six (x : ℕ) : ∑ u ∈ Ioc 0 x, Λ u ≤ 6 * x := by
  have h := Chebyshev.psi_le_const_mul_self (x := (x : ℝ)) (Nat.cast_nonneg x)
  rw [Chebyshev.psi, Nat.floor_natCast] at h
  have h4 : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) x]

/-- The even `u ≤ 2^L` contribute at most `L log 2` to `ψ`. -/
theorem sum_even_vonMangoldt_le {L : ℕ} (S : Finset ℕ) (hS : ∀ u ∈ S, u ≤ 2 ^ L) :
    ∑ u ∈ S.filter (fun u => u % 2 = 0), Λ u ≤ L * Real.log 2 := by
  classical
  have hsub : (S.filter (fun u => u % 2 = 0)).filter (fun u => Λ u ≠ 0) ⊆
      (Icc 1 L).image (fun k => 2 ^ k) := by
    intro u hu
    simp only [mem_filter] at hu
    obtain ⟨⟨huS, hev⟩, hΛ⟩ := hu
    rw [vonMangoldt_ne_zero_iff, isPrimePow_nat_iff] at hΛ
    obtain ⟨p, k, hp, hk, rfl⟩ := hΛ
    have h2 : 2 ∣ p ^ k := Nat.dvd_of_mod_eq_zero hev
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1
      (Nat.prime_two.dvd_of_dvd_pow h2)).symm
    subst hp2
    rw [mem_image]
    refine ⟨k, mem_Icc.2 ⟨hk, ?_⟩, rfl⟩
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (hS _ huS)
  calc ∑ u ∈ S.filter (fun u => u % 2 = 0), Λ u
      = ∑ u ∈ (S.filter (fun u => u % 2 = 0)).filter (fun u => Λ u ≠ 0), Λ u := by
        rw [sum_filter_ne_zero]
    _ ≤ ∑ u ∈ (Icc 1 L).image (fun k => 2 ^ k), Λ u :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
    _ = ∑ k ∈ Icc 1 L, Λ (2 ^ k) :=
        sum_image fun a _ b _ hab => Nat.pow_right_injective (le_refl 2) hab
    _ = L * Real.log 2 := by
        rw [sum_congr rfl fun k hk => by
          rw [vonMangoldt_apply_pow (by simp at hk; omega), vonMangoldt_apply_prime Nat.prime_two]]
        simp

/-! ### The model `V` -/

/-- `Σ_{w < 2^m} e(b(2w+1)/2^k)` for odd `b`: `-2^m` if `k = 1`, and `0` if `2 ≤ k ≤ m + 1`. -/
theorem sum_odd_ee {b k m : ℕ} (hb : b % 2 = 1) (hk : 1 ≤ k) (hkm : k ≤ m + 1) :
    ∑ w ∈ range (2 ^ m), ee ((b : ℝ) * (2 * w + 1 : ℕ) / 2 ^ k) =
      if k = 1 then -(2 ^ m : ℂ) else 0 := by
  have e1 : ∀ w : ℕ, ee ((b : ℝ) * (2 * w + 1 : ℕ) / 2 ^ k) =
      ee ((b : ℝ) / 2 ^ k) * ee ((w : ℝ) * ((b * 2 ^ (m + 1 - k) : ℕ) : ℤ) / (2 ^ m : ℕ)) := by
    intro w
    rw [← ee_add]
    congr 1
    have : (2 : ℝ) ^ m * 2 = 2 ^ (m + 1 - k) * 2 ^ k := by
      rw [← pow_succ, ← pow_add, Nat.sub_add_cancel hkm]
    push_cast
    field_simp
    linear_combination (b : ℝ) * w * this
  simp_rw [e1]
  rw [← mul_sum, sum_ee_div (by positivity)]
  rcases Nat.lt_or_ge 1 k with h1 | h1
  · have hk1 : k ≠ 1 := by omega
    have hnd : ¬ ((2 ^ m : ℕ) : ℤ) ∣ ((b * 2 ^ (m + 1 - k) : ℕ) : ℤ) := by
      intro hd
      have hd' := Int.natCast_dvd_natCast.1 hd
      have : 2 ^ m ∣ 2 ^ (m + 1 - k) := by
        have hc : Nat.Coprime (2 ^ m) b := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2
          (Nat.odd_iff.2 hb))
        exact hc.dvd_of_dvd_mul_left hd'
      have := Nat.le_of_dvd (by positivity) this
      have := (Nat.pow_le_pow_iff_right (by norm_num)).1 this
      omega
    rw [if_neg hk1, if_neg hnd, mul_zero]
  · have hk1 : k = 1 := by omega
    subst hk1
    rw [if_pos rfl, if_pos (by push_cast; exact dvd_mul_left _ _)]
    have : ee ((b : ℝ) / 2 ^ 1) = -1 := by
      obtain ⟨t, ht⟩ : ∃ t, b = 2 * t + 1 := ⟨b / 2, by omega⟩
      rw [ht, ← ee_half, show ((2 * t + 1 : ℕ) : ℝ) / 2 ^ 1 = (1 / 2 : ℝ) + (t : ℤ) by
        push_cast; ring]
      rw [ee_add]
      have : ee ((t : ℤ) : ℝ) = 1 := (ee_eq_one_iff _).2 ⟨t, rfl⟩
      rw [this, mul_one]
    rw [this]; push_cast; ring

/-- `E e(h V / 2^{λ₀})` for `h = 2^v b`, `b` odd, `v < λ₀`: `-1` if `v = λ₀ - 1`, else `0`. -/
theorem EV_ee {lam0 v b : ℕ} (hb : b % 2 = 1) (hv : v < lam0) :
    EV lam0 (fun u => ee ((b : ℝ) * u / 2 ^ (lam0 - v))) =
      if lam0 - v = 1 then -1 else 0 := by
  unfold EV
  rw [sum_odd_ee hb (by omega) (by omega)]
  split_ifs
  · field_simp
  · simp

/-! ### The prime number theorem on an interval (eq:fr-pnt) -/

theorem psiAP_nonneg (x q c : ℕ) : 0 ≤ psiAP x q c :=
  sum_nonneg fun _ _ => vonMangoldt_nonneg

theorem psiAP_le (x q c : ℕ) : psiAP x q c ≤ 6 * x :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg)).trans
    (sum_vonMangoldt_le_six x)

/-- The error `E₀` at one end point `z ≤ X = 2^L`. -/
theorem pnt_endpoint {c₃ c₄ C : ℝ} (hPNT : PNT2K c₃ c₄ C) (hC : 0 ≤ C) (hc₃ : 0 < c₃)
    (hc₄ : 0 ≤ c₄)
    {L k z c : ℕ} (hk : 1 ≤ k)
    (hkq : (2 : ℝ) ^ k ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2))) (hz : z ≤ 2 ^ L)
    (hc : c % 2 = 1) :
    |psiAP z (2 ^ k) c - z / 2 ^ (k - 1)| ≤
      C * 2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) + 7 * Real.sqrt (2 ^ L) := by
  have hX : (z : ℝ) ≤ 2 ^ L := by exact_mod_cast hz
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsX : 1 ≤ Real.sqrt ((2 : ℝ) ^ L) := Real.one_le_sqrt.2 (one_le_pow₀ (by norm_num))
  have hEpos : 0 ≤ C * 2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) := by positivity
  by_cases hbig : 2 ≤ z ∧ 2 ^ L ≤ z ^ 2
  · have hz2 : (2 : ℝ) ≤ z := by exact_mod_cast hbig.1
    have hlog : (L : ℝ) * Real.log 2 / 2 ≤ Real.log z := by
      have h1 : ((2 : ℝ) ^ L) ≤ (z : ℝ) ^ 2 := by exact_mod_cast hbig.2
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith
    have hsq : Real.sqrt (L * Real.log 2 / 2) ≤ Real.sqrt (Real.log z) := Real.sqrt_le_sqrt hlog
    have h := hPNT z hbig.1 k hk (hkq.trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left hsq hc₃.le))) c hc
    refine h.trans ?_
    have : C * z * Real.exp (-(c₄ * Real.sqrt (Real.log z))) ≤
        C * 2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hX hC) _ (by positivity) (by positivity)
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hsq hc₄))
    linarith [Real.sqrt_nonneg ((2 : ℝ) ^ L)]
  · have hsmall : 6 * (z : ℝ) ≤ 7 * Real.sqrt (2 ^ L) := by
      rw [not_and_or] at hbig
      rcases hbig with h | h
      · have : (z : ℝ) ≤ 1 := by exact_mod_cast (by omega : z ≤ 1)
        linarith
      · push Not at h
        have h1 : (z : ℝ) ^ 2 < 2 ^ L := by exact_mod_cast h
        have h2 : (z : ℝ) < Real.sqrt (2 ^ L) := Real.lt_sqrt_of_sq_lt h1
        linarith [Real.sqrt_nonneg ((2 : ℝ) ^ L)]
    have ha := psiAP_nonneg z (2 ^ k) c
    have hb := psiAP_le z (2 ^ k) c
    have hq : (z : ℝ) / 2 ^ (k - 1) ≤ z := div_le_self (Nat.cast_nonneg z) (one_le_pow₀ (by norm_num))
    have hq0 : 0 ≤ (z : ℝ) / 2 ^ (k - 1) := by positivity
    rw [abs_le]
    constructor <;> linarith

/-- `ψ(J; q, c) = ψ(x; q, c) - ψ(y; q, c)` for `J = (y, x]` and `c < q`. -/
theorem sum_Ioc_class {y x q c : ℕ} (hyx : y ≤ x) (hc : c < q) :
    ∑ u ∈ (Ioc y x).filter (fun u => u % q = c), Λ u = psiAP x q c - psiAP y q c := by
  unfold psiAP
  rw [Nat.mod_eq_of_lt hc, ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le y) hyx, filter_union,
    sum_union (disjoint_filter_filter (Ioc_disjoint_Ioc_of_le (le_refl y)))]
  ring

/-- (eq:fr-pnt): `|ψ(J; 2^k, c) - |J|/2^{k-1}| ≤ 2 E₀` for `J = (y, x] ⊆ [1, 2^L]`, odd `c < 2^k`.
The second half of (eq:fr-pnt), `|ψ(J) - |J|| ≤ E₁`, follows from the case `k = 1` and
`sum_even_vonMangoldt_le` (`2 E₀ + L log 2`); it is not stated separately here. -/
theorem pnt_interval {c₃ c₄ C : ℝ} (hPNT : PNT2K c₃ c₄ C) (hC : 0 ≤ C) (hc₃ : 0 < c₃)
    (hc₄ : 0 ≤ c₄) {L k y x c : ℕ} (hk : 1 ≤ k)
    (hkq : (2 : ℝ) ^ k ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2))) (hyx : y ≤ x)
    (hx : x ≤ 2 ^ L) (hc : c % 2 = 1) (hcq : c < 2 ^ k) :
    |∑ u ∈ (Ioc y x).filter (fun u => u % 2 ^ k = c), Λ u - ((x : ℝ) - y) / 2 ^ (k - 1)| ≤
      2 * (C * 2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) +
        7 * Real.sqrt (2 ^ L)) := by
  rw [sum_Ioc_class hyx hcq]
  have h1 := pnt_endpoint hPNT hC hc₃ hc₄ hk hkq hx hc
  have h2 := pnt_endpoint hPNT hC hc₃ hc₄ hk hkq (hyx.trans hx) hc
  rw [show psiAP x (2 ^ k) c - psiAP y (2 ^ k) c - ((x : ℝ) - y) / 2 ^ (k - 1) =
    (psiAP x (2 ^ k) c - x / 2 ^ (k - 1)) - (psiAP y (2 ^ k) c - y / 2 ^ (k - 1)) by ring]
  refine (abs_sub _ _).trans ?_
  linarith

theorem odd_range_eq_image {k : ℕ} (hk : 1 ≤ k) :
    (range (2 ^ k)).filter (fun c => c % 2 = 1) = (range (2 ^ (k - 1))).image (fun w => 2 * w + 1) := by
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk]
  ext c
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨h1, h2'⟩
    exact ⟨c / 2, by omega, by omega⟩
  · rintro ⟨w, hw, rfl⟩
    omega

theorem ee_half_nat (m : ℕ) : ee ((m : ℝ) / 2) = if m % 2 = 0 then 1 else -1 := by
  obtain ⟨t, ht | ht⟩ : ∃ t, m = 2 * t ∨ m = 2 * t + 1 := ⟨m / 2, by omega⟩
  · rw [if_pos (by omega), ht, show ((2 * t : ℕ) : ℝ) / 2 = ((t : ℤ) : ℝ) by push_cast; ring]
    exact (ee_eq_one_iff _).2 ⟨t, rfl⟩
  · rw [if_neg (by omega), ht, show ((2 * t + 1 : ℕ) : ℝ) / 2 = 1 / 2 + ((t : ℤ) : ℝ) by
      push_cast; ring, ee_add, ee_half, (ee_eq_one_iff _).2 ⟨t, rfl⟩, mul_one]

/-- The frequency `b/2`, `b` odd: `|Σ_J Λ(u) e(bu/2) + ψ(J)| ≤ 2 L log 2`. -/
theorem freq_k1 {L y x b : ℕ} (hx : x ≤ 2 ^ L) (hb : b % 2 = 1) :
    ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * ee ((b : ℝ) * u / 2 ^ 1) + (psiJ y x : ℂ)‖ ≤
      2 * L * Real.log 2 := by
  have hterm : ∀ u, (Λ u : ℂ) * ee ((b : ℝ) * u / 2 ^ 1) + (Λ u : ℂ) =
      ((if u % 2 = 0 then 2 * Λ u else 0 : ℝ) : ℂ) := by
    intro u
    rw [pow_one, show (b : ℝ) * u = ((b * u : ℕ) : ℝ) by push_cast; ring, ee_half_nat]
    have : (b * u) % 2 = u % 2 := by rw [Nat.mul_mod, hb, one_mul, Nat.mod_mod]
    rw [this]
    split_ifs <;> push_cast <;> ring
  rw [psiJ, Complex.ofReal_sum, ← sum_add_distrib, sum_congr rfl (fun u _ => hterm u),
    ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg
      (sum_nonneg fun u _ => by split_ifs <;> [nlinarith [vonMangoldt_nonneg (n := u)]; rfl]),
    ← sum_filter, ← mul_sum]
  have := sum_even_vonMangoldt_le (L := L) (Ioc y x) (fun u hu => (mem_Ioc.1 hu).2.trans hx)
  linarith

set_option maxHeartbeats 1000000 in
/-- The frequencies `b/2^k` with `2 ≤ k ≤ μ`: `|Σ_J Λ(u) e(bu/2^k)| ≤ 2^k E₀ + L log 2`. -/
theorem freq_mid {c₃ c₄ C : ℝ} (hPNT : PNT2K c₃ c₄ C) (hC : 0 ≤ C) (hc₃ : 0 < c₃)
    (hc₄ : 0 ≤ c₄) {L k y x b : ℕ} (hk : 2 ≤ k)
    (hkq : (2 : ℝ) ^ k ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2))) (hyx : y ≤ x)
    (hx : x ≤ 2 ^ L) (hb : b % 2 = 1) :
    ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * ee ((b : ℝ) * u / 2 ^ k)‖ ≤
      2 ^ k * (C * 2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) +
        7 * Real.sqrt (2 ^ L)) + L * Real.log 2 := by
  set E₀ := C * 2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) +
    7 * Real.sqrt (2 ^ L) with hE₀
  set q := 2 ^ k with hq
  have hq0 : 0 < q := by positivity
  have hqev : q % 2 = 0 := by rw [hq]; exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
  set J := Ioc y x with hJ
  set f : ℕ → ℂ := fun u => (Λ u : ℂ) * ee ((b : ℝ) * u / 2 ^ k) with hf
  -- split into odd and even `u`
  rw [← sum_filter_add_sum_filter_not J (fun u => u % 2 = 1)]
  have heven : ‖∑ u ∈ J.filter (fun u => ¬ u % 2 = 1), f u‖ ≤ L * Real.log 2 := by
    calc ‖∑ u ∈ J.filter (fun u => ¬ u % 2 = 1), f u‖
        ≤ ∑ u ∈ J.filter (fun u => ¬ u % 2 = 1), ‖f u‖ := norm_sum_le _ _
      _ = ∑ u ∈ J.filter (fun u => u % 2 = 0), Λ u := by
          rw [show J.filter (fun u => ¬ u % 2 = 1) = J.filter (fun u => u % 2 = 0) by
            ext u; simp only [mem_filter]
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩]
          refine sum_congr rfl fun u _ => ?_
          rw [hf]; dsimp only
          rw [norm_mul, norm_ee, mul_one, Complex.norm_real,
            Real.norm_of_nonneg vonMangoldt_nonneg]
      _ ≤ L * Real.log 2 :=
          sum_even_vonMangoldt_le J (fun u hu => (mem_Ioc.1 hu).2.trans hx)
  -- the odd part, by classes modulo `q`
  set O := (range q).filter (fun c => c % 2 = 1) with hO
  have hmaps : ∀ u ∈ J.filter (fun u => u % 2 = 1), u % q ∈ O := by
    intro u hu
    rw [mem_filter] at hu
    rw [hO, mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ hq0, ?_⟩
    have : u % q % 2 = u % 2 := Nat.mod_mod_of_dvd u (Nat.dvd_of_mod_eq_zero hqev)
    rw [this]; exact hu.2
  have hfib : ∑ u ∈ J.filter (fun u => u % 2 = 1), f u =
      ∑ c ∈ O, ee ((b : ℝ) * c / q) * ((∑ u ∈ J.filter (fun u => u % q = c), Λ u : ℝ) : ℂ) := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun c hc => ?_
    rw [Complex.ofReal_sum, mul_sum]
    rw [hO, mem_filter] at hc
    have hfil : (J.filter (fun u => u % 2 = 1)).filter (fun u => u % q = c) =
        J.filter (fun u => u % q = c) := by
      ext u
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine ⟨⟨h1, ?_⟩, h3⟩
        have : u % q % 2 = u % 2 := Nat.mod_mod_of_dvd u (Nat.dvd_of_mod_eq_zero hqev)
        rw [← this, h3]; exact hc.2
    rw [hfil]
    refine sum_congr rfl fun u hu => ?_
    rw [mem_filter] at hu
    rw [hf]; dsimp only
    rw [mul_comm]
    congr 1
    have := ee_mod_mul hq0 u b
    rw [hu.2] at this
    rw [show (b : ℝ) * u / 2 ^ k = (u : ℝ) * b / q by rw [hq]; push_cast; ring, ← this]
    congr 1; ring
  have hzero : ∑ c ∈ O, ee ((b : ℝ) * c / q) = 0 := by
    rw [hO, hq, odd_range_eq_image (by omega : 1 ≤ k),
      sum_image (fun a _ b _ h => by omega)]
    have := sum_odd_ee (m := k - 1) hb (by omega : 1 ≤ k) (by omega)
    rw [if_neg (by omega)] at this
    rw [← this]
    refine sum_congr rfl fun w _ => ?_
    push_cast; ring_nf
  have hodd : ‖∑ u ∈ J.filter (fun u => u % 2 = 1), f u‖ ≤ 2 ^ k * E₀ := by
    rw [hfib]
    have hsplit : ∑ c ∈ O, ee ((b : ℝ) * c / q) *
        ((∑ u ∈ J.filter (fun u => u % q = c), Λ u : ℝ) : ℂ) =
        ∑ c ∈ O, ee ((b : ℝ) * c / q) *
          (((∑ u ∈ J.filter (fun u => u % q = c), Λ u) - ((x : ℝ) - y) / 2 ^ (k - 1) : ℝ) : ℂ) +
          (((x : ℝ) - y) / 2 ^ (k - 1) : ℂ) * ∑ c ∈ O, ee ((b : ℝ) * c / q) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      push_cast; ring
    rw [hsplit, hzero, mul_zero, add_zero]
    calc ‖∑ c ∈ O, ee ((b : ℝ) * c / q) *
          (((∑ u ∈ J.filter (fun u => u % q = c), Λ u) - ((x : ℝ) - y) / 2 ^ (k - 1) : ℝ) : ℂ)‖
        ≤ ∑ c ∈ O, ‖ee ((b : ℝ) * c / q) *
          (((∑ u ∈ J.filter (fun u => u % q = c), Λ u) - ((x : ℝ) - y) / 2 ^ (k - 1) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ c ∈ O, 2 * E₀ := by
          apply sum_le_sum; intro c hc
          rw [hO, mem_filter, mem_range] at hc
          rw [norm_mul, norm_ee, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact pnt_interval hPNT hC hc₃ hc₄ (by omega) hkq hyx hx hc.2 hc.1
      _ = 2 ^ k * E₀ := by
          rw [sum_const, hO, hq, odd_range_eq_image (by omega : 1 ≤ k),
            card_image_of_injective _ (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega), card_range,
            nsmul_eq_mul]
          rw [show (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
          push_cast; ring
  exact (norm_add_le _ _).trans (add_le_add hodd heven)

theorem Ioc_zero_eq_Icc (z : ℕ) : Ioc 0 z = Icc 1 z := by
  ext u; simp only [mem_Ioc, mem_Icc]; omega

/-- One end point for the frequencies `b/2^k` with `k > μ`, from P2. -/
theorem freq_high_endpoint {C₂ : ℝ} (hP2 : P2K C₂) (hC₂ : 0 ≤ C₂) {L lam0 μ k z b : ℕ}
    (hμk : μ < k) (hk : k ≤ lam0) (hz : z ≤ 2 ^ L) (hb : b % 2 = 1) :
    ‖∑ u ∈ Icc 1 z, (Λ u : ℂ) * ee ((b : ℝ) * u / 2 ^ k)‖ ≤
      C₂ * (L : ℝ) ^ 4 * (2 ^ L / Real.sqrt (2 ^ μ) + ((2 : ℝ) ^ L) ^ (4 / 5 : ℝ) +
        Real.sqrt (2 ^ L) * Real.sqrt (2 ^ lam0)) := by
  have hRHS : 0 ≤ C₂ * (L : ℝ) ^ 4 * (2 ^ L / Real.sqrt (2 ^ μ) + ((2 : ℝ) ^ L) ^ (4 / 5 : ℝ) +
      Real.sqrt (2 ^ L) * Real.sqrt (2 ^ lam0)) := by positivity
  rcases Nat.lt_or_ge z 2 with hz2 | hz2
  · have : ∑ u ∈ Icc 1 z, (Λ u : ℂ) * ee ((b : ℝ) * u / 2 ^ k) = 0 := by
      apply sum_eq_zero; intro u hu
      rw [mem_Icc] at hu
      rw [show u = 1 by omega, vonMangoldt_apply_one]; simp
    rw [this, norm_zero]; exact hRHS
  have hcop : Nat.Coprime b (2 ^ k) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_left.2 (Nat.odd_iff.2 hb)).symm
  have h := hP2 b (2 ^ k) z hcop (Nat.one_le_two_pow) hz2
  push_cast at h
  refine h.trans ?_
  have hzX : (z : ℝ) ≤ 2 ^ L := by exact_mod_cast hz
  have hz2' : (2 : ℝ) ≤ z := by exact_mod_cast hz2
  have hlog0 : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  have hlogL : Real.log z ≤ L := by
    have := Real.log_le_log (by linarith) hzX
    rw [Real.log_pow] at this
    have := Real.log_two_lt_d9
    nlinarith [Nat.cast_nonneg (α := ℝ) L]
  have h4 : Real.log z ^ 4 ≤ (L : ℝ) ^ 4 := pow_le_pow_left₀ hlog0 hlogL 4
  have hq1 : Real.sqrt (2 ^ μ) ≤ Real.sqrt (2 ^ k) :=
    Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hμk.le)
  have hq2 : Real.sqrt (2 ^ k) ≤ Real.sqrt (2 ^ lam0) :=
    Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) hk)
  have hsμ : 0 < Real.sqrt ((2 : ℝ) ^ μ) := Real.sqrt_pos.2 (by positivity)
  have t1 : (z : ℝ) / Real.sqrt (2 ^ k) ≤ 2 ^ L / Real.sqrt (2 ^ μ) :=
    div_le_div₀ (by positivity) hzX hsμ hq1
  have t2 : (z : ℝ) ^ (4 / 5 : ℝ) ≤ ((2 : ℝ) ^ L) ^ (4 / 5 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hzX (by norm_num)
  have t3 : Real.sqrt z * Real.sqrt (2 ^ k) ≤ Real.sqrt (2 ^ L) * Real.sqrt (2 ^ lam0) :=
    mul_le_mul (Real.sqrt_le_sqrt hzX) hq2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsum0 : 0 ≤ (z : ℝ) / Real.sqrt (2 ^ k) + (z : ℝ) ^ (4 / 5 : ℝ) +
      Real.sqrt z * Real.sqrt (2 ^ k) := by positivity
  calc C₂ * Real.log z ^ 4 * ((z : ℝ) / Real.sqrt (2 ^ k) + (z : ℝ) ^ (4 / 5 : ℝ) +
        Real.sqrt z * Real.sqrt (2 ^ k))
      ≤ C₂ * (L : ℝ) ^ 4 * ((z : ℝ) / Real.sqrt (2 ^ k) + (z : ℝ) ^ (4 / 5 : ℝ) +
        Real.sqrt z * Real.sqrt (2 ^ k)) := by gcongr
    _ ≤ _ := by gcongr

/-- The frequencies `b/2^k` with `μ < k ≤ λ₀`, from P2. -/
theorem freq_high {C₂ : ℝ} (hP2 : P2K C₂) (hC₂ : 0 ≤ C₂) {L lam0 μ k y x b : ℕ}
    (hμk : μ < k) (hk : k ≤ lam0) (hyx : y ≤ x) (hx : x ≤ 2 ^ L) (hb : b % 2 = 1) :
    ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * ee ((b : ℝ) * u / 2 ^ k)‖ ≤
      2 * (C₂ * (L : ℝ) ^ 4 * (2 ^ L / Real.sqrt (2 ^ μ) + ((2 : ℝ) ^ L) ^ (4 / 5 : ℝ) +
        Real.sqrt (2 ^ L) * Real.sqrt (2 ^ lam0))) := by
  have hsplit := sum_Ioc_consecutive (fun u => (Λ u : ℂ) * ee ((b : ℝ) * u / 2 ^ k))
    (Nat.zero_le y) hyx
  rw [Ioc_zero_eq_Icc, Ioc_zero_eq_Icc] at hsplit
  rw [show ∑ u ∈ Ioc y x, (Λ u : ℂ) * ee ((b : ℝ) * u / 2 ^ k) =
    ∑ u ∈ Icc 1 x, (Λ u : ℂ) * ee ((b : ℝ) * u / 2 ^ k) -
      ∑ u ∈ Icc 1 y, (Λ u : ℂ) * ee ((b : ℝ) * u / 2 ^ k) by rw [← hsplit]; ring]
  refine (norm_sub_le _ _).trans ?_
  have h1 := freq_high_endpoint hP2 hC₂ hμk hk hx hb (L := L)
  have h2 := freq_high_endpoint hP2 hC₂ hμk hk (hyx.trans hx) hb (L := L)
  linarith

/-- **Lemma `lem:transfer2`, one frequency**: for `h < 2^{λ₀}` and `J = (y, x]`, `x ≤ 2^L`,
`|Σ_{u ∈ J} Λ(u) e(hu/2^{λ₀}) - ψ(J) E e(hV/2^{λ₀})| ≤ B`. -/
theorem transfer_freq {c₃ c₄ C C₂ : ℝ} (hPNT : PNT2K c₃ c₄ C) (hC : 0 ≤ C) (hc₃ : 0 < c₃)
    (hc₄ : 0 ≤ c₄) (hP2 : P2K C₂) (hC₂ : 0 ≤ C₂) {L lam0 μ y x h : ℕ} {B : ℝ}
    (hlam0 : 1 ≤ lam0) (hh : h < 2 ^ lam0) (hyx : y ≤ x) (hx : x ≤ 2 ^ L)
    (hμ : (2 : ℝ) ^ μ ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2)))
    (hB1 : 2 * L * Real.log 2 ≤ B)
    (hB2 : 2 ^ μ * (C * 2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) +
      7 * Real.sqrt (2 ^ L)) + L * Real.log 2 ≤ B)
    (hB3 : 2 * (C₂ * (L : ℝ) ^ 4 * (2 ^ L / Real.sqrt (2 ^ μ) + ((2 : ℝ) ^ L) ^ (4 / 5 : ℝ) +
        Real.sqrt (2 ^ L) * Real.sqrt (2 ^ lam0))) ≤ B) :
    ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * ee ((h : ℝ) * u / 2 ^ lam0) -
      (psiJ y x : ℂ) * EV lam0 (fun u => ee ((h : ℝ) * u / 2 ^ lam0))‖ ≤ B := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB0 : 0 ≤ B := le_trans (by positivity) hB1
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · have hEV : EV lam0 (fun u => ee (((0 : ℕ) : ℝ) * u / 2 ^ lam0)) = 1 := by
      unfold EV
      simp only [Nat.cast_zero, zero_mul, zero_div, ee_zero, sum_const, card_range,
        nsmul_eq_mul, mul_one]
      push_cast
      field_simp
    rw [hEV, mul_one, psiJ]
    push_cast
    simp only [zero_mul, zero_div, ee_zero, mul_one, sub_self, norm_zero]
    exact hB0
  obtain ⟨v, b, hbodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
  have hb : b % 2 = 1 := Nat.odd_iff.1 hbodd
  have hb1 : 1 ≤ b := by omega
  have hv : v < lam0 := by
    have : 2 ^ v < 2 ^ lam0 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hb1) hh
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  set k := lam0 - v with hkdef
  have hfun : (fun u : ℕ => ee (((2 ^ v * b : ℕ) : ℝ) * u / 2 ^ lam0)) =
      fun u : ℕ => ee ((b : ℝ) * u / 2 ^ k) := by
    funext u
    congr 1
    have : (2 : ℝ) ^ lam0 = 2 ^ v * 2 ^ k := by rw [← pow_add, hkdef, Nat.add_sub_cancel' hv.le]
    rw [this]; push_cast; field_simp
  have hEV := EV_ee (lam0 := lam0) hb hv
  rw [← hkdef] at hEV
  rw [hfun, hEV]
  have hfun' : ∑ u ∈ Ioc y x, (Λ u : ℂ) * ee (((2 ^ v * b : ℕ) : ℝ) * u / 2 ^ lam0) =
      ∑ u ∈ Ioc y x, (Λ u : ℂ) * ee ((b : ℝ) * u / 2 ^ k) := by
    refine sum_congr rfl fun u _ => ?_
    rw [show ee (((2 ^ v * b : ℕ) : ℝ) * u / 2 ^ lam0) = ee ((b : ℝ) * u / 2 ^ k) from
      congrFun hfun u]
  rw [hfun']
  split_ifs with hk1
  · rw [hk1, mul_neg, mul_one, sub_neg_eq_add]
    exact (freq_k1 hx hb).trans hB1
  · rw [mul_zero, sub_zero]
    rcases Nat.lt_or_ge μ k with hμk | hμk
    · exact (freq_high hP2 hC₂ hμk (by omega) hyx hx hb).trans hB3
    · have hk2 : 2 ≤ k := by omega
      have hkq : (2 : ℝ) ^ k ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2)) :=
        (pow_le_pow_right₀ (by norm_num) hμk).trans hμ
      refine (freq_mid hPNT hC hc₃ hc₄ hk2 hkq hyx hx hb).trans (le_trans ?_ hB2)
      have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hμk
      have hE : 0 ≤ C * 2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) +
        7 * Real.sqrt (2 ^ L) := by positivity
      nlinarith

/-- `E` is linear. -/
theorem EV_sum {lam0 N : ℕ} (c : ℕ → ℂ) (φ : ℕ → ℕ → ℂ) :
    EV lam0 (fun u => ∑ h ∈ range N, c h * φ h u) = ∑ h ∈ range N, c h * EV lam0 (φ h) := by
  unfold EV
  rw [mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  exact sum_congr rfl fun w _ => by ring

/-- **Lemma `lem:transfer2`**: for `F` with an expansion modulo `2^{λ₀}` of norm `M`,
`|Σ_{u ∈ J} Λ(u) F(u) - ψ(J) E F(V)| ≤ M B`. -/
theorem transfer {c₃ c₄ C C₂ : ℝ} (hPNT : PNT2K c₃ c₄ C) (hC : 0 ≤ C) (hc₃ : 0 < c₃)
    (hc₄ : 0 ≤ c₄) (hP2 : P2K C₂) (hC₂ : 0 ≤ C₂) {L lam0 μ y x : ℕ} {B M : ℝ}
    (hlam0 : 1 ≤ lam0) (hyx : y ≤ x) (hx : x ≤ 2 ^ L)
    (hμ : (2 : ℝ) ^ μ ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2)))
    (hB1 : 2 * L * Real.log 2 ≤ B)
    (hB2 : 2 ^ μ * (C * 2 ^ L * Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) +
      7 * Real.sqrt (2 ^ L)) + L * Real.log 2 ≤ B)
    (hB3 : 2 * (C₂ * (L : ℝ) ^ 4 * (2 ^ L / Real.sqrt (2 ^ μ) + ((2 : ℝ) ^ L) ^ (4 / 5 : ℝ) +
        Real.sqrt (2 ^ L) * Real.sqrt (2 ^ lam0))) ≤ B)
    {F : ℕ → ℂ} (hF : HasExp (2 ^ lam0) F M) :
    ‖∑ u ∈ Ioc y x, (Λ u : ℂ) * F u - (psiJ y x : ℂ) * EV lam0 F‖ ≤ M * B := by
  obtain ⟨c, hc, hn⟩ := hF
  have hFeq : F = fun u : ℕ => ∑ h ∈ range (2 ^ lam0), c h * ee ((h : ℝ) * u / (2 ^ lam0 : ℕ)) :=
    funext hc
  have hB0 : 0 ≤ B := le_trans (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity) hB1
  rw [hFeq, EV_sum]
  have hcast : ∀ h u : ℕ, ee ((h : ℝ) * u / ((2 ^ lam0 : ℕ) : ℝ)) = ee ((h : ℝ) * u / 2 ^ lam0) := by
    intro h u; push_cast; rfl
  simp_rw [hcast]
  rw [show ∑ u ∈ Ioc y x, (Λ u : ℂ) * ∑ h ∈ range (2 ^ lam0), c h * ee ((h : ℝ) * u / 2 ^ lam0) -
      (psiJ y x : ℂ) * ∑ h ∈ range (2 ^ lam0), c h * EV lam0 (fun u => ee ((h : ℝ) * u / 2 ^ lam0)) =
      ∑ h ∈ range (2 ^ lam0), c h * (∑ u ∈ Ioc y x, (Λ u : ℂ) * ee ((h : ℝ) * u / 2 ^ lam0) -
        (psiJ y x : ℂ) * EV lam0 (fun u => ee ((h : ℝ) * u / 2 ^ lam0))) by
    simp_rw [mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm]
    congr 1
    · refine sum_congr rfl fun h _ => sum_congr rfl fun u _ => by ring
    · refine sum_congr rfl fun h _ => by ring]
  calc ‖∑ h ∈ range (2 ^ lam0), c h * (∑ u ∈ Ioc y x, (Λ u : ℂ) * ee ((h : ℝ) * u / 2 ^ lam0) -
        (psiJ y x : ℂ) * EV lam0 (fun u => ee ((h : ℝ) * u / 2 ^ lam0)))‖
      ≤ ∑ h ∈ range (2 ^ lam0), ‖c h‖ * B := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (transfer_freq hPNT hC hc₃ hc₄ hP2 hC₂ hlam0
          (mem_range.1 hh) hyx hx hμ hB1 hB2 hB3) (norm_nonneg _)
    _ = (∑ h ∈ range (2 ^ lam0), ‖c h‖) * B := by rw [sum_mul]
    _ ≤ M * B := mul_le_mul_of_nonneg_right hn hB0

end DigitSums

#print axioms DigitSums.transfer
#print axioms DigitSums.pnt_interval
