import DigitSums.TheoremRAsymp

/-!
# Paper III, Theorem R: the final assembly

The errors of `theoremR_core` are `o(2^L/√L)`. The `E_J` term, the moment terms and the prime
powers are bounded by one of two shapes: `A 2^m e^{d (log L)^2} L^k 2^L e^{-c√L}` with
`m = O((log L)^3)` (`small_mu_X`), or `A 2^q e^{d (log L)^2} L^k 2^L / √(2^m)` with
`m ≥ (log L)^3` and `4q ≤ m + 3` (`small_cubic_X`); the window term by `(log L)^4/√L → 0`
(`err2`); the cosh term, the large frequencies and the tail by `A 2^L L^{-p}`, `p > 1/2`
(`err_rpow`). Each is eventually at most `ε 2^L/√L`.
-/

namespace DigitSums

open Filter Topology Real Finset ArithmeticFunction

/-- `1 ≤ log L` for `L ≥ 3`. -/
theorem one_le_log_of_three_le {L : ℕ} (hL : 3 ≤ L) : 1 ≤ Real.log L := by
  have h3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem two_pow_eq_exp (m : ℕ) : (2 : ℝ) ^ m = Real.exp (m * Real.log 2) := by
  rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]

theorem natCast_pow_eq_exp {L : ℕ} (hL : 1 ≤ L) (k : ℕ) :
    (L : ℝ) ^ k = Real.exp (k * Real.log L) := by
  rw [Real.exp_natCast_mul, Real.exp_log (Nat.cast_pos.2 (by omega))]

theorem sqrt_exp_eq (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  rw [show Real.exp x = Real.exp (x / 2) ^ 2 by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring]
  exact Real.sqrt_sq (Real.exp_pos _).le

theorem tendsto_sqrt_natCast : Tendsto (fun L : ℕ => Real.sqrt L) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop |>.congr
    fun L => by simp [Real.sqrt_eq_rpow]

/-- `A e^{a + b (log L)^3 - c√L} ≤ ε` eventually, for `c > 0`. -/
theorem small_exp_sqrt (A a b c ε : ℝ) (hA : 0 ≤ A) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, A * Real.exp (a + b * Real.log L ^ 3 - c * Real.sqrt L) ≤ ε := by
  have h1 := tendsto_logrpow_div_rpow 3 (s := 1 / 2) (by norm_num)
  have hk : 0 < c / 2 / (|b| + 1) := by positivity
  have hA1 : 0 < A + 1 := by linarith
  filter_upwards [eventually_le_of_tendsto_zero h1 hk,
    tendsto_sqrt_natCast.eventually_ge_atTop (2 * (a - Real.log (ε / (A + 1))) / c),
    eventually_ge_atTop 1] with L h1L h2L hL1
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hLpos
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hcube : |b| * Real.log L ^ 3 ≤ c / 2 * Real.sqrt L := by
    have e : Real.log L ^ (3 : ℝ) / (L : ℝ) ^ (1 / 2 : ℝ) = Real.log L ^ 3 / Real.sqrt L := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e, div_le_iff₀ hsL] at h1L
    have hu : 0 ≤ Real.log L ^ 3 := by positivity
    calc |b| * Real.log L ^ 3 ≤ (|b| + 1) * Real.log L ^ 3 := by nlinarith
      _ ≤ (|b| + 1) * (c / 2 / (|b| + 1) * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left h1L (by positivity)
      _ = c / 2 * Real.sqrt L := by field_simp
  have hb : b * Real.log L ^ 3 ≤ |b| * Real.log L ^ 3 :=
    mul_le_mul_of_nonneg_right (le_abs_self b) (by positivity)
  have hexp : Real.exp (a + b * Real.log L ^ 3 - c * Real.sqrt L) ≤ ε / (A + 1) := by
    rw [← Real.exp_log (by positivity : 0 < ε / (A + 1))]
    apply Real.exp_le_exp.2
    have h2 := (div_le_iff₀ hc).1 h2L
    linarith [mul_comm (Real.sqrt L) c]
  calc A * Real.exp (a + b * Real.log L ^ 3 - c * Real.sqrt L)
      ≤ (A + 1) * Real.exp (a + b * Real.log L ^ 3 - c * Real.sqrt L) := by
        nlinarith [Real.exp_pos (a + b * Real.log L ^ 3 - c * Real.sqrt L)]
    _ ≤ (A + 1) * (ε / (A + 1)) := mul_le_mul_of_nonneg_left hexp hA1.le
    _ = ε := by field_simp

/-- `A e^{a + d (log L)^2 - e (log L)^3} ≤ ε` eventually, for `e > 0`. -/
theorem small_exp_cubic (A a d e ε : ℝ) (hA : 0 ≤ A) (he : 0 < e) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, A * Real.exp (a + d * Real.log L ^ 2 - e * Real.log L ^ 3) ≤ ε := by
  have hA1 : 0 < A + 1 := by linarith
  filter_upwards [eventually_cubic d (a - Real.log (ε / (A + 1))) e he] with L hL
  have hexp : Real.exp (a + d * Real.log L ^ 2 - e * Real.log L ^ 3) ≤ ε / (A + 1) := by
    rw [← Real.exp_log (by positivity : 0 < ε / (A + 1))]
    exact Real.exp_le_exp.2 (by linarith)
  calc A * Real.exp (a + d * Real.log L ^ 2 - e * Real.log L ^ 3)
      ≤ (A + 1) * Real.exp (a + d * Real.log L ^ 2 - e * Real.log L ^ 3) := by
        nlinarith [Real.exp_pos (a + d * Real.log L ^ 2 - e * Real.log L ^ 3)]
    _ ≤ (A + 1) * (ε / (A + 1)) := mul_le_mul_of_nonneg_left hexp hA1.le
    _ = ε := by field_simp

/-- `A 2^m e^{d (log L)^2} L^k e^{-c√L} ≤ ε` eventually, if `m ≤ a + b (log L)^3` eventually. -/
theorem small_mu {m : ℕ → ℕ} {a b : ℝ} (hm : ∀ᶠ L : ℕ in atTop, (m L : ℝ) ≤ a + b * Real.log L ^ 3)
    (A d c ε : ℝ) (k : ℕ) (hA : 0 ≤ A) (hd : 0 ≤ d) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, A * 2 ^ m L * Real.exp (d * Real.log L ^ 2) * (L : ℝ) ^ k *
      Real.exp (-(c * Real.sqrt L)) ≤ ε := by
  filter_upwards [hm, small_exp_sqrt A (Real.log 2 * a) (Real.log 2 * b + d + k) c ε hA hc hε,
    eventually_ge_atTop 3] with L hmL hS hL3
  have hu := one_le_log_of_three_le hL3
  have hu2 : Real.log L ^ 2 ≤ Real.log L ^ 3 := by nlinarith
  have hu1 : Real.log L ≤ Real.log L ^ 3 := by nlinarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [two_pow_eq_exp, natCast_pow_eq_exp (by omega)]
  have e : A * Real.exp (m L * Real.log 2) * Real.exp (d * Real.log L ^ 2) *
      Real.exp (k * Real.log L) * Real.exp (-(c * Real.sqrt L)) =
      A * Real.exp (m L * Real.log 2 + d * Real.log L ^ 2 + k * Real.log L +
        -(c * Real.sqrt L)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
  rw [e]
  refine le_trans ?_ hS
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.2
  have h1 : (m L : ℝ) * Real.log 2 ≤ (a + b * Real.log L ^ 3) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hmL hl2.le
  have h2 : d * Real.log L ^ 2 ≤ d * Real.log L ^ 3 := mul_le_mul_of_nonneg_left hu2 hd
  have h3 : (k : ℝ) * Real.log L ≤ k * Real.log L ^ 3 :=
    mul_le_mul_of_nonneg_left hu1 (Nat.cast_nonneg k)
  linarith

/-- `A 2^q e^{d (log L)^2} L^k / √(2^m) ≤ ε` eventually, if `(log L)^3 ≤ m` and `4q ≤ m + 3`
eventually. -/
theorem small_cubic {m q : ℕ → ℕ} (hm : ∀ᶠ L : ℕ in atTop, Real.log L ^ 3 ≤ m L)
    (hq : ∀ᶠ L : ℕ in atTop, 4 * q L ≤ m L + 3) (A d ε : ℝ) (k : ℕ) (hA : 0 ≤ A) (_hd : 0 ≤ d)
    (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, A * 2 ^ q L * Real.exp (d * Real.log L ^ 2) * (L : ℝ) ^ k /
      Real.sqrt (2 ^ m L) ≤ ε := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [hm, hq, small_exp_cubic A (3 / 4 * Real.log 2) (d + k) (Real.log 2 / 4) ε hA
    (by positivity) hε, eventually_ge_atTop 3] with L hmL hqL hS hL3
  have hu := one_le_log_of_three_le hL3
  have hu2 : Real.log L ≤ Real.log L ^ 2 := by nlinarith
  rw [two_pow_eq_exp, two_pow_eq_exp, sqrt_exp_eq, natCast_pow_eq_exp (by omega)]
  have e : A * Real.exp (q L * Real.log 2) * Real.exp (d * Real.log L ^ 2) *
      Real.exp (k * Real.log L) / Real.exp (m L * Real.log 2 / 2) =
      A * Real.exp (q L * Real.log 2 + d * Real.log L ^ 2 + k * Real.log L -
        m L * Real.log 2 / 2) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_add]; ring
  rw [e]
  refine le_trans ?_ hS
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.2
  have hqR : ((4 * q L : ℕ) : ℝ) ≤ ((m L + 3 : ℕ) : ℝ) := by exact_mod_cast hqL
  push_cast at hqR
  have h1 := mul_le_mul_of_nonneg_right hqR hl2.le
  have h2 := mul_le_mul_of_nonneg_right hmL hl2.le
  have h3 : (k : ℝ) * Real.log L ≤ k * Real.log L ^ 2 :=
    mul_le_mul_of_nonneg_left hu2 (Nat.cast_nonneg k)
  linarith

/-- `P L E ≤ ε` gives `P 2^L E ≤ ε 2^L/√L`. -/
theorem le_eps_X {P E ε : ℝ} {L : ℕ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hL1 : 1 ≤ L)
    (h : P * L * E ≤ ε) : P * 2 ^ L * E ≤ ε * (2 ^ L / Real.sqrt L) := by
  have hs1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.2 (by exact_mod_cast hL1)
  calc P * 2 ^ L * E ≤ P * 2 ^ L * E * Real.sqrt L := le_mul_of_one_le_right (by positivity) hs1
    _ = P * L * E * (2 ^ L / Real.sqrt L) := by
        rw [show P * L * E * (2 ^ L / Real.sqrt L) =
          P * 2 ^ L * E * ((L : ℝ) / Real.sqrt L) by ring,
          Real.div_sqrt]
    _ ≤ ε * (2 ^ L / Real.sqrt L) := mul_le_mul_of_nonneg_right h (by positivity)

/-- `P L / M ≤ ε` gives `P 2^L / M ≤ ε 2^L/√L`. -/
theorem le_eps_X' {P M ε : ℝ} {L : ℕ} (hP : 0 ≤ P) (hM : 0 < M) (hL1 : 1 ≤ L)
    (h : P * L / M ≤ ε) : P * 2 ^ L / M ≤ ε * (2 ^ L / Real.sqrt L) := by
  have hs1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.2 (by exact_mod_cast hL1)
  calc P * 2 ^ L / M ≤ P * 2 ^ L / M * Real.sqrt L := le_mul_of_one_le_right (by positivity) hs1
    _ = P * L / M * (2 ^ L / Real.sqrt L) := by
        rw [show P * L / M * (2 ^ L / Real.sqrt L) =
          P * 2 ^ L / M * ((L : ℝ) / Real.sqrt L) by ring,
          Real.div_sqrt]
    _ ≤ ε * (2 ^ L / Real.sqrt L) := mul_le_mul_of_nonneg_right h (by positivity)

/-- The `X`-normalized form of `small_mu`: `A 2^m e^{d(log L)^2} L^k 2^L e^{-c√L} ≤ ε 2^L/√L`. -/
theorem small_mu_X {m : ℕ → ℕ} {a b : ℝ}
    (hm : ∀ᶠ L : ℕ in atTop, (m L : ℝ) ≤ a + b * Real.log L ^ 3)
    (A d c ε : ℝ) (k : ℕ) (hA : 0 ≤ A) (hd : 0 ≤ d) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, A * 2 ^ m L * Real.exp (d * Real.log L ^ 2) * (L : ℝ) ^ k * 2 ^ L *
      Real.exp (-(c * Real.sqrt L)) ≤ ε * (2 ^ L / Real.sqrt L) := by
  filter_upwards [small_mu hm A d c ε (k + 1) hA hd hc hε, eventually_ge_atTop 1] with L h hL1
  apply le_eps_X (by positivity) (Real.exp_pos _).le hL1
  rw [show A * 2 ^ m L * Real.exp (d * Real.log L ^ 2) * (L : ℝ) ^ k * L *
    Real.exp (-(c * Real.sqrt L)) =
    A * 2 ^ m L * Real.exp (d * Real.log L ^ 2) * (L : ℝ) ^ (k + 1) *
    Real.exp (-(c * Real.sqrt L)) by ring]
  exact h

/-- The `X`-normalized form of `small_cubic`: `A 2^q e^{d(log L)^2} L^k 2^L/√(2^m) ≤ ε 2^L/√L`. -/
theorem small_cubic_X {m q : ℕ → ℕ} (hm : ∀ᶠ L : ℕ in atTop, Real.log L ^ 3 ≤ m L)
    (hq : ∀ᶠ L : ℕ in atTop, 4 * q L ≤ m L + 3) (A d ε : ℝ) (k : ℕ) (hA : 0 ≤ A) (hd : 0 ≤ d)
    (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, A * 2 ^ q L * Real.exp (d * Real.log L ^ 2) * (L : ℝ) ^ k * 2 ^ L /
      Real.sqrt (2 ^ m L) ≤ ε * (2 ^ L / Real.sqrt L) := by
  filter_upwards [small_cubic hm hq A d ε (k + 1) hA hd hε, eventually_ge_atTop 1] with L h hL1
  apply le_eps_X' (by positivity) (Real.sqrt_pos.2 (by positivity)) hL1
  rw [show A * 2 ^ q L * Real.exp (d * Real.log L ^ 2) * (L : ℝ) ^ k * L =
    A * 2 ^ q L * Real.exp (d * Real.log L ^ 2) * (L : ℝ) ^ (k + 1) by ring]
  exact h

/-! ### The parameters and the bounds on `B`, `E_J` and the polynomial factor -/

/-- `μ = 8^j (⌈(log L)^3⌉₊ + w + 8)`. -/
noncomputable def muF (w j L : ℕ) : ℕ := 8 ^ j * (⌈Real.log L ^ 3⌉₊ + w + 8)

/-- `K = ⌈C_K log L⌉₊ + 1`. -/
noncomputable def KF (CK : ℝ) (L : ℕ) : ℕ := ⌈CK * Real.log L⌉₊ + 1

/-- `η = K₂ √(log L / L)`. -/
noncomputable def etaF (K₂ : ℝ) (L : ℕ) : ℝ := K₂ * Real.sqrt (Real.log L / L)

/-- The transfer constant `B` of `theoremR_core`. -/
noncomputable def BF (C₂ C c₄ : ℝ) (L μ : ℕ) : ℝ :=
  max (max (2 * L * Real.log 2) (2 ^ μ * (C * 2 ^ L *
    Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) + 7 * Real.sqrt (2 ^ L)) + L * Real.log 2))
    (2 * (C₂ * (L : ℝ) ^ 4 * (2 ^ L / Real.sqrt (2 ^ μ) + ((2 : ℝ) ^ L) ^ (4 / 5 : ℝ) +
      Real.sqrt (2 ^ L) * Real.sqrt (2 ^ (L - μ)))))

theorem muF_ge (w j L : ℕ) : Real.log L ^ 3 ≤ muF w j L := by
  unfold muF
  have h1 := Nat.le_ceil (Real.log L ^ 3)
  have h2 : ⌈Real.log L ^ 3⌉₊ ≤ 8 ^ j * (⌈Real.log L ^ 3⌉₊ + w + 8) :=
    le_trans (by omega : ⌈Real.log L ^ 3⌉₊ ≤ ⌈Real.log L ^ 3⌉₊ + w + 8)
      (Nat.le_mul_of_pos_left _ (by positivity))
  have h3 : (⌈Real.log L ^ 3⌉₊ : ℝ) ≤ ((8 ^ j * (⌈Real.log L ^ 3⌉₊ + w + 8) : ℕ) : ℝ) := by
    exact_mod_cast h2
  linarith

theorem muF_le (w j : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (muF w j L : ℝ) ≤ 8 ^ j * (Real.log L ^ 3 + w + 9) := by
  unfold muF
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log L ^ 3)
  push_cast
  have : (0 : ℝ) ≤ 8 ^ j := by positivity
  nlinarith

theorem eight_le_muF (w j L : ℕ) : 8 ≤ muF w j L := by
  unfold muF
  exact le_trans (by omega : 8 ≤ ⌈Real.log L ^ 3⌉₊ + w + 8)
    (Nat.le_mul_of_pos_left _ (by positivity))

/-- `1 ≤ 2^L e^{-c√L}`, `√(2^L) ≤ 2^L e^{-c√L}` and `(2^L)^{4/5} ≤ 2^L e^{-c√L}` for
`0 ≤ c ≤ log 2 / 5`. -/
theorem X_facts {c : ℝ} (hc : 0 ≤ c) (hc5 : c ≤ Real.log 2 / 5) {L : ℕ} (hL : 1 ≤ L) :
    1 ≤ 2 ^ L * Real.exp (-(c * Real.sqrt L)) ∧
    Real.sqrt (2 ^ L) ≤ 2 ^ L * Real.exp (-(c * Real.sqrt L)) ∧
    ((2 : ℝ) ^ L) ^ (4 / 5 : ℝ) ≤ 2 ^ L * Real.exp (-(c * Real.sqrt L)) := by
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hs1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.2 hLR
  have hss := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ L)
  have hsL : Real.sqrt L ≤ L := by nlinarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcs : c * Real.sqrt L ≤ Real.log 2 / 5 * L :=
    calc c * Real.sqrt L ≤ Real.log 2 / 5 * Real.sqrt L :=
          mul_le_mul_of_nonneg_right hc5 (Real.sqrt_nonneg _)
      _ ≤ Real.log 2 / 5 * L := mul_le_mul_of_nonneg_left hsL (by positivity)
  rw [two_pow_eq_exp, ← Real.exp_add, sqrt_exp_eq, ← Real.exp_mul]
  refine ⟨Real.one_le_exp (by nlinarith), Real.exp_le_exp.2 (by nlinarith),
    Real.exp_le_exp.2 (by nlinarith)⟩

theorem exp_c4_le {c c₄ : ℝ} (hc4 : c ≤ c₄ * Real.sqrt (Real.log 2 / 2)) (L : ℕ) :
    Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2))) ≤ Real.exp (-(c * Real.sqrt L)) := by
  apply Real.exp_le_exp.2
  rw [show (L : ℝ) * Real.log 2 / 2 = L * (Real.log 2 / 2) by ring,
    Real.sqrt_mul (Nat.cast_nonneg L)]
  have := mul_le_mul_of_nonneg_right hc4 (Real.sqrt_nonneg (L : ℝ))
  linarith

/-- `E_J ≤ (2C + 15) L 2^L e^{-c√L}`. -/
theorem EJq_le {C c₄ c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hc5 : c ≤ Real.log 2 / 5)
    (hc4 : c ≤ c₄ * Real.sqrt (Real.log 2 / 2)) {L : ℕ} (hL : 1 ≤ L) :
    EJq L C c₄ ≤ (2 * C + 15) * L * (2 ^ L * Real.exp (-(c * Real.sqrt L))) := by
  obtain ⟨h1, h2, -⟩ := X_facts hc hc5 hL
  have h4 := exp_c4_le hc4 L
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold EJq
  set E := Real.exp (-(c * Real.sqrt L))
  set e4 := Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2)))
  set X : ℝ := 2 ^ L
  have hX : 0 ≤ X := by positivity
  have hXE : 0 ≤ X * E := by positivity
  have a1 : C * X * e4 ≤ C * L * (X * E) := by
    have := mul_le_mul_of_nonneg_left h4 (mul_nonneg hC hX)
    have : C * (X * E) * 1 ≤ C * (X * E) * L := mul_le_mul_of_nonneg_left hLR (mul_nonneg hC hXE)
    linarith
  have a2 : 7 * Real.sqrt X ≤ 7 * L * (X * E) := by nlinarith
  have a3 : L * Real.log 2 ≤ L * (X * E) := by nlinarith
  nlinarith

/-- `B ≤ (C + 10 + 2C₂) 2^μ L⁴ 2^L e^{-c√L} + 4C₂ L⁴ 2^L / √(2^μ)`. -/
theorem BF_le {C₂ C c₄ c : ℝ} (hC₂ : 0 ≤ C₂) (hC : 0 ≤ C) (hc : 0 ≤ c) (hc5 : c ≤ Real.log 2 / 5)
    (hc4 : c ≤ c₄ * Real.sqrt (Real.log 2 / 2)) {L μ : ℕ} (hL : 1 ≤ L) (hμL : μ ≤ L) :
    BF C₂ C c₄ L μ ≤ (C + 10 + 2 * C₂) * 2 ^ μ * (L : ℝ) ^ 4 * 2 ^ L *
        Real.exp (-(c * Real.sqrt L)) + 4 * C₂ * (L : ℝ) ^ 4 * 2 ^ L / Real.sqrt (2 ^ μ) := by
  obtain ⟨h1, h2, h3⟩ := X_facts hc hc5 hL
  have h4 := exp_c4_le hc4 L
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < Real.sqrt ((2 : ℝ) ^ μ) := Real.sqrt_pos.2 (by positivity)
  have hsq : Real.sqrt (2 ^ L) * Real.sqrt (2 ^ (L - μ)) = (2 : ℝ) ^ L / Real.sqrt (2 ^ μ) := by
    rw [eq_div_iff hpos.ne', mul_assoc, ← Real.sqrt_mul (by positivity), ← pow_add,
      Nat.sub_add_cancel hμL, Real.mul_self_sqrt (by positivity)]
  unfold BF
  rw [hsq]
  set E := Real.exp (-(c * Real.sqrt L))
  set e4 := Real.exp (-(c₄ * Real.sqrt (L * Real.log 2 / 2)))
  set X : ℝ := 2 ^ L
  set M : ℝ := 2 ^ μ
  set Q := X / Real.sqrt M
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hL4 : (L : ℝ) ≤ (L : ℝ) ^ 4 := by
    calc (L : ℝ) = L ^ 1 := (pow_one _).symm
      _ ≤ L ^ 4 := pow_le_pow_right₀ hLR (by norm_num)
  have hL41 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ hLR
  have hX : 0 ≤ X := by positivity
  have hQ : 0 ≤ Q := by positivity
  set P := M * (L : ℝ) ^ 4 * (X * E) with hP
  have hMXE : 1 ≤ M * (X * E) := one_le_mul_of_one_le_of_one_le hM1 h1
  have hP1 : (L : ℝ) ^ 4 ≤ P := by
    rw [hP, show M * (L : ℝ) ^ 4 * (X * E) = (L : ℝ) ^ 4 * (M * (X * E)) by ring]
    exact le_mul_of_one_le_right (by positivity) hMXE
  have hP2 : M * (X * E) ≤ P := by
    rw [hP, show M * (L : ℝ) ^ 4 * (X * E) = M * (X * E) * (L : ℝ) ^ 4 by ring]
    exact le_mul_of_one_le_right (by positivity) hL41
  have hP3 : M * (L : ℝ) ^ 4 * (X * E) ≤ P := le_of_eq rfl
  have hRHS : (C + 10 + 2 * C₂) * M * (L : ℝ) ^ 4 * X * E + 4 * C₂ * (L : ℝ) ^ 4 * X / Real.sqrt M =
      (C + 10 + 2 * C₂) * P + 4 * C₂ * (L : ℝ) ^ 4 * Q := by rw [hP]; ring
  rw [hRHS]
  have hQ' : 0 ≤ 4 * C₂ * (L : ℝ) ^ 4 * Q := by positivity
  have hP0 : 0 ≤ P := by positivity
  refine max_le (max_le ?_ ?_) ?_
  · -- `2 L log 2 ≤ 2P`
    have : (L : ℝ) * Real.log 2 ≤ L := by nlinarith
    nlinarith
  · -- `M (C X e4 + 7√X) + L log 2 ≤ (C + 8) P`
    have b1 : M * (C * X * e4) ≤ C * P := by
      have := mul_le_mul_of_nonneg_left h4 (mul_nonneg hC hX)
      have : M * (C * X * e4) ≤ C * (M * (X * E)) := by nlinarith
      nlinarith
    have b2 : M * (7 * Real.sqrt X) ≤ 7 * P := by nlinarith
    have b3 : (L : ℝ) * Real.log 2 ≤ P := by nlinarith
    nlinarith
  · -- `2C₂L⁴(2Q + X^{4/5}) ≤ 4C₂L⁴Q + 2C₂ P`
    have : (L : ℝ) ^ 4 * X ^ (4 / 5 : ℝ) ≤ P := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 4)
      have : (L : ℝ) ^ 4 * (X * E) ≤ P := by
        rw [hP, show M * (L : ℝ) ^ 4 * (X * E) = (L : ℝ) ^ 4 * (X * E) * M by ring]
        exact le_mul_of_one_le_right (by positivity) hM1
      linarith
    nlinarith

/-- `(L+2)^w (2K+1) max(1, z)^{2K} ≤ 3^w (2C_K + 5) L^{w+1} e^{(6C_K+12)(log L)^2}`. -/
theorem poly_factor_le {L w K lam0 : ℕ} {CK η : ℝ} (hL : 38 ≤ L) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hK : (K : ℝ) ≤ CK * Real.log L + 2) (hCK : 0 ≤ CK) (hlam : lam0 ≤ L) :
    ((L : ℝ) + 2) ^ w * (2 * K + 1) *
      max 1 (2 * Real.pi * (2 * η) * ((L : ℝ) * ((lam0 : ℕ) + 2))) ^ (2 * K) ≤
    3 ^ w * (2 * CK + 5) * ((L : ℝ) ^ (w + 1) * Real.exp ((6 * CK + 12) * Real.log L ^ 2)) := by
  have hLR : (38 : ℝ) ≤ L := by exact_mod_cast hL
  have hu := one_le_log_of_three_le (by omega : 3 ≤ L)
  have hlogL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlamR : (lam0 : ℝ) ≤ L := by exact_mod_cast hlam
  have hpi := Real.pi_lt_d2
  have h1 : ((L : ℝ) + 2) ^ w ≤ 3 ^ w * (L : ℝ) ^ w := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) w
  have h2 : (2 * K + 1 : ℝ) ≤ (2 * CK + 5) * L := by nlinarith
  set z := 2 * Real.pi * (2 * η) * ((L : ℝ) * ((lam0 : ℕ) + 2)) with hz
  have hz0 : 0 ≤ z := by positivity
  have hzL : z ≤ (L : ℝ) ^ 3 := by
    have e1 : 2 * Real.pi * (2 * η) ≤ 4 * 3.15 := by nlinarith [Real.pi_pos]
    have e2 : (L : ℝ) * ((lam0 : ℕ) + 2) ≤ L * (L + 2) := by nlinarith
    have hL0 : (0 : ℝ) ≤ L := by linarith
    have e3 : (4 * 3.15) * ((L : ℝ) * (L + 2)) ≤ (L : ℝ) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg hL0 hL0) (sub_nonneg.2 hLR),
        mul_nonneg hL0 (sub_nonneg.2 hLR)]
    calc z ≤ (4 * 3.15) * ((L : ℝ) * (L + 2)) :=
          mul_le_mul e1 e2 (by positivity) (by norm_num)
      _ ≤ _ := e3
  have hM : max 1 z ≤ (L : ℝ) ^ 3 := max_le (one_le_pow₀ (by linarith)) hzL
  have h3 : max 1 z ^ (2 * K) ≤ Real.exp ((6 * CK + 12) * Real.log L ^ 2) := by
    calc max 1 z ^ (2 * K) ≤ ((L : ℝ) ^ 3) ^ (2 * K) :=
          pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hM _
      _ = Real.exp ((6 * K : ℕ) * Real.log L) := by
          rw [← pow_mul, natCast_pow_eq_exp (by omega)]; congr 2; push_cast; ring
      _ ≤ Real.exp ((6 * CK + 12) * Real.log L ^ 2) := by
          apply Real.exp_le_exp.2
          push_cast
          nlinarith
  calc ((L : ℝ) + 2) ^ w * (2 * K + 1) * max 1 z ^ (2 * K)
      ≤ (3 ^ w * (L : ℝ) ^ w) * ((2 * CK + 5) * L) * Real.exp ((6 * CK + 12) * Real.log L ^ 2) :=
        mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
          (by positivity)
    _ = _ := by ring

/-! ### The conditions on the parameters, eventually in `L` -/

theorem q_le_cubic (w j : ℕ) : ∀ᶠ L : ℕ in atTop,
    (((muF w j L + 3) / 4 : ℕ) : ℝ) ≤ 8 ^ j * (w + 9) + 8 ^ j * Real.log L ^ 3 := by
  filter_upwards [eventually_ge_atTop 1] with L hL
  have h := muF_le w j hL
  have h8 := eight_le_muF w j L
  have h1 : (muF w j L + 3) / 4 ≤ muF w j L := by omega
  have h2 : (((muF w j L + 3) / 4 : ℕ) : ℝ) ≤ muF w j L := by exact_mod_cast h1
  linarith

theorem qmu_le_cubic (w j : ℕ) : ∀ᶠ L : ℕ in atTop,
    (((muF w j L + 3) / 4 + muF w j L : ℕ) : ℝ) ≤
      2 * 8 ^ j * (w + 9) + 2 * 8 ^ j * Real.log L ^ 3 := by
  filter_upwards [eventually_ge_atTop 1] with L hL
  have h := muF_le w j hL
  have h8 := eight_le_muF w j L
  have h1 : (muF w j L + 3) / 4 + muF w j L ≤ 2 * muF w j L := by omega
  have h2 : (((muF w j L + 3) / 4 + muF w j L : ℕ) : ℝ) ≤ ((2 * muF w j L : ℕ) : ℝ) := by
    exact_mod_cast h1
  push_cast at h2 ⊢
  linarith

/-- `(log L)^r / √L ≤ δ` eventually, with natural powers. -/
theorem eventually_logpow_div_sqrt (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, Real.log L ^ r / Real.sqrt L ≤ δ := by
  filter_upwards [eventually_le_of_tendsto_zero (tendsto_logrpow_div_rpow r (s := 1 / 2)
    (by norm_num)) hδ] with L h
  rwa [Real.rpow_natCast, ← Real.sqrt_eq_rpow] at h

/-- `(log L)^r / L ≤ δ` eventually. -/
theorem eventually_logpow_div (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, Real.log L ^ r / L ≤ δ := by
  filter_upwards [eventually_le_of_tendsto_zero (tendsto_logrpow_div_rpow r (s := 1)
    one_pos) hδ] with L h
  rwa [Real.rpow_natCast, Real.rpow_one] at h

/-- `4μ + 4w + 2 ≤ L` eventually. -/
theorem muF_small (w j : ℕ) : ∀ᶠ L : ℕ in atTop, 4 * muF w j L + 4 * w + 2 ≤ L := by
  have h8 : (0 : ℝ) < 8 ^ j := by positivity
  filter_upwards [eventually_logpow_div 3 (by positivity : (0 : ℝ) < 1 / (8 * 8 ^ j)),
    eventually_ge_atTop (2 * (4 * 8 ^ j * (w + 9) + 4 * w + 2)), eventually_ge_atTop 1]
    with L h1 h2 hL1
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hmu := muF_le w j hL1
  rw [div_le_iff₀ hLpos] at h1
  have h2R : ((2 * (4 * 8 ^ j * (w + 9) + 4 * w + 2) : ℕ) : ℝ) ≤ L := by exact_mod_cast h2
  push_cast at h2R
  have h3 : 4 * 8 ^ j * Real.log L ^ 3 ≤ (L : ℝ) / 2 := by
    have : 8 ^ j * (1 / (8 * 8 ^ j) * (L : ℝ)) = L / 8 := by field_simp
    nlinarith
  have : ((4 * muF w j L + 4 * w + 2 : ℕ) : ℝ) ≤ L := by push_cast; nlinarith
  exact_mod_cast this

/-- `2^μ ≤ e^{c₃ √(L log 2 / 2)}` eventually. -/
theorem muF_exp (w j : ℕ) {c₃ : ℝ} (hc₃ : 0 < c₃) : ∀ᶠ L : ℕ in atTop,
    (2 : ℝ) ^ muF w j L ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set κ := c₃ * Real.sqrt (Real.log 2 / 2) with hκ
  have hκ0 : 0 < κ := by positivity
  have hA : 0 < Real.log 2 * 8 ^ j := by positivity
  filter_upwards [eventually_logpow_div_sqrt 3 (by positivity : 0 < κ / 2 / (Real.log 2 * 8 ^ j)),
    tendsto_sqrt_natCast.eventually_ge_atTop (2 * (Real.log 2 * 8 ^ j * (w + 9)) / κ),
    eventually_ge_atTop 1] with L h1 h2 hL1
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hLpos
  have hmu := muF_le w j hL1
  rw [div_le_iff₀ hsL] at h1
  rw [div_le_iff₀ hκ0] at h2
  rw [two_pow_eq_exp]
  apply Real.exp_le_exp.2
  rw [show (L : ℝ) * Real.log 2 / 2 = L * (Real.log 2 / 2) by ring,
    Real.sqrt_mul (Nat.cast_nonneg L)]
  have h3 : Real.log 2 * 8 ^ j * Real.log L ^ 3 ≤ κ / 2 * Real.sqrt L := by
    have := mul_le_mul_of_nonneg_left h1 hA.le
    have e : Real.log 2 * 8 ^ j * (κ / 2 / (Real.log 2 * 8 ^ j) * Real.sqrt L) =
      κ / 2 * Real.sqrt L := by field_simp
    linarith
  have h4 := mul_le_mul_of_nonneg_left hmu hl2.le
  nlinarith

/-- `η ≤ δ` eventually. -/
theorem etaF_small {K₂ δ : ℝ} (hK₂ : 0 ≤ K₂) (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, etaF K₂ L ≤ δ := by
  have hK1 : 0 < K₂ + 1 := by linarith
  filter_upwards [eventually_logpow_div 1 (by positivity : 0 < (δ / (K₂ + 1)) ^ 2),
    eventually_ge_atTop 1] with L h hL1
  rw [pow_one] at h
  unfold etaF
  have hs : Real.sqrt (Real.log L / L) ≤ δ / (K₂ + 1) := by
    calc Real.sqrt (Real.log L / L) ≤ Real.sqrt ((δ / (K₂ + 1)) ^ 2) := Real.sqrt_le_sqrt h
      _ = δ / (K₂ + 1) := Real.sqrt_sq (by positivity)
  calc K₂ * Real.sqrt (Real.log L / L) ≤ K₂ * (δ / (K₂ + 1)) :=
        mul_le_mul_of_nonneg_left hs hK₂
    _ ≤ δ := by rw [mul_div_assoc', div_le_iff₀ hK1]; nlinarith

/-- `2/2^L ≤ η` for `L ≥ 3`, `K₂ ≥ 1`. -/
theorem two_div_le_etaF {K₂ : ℝ} (hK₂ : 1 ≤ K₂) {L : ℕ} (hL : 3 ≤ L) :
    2 / ((2 ^ L : ℕ) : ℝ) ≤ etaF K₂ L := by
  have hu := one_le_log_of_three_le hL
  have hLR : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have h2L : 2 * L ≤ 2 ^ L := by
    have := Nat.lt_two_pow_self (n := L - 1)
    have e : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have h2LR : (2 : ℝ) * L ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast h2L
  have hXpos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
  have h1 : 2 / ((2 ^ L : ℕ) : ℝ) ≤ 1 / L := by
    rw [div_le_div_iff₀ hXpos hLpos]; linarith
  have h2 : 1 / (L : ℝ) ≤ Real.sqrt (Real.log L / L) := by
    have h3 : (1 / (L : ℝ)) ^ 2 ≤ Real.log L / L := by
      rw [div_pow, one_pow, sq, div_le_div_iff₀ (by positivity) hLpos]; nlinarith
    have := Real.abs_le_sqrt h3
    rwa [abs_of_pos (by positivity)] at this
  unfold etaF
  have : Real.sqrt (Real.log L / L) ≤ K₂ * Real.sqrt (Real.log L / L) :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) hK₂
  linarith

/-- `2S(S+1)/ℓ_min ≤ 1/500` eventually, `S = w + 2μ`, `ℓ_min = L - 2μ - 2w`. -/
theorem delta_small (w j : ℕ) : ∀ᶠ L : ℕ in atTop,
    2 * ((w + 2 * muF w j L : ℕ) : ℝ) * (((w + 2 * muF w j L : ℕ) : ℝ) + 1) /
      ((L - 2 * muF w j L - 2 * w : ℕ) : ℝ) ≤ 1 / 500 := by
  set a : ℝ := w + 2 * 8 ^ j * (w + 9) + 1
  set b : ℝ := 2 * 8 ^ j
  filter_upwards [eventually_le_of_tendsto_zero (tendsto_logcube_sq_div a b)
    (by norm_num : (0 : ℝ) < 1 / 2000), muF_small w j, eventually_ge_atTop 1] with L h hs hL1
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hmu := muF_le w j hL1
  have hℓ : (L : ℝ) / 2 ≤ ((L - 2 * muF w j L - 2 * w : ℕ) : ℝ) := by
    have : L ≤ 2 * (L - 2 * muF w j L - 2 * w) := by omega
    have : (L : ℝ) ≤ ((2 * (L - 2 * muF w j L - 2 * w) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢
    linarith
  have hℓpos : (0 : ℝ) < ((L - 2 * muF w j L - 2 * w : ℕ) : ℝ) := by linarith
  set S : ℝ := ((w + 2 * muF w j L : ℕ) : ℝ) with hS
  have hS0 : 0 ≤ S := Nat.cast_nonneg _
  have hSa : S + 1 ≤ a + b * Real.log L ^ 3 := by
    rw [hS]; push_cast; nlinarith
  rw [div_le_iff₀ hℓpos]
  rw [div_le_iff₀ hLpos] at h
  have hSS : S * (S + 1) ≤ (a + b * Real.log L ^ 3) ^ 2 := by nlinarith
  nlinarith

/-! ### The seven error terms -/

/-- `E_a`: `2^w (1 + 2^{q₀} E_J) ≤ ε 2^L/√L` eventually. -/
theorem err1 (w j : ℕ) {C c₄ c ε : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hc5 : c ≤ Real.log 2 / 5)
    (hc4 : c ≤ c₄ * Real.sqrt (Real.log 2 / 2)) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, (2 : ℝ) ^ w * (1 + 2 ^ ((muF w j L + 3) / 4) * EJq L C c₄) ≤
      ε * (2 ^ L / Real.sqrt L) := by
  filter_upwards [small_mu_X (m := fun L => (muF w j L + 3) / 4) (q_le_cubic w j)
    ((2 * C + 16) * 2 ^ w) 1 c ε 1 (by positivity) zero_le_one hc hε,
    eventually_ge_atTop 1] with L h hL1
  obtain ⟨h1, -, -⟩ := X_facts hc.le hc5 hL1
  have hEJ := EJq_le hC hc.le hc5 hc4 hL1
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hexp : 1 ≤ Real.exp (1 * Real.log L ^ 2) := Real.one_le_exp (by positivity)
  set E := Real.exp (-(c * Real.sqrt L))
  set X : ℝ := 2 ^ L
  set Q : ℝ := 2 ^ ((muF w j L + 3) / 4)
  have hQ : 1 ≤ Q := one_le_pow₀ (by norm_num)
  have k1 : (1 : ℝ) ≤ Q * L * (X * E) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hQ hLR) h1
  have k2 : Q * EJq L C c₄ ≤ Q * ((2 * C + 15) * L * (X * E)) :=
    mul_le_mul_of_nonneg_left hEJ (by positivity)
  have k3 : 1 + Q * EJq L C c₄ ≤ (2 * C + 16) * (Q * L * (X * E)) := by linarith
  have k4 : (2 * C + 16) * (Q * L * (X * E)) ≤
      (2 * C + 16) * (Q * L * (X * E)) * Real.exp (1 * Real.log L ^ 2) :=
    le_mul_of_one_le_right (by positivity) hexp
  calc (2 : ℝ) ^ w * (1 + Q * EJq L C c₄)
      ≤ 2 ^ w * ((2 * C + 16) * (Q * L * (X * E)) * Real.exp (1 * Real.log L ^ 2)) :=
        mul_le_mul_of_nonneg_left (k3.trans k4) (by positivity)
    _ = (2 * C + 16) * 2 ^ w * Q * Real.exp (1 * Real.log L ^ 2) * (L : ℝ) ^ 1 * X * E := by ring
    _ ≤ _ := h

/-- `E_b`: `5η · 4πη · 2μ · 6 · 2^L ≤ ε 2^L/√L` eventually. -/
theorem err2 (w j : ℕ) {K₂ ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, 5 * etaF K₂ L * (4 * Real.pi * etaF K₂ L * (2 * muF w j L) * (6 * 2 ^ L)) ≤
      ε * (2 ^ L / Real.sqrt L) := by
  set A : ℝ := 240 * Real.pi * K₂ ^ 2 * 8 ^ j * (w + 10) + 1 with hAdef
  have hA : 0 < A := by positivity
  filter_upwards [eventually_logpow_div_sqrt 4 (by positivity : 0 < ε / A),
    eventually_logpow_div_sqrt 1 (by positivity : 0 < ε / A), eventually_ge_atTop 1]
    with L h4 h1 hL1
  rw [pow_one] at h1
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hLpos
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hmu := muF_le w j hL1
  have hη2 : etaF K₂ L ^ 2 = K₂ ^ 2 * (Real.log L / Real.sqrt L) * (1 / Real.sqrt L) := by
    have hsplit : Real.log L / L = Real.log L / Real.sqrt L * (1 / Real.sqrt L) := by
      rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt hLpos.le]
    unfold etaF
    rw [mul_pow, Real.sq_sqrt (by positivity), hsplit]; ring
  have heq : 5 * etaF K₂ L * (4 * Real.pi * etaF K₂ L * (2 * muF w j L) * (6 * 2 ^ L)) =
      240 * Real.pi * K₂ ^ 2 * (Real.log L / Real.sqrt L * muF w j L) *
        (2 ^ L / Real.sqrt L) := by
    rw [show 5 * etaF K₂ L * (4 * Real.pi * etaF K₂ L * (2 * muF w j L) * (6 * 2 ^ L)) =
      240 * Real.pi * etaF K₂ L ^ 2 * muF w j L * 2 ^ L by ring, hη2]
    ring
  rw [heq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hk : Real.log L / Real.sqrt L * muF w j L ≤
      8 ^ j * (Real.log L ^ 4 / Real.sqrt L + (w + 9) * (Real.log L / Real.sqrt L)) := by
    have := mul_le_mul_of_nonneg_left hmu (by positivity : 0 ≤ Real.log L / Real.sqrt L)
    have e : Real.log L / Real.sqrt L * (8 ^ j * (Real.log L ^ 3 + w + 9)) =
        8 ^ j * (Real.log L ^ 4 / Real.sqrt L + (w + 9) * (Real.log L / Real.sqrt L)) := by ring
    linarith
  have hk2a : ((w : ℝ) + 9) * (Real.log L / Real.sqrt L) ≤ (w + 9) * (ε / A) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hk2b : Real.log L ^ 4 / Real.sqrt L + (w + 9) * (Real.log L / Real.sqrt L) ≤
      (w + 10) * (ε / A) := by linarith
  have hk2 := mul_le_mul_of_nonneg_left hk2b (by positivity : (0 : ℝ) ≤ 8 ^ j)
  have hk3 : 240 * Real.pi * K₂ ^ 2 * (8 ^ j * (w + 10) * (ε / A)) ≤ ε := by
    rw [show 240 * Real.pi * K₂ ^ 2 * (8 ^ j * (w + 10) * (ε / A)) =
      (240 * Real.pi * K₂ ^ 2 * 8 ^ j * (w + 10)) * ε / A by ring, div_le_iff₀ hA]
    nlinarith
  have h0 : 0 ≤ 240 * Real.pi * K₂ ^ 2 := by positivity
  calc 240 * Real.pi * K₂ ^ 2 * (Real.log L / Real.sqrt L * muF w j L)
      ≤ 240 * Real.pi * K₂ ^ 2 * (8 ^ j * ((w + 10) * (ε / A))) :=
        mul_le_mul_of_nonneg_left (hk.trans hk2) h0
    _ ≤ ε := by linarith

/-- `E_c`: `2^w (L + E_{12} + L log 2) ≤ ε 2^L/√L` eventually, given `0 ≤ η ≤ 1`. -/
theorem err3 (w j : ℕ) {C₂ C c₄ c CK K₂ ε : ℝ} (hC₂ : 0 ≤ C₂) (hC : 0 ≤ C) (hc : 0 < c)
    (hc5 : c ≤ Real.log 2 / 5) (hc4 : c ≤ c₄ * Real.sqrt (Real.log 2 / 2)) (hCK : 0 ≤ CK)
    (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, 0 ≤ etaF K₂ L → etaF K₂ L ≤ 1 →
      (2 : ℝ) ^ w * (L + E12q (L - muF w j L) w L ((muF w j L + 3) / 4) (KF CK L) (etaF K₂ L)
        (BF C₂ C c₄ L (muF w j L)) + L * Real.log 2) ≤ ε * (2 ^ L / Real.sqrt L) := by
  set d : ℝ := 6 * CK + 12
  set A₁ : ℝ := C + 10 + 2 * C₂
  set Aβ : ℝ := 2 ^ w * 3 ^ w * (2 * CK + 5) * A₁ + 2 ^ (w + 1)
  set Aγ : ℝ := 2 ^ w * 3 ^ w * (2 * CK + 5) * (4 * C₂)
  filter_upwards [small_mu_X (m := fun L => (muF w j L + 3) / 4 + muF w j L) (qmu_le_cubic w j)
      Aβ d c (ε / 2) (w + 5) (by positivity) (by positivity) hc (by positivity),
    small_cubic_X (m := muF w j) (q := fun L => (muF w j L + 3) / 4)
      (Eventually.of_forall (muF_ge w j)) (Eventually.of_forall fun L => by omega)
      Aγ d (ε / 2) (w + 5) (by positivity) (by positivity) (by positivity),
    muF_small w j, eventually_ge_atTop 38] with L hβ hγ hs hL38 hη0 hη1
  have hL1 : 1 ≤ L := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hu := one_le_log_of_three_le (by omega : 3 ≤ L)
  have hμL : muF w j L ≤ L := by omega
  set μ := muF w j L
  set q := (μ + 3) / 4
  set K := KF CK L
  set η := etaF K₂ L
  set B := BF C₂ C c₄ L μ
  obtain ⟨h1, -, -⟩ := X_facts hc.le hc5 hL1
  have hK : (K : ℝ) ≤ CK * Real.log L + 2 := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ CK * Real.log L)
    simp only [K, KF]; push_cast; linarith
  have hB0 : 0 ≤ B := le_trans (by positivity) (le_max_of_le_left (le_max_left _ _))
  have hE12 := E12q_le (lam0 := L - μ) (w := w) (ℓ := L) (q₀ := q) (K := K) (L := L) hη0 hB0
    (Nat.sub_le _ _)
  have hPF := poly_factor_le (L := L) (w := w) (K := K) (lam0 := L - μ) hL38 hη0 hη1 hK hCK
    (Nat.sub_le _ _)
  have hB := BF_le hC₂ hC hc.le hc5 hc4 hL1 hμL
  set E := Real.exp (-(c * Real.sqrt L))
  set X : ℝ := 2 ^ L
  set M : ℝ := 2 ^ μ
  set Qq : ℝ := 2 ^ q
  set ed := Real.exp (d * Real.log L ^ 2)
  have hM1 : 1 ≤ M := one_le_pow₀ (by norm_num)
  have hQ1 : 1 ≤ Qq := one_le_pow₀ (by norm_num)
  have hed : 1 ≤ ed := Real.one_le_exp (by positivity)
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.2 (by positivity)
  set PF := ((L : ℝ) + 2) ^ w * (2 * K + 1) *
    max 1 (2 * Real.pi * (2 * η) * ((L : ℝ) * (((L - μ : ℕ) : ℝ) + 2))) ^ (2 * K)
  have hPF0 : 0 ≤ PF := by positivity
  -- `E₁₂ ≤ 2^q · PFb · Bb`
  have hE12' : E12q (L - μ) w L q K η B ≤ Qq * (3 ^ w * (2 * CK + 5) *
      ((L : ℝ) ^ (w + 1) * ed)) * ((C + 10 + 2 * C₂) * M * (L : ℝ) ^ 4 * X * E +
        4 * C₂ * (L : ℝ) ^ 4 * X / Real.sqrt M) := by
    calc E12q (L - μ) w L q K η B ≤ Qq * PF * B := by
          refine hE12.trans (le_of_eq ?_); simp only [PF, Qq]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hPF (by positivity)) hB hB0 (by positivity)
  have hT1 : (L : ℝ) ≤ Qq * M * ed * (L : ℝ) ^ (w + 5) * X * E := by
    have hLp : (L : ℝ) ≤ (L : ℝ) ^ (w + 5) := le_self_pow₀ hLR (by omega)
    have h2 : 1 ≤ Qq * M * ed * (X * E) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hQ1 hM1) hed) h1
    calc (L : ℝ) ≤ (L : ℝ) ^ (w + 5) := hLp
      _ ≤ (L : ℝ) ^ (w + 5) * (Qq * M * ed * (X * E)) :=
          le_mul_of_one_le_right (by positivity) h2
      _ = _ := by ring
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLlog : (L : ℝ) + L * Real.log 2 ≤ 2 * L := by nlinarith
  have hβ' : Aβ * (Qq * M) * ed * (L : ℝ) ^ (w + 5) * X * E ≤ ε / 2 * (X / Real.sqrt L) := by
    rw [← pow_add]; exact hβ
  have hexp : (2 : ℝ) ^ w * (Qq * (3 ^ w * (2 * CK + 5) * ((L : ℝ) ^ (w + 1) * ed)) *
      ((C + 10 + 2 * C₂) * M * (L : ℝ) ^ 4 * X * E + 4 * C₂ * (L : ℝ) ^ 4 * X / Real.sqrt M)) =
      (2 ^ w * 3 ^ w * (2 * CK + 5) * A₁) * (Qq * M * ed * (L : ℝ) ^ (w + 5) * X * E) +
        Aγ * Qq * ed * (L : ℝ) ^ (w + 5) * X / Real.sqrt M := by
    simp only [A₁, Aγ]; field_simp; ring
  have hE12w := mul_le_mul_of_nonneg_left hE12' (by positivity : (0 : ℝ) ≤ 2 ^ w)
  rw [hexp] at hE12w
  have hsplit : Aβ * (Qq * M) * ed * (L : ℝ) ^ (w + 5) * X * E =
      (2 ^ w * 3 ^ w * (2 * CK + 5) * A₁) * (Qq * M * ed * (L : ℝ) ^ (w + 5) * X * E) +
        2 ^ (w + 1) * (Qq * M * ed * (L : ℝ) ^ (w + 5) * X * E) := by simp only [Aβ]; ring
  have hw2 : (2 : ℝ) ^ w * (2 * L) ≤ 2 ^ (w + 1) * (Qq * M * ed * (L : ℝ) ^ (w + 5) * X * E) := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left hT1 (by positivity : (0 : ℝ) ≤ 2 ^ w * 2)
    linarith
  have hw1 := mul_le_mul_of_nonneg_left hLlog (by positivity : (0 : ℝ) ≤ 2 ^ w)
  nlinarith

/-- `A · 2^L L^{-p} ≤ ε 2^L/√L` eventually, for `p > 1/2` (`E_d`, `E_e`, `E_f`). -/
theorem err_rpow {A ε p : ℝ} (hε : 0 < ε) (hp : 1 / 2 < p) :
    ∀ᶠ L : ℕ in atTop, A * (2 ^ L * (L : ℝ) ^ (-p)) ≤ ε * (2 ^ L / Real.sqrt L) := by
  filter_upwards [eventually_rpow_small (A := A) hε hp] with L h
  have hX : (0 : ℝ) < 2 ^ L := by positivity
  calc A * (2 ^ L * (L : ℝ) ^ (-p)) = (A * (L : ℝ) ^ (-p)) * 2 ^ L := by ring
    _ ≤ (ε / Real.sqrt L) * 2 ^ L := mul_le_mul_of_nonneg_right h hX.le
    _ = ε * (2 ^ L / Real.sqrt L) := by ring

/-- The prime powers: `√(2^L) L L ≤ ε 2^L/√L` eventually. -/
theorem err7 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, Real.sqrt (2 ^ L) * L * L ≤ ε * (2 ^ L / Real.sqrt L) := by
  have hc : (0 : ℝ) < Real.log 2 / 5 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  filter_upwards [small_mu_X (m := fun _ => 0) (a := 0) (b := 0)
    (Eventually.of_forall fun L => by simp) 1 1 (Real.log 2 / 5) ε 2 zero_le_one zero_le_one hc hε,
    eventually_ge_atTop 1] with L h hL1
  obtain ⟨-, h2, -⟩ := X_facts hc.le le_rfl hL1
  have hexp : 1 ≤ Real.exp (1 * Real.log L ^ 2) := Real.one_le_exp (by positivity)
  refine le_trans ?_ h
  rw [pow_zero, mul_one, one_mul]
  have hL2 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  calc Real.sqrt (2 ^ L) * L * L = (L : ℝ) ^ 2 * Real.sqrt (2 ^ L) := by ring
    _ ≤ (L : ℝ) ^ 2 * (2 ^ L * Real.exp (-(Real.log 2 / 5 * Real.sqrt L))) :=
        mul_le_mul_of_nonneg_left h2 hL2
    _ ≤ Real.exp (1 * Real.log L ^ 2) * ((L : ℝ) ^ 2 * (2 ^ L *
          Real.exp (-(Real.log 2 / 5 * Real.sqrt L)))) := le_mul_of_one_le_left (by positivity) hexp
    _ = _ := by ring

/-- The prime powers below `n`: `√(n-1) log₂(n-1) log(n-1) ≤ √(2^L) L L` for `2 ≤ n < 2^L`. -/
theorem PP_le {L n : ℕ} (hn : 2 ≤ n) (hnX : n < 2 ^ L) :
    Real.sqrt (n - 1 : ℕ) * Nat.log 2 (n - 1) * Real.log (n - 1 : ℕ) ≤
      Real.sqrt (2 ^ L) * L * L := by
  have hm1 : (1 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  have hmX : ((n - 1 : ℕ) : ℝ) ≤ 2 ^ L := by exact_mod_cast (by omega : n - 1 ≤ 2 ^ L)
  have h1 : Real.sqrt (n - 1 : ℕ) ≤ Real.sqrt (2 ^ L) := Real.sqrt_le_sqrt hmX
  have h2 : (Nat.log 2 (n - 1) : ℝ) ≤ L := by
    have := Nat.log_lt_of_lt_pow (b := 2) (x := L) (by omega : n - 1 ≠ 0) (by omega)
    exact_mod_cast this.le
  have h3 : Real.log (n - 1 : ℕ) ≤ L := by
    have := Real.log_le_log (by linarith) hmX
    rw [Real.log_pow] at this
    have hl2 := Real.log_two_lt_d9
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  have h0 : 0 ≤ Real.log (n - 1 : ℕ) := Real.log_nonneg hm1
  exact mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) h3 h0
    (by positivity)

/-! ### Assembly -/

/-- **The final inequality for one `L`**: when the seven errors are each at most
`0.0004 · 2^L/√L`, the bound `LBS` is at least `2^L/(12√L)` plus the prime powers, for every
`3 ≤ n < 2^L`; `0.0866 - 7 · 0.0004 > 1/12`. -/
theorem LBS_ge {L T w r₀ n μ q₀ K : ℕ} {c₁ K₁ C c₄ K₂ CK B : ℝ}
    (hT : 1024 * r₀ ≤ 2 ^ T) (hTL : T ≤ L) (hL : 1000 ≤ L)
    (hδ : 2 * ((w + 2 * μ : ℕ) : ℝ) * (((w + 2 * μ : ℕ) : ℝ) + 1) /
      ((L - 2 * μ - 2 * w : ℕ) : ℝ) ≤ 1 / 500)
    (hℓ : (L : ℝ) / 2 ≤ ((L - 2 * μ - 2 * w : ℕ) : ℝ))
    (hη0 : 0 ≤ etaF K₂ L) (hf5 : 2 / ((2 ^ L : ℕ) : ℝ) ≤ etaF K₂ L) (hf1 : 5 * etaF K₂ L ≤ 1)
    (hc₁ : 0 ≤ c₁) (hK₁ : 0 ≤ K₁) (ha : 4 * c₁ * etaF K₂ L ^ 2 ≤ 1)
    (hK₂ : (w : ℝ) + 6 ≤ 4 * c₁ * K₂ ^ 2 * Real.log 2)
    (hK : CK * Real.log L ≤ K) (hC1 : 4 * Real.pi ^ 2 * Real.exp 1 * K₂ ^ 2 ≤ CK)
    (hC2 : 2 ≤ CK * Real.log 2)
    (e1 : (2 : ℝ) ^ w * (1 + 2 ^ q₀ * EJq L C c₄) ≤ 0.0004 * (2 ^ L / Real.sqrt L))
    (e2 : 5 * etaF K₂ L * (4 * Real.pi * etaF K₂ L * (2 * μ) * (6 * 2 ^ L)) ≤
      0.0004 * (2 ^ L / Real.sqrt L))
    (e3 : (2 : ℝ) ^ w * (L + E12q (L - μ) w L q₀ K (etaF K₂ L) B + L * Real.log 2) ≤
      0.0004 * (2 ^ L / Real.sqrt L))
    (e4 : 24 * 2 ^ w * (2 ^ L * (L : ℝ) ^ (-(2 : ℝ))) ≤ 0.0004 * (2 ^ L / Real.sqrt L))
    (e5 : 2 ^ w * (3 ^ w * K₁) * (2 ^ L * (L : ℝ) ^ (-(2 : ℝ))) ≤ 0.0004 * (2 ^ L / Real.sqrt L))
    (e6 : 6 * 2 ^ w * (2 ^ L * (L : ℝ) ^ (-(Real.pi ^ 2 * K₂ ^ 2 / 2))) ≤
      0.0004 * (2 ^ L / Real.sqrt L))
    (e7 : Real.sqrt (2 ^ L) * L * L ≤ 0.0004 * (2 ^ L / Real.sqrt L))
    (hB : 0 ≤ B) (hn3 : 3 ≤ n) (hnX : n < 2 ^ L) :
    (2 : ℝ) ^ L / (12 * Real.sqrt L) +
        Real.sqrt (n - 1 : ℕ) * Nat.log 2 (n - 1) * Real.log (n - 1 : ℕ) ≤
      LBS L T μ q₀ K w r₀ (L - 2 * μ - 2 * w) n (etaF K₂ L) B c₁ K₁ C c₄ := by
  have hLR : (1000 : ℝ) ≤ L := by exact_mod_cast hL
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hY : 0 ≤ (2 : ℝ) ^ L / Real.sqrt L := by positivity
  have hmain := main_term_lower (L := L) (T := T) (r₀ := r₀) hT hTL hL (by positivity) hδ
  have hE3 : (2 * Real.pi ^ 2 * etaF K₂ L ^ 2 * L * Real.exp 1 / K) ^ K ≤ (L : ℝ) ^ (-2 : ℝ) :=
    E3_small (by omega) hK hC1 hC2
  have hEL : ELq L w n c₁ K₁ (etaF K₂ L) ≤ 3 ^ w * K₁ * (2 ^ L * (L : ℝ) ^ (-2 : ℝ)) :=
    ELq_le (by omega) (by omega) hnX.le hc₁ hK₁ ha hK₂
  have hexp : Real.exp (-(Real.pi ^ 2 * etaF K₂ L ^ 2 * ((L - 2 * μ - 2 * w : ℕ) : ℝ))) ≤
      (L : ℝ) ^ (-(Real.pi ^ 2 * K₂ ^ 2 / 2)) := exp_tail_le (by omega) hℓ
  have hPP := PP_le (L := L) (by omega) hnX
  have hY12 : (2 : ℝ) ^ L / (12 * Real.sqrt L) = 1 / 12 * (2 ^ L / Real.sqrt L) := by
    field_simp
  unfold LBS
  set η := etaF K₂ L
  set f := 4 * η + 2 / ((2 ^ L : ℕ) : ℝ)
  have hf5' : f ≤ 5 * η := by simp only [f]; linarith
  have hf1' : f ≤ 1 := by linarith
  set A2 := 4 * Real.pi * η * (2 * (μ : ℝ)) * (6 * 2 ^ L)
  set A3 := (2 : ℝ) ^ w * (L + E12q (L - μ) w L q₀ K η B + L * Real.log 2)
  set A4 := 4 * (2 * Real.pi ^ 2 * η ^ 2 * L * Real.exp 1 / K) ^ K * (2 ^ w * (6 * 2 ^ L))
  have hA2 : 0 ≤ A2 := by positivity
  have hE12 : 0 ≤ E12q (L - μ) w L q₀ K η B := by unfold E12q; positivity
  have hA3 : 0 ≤ A3 := by positivity
  have hA4 : 0 ≤ A4 := by positivity
  have t2 : f * A2 ≤ 5 * η * A2 := mul_le_mul_of_nonneg_right hf5' hA2
  have t3 : f * A3 ≤ A3 := mul_le_of_le_one_left hA3 hf1'
  have t4 : f * A4 ≤ A4 := mul_le_of_le_one_left hA4 hf1'
  have t4' : A4 ≤ 24 * 2 ^ w * (2 ^ L * (L : ℝ) ^ (-(2 : ℝ))) := by
    have := mul_le_mul_of_nonneg_right hE3 (by positivity : (0 : ℝ) ≤ 4 * (2 ^ w * (6 * 2 ^ L)))
    calc A4 = (2 * Real.pi ^ 2 * η ^ 2 * L * Real.exp 1 / K) ^ K * (4 * (2 ^ w * (6 * 2 ^ L))) := by
          simp only [A4]; ring
      _ ≤ (L : ℝ) ^ (-2 : ℝ) * (4 * (2 ^ w * (6 * 2 ^ L))) := this
      _ = _ := by ring
  have t5 : (2 : ℝ) ^ w * ELq L w n c₁ K₁ η ≤
      2 ^ w * (3 ^ w * K₁) * (2 ^ L * (L : ℝ) ^ (-(2 : ℝ))) := by
    have := mul_le_mul_of_nonneg_left hEL (by positivity : (0 : ℝ) ≤ 2 ^ w)
    calc _ ≤ _ := this
      _ = _ := by ring
  have t6 : Real.exp (-(Real.pi ^ 2 * η ^ 2 * ((L - 2 * μ - 2 * w : ℕ) : ℝ))) *
      (2 ^ w * (6 * 2 ^ L)) ≤
      6 * 2 ^ w * (2 ^ L * (L : ℝ) ^ (-(Real.pi ^ 2 * K₂ ^ 2 / 2))) := by
    have := mul_le_mul_of_nonneg_right hexp (by positivity : (0 : ℝ) ≤ 2 ^ w * (6 * 2 ^ L))
    calc _ ≤ _ := this
      _ = _ := by ring
  rw [hY12]
  nlinarith

/-- **Everything eventually in `L`**, for one index `j` (`μ = 8^j μ₀`). -/
theorem eventually_final {c₁ K₁ C₂ c₃ c₄ C : ℝ} (hc₁ : 0 < c₁) (hc₁1 : c₁ < 1) (hK₁ : 1 ≤ K₁)
    (hC₂ : 1 ≤ C₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄) (hC : 0 ≤ C) {r₀ T w : ℕ}
    (hT : 1024 * r₀ ≤ 2 ^ T) (hTw : T ≤ w) {K₂ CK : ℝ} (hK₂1 : 1 ≤ K₂)
    (hK₂ : (w : ℝ) + 6 ≤ 4 * c₁ * K₂ ^ 2 * Real.log 2)
    (hC1 : 4 * Real.pi ^ 2 * Real.exp 1 * K₂ ^ 2 ≤ CK) (hC2 : 2 ≤ CK * Real.log 2) (j : ℕ) :
    ∀ᶠ L : ℕ in atTop,
      4 * muF w j L + 4 * w + 2 ≤ L ∧ 1000 ≤ L ∧
      (2 : ℝ) ^ muF w j L ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2)) ∧
      2 * Real.pi * etaF K₂ L ≤ 1 ∧
      2 * ((w + 2 * muF w j L : ℕ) : ℝ) * (((w + 2 * muF w j L : ℕ) : ℝ) + 1) /
        ((L - 2 * muF w j L - 2 * w : ℕ) : ℝ) ≤ 1 / 500 ∧
      ∀ n, 3 ≤ n → n < 2 ^ L →
        (2 : ℝ) ^ L / (12 * Real.sqrt L) +
            Real.sqrt (n - 1 : ℕ) * Nat.log 2 (n - 1) * Real.log (n - 1 : ℕ) ≤
          LBS L T (muF w j L) ((muF w j L + 3) / 4) (KF CK L) w r₀ (L - 2 * muF w j L - 2 * w) n
            (etaF K₂ L) (BF C₂ C c₄ L (muF w j L)) c₁ K₁ C c₄ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := min (c₄ * Real.sqrt (Real.log 2 / 2)) (Real.log 2 / 5) with hcdef
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hc5 : c ≤ Real.log 2 / 5 := min_le_right _ _
  have hc4 : c ≤ c₄ * Real.sqrt (Real.log 2 / 2) := min_le_left _ _
  have hK₂0 : 0 ≤ K₂ := by linarith
  have hCK : 0 ≤ CK := le_trans (by positivity) hC1
  have hpi := Real.pi_gt_three
  have hp : 1 / 2 < Real.pi ^ 2 * K₂ ^ 2 / 2 := by
    have h1 : 1 ≤ K₂ ^ 2 := by nlinarith
    have h2 : 9 < Real.pi ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg Real.pi)
    linarith
  filter_upwards [muF_small w j, eventually_ge_atTop 1000, muF_exp w j hc₃,
    etaF_small hK₂0 (by norm_num : (0 : ℝ) < 1 / 32), delta_small w j,
    err1 w j hC hc hc5 hc4 (by norm_num : (0 : ℝ) < 0.0004),
    err2 w j (K₂ := K₂) (by norm_num : (0 : ℝ) < 0.0004),
    err3 w j (C₂ := C₂) (C := C) (K₂ := K₂) (by linarith) hC hc hc5 hc4 hCK
      (by norm_num : (0 : ℝ) < 0.0004),
    err_rpow (A := 24 * 2 ^ w) (by norm_num : (0 : ℝ) < 0.0004) (by norm_num : (1 : ℝ) / 2 < 2),
    err_rpow (A := 2 ^ w * (3 ^ w * K₁)) (by norm_num : (0 : ℝ) < 0.0004)
      (by norm_num : (1 : ℝ) / 2 < 2),
    err_rpow (A := 6 * 2 ^ w) (by norm_num : (0 : ℝ) < 0.0004) hp,
    err7 (by norm_num : (0 : ℝ) < 0.0004)] with L hs h1000 hμexp hη hδ e1 e2 e3 e4 e5 e6 e7
  have hη0 : 0 ≤ etaF K₂ L := mul_nonneg hK₂0 (Real.sqrt_nonneg _)
  have hpi2 := Real.pi_lt_d2
  refine ⟨hs, h1000, hμexp, by nlinarith, hδ, fun n hn3 hnX => ?_⟩
  have hℓ : (L : ℝ) / 2 ≤ ((L - 2 * muF w j L - 2 * w : ℕ) : ℝ) := by
    have : L ≤ 2 * (L - 2 * muF w j L - 2 * w) := by omega
    have : (L : ℝ) ≤ ((2 * (L - 2 * muF w j L - 2 * w) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢
    linarith
  have hK : CK * Real.log L ≤ KF CK L := by
    unfold KF; push_cast; linarith [Nat.le_ceil (CK * Real.log L)]
  have hB0 : 0 ≤ BF C₂ C c₄ L (muF w j L) :=
    le_trans (by positivity) (le_max_of_le_left (le_max_left _ _))
  exact LBS_ge hT (by omega) h1000 hδ hℓ hη0 (two_div_le_etaF hK₂1 (by omega)) (by linarith)
    hc₁.le (by linarith) (by nlinarith) hK₂ hK hC1 hC2 e1 e2 (e3 hη0 (by linarith)) e4 e5 e6 e7 hB0
    hn3 hnX

open Classical in
/-- **Theorem R** (Paper III, Section 9): given P1, P2 and the prime number theorem for the
moduli `2^k`, for every `r₀ ≥ 1` there is `L₀` such that every `n` with `L ≥ L₀` binary digits and
at most `r₀` runs, other than `2^k - 1` with `k` odd and the powers of `4`, satisfies
`Σ_{p < n prime, s(p) = s(n-p)} log p ≥ 2^L/(12√L)`. -/
theorem theoremR (hP1 : P1) (hP2 : P2) (hPNT : PNT2) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) :
    ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size →
      ((range n.size).filter (fun k => IsRunStart n k)).card ≤ r₀ →
      (¬ ∃ k, Odd k ∧ n = 2 ^ k - 1) → (¬ ∃ j, n = 4 ^ j) →
      (2 : ℝ) ^ n.size / (12 * Real.sqrt n.size) ≤
        ∑ p ∈ (range n).filter (fun p => p.Prime ∧ s p = s (n - p)), Real.log p := by
  obtain ⟨c₁, K₁, hc₁, hc₁1, hK₁, hP1K⟩ := hP1
  obtain ⟨C₂, hC₂, hP2K⟩ := hP2
  obtain ⟨c₃, c₄, C, hc₃, hc₄, hC, hPNTK⟩ := hPNT
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set T := Nat.clog 2 r₀ + 10 with hTdef
  set w := r₀ * T with hwdef
  have hT : 1024 * r₀ ≤ 2 ^ T := by
    have h1 := Nat.le_pow_clog (b := 2) (by norm_num) r₀
    calc 1024 * r₀ ≤ 1024 * 2 ^ Nat.clog 2 r₀ := by omega
      _ = 2 ^ T := by rw [hTdef, pow_add]; ring
  have hTw : T ≤ w := Nat.le_mul_of_pos_left _ (by omega)
  set K₂ := Real.sqrt ((w + 6) / (4 * c₁ * Real.log 2)) + 1 with hK₂def
  have hK₂1 : 1 ≤ K₂ := by have := Real.sqrt_nonneg ((w + 6) / (4 * c₁ * Real.log 2)); linarith
  have hK₂ : (w : ℝ) + 6 ≤ 4 * c₁ * K₂ ^ 2 * Real.log 2 := by
    have hx : 0 ≤ ((w : ℝ) + 6) / (4 * c₁ * Real.log 2) := by positivity
    have h1 : ((w : ℝ) + 6) / (4 * c₁ * Real.log 2) ≤ K₂ ^ 2 := by
      have hs := Real.sq_sqrt hx
      have h0 := Real.sqrt_nonneg (((w : ℝ) + 6) / (4 * c₁ * Real.log 2))
      nlinarith
    have hpos : 0 < 4 * c₁ * Real.log 2 := by positivity
    rw [div_le_iff₀ hpos] at h1
    linarith
  set CK := 4 * Real.pi ^ 2 * Real.exp 1 * K₂ ^ 2 + 2 / Real.log 2 with hCKdef
  have hC1 : 4 * Real.pi ^ 2 * Real.exp 1 * K₂ ^ 2 ≤ CK := by
    have : 0 ≤ 2 / Real.log 2 := by positivity
    linarith
  have hC2 : 2 ≤ CK * Real.log 2 := by
    have : 0 ≤ 4 * Real.pi ^ 2 * Real.exp 1 * K₂ ^ 2 * Real.log 2 := by positivity
    have e : CK * Real.log 2 = 4 * Real.pi ^ 2 * Real.exp 1 * K₂ ^ 2 * Real.log 2 + 2 := by
      rw [hCKdef]; field_simp
    linarith
  clear_value CK K₂ w T
  have hev : ∀ᶠ L : ℕ in atTop, ∀ j ∈ range r₀,
      4 * muF w j L + 4 * w + 2 ≤ L ∧ 1000 ≤ L ∧
      (2 : ℝ) ^ muF w j L ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2)) ∧
      2 * Real.pi * etaF K₂ L ≤ 1 ∧
      2 * ((w + 2 * muF w j L : ℕ) : ℝ) * (((w + 2 * muF w j L : ℕ) : ℝ) + 1) /
        ((L - 2 * muF w j L - 2 * w : ℕ) : ℝ) ≤ 1 / 500 ∧
      ∀ n, 3 ≤ n → n < 2 ^ L →
        (2 : ℝ) ^ L / (12 * Real.sqrt L) +
            Real.sqrt (n - 1 : ℕ) * Nat.log 2 (n - 1) * Real.log (n - 1 : ℕ) ≤
          LBS L T (muF w j L) ((muF w j L + 3) / 4) (KF CK L) w r₀ (L - 2 * muF w j L - 2 * w) n
            (etaF K₂ L) (BF C₂ C c₄ L (muF w j L)) c₁ K₁ C c₄ :=
    (eventually_all_finset (range r₀)).2 fun j _ =>
      eventually_final hc₁ hc₁1 hK₁ hC₂ hc₃ hc₄ hC hT hTw hK₂1 hK₂ hC1 hC2 j
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hev
  refine ⟨L₀, fun n hn hruns hmer hpow => ?_⟩
  set L := n.size with hLdef
  have hgood := hL₀ L hn
  have hL1000 : 1000 ≤ L := (hgood 0 (mem_range.2 (by omega))).2.1
  obtain ⟨j, hj, hfree⟩ := choose_mu (n := n) (L := L) (T := T) (r₀ := r₀)
    (μ₀ := ⌈Real.log L ^ 3⌉₊ + w + 8) hruns (by omega) (by omega)
  obtain ⟨hs, -, hμexp, hη1, hδ, hfin⟩ := hgood j (mem_range.2 hj)
  set μ := muF w j L with hμdef
  have hμ8 := eight_le_muF w j L
  have hnX : n < 2 ^ L := Nat.lt_size_self n
  have hn3 : 3 ≤ n := by
    by_contra h
    have : n < 2 ^ 2 := by omega
    have := Nat.size_le.2 this
    omega
  -- the sets `W`, `W_low`, `I′`
  have hW : (Wset n L T).card ≤ w :=
    (card_W_le n L T).trans (by rw [hwdef]; exact Nat.mul_le_mul_right T hruns)
  have hWl : (Wlow n L T (L - μ)).card ≤ w :=
    (card_le_card (filter_subset _ _)).trans hW
  have hIge := card_Iset_ge (n := n) (L := L) (T := T) (μ := μ) (lam0 := L - μ) (Nat.sub_le _ _)
  have hIle : (Iset n T μ (L - μ)).card ≤ L := by
    have := card_le_card (filter_subset (fun j => ¬ InW n T j) (Ico μ (L - μ)))
    rw [Nat.card_Ico] at this
    exact this.trans (by omega)
  set ℓ := (Iset n T μ (L - μ)).card with hℓdef
  have hℓmin : L - 2 * μ - 2 * w ≤ ℓ := by omega
  have hℓ1 : 1 ≤ L - 2 * μ - 2 * w := by omega
  have hbig : (Wset n L T).card + 2 * μ ≤ ℓ := by omega
  have hη0 : 0 ≤ etaF K₂ L := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hK1 : 1 ≤ KF CK L := by unfold KF; omega
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast (hℓ1.trans hℓmin)
  have ht : 0 < Real.sqrt (8 * (KF CK L : ℝ) / ℓ) := by
    apply Real.sqrt_pos.2
    have : (1 : ℝ) ≤ KF CK L := by exact_mod_cast hK1
    positivity
  -- `c_m ≥ 0`
  have hSle : (((Wset n L T).card + 2 * μ : ℕ) : ℝ) ≤ ((w + 2 * μ : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (Wset n L T).card + 2 * μ ≤ w + 2 * μ)
  have hℓminR : (1 : ℝ) ≤ ((L - 2 * μ - 2 * w : ℕ) : ℝ) := by exact_mod_cast hℓ1
  have hℓleR : ((L - 2 * μ - 2 * w : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast hℓmin
  have hratio : 2 * (((Wset n L T).card + 2 * μ : ℕ) : ℝ) *
      ((((Wset n L T).card + 2 * μ : ℕ) : ℝ) + 1) / ℓ ≤
      2 * ((w + 2 * μ : ℕ) : ℝ) * (((w + 2 * μ : ℕ) : ℝ) + 1) / ((L - 2 * μ - 2 * w : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) ≤ (((Wset n L T).card + 2 * μ : ℕ) : ℝ) := Nat.cast_nonneg _
    calc _ ≤ 2 * ((w + 2 * μ : ℕ) : ℝ) * (((w + 2 * μ : ℕ) : ℝ) + 1) / ℓ :=
          div_le_div_of_nonneg_right (by nlinarith) (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by linarith) hℓleR
  have hcm : 0 ≤ (1 - 2 * (((Wset n L T).card + 2 * μ : ℕ) : ℝ) *
      (((Wset n L T).card + 2 * μ : ℕ) + 1) / ℓ) / Real.sqrt (2 * ℓ + 2) := by
    apply div_nonneg _ (Real.sqrt_nonneg _)
    push_cast at hratio hδ ⊢
    linarith
  -- `LBS ≤ LBR`
  have hg : 0 ≤ (2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T) := by
    have h1 : ((1024 * r₀ : ℕ) : ℝ) ≤ ((2 ^ T : ℕ) : ℝ) := by exact_mod_cast hT
    push_cast at h1
    have h2 : (2 : ℝ) ^ L = 2 ^ T * 2 ^ (L - T) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [h2]
    have : (0 : ℝ) ≤ 2 ^ (L - T) := by positivity
    nlinarith
  have hnum : 0 ≤ 1 - 2 * ((w + 2 * μ : ℕ) : ℝ) * (((w + 2 * μ : ℕ) : ℝ) + 1) /
      ((L - 2 * μ - 2 * w : ℕ) : ℝ) := by linarith
  have hB0 : 0 ≤ BF C₂ C c₄ L μ := le_trans (by positivity) (le_max_of_le_left (le_max_left _ _))
  have hLBS := LBS_le_LBR (L := L) (T := T) (μ := μ) (q₀ := (μ + 3) / 4) (K := KF CK L)
    (wc := (Wset n L T).card) (wl := (Wlow n L T (L - μ)).card) (w := w) (ℓ := ℓ)
    (ℓmin := L - 2 * μ - 2 * w) (r := ((range L).filter (fun k => IsRunStart n k)).card) (r₀ := r₀)
    (n := n) (η := etaF K₂ L) (B := BF C₂ C c₄ L μ) (c₁ := c₁) (K₁ := K₁) (C := C) (c₄ := c₄)
    hW hWl hℓ1 hℓmin hIle hruns hK1 hη0 hB0 (by linarith) hC (by omega) hnum hg
  exact theoremR_core hP1K (by linarith) hc₁.le hP2K (by linarith) hPNTK hC hc₃ hc₄.le
    (μ := μ) (q₀ := (μ + 3) / 4) (K := KF CK L) (η := etaF K₂ L)
    (t := Real.sqrt (8 * (KF CK L : ℝ) / ℓ)) hn3 hmer hpow (by omega) (by omega) (by omega)
    (by omega) (by omega) hfree hμexp hη0 hη1 ht hbig hcm ((hfin n hn3 hnX).trans hLBS)

open Classical in
/-- **Theorem R** as stated in Paper III: `Σ log p ≥ 2^L/(12√L) ≥ n/(12√L)`. The count
`n/(9L^{3/2})` of primes, stated after the theorem in the paper, is not formalized. -/
theorem theoremR_n (hP1 : P1) (hP2 : P2) (hPNT : PNT2) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) :
    ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size →
      ((range n.size).filter (fun k => IsRunStart n k)).card ≤ r₀ →
      (¬ ∃ k, Odd k ∧ n = 2 ^ k - 1) → (¬ ∃ j, n = 4 ^ j) →
      (2 : ℝ) ^ n.size / (12 * Real.sqrt n.size) ≤
          ∑ p ∈ (range n).filter (fun p => p.Prime ∧ s p = s (n - p)), Real.log p ∧
        (n : ℝ) / (12 * Real.sqrt n.size) ≤ (2 : ℝ) ^ n.size / (12 * Real.sqrt n.size) := by
  obtain ⟨L₀, h⟩ := theoremR hP1 hP2 hPNT hr₀
  refine ⟨L₀, fun n hn hr hmer hpow => ⟨h n hn hr hmer hpow, ?_⟩⟩
  have : (n : ℝ) ≤ 2 ^ n.size := by exact_mod_cast (Nat.lt_size_self n).le
  exact div_le_div_of_nonneg_right this (by positivity)

end DigitSums

#print axioms DigitSums.theoremR
#print axioms DigitSums.theoremR_n
