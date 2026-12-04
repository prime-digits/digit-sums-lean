import DigitSums.ClassificationBound

/-!
# Paper IIa, Section 3: an exponential sum and residue classes

Paper: `papers/paper-IIa-elementary/two_summands_elementary.tex`, Lemma `lem:fourier` and
Corollary `cor:classes`.

* `ee x = e(x) = exp(2πix)`; `dnorm x = ‖x‖`, the distance from `x` to the nearest integer.
* `lemma_fourier`: for `M ≥ 1`, `L = L(M)`, odd `q ≥ 3`, `q ∤ h` and real `α`,
  `|∑_{0 ≤ x ≤ M} e(α (s(x) - s(M - x)) + h x / q)| ≤ 2^L (1 - θ₀)^⌊L / W_q⌋` with
  `W_q = ⌈1.5 log₂ q⌉ + 2` and `θ₀ = (1 - cos(π/32)) / 4`.

Method. The sum is computed position by position along the chain of carries (`Ssum_succ`): a
free position multiplies by a factor of modulus `1`, a stuck position `j` by `e(-α) + e(α + 2^j t)`,
of modulus `2 |cos π v_j|`, `v_j = 2α + 2^j t`. A real majorant `Bm` follows the same recursion
with these moduli. Its total mass never increases, and on each block of `W_q` positions it drops by
the factor `1 - θ₀` (`Tm_block`), because each block contains two good positions at distance `1` or
`2` (`exists_good_pair`, the paper's Claim 1) and, from either carry, one of the two is stuck for at
least a quarter of the mass (the paper's Claim 2).
-/

namespace DigitSums

open Finset

/-! ### `e(x)` and the distance to the nearest integer -/

/-- `e(x) = exp(2πix)`. -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

theorem ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  rw [show 2 * (Real.pi : ℂ) * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

@[simp] theorem ee_zero : ee 0 = 1 := by simp [ee]

/-- `|e(a) + e(b)| = 2 |cos π (b - a)|`. -/
theorem norm_ee_add_ee (a b : ℝ) : ‖ee a + ee b‖ = 2 * |Real.cos (Real.pi * (b - a))| := by
  have h : ee a + ee b = ee ((a + b) / 2) * (2 * Complex.cos ((Real.pi * (b - a) : ℝ) : ℂ)) := by
    rw [Complex.two_cos]
    unfold ee
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
    rw [add_comm (Complex.exp _) (Complex.exp _)]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [h, norm_mul, norm_ee, one_mul, norm_mul, ← Complex.ofReal_cos]
  rw [Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- `‖x‖`: the distance from `x` to the nearest integer. -/
noncomputable def dnorm (x : ℝ) : ℝ := |x - round x|

theorem dnorm_nonneg (x : ℝ) : 0 ≤ dnorm x := abs_nonneg _

theorem dnorm_le_int (x : ℝ) (z : ℤ) : dnorm x ≤ |x - z| := round_le x z

theorem dnorm_neg (x : ℝ) : dnorm (-x) = dnorm x := by
  apply le_antisymm
  · calc dnorm (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := dnorm_le_int _ _
      _ = dnorm x := by unfold dnorm; push_cast; rw [← abs_neg]; ring_nf
  · calc dnorm x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := dnorm_le_int _ _
      _ = dnorm (-x) := by unfold dnorm; push_cast; rw [← abs_neg]; ring_nf

theorem dnorm_add_le (x y : ℝ) : dnorm (x + y) ≤ dnorm x + dnorm y := by
  calc dnorm (x + y) ≤ |x + y - ((round x + round y : ℤ) : ℝ)| := dnorm_le_int _ _
    _ = |(x - round x) + (y - round y)| := by push_cast; ring_nf
    _ ≤ dnorm x + dnorm y := abs_add_le _ _

theorem dnorm_sub_le (x y : ℝ) : dnorm (x - y) ≤ dnorm x + dnorm y := by
  rw [sub_eq_add_neg, ← dnorm_neg y]; exact dnorm_add_le _ _

theorem dnorm_two_mul_le (x : ℝ) : dnorm (2 * x) ≤ 2 * dnorm x := by
  calc dnorm (2 * x) ≤ |2 * x - ((2 * round x : ℤ) : ℝ)| := dnorm_le_int _ _
    _ = 2 * dnorm x := by
      unfold dnorm; push_cast
      rw [show 2 * x - 2 * (round x : ℝ) = 2 * (x - round x) by ring, abs_mul]; norm_num

/-- Doubling is exact below `1/4`: `‖2x‖ = 2‖x‖` if `‖x‖ < 1/4`. -/
theorem dnorm_two_mul {x : ℝ} (hx : dnorm x < 1 / 4) : dnorm (2 * x) = 2 * dnorm x := by
  apply le_antisymm (dnorm_two_mul_le x)
  by_contra hlt
  push Not at hlt
  set r := round (2 * x)
  have h1 : |2 * x - r| < 2 * dnorm x := hlt
  have h2 : |((r - 2 * round x : ℤ) : ℝ)| < 1 := by
    push_cast
    calc |(r : ℝ) - 2 * round x| = |(2 * x - 2 * round x) - (2 * x - r)| := by ring_nf
      _ ≤ |2 * x - 2 * round x| + |2 * x - r| := abs_sub _ _
      _ < 1 := by
        rw [show 2 * x - 2 * (round x : ℝ) = 2 * (x - round x) by ring, abs_mul]
        unfold dnorm at hx h1
        norm_num
        linarith
  have h3 : r - 2 * round x = 0 := by
    rw [← Int.abs_lt_one_iff]; exact_mod_cast h2
  have h4 : (r : ℝ) = 2 * round x := by
    have : (r : ℝ) - 2 * round x = 0 := by exact_mod_cast h3
    linarith
  rw [h4] at h1
  unfold dnorm at h1
  rw [show 2 * x - 2 * (round x : ℝ) = 2 * (x - round x) by ring, abs_mul] at h1
  norm_num at h1

theorem dnorm_four_mul {x : ℝ} (hx : dnorm x < 1 / 8) : dnorm (4 * x) = 4 * dnorm x := by
  have h2 := dnorm_two_mul (x := x) (by linarith)
  rw [show 4 * x = 2 * (2 * x) by ring, dnorm_two_mul (by rw [h2]; linarith), h2]
  ring

/-- `‖h/q‖ ≥ 1/q` when `q ∤ h`. -/
theorem dnorm_div_ge {h : ℤ} {q : ℕ} (hq : 0 < q) (hdvd : ¬ (q : ℤ) ∣ h) :
    1 / (q : ℝ) ≤ dnorm (h / q) := by
  unfold dnorm
  set r := round ((h : ℝ) / q)
  have hne : h - q * r ≠ 0 := by
    intro h0; apply hdvd; exact ⟨r, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((h - q * r : ℤ) : ℝ)| := by
    have := Int.one_le_abs hne
    exact_mod_cast this
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  rw [show (h : ℝ) / q - r = ((h - q * r : ℤ) : ℝ) / q by push_cast; field_simp, abs_div,
    abs_of_pos hqpos]
  exact div_le_div_of_nonneg_right h1 hqpos.le

/-- A good position contributes a factor at most `cos(π/32)`: if `‖v‖ ≥ 1/32` then
`|cos π v| ≤ cos(π/32)`. -/
theorem abs_cos_le_of_dnorm {v : ℝ} (hv : 1 / 32 ≤ dnorm v) :
    |Real.cos (Real.pi * v)| ≤ Real.cos (Real.pi / 32) := by
  set k := round v
  set δ := v - k with hδ
  have hδabs : |δ| = dnorm v := rfl
  have hhalf : |δ| ≤ 1 / 2 := abs_sub_round v
  have hcos : Real.cos (Real.pi * v) = (-1) ^ k * Real.cos (Real.pi * δ) := by
    rw [← Real.cos_add_int_mul_pi]; congr 1; rw [hδ]; ring
  rw [hcos, abs_mul, abs_neg_one_zpow, one_mul,
    ← Real.cos_abs, abs_mul, abs_of_pos Real.pi_pos]
  have hnn : 0 ≤ Real.cos (Real.pi * |δ|) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Real.pi_pos, abs_nonneg δ]
  rw [abs_of_nonneg hnn]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · nlinarith [Real.pi_pos]
  · rw [hδabs]; nlinarith [Real.pi_pos]

/-! ### The sum along the chain of carries -/

/-- `S_n(c) = ∑_{x < 2^n, c_n = c} e(α D_n(x) + t x)`. -/
noncomputable def Ssum (M : ℕ) (α t : ℝ) (n c : ℕ) : ℂ :=
  ∑ x ∈ range (2 ^ n), if carry M x n = c then ee (α * (Dst M x n : ℝ) + t * x) else 0

theorem carry_succ_of_lt {M x n : ℕ} (hx : x < 2 ^ n) :
    carry M x (n + 1) = stepC (bit M n) (carry M x n) 0 := by
  simpa using carry_add_two_pow_mul_succ (M := M) (ε := 0) hx (by norm_num)

theorem carry_succ_two_pow_add {M x n : ℕ} (hx : x < 2 ^ n) :
    carry M (2 ^ n + x) (n + 1) = stepC (bit M n) (carry M x n) 1 := by
  rw [add_comm]; simpa using carry_add_two_pow_mul_succ (M := M) (ε := 1) hx le_rfl

theorem Dst_succ_of_lt {M x n : ℕ} (hx : x < 2 ^ n) :
    Dst M x (n + 1) = Dst M x n + if carry M x n ≠ bit M n then -1 else 0 := by
  have := Dst_add_two_pow_mul_succ (M := M) (ε := 0) hx (by norm_num)
  simp only [mul_zero, add_zero, CharP.cast_eq_zero] at this
  rw [this]; norm_num

theorem Dst_succ_two_pow_add {M x n : ℕ} (hx : x < 2 ^ n) :
    Dst M (2 ^ n + x) (n + 1) = Dst M x n + if carry M x n ≠ bit M n then 1 else 0 := by
  rw [add_comm]
  have := Dst_add_two_pow_mul_succ (M := M) (ε := 1) hx le_rfl
  simp only [mul_one, Nat.cast_one] at this
  rw [this]; norm_num

/-- The bookkeeping of one position, for one `x`: `c0` is its carry, `m` the digit of `M`. -/
theorem step_term (c0 m c : ℕ) (hc0 : c0 ≤ 1) (hm : m ≤ 1) (hc : c ≤ 1) (A α τ : ℝ) :
    (if stepC m c0 0 = c then ee (A + α * ((if c0 ≠ m then -1 else 0 : ℤ) : ℝ)) else 0) +
      (if stepC m c0 1 = c then ee (A + α * ((if c0 ≠ m then 1 else 0 : ℤ) : ℝ) + τ) else 0) =
    (if c ≠ m then (if c0 = c then ee A else 0) * (ee (-α) + ee (α + τ)) else 0) +
      (if c0 = m then ee A else 0) * ee (τ * c) := by
  rcases (by omega : c0 = 0 ∨ c0 = 1) with rfl | rfl <;>
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;>
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
  simp [stepC, ee_add] <;> ring

/-- One position of the chain: a stuck position multiplies by `e(-α) + e(α + 2^n t)`, a free
position by `e(2^n t c)`. -/
theorem Ssum_succ (M : ℕ) (α t : ℝ) (n c : ℕ) (hc : c ≤ 1) :
    Ssum M α t (n + 1) c =
      (if c ≠ bit M n then Ssum M α t n c * (ee (-α) + ee (α + t * 2 ^ n)) else 0) +
        Ssum M α t n (bit M n) * ee (t * 2 ^ n * c) := by
  have hm := bit_le_one M n
  unfold Ssum
  rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
  rw [show (if c ≠ bit M n then (∑ x ∈ range (2 ^ n),
      if carry M x n = c then ee (α * (Dst M x n : ℝ) + t * x) else 0) *
        (ee (-α) + ee (α + t * 2 ^ n)) else 0) =
      ∑ x ∈ range (2 ^ n), (if c ≠ bit M n then (if carry M x n = c then
        ee (α * (Dst M x n : ℝ) + t * x) else 0) * (ee (-α) + ee (α + t * 2 ^ n)) else 0) by
    split_ifs <;> simp [sum_mul]]
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  have hx' : x < 2 ^ n := by simpa using hx
  rw [carry_succ_of_lt hx', carry_succ_two_pow_add hx', Dst_succ_of_lt hx',
    Dst_succ_two_pow_add hx']
  have e0 : α * ((Dst M x n + (if carry M x n ≠ bit M n then -1 else 0 : ℤ) : ℤ) : ℝ) + t * x
      = (α * (Dst M x n : ℝ) + t * x) +
        α * ((if carry M x n ≠ bit M n then -1 else 0 : ℤ) : ℝ) := by
    rw [Int.cast_add]; ring
  have e1 : α * ((Dst M x n + (if carry M x n ≠ bit M n then 1 else 0 : ℤ) : ℤ) : ℝ)
        + t * ((2 ^ n + x : ℕ) : ℝ)
      = (α * (Dst M x n : ℝ) + t * x) +
        α * ((if carry M x n ≠ bit M n then 1 else 0 : ℤ) : ℝ) + t * 2 ^ n := by
    rw [Int.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; ring
  rw [e0, e1]
  exact step_term _ _ _ (carry_le_one M x n) hm hc _ _ _

/-! ### The majorant and its mass -/

/-- The modulus of the factor at a stuck position `j`, halved: `|cos π v_j|`, `v_j = 2α + 2^j t`. -/
noncomputable def wgt (α t : ℝ) (j : ℕ) : ℝ := |Real.cos (Real.pi * (2 * α + t * 2 ^ j))|

theorem wgt_nonneg (α t : ℝ) (j : ℕ) : 0 ≤ wgt α t j := abs_nonneg _

theorem wgt_le_one (α t : ℝ) (j : ℕ) : wgt α t j ≤ 1 := Real.abs_cos_le_one _

/-- The majorant: `Bm n c` is `2^{-n}` times the sum, over the `x < 2^n` with `c_n = c`, of the
product of `|cos π v_j|` over the stuck positions `j < n`. -/
noncomputable def Bm (M : ℕ) (α t : ℝ) : ℕ → ℕ → ℝ
  | 0, c => if c = 0 then 1 else 0
  | n + 1, c => (if c ≠ bit M n then wgt α t n * Bm M α t n c else 0) + Bm M α t n (bit M n) / 2

theorem Bm_nonneg (M : ℕ) (α t : ℝ) : ∀ n c, 0 ≤ Bm M α t n c := by
  intro n
  induction n with
  | zero => intro c; simp only [Bm]; split_ifs <;> norm_num
  | succ n ih =>
    intro c
    simp only [Bm]
    have := ih c
    have := ih (bit M n)
    have := wgt_nonneg α t n
    split_ifs <;> positivity

theorem Ssum_zero (M : ℕ) (α t : ℝ) (c : ℕ) : Ssum M α t 0 c = if c = 0 then 1 else 0 := by
  simp [Ssum, Dst, eq_comm]

/-- The sum is bounded by `2^n` times the majorant. -/
theorem norm_Ssum_le (M : ℕ) (α t : ℝ) :
    ∀ n c, c ≤ 1 → ‖Ssum M α t n c‖ ≤ 2 ^ n * Bm M α t n c := by
  intro n
  induction n with
  | zero =>
    intro c _
    rw [Ssum_zero]; simp only [Bm, pow_zero, one_mul]
    split_ifs <;> simp
  | succ n ih =>
    intro c hc
    have hm := bit_le_one M n
    have hF : ‖ee (-α) + ee (α + t * 2 ^ n)‖ = 2 * wgt α t n := by
      rw [norm_ee_add_ee, wgt]; congr 3; ring
    rw [Ssum_succ M α t n c hc]
    simp only [Bm]
    have h1 := ih c hc
    have h2 := ih (bit M n) hm
    have hw := wgt_nonneg α t n
    by_cases hcm : c ≠ bit M n
    · rw [ite_eq_left hcm, ite_eq_left hcm]
      calc ‖Ssum M α t n c * (ee (-α) + ee (α + t * 2 ^ n)) +
            Ssum M α t n (bit M n) * ee (t * 2 ^ n * c)‖
          ≤ ‖Ssum M α t n c‖ * (2 * wgt α t n) + ‖Ssum M α t n (bit M n)‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, hF, norm_ee, mul_one]
        _ ≤ 2 ^ n * Bm M α t n c * (2 * wgt α t n) + 2 ^ n * Bm M α t n (bit M n) := by
            gcongr
        _ = 2 ^ (n + 1) * (wgt α t n * Bm M α t n c + Bm M α t n (bit M n) / 2) := by ring
    · rw [ite_eq_right hcm, ite_eq_right hcm, zero_add, zero_add, norm_mul, norm_ee, mul_one]
      push Not at hcm
      calc ‖Ssum M α t n (bit M n)‖ ≤ 2 ^ n * Bm M α t n (bit M n) := h2
        _ = 2 ^ (n + 1) * (Bm M α t n (bit M n) / 2) := by ring

/-- The total mass `T_n = B_n(0) + B_n(1)`. -/
noncomputable def Tm (M : ℕ) (α t : ℝ) (n : ℕ) : ℝ := Bm M α t n 0 + Bm M α t n 1

theorem Tm_zero (M : ℕ) (α t : ℝ) : Tm M α t 0 = 1 := by simp [Tm, Bm]

/-- One position loses the mass `(1 - |cos π v_n|)` times the stuck mass. -/
theorem Tm_succ (M : ℕ) (α t : ℝ) (n : ℕ) :
    Tm M α t (n + 1) = Tm M α t n - (1 - wgt α t n) * Bm M α t n (1 - bit M n) := by
  have hm := bit_le_one M n
  rcases (by omega : bit M n = 0 ∨ bit M n = 1) with h | h <;> simp [Tm, Bm, h] <;> ring

theorem Tm_succ_le (M : ℕ) (α t : ℝ) (n : ℕ) : Tm M α t (n + 1) ≤ Tm M α t n := by
  rw [Tm_succ]
  have := wgt_le_one α t n
  have := Bm_nonneg M α t n (1 - bit M n)
  nlinarith

theorem Tm_antitone (M : ℕ) (α t : ℝ) {a b : ℕ} (h : a ≤ b) : Tm M α t b ≤ Tm M α t a := by
  induction b, h using Nat.le_induction with
  | base => exact le_refl _
  | succ b _ ih => exact (Tm_succ_le M α t b).trans ih

theorem Tm_nonneg (M : ℕ) (α t : ℝ) (n : ℕ) : 0 ≤ Tm M α t n := by
  have := Bm_nonneg M α t n 0; have := Bm_nonneg M α t n 1; unfold Tm; linarith

/-- From either carry, half of the free mass goes to each carry. -/
theorem Bm_succ_ge (M : ℕ) (α t : ℝ) (n c : ℕ) : Bm M α t n (bit M n) / 2 ≤ Bm M α t (n + 1) c := by
  simp only [Bm]
  have := Bm_nonneg M α t n c
  have := wgt_nonneg α t n
  split_ifs <;> nlinarith

theorem Tm_split (M : ℕ) (α t : ℝ) (n : ℕ) :
    Tm M α t n = Bm M α t n (bit M n) + Bm M α t n (1 - bit M n) := by
  have hm := bit_le_one M n
  rcases (by omega : bit M n = 0 ∨ bit M n = 1) with h | h <;> simp [Tm, h, add_comm]

/-- **Claims 1 and 2 combined on one block**: if the positions `j` and `j + δ`, `δ ∈ {1, 2}`, both
have `|cos π v| ≤ κ`, the mass after `j + δ` is at most `1 - (1 - κ)/4` times the mass at `j`. -/
theorem Tm_block (M : ℕ) (α t : ℝ) {κ : ℝ} (hκ : κ ≤ 1) {j δ : ℕ} (hδ : δ = 1 ∨ δ = 2)
    (hj : wgt α t j ≤ κ) (hjδ : wgt α t (j + δ) ≤ κ) :
    Tm M α t (j + δ + 1) ≤ (1 - (1 - κ) / 4) * Tm M α t j := by
  have hT0 := Tm_succ M α t j
  have hsplit := Tm_split M α t j
  have hB0 := Bm_nonneg M α t j (1 - bit M j)
  have hB0' := Bm_nonneg M α t j (bit M j)
  have hloss0 : (1 - κ) * Bm M α t j (1 - bit M j) ≤ (1 - wgt α t j) * Bm M α t j (1 - bit M j) :=
    mul_le_mul_of_nonneg_right (by linarith) hB0
  rcases hδ with rfl | rfl
  · have hT1 := Tm_succ M α t (j + 1)
    have hB1 := Bm_succ_ge M α t j (1 - bit M (j + 1))
    have hB1n := Bm_nonneg M α t (j + 1) (1 - bit M (j + 1))
    have hloss1 : (1 - κ) * Bm M α t (j + 1) (1 - bit M (j + 1)) ≤
        (1 - wgt α t (j + 1)) * Bm M α t (j + 1) (1 - bit M (j + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hB1n
    have h1k : 0 ≤ 1 - κ := by linarith
    have : (1 - κ) * (Bm M α t j (bit M j) / 2) ≤ (1 - κ) * Bm M α t (j + 1) (1 - bit M (j + 1)) :=
      mul_le_mul_of_nonneg_left hB1 h1k
    nlinarith
  · have hT1 := Tm_succ_le M α t (j + 1)
    have hT2 := Tm_succ M α t (j + 2)
    have hB1 := Bm_succ_ge M α t j (bit M (j + 1))
    have hB2 := Bm_succ_ge M α t (j + 1) (1 - bit M (j + 2))
    have hB2n := Bm_nonneg M α t (j + 2) (1 - bit M (j + 2))
    have hloss2 : (1 - κ) * Bm M α t (j + 2) (1 - bit M (j + 2)) ≤
        (1 - wgt α t (j + 2)) * Bm M α t (j + 2) (1 - bit M (j + 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) hB2n
    have h1k : 0 ≤ 1 - κ := by linarith
    have : (1 - κ) * (Bm M α t j (bit M j) / 4) ≤ (1 - κ) * Bm M α t (j + 2) (1 - bit M (j + 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) h1k
    nlinarith

/-- If every block of `W` positions contains a good pair, the mass after `k W` positions is at most
`(1 - (1 - κ)/4)^k`. -/
theorem Tm_blocks (M : ℕ) (α t : ℝ) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1) (W : ℕ)
    (hgood : ∀ a, ∃ j δ, (δ = 1 ∨ δ = 2) ∧ a ≤ j ∧ j + δ + 1 ≤ a + W ∧
      wgt α t j ≤ κ ∧ wgt α t (j + δ) ≤ κ) :
    ∀ k, Tm M α t (k * W) ≤ (1 - (1 - κ) / 4) ^ k := by
  intro k
  induction k with
  | zero => simp [Tm_zero]
  | succ k ih =>
    obtain ⟨j, δ, hδ, h1, h2, hj, hjδ⟩ := hgood (k * W)
    have hb := Tm_block M α t hκ hδ hj hjδ
    have hmono1 := Tm_antitone M α t (show j + δ + 1 ≤ (k + 1) * W by rw [add_mul]; omega)
    have hmono2 := Tm_antitone M α t h1
    have hθ : 0 ≤ 1 - (1 - κ) / 4 := by linarith
    calc Tm M α t ((k + 1) * W) ≤ Tm M α t (j + δ + 1) := hmono1
      _ ≤ (1 - (1 - κ) / 4) * Tm M α t j := hb
      _ ≤ (1 - (1 - κ) / 4) * Tm M α t (k * W) := mul_le_mul_of_nonneg_left hmono2 hθ
      _ ≤ (1 - (1 - κ) / 4) * (1 - (1 - κ) / 4) ^ k := mul_le_mul_of_nonneg_left ih hθ
      _ = (1 - (1 - κ) / 4) ^ (k + 1) := by ring

/-! ### Claim 1: every block contains a good pair -/

/-- Moving along bad positions: from a bad position, the next or the one after is bad, and the
distance `u` to the integers doubles at each step. -/
theorem reach {bad : ℕ → Prop} {u : ℕ → ℝ} {a W j0 : ℕ} (ha : a ≤ j0) (hj0 : bad j0)
    (hstep : ∀ p, a ≤ p → bad p → p + 3 ≤ a + W →
      (bad (p + 1) ∧ 2 * u p ≤ u (p + 1)) ∨ (bad (p + 2) ∧ 4 * u p ≤ u (p + 2))) :
    ∀ k, j0 + k + 2 ≤ a + W → ∃ p, bad p ∧ j0 + k ≤ p ∧ p ≤ j0 + k + 1 ∧
      (2 : ℝ) ^ (p - j0) * u j0 ≤ u p := by
  intro k
  induction k with
  | zero => intro _; exact ⟨j0, hj0, by omega, by omega, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨p, hp, h1, h2, hu⟩ := ih (by omega)
    rcases (by omega : p = j0 + k + 1 ∨ p = j0 + k) with hpk | hpk
    · exact ⟨p, hp, by omega, by omega, hu⟩
    · rcases hstep p (by omega) hp (by omega) with ⟨hb, hu2⟩ | ⟨hb, hu4⟩
      · refine ⟨p + 1, hb, by omega, by omega, ?_⟩
        rw [show p + 1 - j0 = (p - j0) + 1 by omega, pow_succ]
        nlinarith
      · refine ⟨p + 2, hb, by omega, by omega, ?_⟩
        rw [show p + 2 - j0 = (p - j0) + 2 by omega, pow_add]
        nlinarith

/-- `W_q = ⌈1.5 log₂ q⌉ + 2`. -/
noncomputable def Wq (q : ℕ) : ℕ := ⌈(1.5 : ℝ) * Real.logb 2 q⌉₊ + 2

theorem Wq_ge_four {q : ℕ} (hq : 2 ≤ q) : 4 ≤ Wq q := by
  unfold Wq
  have hl : 1 ≤ Real.logb 2 (q : ℝ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hq)
  have : (1 : ℝ) < ⌈(1.5 : ℝ) * Real.logb 2 q⌉₊ := lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
  have : 1 < ⌈(1.5 : ℝ) * Real.logb 2 q⌉₊ := by exact_mod_cast this
  omega

theorem q_le_two_pow_Wq {q : ℕ} (hq : 1 ≤ q) : (q : ℝ) ≤ 2 ^ Wq q := by
  have hl : 0 ≤ Real.logb 2 (q : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hq)
  have hW : Real.logb 2 q ≤ (Wq q : ℝ) := by
    unfold Wq; push_cast
    have := Nat.le_ceil ((1.5 : ℝ) * Real.logb 2 q)
    linarith
  calc (q : ℝ) = 2 ^ Real.logb 2 q := (Real.rpow_logb (by norm_num) (by norm_num)
        (by exact_mod_cast hq)).symm
    _ ≤ 2 ^ (Wq q : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hW
    _ = 2 ^ Wq q := Real.rpow_natCast _ _

/-- **Claim 1.** Let `t = h/q` with `q ≥ 3` odd and `q ∤ h`, and `v_j = 2α + 2^j t`. Every block
of `W_q` consecutive positions contains two good positions (`‖v_j‖ ≥ 1/32`) at distance `1` or
`2`. -/
theorem exists_good_pair {q : ℕ} (hq : 3 ≤ q) (hodd : q % 2 = 1) {h : ℤ}
    (hdvd : ¬ (q : ℤ) ∣ h) (α : ℝ) (a : ℕ) :
    ∃ j δ, (δ = 1 ∨ δ = 2) ∧ a ≤ j ∧ j + δ + 1 ≤ a + Wq q ∧
      1 / 32 ≤ dnorm (2 * α + (h / q : ℝ) * 2 ^ j) ∧
      1 / 32 ≤ dnorm (2 * α + (h / q : ℝ) * 2 ^ (j + δ)) := by
  set W := Wq q with hWdef
  set t : ℝ := h / q with htdef
  set v : ℕ → ℝ := fun j => 2 * α + t * 2 ^ j with hvdef
  set u : ℕ → ℝ := fun j => dnorm (t * 2 ^ j) with hudef
  have hW4 : 4 ≤ W := Wq_ge_four (by omega)
  by_contra H
  push Not at H
  -- `H j δ`: no good pair
  have Hgood : ∀ j δ, (δ = 1 ∨ δ = 2) → a ≤ j → j + δ + 1 ≤ a + W →
      1 / 32 ≤ dnorm (v j) → dnorm (v (j + δ)) < 1 / 32 := by
    intro j δ hδ h1 h2 h3
    exact H j δ hδ h1 h2 h3
  -- two consecutive bad positions
  obtain ⟨i, hi, hi1⟩ : ∃ i, dnorm (v i) < 1 / 32 ∧ dnorm (v (i + 1)) < 1 / 32 := by
    by_cases ha : dnorm (v a) < 1 / 32
    · by_cases ha1 : dnorm (v (a + 1)) < 1 / 32
      · exact ⟨a, ha, ha1⟩
      · push Not at ha1
        exact ⟨a + 2, Hgood (a + 1) 1 (Or.inl rfl) (by omega) (by omega) ha1,
          Hgood (a + 1) 2 (Or.inr rfl) (by omega) (by omega) ha1⟩
    · push Not at ha
      exact ⟨a + 1, Hgood a 1 (Or.inl rfl) le_rfl (by omega) ha,
        Hgood a 2 (Or.inr rfl) le_rfl (by omega) ha⟩
  -- so `‖2α‖ < 3/32`
  have h2α : dnorm (2 * α) < 3 / 32 := by
    have e : 2 * α = 2 * v i - v (i + 1) := by simp only [hvdef]; rw [pow_succ]; ring
    rw [e]
    have := dnorm_sub_le (2 * v i) (v (i + 1))
    have := dnorm_two_mul_le (v i)
    linarith
  -- at a bad position, `u < 1/8`
  have hbad : ∀ j, dnorm (v j) < 1 / 32 → u j < 1 / 8 := by
    intro j hj
    have e : t * 2 ^ j = v j - 2 * α := by simp only [hvdef]; ring
    simp only [hudef]
    rw [e]
    have := dnorm_sub_le (v j) (2 * α)
    linarith
  -- `u j ≥ 1/q` everywhere
  have hqpos : 0 < q := by omega
  have hu_lower : ∀ j, 1 / (q : ℝ) ≤ u j := by
    intro j
    have hcop : IsCoprime (q : ℤ) ((2 : ℤ) ^ j) := by
      have h2q : Nat.Coprime 2 q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
      have := Nat.isCoprime_iff_coprime.2 (h2q.symm.pow_right j)
      exact_mod_cast this
    have hnd : ¬ (q : ℤ) ∣ h * 2 ^ j := fun hd => hdvd (hcop.dvd_of_dvd_mul_right hd)
    have := dnorm_div_ge hqpos hnd
    simp only [hudef, htdef]
    convert this using 2
    push_cast; ring
  -- the first bad position of the block
  obtain ⟨j0, hj0a, hj0a1, hj0⟩ : ∃ j0, a ≤ j0 ∧ j0 ≤ a + 1 ∧ dnorm (v j0) < 1 / 32 := by
    by_cases ha : dnorm (v a) < 1 / 32
    · exact ⟨a, le_rfl, by omega, ha⟩
    · push Not at ha
      exact ⟨a + 1, by omega, le_rfl, Hgood a 1 (Or.inl rfl) le_rfl (by omega) ha⟩
  have hstep : ∀ p, a ≤ p → dnorm (v p) < 1 / 32 → p + 3 ≤ a + W →
      (dnorm (v (p + 1)) < 1 / 32 ∧ 2 * u p ≤ u (p + 1)) ∨
        (dnorm (v (p + 2)) < 1 / 32 ∧ 4 * u p ≤ u (p + 2)) := by
    intro p hp hbp hpW
    have hup := hbad p hbp
    have hu1 : u (p + 1) = 2 * u p := by
      simp only [hudef]
      rw [show t * 2 ^ (p + 1) = 2 * (t * 2 ^ p) by rw [pow_succ]; ring]
      exact dnorm_two_mul (by simp only [hudef] at hup; linarith)
    have hu2 : u (p + 2) = 4 * u p := by
      simp only [hudef]
      rw [show t * 2 ^ (p + 2) = 4 * (t * 2 ^ p) by rw [pow_add]; ring]
      exact dnorm_four_mul (by simpa [hudef] using hup)
    by_cases hb1 : dnorm (v (p + 1)) < 1 / 32
    · exact Or.inl ⟨hb1, hu1.ge⟩
    · push Not at hb1
      exact Or.inr ⟨Hgood (p + 1) 1 (Or.inl rfl) (by omega) (by omega) hb1, hu2.ge⟩
  obtain ⟨p, hp, hp1, _, hup⟩ := reach (bad := fun j => dnorm (v j) < 1 / 32) (u := u)
    hj0a hj0 hstep (a + W - 2 - j0) (by omega)
  -- contradiction: `2^(W-3) / q ≤ u p < 1/8`, but `2^W ≥ q`
  have hupb := hbad p hp
  have hu0 := hu_lower j0
  have hpow : (2 : ℝ) ^ (W - 3) ≤ 2 ^ (p - j0) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hqW := q_le_two_pow_Wq (q := q) (by omega)
  rw [← hWdef] at hqW
  have hWsplit : (2 : ℝ) ^ W = 2 ^ (W - 3) * 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have h1 : (2 : ℝ) ^ (W - 3) * (1 / q) ≤ u p := by
    calc (2 : ℝ) ^ (W - 3) * (1 / q) ≤ 2 ^ (p - j0) * u j0 := by gcongr
      _ ≤ u p := hup
  rw [mul_one_div, div_le_iff₀ hqR] at h1
  nlinarith

/-! ### Lemma 5 -/

/-- `θ₀ = (1 - cos(π/32)) / 4`. -/
noncomputable def θ₀ : ℝ := (1 - Real.cos (Real.pi / 32)) / 4

/-- The sum over `x ≤ M` is the sum along the chain with final carry `0`. -/
theorem sum_le_M_eq_Ssum {M L : ℕ} (hM : M < 2 ^ L) (α t : ℝ) :
    ∑ x ∈ range (M + 1), ee (α * ((s x : ℝ) - s (M - x)) + t * x) = Ssum M α t L 0 := by
  unfold Ssum
  rw [← sum_filter]
  have hsub : (range (2 ^ L)).filter (fun x => carry M x L = 0) = range (M + 1) := by
    ext x
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hx, hc⟩; have := (chain_a_le_iff hx hM).2 hc; omega
    · intro hx; exact ⟨by omega, (chain_a_le_iff (by omega) hM).1 (by omega)⟩
  rw [hsub]
  apply sum_congr rfl
  intro x hx
  have hxM : x ≤ M := by simp at hx; omega
  have hxL : x < 2 ^ L := by omega
  have hD := chain_b hxL hM hxM
  rw [← Dst_eq_filter] at hD
  rw [← hD]
  push_cast
  ring_nf

/-- **Lemma 5** (`lem:fourier`). Let `L = L(M)`, `q ≥ 3` odd, `h` an integer not divisible by `q`,
and `α` real. Then `|∑_{0 ≤ x ≤ M} e(α (s(x) - s(M - x)) + h x / q)| ≤ 2^L (1 - θ₀)^⌊L / W_q⌋`.
(The paper assumes `M ≥ 1`; the bound holds for every `M`.) -/
theorem lemma_fourier (M : ℕ) {q : ℕ} (hq : 3 ≤ q) (hodd : q % 2 = 1) {h : ℤ}
    (hdvd : ¬ (q : ℤ) ∣ h) (α : ℝ) :
    ‖∑ x ∈ range (M + 1), ee (α * ((s x : ℝ) - s (M - x)) + h * x / q)‖ ≤
      2 ^ M.size * (1 - θ₀) ^ (M.size / Wq q) := by
  set L := M.size
  have hML : M < 2 ^ L := Nat.lt_size_self M
  have e : ∀ x : ℕ, α * ((s x : ℝ) - s (M - x)) + h * x / q =
      α * ((s x : ℝ) - s (M - x)) + (h / q : ℝ) * x := by intro x; ring
  simp only [e]
  rw [sum_le_M_eq_Ssum hML]
  set κ := Real.cos (Real.pi / 32)
  have hκ1 : κ ≤ 1 := Real.cos_le_one _
  have hκ0 : 0 ≤ κ := Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos],
    by nlinarith [Real.pi_pos]⟩
  have hgood : ∀ a, ∃ j δ, (δ = 1 ∨ δ = 2) ∧ a ≤ j ∧ j + δ + 1 ≤ a + Wq q ∧
      wgt α (h / q) j ≤ κ ∧ wgt α (h / q) (j + δ) ≤ κ := by
    intro a
    obtain ⟨j, δ, hδ, h1, h2, g1, g2⟩ := exists_good_pair hq hodd hdvd α a
    exact ⟨j, δ, hδ, h1, h2, abs_cos_le_of_dnorm g1, abs_cos_le_of_dnorm g2⟩
  have hblocks := Tm_blocks M α (h / q) hκ0 hκ1 (Wq q) hgood (L / Wq q)
  have hmono := Tm_antitone M α (h / q) (Nat.div_mul_le_self L (Wq q))
  have hnorm := norm_Ssum_le M α (h / q) L 0 (by norm_num)
  have hB1 := Bm_nonneg M α (h / q) L 1
  have hθ : 1 - (1 - κ) / 4 = 1 - θ₀ := by unfold θ₀; ring
  rw [hθ] at hblocks
  have hTm : Bm M α (h / q) L 0 ≤ Tm M α (h / q) L := by unfold Tm; linarith
  calc ‖Ssum M α (h / q) L 0‖ ≤ 2 ^ L * Bm M α (h / q) L 0 := hnorm
    _ ≤ 2 ^ L * Tm M α (h / q) L := by gcongr
    _ ≤ 2 ^ L * (1 - θ₀) ^ (L / Wq q) := by
      gcongr
      exact hmono.trans hblocks

/-! ### Corollary 6 -/

theorem ee_eq_one_iff (y : ℝ) : ee y = 1 ↔ ∃ n : ℤ, y = n := by
  unfold ee
  rw [Complex.exp_eq_one_iff]
  have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : (2 * (Real.pi : ℂ) * Complex.I) * (y : ℂ) = (2 * Real.pi * Complex.I) * (n : ℂ) := by
      rw [hn]; ring
    have h2 := mul_left_cancel₀ hne h1
    exact_mod_cast h2
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

theorem ee_mul_nat (k : ℕ) (y : ℝ) : ee (k * y) = ee y ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← ih, ← ee_add]; congr 1; push_cast; ring

/-- Orthogonality: `∑_{k < N} e(k m / N) = N` if `N ∣ m`, and `0` otherwise. -/
theorem sum_ee_div {N : ℕ} (hN : 0 < N) (m : ℤ) :
    ∑ k ∈ range N, ee ((k : ℝ) * (m : ℝ) / N) = if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hNR : (N : ℝ) ≠ 0 := by positivity
  have e : ∀ k : ℕ, ee ((k : ℝ) * (m : ℝ) / N) = ee ((m : ℝ) / N) ^ k := by
    intro k; rw [← ee_mul_nat]; congr 1; ring
  simp only [e]
  split_ifs with hd
  · obtain ⟨c, hc⟩ := hd
    have : ee ((m : ℝ) / N) = 1 := by
      rw [ee_eq_one_iff]; exact ⟨c, by rw [hc]; push_cast; field_simp⟩
    simp [this]
  · have hne : ee ((m : ℝ) / N) ≠ 1 := by
      rw [Ne, ee_eq_one_iff]
      rintro ⟨n, hn⟩
      apply hd
      refine ⟨n, ?_⟩
      have : (m : ℝ) = N * n := by rw [div_eq_iff hNR] at hn; linarith
      exact_mod_cast this
    rw [geom_sum_eq hne, ← ee_mul_nat]
    have : ee ((N : ℝ) * ((m : ℝ) / N)) = 1 := by
      rw [ee_eq_one_iff]; exact ⟨m, by field_simp⟩
    rw [this]; simp

/-- Detecting a residue class: `[x ≡ r (mod q)] = q⁻¹ ∑_{j < q} e(j (x - r) / q)`. -/
theorem ind_modEq {q : ℕ} (hq : 0 < q) (x r : ℕ) :
    (if x ≡ r [MOD q] then (1 : ℂ) else 0) =
      (1 / q : ℂ) * ∑ j ∈ range q, ee ((j : ℝ) * (((x : ℤ) - r : ℤ) : ℝ) / q) := by
  rw [sum_ee_div hq]
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hiff : x ≡ r [MOD q] ↔ (q : ℤ) ∣ ((x : ℤ) - r) := by
    rw [Nat.modEq_iff_dvd, ← dvd_neg, neg_sub]
  by_cases h : x ≡ r [MOD q]
  · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]; field_simp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.2 h'))]; simp

/-- Detecting a value: for `|D - d| < N`, `[D = d] = N⁻¹ ∑_{k < N} e(k (D - d) / N)`. -/
theorem ind_eq {N : ℕ} (hN : 0 < N) {D d : ℤ} (h : |D - d| < N) :
    (if D = d then (1 : ℂ) else 0) =
      (1 / N : ℂ) * ∑ k ∈ range N, ee ((k : ℝ) * ((D - d : ℤ) : ℝ) / N) := by
  rw [sum_ee_div hN]
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hiff : D = d ↔ (N : ℤ) ∣ (D - d) := by
    constructor
    · intro h'; rw [h', sub_self]; exact dvd_zero _
    · rintro ⟨c, hc⟩
      have : |(N : ℤ) * c| < N := by rw [← hc]; exact h
      rw [abs_mul, abs_of_pos (by exact_mod_cast hN)] at this
      have hc0 : c = 0 := by
        have : |c| < 1 := by nlinarith
        exact Int.abs_lt_one_iff.1 this
      rw [hc0, mul_zero, sub_eq_zero] at hc
      exact hc
  by_cases h' : D = d
  · rw [ite_eq_left h', ite_eq_left (hiff.1 h')]; field_simp
  · rw [ite_eq_right h', ite_eq_right (fun h'' => h' (hiff.2 h''))]; simp

theorem s_le_of_lt_two_pow {x L : ℕ} (hx : x < 2 ^ L) : s x ≤ L := by
  rw [s_eq_sum_bit hx]
  calc ∑ j ∈ range L, bit x j ≤ ∑ j ∈ range L, 1 := sum_le_sum (fun j _ => bit_le_one x j)
    _ = L := by simp

/-- **Corollary 6** (`cor:classes`). With `L = L(M)`, odd `q ≥ 3`, every integer `d` and every
residue `r`:
`|#{0 ≤ x ≤ M : x ≡ r (mod q), s(x) - s(M - x) = d} - N^{(d)}(M) / q| ≤ 2^L (1 - θ₀)^⌊L/W_q⌋`. -/
theorem cor_classes (M : ℕ) {q : ℕ} (hq : 3 ≤ q) (hodd : q % 2 = 1) (d : ℤ) (r : ℕ) :
    |(((range (M + 1)).filter (fun x => x ≡ r [MOD q] ∧ (s x : ℤ) - s (M - x) = d)).card : ℝ)
      - (Nd d M : ℝ) / q| ≤ 2 ^ M.size * (1 - θ₀) ^ (M.size / Wq q) := by
  set L := M.size
  set B := (2 : ℝ) ^ L * (1 - θ₀) ^ (L / Wq q) with hBdef
  have hML : M < 2 ^ L := Nat.lt_size_self M
  have hqpos : 0 < q := by omega
  set N := L + d.natAbs + 1 with hNdef
  have hNpos : 0 < N := by omega
  -- `D(x) = s x - s (M - x)` and its range
  have hD : ∀ x ∈ range (M + 1), |((s x : ℤ) - s (M - x)) - d| < N := by
    intro x hx
    have hxM : x ≤ M := by simp at hx; omega
    have h1 := s_le_of_lt_two_pow (show x < 2 ^ L by omega)
    have h2 := s_le_of_lt_two_pow (show M - x < 2 ^ L by omega)
    rw [abs_lt]; constructor <;> omega
  -- the count, as a complex number
  have hcount : ((((range (M + 1)).filter
      (fun x => x ≡ r [MOD q] ∧ (s x : ℤ) - s (M - x) = d)).card : ℝ) : ℂ) =
      ∑ x ∈ range (M + 1), (if x ≡ r [MOD q] then (1 : ℂ) else 0) *
        (if (s x : ℤ) - s (M - x) = d then (1 : ℂ) else 0) := by
    push_cast
    rw [card_filter]
    push_cast
    apply sum_congr rfl
    intro x _
    by_cases h1 : x ≡ r [MOD q] <;> by_cases h2 : (s x : ℤ) - s (M - x) = d <;> simp [h1, h2]
  have hNd : ((Nd d M : ℝ) : ℂ) = ∑ x ∈ range (M + 1),
      (if (s x : ℤ) - s (M - x) = d then (1 : ℂ) else 0) := by
    unfold Nd
    push_cast
    rw [card_filter]
    push_cast
    rfl
  -- `E j = ∑_x e(j (x - r) / q) [D = d]`
  set E : ℕ → ℂ := fun j => ∑ x ∈ range (M + 1),
    ee ((j : ℝ) * (((x : ℤ) - r : ℤ) : ℝ) / q) *
      (if (s x : ℤ) - s (M - x) = d then (1 : ℂ) else 0) with hEdef
  have hsplit : ((((range (M + 1)).filter
      (fun x => x ≡ r [MOD q] ∧ (s x : ℤ) - s (M - x) = d)).card : ℝ) : ℂ) =
      (1 / q : ℂ) * ∑ j ∈ range q, E j := by
    rw [hcount]
    simp only [ind_modEq hqpos, hEdef, mul_sum, sum_mul, mul_assoc]
    rw [sum_comm]
  have hE0 : E 0 = ((Nd d M : ℝ) : ℂ) := by
    rw [hNd, hEdef]; simp
  have hEj : ∀ j ∈ range q, 1 ≤ j → ‖E j‖ ≤ B := by
    intro j hj hj1
    have hjq : j < q := by simpa using hj
    have hdvd : ¬ (q : ℤ) ∣ (j : ℤ) := by
      intro hd
      have := Int.le_of_dvd (by exact_mod_cast hj1) hd
      omega
    have hE : E j = (1 / N : ℂ) * ∑ k ∈ range N,
        ee (-((j : ℝ) * r / q) - (k : ℝ) * d / N) *
          ∑ x ∈ range (M + 1), ee (((k : ℝ) / N) * ((s x : ℝ) - s (M - x)) + (j : ℤ) * x / q) := by
      rw [hEdef]
      simp only
      rw [mul_sum]
      rw [show (∑ x ∈ range (M + 1), ee ((j : ℝ) * (((x : ℤ) - r : ℤ) : ℝ) / q) *
          (if (s x : ℤ) - s (M - x) = d then (1 : ℂ) else 0)) =
          ∑ x ∈ range (M + 1), ee ((j : ℝ) * (((x : ℤ) - r : ℤ) : ℝ) / q) *
            ((1 / N : ℂ) * ∑ k ∈ range N,
              ee ((k : ℝ) * ((((s x : ℤ) - s (M - x)) - d : ℤ) : ℝ) / N)) from
        sum_congr rfl (fun x hx => by rw [ind_eq hNpos (hD x hx)])]
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro x _
      rw [mul_left_comm, ← ee_add, ← ee_add]
      congr 2
      push_cast
      ring
    rw [hE, norm_mul]
    have hN1 : ‖(1 / N : ℂ)‖ = 1 / N := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [hN1]
    calc 1 / (N : ℝ) * ‖∑ k ∈ range N, ee (-((j : ℝ) * r / q) - (k : ℝ) * d / N) *
          ∑ x ∈ range (M + 1), ee (((k : ℝ) / N) * ((s x : ℝ) - s (M - x)) + (j : ℤ) * x / q)‖
        ≤ 1 / (N : ℝ) * ∑ k ∈ range N, B := by
          gcongr
          refine (norm_sum_le _ _).trans (sum_le_sum (fun k _ => ?_))
          rw [norm_mul, norm_ee, one_mul]
          exact lemma_fourier M hq hodd hdvd _
      _ = B := by
          rw [sum_const, card_range, nsmul_eq_mul]
          field_simp
  -- assemble
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have key : ((((range (M + 1)).filter
      (fun x => x ≡ r [MOD q] ∧ (s x : ℤ) - s (M - x) = d)).card : ℝ) : ℂ)
      - ((Nd d M : ℝ) / q : ℝ) = (1 / q : ℂ) * ∑ j ∈ (range q).erase 0, E j := by
    rw [hsplit, ← add_sum_erase _ _ (by simp; omega : 0 ∈ range q), hE0]
    push_cast
    ring
  have hB0 : 0 ≤ B := by
    have : 0 ≤ 1 - θ₀ := by
      unfold θ₀; have := Real.cos_le_one (Real.pi / 32); have := Real.neg_one_le_cos (Real.pi / 32)
      linarith
    positivity
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, key, norm_mul]
  have hq1 : ‖(1 / q : ℂ)‖ = 1 / q := by rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hq1]
  have hsum : ‖∑ j ∈ (range q).erase 0, E j‖ ≤ (q - 1 : ℝ) * B := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ (range q).erase 0, ‖E j‖ ≤ ∑ j ∈ (range q).erase 0, B :=
          sum_le_sum (fun j hj => hEj j (mem_of_mem_erase hj)
            (Nat.one_le_iff_ne_zero.2 (ne_of_mem_erase hj)))
      _ = (q - 1 : ℝ) * B := by
          rw [sum_const, card_erase_of_mem (by simp; omega), card_range, nsmul_eq_mul]
          push_cast [show 1 ≤ q by omega]
          ring
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  calc 1 / (q : ℝ) * ‖∑ j ∈ (range q).erase 0, E j‖ ≤ 1 / q * ((q - 1 : ℝ) * B) := by gcongr
    _ ≤ B := by
      rw [← mul_assoc, show 1 / (q : ℝ) * (q - 1) = 1 - 1 / q by field_simp]
      have : 0 ≤ 1 / (q : ℝ) * B := by positivity
      nlinarith

end DigitSums

#print axioms DigitSums.lemma_fourier
#print axioms DigitSums.cor_classes
