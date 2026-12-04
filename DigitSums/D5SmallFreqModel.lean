import DigitSums.TheoremR
import DigitSums.LemmaAprime

/-!
# D3 `lem:carries` (ii), (iv) and D5 Proposition F (F1): the model of the carries

Paper: `papers/D3-pascal/primes_in_pascals_triangle.tex`, Section 3.2 (`lem:carries`), quoted in
`papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex`, Section 5.2, Proposition F (F1).

The model for an integer `n`: `V` uniform on `{0, …, 2^λ - 1}` and `V' = (n - V) mod 2^λ`
(`V' lam n v`, written `(n + 2·2^λ - v) mod 2^λ` to stay in `ℕ`). `En lam n F` is the expectation
of `F(V, V')`. With `I = [μ, λ)`, `s_I(u) = Σ_{j ∈ I} ε_j(u)` (`sI`), the model characteristic
function is `Φ_n(γ) = E e(γ (s_I(V) - s_I(V')))` (`Phi`).

Main results (no hypotheses):
* `Phi_eq_cos`: `Φ_n(γ) = E[cos(2πγ)^{N_1}]`, `N_1` the number of `j ∈ I` with
  `ε_j(V) ≠ ε_j(V')` (equivalently `a_j + a'_j = 1`: the stuck positions in `I`). This is
  `lem:carries` (ii). The proof is a recursion over the digits from the bottom (`T_succ`): the
  digit-sum `T` depends on the weights `φ_j` only through `φ_j(0)` and `φ_j(1) + φ_j(-1)`
  (`T_congr`), since a position with `σ_j = 1` has the two pairs `(0,1)`, `(1,0)` with the same
  carry out, and a position with `σ_j ∈ {0, 2}` has `a_j = a'_j`.
* `PhiR_nonneg`: `Φ_n(γ) ≥ 0` for `|γ| ≤ 1/4`.
* `integral_PhiR_ge` (`lem:carries` (iv)): `∫_{-η}^{η} Φ_n ≥ 1/(2π√ℓ)` whenever
  `1/(2π√ℓ) ≤ η ≤ 1/4`, `ℓ = λ - μ ≥ 1` (the part of (E0) that (iv) uses).
* `sum_V'`: `v ↦ V'` is a bijection of `[0, 2^λ)` (it is an involution), so `V'` is uniform.
-/

namespace DigitSums.D5SmallFreq

open Finset Real DigitSums

/-! ## The partner of `v` with a carry-in -/

/-- The residue of `m - v - c` modulo `2^λ` (for `v < 2^λ`, `c ≤ 1`). -/
def pt (lam m c v : ℕ) : ℕ := (m + 2 * 2 ^ lam - v - c) % 2 ^ lam

theorem pt_lt (lam m c v : ℕ) : pt lam m c v < 2 ^ lam := Nat.mod_lt _ (by positivity)

theorem pt_modEq {lam m c v : ℕ} (hv : v < 2 ^ lam) (hc : c ≤ 1) :
    pt lam m c v + v + c ≡ m [MOD 2 ^ lam] := by
  unfold pt
  have h1 : (m + 2 * 2 ^ lam - v - c) % 2 ^ lam ≡ m + 2 * 2 ^ lam - v - c [MOD 2 ^ lam] :=
    Nat.mod_modEq _ _
  have h2 := (h1.add_right v).add_right c
  have hp : 1 ≤ 2 ^ lam := Nat.one_le_two_pow
  have e : m + 2 * 2 ^ lam - v - c + v + c = m + 2 ^ lam * 2 := by omega
  rw [e] at h2
  refine h2.trans ?_
  show (m + 2 ^ lam * 2) % 2 ^ lam = m % 2 ^ lam
  exact Nat.add_mul_mod_self_left _ _ _

theorem pt_unique {lam m c v W : ℕ} (hv : v < 2 ^ lam) (hc : c ≤ 1) (hW : W < 2 ^ lam)
    (h : W + v + c ≡ m [MOD 2 ^ lam]) : W = pt lam m c v := by
  have h2 := pt_modEq (m := m) hv hc
  have h3 : W + (v + c) ≡ pt lam m c v + (v + c) [MOD 2 ^ lam] := by
    rw [← add_assoc, ← add_assoc]; exact h.trans h2.symm
  have h4 := Nat.ModEq.add_right_cancel' (v + c) h3
  unfold Nat.ModEq at h4
  rwa [Nat.mod_eq_of_lt hW, Nat.mod_eq_of_lt (pt_lt _ _ _ _)] at h4

/-- The bit below the top. -/
def aP (m a c : ℕ) : ℕ := (m + 4 - a - c) % 2

/-- The carry out of position `0`. -/
def cP (m a c : ℕ) : ℕ := (a + aP m a c + c) / 2

theorem cP_le {m a c : ℕ} (ha : a ≤ 1) (hc : c ≤ 1) : cP m a c ≤ 1 := by
  unfold cP aP; omega

theorem pt_succ {lam m c w a : ℕ} (hw : w < 2 ^ lam) (ha : a ≤ 1) (hc : c ≤ 1) :
    pt (lam + 1) m c (a + 2 * w) = aP m a c + 2 * pt lam (m / 2) (cP m a c) w := by
  have hp : 2 ^ (lam + 1) = 2 * 2 ^ lam := by rw [pow_succ]; ring
  symm
  apply pt_unique (by rw [hp]; omega) hc
  · have := pt_lt lam (m / 2) (cP m a c) w
    have : aP m a c ≤ 1 := by unfold aP; omega
    rw [hp]; omega
  · have h1 := pt_modEq (m := m / 2) hw (cP_le (m := m) ha hc)
    have h2 : 2 * (pt lam (m / 2) (cP m a c) w + w + cP m a c) ≡ 2 * (m / 2) [MOD 2 * 2 ^ lam] :=
      Nat.ModEq.mul_left' 2 h1
    rw [hp]
    have e1 : aP m a c + 2 * pt lam (m / 2) (cP m a c) w + (a + 2 * w) + c =
        m % 2 + 2 * (pt lam (m / 2) (cP m a c) w + w + cP m a c) := by
      unfold cP aP; omega
    rw [e1]
    have e2 : m = m % 2 + 2 * (m / 2) := by omega
    conv_rhs => rw [e2]
    exact Nat.ModEq.add_left _ h2

/-! ## Bits -/

theorem bit_add_two_mul_zero {a w : ℕ} (ha : a ≤ 1) : bit (a + 2 * w) 0 = a := by
  unfold bit; simp; omega

theorem bit_add_two_mul_succ (a w j : ℕ) (ha : a ≤ 1) : bit (a + 2 * w) (j + 1) = bit w j := by
  unfold bit
  rw [pow_succ, mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]
  congr 2
  omega

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ N : ℕ, ∑ v ∈ range (2 * N), f v = ∑ w ∈ range N, (f (0 + 2 * w) + f (1 + 2 * w)) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    simp only [zero_add]
    rw [add_assoc, show 2 * N + 1 = 1 + 2 * N by ring]

/-! ## The digit recursion -/

/-- `T = Σ_{v < 2^λ} Π_{j < λ} φ_j(ε_j(v) - ε_j(v'))`, `v'` the partner of `v` for the target
`m` and the carry-in `c`. -/
noncomputable def T (lam m c : ℕ) (φ : ℕ → ℤ → ℂ) : ℂ :=
  ∑ v ∈ range (2 ^ lam), ∏ j ∈ range lam, φ j ((bit v j : ℤ) - bit (pt lam m c v) j)

theorem T_succ (lam m c : ℕ) (hc : c ≤ 1) (φ : ℕ → ℤ → ℂ) :
    T (lam + 1) m c φ = ∑ a ∈ range 2, φ 0 ((a : ℤ) - aP m a c) *
      T lam (m / 2) (cP m a c) (fun j => φ (j + 1)) := by
  unfold T
  rw [show 2 ^ (lam + 1) = 2 * 2 ^ lam by rw [pow_succ]; ring, sum_range_two_mul]
  rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun w hw => ?_
  rw [mem_range] at hw
  have key : ∀ a : ℕ, a ≤ 1 → ∏ j ∈ range (lam + 1),
      φ j ((bit (a + 2 * w) j : ℤ) - bit (pt (lam + 1) m c (a + 2 * w)) j) =
      φ 0 ((a : ℤ) - aP m a c) * ∏ j ∈ range lam,
        φ (j + 1) ((bit w j : ℤ) - bit (pt lam (m / 2) (cP m a c) w) j) := by
    intro a ha
    rw [prod_range_succ', mul_comm, pt_succ hw ha hc]
    have haP : aP m a c ≤ 1 := by unfold aP; omega
    rw [bit_add_two_mul_zero ha, bit_add_two_mul_zero haP]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    rw [bit_add_two_mul_succ _ _ _ ha, bit_add_two_mul_succ _ _ _ haP]
  rw [key 0 (by norm_num), key 1 (by norm_num)]

/-- `T` depends on `φ_j` only through `φ_j(0)` and `φ_j(1) + φ_j(-1)`. -/
theorem T_congr : ∀ (lam m c : ℕ), c ≤ 1 → ∀ (φ ψ : ℕ → ℤ → ℂ), (∀ j, φ j 0 = ψ j 0) →
    (∀ j, φ j 1 + φ j (-1) = ψ j 1 + ψ j (-1)) → T lam m c φ = T lam m c ψ := by
  intro lam
  induction lam with
  | zero => intro m c _ φ ψ _ _; simp [T]
  | succ lam ih =>
    intro m c hc φ ψ h0 h1
    rw [T_succ lam m c hc, T_succ lam m c hc]
    have hIH : ∀ a : ℕ, a ≤ 1 → T lam (m / 2) (cP m a c) (fun j => φ (j + 1)) =
        T lam (m / 2) (cP m a c) (fun j => ψ (j + 1)) :=
      fun a ha => ih _ _ (cP_le ha hc) _ _ (fun j => h0 (j + 1)) (fun j => h1 (j + 1))
    simp only [sum_range_succ, sum_range_zero, zero_add]
    rw [hIH 0 (by norm_num), hIH 1 (by norm_num)]
    have hc' : c = 0 ∨ c = 1 := by omega
    have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hc' with rfl | rfl <;> rcases hm with hm | hm
    · have e0 : aP m 0 0 = 0 := by unfold aP; omega
      have e1 : aP m 1 0 = 1 := by unfold aP; omega
      simp only [e0, e1, Nat.cast_zero, Nat.cast_one, sub_self, h0]
    · have e0 : aP m 0 0 = 1 := by unfold aP; omega
      have e1 : aP m 1 0 = 0 := by unfold aP; omega
      have ec : cP m 0 0 = cP m 1 0 := by unfold cP aP; omega
      simp only [e0, e1, Nat.cast_zero, Nat.cast_one, ec]
      norm_num
      rw [← add_mul, ← add_mul, add_comm (φ 0 (-1)), add_comm (ψ 0 (-1)), h1 0]
    · have e0 : aP m 0 1 = 1 := by unfold aP; omega
      have e1 : aP m 1 1 = 0 := by unfold aP; omega
      have ec : cP m 0 1 = cP m 1 1 := by unfold cP aP; omega
      simp only [e0, e1, Nat.cast_zero, Nat.cast_one, ec]
      norm_num
      rw [← add_mul, ← add_mul, add_comm (φ 0 (-1)), add_comm (ψ 0 (-1)), h1 0]
    · have e0 : aP m 0 1 = 0 := by unfold aP; omega
      have e1 : aP m 1 1 = 1 := by unfold aP; omega
      simp only [e0, e1, Nat.cast_zero, Nat.cast_one, sub_self, h0]

/-! ## The model -/

/-- `V' = (n - V) mod 2^λ`. -/
def V' (lam n v : ℕ) : ℕ := pt lam n 0 v

theorem V'_lt (lam n v : ℕ) : V' lam n v < 2 ^ lam := pt_lt _ _ _ _

theorem V'_V' {lam n v : ℕ} (hv : v < 2 ^ lam) : V' lam n (V' lam n v) = v := by
  have h1 := pt_modEq (m := n) (c := 0) hv (Nat.zero_le _)
  have h2 := pt_modEq (m := n) (c := 0) (V'_lt lam n v) (Nat.zero_le _)
  symm
  apply pt_unique (V'_lt lam n v) (Nat.zero_le _) hv
  rw [add_zero] at h1 ⊢
  rwa [add_comm]

/-- `V'` is uniform: `Σ_{v < 2^λ} f(V'(v)) = Σ_{v < 2^λ} f(v)`. -/
theorem sum_V' {M : Type*} [AddCommMonoid M] (lam n : ℕ) (f : ℕ → M) :
    ∑ v ∈ range (2 ^ lam), f (V' lam n v) = ∑ v ∈ range (2 ^ lam), f v := by
  refine sum_nbij' (V' lam n) (V' lam n) (fun v _ => mem_range.2 (V'_lt _ _ _))
    (fun v _ => mem_range.2 (V'_lt _ _ _)) (fun v hv => V'_V' (mem_range.1 hv))
    (fun v hv => V'_V' (mem_range.1 hv)) (fun v _ => rfl)

/-- The model expectation `E_n F(V, V')`. -/
noncomputable def En (lam n : ℕ) (F : ℕ → ℕ → ℂ) : ℂ :=
  (1 / 2 ^ lam : ℂ) * ∑ v ∈ range (2 ^ lam), F v (V' lam n v)

/-- `s_I(u) = Σ_{j ∈ [μ, λ)} ε_j(u)`. -/
def sI (μ lam u : ℕ) : ℕ := ∑ j ∈ Ico μ lam, bit u j

/-- The model characteristic function `Φ_n(γ) = E_n e(γ (s_I(V) - s_I(V')))`. -/
noncomputable def Phi (μ lam n : ℕ) (γ : ℝ) : ℂ :=
  En lam n (fun v w => ee (γ * ((sI μ lam v : ℝ) - sI μ lam w)))

/-- `N_1(v)`: the number of `j ∈ I` with `ε_j(V) ≠ ε_j(V')` (the stuck positions in `I`). -/
def N1 (μ lam n v : ℕ) : ℕ := ((Ico μ lam).filter (fun j => bit v j ≠ bit (V' lam n v) j)).card

/-- `E_n[cos(2πγ)^{N_1}]`. -/
noncomputable def PhiR (μ lam n : ℕ) (γ : ℝ) : ℝ :=
  (1 / 2 ^ lam) * ∑ v ∈ range (2 ^ lam), Real.cos (2 * π * γ) ^ N1 μ lam n v

theorem N1_le (μ lam n v : ℕ) : N1 μ lam n v ≤ lam - μ := by
  unfold N1
  exact (card_filter_le _ _).trans (by simp)

/-- **`lem:carries` (ii)**: `Φ_n(γ) = E_n[cos(2πγ)^{N_1}]`. -/
theorem Phi_eq_cos (μ lam n : ℕ) (γ : ℝ) : Phi μ lam n γ = (PhiR μ lam n γ : ℂ) := by
  classical
  set φ : ℕ → ℤ → ℂ := fun j d => if j ∈ Ico μ lam then ee (γ * d) else 1 with hφ
  set ψ : ℕ → ℤ → ℂ := fun j d => if j ∈ Ico μ lam ∧ d ≠ 0 then
    ((Real.cos (2 * π * γ) : ℝ) : ℂ) else 1 with hψ
  have hT := T_congr lam n 0 (Nat.zero_le _) φ ψ
    (fun j => by simp [hφ, hψ])
    (fun j => by
      simp only [hφ, hψ]
      by_cases hj : j ∈ Ico μ lam
      · simp only [hj, ite_true, true_and, ne_eq, one_ne_zero, not_false_eq_true, neg_eq_zero,
          ite_true, Int.cast_one, Int.cast_neg, mul_one, mul_neg]
        rw [add_comm, ee_neg_add_ee]; push_cast; ring
      · simp [hj])
  have hsub : (range lam).filter (fun j => j ∈ Ico μ lam) = Ico μ lam := by
    ext j; simp only [mem_filter, mem_range, mem_Ico]; omega
  have hL : ∀ v, ∏ j ∈ range lam, φ j ((bit v j : ℤ) - bit (V' lam n v) j) =
      ee (γ * ((sI μ lam v : ℝ) - sI μ lam (V' lam n v))) := by
    intro v
    simp only [hφ]
    rw [← prod_filter, hsub, ← ee_sum]
    congr 1
    unfold sI
    push_cast
    rw [← sum_sub_distrib, mul_sum]
  have hR : ∀ v, ∏ j ∈ range lam, ψ j ((bit v j : ℤ) - bit (V' lam n v) j) =
      ((Real.cos (2 * π * γ) ^ N1 μ lam n v : ℝ) : ℂ) := by
    intro v
    simp only [hψ]
    rw [← prod_filter, prod_const]
    push_cast
    congr 1
    unfold N1
    congr 1
    ext j
    simp only [mem_filter, mem_range, mem_Ico, ne_eq, sub_eq_zero, Nat.cast_inj]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.2, h1, h2⟩
  unfold Phi En PhiR
  unfold T at hT
  simp only [V'] at hL hR ⊢
  rw [← sum_congr rfl fun v _ => hL v, hT, sum_congr rfl fun v _ => hR v]
  push_cast
  ring

theorem cos_nonneg_quarter {γ : ℝ} (hγ : |γ| ≤ 1 / 4) : 0 ≤ Real.cos (2 * π * γ) := by
  apply Real.cos_nonneg_of_mem_Icc
  have := abs_le.1 hγ
  constructor <;> nlinarith [Real.pi_pos]

/-- **`lem:carries` (ii), second part**: `Φ_n(γ) ≥ 0` for `|γ| ≤ 1/4`. -/
theorem PhiR_nonneg (μ lam n : ℕ) {γ : ℝ} (hγ : |γ| ≤ 1 / 4) : 0 ≤ PhiR μ lam n γ := by
  unfold PhiR
  have := cos_nonneg_quarter hγ
  positivity

/-- `Φ_n(γ) ≥ cos(2πγ)^ℓ` when `cos(2πγ) ≥ 0`, as `N_1 ≤ ℓ`. -/
theorem PhiR_ge_pow (μ lam n : ℕ) {γ : ℝ} (hc : 0 ≤ Real.cos (2 * π * γ)) :
    Real.cos (2 * π * γ) ^ (lam - μ) ≤ PhiR μ lam n γ := by
  unfold PhiR
  have h1 : ∀ v ∈ range (2 ^ lam), Real.cos (2 * π * γ) ^ (lam - μ) ≤
      Real.cos (2 * π * γ) ^ N1 μ lam n v :=
    fun v _ => pow_le_pow_of_le_one hc (Real.cos_le_one _) (N1_le _ _ _ _)
  have h2 := sum_le_sum h1
  rw [sum_const, card_range, nsmul_eq_mul] at h2
  have hp : (0 : ℝ) < 2 ^ lam := by positivity
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp]
  push_cast at h2
  linarith

theorem continuous_PhiR (μ lam n : ℕ) : Continuous (PhiR μ lam n) := by
  unfold PhiR
  fun_prop

/-- **`lem:carries` (iv)**: `∫_{-η}^{η} Φ_n ≥ 1/(2π√ℓ)` for `1/(2π√ℓ) ≤ η ≤ 1/4`, `ℓ = λ - μ ≥ 1`. -/
theorem integral_PhiR_ge (μ lam n : ℕ) (hℓ : 1 ≤ lam - μ) {η : ℝ}
    (hη1 : 1 / (2 * π * Real.sqrt (lam - μ : ℕ)) ≤ η) (hη2 : η ≤ 1 / 4) :
    1 / (2 * π * Real.sqrt (lam - μ : ℕ)) ≤ ∫ γ in (-η)..η, PhiR μ lam n γ := by
  set ℓ : ℕ := lam - μ with hℓdef
  set δ : ℝ := 1 / (2 * π * Real.sqrt ℓ) with hδ
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hsq : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 (by linarith)
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hcont := continuous_PhiR μ lam n
  have hint : ∀ a b : ℝ, IntervalIntegrable (PhiR μ lam n) MeasureTheory.volume a b :=
    fun a b => hcont.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-η) (-δ)) (hint (-δ) η),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (-δ) δ) (hint δ η)]
  have hnn : ∀ γ ∈ Set.Icc (-η) η, 0 ≤ PhiR μ lam n γ := by
    intro γ hγ
    apply PhiR_nonneg
    rw [abs_le]; constructor <;> linarith [hγ.1, hγ.2]
  have hA : 0 ≤ ∫ γ in (-η)..(-δ), PhiR μ lam n γ :=
    intervalIntegral.integral_nonneg (by linarith) fun γ hγ =>
      hnn γ ⟨hγ.1, by linarith [hγ.2]⟩
  have hC : 0 ≤ ∫ γ in δ..η, PhiR μ lam n γ :=
    intervalIntegral.integral_nonneg (by linarith) fun γ hγ =>
      hnn γ ⟨by linarith [hγ.1], hγ.2⟩
  -- on `[-δ, δ]`, `Φ ≥ (1 - 1/(2ℓ))^ℓ ≥ 1/2`
  have hmid : ∀ γ ∈ Set.Icc (-δ) δ, (1 / 2 : ℝ) ≤ PhiR μ lam n γ := by
    intro γ hγ
    have hγ2 : γ ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith [hγ.1]) hγ.2
    have hδ2 : (2 * π) ^ 2 * δ ^ 2 * ℓ = 1 := by
      rw [hδ]; field_simp; rw [Real.sq_sqrt (by linarith)]
    have hcos : 1 - 1 / (2 * ℓ) ≤ Real.cos (2 * π * γ) := by
      have := Real.one_sub_sq_div_two_le_cos (x := 2 * π * γ)
      have h3 : (2 * π * γ) ^ 2 / 2 ≤ 1 / (2 * ℓ) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have : (2 * π * γ) ^ 2 * ℓ ≤ (2 * π) ^ 2 * δ ^ 2 * ℓ := by
          rw [mul_pow]
          gcongr
        nlinarith
      linarith
    have h0 : 0 ≤ 1 - 1 / (2 * (ℓ : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have hpow : (1 - 1 / (2 * (ℓ : ℝ))) ^ ℓ ≤ Real.cos (2 * π * γ) ^ ℓ :=
      pow_le_pow_left₀ h0 hcos ℓ
    have hbern : 1 + (ℓ : ℝ) * (-(1 / (2 * ℓ))) ≤ (1 + -(1 / (2 * (ℓ : ℝ)))) ^ ℓ :=
      one_add_mul_le_pow (by
        have : 1 / (2 * (ℓ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith) ℓ
    have he : 1 + (ℓ : ℝ) * (-(1 / (2 * ℓ))) = 1 / 2 := by field_simp; ring
    rw [he, ← sub_eq_add_neg] at hbern
    have := PhiR_ge_pow μ lam n (le_trans h0 hcos)
    linarith
  have hB : δ ≤ ∫ γ in (-δ)..δ, PhiR μ lam n γ := by
    have := intervalIntegral.integral_mono_on (by linarith) (by simp) (hint (-δ) δ) hmid
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  linarith

end DigitSums.D5SmallFreq

#print axioms DigitSums.D5SmallFreq.Phi_eq_cos
#print axioms DigitSums.D5SmallFreq.PhiR_nonneg
#print axioms DigitSums.D5SmallFreq.integral_PhiR_ge
#print axioms DigitSums.D5SmallFreq.sum_V'
