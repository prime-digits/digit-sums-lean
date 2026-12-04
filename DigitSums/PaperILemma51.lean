import DigitSums.ClassThreeGeneral
import DigitSums.FiniteSystems

/-!
# Paper I, Lemma 5.1 (e), (f), (g) (F3), and class (3) for digit sums over a set of positions

Paper: `papers/paper-I-three-summands/digit_sums_three_primes.tex`, Lemma `lem:one` (5.1) and its
proof. ROADMAP 12.3 ("One equation", work package U1), the stretch goals (b) (a set of positions)
and (d) (base `g`) set by the handoff session.

Base `g ≥ 2`, `N = g^λ`, `δ_j(u)` the `j`-th digit of `u` (`dig`), `I ⊆ {0, …, λ - 1}`,
`Y(u) = Σ_{j ∈ I} (δ_j(u) - (g - 1)/2)` (`Ydig`, the paper's `eq:Y` with the digit indicators
summed), `w(u) = e(β Y(u))`, and `cY k = E[w(U) e(-k U / N)]` for `U` uniform on `ℤ/N`.

* `sum_prod_digits`: `Σ_{u < g^k} (∏_{j<k} φ_j(δ_j(u))) e(θ u) = ∏_{j<k} Σ_{d<g} φ_j(d) e(g^j θ d)`.
* `cY_prod`: `cY k = ∏_{j<λ} g⁻¹ Σ_{d<g} e(β [j ∈ I] (d - (g-1)/2)) e(-g^j k d / N)` (the digits
  of `U` are independent and uniform).
* `cY_zero`: `cY 0 = Φ₁(β)^{|I|}` with `Φ₁(β) = g⁻¹ Σ_{d<g} e(β (d - (g-1)/2))`
  (the paper's `Φ = Φ₁^ℓ`). `Phi1_closed`: `Φ₁(β) = sin(π g β)/(g sin π β)` when `sin π β ≠ 0`;
  `Phi1_two`: `Φ₁(β) = cos π β` in base 2.
* `norm_cY_le`: if `N ∤ k`, `|cY k| ≤ π (g - 1) |β|`, for every real `β`. The factor at
  `j₀ = λ - 1 - v` (`k = g^v k'`, `g ∤ k'`) is `0` if `j₀ ∉ I`; if `j₀ ∈ I` it is bounded by
  `g⁻¹ Σ_{d<g} |e(d β) - 1| ≤ π (g - 1) |β|`, using `Σ_d e(-d k'/g) = 0`. (The paper bounds it by
  `π g |β|` through `|sin π g β| / (g |sin π(β - b/g)|)`, which needs `|β| ≤ 1/(2g)`, (C4); the
  argument here does not.) `norm_cY_le_gen` takes any bound `F` on the distinguished factor.
* `norm_digit_factor_two`, `norm_cY_le_two`: in base 2 the factor is exactly `|sin π x|`, so
  `|cY k| ≤ |sin π β|`.
* `class3_positions`: for `I₁, I₂, I₃ ⊆ {0, …, λ - 1}`, the average `E` of `w₁(u₁) w₂(u₂) w₃(u₃)`
  over `u₁ + u₂ + u₃ ≡ n (mod g^λ)` satisfies `|E - ∏_i Φ₁(β_i)^{|I_i|}| ≤ min_i π (g - 1) |β_i|`;
  `class3_positions_two`: in base 2, `≤ min_i |sin π β_i|`.
* Lemma 5.1 with (a)–(d) as hypotheses. `w̃(u) = Σ_{k ∈ Θ} c(k) e(k u / N)` (`trig`; the paper's
  frequency `ϑ` is `k / N`), with `2 |k| < N` on `Θ` (the paper's `|ϑ| ≤ K H 2^{-μ}`, which (C1)
  makes less than `1/24`); (a) `|w - w̃| ≤ ρ + V` on `{0, …, N - 1}` (`ρ`, `V` need not be
  nonnegative here).
  `lemma51_e`: `E ρ + E V ≤ ε₀` gives `|c(0) - Φ₁(β)^{|I|}| ≤ ε₀`.
  `lemma51_f`: `E ρ² ≤ r₂`, `E V² ≤ v₂`, `3 (1 + r₂ + v₂) ≤ 4` give `Σ_k |c(k)|² ≤ 4`
  (Parseval, `trig_parseval`, and `|w̃| ≤ 1 + ρ + V`).
  `lemma51_g`: `E ρ + E V ≤ ε₀` gives `|c(k)| ≤ π (g - 1) |β| + ε₀ ≤ π g |β| + ε₀` for `k ≠ 0`.
  The construction of `w̃` (P4, the Taylor polynomial and the bounds (b)–(d)) is not formalized.
-/

namespace DigitSums

open Finset

/-! ### Digits in base `g` and the product formula -/

/-- The digit of `u` at position `j` in base `g`. -/
def dig (g j u : ℕ) : ℕ := u / g ^ j % g

theorem dig_lo {g k j d v : ℕ} (hg : 0 < g) (hj : j < k) :
    dig g j (g ^ k * d + v) = dig g j v := by
  unfold dig
  obtain ⟨m, hm⟩ : ∃ m, k - j = m + 1 := ⟨k - j - 1, by omega⟩
  have h1 : g ^ k * d + v = v + g ^ j * (g * (g ^ m * d)) := by
    rw [show k = j + (m + 1) by omega, pow_add, pow_succ]; ring
  rw [h1, Nat.add_mul_div_left _ _ (pow_pos hg j), Nat.add_mul_mod_self_left]

theorem dig_top {g k d v : ℕ} (hd : d < g) (hv : v < g ^ k) : dig g k (g ^ k * d + v) = d := by
  unfold dig
  rw [add_comm, Nat.add_mul_div_left _ _ (pow_pos (by omega) k), Nat.div_eq_of_lt hv, zero_add,
    Nat.mod_eq_of_lt hd]

/-- `Σ_{u < a m} F(u) = Σ_{d < m} Σ_{v < a} F(a d + v)`. -/
theorem sum_range_mul_blocks {M : Type*} [AddCommMonoid M] (a : ℕ) (F : ℕ → M) :
    ∀ m, ∑ u ∈ range (a * m), F u = ∑ d ∈ range m, ∑ v ∈ range a, F (a * d + v)
  | 0 => by simp
  | m + 1 => by rw [Nat.mul_succ, sum_range_add, sum_range_mul_blocks a F m, sum_range_succ]

/-- **The digit product formula**:
`Σ_{u < g^k} (∏_{j<k} φ_j(δ_j(u))) e(θ u) = ∏_{j<k} Σ_{d<g} φ_j(d) e(g^j θ d)`. -/
theorem sum_prod_digits {g : ℕ} (hg : 0 < g) (φ : ℕ → ℕ → ℂ) (θ : ℝ) : ∀ k,
    ∑ u ∈ range (g ^ k), (∏ j ∈ range k, φ j (dig g j u)) * ee (θ * u) =
      ∏ j ∈ range k, ∑ d ∈ range g, φ j d * ee ((g : ℝ) ^ j * θ * d)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, sum_range_mul_blocks, prod_range_succ, ← sum_prod_digits hg φ θ k, sum_mul_sum]
    refine (sum_congr rfl fun d hd => sum_congr rfl fun v hv => ?_).trans sum_comm
    rw [mem_range] at hd hv
    dsimp only
    rw [prod_range_succ, dig_top hd hv,
      prod_congr rfl (fun j hj => by rw [dig_lo hg (mem_range.1 hj)])]
    have e : ee (θ * ((g ^ k * d + v : ℕ) : ℝ)) = ee (θ * v) * ee ((g : ℝ) ^ k * θ * d) := by
      rw [← ee_add]; exact congrArg ee (by push_cast; ring)
    rw [e]; ring

/-! ### The coefficients of `e(β Y)` -/

/-- `Y(u) = Σ_{j ∈ I} (δ_j(u) - (g - 1)/2)`. -/
noncomputable def Ydig (g : ℕ) (I : Finset ℕ) (u : ℕ) : ℝ :=
  ∑ j ∈ I, ((dig g j u : ℝ) - ((g : ℝ) - 1) / 2)

/-- `cY k = N⁻¹ Σ_{u < N} e(β Y(u)) e(-k u / N)`, `N = g^λ`. -/
noncomputable def cY (g lam : ℕ) (I : Finset ℕ) (β : ℝ) (k : ℤ) : ℂ :=
  ((g : ℂ) ^ lam)⁻¹ *
    ∑ u ∈ range (g ^ lam), ee (β * Ydig g I u) * ee (-((k : ℝ) * u / (g : ℝ) ^ lam))

/-- The digit factor `Φ₁(β) = g⁻¹ Σ_{d<g} e(β (d - (g-1)/2))`. -/
noncomputable def Phi1 (g : ℕ) (β : ℝ) : ℂ :=
  (g : ℂ)⁻¹ * ∑ d ∈ range g, ee (β * ((d : ℝ) - ((g : ℝ) - 1) / 2))

theorem ee_Ydig {g lam : ℕ} {I : Finset ℕ} (hI : I ⊆ range lam) (β : ℝ) (u : ℕ) :
    ee (β * Ydig g I u) = ∏ j ∈ range lam,
      ee (if j ∈ I then β * ((dig g j u : ℝ) - ((g : ℝ) - 1) / 2) else 0) := by
  rw [← ee_sum, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hI, Ydig, mul_sum]

/-- **`c(ϑ)` as a product over the digits.** -/
theorem cY_prod {g : ℕ} (hg : 0 < g) (lam : ℕ) {I : Finset ℕ} (hI : I ⊆ range lam) (β : ℝ)
    (k : ℤ) :
    cY g lam I β k = ∏ j ∈ range lam, ((g : ℂ)⁻¹ * ∑ d ∈ range g,
      ee (if j ∈ I then β * ((d : ℝ) - ((g : ℝ) - 1) / 2) else 0) *
        ee ((g : ℝ) ^ j * (-(k : ℝ) / (g : ℝ) ^ lam) * d)) := by
  unfold cY
  have e : ∀ u : ℕ, ee (β * Ydig g I u) * ee (-((k : ℝ) * u / (g : ℝ) ^ lam)) =
      (∏ j ∈ range lam, ee (if j ∈ I then β * ((dig g j u : ℝ) - ((g : ℝ) - 1) / 2) else 0)) *
        ee ((-(k : ℝ) / (g : ℝ) ^ lam) * u) := by
    intro u
    rw [ee_Ydig hI]
    congr 1
    exact congrArg ee (by ring)
  rw [sum_congr rfl (fun u _ => e u), sum_prod_digits hg
    (fun (j d : ℕ) => ee (if j ∈ I then β * ((d : ℝ) - ((g : ℝ) - 1) / 2) else 0))
    (-(k : ℝ) / (g : ℝ) ^ lam) lam, prod_mul_distrib, prod_const, card_range, inv_pow]

theorem cY_zero {g : ℕ} (hg : 0 < g) (lam : ℕ) {I : Finset ℕ} (hI : I ⊆ range lam) (β : ℝ) :
    cY g lam I β 0 = Phi1 g β ^ I.card := by
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [cY_prod hg lam hI, ← prod_filter_mul_prod_filter_not (range lam) (· ∈ I)]
  have h1 : ∀ j ∈ (range lam).filter (· ∈ I), ((g : ℂ)⁻¹ * ∑ d ∈ range g,
      ee (if j ∈ I then β * ((d : ℝ) - ((g : ℝ) - 1) / 2) else 0) *
        ee ((g : ℝ) ^ j * (-((0 : ℤ) : ℝ) / (g : ℝ) ^ lam) * d)) = Phi1 g β := by
    intro j hj
    rw [mem_filter] at hj
    simp [Phi1, hj.2]
  have h2 : ∀ j ∈ (range lam).filter (fun j => ¬ j ∈ I), ((g : ℂ)⁻¹ * ∑ d ∈ range g,
      ee (if j ∈ I then β * ((d : ℝ) - ((g : ℝ) - 1) / 2) else 0) *
        ee ((g : ℝ) ^ j * (-((0 : ℤ) : ℝ) / (g : ℝ) ^ lam) * d)) = 1 := by
    intro j hj
    rw [mem_filter] at hj
    simp [hj.2, hg']
  rw [prod_congr rfl h1, prod_congr rfl h2, prod_const, prod_const_one, mul_one,
    filter_mem_eq_inter, inter_eq_right.2 hI]

/-! ### The non-zero coefficients -/

theorem norm_ee_sub_one_le (y : ℝ) : ‖ee y - 1‖ ≤ 2 * Real.pi * |y| := by
  have h : ee y = Complex.exp (Complex.I * ((2 * Real.pi * y : ℝ) : ℂ)) := by
    unfold ee; congr 1; push_cast; ring
  rw [h]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]

theorem sum_range_cast_mul_two (n : ℕ) : (∑ d ∈ range n, (d : ℝ)) * 2 = n * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, add_mul, ih]; push_cast; ring

/-- `Σ_{d<g} e(-b d / g) = 0` for `g ∤ b`. -/
theorem sum_ee_digit_zero {g : ℕ} (hg : 0 < g) {b : ℤ} (hb : ¬ (g : ℤ) ∣ b) :
    ∑ d ∈ range g, ee (-((b : ℝ) / g) * d) = 0 := by
  have h := sum_ee_div hg (-b)
  rw [ite_eq_right (fun h' => hb (dvd_neg.1 h'))] at h
  rw [← h]
  apply sum_congr rfl; intro d _
  exact congrArg ee (by push_cast; ring)

/-- **The distinguished digit factor**: for `g ∤ b`,
`|g⁻¹ Σ_{d<g} e(x (d - c)) e(-b d / g)| ≤ π (g - 1) |x|`, for every real `x`. -/
theorem norm_digit_factor_le {g : ℕ} (hg : 0 < g) (x c : ℝ) {b : ℤ} (hb : ¬ (g : ℤ) ∣ b) :
    ‖(g : ℂ)⁻¹ * ∑ d ∈ range g, ee (x * ((d : ℝ) - c)) * ee (-((b : ℝ) / g) * d)‖ ≤
      Real.pi * ((g : ℝ) - 1) * |x| := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have e1 : ∑ d ∈ range g, ee (x * ((d : ℝ) - c)) * ee (-((b : ℝ) / g) * d) =
      ee (-(x * c)) * ∑ d ∈ range g, (ee (x * d) - 1) * ee (-((b : ℝ) / g) * d) := by
    have : ∑ d ∈ range g, (ee (x * d) - 1) * ee (-((b : ℝ) / g) * d) =
        ∑ d ∈ range g, ee (x * d) * ee (-((b : ℝ) / g) * d) := by
      simp only [sub_mul, one_mul, sum_sub_distrib, sum_ee_digit_zero hg hb, sub_zero]
    rw [this, mul_sum]
    apply sum_congr rfl; intro d _
    rw [← mul_assoc, ← ee_add (-(x * c))]
    exact congrArg (fun z => z * ee (-((b : ℝ) / g) * d)) (congrArg ee (by ring))
  rw [e1, norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_ee, one_mul]
  have h2 : ‖∑ d ∈ range g, (ee (x * d) - 1) * ee (-((b : ℝ) / g) * d)‖ ≤
      ∑ d ∈ range g, 2 * Real.pi * |x| * d := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
    rw [norm_mul, norm_ee, mul_one]
    refine (norm_ee_sub_one_le _).trans (le_of_eq ?_)
    rw [abs_mul, Nat.abs_cast]; ring
  rw [← mul_sum] at h2
  have h3 : 2 * Real.pi * |x| * ∑ d ∈ range g, (d : ℝ) = Real.pi * |x| * (g * ((g : ℝ) - 1)) := by
    rw [← sum_range_cast_mul_two]; ring
  rw [h3] at h2
  rw [inv_mul_le_iff₀ hgR]
  calc _ ≤ Real.pi * |x| * (g * ((g : ℝ) - 1)) := h2
    _ = _ := by ring

/-- `|cY k| ≤ B` for `g^λ ∤ k`, from a bound `F` on the distinguished digit factor with weight
`x ∈ {0, β}` (`F 0 ≤ B`, `F β ≤ B`). -/
theorem norm_cY_le_gen {g : ℕ} (hg : 0 < g) (lam : ℕ) {I : Finset ℕ} (hI : I ⊆ range lam) (β : ℝ)
    {k : ℤ} (hk : ¬ ((g : ℤ) ^ lam ∣ k)) {F : ℝ → ℝ} {B : ℝ}
    (hF : ∀ (x : ℝ) (b : ℤ), ¬ (g : ℤ) ∣ b → ‖(g : ℂ)⁻¹ * ∑ d ∈ range g,
      ee (x * ((d : ℝ) - ((g : ℝ) - 1) / 2)) * ee (-((b : ℝ) / g) * d)‖ ≤ F x)
    (hFβ : F β ≤ B) (hF0 : F 0 ≤ B) : ‖cY g lam I β k‖ ≤ B := by
  classical
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hg1 : (0 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  -- the exact power of `g` dividing `k`
  have hex : ∃ v, ¬ ((g : ℤ) ^ (v + 1) ∣ k) :=
    ⟨lam, fun h => hk ((pow_dvd_pow _ (Nat.le_succ lam)).trans h)⟩
  obtain ⟨v, hvdef⟩ : ∃ v, v = Nat.find hex := ⟨_, rfl⟩
  have hv1 : ¬ ((g : ℤ) ^ (v + 1) ∣ k) := by rw [hvdef]; exact Nat.find_spec hex
  have hv0 : (g : ℤ) ^ v ∣ k := by
    rcases Nat.eq_zero_or_pos v with h0 | hpos
    · rw [h0, pow_zero]; exact one_dvd _
    · have := Nat.find_min hex (show v - 1 < Nat.find hex by omega)
      push Not at this
      rwa [show v - 1 + 1 = v by omega] at this
  have hvl : v < lam := by
    by_contra hc
    push Not at hc
    exact hk ((pow_dvd_pow _ hc).trans hv0)
  obtain ⟨k', hk'⟩ := hv0
  have hgk' : ¬ (g : ℤ) ∣ k' := by
    rintro ⟨m, hm⟩; apply hv1; exact ⟨m, by rw [hk', hm, pow_succ]; ring⟩
  obtain ⟨j₀, hj₀def⟩ : ∃ j₀, j₀ = lam - 1 - v := ⟨_, rfl⟩
  have hj₀ : j₀ ∈ range lam := mem_range.2 (by omega)
  rw [cY_prod hg lam hI, norm_prod, ← mul_prod_erase _ _ hj₀]
  have hfreq : (g : ℝ) ^ j₀ * (-(k : ℝ) / (g : ℝ) ^ lam) = -((k' : ℝ) / g) := by
    have hpow : (g : ℝ) ^ lam = (g : ℝ) ^ j₀ * (g : ℝ) ^ v * g := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [hk', hpow]; push_cast; field_simp
  have hfac : ‖(g : ℂ)⁻¹ * ∑ d ∈ range g,
      ee (if j₀ ∈ I then β * ((d : ℝ) - ((g : ℝ) - 1) / 2) else 0) *
        ee ((g : ℝ) ^ j₀ * (-(k : ℝ) / (g : ℝ) ^ lam) * d)‖ ≤ B := by
    have e : ∀ d : ℕ, ee (if j₀ ∈ I then β * ((d : ℝ) - ((g : ℝ) - 1) / 2) else 0) *
        ee ((g : ℝ) ^ j₀ * (-(k : ℝ) / (g : ℝ) ^ lam) * d) =
        ee ((if j₀ ∈ I then β else 0) * ((d : ℝ) - ((g : ℝ) - 1) / 2)) *
          ee (-((k' : ℝ) / g) * d) := by
      intro d; rw [hfreq]; split_ifs <;> simp
    rw [sum_congr rfl (fun d _ => e d)]
    refine (hF _ _ hgk').trans ?_
    split_ifs
    · exact hFβ
    · exact hF0
  have hrest : ∏ j ∈ (range lam).erase j₀, ‖(g : ℂ)⁻¹ * ∑ d ∈ range g,
      ee (if j ∈ I then β * ((d : ℝ) - ((g : ℝ) - 1) / 2) else 0) *
        ee ((g : ℝ) ^ j * (-(k : ℝ) / (g : ℝ) ^ lam) * d)‖ ≤ 1 := by
    apply prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro j _
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_one₀ hgR]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul, norm_ee, mul_one, sum_const, card_range, nsmul_eq_mul]
  calc _ ≤ B * 1 :=
        mul_le_mul hfac hrest (prod_nonneg (fun _ _ => norm_nonneg _))
          ((norm_nonneg _).trans hfac)
    _ = _ := mul_one _

/-- **Lemma 5.1(g), unsmoothed**: if `g^λ ∤ k`, then `|cY k| ≤ π (g - 1) |β|`. -/
theorem norm_cY_le {g : ℕ} (hg : 0 < g) (lam : ℕ) {I : Finset ℕ} (hI : I ⊆ range lam) (β : ℝ)
    {k : ℤ} (hk : ¬ ((g : ℤ) ^ lam ∣ k)) : ‖cY g lam I β k‖ ≤ Real.pi * ((g : ℝ) - 1) * |β| := by
  have hg1 : (0 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  refine norm_cY_le_gen hg lam hI β hk (F := fun x => Real.pi * ((g : ℝ) - 1) * |x|)
    (fun x b hb => norm_digit_factor_le hg x _ hb) le_rfl ?_
  simp only [abs_zero, mul_zero]
  exact mul_nonneg (mul_nonneg Real.pi_pos.le hg1) (abs_nonneg _)

/-- The binary digit factor: for odd `b`,
`|2⁻¹ Σ_{d<2} e(x (d - 1/2)) e(-b d/2)| = |sin π x|`. -/
theorem norm_digit_factor_two (x : ℝ) {b : ℤ} (hb : ¬ (2 : ℤ) ∣ b) :
    ‖((2 : ℕ) : ℂ)⁻¹ * ∑ d ∈ range 2, ee (x * ((d : ℝ) - (((2 : ℕ) : ℝ) - 1) / 2)) *
      ee (-((b : ℝ) / ((2 : ℕ) : ℝ)) * d)‖ = |Real.sin (Real.pi * x)| := by
  obtain ⟨m, hm⟩ : ∃ m, b = 2 * m + 1 := ⟨b / 2, by omega⟩
  have hhalf : ee (-((b : ℝ) / 2)) = ee (1 / 2) := by
    rw [hm, show -(((2 * m + 1 : ℤ) : ℝ) / 2) = 1 / 2 + ((-(m + 1) : ℤ) : ℝ) by push_cast; ring,
      ee_add, (ee_eq_one_iff _).2 ⟨_, rfl⟩, mul_one]
  have hsum : ∑ d ∈ range 2, ee (x * ((d : ℝ) - (((2 : ℕ) : ℝ) - 1) / 2)) *
      ee (-((b : ℝ) / ((2 : ℕ) : ℝ)) * d) = ee (-(x / 2)) + ee (x / 2 + 1 / 2) := by
    rw [sum_range_succ, sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, mul_one, ee_zero]
    rw [hhalf]
    congr 1
    · exact congrArg ee (by ring)
    · rw [← ee_add]; exact congrArg ee (by ring)
  rw [hsum, norm_mul, norm_inv, Complex.norm_natCast, norm_ee_add_ee,
    show Real.pi * (x / 2 + 1 / 2 - -(x / 2)) = Real.pi * x + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two, abs_neg]
  push_cast
  ring

/-- **Base 2**: if `2^λ ∤ k`, then `|cY k| ≤ |sin π β|`. -/
theorem norm_cY_le_two (lam : ℕ) {I : Finset ℕ} (hI : I ⊆ range lam) (β : ℝ) {k : ℤ}
    (hk : ¬ (((2 : ℕ) : ℤ) ^ lam ∣ k)) : ‖cY 2 lam I β k‖ ≤ |Real.sin (Real.pi * β)| :=
  norm_cY_le_gen (by norm_num) lam hI β hk (F := fun x => |Real.sin (Real.pi * x)|)
    (fun x b hb => le_of_eq (norm_digit_factor_two x hb)) le_rfl
    (by simp only [mul_zero, Real.sin_zero, abs_zero]; exact abs_nonneg _)

/-! ### Class (3) for digit sums over sets of positions -/

theorem cg_eq_cY (g lam : ℕ) (I : Finset ℕ) (β : ℝ) (h : ℕ) :
    cg (g ^ lam) (fun u => ee (β * Ydig g I u)) h = cY g lam I β h := by
  simp only [cg, cY, Nat.cast_pow, Int.cast_natCast]

/-- **Class (3) for digit sums over sets of positions, base `g`** (U1, stretch goals (b), (d) of the
handoff session). -/
theorem class3_positions {g : ℕ} (hg : 0 < g) (lam n : ℕ) {I₁ I₂ I₃ : Finset ℕ}
    (h₁ : I₁ ⊆ range lam) (h₂ : I₂ ⊆ range lam) (h₃ : I₃ ⊆ range lam) (β₁ β₂ β₃ : ℝ) :
    ‖Eg (g ^ lam) n (fun u => ee (β₁ * Ydig g I₁ u)) (fun u => ee (β₂ * Ydig g I₂ u))
        (fun u => ee (β₃ * Ydig g I₃ u)) -
      Phi1 g β₁ ^ I₁.card * Phi1 g β₂ ^ I₂.card * Phi1 g β₃ ^ I₃.card‖ ≤
      min (min (Real.pi * ((g : ℝ) - 1) * |β₁|) (Real.pi * ((g : ℝ) - 1) * |β₂|))
        (Real.pi * ((g : ℝ) - 1) * |β₃|) := by
  have hN : 0 < g ^ lam := pow_pos hg lam
  have hg1 : (0 : ℝ) ≤ (g : ℝ) - 1 := by
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hA : ∀ β : ℝ, 0 ≤ Real.pi * ((g : ℝ) - 1) * |β| := fun β =>
    mul_nonneg (mul_nonneg Real.pi_pos.le hg1) (abs_nonneg _)
  have hb : ∀ (I : Finset ℕ), I ⊆ range lam → ∀ β : ℝ, ∀ h, 1 ≤ h → h < g ^ lam →
      ‖cg (g ^ lam) (fun u => ee (β * Ydig g I u)) h‖ ≤ Real.pi * ((g : ℝ) - 1) * |β| := by
    intro I hI β h h1 h2
    rw [cg_eq_cY]
    apply norm_cY_le hg lam hI β
    intro hd
    have h3 : (g : ℤ) ^ lam ≤ (h : ℤ) := Int.le_of_dvd (Int.natCast_pos.2 h1) hd
    have h4 : g ^ lam ≤ h := by exact_mod_cast h3
    omega
  have h0 : ∀ (I : Finset ℕ), I ⊆ range lam → ∀ β : ℝ,
      cg (g ^ lam) (fun u => ee (β * Ydig g I u)) 0 = Phi1 g β ^ I.card := by
    intro I hI β
    rw [cg_eq_cY, Nat.cast_zero, cY_zero hg lam hI]
  have := class3_general hN n _ _ _ (fun u => norm_ee _) (fun u => norm_ee _) (fun u => norm_ee _)
    (hA β₁) (hA β₂) (hA β₃) (hb I₁ h₁ β₁) (hb I₂ h₂ β₂) (hb I₃ h₃ β₃)
  rwa [h0 I₁ h₁, h0 I₂ h₂, h0 I₃ h₃] at this

/-- **Class (3) for digit sums over sets of positions, base 2** (U1, the handoff's stretch goal (b)):
`|E - ∏_i Φ₁(β_i)^{|I_i|}| ≤ min_i |sin π β_i|`, with `Φ₁(β) = cos π β`. With the uncentred
`s_I = Y + |I|/2`, both `E` and the main term are multiplied by `∏_i e(β_i |I_i|/2)`, which has
modulus `1`, and `Φ₁(β) e(β/2) = (1 + e(β))/2`. -/
theorem class3_positions_two (lam n : ℕ) {I₁ I₂ I₃ : Finset ℕ}
    (h₁ : I₁ ⊆ range lam) (h₂ : I₂ ⊆ range lam) (h₃ : I₃ ⊆ range lam) (β₁ β₂ β₃ : ℝ) :
    ‖Eg (2 ^ lam) n (fun u => ee (β₁ * Ydig 2 I₁ u)) (fun u => ee (β₂ * Ydig 2 I₂ u))
        (fun u => ee (β₃ * Ydig 2 I₃ u)) -
      Phi1 2 β₁ ^ I₁.card * Phi1 2 β₂ ^ I₂.card * Phi1 2 β₃ ^ I₃.card‖ ≤
      min (min |Real.sin (Real.pi * β₁)| |Real.sin (Real.pi * β₂)|)
        |Real.sin (Real.pi * β₃)| := by
  have hN : 0 < 2 ^ lam := by positivity
  have hb : ∀ (I : Finset ℕ), I ⊆ range lam → ∀ β : ℝ, ∀ h, 1 ≤ h → h < 2 ^ lam →
      ‖cg (2 ^ lam) (fun u => ee (β * Ydig 2 I u)) h‖ ≤ |Real.sin (Real.pi * β)| := by
    intro I hI β h h1 h2
    rw [cg_eq_cY]
    apply norm_cY_le_two lam hI β
    intro hd
    have h3 : ((2 : ℕ) : ℤ) ^ lam ≤ (h : ℤ) := Int.le_of_dvd (Int.natCast_pos.2 h1) hd
    have h4 : 2 ^ lam ≤ h := by exact_mod_cast h3
    omega
  have h0 : ∀ (I : Finset ℕ), I ⊆ range lam → ∀ β : ℝ,
      cg (2 ^ lam) (fun u => ee (β * Ydig 2 I u)) 0 = Phi1 2 β ^ I.card := by
    intro I hI β
    rw [cg_eq_cY, Nat.cast_zero, cY_zero (by norm_num) lam hI]
  have := class3_general hN n _ _ _ (fun u => norm_ee _) (fun u => norm_ee _) (fun u => norm_ee _)
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (hb I₁ h₁ β₁) (hb I₂ h₂ β₂) (hb I₃ h₃ β₃)
  rwa [h0 I₁ h₁, h0 I₂ h₂, h0 I₃ h₃] at this

/-! ### The closed form of `Φ₁` -/

/-- `e(-y) + e(y) = 2 cos 2π y`. -/
theorem ee_neg_add_ee_cos' (y : ℝ) :
    ee (-y) + ee y = ((2 * Real.cos (2 * Real.pi * y) : ℝ) : ℂ) := by
  push_cast
  rw [Complex.two_cos]
  unfold ee
  rw [add_comm]
  congr 1 <;> congr 1 <;> push_cast <;> ring

/-- `e(y) - e(-y) = 2 i sin 2π y`. -/
theorem ee_sub_ee_neg (y : ℝ) :
    ee y - ee (-y) = 2 * Complex.I * ((Real.sin (2 * Real.pi * y) : ℝ) : ℂ) := by
  have h1 : ee y = Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) := by
    unfold ee; congr 1; push_cast; ring
  have h2 : ee (-y) = Complex.exp ((-(2 * Real.pi * y : ℝ) : ℂ) * Complex.I) := by
    unfold ee; congr 1; push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

/-- **The closed form of `Φ₁`** (Lemma 5.1(e)): for `sin π β ≠ 0`,
`Φ₁(β) = sin(π g β) / (g sin π β)`. -/
theorem Phi1_closed {g : ℕ} (hg : 0 < g) {β : ℝ} (hβ : Real.sin (Real.pi * β) ≠ 0) :
    Phi1 g β = ((Real.sin (Real.pi * g * β) / (g * Real.sin (Real.pi * β)) : ℝ) : ℂ) := by
  have hgC : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hs : (Real.sin (Real.pi * β) : ℂ) ≠ 0 := by exact_mod_cast hβ
  -- `z = e(β) ≠ 1`
  have hz : ee (β / 2) - ee (-(β / 2)) ≠ 0 := by
    rw [ee_sub_ee_neg, show 2 * Real.pi * (β / 2) = Real.pi * β by ring]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hs
  have hz1 : ee β ≠ 1 := by
    intro h
    apply hz
    have : ee (β / 2) = ee (-(β / 2)) * ee β := by rw [← ee_add]; congr 1; ring
    rw [this, h, mul_one, sub_self]
  have hterm : ∀ d : ℕ, ee (β * ((d : ℝ) - ((g : ℝ) - 1) / 2)) =
      ee (-(β * ((g : ℝ) - 1) / 2)) * ee β ^ d := by
    intro d; rw [← ee_mul_nat, ← ee_add]; congr 1; ring
  unfold Phi1
  simp only [hterm, ← mul_sum, geom_sum_eq hz1]
  -- `z^g - 1 = e(gβ/2)(e(gβ/2) - e(-gβ/2))`, `z - 1 = e(β/2)(e(β/2) - e(-β/2))`
  have hnum : ee β ^ g - 1 = ee (g * β / 2) * (ee (g * β / 2) - ee (-(g * β / 2))) := by
    rw [← ee_mul_nat, mul_sub, ← ee_add, ← ee_add]
    rw [show (g : ℝ) * β / 2 + g * β / 2 = g * β by ring, show (g : ℝ) * β / 2 + -(g * β / 2) = 0 by ring, ee_zero]
  have hden : ee β - 1 = ee (β / 2) * (ee (β / 2) - ee (-(β / 2))) := by
    rw [mul_sub, ← ee_add, ← ee_add]
    rw [show β / 2 + β / 2 = β by ring, show β / 2 + -(β / 2) = 0 by ring, ee_zero]
  rw [hnum, hden, ee_sub_ee_neg, ee_sub_ee_neg,
    show 2 * Real.pi * ((g : ℝ) * β / 2) = Real.pi * g * β by ring,
    show 2 * Real.pi * (β / 2) = Real.pi * β by ring]
  have hph : ee (-(β * ((g : ℝ) - 1) / 2)) * ee (g * β / 2) = ee (β / 2) := by
    rw [← ee_add]; congr 1; ring
  have hb2 : ee (β / 2) ≠ 0 := by
    intro h; have := norm_ee (β / 2); rw [h, norm_zero] at this; exact zero_ne_one this
  push_cast
  field_simp
  rw [← hph]
  ring_nf

/-- In base 2, `Φ₁(β) = cos π β`. -/
theorem Phi1_two (β : ℝ) : Phi1 2 β = ((Real.cos (Real.pi * β) : ℝ) : ℂ) := by
  unfold Phi1
  rw [sum_range_succ, sum_range_one]
  have h := ee_neg_add_ee_cos' (β / 2)
  rw [show 2 * Real.pi * (β / 2) = Real.pi * β by ring] at h
  have e0 : ee (β * (((0 : ℕ) : ℝ) - (((2 : ℕ) : ℝ) - 1) / 2)) = ee (-(β / 2)) :=
    congrArg ee (by push_cast; ring)
  have e1 : ee (β * (((1 : ℕ) : ℝ) - (((2 : ℕ) : ℝ) - 1) / 2)) = ee (β / 2) :=
    congrArg ee (by push_cast; ring)
  rw [e0, e1, h]
  push_cast
  ring

/-! ### Lemma 5.1 (e), (f), (g), with the smoothing (a)–(d) as hypotheses -/

/-- `w̃(u) = Σ_{k ∈ Θ} c(k) e(k u / N)`. -/
noncomputable def trig (N : ℕ) (Θ : Finset ℤ) (c : ℤ → ℂ) (u : ℕ) : ℂ :=
  ∑ k ∈ Θ, c k * ee ((k : ℝ) * u / N)

/-- Orthogonality on `ℤ/N` for `|k|, |k'| < N/2`. -/
theorem sum_ee_pairZ {N : ℕ} (hN : 0 < N) {k k' : ℤ} (hk : 2 * |k| < N) (hk' : 2 * |k'| < N) :
    ∑ u ∈ range N, ee ((k : ℝ) * u / N) * ee (-((k' : ℝ) * u / N)) =
      if k = k' then (N : ℂ) else 0 := by
  have e : ∀ u : ℕ, ee ((k : ℝ) * u / N) * ee (-((k' : ℝ) * u / N)) =
      ee ((u : ℝ) * ((k - k' : ℤ) : ℝ) / N) := by
    intro u; rw [← ee_add]; exact congrArg ee (by push_cast; ring)
  simp only [e]
  rw [sum_ee_div hN]
  have hiff : (N : ℤ) ∣ (k - k') ↔ k = k' := by
    constructor
    · rintro ⟨c, hc⟩
      have h1 : |k - k'| < N := by have := abs_sub k k'; linarith
      rw [hc, abs_mul, abs_of_pos (by exact_mod_cast hN : (0 : ℤ) < N)] at h1
      have h2 : |c| < 1 := by
        by_contra h3; push Not at h3
        have : (N : ℤ) * 1 ≤ N * |c| := mul_le_mul_of_nonneg_left h3 (by positivity)
        linarith
      have hc0 : c = 0 := Int.abs_lt_one_iff.1 h2
      rw [hc0, mul_zero, sub_eq_zero] at hc
      exact hc
    · rintro rfl; simp
  by_cases h : k = k'
  · rw [ite_eq_left h, ite_eq_left (hiff.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.1 h'))]

/-- The coefficient of `w̃` at `k₀ ∈ Θ` is `E[w̃(U) e(-k₀ U / N)]`. -/
theorem trig_coeff {N : ℕ} (hN : 0 < N) {Θ : Finset ℤ} (hΘ : ∀ k ∈ Θ, 2 * |k| < N) (c : ℤ → ℂ)
    {k₀ : ℤ} (hk₀ : k₀ ∈ Θ) :
    (N : ℂ)⁻¹ * ∑ u ∈ range N, trig N Θ c u * ee (-((k₀ : ℝ) * u / N)) = c k₀ := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold trig
  simp only [sum_mul]
  rw [sum_comm]
  have step : ∀ k ∈ Θ, ∑ u ∈ range N, c k * ee ((k : ℝ) * u / N) * ee (-((k₀ : ℝ) * u / N)) =
      if k = k₀ then (N : ℂ) * c k else 0 := by
    intro k hk
    simp only [mul_assoc, ← mul_sum, sum_ee_pairZ hN (hΘ k hk) (hΘ k₀ hk₀)]
    split_ifs <;> ring
  rw [sum_congr rfl step, sum_ite_eq', ite_eq_left hk₀, inv_mul_cancel_left₀ hN']

/-- **Parseval on `ℤ/N`**: `Σ_{u<N} |w̃(u)|² = N Σ_{k ∈ Θ} |c(k)|²`. -/
theorem trig_parseval {N : ℕ} (hN : 0 < N) {Θ : Finset ℤ} (hΘ : ∀ k ∈ Θ, 2 * |k| < N)
    (c : ℤ → ℂ) : ∑ u ∈ range N, ‖trig N Θ c u‖ ^ 2 = N * ∑ k ∈ Θ, ‖c k‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [ofReal_norm_sq, trig, map_sum, map_mul, conj_ee, sum_mul_sum]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [sum_comm]
  have step : ∀ k' ∈ Θ, ∑ u ∈ range N, c k * ee ((k : ℝ) * u / N) *
      ((starRingEnd ℂ) (c k') * ee (-((k' : ℝ) * u / N))) =
      if k = k' then (N : ℂ) * (c k * (starRingEnd ℂ) (c k')) else 0 := by
    intro k' hk'
    have : ∀ u : ℕ, c k * ee ((k : ℝ) * u / N) *
        ((starRingEnd ℂ) (c k') * ee (-((k' : ℝ) * u / N))) =
        c k * (starRingEnd ℂ) (c k') * (ee ((k : ℝ) * u / N) * ee (-((k' : ℝ) * u / N))) :=
      fun u => by ring
    simp only [this, ← mul_sum, sum_ee_pairZ hN (hΘ k hk) (hΘ k' hk')]
    split_ifs <;> ring
  rw [sum_congr rfl step, sum_ite_eq Θ k (fun k' => (N : ℂ) * (c k * (starRingEnd ℂ) (c k'))),
    ite_eq_left hk]

/-- **Lemma 5.1, "as in (e)"**: `|c(k₀) - E[w(U) e(-k₀ U/N)]| ≤ E ρ(U) + E V(U)`. -/
theorem coeff_close {g lam : ℕ} (hg : 0 < g) (I : Finset ℕ) (β : ℝ) {Θ : Finset ℤ}
    (hΘ : ∀ k ∈ Θ, 2 * |k| < g ^ lam) (c : ℤ → ℂ) (ρ V : ℕ → ℝ)
    (ha : ∀ u < g ^ lam, ‖ee (β * Ydig g I u) - trig (g ^ lam) Θ c u‖ ≤ ρ u + V u)
    {k₀ : ℤ} (hk₀ : k₀ ∈ Θ) :
    ‖c k₀ - cY g lam I β k₀‖ ≤ ((g ^ lam : ℕ) : ℝ)⁻¹ * ∑ u ∈ range (g ^ lam), (ρ u + V u) := by
  have hN : 0 < g ^ lam := pow_pos hg lam
  have hΘ' : ∀ k ∈ Θ, 2 * |k| < ((g ^ lam : ℕ) : ℤ) := fun k hk => by
    have := hΘ k hk; push_cast; exact this
  rw [← trig_coeff hN hΘ' c hk₀]
  have hcY : cY g lam I β k₀ = ((g ^ lam : ℕ) : ℂ)⁻¹ * ∑ u ∈ range (g ^ lam),
      ee (β * Ydig g I u) * ee (-((k₀ : ℝ) * u / ((g ^ lam : ℕ) : ℝ))) := by
    simp only [cY, Nat.cast_pow]
  rw [hcY, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans (sum_le_sum fun u hu => ?_)
  rw [← sub_mul, norm_mul, norm_ee, mul_one, norm_sub_rev]
  exact ha u (mem_range.1 hu)

/-- **Lemma 5.1(e)**: `|c(0) - Φ(β)| ≤ ε₀`, `Φ(β) = Φ₁(β)^{|I|} = E w(U)`. -/
theorem lemma51_e {g lam : ℕ} (hg : 0 < g) {I : Finset ℕ} (hI : I ⊆ range lam) (β : ℝ)
    {Θ : Finset ℤ} (hΘ : ∀ k ∈ Θ, 2 * |k| < g ^ lam) (c : ℤ → ℂ) (ρ V : ℕ → ℝ)
    (ha : ∀ u < g ^ lam, ‖ee (β * Ydig g I u) - trig (g ^ lam) Θ c u‖ ≤ ρ u + V u) {ε₀ : ℝ}
    (hε : ((g ^ lam : ℕ) : ℝ)⁻¹ * ∑ u ∈ range (g ^ lam), (ρ u + V u) ≤ ε₀) (h0 : (0 : ℤ) ∈ Θ) :
    ‖c 0 - Phi1 g β ^ I.card‖ ≤ ε₀ := by
  rw [← cY_zero hg lam hI β]
  exact (coeff_close hg I β hΘ c ρ V ha h0).trans hε

/-- **Lemma 5.1(f)**: `Σ_k |c(k)|² ≤ 4`, from (a) and `3 (1 + E ρ² + E V²) ≤ 4`. -/
theorem lemma51_f {N : ℕ} (hN : 0 < N) {Θ : Finset ℤ} (hΘ : ∀ k ∈ Θ, 2 * |k| < N) (c : ℤ → ℂ)
    (w : ℕ → ℂ) (hw : ∀ u, ‖w u‖ ≤ 1) (ρ V : ℕ → ℝ)
    (ha : ∀ u < N, ‖w u - trig N Θ c u‖ ≤ ρ u + V u) {r₂ v₂ : ℝ}
    (hr : (N : ℝ)⁻¹ * ∑ u ∈ range N, ρ u ^ 2 ≤ r₂) (hv : (N : ℝ)⁻¹ * ∑ u ∈ range N, V u ^ 2 ≤ v₂)
    (h34 : 3 * (1 + r₂ + v₂) ≤ 4) :
    ∑ k ∈ Θ, ‖c k‖ ^ 2 ≤ 4 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hpt : ∀ u ∈ range N, ‖trig N Θ c u‖ ^ 2 ≤ 3 * (1 + ρ u ^ 2 + V u ^ 2) := by
    intro u hu
    have h1 : ‖trig N Θ c u‖ ≤ 1 + ρ u + V u := by
      have h2 := norm_sub_norm_le (trig N Θ c u) (w u)
      rw [norm_sub_rev] at h2
      have h3 := ha u (mem_range.1 hu)
      have h4 := hw u
      linarith
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (ρ u - V u), sq_nonneg (ρ u - 1), sq_nonneg (V u - 1)]
  have hsum := sum_le_sum hpt
  rw [trig_parseval hN hΘ c] at hsum
  have e : ∑ u ∈ range N, 3 * (1 + ρ u ^ 2 + V u ^ 2) =
      3 * (N + ∑ u ∈ range N, ρ u ^ 2 + ∑ u ∈ range N, V u ^ 2) := by
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [e] at hsum
  have hr' : ∑ u ∈ range N, ρ u ^ 2 ≤ N * r₂ := by rwa [inv_mul_le_iff₀ hNR] at hr
  have hv' : ∑ u ∈ range N, V u ^ 2 ≤ N * v₂ := by rwa [inv_mul_le_iff₀ hNR] at hv
  have : (N : ℝ) * ∑ k ∈ Θ, ‖c k‖ ^ 2 ≤ N * 4 := by nlinarith
  exact le_of_mul_le_mul_left this hNR

/-- **Lemma 5.1(g)**: for `k ≠ 0` in `Θ`, `|c(k)| ≤ π (g - 1) |β| + ε₀ ≤ π g |β| + ε₀`, where
`ε₀ ≥ E ρ(U) + E V(U)`. -/
theorem lemma51_g {g lam : ℕ} (hg : 0 < g) {I : Finset ℕ} (hI : I ⊆ range lam) (β : ℝ)
    {Θ : Finset ℤ} (hΘ : ∀ k ∈ Θ, 2 * |k| < g ^ lam) (c : ℤ → ℂ) (ρ V : ℕ → ℝ)
    (ha : ∀ u < g ^ lam, ‖ee (β * Ydig g I u) - trig (g ^ lam) Θ c u‖ ≤ ρ u + V u) {ε₀ : ℝ}
    (hε : ((g ^ lam : ℕ) : ℝ)⁻¹ * ∑ u ∈ range (g ^ lam), (ρ u + V u) ≤ ε₀)
    {k₀ : ℤ} (hk₀ : k₀ ∈ Θ) (hne : k₀ ≠ 0) :
    ‖c k₀‖ ≤ Real.pi * ((g : ℝ) - 1) * |β| + ε₀ ∧ ‖c k₀‖ ≤ Real.pi * g * |β| + ε₀ := by
  have hdiv : ¬ ((g : ℤ) ^ lam ∣ k₀) := by
    rintro ⟨m, hm⟩
    have hpos : (0 : ℤ) < (g : ℤ) ^ lam := by positivity
    have hm0 : m ≠ 0 := by rintro rfl; exact hne (by rw [hm, mul_zero])
    have hm1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
    have h1 : 2 * |k₀| < (g : ℤ) ^ lam := hΘ k₀ hk₀
    rw [hm, abs_mul, abs_of_pos hpos] at h1
    nlinarith
  have h1 := (norm_sub_norm_le (c k₀) (cY g lam I β k₀)).trans
    ((coeff_close hg I β hΘ c ρ V ha hk₀).trans hε)
  have h2 := norm_cY_le hg lam hI β hdiv
  have h3 : 0 ≤ Real.pi * |β| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
  constructor
  · linarith
  · nlinarith

end DigitSums

#print axioms DigitSums.sum_prod_digits
#print axioms DigitSums.cY_prod
#print axioms DigitSums.cY_zero
#print axioms DigitSums.norm_cY_le
#print axioms DigitSums.class3_positions
#print axioms DigitSums.norm_cY_le_two
#print axioms DigitSums.class3_positions_two
#print axioms DigitSums.norm_cY_le_gen
#print axioms DigitSums.norm_digit_factor_two
#print axioms DigitSums.Phi1_closed
#print axioms DigitSums.Phi1_two
#print axioms DigitSums.trig_parseval
#print axioms DigitSums.lemma51_e
#print axioms DigitSums.lemma51_f
#print axioms DigitSums.lemma51_g
