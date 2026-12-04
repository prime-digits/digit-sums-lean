import DigitSums.PaperIIIHypU

/-!
# Theorem U* (MU26), package W1: definitions

Source: `notes/goldbach-inventions-2026-11-24/paper3-uniform/note/sections/intro.tex`
(Definition 1.1) and `P1.tex` §§P1.2–P1.3 (conventions, the digit notation `r_{κ₁,κ₂}`,
the indicator `χ_α`) and §P1.8 (the transform `ĝ_λ`). Only `q = 2`.

The class `𝓕(C, γ)` itself is not redefined: we reuse `DigitSums.CarryConst` and
`DigitSums.InF` from `DigitSums.PaperIIIHypU` (and `ThmUstar` there).

* `fper f lam : ℤ → ℂ` is `f_λ`, the `2^λ`-periodic function equal to `f` on `[0, 2^λ)`;
  `fper_natCast` shows that on `ℕ` it is `n ↦ f (n % 2^λ)`, the form used by `CarryConst`.
* `carrySet f lam κ ρ` is the exceptional set of the carry property; `carryConst_iff` restates
  `CarryConst` through it (and `carryConst_iff_fper` through `fper`).
* `rdig κ₁ κ₂ a` is `r_{κ₁,κ₂}(a)`; `rdig_spec` is its defining decomposition and
  `rdig_eq_iff_fract` is [MR15, (11)].
* `chi α x = ⌊x⌋ - ⌊x - α⌋` ([MR15, (12)]); `chi_eq` shows it is the indicator of `{x} < α`.
* `fmu12 f μ₁ μ₂ = f_{μ₂} · conj f_{μ₁}` ([MR15, (55)]).
* `ghat lam g t = 2^{-λ} Σ_{u<2^λ} g(u) e(-ut/2^λ)` ([MR15, (24)]).
* `InFnorm`: (7) in the note's normalised form; `inFnorm_iff` shows it is `InF`.
* `Mexp M`: the integer `μ` with `2^{μ-1} ≤ M < 2^μ` for real `M ≥ 1` (`Mexp_spec`).

Status: Lean-checked definitions and API lemmas; statement fidelity not yet refereed.
-/

namespace DigitSums.UstarDefs

open Finset Real DigitSums

/-! ### `f_λ` -/

/-- `f_λ` ([MR15, (5)]): the `2^λ`-periodic function on `ℤ` that agrees with `f` on `[0, 2^λ)`. -/
noncomputable def fper (f : ℕ → ℂ) (lam : ℕ) (n : ℤ) : ℂ := f (n % (2 ^ lam : ℤ)).toNat

theorem fper_natCast (f : ℕ → ℂ) (lam n : ℕ) : fper f lam n = f (n % 2 ^ lam) := by
  unfold fper
  congr 1

theorem fper_of_lt (f : ℕ → ℂ) {lam n : ℕ} (h : n < 2 ^ lam) : fper f lam n = f n := by
  rw [fper_natCast, Nat.mod_eq_of_lt h]

theorem fper_add_mul (f : ℕ → ℂ) (lam : ℕ) (n k : ℤ) :
    fper f lam (n + k * 2 ^ lam) = fper f lam n := by
  unfold fper; rw [Int.add_mul_emod_self_right]

theorem fper_periodic (f : ℕ → ℂ) (lam : ℕ) (n : ℤ) : fper f lam (n + 2 ^ lam) = fper f lam n := by
  simpa using fper_add_mul f lam n 1

theorem norm_fper {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (lam : ℕ) (n : ℤ) : ‖fper f lam n‖ = 1 :=
  hf _

/-! ### The carry property -/

/-- The exceptional set of the carry property at `(λ, κ, ρ)`: the `ℓ < 2^λ` for which some
`k₁, k₂ < 2^κ` give `f(ℓ2^κ+k₁+k₂) conj f(ℓ2^κ+k₁) ≠ f_{κ+ρ}(…) conj f_{κ+ρ}(…)`. -/
noncomputable def carrySet (f : ℕ → ℂ) (lam κ ρ : ℕ) : Finset ℕ :=
  (range (2 ^ lam)).filter (fun ℓ => ∃ k₁ < 2 ^ κ, ∃ k₂ < 2 ^ κ,
      f (ℓ * 2 ^ κ + k₁ + k₂) * starRingEnd ℂ (f (ℓ * 2 ^ κ + k₁)) ≠
        f ((ℓ * 2 ^ κ + k₁ + k₂) % 2 ^ (κ + ρ)) *
          starRingEnd ℂ (f ((ℓ * 2 ^ κ + k₁) % 2 ^ (κ + ρ))))

theorem carryConst_iff (C : ℝ) (f : ℕ → ℂ) :
    CarryConst C f ↔ ∀ lam κ ρ : ℕ, ρ < lam → ((carrySet f lam κ ρ).card : ℝ) ≤ C * 2 ^ (lam - ρ) :=
  Iff.rfl

/-- The carry property with `f_{κ+ρ}` written as `fper`. -/
theorem carrySet_eq_fper (f : ℕ → ℂ) (lam κ ρ : ℕ) :
    carrySet f lam κ ρ = (range (2 ^ lam)).filter (fun ℓ => ∃ k₁ < 2 ^ κ, ∃ k₂ < 2 ^ κ,
      f (ℓ * 2 ^ κ + k₁ + k₂) * starRingEnd ℂ (f (ℓ * 2 ^ κ + k₁)) ≠
        fper f (κ + ρ) ((ℓ * 2 ^ κ + k₁ + k₂ : ℕ) : ℤ) *
          starRingEnd ℂ (fper f (κ + ρ) ((ℓ * 2 ^ κ + k₁ : ℕ) : ℤ))) := by
  unfold carrySet
  simp only [fper_natCast]

theorem carryConst_iff_fper (C : ℝ) (f : ℕ → ℂ) :
    CarryConst C f ↔ ∀ lam κ ρ : ℕ, ρ < lam → ((((range (2 ^ lam)).filter (fun ℓ =>
      ∃ k₁ < 2 ^ κ, ∃ k₂ < 2 ^ κ,
      f (ℓ * 2 ^ κ + k₁ + k₂) * starRingEnd ℂ (f (ℓ * 2 ^ κ + k₁)) ≠
        fper f (κ + ρ) ((ℓ * 2 ^ κ + k₁ + k₂ : ℕ) : ℤ) *
          starRingEnd ℂ (fper f (κ + ρ) ((ℓ * 2 ^ κ + k₁ : ℕ) : ℤ)))).card : ℝ) ≤
        C * 2 ^ (lam - ρ)) := by
  rw [carryConst_iff]
  simp only [carrySet_eq_fper]

/-- The carry count at a triple, as used in Parts P2–P4. -/
theorem carry_card_le {C : ℝ} {f : ℕ → ℂ} (h : CarryConst C f) {lam κ ρ : ℕ} (hρ : ρ < lam) :
    ((carrySet f lam κ ρ).card : ℝ) ≤ C * 2 ^ (lam - ρ) := h lam κ ρ hρ

/-- Outside the exceptional set, the carry identity holds for all `k₁, k₂ < 2^κ`. -/
theorem carry_eq_of_not_mem {f : ℕ → ℂ} {lam κ ρ ℓ : ℕ} (hℓ : ℓ < 2 ^ lam)
    (h : ℓ ∉ carrySet f lam κ ρ) {k₁ k₂ : ℕ} (hk₁ : k₁ < 2 ^ κ) (hk₂ : k₂ < 2 ^ κ) :
    f (ℓ * 2 ^ κ + k₁ + k₂) * starRingEnd ℂ (f (ℓ * 2 ^ κ + k₁)) =
      fper f (κ + ρ) ((ℓ * 2 ^ κ + k₁ + k₂ : ℕ) : ℤ) *
        starRingEnd ℂ (fper f (κ + ρ) ((ℓ * 2 ^ κ + k₁ : ℕ) : ℤ)) := by
  rw [fper_natCast, fper_natCast]
  by_contra hne
  exact h (mem_filter.2 ⟨mem_range.2 hℓ, k₁, hk₁, k₂, hk₂, hne⟩)

/-! ### Digits `r_{κ₁,κ₂}` and the indicator `χ_α` -/

/-- `r_{κ₁,κ₂}(a)` ([MR15, p. 2599]): the digit block of `a` in positions `κ₁ ≤ i < κ₂`. -/
def rdig (κ₁ κ₂ : ℕ) (a : ℤ) : ℕ := ((a % (2 ^ κ₂ : ℤ)) / (2 ^ κ₁ : ℤ)).toNat

theorem rdig_spec {κ₁ κ₂ : ℕ} (h : κ₁ ≤ κ₂) (a : ℤ) :
    rdig κ₁ κ₂ a < 2 ^ (κ₂ - κ₁) ∧
      a = (a / 2 ^ κ₂) * 2 ^ κ₂ + (rdig κ₁ κ₂ a : ℤ) * 2 ^ κ₁ + a % 2 ^ κ₁ := by
  have h1 : (0 : ℤ) < 2 ^ κ₁ := by positivity
  have h2 : (0 : ℤ) < 2 ^ κ₂ := by positivity
  have hpow : (2 : ℤ) ^ κ₂ = 2 ^ κ₁ * 2 ^ (κ₂ - κ₁) := by
    rw [← pow_add]; congr 1; omega
  set r := a % 2 ^ κ₂ with hr
  have r0 : 0 ≤ r := Int.emod_nonneg _ h2.ne'
  have rlt : r < 2 ^ κ₂ := Int.emod_lt_of_pos _ h2
  have q0 : 0 ≤ r / 2 ^ κ₁ := Int.ediv_nonneg r0 h1.le
  have hcast : ((rdig κ₁ κ₂ a : ℕ) : ℤ) = r / 2 ^ κ₁ := by
    unfold rdig; rw [Int.toNat_of_nonneg q0]
  -- `a % 2^κ₁ = r % 2^κ₁`
  have hmod : a % 2 ^ κ₁ = r % 2 ^ κ₁ := by
    rw [hr, Int.emod_emod_of_dvd]; rw [hpow]; exact dvd_mul_right _ _
  constructor
  · have : r / 2 ^ κ₁ < 2 ^ (κ₂ - κ₁) := by
      rw [Int.ediv_lt_iff_lt_mul h1]; rw [hpow] at rlt; linarith
    have : ((rdig κ₁ κ₂ a : ℕ) : ℤ) < ((2 ^ (κ₂ - κ₁) : ℕ) : ℤ) := by
      rw [hcast]; push_cast; exact this
    exact_mod_cast this
  · rw [hcast, hmod]
    have e1 := Int.emod_add_mul_ediv a (2 ^ κ₂)
    have e2 := Int.emod_add_mul_ediv r (2 ^ κ₁)
    rw [← hr] at e1
    linarith [mul_comm (a / 2 ^ κ₂) (2 ^ κ₂), mul_comm (r / 2 ^ κ₁) (2 ^ κ₁)]

/-- Uniqueness: any decomposition `a = k 2^{κ₂} + u 2^{κ₁} + v` with `u < 2^{κ₂-κ₁}`,
`0 ≤ v < 2^{κ₁}` has `u = r_{κ₁,κ₂}(a)`. -/
theorem rdig_eq_of_decomp {κ₁ κ₂ : ℕ} (h : κ₁ ≤ κ₂) {a k v : ℤ} {u : ℕ}
    (hu : u < 2 ^ (κ₂ - κ₁)) (hv0 : 0 ≤ v) (hv : v < 2 ^ κ₁)
    (ha : a = k * 2 ^ κ₂ + (u : ℤ) * 2 ^ κ₁ + v) : rdig κ₁ κ₂ a = u := by
  have h1 : (0 : ℤ) < 2 ^ κ₁ := by positivity
  have hpow : (2 : ℤ) ^ κ₂ = 2 ^ κ₁ * 2 ^ (κ₂ - κ₁) := by
    rw [← pow_add]; congr 1; omega
  have huZ : (u : ℤ) < 2 ^ (κ₂ - κ₁) := by exact_mod_cast hu
  have hr0 : 0 ≤ (u : ℤ) * 2 ^ κ₁ + v := by positivity
  have hrl : (u : ℤ) * 2 ^ κ₁ + v < 2 ^ κ₂ := by
    rw [hpow]; nlinarith
  have hmod : a % 2 ^ κ₂ = (u : ℤ) * 2 ^ κ₁ + v := by
    rw [ha, show k * 2 ^ κ₂ + (u : ℤ) * 2 ^ κ₁ + v = ((u : ℤ) * 2 ^ κ₁ + v) + k * 2 ^ κ₂ by ring,
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr0 hrl]
  have hdiv : ((u : ℤ) * 2 ^ κ₁ + v) / 2 ^ κ₁ = u := by
    rw [show (u : ℤ) * 2 ^ κ₁ + v = v + u * 2 ^ κ₁ by ring, Int.add_mul_ediv_right _ _ h1.ne',
      Int.ediv_eq_zero_of_lt hv0 hv, zero_add]
  unfold rdig; rw [hmod, hdiv, Int.toNat_natCast]

/-- [MR15, (11)]: `r_{κ₁,κ₂}(a) = u ⟺ {a / 2^{κ₂}} ∈ [u / 2^{κ₂-κ₁}, (u+1)/2^{κ₂-κ₁})`. -/
theorem rdig_eq_iff_fract {κ₁ κ₂ : ℕ} (h : κ₁ ≤ κ₂) (a : ℤ) (u : ℕ) :
    rdig κ₁ κ₂ a = u ↔
      (u : ℝ) / 2 ^ (κ₂ - κ₁) ≤ Int.fract ((a : ℝ) / 2 ^ κ₂) ∧
        Int.fract ((a : ℝ) / 2 ^ κ₂) < ((u : ℝ) + 1) / 2 ^ (κ₂ - κ₁) := by
  obtain ⟨hlt, hdec⟩ := rdig_spec h a
  set r := rdig κ₁ κ₂ a
  set k := a / 2 ^ κ₂
  set v := a % 2 ^ κ₁
  have h1 : (0 : ℤ) < 2 ^ κ₁ := by positivity
  have hv0 : 0 ≤ v := Int.emod_nonneg _ h1.ne'
  have hv1 : v < 2 ^ κ₁ := Int.emod_lt_of_pos _ h1
  have hpowR : (2 : ℝ) ^ κ₂ = 2 ^ κ₁ * 2 ^ (κ₂ - κ₁) := by
    rw [← pow_add]; congr 1; omega
  have hP1 : (0 : ℝ) < 2 ^ κ₁ := by positivity
  have hP2 : (0 : ℝ) < 2 ^ (κ₂ - κ₁) := by positivity
  have hrR : (r : ℝ) + 1 ≤ 2 ^ (κ₂ - κ₁) := by exact_mod_cast hlt
  have hvR0 : (0 : ℝ) ≤ v := by exact_mod_cast hv0
  have hvR1 : (v : ℝ) < 2 ^ κ₁ := by exact_mod_cast hv1
  -- `a / 2^κ₂ = k + (r 2^κ₁ + v)/2^κ₂`, with the fraction in `[0, 1)`.
  have hx : (a : ℝ) / 2 ^ κ₂ = k + ((r : ℝ) * 2 ^ κ₁ + v) / 2 ^ κ₂ := by
    have : (a : ℝ) = k * 2 ^ κ₂ + r * 2 ^ κ₁ + v := by exact_mod_cast hdec
    rw [this]; field_simp; ring
  have hy0 : 0 ≤ ((r : ℝ) * 2 ^ κ₁ + v) / 2 ^ κ₂ := by positivity
  have hy1 : ((r : ℝ) * 2 ^ κ₁ + v) / 2 ^ κ₂ < 1 := by
    rw [div_lt_one (by positivity), hpowR]; nlinarith
  have hfr : Int.fract ((a : ℝ) / 2 ^ κ₂) = ((r : ℝ) * 2 ^ κ₁ + v) / 2 ^ κ₂ := by
    rw [hx, Int.fract_eq_iff]
    exact ⟨hy0, hy1, k, by ring⟩
  rw [hfr, hpowR]
  have e1 : ((r : ℝ) * 2 ^ κ₁ + v) / (2 ^ κ₁ * 2 ^ (κ₂ - κ₁)) =
      ((r : ℝ) + v / 2 ^ κ₁) / 2 ^ (κ₂ - κ₁) := by field_simp
  rw [e1, div_le_div_iff_of_pos_right hP2, div_lt_div_iff_of_pos_right hP2]
  have hw0 : 0 ≤ (v : ℝ) / 2 ^ κ₁ := by positivity
  have hw1 : (v : ℝ) / 2 ^ κ₁ < 1 := by rw [div_lt_one hP1]; exact hvR1
  constructor
  · rintro rfl; constructor <;> linarith
  · rintro ⟨hl, hr⟩
    have hl' : (u : ℝ) < r + 1 := by linarith
    have hr' : (r : ℝ) < u + 1 := by linarith
    have : u < r + 1 := by exact_mod_cast hl'
    have : r < u + 1 := by exact_mod_cast hr'
    omega

/-- `χ_α(x) = ⌊x⌋ - ⌊x - α⌋` ([MR15, (12)]). -/
noncomputable def chi (α x : ℝ) : ℝ := ⌊x⌋ - ⌊x - α⌋

/-- For `0 ≤ α < 1`, `χ_α` is the indicator of `[0, α) + ℤ`. -/
theorem chi_eq {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (x : ℝ) :
    chi α x = if Int.fract x < α then 1 else 0 := by
  unfold chi
  have hx := Int.floor_le x
  have hx' := Int.lt_floor_add_one x
  have hfr : Int.fract x = x - ⌊x⌋ := rfl
  split_ifs with h
  · have : ⌊x - α⌋ = ⌊x⌋ - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [this]; push_cast; ring
  · have : ⌊x - α⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    rw [this]; ring

theorem chi_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (x : ℝ) : 0 ≤ chi α x := by
  rw [chi_eq h0 h1]; split_ifs <;> norm_num

theorem chi_add_int {α : ℝ} (x : ℝ) (k : ℤ) : chi α (x + k) = chi α x := by
  unfold chi
  rw [show x + k - α = (x - α) + k by ring, Int.floor_add_intCast, Int.floor_add_intCast]
  push_cast; ring

/-! ### `f_{μ₁,μ₂}` and the transform `ĝ_λ` -/

/-- `f_{μ₁,μ₂} = f_{μ₂} · conj f_{μ₁}` ([MR15, (55)]). -/
noncomputable def fmu12 (f : ℕ → ℂ) (μ₁ μ₂ : ℕ) (n : ℤ) : ℂ :=
  fper f μ₂ n * starRingEnd ℂ (fper f μ₁ n)

theorem norm_fmu12 {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (μ₁ μ₂ : ℕ) (n : ℤ) :
    ‖fmu12 f μ₁ μ₂ n‖ = 1 := by
  unfold fmu12; rw [norm_mul, RCLike.norm_conj, norm_fper hf, norm_fper hf, mul_one]

theorem fmu12_periodic (f : ℕ → ℂ) {μ₁ μ₂ : ℕ} (h : μ₁ ≤ μ₂) (n k : ℤ) :
    fmu12 f μ₁ μ₂ (n + k * 2 ^ μ₂) = fmu12 f μ₁ μ₂ n := by
  unfold fmu12
  have : k * (2 : ℤ) ^ μ₂ = (k * 2 ^ (μ₂ - μ₁)) * 2 ^ μ₁ := by
    rw [mul_assoc, ← pow_add]; congr 2; omega
  rw [fper_add_mul, this, fper_add_mul]

/-- `ĝ_λ(t) = 2^{-λ} Σ_{u<2^λ} g(u) e(-ut/2^λ)` ([MR15, (24)], any `g`). -/
noncomputable def ghat (lam : ℕ) (g : ℕ → ℂ) (t : ℝ) : ℂ :=
  ((2 : ℂ) ^ lam)⁻¹ * ∑ u ∈ range (2 ^ lam), g u * ee (-((u : ℝ) * t / 2 ^ lam))

/-! ### The Fourier bound in normalised form -/

/-- (7) as printed in the note: `|2^{-λ} Σ_{u<2^λ} f(u2^κ) e(-ut)| ≤ 2^{-γ(λ)}` for `κ ≤ cλ`. -/
def InFnorm (γ : ℝ → ℝ) (c : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ κ lam : ℕ, (κ : ℝ) ≤ c * lam → ∀ t : ℝ,
    ‖((2 : ℂ) ^ lam)⁻¹ * ∑ u ∈ range (2 ^ lam), f (u * 2 ^ κ) * ee (-(u * t))‖ ≤
      (2 : ℝ) ^ (-γ lam)

theorem norm_two_pow_inv_mul (lam : ℕ) (z : ℂ) :
    ‖((2 : ℂ) ^ lam)⁻¹ * z‖ = ((2 : ℝ) ^ lam)⁻¹ * ‖z‖ := by
  rw [norm_mul, norm_inv, norm_pow]; norm_num

/-- The normalised and unnormalised forms of (7) agree. -/
theorem inFnorm_iff (γ : ℝ → ℝ) (c : ℝ) (f : ℕ → ℂ) : InFnorm γ c f ↔ InF γ c f := by
  have key : ∀ (lam : ℕ) (z : ℝ), ((2 : ℝ) ^ lam)⁻¹ * z ≤ (2 : ℝ) ^ (-γ lam) ↔
      z ≤ (2 : ℝ) ^ ((lam : ℝ) - γ lam) := by
    intro lam z
    have hp : (0 : ℝ) < 2 ^ lam := by positivity
    rw [inv_mul_le_iff₀ hp, sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast]
  unfold InFnorm InF
  simp only [norm_two_pow_inv_mul, key]

/-- `ĝ_λ` of `u ↦ f(u 2^κ)` is the normalised sum in (7) at `t / 2^λ`. -/
theorem ghat_eq_InF_sum (lam κ : ℕ) (f : ℕ → ℂ) (t : ℝ) :
    ghat lam (fun u => f (u * 2 ^ κ)) t =
      ((2 : ℂ) ^ lam)⁻¹ * ∑ u ∈ range (2 ^ lam), f (u * 2 ^ κ) * ee (-(u * (t / 2 ^ lam))) := by
  unfold ghat; congr 2; ext u; congr 3; ring

/-! ### The exponent `μ` of a real `M ≥ 1` -/

/-- For real `M ≥ 1`, `Mexp M` is the integer `μ ≥ 1` with `2^{μ-1} ≤ M < 2^μ`. -/
noncomputable def Mexp (M : ℝ) : ℕ := Nat.log 2 ⌊M⌋₊ + 1

theorem Mexp_spec {M : ℝ} (hM : 1 ≤ M) :
    (2 : ℝ) ^ (Mexp M - 1) ≤ M ∧ M < 2 ^ Mexp M := by
  unfold Mexp
  have hn : 1 ≤ ⌊M⌋₊ := Nat.le_floor (by exact_mod_cast hM)
  have h1 : 2 ^ Nat.log 2 ⌊M⌋₊ ≤ ⌊M⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have h2 : ⌊M⌋₊ < 2 ^ (Nat.log 2 ⌊M⌋₊ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  rw [Nat.add_sub_cancel]
  constructor
  · calc (2 : ℝ) ^ Nat.log 2 ⌊M⌋₊ = ((2 ^ Nat.log 2 ⌊M⌋₊ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊M⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ M := Nat.floor_le (by linarith)
  · have h3 : ⌊M⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊M⌋₊ + 1) := h2
    calc M < ⌊M⌋₊ + 1 := Nat.lt_floor_add_one M
      _ ≤ ((2 ^ (Nat.log 2 ⌊M⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast h3
      _ = 2 ^ (Nat.log 2 ⌊M⌋₊ + 1) := by push_cast; rfl

theorem one_le_Mexp (M : ℝ) : 1 ≤ Mexp M := by unfold Mexp; omega

/-- Uniqueness of `μ`. -/
theorem Mexp_unique {M : ℝ} {μ : ℕ} (h1 : (2 : ℝ) ^ (μ - 1) ≤ M) (h2 : M < 2 ^ μ) (hμ : 1 ≤ μ) :
    Mexp M = μ := by
  have hM : 1 ≤ M := le_trans (one_le_pow₀ (by norm_num)) h1
  obtain ⟨a1, a2⟩ := Mexp_spec hM
  have hlt1 : (2 : ℝ) ^ (Mexp M - 1) < 2 ^ μ := lt_of_le_of_lt a1 h2
  have hlt2 : (2 : ℝ) ^ (μ - 1) < 2 ^ Mexp M := lt_of_le_of_lt h1 a2
  have e1 : Mexp M - 1 < μ := (pow_lt_pow_iff_right₀ (by norm_num)).1 hlt1
  have e2 : μ - 1 < Mexp M := (pow_lt_pow_iff_right₀ (by norm_num)).1 hlt2
  have := one_le_Mexp M
  omega

end DigitSums.UstarDefs

#print axioms DigitSums.UstarDefs.fper_natCast
#print axioms DigitSums.UstarDefs.fper_periodic
#print axioms DigitSums.UstarDefs.carryConst_iff_fper
#print axioms DigitSums.UstarDefs.carry_eq_of_not_mem
#print axioms DigitSums.UstarDefs.rdig_spec
#print axioms DigitSums.UstarDefs.rdig_eq_of_decomp
#print axioms DigitSums.UstarDefs.rdig_eq_iff_fract
#print axioms DigitSums.UstarDefs.chi_eq
#print axioms DigitSums.UstarDefs.chi_add_int
#print axioms DigitSums.UstarDefs.norm_fmu12
#print axioms DigitSums.UstarDefs.fmu12_periodic
#print axioms DigitSums.UstarDefs.inFnorm_iff
#print axioms DigitSums.UstarDefs.ghat_eq_InF_sum
#print axioms DigitSums.UstarDefs.Mexp_spec
#print axioms DigitSums.UstarDefs.Mexp_unique
