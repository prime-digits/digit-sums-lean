import DigitSums.D5JtopRebalance

/-!
# D5, Theorem `thm:jtop-Utop` (Theorem U*_top), part 1: definitions and the windowed type I bound

Paper: `papers/D5-prime-plus-integer/prime_plus_integer_every_n.tex`, Theorem `thm:jtop-Utop`
(Section `sec:top`). Work package B16; plan in `notes/round4-2026-11-25/lean-ledger/reports/B13.md`
(last section) and `B8.md` §3.

Theorem U*_top asks for (7) of MR15 only on two windows of pairs `(κ, λ)` (T1*, T2*). Every
consumer of (7) in the Lean proof of Theorem U* takes the global hypothesis `InF γ 10 f`, so the
consumers are copied here with a *local* hypothesis: `Fpair γ f κ λ` is (7) at the single pair
`(κ, λ)` (for all real `t`). Copies carry the suffix `_w` ("windowed").

* `Fpair`, `inF_iff_Fpair`, `Fpair_norm`, `gamma_le_half_pair` ((26) of MR15 at any one pair, by
  Parseval).
* `HypT1w` ((T1*) at scale `y`), `HypT2w` ((T2*) at scale `y`).
* Type I: `G1_bound_w`, `SpI_bound_params_w`, `prop1_main_w`, `prop1_w` (Proposition 4.2 of MU26
  with (7) used only at the one pair `(κ, λ) = (min(2μ, ν), μ+ν-κ)`, exponent any `g₀ ≤ γ(λ)`),
  and `typeI_T1_w`: the type I input `(I'_x)` of Lemma 6.1′ (range `M ≤ x^{0.265}`) from (T1*) at
  `y = log₂ x`, with `U = 60 C^{1/2} (y+2)² x 2^{-γ_I(0.47y-2)/2}`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.D5JtopUtop

open Finset Real DigitSums DigitSums.UstarDefs DigitSums.UstarTools ComplexConjugate
open DigitSums.UstarTypeI
open scoped Classical

/-! ## (7) at one pair -/

/-- (7) of MR15 at the single pair `(κ, λ)`, for every real `t`, in the unnormalised form of
`InF`: `|Σ_{u<2^λ} f(u2^κ) e(-ut)| ≤ 2^{λ-γ(λ)}`. -/
def Fpair (γ : ℝ → ℝ) (f : ℕ → ℂ) (κ lam : ℕ) : Prop :=
  ∀ t : ℝ, ‖∑ u ∈ range (2 ^ lam), f (u * 2 ^ κ) * ee (-(u * t))‖ ≤ (2 : ℝ) ^ ((lam : ℝ) - γ lam)

/-- `InF γ c f` is `Fpair` at every pair with `κ ≤ cλ`. -/
theorem inF_iff_Fpair (γ : ℝ → ℝ) (c : ℝ) (f : ℕ → ℂ) :
    InF γ c f ↔ ∀ κ lam : ℕ, (κ : ℝ) ≤ c * lam → Fpair γ f κ lam := Iff.rfl

/-- `Fpair` in normalised form. -/
theorem Fpair_norm {γ : ℝ → ℝ} {f : ℕ → ℂ} {κ lam : ℕ} (hF : Fpair γ f κ lam) (t : ℝ) :
    ‖((2 : ℂ) ^ lam)⁻¹ * ∑ u ∈ range (2 ^ lam), f (u * 2 ^ κ) * ee (-(u * t))‖ ≤
      (2 : ℝ) ^ (-γ lam) := by
  have hp : (0 : ℝ) < 2 ^ lam := by positivity
  rw [norm_two_pow_inv_mul, inv_mul_le_iff₀ hp]
  have := hF t
  rwa [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast] at this

/-- **(26) of MR15 at one pair**: if `f` is unimodular and (7) holds at `(κ, λ)` for all `t`, then
`γ(λ) ≤ λ/2` (Parseval). -/
theorem gamma_le_half_pair {γ : ℝ → ℝ} {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) {κ lam : ℕ}
    (hF : Fpair γ f κ lam) : γ lam ≤ lam / 2 := by
  have hP := parseval_unimodular lam (g := fun u => f (u * 2 ^ κ)) (fun u _ => hf _) 0
  have hbound : ∀ h ∈ range (2 ^ lam),
      ‖ghat lam (fun u => f (u * 2 ^ κ)) ((h : ℝ) + 0)‖ ^ 2 ≤ (2 : ℝ) ^ (-(2 * γ lam)) := by
    intro h _
    rw [ghat_eq_InF_sum lam κ f ((h : ℝ) + 0)]
    calc _ ≤ ((2 : ℝ) ^ (-γ lam)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (Fpair_norm hF _) 2
      _ = (2 : ℝ) ^ (-(2 * γ lam)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((lam : ℝ) - 2 * γ lam) := by
    calc (1 : ℝ) = _ := hP.symm
      _ ≤ ∑ h ∈ range (2 ^ lam), (2 : ℝ) ^ (-(2 * γ lam)) := sum_le_sum hbound
      _ = (2 : ℝ) ^ ((lam : ℝ) - 2 * γ lam) := by
          rw [sum_const, card_range, nsmul_eq_mul, sub_eq_add_neg, Real.rpow_add (by norm_num),
            Real.rpow_natCast]; push_cast; ring
  have h2 : (0 : ℝ) ≤ (lam : ℝ) - 2 * γ lam := by
    by_contra hneg
    push Not at hneg
    have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hneg
    linarith
  linarith

/-! ## The two windows of Theorem U*_top -/

/-- **(T1*)** at scale `y`: (7) with `γ_I` at all integers `κ ≥ 0`, `λ ≥ 1` with `κ ≤ 0.53y + 2`
and `3y/4 < κ + λ ≤ y + 2`. -/
def HypT1star (γ : ℝ → ℝ) (f : ℕ → ℂ) (y : ℝ) : Prop :=
  ∀ κ lam : ℕ, 1 ≤ lam → (κ : ℝ) ≤ 0.53 * y + 2 → 3 / 4 * y < (κ : ℝ) + lam →
    (κ : ℝ) + lam ≤ y + 2 → Fpair γ f κ lam

/-- **(T2*)** at scale `y`: (7) with `γ_II` at all integers `κ, λ ≥ 0` with `κ ≤ 10λ` and
`κ + λ ≤ 17y/30 + 3`. -/
def HypT2star (γ : ℝ → ℝ) (f : ℕ → ℂ) (y : ℝ) : Prop :=
  ∀ κ lam : ℕ, κ ≤ 10 * lam → (κ : ℝ) + lam ≤ 17 / 30 * y + 3 → Fpair γ f κ lam

/-- The window of the type I sums of one block at scale `y'`: `κ ≤ 0.53y' + 2`, `λ ≥ 1`,
`y' < κ + λ ≤ y' + 2` (the hypothesis of the proof's "One block", with `+2` in place of `+1`
for `κ`, which is what the Lean exponent convention `2^{μ-1} ≤ M < 2^μ` gives). -/
def HypT1blk (γ : ℝ → ℝ) (f : ℕ → ℂ) (y : ℝ) : Prop :=
  ∀ κ lam : ℕ, 1 ≤ lam → (κ : ℝ) ≤ 0.53 * y + 2 → y < (κ : ℝ) + lam →
    (κ : ℝ) + lam ≤ y + 2 → Fpair γ f κ lam

/-! ## Type I (Proposition 4.2 of MU26) with (7) at one pair -/

/-- Step S5(c) with (7) only at `(κ, λ)`. -/
theorem G1_bound_w {f : ℕ → ℂ} {γ : ℝ → ℝ} {κ lam : ℕ} (hF : Fpair γ f κ lam) {ρ s : ℕ}
    (t : ℝ) : ‖∑ h ∈ range (2 ^ ρ), Au f κ ρ s h t * Bv f κ lam ρ h t‖ ≤
      (2 : ℝ) ^ (-γ lam) * ∑ h ∈ range (2 ^ ρ), ‖Au f κ ρ s h t‖ := by
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun h _ => ?_))
  rw [norm_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Fpair_norm hF _

/-- `UstarTypeI.SpI_bound_params` with (7) only at `(κ, λ)` (no condition `κ ≤ 10λ`). -/
theorem SpI_bound_params_w {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) {C : ℝ}
    (hC : CarryConst C f) {γ : ℝ → ℝ} {M : ℝ} (hM : 1 ≤ M)
    {κ lam ρ : ℕ} (hF : Fpair γ f κ lam) (hρ : ρ < lam) (hMκ : M ^ 2 ≤ 2 ^ κ)
    (hMs : 2 * M ^ 2 ≤ 2 ^ (κ + lam)) {g0 : ℝ} (hg0 : g0 ≤ γ lam) (θ' : ℝ) :
    SpI f (κ + lam) M θ' ≤ (1 + Real.log M) * ((2 : ℝ) ^ (-g0) * Real.sqrt (3 * A1 * 2 ^ ρ) +
      Real.sqrt (8 * A1 * C * ((2 : ℝ) ^ ρ)⁻¹)) := by
  set s := κ + lam with hs
  set E := (2 : ℝ) ^ (-g0) * Real.sqrt (3 * A1 * 2 ^ ρ) + Real.sqrt (8 * A1 * C * ((2 : ℝ) ^ ρ)⁻¹)
    with hE
  have hA1 : 0 ≤ A1 := by unfold A1; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith
  have hE0 : 0 ≤ E := by positivity
  set Φ : ℝ → ℝ := fun x => (2 : ℝ) ^ (-g0) * ∑ h ∈ range (2 ^ ρ), ‖Au f κ ρ s h (θ' - x * 2 ^ s)‖ +
    ‖G2 f κ ρ s (θ' - x * 2 ^ s)‖ with hΦ
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x => by
    simp only [hΦ]; have := sum_nonneg (fun h (_ : h ∈ range (2 ^ ρ)) =>
      norm_nonneg (Au f κ ρ s h (θ' - x * 2 ^ s))); positivity
  -- pointwise: Step S5 + S5(c)
  have hpt : ∀ x : ℝ, ‖ghat s f (θ' - x * 2 ^ s)‖ ≤ Φ x := by
    intro x
    rw [hs, decomp hf κ ρ lam]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (G1_bound_w hF _).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg (fun _ _ =>
      norm_nonneg _)))
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  -- the bound for one `d`
  have perd : ∀ d ∈ Icc 1 ⌊M⌋₊, ∑ m' ∈ dyad (M / d), (1 / (m' : ℝ)) *
      ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'), Φ ((k' : ℝ) / m') ≤ E := by
    intro d hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.1 hd).1
    have hdM : (d : ℝ) ≤ M := (Nat.le_floor_iff (by linarith)).1 (mem_Icc.1 hd).2
    set X := M / d with hX
    have hX1 : 1 ≤ X := by rw [hX, le_div_iff₀ (by linarith)]; linarith
    have hXM : X ^ 2 ≤ M ^ 2 := by
      have : X ≤ M := by rw [hX, div_le_iff₀ (by linarith)]; nlinarith
      nlinarith
    -- rearrangement
    have hre : ∑ m' ∈ dyad X, (1 / (m' : ℝ)) * ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
        Φ ((k' : ℝ) / m') = (2 : ℝ) ^ (-g0) * ∑ h ∈ range (2 ^ ρ), ∑ m' ∈ dyad X, (1 / (m' : ℝ)) *
          ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
            ‖Au f κ ρ s h (θ' - (k' : ℝ) / m' * 2 ^ s)‖ +
        ∑ m' ∈ dyad X, (1 / (m' : ℝ)) * ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
            ‖G2 f κ ρ s (θ' - (k' : ℝ) / m' * 2 ^ s)‖ := by
      have p1 : ∀ m' : ℕ, (1 / (m' : ℝ)) * ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
          Φ ((k' : ℝ) / m') = (2 : ℝ) ^ (-g0) * ∑ h ∈ range (2 ^ ρ), ((1 / (m' : ℝ)) *
            ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
              ‖Au f κ ρ s h (θ' - (k' : ℝ) / m' * 2 ^ s)‖) +
          (1 / (m' : ℝ)) * ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
            ‖G2 f κ ρ s (θ' - (k' : ℝ) / m' * 2 ^ s)‖ := by
        intro m'
        have hA : ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'), (2 : ℝ) ^ (-g0) *
            ∑ h ∈ range (2 ^ ρ), ‖Au f κ ρ s h (θ' - (k' : ℝ) / m' * 2 ^ s)‖ =
            (2 : ℝ) ^ (-g0) * ∑ h ∈ range (2 ^ ρ), ∑ k' ∈ (range m').filter
              (fun k => Nat.Coprime k m'), ‖Au f κ ρ s h (θ' - (k' : ℝ) / m' * 2 ^ s)‖ := by
          rw [← mul_sum]; exact congrArg _ sum_comm
        simp only [hΦ]
        rw [sum_add_distrib, hA, ← mul_sum]
        ring
      rw [sum_congr rfl (fun m' _ => p1 m'), sum_add_distrib, ← mul_sum]
      congr 1; congr 1
      exact sum_comm
    rw [hre]
    -- the `u`-part
    have hQ1 : ∀ h ∈ range (2 ^ ρ), ∑ m' ∈ dyad X, (1 / (m' : ℝ)) *
        ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
          ‖Au f κ ρ s h (θ' - (k' : ℝ) / m' * 2 ^ s)‖ ≤
        Real.sqrt (3 * A1 * (∑ u ∈ range (2 ^ κ), ‖UstarTypeI.cc f κ ρ u h‖ ^ 2) / 2 ^ κ) := by
      intro h _
      set z : ℕ → ℂ := fun u => UstarTypeI.cc f κ ρ u h * ee (-((u : ℝ) * θ' / 2 ^ s)) with hz
      have hzn : ∀ u, ‖z u‖ = ‖UstarTypeI.cc f κ ρ u h‖ := fun u => by simp [hz, norm_ee]
      have e : ∀ m' k' : ℕ, ‖Au f κ ρ s h (θ' - (k' : ℝ) / m' * 2 ^ s)‖ =
          ((2 : ℝ) ^ κ)⁻¹ * ‖∑ u ∈ range (2 ^ κ), z u * ee ((k' : ℝ) * u / m')‖ := by
        intro m' k'
        rw [Au_eq, norm_two_inv_mul]
        refine congrArg (fun w => ((2 : ℝ) ^ κ)⁻¹ * ‖w‖) (sum_congr rfl (fun u _ => ?_))
        simp only [hz]
        rw [show ((k' : ℝ) / m' * u) = (k' : ℝ) * u / m' by ring]
      simp only [e]
      have e2 : ∑ m' ∈ dyad X, (1 / (m' : ℝ)) * ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
          ((2 : ℝ) ^ κ)⁻¹ * ‖∑ u ∈ range (2 ^ κ), z u * ee ((k' : ℝ) * u / m')‖ =
          ((2 : ℝ) ^ κ)⁻¹ * ∑ m' ∈ dyad X, (1 / (m' : ℝ)) *
            ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
              ‖∑ u ∈ range (2 ^ κ), z u * ee ((k' : ℝ) * u / m')‖ := by
        rw [mul_sum]; refine sum_congr rfl (fun m' _ => ?_)
        rw [← mul_sum]; ring
      rw [e2]
      refine (mul_le_mul_of_nonneg_left (csls hX1 (2 ^ κ) z) (by positivity)).trans ?_
      simp only [hzn]
      have hS : 0 ≤ ∑ u ∈ range (2 ^ κ), ‖UstarTypeI.cc f κ ρ u h‖ ^ 2 := sum_nonneg (fun _ _ => by positivity)
      apply inv_mul_sqrt_le (by positivity) (by
        have : (0 : ℝ) ≤ ((2 ^ κ : ℕ) : ℝ) - 1 + 2 * X ^ 2 := by
          have : (1 : ℝ) ≤ ((2 ^ κ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
          nlinarith
        positivity)
      have hΔ : ((2 ^ κ : ℕ) : ℝ) - 1 + 2 * X ^ 2 ≤ 3 * 2 ^ κ := by push_cast; linarith
      have h2k : (0 : ℝ) < 2 ^ κ := by positivity
      rw [div_mul_eq_mul_div, mul_div_assoc, show ((2 : ℝ) ^ κ) ^ 2 / 2 ^ κ = 2 ^ κ by
        field_simp]
      calc A1 * ((((2 ^ κ : ℕ) : ℝ) - 1 + 2 * X ^ 2) * ∑ u ∈ range (2 ^ κ), ‖UstarTypeI.cc f κ ρ u h‖ ^ 2)
          ≤ A1 * ((3 * 2 ^ κ) * ∑ u ∈ range (2 ^ κ), ‖UstarTypeI.cc f κ ρ u h‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΔ hS) hA1
        _ = _ := by ring
    -- the `w`-part
    have hQ2 : ∑ m' ∈ dyad X, (1 / (m' : ℝ)) * ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
        ‖G2 f κ ρ s (θ' - (k' : ℝ) / m' * 2 ^ s)‖ ≤ Real.sqrt (8 * A1 * C * ((2 : ℝ) ^ ρ)⁻¹) := by
      set z : ℕ → ℂ := fun ℓ => cp f κ ρ ℓ * ee (-((ℓ : ℝ) * θ' / 2 ^ s)) with hz
      have hzn : ∀ u, ‖z u‖ = ‖cp f κ ρ u‖ := fun u => by simp [hz, norm_ee]
      have e : ∀ m' k' : ℕ, ‖G2 f κ ρ s (θ' - (k' : ℝ) / m' * 2 ^ s)‖ =
          ((2 : ℝ) ^ s)⁻¹ * ‖∑ u ∈ range (2 ^ s), z u * ee ((k' : ℝ) * u / m')‖ := by
        intro m' k'
        rw [G2_eq, norm_two_inv_mul]
        refine congrArg (fun w => ((2 : ℝ) ^ s)⁻¹ * ‖w‖) (sum_congr rfl (fun u _ => ?_))
        simp only [hz]
        rw [show ((k' : ℝ) / m' * u) = (k' : ℝ) * u / m' by ring]
      simp only [e]
      have e2 : ∑ m' ∈ dyad X, (1 / (m' : ℝ)) * ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
          ((2 : ℝ) ^ s)⁻¹ * ‖∑ u ∈ range (2 ^ s), z u * ee ((k' : ℝ) * u / m')‖ =
          ((2 : ℝ) ^ s)⁻¹ * ∑ m' ∈ dyad X, (1 / (m' : ℝ)) *
            ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
              ‖∑ u ∈ range (2 ^ s), z u * ee ((k' : ℝ) * u / m')‖ := by
        rw [mul_sum]; refine sum_congr rfl (fun m' _ => ?_)
        rw [← mul_sum]; ring
      rw [e2]
      refine (mul_le_mul_of_nonneg_left (csls hX1 (2 ^ s) z) (by positivity)).trans ?_
      simp only [hzn]
      have hS : 0 ≤ ∑ u ∈ range (2 ^ s), ‖cp f κ ρ u‖ ^ 2 := sum_nonneg (fun _ _ => by positivity)
      have hS4 := cp_sq_sum hf hC hρ (κ := κ)
      have h1s : (1 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      apply inv_mul_sqrt_le (by positivity) (by
        have : (0 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) - 1 + 2 * X ^ 2 := by nlinarith
        positivity)
      have hΔ : ((2 ^ s : ℕ) : ℝ) - 1 + 2 * X ^ 2 ≤ 2 * 2 ^ s := by push_cast; linarith
      have hsplit : (2 : ℝ) ^ s = 2 ^ (s - ρ) * 2 ^ ρ := by
        rw [← pow_add]; congr 1; omega
      have hρpos : (0 : ℝ) < 2 ^ ρ := by positivity
      have hsr : (0 : ℝ) ≤ 2 ^ (s - ρ) := by positivity
      calc A1 * ((((2 ^ s : ℕ) : ℝ) - 1 + 2 * X ^ 2) * ∑ u ∈ range (2 ^ s), ‖cp f κ ρ u‖ ^ 2)
          ≤ A1 * ((2 * 2 ^ s) * (4 * (C * 2 ^ (s - ρ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hΔ hS4 hS (by positivity)) hA1
        _ = 8 * A1 * C * ((2 : ℝ) ^ ρ)⁻¹ * ((2 : ℝ) ^ s) ^ 2 := by
            rw [sq, hsplit]; field_simp; ring
    -- combine
    have hsumh : ∑ h ∈ range (2 ^ ρ), ∑ u ∈ range (2 ^ κ), ‖UstarTypeI.cc f κ ρ u h‖ ^ 2 = 2 ^ κ := by
      rw [sum_comm, sum_congr rfl (fun u _ => cc_parseval hf κ ρ u)]; simp
    have hcol : ∑ h ∈ range (2 ^ ρ), Real.sqrt (3 * A1 * (∑ u ∈ range (2 ^ κ), ‖UstarTypeI.cc f κ ρ u h‖ ^ 2) /
        2 ^ κ) ≤ Real.sqrt (3 * A1 * 2 ^ ρ) := by
      refine (sum_sqrt_le _ _ (fun h _ => by positivity)).trans (Real.sqrt_le_sqrt ?_)
      have e3 : ∑ h ∈ range (2 ^ ρ), 3 * A1 * (∑ u ∈ range (2 ^ κ), ‖UstarTypeI.cc f κ ρ u h‖ ^ 2) / 2 ^ κ =
          3 * A1 := by
        rw [← sum_div, ← mul_sum, hsumh]; field_simp
      rw [e3, card_range]; push_cast; apply le_of_eq; ring
    have := (sum_le_sum hQ1).trans hcol
    calc _ ≤ (2 : ℝ) ^ (-g0) * Real.sqrt (3 * A1 * 2 ^ ρ) + Real.sqrt (8 * A1 * C * ((2 : ℝ) ^ ρ)⁻¹) :=
          add_le_add (mul_le_mul_of_nonneg_left this (by positivity)) hQ2
      _ = E := rfl
  -- assemble
  calc SpI f s M θ' ≤ ∑ m ∈ dyad M, (1 / (m : ℝ)) * ∑ k ∈ range m, Φ ((k : ℝ) / m) := by
        unfold SpI
        exact sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left
          (sum_le_sum (fun k _ => hpt _)) (by positivity))
    _ ≤ _ := gcd_split hM Φ hΦ0
    _ ≤ ∑ d ∈ Icc 1 ⌊M⌋₊, (1 / (d : ℝ)) * E :=
        sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left (perd d hd) (by positivity))
    _ = (∑ d ∈ Icc 1 ⌊M⌋₊, 1 / (d : ℝ)) * E := by rw [sum_mul]
    _ ≤ (1 + Real.log M) * E := mul_le_mul_of_nonneg_right (E2_harmonic hM) hE0

/-! ## Step S10: constants and assembly -/

/-- Proposition 1* main branch (`γ* ≥ 1`) with (7) at one pair; copy of `UstarTypeI.prop1_main`. -/
theorem prop1_main_w {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hC : CarryConst C f) {M N : ℝ} (hM : 1 ≤ M)
    (hMN : M ≤ N) (hM2 : M ^ 2 ≤ N)
    (hF : Fpair γ f (min (2 * Mexp M) (Mexp N)) (Mexp M + Mexp N - min (2 * Mexp M) (Mexp N)))
    {g0 : ℝ} (hg0 : g0 ≤ γ ((Mexp M + Mexp N - min (2 * Mexp M) (Mexp N) : ℕ) : ℝ)) (I : ℕ → Set ℝ) (hIc : ∀ m ∈ dyad M, (I m).OrdConnected)
    (hI : ∀ m ∈ dyad M, I m ⊆ Set.Icc 0 (M * N))
    (hg : 1 ≤ g0) (θ : ℝ) :
    SI f M N I θ ≤ KIlean * Real.sqrt C * ((Mexp M + Mexp N : ℕ) : ℝ) ^ 2 *
      (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - g0 / 2) := by
  obtain ⟨hμ, hμν, hs2, hMNs, hMν⟩ := S0 hM hMN hM2
  obtain ⟨-, hMμ⟩ := Mexp_spec hM
  set μ := Mexp M with hμdef
  set ν := Mexp N with hνdef
  set s := μ + ν with hsdef
  set gs := g0 with hgs
  set κ := min (2 * μ) ν with hκ
  set lam := s - κ with hlam
  set ρ := ⌊gs⌋₊ with hρdef
  have hκν : κ ≤ ν := min_le_right _ _
  have hsκ : κ + lam = s := by omega
  have h3κ : 3 * κ ≤ 2 * s := by
    rcases le_total (2 * μ) ν with h | h
    · rw [hκ, min_eq_left h]; omega
    · rw [hκ, min_eq_right h]; omega
  have hκ10 : κ ≤ 10 * lam := by omega
  have hMκ : M ^ 2 ≤ 2 ^ κ := by
    rcases le_total (2 * μ) ν with h | h
    · rw [hκ, min_eq_left h, pow_mul']
      have : M ^ 2 < (2 ^ μ) ^ 2 := by
        apply pow_lt_pow_left₀ hMμ (by linarith) (by norm_num)
      exact this.le
    · rw [hκ, min_eq_right h]; exact hMν.le
  have hMs : 2 * M ^ 2 ≤ 2 ^ (κ + lam) := by
    rw [hsκ]
    calc 2 * M ^ 2 ≤ 2 * 2 ^ ν := by linarith
      _ = 2 ^ (ν + 1) := by ring
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
  have hglam : gs ≤ γ lam := hg0
  have hρ1 : (ρ : ℝ) ≤ gs := Nat.floor_le (by linarith)
  have hρ2 : gs < ρ + 1 := Nat.lt_floor_add_one gs
  have hhalf := gamma_le_half_pair hf hF
  have hlam1 : 1 ≤ lam := by omega
  have hρlam : ρ < lam := by
    have : (ρ : ℝ) < lam := by
      have : (1 : ℝ) ≤ lam := by exact_mod_cast hlam1
      linarith
    exact_mod_cast this
  -- the bound on `S'_I`
  have hSp : ∀ θ', SpI f s M θ' ≤ (1 + Real.log M) * ((2 : ℝ) ^ (-gs) *
      Real.sqrt (3 * A1 * 2 ^ ρ) + Real.sqrt (8 * A1 * C * ((2 : ℝ) ^ ρ)⁻¹)) := by
    intro θ'
    have := SpI_bound_params_w hf hC hM hF hρlam hMκ hMs hglam θ'
    rwa [hsκ] at this
  set Y := (2 : ℝ) ^ (-gs / 2) with hY
  have hY0 : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hlogM : 1 + Real.log M ≤ s := by
    have h1 : Real.log M ≤ μ * Real.log 2 := by
      rw [← Real.log_pow]; exact Real.log_le_log (by linarith) hMμ.le
    have hl := Real.log_two_lt_d9
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
    have hνR : (1 : ℝ) ≤ ν := by exact_mod_cast (le_trans hμ hμν)
    have : (s : ℝ) = μ + ν := by rw [hsdef]; push_cast; ring
    rw [this]; nlinarith
  have hE := E_le A1_nonneg (by linarith : (0 : ℝ) ≤ C) hρ1 hρ2
  rw [← hY] at hE
  set B := (s : ℝ) * (Real.sqrt A1 * (Real.sqrt 3 + 4 * Real.sqrt C) * Y) with hB
  have hB0 : 0 ≤ B := by positivity
  have hSpB : ∀ θ', SpI f s M θ' ≤ B := by
    intro θ'
    refine (hSp θ').trans ?_
    have h0 : 0 ≤ (2 : ℝ) ^ (-gs) * Real.sqrt (3 * A1 * 2 ^ ρ) +
        Real.sqrt (8 * A1 * C * ((2 : ℝ) ^ ρ)⁻¹) := by positivity
    exact mul_le_mul hlogM hE h0 (by positivity)
  have hS2 := S2_expand f hM hMNs I hIc hI θ
  have hE3 := E3_two_pow hs2
  have hsum : ∑ h ∈ range (2 ^ s), minSin ((2 : ℝ) ^ s) ((h : ℝ) / 2 ^ s) *
      SpI f s M ((h : ℝ) - θ * 2 ^ s) ≤ B * (2 * s * 2 ^ s) := by
    calc _ ≤ ∑ h ∈ range (2 ^ s), minSin ((2 : ℝ) ^ s) ((h : ℝ) / 2 ^ s) * B :=
          sum_le_sum (fun h _ => mul_le_mul_of_nonneg_left (hSpB _)
            (minSin_nonneg (by positivity) _))
      _ = B * ∑ h ∈ range (2 ^ s), minSin ((2 : ℝ) ^ s) ((h : ℝ) / 2 ^ s) := by
          rw [mul_comm, sum_mul]
      _ ≤ B * (2 * s * 2 ^ s) := mul_le_mul_of_nonneg_left hE3 hB0
  have hpow : (2 : ℝ) ^ ((s : ℝ) - gs / 2) = 2 ^ s * Y := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast, hY, neg_div]
  rw [hpow]
  have hsC : Real.sqrt 3 ≤ Real.sqrt 3 * Real.sqrt C := by
    have : 1 ≤ Real.sqrt C := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hC1
    nlinarith [Real.sqrt_nonneg 3]
  calc SI f M N I θ ≤ B * (2 * s * 2 ^ s) := hS2.trans hsum
    _ = 2 * Real.sqrt A1 * (Real.sqrt 3 + 4 * Real.sqrt C) * s ^ 2 * (2 ^ s * Y) := by
        rw [hB]; ring
    _ ≤ 2 * Real.sqrt A1 * ((Real.sqrt 3 + 4) * Real.sqrt C) * s ^ 2 * (2 ^ s * Y) := by
        gcongr; nlinarith
    _ = KIlean * Real.sqrt C * (s : ℝ) ^ 2 * (2 ^ s * Y) := by
        rw [show KIlean = 2 * Real.sqrt A1 * (Real.sqrt 3 + 4) from rfl]; ring

/-- **Proposition 4.2 of MU26 (Proposition 1*) with (7) at one pair** (D5, proof of
Theorem `thm:jtop-Utop`, "Type I"): for `C ≥ 1`, unimodular `f` with the carry property, real
`1 ≤ M ≤ N`, `M² ≤ N`, `μ = Mexp M`, `ν = Mexp N`, `κ = min(2μ, ν)`, `λ = μ + ν - κ`, if (7)
holds at `(κ, λ)` and `g₀ ≤ γ(λ)` (any real `g₀`), then for all intervals `I_m ⊆ [0, MN]`:
`S_I(ϑ) ≤ 15 C^{1/2} (μ+ν)² 2^{μ+ν - g₀/2}`. No monotonicity of `γ` is needed. -/
theorem prop1_w {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hC : CarryConst C f) {M N : ℝ} (hM : 1 ≤ M)
    (hMN : M ≤ N) (hM2 : M ^ 2 ≤ N)
    (hF : Fpair γ f (min (2 * Mexp M) (Mexp N)) (Mexp M + Mexp N - min (2 * Mexp M) (Mexp N)))
    {g0 : ℝ} (hg0 : g0 ≤ γ ((Mexp M + Mexp N - min (2 * Mexp M) (Mexp N) : ℕ) : ℝ))
    (I : ℕ → Set ℝ) (hIc : ∀ m ∈ dyad M, (I m).OrdConnected)
    (hI : ∀ m ∈ dyad M, I m ⊆ Set.Icc 0 (M * N)) (θ : ℝ) :
    SI f M N I θ ≤ 15 * Real.sqrt C * ((Mexp M + Mexp N : ℕ) : ℝ) ^ 2 *
      (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - g0 / 2) := by
  set s := Mexp M + Mexp N with hsdef
  have hsC : 1 ≤ Real.sqrt C := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hC1
  have hP : 0 < (2 : ℝ) ^ ((s : ℝ) - g0 / 2) := Real.rpow_pos_of_pos (by norm_num) _
  by_cases hg : 1 ≤ g0
  · refine (prop1_main_w hC1 hf hC hM hMN hM2 hF hg0 I hIc hI hg θ).trans ?_
    have := KIlean_le
    gcongr
    linarith
  · push Not at hg
    obtain ⟨-, -, hs2, hMNs, -⟩ := S0 hM hMN hM2
    have hS1 := S1_trivial hf hM (hM.trans hMN) I hI θ
    have hs2R : (2 : ℝ) ≤ s := by exact_mod_cast hs2
    have hexp : (2 : ℝ) ^ s / 2 ≤ (2 : ℝ) ^ ((s : ℝ) - g0 / 2) := by
      calc (2 : ℝ) ^ s / 2 = (2 : ℝ) ^ ((s : ℝ) - 1) := by
            rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2s : (0 : ℝ) < 2 ^ s := by positivity
    calc SI f M N I θ ≤ 9 / 2 * (M * N) := hS1
      _ ≤ 9 / 2 * 2 ^ s := by linarith
      _ ≤ 15 * 1 * 2 ^ 2 * ((2 : ℝ) ^ s / 2) := by linarith
      _ ≤ 15 * Real.sqrt C * (s : ℝ) ^ 2 * (2 : ℝ) ^ ((s : ℝ) - g0 / 2) := by
          gcongr

/-- `x^{a} = 2^{a log₂ x}` for `x > 0`. -/
theorem rpow_eq_two_rpow {x : ℝ} (hx0 : 0 < x) (a : ℝ) :
    x ^ a = (2 : ℝ) ^ (a * Real.logb 2 x) := by
  conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hx0]
  rw [← Real.rpow_mul (by norm_num), mul_comm]

/-- **The type I input of Lemma 6.1′ from (7) on the type I window** (D5, proof of
Theorem `thm:jtop-Utop`, "One block", type I). For `x ≥ 2^{10}`, `y = log₂ x`,
`g(n) = f(n) e(ϑn)` and (7) with `γ_I` on the window `HypT1blk γ_I f y`, `(I'_x)` holds (range
`1 ≤ M ≤ x^{0.265}`) with `U = 60 C^{1/2} (y+2)² x 2^{-γ_I(0.47y-2)/2}`. Only the pair
`(κ, λ) = (min(2μ, ν), μ+ν-κ)` is used for each `M`; it has `κ ≤ 0.53y+2` and
`y < κ+λ ≤ y+2`, and `λ > 0.47y - 2`. (The paper's `λ_min > 0.47y' - 1` comes from
`κ_d ≤ ⌈log₂ M²⌉`; the Lean exponent convention gives `κ ≤ 2μ ≤ 0.53y + 2`.) -/
theorem typeI_T1_w {C : ℝ} (hC : 1 ≤ C) {γ : ℝ → ℝ} (hγ : Monotone γ)
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (hc : CarryConst C f) (ϑ : ℝ) {x : ℝ}
    (hx : (2 : ℝ) ^ (10 : ℕ) ≤ x) (hT : HypT1blk γ f (Real.logb 2 x)) :
    D5JtopRebalance.HypT1r (fun k => f k * ee (ϑ * k)) x
      (60 * Real.sqrt C * (Real.logb 2 x + 2) ^ 2 * x *
        (2 : ℝ) ^ (-(γ (0.47 * Real.logb 2 x - 2) / 2))) := by
  intro M hM1 hMx t ht
  have hx1 : 1 ≤ x := le_trans (one_le_pow₀ (by norm_num)) hx
  have hx0 : 0 < x := by linarith
  have hL2 : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx1
  set N := x / M with hN
  have hM0 : 0 < M := by linarith
  have hMN : M * N = x := by rw [hN]; field_simp
  have hM3 : M ^ 3 ≤ x := by
    have h := pow_le_pow_left₀ hM0.le hMx 3
    rw [← Real.rpow_natCast (x ^ (0.265 : ℝ)), ← Real.rpow_mul hx0.le] at h
    refine h.trans ?_
    calc x ^ ((0.265 : ℝ) * ((3 : ℕ) : ℝ)) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hM2 : M ^ 2 ≤ N := by rw [hN, le_div_iff₀ hM0]; nlinarith
  have hMN' : M ≤ N := by nlinarith
  obtain ⟨hs1, hs2⟩ := UstarBlock.munu_bounds hM1 (le_trans hM1 hMN') hMN
  -- the one pair
  set μ := Mexp M with hμdef
  set ν := Mexp N with hνdef
  set κ := min (2 * μ) ν with hκdef
  set lam := μ + ν - κ with hlamdef
  have hμ1 : 1 ≤ μ := one_le_Mexp M
  obtain ⟨hμlo, -⟩ := Mexp_spec hM1
  have hμy : (μ : ℝ) - 1 ≤ 0.265 * Real.logb 2 x := by
    have h1 : (2 : ℝ) ^ (((μ - 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (0.265 * Real.logb 2 x) := by
      rw [Real.rpow_natCast, ← rpow_eq_two_rpow hx0]; exact hμlo.trans hMx
    have h2 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h1
    rw [Nat.cast_sub hμ1] at h2; push_cast at h2; linarith
  have hκle : (κ : ℝ) ≤ 2 * μ := by
    have : κ ≤ 2 * μ := min_le_left _ _
    exact_mod_cast this
  have hκν : κ ≤ ν := min_le_right _ _
  have hlamR : (lam : ℝ) = (μ : ℝ) + ν - κ := by
    rw [hlamdef, Nat.cast_sub (by omega)]; push_cast; ring
  have hs : ((μ + ν : ℕ) : ℝ) = (μ : ℝ) + ν := by push_cast; ring
  have hlam1 : 1 ≤ lam := by omega
  have hFp : Fpair γ f κ lam := hT κ lam hlam1 (by linarith) (by rw [hlamR]; linarith)
    (by rw [hlamR]; linarith)
  have hg0 : γ (0.47 * Real.logb 2 x - 2) ≤ γ (lam : ℝ) := hγ (by rw [hlamR]; linarith)
  -- intervals
  set I : ℕ → Set ℝ := fun m => Set.Ioc (max 0 (m * t m)) x with hIdef
  have hIc : ∀ m ∈ dyad M, (I m).OrdConnected := fun m _ => Set.ordConnected_Ioc
  have hIs : ∀ m ∈ dyad M, I m ⊆ Set.Icc 0 (M * N) := fun m _ z hz => by
    rw [hMN]; exact ⟨le_trans (le_max_left _ _) hz.1.le, hz.2⟩
  have hP := prop1_w hC hf hc hM1 hMN' hM2 hFp hg0 I hIc hIs ϑ
  have heq : ∑ m ∈ dyad M, ‖∑ n ∈ Ioc ⌊t m⌋₊ ⌊x / m⌋₊, (fun k => f k * ee (ϑ * k)) (m * n)‖ =
      SI f M N I ϑ := by
    unfold UstarTypeI.SI UstarTypeI.Tm
    refine sum_congr rfl (fun m hm => ?_)
    have hm1 := one_le_of_mem_dyad hM0.le hm
    have ht0 : 0 ≤ t m := le_trans (by positivity) (ht m hm).1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    congr 1
    refine sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [mem_filter, mem_range, mem_Ioc, hIdef, Set.mem_Ioc]
    rw [hMN, max_eq_right (by positivity), Nat.floor_lt ht0]
    push_cast
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : (n : ℝ) ≤ x / m := (Nat.le_floor_iff (by positivity)).1 h2
      have h4 : (m : ℝ) * n ≤ x := by rw [le_div_iff₀ hm0] at h3; linarith
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), mul_lt_mul_of_pos_left h1 hm0, h4⟩
      calc (n : ℝ) ≤ m * n := le_mul_of_one_le_left (by positivity) hm1'
        _ ≤ x := h4
    · rintro ⟨-, h1, h2⟩
      refine ⟨lt_of_mul_lt_mul_left h1 hm0.le, Nat.le_floor ?_⟩
      rw [le_div_iff₀ hm0, mul_comm]; exact h2
  rw [heq]
  refine hP.trans ?_
  set s : ℝ := ((Mexp M + Mexp N : ℕ) : ℝ) with hsdef
  have hs0 : 0 ≤ s := by positivity
  have h2s : (2 : ℝ) ^ s ≤ 4 * x := by
    calc (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (Real.logb 2 x + 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hs2
      _ = 4 * x := by
          rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx0]
          norm_num; ring
  have hsq : s ^ 2 ≤ (Real.logb 2 x + 2) ^ 2 := pow_le_pow_left₀ hs0 hs2 2
  rw [sub_eq_add_neg, Real.rpow_add (by norm_num), ← neg_div]
  have hA : 0 < (2 : ℝ) ^ (-γ (lam : ℝ) / 2) := by positivity
  calc 15 * Real.sqrt C * s ^ 2 * ((2 : ℝ) ^ s *
        (2 : ℝ) ^ (-γ (0.47 * Real.logb 2 x - 2) / 2))
      ≤ 15 * Real.sqrt C * (Real.logb 2 x + 2) ^ 2 *
          ((4 * x) * (2 : ℝ) ^ (-γ (0.47 * Real.logb 2 x - 2) / 2)) := by gcongr
    _ = _ := by rw [neg_div]; ring

end DigitSums.D5JtopUtop

#print axioms DigitSums.D5JtopUtop.Fpair_norm
#print axioms DigitSums.D5JtopUtop.gamma_le_half_pair
#print axioms DigitSums.D5JtopUtop.G1_bound_w
#print axioms DigitSums.D5JtopUtop.SpI_bound_params_w
#print axioms DigitSums.D5JtopUtop.prop1_main_w
#print axioms DigitSums.D5JtopUtop.prop1_w
#print axioms DigitSums.D5JtopUtop.typeI_T1_w
