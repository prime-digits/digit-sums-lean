import DigitSums.H4P.HL2b_Holder
import DigitSums.H4P.HL2b_SingularMoments
import DigitSums.H4P.HL.C2.Headline

/-!
# `H4P.HL.C3.R1_ReduceToL2` — tree node R1 = R1a + R1b + assembly ("it suffices to prove `s = 2`")

Paper: `notes/duet/out/lean-h4c/final-papers/v7.1/H4-final-v7.1.tex`, Section 3, opening
paragraph (l.291 of the file; the brief's l.283–290):

> We first reduce `eq:HL-moment` to `L²(h)`: by Hölder's inequality,
> `‖g‖_{L^s}^s ≤ ‖g‖_{L^2} ‖g‖_{L^{2s-2}}^{s-1}` for `s > 1` (Cauchy–Schwarz), and
> `‖g‖_{L^s} ≤ ‖g‖_{L^2}` for `1 ≤ s ≤ 2` (power-mean inequality …). By the Selberg upper sieve at
> level `z = X^{1/(10(d+1))}`, `X^{-1} T_d(X;h) ≪_d 𝔖_d(h)` pointwise for all `2 ≤ h ≤ X^{1/d}`,
> and standard divisor-expansion moments give `H^{-1} ∑_{2≤h≤H} 𝔖_d(h)^m ≪_{d,m} 1` for every
> fixed `m ≥ 1` (while `h = 1` contributes `O(H^{-1}) = o(1)`). Thus it suffices to prove
> `eq:HL-moment` for `s = 2`.

Reused (Duet A, compiled here): `H4P.HL2b.holder_step_sqrt`, `H4P.HL2b.avgPow_le_two` (R1a),
`H4P.HL2b.Sd_moment_bound`, `H4P.HL2b.Sd_nonneg` (R1b).

Main results:
* `hlUniform_of_two` : for `η > 0` and the Selberg upper-sieve input,
  `HLUniform d η 2 → HLUniform d η s` for every `s ≥ 1` (the paper's "it suffices").
* `reduction_of_L2` : the same at the level of `Stmt.Reduction`.
* Referee finding (formalized): `v71_sieve_false` — the pointwise bound `X^{-1}T_d ≪ 𝔖_d(h)` as
  printed fails (`d = 2`, `h = 3`, `X = 65/2`: `𝔖_2(3) = 0` but `T_2(X;3) ≥ Λ(64)Λ(67)Λ(73) > 0`).
  The input is therefore stated with the additive error `X^{-1/3}` that the sieve really gives.
-/

open Filter Finset Real
open H4P.SpecHL

namespace H4P.HL.C3

namespace Inputs

/-- **Selberg upper sieve, as printed in v7.1 (l.291; also used at l.505, l.534, l.889).**
"By the Selberg upper sieve at level `z = X^{1/(10(d+1))}`, `X^{-1} T_d(X;h) ≪_d 𝔖_d(h)` pointwise
for all `2 ≤ h ≤ X^{1/d}`." **Citation missing in v7.1**; a suitable source is to be confirmed
(e.g. Halberstam–Richert, *Sieve Methods*, Thm 5.7 / Ch. 5 for the upper bound for prime
`k`-tuples of linear forms). NOTE: as printed this is FALSE (see `v71_sieve_false`): when
`𝔖_d(h) = 0` the left side can still be positive, through prime powers. It is kept here only as a
record; the theorems below use `SelbergUpperSieve`. -/
def SelbergUpperSieve_v71 (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 2 ≤ h → (h : ℝ) ≤ X ^ (1 / (d : ℝ)) →
    T d X h / X ≤ C * Sd d h

/-- **Selberg upper sieve, corrected form (the reading R1 uses).** There is `C = C(d)` such that
for all large `X` and all `2 ≤ h ≤ X^{1/d}`,
`X^{-1} T_d(X;h) ≤ C (𝔖_d(h) + X^{-1/3})`.

Citation: **missing in v7.1** (l.291 names "the Selberg upper sieve at level
`z = X^{1/(10(d+1))}`" without a source); suggested: Halberstam–Richert, *Sieve Methods* (1974),
Theorem 5.7 (upper bound sieve for prime values of `d+1` linear forms `x + h^j`, uniform in the
shifts `h^j ≤ X`), to be confirmed by the authors. Derivation from it: the `x` with every
`x + h^j` prime contribute `≤ (log 3X)^{d+1} · #{…} ≪_d 𝔖_d(h) X` (Selberg's bound
`#{…} ≪_d X ∏_{p<z}(1 - ν_p(h)/p) ≪_d 𝔖_d(h) X / (log X)^{d+1}`); the `x` with some `x + h^j`
a proper prime power `p^k`, `k ≥ 2` (this includes every `x` counted when `𝔖_d(h) = 0`, where some
`x + h^j` is a multiple of a prime `p ≤ d + 1`) number `≪_d X^{1/2} log X` and contribute
`≪_d X^{1/2} (log X)^{d+2} ≪ X^{2/3}`. The level `z` plays no role in the statement. -/
def SelbergUpperSieve (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 2 ≤ h → (h : ℝ) ≤ X ^ (1 / (d : ℝ)) →
    T d X h / X ≤ C * (Sd d h + X ^ (-(1 / 3 : ℝ)))

end Inputs

/-- The printed form implies the corrected form. -/
theorem sieve_of_v71 (d : ℕ) (h : Inputs.SelbergUpperSieve_v71 d) :
    Inputs.SelbergUpperSieve d := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, ?_⟩
  filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with X hX hX0 k hk1 hk2
  have hS := H4P.HL2b.Sd_nonneg d k
  have hr : 0 ≤ X ^ (-(1 / 3 : ℝ)) := rpow_nonneg hX0.le _
  calc T d X k / X ≤ C * Sd d k := hX k hk1 hk2
    _ ≤ max C 0 * Sd d k := mul_le_mul_of_nonneg_right (le_max_left _ _) hS
    _ ≤ max C 0 * (Sd d k + X ^ (-(1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)

/-! ### Elementary facts on `T` -/

theorem T_nonneg (d : ℕ) (X : ℝ) (h : ℕ) : 0 ≤ T d X h :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem card_win_le (X : ℝ) (hX : 1 ≤ X) : ((win X).card : ℝ) ≤ 2 * X := by
  unfold win
  rw [Nat.card_Ioc]
  have h1 : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_mono (by linarith)
  rw [Nat.cast_sub h1]
  have := Nat.floor_le (show 0 ≤ 2 * X by linarith)
  have := Nat.lt_floor_add_one X
  linarith

/-- Trivial bound at `h = 1`: `T_d(X;1) ≤ 2X (log 3X)^{d+1}`. -/
theorem T_one_le (d : ℕ) (X : ℝ) (hX : 1 ≤ X) :
    T d X 1 ≤ 2 * X * Real.log (3 * X) ^ (d + 1) := by
  unfold T
  have hL : 0 ≤ Real.log (3 * X) := Real.log_nonneg (by linarith)
  have hterm : ∀ x ∈ win X,
      ∏ j ∈ range (d + 1), vM (x + shift 1 j) ≤ Real.log (3 * X) ^ (d + 1) := by
    intro x hx
    have hx2 : (x : ℝ) ≤ 2 * X := by
      unfold win at hx
      rw [mem_Ioc] at hx
      exact (Nat.cast_le.mpr hx.2).trans (Nat.floor_le (by linarith))
    calc ∏ j ∈ range (d + 1), vM (x + shift 1 j)
        ≤ ∏ _j ∈ range (d + 1), Real.log (3 * X) := by
          apply Finset.prod_le_prod₀ (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
          intro j _
          have hs : shift 1 j ≤ 1 := by unfold shift; split_ifs <;> simp
          have hs' : (shift 1 j : ℝ) ≤ 1 := by exact_mod_cast hs
          have hn : ((x + shift 1 j : ℕ) : ℝ) ≤ 3 * X := by push_cast; linarith
          try unfold vM
          refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
          rcases Nat.eq_zero_or_pos (x + shift 1 j) with h0 | hpos
          · rw [h0]; simpa using hL
          · exact Real.log_le_log (by exact_mod_cast hpos) hn
      _ = Real.log (3 * X) ^ (d + 1) := by rw [prod_const, card_range]
  calc ∑ x ∈ win X, ∏ j ∈ range (d + 1), vM (x + shift 1 j)
      ≤ ∑ _x ∈ win X, Real.log (3 * X) ^ (d + 1) := sum_le_sum hterm
    _ = (win X).card * Real.log (3 * X) ^ (d + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * X * Real.log (3 * X) ^ (d + 1) :=
        mul_le_mul_of_nonneg_right (card_win_le X hX) (pow_nonneg hL _)

/-- For `η, t > 0`: eventually `(2 (log 3X)^{d+1} + c)^t ≤ X^η`. -/
theorem eventually_log_pow_le (d : ℕ) (η t c : ℝ) (hη : 0 < η) (ht : 0 < t) (hc : 0 ≤ c) :
    ∀ᶠ X : ℝ in atTop, (2 * Real.log (3 * X) ^ (d + 1) + c) ^ t ≤ X ^ η := by
  have hu : 0 < η / t := div_pos hη ht
  have hb := (isLittleO_log_rpow_rpow_atTop ((d : ℝ) + 1) hu).bound
    (show (0 : ℝ) < 1 / (4 * 2 ^ (d + 1)) by positivity)
  have hinf : Tendsto (fun X : ℝ => X ^ (η / t)) atTop atTop := tendsto_rpow_atTop hu
  filter_upwards [hb, hinf.eventually_ge_atTop (2 * c), eventually_ge_atTop (3 : ℝ)]
    with X hX hXc hX3
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hl3' : 0 ≤ Real.log (3 * X) := Real.log_nonneg (by linarith)
  have hl3 : Real.log (3 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 3 ≤ Real.log X := Real.log_le_log (by norm_num) hX3
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hlogX _),
    abs_of_nonneg (rpow_nonneg (by linarith) _),
    show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast] at hX
  have hpow : Real.log (3 * X) ^ (d + 1) ≤ 2 ^ (d + 1) * Real.log X ^ (d + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hl3' hl3 _
  have hY : 2 * Real.log (3 * X) ^ (d + 1) + c ≤ X ^ (η / t) := by
    have h1 : (2 : ℝ) ^ (d + 1) * Real.log X ^ (d + 1)
        ≤ 2 ^ (d + 1) * (1 / (4 * 2 ^ (d + 1)) * X ^ (η / t)) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    have h2 : (2 : ℝ) ^ (d + 1) * (1 / (4 * 2 ^ (d + 1)) * X ^ (η / t)) = X ^ (η / t) / 4 := by
      field_simp
    linarith
  have hY0 : 0 ≤ 2 * Real.log (3 * X) ^ (d + 1) + c := by
    have := pow_nonneg hl3' (d + 1); linarith
  calc (2 * Real.log (3 * X) ^ (d + 1) + c) ^ t ≤ (X ^ (η / t)) ^ t :=
        rpow_le_rpow hY0 hY ht.le
    _ = X ^ η := by
        rw [← rpow_mul (by linarith)]; congr 1; field_simp

theorem abs_sub_le_add_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |a - b| ≤ a + b := by
  rw [abs_le]; constructor <;> linarith

/-- `(x + 1)^m ≤ 2^m (x^m + 1)` for `x ≥ 0`. -/
theorem add_one_pow_le (x : ℝ) (hx : 0 ≤ x) (m : ℕ) : (x + 1) ^ m ≤ 2 ^ m * (x ^ m + 1) := by
  rcases le_or_gt x 1 with h1 | h1
  · calc (x + 1) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ ≤ 2 ^ m * (x ^ m + 1) := by
          have : 0 ≤ x ^ m := pow_nonneg hx m
          nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) m]
  · calc (x + 1) ^ m ≤ (2 * x) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) m
      _ = 2 ^ m * x ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * (x ^ m + 1) := by
          nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) m]

/-! ### R1b + sieve: bounded higher moments, uniformly in the admissible range -/

/-- **Bounded moments.** Under the sieve input, for every `t > 0` the `t`-th moment of
`T_d(X;h)/X − 𝔖_d(h)` over `1 ≤ h ≤ H` is bounded, uniformly in `X^η ≤ H ≤ X^{1/d}` for all large
`X`. The `h ≥ 2` part uses the sieve and `Sd_moment_bound` (R1b); the `h = 1` term is
`H^{-1}|g(1)|^t ≤ X^{-η}(2 (log 3X)^{d+1} + 𝔖_d(1))^t ≤ 1` (the paper's "`O(H^{-1}) = o(1)`"). -/
theorem moment_bound (d : ℕ) (η : ℝ) (hη : 0 < η) (hsieve : Inputs.SelbergUpperSieve d)
    (t : ℝ) (ht : 0 < t) :
    ∃ B : ℝ, ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, X ^ η ≤ (H : ℝ) → (H : ℝ) ≤ X ^ (1 / (d : ℝ)) →
      momentHL d t X H ≤ B := by
  obtain ⟨C, hC⟩ := hsieve
  set m : ℕ := ⌈t⌉₊ with hm
  obtain ⟨Cm, hCm⟩ := H4P.HL2b.Sd_moment_bound d m
  set K : ℝ := max C 0 + 1 with hKdef
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hK : 1 ≤ K := by rw [hKdef]; linarith
  refine ⟨1 + K ^ t * 2 ^ m * (Cm + 1), ?_⟩
  filter_upwards [hC, eventually_log_pow_le d η t (Sd d 1) hη ht (H4P.HL2b.Sd_nonneg d 1), eventually_ge_atTop (1 : ℝ)]
    with X hXs hX1 hXge
  intro H hH1 hH2
  have hXpos : 0 < X := by linarith
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le (rpow_pos_of_pos hXpos η) hH1
  have hHnat : 1 ≤ H := by
    have : 0 < H := by exact_mod_cast hHpos
    omega
  set g : ℕ → ℝ := fun h => T d X h / X - Sd d h with hg
  have hgabs : ∀ h, |g h| ≤ T d X h / X + Sd d h := fun h =>
    abs_sub_le_add_of_nonneg (div_nonneg (T_nonneg d X h) hXpos.le) (H4P.HL2b.Sd_nonneg d h)
  show (1 / (H : ℝ)) * ∑ h ∈ Icc 1 H, |g h| ^ t ≤ 1 + K ^ t * 2 ^ m * (Cm + 1)
  have hsplit : ∑ h ∈ Icc 1 H, |g h| ^ t = |g 1| ^ t + ∑ h ∈ Ioc 1 H, |g h| ^ t :=
    (add_sum_Ioc_eq_sum_Icc hHnat).symm
  rw [hsplit, mul_add]
  -- the `h = 1` term
  have hone : (1 / (H : ℝ)) * |g 1| ^ t ≤ 1 := by
    have h1 : |g 1| ≤ 2 * Real.log (3 * X) ^ (d + 1) + Sd d 1 := by
      refine (hgabs 1).trans ?_
      have : T d X 1 / X ≤ 2 * Real.log (3 * X) ^ (d + 1) := by
        rw [div_le_iff₀ hXpos]
        have := T_one_le d X hXge
        linarith
      linarith
    have h2 : |g 1| ^ t ≤ H := by
      calc |g 1| ^ t ≤ (2 * Real.log (3 * X) ^ (d + 1) + Sd d 1) ^ t :=
            rpow_le_rpow (abs_nonneg _) h1 ht.le
        _ ≤ X ^ η := hX1
        _ ≤ H := hH1
    rw [div_mul_eq_mul_div, one_mul, div_le_one hHpos]
    exact h2
  -- the `h ≥ 2` terms
  have hterm : ∀ h ∈ Ioc 1 H, |g h| ^ t ≤ K ^ t * 2 ^ m * (Sd d h ^ m + 1) := by
    intro h hh
    rw [mem_Ioc] at hh
    have hS := H4P.HL2b.Sd_nonneg d h
    have hhX : (h : ℝ) ≤ X ^ (1 / (d : ℝ)) :=
      le_trans (by exact_mod_cast hh.2) hH2
    have hsv := hXs h hh.1 hhX
    have hr0 : 0 ≤ X ^ (-(1 / 3 : ℝ)) := rpow_nonneg hXpos.le _
    have hr1 : X ^ (-(1 / 3 : ℝ)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hXge (by norm_num)
    have hT : T d X h / X ≤ max C 0 * (Sd d h + 1) :=
      calc T d X h / X ≤ C * (Sd d h + X ^ (-(1 / 3 : ℝ))) := hsv
        _ ≤ max C 0 * (Sd d h + X ^ (-(1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
        _ ≤ max C 0 * (Sd d h + 1) := mul_le_mul_of_nonneg_left (by linarith) hC0
    have hgh : |g h| ≤ K * (Sd d h + 1) := by
      refine (hgabs h).trans ?_
      rw [hKdef]; nlinarith
    have hS1 : 1 ≤ Sd d h + 1 := by linarith
    calc |g h| ^ t ≤ (K * (Sd d h + 1)) ^ t := rpow_le_rpow (abs_nonneg _) hgh ht.le
      _ = K ^ t * (Sd d h + 1) ^ t := mul_rpow (by linarith) (by linarith)
      _ ≤ K ^ t * (Sd d h + 1) ^ (m : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (by linarith) _)
          exact rpow_le_rpow_of_exponent_le hS1 (Nat.le_ceil t)
      _ = K ^ t * (Sd d h + 1) ^ m := by rw [rpow_natCast]
      _ ≤ K ^ t * (2 ^ m * (Sd d h ^ m + 1)) :=
          mul_le_mul_of_nonneg_left (add_one_pow_le _ hS m) (rpow_nonneg (by linarith) _)
      _ = K ^ t * 2 ^ m * (Sd d h ^ m + 1) := by ring
  have hIoc : Ioc 1 H = Icc 2 H := by ext x; simp only [mem_Ioc, mem_Icc]; omega
  have hmom := hCm H hHnat
  have hKt : 0 ≤ K ^ t * 2 ^ m := by positivity
  have hrest : (1 / (H : ℝ)) * ∑ h ∈ Ioc 1 H, |g h| ^ t ≤ K ^ t * 2 ^ m * (Cm + 1) := by
    calc (1 / (H : ℝ)) * ∑ h ∈ Ioc 1 H, |g h| ^ t
        ≤ (1 / (H : ℝ)) * ∑ h ∈ Ioc 1 H, K ^ t * 2 ^ m * (Sd d h ^ m + 1) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
      _ = K ^ t * 2 ^ m * ((1 / (H : ℝ)) * ∑ h ∈ Icc 2 H, Sd d h ^ m
            + (1 / (H : ℝ)) * (Icc 2 H).card) := by
          rw [← mul_sum, sum_add_distrib, hIoc, sum_const, nsmul_eq_mul, mul_one]; ring
      _ ≤ K ^ t * 2 ^ m * (Cm + 1) := by
          apply mul_le_mul_of_nonneg_left _ hKt
          have hcard : (1 / (H : ℝ)) * (Icc 2 H).card ≤ 1 := by
            rw [div_mul_eq_mul_div, one_mul, div_le_one hHpos]
            have : (Icc 2 H).card ≤ H := by simp
            exact_mod_cast this
          linarith
  linarith

/-! ### The reduction -/

/-- **R1 (v7.1 l.291): "Thus it suffices to prove `eq:HL-moment` for `s = 2`."** For fixed
`d ≥ 2` and `η > 0` (in `thm:reduction`, `η > θ ≥ 0`), given the Selberg upper-sieve input,
`eq:HL-moment` at `s = 2` uniformly for `X^η ≤ H ≤ X^{1/d}` implies it for every `s ≥ 1`,
uniformly in the same range. -/
theorem hlUniform_of_two (d : ℕ) (_hd : 2 ≤ d) (η : ℝ) (hη : 0 < η)
    (hsieve : Inputs.SelbergUpperSieve d) (h2 : H4P.HL.C2.HLUniform d η 2) (s : ℝ) (hs : 1 ≤ s) :
    H4P.HL.C2.HLUniform d η s := by
  intro ε hε
  rcases le_or_gt s 2 with hs2 | hs2
  · have hε' : 0 < ε ^ (2 / s) := rpow_pos_of_pos hε _
    filter_upwards [h2 _ hε'] with X hX H hH1 hH2
    have hA := hX H hH1 hH2
    unfold momentHL at hA ⊢
    calc avgPow H s (fun h => T d X h / X - Sd d h)
        ≤ avgPow H 2 (fun h => T d X h / X - Sd d h) ^ (s / 2) :=
          H4P.HL2b.avgPow_le_two H s (by linarith) hs2 _
      _ ≤ (ε ^ (2 / s)) ^ (s / 2) :=
          rpow_le_rpow (H4P.HL2b.avgPow_nonneg _ _ _) hA (by positivity)
      _ = ε := by
          rw [← rpow_mul hε.le, show 2 / s * (s / 2) = 1 by field_simp, rpow_one]
  · obtain ⟨B, hB⟩ := moment_bound d η hη hsieve (2 * s - 2) (by linarith)
    set B' := max B 1 with hB'def
    have hB'pos : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hε' : 0 < ε ^ 2 / B' := by positivity
    filter_upwards [h2 _ hε', hB] with X hX hXB H hH1 hH2
    have hA := hX H hH1 hH2
    have hBB := hXB H hH1 hH2
    unfold momentHL at hA hBB ⊢
    calc avgPow H s (fun h => T d X h / X - Sd d h)
        ≤ √(avgPow H 2 (fun h => T d X h / X - Sd d h))
            * √(avgPow H (2 * s - 2) (fun h => T d X h / X - Sd d h)) :=
          H4P.HL2b.holder_step_sqrt H s (by linarith) _
      _ ≤ √(ε ^ 2 / B') * √B' :=
          mul_le_mul (sqrt_le_sqrt hA) (sqrt_le_sqrt (hBB.trans (le_max_left _ _)))
            (sqrt_nonneg _) (sqrt_nonneg _)
      _ = ε := by
          rw [← sqrt_mul hε'.le, div_mul_cancel₀ _ hB'pos.ne', sqrt_sq hε.le]

/-- `thm:reduction` reduced to its `L²` case (assembly form for R16): given the sieve input for
every `d ≥ 2`, the `s = 2` case of `Stmt.Reduction` implies `Stmt.Reduction`. -/
theorem reduction_of_L2
    (hsieve : ∀ d : ℕ, 2 ≤ d → Inputs.SelbergUpperSieve d)
    (h2 : ∀ θ : ℝ, 0 ≤ θ → θ < 1 / 3 → AllCenterL2 θ →
      ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, θ < η → η ≤ 1 / (d : ℝ) → H4P.HL.C2.HLUniform d η 2) :
    H4P.HL.C2.Stmt.Reduction := by
  intro θ hθ0 hθ hL d hd η hη hηd s hs
  exact hlUniform_of_two d hd η (by linarith) (hsieve d hd) (h2 θ hθ0 hθ hL d hd η hη hηd) s hs

/-! ### Referee finding: the printed sieve bound is false -/

/-- `𝔖_2(3) = 0`: at `p = 2`, `{0, 3, 9} mod 2 = {0, 1}`, so the Euler factor `1 - 2/2` vanishes. -/
theorem Sd_two_three : Sd 2 3 = 0 := by
  unfold Sd
  apply tprod_of_exists_eq_zero
  refine ⟨⟨2, Nat.prime_two⟩, ?_⟩
  have : nu 2 3 2 = 2 := by decide
  simp [this]

/-- `T_2(65/2; 3) > 0`: the window is `32 < x ≤ 65`, and `x = 64` gives `Λ(64)Λ(67)Λ(73) > 0`. -/
theorem T_two_three_pos : 0 < T 2 (65 / 2) 3 := by
  have hwin : win (65 / 2) = Ioc 32 65 := by
    unfold win
    have h1 : ⌊(65 / 2 : ℝ)⌋₊ = 32 := by
      rw [Nat.floor_eq_iff (by norm_num)]; norm_num
    have h2 : ⌊(2 * (65 / 2) : ℝ)⌋₊ = 65 := by
      rw [show (2 * (65 / 2) : ℝ) = ((65 : ℕ) : ℝ) by norm_num]; exact Nat.floor_natCast 65
    rw [h1, h2]
  unfold T
  rw [hwin]
  have h64 : 0 < vM 64 := ArithmeticFunction.vonMangoldt_pos_iff.mpr
    ⟨2, 6, Nat.prime_two.prime, by norm_num, by norm_num⟩
  have h67 : 0 < vM 67 :=
    ArithmeticFunction.vonMangoldt_pos_iff.mpr (by norm_num : Nat.Prime 67).isPrimePow
  have h73 : 0 < vM 73 :=
    ArithmeticFunction.vonMangoldt_pos_iff.mpr (by norm_num : Nat.Prime 73).isPrimePow
  have hterm : 0 < ∏ j ∈ range (2 + 1), vM (64 + shift 3 j) := by
    simp only [prod_range_succ, prod_range_zero, shift]
    norm_num
    exact mul_pos (mul_pos h64 h67) h73
  refine lt_of_lt_of_le hterm ?_
  exact single_le_sum (f := fun x => ∏ j ∈ range (2 + 1), vM (x + shift 3 j))
    (fun x _ => prod_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    (by simp : (64 : ℕ) ∈ Ioc 32 65)

/-- **Referee finding R1-F1.** The pointwise bound of v7.1 l.291, read with explicit constants
for all `X ≥ 2` ("`X^{-1}T_d(X;h) ≪_d 𝔖_d(h)` for all `2 ≤ h ≤ X^{1/d}`"), is false already for
`d = 2`: at `X = 65/2`, `h = 3 ≤ X^{1/2}`, the right side is `0` and the left side is positive. -/
theorem v71_sieve_false :
    ¬ ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ h : ℕ, 2 ≤ h → (h : ℝ) ≤ X ^ (1 / ((2 : ℕ) : ℝ)) →
      T 2 X h / X ≤ C * Sd 2 h := by
  rintro ⟨C, hC⟩
  have hle : ((3 : ℕ) : ℝ) ≤ (65 / 2 : ℝ) ^ (1 / ((2 : ℕ) : ℝ)) := by
    rw [show (1 / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have h := hC (65 / 2) (by norm_num) 3 (by norm_num) hle
  rw [Sd_two_three, mul_zero] at h
  have := div_pos T_two_three_pos (by norm_num : (0 : ℝ) < 65 / 2)
  linarith

end H4P.HL.C3
