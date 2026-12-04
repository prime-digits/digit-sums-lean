import Mathlib
import DigitSums.D11Params
import DigitSums.D11Section5

/-!
# D11 (level 1/2 paper), §5.3: the printed `η_II` and the `2`-bad set entering un-rooted

Paper: `papers/D11-level-half/level_half.tex`, eq:explicit_eta and the paragraph before it
("Taking the `2^{-(s+2)}`-th root, substituting into eq:cs_outer ... Propositions
`prop:coupled_j3`–`prop:coupled_j2` (whose `2`-bad fraction `O_g(L^{2ω(g)}2^{-ρ₁} + X^{-1.9δ})`
enters `|S|²` un-rooted; it is at most the rooted term `g^{-ρ₁/2^{s+2}}` when `g ≤ 2^{2^{s+2}}`,
and in general it is accounted for by the factor `log 2/(2 log g)` in eq:explicit_eta) ...").
Work package A7. Imports `D11Params` and `D11Section5`; neither is edited.

Two fixes of the coverage caveat (e) of the referee report REF24 on `D11Section5`:

* Part 1. `etaII'` is eq:explicit_eta as printed now:
  `η_II = min(2^{-(s_max+3)}, log 2/(2 log g)) · min(0.0005δ, ¼η_Gow·0.02δ)`,
  `s_max = ⌈2/δ⌉ + 2`. Positivity (`etaII'_pos`); equality with the old `D11Params.etaII` at
  `s = s_max` exactly when `g ≤ 2^{2^{s_max+2}}` (`etaII'_eq_etaII`, `etaII'_eq_log_branch`);
  `etaII' ≤ etaII` always (`etaII'_le_etaII`); the comparisons with the bad sets of exponent
  `≥ 0.0005δ` (`bad_sets_vs_etaII'`, `offdiag_exponents'`), with the rooted good-tuple term
  (`two_etaII'_le_rooted`) and with the `2`-bad term (`two_etaII'_le_twobad`).
* Part 2. A corrected assembly (`offdiag_assembly'`, `offdiag_box_total'`): the `2`-bad set is a
  separate hypothesis at its own size `(C₂Λ·2^{-ρ₁} + C₂'X^{-1.9δ})·V` (un-rooted; `Λ` stands for the
  paper's `L^{2ω(g)}`), and the good-tuple saving is the rooted term `C₀ g^{-ρ₁/2^{s+2}}` at its own
  exponent, for `s ≤ s_max`. Both are converted to `X^{-2η_II}` here, from the single link
  `X^{mrate} ≤ A·g^{ρ₁}` between `ρ₁` and `X` (derived from the floors of eq:rho1_def in
  `rate_from_floors`, with `A = g^{1+η/4}`). Neither hypothesis mentions `η_II` any more.

No published theorem is taken as a hypothesis. The good-tuple saving itself (Weyl differencing,
Koksma–Hlawka, Gowers closure), the `2`-bad bound of prop:coupled_j2, and the carry- and `j`-bad
bounds remain hypotheses, as in `D11Section5`.
-/

namespace DigitSums
namespace D11Section5Fix

open Finset

noncomputable section

/-! ## Part 1. The printed `η_II` -/

/-- `s_max := ⌈2/δ⌉ + 2` (eq:params_s and eq:explicit_eta). -/
def smax (δ : ℝ) : ℕ := ⌈2 / δ⌉₊ + 2

/-- The second factor of eq:explicit_eta: `min(0.0005δ, ¼ η_Gow · 0.02δ)` (`η = η_Gow(g,b,s_max+2)`).
It is the rate `ρ₁/L` of eq:rho1_def, up to the floors. -/
def mrate (δ η : ℝ) : ℝ := min (0.0005 * δ) (1 / 4 * η * 0.02 * δ)

/-- **eq:explicit_eta as printed**:
`η_II(g,b,ε) := min(2^{-(s_max+3)}, log 2/(2 log g)) · min(0.0005δ, ¼η_Gow(g,b,s_max+2)·0.02δ)`,
`s_max = ⌈2/δ⌉ + 2`. Here `g` is the base (as a real number) and `η` is `η_Gow(g, b, s_max + 2)`. -/
def etaII' (g δ η : ℝ) : ℝ :=
  min (1 / 2 ^ (smax δ + 3)) (Real.log 2 / (2 * Real.log g)) * mrate δ η

lemma mrate_nonneg {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) : 0 ≤ mrate δ η := by
  unfold mrate; apply le_min <;> positivity

lemma mrate_pos {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) : 0 < mrate δ η := by
  unfold mrate; apply lt_min <;> positivity

/-- Paper: D11 eq:explicit_eta. **`η_II > 0`** for `δ > 0`, `η_Gow > 0` and every base `g > 1`. -/
theorem etaII'_pos {g δ η : ℝ} (hg : 1 < g) (hδ : 0 < δ) (hη : 0 < η) : 0 < etaII' g δ η := by
  unfold etaII'
  have hlg : 0 < Real.log g := Real.log_pos hg
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : 0 < min (1 / 2 ^ (smax δ + 3)) (Real.log 2 / (2 * Real.log g)) :=
    lt_min (by positivity) (by positivity)
  exact mul_pos hm (mrate_pos hδ hη)

/-- `s_max = ⌈72/ε⌉ + 2` when `δ = ε/36` (the form used in Remark rem:polymath_gap(2)). -/
theorem smax_eps {ε : ℝ} (hε : 0 < ε) : smax (ε / 36) = ⌈72 / ε⌉₊ + 2 := by
  unfold smax
  congr 2
  field_simp
  ring

/-- Paper: D11 eq:explicit_eta against the earlier `D11Params.etaII` (which has the factor
`2^{-(s+3)}` only). **They agree exactly when `g ≤ 2^{2^{s_max+2}}`** (taking `s = s_max` in the
old definition), i.e. when `log g ≤ 2^{s_max+2} log 2`. -/
theorem etaII'_eq_etaII {g δ η : ℝ} (hg : 1 < g)
    (hgs : g ≤ (2 : ℝ) ^ (2 ^ (smax δ + 2))) :
    etaII' g δ η = D11Params.etaII δ η (smax δ) := by
  unfold etaII' D11Params.etaII mrate
  congr 1
  apply min_eq_left
  have hlg : 0 < Real.log g := Real.log_pos hg
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log g ≤ 2 ^ (smax δ + 2) * Real.log 2 := by
    have := Real.log_le_log (by linarith) hgs
    rwa [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at this
  have hp : (2 : ℝ) ^ (smax δ + 3) = 2 * 2 ^ (smax δ + 2) := by ring
  rw [hp, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The other branch: **when `g > 2^{2^{s_max+2}}`, `η_II = (log 2/(2 log g))·min(...)`**, strictly
smaller than the old `D11Params.etaII δ η s_max` when `δ, η > 0`. -/
theorem etaII'_eq_log_branch {g δ η : ℝ} (hgs : (2 : ℝ) ^ (2 ^ (smax δ + 2)) < g) :
    etaII' g δ η = Real.log 2 / (2 * Real.log g) * mrate δ η ∧
      (0 < δ → 0 < η → etaII' g δ η < D11Params.etaII δ η (smax δ)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (1 : ℝ) < 2 ^ (2 ^ (smax δ + 2)) := one_lt_pow₀ (by norm_num) (by positivity)
  have hlg : 0 < Real.log g := Real.log_pos (by linarith)
  have hlog : 2 ^ (smax δ + 2) * Real.log 2 < Real.log g := by
    have := Real.log_lt_log (by positivity) hgs
    rwa [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at this
  have hp : (2 : ℝ) ^ (smax δ + 3) = 2 * 2 ^ (smax δ + 2) := by ring
  have hlt : Real.log 2 / (2 * Real.log g) < 1 / 2 ^ (smax δ + 3) := by
    rw [hp, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have heq : etaII' g δ η = Real.log 2 / (2 * Real.log g) * mrate δ η := by
    unfold etaII'; rw [min_eq_right hlt.le]
  refine ⟨heq, fun hδ hη => ?_⟩
  rw [heq]
  have : D11Params.etaII δ η (smax δ) = 1 / 2 ^ (smax δ + 3) * mrate δ η := rfl
  rw [this]
  exact mul_lt_mul_of_pos_right hlt (mrate_pos hδ hη)

/-- **`η_II ≤ D11Params.etaII δ η s_max` for every base** (with `δ, η_Gow ≥ 0`): every result proved
downstream with a saving `X^{-c}` for `c ≤` the new `η_II` is weaker than the old one, so nothing
proved against the new value is lost. -/
theorem etaII'_le_etaII {g δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) :
    etaII' g δ η ≤ D11Params.etaII δ η (smax δ) := by
  have : D11Params.etaII δ η (smax δ) = 1 / 2 ^ (smax δ + 3) * mrate δ η := rfl
  rw [this]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (mrate_nonneg hδ hη)

/-- Paper: D11 §5.3, the substitution into eq:cs_outer: **every bad-set density with exponent
`-cδ`, `c ≥ 0.0005`, costs at most `X^{-cδ/2} ≤ X^{-η_II}` in `|S|`**, with the printed `η_II`.
(The analogue of `D11Params.bad_sets_vs_etaII`.) -/
theorem bad_sets_vs_etaII' {g δ η c : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η) (hc : 0.0005 ≤ c) :
    etaII' g δ η ≤ c * δ / 2 := by
  have h1 := etaII'_le_etaII (g := g) hδ.le hη
  have h2 := D11Params.bad_sets_vs_etaII (η := η) (smax δ) hδ hc
  linarith

/-- `X^{-cδ} ≤ X^{-2η_II}` for `c ≥ 0.0005` (the analogue of `D11Section5.rpow_le_etaII`). -/
lemma rpow_le_etaII' {X g δ η c : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) (hη : 0 ≤ η) (hc : 0.0005 ≤ c) :
    X ^ (-(c * δ)) ≤ X ^ (-(2 * etaII' g δ η)) := by
  have h := bad_sets_vs_etaII' (g := g) hδ hη hc
  exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)

/-- Paper: D11 §5.3. **The three Lean-checked bad-set exponents clear `2η_II`** with the printed
`η_II`: `lem:torus_2d` (`9.3795δ`), eq:E_all (`1.99δ`), `lem:j0_equi` (`0.1595δ - 3(b+η')`,
when `3(b+η') ≤ 0.159δ`); also the `X^{-1.9δ}` part of the `2`-bad fraction of prop:coupled_j2. -/
theorem offdiag_exponents' {g δ η b η' : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hb : 3 * (b + η') ≤ 0.159 * δ) :
    2 * etaII' g δ η ≤ 9.3795 * δ ∧ 2 * etaII' g δ η ≤ 1.99 * δ ∧
      2 * etaII' g δ η ≤ 0.1595 * δ - 3 * (b + η') ∧ 2 * etaII' g δ η ≤ 1.9 * δ := by
  have h3 := bad_sets_vs_etaII' (g := g) hδ hη (show (0.0005 : ℝ) ≤ 0.0005 by norm_num)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Paper: D11 §5.3 (the rooted term) and eq:explicit_eta: **for every `s ≤ s_max`,
`2η_II · 2^{s+2} ≤ min(0.0005δ, ¼η_Gow·0.02δ)`**, i.e. the rooted good-tuple saving
`g^{-ρ₁/2^{s+2}} = X^{-(ρ₁/L)/2^{s+2}}` is at least `X^{-2η_II}` (the paper's "here `s ≤ s_max`, so
`2^{-(s+3)} ≥ 2^{-(s_max+3)}`"). -/
theorem two_etaII'_le_rooted {g δ η : ℝ} (s : ℕ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hs : s ≤ smax δ) :
    2 * etaII' g δ η * 2 ^ (s + 2) ≤ mrate δ η := by
  unfold etaII'
  have hm0 := mrate_nonneg hδ hη
  have hmin : min (1 / 2 ^ (smax δ + 3)) (Real.log 2 / (2 * Real.log g)) ≤ 1 / 2 ^ (smax δ + 3) :=
    min_le_left _ _
  have hpow : (2 : ℝ) ^ (s + 2) ≤ 2 ^ (smax δ + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp : (2 : ℝ) ^ (smax δ + 3) = 2 * 2 ^ (smax δ + 2) := by ring
  have hkey : (2 : ℝ) * (1 / 2 ^ (smax δ + 3)) * 2 ^ (s + 2) ≤ 1 := by
    rw [hp]
    have hP : (0 : ℝ) < 2 ^ (smax δ + 2) := by positivity
    rw [show 2 * (1 / (2 * (2 : ℝ) ^ (smax δ + 2))) * 2 ^ (s + 2) =
      2 ^ (s + 2) / 2 ^ (smax δ + 2) by field_simp]
    rw [div_le_one hP]; exact hpow
  have hP2 : (0 : ℝ) ≤ 2 ^ (s + 2) := by positivity
  calc 2 * (min (1 / 2 ^ (smax δ + 3)) (Real.log 2 / (2 * Real.log g)) * mrate δ η) * 2 ^ (s + 2)
      = (2 * min (1 / 2 ^ (smax δ + 3)) (Real.log 2 / (2 * Real.log g)) * 2 ^ (s + 2)) *
          mrate δ η := by ring
    _ ≤ (2 * (1 / 2 ^ (smax δ + 3)) * 2 ^ (s + 2)) * mrate δ η := by gcongr
    _ ≤ 1 * mrate δ η := by gcongr
    _ = mrate δ η := one_mul _

/-- Paper: D11 §5.3 (the `2`-bad term, un-rooted) and eq:explicit_eta: **`2η_II · log g ≤
min(0.0005δ, ¼η_Gow·0.02δ) · log 2`** for every base `g > 1`, i.e. the un-rooted `2`-bad saving
`2^{-ρ₁} = X^{-(ρ₁/L) log 2/log g}` is at least `X^{-2η_II}`. This is what the factor
`log 2/(2 log g)` is for. -/
theorem two_etaII'_le_twobad {g δ η : ℝ} (hg : 1 < g) (hδ : 0 ≤ δ) (hη : 0 ≤ η) :
    2 * etaII' g δ η * Real.log g ≤ mrate δ η * Real.log 2 := by
  unfold etaII'
  have hm0 := mrate_nonneg hδ hη
  have hlg : 0 < Real.log g := Real.log_pos hg
  have hmin : min (1 / 2 ^ (smax δ + 3)) (Real.log 2 / (2 * Real.log g)) ≤
      Real.log 2 / (2 * Real.log g) := min_le_right _ _
  have hk : 2 * (Real.log 2 / (2 * Real.log g)) * Real.log g = Real.log 2 := by
    field_simp
  calc 2 * (min (1 / 2 ^ (smax δ + 3)) (Real.log 2 / (2 * Real.log g)) * mrate δ η) * Real.log g
      = (2 * min (1 / 2 ^ (smax δ + 3)) (Real.log 2 / (2 * Real.log g)) * Real.log g) *
          mrate δ η := by ring
    _ ≤ (2 * (Real.log 2 / (2 * Real.log g)) * Real.log g) * mrate δ η := by gcongr
    _ = mrate δ η * Real.log 2 := by rw [hk]; ring

/-- Paper: D11 §5.3, "it is at most the rooted term `g^{-ρ₁/2^{s+2}}` when `g ≤ 2^{2^{s+2}}`":
**`2^{-ρ₁} ≤ g^{-ρ₁/2^{s+2}}` for `ρ₁ ≥ 0` and `1 < g ≤ 2^{2^{s+2}}`.** -/
theorem twobad_le_rooted {g ρ₁ : ℝ} (s : ℕ) (hg : 1 < g) (hρ₁ : 0 ≤ ρ₁)
    (hgs : g ≤ (2 : ℝ) ^ (2 ^ (s + 2))) :
    (2 : ℝ) ^ (-ρ₁) ≤ g ^ (-(ρ₁ / 2 ^ (s + 2))) := by
  have hlog : Real.log g ≤ 2 ^ (s + 2) * Real.log 2 := by
    have := Real.log_le_log (by linarith) hgs
    rwa [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at this
  rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.mpr
  have hP : (0 : ℝ) < 2 ^ (s + 2) := by positivity
  have : Real.log g * (ρ₁ / 2 ^ (s + 2)) ≤ Real.log 2 * ρ₁ := by
    rw [mul_div_assoc', div_le_iff₀ hP]; nlinarith
  linarith

/-! ### The link between `ρ₁` and `X` -/

/-- From `ρ₁ ≥ mrate·L − κ`, `L = log X/log g` (so `g^L = X`): `X^{mrate} ≤ g^κ · g^{ρ₁}`. -/
theorem rate_of_rho1 {g X r κ ρ₁ : ℝ} (hg : 1 < g) (hX : 0 < X)
    (h : r * (Real.log X / Real.log g) - κ ≤ ρ₁) : X ^ r ≤ g ^ κ * g ^ ρ₁ := by
  have hlg : 0 < Real.log g := Real.log_pos hg
  rw [← Real.rpow_add (by linarith), Real.rpow_def_of_pos hX, Real.rpow_def_of_pos (by linarith)]
  apply Real.exp_le_exp.mpr
  have : r * Real.log X ≤ (κ + ρ₁) * Real.log g := by
    have e : r * (Real.log X / Real.log g) = r * Real.log X / Real.log g := by ring
    rw [e, sub_le_iff_le_add, div_le_iff₀ hlg] at h
    nlinarith
  linarith

/-- Paper: D11 eq:rho1_def, `ρ₁ = min(⌊0.0005δL⌋, ⌊¼η_Gow ρ⌋)`, with `ρ ≥ 0.02δL − 1` (floors; as in
`D11Params.rho1_lower`). **Then `X^{mrate} ≤ g^{1+η/4} · g^{ρ₁}`**: the link used by the assembly,
with `A = g^{1+η/4}` a constant depending on `g` and `η_Gow` only. -/
theorem rate_from_floors {g X δ η ρ F₁ F₂ : ℝ} (hg : 1 < g) (hX : 1 ≤ X)
    (hη : 0 ≤ η) (hρ : 0.02 * (δ * (Real.log X / Real.log g)) - 1 ≤ ρ)
    (hF₁ : 0.0005 * (δ * (Real.log X / Real.log g)) - 1 ≤ F₁) (hF₂ : η * ρ / 4 - 1 ≤ F₂) :
    X ^ (mrate δ η) ≤ g ^ (1 + η / 4) * g ^ (min F₁ F₂) := by
  set L := Real.log X / Real.log g with hL
  have hlg : 0 < Real.log g := Real.log_pos hg
  have hL0 : 0 ≤ L := div_nonneg (Real.log_nonneg hX) hlg.le
  have h := D11Params.rho1_lower (ℓ := δ * L) hη hρ hF₁ hF₂
  apply rate_of_rho1 hg (by linarith)
  have e : mrate δ η * L = min (0.0005 * (δ * L)) (0.005 * η * (δ * L)) := by
    unfold mrate
    rw [min_mul_of_nonneg _ _ hL0]
    congr 1 <;> ring
  rw [e]; linarith

/-! ### Converting the rooted and the un-rooted saving into `X^{-2η_II}` -/

lemma log_link {g X A r ρ₁ : ℝ} (hg : 1 < g) (hX : 1 ≤ X) (hA : 1 ≤ A)
    (hrate : X ^ r ≤ A * g ^ ρ₁) : r * Real.log X ≤ Real.log A + ρ₁ * Real.log g := by
  have hX0 : 0 < X := by linarith
  have h := Real.log_le_log (Real.rpow_pos_of_pos hX0 r) hrate
  rw [Real.log_rpow hX0, Real.log_mul (by linarith) (Real.rpow_pos_of_pos (by linarith) _).ne',
    Real.log_rpow (by linarith)] at h
  linarith

/-- **The rooted term**: if `X^{mrate} ≤ A g^{ρ₁}` (`A ≥ 1`) and `2η_II·2^{s+2} ≤ mrate`, then
`g^{-ρ₁/2^{s+2}} ≤ A · X^{-2η_II}`. -/
theorem rooted_le {g X A r e ρ₁ : ℝ} (s : ℕ) (hg : 1 < g) (hX : 1 ≤ X) (hA : 1 ≤ A)
    (hrate : X ^ r ≤ A * g ^ ρ₁) (he : 2 * e * 2 ^ (s + 2) ≤ r) :
    g ^ (-(ρ₁ / 2 ^ (s + 2))) ≤ A * X ^ (-(2 * e)) := by
  have hl := log_link hg hX hA hrate
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hP : (1 : ℝ) ≤ 2 ^ (s + 2) := one_le_pow₀ (by norm_num)
  rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by linarith),
    show A = Real.exp (Real.log A) from (Real.exp_log (by linarith)).symm, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  -- multiply through by P = 2^{s+2}
  have h1 : 2 * e * 2 ^ (s + 2) * Real.log X ≤ r * Real.log X := by
    exact mul_le_mul_of_nonneg_right he hlX
  have h2 : Real.log g * (-(ρ₁ / 2 ^ (s + 2))) * 2 ^ (s + 2) = -(ρ₁ * Real.log g) := by
    field_simp
  have h3 : (Real.log A + Real.log X * -(2 * e)) * 2 ^ (s + 2) ≥ -(ρ₁ * Real.log g) := by
    nlinarith
  have hP0 : (0 : ℝ) < 2 ^ (s + 2) := by positivity
  by_contra hcon
  push Not at hcon
  have := mul_lt_mul_of_pos_right hcon hP0
  linarith

/-- **The un-rooted `2`-bad term**: if `X^{mrate} ≤ A g^{ρ₁}` (`A ≥ 1`), `g ≥ 2` and
`2η_II·log g ≤ mrate·log 2`, then `2^{-ρ₁} ≤ A · X^{-2η_II}`. -/
theorem twobad_le {g X A r e ρ₁ : ℝ} (hg : 2 ≤ g) (hX : 1 ≤ X) (hA : 1 ≤ A)
    (hrate : X ^ r ≤ A * g ^ ρ₁) (he : 2 * e * Real.log g ≤ r * Real.log 2) :
    (2 : ℝ) ^ (-ρ₁) ≤ A * X ^ (-(2 * e)) := by
  have hg1 : 1 < g := by linarith
  have hl := log_link hg1 hX hA hrate
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hlA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlg : 0 < Real.log g := Real.log_pos hg1
  have h2g : Real.log 2 ≤ Real.log g := Real.log_le_log (by norm_num) hg
  rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by linarith),
    show A = Real.exp (Real.log A) from (Real.exp_log (by linarith)).symm, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  -- (2e log X) log g ≤ r log 2 log X ≤ log 2 (log A + ρ₁ log g) ≤ log g log A + ρ₁ log 2 log g
  have h1 : 2 * e * Real.log g * Real.log X ≤ r * Real.log 2 * Real.log X :=
    mul_le_mul_of_nonneg_right he hlX
  have h2 : r * Real.log X * Real.log 2 ≤ (Real.log A + ρ₁ * Real.log g) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hl hl2.le
  have h3 : Real.log A * Real.log 2 ≤ Real.log A * Real.log g := mul_le_mul_of_nonneg_left h2g hlA
  have h4 : (2 * e * Real.log X) * Real.log g ≤ (Real.log A + ρ₁ * Real.log 2) * Real.log g := by
    nlinarith
  have h5 : 2 * e * Real.log X ≤ Real.log A + ρ₁ * Real.log 2 := le_of_mul_le_mul_right h4 hlg
  linarith

/-! ## Part 2. The corrected §5.3 assembly -/

open scoped Classical in
/-- **The assembly of §5.3 with the `2`-bad set entering un-rooted, against the printed `η_II`**
(Paper: D11 §5.3, the paragraph before eq:explicit_eta, and eq:explicit_eta).

Data: the off-diagonal tuples `𝒯` with inner sums `S(τ) ≤ T`, `|𝒯| ≤ V`; the number `s ≤ s_max` of
cutout windows; the base `g ≥ 2`; `ρ₁` linked to `X` by `X^{mrate} ≤ A g^{ρ₁}` (`A ≥ 1`; see
`rate_from_floors`, `A = g^{1+η_Gow/4}`).

Hypotheses (none mentions `η_II`):
* bad sets `Bad_i` (`i ∈ I`: torus, `j₀`, `ℰ_all`, carry-bad, `j`-bad, large `g₀`, ...) with
  `|Bad_i| ≤ C_i X^{-c_iδ} V`, `c_i ≥ 0.0005`;
* the `2`-bad set of prop:coupled_j2, **un-rooted**: `|Bad₂| ≤ (C₂Λ·2^{-ρ₁} + C₂'X^{-1.9δ})·V`, where
  `Λ ≥ 0` stands for the paper's `L^{2ω(g)}` (a factor `X^{o(1)}`, carried into the conclusion);
* the **rooted good-tuple saving** at its own exponent: `S(τ) ≤ T·C₀ g^{-ρ₁/2^{s+2}}` for every
  tuple outside all bad sets and outside `Bad₂`.

Conclusion: `Σ_τ S(τ) ≤ (Σ_i C_i + C₂' + A(C₂Λ + C₀))·X^{-2η_II}·T·V`.

Not covered: the hypotheses themselves (the good-tuple chain eq:weyl_cube–Gowers closure, the bound
of prop:coupled_j2, the carry- and `j`-bad bounds). -/
theorem offdiag_assembly' {α ι : Type*} (𝒯 : Finset α) (S : α → ℝ) (T V : ℝ) (hT0 : 0 ≤ T)
    (hST : ∀ τ ∈ 𝒯, S τ ≤ T) (hV : (𝒯.card : ℝ) ≤ V)
    {X g δ η ρ₁ A : ℝ} (s : ℕ) (hX : 1 ≤ X) (hg : 2 ≤ g) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hs : s ≤ smax δ) (hA : 1 ≤ A) (hrate : X ^ (mrate δ η) ≤ A * g ^ ρ₁)
    (I : Finset ι) (Bad : ι → Finset α) (C c : ι → ℝ) (hC : ∀ i ∈ I, 0 ≤ C i)
    (hc : ∀ i ∈ I, 0.0005 ≤ c i)
    (hBad : ∀ i ∈ I, ((Bad i).card : ℝ) ≤ C i * X ^ (-(c i * δ)) * V)
    (Bad₂ : Finset α) (C₂ Λ C₂' : ℝ) (hC₂ : 0 ≤ C₂) (hΛ : 0 ≤ Λ) (hC₂' : 0 ≤ C₂')
    (hBad₂ : ((Bad₂.card : ℕ) : ℝ) ≤ (C₂ * Λ * (2 : ℝ) ^ (-ρ₁) + C₂' * X ^ (-(1.9 * δ))) * V)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hgood : ∀ τ ∈ 𝒯, (∀ i ∈ I, τ ∉ Bad i) → τ ∉ Bad₂ →
      S τ ≤ T * (C₀ * g ^ (-(ρ₁ / 2 ^ (s + 2))))) :
    ∑ τ ∈ 𝒯, S τ ≤
      (∑ i ∈ I, C i + C₂' + A * (C₂ * Λ + C₀)) * X ^ (-(2 * etaII' g δ η)) * T * V := by
  set E := X ^ (-(2 * etaII' g δ η)) with hEdef
  have hE0 : 0 ≤ E := by positivity
  have hV0 : 0 ≤ V := le_trans (by positivity) hV
  have hg1 : 1 < g := by linarith
  -- the two conversions
  have hroot : g ^ (-(ρ₁ / 2 ^ (s + 2))) ≤ A * E :=
    rooted_le s hg1 hX hA hrate (two_etaII'_le_rooted s hδ.le hη hs)
  have htwo : (2 : ℝ) ^ (-ρ₁) ≤ A * E :=
    twobad_le hg hX hA hrate (two_etaII'_le_twobad hg1 hδ.le hη)
  have h19 : X ^ (-(1.9 * δ)) ≤ E := rpow_le_etaII' hX hδ hη (by norm_num)
  -- the 2-bad set
  have hB2 : ((Bad₂.card : ℕ) : ℝ) ≤ (C₂ * Λ * (A * E) + C₂' * E) * V := by
    refine le_trans hBad₂ ?_
    gcongr
  -- split 𝒯 along Bad₂
  have hsplit := sum_filter_add_sum_filter_not 𝒯 (fun τ => τ ∈ Bad₂) S
  set 𝒯₂ := 𝒯.filter (fun τ => τ ∈ Bad₂)
  set 𝒯' := 𝒯.filter (fun τ => τ ∉ Bad₂)
  have hpart1 : ∑ τ ∈ 𝒯₂, S τ ≤ T * ((C₂ * Λ * (A * E) + C₂' * E) * V) := by
    have hsub : 𝒯₂ ⊆ Bad₂ := fun τ h => (mem_filter.mp h).2
    calc ∑ τ ∈ 𝒯₂, S τ ≤ ∑ _τ ∈ 𝒯₂, T := sum_le_sum fun τ h => hST τ (mem_filter.mp h).1
      _ = 𝒯₂.card * T := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Bad₂.card : ℝ) * T := by gcongr
      _ ≤ ((C₂ * Λ * (A * E) + C₂' * E) * V) * T := by gcongr
      _ = T * ((C₂ * Λ * (A * E) + C₂' * E) * V) := by ring
  -- the other tuples: offdiag_split
  have hV' : (𝒯'.card : ℝ) ≤ V :=
    le_trans (by exact_mod_cast card_le_card (filter_subset _ _)) hV
  have hBad' : ∀ i ∈ I, ((Bad i).card : ℝ) ≤ (C i * E) * V := by
    intro i hi
    refine le_trans (hBad i hi) ?_
    gcongr
    · exact hC i hi
    · exact rpow_le_etaII' hX hδ hη (hc i hi)
  have hgood' : ∀ τ ∈ 𝒯', (∀ i ∈ I, τ ∉ Bad i) → S τ ≤ T * (C₀ * A * E) := by
    intro τ hτ hnb
    obtain ⟨hτ1, hτ2⟩ := mem_filter.mp hτ
    refine le_trans (hgood τ hτ1 hnb hτ2) ?_
    have : C₀ * g ^ (-(ρ₁ / 2 ^ (s + 2))) ≤ C₀ * (A * E) := mul_le_mul_of_nonneg_left hroot hC₀
    calc T * (C₀ * g ^ (-(ρ₁ / 2 ^ (s + 2)))) ≤ T * (C₀ * (A * E)) :=
          mul_le_mul_of_nonneg_left this hT0
      _ = T * (C₀ * A * E) := by ring
  have hpart2 := D11Section5.offdiag_split 𝒯' S T V hT0 (fun τ h => hST τ (mem_filter.mp h).1)
    hV' I Bad (fun i => C i * E) hBad' (C₀ * A * E) (by positivity) hgood'
  rw [← hsplit]
  calc ∑ τ ∈ 𝒯₂, S τ + ∑ τ ∈ 𝒯', S τ
      ≤ T * ((C₂ * Λ * (A * E) + C₂' * E) * V) + T * V * (∑ i ∈ I, C i * E + C₀ * A * E) :=
        add_le_add hpart1 hpart2
    _ = (∑ i ∈ I, C i + C₂' + A * (C₂ * Λ + C₀)) * E * T * V := by
        rw [← sum_mul]; ring

open scoped Classical in
/-- **The off-diagonal contribution to `|S(D₁', D₂')|²` for one `g₀`, with the `2`-bad set
un-rooted and the printed `η_II`** (Paper: D11 §5.3, final paragraph; eq:explicit_eta;
eq:cs_outer). `offdiag_assembly'` on a subset `𝒯` of the off-diagonal box (`V = vol`), combined
with `D11Section5.trivial_size`: if `MK ≤ X`, then
`D₁'M·Σ_τ S(τ) ≤ 6(Σ_iC_i + C₂' + A(C₂Λ + C₀))X^{2-2η_II}/g₀²`.
As for `offdiag_assembly'`, the good-tuple saving (rooted, at `g^{-ρ₁/2^{s+2}}`), the `2`-bad bound
(un-rooted) and the carry- and `j`-bad bounds are hypotheses. -/
theorem offdiag_box_total' {ι : Type*} (D : Finset (ℤ × ℤ × ℤ)) (m : ℤ × ℤ × ℤ → ℤ) (K₀ : ℤ)
    (n : ℕ) (mmin : ℝ) (hmmin : 0 < mmin) (hm : ∀ d ∈ D, mmin ≤ m d) (hnm : mmin ≤ n)
    (𝒯 : Finset D11Quadrants5.Tup) (h𝒯 : 𝒯 ⊆ D11Section5.boxT D m K₀ n) (S : D11Quadrants5.Tup → ℝ) (T : ℝ)
    (hT0 : 0 ≤ T) (hST : ∀ τ ∈ 𝒯, S τ ≤ T)
    {X g δ η ρ₁ A : ℝ} (s : ℕ) (hX : 1 ≤ X) (hg : 2 ≤ g) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hs : s ≤ smax δ) (hA : 1 ≤ A) (hrate : X ^ (mrate δ η) ≤ A * g ^ ρ₁)
    (I : Finset ι) (Bad : ι → Finset D11Quadrants5.Tup) (C c : ι → ℝ) (hC : ∀ i ∈ I, 0 ≤ C i)
    (hc : ∀ i ∈ I, 0.0005 ≤ c i)
    (hBad : ∀ i ∈ I, ((Bad i).card : ℝ) ≤ C i * X ^ (-(c i * δ)) * D11Section5.vol D m n)
    (Bad₂ : Finset D11Quadrants5.Tup) (C₂ Λ C₂' : ℝ) (hC₂ : 0 ≤ C₂) (hΛ : 0 ≤ Λ) (hC₂' : 0 ≤ C₂')
    (hBad₂ : ((Bad₂.card : ℕ) : ℝ) ≤
      (C₂ * Λ * (2 : ℝ) ^ (-ρ₁) + C₂' * X ^ (-(1.9 * δ))) * D11Section5.vol D m n)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hgood : ∀ τ ∈ 𝒯, (∀ i ∈ I, τ ∉ Bad i) → τ ∉ Bad₂ →
      S τ ≤ T * (C₀ * g ^ (-(ρ₁ / 2 ^ (s + 2)))))
    {D₁ D₂ g₀ M K : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hg₀ : 0 < g₀) (hM : 0 ≤ M)
    (hT : T ≤ M / (g₀ * D₁ * D₂ ^ 2)) (hmm : mmin = D₁ * g₀) (hDc : (D.card : ℝ) ≤ D₁ * D₂ ^ 2)
    (hn1 : (n : ℝ) + 1 ≤ 2 * K) (hn : (n : ℝ) ≤ K) (hMK : M * K ≤ X) :
    D₁ * M * ∑ τ ∈ 𝒯, S τ ≤
      6 * (∑ i ∈ I, C i + C₂' + A * (C₂ * Λ + C₀)) * X ^ (2 - 2 * etaII' g δ η) / g₀ ^ 2 := by
  have hmpos : ∀ d ∈ D, 0 < m d := fun d hd => by
    have := lt_of_lt_of_le hmmin (hm d hd); exact_mod_cast this
  have hV : (𝒯.card : ℝ) ≤ D11Section5.vol D m n :=
    le_trans (by exact_mod_cast card_le_card h𝒯) (D11Section5.card_boxT_le D m K₀ n hmpos)
  have hAs := offdiag_assembly' 𝒯 S T (D11Section5.vol D m n) hT0 hST hV s hX hg hδ hη hs hA
    hrate I Bad C c hC hc hBad Bad₂ C₂ Λ C₂' hC₂ hΛ hC₂' hBad₂ C₀ hC₀ hgood
  set Sc := ∑ i ∈ I, C i + C₂' + A * (C₂ * Λ + C₀)
  have hSc0 : 0 ≤ Sc := by
    have := sum_nonneg hC
    have : 0 ≤ A * (C₂ * Λ + C₀) := by
      apply mul_nonneg (by linarith); exact add_nonneg (mul_nonneg hC₂ hΛ) hC₀
    linarith
  set E := X ^ (-(2 * etaII' g δ η))
  have hE0 : 0 ≤ E := by positivity
  have hvl := D11Section5.vol_le D m n mmin hmmin hm hnm
  rw [hmm] at hvl
  have htriv := D11Section5.trivial_size hD₁ hD₂ hg₀ hM hT0 (by positivity) (by positivity) hT hvl
    hDc hn1 hn
  have hX0 : 0 < X := by linarith
  have hMK2 : (M * K) ^ 2 ≤ X ^ (2 : ℝ) := by
    rw [Real.rpow_two]; exact pow_le_pow_left₀ (mul_nonneg hM (le_trans (by positivity) hn)) hMK 2
  have hsplit : X ^ (2 - 2 * etaII' g δ η) = X ^ (2 : ℝ) * E := by
    rw [← Real.rpow_add hX0]; ring_nf
  calc D₁ * M * ∑ τ ∈ 𝒯, S τ ≤ D₁ * M * (Sc * E * T * D11Section5.vol D m n) := by
        gcongr
    _ = Sc * E * (D₁ * M * T * D11Section5.vol D m n) := by ring
    _ ≤ Sc * E * (6 * (M * K) ^ 2 / g₀ ^ 2) := by gcongr
    _ ≤ Sc * E * (6 * X ^ (2 : ℝ) / g₀ ^ 2) := by gcongr
    _ = 6 * Sc * X ^ (2 - 2 * etaII' g δ η) / g₀ ^ 2 := by rw [hsplit]; ring

end

end D11Section5Fix
end DigitSums

#print axioms DigitSums.D11Section5Fix.etaII'_pos
#print axioms DigitSums.D11Section5Fix.smax_eps
#print axioms DigitSums.D11Section5Fix.etaII'_eq_etaII
#print axioms DigitSums.D11Section5Fix.etaII'_eq_log_branch
#print axioms DigitSums.D11Section5Fix.etaII'_le_etaII
#print axioms DigitSums.D11Section5Fix.bad_sets_vs_etaII'
#print axioms DigitSums.D11Section5Fix.rpow_le_etaII'
#print axioms DigitSums.D11Section5Fix.offdiag_exponents'
#print axioms DigitSums.D11Section5Fix.two_etaII'_le_rooted
#print axioms DigitSums.D11Section5Fix.two_etaII'_le_twobad
#print axioms DigitSums.D11Section5Fix.twobad_le_rooted
#print axioms DigitSums.D11Section5Fix.rate_of_rho1
#print axioms DigitSums.D11Section5Fix.rate_from_floors
#print axioms DigitSums.D11Section5Fix.rooted_le
#print axioms DigitSums.D11Section5Fix.twobad_le
#print axioms DigitSums.D11Section5Fix.offdiag_assembly'
#print axioms DigitSums.D11Section5Fix.offdiag_box_total'
