import DigitSums.D5RplusThm
import DigitSums.Inputs

/-!
# D5, Theorem `thm:e2c-Rplus` (Theorem R⁺), the asymptotic step

Paper (staged): `notes/round4-2026-11-25/papers-staging/D5-prime-plus-integer/
prime_plus_integer_every_n.tex`, Section `sec:e2c-ends`, proof of Theorem `thm:e2c-Rplus` (the
last paragraph: "Every subtracted term is `o(X/√L)` … uniformly in `A ≤ L^{1/4}/log₂L`").

`D5RplusThm.theoremRplus_core` gives the theorem for one `n` from an explicit inequality. Here the
parameters are chosen as functions of `L` alone, with the worst case `A_max = ⌊L^{1/4}/log L⌋`
(note `L^{1/4}/log₂ L ≤ L^{1/4}/log L`): `w = 2A_max + r₀T`, `Φ = w + log L`,
`η = K₂ √(Φ/L)` (the paper's `γ₁`, up to the constant), `K = ⌈C_K Φ⌉ + 1`,
`μ₀ = ⌈C_μ Φ log L⌉ + T + 8`, `μ = 8^j μ₀`. The proof uses `A` only through `|W| ≤ 2A + r₀T ≤ w`,
`A ≤ q₀`, `A ≤ μ`, `A + T ≤ λ₀`, so a bound uniform in `A` is a bound in `L` alone. The binding
error is `240π η² μ X`: `η²μ√L = O(1/log L)`, which tends to `0` only because `A ≤ L^{1/4}/log L`.
-/

namespace DigitSums
namespace D5RplusThm2

open Filter Topology Real Finset ArithmeticFunction
open DigitSums.D5RplusThm

/-! ## The simplified bound and its comparison with `LBRp` -/

/-- The simplified lower bound, in terms of `L`, `μ`, `w ≥ |W|`, `wm ≥ |W_mid|`, `r₀ ≥ r` and
`ℓ_min ≤ ℓ′`. -/
noncomputable def LBSp (L T μ q₀ K w wm r₀ ℓmin n : ℕ) (η B c₁ K₁ C c₄ : ℝ) : ℝ :=
  (1 - 2 * ((w + 2 * μ : ℕ) : ℝ) * (((w + 2 * μ : ℕ) : ℝ) + 1) / ℓmin) / Real.sqrt (2 * L + 2) *
      (2 * ((2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T))) -
    2 ^ w * (1 + 2 ^ q₀ * EJq L C c₄) -
    (4 * η + 2 / ((2 ^ L : ℕ) : ℝ)) * (4 * Real.pi * η * (2 * μ) * (6 * 2 ^ L) +
      2 ^ w * (L + E12p L (L - μ) wm L q₀ K η B + L * Real.log 2) +
      4 * (2 * Real.pi ^ 2 * η ^ 2 * L * Real.exp 1 / K) ^ K * (6 * 2 ^ L)) -
    2 ^ w * ELp L wm n c₁ K₁ η -
    Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓmin)) * (6 * 2 ^ L)

theorem E12p_mono {L lam0 wl w ℓ ℓ' q₀ K : ℕ} {η B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B) (hw : wl ≤ w)
    (hℓ : ℓ ≤ ℓ') : E12p L lam0 wl ℓ q₀ K η B ≤ E12p L lam0 w ℓ' q₀ K η B := by
  unfold E12p
  have hbase : (1 : ℝ) ≤ (L : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) L; linarith
  have hp : ((L : ℝ) + 2) ^ (wl + 1) ≤ ((L : ℝ) + 2) ^ (w + 1) :=
    pow_le_pow_right₀ hbase (by omega)
  have hz0 : 0 ≤ 2 * Real.pi * (2 * η) * ((ℓ : ℝ) * ((lam0 : ℕ) + 2)) := by positivity
  have hz : 2 * Real.pi * (2 * η) * ((ℓ : ℝ) * ((lam0 : ℕ) + 2)) ≤
      2 * Real.pi * (2 * η) * ((ℓ' : ℝ) * ((lam0 : ℕ) + 2)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hℓ
  have hs : ∑ k ∈ range (2 * K), (2 * Real.pi * (2 * η) * ((ℓ : ℝ) * ((lam0 : ℕ) + 2))) ^ k /
      (k.factorial : ℝ) ≤ ∑ k ∈ range (2 * K), (2 * Real.pi * (2 * η) * ((ℓ' : ℝ) *
        ((lam0 : ℕ) + 2))) ^ k / (k.factorial : ℝ) :=
    sum_le_sum fun k _ => div_le_div_of_nonneg_right (pow_le_pow_left₀ hz0 hz k)
      (Nat.cast_nonneg _)
  have hq := div_le_div_of_nonneg_right (pow_le_pow_left₀ hz0 hz (2 * K))
    (Nat.cast_nonneg (α := ℝ) (2 * K).factorial)
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hp hs (by positivity) (by positivity)) hB
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul hp hq (by positivity) (by positivity)) hB
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)

theorem ELp_nonneg {L wm n : ℕ} {c₁ K₁ η : ℝ} (hK₁ : 0 ≤ K₁) (hn : 2 ≤ n) :
    0 ≤ ELp L wm n c₁ K₁ η := by
  unfold ELp
  have : (0 : ℝ) ≤ Real.log (n - 1 : ℕ) := Real.log_nonneg (by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this)
  positivity

theorem ELp_mono {L wm wm' n : ℕ} {c₁ K₁ η : ℝ} (hK₁ : 0 ≤ K₁) (hn : 2 ≤ n) (hw : wm' ≤ wm) :
    ELp L wm' n c₁ K₁ η ≤ ELp L wm n c₁ K₁ η := by
  unfold ELp
  apply mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
    (by omega))
  have : (0 : ℝ) ≤ Real.log (n - 1 : ℕ) := Real.log_nonneg (by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this)
  positivity

/-- `LBSp ≤ LBRp` under `|W| ≤ w`, `|W_mid| ≤ wm`, `ℓ_min ≤ ℓ ≤ L`, `r ≤ r₀`. -/
theorem LBSp_le_LBRp {L T μ q₀ K wc wm' w wm ℓ ℓmin r r₀ n : ℕ} {η B c₁ K₁ C c₄ : ℝ}
    (hwc : wc ≤ w) (hwm : wm' ≤ wm) (hℓmin : 1 ≤ ℓmin) (hℓ1 : ℓmin ≤ ℓ) (hℓL : ℓ ≤ L)
    (hr : r ≤ r₀) (hK : 1 ≤ K) (hη : 0 ≤ η) (hB : 0 ≤ B) (hK₁ : 0 ≤ K₁) (hC : 0 ≤ C)
    (hn : 2 ≤ n)
    (hnum : 0 ≤ 1 - 2 * ((w + 2 * μ : ℕ) : ℝ) * (((w + 2 * μ : ℕ) : ℝ) + 1) / ℓmin)
    (hg : 0 ≤ (2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T)) :
    LBSp L T μ q₀ K w wm r₀ ℓmin n η B c₁ K₁ C c₄ ≤
      LBRp L T μ q₀ K wc wm' ℓ r n η (Real.sqrt (8 * K / ℓ)) B c₁ K₁ C c₄ := by
  unfold LBSp LBRp
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓmin.trans hℓ1
  have hℓminR : (1 : ℝ) ≤ ℓmin := by exact_mod_cast hℓmin
  have hℓ1R : (ℓmin : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
  have hℓLR : (ℓ : ℝ) ≤ L := by exact_mod_cast hℓL
  have hsS' : ((wc + 2 * μ : ℕ) : ℝ) ≤ ((w + 2 * μ : ℕ) : ℝ) := by
    exact_mod_cast (by omega : wc + 2 * μ ≤ w + 2 * μ)
  set S : ℝ := ((w + 2 * μ : ℕ) : ℝ)
  set s0 : ℝ := ((wc + 2 * μ : ℕ) : ℝ)
  have hsS : s0 ≤ S := hsS'
  have hs0 : 0 ≤ s0 := Nat.cast_nonneg _
  have hnumA : 1 - 2 * S * (S + 1) / ℓmin ≤ 1 - 2 * s0 * (s0 + 1) / ℓ := by
    have : 2 * s0 * (s0 + 1) / ℓ ≤ 2 * S * (S + 1) / ℓmin := by
      calc 2 * s0 * (s0 + 1) / ℓ ≤ 2 * S * (S + 1) / ℓ :=
            div_le_div_of_nonneg_right (by nlinarith) (by linarith)
        _ ≤ 2 * S * (S + 1) / ℓmin := div_le_div_of_nonneg_left (by positivity) (by linarith) hℓ1R
    linarith
  have hsqA : Real.sqrt (2 * ℓ + 2) ≤ Real.sqrt (2 * L + 2) := Real.sqrt_le_sqrt (by linarith)
  have hsq1 : 1 ≤ Real.sqrt (2 * ℓ + 2) := Real.one_le_sqrt.2 (by linarith)
  have hcmS : (1 - 2 * S * (S + 1) / ℓmin) / Real.sqrt (2 * L + 2) ≤
      (1 - 2 * s0 * (s0 + 1) / ℓ) / Real.sqrt (2 * ℓ + 2) :=
    div_le_div₀ (by linarith) hnumA (by linarith) hsqA
  have hcm1 : (1 - 2 * s0 * (s0 + 1) / ℓ) / Real.sqrt (2 * ℓ + 2) ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : 0 ≤ 2 * s0 * (s0 + 1) / ℓ := by positivity
    linarith
  have hcmS0 : 0 ≤ (1 - 2 * S * (S + 1) / ℓmin) / Real.sqrt (2 * L + 2) := by positivity
  have hgr : (2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T) ≤ (2 : ℝ) ^ L / 16 - r * 2 ^ (L - T) := by
    have : (r : ℝ) ≤ r₀ := by exact_mod_cast hr
    have := mul_le_mul_of_nonneg_right this (pow_pos (two_pos (α := ℝ)) (L - T)).le
    linarith
  have hEJ : 0 ≤ EJq L C c₄ := by unfold EJq; positivity
  have hpw : (2 : ℝ) ^ wc ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) hwc
  have ha : 0 ≤ 1 + 2 ^ q₀ * EJq L C c₄ := by positivity
  have hM1 := mul_le_mul hcmS (mul_le_mul_of_nonneg_left hgr (by norm_num : (0 : ℝ) ≤ 2))
    (by positivity) (le_trans hcmS0 hcmS)
  have hM2 : (1 - 2 * s0 * (s0 + 1) / ℓ) / Real.sqrt (2 * ℓ + 2) *
      (2 ^ wc * (1 + 2 ^ q₀ * EJq L C c₄)) ≤ 2 ^ w * (1 + 2 ^ q₀ * EJq L C c₄) := by
    calc _ ≤ 1 * (2 ^ wc * (1 + 2 ^ q₀ * EJq L C c₄)) :=
          mul_le_mul_of_nonneg_right hcm1 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hpw ha
  have hf0 : 0 ≤ 4 * η + 2 / ((2 ^ L : ℕ) : ℝ) := by positivity
  have hE12 := E12p_mono (L := L) (lam0 := L - μ) (q₀ := q₀) (K := K) hη hB hwm hℓL
  have hE3 := E3q_le (ℓ := ℓ) (K := K) (by omega) hK η
  have hE3' : (2 * Real.pi ^ 2 * η ^ 2 * ℓ * Real.exp 1 / K) ^ K ≤
      (2 * Real.pi ^ 2 * η ^ 2 * L * Real.exp 1 / K) ^ K := by
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 0 ≤ 2 * Real.pi ^ 2 * η ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓLR this) (Real.exp_pos 1).le
  have hE12a : 0 ≤ E12p L (L - μ) wm' ℓ q₀ K η B := by unfold E12p; positivity
  have hE3a : 0 ≤ E3q ℓ K η (Real.sqrt (8 * K / ℓ)) := by unfold E3q; positivity
  have hF : 4 * Real.pi * η * (2 * μ) * (6 * 2 ^ L) +
      2 ^ wc * (L + E12p L (L - μ) wm' ℓ q₀ K η B + L * Real.log 2) +
      4 * E3q ℓ K η (Real.sqrt (8 * K / ℓ)) * (6 * 2 ^ L) ≤
      4 * Real.pi * η * (2 * μ) * (6 * 2 ^ L) +
      2 ^ w * (L + E12p L (L - μ) wm L q₀ K η B + L * Real.log 2) +
      4 * (2 * Real.pi ^ 2 * η ^ 2 * L * Real.exp 1 / K) ^ K * (6 * 2 ^ L) := by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have t1 : 2 ^ wc * (L + E12p L (L - μ) wm' ℓ q₀ K η B + L * Real.log 2) ≤
        2 ^ w * (L + E12p L (L - μ) wm L q₀ K η B + L * Real.log 2) :=
      mul_le_mul hpw (by linarith) (by positivity) (by positivity)
    have t2 : 4 * E3q ℓ K η (Real.sqrt (8 * K / ℓ)) * (6 * 2 ^ L) ≤
        4 * (2 * Real.pi ^ 2 * η ^ 2 * L * Real.exp 1 / K) ^ K * (6 * 2 ^ L) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hFF := mul_le_mul_of_nonneg_left hF hf0
  have hEL := ELp_mono (L := L) (c₁ := c₁) (η := η) hK₁ hn hwm
  have hEL0 := ELp_nonneg (L := L) (wm := wm') (c₁ := c₁) (η := η) hK₁ hn
  have hEL' := mul_le_mul hpw hEL hEL0 (by positivity)
  have hexp : Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓ)) ≤ Real.exp (-(Real.pi ^ 2 * η ^ 2 * ℓmin)) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg (Real.pi * η)])
  have hT' := mul_le_mul_of_nonneg_right hexp (by positivity : (0 : ℝ) ≤ 6 * 2 ^ L)
  linarith

/-- **The final inequality for one `L`**: when the seven errors are each at most
`0.0004 · 2^L/√L`, the bound `LBSp` is at least `2^L/(12√L)` plus the prime powers. -/
theorem LBSp_ge {L T w wm r₀ n μ q₀ K : ℕ} {c₁ K₁ C c₄ B η : ℝ}
    (hT : 1024 * r₀ ≤ 2 ^ T) (hTL : T ≤ L) (hL : 1000 ≤ L)
    (hδ : 2 * ((w + 2 * μ : ℕ) : ℝ) * (((w + 2 * μ : ℕ) : ℝ) + 1) /
      ((L - 2 * μ - 2 * w : ℕ) : ℝ) ≤ 1 / 500)
    (hη0 : 0 ≤ η) (hf5 : 2 / ((2 ^ L : ℕ) : ℝ) ≤ η) (hf1 : 5 * η ≤ 1)
    (e1 : (2 : ℝ) ^ w * (1 + 2 ^ q₀ * EJq L C c₄) ≤ 0.0004 * (2 ^ L / Real.sqrt L))
    (e2 : 5 * η * (4 * Real.pi * η * (2 * μ) * (6 * 2 ^ L)) ≤ 0.0004 * (2 ^ L / Real.sqrt L))
    (e3 : (2 : ℝ) ^ w * (L + E12p L (L - μ) wm L q₀ K η B + L * Real.log 2) ≤
      0.0004 * (2 ^ L / Real.sqrt L))
    (e4 : 4 * (2 * Real.pi ^ 2 * η ^ 2 * L * Real.exp 1 / K) ^ K * (6 * 2 ^ L) ≤
      0.0004 * (2 ^ L / Real.sqrt L))
    (e5 : 2 ^ w * ELp L wm n c₁ K₁ η ≤ 0.0004 * (2 ^ L / Real.sqrt L))
    (e6 : Real.exp (-(Real.pi ^ 2 * η ^ 2 * ((L - 2 * μ - 2 * w : ℕ) : ℝ))) * (6 * 2 ^ L) ≤
      0.0004 * (2 ^ L / Real.sqrt L))
    (e7 : Real.sqrt (2 ^ L) * L * L ≤ 0.0004 * (2 ^ L / Real.sqrt L))
    (hE12 : 0 ≤ E12p L (L - μ) wm L q₀ K η B) (hK : 1 ≤ K)
    (hn3 : 3 ≤ n) (hnX : n < 2 ^ L) :
    (2 : ℝ) ^ L / (12 * Real.sqrt L) +
        Real.sqrt (n - 1 : ℕ) * Nat.log 2 (n - 1) * Real.log (n - 1 : ℕ) ≤
      LBSp L T μ q₀ K w wm r₀ (L - 2 * μ - 2 * w) n η B c₁ K₁ C c₄ := by
  have hLR : (1000 : ℝ) ≤ L := by exact_mod_cast hL
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hY : 0 ≤ (2 : ℝ) ^ L / Real.sqrt L := by positivity
  have hmain := main_term_lower (L := L) (T := T) (r₀ := r₀) hT hTL hL (by positivity) hδ
  have hPP := PP_le (L := L) (by omega) hnX
  have hY12 : (2 : ℝ) ^ L / (12 * Real.sqrt L) = 1 / 12 * (2 ^ L / Real.sqrt L) := by
    field_simp
  unfold LBSp
  set f := 4 * η + 2 / ((2 ^ L : ℕ) : ℝ)
  have hf5' : f ≤ 5 * η := by simp only [f]; linarith
  have hf1' : f ≤ 1 := by linarith
  have hf0 : 0 ≤ f := by positivity
  set A2 := 4 * Real.pi * η * (2 * (μ : ℝ)) * (6 * 2 ^ L)
  set A3 := (2 : ℝ) ^ w * (L + E12p L (L - μ) wm L q₀ K η B + L * Real.log 2)
  set A4 := 4 * (2 * Real.pi ^ 2 * η ^ 2 * L * Real.exp 1 / K) ^ K * (6 * 2 ^ L)
  have hA2 : 0 ≤ A2 := by positivity
  have hA3 : 0 ≤ A3 := by positivity
  have hA4 : 0 ≤ A4 := by positivity
  have t2 : f * A2 ≤ 5 * η * A2 := mul_le_mul_of_nonneg_right hf5' hA2
  have t3 : f * A3 ≤ A3 := mul_le_of_le_one_left hA3 hf1'
  have t4 : f * A4 ≤ A4 := mul_le_of_le_one_left hA4 hf1'
  have hfsum : f * (A2 + A3 + A4) = f * A2 + f * A3 + f * A4 := by ring
  rw [hY12, hfsum]
  linarith

/-! ## The parameters, as functions of `L` -/

/-- `L^{1/4}`. -/
noncomputable def tq (L : ℕ) : ℝ := (L : ℝ) ^ ((1 : ℝ) / 4)

/-- `A_max = ⌊L^{1/4}/log L⌋`. -/
noncomputable def aF (L : ℕ) : ℕ := ⌊tq L / Real.log L⌋₊

/-- `w = 2 A_max + w₀` (with `w₀ = r₀ T`). -/
noncomputable def wF (w0 L : ℕ) : ℕ := 2 * aF L + w0

/-- `Φ = w + log L`. -/
noncomputable def PhiF (w0 L : ℕ) : ℝ := (wF w0 L : ℝ) + Real.log L

/-- `η = K₂ √(Φ/L)` (the paper's `γ₁ = ((w₀ + (r₀+6)log₂L)/(4c₁L))^{1/2}`, up to the constant). -/
noncomputable def etaP (K₂ : ℝ) (w0 L : ℕ) : ℝ := K₂ * Real.sqrt (PhiF w0 L / L)

/-- `K = ⌈C_K Φ⌉ + 1`. -/
noncomputable def KP (CK : ℝ) (w0 L : ℕ) : ℕ := ⌈CK * PhiF w0 L⌉₊ + 1

/-- `μ = 8^j (⌈C_μ Φ log L⌉ + T + 8)`. -/
noncomputable def muP (Cμ : ℝ) (w0 T j L : ℕ) : ℕ :=
  8 ^ j * (⌈Cμ * PhiF w0 L * Real.log L⌉₊ + T + 8)

theorem tq_nonneg (L : ℕ) : 0 ≤ tq L := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem tq_sq (L : ℕ) : tq L ^ 2 = Real.sqrt L := by
  unfold tq
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Real.sqrt_eq_rpow]
  norm_num

theorem tendsto_tq : Tendsto tq atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop

theorem log_le_PhiF (w0 L : ℕ) : Real.log L ≤ PhiF w0 L := by
  unfold PhiF; have := Nat.cast_nonneg (α := ℝ) (wF w0 L); linarith

theorem wF_le_PhiF {w0 L : ℕ} (hL : 1 ≤ L) : (wF w0 L : ℝ) ≤ PhiF w0 L := by
  unfold PhiF; have := Real.log_nonneg (show (1 : ℝ) ≤ L by exact_mod_cast hL); linarith

theorem aF_mul_log {L : ℕ} (hL : 2 ≤ L) : (aF L : ℝ) * Real.log L ≤ tq L := by
  have hlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
  have h := Nat.floor_le (div_nonneg (tq_nonneg L) hlog.le)
  unfold aF
  rwa [le_div_iff₀ hlog] at h

/-- `tq ≤ δ √L` eventually. -/
theorem ev_tq_le_sqrt {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ L : ℕ in atTop, tq L ≤ δ * Real.sqrt L := by
  filter_upwards [tendsto_tq.eventually_ge_atTop (1 / δ)] with L h
  rw [← tq_sq]
  have h0 := tq_nonneg L
  have : 1 ≤ δ * tq L := by rwa [div_le_iff₀' hδ] at h
  nlinarith

/-- `(log L)^r ≤ δ L^{1/4}` eventually. -/
theorem ev_logpow_le_tq (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, Real.log L ^ r ≤ δ * tq L := by
  filter_upwards [eventually_le_of_tendsto_zero (tendsto_logrpow_div_rpow r (s := 1 / 4)
    (by norm_num)) hδ, eventually_ge_atTop 1] with L h hL
  have hpos : 0 < tq L := Real.rpow_pos_of_pos (by exact_mod_cast hL) _
  rw [Real.rpow_natCast] at h
  unfold tq at hpos ⊢
  rw [div_le_iff₀ hpos] at h
  linarith

/-- `Φ log L ≤ 3 L^{1/4}` and `Φ ≤ 3 L^{1/4}` eventually. -/
theorem ev_Phi (w0 : ℕ) : ∀ᶠ L : ℕ in atTop,
    PhiF w0 L * Real.log L ≤ 3 * tq L ∧ PhiF w0 L ≤ 3 * tq L ∧ 1 ≤ Real.log L := by
  filter_upwards [ev_logpow_le_tq 2 (by norm_num : (0 : ℝ) < 1 / 2),
    ev_logpow_le_tq 1 (by positivity : (0 : ℝ) < 1 / (2 * (w0 + 1))),
    eventually_ge_atTop 3] with L h2 h1 hL
  have hu := one_le_log_of_three_le hL
  have ha := aF_mul_log (by omega : 2 ≤ L)
  have ht := tq_nonneg L
  have hPL : PhiF w0 L * Real.log L ≤ 3 * tq L := by
    unfold PhiF wF
    push_cast
    rw [pow_one] at h1
    have : (w0 : ℝ) * Real.log L ≤ tq L / 2 := by
      have hw : (0 : ℝ) ≤ w0 := Nat.cast_nonneg _
      have e : (w0 : ℝ) * (1 / (2 * (w0 + 1)) * tq L) ≤ tq L / 2 := by
        rw [show (w0 : ℝ) * (1 / (2 * (w0 + 1)) * tq L) = (w0 / (w0 + 1)) * (tq L / 2) by
          field_simp]
        have : (w0 : ℝ) / (w0 + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        nlinarith
      nlinarith
    nlinarith
  refine ⟨hPL, ?_, hu⟩
  have h0 : 0 ≤ PhiF w0 L := le_trans (by linarith) (log_le_PhiF w0 L)
  nlinarith

/-- **The size of the parameters**: `w, Φ ≤ 3 L^{1/4} + w₀`, `μ ≤ 8^j (3C_μ L^{1/4} + T + 9)`,
`K ≤ 3C_K L^{1/4} + 2`, eventually. -/
theorem ev_sizes (w0 T j : ℕ) {Cμ CK : ℝ} (hCμ : 0 ≤ Cμ) (hCK : 0 ≤ CK) :
    ∀ᶠ L : ℕ in atTop,
      (wF w0 L : ℝ) ≤ 3 * tq L ∧
      (muP Cμ w0 T j L : ℝ) ≤ 8 ^ j * (3 * Cμ * tq L + T + 9) ∧
      (KP CK w0 L : ℝ) ≤ 3 * CK * tq L + 2 ∧
      CK * PhiF w0 L * Real.log L ≤ 3 * CK * tq L := by
  filter_upwards [ev_Phi w0, eventually_ge_atTop 1] with L ⟨h1, h2, hu⟩ hL
  have hw := wF_le_PhiF (w0 := w0) hL
  have hP0 : 0 ≤ PhiF w0 L := le_trans (by linarith) (log_le_PhiF w0 L)
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · unfold muP
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ Cμ * PhiF w0 L * Real.log L)
    have : Cμ * PhiF w0 L * Real.log L ≤ 3 * Cμ * tq L := by
      rw [mul_assoc]; nlinarith
    push_cast
    have : (0 : ℝ) ≤ 8 ^ j := by positivity
    nlinarith
  · unfold KP
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ CK * PhiF w0 L)
    push_cast
    nlinarith
  · rw [mul_assoc]; nlinarith

/-! ## Generic eventual bounds -/

/-- `A e^{a L^{1/4}} L^k e^{-c√L} ≤ ε` eventually. -/
theorem GQ (A a c ε : ℝ) (k : ℕ) (hA : 0 ≤ A) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop,
      A * Real.exp (a * tq L) * (L : ℝ) ^ k * Real.exp (-(c * Real.sqrt L)) ≤ ε := by
  have hlim : Tendsto (fun L : ℕ => A * Real.exp (a ^ 2 / c) *
      Real.exp (-((c / 2) * Real.sqrt L))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ => (c / 2) * Real.sqrt L) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_sqrt_natCast
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (A * Real.exp (a ^ 2 / c))
    simpa [Function.comp_def] using h2
  filter_upwards [eventually_le_of_tendsto_zero hlim hε,
    eventually_logpow_div_sqrt 1 (by positivity : (0 : ℝ) < c / (4 * (k + 1))),
    eventually_ge_atTop 1] with L h hlog hL
  have hsq := Real.sqrt_pos.2 (show (0 : ℝ) < L by exact_mod_cast hL)
  rw [pow_one, div_le_iff₀ hsq] at hlog
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hk : (k : ℝ) * Real.log L ≤ c / 4 * Real.sqrt L := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have e : (k : ℝ) * (c / (4 * (k + 1)) * Real.sqrt L) ≤ c / 4 * Real.sqrt L := by
      rw [show (k : ℝ) * (c / (4 * (k + 1)) * Real.sqrt L) = (k / (k + 1)) * (c / 4 * Real.sqrt L)
        by field_simp]
      have : (k : ℝ) / (k + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have : 0 ≤ c / 4 * Real.sqrt L := by positivity
      nlinarith
    nlinarith
  have hq : a * tq L ≤ c / 4 * Real.sqrt L + a ^ 2 / c := by
    rw [← tq_sq]
    have e : c / 4 * tq L ^ 2 + a ^ 2 / c - a * tq L = c / 4 * (tq L - 2 * a / c) ^ 2 := by
      field_simp; ring
    have : 0 ≤ c / 4 * (tq L - 2 * a / c) ^ 2 := by positivity
    linarith
  rw [natCast_pow_eq_exp hL]
  calc A * Real.exp (a * tq L) * Real.exp (k * Real.log L) * Real.exp (-(c * Real.sqrt L))
      = A * Real.exp (a * tq L + k * Real.log L - c * Real.sqrt L) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
    _ ≤ A * Real.exp (a ^ 2 / c + -((c / 2) * Real.sqrt L)) := by
        apply mul_le_mul_of_nonneg_left _ hA
        exact Real.exp_le_exp.2 (by linarith)
    _ = A * Real.exp (a ^ 2 / c) * Real.exp (-((c / 2) * Real.sqrt L)) := by
        rw [Real.exp_add]; ring
    _ ≤ ε := h

/-- `A e^{-(log L)² + k log L} ≤ ε` eventually. -/
theorem GLexp (A k ε : ℝ) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, A * Real.exp (-(Real.log L ^ 2) + k * Real.log L) ≤ ε := by
  have hlog : Tendsto (fun L : ℕ => Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (k + 1), eventually_ge_atTop (⌈A / ε⌉₊ + 1)]
    with L h1 h2
  have hL : (0 : ℝ) < L := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast (le_trans (by omega) h2)
    linarith
  have h0 : 0 ≤ Real.log L := Real.log_nonneg (by
    have : (1 : ℝ) ≤ L := by exact_mod_cast (le_trans (by omega) h2)
    exact this)
  have hx : -(Real.log L ^ 2) + k * Real.log L ≤ -Real.log L := by
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  have hAL : A / ε < L := by
    have := Nat.le_ceil (A / ε)
    have : ((⌈A / ε⌉₊ + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast h2
    push_cast at this; linarith
  calc A * Real.exp (-(Real.log L ^ 2) + k * Real.log L) ≤ A * Real.exp (-Real.log L) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hx) hA
    _ = A / L := by rw [Real.exp_neg, Real.exp_log hL]; ring
    _ ≤ ε := by rw [div_le_iff₀ hL]; rw [div_lt_iff₀ hε] at hAL; linarith

/-! ## The parameters: exact facts -/

theorem PhiF_nonneg {w0 L : ℕ} (hL : 1 ≤ L) : 0 ≤ PhiF w0 L :=
  le_trans (Real.log_nonneg (by exact_mod_cast hL)) (log_le_PhiF w0 L)

theorem etaP_sq {K₂ : ℝ} {w0 L : ℕ} (hL : 1 ≤ L) :
    etaP K₂ w0 L ^ 2 = K₂ ^ 2 * (PhiF w0 L / L) := by
  unfold etaP
  rw [mul_pow, Real.sq_sqrt (div_nonneg (PhiF_nonneg hL) (Nat.cast_nonneg _))]

theorem etaP_eq {K₂ : ℝ} {w0 L : ℕ} (hL : 2 ≤ L) :
    etaP K₂ w0 L = (K₂ * Real.sqrt (PhiF w0 L / Real.log L)) * Real.sqrt (Real.log L / L) := by
  have hlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
  have h2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  unfold etaP
  rw [mul_assoc, ← Real.sqrt_mul (div_nonneg (PhiF_nonneg (by omega)) hlog.le)]
  congr 2
  field_simp

theorem etaP_nonneg {K₂ : ℝ} (hK₂ : 0 ≤ K₂) (w0 L : ℕ) : 0 ≤ etaP K₂ w0 L :=
  mul_nonneg hK₂ (Real.sqrt_nonneg _)

theorem etaF_le_etaP {K₂ : ℝ} (hK₂ : 0 ≤ K₂) (w0 L : ℕ) : etaF K₂ L ≤ etaP K₂ w0 L := by
  unfold etaF etaP
  apply mul_le_mul_of_nonneg_left _ hK₂
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_right (log_le_PhiF w0 L) (Nat.cast_nonneg _)

/-- The fine bound `μ ≤ 8^j (C_μ Φ log L + T + 9)`, and `μ ≥ C_μ Φ log L`. -/
theorem muP_bounds {Cμ : ℝ} (hCμ : 0 ≤ Cμ) {w0 T j L : ℕ} (hL : 1 ≤ L) :
    (muP Cμ w0 T j L : ℝ) ≤ 8 ^ j * (Cμ * PhiF w0 L * Real.log L + T + 9) ∧
    Cμ * PhiF w0 L * Real.log L ≤ muP Cμ w0 T j L ∧ T + 8 ≤ muP Cμ w0 T j L := by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hP := PhiF_nonneg (w0 := w0) hL
  have h0 : 0 ≤ Cμ * PhiF w0 L * Real.log L := by positivity
  have hc := Nat.ceil_lt_add_one h0
  have hc' := Nat.le_ceil (Cμ * PhiF w0 L * Real.log L)
  have h8 : (1 : ℝ) ≤ 8 ^ j := one_le_pow₀ (by norm_num)
  have hm : ⌈Cμ * PhiF w0 L * Real.log L⌉₊ + T + 8 ≤ muP Cμ w0 T j L := by
    unfold muP; exact Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨?_, ?_, by omega⟩
  · unfold muP; push_cast; nlinarith
  · have : ((⌈Cμ * PhiF w0 L * Real.log L⌉₊ + T + 8 : ℕ) : ℝ) ≤ muP Cμ w0 T j L := by
      exact_mod_cast hm
    push_cast at this; linarith [Nat.cast_nonneg (α := ℝ) T]

theorem pow2_le_exp {m : ℕ} {x : ℝ} (h : (m : ℝ) ≤ x) :
    (2 : ℝ) ^ m ≤ Real.exp (Real.log 2 * x) := by
  rw [two_pow_eq_exp]
  exact Real.exp_le_exp.2 (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])

/-! ## The errors, eventually in `L` -/

/-- **The binding error** `240π η² μ X ≤ ε X/√L` (the paper's `16.64πγ₁²μX = o(X/√L)`,
"the only place where the bound on `A` is used at full strength"). -/
theorem err_e2 (w0 T j : ℕ) {K₂ Cμ ε : ℝ} (hCμ : 0 ≤ Cμ) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, 5 * etaP K₂ w0 L * (4 * Real.pi * etaP K₂ w0 L *
      (2 * (muP Cμ w0 T j L : ℝ)) * (6 * 2 ^ L)) ≤ ε * (2 ^ L / Real.sqrt L) := by
  set D : ℝ := 240 * Real.pi * K₂ ^ 2 * 8 ^ j with hD
  have hD0 : 0 ≤ D := by positivity
  have hlog : Tendsto (fun L : ℕ => Real.log L) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ev_Phi w0, hlog.eventually_ge_atTop (2 * D * 9 * Cμ / ε + 1),
    ev_tq_le_sqrt (by positivity : (0 : ℝ) < ε / (2 * (D * 3 * (T + 9)) + 1)),
    eventually_ge_atTop 3] with L ⟨hPL, hP3, hu⟩ hlogb htq hL
  have hL1 : 1 ≤ L := by omega
  have hLR : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.2 hLR
  have hP0 := PhiF_nonneg (w0 := w0) hL1
  obtain ⟨hmu, -, -⟩ := muP_bounds (j := j) (T := T) hCμ hL1 (w0 := w0)
  have hη2 := etaP_sq (K₂ := K₂) (w0 := w0) hL1
  have ht0 := tq_nonneg L
  have hsq := tq_sq L
  set Φ := PhiF w0 L
  set μ : ℝ := ((muP Cμ w0 T j L : ℕ) : ℝ)
  set t := tq L
  -- `Φ² log L ≤ 9√L/log L`
  have hΦ : Φ ≤ 3 * t / Real.log L := by rw [le_div_iff₀ (by linarith)]; exact hPL
  have hΦ2 : Φ * (Φ * Real.log L) ≤ 9 * Real.sqrt L / Real.log L := by
    rw [← hsq]
    calc Φ * (Φ * Real.log L) ≤ (3 * t / Real.log L) * (3 * t) :=
          mul_le_mul hΦ hPL (by positivity) (by positivity)
      _ = 9 * t ^ 2 / Real.log L := by ring
  have hΦμ : Φ * μ ≤ 8 ^ j * (Cμ * (9 * Real.sqrt L / Real.log L) + (T + 9) * (3 * t)) := by
    have h8 : (0 : ℝ) ≤ 8 ^ j := by positivity
    calc Φ * μ ≤ Φ * (8 ^ j * (Cμ * Φ * Real.log L + T + 9)) := mul_le_mul_of_nonneg_left hmu hP0
      _ = 8 ^ j * (Cμ * (Φ * (Φ * Real.log L)) + (T + 9) * Φ) := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ h8
          have := mul_le_mul_of_nonneg_left hΦ2 hCμ
          have : (T + 9 : ℝ) * Φ ≤ (T + 9) * (3 * t) := mul_le_mul_of_nonneg_left hP3 (by positivity)
          linarith
  -- `D Φ μ / 8^j … ≤ ε √L`
  have hA : 240 * Real.pi * K₂ ^ 2 * (Φ * μ) ≤ ε * Real.sqrt L := by
    have e1 : D * 9 * Cμ / Real.log L ≤ ε / 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : 2 * D * 9 * Cμ / ε ≤ Real.log L := by linarith
      rw [div_le_iff₀ hε] at this; linarith
    have e2 : D * 3 * (T + 9) * t ≤ ε / 2 * Real.sqrt L := by
      have hp : 0 < 2 * (D * 3 * (T + 9)) + 1 := by positivity
      have h1 : t * (2 * (D * 3 * (T + 9)) + 1) ≤ ε * Real.sqrt L := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hp] at htq; linarith
      nlinarith [Real.sqrt_nonneg (L : ℝ)]
    calc 240 * Real.pi * K₂ ^ 2 * (Φ * μ) ≤ 240 * Real.pi * K₂ ^ 2 *
          (8 ^ j * (Cμ * (9 * Real.sqrt L / Real.log L) + (T + 9) * (3 * t))) :=
          mul_le_mul_of_nonneg_left hΦμ (by positivity)
      _ = (D * 9 * Cμ / Real.log L) * Real.sqrt L + D * 3 * (T + 9) * t := by rw [hD]; ring
      _ ≤ ε / 2 * Real.sqrt L + ε / 2 * Real.sqrt L := by
          gcongr
      _ = ε * Real.sqrt L := by ring
  calc 5 * etaP K₂ w0 L * (4 * Real.pi * etaP K₂ w0 L * (2 * μ) * (6 * 2 ^ L))
      = 240 * Real.pi * K₂ ^ 2 * (Φ * μ) * (2 ^ L / L) := by
        rw [show 5 * etaP K₂ w0 L * (4 * Real.pi * etaP K₂ w0 L * (2 * μ) * (6 * 2 ^ L)) =
          240 * Real.pi * etaP K₂ w0 L ^ 2 * μ * 2 ^ L by ring, hη2]
        field_simp
    _ ≤ ε * Real.sqrt L * (2 ^ L / L) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = ε * (2 ^ L / Real.sqrt L) := by
        have := Real.mul_self_sqrt hLR.le
        field_simp
        nlinarith

/-- `η → 0`: `η ≤ δ` eventually. -/
theorem ev_eta_small (w0 : ℕ) (K₂ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, etaP K₂ w0 L ≤ δ := by
  filter_upwards [ev_Phi w0, ev_tq_le_sqrt (by positivity : (0 : ℝ) < δ ^ 2 / (3 * K₂ ^ 2 + 1)),
    eventually_ge_atTop 1] with L hPh htq hL
  have hP3 := hPh.2.1
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hsL : Real.sqrt L ≤ L := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ L by linarith)
    have := Real.one_le_sqrt.2 hLR
    nlinarith
  have hη2 := etaP_sq (K₂ := K₂) (w0 := w0) hL
  have hP0 := PhiF_nonneg (w0 := w0) hL
  have hq : PhiF w0 L / L ≤ 3 * (δ ^ 2 / (3 * K₂ ^ 2 + 1)) := by
    rw [div_le_iff₀ (by linarith)]
    have : (0 : ℝ) ≤ δ ^ 2 / (3 * K₂ ^ 2 + 1) := by positivity
    nlinarith
  have hsq : etaP K₂ w0 L ^ 2 ≤ δ ^ 2 := by
    rw [hη2]
    calc K₂ ^ 2 * (PhiF w0 L / L) ≤ K₂ ^ 2 * (3 * (δ ^ 2 / (3 * K₂ ^ 2 + 1))) :=
          mul_le_mul_of_nonneg_left hq (sq_nonneg _)
      _ = δ ^ 2 * (3 * K₂ ^ 2 / (3 * K₂ ^ 2 + 1)) := by ring
      _ ≤ δ ^ 2 * 1 := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          rw [div_le_one (by positivity)]; linarith
      _ = δ ^ 2 := mul_one _
  by_contra hc
  push Not at hc
  nlinarith

/-- **The moment error** `4 (2π²η²Le/K)^K · 6X ≤ ε X/√L`. -/
theorem err_e4 (w0 : ℕ) {K₂ CK ε : ℝ} (hK₂ : 1 ≤ K₂)
    (hC1 : 4 * Real.pi ^ 2 * Real.exp 1 * K₂ ^ 2 ≤ CK) (hC2 : 2 ≤ CK * Real.log 2) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, 4 * (2 * Real.pi ^ 2 * etaP K₂ w0 L ^ 2 * L * Real.exp 1 /
      (KP CK w0 L)) ^ (KP CK w0 L) * (6 * 2 ^ L) ≤ ε * (2 ^ L / Real.sqrt L) := by
  filter_upwards [err_rpow (A := 24) hε (by norm_num : (1 : ℝ) / 2 < 2), eventually_ge_atTop 3]
    with L h hL
  have hlog := one_le_log_of_three_le hL
  have hP := log_le_PhiF w0 L
  have hP0 : 0 ≤ PhiF w0 L := by linarith
  have hratio : 1 ≤ PhiF w0 L / Real.log L := by rw [le_div_iff₀ (by linarith)]; linarith
  have hCK0 : 0 ≤ CK := le_trans (by positivity) hC1
  have hE := E3_small (L := L) (K := KP CK w0 L) (K₂ := K₂ * Real.sqrt (PhiF w0 L / Real.log L))
    (C := CK * (PhiF w0 L / Real.log L)) (by omega)
    (by
      unfold KP
      have := Nat.le_ceil (CK * PhiF w0 L)
      push_cast
      rw [show CK * (PhiF w0 L / Real.log L) * Real.log L = CK * PhiF w0 L by
        field_simp]
      linarith)
    (by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have := mul_le_mul_of_nonneg_right hC1 (by positivity : (0 : ℝ) ≤ PhiF w0 L / Real.log L)
      nlinarith)
    (by
      have := mul_le_mul_of_nonneg_left hratio (by positivity : (0 : ℝ) ≤ CK * Real.log 2)
      nlinarith)
  rw [← etaP_eq (by omega)] at hE
  have hX : (0 : ℝ) ≤ 6 * 2 ^ L := by positivity
  calc 4 * (2 * Real.pi ^ 2 * etaP K₂ w0 L ^ 2 * L * Real.exp 1 / (KP CK w0 L)) ^ (KP CK w0 L) *
        (6 * 2 ^ L) ≤ 4 * (L : ℝ) ^ (-2 : ℝ) * (6 * 2 ^ L) := by
        gcongr
    _ = 24 * (2 ^ L * (L : ℝ) ^ (-(2 : ℝ))) := by ring
    _ ≤ _ := h

/-- **The model tail** `e^{-π²η²ℓ_min} · 6X ≤ ε X/√L` for `ℓ_min ≥ L/2`. -/
theorem err_e6 (w0 : ℕ) {K₂ ε : ℝ} (hK₂ : 1 ≤ K₂) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ m : ℕ, (L : ℝ) / 2 ≤ m →
      Real.exp (-(Real.pi ^ 2 * etaP K₂ w0 L ^ 2 * m)) * (6 * 2 ^ L) ≤
        ε * (2 ^ L / Real.sqrt L) := by
  have hpi := Real.pi_gt_three
  have hp : 1 / 2 < Real.pi ^ 2 * K₂ ^ 2 / 2 := by
    have h1 : 1 ≤ K₂ ^ 2 := by nlinarith
    have h2 : 9 < Real.pi ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg Real.pi)
    linarith
  filter_upwards [err_rpow (A := 6) hε hp, eventually_ge_atTop 3] with L h hL m hm
  have hlog := one_le_log_of_three_le hL
  have hP := log_le_PhiF w0 L
  have hratio : 1 ≤ PhiF w0 L / Real.log L := by rw [le_div_iff₀ (by linarith)]; linarith
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hT := exp_tail_le (L := L) (ℓmin := m) (K₂ := K₂ * Real.sqrt (PhiF w0 L / Real.log L))
    (by omega) hm
  rw [← etaP_eq (by omega)] at hT
  have hK2 : K₂ ^ 2 ≤ (K₂ * Real.sqrt (PhiF w0 L / Real.log L)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith
  have hrp : (L : ℝ) ^ (-(Real.pi ^ 2 * (K₂ * Real.sqrt (PhiF w0 L / Real.log L)) ^ 2 / 2)) ≤
      (L : ℝ) ^ (-(Real.pi ^ 2 * K₂ ^ 2 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hLR (by nlinarith [sq_nonneg Real.pi])
  calc Real.exp (-(Real.pi ^ 2 * etaP K₂ w0 L ^ 2 * m)) * (6 * 2 ^ L)
      ≤ (L : ℝ) ^ (-(Real.pi ^ 2 * K₂ ^ 2 / 2)) * (6 * 2 ^ L) :=
        mul_le_mul_of_nonneg_right (hT.trans hrp) (by positivity)
    _ = 6 * (2 ^ L * (L : ℝ) ^ (-(Real.pi ^ 2 * K₂ ^ 2 / 2))) := by ring
    _ ≤ _ := h

/-- **The large frequencies, summed over the `2^w` patterns**: if `4c₁η² ≤ 1` and
`(w_m + 8) log L + w log 2 ≤ 4c₁η² L log 2`, then `2^w E_L ≤ 3^{w_m+2} K₁ 2^L L^{-2}` (the
paper: `X^{-4c₁γ₁²} = 2^{-w₀} L^{-r₀-6}`). -/
theorem ELp_le {L wm w n : ℕ} {c₁ K₁ η : ℝ} (hL : 1 ≤ L) (hn : 2 ≤ n) (hnX : n ≤ 2 ^ L)
    (hc₁ : 0 ≤ c₁) (hK₁ : 0 ≤ K₁) (ha : 4 * c₁ * η ^ 2 ≤ 1)
    (hw : ((wm : ℝ) + 8) * Real.log L + w * Real.log 2 ≤ 4 * c₁ * η ^ 2 * L * Real.log 2) :
    2 ^ w * ELp L wm n c₁ K₁ η ≤ 3 ^ (wm + 2) * K₁ * (2 ^ L * (L : ℝ) ^ (-2 : ℝ)) := by
  unfold ELp
  set a := 4 * c₁ * η ^ 2 with hadef
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hLR
  have hm1 : (1 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  have hmX : ((n - 1 : ℕ) : ℝ) ≤ 2 ^ L := by exact_mod_cast (by omega : n - 1 ≤ 2 ^ L)
  have hlog : Real.log (n - 1 : ℕ) ≤ L := by
    have := Real.log_le_log (by linarith) hmX
    rw [Real.log_pow] at this
    have := Real.log_two_lt_d9
    nlinarith
  have hlog0 : 0 ≤ Real.log (n - 1 : ℕ) := Real.log_nonneg hm1
  have hlog4 : Real.log (n - 1 : ℕ) ^ 4 ≤ (L : ℝ) ^ 4 := pow_le_pow_left₀ hlog0 hlog 4
  have hpow1 : ((n - 1 : ℕ) : ℝ) ^ (1 - a) ≤ ((2 : ℝ) ^ L) ^ (1 - a) :=
    Real.rpow_le_rpow (by linarith) hmX (by linarith)
  have hXa : ((2 : ℝ) ^ L) ^ (1 - a) = Real.exp (L * Real.log 2 * (1 - a)) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
  have hL2 : ((L : ℝ) + 2) ^ (wm + 2) ≤ 3 ^ (wm + 2) * (L : ℝ) ^ (wm + 2) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  calc (2 : ℝ) ^ w * (((L : ℝ) + 2) ^ (wm + 2) *
        (K₁ * Real.log (n - 1 : ℕ) ^ 4 * ((n - 1 : ℕ) : ℝ) ^ (1 - a)))
      ≤ 2 ^ w * ((3 ^ (wm + 2) * (L : ℝ) ^ (wm + 2)) *
          (K₁ * (L : ℝ) ^ 4 * Real.exp (L * Real.log 2 * (1 - a)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul hL2 _ (by positivity) (by positivity)
        apply mul_le_mul (mul_le_mul_of_nonneg_left hlog4 hK₁) (hpow1.trans hXa.le)
          (by positivity) (by positivity)
    _ = 3 ^ (wm + 2) * K₁ * Real.exp (w * Real.log 2 + ((wm + 2 : ℕ) : ℝ) * Real.log L +
          ((4 : ℕ) : ℝ) * Real.log L + L * Real.log 2 * (1 - a)) := by
        rw [two_pow_eq_exp, natCast_pow_eq_exp hL, natCast_pow_eq_exp hL, Real.exp_add,
          Real.exp_add, Real.exp_add]
        ring
    _ ≤ 3 ^ (wm + 2) * K₁ * Real.exp (L * Real.log 2 + Real.log L * (-2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.2
        push_cast
        nlinarith
    _ = 3 ^ (wm + 2) * K₁ * (2 ^ L * (L : ℝ) ^ (-2 : ℝ)) := by
        rw [Real.exp_add, Real.rpow_def_of_pos hLpos, ← Real.log_pow, Real.exp_log (by positivity)]

/-- `E₁₂ ≤ 2^q 3^{w_m+1} L^{w_m+1} e^{2K+1+6K log L} B` (for `η ≤ 1`, `L ≥ 38`). -/
theorem E12p_le {L lam0 wm q K : ℕ} {η B : ℝ} (hL : 38 ≤ L) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hlam : lam0 ≤ L) (hB : 0 ≤ B) :
    E12p L lam0 wm L q K η B ≤ 2 ^ q * (3 ^ (wm + 1) * (L : ℝ) ^ (wm + 1)) *
      Real.exp (2 * K + 1 + 6 * K * Real.log L) * B := by
  unfold E12p
  have hLR : (38 : ℝ) ≤ L := by exact_mod_cast hL
  have hlamR : (lam0 : ℝ) ≤ L := by exact_mod_cast hlam
  have hpi := Real.pi_lt_d2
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
  have hM0 : 0 ≤ max 1 z := le_trans zero_le_one (le_max_left _ _)
  have hMK : max 1 z ^ (2 * K) ≤ Real.exp (6 * K * Real.log L) := by
    calc max 1 z ^ (2 * K) ≤ ((L : ℝ) ^ 3) ^ (2 * K) := pow_le_pow_left₀ hM0 hM _
      _ = Real.exp ((6 * K : ℕ) * Real.log L) := by
          rw [← pow_mul, natCast_pow_eq_exp (by omega)]; congr 2; ring
      _ = Real.exp (6 * K * Real.log L) := by push_cast; ring_nf
  have hS := sum_pow_div_fact_le hz0 (2 * K)
  have hP := pow_div_fact_le hz0 (2 * K)
  have hL2 : ((L : ℝ) + 2) ^ (wm + 1) ≤ 3 ^ (wm + 1) * (L : ℝ) ^ (wm + 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hK1 : (2 * K + 1 : ℝ) ≤ Real.exp (2 * K + 1) := by
    have := Real.add_one_le_exp (2 * K + 1 : ℝ); linarith
  have hSP : (∑ k ∈ range (2 * K), z ^ k / (k.factorial : ℝ)) + z ^ (2 * K) / ((2 * K).factorial)
      ≤ Real.exp (2 * K + 1 + 6 * K * Real.log L) := by
    rw [Real.exp_add]
    push_cast at hS
    calc _ ≤ (2 * K) * max 1 z ^ (2 * K) + max 1 z ^ (2 * K) := add_le_add hS hP
      _ = (2 * K + 1) * max 1 z ^ (2 * K) := by ring
      _ ≤ _ := mul_le_mul hK1 hMK (by positivity) (by positivity)
  have hS0 : 0 ≤ ∑ k ∈ range (2 * K), z ^ k / (k.factorial : ℝ) := by positivity
  have hP0 : 0 ≤ z ^ (2 * K) / ((2 * K).factorial : ℝ) := by positivity
  calc (2 : ℝ) ^ q * (((L : ℝ) + 2) ^ (wm + 1) * (∑ k ∈ range (2 * K), z ^ k / (k.factorial : ℝ)) * B +
        ((L : ℝ) + 2) ^ (wm + 1) * (z ^ (2 * K) / ((2 * K).factorial : ℝ)) * B)
      = 2 ^ q * ((L : ℝ) + 2) ^ (wm + 1) * ((∑ k ∈ range (2 * K), z ^ k / (k.factorial : ℝ)) +
          z ^ (2 * K) / ((2 * K).factorial)) * B := by ring
    _ ≤ 2 ^ q * (3 ^ (wm + 1) * (L : ℝ) ^ (wm + 1)) *
        Real.exp (2 * K + 1 + 6 * K * Real.log L) * B := by
        gcongr

/-- The constant `c = min(c₄ √(log 2/2), log 2/5)` of the error terms. -/
noncomputable def cF (c₄ : ℝ) : ℝ := min (c₄ * Real.sqrt (Real.log 2 / 2)) (Real.log 2 / 5)

theorem cF_facts {c₄ : ℝ} (hc₄ : 0 < c₄) :
    0 < cF c₄ ∧ cF c₄ ≤ Real.log 2 / 5 ∧ cF c₄ ≤ c₄ * Real.sqrt (Real.log 2 / 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨lt_min (by positivity) (by positivity), min_le_right _ _, min_le_left _ _⟩

/-- **The patterns and the prime number theorem**: `2^w (1 + 2^q E_J) ≤ ε X/√L`. -/
theorem err_e1 (w0 T j : ℕ) {Cμ C c₄ ε : ℝ} (hCμ : 0 ≤ Cμ) (hC : 0 ≤ C) (hc₄ : 0 < c₄)
    (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, (2 : ℝ) ^ wF w0 L * (1 + 2 ^ ((muP Cμ w0 T j L + 3) / 4) * EJq L C c₄) ≤
      ε * (2 ^ L / Real.sqrt L) := by
  obtain ⟨hc, hc5, hc4⟩ := cF_facts hc₄
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [GQ ((2 * C + 16) * Real.exp (Real.log 2 * (8 ^ j * (T + 9))))
      (Real.log 2 * (3 + 8 ^ j * (3 * Cμ))) (cF c₄) ε 2 (by positivity) hc hε,
    ev_sizes w0 T j hCμ (le_refl 0), eventually_ge_atTop 1] with L h hs hL
  obtain ⟨hw, hmu, -, -⟩ := hs
  obtain ⟨hXE, -, -⟩ := X_facts hc.le hc5 hL
  have hEJ := EJq_le hC hc.le hc5 hc4 hL
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set w := wF w0 L
  set μ := muP Cμ w0 T j L
  set q := (μ + 3) / 4
  set E := Real.exp (-(cF c₄ * Real.sqrt L))
  have hμ8 : 8 ≤ μ := le_trans (by omega) (muP_bounds (T := T) (j := j) (w0 := w0) hCμ hL).2.2
  have hq : q ≤ μ := by omega
  have hpow : (2 : ℝ) ^ (w + q) ≤ Real.exp (Real.log 2 * (8 ^ j * (T + 9))) *
      Real.exp (Real.log 2 * (3 + 8 ^ j * (3 * Cμ)) * tq L) := by
    rw [← Real.exp_add, show Real.log 2 * (8 ^ j * (T + 9)) +
      Real.log 2 * (3 + 8 ^ j * (3 * Cμ)) * tq L =
      Real.log 2 * (8 ^ j * (T + 9) + (3 + 8 ^ j * (3 * Cμ)) * tq L) by ring]
    apply pow2_le_exp
    have : ((w + q : ℕ) : ℝ) ≤ w + μ := by
      have : w + q ≤ w + μ := by omega
      exact_mod_cast this
    linarith
  have hq1 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have hEJ0 : 0 ≤ EJq L C c₄ := by unfold EJq; positivity
  have hstep : (2 : ℝ) ^ w * (1 + 2 ^ q * EJq L C c₄) ≤
      (2 ^ (w + q) * (2 * C + 16) * L) * 2 ^ L * E := by
    rw [pow_add]
    have h1 : (1 : ℝ) ≤ L * (2 ^ L * E) := by nlinarith
    have : 1 + EJq L C c₄ ≤ (2 * C + 16) * L * (2 ^ L * E) := by nlinarith
    calc (2 : ℝ) ^ w * (1 + 2 ^ q * EJq L C c₄) ≤ 2 ^ w * (2 ^ q * (1 + EJq L C c₄)) := by
          gcongr; nlinarith
      _ ≤ 2 ^ w * (2 ^ q * ((2 * C + 16) * L * (2 ^ L * E))) := by gcongr
      _ = _ := by ring
  refine hstep.trans (le_eps_X (by positivity) (by positivity) hL ?_)
  calc 2 ^ (w + q) * (2 * C + 16) * L * L * E ≤ Real.exp (Real.log 2 * (8 ^ j * (T + 9))) *
        Real.exp (Real.log 2 * (3 + 8 ^ j * (3 * Cμ)) * tq L) * (2 * C + 16) * L * L * E := by
        gcongr
    _ = (2 * C + 16) * Real.exp (Real.log 2 * (8 ^ j * (T + 9))) *
        Real.exp (Real.log 2 * (3 + 8 ^ j * (3 * Cμ)) * tq L) * (L : ℝ) ^ 2 * E := by ring
    _ ≤ ε := h

/-! ## The side conditions, eventually in `L` -/

/-- `4μ + 4w + 2 ≤ L` eventually (the paper's (C⁺): `μ ≤ L/12`, `A + T ≤ L - μ`). -/
theorem ev_mu_small (w0 T j : ℕ) {Cμ : ℝ} (hCμ0 : 0 ≤ Cμ) :
    ∀ᶠ L : ℕ in atTop, 4 * muP Cμ w0 T j L + 4 * wF w0 L + 2 ≤ L := by
  set D : ℝ := 12 * 8 ^ j * Cμ + 12 with hD
  have hD0 : 0 ≤ D := by positivity
  filter_upwards [ev_sizes w0 T j hCμ0 (le_refl 0),
    ev_tq_le_sqrt (by positivity : (0 : ℝ) < 1 / (2 * D + 1)),
    eventually_ge_atTop (2 * (4 * 8 ^ j * (T + 9) + 2)), eventually_ge_atTop 1]
    with L hs htq hLc hL
  obtain ⟨hw, hmu, -, -⟩ := hs
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hsL : Real.sqrt L ≤ L := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ L by linarith)
    have := Real.one_le_sqrt.2 hLR
    nlinarith
  have htqL : tq L ≤ 1 / (2 * D + 1) * L :=
    htq.trans (mul_le_mul_of_nonneg_left hsL (by positivity))
  have hDt : D * tq L ≤ L / 2 := by
    have h1 : D * (1 / (2 * D + 1) * L) ≤ L / 2 := by
      rw [show D * (1 / (2 * D + 1) * L) = (D / (2 * D + 1)) * L by ring]
      have : D / (2 * D + 1) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      nlinarith
    have := mul_le_mul_of_nonneg_left htqL hD0
    linarith
  have hc : ((2 * (4 * 8 ^ j * (T + 9) + 2) : ℕ) : ℝ) ≤ L := by exact_mod_cast hLc
  push_cast at hc
  have : ((4 * muP Cμ w0 T j L + 4 * wF w0 L + 2 : ℕ) : ℝ) ≤ L := by
    push_cast
    have h8 : (0 : ℝ) ≤ 8 ^ j := by positivity
    nlinarith
  exact_mod_cast this

/-- `2^μ ≤ e^{c₃ √(L log 2/2)}` eventually (the paper's (C⁺)). -/
theorem ev_mu_exp (w0 T j : ℕ) {Cμ c₃ : ℝ} (hCμ0 : 0 ≤ Cμ) (hc₃ : 0 < c₃) :
    ∀ᶠ L : ℕ in atTop,
      (2 : ℝ) ^ muP Cμ w0 T j L ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set s := c₃ * Real.sqrt (Real.log 2 / 2) with hsdef
  have hs : 0 < s := by positivity
  set D : ℝ := Real.log 2 * 8 ^ j * (3 * Cμ) with hD
  filter_upwards [ev_sizes w0 T j hCμ0 (le_refl 0),
    ev_tq_le_sqrt (by positivity : (0 : ℝ) < s / (2 * D + 1)),
    tendsto_sqrt_natCast.eventually_ge_atTop (2 * (Real.log 2 * 8 ^ j * (T + 9)) / s)]
    with L hsz htq hsq
  obtain ⟨-, hmu, -, -⟩ := hsz
  have hD0 : 0 ≤ D := by positivity
  rw [show (L : ℝ) * Real.log 2 / 2 = L * (Real.log 2 / 2) by ring,
    Real.sqrt_mul (Nat.cast_nonneg L), show c₃ * (Real.sqrt L * Real.sqrt (Real.log 2 / 2)) =
      Real.log 2 * (s / Real.log 2 * Real.sqrt L) by rw [hsdef]; field_simp]
  apply pow2_le_exp
  have h1 : D * tq L ≤ s / 2 * Real.sqrt L := by
    have := mul_le_mul_of_nonneg_left htq hD0
    have e : D * (s / (2 * D + 1) * Real.sqrt L) ≤ s / 2 * Real.sqrt L := by
      rw [show D * (s / (2 * D + 1) * Real.sqrt L) = (D / (2 * D + 1)) * (s * Real.sqrt L) by ring]
      have : D / (2 * D + 1) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      have : 0 ≤ s * Real.sqrt L := by positivity
      nlinarith
    linarith
  have h2 : Real.log 2 * 8 ^ j * (T + 9) ≤ s / 2 * Real.sqrt L := by
    rw [div_le_iff₀ hs] at hsq; linarith
  have h3 : Real.log 2 * (muP Cμ w0 T j L : ℝ) ≤ s * Real.sqrt L := by
    have := mul_le_mul_of_nonneg_left hmu hl2.le
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
  linarith

/-- The `δ` condition `2s(s+1)/(L - 2μ - 2w) ≤ 1/500`, `s = w + 2μ`, eventually. -/
theorem ev_delta (w0 T j : ℕ) {Cμ : ℝ} (hCμ0 : 0 ≤ Cμ) :
    ∀ᶠ L : ℕ in atTop,
      2 * ((wF w0 L + 2 * muP Cμ w0 T j L : ℕ) : ℝ) *
        (((wF w0 L + 2 * muP Cμ w0 T j L : ℕ) : ℝ) + 1) /
        ((L - 2 * muP Cμ w0 T j L - 2 * wF w0 L : ℕ) : ℝ) ≤ 1 / 500 := by
  set a : ℝ := 3 + 6 * 8 ^ j * Cμ
  set b : ℝ := 2 * 8 ^ j * (T + 9)
  filter_upwards [ev_sizes w0 T j hCμ0 (le_refl 0), ev_mu_small w0 T j hCμ0,
    tendsto_sqrt_natCast.eventually_ge_atTop (4000 * (2 * a ^ 2 + 2 * (b + 1) ^ 2) + 1)]
    with L hsz hsm hsq
  obtain ⟨hw, hmu, -, -⟩ := hsz
  set μ := muP Cμ w0 T j L
  set w := wF w0 L
  have hℓ : (L : ℝ) / 2 ≤ ((L - 2 * μ - 2 * w : ℕ) : ℝ) := by
    have : L ≤ 2 * (L - 2 * μ - 2 * w) := by omega
    have : (L : ℝ) ≤ ((2 * (L - 2 * μ - 2 * w) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢; linarith
  have hL0 : (0 : ℝ) < L := by have := Real.sqrt_nonneg (L : ℝ); exact_mod_cast (by omega : 0 < L)
  have ht := tq_nonneg L
  have htq2 := tq_sq L
  have hs : ((w + 2 * μ : ℕ) : ℝ) ≤ a * tq L + b := by
    push_cast
    have h8 : (0 : ℝ) ≤ 8 ^ j := by positivity
    nlinarith
  set S : ℝ := ((w + 2 * μ : ℕ) : ℝ)
  have hS0 : 0 ≤ S := Nat.cast_nonneg _
  have hsqL := Real.mul_self_sqrt hL0.le
  have hss : S * (S + 1) ≤ 2 * a ^ 2 * Real.sqrt L + 2 * (b + 1) ^ 2 := by
    have h1 : S * (S + 1) ≤ (a * tq L + b + 1) ^ 2 := by nlinarith
    have h2 : (a * tq L + b + 1) ^ 2 ≤ 2 * a ^ 2 * tq L ^ 2 + 2 * (b + 1) ^ 2 := by
      nlinarith [sq_nonneg (a * tq L - (b + 1))]
    rw [htq2] at h2; linarith
  have hsq1 : 1 ≤ Real.sqrt L := by nlinarith
  have hM : 2 * a ^ 2 * Real.sqrt L + 2 * (b + 1) ^ 2 ≤ L / 4000 := by
    have : (2 * a ^ 2 + 2 * (b + 1) ^ 2) * Real.sqrt L ≤ L / 4000 := by
      have h0 : 0 ≤ 2 * a ^ 2 + 2 * (b + 1) ^ 2 := by positivity
      have hM0 : (2 * a ^ 2 + 2 * (b + 1) ^ 2) * Real.sqrt L ≤
          Real.sqrt L * Real.sqrt L / 4000 := by nlinarith [Real.sqrt_nonneg (L : ℝ)]
      rwa [hsqL] at hM0
    nlinarith [sq_nonneg (b + 1)]
  have hpos : (0 : ℝ) < ((L - 2 * μ - 2 * w : ℕ) : ℝ) := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith

/-- **The large frequencies, summed over the patterns** `2^w E_L ≤ ε X/√L`, for every
`2 ≤ n ≤ 2^L`. -/
theorem err_e5 (w0 : ℕ) {c₁ K₁ K₂ ε : ℝ} (hc₁ : 0 ≤ c₁) (hc₁1 : c₁ < 1) (hK₁ : 0 ≤ K₁)
    (hK₂0 : 0 ≤ K₂) (hK₂ : (w0 : ℝ) + 8 ≤ 4 * c₁ * K₂ ^ 2 * Real.log 2) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ n, 2 ≤ n → n ≤ 2 ^ L →
      (2 : ℝ) ^ wF w0 L * ELp L w0 n c₁ K₁ (etaP K₂ w0 L) ≤ ε * (2 ^ L / Real.sqrt L) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 := Real.log_two_lt_d9
  filter_upwards [err_rpow (A := 3 ^ (w0 + 2) * K₁) hε (by norm_num : (1 : ℝ) / 2 < 2),
    ev_eta_small w0 K₂ (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop 1]
    with L h hη hL n hn hnX
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hη0 := etaP_nonneg hK₂0 w0 L
  have ha : 4 * c₁ * etaP K₂ w0 L ^ 2 ≤ 1 := by nlinarith
  have hη2 := etaP_sq (K₂ := K₂) (w0 := w0) hL
  have hP := log_le_PhiF w0 L
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hLR
  have hw : ((w0 : ℝ) + 8) * Real.log L + (wF w0 L : ℝ) * Real.log 2 ≤
      4 * c₁ * etaP K₂ w0 L ^ 2 * L * Real.log 2 := by
    rw [hη2]
    have e : 4 * c₁ * (K₂ ^ 2 * (PhiF w0 L / L)) * L * Real.log 2 =
        4 * c₁ * K₂ ^ 2 * Real.log 2 * PhiF w0 L := by field_simp
    rw [e]
    have hΦ : PhiF w0 L = (wF w0 L : ℝ) + Real.log L := rfl
    have hw0 : (0 : ℝ) ≤ wF w0 L := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right hK₂ (by linarith : (0 : ℝ) ≤ PhiF w0 L)
    rw [hΦ] at this ⊢
    nlinarith
  exact (ELp_le hL hn hnX hc₁ hK₁ ha hw).trans h

/-- **The small-frequency errors** `2^w (L + E₁₂ + L log 2) ≤ ε X/√L`. The part of `B` with
`2^{-μ/2}` is overcome because `μ/4 ≥ C_μ Φ log L/4 ≥ (2 + 8C_K) Φ log L` (the paper:
`μ/4 ≥ w₀ + 4K(log₂L+1) + …`; here the margin is `e^{-(log L)²}`). -/
theorem err_e3 (w0 T j : ℕ) {Cμ CK K₂ C₂ C c₄ ε : ℝ} (hCμ0 : 0 ≤ Cμ) (hCK0 : 0 ≤ CK)
    (hCμ : 4 * (2 + 8 * CK) ≤ Cμ * Real.log 2) (hK₂ : 0 ≤ K₂) (hC₂ : 0 ≤ C₂) (hC : 0 ≤ C)
    (hc₄ : 0 < c₄) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, (2 : ℝ) ^ wF w0 L * (L + E12p L (L - muP Cμ w0 T j L) w0 L
      ((muP Cμ w0 T j L + 3) / 4) (KP CK w0 L) (etaP K₂ w0 L)
      (BF C₂ C c₄ L (muP Cμ w0 T j L)) + L * Real.log 2) ≤ ε * (2 ^ L / Real.sqrt L) := by
  obtain ⟨hc, hc5, hc4⟩ := cF_facts hc₄
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 := Real.log_two_lt_d9
  have hε3 : 0 < ε / 3 := by positivity
  set A2 : ℝ := 3 ^ (w0 + 1) * (C + 10 + 2 * C₂) *
    Real.exp (Real.log 2 * (2 * 8 ^ j * (T + 9)) + 5) with hA2
  set a2 : ℝ := Real.log 2 * (3 + 6 * 8 ^ j * Cμ) + 24 * CK + 12 with ha2
  filter_upwards [GQ 2 (3 * Real.log 2) (cF c₄) (ε / 3) 2 (by norm_num) hc hε3,
    GQ A2 a2 (cF c₄) (ε / 3) (w0 + 6) (by positivity) hc hε3,
    GLexp (4 * C₂ * 3 ^ (w0 + 1) * Real.exp 6) ((w0 : ℝ) + 18) (ε / 3) (by positivity) hε3,
    ev_sizes w0 T j hCμ0 hCK0, ev_Phi w0, ev_logpow_le_tq 1 (by norm_num : (0 : ℝ) < 1),
    ev_eta_small w0 K₂ (by norm_num : (0 : ℝ) < 1), ev_mu_small w0 T j hCμ0,
    eventually_ge_atTop 38] with L h1 h2 h3 hs hP hlt hη hsm hL38
  obtain ⟨hw, hmu, hK, hCKΦ⟩ := hs
  obtain ⟨hPL, hP3, hu⟩ := hP
  rw [pow_one, one_mul] at hlt
  have hL : 1 ≤ L := by omega
  obtain ⟨hXE, -, -⟩ := X_facts hc.le hc5 hL
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  obtain ⟨hmuf, hmul, hmu8⟩ := muP_bounds (T := T) (j := j) (w0 := w0) hCμ0 hL
  have hη0 := etaP_nonneg hK₂ w0 L
  have hKf : (KP CK w0 L : ℝ) ≤ CK * PhiF w0 L + 2 := by
    unfold KP
    have := Nat.ceil_lt_add_one (by have := PhiF_nonneg (w0 := w0) hL; positivity :
      0 ≤ CK * PhiF w0 L)
    push_cast; linarith
  set w := wF w0 L
  set μ := muP Cμ w0 T j L with hμdef
  set q := (μ + 3) / 4
  set K := KP CK w0 L
  set E := Real.exp (-(cF c₄ * Real.sqrt L))
  set Φ := PhiF w0 L
  set t := tq L
  have hμL : μ ≤ L := by omega
  have hq4 : 4 * q ≤ μ + 3 := by omega
  have hqμ : q ≤ μ := by omega
  have hqR : (q : ℝ) ≤ μ / 4 + 1 := by
    have : ((4 * q : ℕ) : ℝ) ≤ ((μ + 3 : ℕ) : ℝ) := by exact_mod_cast hq4
    push_cast at this; linarith
  have hB0 : 0 ≤ BF C₂ C c₄ L μ := le_trans (by positivity) (le_max_of_le_left (le_max_left _ _))
  have hBF := BF_le hC₂ hC hc.le hc5 hc4 hL hμL
  have hE12 := E12p_le (L := L) (lam0 := L - μ) (wm := w0) (q := q) (K := K) hL38 hη0 hη
    (Nat.sub_le _ _) hB0
  set Ex := Real.exp (2 * K + 1 + 6 * K * Real.log L) with hEx
  set Q : ℝ := 2 ^ w * (2 ^ q * (3 ^ (w0 + 1) * (L : ℝ) ^ (w0 + 1)) * Ex) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  -- the exponent of `Ex`
  have hΦx : Φ ≤ Φ * Real.log L := le_mul_of_one_le_right (PhiF_nonneg hL) hu
  have hKlog : (K : ℝ) * Real.log L ≤ CK * (Φ * Real.log L) + 2 * Real.log L := by
    have := mul_le_mul_of_nonneg_right hKf (by linarith : (0 : ℝ) ≤ Real.log L); linarith
  have hExa : 2 * (K : ℝ) + 1 + 6 * K * Real.log L ≤ (24 * CK + 12) * t + 5 := by
    have : CK * (Φ * Real.log L) ≤ 3 * CK * t := by linarith
    linarith
  -- part 1
  have hp1 : (2 : ℝ) ^ w * (L + L * Real.log 2) ≤ ε / 3 * (2 ^ L / Real.sqrt L) := by
    have hpw : (2 : ℝ) ^ w ≤ Real.exp (3 * Real.log 2 * t) := by
      rw [show 3 * Real.log 2 * t = Real.log 2 * (3 * t) by ring]; exact pow2_le_exp hw
    have : (2 : ℝ) ^ w * (L + L * Real.log 2) ≤ (2 ^ w * 2 * L) * 2 ^ L * E := by
      have : (L : ℝ) + L * Real.log 2 ≤ 2 * L * (2 ^ L * E) := by
        have ha : (L : ℝ) * Real.log 2 ≤ L := mul_le_of_le_one_right hL0.le (by linarith)
        have hb : (L : ℝ) ≤ L * (2 ^ L * E) := le_mul_of_one_le_right hL0.le hXE
        linarith
      calc (2 : ℝ) ^ w * (L + L * Real.log 2) ≤ 2 ^ w * (2 * L * (2 ^ L * E)) := by gcongr
        _ = _ := by ring
    refine this.trans (le_eps_X (by positivity) (by positivity) hL ?_)
    calc 2 ^ w * 2 * L * L * E ≤ Real.exp (3 * Real.log 2 * t) * 2 * L * L * E := by gcongr
      _ = 2 * Real.exp (3 * Real.log 2 * t) * (L : ℝ) ^ 2 * E := by ring
      _ ≤ _ := h1
  -- part 2
  have hp2 : Q * ((C + 10 + 2 * C₂) * 2 ^ μ * (L : ℝ) ^ 4 * 2 ^ L * E) ≤
      ε / 3 * (2 ^ L / Real.sqrt L) := by
    rw [show Q * ((C + 10 + 2 * C₂) * 2 ^ μ * (L : ℝ) ^ 4 * 2 ^ L * E) =
      (Q * (C + 10 + 2 * C₂) * 2 ^ μ * (L : ℝ) ^ 4) * 2 ^ L * E by ring]
    refine le_eps_X (by positivity) (by positivity) hL ?_
    have hpw : (2 : ℝ) ^ (w + q + μ) ≤ Real.exp (Real.log 2 * (2 * 8 ^ j * (T + 9))) *
        Real.exp (Real.log 2 * (3 + 6 * 8 ^ j * Cμ) * t) := by
      rw [← Real.exp_add, show Real.log 2 * (2 * 8 ^ j * (T + 9)) +
        Real.log 2 * (3 + 6 * 8 ^ j * Cμ) * t =
        Real.log 2 * (2 * 8 ^ j * (T + 9) + (3 + 6 * 8 ^ j * Cμ) * t) by ring]
      apply pow2_le_exp
      have : ((w + q + μ : ℕ) : ℝ) ≤ w + 2 * μ := by
        have : w + q + μ ≤ w + 2 * μ := by omega
        exact_mod_cast this
      linarith
    have hEx' : Ex ≤ Real.exp 5 * Real.exp ((24 * CK + 12) * t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    calc Q * (C + 10 + 2 * C₂) * 2 ^ μ * (L : ℝ) ^ 4 * L * E
        = 3 ^ (w0 + 1) * (C + 10 + 2 * C₂) * 2 ^ (w + q + μ) * Ex * (L : ℝ) ^ (w0 + 6) * E := by
          rw [hQ]; ring
      _ ≤ 3 ^ (w0 + 1) * (C + 10 + 2 * C₂) * (Real.exp (Real.log 2 * (2 * 8 ^ j * (T + 9))) *
          Real.exp (Real.log 2 * (3 + 6 * 8 ^ j * Cμ) * t)) *
          (Real.exp 5 * Real.exp ((24 * CK + 12) * t)) * (L : ℝ) ^ (w0 + 6) * E := by
          gcongr
      _ = A2 * Real.exp (a2 * t) * (L : ℝ) ^ (w0 + 6) * E := by
          rw [hA2, ha2, Real.exp_add, show (Real.log 2 * (3 + 6 * 8 ^ j * Cμ) + 24 * CK + 12) * t =
            Real.log 2 * (3 + 6 * 8 ^ j * Cμ) * t + (24 * CK + 12) * t by ring, Real.exp_add]
          ring
      _ ≤ ε / 3 := h2
  -- part 3
  have hp3 : Q * (4 * C₂ * (L : ℝ) ^ 4 * 2 ^ L / Real.sqrt (2 ^ μ)) ≤
      ε / 3 * (2 ^ L / Real.sqrt L) := by
    have hM : 0 < Real.sqrt ((2 : ℝ) ^ μ) := Real.sqrt_pos.2 (by positivity)
    rw [show Q * (4 * C₂ * (L : ℝ) ^ 4 * 2 ^ L / Real.sqrt (2 ^ μ)) =
      (Q * (4 * C₂ * (L : ℝ) ^ 4)) * 2 ^ L / Real.sqrt (2 ^ μ) by ring]
    refine le_eps_X' (by positivity) hM hL ?_
    have hsq : Real.sqrt ((2 : ℝ) ^ μ) = Real.exp (μ * Real.log 2 / 2) := by
      rw [two_pow_eq_exp, sqrt_exp_eq]
    have hexpo : ((w + q : ℕ) : ℝ) * Real.log 2 + ((w0 + 6 : ℕ) : ℝ) * Real.log L +
        (2 * K + 1 + 6 * K * Real.log L) - μ * Real.log 2 / 2 ≤
        6 + (-(Real.log L ^ 2) + ((w0 : ℝ) + 18) * Real.log L) := by
      set x := Φ * Real.log L with hx
      have hlx : Real.log L ^ 2 ≤ x := by
        rw [hx, pow_two]; exact mul_le_mul_of_nonneg_right (log_le_PhiF w0 L) (by linarith)
      have hwx : (w : ℝ) * Real.log 2 ≤ x := by
        have h1 : (w : ℝ) ≤ Φ := wF_le_PhiF hL
        have h0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
        have : (w : ℝ) * Real.log 2 ≤ w := mul_le_of_le_one_right h0 (by linarith)
        linarith
      have hK2 : 2 * (K : ℝ) + 1 ≤ 2 * CK * x + 5 := by
        have := mul_le_mul_of_nonneg_left hΦx hCK0
        linarith
      have hmx : Cμ * x * Real.log 2 ≤ μ * Real.log 2 := by
        have : Cμ * x ≤ μ := by rw [hx, ← mul_assoc]; exact hmul
        exact mul_le_mul_of_nonneg_right this hl2.le
      have hCx : (2 + 8 * CK) * x ≤ Cμ * x * Real.log 2 / 4 := by
        have hx0 : 0 ≤ x := le_trans (sq_nonneg _) hlx
        have := mul_le_mul_of_nonneg_right hCμ hx0
        have e : Cμ * Real.log 2 * x = Cμ * x * Real.log 2 := by ring
        linarith
      have hqx : (q : ℝ) * Real.log 2 ≤ μ * Real.log 2 / 4 + Real.log 2 := by
        have := mul_le_mul_of_nonneg_right hqR hl2.le
        linarith
      have hK6 : 6 * (K : ℝ) * Real.log L ≤ 6 * CK * x + 12 * Real.log L := by
        have := hKlog; linarith
      push_cast
      linarith
    calc Q * (4 * C₂ * (L : ℝ) ^ 4) * L / Real.sqrt (2 ^ μ)
        = 4 * C₂ * 3 ^ (w0 + 1) * (2 ^ (w + q) * (L : ℝ) ^ (w0 + 6) * Ex /
            Real.sqrt (2 ^ μ)) := by rw [hQ]; ring
      _ = 4 * C₂ * 3 ^ (w0 + 1) * Real.exp (((w + q : ℕ) : ℝ) * Real.log 2 +
            ((w0 + 6 : ℕ) : ℝ) * Real.log L + (2 * K + 1 + 6 * K * Real.log L) -
            μ * Real.log 2 / 2) := by
          rw [hsq, two_pow_eq_exp, natCast_pow_eq_exp hL, hEx, Real.exp_sub]
          simp only [Real.exp_add]
      _ ≤ 4 * C₂ * 3 ^ (w0 + 1) * Real.exp (6 + (-(Real.log L ^ 2) +
            ((w0 : ℝ) + 18) * Real.log L)) := by gcongr
      _ = 4 * C₂ * 3 ^ (w0 + 1) * Real.exp 6 *
            Real.exp (-(Real.log L ^ 2) + ((w0 : ℝ) + 18) * Real.log L) := by
          rw [Real.exp_add]; ring
      _ ≤ ε / 3 := h3
  have hsplitB : (2 : ℝ) ^ w * E12p L (L - μ) w0 L q K (etaP K₂ w0 L) (BF C₂ C c₄ L μ) ≤
      Q * ((C + 10 + 2 * C₂) * 2 ^ μ * (L : ℝ) ^ 4 * 2 ^ L * E) +
      Q * (4 * C₂ * (L : ℝ) ^ 4 * 2 ^ L / Real.sqrt (2 ^ μ)) := by
    rw [← mul_add]
    calc (2 : ℝ) ^ w * E12p L (L - μ) w0 L q K (etaP K₂ w0 L) (BF C₂ C c₄ L μ)
        ≤ 2 ^ w * (2 ^ q * (3 ^ (w0 + 1) * (L : ℝ) ^ (w0 + 1)) * Ex * BF C₂ C c₄ L μ) := by
          gcongr
      _ = Q * BF C₂ C c₄ L μ := by rw [hQ]; ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hQ0
          refine hBF.trans (le_of_eq ?_)
          ring
  calc (2 : ℝ) ^ w * (L + E12p L (L - μ) w0 L q K (etaP K₂ w0 L) (BF C₂ C c₄ L μ) +
        L * Real.log 2) = 2 ^ w * (L + L * Real.log 2) +
        2 ^ w * E12p L (L - μ) w0 L q K (etaP K₂ w0 L) (BF C₂ C c₄ L μ) := by ring
    _ ≤ ε / 3 * (2 ^ L / Real.sqrt L) + (ε / 3 * (2 ^ L / Real.sqrt L) +
        ε / 3 * (2 ^ L / Real.sqrt L)) := add_le_add hp1 (hsplitB.trans (add_le_add hp2 hp3))
    _ = ε * (2 ^ L / Real.sqrt L) := by ring

theorem E12p_nonneg {L lam0 wm ℓ q K : ℕ} {η B : ℝ} (hη : 0 ≤ η) (hB : 0 ≤ B) :
    0 ≤ E12p L lam0 wm ℓ q K η B := by
  unfold E12p
  have hz : 0 ≤ 2 * Real.pi * (2 * η) * ((ℓ : ℝ) * ((lam0 : ℕ) + 2)) := by
    have := Real.pi_pos; positivity
  have hS : 0 ≤ ∑ k ∈ range (2 * K), (2 * Real.pi * (2 * η) * ((ℓ : ℝ) * ((lam0 : ℕ) + 2))) ^ k /
      (k.factorial : ℝ) := sum_nonneg fun k _ => div_nonneg (pow_nonneg hz k) (Nat.cast_nonneg _)
  have hP : 0 ≤ (2 * Real.pi * (2 * η) * ((ℓ : ℝ) * ((lam0 : ℕ) + 2))) ^ (2 * K) /
      ((2 * K).factorial : ℝ) := div_nonneg (pow_nonneg hz _) (Nat.cast_nonneg _)
  have hb : (0 : ℝ) ≤ ((L : ℝ) + 2) ^ (wm + 1) := by positivity
  have := add_nonneg (mul_nonneg (mul_nonneg hb hS) hB) (mul_nonneg (mul_nonneg hb hP) hB)
  positivity

/-! ## Assembly -/

/-- **Everything eventually in `L`**, for one index `j` (`μ = 8^j μ₀`), uniformly in `n`. -/
theorem eventually_final_plus {c₁ K₁ C₂ c₃ c₄ C : ℝ} (hc₁ : 0 < c₁) (hc₁1 : c₁ < 1)
    (hK₁ : 0 ≤ K₁) (hC₂ : 0 ≤ C₂) (hc₃ : 0 < c₃) (hc₄ : 0 < c₄) (hC : 0 ≤ C)
    {r₀ T w0 : ℕ} (hT : 1024 * r₀ ≤ 2 ^ T) {K₂ CK Cμ : ℝ} (hK₂1 : 1 ≤ K₂)
    (hK₂ : (w0 : ℝ) + 8 ≤ 4 * c₁ * K₂ ^ 2 * Real.log 2)
    (hC1 : 4 * Real.pi ^ 2 * Real.exp 1 * K₂ ^ 2 ≤ CK) (hC2 : 2 ≤ CK * Real.log 2)
    (hCμ0 : 0 ≤ Cμ) (hCμ : 4 * (2 + 8 * CK) ≤ Cμ * Real.log 2) (j : ℕ) :
    ∀ᶠ L : ℕ in atTop,
      4 * muP Cμ w0 T j L + 4 * wF w0 L + 2 ≤ L ∧ 1000 ≤ L ∧ T ≤ L ∧
      (2 : ℝ) ^ muP Cμ w0 T j L ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2)) ∧
      2 * Real.pi * etaP K₂ w0 L ≤ 1 ∧
      2 * ((wF w0 L + 2 * muP Cμ w0 T j L : ℕ) : ℝ) *
        (((wF w0 L + 2 * muP Cμ w0 T j L : ℕ) : ℝ) + 1) /
        ((L - 2 * muP Cμ w0 T j L - 2 * wF w0 L : ℕ) : ℝ) ≤ 1 / 500 ∧
      ∀ n, 3 ≤ n → n < 2 ^ L →
        (2 : ℝ) ^ L / (12 * Real.sqrt L) +
            Real.sqrt (n - 1 : ℕ) * Nat.log 2 (n - 1) * Real.log (n - 1 : ℕ) ≤
          LBSp L T (muP Cμ w0 T j L) ((muP Cμ w0 T j L + 3) / 4) (KP CK w0 L) (wF w0 L) w0 r₀
            (L - 2 * muP Cμ w0 T j L - 2 * wF w0 L) n (etaP K₂ w0 L)
            (BF C₂ C c₄ L (muP Cμ w0 T j L)) c₁ K₁ C c₄ := by
  have hK₂0 : 0 ≤ K₂ := by linarith
  have hCK0 : 0 ≤ CK := le_trans (by positivity) hC1
  have hε : (0 : ℝ) < 0.0004 := by norm_num
  have hpi := Real.pi_lt_d2
  filter_upwards [ev_mu_small w0 T j hCμ0, eventually_ge_atTop 1000, eventually_ge_atTop T,
    ev_mu_exp w0 T j (c₃ := c₃) hCμ0 hc₃, ev_eta_small w0 K₂ (by norm_num : (0 : ℝ) < 1 / 10),
    ev_delta w0 T j hCμ0,
    err_e1 w0 T j hCμ0 hC hc₄ hε, err_e2 w0 T j (K₂ := K₂) hCμ0 hε,
    err_e3 w0 T j hCμ0 hCK0 hCμ hK₂0 hC₂ hC hc₄ hε, err_e4 w0 hK₂1 hC1 hC2 hε,
    err_e5 w0 hc₁.le hc₁1 hK₁ hK₂0 hK₂ hε, err_e6 w0 hK₂1 hε, err7 hε]
    with L hs h1000 hTL hμexp hη hδ e1 e2 e3 e4 e5 e6 e7
  have hη0 := etaP_nonneg hK₂0 w0 L
  refine ⟨hs, h1000, hTL, hμexp, by nlinarith [Real.pi_pos], hδ, fun n hn3 hnX => ?_⟩
  have hℓ : (L : ℝ) / 2 ≤ ((L - 2 * muP Cμ w0 T j L - 2 * wF w0 L : ℕ) : ℝ) := by
    have : L ≤ 2 * (L - 2 * muP Cμ w0 T j L - 2 * wF w0 L) := by omega
    have : (L : ℝ) ≤ ((2 * (L - 2 * muP Cμ w0 T j L - 2 * wF w0 L) : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at this ⊢
    linarith
  have hB0 : 0 ≤ BF C₂ C c₄ L (muP Cμ w0 T j L) :=
    le_trans (by positivity) (le_max_of_le_left (le_max_left _ _))
  have hf5 : 2 / ((2 ^ L : ℕ) : ℝ) ≤ etaP K₂ w0 L :=
    (two_div_le_etaF hK₂1 (by omega)).trans (etaF_le_etaP hK₂0 w0 L)
  exact LBSp_ge hT hTL h1000 hδ hη0 hf5 (by linarith) e1 e2 e3 e4
    (e5 n (by omega) hnX.le) (e6 _ hℓ) e7 (E12p_nonneg hη0 hB0) (by unfold KP; omega) hn3 hnX

/-- `A ≤ L^{1/4}/log₂ L` gives `A ≤ A_max = ⌊L^{1/4}/log L⌋`. -/
theorem le_aF {A L : ℕ} (hL : 2 ≤ L)
    (hA : (A : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 4) / Real.logb 2 L) : A ≤ aF L := by
  have hlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : (L : ℝ) ^ ((1 : ℝ) / 4) / Real.logb 2 L ≤ tq L / Real.log L := by
    unfold tq Real.logb
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) hl21.le) hlog.le
  unfold aF
  exact Nat.le_floor (hA.trans h1)

open Classical in
/-- **Theorem R⁺** (D5, Theorem `thm:e2c-Rplus`), from P1, P2 and PNT2 (the inputs of Theorem R,
in the forms of `FewRunsTransfer`): for every `r₀ ≥ 1` there is `L₀` such that for every `n`
with `L ≥ L₀` binary digits and every integer `A` with `0 ≤ A ≤ L^{1/4}/log₂ L`, if the digits of
`n` at the positions `A ≤ j < L - A` form at most `r₀` runs (counted by their starts
`IsRunStartA`), and `n` is neither `2^k - 1` with `k` odd nor a power of `4`, then
`Σ_{p < n prime, s(p) = s(n-p)} log p ≥ 2^L/(12√L)`. The threshold is not explicit. -/
theorem theoremRplus (hP1 : P1) (hP2 : P2) (hPNT : PNT2) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) :
    ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size → ∀ A : ℕ,
      (A : ℝ) ≤ (n.size : ℝ) ^ ((1 : ℝ) / 4) / Real.logb 2 n.size →
      ((range n.size).filter (fun k => IsRunStartA n A k ∧ k < n.size - A)).card ≤ r₀ →
      (¬ ∃ k, Odd k ∧ n = 2 ^ k - 1) → (¬ ∃ j, n = 4 ^ j) →
      (2 : ℝ) ^ n.size / (12 * Real.sqrt n.size) ≤
        ∑ p ∈ (range n).filter (fun p => p.Prime ∧ s p = s (n - p)), Real.log p := by
  obtain ⟨c₁, K₁, hc₁, hc₁1, hK₁, hP1K⟩ := hP1
  obtain ⟨C₂, hC₂, hP2K⟩ := hP2
  obtain ⟨c₃, c₄, C, hc₃, hc₄, hC, hPNTK⟩ := hPNT
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set T := Nat.clog 2 r₀ + 10 with hTdef
  set w0 := r₀ * T with hw0def
  have hT : 1024 * r₀ ≤ 2 ^ T := by
    have h1 := Nat.le_pow_clog (b := 2) (by norm_num) r₀
    calc 1024 * r₀ ≤ 1024 * 2 ^ Nat.clog 2 r₀ := by omega
      _ = 2 ^ T := by rw [hTdef, pow_add]; ring
  have hT10 : 10 ≤ T := by omega
  have hTw : T ≤ w0 := Nat.le_mul_of_pos_left _ (by omega)
  set K₂ := Real.sqrt ((w0 + 8) / (4 * c₁ * Real.log 2)) + 1 with hK₂def
  have hK₂1 : 1 ≤ K₂ := by have := Real.sqrt_nonneg ((w0 + 8) / (4 * c₁ * Real.log 2)); linarith
  have hK₂ : (w0 : ℝ) + 8 ≤ 4 * c₁ * K₂ ^ 2 * Real.log 2 := by
    have hx : 0 ≤ ((w0 : ℝ) + 8) / (4 * c₁ * Real.log 2) := by positivity
    have h1 : ((w0 : ℝ) + 8) / (4 * c₁ * Real.log 2) ≤ K₂ ^ 2 := by
      have hs := Real.sq_sqrt hx
      have h0 := Real.sqrt_nonneg (((w0 : ℝ) + 8) / (4 * c₁ * Real.log 2))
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
  have hCK0 : 0 ≤ CK := le_trans (by positivity) hC1
  set Cμ := 4 * (2 + 8 * CK) / Real.log 2 with hCμdef
  have hCμ : 4 * (2 + 8 * CK) ≤ Cμ * Real.log 2 := by rw [hCμdef]; field_simp; rfl
  have hCμ0 : 0 ≤ Cμ := by positivity
  have hCμ8 : 8 ≤ Cμ := by
    rw [hCμdef, le_div_iff₀ hl2]; nlinarith
  clear_value Cμ CK K₂ w0 T
  have hev : ∀ᶠ L : ℕ in atTop, (∀ j ∈ range r₀,
      4 * muP Cμ w0 T j L + 4 * wF w0 L + 2 ≤ L ∧ 1000 ≤ L ∧ T ≤ L ∧
      (2 : ℝ) ^ muP Cμ w0 T j L ≤ Real.exp (c₃ * Real.sqrt (L * Real.log 2 / 2)) ∧
      2 * Real.pi * etaP K₂ w0 L ≤ 1 ∧
      2 * ((wF w0 L + 2 * muP Cμ w0 T j L : ℕ) : ℝ) *
        (((wF w0 L + 2 * muP Cμ w0 T j L : ℕ) : ℝ) + 1) /
        ((L - 2 * muP Cμ w0 T j L - 2 * wF w0 L : ℕ) : ℝ) ≤ 1 / 500 ∧
      ∀ n, 3 ≤ n → n < 2 ^ L →
        (2 : ℝ) ^ L / (12 * Real.sqrt L) +
            Real.sqrt (n - 1 : ℕ) * Nat.log 2 (n - 1) * Real.log (n - 1 : ℕ) ≤
          LBSp L T (muP Cμ w0 T j L) ((muP Cμ w0 T j L + 3) / 4) (KP CK w0 L) (wF w0 L) w0 r₀
            (L - 2 * muP Cμ w0 T j L - 2 * wF w0 L) n (etaP K₂ w0 L)
            (BF C₂ C c₄ L (muP Cμ w0 T j L)) c₁ K₁ C c₄) ∧ 1 ≤ Real.log L :=
    ((eventually_all_finset (range r₀)).2 fun j _ =>
      eventually_final_plus hc₁ hc₁1 (by linarith) (by linarith) hc₃ hc₄ hC hT hK₂1 hK₂ hC1 hC2
        hCμ0 hCμ j).and ((ev_Phi w0).mono fun L h => h.2.2)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hev
  refine ⟨L₀, fun n hn A hA hruns hmer hpow => ?_⟩
  set L := n.size with hLdef
  obtain ⟨hgood, hu⟩ := hL₀ L hn
  obtain ⟨hs0, hL1000, -⟩ := hgood 0 (mem_range.2 (by omega))
  have hAa : A ≤ aF L := le_aF (by omega) hA
  have hAw : 2 * A ≤ wF w0 L := by unfold wF; omega
  have hAL : A < L - A := by omega
  obtain ⟨j, hj, hfree⟩ := D5RplusThm.choose_mu (n := n) (L := L) (A := A) (T := T) (r₀ := r₀)
    (μ₀ := ⌈Cμ * PhiF w0 L * Real.log L⌉₊ + T + 8) hruns hAL (by omega)
  obtain ⟨hs, -, hTL, hμexp, hη1, hδ, hfin⟩ := hgood j (mem_range.2 hj)
  set μ := muP Cμ w0 T j L with hμdef
  set w := wF w0 L with hwdef
  have hμ8 : 8 ≤ μ := le_trans (by omega)
    (muP_bounds (T := T) (j := j) (w0 := w0) hCμ0 (by omega : 1 ≤ L)).2.2
  have hw0w : w0 ≤ w := by rw [hwdef]; unfold wF; omega
  have hnX : n < 2 ^ L := Nat.lt_size_self n
  have hn3 : 3 ≤ n := by
    by_contra h
    have : n < 2 ^ 2 := by omega
    have := Nat.size_le.2 this
    omega
  -- `4A ≤ μ`
  have hAμ : 4 * A ≤ μ := by
    have hm := (muP_bounds (T := T) (j := j) (w0 := w0) hCμ0 (by omega : 1 ≤ L)).2.1
    have hwP : (w : ℝ) ≤ PhiF w0 L := wF_le_PhiF (by omega)
    have hP0 : 0 ≤ PhiF w0 L := le_trans (by linarith) (log_le_PhiF w0 L)
    have : (w : ℝ) * 8 ≤ μ := by
      have h1 : PhiF w0 L ≤ PhiF w0 L * Real.log L := le_mul_of_one_le_right hP0 hu
      have h2 : 8 * (PhiF w0 L * Real.log L) ≤ Cμ * (PhiF w0 L * Real.log L) :=
        mul_le_mul_of_nonneg_right hCμ8 (by positivity)
      have e : Cμ * PhiF w0 L * Real.log L = Cμ * (PhiF w0 L * Real.log L) := by ring
      linarith
    have : w * 8 ≤ μ := by exact_mod_cast this
    omega
  -- the sets `W`, `W_mid`, `I′`
  have hWm : (D5RplusThm.Wmid n L A T).card ≤ w0 :=
    (D5RplusThm.card_Wmid_le n L A T).trans (by rw [hw0def] at *; exact Nat.mul_le_mul_right T hruns)
  have hW : (D5RplusThm.Wset n L A T).card ≤ w := by
    have := D5RplusThm.card_Wset_le (n := n) (L := L) (A := A) (T := T) (by omega)
    unfold wF at hwdef; omega
  have hIge := D5RplusThm.card_Iset_ge (n := n) (L := L) (A := A) (T := T) (μ := μ) (lam0 := L - μ)
    (Nat.sub_le _ _)
  have hIle : (D5RplusThm.Iset n L A T μ (L - μ)).card ≤ L := by
    have := card_le_card (filter_subset (fun j => ¬ InWplus n L A T j) (Ico μ (L - μ)))
    rw [Nat.card_Ico] at this
    exact this.trans (by omega)
  set ℓ := (D5RplusThm.Iset n L A T μ (L - μ)).card with hℓdef
  have hℓmin : L - 2 * μ - 2 * w ≤ ℓ := by omega
  have hℓ1 : 1 ≤ L - 2 * μ - 2 * w := by omega
  have hbig : (D5RplusThm.Wset n L A T).card + 2 * μ ≤ ℓ := by omega
  have hK₂0 : 0 ≤ K₂ := by linarith
  have hη0 : 0 ≤ etaP K₂ w0 L := etaP_nonneg hK₂0 w0 L
  have hK1 : 1 ≤ KP CK w0 L := by unfold KP; omega
  have hℓR : (1 : ℝ) ≤ ℓ := by exact_mod_cast (hℓ1.trans hℓmin)
  have ht : 0 < Real.sqrt (8 * (KP CK w0 L : ℝ) / ℓ) := by
    apply Real.sqrt_pos.2
    have : (1 : ℝ) ≤ KP CK w0 L := by exact_mod_cast hK1
    positivity
  have hSle : (((D5RplusThm.Wset n L A T).card + 2 * μ : ℕ) : ℝ) ≤ ((w + 2 * μ : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (D5RplusThm.Wset n L A T).card + 2 * μ ≤ w + 2 * μ)
  have hℓminR : (1 : ℝ) ≤ ((L - 2 * μ - 2 * w : ℕ) : ℝ) := by exact_mod_cast hℓ1
  have hℓleR : ((L - 2 * μ - 2 * w : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast hℓmin
  have hratio : 2 * (((D5RplusThm.Wset n L A T).card + 2 * μ : ℕ) : ℝ) *
      ((((D5RplusThm.Wset n L A T).card + 2 * μ : ℕ) : ℝ) + 1) / ℓ ≤
      2 * ((w + 2 * μ : ℕ) : ℝ) * (((w + 2 * μ : ℕ) : ℝ) + 1) / ((L - 2 * μ - 2 * w : ℕ) : ℝ) := by
    have h0 : (0 : ℝ) ≤ (((D5RplusThm.Wset n L A T).card + 2 * μ : ℕ) : ℝ) := Nat.cast_nonneg _
    calc _ ≤ 2 * ((w + 2 * μ : ℕ) : ℝ) * (((w + 2 * μ : ℕ) : ℝ) + 1) / ℓ :=
          div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hSle (by norm_num))
            (by linarith) (by linarith) (by positivity)) (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by linarith) hℓleR
  have hcm : 0 ≤ (1 - 2 * (((D5RplusThm.Wset n L A T).card + 2 * μ : ℕ) : ℝ) *
      (((D5RplusThm.Wset n L A T).card + 2 * μ : ℕ) + 1) / ℓ) / Real.sqrt (2 * ℓ + 2) := by
    apply div_nonneg _ (Real.sqrt_nonneg _)
    push_cast at hratio hδ ⊢
    linarith
  have hg : 0 ≤ (2 : ℝ) ^ L / 16 - r₀ * 2 ^ (L - T) := by
    have h1 : ((1024 * r₀ : ℕ) : ℝ) ≤ ((2 ^ T : ℕ) : ℝ) := by exact_mod_cast hT
    push_cast at h1
    have h2 : (2 : ℝ) ^ L = 2 ^ T * 2 ^ (L - T) := by rw [← pow_add, Nat.add_sub_cancel' hTL]
    rw [h2]
    have : (0 : ℝ) ≤ 2 ^ (L - T) := by positivity
    have h3 := mul_le_mul_of_nonneg_right h1 this
    have h4 : (0 : ℝ) ≤ 2 ^ T * 2 ^ (L - T) := by positivity
    linarith
  have hnum : 0 ≤ 1 - 2 * ((w + 2 * μ : ℕ) : ℝ) * (((w + 2 * μ : ℕ) : ℝ) + 1) /
      ((L - 2 * μ - 2 * w : ℕ) : ℝ) := by linarith
  have hB0 : 0 ≤ BF C₂ C c₄ L μ := le_trans (by positivity) (le_max_of_le_left (le_max_left _ _))
  have hLBS := LBSp_le_LBRp (L := L) (T := T) (μ := μ) (q₀ := (μ + 3) / 4) (K := KP CK w0 L)
    (wc := (D5RplusThm.Wset n L A T).card) (wm' := (D5RplusThm.Wmid n L A T).card) (w := w) (wm := w0) (ℓ := ℓ)
    (ℓmin := L - 2 * μ - 2 * w)
    (r := ((range L).filter (fun k => IsRunStartA n A k ∧ k < L - A)).card) (r₀ := r₀)
    (n := n) (η := etaP K₂ w0 L) (B := BF C₂ C c₄ L μ) (c₁ := c₁) (K₁ := K₁) (C := C) (c₄ := c₄)
    hW hWm hℓ1 hℓmin hIle hruns hK1 hη0 hB0 (by linarith) hC (by omega) hnum hg
  exact theoremRplus_core hP1K (by linarith) hc₁.le hP2K (by linarith) hPNTK hC hc₃ hc₄.le
    (μ := μ) (q₀ := (μ + 3) / 4) (K := KP CK w0 L) (η := etaP K₂ w0 L)
    (t := Real.sqrt (8 * (KP CK w0 L : ℝ) / ℓ)) hn3 hmer hpow (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hfree hμexp hη0 hη1 ht hbig hcm
    ((hfin n hn3 hnX).trans hLBS)

open Classical in
/-- **Theorem R⁺ from published inputs only** (D5, Theorem `thm:e2c-Rplus`, both inequalities):
from MMR19 Théorème A for `q = 2` (P1), Vinogradov's estimate in Davenport's form (P2), and the
prime number theorem for progressions in Davenport's form (PNT2), in their canonical statements
of `Inputs`. For every `r₀ ≥ 1` there is `L₀` such that for every `n` with `L ≥ L₀` digits and
every `A ≤ L^{1/4}/log₂ L` with at most `r₀` runs of the digits of `n` at `A ≤ j < L - A`, `n`
neither `2^k - 1` with `k` odd nor a power of `4`:
`Σ_{p < n prime, s(p) = s(n-p)} log p ≥ 2^L/(12√L) ≥ n/(12√L)`. -/
theorem theoremRplus_published (h1 : Inputs.MMR19ThmA 2) (h2 : Inputs.VinogradovDavenport)
    (h3 : Inputs.PNTAPDavenport) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) :
    ∃ L₀ : ℕ, ∀ n : ℕ, L₀ ≤ n.size → ∀ A : ℕ,
      (A : ℝ) ≤ (n.size : ℝ) ^ ((1 : ℝ) / 4) / Real.logb 2 n.size →
      ((range n.size).filter (fun k => IsRunStartA n A k ∧ k < n.size - A)).card ≤ r₀ →
      (¬ ∃ k, Odd k ∧ n = 2 ^ k - 1) → (¬ ∃ j, n = 4 ^ j) →
      (n : ℝ) / (12 * Real.sqrt n.size) ≤ (2 : ℝ) ^ n.size / (12 * Real.sqrt n.size) ∧
      (2 : ℝ) ^ n.size / (12 * Real.sqrt n.size) ≤
        ∑ p ∈ (range n).filter (fun p => p.Prime ∧ s p = s (n - p)), Real.log p := by
  obtain ⟨L₀, hL₀⟩ := theoremRplus (Inputs.P1_base2 h1) (Inputs.P2_base2 h2)
    (Inputs.PNT2_of_PNTAP h3) hr₀
  refine ⟨L₀, fun n hn A hA hruns hmer hpow => ⟨?_, hL₀ n hn A hA hruns hmer hpow⟩⟩
  have hnX : (n : ℝ) ≤ 2 ^ n.size := by exact_mod_cast (Nat.lt_size_self n).le
  exact div_le_div_of_nonneg_right hnX (by positivity)

end D5RplusThm2
end DigitSums

#print axioms DigitSums.D5RplusThm2.LBSp_le_LBRp
#print axioms DigitSums.D5RplusThm2.LBSp_ge
#print axioms DigitSums.D5RplusThm2.GQ
#print axioms DigitSums.D5RplusThm2.GLexp
#print axioms DigitSums.D5RplusThm2.err_e1
#print axioms DigitSums.D5RplusThm2.err_e2
#print axioms DigitSums.D5RplusThm2.err_e3
#print axioms DigitSums.D5RplusThm2.err_e4
#print axioms DigitSums.D5RplusThm2.err_e5
#print axioms DigitSums.D5RplusThm2.err_e6
#print axioms DigitSums.D5RplusThm2.eventually_final_plus
#print axioms DigitSums.D5RplusThm2.theoremRplus
#print axioms DigitSums.D5RplusThm2.theoremRplus_published
