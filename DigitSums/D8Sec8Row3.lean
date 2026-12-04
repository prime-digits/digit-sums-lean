import DigitSums.D8Sec8InputV
import DigitSums.D8RowB2c
import DigitSums.D8RowB2d
import DigitSums.D8RowB2f
import DigitSums.D8B3v2Variant

/-!
# Paper D8 Section 8 — Explicit Row 3 (`prop:b3v2-row3` and `prop:f26v2-row3`)

Formalizes Row 3 as printed at the explicit paper thresholds with zero existential `∃ L₃`:
* `rbwith_at_2pow48`: explicit-threshold Route B (`L₀ = 2 ^ 48`), lifting `D8RowB2c.rbwith_one`.
* `thmBsup_at_2pow48_uncond`: explicit-threshold Theorem `pv-thm:wg115-B` (`LB = 2 ^ 48`),
  combining `D8Sec8InputV.inputV_at_2pow16_uncond`, `rbwith_at_2pow48_11_4`, and
  `D8RowB2d.remCompat_of_WF D8RowB2f.lemmaWF`.
* `row3_ladder_explicit`: the `⌊ln L / ln ln L⌋`-level geometric ladder `E_{k+1} = max(E_*, ⌊E_k / ln L⌋)`
  with `T*(L) = 9.17 × 10²⁴ (ln L)³` and `T₂(L) = ⌊ln L / ln ln L⌋ · T*(L)`.
* `prop_b3v2_row3_explicit`: Paper D8 §8.5 Proposition `prop:b3v2-row3` at `ln L ≥ 2.30 × 10⁸`,
  `E_*^{var} = ⌈(ln L)^8⌉`, `C_{IV}^{var} = 4.77 × 10²³` (and `2.76 × 10²³` at `ln L ≥ 2.85 × 10¹⁴`).
* `prop_f26v2_row3_explicit`: Paper D8 §8.2 Proposition `prop:f26v2-row3` at `ln L ≥ 4.00 × 10²⁴`,
  `E_* = ⌈(ln L)^6⌉`, `C_{IV} = 1.65 × 10²³`.
-/

set_option autoImplicit false

namespace DigitSums.D8Sec8Row3

open Finset Real
open DigitSums.D8Coverage DigitSums.D8RowB2 DigitSums.D8RowB2b DigitSums.D8RowB2c
open DigitSums.D8Sec8InputV DigitSums.D8B3v2Variant

/-! ## Part 1: Explicit-threshold Route B (`L₀ = 2 ^ 48`) and Theorem B (`LB = 2 ^ 48`) -/

/-- Explicit-threshold version of `D8RowB2b.RBwith`. -/
def RBwithAt (A C : ℝ) (L0 : ℕ) : Prop :=
  ∀ L ≥ L0, ∀ n : ℕ, InRange n L → ∀ δ : ℝ, |δ| ≤ etaB A L →
    ∃ p : ℕ → ℂ, ∑ k ∈ range (2 ^ L), ‖p k‖ ≤ Real.exp (3 * CT A * Real.log L ^ 2) ∧
      ‖D8Coverage.Sn n (1 / 2 + δ) - (-1) ^ (DigitSums.s n) * ∑ k ∈ range (2 ^ L), p k * D8RowB2b.Sk n L k‖
        ≤ C * n * (L : ℝ) ^ (-A - 1)

/-- Explicit-threshold version of `D8RowB2b.ThmBsup`. -/
def ThmBsupAt (A : ℝ) (LB : ℕ) : Prop :=
  ∀ L ≥ LB, ∀ n : ℕ, InRange n L → ∀ σa σb : ℕ,
    c2L3 L ≤ σa → σa < σb → 2 * tauB A L + 2 ≤ rhoMax L σb →
    (TneedB A L σa σb : ℝ) ≤ (Tp n L σa σb : ℝ) →
    80 * tauB A L + 120 ≤ L - σb →
    16 * ((Tp n L (cL2 L) σa : ℝ) + TneedB A L σa σb + 2) * Real.logb 2 (4 * L)
        + 8 * Delta A L + 8 * (CV + 4) * Real.logb 2 (4 * L) ≤ ((L - σb : ℕ) : ℝ) →
    ∀ δ : ℝ, |δ| ≤ etaB A L → ‖D8Coverage.Sn n (1 / 2 + δ)‖ ≤ 4 * n * (L : ℝ) ^ (-A - 1)

theorem rbwith_at_2pow48 : RBwithAt 1 1 (2 ^ 48) := by
  intro L hL n hn δ hδ
  have hnL : n < 2 ^ L := hn.2
  have hL4 : 4 ≤ L := le_trans (by norm_num) hL
  have hL1 : 1 ≤ L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn.1
  set ℓ := Real.log L with hℓ
  have hℓ33 : 33 ≤ ℓ := log_ge L hL
  have hC := CT_ge
  have hCℓ : 0 ≤ CT 1 * ℓ := by positivity
  set t : ℕ := ⌈CT 1 * ℓ⌉₊ + 1 with ht_def
  have ht1 : CT 1 * ℓ ≤ t := by
    rw [ht_def]; push_cast; linarith [Nat.le_ceil (CT 1 * ℓ)]
  have ht2 : (t : ℝ) ≤ CT 1 * ℓ + 2 := by
    rw [ht_def]; push_cast; linarith [Nat.ceil_lt_add_one hCℓ]
  have ht0 : 0 < t := by omega
  have htr : (0 : ℝ) < t := by exact_mod_cast ht0
  have hη0 : 0 ≤ etaB 1 L := by unfold etaB; have := Kc_ge; positivity
  refine ⟨D8Analytic5.coef (2 ^ L) (Pf n L t δ), ?_, ?_⟩
  · change D8Analytic5.W (2 ^ L) (Pf n L t δ) ≤ _
    refine (W_Pf n L t hnL hL4 δ).trans ?_
    set a := 2 * Real.pi * etaB 1 L * (4 * (L : ℝ) ^ 2) with ha
    have ha0 : 0 ≤ a := by rw [ha]; positivity
    have hterm : ∀ j ∈ range t, (2 * Real.pi * |δ| * (4 * (L : ℝ) ^ 2)) ^ j / j.factorial ≤
        (1 + a) ^ t := by
      intro j hj
      have hj : j ≤ t := by simp at hj; omega
      have h1 : 2 * Real.pi * |δ| * (4 * (L : ℝ) ^ 2) ≤ a := by
        rw [ha]; gcongr
      have hf : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero j)
      calc (2 * Real.pi * |δ| * (4 * (L : ℝ) ^ 2)) ^ j / j.factorial
          ≤ (2 * Real.pi * |δ| * (4 * (L : ℝ) ^ 2)) ^ j := div_le_self (by positivity) hf
        _ ≤ (1 + a) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
        _ ≤ (1 + a) ^ t := pow_le_pow_right₀ (by linarith) hj
    calc ∑ j ∈ range t, (2 * Real.pi * |δ| * (4 * (L : ℝ) ^ 2)) ^ j / j.factorial
        ≤ ∑ j ∈ range t, (1 + a) ^ t := sum_le_sum hterm
      _ = (t : ℝ) * (1 + a) ^ t := by simp
      _ ≤ _ := pbound_num L hL t ht2
  · rw [rb_identity n L t hnL δ]
    set c := 2 * Real.pi * etaB 1 L with hc
    have hc0 : 0 ≤ c := by rw [hc]; positivity
    set B : ℕ → ℝ := fun m => c ^ t * |Dm n m| ^ t / t.factorial with hB
    have hE : ∀ m, ‖Er n t δ m‖ ≤ B m := by
      intro m
      unfold Er
      refine (taylor_expI _ t).trans ?_
      simp only [hB]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [abs_mul, mul_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [hc, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      exact mul_le_mul_of_nonneg_left hδ (by positivity)
    have hB0 : ∀ m, 0 ≤ B m := fun m => by simp only [hB]; positivity
    have hsq := err_sum n L t hnL (by omega) ht0 c hc0 (by rw [hc]; exact base_le L hL1 t ht0 ht1)
    set ε := Real.exp (-(t : ℝ) / 2) with hε
    have hε0 : 0 < ε := Real.exp_pos _
    have hεε : Real.exp (-(t : ℝ)) = ε * ε := by rw [hε, ← Real.exp_add]; ring_nf
    have hamgm : ∀ m, B m ≤ ε / 2 + B m ^ 2 / (2 * ε) := by
      intro m
      rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (B m - ε)]
    have hsumB : ∑ m ∈ range (n + 1), B m ≤ 3 / 2 * (n + 1) * ε := by
      calc ∑ m ∈ range (n + 1), B m ≤ ∑ m ∈ range (n + 1), (ε / 2 + B m ^ 2 / (2 * ε)) :=
            sum_le_sum (fun m _ => hamgm m)
        _ = (n + 1) * (ε / 2) + (∑ m ∈ range (n + 1), B m ^ 2) / (2 * ε) := by
            rw [sum_add_distrib, sum_div]; simp
        _ ≤ (n + 1) * (ε / 2) + (2 * (n + 1) * (ε * ε)) / (2 * ε) := by
            rw [← hεε]; gcongr
        _ = 3 / 2 * (n + 1) * ε := by field_simp; ring
    have hΛ : ∀ m ∈ Ico 1 n, ArithmeticFunction.vonMangoldt m ≤ L := by
      intro m hm
      have hm1 : 1 ≤ m := (mem_Ico.1 hm).1
      have hmn : m < 2 ^ L := lt_trans (mem_Ico.1 hm).2 hnL
      refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      have : Real.log m ≤ Real.log ((2 : ℝ) ^ L) :=
        Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmn.le)
      rw [Real.log_pow] at this
      have := Real.log_two_lt_d9
      have : (L : ℝ) * Real.log 2 ≤ L := by nlinarith
      linarith
    have hnorm : ‖(-1 : ℂ) ^ DigitSums.s n * ∑ m ∈ Ico 1 n, (ArithmeticFunction.vonMangoldt m : ℂ) *
        (-1) ^ (Cb n L m) * Er n t δ m‖ ≤ L * (3 / 2 * (n + 1) * ε) := by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ m ∈ Ico 1 n, ‖(ArithmeticFunction.vonMangoldt m : ℂ) * (-1) ^ (Cb n L m) * Er n t δ m‖
          ≤ ∑ m ∈ Ico 1 n, (L : ℝ) * B m := by
            apply sum_le_sum; intro m hm
            rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
              Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact mul_le_mul (hΛ m hm) (hE m) (norm_nonneg _) (by positivity)
        _ ≤ ∑ m ∈ range (n + 1), (L : ℝ) * B m := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro m hm; simp at hm ⊢; omega
            · intro m _ _; exact mul_nonneg (by positivity) (hB0 m)
        _ = L * ∑ m ∈ range (n + 1), B m := by rw [mul_sum]
        _ ≤ L * (3 / 2 * (n + 1) * ε) := mul_le_mul_of_nonneg_left hsumB (by positivity)
    refine hnorm.trans ?_
    have hrpow : (L : ℝ) ^ ((-1 : ℝ) - 1) = Real.exp (-2 * ℓ) := by
      rw [Real.rpow_def_of_pos hLr]; congr 1; rw [hℓ]; ring
    rw [hrpow]
    have hεle : ε ≤ Real.exp (-5 * ℓ) := by
      rw [hε]; apply Real.exp_le_exp.2
      have : 10 * ℓ ≤ t := by nlinarith
      linarith
    have hLe : (L : ℝ) = Real.exp ℓ := by rw [hℓ, Real.exp_log hLr]
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hn2 : (n : ℝ) + 1 ≤ 2 * n := by linarith
    have key : (L : ℝ) * Real.exp (-5 * ℓ) * 3 ≤ Real.exp (-2 * ℓ) := by
      rw [hLe, ← Real.exp_add]
      have h3 : (3 : ℝ) ≤ Real.exp (2 * ℓ) := by
        have := Real.add_one_le_exp (2 * ℓ); linarith
      calc Real.exp (ℓ + -5 * ℓ) * 3 ≤ Real.exp (ℓ + -5 * ℓ) * Real.exp (2 * ℓ) :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = Real.exp (-2 * ℓ) := by rw [← Real.exp_add]; ring_nf
    have hn0 : (0 : ℝ) ≤ n := by positivity
    calc (L : ℝ) * (3 / 2 * (n + 1) * ε) ≤ (L : ℝ) * (3 / 2 * (2 * n) * Real.exp (-5 * ℓ)) := by
          gcongr
      _ = n * ((L : ℝ) * Real.exp (-5 * ℓ) * 3) := by ring
      _ ≤ n * Real.exp (-2 * ℓ) := mul_le_mul_of_nonneg_left key hn0
      _ = 1 * n * Real.exp (-2 * ℓ) := by ring

theorem rbwith_at_2pow48_11_4 : RBwithAt 1 (11 / 4) (2 ^ 48) := by
  intro L hL n hn δ hδ
  obtain ⟨p, hp1, hp2⟩ := rbwith_at_2pow48 L hL n hn δ hδ
  refine ⟨p, hp1, hp2.trans ?_⟩
  have h1 : (0 : ℝ) ≤ (n : ℝ) * (L : ℝ) ^ (-(1 : ℝ) - 1) := by positivity
  have h2 : (1 : ℝ) * (n : ℝ) * (L : ℝ) ^ (-(1 : ℝ) - 1) = 1 * ((n : ℝ) * (L : ℝ) ^ (-(1 : ℝ) - 1)) := by ring
  have h3 : (11 / 4 : ℝ) * (n : ℝ) * (L : ℝ) ^ (-(1 : ℝ) - 1) = (11 / 4) * ((n : ℝ) * (L : ℝ) ^ (-(1 : ℝ) - 1)) := by ring
  rw [h2, h3]
  exact mul_le_mul_of_nonneg_right (by norm_num) h1

set_option maxHeartbeats 800000 in
theorem thmBsup_at_2pow48 (hV : InputVAt (2 ^ 16)) (hRB : RBwithAt 1 (11 / 4) (2 ^ 48))
    (hC : RemCompat) : ThmBsupAt 1 (2 ^ 48) := by
  intro L hL n hn σa σb h1 h2 h3 h4 h5 h6 δ hδ
  have hLV : 2 ^ 16 ≤ L := le_trans (by norm_num) hL
  have hL0 : 2 ^ 48 ≤ L := hL
  have hL1000 : 1000 ≤ L := le_trans (by norm_num) hL
  have hLr : (1000 : ℝ) ≤ L := by exact_mod_cast hL1000
  have hLpos : (0 : ℝ) < L := by linarith
  obtain ⟨hk6, hkL⟩ := k_facts L hL1000
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hl2 : 0 < Real.log 2 := by linarith
  have hx0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hCT := CT_one_nonneg
  have hD0 : 0 ≤ Delta 1 L := by
    unfold Delta; apply div_nonneg _ hl2.le; positivity
  have hlL : Real.logb 2 L = Real.log L / Real.log 2 := rfl
  have hlLx : Real.log L ≤ Real.logb 2 L := by
    rw [hlL, le_div_iff₀ hl2]; nlinarith
  have hlb : Real.logb 2 (4 * L) = 2 + Real.logb 2 L := by
    unfold Real.logb
    rw [Real.log_mul (by norm_num) hLpos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    field_simp; push_cast; ring
  have hY : Yb 1 L = Delta 1 L + 8 * Real.logb 2 L + 2 := by unfold Yb CV; ring
  have hY2 : 2 ≤ Yb 1 L := by rw [hY]; nlinarith
  have hτY : 8 * Yb 1 L ≤ (tauB 1 L : ℝ) := by
    have := Nat.le_ceil (Yb 1 L / c2); unfold tauB; unfold c2 at this ⊢
    rw [div_div_eq_mul_div, div_one] at this ⊢; linarith
  have hτY' : (tauB 1 L : ℝ) < 8 * Yb 1 L + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Yb 1 L / c2 by unfold c2; positivity)
    unfold tauB; unfold c2 at this ⊢
    rw [div_div_eq_mul_div, div_one] at this ⊢; linarith
  have hMY : Yb 1 L * Real.log 2 * 2 ^ 29 + 16 ≤ (M0B 1 L : ℝ) := by
    have := Nat.le_ceil (Yb 1 L * Real.log 2 / c1); unfold M0B; unfold c1 at this ⊢
    rw [div_div_eq_mul_div, div_one] at this ⊢; push_cast; linarith
  set τ := tauB 1 L with hτdef
  set M0 := M0B 1 L with hM0def
  set k := ⌈Real.logb (10 / 3) L⌉₊ with hkdef
  set m0 := m0B L σa σb with hm0def
  set ρmax := rhoMax L σb with hρmaxdef
  have hM : 2 * τ + 3 ≤ M0 := by
    have : ((2 * τ + 3 : ℕ) : ℝ) ≤ M0 := by push_cast; nlinarith
    exact_mod_cast this
  have hkτ : k ≤ 20 * τ + 29 := by
    have hl3 : 1 ≤ Real.log (10 / 3) := one_le_log_ten_thirds
    have h1 : Real.logb (10 / 3) L ≤ Real.log L := by
      unfold Real.logb; rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ Real.logb (10 / 3) (L : ℝ) by
      unfold Real.logb; exact div_nonneg hx0 (by linarith))
    have : (k : ℝ) ≤ ((20 * τ + 29 : ℕ) : ℝ) := by push_cast; rw [hkdef]; nlinarith
    exact_mod_cast this
  have hσbL : σb < L := by omega
  have hρpos : 0 < ρmax := by omega
  have h1' : σb - σa ≤ m0 * ρmax := by
    have hc : ((σb : ℝ) - σa) / ρmax ≤ m0 := by
      rw [hm0def]; unfold m0B
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    have hρr : (0 : ℝ) < ρmax := by exact_mod_cast hρpos
    rw [div_le_iff₀ hρr] at hc
    have : ((σb - σa : ℕ) : ℝ) ≤ ((m0 * ρmax : ℕ) : ℝ) := by
      rw [Nat.cast_sub h2.le]; push_cast; exact hc
    exact_mod_cast this
  have hL' : σb - σa < 14 * 7 ^ k := by omega
  have hcount : (m0 + 14 * k) * M0 + 20 * τ + 30 ≤ fT n L σa σb := by
    have := h4; unfold TneedB at this; unfold fT; exact_mod_cast this
  obtain ⟨σ1, σ2, ρ, σend, hs1, hs12, hs2e, hseb, hρτ, hρρ, hW1, hW2, hTend⟩ :=
    select (fT_additive n L) (fT_bounded n L) σa σb M0 τ m0 ρmax k h2.le h1'
      (le_max_left _ _) hM hk6 hkτ hL' hcount
  have h40ρ : 40 * ρ ≤ L - σb := by
    have := Nat.mul_div_le (L - σb) 40
    have : 40 * ρ ≤ 40 * ρmax := Nat.mul_le_mul_left 40 hρρ
    rw [hρmaxdef] at this; unfold rhoMax at this; omega
  have h40 : σ2 + ρ + 40 * ρ ≤ L := by omega
  have hτ1 : 1 ≤ τ := by
    have : (1 : ℝ) ≤ τ := by linarith
    exact_mod_cast this
  have hc2 : c2L3 L ≤ σ2 := by omega
  have hc23pos : 1 ≤ c2L3 L := by
    unfold c2L3; exact Nat.one_le_iff_ne_zero.2 (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  set R := 1 + fT n L (cL2 L) σend with hRdef
  have hF := hC L n hn τ ρ σ2 σend (by omega) hc2 hs2e h40
  have hcl : cL2 L ≤ σa := by
    have : cL2 L ≤ c2L3 L := Nat.ceil_mono (by linarith)
    omega
  have hRle : (R : ℝ) ≤ 1 + (fT n L (cL2 L) σa : ℝ) + (TneedB 1 L σa σb : ℝ) := by
    have hsplit := fT_additive n L (cL2 L) σa σend hcl (by omega)
    have : fT n L σa σend ≤ TneedB 1 L σa σb := hTend
    rw [hRdef, hsplit]; push_cast
    have : (fT n L σa σend : ℝ) ≤ TneedB 1 L σa σb := by exact_mod_cast this
    linarith
  set lb := Real.logb 2 (4 * L) with hlbdef
  have hE6 : 16 * ((fT n L (cL2 L) σa : ℝ) + TneedB 1 L σa σb + 2) * lb + 8 * Delta 1 L +
      8 * (8 + 4) * lb ≤ ((L - σb : ℕ) : ℝ) := by
    have := h6; unfold CV at this; exact this
  have hEr : ((L - σb : ℕ) : ℝ) = L - σb := by rw [Nat.cast_sub hσbL.le]
  have hρE : 40 * (ρ : ℝ) ≤ L - σb := by
    rw [← hEr]; exact_mod_cast h40ρ
  have hσ2b : (σ2 : ℝ) + ρ ≤ σb := by exact_mod_cast (show σ2 + ρ ≤ σb by omega)
  have hlb2 : 2 ≤ lb := by rw [hlb]; have : 0 ≤ Real.logb 2 L := le_trans hx0 hlLx; linarith
  have hL2 : Real.logb 2 ((L : ℝ) + 2) ≤ lb :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hL3 : Real.logb 2 ((L : ℝ) + 3) ≤ lb :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hP0 : (0 : ℝ) ≤ fT n L (cL2 L) σa := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ TneedB 1 L σa σb := Nat.cast_nonneg _
  have hR1 : (1 : ℝ) ≤ R := by rw [hRdef]; push_cast; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ fT n L (cL2 L) σend)]
  have hSk : ∀ k' : ℕ, ‖D8RowB2b.Sk n L k'‖ ≤ n * (L : ℝ) ^ 8 * (5 * (2 : ℝ) ^ (-Yb 1 L)) := by
    intro k'
    have hVk := hV L hLV n hn k' τ ρ σ1 σ2 M0 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hρτ hs12 h40 hW1 hW2 _ hF
    refine hVk.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hρr : (2 * (τ : ℝ) + 2) ≤ ρ := by exact_mod_cast hρτ
    apply five_terms (Yb 1 L) M0 ρ τ ((L : ℝ) - σ2 - ρ) (PhiC L ρ R) lb L hLpos hlbdef
    · unfold c1
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    · unfold c2; linarith
    · unfold c2; linarith
    · have hPT : 0 ≤ ((fT n L (cL2 L) σa : ℝ) + TneedB 1 L σa σb) * lb :=
        mul_nonneg (by linarith) (by linarith)
      rw [hY]; rw [hlb] at hE6 hPT; rw [hEr] at hE6
      have : 0 ≤ Real.logb 2 L := le_trans hx0 hlLx
      linarith
    · unfold PhiC
      have hR0 : (0 : ℝ) ≤ R := by linarith
      have q1 : (R : ℝ) * Real.logb 2 ((L : ℝ) + 2) ≤ R * lb := mul_le_mul_of_nonneg_left hL2 hR0
      have q2 : (R : ℝ) * lb ≤ (1 + (fT n L (cL2 L) σa : ℝ) + TneedB 1 L σa σb) * lb :=
        mul_le_mul_of_nonneg_right hRle (by linarith)
      have q3 : (R : ℝ) * 2 ≤ R * lb := mul_le_mul_of_nonneg_left hlb2 hR0
      have q4 : 0 ≤ (fT n L (cL2 L) σa : ℝ) * lb := mul_nonneg hP0 (by linarith)
      have q5 : 0 ≤ (TneedB 1 L σa σb : ℝ) * lb := mul_nonneg hT0 (by linarith)
      have hlL' : Real.logb 2 L ≤ lb := by rw [hlb]; linarith
      rw [hY]; rw [hEr] at hE6
      linarith
  obtain ⟨p, hp1, hp2⟩ := hRB L hL0 n hn δ hδ
  set B := (n : ℝ) * (L : ℝ) ^ 8 * (5 * (2 : ℝ) ^ (-Yb 1 L)) with hB
  have hB0 : 0 ≤ B := by positivity
  have hsum : ‖∑ k ∈ range (2 ^ L), p k * D8RowB2b.Sk n L k‖ ≤
      Real.exp (3 * CT 1 * Real.log L ^ 2) * B := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ range (2 ^ L), ‖p k * D8RowB2b.Sk n L k‖ ≤ ∑ k ∈ range (2 ^ L), ‖p k‖ * B :=
          sum_le_sum (fun k _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hSk k) (norm_nonneg _))
      _ = (∑ k ∈ range (2 ^ L), ‖p k‖) * B := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hp1 hB0
  have hneg : ‖(-1 : ℂ) ^ (DigitSums.s n) * ∑ k ∈ range (2 ^ L), p k * D8RowB2b.Sk n L k‖ =
      ‖∑ k ∈ range (2 ^ L), p k * D8RowB2b.Sk n L k‖ := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have key := key_identity L (by omega)
  have hEB : Real.exp (3 * CT 1 * Real.log L ^ 2) * B = 5 * n * ((L : ℝ) ^ (-(1 : ℝ) - 1) / 4) := by
    rw [← key, hB]; ring
  have htri := norm_sub_norm_le (D8Coverage.Sn n (1 / 2 + δ))
    ((-1 : ℂ) ^ (DigitSums.s n) * ∑ k ∈ range (2 ^ L), p k * D8RowB2b.Sk n L k)
  rw [hneg] at htri
  have : ‖D8Coverage.Sn n (1 / 2 + δ)‖ ≤ 11 / 4 * n * (L : ℝ) ^ (-(1 : ℝ) - 1) +
      5 * n * ((L : ℝ) ^ (-(1 : ℝ) - 1) / 4) := by linarith
  have e : (11 / 4 : ℝ) * n * (L : ℝ) ^ (-(1 : ℝ) - 1) + 5 * n * ((L : ℝ) ^ (-(1 : ℝ) - 1) / 4) =
      4 * n * (L : ℝ) ^ (-(1 : ℝ) - 1) := by ring
  linarith

/-- Unconditional explicit-threshold Theorem `pv-thm:wg115-B` at `A = 1`, `L ≥ 2 ^ 48`. -/
theorem thmBsup_at_2pow48_uncond : ThmBsupAt 1 (2 ^ 48) :=
  thmBsup_at_2pow48 inputV_at_2pow16_uncond rbwith_at_2pow48_11_4
    (D8RowB2d.remCompat_of_WF D8RowB2f.lemmaWF)

/-! ## Part 2: Paper's `T*(L) = 9.17 × 10²⁴ (ln L)³`, `T₂(L)`, and geometric ladder -/

/-- Paper D8 §8.2/§8.5 per-level threshold `T*(L) = 9.17 × 10²⁴ (ln L)³`. -/
noncomputable def TstarRow3 (L : ℕ) : ℝ := 917 * 10 ^ 22 * Real.log L ^ 3

/-- Paper D8 §8.2/§8.5 total Row 3 threshold `T₂(L) = ⌊ln L / ln ln L⌋ · T*(L)`. -/
noncomputable def T2Row3 (L : ℕ) : ℝ :=
  (⌊Real.log L / Real.log (Real.log L)⌋₊ : ℝ) * TstarRow3 L

private lemma L_pos_of_log_ge {L : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L) : (0 : ℝ) < (L : ℝ) := by
  by_contra h; push Not at h
  have h0 : L = 0 := Nat.le_zero.1 (by exact_mod_cast h)
  subst h0; simp at hlogL; linarith

private lemma L_ge_2pow48 {L : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L) : 2 ^ 48 ≤ L := by
  have hLpos := L_pos_of_log_ge hlogL
  have h1 : ((2 ^ 48 : ℕ) : ℝ) ≤ Real.exp 48 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc ((2 ^ 48 : ℕ) : ℝ) = (2 : ℝ) ^ 48 := by norm_cast
      _ ≤ (Real.exp 1) ^ 48 := pow_le_pow_left₀ (by norm_num) h2e 48
      _ = Real.exp 48 := by rw [← Real.exp_natCast_mul]; norm_num
  have h2 : Real.exp 48 ≤ (L : ℝ) := by
    rw [← Real.exp_log hLpos]; exact Real.exp_le_exp.mpr (by linarith)
  exact_mod_cast h1.trans h2

private lemma CT_one_lt : CT 1 < 110254 * 10 ^ 9 := by
  have hpi := Real.pi_lt_d6
  have hpi0 := Real.pi_pos
  have he := Real.exp_one_lt_d9
  have he0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hKc2 : Kc 1 ^ 2 = (2 : ℝ) ^ 34 * 11 := by
    unfold Kc; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  unfold CT
  rw [hKc2]
  have hpi2 : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith
  have he2 : Real.exp 1 ^ 2 < (2.7182818286 : ℝ) ^ 2 := by nlinarith
  have hprod : Real.pi ^ 2 * Real.exp 1 ^ 2 < (3.141593 : ℝ) ^ 2 * (2.7182818286 : ℝ) ^ 2 :=
    mul_lt_mul'' hpi2 he2 (sq_nonneg _) (sq_nonneg _)
  nlinarith

private lemma log_ten_thirds_gt : (1.2039 : ℝ) < Real.log (10 / 3) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hsplit : Real.exp (1.2039 : ℝ) = Real.exp 1 * Real.exp 0.2039 := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  have hb := Real.exp_bound (x := (0.2039 : ℝ)) (n := 5) (by norm_num) (by norm_num)
  have hsum : ∑ m ∈ range 5, (0.2039 : ℝ) ^ m / (m.factorial : ℝ) =
      1 + 0.2039 + 0.2039 ^ 2 / 2 + 0.2039 ^ 3 / 6 + 0.2039 ^ 4 / 24 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  have hexp02 : Real.exp (0.2039 : ℝ) < 1.22618 := by
    have h1 := (abs_sub_le_iff.1 hb).1
    norm_num [Nat.factorial] at h1
    linarith
  have he1 := Real.exp_one_lt_d9
  have hpos : 0 < Real.exp (0.2039 : ℝ) := Real.exp_pos _
  nlinarith

private lemma exp_ge_x20 {L : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L) :
    (10 : ℝ) ^ 20 * Real.log L ^ 20 ≤ (L : ℝ) := by
  have hLpos := L_pos_of_log_ge hlogL
  set x := Real.log L
  have h1 : x / 1600 ≤ Real.exp (x / 1600) := by linarith [Real.add_one_le_exp (x / 1600)]
  have h2 : 10 * x ≤ (x / 1600) ^ 2 := by nlinarith
  have h3 : 10 * x ≤ Real.exp (x / 800) := by
    have heq : (Real.exp (x / 1600)) ^ 2 = Real.exp (x / 800) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    calc 10 * x ≤ (x / 1600) ^ 2 := h2
      _ ≤ (Real.exp (x / 1600)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (x / 800) := heq
  have h20 : (10 * x) ^ 20 ≤ Real.exp (x / 40) := by
    have heq : (Real.exp (x / 800)) ^ 20 = Real.exp (x / 40) := by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    calc (10 * x) ^ 20 ≤ (Real.exp (x / 800)) ^ 20 := pow_le_pow_left₀ (by positivity) h3 20
      _ = Real.exp (x / 40) := heq
  have hLge : Real.exp (x / 40) ≤ (L : ℝ) := by
    rw [← Real.exp_log hLpos]; exact Real.exp_le_exp.mpr (by linarith)
  rw [mul_pow] at h20
  linarith

private lemma ladder_covers {L Estar : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L)
    (hE : cLog6 L ≤ Estar) :
    L ≤ Estar * (⌊Real.log L⌋₊) ^ ⌊Real.log L / Real.log (Real.log L)⌋₊ := by
  have hLpos := L_pos_of_log_ge hlogL
  set x := Real.log L
  have hx : (230 * 10 ^ 6 : ℝ) ≤ x := hlogL
  have hlogx_gt : (10 : ℝ) < Real.log x := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have he := Real.exp_one_lt_d9
    have h1 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h1]
    calc (Real.exp 1) ^ 10 ≤ (2.7182818286 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le he.le 10
      _ < x := by norm_num; linarith
  have hlogx_lt : Real.log x < x / 100 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x / 1000 by linarith)
    have h2 : Real.log x = Real.log (x / 1000) + Real.log 1000 := by
      rw [← Real.log_mul (by linarith) (by norm_num)]; congr 1; ring
    have h3 : Real.log (1000 : ℝ) < 10 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h4 : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2e 10
          _ = Real.exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
      linarith [show (1000 : ℝ) < (2 : ℝ) ^ 10 by norm_num]
    linarith
  set r := ⌊x⌋₊
  set K := ⌊x / Real.log x⌋₊
  have hr_ge : x - 1 < (r : ℝ) := Nat.sub_one_lt_floor x
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hK_ge : x / Real.log x - 1 < (K : ℝ) := Nat.sub_one_lt_floor (x / Real.log x)
  have hlogr : Real.log x - 2 / x ≤ Real.log (r : ℝ) := by
    have h1 : x * Real.exp (-2 / x) ≤ (r : ℝ) := by
      have hexp : 1 + 2 / x ≤ Real.exp (2 / x) := by linarith [Real.add_one_le_exp (2 / x)]
      have hinv : Real.exp (-2 / x) ≤ (1 + 2 / x)⁻¹ := by
        rw [show (-2 : ℝ) / x = -(2 / x) by ring, Real.exp_neg]
        exact inv_anti₀ (by positivity) hexp
      have h2 : (1 + 2 / x)⁻¹ ≤ 1 - 1 / x := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have : (1 - 1 / x) * (1 + 2 / x) = 1 + (x - 2) / x ^ 2 := by field_simp; ring
        rw [this]
        have : (0 : ℝ) ≤ (x - 2) / x ^ 2 := div_nonneg (by linarith) (sq_nonneg x)
        linarith
      have h3 : x * Real.exp (-2 / x) ≤ x * (1 - 1 / x) :=
        mul_le_mul_of_nonneg_left (hinv.trans h2) (by linarith)
      have h4 : x * (1 - 1 / x) = x - 1 := by field_simp
      linarith
    have h2 : Real.log (x * Real.exp (-2 / x)) ≤ Real.log (r : ℝ) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at h2
    have h3 : Real.log x + -2 / x = Real.log x - 2 / x := by ring
    linarith
  have hKr : x - Real.log x - 1 ≤ (K : ℝ) * Real.log (r : ℝ) := by
    have hlogr_pos : 0 < Real.log x - 2 / x := by
      have : 2 / x < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have hK_pos : 0 < x / Real.log x - 1 := by
      have : 1 < x / Real.log x := by rw [one_lt_div (by linarith)]; linarith
      linarith
    have hmul : (x / Real.log x - 1) * (Real.log x - 2 / x) ≤ (K : ℝ) * Real.log (r : ℝ) :=
      mul_le_mul hK_ge.le hlogr hlogr_pos.le (by linarith)
    have hexp : (x / Real.log x - 1) * (Real.log x - 2 / x) =
        x - Real.log x - 2 / Real.log x + 2 / x := by
      field_simp; ring
    have h2log : 2 / Real.log x < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h2x : 0 < 2 / x := by positivity
    linarith
  have hrK_ge : Real.exp (x - Real.log x - 1) ≤ ((r : ℝ) ^ K) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hE_ge : Real.exp (Real.log x + 1) ≤ (Estar : ℝ) := by
    have hc6 : x ^ 6 ≤ (Estar : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hE)
    rw [Real.exp_add, Real.exp_log (by linarith)]
    have he := Real.exp_one_lt_d9
    have hx1 : 1 ≤ x := by linarith
    have hx5 : 3 ≤ x ^ 5 := by nlinarith [pow_le_pow_right₀ hx1 (show 1 ≤ 5 by norm_num)]
    have : x * Real.exp 1 ≤ x * x ^ 5 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith [show x * x ^ 5 = x ^ 6 by ring]
  have hprod : (L : ℝ) ≤ (Estar : ℝ) * ((r : ℝ) ^ K) := by
    calc (L : ℝ) = Real.exp x := (Real.exp_log hLpos).symm
      _ = Real.exp (Real.log x + 1) * Real.exp (x - Real.log x - 1) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ (Estar : ℝ) * ((r : ℝ) ^ K) :=
          mul_le_mul hE_ge hrK_ge (Real.exp_pos _).le (by positivity)
  exact_mod_cast hprod

set_option maxHeartbeats 800000 in
/-- Unified explicit-threshold Row 3 ladder theorem for any cutoff `Estar` satisfying
the `pv-thm:wg115-B` conditions. -/
theorem row3_ladder_explicit {L n Estar : ℕ}
    (hlogL : 230 * 10 ^ 6 ≤ Real.log L)
    (hn : InRange n L)
    (hE_lo : cLog6 L ≤ Estar)
    (hE_hi : Estar ≤ L / 4)
    (hτ_cond : 80 * tauB 1 L + 120 ≤ Estar)
    (hE_cond : 16 * (Real.log L ^ 3 + T2Row3 L + TstarRow3 L + 2) * Real.logb 2 (4 * L) +
      8 * Delta 1 L + 96 * Real.logb 2 (4 * L) ≤ (Estar : ℝ))
    (hmid : (Tp n L (cL2 L) (c2L3 L) : ℝ) ≤ Real.log L ^ 3)
    (hheavy_tot : T2Row3 L ≤ (Tp n L (c2L3 L) ((L : ℝ) - Estar) : ℝ)) :
    NearHalf n L (2 ^ 17 * Real.sqrt 11) 4 := by
  have hLpos := L_pos_of_log_ge hlogL
  have hL48 : 2 ^ 48 ≤ L := L_ge_2pow48 hlogL
  set x := Real.log L with hxdef
  have hx : (230 * 10 ^ 6 : ℝ) ≤ x := hlogL
  have hx1 : 1 ≤ x := by linarith
  have hbigL := exp_ge_x20 hlogL
  have hc6_ge : x ^ 6 ≤ (Estar : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hE_lo)
  have hE_pos : 1 ≤ Estar := by
    have : (1 : ℝ) ≤ (Estar : ℝ) := le_trans (one_le_pow₀ hx1 (n := 6)) hc6_ge
    exact_mod_cast this
  set c23 := c2L3 L with hc23def
  have hc23_lt : (c23 : ℝ) < 2 * (L : ℝ) / 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hfit : c23 + Estar ≤ L := by
    have hE_r : (Estar : ℝ) ≤ (L : ℝ) / 4 := by
      have : Estar * 4 ≤ L := by omega
      have : (Estar : ℝ) * 4 ≤ (L : ℝ) := by exact_mod_cast this
      linarith
    have hL100 : (100 : ℝ) ≤ (L : ℝ) := by nlinarith [one_le_pow₀ hx1 (n := 20)]
    have : (c23 : ℝ) + (Estar : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  set r := ⌊x⌋₊ with hrdef
  set K := ⌊x / Real.log x⌋₊ with hKdef
  have hlogx_gt : (10 : ℝ) < Real.log x := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have he := Real.exp_one_lt_d9
    have h1 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h1]
    calc (Real.exp 1) ^ 10 ≤ (2.7182818286 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le he.le 10
      _ < x := by norm_num; linarith
  have hlogx_lt : Real.log x < x / 100 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < x / 1000 by linarith)
    have h2 : Real.log x = Real.log (x / 1000) + Real.log 1000 := by
      rw [← Real.log_mul (by linarith) (by norm_num)]; congr 1; ring
    have h3 : Real.log (1000 : ℝ) < 10 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h4 : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2e 10
          _ = Real.exp 10 := by rw [← Real.exp_natCast_mul]; norm_num
      linarith [show (1000 : ℝ) < (2 : ℝ) ^ 10 by norm_num]
    linarith
  have hK_pos : 0 < K := by
    apply Nat.floor_pos.2
    rw [one_le_div (by linarith)]; linarith
  have hr_ge2 : 2 ≤ r := by
    apply Nat.le_floor; norm_num; linarith
  have hr_le : (r : ℝ) ≤ x := Nat.floor_le (by linarith)
  set b : ℕ → ℕ := fun i => max c23 (L - Estar * r ^ (K - i)) with hbdef
  have hcov : L ≤ Estar * r ^ K := ladder_covers hlogL hE_lo
  have hb0 : b 0 = c23 := by
    simp only [hbdef, Nat.sub_zero]
    rw [Nat.sub_eq_zero_of_le hcov]; simp
  have hbK : b K = L - Estar := by
    simp only [hbdef, Nat.sub_self, pow_zero, mul_one]; exact max_eq_right (by omega)
  have hbm : ∀ i, b i ≤ b (i + 1) := by
    intro i; simp only [hbdef]
    apply max_le_max le_rfl
    apply Nat.sub_le_sub_left
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hsum := Tp_sum n L b hbm K
  set T1 := TstarRow3 L with hT1def
  have h4' : (K : ℝ) * T1 ≤ ∑ i ∈ range K, (Tp n L (b i) (b (i + 1)) : ℝ) := by
    have e1 : ((L : ℝ) - (Estar : ℝ)) = ((b K : ℕ) : ℝ) := by
      rw [hbK, Nat.cast_sub (by omega)]
    have e2 : ((c23 : ℕ) : ℝ) = ((b 0 : ℕ) : ℝ) := by rw [hb0]
    rw [e1, e2, hsum] at hheavy_tot
    push_cast at hheavy_tot
    exact hheavy_tot
  obtain ⟨i, hiK, hheavy, hlow⟩ := scan (fun i => (Tp n L (b i) (b (i + 1)) : ℝ)) T1 K hK_pos h4'
  have hT1pos : 0 < T1 := by unfold T1 TstarRow3; positivity
  have hlt : b i < b (i + 1) := by
    by_contra hc; push Not at hc
    have := Tp_eq_zero n L (a := (b i : ℝ)) (b := (b (i + 1) : ℝ)) (by exact_mod_cast hc)
    rw [this] at hheavy; simp at hheavy; linarith
  set e := Estar * r ^ (K - (i + 1)) with hedef
  have hσa0 : c23 ≤ b i := le_max_left _ _
  have hσb : b (i + 1) = L - e ∧ c23 < L - e := by
    have hb1 : b (i + 1) = max c23 (L - e) := rfl
    rcases max_cases c23 (L - e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hb1, h1] at hlt; omega
    · rw [hb1, h1]; exact ⟨rfl, h2⟩
  have hre : Estar * r ^ (K - i) = r * e := by
    rw [hedef, show K - i = K - (i + 1) + 1 by omega, pow_succ]; ring
  have hσa : L - r * e ≤ b i := by
    have : L - Estar * r ^ (K - i) ≤ b i := le_max_right _ _
    rwa [hre] at this
  have he1 : Estar ≤ e := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have hE : L - b (i + 1) = e := by
    rw [hσb.1]
    have hltL : e < L := by
      have : 0 < L - e := by omega
      omega
    omega
  have hdiff : b (i + 1) - b i ≤ (r - 1) * e := by
    have h3 : (r - 1) * e + e = r * e := by
      rw [Nat.sub_mul, one_mul]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left e (by omega))
    rw [hσb.1]
    have hstep : L - e - b i ≤ L - e - (L - r * e) := Nat.sub_le_sub_left hσa _
    refine hstep.trans ?_
    rw [← h3]
    omega
  -- Verify `2 * tauB 1 L + 2 ≤ rhoMax L (b (i + 1))`
  have hτ_e : 80 * tauB 1 L + 120 ≤ e := hτ_cond.trans he1
  have hρ : 2 * tauB 1 L + 2 ≤ rhoMax L (b (i + 1)) := by
    unfold rhoMax; rw [hE]; apply (Nat.le_div_iff_mul_le (by norm_num)).2; omega
  -- Bound `m0B L (b i) (b (i + 1)) ≤ 40 * x + 1`
  have heR : x ^ 6 ≤ (e : ℝ) := hc6_ge.trans (by exact_mod_cast he1)
  have hρpos : (0 : ℝ) < (rhoMax L (b (i + 1)) : ℝ) := by
    have : 1 ≤ rhoMax L (b (i + 1)) := by unfold rhoMax; rw [hE]; omega
    exact_mod_cast this
  have hρ_ge : ((e : ℝ) - 39) / 40 ≤ (rhoMax L (b (i + 1)) : ℝ) := by
    have h1 : e ≤ 40 * (e / 40) + 39 := by omega
    have h2 : (e : ℝ) ≤ 40 * ((e / 40 : ℕ) : ℝ) + 39 := by exact_mod_cast h1
    unfold rhoMax; rw [hE]; linarith
  have hm0_le : (m0B L (b i) (b (i + 1)) : ℝ) ≤ 40 * x + 1 := by
    have hratio : ((b (i + 1) : ℝ) - (b i : ℝ)) / (rhoMax L (b (i + 1)) : ℝ) ≤ 40 * x := by
      rw [div_le_iff₀ hρpos]
      have hdiffR : (b (i + 1) : ℝ) - (b i : ℝ) ≤ ((r : ℝ) - 1) * (e : ℝ) := by
        have h1 : ((b (i + 1) - b i : ℕ) : ℝ) ≤ (((r - 1) * e : ℕ) : ℝ) := by exact_mod_cast hdiff
        rw [Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)] at h1
        simpa using h1
      have h39 : 39 * x ≤ (e : ℝ) := by
        have : 39 ≤ x ^ 5 := by nlinarith [pow_le_pow_right₀ hx1 (show 1 ≤ 5 by norm_num)]
        nlinarith [show x * x ^ 5 = x ^ 6 by ring]
      nlinarith
    have hceil : (⌈((b (i + 1) : ℝ) - (b i : ℝ)) / (rhoMax L (b (i + 1)) : ℝ)⌉₊ : ℝ) ≤ 40 * x + 1 := by
      have hnn : 0 ≤ ((b (i + 1) : ℝ) - (b i : ℝ)) / (rhoMax L (b (i + 1)) : ℝ) := by
        apply div_nonneg _ hρpos.le
        have hle : (b i : ℝ) ≤ (b (i + 1) : ℝ) := by exact_mod_cast hlt.le
        linarith
      have h1 := Nat.ceil_lt_add_one hnn
      linarith
    unfold m0B
    push_cast
    exact max_le (by linarith) hceil
  -- Bound `M0B 1 L` and `tauB 1 L` and `⌈log_{10/3} L⌉₊` tightly to show `TneedB ≤ TstarRow3 L`
  have hCT := CT_one_lt
  have hCT0 := CT_one_nonneg
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hY_ln2 : Yb 1 L * Real.log 2 < (3 * 110254 * 10 ^ 9 + 1) * x ^ 2 := by
    have h1 : Yb 1 L * Real.log 2 = 3 * CT 1 * x ^ 2 + 2 * x + 8 * x + 2 * Real.log 2 := by
      unfold Yb Delta CV Real.logb
      have hl2pos : 0 < Real.log 2 := by linarith
      field_simp; ring
    rw [h1]
    nlinarith
  have hM0_le : (M0B 1 L : ℝ) ≤ 177577 * 10 ^ 18 * x ^ 2 := by
    unfold M0B c1
    have hYb0 : 0 ≤ Yb 1 L := by
      unfold Yb Delta CV Real.logb
      have hl2pos : 0 < Real.log 2 := by linarith
      positivity
    have h29 : Yb 1 L * Real.log 2 / (1 / (2 : ℝ) ^ 29) = Yb 1 L * Real.log 2 * (2 : ℝ) ^ 29 := by ring
    have hceil : (⌈Yb 1 L * Real.log 2 / (1 / (2 : ℝ) ^ 29)⌉₊ : ℝ) < Yb 1 L * Real.log 2 * (2 : ℝ) ^ 29 + 1 := by
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ Yb 1 L * Real.log 2 / (1 / (2 : ℝ) ^ 29) by positivity)
      linarith
    have h1 : Yb 1 L * Real.log 2 * (2 : ℝ) ^ 29 < (3 * 110254 * 10 ^ 9 + 1) * x ^ 2 * (2 : ℝ) ^ 29 :=
      mul_lt_mul_of_pos_right hY_ln2 (by positivity)
    have h2 : (3 * 110254 * 10 ^ 9 + 1) * (2 : ℝ) ^ 29 < 1775769 * 10 ^ 17 := by norm_num
    have h3 : (3 * 110254 * 10 ^ 9 + 1) * x ^ 2 * (2 : ℝ) ^ 29 < 1775769 * 10 ^ 17 * x ^ 2 := by
      have hx2 : 0 < x ^ 2 := by positivity
      nlinarith
    push_cast
    have hx2_ge : (1 : ℝ) ≤ x ^ 2 := one_le_pow₀ hx1 (n := 2)
    linarith
  have htau_le : (tauB 1 L : ℝ) ≤ 10 ^ 16 * x ^ 2 := by
    unfold tauB c2
    have hYb0 : 0 ≤ Yb 1 L := by
      unfold Yb Delta CV Real.logb
      have hl2pos : 0 < Real.log 2 := by linarith
      positivity
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ Yb 1 L / (1 / 8) by positivity)
    have hYb_lt : Yb 1 L < (3 * 110254 * 10 ^ 9 + 1) * x ^ 2 / Real.log 2 := by
      rw [lt_div_iff₀ (by linarith)]; exact hY_ln2
    have hYb_lt2 : Yb 1 L < 10 ^ 15 * x ^ 2 := by
      have h1 : (3 * 110254 * 10 ^ 9 + 1) / Real.log 2 < 10 ^ 15 := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      nlinarith
    have hdiv8 : Yb 1 L / (1 / 8 : ℝ) = 8 * Yb 1 L := by ring
    rw [hdiv8] at hceil ⊢
    nlinarith
  have hk_le : (⌈Real.logb (10 / 3) L⌉₊ : ℝ) ≤ x / 1.2039 + 1 := by
    have hl3 := log_ten_thirds_gt
    have harg : 0 ≤ Real.logb (10 / 3) L := by
      unfold Real.logb; exact div_nonneg (by linarith) (by linarith)
    have hceil := Nat.ceil_lt_add_one harg
    have hdiv : Real.logb (10 / 3) L ≤ x / 1.2039 := by
      unfold Real.logb; exact div_le_div_of_nonneg_left (by linarith) (by norm_num) hl3.le
    linarith
  have hTneed_le_T1 : (TneedB 1 L (b i) (b (i + 1)) : ℝ) ≤ T1 := by
    unfold TneedB
    push_cast
    have hfac1 : (m0B L (b i) (b (i + 1)) : ℝ) + 14 * (⌈Real.logb (10 / 3) L⌉₊ : ℝ) ≤ 51.63 * x := by
      have h14a : 14 * (x / 1.2039 + 1) = (14 / 1.2039) * x + 14 := by ring
      have h14b : (14 / 1.2039 : ℝ) ≤ 11.629 := by norm_num
      have : 14 * (x / 1.2039 + 1) ≤ 11.629 * x + 14 := by rw [h14a]; nlinarith
      linarith
    have hprod : ((m0B L (b i) (b (i + 1)) : ℝ) + 14 * (⌈Real.logb (10 / 3) L⌉₊ : ℝ)) *
        (M0B 1 L : ℝ) ≤ (51.63 * x) * (177577 * 10 ^ 18 * x ^ 2) :=
      mul_le_mul hfac1 hM0_le (by positivity) (by positivity)
    have hnum : (51.63 * x) * (177577 * 10 ^ 18 * x ^ 2) = 916830051 * 10 ^ 16 * x ^ 3 := by ring
    unfold T1 TstarRow3
    nlinarith
  have hTneed : (TneedB 1 L (b i) (b (i + 1)) : ℝ) ≤ (Tp n L (b i) (b (i + 1)) : ℝ) :=
    hTneed_le_T1.trans hheavy
  -- Bound `Tp n L (cL2 L) (b i) ≤ x ^ 3 + T2Row3 L`
  have hcl : ((cL2 L : ℕ) : ℝ) ≤ ((c23 : ℕ) : ℝ) := by
    have hnat : cL2 L ≤ c23 := by
      unfold cL2 c23 c2L3
      exact Nat.ceil_mono (by linarith)
    exact_mod_cast hnat
  have hlowsum : (Tp n L c23 (b i) : ℝ) ≤ (i : ℝ) * T1 := by
    have := Tp_sum n L b hbm i
    rw [hb0] at this; rw [this]; push_cast; exact hlow
  have hbelow : (Tp n L (cL2 L) (b i) : ℝ) ≤ x ^ 3 + T2Row3 L := by
    rw [Tp_add n L hcl (by exact_mod_cast hσa0)]
    push_cast
    have hi : (i : ℝ) ≤ (K : ℝ) := by exact_mod_cast hiK.le
    have h1 : (i : ℝ) * T1 ≤ (K : ℝ) * T1 := mul_le_mul_of_nonneg_right hi hT1pos.le
    have h2 : (K : ℝ) * T1 = T2Row3 L := rfl
    linarith
  -- Verify the `E` condition for `thmBsup_at_2pow48_uncond`
  have hEc : 16 * ((Tp n L (cL2 L) (b i) : ℝ) + TneedB 1 L (b i) (b (i + 1)) + 2) *
        Real.logb 2 (4 * L) + 8 * Delta 1 L + 8 * (CV + 4) * Real.logb 2 (4 * L)
        ≤ ((L - b (i + 1) : ℕ) : ℝ) := by
    rw [hE]
    unfold CV
    have hlb_nn : 0 ≤ Real.logb 2 (4 * L) := by
      unfold Real.logb
      have h1L : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    have h1 : 16 * ((Tp n L (cL2 L) (b i) : ℝ) + TneedB 1 L (b i) (b (i + 1)) + 2) *
        Real.logb 2 (4 * L) ≤
        16 * (x ^ 3 + T2Row3 L + TstarRow3 L + 2) * Real.logb 2 (4 * L) := by
      apply mul_le_mul_of_nonneg_right _ hlb_nn
      linarith
    have h2 : (Estar : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
    linarith
  have hτ' : 80 * tauB 1 L + 120 ≤ L - b (i + 1) := by rw [hE]; exact hτ_e
  exact nearHalf_of_bound (thmBsup_at_2pow48_uncond L hL48 n hn (b i) (b (i + 1))
    hσa0 hlt hρ hTneed hτ' hEc)

/-! ## Part 3: Paper D8 §8.5 `prop:b3v2-row3` and §8.2 `prop:f26v2-row3` as printed -/

private lemma tauB_delta_bounds {L : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L) :
    (tauB 1 L : ℝ) ≤ 41 * 10 ^ 14 * Real.log L ^ 2 ∧
    Delta 1 L ≤ 5 * 10 ^ 14 * Real.log L ^ 2 ∧
    Real.logb 2 (4 * L) ≤ 1.45 * Real.log L := by
  have hLpos := L_pos_of_log_ge hlogL
  set x := Real.log L
  have hx : (230 * 10 ^ 6 : ℝ) ≤ x := hlogL
  have hCT := CT_one_lt
  have hCT0 := CT_one_nonneg
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hD : Delta 1 L ≤ 5 * 10 ^ 14 * x ^ 2 := by
    unfold Delta
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlb : Real.logb 2 (4 * L) ≤ 1.45 * x := by
    unfold Real.logb
    rw [div_le_iff₀ (by linarith), Real.log_mul (by norm_num) hLpos.ne',
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; nlinarith
  have htau : (tauB 1 L : ℝ) ≤ 41 * 10 ^ 14 * x ^ 2 := by
    unfold tauB c2
    have hYb0 : 0 ≤ Yb 1 L := by
      unfold Yb Delta CV Real.logb
      have hl2pos : 0 < Real.log 2 := by linarith
      positivity
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ Yb 1 L / (1 / 8) by positivity)
    have hYb : Yb 1 L ≤ 5 * 10 ^ 14 * x ^ 2 + 12 * x + 2 := by
      unfold Yb CV
      have hlL : Real.logb 2 L ≤ 1.45 * x := by
        unfold Real.logb; rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hdiv8 : Yb 1 L / (1 / 8 : ℝ) = 8 * Yb 1 L := by ring
    rw [hdiv8] at hceil ⊢
    nlinarith
  exact ⟨htau, hD, hlb⟩

/-- **Paper: D8 §8.5, Proposition `prop:b3v2-row3` (as printed, explicit threshold `ln L ≥ 2.30 × 10⁸`)**:
For every `L` with `ln L ≥ 2.30 × 10⁸`, with `E_*^{var} = ⌈(ln L)^8⌉`,
`T*(L) = 9.17 × 10²⁴ (ln L)³`, and `T₂(L) = ⌊ln L / ln ln L⌋ · T*(L)`:
1. `T₂(L) ≤ 4.77 × 10²³ (ln L)⁴` (and `T₂(L) ≤ 2.76 × 10²³ (ln L)⁴` when `ln L ≥ 2.85 × 10¹⁴`);
2. For every `n ∈ [2^{L-1}, 2^L)` satisfying `Row3Var T2Row3 n L` (i.e.
   `T(n; [⌈L/2⌉, ⌈2L/3⌉)) ≤ (ln L)³` and `T(n; [⌈2L/3⌉, L - E_*^{var})) ≥ T₂(L)`),
   `sup_{|β| ≤ 2^17 √11 √(ln L / L)} |S_n(1/2 + β)| ≤ 4 n L^{-2}`. -/
theorem prop_b3v2_row3_explicit {L : ℕ} (hlogL : 230 * 10 ^ 6 ≤ Real.log L) :
    T2Row3 L ≤ 477 * 10 ^ 21 * Real.log L ^ 4 ∧
    (285 * 10 ^ 12 ≤ Real.log L → T2Row3 L ≤ 276 * 10 ^ 21 * Real.log L ^ 4) ∧
    ∀ n : ℕ, InRange n L → Row3Var T2Row3 n L →
      NearHalf n L (2 ^ 17 * Real.sqrt 11) 4 := by
  have hB := prop_b3v2_row3_bounds hlogL (TstarRow3 L) (by unfold TstarRow3; positivity) le_rfl
  obtain ⟨hT2_le, hT2_285, -, -, -, -⟩ := hB
  refine ⟨hT2_le, hT2_285, fun n hn hrow => ?_⟩
  set x := Real.log L
  have hx : (230 * 10 ^ 6 : ℝ) ≤ x := hlogL
  have hx1 : 1 ≤ x := by linarith
  have hbigL := exp_ge_x20 hlogL
  obtain ⟨htau, hD, hlb⟩ := tauB_delta_bounds hlogL
  have hE_lo : cLog6 L ≤ cLog8 L := Nat.ceil_mono (pow_le_pow_right₀ hx1 (by norm_num))
  have hE_hi : cLog8 L ≤ L / 4 := by
    have hc8 : (cLog8 L : ℝ) < x ^ 8 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hx8 : x ^ 8 ≤ x ^ 20 := pow_le_pow_right₀ hx1 (by norm_num)
    have h4 : (cLog8 L : ℝ) * 4 ≤ (L : ℝ) := by nlinarith [one_le_pow₀ hx1 (n := 20)]
    have h4n : cLog8 L * 4 ≤ L := by exact_mod_cast h4
    omega
  have hc8_ge : x ^ 8 ≤ (cLog8 L : ℝ) := Nat.le_ceil _
  have hτ_cond : 80 * tauB 1 L + 120 ≤ cLog8 L := by
    have h1 : 80 * (tauB 1 L : ℝ) + 120 ≤ x ^ 8 := by
      have hx6 : (230 * 10 ^ 6 : ℝ) ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ (by norm_num) hx 6
      have hxx : x ^ 8 = x ^ 2 * x ^ 6 := by ring
      nlinarith
    have h2 : ((80 * tauB 1 L + 120 : ℕ) : ℝ) ≤ (cLog8 L : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have hE_cond : 16 * (x ^ 3 + T2Row3 L + TstarRow3 L + 2) * Real.logb 2 (4 * L) +
      8 * Delta 1 L + 96 * Real.logb 2 (4 * L) ≤ (cLog8 L : ℝ) := by
    have hsum_le : x ^ 3 + T2Row3 L + TstarRow3 L + 2 ≤ 478 * 10 ^ 21 * x ^ 4 := by
      have hT2' : T2Row3 L ≤ 477 * 10 ^ 21 * x ^ 4 := hT2_le
      have hTs : TstarRow3 L ≤ 10 ^ 20 * x ^ 4 := by
        unfold TstarRow3
        have hx4 : x ^ 4 = x ^ 3 * x := by ring
        have hx3pos : 0 ≤ x ^ 3 := by positivity
        nlinarith
      have : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
      nlinarith [one_le_pow₀ hx1 (n := 4)]
    have hmul : 16 * (x ^ 3 + T2Row3 L + TstarRow3 L + 2) * Real.logb 2 (4 * L) ≤
        16 * (478 * 10 ^ 21 * x ^ 4) * (1.45 * x) :=
      mul_le_mul (by linarith) hlb (by
        unfold Real.logb; exact div_nonneg (Real.log_nonneg (by have h1x20 : (1 : ℝ) ≤ x ^ 20 := one_le_pow₀ hx1 (n := 20); linarith))
          (Real.log_pos (by norm_num)).le) (by positivity)
    have hprod : 16 * (478 * 10 ^ 21 * x ^ 4) * (1.45 * x) = 110896 * 10 ^ 20 * x ^ 5 := by ring
    have hx3 : (230 * 10 ^ 6 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
    have hx8 : x ^ 8 = x ^ 5 * x ^ 3 := by ring
    have hx25 : x ^ 2 ≤ x ^ 5 := pow_le_pow_right₀ hx1 (by norm_num)
    have hx15 : x ≤ x ^ 5 := by
      simpa using pow_le_pow_right₀ hx1 (show 1 ≤ 5 by norm_num)
    nlinarith
  have hheavy : T2Row3 L ≤ (Tp n L (c2L3 L) ((L : ℝ) - cLog8 L) : ℝ) := by
    have hsub : Tj n L (c2L3 L) ((L : ℝ) - cLog8 L) ≤ Tp n L (c2L3 L) ((L : ℝ) - cLog8 L) :=
      Tj_le_Tp (by have : (0 : ℝ) ≤ cLog8 L := Nat.cast_nonneg _; linarith)
    exact hrow.2.trans (by exact_mod_cast hsub)
  exact row3_ladder_explicit hlogL hn hE_lo hE_hi hτ_cond hE_cond hrow.1 hheavy

/-- **Paper: D8 §8.2, Proposition `prop:f26v2-row3` (as printed, explicit threshold `ln L ≥ 4.00 × 10²⁴`)**:
For every `L` with `ln L ≥ 4.00 × 10²⁴`, with `E_* = ⌈(ln L)^6⌉`,
`T*(L) = 9.17 × 10²⁴ (ln L)³`, and `T₂(L) = ⌊ln L / ln ln L⌋ · T*(L)`:
1. `T₂(L) ≤ 1.65 × 10²³ (ln L)⁴`;
2. For every `n ∈ [2^{L-1}, 2^L)` with `T(n; [⌈L/2⌉, ⌈2L/3⌉)) ≤ (ln L)³` and
   `T(n; [⌈2L/3⌉, L - E_*)) ≥ T₂(L)`,
   `sup_{|β| ≤ 2^17 √11 √(ln L / L)} |S_n(1/2 + β)| ≤ 4 n L^{-2}`. -/
theorem prop_f26v2_row3_explicit {L : ℕ} (hlogL : 4 * 10 ^ 24 ≤ Real.log L) :
    T2Row3 L ≤ 165 * 10 ^ 21 * Real.log L ^ 4 ∧
    ∀ n : ℕ, InRange n L →
      (Tp n L (cL2 L) (c2L3 L) : ℝ) ≤ Real.log L ^ 3 →
      T2Row3 L ≤ (Tp n L (c2L3 L) ((L : ℝ) - cLog6 L) : ℝ) →
      NearHalf n L (2 ^ 17 * Real.sqrt 11) 4 := by
  have hlogL0 : 230 * 10 ^ 6 ≤ Real.log L := by linarith
  set x := Real.log L
  have hx : (4 * 10 ^ 24 : ℝ) ≤ x := hlogL
  have hx1 : 1 ≤ x := by linarith
  -- Show `56 ≤ Real.log x` (since `exp 56 < 2.1 × 10²⁴ < 4 × 10²⁴ ≤ x`)
  have hlogx56 : (56 : ℝ) ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he := Real.exp_one_lt_d9
    have h1 : Real.exp 56 = (Real.exp 1) ^ 56 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h1]
    calc (Real.exp 1) ^ 56 ≤ (2.7182818286 : ℝ) ^ 56 := pow_le_pow_left₀ (Real.exp_pos _).le he.le 56
      _ ≤ 4 * 10 ^ 24 := by norm_num
      _ ≤ x := hx
  have hT2_le : T2Row3 L ≤ 165 * 10 ^ 21 * x ^ 4 := by
    unfold T2Row3 TstarRow3
    have hfl : (⌊x / Real.log x⌋₊ : ℝ) ≤ x / Real.log x := Nat.floor_le (by positivity)
    have hdiv : x / Real.log x ≤ x / 56 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hlogx56
    have h1 : (⌊x / Real.log x⌋₊ : ℝ) * (917 * 10 ^ 22 * x ^ 3) ≤
        (x / 56) * (917 * 10 ^ 22 * x ^ 3) :=
      mul_le_mul_of_nonneg_right (hfl.trans hdiv) (by positivity)
    have h2 : (x / 56) * (917 * 10 ^ 22 * x ^ 3) = (917 / 56) * 10 ^ 22 * x ^ 4 := by ring
    have h3 : (917 / 56 : ℝ) * 10 ^ 22 ≤ 165 * 10 ^ 21 := by norm_num
    nlinarith [pow_nonneg (show 0 ≤ x by linarith) 4]
  refine ⟨hT2_le, fun n hn hmid hheavy => ?_⟩
  have hbigL := exp_ge_x20 hlogL0
  obtain ⟨htau, hD, hlb⟩ := tauB_delta_bounds hlogL0
  have hE_hi : cLog6 L ≤ L / 4 := by
    have hc6 : (cLog6 L : ℝ) < x ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hx6 : x ^ 6 ≤ x ^ 20 := pow_le_pow_right₀ hx1 (by norm_num)
    have h4 : (cLog6 L : ℝ) * 4 ≤ (L : ℝ) := by nlinarith [one_le_pow₀ hx1 (n := 20)]
    have h4n : cLog6 L * 4 ≤ L := by exact_mod_cast h4
    omega
  have hc6_ge : x ^ 6 ≤ (cLog6 L : ℝ) := Nat.le_ceil _
  have hτ_cond : 80 * tauB 1 L + 120 ≤ cLog6 L := by
    have h1 : 80 * (tauB 1 L : ℝ) + 120 ≤ x ^ 6 := by
      have hx4 : (4 * 10 ^ 24 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
      have hxx : x ^ 6 = x ^ 2 * x ^ 4 := by ring
      nlinarith
    have h2 : ((80 * tauB 1 L + 120 : ℕ) : ℝ) ≤ (cLog6 L : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have hE_cond : 16 * (x ^ 3 + T2Row3 L + TstarRow3 L + 2) * Real.logb 2 (4 * L) +
      8 * Delta 1 L + 96 * Real.logb 2 (4 * L) ≤ (cLog6 L : ℝ) := by
    have hsum_le : x ^ 3 + T2Row3 L + TstarRow3 L + 2 ≤ 166 * 10 ^ 21 * x ^ 4 := by
      have hT2' : T2Row3 L ≤ 165 * 10 ^ 21 * x ^ 4 := hT2_le
      have hTs : TstarRow3 L ≤ 10 ^ 20 * x ^ 4 := by
        unfold TstarRow3
        have hx4 : x ^ 4 = x ^ 3 * x := by ring
        have hx3pos : 0 ≤ x ^ 3 := by positivity
        nlinarith
      have : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
      nlinarith [one_le_pow₀ hx1 (n := 4)]
    have hmul : 16 * (x ^ 3 + T2Row3 L + TstarRow3 L + 2) * Real.logb 2 (4 * L) ≤
        16 * (166 * 10 ^ 21 * x ^ 4) * (1.45 * x) :=
      mul_le_mul (by linarith) hlb (by
        unfold Real.logb; exact div_nonneg (Real.log_nonneg (by have h1x20 : (1 : ℝ) ≤ x ^ 20 := one_le_pow₀ hx1 (n := 20); linarith))
          (Real.log_pos (by norm_num)).le) (by positivity)
    have hprod : 16 * (166 * 10 ^ 21 * x ^ 4) * (1.45 * x) = 38512 * 10 ^ 20 * x ^ 5 := by ring
    have hx6 : x ^ 6 = x ^ 5 * x := by ring
    have hx25 : x ^ 2 ≤ x ^ 5 := pow_le_pow_right₀ hx1 (by norm_num)
    have hx15 : x ≤ x ^ 5 := by
      simpa using pow_le_pow_right₀ hx1 (show 1 ≤ 5 by norm_num)
    nlinarith
  exact row3_ladder_explicit hlogL0 hn le_rfl hE_hi hτ_cond hE_cond hmid hheavy

#print axioms rbwith_at_2pow48
#print axioms thmBsup_at_2pow48_uncond
#print axioms row3_ladder_explicit
#print axioms prop_b3v2_row3_explicit
#print axioms prop_f26v2_row3_explicit

end DigitSums.D8Sec8Row3
