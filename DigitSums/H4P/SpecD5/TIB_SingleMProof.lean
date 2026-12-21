import DigitSums.H4P.SpecD5.TIB_Core
import DigitSums.H4P.SpecD5.WinAC_Main

/-!
# H4P.SpecD5.TIB_SingleMProof — `SingleMNode` (App. L, l.1667–1684)

From `TIB_Core.single_core` (deterministic core) and `WinAC.short_typeI_holds`.
-/

open Finset MeasureTheory Filter

namespace H4P.SpecD5.TIB

open H4P.SpecHL H4P.SpecD5

/-- `0 < σ* ≤ 1/5` under `b ≥ 2`, `(b-1)γ ∉ ℤ`. -/
lemma sigmaStar_bounds (b : ℕ) (γ : ℝ) (hb : 2 ≤ b) (hNR : NonRes b γ) :
    0 < sigmaStar b γ ∧ sigmaStar b γ ≤ 1 / 5 := by
  set t := ((b : ℝ) - 1) * γ with ht
  have hd0 : 0 < distZ t := by
    unfold distZ
    rcases (abs_nonneg (t - round t)).lt_or_eq with h | h
    · exact h
    · exfalso
      have : t - round t = 0 := abs_eq_zero.1 h.symm
      exact hNR (round t) (by rw [← ht]; linarith)
  have hd1 : distZ t ≤ 1 / 2 := abs_sub_round t
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hden : 18 ≤ (b : ℝ) * ((b : ℝ) + 1) ^ 2 := by nlinarith
  have hdenpos : 0 < (b : ℝ) * ((b : ℝ) + 1) ^ 2 := by linarith
  set u := 8 * distZ t ^ 2 / ((b : ℝ) * ((b : ℝ) + 1) ^ 2) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 9 := by
    rw [hu, div_le_iff₀ hdenpos]
    nlinarith [sq_nonneg (distZ t)]
  have hρ : rhoStar b γ = 1 - u := rfl
  have hρ1 : 1 - u < 1 := by linarith
  have hρ0 : 0 < 1 - u := by linarith
  have hlogb : 0 < Real.log b := Real.log_pos (by linarith)
  unfold sigmaStar
  rw [hρ, Real.logb]
  have hone : 1 < 1 / (1 - u) := by rw [lt_div_iff₀ hρ0]; linarith
  constructor
  · exact div_pos (Real.log_pos hone) hlogb
  · rw [div_le_iff₀ hlogb]
    have h1 : Real.log (1 / (1 - u)) ≤ 1 / (1 - u) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : 1 / (1 - u) ≤ 9 / 8 := by
      rw [div_le_div_iff₀ hρ0 (by norm_num)]; linarith
    have h3 : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) hb2
    have h4 := Real.log_two_gt_d9
    nlinarith

/-- `ShortHyp` is monotone in the constant (for `X₀ ≥ 2`, the bracket is nonnegative). -/
lemma ShortHyp_mono {b : ℕ} {γ : ℝ} {X₀ C C' : ℝ} (hX₀ : 2 ≤ X₀) (h : ShortHyp b γ X₀ C)
    (hC : C ≤ C') : ShortHyp b γ X₀ C' := by
  intro X hX A B C'' hQ H hH1 hHX θ lo hi hlo hcard
  refine (h X hX A B C'' hQ H hH1 hHX θ lo hi hlo hcard).trans ?_
  have hX2 : 0 ≤ X := by linarith
  have h1 : 0 ≤ X ^ (-cStar b γ) := Real.rpow_nonneg hX2 _
  have h2 : 0 ≤ (min H (X ^ delta1Star b γ))⁻¹ := by
    apply inv_nonneg.2
    exact le_min (by linarith) (Real.rpow_nonneg hX2 _)
  exact mul_le_mul_of_nonneg_right hC (by linarith)

lemma floor_ge_half (y : ℝ) (hy : 1 ≤ y) : y / 2 ≤ (⌊y⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast Nat.floor_pos.2 hy
  have h2 := Nat.lt_floor_add_one y
  linarith

/-- Eventual size conditions on `X`, independent of `m`. -/
lemma eventually_conditions (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 200) (L a₂ : ℝ) :
    ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
      2 ≤ X ∧ L ≤ X ^ (1 - 9 / 20 * δ) / 2 ∧ 16 * a₂ ≤ X ^ (δ * (1 / 10 - 9 / 20 * δ)) := by
  have e1 : ∀ᶠ X : ℝ in atTop, 2 ≤ X := eventually_ge_atTop 2
  have e2 : ∀ᶠ X : ℝ in atTop, L ≤ X ^ (1 - 9 / 20 * δ) / 2 := by
    have : Tendsto (fun X : ℝ => X ^ (1 - 9 / 20 * δ) / 2) atTop atTop :=
      (tendsto_rpow_atTop (by linarith)).atTop_div_const (by norm_num)
    exact this.eventually_ge_atTop L
  have e3 : ∀ᶠ X : ℝ in atTop, 16 * a₂ ≤ X ^ (δ * (1 / 10 - 9 / 20 * δ)) := by
    have : Tendsto (fun X : ℝ => X ^ (δ * (1 / 10 - 9 / 20 * δ))) atTop atTop :=
      tendsto_rpow_atTop (by nlinarith)
    exact this.eventually_ge_atTop _
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.1 (e1.and (e2.and e3))
  exact ⟨X₁, fun X hX => by
    obtain ⟨h1, h2, h3⟩ := hX₁ X hX
    exact ⟨h1, h2, h3⟩⟩

set_option maxHeartbeats 1600000 in
lemma single_pointwise (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (hb : 2 ≤ b) (hNR : NonRes b γ)
    (ha : 1 ≤ a₂) (X₀ C₀ : ℝ) (hC₀ : 0 ≤ C₀) (hsh : ShortHyp b γ X₀ C₀)
    (X : ℝ) (hX2 : 2 ≤ X) (β : ℝ) (hβ : 0 < β) (m : ℕ) (hm : 1 ≤ m) (θ : ℝ)
    (hLX : X₀ ≤ X ^ (1 - 9 / 20 * delta1Star b γ) / 2)
    (hLa : |(a₁ : ℝ)| + |(a₀ : ℝ)| + 1 ≤ X ^ (1 - 9 / 20 * delta1Star b γ) / 2)
    (hL16 : 16 ≤ X ^ (1 - 9 / 20 * delta1Star b γ) / 2)
    (h3 : 16 * (a₂ : ℝ) ≤ X ^ (delta1Star b γ * (1 / 10 - 9 / 20 * delta1Star b γ)))
    (hmX : (m : ℝ) < 2 * X ^ (9 / 20 * delta1Star b γ)) (hmV : (m : ℝ) < X ^ β / 3) :
    singleLHS b γ a₂ a₁ a₀ X (X ^ β) m θ ≤
      960 * (C₀ + 1) * ((X / (m : ℝ) ^ 2) * (X ^ (-(sigmaStar b γ / 41)) + m / X ^ β)) := by
  obtain ⟨hσ0, hσ1⟩ := sigmaStar_bounds b γ hb hNR
  have hδdef : delta1Star b γ = sigmaStar b γ / 40 := rfl
  have hcdef : cStar b γ = sigmaStar b γ / 25 := rfl
  generalize hσ : sigmaStar b γ = σ at *
  generalize hδ : delta1Star b γ = δ at *
  generalize hc : cStar b γ = c at *
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 / 200 := by rw [hδdef]; linarith
  have hXp : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set a := 9 / 20 * δ with ha_def
  set s := σ / 41 with hs
  have hs0 : 0 < s := by positivity
  have hsδ : s = 40 * δ / 41 := by rw [hs, hδdef]; ring
  set Y := X / (m : ℝ) with hYdef
  set V := X ^ β with hVdef
  have hV0 : 0 < V := Real.rpow_pos_of_pos hXp _
  -- lower bound for Y
  have hXa : 0 < X ^ a := Real.rpow_pos_of_pos hXp _
  have hXa1 : 1 ≤ X ^ a := Real.one_le_rpow hX1 (by positivity)
  have hX1a : X ^ (1 - a) = X / X ^ a := by
    rw [Real.rpow_sub hXp, Real.rpow_one]
  have hYlow : X ^ (1 - a) / 2 ≤ Y := by
    rw [hX1a, hYdef]
    rw [div_div, div_le_div_iff₀ (by positivity) hm0]
    nlinarith
  have hY1 : X₀ ≤ Y := hLX.trans hYlow
  have hYa : |(a₁ : ℝ)| + |(a₀ : ℝ)| + 1 ≤ Y := hLa.trans hYlow
  have hY16 : 16 ≤ Y := hL16.trans hYlow
  have hY0 : 0 < Y := by linarith
  have hYX : Y ≤ X := div_le_self hXp.le hm1
  -- Y^δ
  have hYδ1 : 1 ≤ Y ^ δ := Real.one_le_rpow (by linarith) hδ0.le
  have hYδX : Y ^ δ ≤ X ^ δ := Real.rpow_le_rpow hY0.le hYX hδ0.le
  have hexp : (1 - a) * δ = 9 * δ / 10 + δ * (1 / 10 - 9 / 20 * δ) := by rw [ha_def]; ring
  have hZ_low : X ^ ((1 - a) * δ) / 2 ≤ Y ^ δ := by
    have h1 : (X ^ (1 - a) / 2) ^ δ ≤ Y ^ δ := Real.rpow_le_rpow (by positivity) hYlow hδ0.le
    rw [Real.div_rpow (Real.rpow_nonneg hXp.le _) (by norm_num), ← Real.rpow_mul hXp.le] at h1
    have h2 : (2 : ℝ) ^ δ ≤ 2 := by
      calc (2 : ℝ) ^ δ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have h3' : 0 < X ^ ((1 - a) * δ) := Real.rpow_pos_of_pos hXp _
    refine le_trans ?_ h1
    exact div_le_div_of_nonneg_left h3'.le (by positivity) h2
  have hZ_s : X ^ s ≤ X ^ ((1 - a) * δ) := by
    apply Real.rpow_le_rpow_of_exponent_le hX1
    rw [hsδ, ha_def]; nlinarith
  have hYs : X ^ s / 2 ≤ Y ^ δ := le_trans (by linarith) hZ_low
  -- QuadHyp
  have har : (1 : ℝ) ≤ a₂ := by exact_mod_cast ha
  have hM1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hmm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hQ : QuadHyp δ Y (a₂ * (m : ℤ) ^ 2) (a₁ * m) a₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : (1 : ℤ) ≤ m := by exact_mod_cast hm
      nlinarith [pow_pos (by linarith : (0 : ℤ) < m) 2]
    · push_cast
      have hmsq : (m : ℝ) ^ 2 ≤ 4 * X ^ (9 * δ / 10) := by
        have h1 : (m : ℝ) ^ 2 ≤ (2 * X ^ a) ^ 2 := by
          apply pow_le_pow_left₀ hm0.le hmX.le
        have h2 : (X ^ a) ^ 2 = X ^ (9 * δ / 10) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le]; congr 1; rw [ha_def]; push_cast; ring
        calc (m : ℝ) ^ 2 ≤ (2 * X ^ a) ^ 2 := h1
          _ = 4 * (X ^ a) ^ 2 := by ring
          _ = 4 * X ^ (9 * δ / 10) := by rw [h2]
      have h3 : 16 * (a₂ : ℝ) ≤ X ^ (δ * (1 / 10 - 9 / 20 * δ)) := h3
      have h4 : X ^ ((1 - a) * δ) = X ^ (9 * δ / 10) * X ^ (δ * (1 / 10 - 9 / 20 * δ)) := by
        rw [← Real.rpow_add hXp, hexp]
      have hpos : 0 < X ^ (9 * δ / 10) := Real.rpow_pos_of_pos hXp _
      have h5 : 2 * ((a₂ : ℝ) * (m : ℝ) ^ 2) ≤ X ^ ((1 - a) * δ) / 2 := by
        rw [h4]
        nlinarith [mul_le_mul_of_nonneg_left h3 hpos.le, mul_le_mul_of_nonneg_left hmsq
          (by linarith : (0 : ℝ) ≤ a₂)]
      linarith
    · push_cast
      have h1 : |(a₁ : ℝ)| ≤ Y := by linarith [abs_nonneg (a₀ : ℝ)]
      rw [abs_mul, abs_of_nonneg hm0.le]
      calc |(a₁ : ℝ)| * m ≤ Y * m := by gcongr
        _ ≤ Y * m ^ 2 := mul_le_mul_of_nonneg_left hmm hY0.le
        _ ≤ a₂ * m ^ 2 * Y := by nlinarith [mul_nonneg hY0.le (sq_nonneg (m : ℝ))]
    · intro t ht1 ht2
      push_cast
      have hA1 := neg_abs_le (a₁ : ℝ)
      have hA0 := neg_abs_le (a₀ : ℝ)
      have ht : |(a₁ : ℝ)| + |(a₀ : ℝ)| + 1 ≤ t := hYa.trans ht1
      have ht0 : 1 ≤ t := by linarith [abs_nonneg (a₁ : ℝ), abs_nonneg (a₀ : ℝ)]
      have e1 : (a₂ : ℝ) * (m : ℝ) ^ 2 * t ^ 2 ≥ (m : ℝ) ^ 2 * t ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg (m : ℝ)) (sq_nonneg t)]
      have e2 : (a₁ : ℝ) * m * t ≥ -(|(a₁ : ℝ)| * m ^ 2 * t) := by
        have : |(a₁ : ℝ)| * m ≤ |(a₁ : ℝ)| * m ^ 2 :=
          mul_le_mul_of_nonneg_left hmm (abs_nonneg _)
        nlinarith [mul_nonneg (abs_nonneg (a₁ : ℝ)) hm0.le, abs_nonneg (a₁ : ℝ),
          mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ t), neg_abs_le (a₁ : ℝ),
          mul_le_mul_of_nonneg_right (neg_abs_le (a₁ : ℝ)) (mul_nonneg hm0.le (by linarith : (0 : ℝ) ≤ t))]
      have e3 : (a₀ : ℝ) ≥ -(|(a₀ : ℝ)| * m ^ 2) := by
        nlinarith [abs_nonneg (a₀ : ℝ), mul_le_mul_of_nonneg_left hM1 (abs_nonneg (a₀ : ℝ))]
      have e4 : 0 < (m : ℝ) ^ 2 * (t ^ 2 - |(a₁ : ℝ)| * t - |(a₀ : ℝ)|) := by
        apply mul_pos (by linarith)
        nlinarith [abs_nonneg (a₀ : ℝ), abs_nonneg (a₁ : ℝ)]
      nlinarith [e1, e2, e3, e4]
  -- the integer H
  have hV3 : 1 ≤ V / (3 * m) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hHa : 1 ≤ ⌊V / (3 * m)⌋₊ := Nat.floor_pos.2 hV3
  have hHb : 1 ≤ ⌊Y ^ δ⌋₊ := Nat.floor_pos.2 hYδ1
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ, H = min ⌊V / (3 * m)⌋₊ ⌊Y ^ δ⌋₊ := ⟨_, rfl⟩
  have hH1 : 1 ≤ H := by rw [hHdef]; exact le_min hHa hHb
  have hHV : (H : ℝ) ≤ V / (3 * m) := by
    rw [hHdef]
    exact (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (by positivity))
  have hHδ : (H : ℝ) ≤ Y ^ δ := by
    rw [hHdef]
    exact (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  have hP1 : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hV' : 3 * (m : ℝ) * H ≤ V := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * m)).1 hHV
    linarith
  have hHX : (H : ℝ) ≤ Y := by
    refine hHδ.trans ?_
    calc Y ^ δ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = Y := Real.rpow_one Y
  have hcard : 2 + 2 * (H : ℝ) ≤ Y := by
    have h1 : Y ^ δ ≤ Y ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [← Real.sqrt_eq_rpow] at h1
    have h2 : 4 ≤ Real.sqrt Y := by
      rw [show (4 : ℝ) = Real.sqrt 16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hY16
    have h3 := Real.sq_sqrt hY0.le
    nlinarith [hHδ.trans h1]
  have hcore := single_core b γ a₂ a₁ a₀ X₀ C₀ hsh hC₀ X hX2 m H hm hH1 V θ hV'
    (by rw [hδ]; exact hQ) hY1 (by rw [hδ]; exact hHδ) hHX hcard
  rw [hc] at hcore
  -- the four estimates
  set T := X ^ (-s) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos hXp _
  have hTinv : T = (X ^ s)⁻¹ := Real.rpow_neg hXp.le s
  have hXs0 : 0 < X ^ s := Real.rpow_pos_of_pos hXp _
  have hYδinv : (Y ^ δ)⁻¹ ≤ 2 * T := by
    rw [hTinv]
    have := inv_anti₀ (by positivity : 0 < X ^ s / 2) hYs
    calc (Y ^ δ)⁻¹ ≤ (X ^ s / 2)⁻¹ := this
      _ = 2 * (X ^ s)⁻¹ := by rw [inv_div, div_eq_mul_inv]
  have R1 : Y ^ (-c) ≤ 2 * T := by
    have : Y ^ (-c) ≤ Y ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [hcdef, hδdef]; linarith)
    rw [Real.rpow_neg hY0.le δ] at this
    exact this.trans hYδinv
  have R2 : (H : ℝ)⁻¹ ≤ 6 * m / V + 4 * T := by
    rw [hHdef]
    rcases min_choice ⌊V / (3 * m)⌋₊ ⌊Y ^ δ⌋₊ with h | h
    · rw [h]
      have hh := floor_ge_half _ hV3
      have hpos : 0 < V / (3 * m) / 2 := by positivity
      have : (⌊V / (3 * m)⌋₊ : ℝ)⁻¹ ≤ (V / (3 * m) / 2)⁻¹ := inv_anti₀ hpos hh
      have e : (V / (3 * m) / 2)⁻¹ = 6 * m / V := by field_simp; ring
      rw [e] at this
      have : 0 ≤ 4 * T := by positivity
      linarith
    · rw [h]
      have hh := floor_ge_half _ hYδ1
      have hpos : 0 < Y ^ δ / 2 := by positivity
      have h1 : (⌊Y ^ δ⌋₊ : ℝ)⁻¹ ≤ (Y ^ δ / 2)⁻¹ := inv_anti₀ hpos hh
      have e : (Y ^ δ / 2)⁻¹ = 2 * (Y ^ δ)⁻¹ := by rw [inv_div, div_eq_mul_inv]
      rw [e] at h1
      have : 0 ≤ 6 * (m : ℝ) / V := by positivity
      linarith
  -- sizes of H and m
  have hmw : (m : ℝ) ≤ 2 * X ^ δ := by
    have : X ^ a ≤ X ^ δ := Real.rpow_le_rpow_of_exponent_le hX1 (by rw [ha_def]; linarith)
    linarith
  have hHw : (H : ℝ) ≤ X ^ δ := hHδ.trans hYδX
  have hHm : (H : ℝ) * m ≤ 2 * (X ^ δ) ^ 2 := by
    have hw0 : 0 ≤ X ^ δ := Real.rpow_nonneg hXp.le _
    nlinarith [mul_le_mul hHw hmw hm0.le hw0]
  have hw2 : (X ^ δ) ^ 2 = X ^ (2 * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXp.le]; congr 1; push_cast; ring
  have hXT : X * T = X ^ (1 - s) := by
    rw [hT, ← Real.rpow_one_add' hXp.le (by linarith)]; ring_nf
  have hX2T : X ^ 2 * T = X ^ (2 - s) := by
    rw [hT, show (2 : ℝ) = (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_add hXp]
    ring_nf
  have hq0 : 0 ≤ X / (m : ℝ) ^ 2 := by positivity
  have R3 : (H : ℝ) / m ≤ 2 * (X / (m : ℝ) ^ 2) * T := by
    have h1 : (H : ℝ) * m ≤ 2 * (X * T) := by
      rw [hXT]
      have : (X ^ δ) ^ 2 ≤ X ^ (1 - s) := by
        rw [hw2]; apply Real.rpow_le_rpow_of_exponent_le hX1; rw [hsδ]; linarith
      linarith
    calc (H : ℝ) / m = (H * m) / (m : ℝ) ^ 2 := by field_simp
      _ ≤ (2 * (X * T)) / (m : ℝ) ^ 2 := by gcongr
      _ = 2 * (X / (m : ℝ) ^ 2) * T := by ring
  have R4 : (H : ℝ) ^ 2 / X ≤ 4 * (X / (m : ℝ) ^ 2) * T := by
    have h1 : ((H : ℝ) * m) ^ 2 ≤ 4 * (X ^ 2 * T) := by
      rw [hX2T]
      have h4 : (X ^ δ) ^ 2 * (X ^ δ) ^ 2 ≤ X ^ (2 - s) := by
        rw [hw2, ← Real.rpow_add hXp]
        apply Real.rpow_le_rpow_of_exponent_le hX1; rw [hsδ]; linarith
      have h0 : 0 ≤ (H : ℝ) * m := by positivity
      have h5 := pow_le_pow_left₀ h0 hHm 2
      nlinarith [h4, h5]
    calc (H : ℝ) ^ 2 / X = ((H : ℝ) * m) ^ 2 / (X * (m : ℝ) ^ 2) := by field_simp
      _ ≤ (4 * (X ^ 2 * T)) / (X * (m : ℝ) ^ 2) := by gcongr
      _ = 4 * (X / (m : ℝ) ^ 2) * T := by field_simp
  -- assemble
  have hq : 0 ≤ X / (m : ℝ) ^ 2 := hq0
  have hmV0 : 0 ≤ (m : ℝ) / V := by positivity
  have hHinv : 0 ≤ (H : ℝ)⁻¹ := by positivity
  have hfin : (X / (m : ℝ) ^ 2) * (Y ^ (-c) + (H : ℝ)⁻¹) + H / m + (H : ℝ) ^ 2 / X ≤
      12 * ((X / (m : ℝ) ^ 2) * (T + m / V)) := by
    have e1 : (X / (m : ℝ) ^ 2) * (Y ^ (-c) + (H : ℝ)⁻¹) ≤
        (X / (m : ℝ) ^ 2) * (2 * T + (6 * m / V + 4 * T)) :=
      mul_le_mul_of_nonneg_left (add_le_add R1 R2) hq
    have e2 : 6 * m / V = 6 * ((m : ℝ) / V) := by ring
    have : 0 ≤ (X / (m : ℝ) ^ 2) * ((m : ℝ) / V) := mul_nonneg hq hmV0
    nlinarith [e1, R3, R4, e2, this]
  calc singleLHS b γ a₂ a₁ a₀ X V m θ
      ≤ 80 * (C₀ + 1) * ((X / (m : ℝ) ^ 2) * (Y ^ (-c) + (H : ℝ)⁻¹) + H / m + (H : ℝ) ^ 2 / X) := hcore
    _ ≤ 80 * (C₀ + 1) * (12 * ((X / (m : ℝ) ^ 2) * (T + m / V))) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = 960 * (C₀ + 1) * ((X / (m : ℝ) ^ 2) * (T + m / V)) := by ring

/-- **`SingleMNode`** (`eq:appJ-single-m`, App. L l.1590) for every `b ≥ 2`, `(b-1)γ ∉ ℤ`,
`a₂ ≥ 1`. -/
theorem singleM_node (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (hb : 2 ≤ b) (hNR : NonRes b γ)
    (ha : 1 ≤ a₂) : SingleMNode b γ a₂ a₁ a₀ := by
  obtain ⟨hσ0, hσ1⟩ := sigmaStar_bounds b γ hb hNR
  obtain ⟨X₀, hX₀, C, hsh⟩ := WinAC.short_typeI_holds b γ hb hNR
  have hsh1 : ShortHyp b γ X₀ C := hsh
  have hsh2 : ShortHyp b γ X₀ (max C 0) := ShortHyp_mono hX₀ hsh1 (le_max_left _ _)
  have hδ0 : 0 < delta1Star b γ := by unfold delta1Star; positivity
  have hδ1 : delta1Star b γ ≤ 1 / 200 := by unfold delta1Star; linarith
  obtain ⟨X₁, hX₁⟩ := eventually_conditions (delta1Star b γ) hδ0 hδ1
    (max X₀ (max (|(a₁ : ℝ)| + |(a₀ : ℝ)| + 1) 16)) a₂
  refine ⟨max X₁ 2, le_max_right _ _, 960 * (max C 0 + 1), by positivity, ?_⟩
  intro β hβ0 hβ1 X hX m hm hmX hmV θ
  obtain ⟨h1, h2, h3⟩ := hX₁ X (le_trans (le_max_left _ _) hX)
  have := single_pointwise b γ a₂ a₁ a₀ hb hNR ha X₀ (max C 0) (le_max_right _ _) hsh2 X h1 β
    hβ0 m hm θ (le_trans (le_max_left _ _) h2)
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h2)
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h2) h3 hmX hmV
  exact this.trans (le_of_eq (by ring))

end H4P.SpecD5.TIB

#print axioms H4P.SpecD5.TIB.singleM_node
