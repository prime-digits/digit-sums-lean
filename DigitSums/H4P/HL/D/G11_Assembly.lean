import DigitSums.H4P.HL.D.G11_Proof
import DigitSums.H4P.HL.D.Inputs_MV1212

/-!
# Node G11 (Case 2 of `lem:grh-L2`, v7.1 l.265–270): assembly of `Case2.G11_ShortMeanSquare`

From the three accepted inputs only:
* `SpecHL.Inputs.DirichletGRH` (through `primitiveZerosOnLine_of_specGRH`),
* `Case1.Inputs.RvM_LocalCount` (zero counts in unit windows),
* `Inputs.MV07.theorem_12_12` (Montgomery–Vaughan 2007, Theorem 12.12, (12.14)–(12.16)),

using the analytic pieces of `D/G11_Proof.lean` (`intF`, `shellZ`, `cs_int`, `window_sum`,
`b_eq_int`, `psi_diff`, `norm4`). The provisional input `G11P.Inputs.ExplicitFormulaKept` is NOT
used.

Route. `T = X`, `Y = X/h`. For `k ∈ [⌊X⌋, ⌊2X⌋)` and `u ∈ [k, k+1)`, (12.14) at `u` and `u + h`
gives (`wdec`) `Δ_k = −∫_u^{u+h} F − A(u+h) + A(u) + e(u)` with
`F(t) = ∑_{|γ| ≤ Y} m_ρ t^{ρ−1}`, `A(t) = ∑_{Y < |γ| ≤ T} m_ρ ρ⁻¹ t^ρ` and
`e(u) = E₁(u+h) − E₁(u) + E₂(u+h,T) − E₂(u,T)`; `E₀(χ)·h = 1_{r=1} h` cancels.
`|E₁(u+h) − E₁(u)|` is at most the variation (12.15) `≪ (log xq)²`, and (12.16) at `T = X` is
`≪ L²` pointwise; so `|e(u)| ≪ L²`. Then `|Δ_k|² ≤ 4(h∫_k^{k+h+1}|F|² + |A(u+h)|² + |A(u)|² + |e|²)`
for every `u ∈ [k,k+1)`, integrated over `u ∈ [k,k+1]` and summed over `k`.
-/

open MeasureTheory Set Complex
open H4P.SpecHL
open scoped Real

namespace H4P.HL.D.G11A

open H4P.HL.D.Case1
open H4P.HL.D.G11P

/-! ### Bridges between the transcription of MV 12.12 and the project's definitions -/

/-- For primitive `χ mod r`, `L(s, χ*) = L(s, χ)` for `s ≠ 1` (`χ* = χ.primitiveCharacter`). -/
lemma LFunction_primitiveCharacter {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) {s : ℂ} (hs : s ≠ 1) :
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    DirichletCharacter.LFunction χ.primitiveCharacter s = DirichletCharacter.LFunction χ s := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc : χ.conductor = r := (DirichletCharacter.isPrimitive_def χ).mp hχ
  have h := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
    (s := s) (Or.inr hs)
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at h
  rw [h]
  have hp : ∏ p ∈ r.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    have hpr : p ∣ χ.conductor := by rw [hc]; exact Nat.dvd_of_mem_primeFactors hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hnu : ¬ IsUnit ((p : ℕ) : ZMod χ.conductor) := by
      rw [ZMod.isUnit_iff_coprime]
      exact fun hcop => hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop hpr)
    rw [MulChar.map_nonunit _ hnu, zero_mul, sub_zero]
  rw [hp, mul_one]

/-- **Multiplicity bridge.** For primitive `χ` and `ρ ≠ 1`, MV's `zeroMult χ* ρ` is `mult χ ρ`. -/
lemma zeroMult_eq {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) {ρ : ℂ}
    (hρ : ρ ≠ 1) : Inputs.MV07.zeroMult χ.primitiveCharacter ρ = mult χ ρ := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  unfold Inputs.MV07.zeroMult mult analyticOrderNatAt
  rw [dif_neg χ.conductor_ne_zero]
  congr 1
  apply analyticOrderAt_congr
  have hne : ∀ᶠ s in nhds ρ, s ≠ 1 := isOpen_ne.mem_nhds hρ
  filter_upwards [hne] with s hs
  exact LFunction_primitiveCharacter χ hχ hs

/-- For primitive `χ mod r`: `E₀(χ) = 1_{r = 1}`. -/
lemma E0_eq {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (hχ : χ.IsPrimitive) :
    Inputs.MV07.E0 χ = if r = 1 then 1 else 0 := by
  unfold Inputs.MV07.E0
  have hc : χ.conductor = r := (DirichletCharacter.isPrimitive_def χ).mp hχ
  have : χ = 1 ↔ r = 1 := by rw [DirichletCharacter.eq_one_iff_conductor_eq_one, hc]
  by_cases h : r = 1
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun e => h (this.mp e)), if_neg h]

/-- MV's `ψ(x, χ)` is the project's `G11.psiChi`. -/
lemma psiChi_eq {r : ℕ} (χ : DirichletCharacter ℂ r) (x : ℝ) :
    Inputs.MV07.psiChi χ x = G11.psiChi χ x := by
  unfold Inputs.MV07.psiChi G11.psiChi vM
  apply Finset.sum_congr rfl; intro n _; ring

/-- The zeros with `|γ| ≤ T` (finite by `RvM_LocalCount`). -/
def Zle {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (T : ℝ) : Set ℂ :=
  {ρ | ρ ∈ NTZ χ ∧ |ρ.im| ≤ T}

lemma Zle_finite (hR : Inputs.RvM_LocalCount) {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) {T : ℝ} (hT : 0 ≤ T) : (Zle χ T).Finite := by
  obtain ⟨C, _, hC⟩ := rvm_window hR
  exact (hC r χ hχ 0 T hT).1.subset (fun ρ hρ => ⟨hρ.1, by rw [sub_zero]; exact hρ.2⟩)

/-- **Zero-sum bridge.** For primitive `χ`, MV's `Σ_{ρ, |γ| ≤ T} x^ρ/ρ` (over `L(s, χ*)`) is the
finite sum over `Zle χ T` with multiplicity `mult χ ρ`. -/
lemma zeroTerm_eq (hR : Inputs.RvM_LocalCount) {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hχ : χ.IsPrimitive) (x : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    Inputs.MV07.zeroTerm χ x T = ∑ ρ ∈ (Zle_finite hR χ hχ hT).toFinset,
      ((mult χ ρ : ℝ) : ℂ) * (x : ℂ) ^ ρ / ρ := by
  unfold Inputs.MV07.zeroTerm
  rw [tsum_eq_sum (s := (Zle_finite hR χ hχ hT).toFinset)]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    obtain ⟨⟨h0, h1, _⟩, h2⟩ := hρ
    have hρ1 : ρ ≠ 1 := fun e => by rw [e] at h1; simp at h1
    rw [if_pos ⟨h0, h1, h2⟩, zeroMult_eq χ hχ hρ1]
    push_cast; ring
  · intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    split_ifs with hc
    · obtain ⟨h0, h1, h2⟩ := hc
      have hL : DirichletCharacter.LFunction χ ρ ≠ 0 := fun hL => hρ ⟨⟨h0, h1, hL⟩, h2⟩
      have hρ1 : ρ ≠ 1 := fun e => by rw [e] at h1; simp at h1
      rw [zeroMult_eq χ hχ hρ1]
      have : mult χ ρ = 0 := by
        unfold mult analyticOrderNatAt
        rw [analyticOrderAt_eq_zero.mpr (Or.inr hL)]; rfl
      rw [this]; simp
    · rfl

/-! ### Real-variable helpers -/

/-- All logarithms in the proof are `≤ ℓ = (B + 12) log X`. -/
lemma ell_le {B L X z : ℝ} (hB : 0 ≤ B) (hX : 2 ≤ X) (hL : L = Real.log X) (hL1 : 1 ≤ L)
    (hz : 0 < z) (hzle : z ≤ L ^ B * (8 * X ^ 3)) : Real.log z + 2 ≤ (B + 12) * L := by
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < L := by linarith
  have hLB : 0 < L ^ B := Real.rpow_pos_of_pos hLpos _
  have hlogL : Real.log L ≤ L := by have := Real.log_le_sub_one_of_pos hLpos; linarith
  have hl8 : Real.log 8 ≤ 7 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num); linarith
  have e : Real.log (L ^ B * (8 * X ^ 3)) = B * Real.log L + Real.log 8 + 3 * L := by
    rw [Real.log_mul hLB.ne' (by positivity), Real.log_rpow hLpos, Real.log_mul (by norm_num)
      (by positivity), Real.log_pow, hL]; push_cast; ring
  have := Real.log_le_log hz hzle
  rw [e] at this
  nlinarith [mul_le_mul_of_nonneg_left hlogL hB]

/-- A pointwise bound on `[k, k+1)` with a continuous right side integrates over `[k, k+1]`. -/
lemma ae_window {k D c : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Icc k (k + 1)))
    (H : ∀ u ∈ Ico k (k + 1), D ≤ c + g u) : D ≤ c + ∫ u in k..(k + 1), g u := by
  have hgi : IntervalIntegrable g volume k (k + 1) := hg.intervalIntegrable_of_Icc (by linarith)
  have hmono : ∫ _ in k..(k + 1), (D - c) ≤ ∫ u in k..(k + 1), g u := by
    apply intervalIntegral.integral_mono_ae_restrict (by linarith) intervalIntegrable_const hgi
    have hs : ∀ᵐ u ∂(volume : Measure ℝ), u ∉ ({k + 1} : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hs] with u hu hu'
    have : u ∈ Ico k (k + 1) := ⟨hu'.1, lt_of_le_of_ne hu'.2 (by simpa using hu)⟩
    have := H u this
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at hmono
  linarith

lemma sumcpow_cont (Z : Finset ℂ) (c e : ℂ → ℂ) :
    ContinuousOn (fun t : ℝ => ∑ ρ ∈ Z, c ρ * (t : ℂ) ^ e ρ) (Ioi 0) := by
  apply continuousOn_finsetSum
  intro ρ _ t ht
  exact (continuousAt_const.mul
    (continuousAt_ofReal_cpow_const t _ (Or.inr (ne_of_gt ht)))).continuousWithinAt

/-- **Per-window decomposition with MV's remainders** (`window_decomp` restated): if
`ψ(x) = ε x − Z_lo(x) − Z_hi(x) + E(x)` at `x = u` and `x = u + h`, then
`Δ = −∫_u^{u+h} F − A(u+h) + A(u) + (E(u+h) − E(u))`. -/
lemma wdec {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (Zlo Zhi : Finset ℂ)
    (hlo : ∀ ρ ∈ Zlo, 0 < ρ.re) (F Aa : ℝ → ℂ)
    (hF : ∀ t, F t = ∑ ρ ∈ Zlo, ((mult χ ρ : ℝ) : ℂ) * 1 * (t : ℂ) ^ (ρ - 1))
    (hA : ∀ t, Aa t = ∑ ρ ∈ Zhi, ((mult χ ρ : ℝ) : ℂ) * ρ⁻¹ * (t : ℂ) ^ ρ)
    (u : ℝ) (hu : 0 < u) (h : ℕ) (ε Ea Eb : ℂ)
    (ha : G11.psiChi χ u = ε * (u : ℂ) - (∑ ρ ∈ Zlo, ((mult χ ρ : ℝ) : ℂ) * (u : ℂ) ^ ρ / ρ +
        ∑ ρ ∈ Zhi, ((mult χ ρ : ℝ) : ℂ) * ρ⁻¹ * (u : ℂ) ^ ρ) + Ea)
    (hb : G11.psiChi χ (u + h) = ε * (((u + h : ℝ)) : ℂ) -
        (∑ ρ ∈ Zlo, ((mult χ ρ : ℝ) : ℂ) * (((u + h : ℝ)) : ℂ) ^ ρ / ρ +
        ∑ ρ ∈ Zhi, ((mult χ ρ : ℝ) : ℂ) * ρ⁻¹ * (((u + h : ℝ)) : ℂ) ^ ρ) + Eb) :
    Case2.Dchi χ ε (Finset.Ioc ⌊u⌋₊ (⌊u⌋₊ + h)) =
      -(∫ t in u..(u + h), F t) + -(Aa (u + h)) + Aa u + (Eb - Ea) := by
  have hint : (∫ t in u..(u + h), F t) =
      ∑ ρ ∈ Zlo, ((mult χ ρ : ℝ) : ℂ) * ((((u + h : ℝ)) : ℂ) ^ ρ - (u : ℂ) ^ ρ) / ρ := by
    simp_rw [hF]
    rw [intervalIntegral.integral_finsetSum (fun ρ hρ =>
      (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith [hlo ρ hρ])).const_mul _)]
    apply Finset.sum_congr rfl; intro ρ hρ
    rw [intervalIntegral.integral_const_mul, ← b_eq_int ρ (hlo ρ hρ) u (u + h)]; ring
  have hD : Case2.Dchi χ ε (Finset.Ioc ⌊u⌋₊ (⌊u⌋₊ + h)) =
      (G11.psiChi χ (u + h) - G11.psiChi χ u) - h * ε := by
    unfold Case2.Dchi
    rw [Finset.sum_sub_distrib, psi_diff χ hu.le h, Finset.sum_const, Nat.card_Ioc]
    simp
  rw [hD, hint, hA, hA]
  have e1 : ∑ ρ ∈ Zlo, ((mult χ ρ : ℝ) : ℂ) * ((((u + h : ℝ)) : ℂ) ^ ρ - (u : ℂ) ^ ρ) / ρ =
      ∑ ρ ∈ Zlo, ((mult χ ρ : ℝ) : ℂ) * (((u + h : ℝ)) : ℂ) ^ ρ / ρ -
        ∑ ρ ∈ Zlo, ((mult χ ρ : ℝ) : ℂ) * (u : ℂ) ^ ρ / ρ := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro ρ _; ring
  rw [e1]
  push_cast at ha hb ⊢
  linear_combination hb - ha

/-! ### The assembly -/

set_option maxHeartbeats 1600000 in
/-- **G11 from GRH, `RvM_LocalCount` and MV Theorem 12.12.** -/
theorem g11 (hGRH : H4P.SpecHL.Inputs.DirichletGRH) (hR : Inputs.RvM_LocalCount)
    (hMV : Inputs.MV07.theorem_12_12) : Case2.G11_ShortMeanSquare := by
  have hPZ := H4P.HL.C2.harvest.GRHForms.primitiveZerosOnLine_of_specGRH hGRH
  intro B hB
  obtain ⟨Cw, hCw0, hCw⟩ := rvm_window hR
  obtain ⟨Cs, hCs0, hCs⟩ := intF hR
  obtain ⟨Csh, hCsh0, hCsh⟩ := shellZ hR
  obtain ⟨A, hA0, hA⟩ := hMV 2 (by norm_num)
  refine ⟨(64 * π * Cs * Cw + 648 * A ^ 2 + 144 * π * Cs * Csh) * (B + 12) ^ 4, ?_⟩
  intro X hX hL1 r hr1 hrB χ hχ h hh hhX
  haveI : NeZero r := ⟨by omega⟩
  obtain ⟨E₁, E₂, hEF, hV, hE2, -⟩ := hA r hr1 χ
  set L := Real.log X with hLdef
  set ℓ := (B + 12) * L with hℓdef
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < L := by linarith
  have hℓ1 : 1 ≤ ℓ := by
    have := mul_le_mul_of_nonneg_left hL1 (by linarith : (0:ℝ) ≤ B + 12); linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hLB1 : 1 ≤ L ^ B := Real.one_le_rpow hL1 hB.le
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hell : ∀ z : ℝ, 0 < z → z ≤ L ^ B * (8 * X ^ 3) → Real.log z + 2 ≤ ℓ :=
    fun z hz hzle => ell_le hB.le hX hLdef hL1 hz hzle
  have hXX : 2 * X ≤ X ^ 2 := by nlinarith
  have hXXX : 2 * X ^ 2 ≤ X ^ 3 := by
    have e : X ^ 3 = X ^ 2 * X := by ring
    rw [e]; nlinarith [sq_nonneg X]
  have hellr : ∀ s w : ℝ, 0 < s → s ≤ L ^ B → 0 < w → w ≤ 8 * X ^ 3 →
      Real.log (s * w) + 2 ≤ ℓ := fun s w hs hsB hw hw8 =>
    hell (s * w) (mul_pos hs hw) (mul_le_mul hsB hw8 hw.le (by linarith))
  -- the summation range
  set a := ⌊X⌋₊ with ha_def
  set b := ⌊2 * X⌋₊ with hb_def
  have ha2 : (2 : ℝ) ≤ a := by
    have : 2 ≤ a := Nat.le_floor (by exact_mod_cast hX); exact_mod_cast this
  have haX : X - 1 ≤ a := by have := Nat.lt_floor_add_one X; linarith
  have hbX : (b : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have hab : a ≤ b := Nat.floor_le_floor (by linarith)
  have hcard : ((Finset.Ico a b).card : ℝ) ≤ 2 * X := by
    rw [Nat.card_Ico, Nat.cast_sub hab]; linarith
  -- the zeros
  set Y : ℝ := X / h with hYdef
  have hY1 : 1 ≤ Y := by rw [hYdef, le_div_iff₀ (by linarith)]; linarith
  have hYX : Y ≤ X := by rw [hYdef, div_le_iff₀ (by linarith)]; nlinarith
  have hYh : Y * h = X := by rw [hYdef]; field_simp
  set Zs := (Zle_finite hR χ hχ hX0.le).toFinset with hZs_def
  have hZs : ∀ ρ ∈ Zs, ρ ∈ NTZ χ ∧ |ρ.im| ≤ X := fun ρ hρ => by
    rw [hZs_def, Set.Finite.mem_toFinset] at hρ; exact hρ
  have hRe : ∀ ρ ∈ Zs, ρ.re = 1 / 2 := fun ρ hρ => by
    obtain ⟨⟨h0, h1, hL⟩, _⟩ := hZs ρ hρ
    exact hPZ r χ hχ ρ h0 h1 hL
  set Zlo := Zs.filter (fun ρ => |ρ.im| ≤ Y) with hZlo_def
  set Zhi := Zs.filter (fun ρ => ¬ |ρ.im| ≤ Y) with hZhi_def
  have hZlo : ∀ ρ ∈ Zlo, ρ ∈ NTZ χ ∧ |ρ.im| < X + 1 ∧ ρ.re = 1 / 2 := fun ρ hρ => by
    rw [hZlo_def, Finset.mem_filter] at hρ
    exact ⟨(hZs ρ hρ.1).1, by linarith [(hZs ρ hρ.1).2], hRe ρ hρ.1⟩
  have hZhi : ∀ ρ ∈ Zhi, ρ ∈ NTZ χ ∧ |ρ.im| < X + 1 ∧ ρ.re = 1 / 2 ∧ Y < |ρ.im| :=
    fun ρ hρ => by
    rw [hZhi_def, Finset.mem_filter] at hρ
    exact ⟨(hZs ρ hρ.1).1, by linarith [(hZs ρ hρ.1).2], hRe ρ hρ.1, lt_of_not_ge hρ.2⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, ∀ t, F t =
      ∑ ρ ∈ Zlo, ((mult χ ρ : ℝ) : ℂ) * 1 * (t : ℂ) ^ (ρ - 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨Aa, hAa⟩ : ∃ Aa : ℝ → ℂ, ∀ t, Aa t =
      ∑ ρ ∈ Zhi, ((mult χ ρ : ℝ) : ℂ) * ρ⁻¹ * (t : ℂ) ^ ρ := ⟨_, fun _ => rfl⟩
  have hFc : ContinuousOn F (Ioi 0) := by
    have := sumcpow_cont Zlo (fun ρ => ((mult χ ρ : ℝ) : ℂ) * 1) (fun ρ => ρ - 1)
    exact this.congr (fun t _ => hF t)
  have hAc : ContinuousOn Aa (Ioi 0) := by
    have := sumcpow_cont Zhi (fun ρ => ((mult χ ρ : ℝ) : ℂ) * ρ⁻¹) (fun ρ => ρ)
    exact this.congr (fun t _ => hAa t)
  set ε : ℂ := if r = 1 then 1 else 0 with hε
  -- MV (12.14) at height `T = X`
  have hMVx : ∀ x : ℝ, 2 ≤ x → G11.psiChi χ x = ε * (x : ℂ) -
      (∑ ρ ∈ Zlo, ((mult χ ρ : ℝ) : ℂ) * (x : ℂ) ^ ρ / ρ +
        ∑ ρ ∈ Zhi, ((mult χ ρ : ℝ) : ℂ) * ρ⁻¹ * (x : ℂ) ^ ρ) + (E₁ x + E₂ x X) := by
    intro x hx
    have h1 := hEF x X hx hX
    rw [psiChi_eq, E0_eq χ hχ, zeroTerm_eq hR χ hχ x hX0.le] at h1
    have hsplit : ∑ ρ ∈ (Zle_finite hR χ hχ hX0.le).toFinset,
        ((mult χ ρ : ℝ) : ℂ) * (x : ℂ) ^ ρ / ρ =
        ∑ ρ ∈ Zlo, ((mult χ ρ : ℝ) : ℂ) * (x : ℂ) ^ ρ / ρ +
          ∑ ρ ∈ Zhi, ((mult χ ρ : ℝ) : ℂ) * ρ⁻¹ * (x : ℂ) ^ ρ := by
      rw [← Finset.sum_filter_add_sum_filter_not (Zle_finite hR χ hχ hX0.le).toFinset
        (fun ρ => |ρ.im| ≤ Y)]
      congr 1
      apply Finset.sum_congr rfl; intro ρ _; ring
    rw [hsplit] at h1
    rw [h1]; ring
  -- the remainders: `|e(u)| ≤ 9 A ℓ²`
  have hE2b : ∀ x : ℝ, 2 ≤ x → x ≤ 3 * X → ‖E₂ x X‖ ≤ 4 * A * ℓ ^ 2 := by
    intro x hx hx3
    have h0 := hE2 x X hx hX
    have hl1 : Real.log x ≤ ℓ := by
      have := hellr 1 x one_pos hLB1 (by linarith) (by nlinarith); rw [one_mul] at this; linarith
    have hl2 : Real.log (x * X * r) ≤ ℓ := by
      have := hellr r (x * X) (by linarith) hrB (by positivity) (by nlinarith)
      rw [show (r : ℝ) * (x * X) = x * X * r by ring] at this; linarith
    have hl20 : 0 ≤ Real.log (x * X * r) := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) hr)
    have hxX : x / X ≤ 3 := by rw [div_le_iff₀ hX0]; linarith
    have hxX0 : 0 ≤ x / X := by positivity
    have hsq : Real.log (x * X * r) ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ hl20 hl2 2
    have h3 : x / X * Real.log (x * X * r) ^ 2 ≤ 3 * ℓ ^ 2 :=
      mul_le_mul hxX hsq (sq_nonneg _) (by norm_num)
    have h4 : Real.log x + x / X * Real.log (x * X * r) ^ 2 ≤ 4 * ℓ ^ 2 := by nlinarith
    calc ‖E₂ x X‖ ≤ A * (Real.log x + x / X * Real.log (x * X * r) ^ 2) := h0
      _ ≤ A * (4 * ℓ ^ 2) := mul_le_mul_of_nonneg_left h4 hA0.le
      _ = 4 * A * ℓ ^ 2 := by ring
  have hE1b : ∀ u : ℝ, 2 ≤ u → u + h ≤ 3 * X → ‖E₁ (u + h) - E₁ u‖ ≤ A * ℓ ^ 2 := by
    intro u hu huX
    have hv := eVariationOn.edist_le E₁ (s := Icc 2 (u + h))
      (show u + h ∈ Icc 2 (u + h) from ⟨by linarith, le_rfl⟩)
      (show u ∈ Icc 2 (u + h) from ⟨hu, by linarith⟩)
    have hV' := hV (u + h) (by linarith)
    have hl : Real.log ((u + h) * r) ≤ ℓ := by
      have := hellr r (u + h) (by linarith) hrB (by linarith) (by nlinarith)
      rw [mul_comm] at this; linarith
    have hl0 : 0 ≤ Real.log ((u + h) * r) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) hr)
    have hsq : A * Real.log ((u + h) * r) ^ 2 ≤ A * ℓ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl 2) hA0.le
    have := hv.trans (hV'.trans (ENNReal.ofReal_le_ofReal hsq))
    rw [edist_le_ofReal (by positivity), dist_eq_norm] at this
    exact this
  have herr : ∀ u : ℝ, 2 ≤ u → u + h ≤ 3 * X →
      ‖(E₁ (u + h) + E₂ (u + h) X) - (E₁ u + E₂ u X)‖ ≤ 9 * A * ℓ ^ 2 := by
    intro u hu huX
    have e : (E₁ (u + h) + E₂ (u + h) X) - (E₁ u + E₂ u X) =
        (E₁ (u + h) - E₁ u) + E₂ (u + h) X - E₂ u X := by ring
    rw [e]
    have h1 := hE1b u hu huX
    have h2 := hE2b (u + h) (by linarith) huX
    have h3 := hE2b u hu (by linarith)
    have := norm_sub_le ((E₁ (u + h) - E₁ u) + E₂ (u + h) X) (E₂ u X)
    have := norm_add_le (E₁ (u + h) - E₁ u) (E₂ (u + h) X)
    linarith
  -- one window
  have hk : ∀ k ∈ Finset.Ico a b, ‖Case2.Dchi χ ε (Finset.Ioc k (k + h))‖ ^ 2 ≤
      (4 * h * (∫ t in (k : ℝ)..((k : ℝ) + h + 1), ‖F t‖ ^ 2) + 324 * A ^ 2 * ℓ ^ 4) +
        ∫ u in (k : ℝ)..((k : ℝ) + 1), 4 * (‖Aa (u + h)‖ ^ 2 + ‖Aa u‖ ^ 2) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hka : (a : ℝ) ≤ k := by exact_mod_cast hk'.1
    have hkb : (k : ℝ) + 1 ≤ b := by exact_mod_cast hk'.2
    apply ae_window
    · have hA1 : ContinuousOn (fun u : ℝ => Aa (u + h)) (Icc (k : ℝ) (k + 1)) :=
        hAc.comp (continuousOn_id.add continuousOn_const)
          (fun t ht => show (0 : ℝ) < t + h by linarith [ht.1])
      have hA0' : ContinuousOn Aa (Icc (k : ℝ) (k + 1)) :=
        hAc.mono (fun t ht => show (0 : ℝ) < t by linarith [ht.1])
      exact continuousOn_const.mul ((hA1.norm.pow 2).add (hA0'.norm.pow 2))
    · intro u hu
      have hfl : ⌊u⌋₊ = k := Nat.floor_eq_on_Ico k u hu
      have hu2 : 2 ≤ u := by linarith [hu.1]
      have hu0 : 0 < u := by linarith
      have huX : u + h ≤ 3 * X := by
        have : (h : ℝ) ≤ X := hhX
        linarith [hu.2]
      have hdec := wdec χ Zlo Zhi (fun ρ hρ => by rw [(hZlo ρ hρ).2.2]; norm_num) F Aa hF hAa
        u hu0 h ε _ _ (hMVx u hu2) (hMVx (u + h) (by linarith))
      rw [hfl] at hdec
      rw [hdec]
      have h4 := norm4 (-(∫ t in u..(u + h), F t)) (-(Aa (u + h))) (Aa u)
        ((E₁ (u + h) + E₂ (u + h) X) - (E₁ u + E₂ u X))
      rw [norm_neg, norm_neg] at h4
      have hFc' : ContinuousOn F (Icc (k : ℝ) (k + h + 1)) :=
        hFc.mono (fun t ht => show (0 : ℝ) < t by linarith [ht.1])
      have hcs := cs_int F (show u < u + h by linarith) (hFc.mono
        (fun t ht => show (0 : ℝ) < t by linarith [ht.1]))
      rw [add_sub_cancel_left] at hcs
      have hmono : ∫ t in u..(u + h), ‖F t‖ ^ 2 ≤ ∫ t in (k : ℝ)..((k : ℝ) + h + 1), ‖F t‖ ^ 2 := by
        apply intervalIntegral.integral_mono_interval hu.1 (by linarith) (by linarith [hu.2])
        · exact Filter.Eventually.of_forall (fun t => sq_nonneg _)
        · exact (hFc'.norm.pow 2).intervalIntegrable_of_Icc (by linarith)
      have hI : ‖∫ t in u..(u + h), F t‖ ^ 2 ≤ h * ∫ t in (k : ℝ)..((k : ℝ) + h + 1), ‖F t‖ ^ 2 :=
        hcs.trans (mul_le_mul_of_nonneg_left hmono (by linarith))
      have he := herr u hu2 huX
      have he2 : ‖(E₁ (u + h) + E₂ (u + h) X) - (E₁ u + E₂ u X)‖ ^ 2 ≤ 81 * A ^ 2 * ℓ ^ 4 := by
        calc _ ≤ (9 * A * ℓ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) he 2
          _ = 81 * A ^ 2 * ℓ ^ 4 := by ring
      beta_reduce
      linarith [h4, hI, he2]
  -- the logarithms of `intF` / `shellZ` at height `X + 1`
  set ℓ1 := Real.log (r * (3 * (X + 1) + 2)) with hℓ1def
  set ℓ2 := 2 + Real.log (⌊2 * (X + 1)⌋₊ : ℝ) with hℓ2def
  have hℓ1b : ℓ1 ≤ ℓ := by
    have := hellr r (3 * (X + 1) + 2) (by linarith) hrB (by linarith) (by nlinarith); linarith
  have hℓ10 : 0 ≤ ℓ1 := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hr (by linarith))
  have hfl1 : (1 : ℝ) ≤ (⌊2 * (X + 1)⌋₊ : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
  have hℓ2b : ℓ2 ≤ ℓ := by
    have := hellr 1 (⌊2 * (X + 1)⌋₊ : ℝ) one_pos hLB1 (by linarith)
      ((Nat.floor_le (by linarith)).trans (by nlinarith))
    rw [one_mul] at this; linarith
  have hℓ20 : 0 ≤ ℓ2 := by have := Real.log_nonneg hfl1; linarith
  have hℓ12 : ℓ1 * ℓ2 ≤ ℓ ^ 2 := by
    rw [sq]; exact mul_le_mul hℓ1b hℓ2b hℓ20 hℓ0
  -- interval data
  have ha0 : (0 : ℝ) < a := by linarith
  have hbh : (a : ℝ) ≤ b + h := by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  have hbh3 : (b : ℝ) + h ≤ 3 * X := by have : (h : ℝ) ≤ X := hhX; linarith
  have hbh7 : (b : ℝ) + h ≤ 7 * a := by linarith
  -- the low zeros: count `≤ Cw · 4Y · ℓ`
  have hlo : ∑ ρ ∈ Zlo, (mult χ ρ : ℝ) * ‖(fun _ => (1 : ℂ)) ρ‖ ^ 2 ≤ Cw * (4 * Y) * ℓ := by
    simp only [norm_one, one_pow, mul_one]
    obtain ⟨hfin, hcnt⟩ := hCw r χ hχ 0 Y (by linarith)
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hcnt
    have hsub : Zlo ⊆ hfin.toFinset := fun ρ hρ => by
      rw [Set.Finite.mem_toFinset]
      rw [hZlo_def, Finset.mem_filter] at hρ
      exact ⟨(hZs ρ hρ.1).1, by rw [sub_zero]; exact hρ.2⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun ρ _ _ => (Nat.cast_nonneg (mult χ ρ) : (0 : ℝ) ≤ _))
    have hlg : Real.log ((r : ℝ) * (|(0 : ℝ)| + Y + 3)) ≤ ℓ := by
      have := hellr r (|(0 : ℝ)| + Y + 3) (by linarith) hrB (by rw [abs_zero]; linarith)
        (by rw [abs_zero]; linarith)
      linarith
    have hlg0 : 0 ≤ Real.log ((r : ℝ) * (|(0 : ℝ)| + Y + 3)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le hr (by simp; linarith))
    have h2 : Cw * (2 * Y + 2) * Real.log ((r : ℝ) * (|(0 : ℝ)| + Y + 3)) ≤ Cw * (4 * Y) * ℓ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCw0) hlg hlg0 (by positivity)
    linarith
  -- the high zeros: `∑ m |ρ|⁻² ≤ Csh ℓ² / Y`
  have hhi : ∑ ρ ∈ Zhi, (mult χ ρ : ℝ) * ‖(fun ρ : ℂ => ρ⁻¹) ρ‖ ^ 2 ≤ Csh * ℓ ^ 2 / Y := by
    have hsh := hCsh r χ hχ (X + 1) (by linarith) Zhi
      (fun ρ hρ => ⟨(hZhi ρ hρ).1, (hZhi ρ hρ).2.1⟩) 0 (by rw [abs_zero]; linarith)
    have hpt : ∀ ρ ∈ Zhi, (mult χ ρ : ℝ) * ‖(fun ρ : ℂ => ρ⁻¹) ρ‖ ^ 2 ≤
        (mult χ ρ : ℝ) / max (⌊|0 - ρ.im|⌋₊ : ℝ) 1 / Y := by
      intro ρ hρ
      have hYi := (hZhi ρ hρ).2.2.2
      set M := max (⌊|0 - ρ.im|⌋₊ : ℝ) 1 with hM
      have hM1 : 1 ≤ M := le_max_right _ _
      have hMi : M ≤ |ρ.im| := max_le (by
        rw [zero_sub, abs_neg]; exact Nat.floor_le (abs_nonneg _)) (by linarith)
      have himn : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
      have hMY : M * Y ≤ ‖ρ‖ ^ 2 := by
        rw [sq]; exact mul_le_mul (hMi.trans himn) (by linarith) (by linarith)
          (by linarith [abs_nonneg ρ.im])
      have hpos : 0 < M * Y := by positivity
      simp only
      rw [norm_inv, inv_pow, div_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos hMY) (Nat.cast_nonneg _)
    calc _ ≤ ∑ ρ ∈ Zhi, (mult χ ρ : ℝ) / max (⌊|0 - ρ.im|⌋₊ : ℝ) 1 / Y :=
          Finset.sum_le_sum hpt
      _ = (∑ ρ ∈ Zhi, (mult χ ρ : ℝ) / max (⌊|0 - ρ.im|⌋₊ : ℝ) 1) / Y := by
          rw [Finset.sum_div]
      _ ≤ Csh * ℓ1 * ℓ2 / Y := div_le_div_of_nonneg_right hsh (by linarith)
      _ ≤ Csh * ℓ ^ 2 / Y := by
          apply div_le_div_of_nonneg_right _ (by linarith)
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hℓ12 hCsh0
  -- the two mean squares
  have hIF : ∫ t in (a : ℝ)..((b : ℝ) + h), ‖F t‖ ^ 2 ≤
      2 * (π * (Cs * ℓ1 * ℓ2)) * (Cw * (4 * Y) * ℓ) := by
    have h0 := (hCs r χ hχ (X + 1) (by linarith) Zlo hZlo (fun _ => (1 : ℂ)) a (b + h)
      ha0 hbh hbh7).1
    simp_rw [hF]
    refine h0.trans (mul_le_mul_of_nonneg_left hlo (by positivity))
  have hIA : ∫ t in (a : ℝ)..((b : ℝ) + h), ‖Aa t‖ ^ 2 ≤
      (3 * X) ^ 2 * (2 * (π * (Cs * ℓ1 * ℓ2)) * (Csh * ℓ ^ 2 / Y)) := by
    have h0 := (hCs r χ hχ (X + 1) (by linarith) Zhi
      (fun ρ hρ => ⟨(hZhi ρ hρ).1, (hZhi ρ hρ).2.1, (hZhi ρ hρ).2.2.1⟩) (fun ρ => ρ⁻¹) a (b + h)
      ha0 hbh hbh7).2
    simp_rw [hAa]
    refine h0.trans (mul_le_mul (pow_le_pow_left₀ (by linarith) hbh3 2)
      (mul_le_mul_of_nonneg_left hhi (by positivity)) (by
        apply mul_nonneg (by positivity)
        exact Finset.sum_nonneg (fun ρ _ => by positivity)) (by positivity))
  -- summing the windows
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hF2 : ContinuousOn (fun t => ‖F t‖ ^ 2) (Icc (a : ℝ) (b + h)) :=
    (hFc.mono (fun t ht => show (0 : ℝ) < t by linarith [ht.1])).norm.pow 2
  have hA2 : ContinuousOn (fun t => ‖Aa t‖ ^ 2) (Icc (a : ℝ) (b + h)) :=
    (hAc.mono (fun t ht => show (0 : ℝ) < t by linarith [ht.1])).norm.pow 2
  have hAs : ContinuousOn (fun u : ℝ => ‖Aa (u + h)‖ ^ 2) (Icc (a : ℝ) b) :=
    ((hAc.comp (continuousOn_id.add continuousOn_const)
      (fun t ht => show (0 : ℝ) < t + h by linarith [ht.1])).norm.pow 2)
  have hW1 := window_sum (fun t => ‖F t‖ ^ 2) a b h hab hF2 (fun t _ => sq_nonneg _)
  have hGc : ContinuousOn (fun u : ℝ => 4 * (‖Aa (u + h)‖ ^ 2 + ‖Aa u‖ ^ 2))
      (Icc (a : ℝ) (b + ((0 : ℕ) : ℝ))) := by
    rw [Nat.cast_zero, add_zero]
    exact continuousOn_const.mul (hAs.add (hA2.mono (Icc_subset_Icc le_rfl (by linarith))))
  have hW2 := window_sum (fun u : ℝ => 4 * (‖Aa (u + h)‖ ^ 2 + ‖Aa u‖ ^ 2)) a b 0 hab hGc
    (fun t _ => by positivity)
  simp only [Nat.cast_zero, add_zero, zero_add, one_mul] at hW2
  have hGint : ∫ u in (a : ℝ)..(b : ℝ), 4 * (‖Aa (u + h)‖ ^ 2 + ‖Aa u‖ ^ 2) ≤
      8 * ∫ t in (a : ℝ)..((b : ℝ) + h), ‖Aa t‖ ^ 2 := by
    have hi1 : IntervalIntegrable (fun u => ‖Aa (u + h)‖ ^ 2) volume (a : ℝ) b :=
      hAs.intervalIntegrable_of_Icc hab'
    have hi2 : IntervalIntegrable (fun u => ‖Aa u‖ ^ 2) volume (a : ℝ) b :=
      (hA2.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hab'
    have e := intervalIntegral.integral_comp_add_right (fun u => ‖Aa u‖ ^ 2) (h : ℝ)
      (a := (a : ℝ)) (b := (b : ℝ))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2, e]
    have hint : IntervalIntegrable (fun t => ‖Aa t‖ ^ 2) volume (a : ℝ) ((b : ℝ) + h) :=
      hA2.intervalIntegrable_of_Icc hbh
    have m1 : ∫ x in (a : ℝ) + h..(b : ℝ) + h, ‖Aa x‖ ^ 2 ≤
        ∫ x in (a : ℝ)..(b : ℝ) + h, ‖Aa x‖ ^ 2 :=
      intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
        (Filter.Eventually.of_forall (fun t => sq_nonneg _)) hint
    have m2 : ∫ x in (a : ℝ)..(b : ℝ), ‖Aa x‖ ^ 2 ≤ ∫ x in (a : ℝ)..(b : ℝ) + h, ‖Aa x‖ ^ 2 :=
      intervalIntegral.integral_mono_interval le_rfl hab' (by linarith)
        (Filter.Eventually.of_forall (fun t => sq_nonneg _)) hint
    linarith
  have hsum := Finset.sum_le_sum hk
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at hsum
  -- the arithmetic
  set IF := ∫ t in (a : ℝ)..((b : ℝ) + h), ‖F t‖ ^ 2 with hIFdef
  set IA := ∫ t in (a : ℝ)..((b : ℝ) + h), ‖Aa t‖ ^ 2 with hIAdef
  have hIF0 : 0 ≤ IF := intervalIntegral.integral_nonneg hbh (fun t _ => sq_nonneg _)
  have hℓ34 : ℓ ^ 3 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ1 (by norm_num)
  have hPw : 0 ≤ π * Cs * Cw := by positivity
  have hPs : 0 ≤ π * Cs * Csh := by positivity
  have t1 : 4 * h * ((h + 1) * IF) ≤ 64 * π * Cs * Cw * X * h * ℓ ^ 4 := by
    have v1 : IF ≤ 8 * (π * Cs * Cw) * Y * ℓ ^ 3 := by
      refine hIF.trans ?_
      have e : 2 * (π * (Cs * ℓ1 * ℓ2)) * (Cw * (4 * Y) * ℓ) =
          (8 * (π * Cs * Cw) * Y * ℓ) * (ℓ1 * ℓ2) := by ring
      rw [e]
      calc (8 * (π * Cs * Cw) * Y * ℓ) * (ℓ1 * ℓ2) ≤ (8 * (π * Cs * Cw) * Y * ℓ) * ℓ ^ 2 :=
            mul_le_mul_of_nonneg_left hℓ12 (by positivity)
        _ = 8 * (π * Cs * Cw) * Y * ℓ ^ 3 := by ring
    have h4 : 0 ≤ 4 * (h : ℝ) * (h + 1) := by positivity
    calc 4 * h * ((h + 1) * IF) = (4 * h * (h + 1)) * IF := by ring
      _ ≤ (4 * h * (h + 1)) * (8 * (π * Cs * Cw) * Y * ℓ ^ 3) := mul_le_mul_of_nonneg_left v1 h4
      _ = 32 * (π * Cs * Cw) * ((h + 1) * ℓ ^ 3) * (Y * h) := by ring
      _ ≤ 32 * (π * Cs * Cw) * (2 * h * ℓ ^ 4) * (Y * h) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (by linarith) hℓ34 (by positivity) (by positivity)
      _ = 64 * π * Cs * Cw * X * h * ℓ ^ 4 := by rw [hYh]; ring
  have t3 : 8 * IA ≤ 144 * π * Cs * Csh * X * h * ℓ ^ 4 := by
    have v3 : IA ≤ 18 * (π * Cs * Csh) * X * h * ℓ ^ 4 := by
      refine hIA.trans ?_
      have hY0 : 0 < Y := by linarith
      have e : (3 * X) ^ 2 * (2 * (π * (Cs * ℓ1 * ℓ2)) * (Csh * ℓ ^ 2 / Y)) =
          (18 * (π * Cs * Csh) * ℓ ^ 2 * (X ^ 2 / Y)) * (ℓ1 * ℓ2) := by ring
      have eXY : X ^ 2 / Y = X * h := by rw [hYdef]; field_simp
      rw [e, eXY]
      calc (18 * (π * Cs * Csh) * ℓ ^ 2 * (X * h)) * (ℓ1 * ℓ2) ≤
            (18 * (π * Cs * Csh) * ℓ ^ 2 * (X * h)) * ℓ ^ 2 :=
            mul_le_mul_of_nonneg_left hℓ12 (by positivity)
        _ = 18 * (π * Cs * Csh) * X * h * ℓ ^ 4 := by ring
    linarith
  have t2 : ((Finset.Ico a b).card : ℝ) * (324 * A ^ 2 * ℓ ^ 4) ≤ 648 * A ^ 2 * X * h * ℓ ^ 4 := by
    calc ((Finset.Ico a b).card : ℝ) * (324 * A ^ 2 * ℓ ^ 4) ≤ (2 * X) * (324 * A ^ 2 * ℓ ^ 4) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 648 * A ^ 2 * X * 1 * ℓ ^ 4 := by ring
      _ ≤ 648 * A ^ 2 * X * h * ℓ ^ 4 := by gcongr
  have hW1' : 4 * h * ∑ k ∈ Finset.Ico a b, ∫ t in (k : ℝ)..((k : ℝ) + h + 1), ‖F t‖ ^ 2 ≤
      4 * h * ((h + 1) * IF) := mul_le_mul_of_nonneg_left hW1 (by positivity)
  have hℓ4 : ℓ ^ 4 = (B + 12) ^ 4 * L ^ 4 := by rw [hℓdef, mul_pow]
  have hfin : ∑ k ∈ Finset.Ico a b, ‖Case2.Dchi χ ε (Finset.Ioc k (k + h))‖ ^ 2 ≤
      (64 * π * Cs * Cw + 648 * A ^ 2 + 144 * π * Cs * Csh) * X * h * ℓ ^ 4 := by
    linarith
  rw [hℓ4] at hfin
  calc _ ≤ (64 * π * Cs * Cw + 648 * A ^ 2 + 144 * π * Cs * Csh) * X * h *
        ((B + 12) ^ 4 * L ^ 4) := hfin
    _ = _ := by ring

end H4P.HL.D.G11A

namespace H4P.HL.D.G11A

/-- **Case 2 of `lem:grh-L2` from the three accepted inputs.** -/
theorem case2_of_inputs (hGRH : H4P.SpecHL.Inputs.DirichletGRH)
    (hR : H4P.HL.D.Case1.Inputs.RvM_LocalCount) (hMV : Inputs.MV07.theorem_12_12) :
    H4P.HL.C3.Case2 :=
  Case2.case2_of_G11 (g11 hGRH hR hMV)

end H4P.HL.D.G11A

#print axioms H4P.HL.D.G11A.zeroTerm_eq
#print axioms H4P.HL.D.G11A.g11
#print axioms H4P.HL.D.G11A.case2_of_inputs
