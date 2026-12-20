import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ9_Pow
import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ9_Glued

/-!
# App. G, `d = 2` pairs (IntMCPQ9): the window node IS a per-sample power saving (`GammaOK`)

Here (no `sorry`):

* **`root_step`**: `T^p ≤ α L^{-a} + C X^{-c}`, `1 ≤ p ≤ P` ⟹ `T ≤ C' L^{-a/P} + C' X^{-c/P}`;
* **`winPow_of_blockDelMCPQwin`** (`GammaOK b γ`): `BlockDelMCPQwin → WinPowMCPQ`
  (`H4.Int.terminal_uniform` via `cubeCarry_sum_small`, restriction exponent
  `ρ = min(c_T/(2(Kmax+1)), 1/20)`, then the `2^{K'}`-th root; `θ = c_T/2^{Kmax+1}`);
* **`blockDelMCPQwin_iff_winPow`** (`GammaOK b γ`): `BlockDelMCPQwin ↔ WinPowMCPQ`.

So, for the generic `γ` of `Deg2PairOpen`, the open window node is exactly: some fixed
power saving `tmean ≤ C L^{-θ} + C X^{-c}` for every passing sample with `¬ IdGapNZ`.  The cube
terminal plays no role in the window.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

theorem rpow_inv_le_max (α : ℝ) (hα : 0 ≤ α) (p : ℕ) (hp : 1 ≤ p) :
    α ^ ((p : ℝ)⁻¹) ≤ max 1 α := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp)
  rcases le_total α 1 with h | h
  · exact (Real.rpow_le_one hα h hp0).trans (le_max_left _ _)
  · calc α ^ ((p : ℝ)⁻¹) ≤ α ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hp1
      _ = α := Real.rpow_one α
      _ ≤ max 1 α := le_max_right _ _

/-- **PROVED**: the root step. -/
theorem root_step (T α C L X a c : ℝ) (p P : ℕ) (hp : 1 ≤ p) (hpP : p ≤ P) (hT : 0 ≤ T)
    (hα : 0 ≤ α) (hC : 0 ≤ C) (hL : 1 ≤ L) (hX : 1 ≤ X) (ha : 0 < a) (hc : 0 < c)
    (h : T ^ p ≤ α * L ^ (-a) + C * X ^ (-c)) :
    T ≤ (max 1 α + max 1 C) * L ^ (-(a / P)) + (max 1 α + max 1 C) * X ^ (-(c / P)) := by
  have hL0 : 0 < L := by linarith
  have hX0 : 0 < X := by linarith
  have hp0 : (p : ℕ) ≠ 0 := by omega
  have hpr : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hPr : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hpPr : (p : ℝ) ≤ P := by exact_mod_cast hpP
  set r : ℝ := (p : ℝ)⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp)
  have hA : 0 ≤ α * L ^ (-a) := mul_nonneg hα (Real.rpow_nonneg hL0.le _)
  have hB : 0 ≤ C * X ^ (-c) := mul_nonneg hC (Real.rpow_nonneg hX0.le _)
  have e0 : T = (T ^ p) ^ r := (Real.pow_rpow_inv_natCast hT hp0).symm
  have s1 : (T ^ p) ^ r ≤ (α * L ^ (-a) + C * X ^ (-c)) ^ r :=
    Real.rpow_le_rpow (pow_nonneg hT _) h hr0
  have s2 : (α * L ^ (-a) + C * X ^ (-c)) ^ r ≤ (α * L ^ (-a)) ^ r + (C * X ^ (-c)) ^ r :=
    Real.rpow_add_le_add_rpow hA hB hr0 hr1
  have e1 : (α * L ^ (-a)) ^ r = α ^ r * L ^ (-(a / p)) := by
    rw [Real.mul_rpow hα (Real.rpow_nonneg hL0.le _), ← Real.rpow_mul hL0.le, hr]
    congr 2; field_simp
  have e2 : (C * X ^ (-c)) ^ r = C ^ r * X ^ (-(c / p)) := by
    rw [Real.mul_rpow hC (Real.rpow_nonneg hX0.le _), ← Real.rpow_mul hX0.le, hr]
    congr 2; field_simp
  have m1 : α ^ r ≤ max 1 α + max 1 C := by
    have := rpow_inv_le_max α hα p hp
    have : (0 : ℝ) ≤ max 1 C := le_trans zero_le_one (le_max_left _ _)
    linarith
  have m2 : C ^ r ≤ max 1 α + max 1 C := by
    have := rpow_inv_le_max C hC p hp
    have : (0 : ℝ) ≤ max 1 α := le_trans zero_le_one (le_max_left _ _)
    linarith
  have d1 : a / P ≤ a / p := div_le_div_of_nonneg_left ha.le hpr hpPr
  have d2 : c / P ≤ c / p := div_le_div_of_nonneg_left hc.le hpr hpPr
  have l1 : L ^ (-(a / p)) ≤ L ^ (-(a / P)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have l2 : X ^ (-(c / p)) ≤ X ^ (-(c / P)) :=
    Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hαr : 0 ≤ α ^ r := Real.rpow_nonneg hα _
  have hCr : 0 ≤ C ^ r := Real.rpow_nonneg hC _
  have hLp : 0 ≤ L ^ (-(a / p)) := Real.rpow_nonneg hL0.le _
  have hXp : 0 ≤ X ^ (-(c / p)) := Real.rpow_nonneg hX0.le _
  calc T = (T ^ p) ^ r := e0
    _ ≤ α ^ r * L ^ (-(a / p)) + C ^ r * X ^ (-(c / p)) := by
        rw [← e1, ← e2]; exact s1.trans s2
    _ ≤ (max 1 α + max 1 C) * L ^ (-(a / P)) + (max 1 α + max 1 C) * X ^ (-(c / P)) := by
        gcongr

/-- **PROVED** (`GammaOK`): the window node gives a per-sample power saving in `L`. -/
theorem winPow_of_blockDelMCPQwin (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : IntMCQ.GammaOK b γ)
    (D q : ℕ) (u : ℝ) (h : BlockDelMCPQwin b hb γ D q u) : WinPowMCPQ b γ D q u := by
  refine pregimeQU_mono h ?_
  rintro pp ⟨ℓ0, hℓ0, H⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨Kmax, H1⟩ := H ℓ hℓ hℓ' Nmax
  obtain ⟨cT, hcT, CT, hCT, HT⟩ := IntMCQ.cubeCarry_sum_small b hb γ hγ Kmax
  set ρc : ℝ := min (cT / (2 * ((Kmax : ℝ) + 1))) (1 / 20) with hρc
  have hρ0 : 0 < ρc := lt_min (by positivity) (by norm_num)
  have hρ1 : ρc < 1 / 10 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨c, hc, η, hη, H2⟩ := H1 ρc hρ0 hρ1
  set Amax : ℝ := ∑ K' ∈ Finset.range (Kmax + 1),
    (Fintype.card ((Fin K' → Bool) → Fin (K' + 1)) : ℝ) * CT with hAmax
  refine ⟨cT / 2 / (2 ^ Kmax : ℕ), by positivity, c / (2 ^ Kmax : ℕ), by positivity, η, hη, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, H3⟩ := H2 P hPd hlead CP hCP ν1 bands hbands
  set α : ℝ := C * Amax with hα
  have hAmax0 : 0 ≤ Amax := Finset.sum_nonneg fun _ _ => by positivity
  have hα0 : 0 ≤ α := mul_nonneg hC hAmax0
  refine ⟨max 1 α + max 1 C, by positivity, ν0, fun ν hν K hK Rf hRf ρ hF ε N hN s hs k1 hk1
    k2 hk2 x hx M hM uu huu t ht t' ht' hw hp => ?_⟩
  obtain ⟨K', hK1, hK2, hT⟩ := H3 ν hν K hK Rf hRf ρ hF ε N hN s hs k1 hk1 k2 hk2 x hx M hM uu
    huu t ht t' ht' hw hp
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hX : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hLeq : ((pc.L ℓ : ℕ) : ℝ) = (b : ℝ) ^ pc.lexp ℓ := by
    show ((b ^ pc.lexp ℓ : ℕ) : ℝ) = _; push_cast; rfl
  have hL1 : (1 : ℝ) ≤ (b : ℝ) ^ pc.lexp ℓ := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hT0 : 0 ≤ PMC.tmeanPP pc ρ s γ ε (Rf k1 k2) x M k1 k2 uu t t' := by
    unfold PMC.tmeanPP; exact norm_nonneg _
  -- the cube term is `≤ Amax L^{-cT/2}`
  have hcube := HT K' hK1 hK2 ρc (pc.lexp ℓ)
  have hAK : (Fintype.card ((Fin K' → Bool) → Fin (K' + 1)) : ℝ) * CT ≤ Amax :=
    Finset.single_le_sum (f := fun K' : ℕ =>
        (Fintype.card ((Fin K' → Bool) → Fin (K' + 1)) : ℝ) * CT)
      (fun _ _ => by positivity) (Finset.mem_range.2 (by omega))
  have hKρ : (K' : ℝ) * ρc ≤ cT / 2 := by
    have h1 : ρc ≤ cT / (2 * ((Kmax : ℝ) + 1)) := min_le_left _ _
    have h2 : (K' : ℝ) ≤ (Kmax : ℝ) + 1 := by exact_mod_cast (by omega : K' ≤ Kmax + 1)
    have h3 : (K' : ℝ) * ρc ≤ ((Kmax : ℝ) + 1) * (cT / (2 * ((Kmax : ℝ) + 1))) :=
      mul_le_mul h2 h1 hρ0.le (by positivity)
    have h4 : ((Kmax : ℝ) + 1) * (cT / (2 * ((Kmax : ℝ) + 1))) = cT / 2 := by
      field_simp
    linarith
  have hdec : ((b : ℝ) ^ pc.lexp ℓ) ^ (-(cT - (K' : ℝ) * ρc)) ≤
      ((b : ℝ) ^ pc.lexp ℓ) ^ (-(cT / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hcube2 : ((b : ℝ) ^ pc.lexp ℓ) ^ ((K' : ℝ) * ρc) *
      ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
        H4.Int.cubeCarry b hb γ (pc.lexp ℓ) K' (fun ω => (κ ω : ℕ))
      ≤ Amax * ((b : ℝ) ^ pc.lexp ℓ) ^ (-(cT / 2)) :=
    hcube.trans (mul_le_mul hAK hdec (Real.rpow_nonneg (by positivity) _) hAmax0)
  have hT' : PMC.tmeanPP pc ρ s γ ε (Rf k1 k2) x M k1 k2 uu t t' ^ (2 ^ K')
      ≤ α * ((b : ℝ) ^ pc.lexp ℓ) ^ (-(cT / 2)) + C * ((b : ℝ) ^ ν) ^ (-c) := by
    have := mul_le_mul_of_nonneg_left hcube2 hC
    rw [hLeq] at hT
    calc _ ≤ C * ((b : ℝ) ^ pc.lexp ℓ) ^ ((K' : ℝ) * ρc) *
            ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
              H4.Int.cubeCarry b hb γ (pc.lexp ℓ) K' (fun ω => (κ ω : ℕ))
          + C * ((b : ℝ) ^ ν) ^ (-c) := hT
      _ ≤ _ := by rw [hα]; nlinarith
  have hpP : 2 ^ K' ≤ 2 ^ Kmax := Nat.pow_le_pow_right (by norm_num) hK2
  have hr := root_step _ α C ((b : ℝ) ^ pc.lexp ℓ) ((b : ℝ) ^ ν) (cT / 2) c (2 ^ K') (2 ^ Kmax)
    (Nat.one_le_two_pow) hpP hT0 hα0 hC hL1 hX (by positivity) hc hT'
  rw [hLeq]
  exact hr

/-- **PROVED** (`GammaOK`): the window node is exactly a per-sample power saving in `L`. -/
theorem blockDelMCPQwin_iff_winPow (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : IntMCQ.GammaOK b γ)
    (D q : ℕ) (u : ℝ) : BlockDelMCPQwin b hb γ D q u ↔ WinPowMCPQ b γ D q u :=
  ⟨winPow_of_blockDelMCPQwin b hb γ hγ D q u, blockDelMCPQwin_of_pow b hb γ D q u⟩

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.rpow_inv_le_max
#print axioms H4P.HL.UR.DC.IntMCPQ.root_step
#print axioms H4P.HL.UR.DC.IntMCPQ.winPow_of_blockDelMCPQwin
#print axioms H4P.HL.UR.DC.IntMCPQ.blockDelMCPQwin_iff_winPow
