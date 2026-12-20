import DigitSums.H4P.HL.UR.CubeBox.IntMCSep

/-!
# G4 step 3 (start): the `S⁺` rerun of (4) → mass

Written check: `notes/duet/lean-E-1219/G3-CORNERS.md` §4.

* PROVED: `MC.sigP_pos`, `MC.ZPsummable`, `MC.ZP_one_le`, `MC.ZP_four_le` (the normalizer
  `Z⁺` of the `S⁺` law: the zero frequency gives `Z⁺ ≥ 1`, and `Z⁺(4) ≤ Z⁺(1)`; ports of
  `Ctx.claim_eq4_Z_one_le/_four_le`);
* OPEN: `Eq4MC` — the variance bound (4) for the `S⁺` weight (`w ∈ {1, 4}`), under the guard
  `SepPlusAt` (G3-CORNERS §4: the INT proof with grouped coefficients per `(r, j')`);
* PROVED: `massMCG_of_eq4 : Eq4MC → MassMCG` (port of `massU_holds`; `MassMCG` is `MassMC` under
  the `SepOK⁺` guard).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

namespace MC

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

theorem sigP_pos (hb : 2 ≤ ct.b) (τ : ℕ × ℕ × ℕ × ℤ) : 0 < sigP ct τ := by
  unfold sigP Ctx.Xr
  apply Real.rpow_pos_of_pos
  have : (0 : ℝ) < ct.b := by exact_mod_cast (by omega : 0 < ct.b)
  positivity

theorem ZPsummable (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w) :
    Summable (fun n : activeP ct → ℤ => if zeroModeP ct m n then
      ∏ τ : activeP ct, H4.ptentCoeff (w * sigP ct τ.1) (n τ) else 0) := by
  have hP := claim_eq4_summable_pi
    (fun τ : activeP ct => fun z => H4.ptentCoeff (w * sigP ct τ.1) z)
    (fun τ z => H4.ptentCoeff_nonneg _ z)
    (fun τ => H4.ptentCoeff_summable _ (mul_pos hw (sigP_pos ct hb τ.1)))
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hP
  · split_ifs
    · exact Finset.prod_nonneg fun τ _ => H4.ptentCoeff_nonneg _ _
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact Finset.prod_nonneg fun τ _ => H4.ptentCoeff_nonneg _ _

theorem ZP_one_le (hb : 2 ≤ ct.b) : 1 ≤ ZP ct m 1 := by
  unfold ZP
  have hs := ZPsummable ct m hb 1 one_pos
  have h0 : zeroModeP ct m (fun _ => 0) := by
    intro r j
    simp
  have := hs.le_tsum (fun _ : activeP ct => (0 : ℤ)) (fun n _ => by
    split_ifs
    · exact Finset.prod_nonneg fun τ _ => H4.ptentCoeff_nonneg _ _
    · exact le_rfl)
  refine le_trans (le_of_eq ?_) this
  rw [if_pos h0]
  simp [H4.ptentCoeff]

theorem ZP_four_le (hb : 2 ≤ ct.b) : ZP ct m 4 ≤ ZP ct m 1 := by
  unfold ZP
  refine Summable.tsum_le_tsum (fun n => ?_) (ZPsummable ct m hb 4 (by norm_num))
    (ZPsummable ct m hb 1 one_pos)
  split_ifs
  · apply Finset.prod_le_prod₀
    · intro τ _; exact H4.ptentCoeff_nonneg _ _
    · intro τ _
      rw [one_mul]
      exact claim_eq4_ptentCoeff_four _ _
  · exact le_rfl

end MC

/-- (4) for the `S⁺` weight, under the `SepOK⁺` guard. OPEN (G3-CORNERS §4). -/
def Eq4MC (b d q : ℕ) : Prop :=
  RegimeU d (fun pr => SepPlusAt d pr → ∃ c1 : ℝ, 0 < c1 ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ w ∈ ({1, 4} : Finset ℝ),
        ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * (cts ν).Xn),
          (((cts ν).Mset.card : ℝ)⁻¹ * ∑ M ∈ (cts ν).Mset, MC.WP (cts ν) m ρ w x M
            - MC.ZP (cts ν) m w) ^ 2
        ≤ C * ((b : ℝ) ^ ν) ^ (-c1)))

/-- `MassMC` under the `SepOK⁺` guard. -/
def MassMCG (b d q : ℕ) : Prop :=
  RegimeU d (fun pr => SepPlusAt d pr → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr
    (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ,
      ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        |∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - 1|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c) ∧
        ∑ x ∈ Finset.range (4 * (cts ν).Xn),
            |∑ M ∈ (cts ν).Mset, MC.jwP (cts ν) m ρ x M - ((4 * (cts ν).Xn : ℕ) : ℝ)⁻¹|
          ≤ C * ((b : ℝ) ^ ν) ^ (-c)))

/-- **PROVED** (port of `H4.IntU.massU_holds`): the `S⁺` variance bound (4) gives the mass
statement for the `S⁺` law, under the `SepOK⁺` guard. -/
theorem massMCG_of_eq4 (b : ℕ) (hb : 2 ≤ b) (d q : ℕ) (h : Eq4MC b d q) : MassMCG b d q := by
  refine regimeU_mono h ?_
  intro pr H hG
  obtain ⟨c1, hc1, η, hη, F⟩ := H hG
  refine ⟨c1 / 2, by positivity, η, hη, fun P hPd hlead CP hCP ν1 bands hB => ?_⟩
  obtain ⟨C, hC, ν0, H'⟩ := F P hPd hlead CP hCP ν1 bands hB
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ν0, fun ν hν mf ρ hF => ?_⟩
  have h4' := H' ν hν mf ρ hF 1 (by simp)
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hXn : ct.Xn = b ^ ν := rfl
  have hZ1 : (1 : ℝ) ≤ MC.ZP ct mf 1 := MC.ZP_one_le ct mf hb
  have hNpos : 0 < 4 * ct.Xn := by
    rw [hXn]; have : 0 < b ^ ν := pow_pos (by omega) _; omega
  set Z := MC.ZP ct mf 1 with hZdef
  set f : ℕ → ℝ := fun x => (ct.Mset.card : ℝ)⁻¹ * ∑ M ∈ ct.Mset, MC.WP ct mf ρ 1 (x : ℤ) M with hf
  have hjw : ∀ x ∈ Finset.range (4 * ct.Xn),
      ∑ M ∈ ct.Mset, MC.jwP ct mf ρ (x : ℤ) M = f x / Z / ((4 * ct.Xn : ℕ) : ℝ) := by
    intro x hx
    have hx' : 0 ≤ (x : ℤ) ∧ (x : ℤ) < 4 * (ct.Xn : ℤ) := by
      rw [Finset.mem_range] at hx
      constructor
      · positivity
      · exact_mod_cast hx
    simp only [MC.jwP, MC.WextP, if_pos hx', hf]
    rw [← Finset.sum_div, ← Finset.sum_div]
    push_cast
    have hZ0 : MC.ZP ct mf 1 ≠ 0 := by have : (1:ℝ) ≤ MC.ZP ct mf 1 := hZ1; linarith
    have hX0 : (ct.Xn : ℝ) ≠ 0 := by
      have : 0 < ct.Xn := by rw [hXn]; exact pow_pos (by omega) _
      exact_mod_cast this.ne'
    by_cases hc : (ct.Mset.card : ℝ) = 0
    · simp [hc]
    · field_simp
      rfl
  have hS : ((((4 * ct.Xn : ℕ)) : ℝ))⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), (f x - Z) ^ 2
      ≤ C * ((b : ℝ) ^ ν) ^ (-c1) := h4'
  obtain ⟨hm1, hm2⟩ := claim_mass_core (4 * ct.Xn) hNpos f Z _ hZ1 hS
  have hsq : Real.sqrt (C * ((b : ℝ) ^ ν) ^ (-c1))
      = Real.sqrt C * ((b : ℝ) ^ ν) ^ (-(c1 / 2)) := by
    rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow (((b : ℝ) ^ ν) ^ (-c1)),
      ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  rw [hsq] at hm1 hm2
  have hNr : (0 : ℝ) < ((4 * ct.Xn : ℕ) : ℝ) := by exact_mod_cast hNpos
  constructor
  · have e1 : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, MC.jwP ct mf ρ (x : ℤ) M - 1
        = ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn), (f x / Z - 1) := by
      rw [Finset.sum_congr rfl hjw, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← Finset.sum_div]
      field_simp
    rw [e1]; exact hm1
  · have e2 : ∀ x ∈ Finset.range (4 * ct.Xn),
        |∑ M ∈ ct.Mset, MC.jwP ct mf ρ (x : ℤ) M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹|
          = ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * |f x / Z - 1| := by
      intro x hx
      rw [hjw x hx]
      have : f x / Z / ((4 * ct.Xn : ℕ) : ℝ) - ((4 * ct.Xn : ℕ) : ℝ)⁻¹
          = ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * (f x / Z - 1) := by ring
      rw [this, abs_mul, abs_of_pos (inv_pos.mpr hNr)]
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum]
    exact hm2

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MC.sigP_pos
#print axioms H4P.HL.UR.DC.IntMC.MC.ZPsummable
#print axioms H4P.HL.UR.DC.IntMC.MC.ZP_one_le
#print axioms H4P.HL.UR.DC.IntMC.MC.ZP_four_le
#print axioms H4P.HL.UR.DC.IntMC.massMCG_of_eq4
