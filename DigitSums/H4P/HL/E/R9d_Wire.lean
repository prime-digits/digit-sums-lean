import DigitSums.H4P.HL.E.R9d_Fam
import DigitSums.H4P.HL.E.R8c_Final
import DigitSums.H4P.HL.E.H0d_Final

/-!
# Wiring `TransferT1` and `R15ChildrenST` (Duet E seat r9d)

* `transferT1_of_famPel` — `TransferT1` from `FamPseudo T`, `PelClose T`, `U1In T` for one test
  family `T`, with `MajorantM4` discharged by seat r8c's `R8c.majorantM4` (PROVED, no Input).
* `transferT1_of_pelTU1` — `TransferT1` from `PelClose` for the `U¹`-dual family `TU1` alone
  (`FamPseudo`, `U1In`, `MajorantM4` all discharged). CAUTION: `PelClose … TU1` is **not expected
  to hold** — for the slots `j ≠ k` (`j = 0` and `j > k`) `Λ` is not controlled by `U¹` duals
  (paper l.343–345 uses the box-norm duals of [TZ18, Thm 2.6] there).
* `ModelResidual` — the precise residual: for every admissible configuration there is a family
  `T` with `FamPseudo T ∧ PelClose T ∧ U1In T` (paper `lem:transfer-T1` Steps 3–4, l.343–345).
* `r15ChildrenST_of` — `R15ChildrenST` (H0d's open child) from `ModelResidual` and the
  existence of an admissible weight `χ` (`ChiExists`), with `SecondMoment` from seat r8c's
  `R8c.r8Node` (`w` is the one `ModelResidual` provides). `wCap_props` shows that the growth
  conditions are satisfiable (`C3.wCap`).
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R9

theorem kappa_le_64 {K : KappaData} {κ : ℝ} (h : K.Admissible κ) : κ ≤ (32 * (2 : ℝ))⁻¹ := by
  have h3 : (3 : ℝ) ≤ K.Lmax := by exact_mod_cast K.Lmax_ge.2.2.2.2
  exact h.le_Lmax.trans (inv_anti₀ (by norm_num) (by linarith))

theorem kappa_le_one {K : KappaData} {κ : ℝ} (h : K.Admissible κ) : κ ≤ 1 :=
  (kappa_le_64 h).trans (by norm_num)

/-- **`TransferT1` from a test family, CONDITIONAL** on `FamPseudo T`, `PelClose T`, `U1In T`
(`MajorantM4` discharged by `R8c.majorantM4`). -/
theorem transferT1_of_famPel (K : KappaData) (κ : ℝ) (hadm : K.Admissible κ) (χ : ℝ → ℝ)
    (hχ : ChiAdm χ) (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (η : ℝ) (hη : 0 < η)
    (w : ℝ → ℕ) (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hwll : ∀ᶠ X : ℝ in atTop, (w X : ℝ) ≤ Real.log (Real.log X) / 2) (T : TestFam)
    (hFam : FamPseudo χ κ d k η w T) (hPel : PelClose χ κ d k η (CdomR9 χ κ η) w T)
    (hU1 : U1In K κ 2 d k w T) : TransferT1 K κ d k η w :=
  transferT1_of_fam K κ hadm.pos (kappa_le_one hadm) 2 le_rfl χ hχ d k hd hk hkd η hη w hw
    hWlog 2 (max 2 (K.Dstar : ℝ)) le_rfl (le_max_left _ _) (le_max_right _ _)
    (R8c.majorantM4 (by omega) hη hadm.pos (kappa_le_64 hadm) (by positivity) hχ hw hWlog hwll)
    T hFam hPel hU1

/-- `FamPseudo` for `TU1` at `C_box = 2`, discharged by `R8c.majorantM4`. PROVED. -/
theorem famPseudo_TU1_r8c (K : KappaData) (κ : ℝ) (hadm : K.Admissible κ) (χ : ℝ → ℝ)
    (hχ : ChiAdm χ) (d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (η : ℝ) (hη : 0 < η)
    (w : ℝ → ℕ) (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hwll : ∀ᶠ X : ℝ in atTop, (w X : ℝ) ≤ Real.log (Real.log X) / 2) :
    FamPseudo χ κ d k η w (TU1 K κ 2 d k w) :=
  famPseudo_TU1 K κ hadm.pos 2 (by norm_num) χ d k hk hkd η hη w hw hWlog 2 le_rfl
    fun _Cc hCc => R8c.majorantM4 (by omega) hη hadm.pos (kappa_le_64 hadm) (by linarith) hχ hw
      hWlog hwll

/-- **`TransferT1`, CONDITIONAL only on `PelClose … TU1`** (not expected to hold; see module
docstring). -/
theorem transferT1_of_pelTU1 (K : KappaData) (κ : ℝ) (hadm : K.Admissible κ) (χ : ℝ → ℝ)
    (hχ : ChiAdm χ) (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (η : ℝ) (hη : 0 < η)
    (w : ℝ → ℕ) (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hwll : ∀ᶠ X : ℝ in atTop, (w X : ℝ) ≤ Real.log (Real.log X) / 2)
    (hPel : PelClose χ κ d k η (CdomR9 χ κ η) w (TU1 K κ 2 d k w)) : TransferT1 K κ d k η w :=
  transferT1_of_famPel K κ hadm χ hχ d k hd hk hkd η hη w hw hWlog hwll _
    (famPseudo_TU1_r8c K κ hadm χ hχ d k hk hkd η hη w hw hWlog hwll) hPel (u1In_TU1 K κ 2 d k w)

/-- **Open node (r9d residual)**: `lem:transfer-T1` Steps 3–4 (paper l.343–345). For every
admissible `K, κ`, admissible `χ`, `d ≥ 2`, `η > 0` there is a slowly growing `w` (the paper takes
`w ≤ w_TZ`, l.355, so `w` is chosen here, after `κ`) such that for every `1 ≤ k ≤ d` there is a
test family `T` (slot `k` containing the `U¹_{q[L_3]}` duals) against which `μ - 1` is
pseudorandom (`FamPseudo`; for the box-dual part this needs [TZ18, Thm 2.6/Prop 3.4]) and which
controls the Peluse operator (`PelClose`; needs [TZ18, Thm 4.4, Prop 3.3, Cor 3.9] and Step 4). -/
def ModelResidual : Prop :=
  ∀ (K : KappaData) (κ : ℝ), K.Admissible κ → ∀ χ : ℝ → ℝ, ChiAdm χ →
    ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, 0 < η → ∃ w : ℝ → ℕ,
      Tendsto w atTop atTop ∧ (∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) ∧
      (∀ᶠ X : ℝ in atTop, (w X : ℝ) ≤ Real.log (Real.log X) / 2) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ d →
        ∃ T : TestFam, FamPseudo χ κ d k η w T ∧ PelClose χ κ d k η (CdomR9 χ κ η) w T ∧
          U1In K κ 2 d k w T

/-- An admissible weight exists (elementary; open here). -/
def ChiExists : Prop := ∃ χ : ℝ → ℝ, ChiAdm χ

/-- `w := wCap` (`W ≤ (log log X)^{1/100}`) satisfies the three growth conditions. -/
theorem wCap_props :
    Tendsto wCap atTop atTop ∧
      (∀ᶠ X : ℝ in atTop, (primorial (wCap X) : ℝ) ≤ Real.log X) ∧
      (∀ᶠ X : ℝ in atTop, (wCap X : ℝ) ≤ Real.log (Real.log X) / 2) := by
  have hll : Tendsto (fun X : ℝ => Real.log (Real.log X)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have key : ∀ᶠ X : ℝ in atTop, (primorial (wCap X) : ℝ) ≤ Real.log (Real.log X) / 2 ∧
      Real.log (Real.log X) ≤ Real.log X := by
    filter_upwards [wCap_spec, hll.eventually_ge_atTop 4,
      tendsto_log_atTop.eventually_gt_atTop 0] with X h1 h2 h3
    refine ⟨h1.trans ?_, ?_⟩
    · set t := Real.log (Real.log X)
      have ht1 : (1 : ℝ) ≤ t := by linarith
      have hs : t ^ (1 / 100 : ℝ) ≤ t ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
      have hsq : t ^ (1 / 2 : ℝ) = Real.sqrt t := (Real.sqrt_eq_rpow t).symm
      have h4 : 2 * Real.sqrt t ≤ t := by
        have hs0 := Real.sqrt_nonneg t
        have hss : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
        have : 2 ≤ Real.sqrt t := by
          rw [show (2 : ℝ) = Real.sqrt 4 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt h2
        nlinarith
      linarith
    · exact (Real.log_le_sub_one_of_pos h3).trans (by linarith)
  refine ⟨tendsto_wCap, ?_, ?_⟩
  · filter_upwards [key, hll.eventually_ge_atTop 0] with X h h0
    linarith [h.1, h.2]
  · filter_upwards [key] with X h
    exact (show (wCap X : ℝ) ≤ primorial (wCap X) by exact_mod_cast le_primorial_self).trans h.1

/-- **`R15ChildrenST`, CONDITIONAL** on `ModelResidual` and `ChiExists` (SecondMoment from
seat r8c's `R8c.r8Node`, PROVED with no Input). -/
theorem r15ChildrenST_of (hR : ModelResidual) (hχ : ChiExists) :
    H4P.HL.E.H0d5.R15ChildrenST := by
  obtain ⟨χ, hχ⟩ := hχ
  intro d hd η hη _hηd e Bb
  let K : KappaData := ⟨2, 0, 0, (Bb : ℝ), max e 0, 1, le_rfl, Nat.cast_nonneg _, le_max_right _ _,
    one_pos⟩
  have hadm : K.Admissible K.kappa := K.kappa_admissible
  obtain ⟨w, hwt, hWlog, hwll, hT⟩ := hR K K.kappa hadm χ hχ d hd η hη
  refine ⟨K, le_max_left _ _, le_rfl, K.kappa, hadm, w, hwt, hWlog, fun k hk => ?_⟩
  rw [mem_Icc] at hk
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  set κm : ℝ := (32 * ((d : ℝ) + 2))⁻¹ with hκm
  have hκm0 : 0 < κm := by positivity
  have hκm1 : κm ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set Cc : ℝ := 2 + (d + (Bb : ℝ) + 1) with hCc
  have hCcκ : Cc ≤ Cc / κm := le_div_self (by positivity) hκm0 hκm1
  have hB0 : (0 : ℝ) ≤ Bb := Nat.cast_nonneg _
  have hnode := R8c.r8Node hadm hd hk.1 hk.2 hη hκm0 le_rfl (by rw [hCc]; linarith)
    (by linarith) (show K.Bpel + 1 ≤ Cc / κm by show (Bb : ℝ) + 1 ≤ _; linarith) hχ hwt hWlog
    hwll
  refine ⟨hnode.second, ?_⟩
  obtain ⟨T, hF, hP, hU⟩ := hT k hk.1 hk.2
  exact transferT1_of_famPel K K.kappa hadm χ hχ d k hd hk.1 hk.2 η hη w hwt hWlog hwll T hF
    hP hU

end H4P.HL.E.R9
