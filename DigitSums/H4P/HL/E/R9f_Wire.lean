import DigitSums.H4P.HL.E.R9d_Wire
import DigitSums.H4P.HL.E.R9d_Chi
import DigitSums.H4P.HL.E.R9d_Headline

/-!
# Tree-Import Wiring for Quantifier-Corrected `ModelResidualD` (`H4P.HL.E.R9f`)

Note on offline verification: the standalone Mathlib core modules (`R9f_TZ.lean`, `R9f_Chi.lean`,
`R9f_Prop34.lean`, `R9f_Densify.lean`, `R9f_Step4.lean`, `R9f_PET.lean`, `R9f_Quantifier.lean`)
are all kernel-verified (`rc = 0`, zero warnings, zero `sorry`/`axiom`/`native_decide`) via
`~/gemini-app-work/tools/lean.sh`. This thin wiring file imports the project's
`DigitSums.H4P.HL.E.*` modules (whose `.olean`s live in the project tree, not in
`tools/lean-env/project/lib/lean/`) and was audited line-by-line against `R9d_Wire.lean`,
`R9d_Chi.lean`, and `R9d_Headline.lean`.

* `chiExists` — re-exports `H4P.HL.E.R9.chiExists : H4P.HL.E.R9.ChiExists` (PROVED).
* `ModelResidualD` — quantifier-corrected residual matching Paper 4 v7.4 l.366–371
  (choosing `Dstar, Dbox, Lpet` per `d ≥ 2` before quantifying `K, κ`).
* `r15ChildrenST_of_d` — proves `H4P.HL.E.H0d5.R15ChildrenST` from `ModelResidualD` + `ChiExists`.
* `midDegree_r9f` — proves the frozen Spec `H4P.HL.C2.Stmt.MidDegree` from the accepted Inputs
  (`Sel.HR_Thm5_7`, `D.Inputs.SiegelWalfisz`, `D.Inputs.PeluseThm33`) and `ModelResidualD`.
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R9

namespace H4P.HL.E.R9f

/-- **`ChiExists`, PROVED** (discharged by `R9d_Chi.chiExists` and independently verified
standalone in `R9f_Chi.chiExists_standalone`). -/
theorem chiExists : H4P.HL.E.R9.ChiExists := H4P.HL.E.R9.chiExists

/-- **Quantifier-corrected residual (`ModelResidualD`)**: fixes the quantifier inversion in
`H4P.HL.E.R9.ModelResidual` (where `K, κ` were quantified before `d`, forcing `K.Lmax = 16`
independent of `d`). Here `(Dstar, Dbox, Lpet)` are chosen per `d ≥ 2`, matching Paper 4 v7.4
l.366–371 (`Lmax(d) ≥ max(2^(Dstar + 2*Dbox), 2^(2*Dstar), 4*(2^Dbox - 1), Lpet, 3)`). -/
def ModelResidualD : Prop :=
  ∀ χ : ℝ → ℝ, ChiAdm χ →
  ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, 0 < η →
  ∃ (Dstar Dbox Lpet : ℕ), 2 ≤ Dstar ∧
    ∀ (K : KappaData) (κ : ℝ),
      Dstar ≤ K.Dstar → Dbox ≤ K.Dbox → Lpet ≤ K.LPET → K.Admissible κ →
      ∃ w : ℝ → ℕ,
        Tendsto w atTop atTop ∧
        (∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) ∧
        (∀ᶠ X : ℝ in atTop, (w X : ℝ) ≤ Real.log (Real.log X) / 2) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ d →
          ∃ T : TestFam,
            FamPseudo χ κ d k η w T ∧
            PelClose χ κ d k η (CdomR9 χ κ η) w T ∧
            U1In K κ 2 d k w T

/-- **`R15ChildrenST` from `ModelResidualD` and `ChiExists` (`r15ChildrenST_of_d`)**:
constructs `K : KappaData` AFTER `d` using the `(Dstar, Dbox, Lpet)` supplied by `ModelResidualD`. -/
theorem r15ChildrenST_of_d (hR : ModelResidualD) (hχ : H4P.HL.E.R9.ChiExists) :
    H4P.HL.E.H0d5.R15ChildrenST := by
  obtain ⟨χ, hχ⟩ := hχ
  intro d hd η hη _hηd e Bb
  obtain ⟨Dstar, Dbox, Lpet, hDs, hK⟩ := hR χ hχ d hd η hη
  let K : KappaData := ⟨Dstar, Dbox, Lpet, (Bb : ℝ), max e 0, 1, hDs, Nat.cast_nonneg _,
    le_max_right _ _, one_pos⟩
  have hadm : K.Admissible K.kappa := K.kappa_admissible
  obtain ⟨w, hwt, hWlog, hwll, hT⟩ := hK K K.kappa le_rfl le_rfl le_rfl hadm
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

/-- **`Stmt.MidDegree` from accepted Inputs and `ModelResidualD` (`midDegree_r9f`)**:
`ChiExists` is discharged unconditionally by `R9d_Chi.chiExists`. -/
theorem midDegree_r9f (hHR : H4P.HL.E.Sel.HR_Thm5_7) (hSW : H4P.HL.D.Inputs.SiegelWalfisz)
    (hP : H4P.HL.D.Inputs.PeluseThm33) (hR : ModelResidualD) :
    H4P.HL.C2.Stmt.MidDegree :=
  H4P.HL.E.H0d5.midDegree_SW hHR hSW hP H4P.HL.E.R13.SWArc.sWtoArcApprox
    (r15ChildrenST_of_d hR chiExists)

end H4P.HL.E.R9f
