import DigitSums.Intake.Q12390.SpecAdapter
import DigitSums.Intake.Q12390.Spec.H4Q

/-! # Intake Q12390: statement check against the REAL definitions

Every theorem of `Intake.Q12390.SpecAdapter` restated with fully qualified names of the real
constants: `Spec.D34.*`, `Spec.H4S.*`, `Spec.H4T.*` (vendored verbatim frozen-statement files, see
`DigitSums/Intake/Q12390/Spec/`), `Intake.Q12344.*` (delivery Q12344) and
`H4P.HL.UR.DC.IntMCQD2.Q12275.*` (tree). No local copy of any of them is involved.

NOTE: none of these is a frozen *statement* (`Spec.*.thm_*`, `Spec.H4S.thm_cw_sharp`,
`Spec.H4Q.q*`, `Spec.H4T.thm_*`/`cor_*`); they are bridge identities and inequalities whose
statements use the frozen *definitions*. -/

open scoped BigOperators

namespace Intake.Q12390.Check

open Intake.Q12390.SpecAdapter (kappaAuto2 kappaAuto3)

-- the frozen helper definitions agree across the four Spec files
example : Spec.H4Q.FreqOK = Spec.D34.FreqOK := rfl
example : Spec.H4Q.digitSum = Spec.D34.digitSum := rfl
example : Spec.H4Q.ePhase = Spec.D34.ePhase := rfl
example : Spec.H4T.digitSum = Spec.D34.digitSum := rfl
example : Spec.H4T.ePhase = Spec.D34.ePhase := rfl

theorem freqOK_iff_H4T : ∀ (g : ℕ) (γ : ℝ), Spec.D34.FreqOK g γ ↔ Spec.H4T.FreqOK g γ :=
  SpecAdapter.freqOK_iff_H4T
theorem freqOK_iff_H4Q_H4T : ∀ (g : ℕ) (γ : ℝ), Spec.H4Q.FreqOK g γ ↔ Spec.H4T.FreqOK g γ :=
  SpecAdapter.freqOK_iff_H4T
theorem freqOK_iff_distInt_pos : ∀ (g : ℕ) (γ : ℝ),
    Spec.D34.FreqOK g γ ↔ 0 < Spec.D34.distInt (((g : ℝ) - 1) * γ) :=
  SpecAdapter.freqOK_iff_distInt_pos
theorem q12275_sb_eq_spec_digitSum : ∀ g n : ℕ,
    H4P.HL.UR.DC.IntMCQD2.Q12275.sb g (n : ℤ) = Spec.D34.digitSum g n :=
  SpecAdapter.q12275_sb_eq_spec_digitSum
theorem q12344_digitSum_eq_spec_mod : ∀ (g : ℕ), 2 ≤ g → ∀ W n : ℕ,
    Intake.Q12344.CarryAutocorr.digitSum g W n = Spec.D34.digitSum g (n % g ^ W) :=
  SpecAdapter.q12344_digitSum_eq_spec_mod
theorem q12344_digitSum_eq_spec_of_lt : ∀ (g : ℕ), 2 ≤ g → ∀ W n : ℕ, n < g ^ W →
    Intake.Q12344.CarryAutocorr.digitSum g W n = Spec.D34.digitSum g n :=
  SpecAdapter.q12344_digitSum_eq_spec_of_lt
theorem q12275_phi_eq_norm_spec_phiG : ∀ (g : ℕ) (γ θ : ℝ),
    H4P.HL.UR.DC.IntMCQD2.Q12275.phi g γ θ = ‖Spec.H4S.phiG g (γ - θ)‖ :=
  SpecAdapter.q12275_phi_eq_norm_spec_phiG
theorem spec_ruelleOp_eq_sum_q12275_phi : ∀ (g : ℕ) (γ : ℝ) (f : ℝ → ℝ) (x : ℝ),
    Spec.H4S.ruelleOp g γ f x = ∑ a ∈ Finset.range g,
      H4P.HL.UR.DC.IntMCQD2.Q12275.phi g γ ((x + (a : ℝ)) / (g : ℝ)) * f ((x + (a : ℝ)) / (g : ℝ)) :=
  SpecAdapter.spec_ruelleOp_eq_sum_q12275_phi
theorem q12344_gHat_eq_q12275_fourierCoeff : ∀ (g : ℕ), 2 ≤ g → ∀ (γ : ℝ) (W t : ℕ),
    Intake.Q12344.CarryAutocorr.gHat g γ W t = H4P.HL.UR.DC.IntMCQD2.Q12275.fourierCoeff g γ W t :=
  SpecAdapter.q12344_gHat_eq_q12275_fourierCoeff
theorem q12344_ruelleW_eq_norm_spec_phiG_sq : ∀ (g : ℕ), 1 ≤ g → ∀ (r : ℕ) (t : ℝ),
    Intake.Q12344.LinearLMS.ruelleW g r t = ‖Spec.H4S.phiG g ((t + (r : ℝ)) / (g : ℝ))‖ ^ 2 :=
  SpecAdapter.q12344_ruelleW_eq_norm_spec_phiG_sq
theorem lambda2_pos : ∀ (b : ℕ), 2 ≤ b → ∀ γ : ℝ, 0 < Intake.Q12344.CarryAutocorr.lambda2 b γ :=
  SpecAdapter.lambda2_pos
theorem lambda3_pos : ∀ (b : ℕ), 2 ≤ b → ∀ γ : ℝ, 0 < Intake.Q12344.CarryAutocorr.lambda3 b γ :=
  SpecAdapter.lambda3_pos
theorem lambda2_lt_lambda3_lt_one_spec : ∀ (b : ℕ), 2 ≤ b → ∀ γ : ℝ, Spec.D34.FreqOK b γ →
    0 < Intake.Q12344.CarryAutocorr.lambda2 b γ ∧
      Intake.Q12344.CarryAutocorr.lambda2 b γ < Intake.Q12344.CarryAutocorr.lambda3 b γ ∧
      Intake.Q12344.CarryAutocorr.lambda3 b γ < 1 :=
  SpecAdapter.lambda2_lt_lambda3_lt_one_spec
theorem kappaAuto3_pos : ∀ (b : ℕ), 2 ≤ b → ∀ γ : ℝ, Spec.D34.FreqOK b γ → 0 < kappaAuto3 b γ :=
  SpecAdapter.kappaAuto3_pos
theorem kappaAuto2_pos : ∀ (b : ℕ), 2 ≤ b → ∀ γ : ℝ, Spec.D34.FreqOK b γ → 0 < kappaAuto2 b γ :=
  SpecAdapter.kappaAuto2_pos
theorem kappaAuto2_gt_factor_kappaAuto3 : ∀ (b : ℕ), 2 ≤ b → ∀ γ : ℝ, Spec.D34.FreqOK b γ →
    ((3 : ℝ) / 2) * (b : ℝ) * kappaAuto3 b γ < kappaAuto2 b γ :=
  SpecAdapter.kappaAuto2_gt_factor_kappaAuto3
theorem eta0Max2_gt_factor_eta0Max3 : ∀ (b : ℕ), 2 ≤ b → ∀ γ : ℝ, Spec.D34.FreqOK b γ →
    ∀ {θ₀ β : ℝ}, 0 < θ₀ → 1 / 2 < β →
    ((3 : ℝ) / 2) * (b : ℝ) * Intake.Q12344.TypeIAndBarriers.eta0Max θ₀ (kappaAuto3 b γ) β <
      Intake.Q12344.TypeIAndBarriers.eta0Max θ₀ (kappaAuto2 b γ) β :=
  SpecAdapter.eta0Max2_gt_factor_eta0Max3
theorem eta0Max2_pos : ∀ (b : ℕ), 2 ≤ b → ∀ γ : ℝ, Spec.D34.FreqOK b γ →
    ∀ {θ₀ η₁ β : ℝ}, 0 < θ₀ → 0 ≤ η₁ → Intake.Q12344.TypeIAndBarriers.beta0 η₁ < β →
    0 < Intake.Q12344.TypeIAndBarriers.eta0Max θ₀ (kappaAuto2 b γ) β :=
  SpecAdapter.eta0Max2_pos
theorem typeI_net_saving_upgrade : ∀ (b : ℕ), 2 ≤ b → ∀ γ : ℝ, Spec.D34.FreqOK b γ →
    ∀ {θ₀ β η₀ : ℝ}, 0 < θ₀ → 1 / 2 < β →
    η₀ < Intake.Q12344.TypeIAndBarriers.eta0Max θ₀ (kappaAuto2 b γ) β →
    0 < (1 / 2) * (θ₀ * kappaAuto2 b γ * (β - 1 / 2) - 10 * η₀) ∧
    (1 / 2) * (θ₀ * kappaAuto3 b γ * (β - 1 / 2) - 10 * η₀) +
      (1 / 2) * θ₀ * (((3 : ℝ) / 2) * (b : ℝ) - 1) * kappaAuto3 b γ * (β - 1 / 2) <
      (1 / 2) * (θ₀ * kappaAuto2 b γ * (β - 1 / 2) - 10 * η₀) :=
  SpecAdapter.typeI_net_saving_upgrade
theorem typeI_newly_opened_strip_nonempty : ∀ (b : ℕ), 2 ≤ b → ∀ γ : ℝ, Spec.D34.FreqOK b γ →
    ∀ {θ₀ β : ℝ}, 0 < θ₀ → 1 / 2 < β →
    ∃ η₀ : ℝ,
      Intake.Q12344.TypeIAndBarriers.eta0Max θ₀ (kappaAuto3 b γ) β < η₀ ∧
      η₀ < Intake.Q12344.TypeIAndBarriers.eta0Max θ₀ (kappaAuto2 b γ) β ∧
      0 < (1 / 2) * (θ₀ * kappaAuto2 b γ * (β - 1 / 2) - 10 * η₀) ∧
      (1 / 2) * (θ₀ * kappaAuto3 b γ * (β - 1 / 2) - 10 * η₀) < 0 :=
  SpecAdapter.typeI_newly_opened_strip_nonempty
theorem two_mul_distInt_le_abs_sin_pi : ∀ x : ℝ,
    2 * Spec.D34.distInt x ≤ |Real.sin (Real.pi * x)| :=
  SpecAdapter.two_mul_distInt_le_abs_sin_pi
theorem kappaAuto2_gt_distInt_sq_bound : ∀ (b : ℕ), 2 ≤ b → ∀ γ : ℝ, Spec.D34.FreqOK b γ →
    8 * ((b : ℝ) - 1) * (Spec.D34.distInt (((b : ℝ) - 1) * γ)) ^ 2 /
      ((b : ℝ) ^ 4 * ((b : ℝ) + 1) * Real.log (b : ℝ)) < kappaAuto2 b γ :=
  SpecAdapter.kappaAuto2_gt_distInt_sq_bound
theorem eta0Max2_gt_distInt_sq_bound : ∀ (b : ℕ), 2 ≤ b → ∀ γ : ℝ, Spec.D34.FreqOK b γ →
    ∀ {θ₀ β : ℝ}, 0 < θ₀ → 1 / 2 < β →
    (4 / 5 : ℝ) * θ₀ * (β - 1 / 2) * ((b : ℝ) - 1) * (Spec.D34.distInt (((b : ℝ) - 1) * γ)) ^ 2 /
      ((b : ℝ) ^ 4 * ((b : ℝ) + 1) * Real.log (b : ℝ)) <
    Intake.Q12344.TypeIAndBarriers.eta0Max θ₀ (kappaAuto2 b γ) β :=
  SpecAdapter.eta0Max2_gt_distInt_sq_bound
theorem hasDerivAt_norm_spec_phiG_sq : ∀ (b : ℕ), 1 ≤ b → ∀ (r : ℕ) (t : ℝ),
    HasDerivAt (fun x => ‖Spec.H4S.phiG b ((x + (r : ℝ)) / (b : ℝ))‖ ^ 2)
      (Intake.Q12344.LinearLMS.ruelleWDeriv b r t) t :=
  SpecAdapter.hasDerivAt_norm_spec_phiG_sq
theorem abs_deriv_norm_spec_phiG_sq_le : ∀ (b : ℕ), 2 ≤ b → ∀ (r : ℕ) (t : ℝ),
    |Intake.Q12344.LinearLMS.ruelleWDeriv b r t| ≤
      2 * Real.pi * ((b : ℝ) ^ 2 - 1) / (3 * (b : ℝ) ^ 2) :=
  SpecAdapter.abs_deriv_norm_spec_phiG_sq_le
theorem spec_parseval_q12275_fourierCoeff : ∀ (b : ℕ), 2 ≤ b → ∀ (γ : ℝ) (W : ℕ),
    ∑ t ∈ Finset.range (b ^ W), ‖H4P.HL.UR.DC.IntMCQD2.Q12275.fourierCoeff b γ W t‖ ^ 2 = 1 :=
  SpecAdapter.spec_parseval_q12275_fourierCoeff

end Intake.Q12390.Check

#print axioms Intake.Q12390.Check.freqOK_iff_H4T
#print axioms Intake.Q12390.Check.freqOK_iff_H4Q_H4T
#print axioms Intake.Q12390.Check.freqOK_iff_distInt_pos
#print axioms Intake.Q12390.Check.q12275_sb_eq_spec_digitSum
#print axioms Intake.Q12390.Check.q12344_digitSum_eq_spec_mod
#print axioms Intake.Q12390.Check.q12344_digitSum_eq_spec_of_lt
#print axioms Intake.Q12390.Check.q12275_phi_eq_norm_spec_phiG
#print axioms Intake.Q12390.Check.spec_ruelleOp_eq_sum_q12275_phi
#print axioms Intake.Q12390.Check.q12344_gHat_eq_q12275_fourierCoeff
#print axioms Intake.Q12390.Check.q12344_ruelleW_eq_norm_spec_phiG_sq
#print axioms Intake.Q12390.Check.lambda2_pos
#print axioms Intake.Q12390.Check.lambda3_pos
#print axioms Intake.Q12390.Check.lambda2_lt_lambda3_lt_one_spec
#print axioms Intake.Q12390.Check.kappaAuto3_pos
#print axioms Intake.Q12390.Check.kappaAuto2_pos
#print axioms Intake.Q12390.Check.kappaAuto2_gt_factor_kappaAuto3
#print axioms Intake.Q12390.Check.eta0Max2_gt_factor_eta0Max3
#print axioms Intake.Q12390.Check.eta0Max2_pos
#print axioms Intake.Q12390.Check.typeI_net_saving_upgrade
#print axioms Intake.Q12390.Check.typeI_newly_opened_strip_nonempty
#print axioms Intake.Q12390.Check.two_mul_distInt_le_abs_sin_pi
#print axioms Intake.Q12390.Check.kappaAuto2_gt_distInt_sq_bound
#print axioms Intake.Q12390.Check.eta0Max2_gt_distInt_sq_bound
#print axioms Intake.Q12390.Check.hasDerivAt_norm_spec_phiG_sq
#print axioms Intake.Q12390.Check.abs_deriv_norm_spec_phiG_sq_le
#print axioms Intake.Q12390.Check.spec_parseval_q12275_fourierCoeff
