import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import DigitSums.Intake.R10947.Hypotheses
import DigitSums.Intake.R10947.MACCorner
import DigitSums.Intake.Q12343.Hypotheses
import DigitSums.Intake.Q12360.SeatUDischarge
import DigitSums.Intake.Q12360.Bridge

/-! # Intake R10947: vacuity audit of the repaired hypotheses, and the link to Q12360

R10947 is a blind repair of Q12343 (`LEAN-H1-MAC`). Its `Hypotheses.lean` differs from Q12343's
ONLY in `NebentypusKuznetsovLitInputs`, which now takes the envelope `E_main` as a parameter.
`SpectralLargeSieve*LitInputs`, `SeatUVarReductionInput` and `BoundULitInput` are unchanged.

Findings proved here (all std axioms):

* `seatU_trivial`, `macCorner_seatU_trivial`: `SeatUVarReductionInput` is still inhabited with
  `closed := True` (in `Hypotheses` and in the duplicate in `MACCorner`), so R10947's M_AC
  corollary `seatU_closes_MAC_below_two_fifths` is about an unconstrained predicate.
* `kuznetsov_inhabited_every_V`: for EVERY `V` there is an `E_main` with
  `NebentypusKuznetsovLitInputs V E_main θ_ex σ`. The repair moved the existential out of the
  structure; no file fixes `E_main`, so the input still has no content until `E_main` is pinned.
* `kuznetsov_E_zero_forces`, `kuznetsov_not_nonempty_one_zero`: for a FIXED `E_main` the input is
  a real constraint (e.g. `E_main = 0` forces `V ≤ 0`; `V = 1, E_main = 0` is empty).
* `kuznetsov_eps_free`: the `(Q M)^ε` factor is dead: since `C_kuz` does not depend on `ε`, the
  input implies `V ≤ C_kuz · min(1 + M/Q², (1 + H/Q)(M/(HQ))^{2θ}) · E_main` with no `ε`.
* `seatU_of_kuznetsov_q12360`, `seatU_of_sigma_two_q12360`: Q12360's SeatU discharge applies
  unchanged to R10947's (unchanged) `SeatUVarReductionInput`, with `closed := SeatUVarClosed V`,
  from Q12360's own Kuznetsov envelope at every `σ ∈ [3/2, 2]`, i.e. at `σ = 2`.
* `q12360Kuznetsov_of_r10947`, `seatUVarClosed_of_r10947`: R10947's repaired Kuznetsov form
  feeds Q12360's discharge ONLY once `E_main` is pinned to Q12360's envelope divided by the
  prefactor (`E12360`), and only after truncating `V` to `H ≤ M/Q` (R10947 constrains `V` only
  there; Q12360 asks for all `H`). With that pinning it gives `SeatUVarClosed V` on the covered
  region at that `σ`.
* `BoundULitInput` is byte-identical to Q12343's: Q12360 still constructs no term of it.
-/

namespace Intake.R10947.Bridge

open Intake.Q12360.SeatU (SeatUVarClosed)

/-! ## 1. SeatU is still vacuous -/

/-- R10947's `SeatUVarReductionInput` is inhabited with `closed := True`. -/
def seatU_trivial : Intake.R10947.SeatUVarReductionInput where
  closed := fun _ _ _ _ => True
  reduces_to_exponents := by intros; trivial

/-- Same for the duplicate structure in `MACCorner.lean`. -/
def macCorner_seatU_trivial : Intake.R10947.MACCorner.SeatUVarReductionInput where
  closed := fun _ _ _ _ => True
  reduces_to_exponents := by intros; trivial

/-- R10947's M_AC corollary, instantiated at the trivial input, says only `True`. -/
example {θ : ℝ} (h1 : (1 : ℝ) / 3 ≤ θ) (h2 : θ < (2 : ℝ) / 5) :
    macCorner_seatU_trivial.closed θ ((1 - θ) / 2) ((1 - θ) / 2) θ :=
  Intake.R10947.MACCorner.seatU_closes_MAC_below_two_fifths macCorner_seatU_trivial h1 h2

/-- R10947's `SeatUVarReductionInput` and Q12343's are the same structure field for field. -/
def seatU_toQ12343 (S : Intake.R10947.SeatUVarReductionInput) :
    Intake.Q12343.SeatUVarReductionInput where
  closed := S.closed
  reduces_to_exponents := S.reduces_to_exponents

def seatU_ofQ12343 (S : Intake.Q12343.SeatUVarReductionInput) :
    Intake.R10947.SeatUVarReductionInput where
  closed := S.closed
  reduces_to_exponents := S.reduces_to_exponents

def macCornerSeatU_of (S : Intake.R10947.SeatUVarReductionInput) :
    Intake.R10947.MACCorner.SeatUVarReductionInput where
  closed := S.closed
  reduces_to_exponents := S.reduces_to_exponents

/-! ## 2. The repaired Kuznetsov input: vacuous over `E_main`, contentful for fixed `E_main` -/

/-- The exceptional prefactor `min (1 + M/Q²) ((1 + H/Q) (M/(HQ))^{2θ})`. -/
noncomputable def Pmin (θ_ex Q H M : ℝ) : ℝ :=
  min (1 + M / Q ^ 2) ((1 + H / Q) * (M / (H * Q)) ^ (2 * θ_ex))

lemma Pmin_pos {θ_ex Q H M : ℝ} (hQ : 0 < Q) (hH : 0 < H) (hM : 0 < M) :
    0 < Pmin θ_ex Q H M := by
  unfold Pmin
  apply lt_min
  · positivity
  · have : 0 < M / (H * Q) := by positivity
    have := Real.rpow_pos_of_pos this (2 * θ_ex)
    positivity

/-- For EVERY `V`, the repaired input is inhabited by a suitable `E_main`. -/
theorem kuznetsov_inhabited_every_V (V : ℝ → ℝ → ℝ → ℝ) {θ_ex σ : ℝ}
    (hθ : 0 ≤ θ_ex) (hσ₁ : (3 : ℝ) / 2 ≤ σ) (hσ₂ : σ ≤ 2) :
    ∃ E_main : ℝ → ℝ → ℝ → ℝ → ℝ,
      Nonempty (Intake.R10947.NebentypusKuznetsovLitInputs V E_main θ_ex σ) := by
  refine ⟨fun Q H M _ => max 0 (V Q H M) / Pmin θ_ex Q H M, ⟨?_⟩⟩
  exact
    { hθ_ex := hθ
      hσ_lo := hσ₁
      hσ_hi := hσ₂
      C_kuz := 1
      hC_kuz := one_pos
      hE_main_nonneg := by
        intro Q H M hQ hH hM
        have := Pmin_pos (θ_ex := θ_ex) (by linarith : (0:ℝ) < Q) (by linarith : (0:ℝ) < H)
          (by linarith : (0:ℝ) < M)
        exact div_nonneg (le_max_left _ _) this.le
      kuznetsov_split := by
        intro Q H M ε hQ hH hM _ _
        have hP := Pmin_pos (θ_ex := θ_ex) (by linarith : (0:ℝ) < Q) (by linarith : (0:ℝ) < H)
          (by linarith : (0:ℝ) < M)
        have hpow : 1 ≤ (Q * M) ^ ε := Real.one_le_rpow (by nlinarith) (by linarith)
        refine ⟨Pmin θ_ex Q H M, ?_, min_le_left _ _, min_le_right _ _⟩
        have hcancel : Pmin θ_ex Q H M * (max 0 (V Q H M) / Pmin θ_ex Q H M) = max 0 (V Q H M) := by
          field_simp
        have h0 : 0 ≤ max 0 (V Q H M) := le_max_left _ _
        calc V Q H M ≤ max 0 (V Q H M) := le_max_right _ _
          _ ≤ (Q * M) ^ ε * max 0 (V Q H M) := le_mul_of_one_le_left h0 hpow
          _ = 1 * (Q * M) ^ ε * Pmin θ_ex Q H M * (max 0 (V Q H M) / Pmin θ_ex Q H M) := by
              rw [mul_assoc (1 * (Q * M) ^ ε), hcancel]; ring }

/-- For the fixed envelope `E_main = 0` the input forces `V ≤ 0` on its domain. -/
theorem kuznetsov_E_zero_forces {V : ℝ → ℝ → ℝ → ℝ} {θ_ex σ : ℝ}
    (hk : Intake.R10947.NebentypusKuznetsovLitInputs V (fun _ _ _ _ => 0) θ_ex σ)
    {Q H M : ℝ} (hQ : 1 ≤ Q) (hH : 1 ≤ H) (hM : 1 ≤ M) (hHM : H ≤ M / Q) :
    V Q H M ≤ 0 := by
  obtain ⟨P, hV, -, -⟩ := hk.kuznetsov_split Q H M 1 hQ hH hM hHM one_pos
  simpa using hV

/-- Hence for a fixed `E_main` the input can be empty: `V = 1`, `E_main = 0`. -/
theorem kuznetsov_not_nonempty_one_zero {θ_ex σ : ℝ} :
    ¬ Nonempty (Intake.R10947.NebentypusKuznetsovLitInputs (fun _ _ _ => 1)
      (fun _ _ _ _ => 0) θ_ex σ) := by
  rintro ⟨hk⟩
  have := kuznetsov_E_zero_forces hk (Q := 1) (H := 1) (M := 1) le_rfl le_rfl le_rfl (by norm_num)
  norm_num at this

/-- The `(Q M)^ε` factor is dead: the input gives an `ε`-free bound. -/
theorem kuznetsov_eps_free {V : ℝ → ℝ → ℝ → ℝ} {E_main : ℝ → ℝ → ℝ → ℝ → ℝ} {θ_ex σ : ℝ}
    (hk : Intake.R10947.NebentypusKuznetsovLitInputs V E_main θ_ex σ)
    {Q H M : ℝ} (hQ : 1 ≤ Q) (hH : 1 ≤ H) (hM : 1 ≤ M) (hHM : H ≤ M / Q) :
    V Q H M ≤ hk.C_kuz * Pmin θ_ex Q H M * E_main Q H M σ := by
  have hE := hk.hE_main_nonneg Q H M hQ hH hM
  have hQM : 0 < Q * M := by nlinarith
  have hb : ∀ ε : ℝ, 0 < ε → V Q H M ≤ hk.C_kuz * (Q * M) ^ ε * Pmin θ_ex Q H M * E_main Q H M σ := by
    intro ε hε
    obtain ⟨P, hV, h1, h2⟩ := hk.kuznetsov_split Q H M ε hQ hH hM hHM hε
    have hP : P ≤ Pmin θ_ex Q H M := le_min h1 h2
    have hc : 0 ≤ hk.C_kuz * (Q * M) ^ ε := mul_nonneg hk.hC_kuz.le (Real.rpow_nonneg hQM.le ε)
    exact le_trans hV (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP hc) hE)
  have hcont : Filter.Tendsto (fun ε : ℝ => hk.C_kuz * (Q * M) ^ ε * Pmin θ_ex Q H M * E_main Q H M σ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hk.C_kuz * (Q * M) ^ (0:ℝ) * Pmin θ_ex Q H M * E_main Q H M σ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : Continuous (fun ε : ℝ => (Q * M) ^ ε) := Real.continuous_const_rpow (ne_of_gt hQM)
    exact ((this.tendsto 0).const_mul _).mul_const _ |>.mul_const _
  rw [Real.rpow_zero, mul_one] at hcont
  exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun ε hε => hb ε hε)

/-! ## 3. Q12360's SeatU discharge applies unchanged to R10947's `SeatUVarReductionInput` -/

/-- From Q12360's (contentful) Kuznetsov envelope at every `σ ∈ [3/2,2]`. -/
noncomputable def seatU_of_kuznetsov_q12360 {V : ℝ → ℝ → ℝ → ℝ} {θ_ex : ℝ}
    (hk : ∀ σ : ℝ, (3 : ℝ) / 2 ≤ σ → σ ≤ 2 →
      Intake.Q12360.SeatU.NebentypusKuznetsovLitInputs V θ_ex σ) :
    Intake.R10947.SeatUVarReductionInput :=
  seatU_ofQ12343 (Intake.Q12360.Bridge.seatUVarReductionInput_of_kuznetsov hk)

theorem seatU_of_kuznetsov_q12360_closed {V : ℝ → ℝ → ℝ → ℝ} {θ_ex : ℝ}
    (hk : ∀ σ : ℝ, (3 : ℝ) / 2 ≤ σ → σ ≤ 2 →
      Intake.Q12360.SeatU.NebentypusKuznetsovLitInputs V θ_ex σ) :
    (seatU_of_kuznetsov_q12360 hk).closed = SeatUVarClosed V := rfl

/-- Equivalently from the single `σ = 2` envelope. -/
noncomputable def seatU_of_sigma_two_q12360 {V : ℝ → ℝ → ℝ → ℝ} {θ_ex : ℝ}
    (hk2 : Intake.Q12360.SeatU.NebentypusKuznetsovLitInputs V θ_ex 2) :
    Intake.R10947.SeatUVarReductionInput :=
  seatU_ofQ12343 (Intake.Q12360.Bridge.seatUVarReductionInput_of_sigma_two hk2)

/-- R10947's M_AC corollary with the concrete predicate. Through R10947's `SeatUVarReductionInput`
it needs the `σ = 2` envelope; Q12360's own `mac_corner_closed_below_two_fifths` gets the same
conclusion from `σ = 3/2` alone (second statement), so R10947's corollary adds nothing. -/
theorem mac_corner_concrete {V : ℝ → ℝ → ℝ → ℝ} {θ_ex : ℝ}
    (hk2 : Intake.Q12360.SeatU.NebentypusKuznetsovLitInputs V θ_ex 2)
    {θ : ℝ} (h1 : (1 : ℝ) / 3 ≤ θ) (h2 : θ < (2 : ℝ) / 5) :
    SeatUVarClosed V θ ((1 - θ) / 2) ((1 - θ) / 2) θ :=
  Intake.R10947.MACCorner.seatU_closes_MAC_below_two_fifths
    (macCornerSeatU_of (seatU_of_sigma_two_q12360 hk2)) h1 h2

theorem mac_corner_concrete_three_halves {V : ℝ → ℝ → ℝ → ℝ}
    (hk : Intake.Q12360.SeatU.NebentypusKuznetsovLitInputs V Intake.Q12360.SeatU.thetaKS (3 / 2))
    {θ : ℝ} (h1 : (1 : ℝ) / 3 ≤ θ) (h2 : θ < (2 : ℝ) / 5) :
    SeatUVarClosed V θ ((1 - θ) / 2) ((1 - θ) / 2) θ :=
  Intake.Q12360.SeatU.mac_corner_closed_below_two_fifths hk (by linarith) h2

/-! ## 4. R10947's repaired Kuznetsov form feeds Q12360 only with `E_main` pinned -/

/-- Q12360's envelope divided by the prefactor: the `E_main` that makes R10947's form imply
Q12360's. -/
noncomputable def E12360 (θ_ex : ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ := fun Q H M σ =>
  H * M ^ 2 / Q / Pmin θ_ex Q H M + (1 + H / Q) * Q ^ (4 - σ) * M

/-- `V` truncated to the range `H ≤ M/Q` where R10947 constrains it. -/
noncomputable def Vtr (V : ℝ → ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ := fun Q H M =>
  if H ≤ M / Q then V Q H M else 0

theorem seatUVarClosed_Vtr_iff (V : ℝ → ℝ → ℝ → ℝ) (θ α₁ α₂ α₃ : ℝ) :
    SeatUVarClosed (Vtr V) θ α₁ α₂ α₃ ↔ SeatUVarClosed V θ α₁ α₂ α₃ := by
  simp only [SeatUVarClosed, Vtr, le_refl, ite_true]

/-- R10947's input with `E_main := E12360 θ_ex` gives Q12360's input for `Vtr V`. -/
noncomputable def q12360Kuznetsov_of_r10947 {V : ℝ → ℝ → ℝ → ℝ} {θ_ex σ : ℝ}
    (hk : Intake.R10947.NebentypusKuznetsovLitInputs V (E12360 θ_ex) θ_ex σ) :
    Intake.Q12360.SeatU.NebentypusKuznetsovLitInputs (Vtr V) θ_ex σ where
  hσ_lo := hk.hσ_lo
  hσ_hi := hk.hσ_hi
  hθ_nn := hk.hθ_ex
  P_ex := Pmin θ_ex
  P_ex_nonneg := fun Q H M hQ hH hM => (Pmin_pos hQ hH hM).le
  P_ex_zero_loss_bound := fun _ _ _ _ _ _ => min_le_left _ _
  P_ex_ks_bound := fun _ _ _ _ _ _ => min_le_right _ _
  V_kuznetsov_bound := by
    intro ε hε
    refine ⟨hk.C_kuz, hk.hC_kuz, fun Q H M hQ hH hM => ?_⟩
    have hQ0 : 0 < Q := by linarith
    have hH0 : 0 < H := by linarith
    have hM0 : 0 < M := by linarith
    have hP := Pmin_pos (θ_ex := θ_ex) hQ0 hH0 hM0
    have hc : 0 ≤ hk.C_kuz * (Q * M) ^ ε :=
      mul_nonneg hk.hC_kuz.le (Real.rpow_nonneg (by positivity) ε)
    have hR : 0 ≤ H * M ^ 2 / Q + Pmin θ_ex Q H M * (1 + H / Q) * Q ^ (4 - σ) * M := by
      have := Real.rpow_nonneg hQ0.le (4 - σ)
      positivity
    unfold Vtr
    split_ifs with hHM
    · obtain ⟨P, hV, h1, h2⟩ := hk.kuznetsov_split Q H M ε hQ hH hM hHM hε
      have hE := hk.hE_main_nonneg Q H M hQ hH hM
      have hPle : P ≤ Pmin θ_ex Q H M := le_min h1 h2
      have hid : Pmin θ_ex Q H M * E12360 θ_ex Q H M σ =
          H * M ^ 2 / Q + Pmin θ_ex Q H M * (1 + H / Q) * Q ^ (4 - σ) * M := by
        unfold E12360; field_simp
      calc V Q H M ≤ hk.C_kuz * (Q * M) ^ ε * P * E12360 θ_ex Q H M σ := hV
        _ ≤ hk.C_kuz * (Q * M) ^ ε * Pmin θ_ex Q H M * E12360 θ_ex Q H M σ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPle hc) hE
        _ = hk.C_kuz * (Q * M) ^ ε *
              (H * M ^ 2 / Q + Pmin θ_ex Q H M * (1 + H / Q) * Q ^ (4 - σ) * M) := by
            rw [← hid]; ring
    · exact mul_nonneg hc hR

/-- Hence, with `E_main` pinned to `E12360`, R10947's input closes `SeatUVarClosed V` on the
covered region at that `σ`. -/
theorem seatUVarClosed_of_r10947 {V : ℝ → ℝ → ℝ → ℝ} {θ_ex σ : ℝ}
    (hk : Intake.R10947.NebentypusKuznetsovLitInputs V (E12360 θ_ex) θ_ex σ)
    {θ α₁ α₂ α₃ : ℝ} (hθ_pos : 0 < θ) (hθ_half : θ < 1 / 2) (hsum : α₁ + α₂ + α₃ = 1)
    (hα₁_lo : 1 - 2 * θ ≤ α₁) (h12 : α₁ ≤ α₂) (h23 : α₂ ≤ α₃) (h3θ : α₃ ≤ θ)
    (hcond : ((6 - σ) * θ - 1) / 2 < α₃) :
    SeatUVarClosed V θ α₁ α₂ α₃ :=
  (seatUVarClosed_Vtr_iff V θ α₁ α₂ α₃).mp
    (Intake.Q12360.SeatU.seatU_var_closed_of_kuznetsov (q12360Kuznetsov_of_r10947 hk)
      hθ_pos hθ_half hsum hα₁_lo h12 h23 h3θ hcond)

/-- And R10947's `SeatUVarReductionInput` with the concrete predicate, from the pinned input at
every `σ ∈ [3/2, 2]`. -/
noncomputable def seatU_of_r10947_pinned {V : ℝ → ℝ → ℝ → ℝ} {θ_ex : ℝ}
    (hk : ∀ σ : ℝ, (3 : ℝ) / 2 ≤ σ → σ ≤ 2 →
      Intake.R10947.NebentypusKuznetsovLitInputs V (E12360 θ_ex) θ_ex σ) :
    Intake.R10947.SeatUVarReductionInput where
  closed := SeatUVarClosed V
  reduces_to_exponents := by
    intro θ σ α₁ α₂ α₃ hθ₁ hθ₂ hσ₁ hσ₂ h1 h12 h23 h3 hsum _ _ hcond
    exact seatUVarClosed_of_r10947 (hk σ hσ₁ hσ₂) (by linarith) hθ₂ hsum h1 h12 h23 h3 hcond

end Intake.R10947.Bridge

#print axioms Intake.R10947.Bridge.seatU_trivial
#print axioms Intake.R10947.Bridge.kuznetsov_inhabited_every_V
#print axioms Intake.R10947.Bridge.kuznetsov_not_nonempty_one_zero
#print axioms Intake.R10947.Bridge.kuznetsov_eps_free
#print axioms Intake.R10947.Bridge.seatU_of_sigma_two_q12360
#print axioms Intake.R10947.Bridge.mac_corner_concrete
#print axioms Intake.R10947.Bridge.mac_corner_concrete_three_halves
#print axioms Intake.R10947.Bridge.q12360Kuznetsov_of_r10947
#print axioms Intake.R10947.Bridge.seatUVarClosed_of_r10947
#print axioms Intake.R10947.Bridge.seatU_of_r10947_pinned
#print axioms Intake.R10947.MACCorner.seatU_closes_MAC_below_two_fifths
#print axioms Intake.R10947.MACCorner.homothetic_surjective_onto_uncovered
