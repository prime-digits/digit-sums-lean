import DigitSums.H4P.HL.UR.CubeBox.NR1Loc
import DigitSums.H4P.HL.UR.CubeBox.NR1Sched

/-!
# NR1Place: placing the Fejér coordinates on the free coordinates of the PL schedule

* `fejer_to_laws` (generic): `q'` uniform coordinates on `[0, J)` sit at the top indices of any law
  vector `T, π` on `Fin K'` whose coordinates `≥ i₀` are uniform on `[0, J)` (`i₀ + q' ≤ K'`); the
  other `K' - q'` coordinates are added by monotonicity (`mono_iter`):
  `(E_{Fejér^{q'}} ‖avg_Y cube g‖)^{2^{K'-q'}} ≤ E_{T,π} ‖avg_Y cube_{K'} g‖ + 2^{K'-q'} errS S Y`.
* `locCube_to_laws`: the same with `locCube q' A Y J` on the left (`NR1Loc.locCube_eq_E`).
* `TfreeJ_eq`: the free draw set of `NR1Sched` is `Ico 0 J`, so `PL.cube_coreUF`'s laws qualify
  for every `q' ≤ D + 1`.
-/

open Finset

namespace H4P.HL.UR.DC.NR1

open H4

local notation "cubeK" => H4.Int.claim_block_deletion_cube
local notation "EE" => H4.Int.claim_block_deletion_E

lemma TfreeJ_eq (b η : ℕ) : H4.PL.TfreeJ b η = Ico (0 : ℤ) (H4.PL.Jη b η) := by
  unfold H4.PL.TfreeJ
  ext x
  simp only [mem_image, mem_range, mem_Ico, one_mul]
  constructor
  · rintro ⟨m, hm, rfl⟩; exact ⟨by positivity, by exact_mod_cast hm⟩
  · rintro ⟨h0, h1⟩; exact ⟨x.toNat, by omega, by omega⟩

/-- **placement** (generic). -/
theorem fejer_to_laws (Y : ℕ) (hY : 1 ≤ Y) (S : ℕ) (g : ℤ → ℂ) (hg : ∀ u, ‖g u‖ ≤ 1)
    (K' i₀ q' J : ℕ) (hJ : 1 ≤ J) (hq : i₀ + q' ≤ K') (T : Fin K' → Finset ℤ) (π : Fin K' → ℤ → ℝ)
    (h0 : ∀ i t, 0 ≤ π i t) (h1 : ∀ i, ∑ t ∈ T i, π i t = 1) (hT : ∀ i, ∀ t ∈ T i, |t| ≤ S)
    (hfree : ∀ i : Fin K', i₀ ≤ (i : ℕ) → T i = Ico (0 : ℤ) J ∧ π i = fun _ => (J : ℝ)⁻¹) :
    (EE (fun _ : Fin q' => Ico (0 : ℤ) J) (fun _ _ => (J : ℝ)⁻¹)
        (fun h => ‖avg Y (cubeK q' h g)‖)) ^ (2 ^ (K' - q')) ≤
      EE T π (fun h => ‖avg Y (cubeK K' h g)‖) + 2 ^ (K' - q') * errS S Y := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  refine mono_iter Y hY S g hg (K' - q') q' K' _ _ T π (by omega) h0 h1 hT
    (fun _ _ => by positivity) (fun i => ?_) (fun j i hji => ?_)
  · rw [sum_const, Int.card_Ico, nsmul_eq_mul]
    simp only [sub_zero, Int.toNat_natCast]
    field_simp
  · exact hfree j (by omega)

/-- **placement for `locCube`**. -/
theorem locCube_to_laws (Y : ℕ) (hY : 1 ≤ Y) (S : ℕ) (A : ℤ → ℂ) (hA : ∀ u, ‖A u‖ ≤ 1)
    (K' i₀ q' J : ℕ) (hJ : 1 ≤ J) (hq : i₀ + q' ≤ K') (T : Fin K' → Finset ℤ) (π : Fin K' → ℤ → ℝ)
    (h0 : ∀ i t, 0 ≤ π i t) (h1 : ∀ i, ∑ t ∈ T i, π i t = 1) (hT : ∀ i, ∀ t ∈ T i, |t| ≤ S)
    (hfree : ∀ i : Fin K', i₀ ≤ (i : ℕ) → T i = Ico (0 : ℤ) J ∧ π i = fun _ => (J : ℝ)⁻¹) :
    (PureDigitCube.locCube q' A Y J) ^ (2 ^ (K' - q')) ≤
      EE T π (fun h => ‖avg Y (cubeK K' h A)‖) + 2 ^ (K' - q') * errS S Y := by
  rw [locCube_eq_E q' A Y J hJ]
  exact fejer_to_laws Y hY S A hA K' i₀ q' J hJ hq T π h0 h1 hT hfree

end H4P.HL.UR.DC.NR1

#print axioms H4P.HL.UR.DC.NR1.TfreeJ_eq
#print axioms H4P.HL.UR.DC.NR1.fejer_to_laws
#print axioms H4P.HL.UR.DC.NR1.locCube_to_laws
#print axioms H4.PL.cube_coreUF
