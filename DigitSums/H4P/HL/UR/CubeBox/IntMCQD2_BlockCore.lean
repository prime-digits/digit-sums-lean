import DigitSums.H4P.HL.UR.CubeBox.IntMCQD2_BlockCarry
import DigitSums.H4P.HL.UR.CubeBox.IntMCBlock
import DigitSums.H4.IntQUniformD

/-!
# App. G, d = 2, §8: `BlockDelMCQ` from three d = 2 family nodes (assembly PROVED)

The proof of `claim_block_deletion_core` (INT §8: van der Corput over the `K'` steps, twist removed
by `claim_block_deletion_poly`, then (a) delete, (c) uniform base, (d) density) for the d = 2
corner family, with the d = 2 changes of G3-CORNERS §15.4:

* the block grid is IntQ's (`C2.endpts`, `C2.B`, `C2.v0`, predecessor `H4.IntQ.block_deletion_prev`);
* the **retained** blocks are the `U`-blocks (ending at `C2.B`) of **every** label at path `0`
  (`delQ` deletes all other `(corner, endpoint)` pairs); the retained function `gQ` is their
  product;
* the uniform base is the label-product base `PhiQ` (`IntMCQD2_BlockCarry`) with label offsets
  `σ_ι = ρ_ι − ρ_{lab0}` and the sample's shift parameter `MCQ.phiQ`; its density step
  `phiQ_d` produces the `cfgCube` terminal of `BlockDelMCQ`.

Open d = 2 family nodes (closed `Prop`s; toy falsification in
`d1220-scripts/mcqd2_block_check.py`, `.out`, `mcqd2_block_check2.out`):
* `BDeleteMCQ` — (a): the cube of the digit part `MC.F0F` is within a power of the cube of `gQ`;
* `BUniformMCQ` — (c): the cube of `gQ` against `PhiQ` (same-corner glue of the path-0 labels);
* `BDensityMCQ` — (d): density of `nvec(alphaQ)` under the d = 2 draw law.

PROVED: `bCoreMCQ_of : BDeleteMCQ → BUniformMCQ → BDensityMCQ → BCoreMCQ`,
`blockDelMCQ_of_core : BCoreMCQ → BlockDelMCQ` (via `MC.tmeanP_eq`), `blockDelMCQ_of_parts`.
JY and the endpoint count are the proved IntQ inputs `bJYQUd_holds`, `bKboundQUd_holds`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open H4.Int H4.IntQ
open H4.IntU (withCP ForPU)
open H4.IntQU (RegimeQU regimeQU_and regimeQU_mono bJYQUd_holds bKboundQUd_holds)
open scoped Classical

namespace MQ

section sampleQ

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (ms : MSched ct.H N q)
  (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ)

/-- the factor of the block `(c, v)` on the IntQ grid: digits `[prev v, v)` of
`(mF c + aF c y) mod Q`, signed. -/
noncomputable def phiFQ (ε : (Fin q → Bool) → ℕ) (γ ℓ : ℝ) (p : MC.Cor N q × ℕ) : ℤ → ℂ :=
  fun y => MC.sgnF ε p.1 (H4.Spec.e (γ * ((Nat.digits ct.b ((((MC.mF ct m ρ ms x M u t t' p.1
    + MC.aF ct m ρ ms x M u t t' p.1 * y) % (ct.Q : ℤ)).toNat % ct.b ^ p.2)
      / ct.b ^ block_deletion_prev ct ℓ p.2)).sum : ℝ)))

/-- the retained function: the product over labels of the path-0 `U`-blocks. -/
noncomputable def gQ (ε : (Fin q → Bool) → ℕ) (γ ℓ : ℝ) : ℤ → ℂ := fun y =>
  ∏ ι : Fin q → Bool, phiFQ ct m ρ ms x M u t t' ε γ ℓ (((fun _ => false), ι), C2.B ct) y

/-- the deleted blocks: all `(corner, endpoint)` except the path-0 `U`-blocks. -/
noncomputable def delQ (ℓ : ℝ) : Finset (MC.Cor N q × ℕ) :=
  ((Finset.univ : Finset (MC.Cor N q)) ×ˢ C2.endpts ct ℓ).filter
    (fun p => ¬ (p.1.1 = (fun _ => false) ∧ p.2 = C2.B ct))

noncomputable def stepsQ (ℓ : ℝ) (D : ℕ) : List (Option (MC.Cor N q × ℕ)) :=
  ((delQ ct (N := N) (q := q) ℓ).toList.map some) ++ List.replicate (D + 2) none

noncomputable def KQ (ℓ : ℝ) (D : ℕ) : ℕ := (stepsQ ct (N := N) (q := q) ℓ D).length

/-- the draw set of one step (INT §8 ¶1 on the IntQ grid, at the corner's slope). -/
noncomputable def TstepQ (ℓ ϱ : ℝ) : Option (MC.Cor N q × ℕ) → Finset ℤ
  | none => (Finset.range ct.J).image (fun τ : ℕ => (τ : ℤ))
  | some p =>
    if p.2 = C2.v0 ct ℓ then
      ((Finset.range ct.J).filter (fun τ => ct.b ^ C2.v0 ct ℓ ∣ τ)).image (fun τ : ℕ => (τ : ℤ))
    else
      ((Finset.range ct.J).filter (fun τ : ℕ =>
        H4.dist1 ((MC.aF ct m ρ ms x M u t t' p.1 : ℝ) * τ / (ct.b : ℝ) ^ p.2)
          ≤ (ct.L ℓ : ℝ) ^ (-1 - ϱ) / 10)).image (fun τ : ℕ => (τ : ℤ))

noncomputable def TQ (ℓ ϱ : ℝ) (D : ℕ) : Fin (KQ ct (N := N) (q := q) ℓ D) → Finset ℤ :=
  fun i => TstepQ ct m ρ ms x M u t t' ℓ ϱ ((stepsQ ct ℓ D).get i)

noncomputable def πQ (ℓ ϱ : ℝ) (D : ℕ) : Fin (KQ ct (N := N) (q := q) ℓ D) → ℤ → ℝ :=
  fun i τ => if τ ∈ TQ ct m ρ ms x M u t t' ℓ ϱ D i then
    ((TQ ct m ρ ms x M u t t' ℓ ϱ D i).card : ℝ)⁻¹ else 0

/-- projected directions `α_i = a_{(0, lab0)} h_i / U`, `U = b^{C2.B}`. -/
noncomputable def alphaQ {K : ℕ} (h : Fin K → ℤ) : Fin K → ℝ :=
  fun i => (MC.aF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ) * h i / (ct.b : ℝ) ^ C2.B ct

theorem KQ_ge (ℓ : ℝ) (D : ℕ) : D + 2 ≤ KQ ct (N := N) (q := q) ℓ D := by
  unfold KQ stepsQ; simp

theorem KQ_le (ℓ : ℝ) (D : ℕ) :
    KQ ct (N := N) (q := q) ℓ D ≤ 2 ^ N * 2 ^ q * (C2.endpts ct ℓ).card + D + 2 := by
  unfold KQ stepsQ delQ
  simp only [List.length_append, List.length_map, Finset.length_toList, List.length_replicate]
  have h1 := Finset.card_filter_le ((Finset.univ : Finset (MC.Cor N q)) ×ˢ C2.endpts ct ℓ)
    (fun p => ¬ (p.1.1 = (fun _ => false) ∧ p.2 = C2.B ct))
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin] at h1
  omega

theorem TstepQ_zero (ℓ ϱ : ℝ) (hJ : 1 ≤ ct.J) (st : Option (MC.Cor N q × ℕ)) :
    (0 : ℤ) ∈ TstepQ ct m ρ ms x M u t t' ℓ ϱ st := by
  rcases st with _ | ⟨c, v⟩
  · simp only [TstepQ, Finset.mem_image, Finset.mem_range]
    exact ⟨0, by omega, rfl⟩
  · simp only [TstepQ]
    split_ifs
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact ⟨0, ⟨by omega, dvd_zero _⟩, rfl⟩
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      refine ⟨0, ⟨by omega, ?_⟩, rfl⟩
      simp only [Nat.cast_zero, mul_zero, zero_div]
      have : H4.dist1 0 = 0 := by simp [H4.dist1]
      rw [this]; positivity

theorem TstepQ_bound (ℓ ϱ : ℝ) (st : Option (MC.Cor N q × ℕ)) :
    ∀ τ ∈ TstepQ ct m ρ ms x M u t t' ℓ ϱ st, |τ| ≤ ct.J := by
  intro τ hτ
  rcases st with _ | ⟨c, v⟩
  · simp only [TstepQ, Finset.mem_image, Finset.mem_range] at hτ
    obtain ⟨n, hn, rfl⟩ := hτ; simp; omega
  · simp only [TstepQ] at hτ
    split_ifs at hτ
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hτ
      obtain ⟨n, ⟨hn, _⟩, rfl⟩ := hτ; simp; omega
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hτ
      obtain ⟨n, ⟨hn, _⟩, rfl⟩ := hτ; simp; omega

theorem πQ_nonneg (ℓ ϱ : ℝ) (D : ℕ) (i) (τ : ℤ) :
    0 ≤ πQ ct m ρ ms x M u t t' ℓ ϱ D i τ := by
  unfold πQ; split_ifs <;> positivity

theorem πQ_sum (ℓ ϱ : ℝ) (D : ℕ) (hJ : 1 ≤ ct.J) (i) :
    ∑ τ ∈ TQ ct m ρ ms x M u t t' ℓ ϱ D i, πQ ct m ρ ms x M u t t' ℓ ϱ D i τ = 1 := by
  have hne : (0 : ℤ) ∈ TQ ct m ρ ms x M u t t' ℓ ϱ D i :=
    TstepQ_zero ct m ρ ms x M u t t' ℓ ϱ hJ _
  have hc : ((TQ ct m ρ ms x M u t t' ℓ ϱ D i).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨0, hne⟩).ne'
  unfold πQ
  rw [Finset.sum_congr rfl (fun τ hτ => if_pos hτ), Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ hc]

end sampleQ

end MQ

/-! ### The three d = 2 family nodes of §8 -/

/-- (a) at d = 2 (OPEN): every block except the path-0 `U`-blocks is deleted. -/
def BDeleteMCQ (b : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ϱ : ℝ, 0 < ϱ → ϱ < 1 / 10 → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b 2 pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ,
    ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox ms.s, ∀ t' ∈ (cts ν).tbox ms.s, MCQ.pass9Q (cts ν) m ρ ms ℓ x M u t t' →
    ∀ τ ∈ Fintype.piFinset (MQ.TQ (cts ν) m ρ ms x M u t t' ℓ ϱ D),
    ∀ τ' ∈ Fintype.piFinset (MQ.TQ (cts ν) m ρ ms x M u t t' ℓ ϱ D),
      ‖H4.avg (cts ν).Y (claim_block_deletion_cube _ (τ - τ')
          (MC.F0F (cts ν) m ρ ms x M u t t' ε γ))‖
        ≤ ‖H4.avg (cts ν).Y (claim_block_deletion_cube _ (τ - τ')
            (MQ.gQ (cts ν) m ρ ms x M u t t' ε γ ℓ))‖ + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- (c) at d = 2 (OPEN): the label product of the path-0 `U`-blocks against the label-product
uniform base, shift parameter `MCQ.phiQ`, offsets `σ_ι = ρ_ι − ρ_{lab0}`. -/
def BUniformMCQ (b : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ϱ : ℝ, 0 < ϱ → ϱ < 1 / 10 → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b 2 pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ → ∀ ε : (Fin q → Bool) → ℕ,
    ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox ms.s, ∀ t' ∈ (cts ν).tbox ms.s, MCQ.pass9Q (cts ν) m ρ ms ℓ x M u t t' →
    ∀ τ ∈ Fintype.piFinset (MQ.TQ (cts ν) m ρ ms x M u t t' ℓ ϱ D),
    ∀ τ' ∈ Fintype.piFinset (MQ.TQ (cts ν) m ρ ms x M u t t' ℓ ϱ D),
      ‖H4.avg (cts ν).Y (claim_block_deletion_cube _ (τ - τ')
          (MQ.gQ (cts ν) m ρ ms x M u t t' ε γ ℓ))‖
        ≤ ‖PhiQ b γ ((cts ν).lexp ℓ) _ (fun ι => ρ ι - ρ (lab0 q)) ε
            (MCQ.phiQ (cts ν) m ρ ms ℓ x M u t t')
            (MQ.alphaQ (cts ν) m ρ ms x M u t t' (τ - τ'))‖ + C * ((b : ℝ) ^ ν) ^ (-c)))

/-- (d) at d = 2 (OPEN): density of the projected directions (no saving). -/
def BDensityMCQ (b : ℕ) (D q : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ϱ : ℝ, 0 < ϱ → ϱ < 1 / 10 → ∃ η : ℝ, 0 < η ∧
    ForPU b 2 pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
    ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox ms.s, ∀ t' ∈ (cts ν).tbox ms.s, MCQ.pass9Q (cts ν) m ρ ms ℓ x M u t t' →
    ∀ n : Fin (MQ.KQ (cts ν) (N := N) (q := q) ℓ D) → ZMod (b ^ (cts ν).lexp ℓ),
      claim_block_deletion_E (MQ.TQ (cts ν) m ρ ms x M u t t' ℓ ϱ D)
          (MQ.πQ (cts ν) m ρ ms x M u t t' ℓ ϱ D)
          (fun h => if claim_block_deletion_nvec b ((cts ν).lexp ℓ) _
              (MQ.alphaQ (cts ν) m ρ ms x M u t t' h) = n then 1 else 0)
        ≤ C * ((cts ν).L ℓ : ℝ) ^ ((MQ.KQ (cts ν) (N := N) (q := q) ℓ D : ℝ) * ϱ) *
            ((b ^ (cts ν).lexp ℓ : ℕ) : ℝ)⁻¹ ^ (MQ.KQ (cts ν) (N := N) (q := q) ℓ D)))

/-- the d = 2 family form of `claim_block_deletion_core`. -/
def BCoreMCQ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∃ Kmax : ℕ, ∀ ϱ : ℝ, 0 < ϱ → ϱ < 1 / 10 → ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b 2 pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
      ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
        (cts ν).SchedOK ms.s →
        ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
        ∀ t ∈ (cts ν).tbox ms.s, ∀ t' ∈ (cts ν).tbox ms.s,
          MCQ.pass9Q (cts ν) m ρ ms ℓ x M u t t' →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            ‖H4.avg (cts ν).Y (MC.FF (cts ν) m ρ ms x M u t t' ε γ Rp)‖ ^ (2 ^ K')
              ≤ C * ((cts ν).L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) *
                  ∑ κ : (Fin K' → Bool) → (Fin q → Bool) → Fin (K' + 2),
                    cfgCube b hb γ ((cts ν).lexp ℓ) K' (fun ι => ρ ι - ρ (lab0 q)) ε
                      (MCQ.phiQ (cts ν) m ρ ms ℓ x M u t t') (fun ω ι => (κ ω ι : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c)))

set_option maxHeartbeats 2000000 in
/-- **PROVED** (conditional on `BDeleteMCQ`, `BUniformMCQ`, `BDensityMCQ`): the proof of
`claim_block_deletion_core` for the d = 2 family (port of `IntMC.bCoreMC_of`, terminal via
`phiQ_d`). -/
theorem bCoreMCQ_of (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ)
    (hDel : BDeleteMCQ b γ D q) (hUni : BUniformMCQ b γ D q) (hDen : BDensityMCQ b D q) :
    BCoreMCQ b hb γ D q := by
  refine regimeQU_mono (regimeQU_and hDel (regimeQU_and hUni (regimeQU_and hDen
    (regimeQU_and (bJYQUd_holds b hb 2 rfl) (bKboundQUd_holds b hb 2 rfl))))) ?_
  rintro pr ⟨⟨ℓa, hℓa, HA⟩, ⟨ℓu, hℓu, HU⟩, ⟨ℓd, hℓd, HD⟩, ⟨cJ, hcJ, HJ0⟩, HK⟩
  refine ⟨min (min ℓa ℓu) ℓd, lt_min (lt_min hℓa hℓu) hℓd, fun ℓ hℓ hℓ' Nmax => ?_⟩
  have hℓa' : ℓ < ℓa := lt_of_lt_of_le hℓ' (le_trans (min_le_left _ _) (min_le_left _ _))
  have hℓu' : ℓ < ℓu := lt_of_lt_of_le hℓ' (le_trans (min_le_left _ _) (min_le_right _ _))
  have hℓd' : ℓ < ℓd := lt_of_lt_of_le hℓ' (min_le_right _ _)
  obtain ⟨E0, HK0⟩ := HK ℓ hℓ
  refine ⟨2 ^ Nmax * 2 ^ q * E0 + D + 2, fun ϱ hϱ hϱ' => ?_⟩
  obtain ⟨ca, hca, ηa, hηa, HA0⟩ := HA ℓ hℓ hℓa' Nmax ϱ hϱ hϱ'
  obtain ⟨cu, hcu, ηu, hηu, HU0⟩ := HU ℓ hℓ hℓu' Nmax ϱ hϱ hϱ'
  obtain ⟨ηd, hηd, HD0⟩ := HD ℓ hℓ hℓd' Nmax ϱ hϱ hϱ'
  set Kmax := 2 ^ Nmax * 2 ^ q * E0 + D + 2 with hKmax
  set c := min cJ (min ca cu) with hc
  have hc0 : 0 < c := lt_min hcJ (lt_min hca hcu)
  set η := min ηa (min ηu ηd) with hηdef
  have hη : 0 < η := lt_min hηa (lt_min hηu hηd)
  refine ⟨c, hc0, η, hη, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨CJ, hCJ, νJ, HJ⟩ := HJ0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νK, HK'⟩ := HK0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Ca, hCa, νa, HA'⟩ := HA0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cu, hCu, νu, HU'⟩ := HU0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cd, hCd, νd, HD'⟩ := HD0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ)), by positivity,
    max (max νJ νK) (max νa (max νu νd)), ?_⟩
  intro ν hν
  have hνJ : νJ ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνa : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνu : νu ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνd : νd ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  intro Rp hRp m ρ hF ε N hN ms hs x hx M hM u hu t ht t' ht' hp
  have hb1' : 1 ≤ b := by omega
  have hFa : FamOK b ν ηa m ρ := famOK_mono hb1' (min_le_left _ _) hF
  have hFu : FamOK b ν ηu m ρ :=
    famOK_mono hb1' ((min_le_right _ _).trans (min_le_left _ _)) hF
  have hFd : FamOK b ν ηd m ρ :=
    famOK_mono hb1' ((min_le_right _ _).trans (min_le_right _ _)) hF
  obtain ⟨hJ1, hJY'⟩ := HJ ν hνJ
  have hE0 := HK' ν hνK
  set K' := MQ.KQ ct (N := N) (q := q) ℓ D with hK'
  have hK1 : D + 2 ≤ K' := MQ.KQ_ge ct ℓ D
  have hKle : K' ≤ Kmax := by
    have h1 := MQ.KQ_le ct (N := N) (q := q) ℓ D
    have h2 : 2 ^ N * 2 ^ q * (C2.endpts ct ℓ).card ≤ 2 ^ Nmax * 2 ^ q * E0 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) le_rfl) hE0
    omega
  refine ⟨K', by omega, hKle, ?_⟩
  set T := MQ.TQ ct m ρ ms x M u t t' ℓ ϱ D with hT
  set π := MQ.πQ ct m ρ ms x M u t t' ℓ ϱ D with hπ
  have hπ0 : ∀ i τ, 0 ≤ π i τ := MQ.πQ_nonneg ct m ρ ms x M u t t' ℓ ϱ D
  have hπ1 : ∀ i, ∑ τ ∈ T i, π i τ = 1 := MQ.πQ_sum ct m ρ ms x M u t t' ℓ ϱ D hJ1
  have hTb : ∀ i, ∀ τ ∈ T i, |τ| ≤ ct.J := fun i =>
    MQ.TstepQ_bound ct m ρ ms x M u t t' ℓ ϱ _
  have hJleY : ct.J ≤ ct.Y := Nat.sqrt_le_self _
  have hY1 : 1 ≤ ct.Y := le_trans hJ1 hJleY
  set F := MC.FF ct m ρ ms x M u t t' ε γ Rp with hF'
  set F0 := MC.F0F ct m ρ ms x M u t t' ε γ with hF0
  set g := MQ.gQ ct m ρ ms x M u t t' ε γ ℓ with hg
  set σ : (Fin q → Bool) → ℤ := fun ι => ρ ι - ρ (lab0 q) with hσ
  set φ := MCQ.phiQ ct m ρ ms ℓ x M u t t' with hφ
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  -- (vdC)
  have hvdc := claim_block_deletion_vdc ct.Y hY1 ct.J K' T π hπ0 hπ1 hTb F
    (MC.FF_norm ct m ρ ms x M u t t' ε γ Rp)
  -- (b) polynomial phase
  have hdeg : (claim_block_deletion_Spoly ct ms.s x M u t t' Rp).degree < K' := by
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    have := (claim_block_deletion_Spoly_deg ct ms.s x M u t t' Rp).trans hRp
    exact_mod_cast (show (claim_block_deletion_Spoly ct ms.s x M u t t' Rp).natDegree < K' by
      omega)
  have hFe : F = fun y : ℤ =>
      H4.Spec.e ((claim_block_deletion_Spoly ct ms.s x M u t t' Rp).eval (y : ℝ)) * F0 y :=
    funext fun y => MC.FF_eq ct m ρ ms x M u t t' ε γ Rp y
  have hpoly : ∀ h, claim_block_deletion_cube K' h F = claim_block_deletion_cube K' h F0 := by
    intro h; rw [hFe]; exact claim_block_deletion_poly K' h _ hdeg F0
  have h1 : claim_block_deletion_E T π (fun h => ‖H4.avg ct.Y (claim_block_deletion_cube K' h F)‖)
      = claim_block_deletion_E T π
          (fun h => ‖H4.avg ct.Y (claim_block_deletion_cube K' h F0)‖) := by
    simp only [hpoly]
  -- (a)
  have h2 : claim_block_deletion_E T π
        (fun h => ‖H4.avg ct.Y (claim_block_deletion_cube K' h F0)‖)
      ≤ claim_block_deletion_E T π (fun h => ‖H4.avg ct.Y (claim_block_deletion_cube K' h g)‖)
        + Ca * X ^ (-ca) := by
    rw [← claim_block_deletion_E_const T π hπ1]
    exact claim_block_deletion_E_mono T π hπ0 _ _ fun τ hτ τ' hτ' =>
      HA' ν hνa m ρ hFa ε N hN ms hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  -- (c)
  have h3 : claim_block_deletion_E T π
        (fun h => ‖H4.avg ct.Y (claim_block_deletion_cube K' h g)‖)
      ≤ claim_block_deletion_E T π (fun h => ‖PhiQ b γ (ct.lexp ℓ) K' σ ε φ
          (MQ.alphaQ ct m ρ ms x M u t t' h)‖) + Cu * X ^ (-cu) := by
    rw [← claim_block_deletion_E_const T π hπ1]
    exact claim_block_deletion_E_mono T π hπ0 _ _ fun τ hτ τ' hτ' =>
      HU' ν hνu m ρ hFu ε N hN ms hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  -- (d)
  have : NeZero (b ^ ct.lexp ℓ) := ⟨pow_ne_zero _ (by omega)⟩
  have h4 := phiQ_d b hb γ (ct.lexp ℓ) K' σ ε φ T π hπ0
    (MQ.alphaQ ct m ρ ms x M u t t') (Cd * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ))
    (HD' ν hνd m ρ hFd N hN ms hs x hx M hM u hu t ht t' ht' hp)
  -- errors
  have hr0 : (0 : ℝ) ≤ (ct.J : ℝ) / ct.Y := by positivity
  have hr1 : (ct.J : ℝ) / ct.Y ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hY1)]; exact_mod_cast hJleY
  have herr : 2 ^ K' * (6 * (ct.J : ℝ) / ct.Y + 4 * ((ct.J : ℝ) / ct.Y) ^ 2)
      ≤ 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) := by
    have e1 : 6 * (ct.J : ℝ) / ct.Y + 4 * ((ct.J : ℝ) / ct.Y) ^ 2 ≤ 10 * ((ct.J : ℝ) / ct.Y) := by
      rw [mul_div_assoc]; nlinarith
    have e2 : (2 : ℝ) ^ K' ≤ 2 ^ Kmax := pow_le_pow_right₀ (by norm_num) hKle
    calc _ ≤ (2 : ℝ) ^ Kmax * (10 * ((ct.J : ℝ) / ct.Y)) :=
          mul_le_mul e2 e1 (by positivity) (by positivity)
      _ ≤ 2 ^ Kmax * (10 * (CJ * X ^ (-cJ))) := by gcongr
      _ = _ := by ring
  have hXc : ∀ c' : ℝ, c ≤ c' → X ^ (-c') ≤ X ^ (-c) := fun c' h =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXa := hXc ca (le_trans (min_le_right _ _) (min_le_left _ _))
  have hXu := hXc cu (le_trans (min_le_right _ _) (min_le_right _ _))
  have hXJ := hXc cJ (min_le_left _ _)
  have hSig : 0 ≤ (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) *
      ∑ κ : (Fin K' → Bool) → (Fin q → Bool) → Fin (K' + 2),
        cfgCube b hb γ (ct.lexp ℓ) K' σ ε φ (fun ω ι => (κ ω ι : ℕ)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun κ _ =>
      cfgCube_nonneg b hb γ _ _ _ _ _ _)
  have hXp : 0 ≤ X ^ (-c) := by positivity
  have k1 : Ca * X ^ (-ca) ≤ Ca * X ^ (-c) := mul_le_mul_of_nonneg_left hXa hCa
  have k2 : Cu * X ^ (-cu) ≤ Cu * X ^ (-c) := mul_le_mul_of_nonneg_left hXu hCu
  have k3 : 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) ≤ 2 ^ Kmax * (10 * CJ) * X ^ (-c) :=
    mul_le_mul_of_nonneg_left hXJ (by positivity)
  have k4 : Cd * ((ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) *
      ∑ κ : (Fin K' → Bool) → (Fin q → Bool) → Fin (K' + 2),
        cfgCube b hb γ (ct.lexp ℓ) K' σ ε φ (fun ω ι => (κ ω ι : ℕ))) ≤
      (Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ))) * ((ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) *
        ∑ κ : (Fin K' → Bool) → (Fin q → Bool) → Fin (K' + 2),
          cfgCube b hb γ (ct.lexp ℓ) K' σ ε φ (fun ω ι => (κ ω ι : ℕ))) :=
    mul_le_mul_of_nonneg_right
      (by linarith [show 0 ≤ Ca + Cu + 2 ^ Kmax * (10 * CJ) by positivity]) hSig
  have k5 : (Ca + Cu + 2 ^ Kmax * (10 * CJ)) * X ^ (-c) ≤
      (Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ))) * X ^ (-c) :=
    mul_le_mul_of_nonneg_right (by linarith) hXp
  rw [h1] at hvdc
  calc ‖H4.avg ct.Y F‖ ^ (2 ^ K')
      ≤ Cd * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ϱ) *
          ∑ κ : (Fin K' → Bool) → (Fin q → Bool) → Fin (K' + 2),
            cfgCube b hb γ (ct.lexp ℓ) K' σ ε φ (fun ω ι => (κ ω ι : ℕ))
        + Ca * X ^ (-ca) + Cu * X ^ (-cu) + 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) := by linarith
    _ ≤ _ := by nlinarith

/-- **PROVED** (from `BCoreMCQ`): `BlockDelMCQ` (`tmeanP = ‖avg_Y FF‖`, `MC.tmeanP_eq`). -/
theorem blockDelMCQ_of_core (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ)
    (hC : BCoreMCQ b hb γ D q) : BlockDelMCQ b hb γ D q := by
  refine regimeQU_mono hC ?_
  intro pr h
  obtain ⟨ℓ0, hℓ0, H⟩ := h
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨Kmax, H2⟩ := H ℓ hℓ hℓ' Nmax
  refine ⟨Kmax, fun ϱ hϱ hϱ' => ?_⟩
  obtain ⟨c, hc, η, hη, H3⟩ := H2 ϱ hϱ hϱ'
  refine ⟨c, hc, η, hη, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, H4⟩ := H3 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C, hC, ν0, fun ν hν Rp hRp m ρ hF ε N hN ms hs x hx M hM u hu t ht t' ht' hp => ?_⟩
  rw [MC.tmeanP_eq _ m ρ ms x M u t t' hb]
  exact H4 ν hν Rp hRp m ρ hF ε N hN ms hs x hx M hM u hu t ht t' ht' hp

/-- **PROVED**: the three d = 2 family nodes of §8 give `BlockDelMCQ`. -/
theorem blockDelMCQ_of_parts (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ)
    (hDel : BDeleteMCQ b γ D q) (hUni : BUniformMCQ b γ D q) (hDen : BDensityMCQ b D q) :
    BlockDelMCQ b hb γ D q :=
  blockDelMCQ_of_core b hb γ D q (bCoreMCQ_of b hb γ D q hDel hUni hDen)

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.bCoreMCQ_of
#print axioms H4P.HL.UR.DC.IntMCQD2.blockDelMCQ_of_core
#print axioms H4P.HL.UR.DC.IntMCQD2.blockDelMCQ_of_parts
