import DigitSums.H4P.HL.UR.CubeBox.IntMCQD2_BlockDen
import DigitSums.H4P.HL.UR.CubeBox.IntMCQD2_UnifGrid

/-!
# App. G, d = 2, §8 (c): `BUniformMCQ` from the label glue `GlueMCQ` (PROVED)

The uniform step at d = 2 (G3-CORNERS §15.4, NEW ARGUMENT): the retained function `MQ.gQ` is the
product over labels of the path-0 `U`-blocks; the `U`-block of label `ι` at `z` is
`gU((mF_ι + aF_ι z)/U)` (`gQ_eq`, port of `block_deletion_g_eq`).  The open arithmetic input is

* `GlueMCQ` (OPEN; falsify-first `d1220-scripts/mcqd2_glue_check.py`, `.out`): for passing
  samples, for every shift `|s| ≤ K'·2J`, all but a power-small fraction of `y < Y` satisfy, for
  every label `ι`, `⌊L {(mF_ι + aF_ι (y+s))/U}⌋ = ⌊L {θ0 + (y+s)β + σ_ι φ/L}⌋`
  (`θ0 = mF_{(0,lab0)}/U`, `β = aF_{(0,lab0)}/U`, `σ_ι = ρ_ι − ρ_{lab0}`, `φ = MCQ.phiQ`):
  the labels glue at the `U`-block with the constant shift `σ_ι φ/L` (the `y`-drift `κ_ι y/U` and
  the quadratic term `a₂σ_ι²/(QU)` are below `L⁻¹` off a guard set).

Given the glue, the cube of `gQ` along `y` is the cube of `gUQ` along the progression `θ0 + yβ`
off a small set, and `apGridQ` with the first test of `pass9Q` at `(0, lab0)`, `v = B`, compares it
with `PhiQ` (`uniformQ_ct`, port of `block_deletion_uniform_ct`).

PROVED: `gQ_eq`, `uniformQ_ct`, `bUniformMCQ_of_glue : GlueMCQ → BUniformMCQ`, and
**`blockDelMCQ_of_glue : GlueMCQ → BlockDelMCQ`**.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open H4.Int H4.IntQ
open H4.IntU (withCP ForPU)
open H4.IntQU (RegimeQU regimeQU_and regimeQU_mono bJYQUd_holds bKboundQUd_holds
  bLYQUd_holds bBmemQUd_holds bScalesQUd_holds)
open scoped Classical

/-- the glue of the path-0 labels at the `U`-block (OPEN). -/
def GlueMCQ (b : ℕ) (D q : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
    ForPU b 2 pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
    ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
    ∀ x ∈ Finset.Ico (cts ν).Xn (2 * (cts ν).Xn), ∀ M ∈ C2.Mset (cts ν), ∀ u ∈ (cts ν).ubox,
    ∀ t ∈ (cts ν).tbox ms.s, ∀ t' ∈ (cts ν).tbox ms.s, MCQ.pass9Q (cts ν) m ρ ms ℓ x M u t t' →
    ∀ s : ℤ, |s| ≤ (MQ.KQ (cts ν) (N := N) (q := q) ℓ D : ℤ) * (2 * (cts ν).J) →
      ((((Finset.range (cts ν).Y).filter (fun y : ℕ => ∃ ι : Fin q → Bool,
          ⌊(b : ℝ) ^ (cts ν).lexp ℓ * Int.fract
            (((MC.mF (cts ν) m ρ ms x M u t t' ((fun _ => false), ι) : ℝ)
              + (MC.aF (cts ν) m ρ ms x M u t t' ((fun _ => false), ι) : ℝ) * ((y : ℝ) + s))
              / (b : ℝ) ^ C2.B (cts ν))⌋ ≠
          ⌊(b : ℝ) ^ (cts ν).lexp ℓ * Int.fract
            ((MC.mF (cts ν) m ρ ms x M u t t' (MC.cor0 N q) : ℝ) / (b : ℝ) ^ C2.B (cts ν)
              + ((y : ℝ) + s) * ((MC.aF (cts ν) m ρ ms x M u t t' (MC.cor0 N q) : ℝ)
                / (b : ℝ) ^ C2.B (cts ν))
              + ((ρ ι - ρ (lab0 q) : ℤ) : ℝ) * MCQ.phiQ (cts ν) m ρ ms ℓ x M u t t'
                / ((b ^ (cts ν).lexp ℓ : ℕ) : ℝ))⌋)).card : ℕ) : ℝ)
        ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (cts ν).Y))

namespace MQ

section gq

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (ms : MSched ct.H N q)
  (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ)

/-- (PROVED) the `U`-block of label `ι` at path `0` read on the circle (port of
`block_deletion_g_eq`). -/
theorem phiFQ_U_eq (hb : 2 ≤ ct.b) (ε : (Fin q → Bool) → ℕ) (γ ℓ : ℝ) (hlB : ct.lexp ℓ ≤ C2.B ct)
    (hBA : C2.B ct ≤ ct.A) (hprevB : block_deletion_prev ct ℓ (C2.B ct) = C2.B ct - ct.lexp ℓ)
    (ι : Fin q → Bool) (z : ℤ) :
    phiFQ ct m ρ ms x M u t t' ε γ ℓ (((fun _ => false), ι), C2.B ct) z =
      conjPow (ε ι) (claim_block_deletion_gU ct.b γ (ct.lexp ℓ)
        (((MC.mF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ)
          + (MC.aF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ) * z) / (ct.b : ℝ) ^ C2.B ct)) := by
  unfold phiFQ MC.sgnF claim_block_deletion_gU
  have hcp : ∀ w : ℂ, H4.cpow (fun _ : Fin N => false) w = w := fun w => by unfold H4.cpow; simp
  simp only [hcp]
  congr 1
  set Nz : ℤ := MC.mF ct m ρ ms x M u t t' ((fun _ => false), ι)
    + MC.aF ct m ρ ms x M u t t' ((fun _ => false), ι) * z with hNz
  have hNr : ((MC.mF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ)
      + (MC.aF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ) * z) = (Nz : ℝ) := by
    rw [hNz]; push_cast; ring
  rw [hNr]
  have hQ : ((ct.Q : ℕ) : ℤ) = (ct.b : ℤ) ^ ct.A := by unfold Ctx.Q; push_cast; ring
  congr 3
  unfold H4.Spec.sb
  congr 2
  rw [hQ, claim_block_deletion_mod_mod ct.b ct.A (C2.B ct) hb hBA, hprevB]
  set pv := (C2.B ct) - ct.lexp ℓ with hpv
  have hbB : (0 : ℤ) < (ct.b : ℤ) ^ (C2.B ct) := by positivity
  have h0 : 0 ≤ Nz % ((ct.b : ℤ) ^ (C2.B ct)) := Int.emod_nonneg _ hbB.ne'
  have hw : 0 < ct.b ^ pv := pow_pos (by omega) _
  have hfr : Int.fract ((Nz : ℝ) / (ct.b : ℝ) ^ (C2.B ct))
      = ((Nz % ((ct.b ^ (C2.B ct) : ℕ) : ℤ) : ℤ) : ℝ) / ((ct.b ^ (C2.B ct) : ℕ) : ℝ) := by
    have := Int.fract_div_intCast_eq_div_intCast_mod (k := ℝ) (m := Nz) (n := ct.b ^ (C2.B ct))
    push_cast at this ⊢; exact this
  have hsplit : ((ct.b ^ (C2.B ct) : ℕ) : ℝ) = (ct.b : ℝ) ^ ct.lexp ℓ * ((ct.b ^ pv : ℕ) : ℝ) := by
    push_cast; rw [← pow_add]; congr 1; omega
  have hval : (ct.b : ℝ) ^ ct.lexp ℓ * Int.fract ((Nz : ℝ) / (ct.b : ℝ) ^ (C2.B ct))
      = ((Nz % ((ct.b : ℤ) ^ (C2.B ct)) : ℤ) : ℝ) / ((ct.b ^ pv : ℕ) : ℝ) := by
    rw [hfr, hsplit]
    have : (0 : ℝ) < (ct.b : ℝ) ^ ct.lexp ℓ := by positivity
    have : (0 : ℝ) < ((ct.b ^ pv : ℕ) : ℝ) := by exact_mod_cast hw
    push_cast; field_simp
  rw [hval, claim_block_deletion_floor_div _ _ hw]
  have : (((Nz % ((ct.b : ℤ) ^ (C2.B ct))).toNat / ct.b ^ pv : ℕ) : ℤ)
      = (((Nz % ((ct.b : ℤ) ^ (C2.B ct))) / ((ct.b ^ pv : ℕ) : ℤ)).toNat : ℤ) := by
    rw [Int.natCast_div, Int.toNat_of_nonneg h0,
      Int.toNat_of_nonneg (Int.ediv_nonneg h0 (by positivity))]
  exact_mod_cast this

end gq

end MQ


set_option maxHeartbeats 2000000 in
/-- **(c) at d = 2, one sample** (PROVED from the glue): port of `block_deletion_uniform_ct`. -/
theorem uniformQ_ct (ct : Ctx) (hb : 2 ≤ ct.b) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) {N : ℕ}
    (ms : MSched ct.H N q) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ)
    (ε : (Fin q → Bool) → ℕ) (γ ℓ θ : ℝ) (hθ : 0 < θ) (hℓ0 : 0 < ℓ) (hℓ : ℓ ≤ 1 / 100)
    (hLX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.L ℓ : ℝ)) (hYX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.Y : ℝ))
    (hlB : ct.lexp ℓ ≤ C2.B ct) (hBA : C2.B ct ≤ ct.A)
    (hprevB : block_deletion_prev ct ℓ (C2.B ct) = C2.B ct - ct.lexp ℓ)
    (hBE : C2.B ct ∈ C2.endpts ct ℓ) (hp : MCQ.pass9Q ct m ρ ms ℓ x M u t t')
    (K : ℕ) (h : Fin K → ℤ) (hh : ∀ i, |h i| ≤ 2 * ct.J) (Eg : ℝ) (hEg : 0 ≤ Eg)
    (hglue : ∀ s : ℤ, |s| ≤ (K : ℤ) * (2 * ct.J) →
      ((((Finset.range ct.Y).filter (fun y : ℕ => ∃ ι : Fin q → Bool,
          ⌊(ct.b : ℝ) ^ ct.lexp ℓ * Int.fract
            (((MC.mF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ)
              + (MC.aF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ) * ((y : ℝ) + s))
              / (ct.b : ℝ) ^ C2.B ct)⌋ ≠
          ⌊(ct.b : ℝ) ^ ct.lexp ℓ * Int.fract
            ((MC.mF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ) / (ct.b : ℝ) ^ C2.B ct
              + ((y : ℝ) + s) * ((MC.aF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ)
                / (ct.b : ℝ) ^ C2.B ct)
              + ((ρ ι - ρ (lab0 q) : ℤ) : ℝ) * MCQ.phiQ ct m ρ ms ℓ x M u t t'
                / ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ))⌋)).card : ℕ) : ℝ) ≤ Eg * ct.Y) :
    ‖H4.avg ct.Y (claim_block_deletion_cube K h (MQ.gQ ct m ρ ms x M u t t' ε γ ℓ))‖
      ≤ ‖PhiQ ct.b γ (ct.lexp ℓ) K (fun ι => ρ ι - ρ (lab0 q)) ε (MCQ.phiQ ct m ρ ms ℓ x M u t t')
          (MQ.alphaQ ct m ρ ms x M u t t' h)‖
        + 2 ^ q * (2 ^ (K + 1) * 14 * ((ct.b : ℝ) ^ ct.ν) ^ (-(θ / 4))) + 2 * (2 ^ K * Eg) := by
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hb1' : (1 : ℝ) < ct.b := by exact_mod_cast (by omega : 1 < ct.b)
  set X : ℝ := (ct.b : ℝ) ^ ct.ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hXθ0 : 0 < X ^ θ := by positivity
  set Lr : ℝ := (ct.L ℓ : ℝ) with hLr
  have hLrb : Lr = ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) := rfl
  have hL1 : 1 ≤ Lr := le_trans (Real.one_le_rpow hX1 hθ.le) hLX
  have hL0 : 0 < Lr := by linarith
  set Yr : ℝ := (ct.Y : ℝ) with hYr
  have hY1 : 1 ≤ Yr := le_trans (Real.one_le_rpow hX1 hθ.le) hYX
  have hY0 : 0 < Yr := by linarith
  have hYn : 1 ≤ ct.Y := by
    have : (1 : ℝ) ≤ (ct.Y : ℝ) := hY1
    exact_mod_cast this
  set a0 : ℤ := MC.aF ct m ρ ms x M u t t' (MC.cor0 N q) with ha0
  set m0 : ℤ := MC.mF ct m ρ ms x M u t t' (MC.cor0 N q) with hm0
  set U : ℝ := (ct.b : ℝ) ^ (C2.B ct) with hU
  have hU0 : 0 < U := by positivity
  set β : ℝ := (a0 : ℝ) / U with hβ
  set θ0 : ℝ := (m0 : ℝ) / U with hθ0
  set σ : (Fin q → Bool) → ℤ := fun ι => ρ ι - ρ (lab0 q) with hσ
  set φ := MCQ.phiQ ct m ρ ms ℓ x M u t t' with hφ
  set G : ℝ → ℂ := claim_block_deletion_cube K (MQ.alphaQ ct m ρ ms x M u t t' h)
    (gUQ ct.b γ (ct.lexp ℓ) σ ε φ) with hG
  -- the bad set: some vertex shift where the glue fails
  set badS : (Fin K → Bool) → Finset ℕ := fun S => (Finset.range ct.Y).filter (fun y : ℕ =>
    ∃ ι : Fin q → Bool,
      ⌊(ct.b : ℝ) ^ ct.lexp ℓ * Int.fract
        (((MC.mF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ)
          + (MC.aF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ)
            * ((y : ℝ) + ((∑ i, if S i then h i else 0 : ℤ) : ℝ)))
          / (ct.b : ℝ) ^ C2.B ct)⌋ ≠
      ⌊(ct.b : ℝ) ^ ct.lexp ℓ * Int.fract
        ((MC.mF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ) / (ct.b : ℝ) ^ C2.B ct
          + ((y : ℝ) + ((∑ i, if S i then h i else 0 : ℤ) : ℝ))
            * ((MC.aF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ) / (ct.b : ℝ) ^ C2.B ct)
          + ((ρ ι - ρ (lab0 q) : ℤ) : ℝ) * MCQ.phiQ ct m ρ ms ℓ x M u t t'
            / ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ))⌋) with hbadS
  set bad : Finset ℕ := (Finset.univ : Finset (Fin K → Bool)).biUnion badS with hbad
  have hshift : ∀ S : Fin K → Bool, |(∑ i, if S i then h i else 0 : ℤ)| ≤ (K : ℤ) * (2 * ct.J) := by
    intro S
    calc |(∑ i, if S i then h i else 0 : ℤ)| ≤ ∑ i : Fin K, |(if S i then h i else 0 : ℤ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin K, 2 * (ct.J : ℤ) := Finset.sum_le_sum fun i _ => by
          split_ifs
          · exact hh i
          · simp
      _ = (K : ℤ) * (2 * ct.J) := by simp
  have hbadc : (bad.card : ℝ) ≤ (2 ^ K * Eg) * ct.Y := by
    have h1 : bad.card ≤ ∑ S : Fin K → Bool, (badS S).card := Finset.card_biUnion_le
    have h2 : ∀ S : Fin K → Bool, ((badS S).card : ℝ) ≤ Eg * ct.Y := fun S =>
      hglue _ (hshift S)
    calc (bad.card : ℝ) ≤ ∑ S : Fin K → Bool, ((badS S).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ _S : Fin K → Bool, Eg * (ct.Y : ℝ) := Finset.sum_le_sum fun S _ => h2 S
      _ = (2 ^ K * Eg) * ct.Y := by
          simp [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]; ring
  -- off the bad set, the cube of `gQ` is the cube of `gUQ` along the progression
  have hgood : ∀ y : ℕ, y < ct.Y → y ∉ bad →
      claim_block_deletion_cube K h (MQ.gQ ct m ρ ms x M u t t' ε γ ℓ) (y : ℤ)
        = G (θ0 + ((y : ℤ) : ℝ) * β) := by
    intro y hyY hyb
    rw [hG, claim_block_deletion_cube_closed, claim_block_deletion_cube_closed]
    refine Finset.prod_congr rfl fun S _ => ?_
    have hnS : y ∉ badS S := fun hm =>
      hyb (Finset.mem_biUnion.2 ⟨S, Finset.mem_univ _, hm⟩)
    suffices hS : MQ.gQ ct m ρ ms x M u t t' ε γ ℓ ((y : ℤ) + ∑ i, if S i then h i else 0)
        = gUQ ct.b γ (ct.lexp ℓ) σ ε φ (θ0 + ((y : ℤ) : ℝ) * β
            + ∑ i, if S i then MQ.alphaQ ct m ρ ms x M u t t' h i else 0) by rw [hS]
    unfold MQ.gQ gUQ
    refine Finset.prod_congr rfl fun ι _ => ?_
    rw [MQ.phiFQ_U_eq ct m ρ ms x M u t t' hb ε γ ℓ hlB hBA hprevB ι]
    congr 1
    unfold claim_block_deletion_gU
    have hfl : ¬ (⌊(ct.b : ℝ) ^ ct.lexp ℓ * Int.fract
        (((MC.mF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ)
          + (MC.aF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ)
            * ((y : ℝ) + ((∑ i, if S i then h i else 0 : ℤ) : ℝ)))
          / (ct.b : ℝ) ^ C2.B ct)⌋ ≠
      ⌊(ct.b : ℝ) ^ ct.lexp ℓ * Int.fract
        ((MC.mF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ) / (ct.b : ℝ) ^ C2.B ct
          + ((y : ℝ) + ((∑ i, if S i then h i else 0 : ℤ) : ℝ))
            * ((MC.aF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ) / (ct.b : ℝ) ^ C2.B ct)
          + ((ρ ι - ρ (lab0 q) : ℤ) : ℝ) * MCQ.phiQ ct m ρ ms ℓ x M u t t'
            / ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ))⌋) := fun hne =>
      hnS (Finset.mem_filter.2 ⟨Finset.mem_range.2 hyY, ι, hne⟩)
    push_neg at hfl
    have e1 : (((MC.mF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ)
          + (MC.aF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ)
            * (((y : ℤ) + ∑ i, if S i then h i else 0 : ℤ) : ℝ)) / (ct.b : ℝ) ^ C2.B ct)
        = (((MC.mF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ)
          + (MC.aF ct m ρ ms x M u t t' ((fun _ => false), ι) : ℝ)
            * ((y : ℝ) + ((∑ i, if S i then h i else 0 : ℤ) : ℝ)))
          / (ct.b : ℝ) ^ C2.B ct) := by push_cast; ring
    have hs2 : (∑ i, if S i then MQ.alphaQ ct m ρ ms x M u t t' h i else 0)
        = ((∑ i, if S i then h i else 0 : ℤ) : ℝ) * β := by
      rw [hβ]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · simp only [MQ.alphaQ, ha0, hU]; ring
      · simp
    have e2 : θ0 + ((y : ℤ) : ℝ) * β
          + (∑ i, if S i then MQ.alphaQ ct m ρ ms x M u t t' h i else 0)
          + (σ ι : ℝ) * φ / ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ)
        = (MC.mF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ) / (ct.b : ℝ) ^ C2.B ct
          + ((y : ℝ) + ((∑ i, if S i then h i else 0 : ℤ) : ℝ))
            * ((MC.aF ct m ρ ms x M u t t' (MC.cor0 N q) : ℝ) / (ct.b : ℝ) ^ C2.B ct)
          + ((ρ ι - ρ (lab0 q) : ℤ) : ℝ) * MCQ.phiQ ct m ρ ms ℓ x M u t t'
            / ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) := by
      rw [hs2, hθ0, hβ, hm0, ha0, hσ, hφ]; push_cast; ring
    rw [e1, e2, hfl]
  have hAn : ∀ z, ‖claim_block_deletion_cube K h (MQ.gQ ct m ρ ms x M u t t' ε γ ℓ) z‖ ≤ 1 :=
    claim_block_deletion_cube_norm _ h _ fun z => by
      unfold MQ.gQ; rw [norm_prod]
      exact le_of_eq (Finset.prod_eq_one fun ι _ => MQ.norm_phiFQ ct m ρ ms x M u t t' ε γ ℓ _ z)
  have hBn : ∀ z : ℤ, ‖G (θ0 + (z : ℝ) * β)‖ ≤ 1 := fun z =>
    claim_block_deletion_cube_norm' K _ _ (fun w => norm_gUQ ct.b γ (ct.lexp ℓ) σ ε φ w) _
  have hclose := claim_block_deletion_avg_close ct.Y _ (fun z : ℤ => G (θ0 + (z : ℝ) * β))
    hAn hBn bad hgood (2 ^ K * Eg) hbadc (by positivity)
  have havg : H4.avg ct.Y (fun z : ℤ => G (θ0 + (z : ℝ) * β)) =
      ((ct.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range ct.Y, G (θ0 + (y : ℝ) * β) := by
    unfold H4.avg
    rw [H4.Ico_sum_eq_range]
    congr 1
  -- tests (9) at `v = B`, corner `(0, lab0)`
  set H : ℕ := ct.L ℓ ^ 100 with hH
  set δ : ℝ := Yr ^ (-(1 / 4 : ℝ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have htest : ∀ k : ℕ, 1 ≤ k → k ≤ H → δ ≤ H4.dist1 ((k : ℝ) * β) := by
    intro k h1 h2
    have hLc : (1 : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ ct.L ℓ from
      Nat.one_le_pow _ _ (by omega)))
    have h9 := hp 1 (k : ℤ) (by norm_num) (by simpa using hLc) (by simp; omega)
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) (C2.B ct) hBE (fun _ => false)
      (lab0 q)
    have := h9.1
    rw [Int.cast_natCast] at this
    rw [hβ, ← mul_div_assoc]
    exact this
  have hgrid := apGridQ ct.b hb γ (ct.lexp ℓ) K σ ε φ (MQ.alphaQ ct m ρ ms x M u t t' h)
    ct.Y hYn θ0 β H δ hδ0 htest
  have hfin : (Lr ^ 2 + 2 ^ K * Lr) * (8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Yr * δ))
      + 2 ^ (K + 1) / Lr ≤ 2 ^ (K + 1) * 14 * X ^ (-(θ / 4)) := by
    -- `L ≤ Y^ℓ`
    have hLYl : Lr ≤ Yr ^ ℓ := by
      have hlog : 0 ≤ Real.logb ct.b Yr := Real.logb_nonneg hb1' hY1
      rw [hLr]; unfold Ctx.L Ctx.lexp; push_cast
      rw [← Real.rpow_natCast]
      calc (ct.b : ℝ) ^ ((⌊ℓ * Real.logb (ct.b : ℝ) ct.Y⌋₊ : ℕ) : ℝ)
          ≤ (ct.b : ℝ) ^ (ℓ * Real.logb ct.b Yr) :=
            Real.rpow_le_rpow_of_exponent_le hb1 (Nat.floor_le (by positivity))
        _ = Yr ^ ℓ := by
            rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
    set q : ℝ := Yr ^ (1 / 4 : ℝ) with hq
    have hq1 : 1 ≤ q := Real.one_le_rpow hY1 (by norm_num)
    have hq0 : 0 < q := by linarith
    have hYq : Yr = q ^ 4 := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
    have hδq : δ = q⁻¹ := by rw [hδ, Real.rpow_neg hY0.le]
    have hL2 : Lr ^ 2 ≤ q := by
      calc Lr ^ 2 ≤ (Yr ^ ℓ) ^ 2 := pow_le_pow_left₀ hL0.le hLYl 2
        _ = Yr ^ (2 * ℓ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; ring_nf
        _ ≤ q := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    have hlogH : 1 + Real.log H ≤ 5 * q := by
      have hHr : (H : ℝ) = Lr ^ 100 := by rw [hH, hLr]; push_cast; ring
      rw [hHr, Real.log_pow]
      have h1 : Real.log Lr ≤ ℓ * Real.log Yr := by
        have := Real.log_le_log hL0 hLYl
        rwa [Real.log_rpow hY0] at this
      have h2 : Real.log Yr ≤ 4 * q := by
        have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 4 by norm_num)
        rw [hq]; linarith [show Yr ^ (1 / 4 : ℝ) / (1 / 4) = 4 * Yr ^ (1 / 4 : ℝ) by ring]
      have h3 : 0 ≤ Real.log Yr := Real.log_nonneg hY1
      have h4 : ℓ * Real.log Yr ≤ (1 / 100) * Real.log Yr := mul_le_mul_of_nonneg_right hℓ h3
      push_cast
      linarith
    have hD2 : (1 + Real.log H) / (Yr * δ) ≤ 5 / q ^ 2 := by
      rw [hYq, hδq, div_le_div_iff₀ (by positivity) (by positivity)]
      have : q ^ 4 * q⁻¹ = q ^ 3 := by field_simp
      rw [this]
      have := mul_le_mul_of_nonneg_right hlogH (sq_nonneg q)
      nlinarith
    have hD1 : 8 / ((H : ℝ) + 1) ≤ 8 / Lr ^ 3 := by
      have hHr : (H : ℝ) = Lr ^ 100 := by rw [hH, hLr]; push_cast; ring
      rw [hHr]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have : Lr ^ 3 ≤ Lr ^ 100 := pow_le_pow_right₀ hL1 (by norm_num)
      linarith
    have hKpos : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    have hfac : Lr ^ 2 + 2 ^ K * Lr ≤ 2 ^ (K + 1) * Lr ^ 2 := by
      have e : (2 : ℝ) ^ (K + 1) * Lr ^ 2 = 2 ^ K * Lr ^ 2 + 2 ^ K * Lr ^ 2 := by ring
      have h1 : Lr ^ 2 ≤ 2 ^ K * Lr ^ 2 := le_mul_of_one_le_left (by positivity) hKpos
      have h2 : 2 ^ K * Lr ≤ 2 ^ K * Lr ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      linarith
    have hinvL : 1 / Lr ≤ X ^ (-(θ / 4)) := by
      calc 1 / Lr ≤ 1 / X ^ θ := one_div_le_one_div_of_le hXθ0 hLX
        _ = X ^ (-θ) := by rw [Real.rpow_neg hX0.le, one_div]
        _ ≤ X ^ (-(θ / 4)) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hinvq : 1 / q ≤ X ^ (-(θ / 4)) := by
      have : (X ^ θ) ^ (1 / 4 : ℝ) ≤ q := Real.rpow_le_rpow hXθ0.le hYX (by norm_num)
      rw [← Real.rpow_mul hX0.le] at this
      calc 1 / q ≤ 1 / X ^ (θ * (1 / 4)) := one_div_le_one_div_of_le (by positivity) this
        _ = X ^ (-(θ / 4)) := by rw [Real.rpow_neg hX0.le, one_div]; ring_nf
    set Dsc := 8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Yr * δ) with hDsc
    have hDsc0 : 0 ≤ Dsc := by
      have : 0 ≤ Real.log H := Real.log_natCast_nonneg H
      positivity
    have hDle : Dsc ≤ 8 / Lr ^ 3 + 5 / q ^ 2 := by rw [hDsc]; linarith
    have hLq : Lr ^ 2 / q ^ 2 ≤ 1 / q := by
      rw [div_le_div_iff₀ (by positivity) hq0]; nlinarith
    calc (Lr ^ 2 + 2 ^ K * Lr) * Dsc + 2 ^ (K + 1) / Lr
        ≤ 2 ^ (K + 1) * Lr ^ 2 * (8 / Lr ^ 3 + 5 / q ^ 2) + 2 ^ (K + 1) / Lr :=
          add_le_add (mul_le_mul hfac hDle hDsc0 (by positivity)) le_rfl
      _ = 2 ^ (K + 1) * (8 * (1 / Lr) + 5 * (Lr ^ 2 / q ^ 2) + 1 / Lr) := by
          field_simp
          try ring
      _ ≤ 2 ^ (K + 1) * (8 * X ^ (-(θ / 4)) + 5 * (1 / q) + X ^ (-(θ / 4))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 2 ^ (K + 1) * (8 * X ^ (-(θ / 4)) + 5 * X ^ (-(θ / 4)) + X ^ (-(θ / 4))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 ^ (K + 1) * 14 * X ^ (-(θ / 4)) := by ring
  have hDsc0 : 0 ≤ 8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Yr * δ) := by
    have : 0 ≤ Real.log H := Real.log_natCast_nonneg H
    positivity
  have hq1 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have hgrid' : Lr ^ 2 * (8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Yr * δ))
        + 2 ^ K * 2 ^ q * Lr * (2 / Lr ^ 2)
      ≤ 2 ^ q * ((Lr ^ 2 + 2 ^ K * Lr) * (8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Yr * δ))
        + 2 ^ (K + 1) / Lr) := by
    have e : 2 ^ K * 2 ^ q * Lr * (2 / Lr ^ 2) = 2 ^ q * (2 ^ (K + 1) / Lr) := by
      field_simp; ring
    rw [e]
    have h1 : Lr ^ 2 * (8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Yr * δ))
        ≤ 2 ^ q * ((Lr ^ 2 + 2 ^ K * Lr) * (8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Yr * δ))) := by
      have : Lr ^ 2 * (8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Yr * δ))
          ≤ (Lr ^ 2 + 2 ^ K * Lr) * (8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Yr * δ)) :=
        mul_le_mul_of_nonneg_right (by have : 0 ≤ 2 ^ K * Lr := by positivity
                                       linarith) hDsc0
      have h0 : 0 ≤ (Lr ^ 2 + 2 ^ K * Lr) * (8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Yr * δ)) :=
        by positivity
      nlinarith
    nlinarith
  rw [← hLrb] at hgrid
  have hB : ‖H4.avg ct.Y (fun z : ℤ => G (θ0 + (z : ℝ) * β))‖
      ≤ ‖PhiQ ct.b γ (ct.lexp ℓ) K σ ε φ (MQ.alphaQ ct m ρ ms x M u t t' h)‖
        + 2 ^ q * (2 ^ (K + 1) * 14 * X ^ (-(θ / 4))) := by
    rw [havg]
    refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl ?_)
    refine hgrid.trans (hgrid'.trans ?_)
    exact mul_le_mul_of_nonneg_left hfin (by positivity)
  linarith

/-- **`BUniformMCQ` from the glue** (PROVED; port of `bUniformQUd_holds`). -/
theorem bUniformMCQ_of_glue (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) (hG : GlueMCQ b D q) :
    BUniformMCQ b γ D q := by
  refine regimeQU_mono (regimeQU_and hG (regimeQU_and (bLYQUd_holds b hb 2 rfl)
    (regimeQU_and (bScalesQUd_holds b hb 2 rfl) (bKboundQUd_holds b hb 2 rfl)))) ?_
  rintro pr ⟨⟨ℓg, hℓg, HG⟩, hLY, hSc, hK⟩
  refine ⟨min (1 / 100) ℓg, lt_min (by norm_num) hℓg, fun ℓ hℓ hℓ' Nmax ϱ hϱ hϱ' => ?_⟩
  have hℓ1 : ℓ ≤ 1 / 100 := (lt_of_lt_of_le hℓ' (min_le_left _ _)).le
  have hℓg' : ℓ < ℓg := lt_of_lt_of_le hℓ' (min_le_right _ _)
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ (by linarith)
  obtain ⟨E0, HK0⟩ := hK ℓ hℓ
  obtain ⟨cg, hcg, ηg, hηg, HG0⟩ := HG ℓ hℓ hℓg' Nmax
  set Kmax := 2 ^ Nmax * 2 ^ q * E0 + D + 2 with hKmax
  refine ⟨min (θ / 4) cg, lt_min (by positivity) hcg, ηg, hηg, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νS, HS⟩ := hSc P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  obtain ⟨νK, HK⟩ := HK0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cg, hCg, νg, HGs⟩ := HG0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨2 ^ q * (2 ^ (Kmax + 1) * 14) + 2 * (2 ^ Kmax * Cg), by positivity,
    max (max νL νS) (max νK (max νg 200)), ?_⟩
  intro ν hν m ρ hF ε N hN ms hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνS : νS ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνg : νg ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hν200 : 200 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  obtain ⟨hLX, hYX, -, hl1⟩ := HL ν hνL
  obtain ⟨hc, hlν, hB5, hBA⟩ := HS ν hνS
  have hE0 := HK ν hνK
  have hνr : (200 : ℝ) ≤ ν := by exact_mod_cast hν200
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hcB : ⌈(0.01 : ℝ) * Real.logb ct.b ct.Y⌉₊ + ct.lexp ℓ < C2.B ct := by
    have h1 : ((⌈(0.01 : ℝ) * Real.logb ct.b ct.Y⌉₊ + ct.lexp ℓ : ℕ) : ℝ) < C2.B ct := by
      push_cast
      have : ℓ * ν ≤ ν / 100 := by nlinarith
      linarith
    exact_mod_cast h1
  obtain ⟨hlB, hprevB, hBE, -, -⟩ := block_deletion_prev_B ct ℓ hl1 hcB hBA
  have hKle : MQ.KQ ct (N := N) (q := q) ℓ D ≤ Kmax := by
    have := MQ.KQ_le ct (N := N) (q := q) ℓ D
    have h4 : 2 ^ N * 2 ^ q * (C2.endpts ct ℓ).card ≤ 2 ^ Nmax * 2 ^ q * E0 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) le_rfl) hE0
    omega
  have hh : ∀ i, |(τ - τ') i| ≤ 2 * ct.J := by
    intro i
    have h1 := MQ.TstepQ_bound ct m ρ ms x M u t t' ℓ ϱ _ (τ i) (Fintype.mem_piFinset.1 hτ i)
    have h2 := MQ.TstepQ_bound ct m ρ ms x M u t t' ℓ ϱ _ (τ' i) (Fintype.mem_piFinset.1 hτ' i)
    simp only [Pi.sub_apply]
    calc |τ i - τ' i| ≤ |τ i| + |τ' i| := abs_sub _ _
      _ ≤ 2 * ct.J := by linarith
  have hglue := HGs ν hνg m ρ hF N hN ms hs x hx M hM u hu t ht t' ht' hp
  have hu := uniformQ_ct ct hb m ρ ms x M u t t' ε γ ℓ θ hθ hℓ hℓ1 hLX hYX hlB hBA hprevB hBE hp
    _ (τ - τ') hh (Cg * ((b : ℝ) ^ ν) ^ (-cg)) (by positivity) (fun s hs' => by
      have := hglue s hs'
      rw [mul_assoc] at this ⊢
      exact this)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hXc : ∀ c' : ℝ, min (θ / 4) cg ≤ c' → X ^ (-c') ≤ X ^ (-(min (θ / 4) cg)) := fun c' h =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have h1 := hXc (θ / 4) (min_le_left _ _)
  have h2 := hXc cg (min_le_right _ _)
  have hK2 : (2 : ℝ) ^ (MQ.KQ ct (N := N) (q := q) ℓ D + 1) ≤ 2 ^ (Kmax + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hK2' : (2 : ℝ) ^ (MQ.KQ ct (N := N) (q := q) ℓ D) ≤ 2 ^ Kmax :=
    pow_le_pow_right₀ (by norm_num) hKle
  have hXp : 0 ≤ X ^ (-(θ / 4)) := by positivity
  have hXq : 0 ≤ X ^ (-cg) := by positivity
  have k1 : 2 ^ q * (2 ^ (MQ.KQ ct (N := N) (q := q) ℓ D + 1) * 14 * X ^ (-(θ / 4)))
      ≤ 2 ^ q * (2 ^ (Kmax + 1) * 14) * X ^ (-(min (θ / 4) cg)) := by
    have : 2 ^ (MQ.KQ ct (N := N) (q := q) ℓ D + 1) * 14 * X ^ (-(θ / 4))
        ≤ 2 ^ (Kmax + 1) * 14 * X ^ (-(min (θ / 4) cg)) :=
      mul_le_mul (by linarith) h1 hXp (by positivity)
    calc _ ≤ 2 ^ q * (2 ^ (Kmax + 1) * 14 * X ^ (-(min (θ / 4) cg))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have k2 : 2 * (2 ^ (MQ.KQ ct (N := N) (q := q) ℓ D) * (Cg * X ^ (-cg)))
      ≤ 2 * (2 ^ Kmax * Cg) * X ^ (-(min (θ / 4) cg)) := by
    have : 2 ^ (MQ.KQ ct (N := N) (q := q) ℓ D) * (Cg * X ^ (-cg))
        ≤ 2 ^ Kmax * (Cg * X ^ (-(min (θ / 4) cg))) :=
      mul_le_mul hK2' (mul_le_mul_of_nonneg_left h2 hCg) (by positivity) (by positivity)
    nlinarith
  have hfinal : 2 ^ q * (2 ^ (MQ.KQ ct (N := N) (q := q) ℓ D + 1) * 14 * X ^ (-(θ / 4)))
      + 2 * (2 ^ (MQ.KQ ct (N := N) (q := q) ℓ D) * (Cg * X ^ (-cg)))
      ≤ (2 ^ q * (2 ^ (Kmax + 1) * 14) + 2 * (2 ^ Kmax * Cg)) * X ^ (-(min (θ / 4) cg)) := by
    nlinarith [k1, k2]
  refine hu.trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl hfinal

/-- **`BlockDelMCQ` from the glue** (PROVED). -/
theorem blockDelMCQ_of_glue (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) (hG : GlueMCQ b D q) :
    BlockDelMCQ b hb γ D q :=
  blockDelMCQ_of_uniform b hb γ D q (bUniformMCQ_of_glue b hb γ D q hG)

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.MQ.phiFQ_U_eq
#print axioms H4P.HL.UR.DC.IntMCQD2.uniformQ_ct
#print axioms H4P.HL.UR.DC.IntMCQD2.bUniformMCQ_of_glue
#print axioms H4P.HL.UR.DC.IntMCQD2.blockDelMCQ_of_glue
