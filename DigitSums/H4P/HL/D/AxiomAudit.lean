import DigitSums.H4P.HL.C3.R0_SdMultipliable
import DigitSums.H4P.HL.C3.R1_ReduceToL2
import DigitSums.H4P.HL.C3.R3_SingularTailL2
import DigitSums.H4P.HL.C3.R4_Telescope
import DigitSums.H4P.HL.C3.R5_WTrick
import DigitSums.H4P.HL.C3.R5_WTrickBU
import DigitSums.H4P.HL.C3.R6_FubiniPeluse
import DigitSums.H4P.HL.C3.R7_ExceptionalSet
import DigitSums.H4P.HL.C3.R14_SlowW
import DigitSums.H4P.HL.C3.G1_ScaleReduce
import DigitSums.H4P.HL.C2.Assembly
import DigitSums.H4P.HL.C2.harvest.GRHForms
import DigitSums.H4P.HL.C_N1
import DigitSums.H4P.HL.C_L1b
import DigitSums.H4P.HL.C_L1c
import DigitSums.H4P.HL.C_L5
import DigitSums.H4P.HL.D.R2_BaseTerm
import DigitSums.H4P.HL.D.R16_Assembly
import DigitSums.H4P.HL.D.R15_Contradiction
import DigitSums.H4P.HL.D.R10_PeluseStep
import DigitSums.H4P.HL.D.R13_PairCorr

/-! Axiom audit (Duet D): for every theorem declared in the listed module prefixes, collect the
axioms it depends on and report any outside `propext`, `Classical.choice`, `Quot.sound`. -/

open Lean Elab Command

elab "#audit_axioms " pre:str : command => do
  let env ← getEnv
  let prefixStr := pre.getString
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut nThm : Nat := 0
  let mut bad : Array (Name × List Name) := #[]
  let mods := env.header.moduleNames
  for i in [0:mods.size] do
    let modName := mods[i]!
    unless prefixStr.isPrefixOf modName.toString do continue
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | continue
      unless ci.isTheorem do continue
      if n.isInternal then continue
      nThm := nThm + 1
      let axs ← liftCoreM <| Lean.collectAxioms n
      let extra := axs.toList.filter (fun a => !std.contains a)
      unless extra.isEmpty do bad := bad.push (n, extra)
  logInfo m!"{prefixStr}: {nThm} theorems checked; with non-standard axioms: {bad.size}"
  for (n, e) in bad do
    logInfo m!"  {n}: {e}"

#audit_axioms "DigitSums.H4P.HL.D"
#audit_axioms "DigitSums.H4P.HL.C3"
#audit_axioms "DigitSums.H4P.HL.C_"
#audit_axioms "DigitSums.H4P.HL.C2"
#audit_axioms "DigitSums.H4P.HL2b"
#audit_axioms "DigitSums.H4P.HL_"

-- main theorems, one per node
#print axioms H4P.HL.C2.headline_of                 -- H0, H0a, H0b, H0c, H0e (assembly)
#print axioms H4P.HL.C2.L2.allCenterL2_of_MRT        -- L2
#print axioms H4P.HL.C3.Sd_multipliable_of_one_le    -- R0
#print axioms H4P.HL.C3.reduction_of_L2              -- R1 (= R1a + R1b + assembly)
#print axioms H4P.HL2b.Sd_moment_bound               -- R1b (Duet A)
#print axioms H4P.HL2b.holder_step_sqrt              -- R1a (Duet A)
#print axioms H4P.HL.D.baseTerm                      -- R2
#print axioms H4P.HL.C3.singular_tail_Sdw_tendsto    -- R3
#print axioms H4P.HL.C3.bottomUp_reduction_ptwise    -- R4
#print axioms H4P.HL.C3.R5BU.stepBU_of_Vbu_goal      -- R5
#print axioms H4P.HL.C3.fubini_peluse                -- R6
#print axioms H4P.HL.C3.exceptional_contribution_tendsto_zero -- R7
#print axioms H4P.HL.C3.exists_slowW_diag            -- R14
#print axioms H4P.HL.D.reduction_of_VbuGoal          -- R16 (assembly)
#print axioms H4P.HL.D.headline_of_nodes             -- headline from node statements
#print axioms H4P.HL.C3.grhL2_of_cases               -- G1
#print axioms H4P.HL.D.R15.peluse_to_U1                -- R11
#print axioms H4P.HL.D.R15.Vbu_le_fubini               -- R15 (Fubini step)
#print axioms H4P.HL.D.R15.parsevalSum_of              -- R15 (R13 + strip, l.552-556)
#print axioms H4P.HL.D.R15.vbuSmall_k_of_nodes         -- R15
#print axioms H4P.HL.D.R15.vbuGoal_of_nodes            -- R15 -> VbuGoal
#print axioms H4P.HL.D.R15.reduction_of_R15Children    -- R16 unconditional on R15
#print axioms H4P.HL.D.R15.headline_of_R15Children     -- headline from node statements
#print axioms H4P.HL.D.peluseStep_of_input            -- R10 (from Input PeluseThm33)
#print axioms H4P.HL.D.R13.sum_avgT_sq_eq             -- R13 autocorrelation identity
#print axioms H4P.HL.D.R13.sum_U1_le                  -- R13 counting bound
#print axioms H4P.HL.D.R13.parsevalSharp_of_pairCorr  -- ParsevalSharp from all-y R13
#print axioms H4P.HL.D.R13.boundaryStrip_of_pairCorr  -- BoundaryStrip from all-y R13
#print axioms H4P.HL.D.R13.parsevalSum_of_pairCorr    -- ParsevalSum from all-y R13
#print axioms H4P.HL.D.R13.r15Children_of_childrenP   -- R15Children from reduced children
#print axioms H4P.HL.D.R13.vbuGoal_of_childrenP
#print axioms H4P.HL.D.R13.headline_of_childrenP      -- headline from reduced children
