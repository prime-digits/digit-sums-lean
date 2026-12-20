import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9SingleB

/-!
# mcL: `Eq9MC` / `Eq9MCG` with one open per-test bound left (`F4P`)

`eq9MC_of_F4` / `eq9MCG_of_F4` (PROVED): the family stability and mass nodes (mcA) and the
per-test bound for `F4P` (the mixed test on the paths `ω ≠ 0`, family form of
`claim_eq9_mixed_path`, OPEN) give `Eq9MC` (resp. the guarded `Eq9MCG`).
-/

namespace H4P.HL.UR.DC.IntMC

open H4.Int H4.IntU

/-- **PROVED**: `Eq9MC` from `StabilityMC`, `MassMC` and the open `F4P` bound. -/
theorem eq9MC_of_F4 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hS : StabilityMC b d q) (hM : MassMC b d q)
    (h4 : Eq9BndMC (fun _ => True) b d q MC.F4P) : Eq9MC b d q :=
  eq9MC_of_claims b hb d hd q hS hM
    (eq9F1pMC_of (fun _ => True) b hb d hd q (eq9PolyBaseMC_of_claims b hb d hd q hS hM)
      (regimeU_mono hM (fun _ h _ => h))) h4

/-- **PROVED**: the guarded form (mcA's `Eq9MCG`). -/
theorem eq9MCG_of_F4 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hS : StabilityMCG b d q) (hM : MassMCG b d q)
    (h4 : Eq9BndMC (SepPlusAt d) b d q MC.F4P) : Eq9MCG b d q :=
  eq9MCG_of_claims b hb d hd q hS hM
    (eq9F1pMC_of (SepPlusAt d) b hb d hd q (eq9PolyBaseMC_of (SepPlusAt d) b hb d hd q hS hM) hM)
    h4

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.eq9MC_of_F4
#print axioms H4P.HL.UR.DC.IntMC.eq9MCG_of_F4
