import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9Parts
import DigitSums.H4P.HL.UR.CubeBox.IntMCSampling
import DigitSums.H4P.HL.UR.CubeBox.IntMCGuard
import DigitSums.H4P.HL.UR.CubeBox.IntMCEq4

/-!
# mcL: `Eq9MC` / `Eq9MCG` from the family stability and mass nodes and the two path tests

* `eq9PolyBaseMC_of_claims` (PROVED): `StabilityMC → MassMC → (B)` (unguarded);
* `eq9MC_of_claims` (PROVED): `StabilityMC → MassMC → F1pP-bound → F4P-bound → Eq9MC`;
* `eq9MCG_of_claims` (PROVED): the same under mcA's `SepOK⁺` guard:
  `StabilityMCG → MassMCG → F1pP-bound → F4P-bound → Eq9MCG`.
-/

namespace H4P.HL.UR.DC.IntMC

open H4.Int H4.IntU

theorem eq9PolyBaseMC_of_claims (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hS : StabilityMC b d q) (hM : MassMC b d q) : Eq9PolyBaseMC (fun _ => True) b d q :=
  eq9PolyBaseMC_of (fun _ => True) b hb d hd q (regimeU_mono hS (fun _ h _ => h))
    (regimeU_mono hM (fun _ h _ => h))

/-- **PROVED**: `Eq9MC` from the family stability and mass nodes and the two open path tests. -/
theorem eq9MC_of_claims (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hS : StabilityMC b d q) (hM : MassMC b d q)
    (h1p : Eq9BndMC (fun _ => True) b d q MC.F1pP)
    (h4 : Eq9BndMC (fun _ => True) b d q MC.F4P) : Eq9MC b d q :=
  eq9MC_of_parts b hb d hd q (eq9PolyBaseMC_of_claims b hb d hd q hS hM) h1p h4

/-- **PROVED**: the guarded form (mcA's `Eq9MCG`). -/
theorem eq9MCG_of_claims (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ)
    (hS : StabilityMCG b d q) (hM : MassMCG b d q)
    (h1p : Eq9BndMC (SepPlusAt d) b d q MC.F1pP)
    (h4 : Eq9BndMC (SepPlusAt d) b d q MC.F4P) : Eq9MCG b d q :=
  eq9W_of_parts (SepPlusAt d) b hb d hd q (eq9PolyBaseMC_of (SepPlusAt d) b hb d hd q hS hM) h1p h4

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.eq9PolyBaseMC_of_claims
#print axioms H4P.HL.UR.DC.IntMC.eq9MC_of_claims
#print axioms H4P.HL.UR.DC.IntMC.eq9MCG_of_claims
