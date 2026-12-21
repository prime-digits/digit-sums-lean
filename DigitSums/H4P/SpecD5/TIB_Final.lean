import DigitSums.H4P.SpecD5.TIB_SingleMProof
import DigitSums.H4P.SpecD5.TIB_Divisor
import DigitSums.H4P.SpecD5.TIB_Main

/-!
# H4P.SpecD5.TIB_Final — `cor:typeI-bilinear` (Paper 4 `cor:typeI-bilinear`, frozen `Spec_cor_typeI_bilinear`)

PROVED: both nodes of `TIB_Main.typeI_bilinear_holds_of_nodes` are discharged:
* `TIB.singleM_node` (`TIB_SingleMProof`): `eq:appJ-single-m` from `WinAC.short_typeI_holds`;
* `TIB.divisorNode` (`TIB_Divisor`): `∑_{M≤m<2M} τ_k(m)² ≤ 2M(log 2M+1)^{k²-1}`.
-/

namespace H4P.SpecD5.TIB

theorem typeI_bilinear_holds : Spec_cor_typeI_bilinear :=
  typeI_bilinear_holds_of_nodes
    (fun b γ a₂ a₁ a₀ hb hNR ha => singleM_node b γ a₂ a₁ a₀ hb hNR ha) divisorNode

end H4P.SpecD5.TIB

#print axioms H4P.SpecD5.TIB.typeI_bilinear_holds
