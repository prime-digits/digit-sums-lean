# Gate 1221a (21 Dec 2026)

Adds 35 modules to the gated tree (1243 modules in `gates/GATE-MODULES-1221a.txt`):
- Gate D7 modules not yet published: `H4P/HL/UR/CubeBox/DualIns2_*`, `DualIns3_*`, `H4P/SpecD5/WinAC_*`, `LMS_Carry`, `LMS_Gallagher`, `LMS_Product`, `H1/D1220/GateD7Axioms`.
- Paper 4, Type I bilinear corollary: `H4P/SpecD5/TIB_*`. `H4P.SpecD5.TIB.typeI_bilinear_holds` proves the frozen statement `H4P.SpecD5.Spec_cor_typeI_bilinear`.
- Paper 4, nodes of the all-scales window theorem: `LMS_OneStep`, `LMS_SupDecay`, `LMS_Kernel`, `LMS_KernelWindow`, `N310_Holder3`, `N311_Exponents`. `Spec_thm_lms_all_scales` itself is still open.

Build: `lake build DigitSums $(cat gates/GATE-MODULES-1221a.txt)` completes with no errors (21,527 jobs).
`sorry` occurs only in the frozen statement files listed in the README; none in the new modules.
Axioms: all 87 theorems of the ten newest modules use exactly `[propext, Classical.choice, Quot.sound]` (`gates/axioms-1221a.md`).
