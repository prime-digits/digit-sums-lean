import Mathlib
import DigitSums.H1.D1220.CovP2Clauses
import DigitSums.H1.D1220.CovP2TypeI
import DigitSums.H1.D1220.CovP2Q1

/-!
# Paper 1 v4.3, Theorem `thm:covering` (P2) — assembly (seat D1220)

Paper proof (v4.3 l. 2087-2089): the four assertions of (P2) are `cor:base` / `thm:main`
(`q = 1`), (b1)+(b2) `eq:full-level-unfactored` (`1/3 - ε`), (b1)+(b2) `eq:full-level-wf`
(`1/2 - ε`), and (b3) (Type I `1 - ε`); `f = 1_P` from `f = Λ` by removing prime powers and
partial summation with weight `1/log m`.

Hypotheses (other rows, frozen statements, used unchanged):
* `SpecB1B5.SpecB1_wf`, `SpecB1B5.SpecB1_unfactored` — (b1) `thm:level-base`;
* `SpecB1B5.SpecB2_wf`, `SpecB1B5.SpecB2_unfactored` — (b2) `thm:level-signed`;
* `SpecB1B5.SpecB3_typeI` — (b3) `thm:typeI-level-one`;
* `DigitSums.H1A.Spec.cor_base_part_cells` — (a) `cor:base`, cell clause (general base `b`;
  `thm:main` is its binary specialization and is not needed for the Lean clause).

None of them is (P2) restated: clauses 2-4 are translations of differently-encoded statements
(`deltaDisc` / `typeIDisc` / order-`C₀` weights / natural cut-offs), with ranges, `ε`, residues,
weights and the `1_P` case derived here; clause 1 is derived from the cell estimate.
-/

namespace DigitSums.H1.CovP2

/-- **(P2) clauses 2, 3, 4 exactly as frozen** (`CoveringSpec.lean`), from (b1)-(b3). -/
theorem covering_P2_234_of_b123
    (hB1w : ∀ b r d C0 ε A, SpecB1B5.SpecB1_wf b r d C0 ε A)
    (hB1u : ∀ b r d ε A, SpecB1B5.SpecB1_unfactored b r d ε A)
    (hB2w : ∀ b r d C0 ε A, SpecB1B5.SpecB2_wf b r d C0 ε A)
    (hB2u : ∀ b r d ε A, SpecB1B5.SpecB2_unfactored b r d ε A)
    (hB3 : ∀ b r d C0 ε A, SpecB1B5.SpecB3_typeI b r d C0 ε A) :
    Covering.Spec_thm_covering_P2_third ∧ Covering.Spec_thm_covering_P2_wf ∧
      Covering.Spec_thm_covering_P2_typeI :=
  ⟨p2_third_of_b1b2 hB1u hB2u, p2_wf_of_b1b2 hB1w hB2w, p2_typeI_of_b3 hB3⟩

/-- **Theorem `thm:covering` (P2), v4.3 form** (clause 1 with the v4.3 `Z(n)`), from (b1), (b2),
(b3) and the `cor:base` cell clause. -/
theorem covering_P2_v43_of_nodes
    (hbase : DigitSums.H1A.Spec.cor_base_part_cells)
    (hB1w : ∀ b r d C0 ε A, SpecB1B5.SpecB1_wf b r d C0 ε A)
    (hB1u : ∀ b r d ε A, SpecB1B5.SpecB1_unfactored b r d ε A)
    (hB2w : ∀ b r d C0 ε A, SpecB1B5.SpecB2_wf b r d C0 ε A)
    (hB2u : ∀ b r d ε A, SpecB1B5.SpecB2_unfactored b r d ε A)
    (hB3 : ∀ b r d C0 ε A, SpecB1B5.SpecB3_typeI b r d C0 ε A) :
    Spec_thm_covering_P2_v43 :=
  ⟨p2_q1_v43_of_corBase hbase, covering_P2_234_of_b123 hB1w hB1u hB2w hB2u hB3⟩

/-- The frozen `Spec_thm_covering_P2` reduces to its clause 1 (the only clause whose frozen
envelope `exp(-c n^{1/3})` differs from v4.3). -/
theorem covering_P2_frozen_of_q1
    (hq1 : Covering.Spec_thm_covering_P2_q1)
    (hB1w : ∀ b r d C0 ε A, SpecB1B5.SpecB1_wf b r d C0 ε A)
    (hB1u : ∀ b r d ε A, SpecB1B5.SpecB1_unfactored b r d ε A)
    (hB2w : ∀ b r d C0 ε A, SpecB1B5.SpecB2_wf b r d C0 ε A)
    (hB2u : ∀ b r d ε A, SpecB1B5.SpecB2_unfactored b r d ε A)
    (hB3 : ∀ b r d C0 ε A, SpecB1B5.SpecB3_typeI b r d C0 ε A) :
    Covering.Spec_thm_covering_P2 :=
  ⟨hq1, covering_P2_234_of_b123 hB1w hB1u hB2w hB2u hB3⟩

end DigitSums.H1.CovP2

#print axioms DigitSums.H1.CovP2.covering_P2_234_of_b123
#print axioms DigitSums.H1.CovP2.covering_P2_v43_of_nodes
#print axioms DigitSums.H1.CovP2.covering_P2_frozen_of_q1
#print axioms DigitSums.H1.CovP2.p2_q1_v43_of_corBase
