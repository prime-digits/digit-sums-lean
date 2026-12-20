import Lean
import DigitSums.H4.PairChain
import DigitSums.H4.Final
import DigitSums.H4L.Final
-- AUDIT-BODY (everything below this line is reused verbatim by
-- /home/claude/d1220-scripts/audit_nosorry.sh, which puts its own import list above it)

/-!
# AuditNoSorry: gate check, no project declaration depends on `sorryAx`

Run on the modules imported above (here: the legacy route `H4.PairChain`, `H4.Final` and the
paper route `H4L.Final`). For the whole gate, `audit_nosorry.sh <modules-file>` puts a chunk of
module imports above the AUDIT-BODY marker and runs this body once per chunk.

The check: every constant of the environment that was **defined in an imported module whose
name starts with `DigitSums`** (env module index, so Mathlib/Lean constants are not audited, and
neither are the constants of the file running the check) has its axioms computed by
`Lean.collectAxioms`; if `sorryAx` is among them and the constant is not one of the declared
frozen Spec stubs below, the command throws an error, so `lean` exits with rc ≠ 0.
Every root namespace actually met is printed, so a namespace outside
`DigitSums`, `H1*`, `H4*` cannot slip by unnoticed. A constant the project declares as an
`axiom` is reported as a hit as well.
-/

open Lean Elab Command

namespace DigitSums.AuditNoSorry

/-- Frozen statement files: `:= sorry` BY DESIGN (each is a statement-only Spec / Headline /
frozen-statement file whose theorems are proved elsewhere under other names, or are open
targets). Entries are `(name, module)`; the reason is the comment above each group. Exact names;
anything else that depends on `sorryAx` fails the gate. -/
def allowed : List (Name × String) := [
  -- DigitSums.H1.Spec: frozen statement file, "STATEMENTS ONLY ... with sorry as its proof"
  (`DigitSums.H1.Spec.muLambdaHalf, "DigitSums.H1.Spec"),
  (`DigitSums.H1.Spec.reductionM, "DigitSums.H1.Spec"),
  (`DigitSums.H1.Spec.ternary, "DigitSums.H1.Spec"),
  (`DigitSums.H1.Spec.typeI, "DigitSums.H1.Spec"),
  (`DigitSums.H1.Spec.typeII, "DigitSums.H1.Spec"),
  -- DigitSums.H4.Spec: frozen statement file (three `sorry` by design); proved as H4.Final.* / H4.Main.integers
  (`H4.Spec.gelfond, "DigitSums.H4.Spec"),
  (`H4.Spec.integers, "DigitSums.H4.Spec"),
  (`H4.Spec.primes, "DigitSums.H4.Spec"),
  -- DigitSums.H4L.Spec: frozen statement file (three `sorry` by design, md5 recorded); proved as H4L.Final.*
  (`H4L.Spec.gelfond, "DigitSums.H4L.Spec"),
  (`H4L.Spec.integers, "DigitSums.H4L.Spec"),
  (`H4L.Spec.primes, "DigitSums.H4L.Spec"),
  -- DigitSums.H4P.Spec: wide statements of Paper 4, `:= by sorry` by design; covered parts are the *_of_H4L theorems
  (`H4P.Spec.gelfond_main, "DigitSums.H4P.Spec"),
  (`H4P.Spec.gelfond_main_rat, "DigitSums.H4P.Spec"),
  (`H4P.Spec.res_coprime, "DigitSums.H4P.Spec"),
  (`H4P.Spec.res_integers, "DigitSums.H4P.Spec"),
  (`H4P.Spec.res_primes, "DigitSums.H4P.Spec"),
  -- DigitSums.H4P.SpecHL: statements only, every theorem `:= by sorry` by design
  (`H4P.SpecHL.cor_digits_low, "DigitSums.H4P.SpecHL"),
  (`H4P.SpecHL.cor_digits_peel, "DigitSums.H4P.SpecHL"),
  (`H4P.SpecHL.cor_digits_single, "DigitSums.H4P.SpecHL"),
  (`H4P.SpecHL.cor_digits_single_slot, "DigitSums.H4P.SpecHL"),
  (`H4P.SpecHL.main_grh, "DigitSums.H4P.SpecHL"),
  (`H4P.SpecHL.main_grh_mid_degree, "DigitSums.H4P.SpecHL"),
  (`H4P.SpecHL.main_grh_small_degree, "DigitSums.H4P.SpecHL"),
  (`H4P.SpecHL.prime_tuples, "DigitSums.H4P.SpecHL"),
  (`H4P.SpecHL.reduction, "DigitSums.H4P.SpecHL"),
  (`H4P.SpecHL.ur_uniform, "DigitSums.H4P.SpecHL"),
  -- DigitSums.H4P.HL.C2.Headline: STATEMENT FILE, every theorem `:= by sorry` BY DESIGN
  (`H4P.HL.C2.grh_L2, "DigitSums.H4P.HL.C2.Headline"),
  (`H4P.HL.C2.main_grh, "DigitSums.H4P.HL.C2.Headline"),
  (`H4P.HL.C2.main_grh_ae, "DigitSums.H4P.HL.C2.Headline"),
  (`H4P.HL.C2.main_grh_natural, "DigitSums.H4P.HL.C2.Headline"),
  (`H4P.HL.C2.main_mid_degree, "DigitSums.H4P.HL.C2.Headline"),
  (`H4P.HL.C2.main_small_degree, "DigitSums.H4P.HL.C2.Headline"),
  (`H4P.HL.C2.main_small_degree_natural, "DigitSums.H4P.HL.C2.Headline"),
  (`H4P.HL.C2.reduction, "DigitSums.H4P.HL.C2.Headline"),
  -- DigitSums.H4.IntSkeleton: public INT skeleton; its named claims are `sorry` by design (file docstring)
  (`H4.Int.claim_bands_exist, "DigitSums.H4.IntSkeleton"),
  (`H4.Int.claim_block_deletion, "DigitSums.H4.IntSkeleton"),
  (`H4.Int.claim_cauchy_step, "DigitSums.H4.IntSkeleton"),
  (`H4.Int.claim_eq4, "DigitSums.H4.IntSkeleton"),
  (`H4.Int.claim_eq5, "DigitSums.H4.IntSkeleton"),
  (`H4.Int.claim_eq6, "DigitSums.H4.IntSkeleton"),
  (`H4.Int.claim_eq9, "DigitSums.H4.IntSkeleton"),
  (`H4.Int.claim_guard, "DigitSums.H4.IntSkeleton"),
  (`H4.Int.claim_high_bands_deleted, "DigitSums.H4.IntSkeleton"),
  (`H4.Int.claim_law_mass, "DigitSums.H4.IntSkeleton"),
  (`H4.Int.claim_low_word, "DigitSums.H4.IntSkeleton"),
  (`H4.Int.claim_mass, "DigitSums.H4.IntSkeleton"),
  (`H4.Int.claim_sampling, "DigitSums.H4.IntSkeleton"),
  (`H4.Int.claim_separation_exists, "DigitSums.H4.IntSkeleton"),
  (`H4.Int.claim_stability, "DigitSums.H4.IntSkeleton"),
  -- statement-level reference to a stub (no proof uses a stub): `@gelfond = @H4.Spec.gelfond := rfl`
  (`H4.Main.gelfond_matches_spec, "DigitSums.H4.Main")
]

/-- KNOWN-CONDITIONAL legacy names (not stubs): they depend on `sorryAx` only through the
IntSkeleton claims above. They FAIL the gate by default; they are accepted only when the
environment variable `AUDIT_ALLOW_KNOWN=1` is set (`audit_nosorry.sh --allow-known`), and are
then listed as AUDIT-KNOWN. -/
def known : List (Name × String) := [
  -- DigitSums.H4.IntSkeleton: `integers_from_claims` is sorry-free MODULO the skeleton claims above
  (`H4.Int.integers_from_claims, "DigitSums.H4.IntSkeleton"),
  (`H4.Int.integers_from_claims_matches, "DigitSums.H4.IntSkeleton"),
  -- DigitSums.H4.IntC_claim_*: the legacy public-skeleton route; these files contain no `sorry`,
  -- they import IntSkeleton and use its sorried claims (e.g. claim_stability, claim_mass, claim_eq4)
  -- as hypotheses-by-import. Superseded by IntAll (which clashes with IntSkeleton by design).
  (`H4.Int.claim_cauchy_step_proof, "DigitSums.H4.IntC_claim_cauchy_step"),
  (`H4.Int.claim_eq5_proof, "DigitSums.H4.IntC_claim_eq5"),
  (`H4.Int.claim_eq9_base, "DigitSums.H4.IntC_claim_eq9"),
  (`H4.Int.claim_eq9_dist, "DigitSums.H4.IntC_claim_eq9"),
  (`H4.Int.claim_eq9_easy, "DigitSums.H4.IntC_claim_eq9"),
  (`H4.Int.claim_eq9_eq5u, "DigitSums.H4.IntC_claim_eq9"),
  (`H4.Int.claim_eq9_excmass, "DigitSums.H4.IntC_claim_eq9"),
  (`H4.Int.claim_eq9_mixed_harm, "DigitSums.H4.IntC_claim_eq9"),
  (`H4.Int.claim_eq9_mixed_path, "DigitSums.H4.IntC_claim_eq9"),
  (`H4.Int.claim_eq9_mixed_same, "DigitSums.H4.IntC_claim_eq9"),
  (`H4.Int.claim_eq9_proof, "DigitSums.H4.IntC_claim_eq9"),
  (`H4.Int.claim_eq9_single, "DigitSums.H4.IntC_claim_eq9"),
  (`H4.Int.claim_eq9_single_path, "DigitSums.H4.IntC_claim_eq9"),
  (`H4.Int.claim_eq9_transfer, "DigitSums.H4.IntC_claim_eq9"),
  (`H4.Int.claim_eq9_transferM, "DigitSums.H4.IntC_claim_eq9"),
  (`H4.Int.claim_guard_proof, "DigitSums.H4.IntC_claim_guard"),
  (`H4.Int.claim_high_bands_deleted_basics, "DigitSums.H4.IntC_claim_high_bands_deleted"),
  (`H4.Int.claim_high_bands_deleted_cancel, "DigitSums.H4.IntC_claim_high_bands_deleted"),
  (`H4.Int.claim_high_bands_deleted_cancel_point, "DigitSums.H4.IntC_claim_high_bands_deleted"),
  (`H4.Int.claim_high_bands_deleted_cauchy, "DigitSums.H4.IntC_claim_high_bands_deleted"),
  (`H4.Int.claim_high_bands_deleted_guard_stage, "DigitSums.H4.IntC_claim_high_bands_deleted"),
  (`H4.Int.claim_high_bands_deleted_proof, "DigitSums.H4.IntC_claim_high_bands_deleted"),
  (`H4.Int.claim_law_mass_proof, "DigitSums.H4.IntC_claim_law_mass"),
  (`H4.Int.claim_mass_proof, "DigitSums.H4.IntC_claim_mass"),
  (`H4.Int.claim_sampling_proof, "DigitSums.H4.IntC_claim_sampling"),
  (`H4.Int.claim_stability_proof, "DigitSums.H4.IntC_claim_stability")
]

end DigitSums.AuditNoSorry

run_cmd do
  let env ← getEnv
  let allow : NameSet := DigitSums.AuditNoSorry.allowed.foldl (fun s p => s.insert p.1) {}
  let allowKnown := (← IO.getEnv "AUDIT_ALLOW_KNOWN") == some "1"
  let known : NameSet := DigitSums.AuditNoSorry.known.foldl (fun s p => s.insert p.1) {}
  let mut knownSeen : Array Name := #[]
  let mods := env.header.moduleNames
  let mut nMods : Nat := 0
  let mut nChecked : Nat := 0
  let mut roots : NameSet := {}
  let mut hits : Array (Name × Name) := #[]
  let mut axHits : Array (Name × Name) := #[]
  let mut allowSeen : Array Name := #[]
  for h : idx in [0:mods.size] do
    let m := mods[idx]
    unless (`DigitSums).isPrefixOf m do continue
    let some md := env.header.moduleData[idx]? | throwError m!"AUDIT: no module data for {m}"
    nMods := nMods + 1
    for ci in md.constants do
      let n := ci.name
      -- the env's module index must agree (guards against a shadowed name)
      unless env.getModuleIdxFor? n == some idx do continue
      nChecked := nChecked + 1
      let un := (privateToUserName? n).getD n
      unless un.isInternalDetail do roots := roots.insert un.getRoot
      if let ConstantInfo.axiomInfo _ := ci then axHits := axHits.push (n, m)
      let axs ← Lean.collectAxioms n
      if axs.contains ``sorryAx then
        if allow.contains n then allowSeen := allowSeen.push n
        else if allowKnown && known.contains n then knownSeen := knownSeen.push n
        else hits := hits.push (n, m)
  let rs := (roots.toList.map toString).toArray.qsort (· < ·)
  logInfo m!"AUDIT modules={nMods} constants={nChecked} roots={rs}"
  logInfo m!"AUDIT declared Spec stubs met: {allowSeen.size}"
  for n in allowSeen.qsort Name.lt do logInfo m!"AUDIT-STUB {n}"
  for n in knownSeen.qsort Name.lt do logInfo m!"AUDIT-KNOWN {n} (accepted: AUDIT_ALLOW_KNOWN=1)"
  for (n, m) in axHits do logInfo m!"AUDIT-AXIOM {n} (module {m})"
  for (n, m) in hits.qsort (fun a b => Name.lt a.1 b.1) do
    logInfo m!"AUDIT-HIT {n} (module {m}) depends on sorryAx"
  if hits.size + axHits.size > 0 then
    throwError m!"AUDIT FAIL: {hits.size} constant(s) depend on sorryAx, {axHits.size} project axiom(s)"
  else
    logInfo m!"AUDIT PASS"
