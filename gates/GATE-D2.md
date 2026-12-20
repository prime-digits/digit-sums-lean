# Duet D gate D2, 20 Dec 2026 (takeover round 1 and Paper 1 OPEN rows, round 2)

**Base:** public `digit-sums-lean` main `75a3a36` (gate E10, 928 modules). The 145 modules added since E7 were compiled on top of D1's from-scratch E7 build; they only add files and change none.

**Toolchain:** Lean v4.37.0-rc1, Mathlib 31ce06ea prebuilt (release `lean-build-mathlib-31ce06ea`), `build.py`.

**Gate build:**
- In a separate root, I deleted the olean of every source changed or added since E10, plus all D1220 oleans. Each of those modules, and every module importing one, was then recompiled.
- Result: **1016/1016 modules ALL-COMPILED** (`GATE-MODULES-D2.txt`).
- `GateD2Axioms.lean` was compiled after that.
- The `tree/` sources equal the compiled ones (`sources-md5-d2.txt`).

**Audit:**
- `axioms-d2.txt`: 20 headline theorems, all `[propext, Classical.choice, Quot.sound]`.
- `scan.py` on the changed files: FILES-WITH-HITS 0.
- New gate check `DigitSums/AuditNoSorry.lean` and `scripts/audit_nosorry.sh`. These run `Lean.collectAxioms` on every constant of every DigitSums module, in import chunks of 100, and fail on `sorryAx` or any project `axiom`.
  - `--allow-known` over 1015 modules: **PASS** (`audit-nosorry-d2-allowknown.txt`). It met 50 declared frozen Spec stubs and accepted 28 KNOWN-CONDITIONAL names.
  - Strict mode fails only on those 28 (`audit-nosorry-d2-strict.txt`).

## Changes

### 1. Legacy `sorryAx` names (moderator's E8 item)
- `H4.IntPQ.claimPQ_eq9_mixed_harm` was the only `sorry`. It is gone.
- The three dependent theorems (`claimPQ_eq9_mixed_harm`, `claimPQ_eq9_bnd_T3path`, `claimPQ_eq9_of`) moved to `H4/PairChain.lean` with the same names and statements. They are proved from the existing sorry-free `H4L.PQ.mixed_harm`.
- `IntPQC_eq9.lean` now carries `abbrev MixedHarm` (the old statement). `H4L/PQClose.lean` drops its duplicate.
- `H4/Main.lean`: `primesBound_of_spec` now uses `H4.Final.primes` instead of the sorried stub.
- Now standard axioms: `H4.pairEst_quad`, `H4.Final.pairEst_all`, `H4.Final.primes`, `H4.Final.gelfond`, `H4.Main.gelfond`, `H4.IntPQ.claimPQ_eq9_of`.
- **Decision needed:** the 28 KNOWN-CONDITIONAL names are `H4.Int.integers_from_claims`, `…_matches` and 26 names in `H4/IntC_claim_*`. They contain no `sorry`, but they depend on the public IntSkeleton claim stubs. Should they be deprecated, renamed, or kept as allowed?

### 2. Paper 4, App. G corner family
- **Single sums, d ≥ 3: PROVED, with no open input.**
  - `IntMCD.mcSingle_deg3_holds : ∀ b ≥ 2, d ≥ 3, γ with (b−1)γ ∉ ℤ, q, ∃ u₀ c η > 0, ∀ P of degree d with positive lead, MCSingle b P γ q u₀ c η`.
  - Ingredients: `eq5MCP_holds` (INT (5) under S⁺), `eq9F4MCP_holds`, `eq9MCP_holds`, and the RegimeUP forms of HSched, HStartMono, HCauchy, HFinish and BlockDel (`IntMCR_Close.lean`), assembled by `mcSingle_of_eq5`.
  - Doc corrections:
    - G3-CORNERS §4 l.83–85: INT (5) does use the offset exponent (η ≤ 1/(100d)).
    - §16 and §19: no separate RegimeUP rerun of the §7 chain is needed.
- **Pairs, d ≥ 3: REDUCED.**
  - `IntMCPD.mcPair_of_open3` derives the pair result from Eq4MCPP, StabilityMCPP, HighMCPP, Eq9MCPP and BlockDelMCPP.
  - SamplingMCPP and MassMCPP are proved from these. MargMCPP is new: sampling needs the per-pair marginal, and the total mass alone does not suffice (G3 §18 15.4).
- **Single sums, d = 2: TerminalCfgQ is FALSE as stated.**
  - `not_terminalCfgQ_zero`: at γ = 0 the cube is identically 1. It is also false numerically whenever (b−1)γ ∈ ℤ.
  - Fix: add `GammaOK` ((b−1)γ ∉ ℤ), as `H4.terminal_uniform` already does.
  - With the fix, TerminalCfgQγ is reduced to `LabelGowersQ` (`terminalCfgQ_of_labelGowers`) and proved for one label.
  - `mcSingleQ_of_openγ` gives the d = 2 assembly.
  - Still open: HighMCQ, Eq9MCQ, BlockDelMCQ, and TermAvgQγ for q ≥ 1.
- G3-CORNERS numbering: §17's subsections are numbered 15.x, and so are §18's; "## 13." appears twice.
- Row count unchanged (14/17). The rows 1.3, 1.4 and 4.1 still need pairs and d = 2.

### 3. Paper 1 OPEN rows, round 2
- (b3): `node_pcSubcaseA` PROVED. The terminal node now rests on Node_PCFejer and Node_PCSubcaseB.
- real-quad: `N_boxCS` PROVED. N_roughZQ is reduced to `N_U3ZQ` plus passes (`thm_real_quad_assembly''`).
  - Spec error: `ThmRealQuad κ` lacks κ > 0. For κ ≤ 0 the useZ clauses are false.
- (b2):
  - `node_IITailF` PROVED. The tail is restated for the theorem's own tests, as the paper uses it at l.2011.
  - The endpoint cylinders are PROVED from IICellTriv.
  - Remaining open for each of μ and λ: SignedHighII, IICellTriv, IIPerCyl (`thm_level_signed_of_b3_open3`).
- base-endblock-char:
  - Exact identities: `majorPart_eq_kernel` and `majorPart_split_freeze`.
  - `freeze` is now the concrete freezing error (`rows_of_nodesF`).

### 4. Lean map
- New file `tree/core/LEAN-MAP.tsv`. It starts from Duet A's `inputs-A-1218/LEAN-MAP.tsv` and adds:
  - the papers session's 12 rows for Paper 1 v4.9.2, with number, line and full SHA-256 of each statement;
  - the two H4 rows from your 07:16 comment (PT-H4-2077A, PT-H4-2064C).
- All of these are OPEN, and their frozen specs come next.
