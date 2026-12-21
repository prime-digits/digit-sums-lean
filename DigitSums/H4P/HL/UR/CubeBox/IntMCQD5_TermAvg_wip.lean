/-!
# WIP (20 Dec, MCQD5 seat): `TermAvgQ` / d = 2 row — status after this seat (comment only)

PROVED this seat (axioms exactly `propext, Classical.choice, Quot.sound`):
* `IntMCQD5_Transfer.d5_lawPhi_le_grid` (node 2 of `IntMCQD4_TermAvg_wip`, the law-to-grid
  transfer): no discrepancy estimate is needed. At d = 2 the `(x, M)`-law is uniform
  (`eq5quad_jw`), `phiQ` does not depend on the draws, and `phiQ = ((a x + c₀) mod D) / G` with
  `D = Q U = b^{A+B}`, `a = 2 P₂ m`, `G = D / L`, as soon as `lexp ℓ ≤ A + B`. Since `D ∣ X`,
  `Σ lawWQ · g(phiQ) ≤ 3a · (grid average of g)` for every `g ≥ 0`.
  Falsify-first: `d1220-scripts/mcqd5_transfer_check.py` (3000 random trials, no counterexample;
  sharp constant `gcd(a, D)`; Part 2 shows the transfer fails when `L > D`).
* `IntMCQD5_Assembly.termAvgQSmall_of_terminal : TerminalCfgQ → TermAvgQSmall` (node 3, every
  `q`), where `TermAvgQSmall` is `TermAvgQ` with the extra hypothesis `ℓ ≤ 1/2` (this gives
  `lexp ℓ ≤ A`).
* `IntMCQD5_Low.lowMCQ_of_parts_small` (the `lowMCQ_of_parts` proof with `ℓ = min (min ℓ₀ ℓ₁) 1 / 2`)
  and **`mcSingle_deg2_of_terminal : GammaOK b γ → TerminalCfgQ b hb γ q → MCSingle …`** for every
  quadratic `P`; also `mcSingle_deg2_of_labelGowers` (from `LabelGowersQγ`).

OPEN:
1. `TerminalCfgQ b hb γ q` for `q ≥ 1` (equivalently `LabelGowersQ`, route in `IntMCQD_Plan`:
   generalised von Neumann in the shift variable, digit splitting of dilated directions,
   `H4.carry_automaton`). This is now the ONLY open input of the d = 2 row
   (`mcSingle_deg2_of_terminal`). Numerics for it: `d1220-scripts/mcqd_cfg_check.out`, Part B/C.
2. `TermAvgQ` itself (all `ℓ > 0`) is NOT proved for `q ≥ 1`: for `ℓ log_b Y > A + B` the
   sample's `phiQ` lies on the coarse lattice `(L / QU) ℤ`, which `cfgCarry` (grids `G ≥ 1`)
   does not see. Plausibly true there (the label product then splits into low digits, constant,
   and high digits on `ℤ/(QU)`), but it would need a separate terminal estimate. The row does not
   need it: `lowMCQ_of_parts` uses `TermAvgQ` at one small `ℓ` only.
-/
