import Lake
open Lake DSL

-- Paper 7 (lane P7): all four targets proved (ReadB/RectFinal.lean: p7_targets). Own toolchain and Mathlib pin,
-- separate from the DigitSums tree at the repository root.
package Paper7 where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib ReadB
