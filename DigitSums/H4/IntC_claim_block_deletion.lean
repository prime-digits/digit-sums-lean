import DigitSums.H4.IntAll

/-!
# IntC_claim_block_deletion (shim)

The copy of this file added on main (commit 4ccb7a89) imports `DigitSums.H4.IntSkeleton`, which is
not in the repository or its history, so it cannot build. Every declaration of that copy is
already in `DigitSums.H4.IntAll` (the auto-generated splice of `IntSkeleton.lean` and the `IntC_*`
claim files; the block-deletion part starts at the line "spliced from
IntC_claim_block_deletion.lean", and `claim_block_deletion_proof` is there too). This file now just
re-exports `IntAll`, so `PLAP.lean`, `PLCube.lean` and `PairLinear.lean` build in the repository.
-/
