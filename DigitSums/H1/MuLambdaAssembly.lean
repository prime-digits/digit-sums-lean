import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.MuLambdaDefs
import DigitSums.H1.MuLambdaReduction
import DigitSums.H1.PieceA1
import DigitSums.H1.PieceA2
import DigitSums.H1.PieceA3
import DigitSums.H1.PieceR

/-!
# Spec 3 (`muLambdaHalf`) assembled (run Q8148, continuation 2)
`Spec.muLambdaHalfStatement` from the four piece bounds of the partition A1, A2, A3, R of (x, 2x]
(H1.FROZEN-bcc442b3.tex, proof of thm:all-plain-half-mobius-liouville (a)).
-/

namespace DigitSums.H1

theorem muLambdaHalf_proved : Spec.muLambdaHalfStatement :=
  muLambda_of_pieces pieceA1 pieceA2 pieceA3 pieceR

end DigitSums.H1
