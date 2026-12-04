import DigitSums.D5SmallFreq
import DigitSums.D5TheoremJ

/-!
# D5 Theorems G and J from the published inputs only

Theorem G (`DigitSums.D5TheoremG.TheoremG`) and Theorem J (`DigitSums.D5TheoremJ.TheoremJ`) of
D5 (papers/D5-prime-plus-integer), from Vinogradov's estimate as stated in `PublishedInputs`
(`VinogradovDavenport`, Davenport Ch. 25) alone. Proposition F is `D5SmallFreq.propF_of_Vinogradov`,
Propositions B, B′ come from Theorem U* (`UstarFinal`, proved with no hypothesis).
-/

namespace DigitSums
namespace D5EndToEnd

/-- D5 Theorem G from Vinogradov's estimate alone. -/
theorem theoremG (h : PublishedInputs.VinogradovDavenport) : D5TheoremG.TheoremG :=
  D5SmallFreq.theoremG_of_Vinogradov h

/-- D5 Theorem J from Vinogradov's estimate alone. -/
theorem theoremJ (h : PublishedInputs.VinogradovDavenport) : D5TheoremJ.TheoremJ := by
  obtain ⟨C₂, -, -, hF⟩ := D5SmallFreq.propF_of_Vinogradov h
  exact D5TheoremJ.theoremJ_of_PropFAt (hF 210 (by norm_num))

end D5EndToEnd
end DigitSums

#print axioms DigitSums.D5EndToEnd.theoremG
#print axioms DigitSums.D5EndToEnd.theoremJ
