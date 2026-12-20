/-
  ReadB/Final.lean — the chain with lem:mark discharged:
  thm:rect ⟹ thm:main ∧ cor:readb for the explicit language 𝒫 (`InP`).
-/
import ReadB.Main
import ReadB.MarkProof

namespace ReadB

/-- **thm:rect ⟹ thm:main ∧ cor:readb** (paper §8–§9 and lem:mark fully formalised). -/
theorem main_and_readb_of_rect (hR : RectStatement) :
    MainStatement InP ∧ ReadBStatement InP :=
  main_and_readb_of_rect_mark hR mark_proved

end ReadB
