import Mathlib
import DigitSums.H1.D1220.B2TypeI
import DigitSums.H1.D1220.B2TypeIB3

/-!
# D1220.B2 — Paper 1 v4.3 Theorem 1.1(b2) (`thm:level-signed`): main reduction

`SpecB1B5.SpecB2_wf` and `SpecB1B5.SpecB2_unfactored` (frozen spec, checked against v4.3 l.123–145)
follow from the named nodes

* `TypeIConvLevel` (N_I′, `ν`-free Type I level; the paper gets it from `thm:typeI-level-one`),
* `SignedSharpTrivial s` (N♯), `SignedSmallTerms s` (N_sm), `SignedTypeII s` (N_II),
  for `s ∈ {μ, λ}`.

The Type II piece is the convolution `g * (X_II χ_W)` with both variables of `X_II` above `U`
(`typeII_conv`, `mu_typeII_shape`, `liouville_typeII_shape`).
-/

namespace D1220.B2

open SpecB1B5 ArithmeticFunction

/-- **Proved.** `ν^♭_II(m) = Σ_{t · m'' = m} g(t) (X_II χ_W)(m'')`, `g = ν 1_{t | W^∞, flat}`. -/
theorem typeII_conv (s : SW) {b r : ℕ} (hb : b ≠ 0) (hr : r ≠ 0) (B : ℕ) (δ0 : ℝ) (n m : ℕ)
    (hm : 1 ≤ m) :
    pieceFn s .typeII b r B δ0 n m
      = (((gFlat s b r B n * (s.pII (Ucut b n δ0)).pmul (chiW (Wof b r))) m : ℤ) : ℝ) := by
  rw [← piece_eq_conv s hb hr B n m (by omega)]
  simp only [pieceFn]
  split_ifs <;> simp

/-- The nodes of the reduction for one signed weight, with N_I replaced by the `ν`-free N_I′. -/
structure SignedNodesRefined (s : SW) : Prop where
  sharp : SignedSharpTrivial s
  small : SignedSmallTerms s
  typeII : SignedTypeII s

/-- **Main theorem (REDUCED).** Theorem 1.1(b2) of Paper 1 v4.3, both displays
`eq:full-level-wf` and `eq:full-level-unfactored` for `f ∈ {μ, λ}`, from the named nodes. -/
theorem thm_level_signed_of_nodes (hI : TypeIConvLevel)
    (hμ : SignedNodesRefined .mu) (hlam : SignedNodesRefined .liou) :
    (∀ b r d C0 : ℕ, ∀ ε A : ℝ, SpecB2_wf b r d C0 ε A) ∧
    (∀ b r d : ℕ, ∀ ε A : ℝ, SpecB2_unfactored b r d ε A) := by
  have nμ : SignedNodes .mu := ⟨hμ.sharp, hμ.small, signedTypeI_of_conv hI .mu, hμ.typeII⟩
  have nlam : SignedNodes .liou := ⟨hlam.sharp, hlam.small, signedTypeI_of_conv hI .liou, hlam.typeII⟩
  exact ⟨fun b r d C0 ε A => specB2_wf_of_nodes nμ nlam b r d C0 ε A,
    fun b r d ε A => specB2_unfactored_of_nodes nμ nlam b r d ε A⟩

/-- **Main theorem (REDUCED to N_I′ and N_II).** Theorem 1.1(b2) of Paper 1 v4.3, both displays
for `f ∈ {μ, λ}`: the nodes N♯ (`signedSharpTrivial`) and N_sm (`signedSmallTerms`) are proved,
so only the `ν`-free Type I node `TypeIConvLevel` and the Type II node `SignedTypeII` remain. -/
theorem thm_level_signed_of_typeI_typeII (hI : TypeIConvLevel)
    (hμ : SignedTypeII .mu) (hlam : SignedTypeII .liou) :
    (∀ b r d C0 : ℕ, ∀ ε A : ℝ, SpecB2_wf b r d C0 ε A) ∧
    (∀ b r d : ℕ, ∀ ε A : ℝ, SpecB2_unfactored b r d ε A) :=
  thm_level_signed_of_nodes hI ⟨signedSharpTrivial .mu, signedSmallTerms .mu, hμ⟩
    ⟨signedSharpTrivial .liou, signedSmallTerms .liou, hlam⟩

/-- **Main theorem (REDUCED to (b3) and N_II).** Theorem 1.1(b2) of Paper 1 v4.3
(`SpecB1B5.SpecB2_wf`, `SpecB1B5.SpecB2_unfactored`, `f ∈ {μ, λ}`) from Theorem 1.1(b3)
(`SpecB1B5.SpecB3_typeI`, a separate frozen row) and the Type II node `SignedTypeII` for `μ`, `λ`. -/
theorem thm_level_signed_of_b3_typeII
    (hB3 : ∀ b r d C0 : ℕ, ∀ ε A : ℝ, SpecB3_typeI b r d C0 ε A)
    (hμ : SignedTypeII .mu) (hlam : SignedTypeII .liou) :
    (∀ b r d C0 : ℕ, ∀ ε A : ℝ, SpecB2_wf b r d C0 ε A) ∧
    (∀ b r d : ℕ, ∀ ε A : ℝ, SpecB2_unfactored b r d ε A) :=
  thm_level_signed_of_typeI_typeII (typeIConvLevel_of_b3 hB3) hμ hlam

end D1220.B2
