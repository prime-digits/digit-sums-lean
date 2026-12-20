import Mathlib
import DigitSums.H1A.SignedEBox
import DigitSums.H1A.ThmMainPartsFinal
import DigitSums.H1A.Box
import DigitSums.H1A.Mass
/-!
# The remaining signed nodes and part (iii) from them (`SignedENodes`)

v4.3 `thm:main`(iii) for `ν ∈ {μ, λ}` follows the unweighted chain of part (ii) with three
changes (v4.3 ll. 1001–1111).  After `SignedEBox` (the analytic one-letter input, proved from
`GapLetter.Inputs`) the open nodes are, for each `ν`:

* `signedSampler ν` — `prop:sampler` with the weight `ν` on odd `m` in place of `Λ`, `1`
  (v4.3 ll. 1027–1061: the identity `μ = 2m − m⋆m⋆1 + b'⋆(b'⋆1)`, its `λ` analogue,
  `τ₃`-weighted Type I via `τ_k^j ≤ τ_{k^j}`, Type II); copy of `InternalSpecs.prop_sampler_at`
  with `W_fn` replaced by `ν`;
* `SignedLetterReduction ν` — `SignedBoxBound ν → signedGapNode ν`: v4.3's elementary reduction of
  the one-letter estimate to the box estimate (Fejér smoothing, two Dirichlet approximations,
  minor arcs on progressions via the signed identity), the signed mirror of
  `GapLetter.LetterReduction`; `signedGapNode` is `GapClose.prop_gap_v43` with `weightDn` replaced
  by `ν·1_odd`;
* `SignedDescent ν` — the descent (`GapCloseDescent`, hard-wired to `weightDn`) run with `ν·1_odd`,
  plus the shell/prefix assembly, ending in `SignedLetter.oddInterval ν`.  Its other inputs
  `prop_box`, `lem_mass` are proved (`D40dBox.prop_box_proved`, `D40cMass.lem_mass_proved`).

`part_iii_of_nodes` : v4.3 `thm:main`(iii) from `GapLetter.Inputs`, [TZ] and these six nodes.
-/

namespace SignedE

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40cWalsh H1Descent
open scoped BigOperators Classical

noncomputable section

/-- **Signed sampler** (open): `prop:sampler` for the weight `ν` on odd `m`. -/
def signedSampler_at (ν : ℕ → ℝ) (W K : ℕ → ℕ) : Prop :=
  ∀ (D mκ b₀ S : ℕ), 2 ≤ D →
    let κ : ℝ := 1 / ((mκ : ℝ) + 5)
    let w : ℝ := 1 / ((W (Nat.pair D mκ) : ℝ) + 1)
    let M_const : ℝ := (K (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1
    ∀ (n b l : ℕ) (lo hi : Fin b → ℕ),
      1 ≤ n → b ≤ b₀ → 1 ≤ l → (l : ℝ) ≤ w * (n : ℝ) + 1 → 2 * l ≤ n →
      (∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n ∧ ((hi j - lo j : ℕ) : ℝ) ≤ w * (n : ℝ) + 1) →
      (∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j) →
      ∀ (E : ℕ → ℂ) (M₀ M u : ℝ),
        0 ≤ M₀ → 0 ≤ M → 0 ≤ u → u ≤ 1 →
        (∀ m ∈ range (2 ^ n), m % 2 = 1 → ‖E m‖ ≤ M₀) →
        (∀ z ∈ cells n l,
          ∃ (ι : Finset ℕ) (coeff : ℕ → ℂ)
            (distT : ℕ → BlockTable lo hi)
            (numOther : ℕ → ℕ)
            (otherT : ∀ α : ℕ, Fin (numOther α) → BlockTable lo hi),
            (∑ α ∈ ι, ‖coeff α‖ ≤ M) ∧
            (∀ α ∈ ι,
              1 ≤ (distT α).t ∧
              BlockTableValid D (distT α) ∧
              (1 + numOther α ≤ S / 2) ∧
              (∀ r : Fin (distT α).t,
                let j := (distT α).idx r
                lo j < hi j ∧
                κ * (n : ℝ) ≤ (lo j : ℝ) ∧
                (hi j : ℝ) ≤ (1 - κ) * (n : ℝ)) ∧
              (∀ q : Fin (numOther α),
                BlockTableValid D (otherT α q) ∧
                ∃ r : Fin (distT α).t,
                  ∀ r' : Fin (otherT α q).t, (otherT α q).idx r' ≠ (distT α).idx r) ∧
              (∀ s : Fin (distT α).t → ℕ,
                (∀ r, 2 ≤ s r ∧ s r ≤ S + 2 * D) →
                cartesianBoxNorm (fun r => hi ((distT α).idx r) - lo ((distT α).idx r))
                  s (distT α).val ≤ u)) ∧
            (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n l m = z →
              E m = ∑ α ∈ ι, coeff α * evalBlockTable (distT α) m *
                ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m)) →
        ∀ (L U : ℕ), 1 ≤ L → L ≤ U → U ≤ 2 ^ n →
            ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
                ((ν m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n‖ ≤
              M_const * (n : ℝ) ^ M_const *
                (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / M_const))

/-- `signedSampler ν` with computable constants (as `prop_sampler`). -/
def signedSampler (ν : ℕ → ℝ) : Prop :=
  ∃ (W K : ℕ → ℕ), Computable W ∧ Computable K ∧ signedSampler_at ν W K

/-- **Signed terminal (one-letter) node** (open): `GapClose.prop_gap_v43` with `weightDn`
replaced by `ν · 1_odd`. -/
def signedGapNode (ν : ℕ → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ cI Cn : ℕ,
    ∀ n : ℕ, 1 ≤ n →
      let k := 8 * n / 25
      let u := 17 * n / 25
      let H : ℝ := (2 : ℝ) ^ u
      ∀ l : ℕ, (l : ℝ) ≤ a * (n : ℝ) → 2 * l ≤ n →
        ∀ (sc : Label → ℂ) (mask : Label → Word n),
          (∀ z ∈ cells n l, ‖sc z‖ ≤ 1) →
          (∀ z ∈ cells n l, ∀ i : Fin n, k ≤ i.val → i.val < u → mask z i = 0) →
          (∀ z ∈ cells n l, ((Finset.univ.filter (fun i : Fin n => mask z i ≠ 0)).card : ℝ) ≤
            Z n / (16 * ((cI : ℝ) + 1))) →
          ∀ (L U : ℕ) (j : ℤ), 2 ^ (n - 1) ≤ L → L ≤ U → U ≤ 2 ^ n →
            ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U),
                (((if m % 2 = 1 then ν m else 0) : ℝ) : ℂ) *
                  (sc (label n l m) * walshChar (mask (label n l m)) (bits n m)) *
                  eC (((j : ℝ) * (m : ℝ)) / H)) / (2 : ℂ) ^ n‖ ≤
              ((Cn : ℝ) + 1) * Real.exp (-(gapY n / ((cI : ℝ) + 1)))

/-- **Signed letter reduction** (open, elementary): the box estimate implies the gap node. -/
def SignedLetterReduction (ν : ℕ → ℝ) : Prop := SignedBoxBound ν → signedGapNode ν

/-- **Signed descent** (open, mechanical): box, mass, signed sampler and signed gap node give the
odd-interval bound. -/
def SignedDescent (ν : ℕ → ℝ) : Prop :=
  prop_box → lem_mass → signedSampler ν → signedGapNode ν → SignedLetter.oddInterval ν

theorem signedGapNode_of_inputs {ν : ℕ → ℝ} (hfam : SignedFamily ν) (hν : ∀ m, |ν m| ≤ 1)
    (hin : GapLetter.Inputs) (hred : SignedLetterReduction ν) : signedGapNode ν :=
  hred (signedBoxBound_of hfam hν hin)

theorem oddInterval_of_nodes {ν : ℕ → ℝ} (hfam : SignedFamily ν) (hν : ∀ m, |ν m| ≤ 1)
    (hin : GapLetter.Inputs) (hdesc : SignedDescent ν) (hsamp : signedSampler ν)
    (hred : SignedLetterReduction ν) : SignedLetter.oddInterval ν :=
  hdesc D40dBox.prop_box_proved D40cMass.lem_mass_proved hsamp
    (signedGapNode_of_inputs hfam hν hin hred)

lemma abs_weightMob_le (m : ℕ) : |weightMob m| ≤ 1 := by
  unfold weightMob; exact_mod_cast ArithmeticFunction.abs_moebius_le_one

/-- **v4.3 `thm:main`(iii)** from the published inputs, [TZ] Thm 1.11, and the open signed
descent, sampler and letter-reduction nodes (for `μ` and `λ`). -/
theorem part_iii_of_nodes (hin : GapLetter.Inputs) (htz : SignedLetter.TaoZiegler12_ICG_F2)
    (hdμ : SignedDescent weightMob) (hsμ : signedSampler weightMob)
    (hrμ : SignedLetterReduction weightMob)
    (hdL : SignedDescent weightLiouville) (hsL : signedSampler weightLiouville)
    (hrL : SignedLetterReduction weightLiouville) : ThmMainV43.part_iii :=
  ThmMainPartsFinal.part_iii_of_odd htz
    (oddInterval_of_nodes signedFamily_mob abs_weightMob_le hin hdμ hsμ hrμ)
    (oddInterval_of_nodes signedFamily_liou abs_weightLiouville_le hin hdL hsL hrL)

end

end SignedE

#print axioms SignedE.signedGapNode_of_inputs
#print axioms SignedE.oddInterval_of_nodes
#print axioms SignedE.part_iii_of_nodes
