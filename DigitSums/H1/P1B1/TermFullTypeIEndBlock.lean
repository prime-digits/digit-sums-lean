import Mathlib
import DigitSums.H1.P1B1.TermFullBlkList
import DigitSums.H1.P1B1.TermFullTypeIWindow
import DigitSums.H1.StructDecompTerminal

/-!
# prop:term-full Step 2, Type I, for twisted end-block cylinders (Duet E, thread b1blk, 20 Dec 2026)

`typeI_step2_window` (thread b1cyl) needs a compatible block list of the cylinder with three geometric
properties. For a twisted end-block cylinder (`StructDecomp.IsEndBlockCyl b m c K1 Truns r' C`: both
width-`c` collars prescribed, at most `K1` interior prescribed digits, at most `Truns` disjoint runs)
the canonical maximal-segment list `C.blList b 0 m` (`TermFullBlkList`) has

* `npres = #Z ≤ 2c + K1`, `nsegs ≤ K1 + 2 Truns + 2`;
* at most `2 K1 + 2 Truns` block starts in the window `(c, c + M)` when `c + M ≤ m - c`.

So `typeI_step2_endblock` is `typeI_step2_window` with `a0 = c`, `P0 = 2 K1 + 2 Truns` and only
parameter conditions:
`c + winLen K ≤ j0 ≤ m - c`, `s²/2 ≤ j0 - (2c + K1) - l (K1 + 2 Truns + 2)` and the window factor
`64 C_T (b (3 + winLen K log b))^{1 + 2K1 + 2Truns} ≤ exp(η s log b / 4)`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullTypeICyl

open Finset
open scoped BigOperators
open DigitSums.H1.EndBlock DigitSums.H1.P1B1.DivisorMoments DigitSums.H1.P1B1.SegBlocks
open DigitSums.H1.P1B1.WindowClip DigitSums.H1.P1B1.TermFullTypeINum

/-- `#Z ≤ 2c + K1` for an end-block cylinder. -/
lemma endblock_card_Z {b m c K1 Truns r' : ℕ} {C : TwCyl}
    (hC : DigitSums.H1.StructDecomp.IsEndBlockCyl b m c K1 Truns r' C) : C.Z.card ≤ 2 * c + K1 := by
  have h1 : C.Z.card = (C.Z \ DigitSums.H1.StructDecomp.collar m c).card +
      (DigitSums.H1.StructDecomp.collar m c).card := by
    exact (card_sdiff_add_card_eq_card hC.collar_sub).symm
  have h2 : (DigitSums.H1.StructDecomp.collar m c).card ≤ c + c := by
    unfold DigitSums.H1.StructDecomp.collar
    refine (card_union_le _ _).trans ?_
    simp only [card_range, Nat.card_Ico]
    omega
  have := hC.interior
  omega

/-- **Type I Step 2 for a twisted end-block cylinder** (parameter conditions only). -/
theorem typeI_step2_endblock (C : TwCyl) {b m c K1 Truns r' : ℕ} (hb : 2 ≤ b)
    (hC : DigitSums.H1.StructDecomp.IsEndBlockCyl b m c K1 Truns r' C)
    {l : ℕ} (hl : 1 ≤ l) {j0 : ℕ}
    (A Q C0 B : ℕ) (α : ℕ → ℂ) (hα : ∀ u, ‖α u‖ ≤ (T C0 u : ℝ)) (a_q : ℕ → ℕ)
    (hBb : b ∣ B) (hBr : C.r0 ∣ B)
    (Lf Rf : ℕ → ℕ) (hLu : ∀ u, 1 ≤ u → u ≤ Lf u) (hRm : ∀ u, Rf u ≤ b ^ m)
    {s η : ℝ} (hs : 0 < s) (hη : 0 < η) (K : ℕ)
    (hlow : ∀ u : ℕ, 2 ≤ u → (u : ℝ) < Real.exp (η * s * Real.log b) →
      Real.logb b ((u : ℝ) * (C.r0 : ℝ)) + 2 ≤ (l : ℝ))
    (htop : ((A * Q : ℕ) : ℝ) < Real.exp (η * s * Real.log b) * 2 ^ K)
    {CT : ℝ} (hCT : ∀ n : ℕ, 1 ≤ n → (T (C0 + 4) n : ℝ) ≤ CT * Real.sqrt n)
    (hfitM : c + winLen b s η K ≤ j0) (hj0 : j0 ≤ m - c)
    (hl2 : (l : ℝ) ≤ 2 * η * s)
    (hfree : s ^ 2 / 2 ≤ (j0 : ℝ) - (2 * c + K1 : ℕ) - l * (K1 + 2 * Truns + 2 : ℕ))
    (hη2 : η ^ 2 ≤ cb b / (16 * Real.log b))
    (hlarge : ((C0 + 4 : ℕ) : ℝ) * Real.log (1 + η * s * Real.log b) ≤ cb b * s / (10 * η))
    (hbig : 64 * CT * ((b : ℝ) * (3 + (winLen b s η K : ℝ) * Real.log b)) ^ (1 + (2 * K1 + 2 * Truns))
      ≤ Real.exp (η * s * Real.log b / 4)) :
    ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
        ‖α u‖ * ‖∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ x % q = a_q q % q),
            (if x ∈ Ico (Lf u) (Rf u) then ((Real.log ((x : ℝ) / u) : ℝ) : ℂ) else 0) * C.g b x -
            ((q.totient : ℂ))⁻¹ *
            ∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q),
              (if x ∈ Ico (Lf u) (Rf u) then ((Real.log ((x : ℝ) / u) : ℝ) : ℂ) else 0) * C.g b x‖ ≤
      2 * (m * Real.log b) * (3 * (cardZ b m C.Z C.dv : ℝ) * (1 + Real.log (A * Q : ℕ)) ^ (C0 + 4) *
          Real.exp (-(η * Real.log b / 4 * s)) +
        4 * (1 + Real.log A) ^ C0 * ((1 + Real.log Q) ^ 2 * ((b ^ j0 : ℕ) + A) + A * Q)) := by
  have hcol : range c ∪ Ico (m - c) m ⊆ C.Z := hC.collar_sub
  set bs := C.blList b 0 m with hbsdef
  have hbs : C.TCompat b 0 bs := C.blist_tcompat hC.disj 0 m
  have hlen : totLen bs = m := C.totLen_blist b m 0
  have hnp : npres bs ≤ 2 * c + K1 := by
    rw [hbsdef, C.npres_blist_eq b hC.Zsub]; exact endblock_card_Z hC
  have hns : nsegs bs ≤ K1 + 2 * Truns + 2 := by
    have := C.nsegs_blist_endblock b hcol
    rw [← hbsdef] at this
    have h1 := hC.interior
    have h2 := hC.runs
    unfold DigitSums.H1.StructDecomp.collar at h1
    omega
  have hwin : startsIn c (c + winLen b s η K) 0 bs ≤ 2 * K1 + 2 * Truns := by
    have := C.startsIn_blist_endblock b hcol (le_refl c) (show c + winLen b s η K ≤ m - c by omega)
    rw [← hbsdef] at this
    have h1 := hC.interior
    have h2 := hC.runs
    unfold DigitSums.H1.StructDecomp.collar at h1
    omega
  have hfree' : s ^ 2 / 2 ≤ (j0 : ℝ) - npres bs - l * nsegs bs := by
    have e1 : (npres bs : ℝ) ≤ (2 * c + K1 : ℕ) := by exact_mod_cast hnp
    have e2 : (l : ℝ) * nsegs bs ≤ l * (K1 + 2 * Truns + 2 : ℕ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hns) (Nat.cast_nonneg _)
    linarith
  exact typeI_step2_window C hb hC.Zsub hC.disj hl bs hbs hlen (by omega) A Q C0 B α hα a_q hBb hBr
    Lf Rf hLu hRm hs hη K hlow htop hCT c (2 * K1 + 2 * Truns) hwin hfitM hl2 hfree' hη2 hlarge hbig

end DigitSums.H1.P1B1.TermFullTypeICyl

#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.endblock_card_Z
#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.typeI_step2_endblock
