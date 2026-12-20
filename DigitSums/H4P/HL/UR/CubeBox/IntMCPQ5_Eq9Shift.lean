import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ5_Eq9Path0

/-!
# App. G, `d = 2` pairs (IntMCPQ5): the offset-shifted transfer

At path `0` the slope of a label `(i, ι)` is the PUBLIC slope `(Q_{k_i})'` at `z₀ + ρ_ι`
(`PMCQ9.labPG_eval_shift`).  So a path-`0` test that involves ONE offset (T1 at path `0`, T2, and
the mixed tests between two corners with the same offset) is a public event shifted by
`ρ_ι`, `|ρ_ι| ≤ X^η`.  Shifting changes the count on `[0, x_N)` by `≤ 2|shift|`
(`card_filter_shift_le`), hence:

* **`eq9_transferShiftMCPQ`**: family failing mass `≤` the UNSHIFTED public count `/(x_N K²)`
  `+ 2S/x_N + C X^{-c}`, for any shift `|sh k₁ k₂| ≤ S` (`c` before `P`, uniform in `ρ`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU

noncomputable section

/-- shifting an event by `c` changes its count on `[0, N)` by at most `2|c|`. -/
theorem card_filter_shift_le (N : ℕ) (c : ℤ) (G : ℤ → Prop) :
    (((Finset.range N).filter (fun x : ℕ => ¬ G ((x : ℤ) + c))).card : ℝ) ≤
      (((Finset.range N).filter (fun x : ℕ => ¬ G (x : ℤ))).card : ℝ) + 2 * |(c : ℝ)| := by
  classical
  -- image in ℤ
  set A := (Finset.range N).filter (fun x : ℕ => ¬ G ((x : ℤ) + c)) with hA
  set B := (Finset.range N).filter (fun x : ℕ => ¬ G (x : ℤ)) with hB
  set f : ℕ → ℤ := fun x => (x : ℤ) + c
  have hinj : Set.InjOn f A := fun a _ b _ h => by simpa [f] using h
  have hAc : A.card = (A.image f).card := (Finset.card_image_of_injOn hinj).symm
  set Bz := B.image (fun x : ℕ => (x : ℤ))
  have hBz : Bz.card = B.card := Finset.card_image_of_injective _ Nat.cast_injective
  set E := Finset.Ico (-|c|) 0 ∪ Finset.Ico (N : ℤ) ((N : ℤ) + |c|)
  have hsub : A.image f ⊆ Bz ∪ E := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    have hx' := Finset.mem_filter.1 hx
    have hxN : x < N := Finset.mem_range.1 hx'.1
    by_cases h0 : 0 ≤ (x : ℤ) + c ∧ (x : ℤ) + c < N
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨((x : ℤ) + c).toNat, ?_, ?_⟩)
      · refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
        rw [Int.toNat_of_nonneg h0.1]; exact hx'.2
      · show (((x : ℤ) + c).toNat : ℤ) = (x : ℤ) + c
        exact Int.toNat_of_nonneg h0.1
    · refine Finset.mem_union_right _ ?_
      simp only [E, f, Finset.mem_union, Finset.mem_Ico]
      rcases lt_or_ge ((x : ℤ) + c) 0 with hl | hl
      · left; constructor <;> cases abs_cases c <;> omega
      · right; constructor <;> cases abs_cases c <;> omega
  have hcard := Finset.card_le_card hsub
  have hE : (E.card : ℤ) ≤ 2 * |c| := by
    have := Finset.card_union_le (Finset.Ico (-|c|) 0) (Finset.Ico (N : ℤ) ((N : ℤ) + |c|))
    simp only [Int.card_Ico] at this
    have h1 : (0 - -|c|).toNat = |c|.toNat := by congr 1; ring
    have h2 : ((N : ℤ) + |c| - (N : ℤ)).toNat = |c|.toNat := by congr 1; ring
    rw [h1, h2] at this
    have h3 : ((|c|.toNat : ℕ) : ℤ) = |c| := Int.toNat_of_nonneg (abs_nonneg c)
    have : (E.card : ℤ) ≤ ((|c|.toNat + |c|.toNat : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; omega
  have hu := Finset.card_union_le Bz E
  have hfin : (A.card : ℤ) ≤ B.card + 2 * |c| := by
    have : A.card ≤ Bz.card + E.card := hAc ▸ (hcard.trans hu)
    rw [hBz] at this
    have : (A.card : ℤ) ≤ (B.card : ℤ) + (E.card : ℤ) := by exact_mod_cast this
    linarith
  have : ((A.card : ℤ) : ℝ) ≤ ((B.card + 2 * |c| : ℤ) : ℝ) := by exact_mod_cast hfin
  push_cast at this
  exact this

/-- **PROVED**: the `d = 2` family transfer for events shifted by `sh k₁ k₂` (`|sh| ≤ S`). -/
theorem eq9_transferShiftMCPQ (b : ℕ) (hb : 2 ≤ b) (q : ℕ) (u : ℝ) (hu : 0 < u) :
    PRegimeQU 2 (fun pp => ∃ c : ℝ, 0 < c ∧ ForPPU b 2 u pp (fun P pcs =>
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K →
        ∀ ρ : (Fin q → Bool) → ℤ, ∀ N : ℕ, ∀ s : PMSched (pcs ν K).H N q,
        PMC.SchedOKPP (pcs ν K) s →
        ∀ (Q : ℤ → ℕ → ℕ → ℕ → (Fin (pcs ν K).H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
          (G : ℕ → ℕ → ℤ → Prop) (sh : ℕ → ℕ → ℤ) (S : ℝ),
        (∀ k1 k2, |((sh k1 k2 : ℤ) : ℝ)| ≤ S) →
        (∀ x M k1 k2 uu t t', G k1 k2 ((x : ℤ) + ∑ h : Fin (pcs ν K).H,
            (pcs ν K).base.q h M * (uu h : ℤ) + sh k1 k2) → Q x M k1 k2 uu t t') →
        PMCQ9.smass (pcs ν K) ρ s Q ≤ (∑ k1 ∈ (pcs ν K).kbox, ∑ k2 ∈ (pcs ν K).kbox,
          (((Finset.range (pcs ν K).xN).filter (fun x : ℕ => ¬ G k1 k2 x)).card : ℝ)) /
          (((pcs ν K).xN : ℝ) * ((pcs ν K).K : ℝ) ^ 2) + 2 * S / ((pcs ν K).xN : ℝ)
          + C * (pcs ν K).Xr ^ (-c))) := by
  refine pregimeQU_mono (eq9_transferMCPQ b hb q u hu) ?_
  rintro pp ⟨c, hc, H⟩
  refine ⟨c, hc, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HT⟩ := H P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C, hC, ν0, fun ν hν K hK ρ N s hs Q G sh S hS hQG => ?_⟩
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have h1 := HT ν hν K hK ρ N s hs Q (fun k1 k2 z => G k1 k2 (z + sh k1 k2)) hQG
  refine h1.trans ?_
  have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hcnt : ∀ k1 k2, (((Finset.range pc.xN).filter
      (fun x : ℕ => ¬ G k1 k2 ((x : ℤ) + sh k1 k2))).card : ℝ) ≤
      (((Finset.range pc.xN).filter (fun x : ℕ => ¬ G k1 k2 (x : ℤ))).card : ℝ) + 2 * S := by
    intro k1 k2
    exact (card_filter_shift_le pc.xN (sh k1 k2) (G k1 k2)).trans (by linarith [hS k1 k2])
  have hkb : (pc.kbox.card : ℝ) = K := by
    show ((Finset.Ico K (2 * K)).card : ℝ) = K
    rw [Nat.card_Ico]; push_cast; rw [show 2 * K - K = K by omega]
  have hsum : (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, (((Finset.range pc.xN).filter
      (fun x : ℕ => ¬ G k1 k2 ((x : ℤ) + sh k1 k2))).card : ℝ)) ≤
      (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
        (((Finset.range pc.xN).filter (fun x : ℕ => ¬ G k1 k2 (x : ℤ))).card : ℝ)) +
        (K : ℝ) ^ 2 * (2 * S) := by
    have := Finset.sum_le_sum fun k1 (_ : k1 ∈ pc.kbox) =>
      Finset.sum_le_sum fun k2 (_ : k2 ∈ pc.kbox) => hcnt k1 k2
    refine this.trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hkb]; ring
  have hxN : 0 ≤ (pc.xN : ℝ) := Nat.cast_nonneg _
  have hD : 0 ≤ (pc.xN : ℝ) * (K : ℝ) ^ 2 := by positivity
  have hfin : (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, (((Finset.range pc.xN).filter
      (fun x : ℕ => ¬ G k1 k2 ((x : ℤ) + sh k1 k2))).card : ℝ)) / ((pc.xN : ℝ) * (K : ℝ) ^ 2) ≤
      (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
        (((Finset.range pc.xN).filter (fun x : ℕ => ¬ G k1 k2 (x : ℤ))).card : ℝ)) /
        ((pc.xN : ℝ) * (K : ℝ) ^ 2) + 2 * S / (pc.xN : ℝ) := by
    rcases eq_or_lt_of_le hxN with h0 | h0
    · rw [← h0]; simp
    · have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
      rw [div_add_div _ _ (by positivity) h0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right hsum (by positivity :
        (0 : ℝ) ≤ (pc.xN : ℝ) * (K : ℝ) ^ 2 * (pc.xN : ℝ))
      nlinarith
  show (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, (((Finset.range pc.xN).filter
      (fun x : ℕ => ¬ G k1 k2 ((x : ℤ) + sh k1 k2))).card : ℝ)) / ((pc.xN : ℝ) * (K : ℝ) ^ 2)
      + C * pc.Xr ^ (-c) ≤ (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
        (((Finset.range pc.xN).filter (fun x : ℕ => ¬ G k1 k2 (x : ℤ))).card : ℝ)) /
        ((pc.xN : ℝ) * (K : ℝ) ^ 2) + 2 * S / (pc.xN : ℝ) + C * pc.Xr ^ (-c)
  linarith [hfin]

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.card_filter_shift_le
#print axioms H4P.HL.UR.DC.IntMCPQ.eq9_transferShiftMCPQ
