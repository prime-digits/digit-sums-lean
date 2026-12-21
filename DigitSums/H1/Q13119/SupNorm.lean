import Mathlib
import DigitSums.H1.SpecB7LargeBase
import DigitSums.H1.B7LargeBaseWire
import DigitSums.H1.B7LowHeight
import DigitSums.H1.Q13119.Spec
import DigitSums.H1.Q13119.SepElem
import DigitSums.H1.Q13119.SepSup
import DigitSums.H1.Q13119.Nodes

open Finset
open scoped BigOperators Classical

noncomputable section

namespace DigitSums.H1.Q13119NS.SupNorm

open B7LargeBaseWire (dft norm_Phi_le_one)
open DigitSums.H1.Q13119NS.Spec DigitSums.H1.Q13119NS.Nodes

/-- A union of at most `r` intervals contains one interval (run) with `|J| ≤ r · (its length)`. -/
lemma run_exists (J : Finset ℕ) (r : ℕ) (hr : 1 ≤ r) (hJ : UnionOfIntervals J r) :
    ∃ s0 M : ℕ, (∀ x < M, s0 + x ∈ J) ∧ J.card ≤ r * M := by
  obtain ⟨s, l, hJ⟩ := hJ
  haveI : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r)) l ⟨⟨0, by omega⟩, mem_univ _⟩
  refine ⟨s i0, l i0, ?_, ?_⟩
  · intro x hx
    rw [hJ, mem_biUnion]
    exact ⟨i0, mem_univ _, by rw [mem_Ico]; omega⟩
  · rw [hJ]
    calc (Finset.univ.biUnion fun i => Finset.Ico (s i) (s i + l i)).card
        ≤ ∑ i : Fin r, (Finset.Ico (s i) (s i + l i)).card := Finset.card_biUnion_le
      _ = ∑ i : Fin r, l i := by simp
      _ ≤ ∑ _i : Fin r, l i0 := Finset.sum_le_sum (fun i _ => hi0 i (mem_univ _))
      _ = r * l i0 := by simp

/-- **Sup-norm half of node SB-2** (`‖F̂‖_∞ ≪ N^{-δ}`, `eq:blocks-lowmass`, first bound), proved from
the pair bound `B7LowHeight.exists_pair_bound`. -/
theorem blocksSupNorm : ∀ (b : ℕ) (α : ℝ) (r : ℕ) (θ γ C0 : ℝ), SepHyp b α r θ γ C0 →
    ∃ δ K : ℝ, 0 < δ ∧ ∀ N : ℕ, 2 ≤ N → ∀ J : Finset ℕ, AdmJ b r γ C0 N J →
      ∀ h : ℕ, ‖dft (b ^ Lof b N) (blockPhase b α J) h‖ ≤ K * (N : ℝ) ^ (-δ) := by
  intro b α r θ γ C0 hyp
  obtain ⟨hb, hα, hr, -, -, hγ, hC0, -⟩ := hyp
  obtain ⟨ν, hν1, hν2, hpair⟩ := B7LowHeight.exists_pair_bound hb hα
  have hν0 : 0 < ν := by linarith
  have hlogν : Real.log ν < 0 := Real.log_neg hν0 hν2
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hlogb : 0 < Real.log b := Real.log_pos hb'
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨-(γ / (4 * r)) * Real.log ν / Real.log b, ν ^ (-((C0 / r + 1) / 4)), ?_, ?_⟩
  · have : 0 < -(γ / (4 * r)) * Real.log ν := by
      have : 0 < γ / (4 * r) := by positivity
      nlinarith
    exact div_pos this hlogb
  intro N hN J hJ h
  obtain ⟨hJL, hJU, hJc⟩ := hJ
  obtain ⟨s0, M, hrun, hcard⟩ := run_exists J r hr hJU
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set Lr := Lof b N with hLr
  -- ‖F̂‖² ≤ ν^(M/2)
  have hsq : ‖dft (b ^ Lr) (blockPhase b α J) h‖ ^ 2 ≤ ν ^ (M / 2) := by
    by_cases hM : M = 0
    · subst hM
      exact DigitSums.H1.Q13119NS.SepSup.blockPhase_dft_sq_le b Lr hb α ν hν0.le hpair J hJL 0 0 (fun x hx => by omega)
        (by omega) h
    · have hmem := hrun (M - 1) (by omega)
      have hlt : s0 + (M - 1) < Lr := mem_range.mp (hJL hmem)
      exact DigitSums.H1.Q13119NS.SepSup.blockPhase_dft_sq_le b Lr hb α ν hν0.le hpair J hJL s0 M hrun (by omega) h
  have hn0 : 0 ≤ ‖dft (b ^ Lr) (blockPhase b α J) h‖ := norm_nonneg _
  -- ‖F̂‖ ≤ ν^((M-1)/4)
  have hstep1 : ‖dft (b ^ Lr) (blockPhase b α J) h‖ ≤ ν ^ (((M : ℝ) - 1) / 4) := by
    have h1 : ‖dft (b ^ Lr) (blockPhase b α J) h‖ ≤ ν ^ (((M / 2 : ℕ) : ℝ) / 2) := by
      have h2 : ν ^ (((M / 2 : ℕ) : ℝ) / 2) = Real.sqrt (ν ^ (M / 2)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hν0.le]
        congr 1; ring
      rw [h2]
      exact Real.le_sqrt_of_sq_le hsq
    refine h1.trans ?_
    apply Real.rpow_le_rpow_of_exponent_ge hν0 hν2.le
    have : (M : ℝ) - 1 ≤ 2 * ((M / 2 : ℕ) : ℝ) := by
      have : M ≤ 2 * (M / 2) + 1 := by omega
      have : (M : ℝ) ≤ 2 * ((M / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    linarith
  -- M ≥ (γ log_b N - C0) / r
  have hMge : (γ * Real.logb (b : ℝ) N - C0) / r ≤ M := by
    have h1 : γ * Real.logb (b : ℝ) N - C0 ≤ (J.card : ℝ) := by
      have := (abs_le.mp hJc).1; linarith
    have h2 : (J.card : ℝ) ≤ r * M := by exact_mod_cast hcard
    rw [div_le_iff₀ hr']; linarith
  have hstep2 : ν ^ (((M : ℝ) - 1) / 4) ≤ ν ^ (((γ * Real.logb (b : ℝ) N - C0) / r - 1) / 4) := by
    apply Real.rpow_le_rpow_of_exponent_ge hν0 hν2.le
    linarith
  have hid : ν ^ (((γ * Real.logb (b : ℝ) N - C0) / r - 1) / 4)
      = ν ^ (-((C0 / r + 1) / 4)) * (N : ℝ) ^ (-(-(γ / (4 * r)) * Real.log ν / Real.log b)) := by
    have e1 : ((γ * Real.logb (b : ℝ) N - C0) / r - 1) / 4
        = -((C0 / r + 1) / 4) + (γ / (4 * r)) * Real.logb (b : ℝ) N := by
      field_simp; ring
    rw [e1, Real.rpow_add hν0]
    congr 1
    rw [Real.rpow_def_of_pos hν0, Real.rpow_def_of_pos hNpos]
    congr 1
    unfold Real.logb
    field_simp
  calc ‖dft (b ^ Lr) (blockPhase b α J) h‖ ≤ ν ^ (((M : ℝ) - 1) / 4) := hstep1
    _ ≤ _ := hstep2
    _ = _ := hid

end DigitSums.H1.Q13119NS.SupNorm
