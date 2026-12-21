import Mathlib
import DigitSums.H1.SpecB7LargeBase
import DigitSums.H1.B7LargeBaseWire
import DigitSums.H1.B7LowHeight
import DigitSums.H1.Q13119.Spec
import DigitSums.H1.Q13119.SepElem

open Finset
open scoped BigOperators Classical

noncomputable section

namespace DigitSums.H1.Q13119NS.SepSup

open SpecB7LargeBase (e Phi phi digitAt)
open B7LargeBaseWire (dft digitPhaseProd digitPhaseProd_dft norm_Phi_le_one)
open B7LowHeight (G G_nonneg G_le_one exists_pair_bound prod_le_pow_half)

/-- **Sup-norm half of `eq:blocks-lowmass`.**  If `J ⊆ [0,L)` contains a run of `M` consecutive positions
`s0, …, s0+M-1` and `ν` is the pair bound of `B7LowHeight.exists_pair_bound`, then
`‖F̂(h)‖² ≤ ν^{⌊M/2⌋}` for every `h`. -/
theorem blockPhase_dft_sq_le (b L : ℕ) (hb : 2 ≤ b) (α ν : ℝ) (hν0 : 0 ≤ ν)
    (hpair : ∀ s : ℝ, G b α s * G b α ((b : ℝ) * s) ≤ ν)
    (J : Finset ℕ) (hJ : J ⊆ range L) (s0 M : ℕ) (hrun : ∀ x < M, s0 + x ∈ J) (hL : s0 + M ≤ L) (h : ℕ) :
    ‖dft (b ^ L) (DigitSums.H1.Q13119NS.Spec.blockPhase b α J) h‖ ^ 2 ≤ ν ^ (M / 2) := by
  have hb1 : 1 ≤ b := by omega
  have hfun : DigitSums.H1.Q13119NS.Spec.blockPhase b α J =
      digitPhaseProd b L (fun j => if j ∈ J then α else 0) := by
    funext n; exact DigitSums.H1.Q13119NS.SepElem.blockPhase_eq_digitPhaseProd b L α J hJ n
  rw [hfun, digitPhaseProd_dft b hb, norm_prod, ← Finset.prod_pow]
  set q : ℕ → ℝ := fun j => ‖Phi b ((if j ∈ J then α else 0) - (h : ℝ) / (b : ℝ) ^ (L - j))‖ ^ 2 with hq
  have hq0 : ∀ j, 0 ≤ q j := fun j => sq_nonneg _
  have hq1 : ∀ j, q j ≤ 1 := fun j => by
    have h1 := norm_Phi_le_one b hb1 ((if j ∈ J then α else 0) - (h : ℝ) / (b : ℝ) ^ (L - j))
    have h2 := norm_nonneg (Phi b ((if j ∈ J then α else 0) - (h : ℝ) / (b : ℝ) ^ (L - j)))
    simp only [hq]; nlinarith
  have hsub : Ico s0 (s0 + M) ⊆ range L := by
    intro j hj; rw [mem_Ico] at hj; rw [mem_range]; omega
  have hsplit : ∏ j ∈ range L, q j = (∏ j ∈ Ico s0 (s0 + M), q j) * ∏ j ∈ range L \ Ico s0 (s0 + M), q j := by
    rw [mul_comm, Finset.prod_sdiff hsub]
  have hrest : ∏ j ∈ range L \ Ico s0 (s0 + M), q j ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => hq0 j) (fun j _ => hq1 j)
  have hmid : ∏ j ∈ Ico s0 (s0 + M), q j ≤ ν ^ (M / 2) := by
    rw [Finset.prod_Ico_eq_prod_range, show s0 + M - s0 = M by omega]
    set t0 : ℝ := (h : ℝ) / (b : ℝ) ^ (L - s0) with ht0
    have heq : ∀ x ∈ range M, q (s0 + x) = G b α ((b : ℝ) ^ x * t0) := by
      intro x hx
      rw [mem_range] at hx
      have hmem : s0 + x ∈ J := hrun x hx
      simp only [hq, if_pos hmem, G]
      show ‖Phi b _‖ ^ 2 = phi b _ ^ 2
      unfold phi
      congr 3
      have hexp : L - s0 = x + (L - (s0 + x)) := by omega
      rw [ht0, hexp, pow_add]
      have : (b : ℝ) ^ x ≠ 0 := by positivity
      field_simp
    rw [Finset.prod_congr rfl heq]
    refine prod_le_pow_half hν0 (fun x => G b α ((b : ℝ) ^ x * t0)) (fun x => G_nonneg _ _ _)
      (fun x => G_le_one hb1 _ _) (fun x => ?_) M
    have := hpair ((b : ℝ) ^ x * t0)
    rw [pow_succ]
    convert this using 3; ring
  rw [hsplit]
  calc (∏ j ∈ Ico s0 (s0 + M), q j) * ∏ j ∈ range L \ Ico s0 (s0 + M), q j
      ≤ ν ^ (M / 2) * 1 := mul_le_mul hmid hrest (Finset.prod_nonneg fun j _ => hq0 j) (pow_nonneg hν0 _)
    _ = ν ^ (M / 2) := mul_one _

end DigitSums.H1.Q13119NS.SepSup
