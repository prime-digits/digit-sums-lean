import Mathlib
import DigitSums.H1A.VinogradovProgPhase
import DigitSums.H1A.VinogradovProgPartner
/-!
# Vinogradov Type II block on a progression (Q9117 persist round)

`typeII_prog_block`: for `S = {m ≤ N : m ≡ s (Q)}` with `(s, Q) = 1`, `Bs ⊆ [B, 2B)` consisting of `b` prime to `Q`,
and a Dirichlet approximation `|Q²θ − a₀/v| ≤ 1/v²`, `(a₀, v) = 1`, `v ≥ 2`, with `K₁ = ⌊(K+1)/Q⌋ + 2`, `H = ⌊2B/Q⌋`:
`‖Σ_{a≤K} α_a Σ_{b∈Bs} β_b 1_{ab∈S} e(abθ)‖² ≤ (Σ|α|²)(Σ|β|²)(K₁ + 1 + 2H + 2(H/⌊v/2⌋ + 1)(2K₁ + 4vH_v))`.
-/

namespace H1AVinogradov

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
open scoped BigOperators

noncomputable section

/-- The frequency of a same-class pair: `Q(b − b')θ = ±(|b − b'|/Q)·Q²θ`. -/
theorem prog_pair_dist (Q b b' : ℕ) (θ : ℝ) (hbb : b' % Q = b % Q) :
    distInt ((Q : ℝ) * (((b : ℝ) - b') * θ)) =
      distInt (((((b : ℤ) - b').natAbs / Q : ℕ) : ℝ) * ((Q : ℝ) ^ 2 * θ)) := by
  rcases le_total b' b with h | h
  · have hd := dvd_sub_of_mod_eq hbb.symm h
    have e : ((b : ℤ) - b').natAbs = b - b' := by omega
    rw [e]
    obtain ⟨k, hk⟩ := hd
    rcases Nat.eq_zero_or_pos Q with hQ | hQ
    · subst hQ; simp
    rw [hk, Nat.mul_div_cancel_left _ hQ]
    congr 1
    have : ((b : ℝ) - b') = (Q : ℝ) * k := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hk
      push_cast [h] at this; linarith
    rw [this]; ring
  · have hd := dvd_sub_of_mod_eq hbb h
    have e : ((b : ℤ) - b').natAbs = b' - b := by omega
    rw [e]
    obtain ⟨k, hk⟩ := hd
    rcases Nat.eq_zero_or_pos Q with hQ | hQ
    · subst hQ; simp
    rw [hk, Nat.mul_div_cancel_left _ hQ, ← distInt_neg]
    congr 1
    have : ((b' : ℝ) - b) = (Q : ℝ) * k := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hk
      push_cast [h] at this; linarith
    rw [show ((b : ℝ) - b') = -((b' : ℝ) - b) by ring, this]; ring

/-- Kernel bound for a same-class pair. -/
theorem prog_corr_le_Gf (N Q s K b b' : ℕ) (θ : ℝ) (hQ : 1 ≤ Q) (hb : Nat.Coprime b Q)
    (hbb : b' % Q = b % Q) :
    ‖∑ a ∈ Icc 1 K, progPhase N Q s θ (a * b) * conj (progPhase N Q s θ (a * b'))‖ ≤
      Gf ((K + 1) / Q + 2) ((Q : ℝ) ^ 2 * θ) (((b : ℤ) - b').natAbs / Q) + 1 := by
  rw [prog_corr_eq]
  have hc := prog_corr_bound N K Q s b b' θ hQ hb hbb
  rw [prog_pair_dist Q b b' θ hbb] at hc
  have hK : (((K + 1) / Q : ℕ) : ℝ) + 1 + 1 = (((K + 1) / Q + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hK] at hc
  unfold Gf
  split_ifs with hd
  · linarith [hc.1]
  · have := le_min hc.1 (by linarith [hc.2 hd] : _ ≤ 1 / (2 * distInt _) + 1)
    have hm : min ((((K + 1) / Q + 2 : ℕ) : ℝ)) (1 / (2 * distInt
        (((((b : ℤ) - b').natAbs / Q : ℕ) : ℝ) * ((Q : ℝ) ^ 2 * θ))) + 1) ≤
        min ((((K + 1) / Q + 2 : ℕ) : ℝ)) (1 / (2 * distInt
        (((((b : ℤ) - b').natAbs / Q : ℕ) : ℝ) * ((Q : ℝ) ^ 2 * θ)))) + 1 := by
      rcases min_cases ((((K + 1) / Q + 2 : ℕ) : ℝ)) (1 / (2 * distInt
        (((((b : ℤ) - b').natAbs / Q : ℕ) : ℝ) * ((Q : ℝ) ^ 2 * θ)))) with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]; exact le_trans (min_le_left _ _) (by linarith)
      · rw [h1]; exact min_le_right _ _
    linarith

/-- **Vinogradov Type II block on a progression.** -/
theorem typeII_prog_block (N Q s K B : ℕ) (hQ : 1 ≤ Q) (hs : Nat.Coprime s Q) (Bs : Finset ℕ)
    (hBs : Bs ⊆ Ico B (2 * B)) (hBcop : ∀ b ∈ Bs, Nat.Coprime b Q)
    (θ : ℝ) (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v) (hcop : IsCoprime a₀ (v : ℤ))
    (happ : |(Q : ℝ) ^ 2 * θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) (α β : ℕ → ℂ) :
    ‖∑ a ∈ Icc 1 K, α a * ∑ b ∈ Bs, β b * progPhase N Q s θ (a * b)‖ ^ 2 ≤
      (∑ a ∈ Icc 1 K, ‖α a‖ ^ 2) * (∑ b ∈ Bs, ‖β b‖ ^ 2) *
        ((((K + 1) / Q + 2 : ℕ) : ℝ) + 1 + 2 * ((2 * B / Q : ℕ) : ℝ) +
          2 * (((((2 * B / Q) / (v / 2)) : ℕ) + 1 : ℝ) *
            (2 * (((K + 1) / Q + 2 : ℕ) : ℝ) + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)))) := by
  set K₁ : ℕ := (K + 1) / Q + 2
  set α₂ : ℝ := (Q : ℝ) ^ 2 * θ
  set c : ℕ → ℕ → ℝ := fun b b' =>
    ‖∑ a ∈ Icc 1 K, progPhase N Q s θ (a * b) * conj (progPhase N Q s θ (a * b'))‖
  have hcnn : ∀ b b', 0 ≤ c b b' := fun _ _ => norm_nonneg _
  have hsym : ∀ b b', c b b' = c b' b := by
    intro b b'
    simp only [c]
    rw [← Complex.norm_conj, map_sum]
    congr 1; refine sum_congr rfl fun a _ => ?_
    rw [map_mul, Complex.conj_conj, mul_comm]
  have hGsum : ∑ h ∈ Icc 1 (2 * B / Q), Gf K₁ α₂ h ≤
      (((((2 * B / Q) / (v / 2)) : ℕ) + 1 : ℝ) *
        (2 * K₁ + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1))) := by
    refine H1ASpacing.min_sum_dirichlet_gen α₂ a₀ v hv hcop happ K₁ (Nat.cast_nonneg _) (2 * B / Q)
      (Gf K₁ α₂) ?_
    intro h _
    refine ⟨?_, fun hpos => ?_⟩
    · unfold Gf; split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    · unfold Gf; rw [if_neg hpos.ne']
      refine le_trans (min_le_right _ _) ?_
      rw [div_le_div_iff₀ (by positivity) hpos]; linarith
  have hG0 : Gf K₁ α₂ 0 ≤ K₁ := by
    unfold Gf; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  have hinner : ∀ b ∈ Bs, ∑ b' ∈ Bs, c b b' ≤
      (K₁ : ℝ) + 1 + 2 * ((2 * B / Q : ℕ) : ℝ) +
        2 * (((((2 * B / Q) / (v / 2)) : ℕ) + 1 : ℝ) *
          (2 * K₁ + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1))) := by
    intro b hb
    rw [← sum_filter_add_sum_filter_not Bs (fun b' => b' % Q = b % Q)]
    have hoff : ∑ b' ∈ Bs.filter (fun b' => ¬ b' % Q = b % Q), c b b' = 0 :=
      sum_eq_zero fun b' hb' => prog_corr_zero N Q s K b b' θ hs (mem_filter.mp hb').2
    rw [hoff, add_zero]
    calc ∑ b' ∈ Bs.filter (fun b' => b' % Q = b % Q), c b b'
        ≤ ∑ b' ∈ Bs.filter (fun b' => b' % Q = b % Q),
            (fun h => Gf K₁ α₂ h + 1) (((b : ℤ) - b').natAbs / Q) :=
          sum_le_sum fun b' hb' => prog_corr_le_Gf N Q s K b b' θ hQ (hBcop b hb) (mem_filter.mp hb').2
      _ ≤ (Gf K₁ α₂ 0 + 1) + 2 * ∑ h ∈ Icc 1 (2 * B / Q), (Gf K₁ α₂ h + 1) :=
          partner_sum_prog B Q hQ Bs hBs b hb (fun h => Gf K₁ α₂ h + 1)
            (fun h => by have := Gf_nonneg K₁ α₂ h; linarith)
      _ ≤ _ := by
          rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
          linarith
  calc _ ≤ (∑ a ∈ Icc 1 K, ‖α a‖ ^ 2) * ∑ b ∈ Bs, ∑ b' ∈ Bs, ‖β b‖ * ‖β b'‖ * c b b' :=
        typeII_prog_linear_block N Q s K Bs θ α β
    _ ≤ (∑ a ∈ Icc 1 K, ‖α a‖ ^ 2) * ∑ b ∈ Bs, ‖β b‖ ^ 2 * ∑ b' ∈ Bs, c b b' :=
        mul_le_mul_of_nonneg_left (pair_amgm β c hcnn hsym) (sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ (∑ a ∈ Icc 1 K, ‖α a‖ ^ 2) * ∑ b ∈ Bs, ‖β b‖ ^ 2 *
          ((K₁ : ℝ) + 1 + 2 * ((2 * B / Q : ℕ) : ℝ) +
            2 * (((((2 * B / Q) / (v / 2)) : ℕ) + 1 : ℝ) *
              (2 * K₁ + 4 * v * ∑ k ∈ range (v + 1), 1 / ((k : ℝ) + 1)))) := by
        apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
        exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hinner b hb) (sq_nonneg _)
    _ = _ := by rw [← sum_mul]; ring

end

end H1AVinogradov

#print axioms H1AVinogradov.typeII_prog_block
