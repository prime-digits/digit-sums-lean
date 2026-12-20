import Mathlib
import DigitSums.H1A.SignedESamplerLarge
import DigitSums.H1A.SignedENodes
/-!
# The signed sampler (`SignedESampler`)

* `signedSampler_of_collected : (∀ m, |ν m| ≤ 1) → SignedCollected ν → signedSampler ν`, with the
  computable constants `W = colW` (the width of `prop:sampler`, unchanged) and
  `K = 576 · colK + 577` (absorbing the `36 (n + 3)²` loss of `SignedCollected`);
* `signedSampler_mob : signedSampler weightMob` (PROVED, from `collected_mob`);
* `signedSampler_liou_of_collected : SignedCollected weightLiouville → signedSampler weightLiouville`.
-/

namespace SignedE

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ColumnCS
open scoped BigOperators

noncomputable section

/-- The `K` constant of the signed sampler. -/
def sampK (p : ℕ) : ℕ := 576 * colK p + 577

lemma computable_sampK : Computable sampK := by
  have hu1 : Primrec (fun p : ℕ => (Nat.unpair p).1) := Primrec.fst.comp Primrec.unpair
  have hu2 : Primrec (fun p : ℕ => (Nat.unpair p).2) := Primrec.snd.comp Primrec.unpair
  have a2 := hu1.comp hu2
  have r2 := hu2.comp hu2
  have a3 := hu1.comp r2
  have a4 := hu2.comp r2
  have hK : Primrec colK := pr_colKf hu1 a2 a3 a4
  exact (pr_lin hK 576 577).to_comp

/-- The trivial bound for a weight with `|ν| ≤ 1`. -/
lemma trivial_bound_w {ν : ℕ → ℝ} (hν : ∀ m, |ν m| ≤ 1) {n L U : ℕ} (hn : 1 ≤ n)
    (E : ℕ → ℂ) (M₀ : ℝ) (hM₀ : 0 ≤ M₀)
    (hE : ∀ m ∈ range (2 ^ n), m % 2 = 1 → ‖E m‖ ≤ M₀) :
    ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
        ((ν m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n‖ ≤ (n : ℝ) * M₀ := by
  rw [norm_div, norm_pow, Complex.norm_ofNat]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ h2n_pos]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc ‖∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((ν m : ℝ) : ℂ) * E m‖
      ≤ ∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ‖((ν m : ℝ) : ℂ) * E m‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
          ((n : ℝ) * M₀) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm' := Finset.mem_filter.mp hm
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul ((hν m).trans hn1) (hE m hm'.1 hm'.2.2.2) (norm_nonneg _) (by positivity)
    _ = (((range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1)).card : ℝ) *
          ((n : ℝ) * M₀) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((range (2 ^ n)).card : ℝ) * ((n : ℝ) * M₀) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    _ = (n : ℝ) * M₀ * (2 : ℝ) ^ n := by
        rw [Finset.card_range]; push_cast; ring

/-- Absorbing the loss `36 (n + 3)²` into `M' = 576 M + 2`. -/
lemma lift_const {n Mc M M₀ u : ℝ} (hn : 1 ≤ n) (hMc : 1 ≤ Mc) (hM : 0 ≤ M) (hM₀ : 0 ≤ M₀)
    (hu : 0 ≤ u) :
    36 * (n + 3) ^ 2 * (Mc * n ^ Mc * (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-n / Mc))) ≤
      (576 * Mc + 2) * n ^ (576 * Mc + 2) *
        (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-n / (576 * Mc + 2))) := by
  have hMc0 : 0 < Mc := by linarith
  have hX : M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-n / Mc) ≤
      M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-n / (576 * Mc + 2)) := by
    have : (2 : ℝ) ^ (-n / Mc) ≤ (2 : ℝ) ^ (-n / (576 * Mc + 2)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by linarith) hMc0 (by linarith)
    have : (0 : ℝ) ≤ M + M₀ := by linarith
    nlinarith
  have hX0 : 0 ≤ M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-n / Mc) := by
    have : (0 : ℝ) ≤ M + M₀ := by linarith
    positivity
  have hp1 : n ^ 2 * n ^ Mc ≤ n ^ (576 * Mc + 2) := by
    have e : n ^ 2 * n ^ Mc = n ^ (Mc + 2) := by
      rw [Real.rpow_add (by linarith), Real.rpow_two]; ring
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have hp0 : 0 ≤ n ^ Mc := by positivity
  have hcoef : 36 * (n + 3) ^ 2 * (Mc * n ^ Mc) ≤ (576 * Mc + 2) * n ^ (576 * Mc + 2) := by
    have h1 : 36 * (n + 3) ^ 2 ≤ 576 * n ^ 2 := by nlinarith
    have h2 : 36 * (n + 3) ^ 2 * (Mc * n ^ Mc) ≤ 576 * Mc * (n ^ 2 * n ^ Mc) := by
      have := mul_le_mul_of_nonneg_right h1 (mul_nonneg hMc0.le hp0)
      nlinarith
    have h3 : 576 * Mc * (n ^ 2 * n ^ Mc) ≤ 576 * Mc * n ^ (576 * Mc + 2) :=
      mul_le_mul_of_nonneg_left hp1 (by positivity)
    have h4 : 576 * Mc * n ^ (576 * Mc + 2) ≤ (576 * Mc + 2) * n ^ (576 * Mc + 2) := by
      have : (0 : ℝ) ≤ n ^ (576 * Mc + 2) := by positivity
      nlinarith
    linarith
  calc 36 * (n + 3) ^ 2 * (Mc * n ^ Mc * (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-n / Mc)))
      = 36 * (n + 3) ^ 2 * (Mc * n ^ Mc) *
          (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-n / Mc)) := by ring
    _ ≤ (576 * Mc + 2) * n ^ (576 * Mc + 2) *
        (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-n / (576 * Mc + 2))) :=
        mul_le_mul hcoef hX hX0 (by positivity)

/-- **The signed sampler from the collected bilinear bound.** -/
theorem signedSamplerAt_of_collected {ν : ℕ → ℝ} (hν : ∀ m, |ν m| ≤ 1)
    (hcol : SignedCollected ν) : signedSampler_at ν colW sampK := by
  intro D mκ b₀ S hD κ w M_const n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
    E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU
  have hMc : M_const = 576 * ((colKf D mκ b₀ S : ℝ) + 1) + 2 := by
    show ((sampK (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℕ) : ℝ) + 1 = _
    unfold sampK; rw [colK_pair]; push_cast; ring
  have hw : w = 1 / ((colWf D mκ : ℝ) + 1) := by
    show 1 / ((colW (Nat.pair D mκ) : ℝ) + 1) = _
    rw [colW_pair]
  rw [hw] at hlw hpart_bd
  rw [hMc]
  have hK0 : (0 : ℝ) ≤ (colKf D mκ b₀ S : ℝ) := by positivity
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hn_small : (n : ℝ) ≤ 576 * ((colKf D mκ b₀ S : ℝ) + 1) + 2
  · exact le_trans (trivial_bound_w hν hn E M₀ hM₀ hE_bd)
      (small_n_absorption hn hn_small (by linarith) hM₀ hM hu0)
  · push Not at hn_small
    have hbig : (colKf D mκ b₀ S : ℝ) + 1 < n := by linarith
    have h := large_case_w ν hcol D mκ b₀ S hD n b l lo hi hb hl hlw h2l hpart_bd hpart_uniq E M₀
      M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hbig
    exact h.trans (lift_const hnR (by linarith) hM hM₀ hu0)

theorem signedSampler_of_collected {ν : ℕ → ℝ} (hν : ∀ m, |ν m| ≤ 1)
    (hcol : SignedCollected ν) : signedSampler ν :=
  ⟨colW, sampK, computable_colW, computable_sampK, signedSamplerAt_of_collected hν hcol⟩

/-- **The signed sampler for `μ`** (v4.3 ll. 1027–1061, `ν = μ`), PROVED. -/
theorem signedSampler_mob : signedSampler weightMob :=
  signedSampler_of_collected abs_weightMob_le collected_mob

/-- The signed sampler for `λ`, reduced to its collected bilinear bound. -/
theorem signedSampler_liou_of_collected (h : SignedCollected weightLiouville) :
    signedSampler weightLiouville :=
  signedSampler_of_collected abs_weightLiouville_le h

end

end SignedE

#print axioms SignedE.signedSampler_of_collected
#print axioms SignedE.signedSampler_mob
#print axioms SignedE.signedSampler_liou_of_collected
