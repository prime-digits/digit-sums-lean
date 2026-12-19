import Mathlib
import DigitSums.H1A.LetterRedFreq2
import DigitSums.H1A.LetterRedFejer
import DigitSums.H1A.GapLetterGap
/-!
# One pattern on one top cell: Fejér smoothing + the per-frequency dichotomy

`top_cell`: for a top-cell subinterval `[A, B)`, a weight `h(m mod 2^G)` (`|h| ≤ 1`), a Walsh
pattern `p ⊆ [G, n − l)` with `|p| ≤ w`, and the twist `e(jm/2^u)`,
`|Σ Λ̃(m) h(m mod 2^G) (Π_{i∈p} (−1)^{bit_i m}) e(jm/2^u)| ≤
  fmass(2^{3κ})^{|p|} K (n+1)^D 2^{n−l} e^{−c₁κ} + 19 (n+2) |p| 2^{n−l} 2^{−κ}`.
The gap of `p` inside `[u, n − 2l − κ − 1)` gives the hypotheses of `freq_top`
(`GapLetter.small_denominator_two_power`).
-/

namespace LetterRed

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators

noncomputable section

/-- Per-bit smoothing error with `H = 2^{3κ}`, `ρ = 2^{i−κ−2}`. -/
lemma bit_error_le {n l κ i A B : ℕ} (hi1 : 3 * κ + 2 ≤ i) (hi2 : i < n - l)
    (hBA : B - A ≤ 2 ^ (n - l)) :
    ∑ m ∈ Ico A B, ‖sqw i m - sm (2 ^ (3 * κ)) i m‖ ≤
      19 * (2 : ℝ) ^ (n - l) * ((2 : ℝ) ^ κ)⁻¹ := by
  have hH : 0 < 2 ^ (3 * κ) := by positivity
  have hHP : 2 ^ (3 * κ) < 2 ^ (i + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hρ : 0 < 2 ^ (i - κ - 2) := by positivity
  refine le_trans (sum_sqw_sub_sm_le hH hHP hρ A B) ?_
  have e1 : ((2 : ℝ) ^ (i + 1)) ^ 2 / (4 * ((2 ^ (3 * κ) : ℕ) : ℝ) * (((2 ^ (i - κ - 2) : ℕ) : ℝ)) ^ 2) =
      16 * ((2 : ℝ) ^ κ)⁻¹ := by
    push_cast
    rw [← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity)]
    rw [← pow_mul, ← pow_mul]
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  rw [e1]
  have hBAR : ((B - A : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n - l) := by exact_mod_cast hBA
  have h2 : ((((B - A) / 2 ^ i + 2) * (2 * 2 ^ (i - κ - 2)) : ℕ) : ℝ) ≤
      3 / 2 * (2 : ℝ) ^ (n - l) * ((2 : ℝ) ^ κ)⁻¹ := by
    have hq : (((B - A) / 2 ^ i : ℕ) : ℝ) * 2 ^ i ≤ (2 : ℝ) ^ (n - l) := by
      have : (B - A) / 2 ^ i * 2 ^ i ≤ B - A := Nat.div_mul_le_self _ _
      exact le_trans (by exact_mod_cast this) hBAR
    have hi' : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ (n - l) := pow_le_pow_right₀ (by norm_num) (by omega)
    have e2 : (2 : ℝ) * 2 ^ (i - κ - 2) = 2 ^ i * ((2 : ℝ) ^ κ)⁻¹ / 2 := by
      rw [eq_div_iff (by norm_num), ← div_eq_mul_inv, eq_div_iff (by positivity)]
      rw [show (2 : ℝ) * 2 ^ (i - κ - 2) * 2 * 2 ^ κ = 2 ^ (i - κ - 2 + 2 + κ) by
        rw [pow_add, pow_add]; ring]
      congr 1; omega
    push_cast
    rw [e2]
    have hk : (0 : ℝ) < ((2 : ℝ) ^ κ)⁻¹ := by positivity
    have : (2 : ℝ) ^ i * 2 ≤ (2 : ℝ) ^ (n - l) := by rw [← pow_succ]; exact hi'
    nlinarith
  nlinarith [(by positivity : (0 : ℝ) < ((2 : ℝ) ^ κ)⁻¹)]

/-- `fmass(2^{3κ}) ≤ 8 (κ + 1)`. -/
lemma fmass_le (κ : ℕ) : fmass (2 ^ (3 * κ)) ≤ 8 * ((κ : ℝ) + 1) := by
  unfold fmass
  have h1 : (((2 ^ (3 * κ) : ℕ) : ℝ) + 1) ≤ (2 : ℝ) ^ (3 * κ + 1) := by
    push_cast; rw [pow_succ]; have : (1 : ℝ) ≤ 2 ^ (3 * κ) := one_le_pow₀ (by norm_num); linarith
  have h2 : Real.log (((2 ^ (3 * κ) : ℕ) : ℝ) + 1) ≤ (3 * κ + 1 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
  have hl := log_two_lt_one
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  push_cast at h2 ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) κ]

theorem top_cell (hmin : MinorAPBound) (hbox : GapLetter.BoxMajorBound) :
    ∃ c₁ > (0 : ℝ), ∃ (K : ℝ) (D : ℕ), ∀ (n l κ G A B u w : ℕ) (h : ℕ → ℂ) (p : Finset ℕ) (j : ℤ),
      1 ≤ G → (κ : ℝ) ≤ gapY n → 1000 * (3 * G + 2 * l + κ + 2) ≤ n →
      3 * κ + 2 ≤ G → 2 * G ≤ u → u ≤ n - 2 * l - κ - 1 →
      4 * κ + w ≤ (n - 2 * l - κ - 1 - u) / (w + 1) →
      2 ^ (n - 1) ≤ A → A ≤ B → B ≤ 2 ^ n → B - A ≤ 2 ^ (n - l) → (∀ x, ‖h x‖ ≤ 1) →
      p.card ≤ w → (∀ i ∈ p, G ≤ i ∧ i < n - l) →
      ‖∑ m ∈ Ico A B, ((weightDn m : ℝ) : ℂ) * h (m % 2 ^ G) * (∏ i ∈ p, sqw i m) *
          eC ((j : ℝ) / 2 ^ u * m)‖ ≤
        fmass (2 ^ (3 * κ)) ^ p.card * (K * ((n : ℝ) + 1) ^ D * (2 : ℝ) ^ (n - l) *
          Real.exp (-(c₁ * κ))) +
        ((n : ℝ) + 2) * (p.card * (19 * (2 : ℝ) ^ (n - l) * ((2 : ℝ) ^ κ)⁻¹)) := by
  obtain ⟨c₁, hc₁, K, D, hfreq⟩ := freq_top hmin hbox
  refine ⟨c₁, hc₁, K, D, ?_⟩
  intro n l κ G A B u w h p j hG hκ hn hG3 h2Gu hu hgapw hA hAB hBn hBA hh hpw hp
  set H := 2 ^ (3 * κ) with hHdef
  set g : ℕ → ℂ := fun m => ((weightDn m : ℝ) : ℂ) * h (m % 2 ^ G) with hg
  have hsplit : ∑ m ∈ Ico A B, ((weightDn m : ℝ) : ℂ) * h (m % 2 ^ G) * (∏ i ∈ p, sqw i m) *
      eC ((j : ℝ) / 2 ^ u * m) =
      ∑ m ∈ Ico A B, g m * (∏ i ∈ p, sm H i m) * eC ((j : ℝ) / 2 ^ u * m) +
      ∑ m ∈ Ico A B, g m * (∏ i ∈ p, sqw i m - ∏ i ∈ p, sm H i m) * eC ((j : ℝ) / 2 ^ u * m) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun m _ => ?_; simp only [hg]; ring
  rw [hsplit]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · -- main term: Fejér expansion and the per-frequency bound
    apply prod_sm_sum_le (by positivity) g (Ico A B) _ p
      (fun i hi => Nat.pow_le_pow_right (by norm_num) (by have := (hp i hi).1; omega))
    intro c hc
    -- the gap of `p` above `u`
    obtain ⟨gg, hug, hgw, hgap⟩ := GapLetter.exists_free_gap p w u (n - 2 * l - κ - 1) hpw hu
    set Δ := (n - 2 * l - κ - 1 - u) / (w + 1)
    have hcM : ∀ i ∈ p, |(c i : ℝ)| ≤ (H : ℝ) := by
      intro i hi; have := hc i hi; exact_mod_cast this.le
    have hΔ : ∀ v : ℕ, v ≤ 2 ^ κ → (v : ℝ) * p.card * (H : ℝ) < 2 ^ Δ := by
      intro v hv
      have h1 : (v : ℝ) ≤ 2 ^ κ := by exact_mod_cast hv
      have h2 : (p.card : ℝ) ≤ w := by exact_mod_cast hpw
      have h3 : (w : ℝ) < 2 ^ w := by exact_mod_cast Nat.lt_two_pow_self
      have h4 : (2 : ℝ) ^ (κ + 3 * κ + w) ≤ 2 ^ Δ := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_add, pow_add] at h4
      have hHR : (H : ℝ) = 2 ^ (3 * κ) := by rw [hHdef]; push_cast; rfl
      rw [hHR]
      have h5 : (v : ℝ) * p.card * 2 ^ (3 * κ) ≤ 2 ^ κ * w * 2 ^ (3 * κ) := by gcongr
      have h6 : (2 : ℝ) ^ κ * w * 2 ^ (3 * κ) < 2 ^ κ * 2 ^ (3 * κ) * 2 ^ w := by
        have hP : (0 : ℝ) < 2 ^ κ * 2 ^ (3 * κ) := by positivity
        have := mul_lt_mul_of_pos_left h3 hP
        linarith
      linarith
    have hdy : ∀ s : ℕ, s ≤ gg → ∀ (X : ℕ), 2 * (2 : ℝ) ^ (gg - s) ≤ X →
        ∀ (a : ℤ) (v : ℕ), 0 < v → v ≤ 2 ^ κ → IsCoprime a (v : ℤ) →
        |(2 : ℝ) ^ s * ((j : ℝ) / 2 ^ u + ∑ i ∈ p, (c i : ℝ) / 2 ^ (i + 1)) - a / v| ≤
          1 / ((v : ℝ) * X) → ∃ e, v = 2 ^ e := by
      intro s hs X hX a v hv hvκ hcop happ
      have hd := GapLetter.small_denominator_two_power p c (H : ℝ) (by positivity) hcM j u gg Δ s
        hug hs hgap hv hcop happ hX (hΔ v hvκ)
      have hd' : v ∣ 2 ^ (gg - s) := by exact_mod_cast hd
      obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd'
      exact ⟨e, he⟩
    have hθ := hfreq n l κ G A B h ((j : ℝ) / 2 ^ u + ∑ i ∈ p, (c i : ℝ) / 2 ^ (i + 1)) hG hκ hn hA hAB
      hBn hBA hh
      (fun a v hv hvκ hcop happ => hdy G (by omega) _ (by
        push_cast
        rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)) a v hv hvκ hcop happ)
      (fun a v hv hvκ hcop happ => hdy (2 * G) (by omega) _ (by
        push_cast
        rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)) a v hv hvκ hcop happ)
    simpa only [hg] using hθ
  · -- smoothing error
    calc _ ≤ ∑ m ∈ Ico A B, ‖g m * (∏ i ∈ p, sqw i m - ∏ i ∈ p, sm H i m) *
          eC ((j : ℝ) / 2 ^ u * m)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Ico A B, ((n : ℝ) + 2) * ∑ i ∈ p, ‖sqw i m - sm H i m‖ := by
          refine sum_le_sum fun m hm => ?_
          rw [norm_mul, eC_norm, mul_one, norm_mul]
          have hmB := (mem_Ico.1 hm).2
          have h1 : ‖g m‖ ≤ (n : ℝ) + 2 := by
            simp only [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc |weightDn m| * ‖h (m % 2 ^ G)‖ ≤ ((n : ℝ) + 2) * 1 :=
                  mul_le_mul (abs_weightDn_le' (by omega)) (hh _) (norm_nonneg _) (by positivity)
              _ = _ := mul_one _
          apply mul_le_mul h1 _ (norm_nonneg _) (by positivity)
          apply norm_prod_sub_prod_le
          · intro i _; rw [sqw_norm]
          · intro i hi
            exact sm_norm_le (by positivity) (Nat.pow_le_pow_right (by norm_num)
              (by have := (hp i hi).1; omega)) m
      _ = ((n : ℝ) + 2) * ∑ i ∈ p, ∑ m ∈ Ico A B, ‖sqw i m - sm H i m‖ := by
          rw [← mul_sum, sum_comm]
      _ ≤ ((n : ℝ) + 2) * ∑ i ∈ p, 19 * (2 : ℝ) ^ (n - l) * ((2 : ℝ) ^ κ)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine sum_le_sum fun i hi => ?_
          exact bit_error_le (by have := (hp i hi).1; omega) (hp i hi).2 hBA
      _ = _ := by rw [sum_const, nsmul_eq_mul]

end

end LetterRed

#print axioms LetterRed.top_cell
