import Mathlib
import DigitSums.H1A.LetterRedMajor
import DigitSums.H1A.Spacing
import DigitSums.H1A.VinogradovProgression
/-!
# Per-frequency estimate on a top cell (v4.3 ll. 922–964)

For a frequency `θ` and a weight `h(m mod 2^G)` on a subinterval of a top cell, two Dirichlet
approximations (`α₁ = 2^G θ`, cap `X₁`; `α₂ = 2^{2G} θ`, cap `X₂`) give the dichotomy:
both denominators `> V = 2^κ` (minor arcs, `MinorAPBound` on each residue class mod `2^G`), or
one denominator `≤ V`, which the gap argument makes a power of `2` (hypothesis `hdy`), so that
`θ = a/2^e + β` with a slow `β` and `major_interval` applies.

`MinorAPBound` is the short-interval Vinogradov bound for `Λ` on a progression (Vaughan's
identity, Type I with `α₁ = qθ`, Type II with `α₂ = q²θ`); it is elementary and stated here as a
`Prop`.
-/

namespace LetterRed

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler
open scoped BigOperators

noncomputable section

/-- **Short-interval minor-arc bound for `Λ` on a progression** (elementary; Vaughan's identity
with cut-offs `N^{1/5}`, Type I sums with `α₁ = qθ`, Type II sums with `α₂ = q²θ`). -/
def MinorAPBound : Prop :=
  ∃ C : ℝ, ∃ D : ℕ, ∀ (N X Y q x : ℕ) (θ : ℝ) (a₁ a₂ : ℤ) (v₁ v₂ : ℕ),
    2 ≤ N → N ≤ 4 * X → X + Y ≤ N → 1 ≤ q → Nat.Coprime x q →
    2 ≤ v₁ → IsCoprime a₁ (v₁ : ℤ) → |(q : ℝ) * θ - a₁ / v₁| ≤ 1 / (v₁ : ℝ) ^ 2 →
    2 ≤ v₂ → IsCoprime a₂ (v₂ : ℤ) → |(q : ℝ) ^ 2 * θ - a₂ / v₂| ≤ 1 / (v₂ : ℝ) ^ 2 →
    ‖∑ m ∈ (Ico X (X + Y)).filter (fun m => m % q = x % q),
        ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * eC (θ * m)‖ ≤
      C * (Real.log N + 1) ^ D *
        ((Y : ℝ) / (q * v₁) + Y / (q * Real.sqrt v₂) + v₁ + Real.sqrt (N * v₂) +
          (N : ℝ) ^ (9 / 10 : ℝ))

/-- Reduced Dirichlet approximation with cap `X`. -/
lemma dirichlet_reduced (α : ℝ) (X : ℕ) (hX : 1 ≤ X) :
    ∃ (a : ℤ) (v : ℕ), 1 ≤ v ∧ v ≤ X ∧ IsCoprime a (v : ℤ) ∧
      |α - a / v| ≤ 1 / ((v : ℝ) * X) := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α (n := X) (by omega)
  refine ⟨r.num, r.den, r.den_pos, hden, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one]
    have := r.reduced
    simpa [Int.gcd] using this
  · have hc : (r : ℝ) = r.num / r.den := Rat.cast_def r
    rw [← hc]
    refine le_trans hr ?_
    have hv : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have hX' : (0 : ℝ) < X := by exact_mod_cast hX
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith

lemma distInt_lower {α : ℝ} {a : ℤ} {v X : ℕ} (hv : 2 ≤ v) (hX : 2 ≤ X)
    (hcop : IsCoprime a (v : ℤ)) (h : |α - a / v| ≤ 1 / ((v : ℝ) * X)) :
    1 / (2 * (v : ℝ)) ≤ distInt α := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hndvd : ¬ (v : ℤ) ∣ a := by
    intro hd
    have h1 : IsUnit (v : ℤ) := hcop.isUnit_of_dvd' hd (dvd_refl _)
    rw [Int.isUnit_iff] at h1; omega
  have h1 := H1ASpacing.distInt_ratio_ge (c := a) (show 0 < v by omega) hndvd
  have h2 := H1ASpacing.distInt_le_add ((a : ℝ) / v) (α - a / v)
  rw [show (a : ℝ) / v + (α - a / v) = α by ring] at h2
  have h3 : 1 / ((v : ℝ) * X) ≤ 1 / (2 * v) := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  have h4 : 1 / (v : ℝ) = 1 / (2 * v) + 1 / (2 * v) := by field_simp; ring
  linarith

/-- Geometric sums over a progression in `[A, B)`. -/
lemma ap_geom (A B q x : ℕ) (hq : 1 ≤ q) (θ : ℝ) (hd : distInt ((q : ℝ) * θ) ≠ 0) :
    ‖∑ m ∈ (Ico A B).filter (fun m => m % q = x % q), eC (θ * m)‖ ≤ 1 / distInt ((q : ℝ) * θ) := by
  rcases le_or_gt A B with hAB | hAB
  · have hsub : (range A).filter (fun m => m % q = x % q) ⊆ (range B).filter (fun m => m % q = x % q) :=
      filter_subset_filter _ (range_subset_range.2 hAB)
    have hdiff : (Ico A B).filter (fun m => m % q = x % q) =
        (range B).filter (fun m => m % q = x % q) \ (range A).filter (fun m => m % q = x % q) := by
      ext m; simp only [mem_filter, mem_Ico, mem_range, mem_sdiff]; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h2, h3⟩, fun h => by omega⟩
      · rintro ⟨⟨h2, h3⟩, h4⟩; exact ⟨⟨by by_contra hh; exact h4 ⟨by omega, h3⟩, h2⟩, h3⟩
    rw [hdiff, sum_sdiff_eq_sub hsub]
    have hB := (H1AVinogradov.prog_column_bound B q x hq θ).2 hd
    have hA := (H1AVinogradov.prog_column_bound A q x hq θ).2 hd
    simp_rw [mul_comm θ] at *
    have hpos : 0 < distInt ((q : ℝ) * θ) := lt_of_le_of_ne (distInt_nonneg _) (Ne.symm hd)
    calc _ ≤ ‖∑ m ∈ (range B).filter (fun m => m % q = x % q), eC ((m : ℝ) * θ)‖ +
          ‖∑ m ∈ (range A).filter (fun m => m % q = x % q), eC ((m : ℝ) * θ)‖ := norm_sub_le _ _
      _ ≤ 1 / (2 * distInt ((q : ℝ) * θ)) + 1 / (2 * distInt ((q : ℝ) * θ)) := add_le_add hB hA
      _ = _ := by field_simp; ring
  · have : (Ico A B).filter (fun m => m % q = x % q) = ∅ := by
      ext m; simp only [mem_filter, mem_Ico, Finset.notMem_empty, iff_false]; omega
    rw [this, sum_empty, norm_zero]
    have := distInt_nonneg ((q : ℝ) * θ); positivity

/-- Splitting a sum by residues modulo `q`. -/
lemma sum_by_residue (I : Finset ℕ) (q : ℕ) (hq : 0 < q) (f : ℕ → ℂ) :
    ∑ m ∈ I, f m = ∑ x ∈ range q, ∑ m ∈ I.filter (fun m => m % q = x % q), f m := by
  rw [← sum_fiberwise_of_maps_to (s := I) (t := range q) (g := fun m => m % q)
    (fun m _ => mem_range.2 (Nat.mod_lt _ hq))]
  refine sum_congr rfl fun x hx => ?_
  rw [Nat.mod_eq_of_lt (mem_range.1 hx)]

/-- **Minor-arc case on a top cell.** -/
theorem minor_top (hmin : MinorAPBound) :
    ∃ C : ℝ, ∃ D : ℕ, 0 ≤ C ∧ ∀ (N A B G : ℕ) (h : ℕ → ℂ) (θ : ℝ) (a₁ a₂ : ℤ) (v₁ v₂ X₁ : ℕ),
      2 ≤ N → N ≤ 4 * A → A ≤ B → B ≤ N → 1 ≤ G → (∀ x, ‖h x‖ ≤ 1) →
      2 ≤ v₁ → 2 ≤ X₁ → IsCoprime a₁ (v₁ : ℤ) → v₁ ≤ X₁ →
      |(2 : ℝ) ^ G * θ - a₁ / v₁| ≤ 1 / ((v₁ : ℝ) * X₁) →
      2 ≤ v₂ → IsCoprime a₂ (v₂ : ℤ) → |((2 : ℝ) ^ G) ^ 2 * θ - a₂ / v₂| ≤ 1 / (v₂ : ℝ) ^ 2 →
      ‖∑ m ∈ Ico A B, ((weightDn m : ℝ) : ℂ) * h (m % 2 ^ G) * eC (θ * m)‖ ≤
        (2 : ℝ) ^ G * (C * (Real.log N + 1) ^ D *
          (((B - A : ℕ) : ℝ) / (2 ^ G * v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) + v₁ +
            Real.sqrt (N * v₂) + (N : ℝ) ^ (9 / 10 : ℝ)) + 4 * v₁) := by
  obtain ⟨C, D, hC⟩ := hmin
  refine ⟨|C| + 2, D, by positivity, ?_⟩
  intro N A B G h θ a₁ a₂ v₁ v₂ X₁ hN hNA hAB hBN hG hh hv₁ hX₁ hc₁ hvX h₁ hv₂ hc₂ h₂
  set q := 2 ^ G with hqdef
  have hq : 0 < q := by positivity
  have hq2 : 2 ∣ q := by rw [hqdef]; exact dvd_pow_self 2 (by omega)
  have hqR : ((q : ℕ) : ℝ) = (2 : ℝ) ^ G := by rw [hqdef]; push_cast; rfl
  rw [sum_by_residue _ q hq]
  have hdist : 1 / (2 * (v₁ : ℝ)) ≤ distInt ((q : ℝ) * θ) := by
    rw [hqR]; exact distInt_lower hv₁ hX₁ hc₁ h₁
  have hdpos : 0 < distInt ((q : ℝ) * θ) := lt_of_lt_of_le (by positivity) hdist
  have hv₁R : (0 : ℝ) < v₁ := by exact_mod_cast (show 0 < v₁ by omega)
  have hres : ∀ x ∈ range q,
      ‖∑ m ∈ (Ico A B).filter (fun m => m % q = x % q),
          ((weightDn m : ℝ) : ℂ) * h (m % q) * eC (θ * m)‖ ≤
        (|C| + 2) * (Real.log N + 1) ^ D *
          (((B - A : ℕ) : ℝ) / (2 ^ G * v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) + v₁ +
            Real.sqrt (N * v₂) + (N : ℝ) ^ (9 / 10 : ℝ)) + 4 * v₁ := by
    intro x hx
    have hx' : x % q = x := Nat.mod_eq_of_lt (mem_range.1 hx)
    have hpar : ∀ m ∈ (Ico A B).filter (fun m => m % q = x % q), m % 2 = x % 2 := by
      intro m hm
      have := (mem_filter.1 hm).2
      rw [← Nat.mod_mod_of_dvd m hq2, this, Nat.mod_mod_of_dvd x hq2]
    have e : ∑ m ∈ (Ico A B).filter (fun m => m % q = x % q),
        ((weightDn m : ℝ) : ℂ) * h (m % q) * eC (θ * m) =
        h x * (∑ m ∈ (Ico A B).filter (fun m => m % q = x % q),
            ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * eC (θ * m) -
          (if x % 2 = 1 then (2 : ℂ) else 0) *
            ∑ m ∈ (Ico A B).filter (fun m => m % q = x % q), eC (θ * m)) := by
      rw [mul_sum, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun m hm => ?_
      have hmx : m % q = x := by rw [(mem_filter.1 hm).2, hx']
      rw [hmx]
      unfold weightDn
      rw [hpar m hm]
      split_ifs <;> push_cast <;> ring
    rw [e, norm_mul]
    have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hpowD : 1 ≤ (Real.log N + 1) ^ D := one_le_pow₀ (by linarith)
    have hRHS : 0 ≤ ((B - A : ℕ) : ℝ) / (2 ^ G * v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) + v₁ +
        Real.sqrt (N * v₂) + (N : ℝ) ^ (9 / 10 : ℝ) := by positivity
    by_cases hxodd : x % 2 = 0
    · -- even residues: only powers of two
      have hev : ‖∑ m ∈ (Ico A B).filter (fun m => m % q = x % q),
          ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * eC (θ * m)‖ ≤ Real.log N := by
        refine le_trans (norm_sum_le _ _) ?_
        have h1 : ∀ m ∈ (Ico A B).filter (fun m => m % q = x % q),
            ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * eC (θ * m)‖ =
              ArithmeticFunction.vonMangoldt m := by
          intro m _
          rw [norm_mul, eC_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg
            ArithmeticFunction.vonMangoldt_nonneg]
        rw [sum_congr rfl h1]
        have h2 := GapLetter.even_vonMangoldt_le ((Ico A B).filter (fun m => m % q = x % q)) N
          (by omega) (fun m hm => by have := (mem_Ico.1 (mem_filter.1 hm).1).2; omega)
        have h3 : ((Ico A B).filter (fun m => m % q = x % q)).filter (fun m => m % 2 = 0) =
            (Ico A B).filter (fun m => m % q = x % q) := by
          apply filter_true_of_mem; intro m hm; rw [hpar m hm, hxodd]
        rwa [h3] at h2
      have hsq : Real.log N ≤ 2 * Real.sqrt (N * v₂) := by
        have h1 := Real.log_le_rpow_div (x := (N : ℝ)) (by positivity) (show (0:ℝ) < 1 / 2 by norm_num)
        rw [← Real.sqrt_eq_rpow] at h1
        have h2 : Real.sqrt N ≤ Real.sqrt (N * v₂) := Real.sqrt_le_sqrt (by
          have : (1 : ℝ) ≤ v₂ := by exact_mod_cast (show 1 ≤ v₂ by omega)
          nlinarith [(by positivity : (0:ℝ) ≤ N)])
        linarith
      have hif : (if x % 2 = 1 then (2 : ℂ) else 0) = 0 := by rw [if_neg (by omega)]
      rw [hif, zero_mul, sub_zero]
      have hsq0 : 0 ≤ Real.sqrt (N * v₂) := Real.sqrt_nonneg _
      calc ‖h x‖ * _ ≤ 1 * Real.log N := mul_le_mul (hh x) hev (norm_nonneg _) (by norm_num)
        _ ≤ 2 * Real.sqrt (N * v₂) := by linarith
        _ ≤ (|C| + 2) * (Real.log N + 1) ^ D * (((B - A : ℕ) : ℝ) / (2 ^ G * v₁) +
              (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) + v₁ + Real.sqrt (N * v₂) +
              (N : ℝ) ^ (9 / 10 : ℝ)) + 4 * v₁ := by
            have h1 : 2 ≤ (|C| + 2) * (Real.log N + 1) ^ D := by
              nlinarith [abs_nonneg C]
            have h2 : Real.sqrt (N * v₂) ≤ ((B - A : ℕ) : ℝ) / (2 ^ G * v₁) +
              (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) + v₁ + Real.sqrt (N * v₂) +
              (N : ℝ) ^ (9 / 10 : ℝ) := by
              have : 0 ≤ ((B - A : ℕ) : ℝ) / (2 ^ G * v₁) := by positivity
              have : 0 ≤ ((B - A : ℕ) : ℝ) / (2 ^ G * Real.sqrt v₂) := by positivity
              have : 0 ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by positivity
              have : (0 : ℝ) ≤ v₁ := by positivity
              linarith
            nlinarith [(by positivity : (0 : ℝ) ≤ v₁)]
    have hxcop : Nat.Coprime x q := by
      rw [hqdef]
      exact Nat.Coprime.pow_right G (by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega)
    have hmain := hC N A (B - A) q x θ a₁ a₂ v₁ v₂ hN hNA (by omega) hq hxcop hv₁ hc₁
      (by
        rw [hqR]; refine le_trans h₁ ?_
        apply one_div_le_one_div_of_le (by positivity)
        have : (v₁ : ℝ) ≤ X₁ := by exact_mod_cast hvX
        nlinarith)
      hv₂ hc₂ (by rw [hqR]; exact h₂)
    rw [show A + (B - A) = B by omega] at hmain
    have hgeo := ap_geom A B q x (by omega) θ hdpos.ne'
    have hgeo' : 1 / distInt ((q : ℝ) * θ) ≤ 2 * v₁ := by
      rw [div_le_iff₀ hdpos]
      calc (1 : ℝ) = 2 * v₁ * (1 / (2 * v₁)) := by field_simp
        _ ≤ 2 * v₁ * distInt ((q : ℝ) * θ) := mul_le_mul_of_nonneg_left hdist (by positivity)
    have hCabs : C * (Real.log N + 1) ^ D ≤ (|C| + 2) * (Real.log N + 1) ^ D := by
      exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
    rw [hqR] at hmain
    calc ‖h x‖ * ‖_ - _‖ ≤ 1 * (‖∑ m ∈ (Ico A B).filter (fun m => m % q = x % q),
            ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * eC (θ * m)‖ +
          ‖(if x % 2 = 1 then (2 : ℂ) else 0)‖ *
            ‖∑ m ∈ (Ico A B).filter (fun m => m % q = x % q), eC (θ * m)‖) := by
          refine mul_le_mul (hh x) ?_ (norm_nonneg _) (by norm_num)
          exact le_trans (norm_sub_le _ _) (by rw [norm_mul])
      _ ≤ 1 * ((|C| + 2) * (Real.log N + 1) ^ D *
          (((B - A : ℕ) : ℝ) / (2 ^ G * v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) + v₁ +
            Real.sqrt (N * v₂) + (N : ℝ) ^ (9 / 10 : ℝ)) + 2 * (2 * v₁)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply add_le_add
          · exact le_trans hmain (mul_le_mul_of_nonneg_right hCabs hRHS)
          · apply mul_le_mul _ (le_trans hgeo hgeo') (norm_nonneg _) (by norm_num)
            split_ifs <;> simp
      _ = _ := by ring
  calc _ ≤ ∑ x ∈ range q, ‖∑ m ∈ (Ico A B).filter (fun m => m % q = x % q),
          ((weightDn m : ℝ) : ℂ) * h (m % q) * eC (θ * m)‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ range q, ((|C| + 2) * (Real.log N + 1) ^ D *
          (((B - A : ℕ) : ℝ) / (2 ^ G * v₁) + (B - A : ℕ) / (2 ^ G * Real.sqrt v₂) + v₁ +
            Real.sqrt (N * v₂) + (N : ℝ) ^ (9 / 10 : ℝ)) + 4 * v₁) := sum_le_sum hres
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, hqR]

end

end LetterRed

#print axioms LetterRed.minor_top
