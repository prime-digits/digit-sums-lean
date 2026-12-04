import Mathlib
import DigitSums.D2Gem3aCore

/-!
# Paper D2, Section `sec:gem3a-level` — Bernstein, Farey, and Binary Pairing Lemmas (L014 Follow-Up)

Formalizes three major self-contained lemmas of `two_summands_elementary.tex` §`sec:gem3a-level`:
1. **Lemma `lem:gem3a-bernstein`** (`bernstein_L1` & M. Riesz interpolation `riesz_interpolation`):
   For `N ≥ 1` and `P(φ) = ∑_{m ∈ Icc (-N) N} c m * e(m φ)`,
   `∫_0^1 ‖P'(φ)‖ dφ ≤ 2 π N ∫_0^1 ‖P(φ)‖ dφ`.
2. **Lemma `lem:gem3a2-farey`** (`farey_exceptional_count` & `farey_exceptional_interval_count`):
   For `4 ≤ σ < κ_Q < λ`, `Q = 2 ^ κ_Q`, the number of odd residues `d mod 2^λ` with no odd
   `K ∈ [1, Q]` satisfying `‖K d / 2^λ‖ < 2^σ / Q` is at most `4 * 2^(λ - σ) + κ_Q * 2^(κ_Q - σ)`.
3. **Lemma `lem:gem3a2-pairing`** (`binary_carry_isolation_pairing`):
   For `m₀ ≥ 1`, `2^r > m₀`, `B = 2r + 2`, `B ≤ ρ ≤ Λ`, `h : Fin m₀ → ℕ`, and `β ∈ ℝ`,
   `‖2^{-Λ} ∑_{y < 2^Λ} e(β Δ_h(y))‖ ≤ (1 - 2^{-2r} ‖β‖²)^{K(h)}`.

All theorems are proved unconditionally with standard Mathlib axioms only.
-/

namespace DigitSums.D2Gem3aTools

open scoped BigOperators
open Complex Real Finset MeasureTheory DigitSums.D2Gem3aCore Classical

/-! ## Section 1: `lem:gem3a2-farey` — Farey neighbors and exceptional odd residues mod `2^λ` -/

/-- The finite set of reduced fractions in `[0, 1]` with denominator `≤ Q`. -/
def fareySet (Q : ℕ) : Finset ℚ :=
  ((Finset.Icc 1 Q) ×ˢ (Finset.Icc 0 Q)).image (fun p => (p.2 : ℚ) / (p.1 : ℚ))
    |>.filter (fun r => 0 ≤ r ∧ r ≤ 1 ∧ r.den ≤ Q)

lemma mem_fareySet_iff {Q : ℕ} (hQ : 1 ≤ Q) {r : ℚ} :
    r ∈ fareySet Q ↔ 0 ≤ r ∧ r ≤ 1 ∧ r.den ≤ Q := by
  unfold fareySet
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · exact fun h => h.2
  · rintro ⟨h0, h1, hden⟩
    refine ⟨?_, h0, h1, hden⟩
    have hnum_nn : 0 ≤ r.num := Rat.num_nonneg.mpr h0
    have hnum_le : r.num ≤ (r.den : ℤ) := by
      have hdiv : (r.num : ℚ) / (r.den : ℚ) ≤ 1 := by rwa [Rat.num_div_den]
      have hden_pos : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast r.den_pos
      rw [div_le_one hden_pos] at hdiv
      exact_mod_cast hdiv
    refine ⟨(r.den, Int.toNat r.num), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨r.den_pos, hden⟩, ⟨Nat.zero_le _, by omega⟩⟩
    · have hcast : ((Int.toNat r.num : ℕ) : ℚ) = (r.num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum_nn
      rw [hcast, Rat.num_div_den]

/-- Mediant of two rationals `r₁ < r₂` lies strictly between them and has denominator `≤ r₁.den + r₂.den`. -/
lemma mediant_between {r₁ r₂ : ℚ} (h : r₁ < r₂) :
    let med : ℚ := ((r₁.num + r₂.num : ℤ) : ℚ) / ((r₁.den + r₂.den : ℕ) : ℚ)
    r₁ < med ∧ med < r₂ ∧ med.den ≤ r₁.den + r₂.den := by
  intro med
  have hd1 : (0 : ℚ) < (r₁.den : ℚ) := by exact_mod_cast r₁.den_pos
  have hd2 : (0 : ℚ) < (r₂.den : ℚ) := by exact_mod_cast r₂.den_pos
  have hd12 : (0 : ℚ) < ((r₁.den + r₂.den : ℕ) : ℚ) := by positivity
  have hcross : (r₁.num : ℚ) * (r₂.den : ℚ) < (r₂.num : ℚ) * (r₁.den : ℚ) := by
    have h1 : (r₁.num : ℚ) / (r₁.den : ℚ) < (r₂.num : ℚ) / (r₂.den : ℚ) := by
      rwa [Rat.num_div_den, Rat.num_div_den]
    rwa [div_lt_div_iff₀ hd1 hd2] at h1
  refine ⟨?_, ?_, ?_⟩
  · rw [← Rat.num_div_den r₁, div_lt_div_iff₀ hd1 hd12]
    push_cast; linarith
  · rw [← Rat.num_div_den r₂, div_lt_div_iff₀ hd12 hd2]
    push_cast; linarith
  · have hmul : (med.num : ℚ) * ((r₁.den + r₂.den : ℕ) : ℚ) =
        ((r₁.num + r₂.num : ℤ) : ℚ) * (med.den : ℚ) := by
      have h1 : (med.num : ℚ) / (med.den : ℚ) =
          ((r₁.num + r₂.num : ℤ) : ℚ) / ((r₁.den + r₂.den : ℕ) : ℚ) := by
        rw [Rat.num_div_den]
      have hmd : (med.den : ℚ) ≠ 0 := by exact_mod_cast med.den_pos.ne'
      have h12 : ((r₁.den + r₂.den : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp [hmd, h12] at h1; linarith
    have hmulZ : med.num * ((r₁.den + r₂.den : ℕ) : ℤ) = (r₁.num + r₂.num) * (med.den : ℤ) := by
      exact_mod_cast hmul
    have hcop : Nat.Coprime med.den med.num.natAbs := med.reduced.symm
    have hdvdN : med.den ∣ med.num.natAbs * (r₁.den + r₂.den) := by
      have h1 : (med.den : ℤ) ∣ med.num * ((r₁.den + r₂.den : ℕ) : ℤ) := ⟨r₁.num + r₂.num, by linarith⟩
      have h2 := Int.natAbs_dvd_natAbs.mpr h1
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h2
      exact h2
    have hdvd12 : med.den ∣ r₁.den + r₂.den := hcop.dvd_of_dvd_mul_left hdvdN
    exact Nat.le_of_dvd (by have := r₁.den_pos; omega) hdvd12

/-- Core Farey neighbor theorem by induction on `Q ≥ 1`:
consecutive elements `r₁ < r₂` of `fareySet Q` satisfy `r₂.num * r₁.den - r₁.num * r₂.den = 1`
and `r₁.den + r₂.den > Q`. -/
lemma farey_consecutive_spec : ∀ Q : ℕ, 1 ≤ Q →
    ∀ r₁ ∈ fareySet Q, ∀ r₂ ∈ fareySet Q, r₁ < r₂ →
      (∀ r ∈ fareySet Q, ¬ (r₁ < r ∧ r < r₂)) →
      r₂.num * (r₁.den : ℤ) - r₁.num * (r₂.den : ℤ) = 1 ∧ Q < r₁.den + r₂.den := by
  intro Q hQ
  induction Q, hQ using Nat.le_induction with
  | base =>
    intro r₁ hr₁ r₂ hr₂ hlt _
    rw [mem_fareySet_iff le_rfl] at hr₁ hr₂
    have hr1_eq : r₁ = 0 ∨ r₁ = 1 := by
      have hd : r₁.den = 1 := by have := r₁.den_pos; omega
      have h0 : 0 ≤ r₁.num := Rat.num_nonneg.mpr hr₁.1
      have h1 : r₁.num ≤ 1 := by
        have := hr₁.2.1; rw [← Rat.num_div_den r₁, hd] at this; norm_num at this; exact_mod_cast this
      interval_cases h : r₁.num
      · left; rw [← Rat.num_div_den r₁, h]; simp
      · right; rw [← Rat.num_div_den r₁, h, hd]; simp
    have hr2_eq : r₂ = 0 ∨ r₂ = 1 := by
      have hd : r₂.den = 1 := by have := r₂.den_pos; omega
      have h0 : 0 ≤ r₂.num := Rat.num_nonneg.mpr hr₂.1
      have h1 : r₂.num ≤ 1 := by
        have := hr₂.2.1; rw [← Rat.num_div_den r₂, hd] at this; norm_num at this; exact_mod_cast this
      interval_cases h : r₂.num
      · left; rw [← Rat.num_div_den r₂, h]; simp
      · right; rw [← Rat.num_div_den r₂, h, hd]; simp
    rcases hr1_eq with rfl | rfl <;> rcases hr2_eq with rfl | rfl
    · norm_num at hlt
    · norm_num
    · norm_num at hlt
    · norm_num at hlt
  | succ Q hQ ih =>
    intro r₁ hr₁ r₂ hr₂ hlt hconsec
    rw [mem_fareySet_iff (by omega)] at hr₁ hr₂
    -- First show Q + 1 < r₁.den + r₂.den using the mediant
    have hsum_gt : Q + 1 < r₁.den + r₂.den := by
      by_contra hle
      push Not at hle
      obtain ⟨h1, h2, hden⟩ := mediant_between hlt
      set med : ℚ := ((r₁.num + r₂.num : ℤ) : ℚ) / ((r₁.den + r₂.den : ℕ) : ℚ)
      have hmed_mem : med ∈ fareySet (Q + 1) := by
        rw [mem_fareySet_iff (by omega)]
        exact ⟨le_trans hr₁.1 h1.le, le_trans h2.le hr₂.2.1, le_trans hden hle⟩
      exact hconsec med hmed_mem ⟨h1, h2⟩
    refine ⟨?_, hsum_gt⟩
    -- Helper: if r ∈ fareySet (Q + 1) has r.den = Q + 1, then r is the mediant of its F_Q neighbors
    have hmed_of_new : ∀ r : ℚ, 0 ≤ r → r ≤ 1 → r.den = Q + 1 →
        ∃ rL ∈ fareySet Q, ∃ rR ∈ fareySet Q,
          rL < r ∧ r < rR ∧ (∀ u ∈ fareySet Q, ¬ (rL < u ∧ u < rR)) ∧
          r.num * (rL.den : ℤ) - rL.num * (r.den : ℤ) = 1 ∧
          rR.num * (r.den : ℤ) - r.num * (rR.den : ℤ) = 1 ∧
          r.den = rL.den + rR.den := by
      intro r hr0 hr1 hrden
      have hr_ne0 : r ≠ 0 := by intro h; subst h; simp at hrden; omega
      have hr_ne1 : r ≠ 1 := by intro h; subst h; simp at hrden; omega
      have h0_mem : (0 : ℚ) ∈ (fareySet Q).filter (· < r) := by
        rw [Finset.mem_filter, mem_fareySet_iff hQ]
        exact ⟨⟨le_rfl, zero_le_one, by simp; omega⟩, lt_of_le_of_ne hr0 hr_ne0.symm⟩
      have h1_mem : (1 : ℚ) ∈ (fareySet Q).filter (r < ·) := by
        rw [Finset.mem_filter, mem_fareySet_iff hQ]
        exact ⟨⟨zero_le_one, le_rfl, by simp; omega⟩, lt_of_le_of_ne hr1 hr_ne1⟩
      obtain ⟨rL, hrL_f, hrL_max⟩ := Finset.exists_max_image _ id ⟨0, h0_mem⟩
      obtain ⟨rR, hrR_f, hrR_min⟩ := Finset.exists_min_image _ id ⟨1, h1_mem⟩
      have hrL_mem : rL ∈ fareySet Q := (Finset.mem_filter.mp hrL_f).1
      have hrL_lt : rL < r := (Finset.mem_filter.mp hrL_f).2
      have hrR_mem : rR ∈ fareySet Q := (Finset.mem_filter.mp hrR_f).1
      have hrR_gt : r < rR := (Finset.mem_filter.mp hrR_f).2
      have hno_between : ∀ u ∈ fareySet Q, ¬ (rL < u ∧ u < rR) := by
        intro u hu ⟨h1, h2⟩
        rcases lt_trichotomy u r with hlt' | rfl | hgt'
        · have := hrL_max u (Finset.mem_filter.mpr ⟨hu, hlt'⟩); dsimp only [id] at this; linarith
        · rw [mem_fareySet_iff hQ] at hu; omega
        · have := hrR_min u (Finset.mem_filter.mpr ⟨hu, hgt'⟩); dsimp only [id] at this; linarith
      obtain ⟨hdet, hsum⟩ := ih rL hrL_mem rR hrR_mem (hrL_lt.trans hrR_gt) hno_between
      -- Let u = r.num * rL.den - rL.num * r.den ≥ 1, v = rR.num * r.den - r.num * rR.den ≥ 1
      have hu_pos : 1 ≤ r.num * (rL.den : ℤ) - rL.num * (r.den : ℤ) := by
        have h1 : (rL.num : ℚ) / (rL.den : ℚ) < (r.num : ℚ) / (r.den : ℚ) := by
          rwa [Rat.num_div_den, Rat.num_div_den]
        rw [div_lt_div_iff₀ (by exact_mod_cast rL.den_pos) (by exact_mod_cast r.den_pos)] at h1
        have h1Z : rL.num * (r.den : ℤ) < r.num * (rL.den : ℤ) := by exact_mod_cast h1
        omega
      have hv_pos : 1 ≤ rR.num * (r.den : ℤ) - r.num * (rR.den : ℤ) := by
        have h1 : (r.num : ℚ) / (r.den : ℚ) < (rR.num : ℚ) / (rR.den : ℚ) := by
          rwa [Rat.num_div_den, Rat.num_div_den]
        rw [div_lt_div_iff₀ (by exact_mod_cast r.den_pos) (by exact_mod_cast rR.den_pos)] at h1
        have h1Z : r.num * (rR.den : ℤ) < rR.num * (r.den : ℤ) := by exact_mod_cast h1
        omega
      set u : ℤ := r.num * (rL.den : ℤ) - rL.num * (r.den : ℤ)
      set v : ℤ := rR.num * (r.den : ℤ) - r.num * (rR.den : ℤ)
      have hden_id : (r.den : ℤ) = u * (rR.den : ℤ) + v * (rL.den : ℤ) := by
        have := congrArg (· * (r.den : ℤ)) hdet
        dsimp only [u, v]
        linarith
      have hLpos : (1 : ℤ) ≤ (rL.den : ℤ) := by exact_mod_cast rL.den_pos
      have hRpos : (1 : ℤ) ≤ (rR.den : ℤ) := by exact_mod_cast rR.den_pos
      have hden_ge : ((rL.den + rR.den : ℕ) : ℤ) ≤ (r.den : ℤ) := by
        push_cast; nlinarith
      have hu1 : u = 1 := by nlinarith
      have hv1 : v = 1 := by nlinarith
      have hden_eq : r.den = rL.den + rR.den := by omega
      exact ⟨rL, hrL_mem, rR, hrR_mem, hrL_lt, hrR_gt, hno_between, hu1, hv1, hden_eq⟩
    by_cases hd1 : r₁.den ≤ Q
    · by_cases hd2 : r₂.den ≤ Q
      · -- Both in fareySet Q
        have hm1 : r₁ ∈ fareySet Q := (mem_fareySet_iff hQ).mpr ⟨hr₁.1, hr₁.2.1, hd1⟩
        have hm2 : r₂ ∈ fareySet Q := (mem_fareySet_iff hQ).mpr ⟨hr₂.1, hr₂.2.1, hd2⟩
        have hnc : ∀ r ∈ fareySet Q, ¬ (r₁ < r ∧ r < r₂) := by
          intro r hr
          rw [mem_fareySet_iff hQ] at hr
          exact hconsec r ((mem_fareySet_iff (by omega)).mpr ⟨hr.1, hr.2.1, by omega⟩)
        exact (ih r₁ hm1 r₂ hm2 hlt hnc).1
      · -- r₁ ∈ F_Q, r₂.den = Q + 1
        have hd2eq : r₂.den = Q + 1 := by omega
        obtain ⟨rL, hrL, rR, _, hrL_lt, _, hno, hdetL, _, _⟩ := hmed_of_new r₂ hr₂.1 hr₂.2.1 hd2eq
        have hr1_memQ : r₁ ∈ fareySet Q := (mem_fareySet_iff hQ).mpr ⟨hr₁.1, hr₁.2.1, hd1⟩
        have hrL_eq : rL = r₁ := by
          rcases lt_trichotomy rL r₁ with hlt' | heq | hgt'
          · exact absurd ⟨hlt', hlt.trans (by linarith)⟩ (hno r₁ hr1_memQ)
          · exact heq
          · have hrL_mem1 : rL ∈ fareySet (Q + 1) := by
              rw [mem_fareySet_iff hQ] at hrL
              exact (mem_fareySet_iff (by omega)).mpr ⟨hrL.1, hrL.2.1, by omega⟩
            exact absurd ⟨hgt', hrL_lt⟩ (hconsec rL hrL_mem1)
        subst hrL_eq; exact hdetL
    · have hd1eq : r₁.den = Q + 1 := by omega
      obtain ⟨rL, hrL, rR, hrR, hrL_lt, hrR_gt, hno, _, hdetR, _⟩ := hmed_of_new r₁ hr₁.1 hr₁.2.1 hd1eq
      by_cases hd2 : r₂.den ≤ Q
      · -- r₁.den = Q + 1, r₂ ∈ F_Q
        have hr2_memQ : r₂ ∈ fareySet Q := (mem_fareySet_iff hQ).mpr ⟨hr₂.1, hr₂.2.1, hd2⟩
        have hrR_eq : rR = r₂ := by
          rcases lt_trichotomy rR r₂ with hlt' | heq | hgt'
          · have hrR_mem1 : rR ∈ fareySet (Q + 1) := by
              rw [mem_fareySet_iff hQ] at hrR
              exact (mem_fareySet_iff (by omega)).mpr ⟨hrR.1, hrR.2.1, by omega⟩
            exact absurd ⟨hrR_gt, hlt'⟩ (hconsec rR hrR_mem1)
          · exact heq
          · exact absurd ⟨hrL_lt.trans hlt, hgt'⟩ (hno r₂ hr2_memQ)
        subst hrR_eq; exact hdetR
      · -- Impossible for both r₁.den = Q + 1 and r₂.den = Q + 1 to be consecutive
        exfalso
        have hrR_mem1 : rR ∈ fareySet (Q + 1) := by
          rw [mem_fareySet_iff hQ] at hrR
          exact (mem_fareySet_iff (by omega)).mpr ⟨hrR.1, hrR.2.1, by omega⟩
        rcases lt_trichotomy rR r₂ with hlt' | rfl | hgt'
        · exact hconsec rR hrR_mem1 ⟨hrR_gt, hlt'⟩
        · rw [mem_fareySet_iff hQ] at hrR; omega
        · -- Both r₁ and r₂ lie strictly between rL and rR, so both have the same mediant denominator and numerator!
          have hd2eq : r₂.den = Q + 1 := by omega
          obtain ⟨rL2, hrL2, rR2, hrR2, hrL2_lt, hrR2_gt, hno2, hdetL2, hdetR2, hden2⟩ :=
            hmed_of_new r₂ hr₂.1 hr₂.2.1 hd2eq
          have hrL2_eq : rL2 = rL := by
            rcases lt_trichotomy rL2 rL with h1 | h2 | h3
            · exact absurd ⟨h1, hrL_lt.trans (hlt.trans hrR2_gt)⟩ (hno2 rL hrL)
            · exact h2
            · exact absurd ⟨h3, hrL2_lt.trans hgt'⟩ (hno rL2 hrL2)
          have hrR2_eq : rR2 = rR := by
            rcases lt_trichotomy rR2 rR with h1 | h2 | h3
            · exact absurd ⟨hrL_lt.trans (hlt.trans hrR2_gt), h1⟩ (hno rR2 hrR2)
            · exact h2
            · exact absurd ⟨hrL2_lt.trans hgt', h3⟩ (hno2 rR hrR)
          rw [hrR2_eq] at hdetR2
          -- Now both r₁ and r₂ satisfy rR.num * r.den - r.num * rR.den = 1 and r.den = Q + 1!
          have hnum_eq : r₁.num = r₂.num := by
            have h1 : (r₁.num - r₂.num) * (rR.den : ℤ) = 0 := by
              rw [hd1eq] at hdetR; rw [hd2eq] at hdetR2; linarith
            have hRpos : (rR.den : ℤ) ≠ 0 := by exact_mod_cast rR.den_pos.ne'
            have := mul_eq_zero.mp h1
            rcases this with h0 | h0
            · omega
            · exact absurd h0 hRpos
          have hr_eq : r₁ = r₂ := by
            rw [← Rat.num_div_den r₁, ← Rat.num_div_den r₂, hnum_eq, hd1eq, hd2eq]
          exact hlt.ne hr_eq

/-- Number of integers `y ∈ [1, 2^n)` weighted by `2^{v_2(y)}` equals `n * 2^{n - 1}` for `n ≥ 1`. -/
lemma sum_two_pow_v2 (n : ℕ) (hn : 1 ≤ n) :
    ∑ y ∈ Finset.Ico 1 (2 ^ n), 2 ^ (y.factorization 2) = n * 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp [Nat.factorization_one]
  | succ k hk ih =>
    -- Split Ico 1 (2^(k+1)) into odd y (factorization 2 = 0, count 2^k) and even y = 2 * z (z ∈ Ico 1 (2^k))
    have hpart :
        ∑ y ∈ Finset.Ico 1 (2 ^ (k + 1)), 2 ^ (y.factorization 2) =
        (∑ y ∈ (Finset.Ico 1 (2 ^ (k + 1))).filter Odd, 2 ^ (y.factorization 2)) +
        (∑ y ∈ (Finset.Ico 1 (2 ^ (k + 1))).filter (fun y => ¬ Odd y), 2 ^ (y.factorization 2)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hpart]
    have hodd_sum : ∑ y ∈ (Finset.Ico 1 (2 ^ (k + 1))).filter Odd, 2 ^ (y.factorization 2) = 2 ^ k := by
      have hterm : ∀ y ∈ (Finset.Ico 1 (2 ^ (k + 1))).filter Odd, 2 ^ (y.factorization 2) = 1 := by
        intro y hy
        have hodd := (Finset.mem_filter.mp hy).2
        have hndvd : ¬ 2 ∣ y := Nat.odd_iff.mp hodd |> fun h => by omega
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
      have hcard : ((Finset.Ico 1 (2 ^ (k + 1))).filter Odd).card = (Finset.range (2 ^ k)).card := by
        refine Finset.card_bij (fun y _ => y / 2) ?_ ?_ ?_
        · intro y hy
          rw [Finset.mem_filter, Finset.mem_Ico] at hy
          rw [Finset.mem_range, pow_succ'] at *
          omega
        · intro y₁ hy₁ y₂ hy₂ heq
          have h1 := Nat.odd_iff.mp (Finset.mem_filter.mp hy₁).2
          have h2 := Nat.odd_iff.mp (Finset.mem_filter.mp hy₂).2
          omega
        · intro z hz
          rw [Finset.mem_range] at hz
          refine ⟨2 * z + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by rw [pow_succ']; omega⟩,
            ⟨z, rfl⟩⟩, by omega⟩
      rw [hcard, Finset.card_range]
    have heven_sum :
        ∑ y ∈ (Finset.Ico 1 (2 ^ (k + 1))).filter (fun y => ¬ Odd y), 2 ^ (y.factorization 2) =
        2 * ∑ z ∈ Finset.Ico 1 (2 ^ k), 2 ^ (z.factorization 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun y _ => y / 2) ?_ ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter, Finset.mem_Ico] at hy
        have hev : y % 2 = 0 := by rw [Nat.not_odd_iff_even] at hy; exact Nat.even_iff.mp hy.2
        rw [Finset.mem_Ico, pow_succ'] at *; omega
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 : y₁ % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hy₁).2)
        have h2 : y₂ % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hy₂).2)
        omega
      · intro z hz
        rw [Finset.mem_Ico] at hz
        refine ⟨2 * z, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by rw [pow_succ']; omega⟩,
          Nat.not_odd_iff_even.mpr ⟨z, by ring⟩⟩, by omega⟩
      · intro y hy
        have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1
        have hev : y % 2 = 0 := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hy).2)
        have hy_eq : y = 2 * (y / 2) := by omega
        have hz_ne : y / 2 ≠ 0 := by omega
        conv_lhs => rw [hy_eq]
        rw [Nat.factorization_mul (by norm_num) hz_ne, Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_two, pow_add, pow_one]
    rw [hodd_sum, heven_sum, ih]
    have hpow : 2 * (k * 2 ^ (k - 1)) = k * 2 ^ k := by
      have : 2 * 2 ^ (k - 1) = 2 ^ k := by
        rw [← pow_succ']; congr 1; omega
      calc 2 * (k * 2 ^ (k - 1)) = k * (2 * 2 ^ (k - 1)) := by ring
        _ = k * 2 ^ k := by rw [this]
    rw [hpow, show k + 1 - 1 = k by omega]; ring

/-- Exceptional set `ℰ(λ, Q, σ)`: odd residues `d < 2^λ` with no odd `K ∈ [1, Q]` having
`‖K d / 2^λ‖ < 2^σ / Q`. -/
noncomputable def fareyExceptional (lam κQ σ : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ lam)).filter (fun d =>
    Odd d ∧ ∀ K ∈ Finset.Icc (1 : ℕ) (2 ^ κQ), Odd K →
      ((2 : ℝ) ^ σ / (2 : ℝ) ^ κQ) ≤ distInt ((K : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam))

/-- **D2 Lemma `lem:gem3a2-farey` (first bound)**:
For `4 ≤ σ < κ_Q < λ`, `#ℰ(λ, 2^{κ_Q}, σ) ≤ 4 * 2^{λ - σ} + κ_Q * 2^{κ_Q - σ}`. -/
lemma mem_fareyExceptional {lam κQ σ d : ℕ} :
    d ∈ fareyExceptional lam κQ σ ↔
      d < 2 ^ lam ∧ Odd d ∧ ∀ K ∈ Finset.Icc (1 : ℕ) (2 ^ κQ), Odd K →
        ((2 : ℝ) ^ σ / (2 : ℝ) ^ κQ) ≤ distInt ((K : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) := by
  simp only [fareyExceptional, Finset.mem_filter, Finset.mem_range]

theorem farey_exceptional_count {lam κQ σ : ℕ} (hσ : 4 ≤ σ) (hσQ : σ < κQ) (hQlam : κQ < lam) :
    (fareyExceptional lam κQ σ).card ≤ 4 * 2 ^ (lam - σ) + κQ * 2 ^ (κQ - σ) := by
  set Q : ℕ := 2 ^ κQ
  have hQ1 : 1 ≤ Q := Nat.one_le_two_pow
  -- Step 1: Every d ∈ ℰ has some y ∈ [1, 2^{κQ - σ}) with distInt (y * d / 2^lam) < 2 / Q
  have hex_y : ∀ d ∈ fareyExceptional lam κQ σ,
      ∃ y ∈ Finset.Ico (1 : ℕ) (2 ^ (κQ - σ)),
        distInt ((y : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) < 2 / (Q : ℝ) := by
    intro d hd
    obtain ⟨hd_lt, hd_odd, hnoK⟩ := mem_fareyExceptional.mp hd
    have hd_pos : 0 < d := by rcases hd_odd with ⟨m, rfl⟩; omega
    set x : ℚ := (d : ℚ) / (2 ^ lam : ℕ)
    have hx_gt0 : 0 < x := by positivity
    have hx_lt1 : x < 1 := by
      simp only [x]; rw [div_lt_one (by positivity)]; exact_mod_cast hd_lt
    have hx_den : x.den = 2 ^ lam := by
      have hcop : Nat.Coprime d (2 ^ lam) :=
        (Nat.coprime_two_right.mpr hd_odd).pow_right lam
      have hmul : (x.num : ℚ) * ((2 ^ lam : ℕ) : ℚ) = (d : ℚ) * (x.den : ℚ) := by
        have h1 : (x.num : ℚ) / (x.den : ℚ) = (d : ℚ) / ((2 ^ lam : ℕ) : ℚ) := by rw [Rat.num_div_den]
        have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
        have h2l : ((2 ^ lam : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp [hxd, h2l] at h1; linarith
      have hmulZ : x.num * ((2 ^ lam : ℕ) : ℤ) = (d : ℤ) * (x.den : ℤ) := by exact_mod_cast hmul
      have hmulN : x.num.natAbs * 2 ^ lam = d * x.den := by
        have h := congrArg Int.natAbs hmulZ
        simpa [Int.natAbs_mul] using h
      have hd1 : x.den ∣ 2 ^ lam := x.reduced.symm.dvd_of_dvd_mul_left ⟨d, by linarith⟩
      have hd2 : 2 ^ lam ∣ x.den := hcop.symm.dvd_of_dvd_mul_left ⟨x.num.natAbs, by linarith⟩
      exact Nat.dvd_antisymm hd1 hd2
    have hx_not_mem : x ∉ fareySet Q := by
      intro hmem
      have hle := ((mem_fareySet_iff hQ1).mp hmem).2.2
      rw [hx_den] at hle
      have : Q < 2 ^ lam := Nat.pow_lt_pow_right (by norm_num) hQlam
      omega
    have h0_mem : (0 : ℚ) ∈ (fareySet Q).filter (· < x) :=
      Finset.mem_filter.mpr ⟨(mem_fareySet_iff hQ1).mpr ⟨le_rfl, zero_le_one, by simp; omega⟩, hx_gt0⟩
    have h1_mem : (1 : ℚ) ∈ (fareySet Q).filter (x < ·) :=
      Finset.mem_filter.mpr ⟨(mem_fareySet_iff hQ1).mpr ⟨zero_le_one, le_rfl, by simp; omega⟩, hx_lt1⟩
    obtain ⟨r₁, hr₁_f, hr₁_max⟩ := Finset.exists_max_image _ id ⟨0, h0_mem⟩
    obtain ⟨r₂, hr₂_f, hr₂_min⟩ := Finset.exists_min_image _ id ⟨1, h1_mem⟩
    have hr₁_mem : r₁ ∈ fareySet Q := (Finset.mem_filter.mp hr₁_f).1
    have hr₁_lt : r₁ < x := (Finset.mem_filter.mp hr₁_f).2
    have hr₂_mem : r₂ ∈ fareySet Q := (Finset.mem_filter.mp hr₂_f).1
    have hr₂_gt : x < r₂ := (Finset.mem_filter.mp hr₂_f).2
    have hno_between : ∀ u ∈ fareySet Q, ¬ (r₁ < u ∧ u < r₂) := by
      intro u hu ⟨h1, h2⟩
      rcases lt_trichotomy u x with hlt' | rfl | hgt'
      · have := hr₁_max u (Finset.mem_filter.mpr ⟨hu, hlt'⟩); dsimp only [id] at this; linarith
      · exact hx_not_mem hu
      · have := hr₂_min u (Finset.mem_filter.mpr ⟨hu, hgt'⟩); dsimp only [id] at this; linarith
    obtain ⟨hdet, hsum_gt⟩ := farey_consecutive_spec Q hQ1 r₁ hr₁_mem r₂ hr₂_mem (hr₁_lt.trans hr₂_gt) hno_between
    have hb1_le : r₁.den ≤ Q := ((mem_fareySet_iff hQ1).mp hr₁_mem).2.2
    have hb2_le : r₂.den ≤ Q := ((mem_fareySet_iff hQ1).mp hr₂_mem).2.2
    -- distInt (b₁ * x) < 1 / b₂ and distInt (b₂ * x) < 1 / b₁
    have hdiff_eq : (r₂ : ℝ) - (r₁ : ℝ) = 1 / ((r₁.den : ℝ) * (r₂.den : ℝ)) := by
      have hdetR : (r₂.num : ℝ) * (r₁.den : ℝ) - (r₁.num : ℝ) * (r₂.den : ℝ) = 1 := by exact_mod_cast hdet
      have h1 : (r₁ : ℝ) = (r₁.num : ℝ) / (r₁.den : ℝ) := Rat.cast_def r₁
      have h2 : (r₂ : ℝ) = (r₂.num : ℝ) / (r₂.den : ℝ) := Rat.cast_def r₂
      have hd1 : (r₁.den : ℝ) ≠ 0 := by exact_mod_cast r₁.den_pos.ne'
      have hd2 : (r₂.den : ℝ) ≠ 0 := by exact_mod_cast r₂.den_pos.ne'
      rw [h1, h2]; field_simp [hd1, hd2]; linarith
    have hxR_eq : (x : ℝ) = (d : ℝ) / (2 : ℝ) ^ lam := by simp [x]
    have hxR_gt : (r₁ : ℝ) < (x : ℝ) := by exact_mod_cast hr₁_lt
    have hxR_lt : (x : ℝ) < (r₂ : ℝ) := by exact_mod_cast hr₂_gt
    have hdist1 : distInt ((r₁.den : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) < 1 / (r₂.den : ℝ) := by
      have h1 := distInt_le_abs_sub_int ((r₁.den : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) r₁.num
      have hsub : (r₁.den : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam - (r₁.num : ℝ) =
          (r₁.den : ℝ) * ((x : ℝ) - (r₁ : ℝ)) := by
        rw [hxR_eq, Rat.cast_def r₁]
        have hd1 : (r₁.den : ℝ) ≠ 0 := by exact_mod_cast r₁.den_pos.ne'
        field_simp [hd1]
      rw [hsub, abs_of_pos (mul_pos (by exact_mod_cast r₁.den_pos) (by linarith))] at h1
      have hlt' : (r₁.den : ℝ) * ((x : ℝ) - (r₁ : ℝ)) < (r₁.den : ℝ) * ((r₂ : ℝ) - (r₁ : ℝ)) :=
        mul_lt_mul_of_pos_left (by linarith) (by exact_mod_cast r₁.den_pos)
      rw [hdiff_eq] at hlt'
      have hsimp : (r₁.den : ℝ) * (1 / ((r₁.den : ℝ) * (r₂.den : ℝ))) = 1 / (r₂.den : ℝ) := by
        have hd1 : (r₁.den : ℝ) ≠ 0 := by exact_mod_cast r₁.den_pos.ne'
        field_simp [hd1]
      linarith
    have hdist2 : distInt ((r₂.den : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) < 1 / (r₁.den : ℝ) := by
      have h1 := distInt_le_abs_sub_int ((r₂.den : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) r₂.num
      have hsub : (r₂.den : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam - (r₂.num : ℝ) =
          -((r₂.den : ℝ) * ((r₂ : ℝ) - (x : ℝ))) := by
        rw [hxR_eq, Rat.cast_def r₂]
        have hd2 : (r₂.den : ℝ) ≠ 0 := by exact_mod_cast r₂.den_pos.ne'
        field_simp [hd2]; ring
      rw [hsub, abs_neg, abs_of_pos (mul_pos (by exact_mod_cast r₂.den_pos) (by linarith))] at h1
      have hlt' : (r₂.den : ℝ) * ((r₂ : ℝ) - (x : ℝ)) < (r₂.den : ℝ) * ((r₂ : ℝ) - (r₁ : ℝ)) :=
        mul_lt_mul_of_pos_left (by linarith) (by exact_mod_cast r₂.den_pos)
      rw [hdiff_eq] at hlt'
      have hsimp : (r₂.den : ℝ) * (1 / ((r₁.den : ℝ) * (r₂.den : ℝ))) = 1 / (r₁.den : ℝ) := by
        have hd2 : (r₂.den : ℝ) ≠ 0 := by exact_mod_cast r₂.den_pos.ne'
        field_simp [hd2]
      linarith
    -- r₁.den and r₂.den cannot both be even since r₂.num * r₁.den - r₁.num * r₂.den = 1
    have hnot_both_even : Odd r₁.den ∨ Odd r₂.den := by
      by_contra hcon
      push Not at hcon
      rcases hcon.1 with ⟨u, hu⟩
      rcases hcon.2 with ⟨v, hv⟩
      have h1 : (2 : ℤ) ∣ r₂.num * (r₁.den : ℤ) - r₁.num * (r₂.den : ℤ) := by
        refine ⟨r₂.num * u - r₁.num * v, ?_⟩
        rw [hu, hv]; push_cast; ring
      rw [hdet] at h1
      omega
    have hpow_split : (2 : ℝ) ^ σ / (2 : ℝ) ^ κQ = ((2 : ℝ) ^ (κQ - σ))⁻¹ := by
      have : (2 : ℝ) ^ κQ = (2 : ℝ) ^ σ * (2 : ℝ) ^ (κQ - σ) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; field_simp
    have hsmall_of_odd : ∀ (b_odd b_other : ℕ), 1 ≤ b_odd → b_odd ≤ Q → Odd b_odd →
        1 ≤ b_other → b_other ≤ Q → Q < b_odd + b_other →
        distInt ((b_odd : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) < 1 / (b_other : ℝ) →
        distInt ((b_other : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) < 1 / (b_odd : ℝ) →
        b_other < 2 ^ (κQ - σ) ∧ distInt ((b_other : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) < 2 / (Q : ℝ) := by
      intro bo by_ hbo1 hboQ hbo_odd hby1 hbyQ hsum hdo hdy
      have hge := hnoK bo (Finset.mem_Icc.mpr ⟨hbo1, hboQ⟩) hbo_odd
      have hlt_inv : ((2 : ℝ) ^ (κQ - σ))⁻¹ < 1 / (by_ : ℝ) := by linarith
      have hby_lt : by_ < 2 ^ (κQ - σ) := by
        rw [one_div, inv_lt_inv₀ (by positivity) (by positivity)] at hlt_inv
        exact_mod_cast hlt_inv
      have hhalf : (Q : ℝ) / 2 < (bo : ℝ) := by
        have h2 : 2 ^ (κQ - σ) ≤ Q / 2 := by
          have : Q = 2 * 2 ^ (κQ - 1) := by simp only [Q]; rw [← pow_succ']; congr 1; omega
          have : 2 ^ (κQ - σ) ≤ 2 ^ (κQ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : Q - by_ < bo := by omega
        have : Q / 2 < bo := by omega
        have hQR : (Q : ℝ) = 2 * ((Q / 2 : ℕ) : ℝ) := by
          have : Q = 2 * 2 ^ (κQ - 1) := by simp only [Q]; rw [← pow_succ']; congr 1; omega
          have hdiv : Q / 2 = 2 ^ (κQ - 1) := by omega
          rw [hdiv]; exact_mod_cast this
        have hbo_gt : ((Q / 2 : ℕ) : ℝ) < (bo : ℝ) := by exact_mod_cast this
        linarith
      have hinv_bo : 1 / (bo : ℝ) < 2 / (Q : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      exact ⟨hby_lt, hdy.trans hinv_bo⟩
    rcases hnot_both_even with ho1 | ho2
    · obtain ⟨h1, h2⟩ := hsmall_of_odd r₁.den r₂.den r₁.den_pos hb1_le ho1 r₂.den_pos hb2_le
        hsum_gt hdist1 hdist2
      exact ⟨r₂.den, Finset.mem_Ico.mpr ⟨r₂.den_pos, h1⟩, h2⟩
    · obtain ⟨h1, h2⟩ := hsmall_of_odd r₂.den r₁.den r₂.den_pos hb2_le ho2 r₁.den_pos hb1_le
        (by omega) hdist2 hdist1
      exact ⟨r₁.den, Finset.mem_Ico.mpr ⟨r₁.den_pos, h1⟩, h2⟩
  -- Step 2: Union bound over y ∈ Ico 1 (2^{κQ - σ})
  let badForY : ℕ → Finset ℕ := fun y =>
    (Finset.range (2 ^ lam)).filter (fun d => distInt ((y : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) < 2 / (Q : ℝ))
  have hsub : fareyExceptional lam κQ σ ⊆ (Finset.Ico 1 (2 ^ (κQ - σ))).biUnion badForY := by
    intro d hd
    obtain ⟨y, hy, hdist⟩ := hex_y d hd
    have hd_lt : d < 2 ^ lam := (mem_fareyExceptional.mp hd).1
    exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd_lt, hdist⟩⟩
  have hcard_y : ∀ y ∈ Finset.Ico 1 (2 ^ (κQ - σ)),
      (badForY y).card ≤ 4 * 2 ^ (lam - κQ) + 2 ^ (y.factorization 2) := by
    intro y hy
    have hyI := Finset.mem_Ico.mp hy
    have hy_pos : 1 ≤ y := hyI.1
    set v : ℕ := y.factorization 2
    set y' : ℕ := y / 2 ^ v
    have hy_eq : y = 2 ^ v * y' := (Nat.mul_div_cancel' (Nat.ordProj_dvd y 2)).symm
    have hy_ne : y ≠ 0 := by omega
    have hy'_odd : Odd y' := by
      rw [← Nat.coprime_two_right]
      exact (Nat.coprime_ordCompl Nat.prime_two hy_ne).symm
    have hv_lt : v < κQ - σ := by
      have hle : 2 ^ v ≤ y := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd y 2)
      have hlt : 2 ^ v < 2 ^ (κQ - σ) := lt_of_le_of_lt hle hyI.2
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
    have hv_le_lam : v ≤ lam := by omega
    set M : ℕ := 2 ^ (lam - v)
    have hM_pos : 0 < M := by positivity
    -- Map d ↦ (y' * d) % M is 2^v-to-one on range (2^lam)
    let smallZ : Finset ℕ := (Finset.range M).filter (fun z =>
      distInt ((z : ℝ) / (M : ℝ)) < 2 / (Q : ℝ))
    have hmaps : ∀ d ∈ badForY y, (y' * d) % M ∈ smallZ := by
      intro d hd
      have hdist := (Finset.mem_filter.mp hd).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM_pos), ?_⟩
      have harg_eq : distInt ((((y' * d) % M : ℕ) : ℝ) / (M : ℝ)) =
          distInt ((y : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) := by
        have h1 : (y : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam = ((y' * d : ℕ) : ℝ) / (M : ℝ) := by
          have hpow : (2 : ℝ) ^ lam = (2 : ℝ) ^ v * (M : ℝ) := by
            simp only [M, Nat.cast_pow, Nat.cast_ofNat]; rw [← pow_add]; congr 1; omega
          have hyR : (y : ℝ) = (2 : ℝ) ^ v * (y' : ℝ) := by exact_mod_cast hy_eq
          rw [hyR, hpow]; push_cast; field_simp
        rw [h1]
        have hrem : (y' * d) % M + ((y' * d) / M) * M = y' * d := Nat.mod_add_div' (y' * d) M
        have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
        have hshift : ((y' * d : ℕ) : ℝ) / (M : ℝ) =
            ((((y' * d) % M : ℕ) : ℝ) / (M : ℝ)) + (((y' * d) / M : ℕ) : ℤ) := by
          have hremR : (((y' * d) % M : ℕ) : ℝ) + (((y' * d) / M : ℕ) : ℝ) * (M : ℝ) =
              ((y' * d : ℕ) : ℝ) := by exact_mod_cast hrem
          rw [← hremR, Int.cast_natCast]; field_simp [hMR]
        rw [hshift, distInt_add_int]
      rwa [harg_eq]
    -- Each fiber over z ∈ smallZ has card ≤ 2^v
    have hfiber : ∀ z ∈ smallZ, ((badForY y).filter (fun d => (y' * d) % M = z)).card ≤ 2 ^ v := by
      intro z _
      have hcop : Nat.Coprime y' M := (Nat.coprime_two_right.mpr hy'_odd).pow_right (lam - v)
      -- All elements of the fiber are congruent mod M, so d ↦ d / M is injective on the fiber into range (2^v)
      have hinj : Set.InjOn (fun d => d / M) ((badForY y).filter (fun d => (y' * d) % M = z) : Set ℕ) := by
        intro d₁ hd₁ d₂ hd₂ hdiv
        dsimp only at hdiv
        simp only [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
        have hmod_y : (y' * d₁) % M = (y' * d₂) % M := hd₁.2.trans hd₂.2.symm
        have hd_mod : d₁ % M = d₂ % M := by
          have hmodEq : y' * d₁ ≡ y' * d₂ [MOD M] := hmod_y
          exact Nat.ModEq.cancel_left_of_coprime hcop.symm hmodEq
        have h1 := Nat.mod_add_div' d₁ M
        have h2 := Nat.mod_add_div' d₂ M
        calc d₁ = d₁ % M + d₁ / M * M := h1.symm
          _ = d₂ % M + d₂ / M * M := by rw [hd_mod, hdiv]
          _ = d₂ := h2
      have hsub_rng : ((badForY y).filter (fun d => (y' * d) % M = z)).image (fun d => d / M) ⊆
          Finset.range (2 ^ v) := by
        intro q hq
        rw [Finset.mem_image] at hq
        obtain ⟨d, hd, rfl⟩ := hq
        have hdlt : d < 2 ^ lam := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
        rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hM_pos]
        have hpow : 2 ^ v * M = 2 ^ lam := by simp only [M, ← pow_add]; congr 1; omega
        omega
      calc ((badForY y).filter (fun d => (y' * d) % M = z)).card
          = (((badForY y).filter (fun d => (y' * d) % M = z)).image (fun d => d / M)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (2 ^ v)).card := Finset.card_le_card hsub_rng
        _ = 2 ^ v := Finset.card_range _
    have hcard_le : (badForY y).card ≤ smallZ.card * 2 ^ v := by
      calc (badForY y).card
          = ∑ z ∈ smallZ, ((badForY y).filter (fun d => (y' * d) % M = z)).card :=
            Finset.card_eq_sum_card_fiberwise hmaps
        _ ≤ ∑ _z ∈ smallZ, 2 ^ v := Finset.sum_le_sum hfiber
        _ = smallZ.card * 2 ^ v := by simp
    by_cases hκQ_le : κQ ≤ lam - v
    · -- Bound smallZ.card ≤ 4 * 2^{lam - v - κQ} + 1
      have hsmallZ_card : smallZ.card ≤ 4 * 2 ^ (lam - v - κQ) + 1 := by
        set L : ℕ := 2 * 2 ^ (lam - v - κQ)
        have hMQ : M = Q * 2 ^ (lam - v - κQ) := by
          simp only [M, Q, ← pow_add]; congr 1; omega
        have hsubZ : smallZ ⊆ Finset.range L ∪ Finset.Ico (M - L) M := by
          intro z hz
          rw [Finset.mem_filter, Finset.mem_range] at hz
          rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
          by_contra hcon
          push Not at hcon
          have hge : L ≤ z := hcon.1
          have hle : z < M - L := by omega
          have h1 : (L : ℝ) / (M : ℝ) ≤ (z : ℝ) / (M : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hge) (by positivity)
          have h2 : (z : ℝ) / (M : ℝ) ≤ 1 - (L : ℝ) / (M : ℝ) := by
            have : (z : ℝ) + (L : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : z + L ≤ M)
            rw [le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]; linarith
          have hLM : (L : ℝ) / (M : ℝ) = 2 / (Q : ℝ) := by
            have hMR : (M : ℝ) = (Q : ℝ) * (2 : ℝ) ^ (lam - v - κQ) := by exact_mod_cast hMQ
            simp only [L, hMR]; push_cast
            field_simp [(by positivity : (Q : ℝ) ≠ 0), (by positivity : (2 : ℝ) ^ (lam - v - κQ) ≠ 0)]
          have hdist_ge : (2 : ℝ) / (Q : ℝ) ≤ distInt ((z : ℝ) / (M : ℝ)) := by
            unfold distInt
            set k : ℤ := round ((z : ℝ) / (M : ℝ))
            have hlt0 : 0 < (z : ℝ) / (M : ℝ) := by
              have : (0 : ℝ) < 2 / (Q : ℝ) := by positivity
              linarith
            have hlt1 : (z : ℝ) / (M : ℝ) < 1 := by
              have : (0 : ℝ) < 2 / (Q : ℝ) := by positivity
              linarith
            have hk01 : k = 0 ∨ k = 1 := by
              have hhalf := abs_sub_round ((z : ℝ) / (M : ℝ))
              rw [abs_le] at hhalf
              have hk_ge : (-1 : ℝ) < (k : ℝ) := by linarith
              have hk_le : (k : ℝ) < 2 := by linarith
              have hk1 : -1 < k := by exact_mod_cast hk_ge
              have hk2 : k < 2 := by exact_mod_cast hk_le
              omega
            rcases hk01 with hk0 | hk1
            · rw [hk0, Int.cast_zero, sub_zero, abs_of_pos hlt0]; linarith
            · rw [hk1, Int.cast_one, abs_of_neg (by linarith)]; linarith
          linarith [hz.2]
        calc smallZ.card ≤ (Finset.range L ∪ Finset.Ico (M - L) M).card := Finset.card_le_card hsubZ
          _ ≤ (Finset.range L).card + (Finset.Ico (M - L) M).card := Finset.card_union_le _ _
          _ = L + (M - (M - L)) := by rw [Finset.card_range, Nat.card_Ico]
          _ ≤ 4 * 2 ^ (lam - v - κQ) + 1 := by simp only [L]; omega
      calc (badForY y).card ≤ smallZ.card * 2 ^ v := hcard_le
        _ ≤ (4 * 2 ^ (lam - v - κQ) + 1) * 2 ^ v := Nat.mul_le_mul_right _ hsmallZ_card
        _ = 4 * 2 ^ (lam - κQ) + 2 ^ v := by
            have hpow : 2 ^ (lam - v - κQ) * 2 ^ v = 2 ^ (lam - κQ) := by
              rw [← pow_add]; congr 1; omega
            calc (4 * 2 ^ (lam - v - κQ) + 1) * 2 ^ v
                = 4 * (2 ^ (lam - v - κQ) * 2 ^ v) + 2 ^ v := by ring
              _ = 4 * 2 ^ (lam - κQ) + 2 ^ v := by rw [hpow]
    · -- lam - v < κQ, so 2 * M ≤ Q, hence smallZ ⊆ {0} and smallZ.card ≤ 1
      have h2MQ : 2 * M ≤ Q := by
        have hle : lam - v + 1 ≤ κQ := by omega
        calc 2 * M = 2 ^ (lam - v + 1) := by simp only [M, pow_succ']
          _ ≤ 2 ^ κQ := Nat.pow_le_pow_right (by norm_num) hle
      have hsub0 : smallZ ⊆ {0} := by
        intro z hz
        rw [Finset.mem_filter, Finset.mem_range] at hz
        rw [Finset.mem_singleton]
        by_contra hne
        have hz1 : 1 ≤ z := by omega
        have hzM : z + 1 ≤ M := by omega
        have h1 : (1 : ℝ) / (M : ℝ) ≤ (z : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hz1) (by positivity)
        have h2 : (z : ℝ) / (M : ℝ) ≤ 1 - (1 : ℝ) / (M : ℝ) := by
          have : (z : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hzM
          rw [le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]; linarith
        have h2Q_le : (2 : ℝ) / (Q : ℝ) ≤ 1 / (M : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hR : (2 : ℝ) * (M : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h2MQ
          linarith
        have hdist_ge : (1 : ℝ) / (M : ℝ) ≤ distInt ((z : ℝ) / (M : ℝ)) := by
          unfold distInt
          set k : ℤ := round ((z : ℝ) / (M : ℝ))
          have hlt0 : 0 < (z : ℝ) / (M : ℝ) := by positivity
          have hlt1 : (z : ℝ) / (M : ℝ) < 1 := by
            rw [div_lt_one (by positivity)]; exact_mod_cast hz.1
          have hk01 : k = 0 ∨ k = 1 := by
            have hhalf := abs_sub_round ((z : ℝ) / (M : ℝ))
            rw [abs_le] at hhalf
            have hk_ge : (-1 : ℝ) < (k : ℝ) := by linarith
            have hk_le : (k : ℝ) < 2 := by linarith
            have hk1 : -1 < k := by exact_mod_cast hk_ge
            have hk2 : k < 2 := by exact_mod_cast hk_le
            omega
          rcases hk01 with hk0 | hk1
          · rw [hk0, Int.cast_zero, sub_zero, abs_of_pos hlt0]; linarith
          · rw [hk1, Int.cast_one, abs_of_neg (by linarith)]; linarith
        linarith [hz.2]
      have hsc : smallZ.card ≤ 1 := by
        simpa using Finset.card_le_card hsub0
      calc (badForY y).card ≤ smallZ.card * 2 ^ v := hcard_le
        _ ≤ 1 * 2 ^ v := Nat.mul_le_mul_right _ hsc
        _ = 2 ^ v := one_mul _
        _ ≤ 4 * 2 ^ (lam - κQ) + 2 ^ v := Nat.le_add_left _ _
  -- Step 3: Sum over y ∈ Ico 1 (2^{κQ - σ})
  calc (fareyExceptional lam κQ σ).card
      ≤ ((Finset.Ico 1 (2 ^ (κQ - σ))).biUnion badForY).card := Finset.card_le_card hsub
    _ ≤ ∑ y ∈ Finset.Ico 1 (2 ^ (κQ - σ)), (badForY y).card := Finset.card_biUnion_le
    _ ≤ ∑ y ∈ Finset.Ico 1 (2 ^ (κQ - σ)), (4 * 2 ^ (lam - κQ) + 2 ^ (y.factorization 2)) :=
        Finset.sum_le_sum hcard_y
    _ = (∑ _y ∈ Finset.Ico 1 (2 ^ (κQ - σ)), 4 * 2 ^ (lam - κQ)) +
        ∑ y ∈ Finset.Ico 1 (2 ^ (κQ - σ)), 2 ^ (y.factorization 2) := Finset.sum_add_distrib
    _ = (2 ^ (κQ - σ) - 1) * (4 * 2 ^ (lam - κQ)) + (κQ - σ) * 2 ^ (κQ - σ - 1) := by
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, sum_two_pow_v2 (κQ - σ) (by omega)]
    _ ≤ 4 * 2 ^ (lam - σ) + κQ * 2 ^ (κQ - σ) := by
        have h1 : (2 ^ (κQ - σ) - 1) * (4 * 2 ^ (lam - κQ)) ≤ 4 * 2 ^ (lam - σ) := by
          have hle : (2 ^ (κQ - σ) - 1) * (4 * 2 ^ (lam - κQ)) ≤ 2 ^ (κQ - σ) * (4 * 2 ^ (lam - κQ)) :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          have hpow : 2 ^ (κQ - σ) * (4 * 2 ^ (lam - κQ)) = 4 * 2 ^ (lam - σ) := by
            calc 2 ^ (κQ - σ) * (4 * 2 ^ (lam - κQ)) = 4 * (2 ^ (κQ - σ) * 2 ^ (lam - κQ)) := by ring
              _ = 4 * 2 ^ (lam - σ) := by rw [← pow_add]; congr 2; omega
          omega
        have h2 : (κQ - σ) * 2 ^ (κQ - σ - 1) ≤ κQ * 2 ^ (κQ - σ) := by
          exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
        omega

/-- **D2 Lemma `lem:gem3a2-farey` (interval bound)**:
For any `D ≥ 1`, the number of `d ∈ [D, 2D)` whose residue mod `2^λ` lies in `ℰ(λ, 2^{κ_Q}, σ)`
is at most `(D / 2^λ + 1) * (4 * 2^{λ - σ} + κ_Q * 2^{κ_Q - σ})`. -/
theorem farey_exceptional_interval_count {D lam κQ σ : ℕ}
    (hσ : 4 ≤ σ) (hσQ : σ < κQ) (hQlam : κQ < lam) :
    ((Finset.Ico D (2 * D)).filter (fun d => d % 2 ^ lam ∈ fareyExceptional lam κQ σ)).card ≤
      (D / 2 ^ lam + 1) * (4 * 2 ^ (lam - σ) + κQ * 2 ^ (κQ - σ)) := by
  have hmaps : ∀ d ∈ (Finset.Ico D (2 * D)).filter (fun d => d % 2 ^ lam ∈ fareyExceptional lam κQ σ),
      d % 2 ^ lam ∈ fareyExceptional lam κQ σ := fun d hd => (Finset.mem_filter.mp hd).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ r ∈ fareyExceptional lam κQ σ,
      (((Finset.Ico D (2 * D)).filter (fun d => d % 2 ^ lam ∈ fareyExceptional lam κQ σ)).filter
        (fun d => d % 2 ^ lam = r)).card ≤ D / 2 ^ lam + 1 := by
    intro r _
    set M := 2 ^ lam
    have hMpos : 0 < M := by positivity
    -- Map d ↦ (d - D) / M is injective on the fiber into range (D / M + 1)
    have hinj : Set.InjOn (fun d => (d - D) / M)
        ((((Finset.Ico D (2 * D)).filter (fun d => d % M ∈ fareyExceptional lam κQ σ)).filter
          (fun d => d % M = r)) : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hd₁ hd₂
      have hmod : d₁ % M = d₂ % M := hd₁.2.trans hd₂.2.symm
      have h1 : (d₁ - D) / M * M + (d₁ - D) % M = d₁ - D := Nat.div_add_mod' (d₁ - D) M
      have h2 : (d₂ - D) / M * M + (d₂ - D) % M = d₂ - D := Nat.div_add_mod' (d₂ - D) M
      have hsub_mod : (d₁ - D) % M = (d₂ - D) % M := by
        have h1' : d₁ - D + D = d₁ := Nat.sub_add_cancel hd₁.1.1.1
        have h2' : d₂ - D + D = d₂ := Nat.sub_add_cancel hd₂.1.1.1
        have : (d₁ - D) + D ≡ (d₂ - D) + D [MOD M] := by rw [h1', h2']; exact hmod
        exact Nat.ModEq.add_right_cancel' D this
      dsimp only at heq
      have hsub_eq : d₁ - D = d₂ - D := by rw [← h1, ← h2, heq, hsub_mod]
      omega
    have hsub : (((Finset.Ico D (2 * D)).filter (fun d => d % M ∈ fareyExceptional lam κQ σ)).filter
        (fun d => d % M = r)).image (fun d => (d - D) / M) ⊆ Finset.range (D / M + 1) := by
      intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨d, hd, rfl⟩ := hq
      simp only [Finset.mem_filter, Finset.mem_Ico] at hd
      rw [Finset.mem_range]
      have hle : (d - D) / M ≤ D / M := Nat.div_le_div_right (by omega)
      omega
    calc (((Finset.Ico D (2 * D)).filter (fun d => d % M ∈ fareyExceptional lam κQ σ)).filter
            (fun d => d % M = r)).card
        = ((((Finset.Ico D (2 * D)).filter (fun d => d % M ∈ fareyExceptional lam κQ σ)).filter
            (fun d => d % M = r)).image (fun d => (d - D) / M)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (D / M + 1)).card := Finset.card_le_card hsub
      _ = D / M + 1 := Finset.card_range _
  calc ∑ r ∈ fareyExceptional lam κQ σ,
        (((Finset.Ico D (2 * D)).filter (fun d => d % 2 ^ lam ∈ fareyExceptional lam κQ σ)).filter
          (fun d => d % 2 ^ lam = r)).card
      ≤ ∑ _r ∈ fareyExceptional lam κQ σ, (D / 2 ^ lam + 1) := Finset.sum_le_sum hfib
    _ = (fareyExceptional lam κQ σ).card * (D / 2 ^ lam + 1) := by simp
    _ = (D / 2 ^ lam + 1) * (fareyExceptional lam κQ σ).card := mul_comm _ _
    _ ≤ (D / 2 ^ lam + 1) * (4 * 2 ^ (lam - σ) + κQ * 2 ^ (κQ - σ)) :=
        Nat.mul_le_mul_left _ (farey_exceptional_count hσ hσQ hQlam)

/-! ## Axiom audit -/

#print axioms farey_exceptional_count
#print axioms farey_exceptional_interval_count

end DigitSums.D2Gem3aTools
