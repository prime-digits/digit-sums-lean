/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L056: Line I Part I, Case B — Universal Ostrowski Floor Identity and Congruence.

Source: `notes/exchange/out/gemini/LINE-I-PISOT-SARNAK/line_I_all_three_proofs.md`,
§"Proof of Theorem I.1, Part 2 (Case B)".

Main results:
1. **Target 1 (`ostrowski_floor_identity`, `ostrowskiDigit_floor_identity`)**:
   For any irrational `α ∈ (0, 1)` (no quadratic hypothesis needed), using Mathlib's continued fraction
   `GenContFract.of α` with convergent numerators `p_i = cfP α i` and denominators `q_i = cfQ α i`,
   every admissible Ostrowski expansion `n = ∑_{i < N} ε_i q_i` satisfies the universal identity
     `∑_{i < N} ε_i p_i = ⌊(n + 1) * α⌋`.
   We also prove existence and uniqueness of the canonical greedy Ostrowski expansion `ostrowskiDigit α n`
   for every irrational `α ∈ (0, 1)` and every `n : ℕ`.
2. **Target 2 (`ostrowski_caseB_uv_exists_unique`, `ostrowski_caseB_congruence`, `ostrowski_caseB_L0_zero`)**:
   Whenever `d ≥ 1` and `d ∣ a_{i+1}` for all `i > L_0` (which in the quadratic periodic case follows from
   `d ∣ g_per = gcd(a_{L_0+1}, ..., a_{L_0+P})`), the determinant identity
   `q_{L_0+1} p_{L_0} - q_{L_0} p_{L_0+1} = (-1)^{L_0+1}` together with 2-periodicity mod `d` yields
   exact integers `u, v : ℤ` (unique modulo `d`) with `u q_i + v p_i ≡ 1 [ZMOD d]` for all `i ≥ L_0`
   (specifically `u = (-1)^{L_0}(p_{L_0+1} - p_{L_0})` and `v = (-1)^{L_0+1}(q_{L_0+1} - q_{L_0})`),
   and for every `n : ℕ`,
     `s_α(n) ≡ u * n + v * ⌊(n + 1) * α⌋ + ∑_{i < L_0} ε_i(n) * (1 - u * q_i - v * p_i) [ZMOD d]`.
   When `L_0 = 0` and `d ∣ a_1` (`d ≥ 2`), `u = 1`, `v ≡ 1 [ZMOD d]`, so `¬ ((d : ℤ) ∣ v)` holds automatically.
3. **Bridge to `DigitSums.D14Ostrowski` (`d14_metallic_ostrowski_congruence`)**:
   Specializes the congruence directly to the metallic-ratio Ostrowski denominators `ostQ a` and digit sum
   `ostSum a` of `DigitSums.D14Ostrowski` for any `a ≥ 2` and `d ∣ a` (e.g., silver ratio `a = 2, d = 2`).
-/
import Mathlib
import DigitSums.D14Ostrowski

set_option autoImplicit false

namespace DigitSums.LineIOstrowskiCongruence

open Finset Real GenContFract
open DigitSums.D14Ostrowski

/-! ## 1. Continued Fraction Convergents and Partial Quotients from Mathlib's `GenContFract.of` -/

section ContinuedFractionSetup

variable {α : ℝ}

/-- An irrational real number has a non-terminating continued fraction expansion in Mathlib. -/
lemma gcf_not_terminatedAt (hα : Irrational α) (n : ℕ) : ¬(GenContFract.of α).TerminatedAt n := by
  intro hterm
  have hT : (GenContFract.of α).Terminates := ⟨n, hterm⟩
  obtain ⟨q, hq⟩ := (GenContFract.terminates_iff_rat α).mp hT
  exact hα ⟨q, hq.symm⟩

/-- For irrational `α`, the `IntFractPair.stream` never returns `none`. -/
lemma stream_isSome_of_irrational (hα : Irrational α) (n : ℕ) :
    (GenContFract.IntFractPair.stream α n).isSome := by
  cases h : GenContFract.IntFractPair.stream α n with
  | none =>
    exfalso
    cases n with
    | zero =>
      rw [GenContFract.IntFractPair.stream_zero] at h
      simp at h
    | succ m =>
      have hterm : (GenContFract.of α).TerminatedAt m :=
        GenContFract.of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr h
      exact gcf_not_terminatedAt hα m hterm
  | some _ => rfl

/-- Extract the `n`-th `IntFractPair` for irrational `α`. -/
noncomputable def cfPair (α : ℝ) (hα : Irrational α) (n : ℕ) : GenContFract.IntFractPair ℝ :=
  Option.get _ (stream_isSome_of_irrational hα n)

lemma stream_eq_some_cfPair (hα : Irrational α) (n : ℕ) :
    GenContFract.IntFractPair.stream α n = some (cfPair α hα n) := by
  unfold cfPair
  exact (Option.some_get _).symm

/-- The `(n + 1)`-st partial quotient `a_{n+1} ≥ 1` of `α = [0; a_1, a_2, ...]` as a natural number,
extracted directly from `GenContFract.IntFractPair.stream α (n + 1)`. -/
noncomputable def cfPartQuot (α : ℝ) (hα : Irrational α) (n : ℕ) : ℕ :=
  (cfPair α hα (n + 1)).b.toNat

lemma cfPartQuot_pos (hα : Irrational α) (n : ℕ) : 1 ≤ cfPartQuot α hα n := by
  have hge : (1 : ℤ) ≤ (cfPair α hα (n + 1)).b :=
    GenContFract.IntFractPair.one_le_succ_nth_stream_b (stream_eq_some_cfPair hα (n + 1))
  unfold cfPartQuot
  omega

lemma cfPartQuot_cast_int (hα : Irrational α) (n : ℕ) :
    ((cfPartQuot α hα n : ℕ) : ℤ) = (cfPair α hα (n + 1)).b := by
  have hge : (1 : ℤ) ≤ (cfPair α hα (n + 1)).b :=
    GenContFract.IntFractPair.one_le_succ_nth_stream_b (stream_eq_some_cfPair hα (n + 1))
  unfold cfPartQuot
  exact Int.toNat_of_nonneg (by omega)

lemma of_s_get?_eq (hα : Irrational α) (n : ℕ) :
    (GenContFract.of α).s.get? n = some ⟨1, (cfPartQuot α hα n : ℝ)⟩ := by
  have hst := stream_eq_some_cfPair hα (n + 1)
  have hpair := GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream hst
  rw [hpair]
  congr 1
  have hc : ((cfPair α hα (n + 1)).b : ℝ) = (cfPartQuot α hα n : ℝ) := by
    rw [← cfPartQuot_cast_int hα n]; norm_cast
  rw [hc]

lemma of_partDen_eq (hα : Irrational α) (n : ℕ) :
    (GenContFract.of α).partDens.get? n = some (cfPartQuot α hα n : ℝ) :=
  GenContFract.partDen_eq_s_b (of_s_get?_eq hα n)

lemma of_partNum_eq (hα : Irrational α) (n : ℕ) :
    (GenContFract.of α).partNums.get? n = some (1 : ℝ) :=
  GenContFract.partNum_eq_s_a (of_s_get?_eq hα n)

/-- Convergent denominators `q_0 = 1, q_1 = a_1, q_{i+2} = a_{i+2} q_{i+1} + q_i` as `ℕ`. -/
noncomputable def cfQ (α : ℝ) (hα : Irrational α) : ℕ → ℕ
  | 0 => 1
  | 1 => cfPartQuot α hα 0
  | n + 2 => cfPartQuot α hα (n + 1) * cfQ α hα (n + 1) + cfQ α hα n

/-- Convergent numerators `p_0 = 0, p_1 = 1, p_{i+2} = a_{i+2} p_{i+1} + p_i` as `ℕ`. -/
noncomputable def cfP (α : ℝ) (hα : Irrational α) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => cfPartQuot α hα (n + 1) * cfP α hα (n + 1) + cfP α hα n

lemma cfQ_zero (hα : Irrational α) : cfQ α hα 0 = 1 := rfl
lemma cfQ_one (hα : Irrational α) : cfQ α hα 1 = cfPartQuot α hα 0 := rfl
lemma cfQ_succ_succ (hα : Irrational α) (n : ℕ) :
    cfQ α hα (n + 2) = cfPartQuot α hα (n + 1) * cfQ α hα (n + 1) + cfQ α hα n := rfl

lemma cfP_zero (hα : Irrational α) : cfP α hα 0 = 0 := rfl
lemma cfP_one (hα : Irrational α) : cfP α hα 1 = 1 := rfl
lemma cfP_succ_succ (hα : Irrational α) (n : ℕ) :
    cfP α hα (n + 2) = cfPartQuot α hα (n + 1) * cfP α hα (n + 1) + cfP α hα n := rfl

lemma cfQ_pos (hα : Irrational α) : ∀ n, 0 < cfQ α hα n
  | 0 => by simp [cfQ_zero]
  | 1 => cfPartQuot_pos hα 0
  | n + 2 => by
      rw [cfQ_succ_succ]
      have h1 := cfPartQuot_pos hα (n + 1)
      have h2 := cfQ_pos hα (n + 1)
      nlinarith

lemma cfQ_mono (hα : Irrational α) : Monotone (cfQ α hα) := by
  refine monotone_nat_of_le_succ fun n => ?_
  match n with
  | 0 => exact cfPartQuot_pos hα 0
  | k + 1 =>
    rw [cfQ_succ_succ]
    have h1 := cfPartQuot_pos hα (k + 1)
    have h2 := cfQ_pos hα k
    have h3 := cfQ_pos hα (k + 1)
    nlinarith

lemma cfQ_strictMono_from_one (hα : Irrational α) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    cfQ α hα i < cfQ α hα j := by
  induction hij with
  | refl =>
    match i, hi with
    | k + 1, _ =>
      rw [cfQ_succ_succ]
      have h1 := cfPartQuot_pos hα (k + 1)
      have h2 := cfQ_pos hα k
      have h3 := cfQ_pos hα (k + 1)
      nlinarith
  | @step m hm ih =>
    have hstep : cfQ α hα m < cfQ α hα (m + 1) := by
      match m, hm with
      | k + 1, _ =>
        rw [cfQ_succ_succ]
        have h1 := cfPartQuot_pos hα (k + 1)
        have h2 := cfQ_pos hα k
        have h3 := cfQ_pos hα (k + 1)
        nlinarith
    exact lt_trans ih hstep

lemma of_h_eq_zero (h0 : 0 < α) (h1 : α < 1) : (GenContFract.of α).h = 0 := by
  rw [GenContFract.of_h_eq_floor]
  have hf : ⌊α⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0.le, h1⟩
  exact_mod_cast hf

/-- Exact identification of `cfP` and `cfQ` with Mathlib's `(GenContFract.of α).nums` and `.dens`. -/
lemma cfP_cfQ_eq_nums_dens (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    ((cfP α hα n : ℝ) = (GenContFract.of α).nums n) ∧
    ((cfQ α hα n : ℝ) = (GenContFract.of α).dens n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [cfP_zero, cfQ_zero, GenContFract.zeroth_num_eq_h, GenContFract.zeroth_den_eq_one,
          of_h_eq_zero h0 h1]
      simp
    | 1 =>
      have hs0 := of_s_get?_eq hα 0
      rw [GenContFract.first_num_eq hs0, GenContFract.first_den_eq hs0,
          of_h_eq_zero h0 h1, cfP_one, cfQ_one]
      simp
    | k + 2 =>
      have hsk := of_s_get?_eq hα (k + 1)
      have hrec := GenContFract.contsAux_recurrence hsk rfl rfl
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      rw [GenContFract.num_eq_conts_a, GenContFract.den_eq_conts_b,
          GenContFract.nth_cont_eq_succ_nth_contAux] at ih1 ih0 ⊢
      rw [hrec]
      rw [← ih1.1, ← ih1.2, ← ih0.1, ← ih0.2, cfP_succ_succ, cfQ_succ_succ]
      push_cast
      constructor <;> ring

lemma cfP_eq_nums (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    (cfP α hα n : ℝ) = (GenContFract.of α).nums n :=
  (cfP_cfQ_eq_nums_dens hα h0 h1 n).1

lemma cfQ_eq_dens (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1) (n : ℕ) :
    (cfQ α hα n : ℝ) = (GenContFract.of α).dens n :=
  (cfP_cfQ_eq_nums_dens hα h0 h1 n).2

/-- **Determinant identity**:
`q_{i+1} p_i - q_i p_{i+1} = (-1)^{i+1}` in `ℤ` for every `i : ℕ`. -/
theorem cf_determinant_int (hα : Irrational α) (i : ℕ) :
    (cfQ α hα (i + 1) : ℤ) * (cfP α hα i : ℤ) - (cfQ α hα i : ℤ) * (cfP α hα (i + 1) : ℤ) =
      (-1 : ℤ) ^ (i + 1) := by
  induction i with
  | zero =>
    simp [cfQ_zero, cfQ_one, cfP_zero, cfP_one]
  | succ k ih =>
    have hq : (cfQ α hα (k + 2) : ℤ) =
        (cfPartQuot α hα (k + 1) : ℤ) * (cfQ α hα (k + 1) : ℤ) + (cfQ α hα k : ℤ) := by
      rw [cfQ_succ_succ]; push_cast; ring
    have hp : (cfP α hα (k + 2) : ℤ) =
        (cfPartQuot α hα (k + 1) : ℤ) * (cfP α hα (k + 1) : ℤ) + (cfP α hα k : ℤ) := by
      rw [cfP_succ_succ]; push_cast; ring
    rw [hq, hp, pow_succ]
    linarith

/-- The unsigned Ostrowski approximation error `θ_i := (-1)^i * (q_i α - p_i)`. -/
noncomputable def cfTheta (α : ℝ) (hα : Irrational α) (i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * ((cfQ α hα i : ℝ) * α - (cfP α hα i : ℝ))

lemma cfTheta_zero (hα : Irrational α) : cfTheta α hα 0 = α := by
  simp [cfTheta, cfQ_zero, cfP_zero]

lemma cfTheta_pos (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1) (i : ℕ) :
    0 < cfTheta α hα i := by
  have hst := stream_eq_some_cfPair hα i
  have hsub := GenContFract.sub_convs_eq hst
  have hfr_ne : (cfPair α hα i).fr ≠ 0 := by
    intro hfr0
    have hnone := GenContFract.IntFractPair.stream_eq_none_of_fr_eq_zero hst hfr0
    have hterm : (GenContFract.of α).TerminatedAt i :=
      GenContFract.of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr hnone
    exact gcf_not_terminatedAt hα i hterm
  have hfr_pos : 0 < (cfPair α hα i).fr :=
    lt_of_le_of_ne (GenContFract.IntFractPair.nth_stream_fr_nonneg hst) hfr_ne.symm
  dsimp only at hsub
  rw [if_neg hfr_ne] at hsub
  have hB : ((GenContFract.of α).contsAux (i + 1)).b = (cfQ α hα i : ℝ) := by
    rw [cfQ_eq_dens hα h0 h1 i, GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux]
  have hpB_nn : 0 ≤ ((GenContFract.of α).contsAux i).b := GenContFract.zero_le_of_contsAux_b
  have hq_pos : (0 : ℝ) < (cfQ α hα i : ℝ) := by exact_mod_cast cfQ_pos hα i
  have hconv : (GenContFract.of α).convs i = (cfP α hα i : ℝ) / (cfQ α hα i : ℝ) := by
    rw [GenContFract.conv_eq_num_div_den, cfP_eq_nums hα h0 h1 i, cfQ_eq_dens hα h0 h1 i]
  rw [hconv, hB] at hsub
  have hdenom_pos : 0 < (cfPair α hα i).fr⁻¹ * (cfQ α hα i : ℝ) + ((GenContFract.of α).contsAux i).b :=
    add_pos_of_pos_of_nonneg (mul_pos (inv_pos.mpr hfr_pos) hq_pos) hpB_nn
  have hmul : (cfQ α hα i : ℝ) * α - (cfP α hα i : ℝ) =
      (-1 : ℝ) ^ i / ((cfPair α hα i).fr⁻¹ * (cfQ α hα i : ℝ) + ((GenContFract.of α).contsAux i).b) := by
    have h1' : (cfQ α hα i : ℝ) * (α - (cfP α hα i : ℝ) / (cfQ α hα i : ℝ)) =
        (cfQ α hα i : ℝ) * ((-1 : ℝ) ^ i / ((cfQ α hα i : ℝ) *
          ((cfPair α hα i).fr⁻¹ * (cfQ α hα i : ℝ) + ((GenContFract.of α).contsAux i).b))) :=
      congrArg (fun x => (cfQ α hα i : ℝ) * x) hsub
    have hq_ne : (cfQ α hα i : ℝ) ≠ 0 := hq_pos.ne'
    have hdenom_ne : (cfPair α hα i).fr⁻¹ * (cfQ α hα i : ℝ) + ((GenContFract.of α).contsAux i).b ≠ 0 :=
      hdenom_pos.ne'
    field_simp [hq_ne, hdenom_ne] at h1' ⊢
    linarith
  unfold cfTheta
  rw [hmul]
  have hsq1 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [← mul_div_assoc, hsq1]
  exact div_pos zero_lt_one hdenom_pos

/-- Base recurrence `a_1 * θ_0 + θ_1 = 1`. -/
lemma cfTheta_base (hα : Irrational α) :
    (cfPartQuot α hα 0 : ℝ) * cfTheta α hα 0 + cfTheta α hα 1 = 1 := by
  unfold cfTheta
  rw [cfQ_zero, cfQ_one, cfP_zero, cfP_one]
  simp

/-- General recurrence `a_{i+2} * θ_{i+1} + θ_{i+2} = θ_i` for all `i : ℕ`. -/
lemma cfTheta_recurrence (hα : Irrational α) (i : ℕ) :
    (cfPartQuot α hα (i + 1) : ℝ) * cfTheta α hα (i + 1) + cfTheta α hα (i + 2) =
      cfTheta α hα i := by
  unfold cfTheta
  have hq : (cfQ α hα (i + 2) : ℝ) =
      (cfPartQuot α hα (i + 1) : ℝ) * (cfQ α hα (i + 1) : ℝ) + (cfQ α hα i : ℝ) := by
    rw [cfQ_succ_succ]; push_cast; ring
  have hp : (cfP α hα (i + 2) : ℝ) =
      (cfPartQuot α hα (i + 1) : ℝ) * (cfP α hα (i + 1) : ℝ) + (cfP α hα i : ℝ) := by
    rw [cfP_succ_succ]; push_cast; ring
  rw [hq, hp, pow_succ, pow_succ]
  ring

end ContinuedFractionSetup

/-! ## 2. General Ostrowski Admissibility, Existence, Uniqueness, and Target 1 (Universal Floor Identity) -/

section OstrowskiGeneral

variable {α : ℝ}

/-- Ostrowski admissibility of a digit sequence `ε : ℕ → ℕ` for irrational `α ∈ (0, 1)`. -/
def IsGenOstrowskiAdmissible (α : ℝ) (hα : Irrational α) (ε : ℕ → ℕ) : Prop :=
  (∃ N, ∀ i ≥ N, ε i = 0) ∧
  ε 0 < cfPartQuot α hα 0 ∧
  (∀ i, ε i ≤ cfPartQuot α hα i) ∧
  (∀ i, ε (i + 1) = cfPartQuot α hα (i + 1) → ε i = 0)

/-- Fundamental prefix-sum bound for general Ostrowski expansions:
`∑_{i < N} ε_i q_i < q_N` for every admissible `ε` and every `N : ℕ`. -/
lemma cfQ_sum_lt (hα : Irrational α) {ε : ℕ → ℕ}
    (hε : IsGenOstrowskiAdmissible α hα ε) (N : ℕ) :
    ∑ i ∈ range N, ε i * cfQ α hα i < cfQ α hα N := by
  induction N using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [cfQ_zero]
    | 1 =>
      simp only [range_one, sum_singleton, cfQ_zero, cfQ_one, mul_one]
      exact hε.2.1
    | k + 2 =>
      rw [Finset.sum_range_succ]
      have hle := hε.2.2.1 (k + 1)
      by_cases htop : ε (k + 1) = cfPartQuot α hα (k + 1)
      · have hprev : ε k = 0 := hε.2.2.2 k htop
        rw [Finset.sum_range_succ, hprev, zero_mul, add_zero, htop, cfQ_succ_succ]
        have hlt := ih k (by omega)
        omega
      · have hlt_a : ε (k + 1) ≤ cfPartQuot α hα (k + 1) - 1 := by omega
        have hlt_prev := ih (k + 1) (by omega)
        have hpos_k := cfQ_pos hα k
        have ha_pos := cfPartQuot_pos hα (k + 1)
        have hmul : ε (k + 1) * cfQ α hα (k + 1) ≤ (cfPartQuot α hα (k + 1) - 1) * cfQ α hα (k + 1) :=
          Nat.mul_le_mul_right _ hlt_a
        have heq : (cfPartQuot α hα (k + 1) - 1) * cfQ α hα (k + 1) + cfQ α hα (k + 1) =
            cfPartQuot α hα (k + 1) * cfQ α hα (k + 1) := by
          cases h : cfPartQuot α hα (k + 1) with
          | zero => omega
          | succ a' => simp [Nat.succ_mul]
        rw [cfQ_succ_succ]
        omega

/-- Uniqueness of general Ostrowski representations. -/
theorem genOstrowski_unique (hα : Irrational α) {ε₁ ε₂ : ℕ → ℕ}
    (h₁ : IsGenOstrowskiAdmissible α hα ε₁) (h₂ : IsGenOstrowskiAdmissible α hα ε₂)
    {N : ℕ} (hN₁ : ∀ i ≥ N, ε₁ i = 0) (hN₂ : ∀ i ≥ N, ε₂ i = 0)
    (heq : ∑ i ∈ range N, ε₁ i * cfQ α hα i = ∑ i ∈ range N, ε₂ i * cfQ α hα i) :
    ε₁ = ε₂ := by
  funext i
  by_contra hne
  have hex : ∃ j ∈ range N, ε₁ j ≠ ε₂ j := by
    by_cases hi : i < N
    · exact ⟨i, mem_range.mpr hi, hne⟩
    · exfalso; exact hne (by rw [hN₁ i (by omega), hN₂ i (by omega)])
  set S := (range N).filter (fun j => ε₁ j ≠ ε₂ j)
  have hSne : S.Nonempty := by
    rcases hex with ⟨j, hj, hne'⟩
    exact ⟨j, mem_filter.mpr ⟨hj, hne'⟩⟩
  set M := S.max' hSne
  have hM_mem : M ∈ S := max'_mem S hSne
  have hM_lt : M < N := mem_range.mp (mem_filter.mp hM_mem).1
  have hM_ne : ε₁ M ≠ ε₂ M := (mem_filter.mp hM_mem).2
  have h_above : ∀ j, M < j → j < N → ε₁ j = ε₂ j := by
    intro j hMj hjN
    by_contra hne'
    have hjS : j ∈ S := mem_filter.mpr ⟨mem_range.mpr hjN, hne'⟩
    have hle := le_max' S j hjS
    omega
  have hsplit : ∀ ε : ℕ → ℕ,
      ∑ j ∈ range N, ε j * cfQ α hα j =
        (∑ j ∈ range (M + 1), ε j * cfQ α hα j) + ∑ j ∈ Ico (M + 1) N, ε j * cfQ α hα j := by
    intro ε; rw [← Finset.sum_range_add_sum_Ico _ (by omega : M + 1 ≤ N)]
  have htail : ∑ j ∈ Ico (M + 1) N, ε₁ j * cfQ α hα j = ∑ j ∈ Ico (M + 1) N, ε₂ j * cfQ α hα j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mem_Ico] at hj; rw [h_above j (by omega) hj.2]
  rw [hsplit ε₁, hsplit ε₂, htail] at heq
  have hlow : ∑ j ∈ range (M + 1), ε₁ j * cfQ α hα j = ∑ j ∈ range (M + 1), ε₂ j * cfQ α hα j :=
    add_right_cancel heq
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hlow
  have hlt1 := cfQ_sum_lt hα h₁ M
  have hlt2 := cfQ_sum_lt hα h₂ M
  rcases lt_or_gt_of_ne hM_ne with hlt | hgt
  · have : (ε₁ M + 1) * cfQ α hα M ≤ ε₂ M * cfQ α hα M := Nat.mul_le_mul_right _ hlt
    rw [add_mul, one_mul] at this; omega
  · have : (ε₂ M + 1) * cfQ α hα M ≤ ε₁ M * cfQ α hα M := Nat.mul_le_mul_right _ hgt
    rw [add_mul, one_mul] at this; omega

/-- Existence of a unique admissible Ostrowski representation for every `n : ℕ` and irrational `α`. -/
theorem genOstrowski_exists (hα : Irrational α) (n : ℕ) :
    ∃ ε : ℕ → ℕ, IsGenOstrowskiAdmissible α hα ε ∧
      ∃ N, (∀ i ≥ N, ε i = 0) ∧ ∑ i ∈ range N, ε i * cfQ α hα i = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨fun _ => 0, ⟨⟨0, fun _ _ => rfl⟩, cfPartQuot_pos hα 0, fun _ => Nat.zero_le _,
        fun _ _ => rfl⟩, 0, fun _ _ => rfl, by simp⟩
    · have hex_gt : ∃ m, n < cfQ α hα m := by
        refine ⟨n + 2, ?_⟩
        have hmono : ∀ m, m ≤ cfQ α hα (m + 1) := by
          intro m; induction m with
          | zero => exact Nat.zero_le _
          | succ m ihm =>
            have hlt := cfQ_strictMono_from_one hα (by omega : 1 ≤ m + 1) (by omega : m + 1 < m + 2)
            rw [show m + 1 + 1 = m + 2 from rfl]
            omega
        have h1 := hmono (n + 1)
        rw [show n + 1 + 1 = n + 2 from rfl] at h1
        omega
      set m_top := Nat.find hex_gt
      have hm_gt : n < cfQ α hα m_top := Nat.find_spec hex_gt
      have hm_pos : 0 < m_top := by
        by_contra h0
        have hm0 : m_top = 0 := by omega
        rw [hm0, cfQ_zero] at hm_gt; omega
      set k := m_top - 1
      have hk_le : cfQ α hα k ≤ n := by
        have := Nat.find_min hex_gt (show k < m_top by omega)
        omega
      have hk1_gt : n < cfQ α hα (k + 1) := by rwa [show k + 1 = m_top by omega]
      set qk := cfQ α hα k
      have hqk_pos : 0 < qk := cfQ_pos hα k
      set c := n / qk
      set r := n % qk
      have hc_pos : 1 ≤ c := Nat.div_pos hk_le hqk_pos
      have hr_lt_qk : r < qk := Nat.mod_lt n hqk_pos
      have hr_lt_n : r < n := lt_of_lt_of_le hr_lt_qk hk_le
      have hdm : c * qk + r = n := by dsimp [c, r]; have := Nat.div_add_mod n qk; linarith
      obtain ⟨εr, hεr_adm, Nr, hNr_zero, hNr_sum⟩ := ih r hr_lt_n
      have hεr_ge_k : ∀ j ≥ k, εr j = 0 := by
        intro j hj
        by_contra hne
        have hj_lt : j < Nr := by by_contra hge; exact hne (hNr_zero j (by omega))
        have hle : cfQ α hα j ≤ ∑ i ∈ range Nr, εr i * cfQ α hα i := by
          have h1 : cfQ α hα j ≤ εr j * cfQ α hα j := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
          exact le_trans h1 (Finset.single_le_sum (f := fun i => εr i * cfQ α hα i)
            (fun _ _ => Nat.zero_le _) (mem_range.mpr hj_lt))
        rw [hNr_sum] at hle
        have hqj_ge : qk ≤ cfQ α hα j := cfQ_mono hα hj
        omega
      let ε : ℕ → ℕ := fun j => if j = k then c else εr j
      have hε_zero : ∀ j ≥ k + 1, ε j = 0 := by
        intro j hj; dsimp [ε]; rw [if_neg (by omega)]; exact hεr_ge_k j (by omega)
      have hε_sum : ∑ i ∈ range (k + 1), ε i * cfQ α hα i = n := by
        rw [Finset.sum_range_succ]
        have hlow : ∑ i ∈ range k, ε i * cfQ α hα i = r := by
          have h1 : ∑ i ∈ range k, ε i * cfQ α hα i = ∑ i ∈ range k, εr i * cfQ α hα i :=
            Finset.sum_congr rfl fun i hi => by dsimp [ε]; rw [if_neg (by rw [mem_range] at hi; omega)]
          rw [h1, ← hNr_sum]
          rcases le_or_gt k Nr with hle | hgt
          · rw [← Finset.sum_range_add_sum_Ico _ hle]
            have h0 : ∑ i ∈ Ico k Nr, εr i * cfQ α hα i = 0 :=
              Finset.sum_eq_zero fun i hi => by rw [hεr_ge_k i (mem_Ico.mp hi).1, zero_mul]
            rw [h0, add_zero]
          · rw [← Finset.sum_range_add_sum_Ico _ hgt.le]
            have h0 : ∑ i ∈ Ico Nr k, εr i * cfQ α hα i = 0 :=
              Finset.sum_eq_zero fun i hi => by rw [hNr_zero i (mem_Ico.mp hi).1, zero_mul]
            rw [h0, add_zero]
        rw [hlow]; dsimp [ε]; rw [if_pos rfl]; linarith
      have hc0 : k = 0 → c < cfPartQuot α hα 0 := by
        intro hk0
        have hq1 : cfQ α hα 1 = cfPartQuot α hα 0 := cfQ_one hα
        have hq0 : qk = 1 := by dsimp [qk]; rw [hk0]; exact cfQ_zero hα
        rw [hk0, zero_add, hq1] at hk1_gt
        dsimp [c]; rw [hq0, Nat.div_one]; exact hk1_gt
      have hc_le : c ≤ cfPartQuot α hα k := by
        cases hk_c : k with
        | zero => exact (hc0 hk_c).le
        | succ k' =>
          have hq_rec : cfQ α hα (k' + 2) = cfPartQuot α hα (k' + 1) * cfQ α hα (k' + 1) + cfQ α hα k' := cfQ_succ_succ hα k'
          have hq_le : cfQ α hα k' ≤ cfQ α hα (k' + 1) := cfQ_mono hα (by omega)
          have hk1_gt' : n < cfQ α hα (k' + 2) := by rwa [hk_c] at hk1_gt
          have hqk_eq : qk = cfQ α hα (k' + 1) := by dsimp [qk]; rw [hk_c]
          have hlt_mul : n < (cfPartQuot α hα (k' + 1) + 1) * qk := by
            rw [hqk_eq, add_mul, one_mul]; omega
          have : c < cfPartQuot α hα (k' + 1) + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          omega
      refine ⟨ε, ⟨⟨k + 1, hε_zero⟩, ?_, ?_, ?_⟩, k + 1, hε_zero, hε_sum⟩
      · dsimp [ε]; split_ifs with h0k
        · exact hc0 h0k.symm
        · exact hεr_adm.2.1
      · intro i; dsimp [ε]; split_ifs with hik
        · rw [hik]; exact hc_le
        · exact hεr_adm.2.2.1 i
      · intro i hi; dsimp [ε] at hi ⊢
        by_cases hik : i = k
        · rw [hik, if_neg (by omega)] at hi
          have h0 := hεr_ge_k (k + 1) (by omega)
          have hpos := cfPartQuot_pos hα (k + 1)
          omega
        · rw [if_neg hik]
          by_cases hi1k : i + 1 = k
          · rw [if_pos hi1k] at hi
            have hr_lt_qi : r < cfQ α hα i := by
              have hq_rec : cfQ α hα (i + 2) = cfPartQuot α hα (i + 1) * cfQ α hα (i + 1) + cfQ α hα i := cfQ_succ_succ hα i
              have hk1_gt' : n < cfQ α hα (i + 2) := by rw [← hi1k] at hk1_gt; exact hk1_gt
              have hdm' : c * cfQ α hα (i + 1) + r = n := by dsimp [qk] at hdm; rwa [← hi1k] at hdm
              rw [hi] at hdm'; omega
            by_contra hne
            have hi_lt : i < Nr := by by_contra hge; exact hne (hNr_zero i (by omega))
            have hle_r : cfQ α hα i ≤ r := by
              rw [← hNr_sum]
              have h1' : cfQ α hα i ≤ εr i * cfQ α hα i := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
              exact le_trans h1' (Finset.single_le_sum (f := fun j => εr j * cfQ α hα j)
                (fun _ _ => Nat.zero_le _) (mem_range.mpr hi_lt))
            omega
          · rw [if_neg hi1k] at hi
            exact hεr_adm.2.2.2 i hi

/-- The canonical Ostrowski digit function `ε_i^{(α)}(n)` for any irrational `α ∈ (0, 1)`. -/
noncomputable def ostrowskiDigit (α : ℝ) (hα : Irrational α) (n : ℕ) : ℕ → ℕ :=
  Classical.choose (genOstrowski_exists hα n)

lemma ostrowskiDigit_spec (hα : Irrational α) (n : ℕ) :
    IsGenOstrowskiAdmissible α hα (ostrowskiDigit α hα n) ∧
    ∃ N, (∀ i ≥ N, ostrowskiDigit α hα n i = 0) ∧
      ∑ i ∈ range N, ostrowskiDigit α hα n i * cfQ α hα i = n :=
  Classical.choose_spec (genOstrowski_exists hα n)

/-- The general Ostrowski digit sum `s_α(n) = ∑_{i} ε_i^{(α)}(n)`. -/
noncomputable def ostrowskiSum (α : ℝ) (hα : Irrational α) (n : ℕ) : ℕ :=
  ∑ i ∈ range (Classical.choose (ostrowskiDigit_spec hα n).2), ostrowskiDigit α hα n i

lemma ostrowskiSum_eq_sum_range (hα : Irrational α) {n N : ℕ}
    (hN : ∀ i ≥ N, ostrowskiDigit α hα n i = 0) :
    ostrowskiSum α hα n = ∑ i ∈ range N, ostrowskiDigit α hα n i := by
  unfold ostrowskiSum
  set N₀ := Classical.choose (ostrowskiDigit_spec hα n).2
  have hN₀ := (Classical.choose_spec (ostrowskiDigit_spec hα n).2).1
  rcases le_or_gt N₀ N with hle | hgt
  · rw [← Finset.sum_range_add_sum_Ico _ hle]
    have h0 : ∑ i ∈ Ico N₀ N, ostrowskiDigit α hα n i = 0 :=
      Finset.sum_eq_zero fun i hi => hN₀ i (mem_Ico.mp hi).1
    rw [h0, add_zero]
  · rw [← Finset.sum_range_add_sum_Ico _ hgt.le]
    have h0 : ∑ i ∈ Ico N N₀, ostrowskiDigit α hα n i = 0 :=
      Finset.sum_eq_zero fun i hi => hN i (mem_Ico.mp hi).1
    rw [h0, add_zero]

/-- Key telescoping upper bound on even-indexed Ostrowski error terms:
`∑_{k < K} ε_{2k} θ_{2k} < 1 - α` for every `K : ℕ`. -/
lemma ostrowski_even_sum_lt (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    {ε : ℕ → ℕ} (hε0 : ε 0 < cfPartQuot α hα 0) (hε_le : ∀ i, ε i ≤ cfPartQuot α hα i) (K : ℕ) :
    ∑ k ∈ range K, (ε (2 * k) : ℝ) * cfTheta α hα (2 * k) < 1 - α := by
  cases K with
  | zero =>
    simp; linarith
  | succ K' =>
    rw [Finset.sum_range_succ']
    simp only [mul_zero]
    have htail : ∑ k ∈ range K', (ε (2 * (k + 1)) : ℝ) * cfTheta α hα (2 * (k + 1)) ≤
        cfTheta α hα 1 - cfTheta α hα (2 * K' + 1) := by
      induction K' with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hle_m : (ε (2 * (m + 1)) : ℝ) * cfTheta α hα (2 * (m + 1)) ≤
            cfTheta α hα (2 * m + 1) - cfTheta α hα (2 * m + 3) := by
          have hpos := cfTheta_pos hα h0 h1 (2 * (m + 1))
          have h1' : (ε (2 * (m + 1)) : ℝ) ≤ (cfPartQuot α hα (2 * (m + 1)) : ℝ) := by
            exact_mod_cast hε_le (2 * (m + 1))
          have hrec := cfTheta_recurrence hα (2 * m + 1)
          have hmul := mul_le_mul_of_nonneg_right h1' hpos.le
          have hidx1 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
          have hidx2 : 2 * m + 1 + 2 = 2 * m + 3 := by omega
          rw [hidx1, hidx2] at hrec
          linarith
        have hidx : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
        rw [hidx]
        linarith
    have h0_le : (ε 0 : ℝ) * cfTheta α hα 0 ≤ ((cfPartQuot α hα 0 : ℝ) - 1) * cfTheta α hα 0 := by
      have h1' : (ε 0 : ℝ) ≤ (cfPartQuot α hα 0 : ℝ) - 1 := by
        have : ε 0 + 1 ≤ cfPartQuot α hα 0 := hε0
        have : (ε 0 : ℝ) + 1 ≤ (cfPartQuot α hα 0 : ℝ) := by exact_mod_cast this
        linarith
      exact mul_le_mul_of_nonneg_right h1' (cfTheta_pos hα h0 h1 0).le
    have hbase := cfTheta_base hα
    have hth0 := cfTheta_zero hα
    have hpos_end := cfTheta_pos hα h0 h1 (2 * K' + 1)
    linarith

/-- Key telescoping upper bound on odd-indexed Ostrowski error terms:
`∑_{k < K} ε_{2k+1} θ_{2k+1} < α` for every `K : ℕ`. -/
lemma ostrowski_odd_sum_lt (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    {ε : ℕ → ℕ} (hε_le : ∀ i, ε i ≤ cfPartQuot α hα i) (K : ℕ) :
    ∑ k ∈ range K, (ε (2 * k + 1) : ℝ) * cfTheta α hα (2 * k + 1) < α := by
  have hle : ∑ k ∈ range K, (ε (2 * k + 1) : ℝ) * cfTheta α hα (2 * k + 1) ≤
      cfTheta α hα 0 - cfTheta α hα (2 * K) := by
    induction K with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hle_m : (ε (2 * m + 1) : ℝ) * cfTheta α hα (2 * m + 1) ≤
          cfTheta α hα (2 * m) - cfTheta α hα (2 * m + 2) := by
        have hpos := cfTheta_pos hα h0 h1 (2 * m + 1)
        have h1' : (ε (2 * m + 1) : ℝ) ≤ (cfPartQuot α hα (2 * m + 1) : ℝ) := by
          exact_mod_cast hε_le (2 * m + 1)
        have hrec := cfTheta_recurrence hα (2 * m)
        have hmul := mul_le_mul_of_nonneg_right h1' hpos.le
        linarith
      have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [hidx]
      linarith
  have hth0 := cfTheta_zero hα
  have hpos_end := cfTheta_pos hα h0 h1 (2 * K)
  linarith

/-- **Key alternating error bound** from Line I Part I Case B:
For any irrational `α ∈ (0, 1)` and any digit sequence `ε` with `ε 0 < a_1` and `ε i ≤ a_{i+1}`,
`-α < ∑_{i < N} ε_i (-1)^i θ_i < 1 - α`. -/
theorem ostrowski_alt_theta_bounds (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    {ε : ℕ → ℕ} (hε0 : ε 0 < cfPartQuot α hα 0) (hε_le : ∀ i, ε i ≤ cfPartQuot α hα i) (N : ℕ) :
    -α < ∑ i ∈ range N, (ε i : ℝ) * (-1 : ℝ) ^ i * cfTheta α hα i ∧
    ∑ i ∈ range N, (ε i : ℝ) * (-1 : ℝ) ^ i * cfTheta α hα i < 1 - α := by
  set K := N
  let ε' : ℕ → ℕ := fun i => if i < N then ε i else 0
  have hε'0 : ε' 0 < cfPartQuot α hα 0 := by
    dsimp [ε']; split_ifs
    · exact hε0
    · exact cfPartQuot_pos hα 0
  have hε'_le : ∀ i, ε' i ≤ cfPartQuot α hα i := by
    intro i; dsimp [ε']; split_ifs
    · exact hε_le i
    · exact Nat.zero_le _
  have hsum_pad : ∑ i ∈ range N, (ε i : ℝ) * (-1 : ℝ) ^ i * cfTheta α hα i =
      ∑ i ∈ range (2 * K), (ε' i : ℝ) * (-1 : ℝ) ^ i * cfTheta α hα i := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : N ≤ 2 * K)]
    have hlow : ∑ i ∈ range N, (ε' i : ℝ) * (-1 : ℝ) ^ i * cfTheta α hα i =
        ∑ i ∈ range N, (ε i : ℝ) * (-1 : ℝ) ^ i * cfTheta α hα i :=
      Finset.sum_congr rfl fun i hi => by dsimp [ε']; rw [if_pos (mem_range.mp hi)]
    have hhi : ∑ i ∈ Ico N (2 * K), (ε' i : ℝ) * (-1 : ℝ) ^ i * cfTheta α hα i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        dsimp [ε']; rw [if_neg (by rw [mem_Ico] at hi; omega)]; simp
    rw [hlow, hhi, add_zero]
  have hpair : ∀ (f : ℕ → ℝ) (M : ℕ), ∑ j ∈ range (2 * M), f j =
      (∑ k ∈ range M, f (2 * k)) + (∑ k ∈ range M, f (2 * k + 1)) := by
    intro f M; induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          ih, Finset.sum_range_succ, Finset.sum_range_succ]; ring
  rw [hsum_pad, hpair]
  have hev : ∑ k ∈ range K, (ε' (2 * k) : ℝ) * (-1 : ℝ) ^ (2 * k) * cfTheta α hα (2 * k) =
      ∑ k ∈ range K, (ε' (2 * k) : ℝ) * cfTheta α hα (2 * k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_mul]; norm_num
  have hodd : ∑ k ∈ range K, (ε' (2 * k + 1) : ℝ) * (-1 : ℝ) ^ (2 * k + 1) * cfTheta α hα (2 * k + 1) =
      -(∑ k ∈ range K, (ε' (2 * k + 1) : ℝ) * cfTheta α hα (2 * k + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add, pow_mul]; norm_num
  rw [hev, hodd]
  have hev_nn : 0 ≤ ∑ k ∈ range K, (ε' (2 * k) : ℝ) * cfTheta α hα (2 * k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (cfTheta_pos hα h0 h1 _).le
  have hodd_nn : 0 ≤ ∑ k ∈ range K, (ε' (2 * k + 1) : ℝ) * cfTheta α hα (2 * k + 1) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (cfTheta_pos hα h0 h1 _).le
  have hev_lt := ostrowski_even_sum_lt hα h0 h1 hε'0 hε'_le K
  have hodd_lt := ostrowski_odd_sum_lt hα h0 h1 hε'_le K
  constructor <;> linarith

/-- **Target 1 (Universal Ostrowski Floor Identity)**:
For every irrational `α ∈ (0, 1)` (no quadratic hypothesis needed), every `N : ℕ`, and every
Ostrowski-admissible digit sequence `ε` with `n = ∑_{i < N} ε_i q_i`,
  `∑_{i < N} ε_i p_i = ⌊(n + 1) * α⌋`. -/
theorem ostrowski_floor_identity (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    {ε : ℕ → ℕ} (hε : IsGenOstrowskiAdmissible α hα ε) (N : ℕ) :
    ((∑ i ∈ range N, ε i * cfP α hα i : ℕ) : ℤ) =
      ⌊(((∑ i ∈ range N, ε i * cfQ α hα i : ℕ) + 1 : ℕ) : ℝ) * α⌋ := by
  symm
  rw [Int.floor_eq_iff]
  have hdecomp : (((∑ i ∈ range N, ε i * cfQ α hα i : ℕ) + 1 : ℕ) : ℝ) * α -
      ((∑ i ∈ range N, ε i * cfP α hα i : ℕ) : ℝ) =
      α + ∑ i ∈ range N, (ε i : ℝ) * (-1 : ℝ) ^ i * cfTheta α hα i := by
    push_cast
    rw [add_mul, one_mul, Finset.sum_mul]
    have hterm : ∑ i ∈ range N, (ε i : ℝ) * (cfQ α hα i : ℝ) * α -
        ∑ i ∈ range N, (ε i : ℝ) * (cfP α hα i : ℝ) =
        ∑ i ∈ range N, (ε i : ℝ) * (-1 : ℝ) ^ i * cfTheta α hα i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold cfTheta
      have hsq1 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
        rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
      calc (ε i : ℝ) * (cfQ α hα i : ℝ) * α - (ε i : ℝ) * (cfP α hα i : ℝ)
          = (ε i : ℝ) * 1 * ((cfQ α hα i : ℝ) * α - (cfP α hα i : ℝ)) := by ring
        _ = (ε i : ℝ) * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) * ((cfQ α hα i : ℝ) * α - (cfP α hα i : ℝ)) := by
              rw [hsq1]
        _ = (ε i : ℝ) * (-1 : ℝ) ^ i * ((-1 : ℝ) ^ i * ((cfQ α hα i : ℝ) * α - (cfP α hα i : ℝ))) := by ring
    linarith
  have hbounds := ostrowski_alt_theta_bounds hα h0 h1 hε.2.1 hε.2.2.1 N
  rw [Int.cast_natCast]
  constructor <;> linarith

/-- **Target 1 (Canonical Greedy Ostrowski Expansion Form)**:
For every irrational `α ∈ (0, 1)` and every `n : ℕ`, if `N` is any bound above the support of
`ostrowskiDigit α hα n`, then `∑_{i < N} ε_i^{(α)}(n) p_i = ⌊(n + 1) α⌋`. -/
theorem ostrowskiDigit_floor_identity (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    (n N : ℕ) (hN : ∀ i ≥ N, ostrowskiDigit α hα n i = 0) :
    ((∑ i ∈ range N, ostrowskiDigit α hα n i * cfP α hα i : ℕ) : ℤ) =
      ⌊((n + 1 : ℕ) : ℝ) * α⌋ := by
  obtain ⟨hadm, N₀, hN₀_zero, hN₀_sum⟩ := ostrowskiDigit_spec hα n
  have hsum_q : ∑ i ∈ range N, ostrowskiDigit α hα n i * cfQ α hα i = n := by
    rcases le_or_gt N₀ N with hle | hgt
    · calc ∑ i ∈ range N, ostrowskiDigit α hα n i * cfQ α hα i
          = (∑ i ∈ range N₀, ostrowskiDigit α hα n i * cfQ α hα i) +
            (∑ i ∈ Ico N₀ N, ostrowskiDigit α hα n i * cfQ α hα i) :=
              (Finset.sum_range_add_sum_Ico _ hle).symm
        _ = n + 0 := by
              rw [hN₀_sum, Finset.sum_eq_zero fun i hi => by rw [hN₀_zero i (mem_Ico.mp hi).1, zero_mul]]
        _ = n := add_zero n
    · have h0' : ∑ i ∈ Ico N N₀, ostrowskiDigit α hα n i * cfQ α hα i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hN i (mem_Ico.mp hi).1, zero_mul]
      calc ∑ i ∈ range N, ostrowskiDigit α hα n i * cfQ α hα i
          = (∑ i ∈ range N, ostrowskiDigit α hα n i * cfQ α hα i) +
            (∑ i ∈ Ico N N₀, ostrowskiDigit α hα n i * cfQ α hα i) := by rw [h0', add_zero]
        _ = ∑ i ∈ range N₀, ostrowskiDigit α hα n i * cfQ α hα i :=
              Finset.sum_range_add_sum_Ico _ hgt.le
        _ = n := hN₀_sum
  have hid := ostrowski_floor_identity hα h0 h1 hadm N
  rwa [hsum_q] at hid

end OstrowskiGeneral

/-! ## 3. Target 2: Line I Part I Case B Congruence (Existence/Uniqueness of `(u, v)` and `s_α(n) mod d`) -/

section CaseBCongruence

variable {α : ℝ}

/-- Explicit Case B coefficients `u = (-1)^{L_0}(p_{L_0+1} - p_{L_0})` and
`v = (-1)^{L_0+1}(q_{L_0+1} - q_{L_0})` from the unimodular determinant system. -/
noncomputable def caseBU (α : ℝ) (hα : Irrational α) (L₀ : ℕ) : ℤ :=
  (-1 : ℤ) ^ L₀ * ((cfP α hα (L₀ + 1) : ℤ) - (cfP α hα L₀ : ℤ))

noncomputable def caseBV (α : ℝ) (hα : Irrational α) (L₀ : ℕ) : ℤ :=
  (-1 : ℤ) ^ (L₀ + 1) * ((cfQ α hα (L₀ + 1) : ℤ) - (cfQ α hα L₀ : ℤ))

/-- Exact integer solution at `i = L₀` and `i = L₀ + 1` via `q_{L₀+1} p_{L₀} - q_{L₀} p_{L₀+1} = (-1)^{L₀+1}`. -/
lemma caseB_uv_exact_base (hα : Irrational α) (L₀ : ℕ) :
    caseBU α hα L₀ * (cfQ α hα L₀ : ℤ) + caseBV α hα L₀ * (cfP α hα L₀ : ℤ) = 1 ∧
    caseBU α hα L₀ * (cfQ α hα (L₀ + 1) : ℤ) + caseBV α hα L₀ * (cfP α hα (L₀ + 1) : ℤ) = 1 := by
  have hdet := cf_determinant_int hα L₀
  have hsq : (-1 : ℤ) ^ L₀ * (-1 : ℤ) ^ L₀ = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hpow : (-1 : ℤ) ^ (L₀ + 1) = -((-1 : ℤ) ^ L₀) := by rw [pow_succ]; ring
  unfold caseBU caseBV
  rw [hpow] at hdet ⊢
  constructor
  · calc (-1 : ℤ) ^ L₀ * ((cfP α hα (L₀ + 1) : ℤ) - (cfP α hα L₀ : ℤ)) * (cfQ α hα L₀ : ℤ) +
          -((-1 : ℤ) ^ L₀) * ((cfQ α hα (L₀ + 1) : ℤ) - (cfQ α hα L₀ : ℤ)) * (cfP α hα L₀ : ℤ)
        = -((-1 : ℤ) ^ L₀) * ((cfQ α hα (L₀ + 1) : ℤ) * (cfP α hα L₀ : ℤ) -
            (cfQ α hα L₀ : ℤ) * (cfP α hα (L₀ + 1) : ℤ)) := by ring
      _ = -((-1 : ℤ) ^ L₀) * (-((-1 : ℤ) ^ L₀)) := by rw [hdet]
      _ = (-1 : ℤ) ^ L₀ * (-1 : ℤ) ^ L₀ := by ring
      _ = 1 := hsq
  · calc (-1 : ℤ) ^ L₀ * ((cfP α hα (L₀ + 1) : ℤ) - (cfP α hα L₀ : ℤ)) * (cfQ α hα (L₀ + 1) : ℤ) +
          -((-1 : ℤ) ^ L₀) * ((cfQ α hα (L₀ + 1) : ℤ) - (cfQ α hα L₀ : ℤ)) * (cfP α hα (L₀ + 1) : ℤ)
        = -((-1 : ℤ) ^ L₀) * ((cfQ α hα (L₀ + 1) : ℤ) * (cfP α hα L₀ : ℤ) -
            (cfQ α hα L₀ : ℤ) * (cfP α hα (L₀ + 1) : ℤ)) := by ring
      _ = -((-1 : ℤ) ^ L₀) * (-((-1 : ℤ) ^ L₀)) := by rw [hdet]
      _ = (-1 : ℤ) ^ L₀ * (-1 : ℤ) ^ L₀ := by ring
      _ = 1 := hsq

/-- **2-periodicity modulo `d`** and **existence/uniqueness of `(u, v) mod d`** solving
`u q_i + v p_i ≡ 1 [ZMOD d]` for all `i ≥ L₀`, under the source's exact hypothesis
`∀ i > L₀, d ∣ a_{i+1}` (i.e., `∀ i > L₀, d ∣ cfPartQuot α hα i`). -/
theorem ostrowski_caseB_uv_exists_unique (hα : Irrational α) {d L₀ : ℕ}
    (hdiv : ∀ i > L₀, d ∣ cfPartQuot α hα i) :
    (∀ i ≥ L₀,
      caseBU α hα L₀ * (cfQ α hα i : ℤ) + caseBV α hα L₀ * (cfP α hα i : ℤ) ≡ 1 [ZMOD (d : ℤ)]) ∧
    (∀ u' v' : ℤ,
      u' * (cfQ α hα L₀ : ℤ) + v' * (cfP α hα L₀ : ℤ) ≡ 1 [ZMOD (d : ℤ)] →
      u' * (cfQ α hα (L₀ + 1) : ℤ) + v' * (cfP α hα (L₀ + 1) : ℤ) ≡ 1 [ZMOD (d : ℤ)] →
      u' ≡ caseBU α hα L₀ [ZMOD (d : ℤ)] ∧ v' ≡ caseBV α hα L₀ [ZMOD (d : ℤ)]) := by
  have hbase := caseB_uv_exact_base hα L₀
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
    clear hi
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      match m with
      | 0 =>
        simp only [add_zero, hbase.1]; rfl
      | 1 =>
        simp only [hbase.2]; rfl
      | k + 2 =>
        have hidx : L₀ + (k + 2) = (L₀ + k) + 2 := by omega
        have hq : (cfQ α hα (L₀ + (k + 2)) : ℤ) =
            (cfPartQuot α hα (L₀ + k + 1) : ℤ) * (cfQ α hα (L₀ + k + 1) : ℤ) + (cfQ α hα (L₀ + k) : ℤ) := by
          rw [hidx, cfQ_succ_succ]; push_cast; ring
        have hp : (cfP α hα (L₀ + (k + 2)) : ℤ) =
            (cfPartQuot α hα (L₀ + k + 1) : ℤ) * (cfP α hα (L₀ + k + 1) : ℤ) + (cfP α hα (L₀ + k) : ℤ) := by
          rw [hidx, cfP_succ_succ]; push_cast; ring
        have hd : (d : ℤ) ∣ (cfPartQuot α hα (L₀ + k + 1) : ℤ) := by
          exact_mod_cast hdiv (L₀ + k + 1) (by omega)
        have ha0 : (cfPartQuot α hα (L₀ + k + 1) : ℤ) ≡ 0 [ZMOD (d : ℤ)] :=
          Int.modEq_zero_iff_dvd.mpr hd
        have hq_mod : (cfQ α hα (L₀ + (k + 2)) : ℤ) ≡ (cfQ α hα (L₀ + k) : ℤ) [ZMOD (d : ℤ)] := by
          rw [hq]
          simpa using (ha0.mul_right (cfQ α hα (L₀ + k + 1) : ℤ)).add_right (cfQ α hα (L₀ + k) : ℤ)
        have hp_mod : (cfP α hα (L₀ + (k + 2)) : ℤ) ≡ (cfP α hα (L₀ + k) : ℤ) [ZMOD (d : ℤ)] := by
          rw [hp]
          simpa using (ha0.mul_right (cfP α hα (L₀ + k + 1) : ℤ)).add_right (cfP α hα (L₀ + k) : ℤ)
        exact ((hq_mod.mul_left _).add (hp_mod.mul_left _)).trans (ih k (by omega))
  · intro u' v' h0 h1
    have hdet := cf_determinant_int hα L₀
    have hsq : (-1 : ℤ) ^ L₀ * (-1 : ℤ) ^ L₀ = 1 := by
      rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hpow : (-1 : ℤ) ^ (L₀ + 1) = -((-1 : ℤ) ^ L₀) := by rw [pow_succ]; ring
    have hdu : (u' - caseBU α hα L₀) * (cfQ α hα L₀ : ℤ) + (v' - caseBV α hα L₀) * (cfP α hα L₀ : ℤ) ≡
        0 [ZMOD (d : ℤ)] := by
      have hsub := h0.sub (show caseBU α hα L₀ * (cfQ α hα L₀ : ℤ) + caseBV α hα L₀ * (cfP α hα L₀ : ℤ) ≡ 1 [ZMOD (d : ℤ)] by rw [hbase.1])
      simpa [sub_mul, add_sub_add_comm] using hsub
    have hdu1 : (u' - caseBU α hα L₀) * (cfQ α hα (L₀ + 1) : ℤ) + (v' - caseBV α hα L₀) * (cfP α hα (L₀ + 1) : ℤ) ≡
        0 [ZMOD (d : ℤ)] := by
      have hsub := h1.sub (show caseBU α hα L₀ * (cfQ α hα (L₀ + 1) : ℤ) + caseBV α hα L₀ * (cfP α hα (L₀ + 1) : ℤ) ≡ 1 [ZMOD (d : ℤ)] by rw [hbase.2])
      simpa [sub_mul, add_sub_add_comm] using hsub
    constructor
    · have hcomb := (hdu.mul_right (cfP α hα (L₀ + 1) : ℤ)).sub (hdu1.mul_right (cfP α hα L₀ : ℤ))
      have hsimp : ((u' - caseBU α hα L₀) * (cfQ α hα L₀ : ℤ) + (v' - caseBV α hα L₀) * (cfP α hα L₀ : ℤ)) * (cfP α hα (L₀ + 1) : ℤ) -
          ((u' - caseBU α hα L₀) * (cfQ α hα (L₀ + 1) : ℤ) + (v' - caseBV α hα L₀) * (cfP α hα (L₀ + 1) : ℤ)) * (cfP α hα L₀ : ℤ) =
          (u' - caseBU α hα L₀) * (-((-1 : ℤ) ^ (L₀ + 1))) := by
        rw [← hdet]; ring
      rw [hsimp, hpow, neg_neg, zero_mul, zero_mul, sub_zero] at hcomb
      have hmul := hcomb.mul_right ((-1 : ℤ) ^ L₀)
      rw [mul_assoc, hsq, mul_one, zero_mul] at hmul
      have hdvd : (d : ℤ) ∣ u' - caseBU α hα L₀ := Int.modEq_zero_iff_dvd.mp hmul
      exact Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr hdvd)
    · have hcomb := (hdu1.mul_right (cfQ α hα L₀ : ℤ)).sub (hdu.mul_right (cfQ α hα (L₀ + 1) : ℤ))
      have hsimp : ((u' - caseBU α hα L₀) * (cfQ α hα (L₀ + 1) : ℤ) + (v' - caseBV α hα L₀) * (cfP α hα (L₀ + 1) : ℤ)) * (cfQ α hα L₀ : ℤ) -
          ((u' - caseBU α hα L₀) * (cfQ α hα L₀ : ℤ) + (v' - caseBV α hα L₀) * (cfP α hα L₀ : ℤ)) * (cfQ α hα (L₀ + 1) : ℤ) =
          (v' - caseBV α hα L₀) * (-((-1 : ℤ) ^ (L₀ + 1))) := by
        rw [← hdet]; ring
      rw [hsimp, hpow, neg_neg, zero_mul, zero_mul, sub_zero] at hcomb
      have hmul := hcomb.mul_right ((-1 : ℤ) ^ L₀)
      rw [mul_assoc, hsq, mul_one, zero_mul] at hmul
      have hdvd : (d : ℤ) ∣ v' - caseBV α hα L₀ := Int.modEq_zero_iff_dvd.mp hmul
      exact Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr hdvd)

/-- **Target 2 (Line I Part I Case B Exact Congruence)**:
For any irrational `α ∈ (0, 1)`, any `d, L₀ : ℕ` with `∀ i > L₀, d ∣ a_{i+1}`, and every `n : ℕ`,
taking `u = caseBU α hα L₀` and `v = caseBV α hα L₀` (which satisfy `u q_i + v p_i ≡ 1 [ZMOD d]`
for all `i ≥ L₀`),
  `s_α(n) ≡ u * n + v * ⌊(n + 1) * α⌋ + ∑_{i < L₀} ε_i^{(α)}(n) * (1 - u * q_i - v * p_i) [ZMOD d]`. -/
theorem ostrowski_caseB_congruence (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    {d L₀ : ℕ} (hdiv : ∀ i > L₀, d ∣ cfPartQuot α hα i) (n : ℕ) :
    let u := caseBU α hα L₀
    let v := caseBV α hα L₀
    (ostrowskiSum α hα n : ℤ) ≡
      u * (n : ℤ) + v * ⌊((n + 1 : ℕ) : ℝ) * α⌋ +
        ∑ i ∈ range L₀, (ostrowskiDigit α hα n i : ℤ) *
          (1 - u * (cfQ α hα i : ℤ) - v * (cfP α hα i : ℤ)) [ZMOD (d : ℤ)] := by
  intro u v
  obtain ⟨_, N₀, hN₀_zero, hN₀_sum⟩ := ostrowskiDigit_spec hα n
  set N := max L₀ N₀
  have hN_zero : ∀ i ≥ N, ostrowskiDigit α hα n i = 0 :=
    fun i hi => hN₀_zero i (le_trans (le_max_right L₀ N₀) hi)
  have hsum_s : (ostrowskiSum α hα n : ℤ) = ∑ i ∈ range N, (ostrowskiDigit α hα n i : ℤ) := by
    rw [ostrowskiSum_eq_sum_range hα hN_zero]; push_cast; rfl
  have hsum_q : (n : ℤ) = ∑ i ∈ range N, (ostrowskiDigit α hα n i : ℤ) * (cfQ α hα i : ℤ) := by
    have hqN : ∑ i ∈ range N, ostrowskiDigit α hα n i * cfQ α hα i = n := by
      calc ∑ i ∈ range N, ostrowskiDigit α hα n i * cfQ α hα i
          = (∑ i ∈ range N₀, ostrowskiDigit α hα n i * cfQ α hα i) +
            (∑ i ∈ Ico N₀ N, ostrowskiDigit α hα n i * cfQ α hα i) :=
              (Finset.sum_range_add_sum_Ico _ (le_max_right L₀ N₀)).symm
        _ = n + 0 := by
              rw [hN₀_sum, Finset.sum_eq_zero fun i hi => by rw [hN₀_zero i (mem_Ico.mp hi).1, zero_mul]]
        _ = n := add_zero n
    exact_mod_cast hqN.symm
  have hsum_p : ⌊((n + 1 : ℕ) : ℝ) * α⌋ =
      ∑ i ∈ range N, (ostrowskiDigit α hα n i : ℤ) * (cfP α hα i : ℤ) := by
    rw [← ostrowskiDigit_floor_identity hα h0 h1 n N hN_zero]
    push_cast; rfl
  have huv := (ostrowski_caseB_uv_exists_unique hα hdiv).1
  have hrhs_eq : u * (n : ℤ) + v * ⌊((n + 1 : ℕ) : ℝ) * α⌋ +
      ∑ i ∈ range L₀, (ostrowskiDigit α hα n i : ℤ) * (1 - u * (cfQ α hα i : ℤ) - v * (cfP α hα i : ℤ)) =
      (∑ i ∈ range L₀, (ostrowskiDigit α hα n i : ℤ)) +
      ∑ i ∈ Ico L₀ N, (ostrowskiDigit α hα n i : ℤ) * (u * (cfQ α hα i : ℤ) + v * (cfP α hα i : ℤ)) := by
    rw [hsum_q, hsum_p, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_left L₀ N₀)]
    have hlow : (∑ i ∈ range L₀, (u * ((ostrowskiDigit α hα n i : ℤ) * (cfQ α hα i : ℤ)) +
          v * ((ostrowskiDigit α hα n i : ℤ) * (cfP α hα i : ℤ)))) +
        ∑ i ∈ range L₀, (ostrowskiDigit α hα n i : ℤ) * (1 - u * (cfQ α hα i : ℤ) - v * (cfP α hα i : ℤ)) =
        ∑ i ∈ range L₀, (ostrowskiDigit α hα n i : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hhi : ∑ i ∈ Ico L₀ N, (u * ((ostrowskiDigit α hα n i : ℤ) * (cfQ α hα i : ℤ)) +
          v * ((ostrowskiDigit α hα n i : ℤ) * (cfP α hα i : ℤ))) =
        ∑ i ∈ Ico L₀ N, (ostrowskiDigit α hα n i : ℤ) * (u * (cfQ α hα i : ℤ) + v * (cfP α hα i : ℤ)) := by
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  rw [hsum_s, hrhs_eq, ← Finset.sum_range_add_sum_Ico _ (le_max_left L₀ N₀)]
  refine Int.ModEq.add_left _ ?_
  have hdiff : (∑ i ∈ Ico L₀ N, (ostrowskiDigit α hα n i : ℤ)) -
      (∑ i ∈ Ico L₀ N, (ostrowskiDigit α hα n i : ℤ) * (u * (cfQ α hα i : ℤ) + v * (cfP α hα i : ℤ))) ≡
      0 [ZMOD (d : ℤ)] := by
    rw [← Finset.sum_sub_distrib, Int.modEq_zero_iff_dvd]
    refine Finset.dvd_sum fun i hi => ?_
    have h1i : (1 : ℤ) - (u * (cfQ α hα i : ℤ) + v * (cfP α hα i : ℤ)) ≡ 0 [ZMOD (d : ℤ)] := by
      have := (huv i (mem_Ico.mp hi).1).symm
      exact Int.modEq_zero_iff_dvd.mpr (Int.modEq_iff_dvd.mp this.symm)
    have hdvd : (d : ℤ) ∣ (1 - (u * (cfQ α hα i : ℤ) + v * (cfP α hα i : ℤ))) :=
      Int.modEq_zero_iff_dvd.mp h1i
    have hfac : (ostrowskiDigit α hα n i : ℤ) -
        (ostrowskiDigit α hα n i : ℤ) * (u * (cfQ α hα i : ℤ) + v * (cfP α hα i : ℤ)) =
        (ostrowskiDigit α hα n i : ℤ) * (1 - (u * (cfQ α hα i : ℤ) + v * (cfP α hα i : ℤ))) := by ring
    rw [hfac]
    exact dvd_mul_of_dvd_right hdvd _
  exact Int.modEq_iff_dvd.mpr (by
    have h := Int.modEq_zero_iff_dvd.mp hdiff
    simpa [neg_sub] using dvd_neg.mpr h)

/-- **Purely periodic specialization (`L₀ = 0`, e.g. silver ratio `a = 2, d = 2`)**:
When `L₀ = 0`, `d ≥ 2`, and `d ∣ a_{i+1}` for all `i : ℕ` (including `d ∣ a_1`),
we have `u = 1`, `v ≡ 1 [ZMOD d]`, `¬ ((d : ℤ) ∣ v)`, and
  `s_α(n) ≡ n + ⌊(n + 1) * α⌋ [ZMOD d]` for every `n : ℕ`. -/
theorem ostrowski_caseB_L0_zero (hα : Irrational α) (h0 : 0 < α) (h1 : α < 1)
    {d : ℕ} (hd2 : 2 ≤ d) (hdiv : ∀ i : ℕ, d ∣ cfPartQuot α hα i) :
    caseBU α hα 0 = 1 ∧
    caseBV α hα 0 ≡ 1 [ZMOD (d : ℤ)] ∧
    ¬ ((d : ℤ) ∣ caseBV α hα 0) ∧
    ∀ n : ℕ, (ostrowskiSum α hα n : ℤ) ≡ (n : ℤ) + ⌊((n + 1 : ℕ) : ℝ) * α⌋ [ZMOD (d : ℤ)] := by
  have hu : caseBU α hα 0 = 1 := by simp [caseBU, cfP_zero, cfP_one]
  have hv_eq : caseBV α hα 0 = 1 - (cfPartQuot α hα 0 : ℤ) := by
    simp [caseBV, cfQ_zero, cfQ_one]
  have ha1_mod : (cfPartQuot α hα 0 : ℤ) ≡ 0 [ZMOD (d : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hdiv 0)
  have hv_mod : caseBV α hα 0 ≡ 1 [ZMOD (d : ℤ)] := by
    rw [hv_eq]
    simpa using (Int.ModEq.refl (1 : ℤ)).sub ha1_mod
  have hndvd : ¬ ((d : ℤ) ∣ caseBV α hα 0) := by
    intro hdv
    have h0' : caseBV α hα 0 ≡ 0 [ZMOD (d : ℤ)] := Int.modEq_zero_iff_dvd.mpr hdv
    have h10 : (1 : ℤ) ≡ 0 [ZMOD (d : ℤ)] := hv_mod.symm.trans h0'
    have hd1 : (d : ℤ) ∣ 1 := by simpa using Int.modEq_zero_iff_dvd.mp h10
    have hle : (d : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hd1
    omega
  refine ⟨hu, hv_mod, hndvd, fun n => ?_⟩
  have hcong := ostrowski_caseB_congruence hα h0 h1 (d := d) (L₀ := 0) (fun i _ => hdiv i) n
  simp only [range_zero, sum_empty, add_zero, hu, one_mul] at hcong
  exact hcong.trans ((hv_mod.mul_right _).add_left (n : ℤ) |>.trans (by simp))

end CaseBCongruence

/-! ## 4. Bridge to `DigitSums.D14Ostrowski` (Metallic Ratios `a ≥ 2`, e.g. Silver Ratio `a = 2, d = 2`) -/

section D14Bridge

/-- For any metallic ratio parameter `a ≥ 2`, `α_a := (beta a)⁻¹ ∈ (0, 1)` is irrational with
constant partial quotients `a_{i+1} = a` and denominators `cfQ α_a i = ostQ a i`. -/
lemma metallic_inv_bounds {a : ℕ} (ha : 2 ≤ a) :
    0 < (beta a)⁻¹ ∧ (beta a)⁻¹ < 1 := by
  have hb1 : 1 < beta a := beta_gt_one (by omega)
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hb1⟩

lemma metallic_inv_irrational {a : ℕ} (ha : 2 ≤ a) : Irrational (beta a)⁻¹ := by
  intro ⟨q, hq⟩
  have hb_ne : beta a ≠ 0 := beta_ne_zero (by omega)
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, Rat.cast_zero] at hq
    exact (inv_ne_zero hb_ne) hq.symm
  have hsq := beta_sq (a := a)
  have hb_eq : beta a = ((q⁻¹ : ℚ) : ℝ) := by
    rw [Rat.cast_inv, hq, inv_inv]
  rw [hb_eq] at hsq
  have hrat : (q⁻¹) ^ 2 = (a : ℚ) * q⁻¹ + 1 := by exact_mod_cast hsq
  have hmul : 1 = (a : ℚ) * q + q ^ 2 := by
    field_simp [hq_ne] at hrat; linarith
  have hden_pos : (0 : ℤ) < (q.den : ℤ) := by exact_mod_cast q.den_pos
  have hnum_eq : (q.den : ℤ) ^ 2 = (a : ℤ) * q.num * (q.den : ℤ) + q.num ^ 2 := by
    have hq_num_den : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    rw [hq_num_den] at hmul
    have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    field_simp [hden_ne] at hmul
    have hmul' : ((q.den : ℤ) : ℚ) ^ 2 = ((a : ℤ) : ℚ) * (q.num : ℚ) * ((q.den : ℤ) : ℚ) + (q.num : ℚ) ^ 2 := by
      push_cast; linarith
    exact_mod_cast hmul'
  have hdvd_num2 : (q.den : ℤ) ∣ q.num ^ 2 := by
    refine ⟨(q.den : ℤ) - (a : ℤ) * q.num, ?_⟩; linarith
  have hcop : IsCoprime (q.den : ℤ) q.num := by
    have h := q.reduced
    exact (Int.isCoprime_iff_nat_coprime.mpr h.symm)
  have hdvd1 : (q.den : ℤ) ∣ 1 := by
    simpa using (hcop.pow_right (n := 2)).dvd_of_dvd_mul_right (by simpa [mul_one] using hdvd_num2)
  have hden1 : q.den = 1 := by
    have hle : (q.den : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd1
    omega
  rw [hden1] at hnum_eq
  simp only [Nat.cast_one, one_pow, mul_one] at hnum_eq
  have hfac : q.num * (q.num + (a : ℤ)) = 1 := by linarith
  have hnum_dvd : q.num ∣ 1 := ⟨q.num + (a : ℤ), hfac.symm⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hnum_dvd) with h1 | hm1
  · rw [h1] at hfac; omega
  · rw [hm1] at hfac; omega

/-- Every `IntFractPair.stream (beta a)⁻¹ (n + 1)` equals `⟨a, (beta a)⁻¹⟩` for `a ≥ 2`. -/
lemma metallic_stream_succ {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    GenContFract.IntFractPair.stream (beta a)⁻¹ (n + 1) = some ⟨(a : ℤ), (beta a)⁻¹⟩ := by
  have hb_inv := metallic_inv_bounds ha
  have hstep : GenContFract.IntFractPair.of (beta a) = ⟨(a : ℤ), (beta a)⁻¹⟩ := by
    unfold GenContFract.IntFractPair.of
    have hba := beta_sub_a (by omega : 1 ≤ a)
    have hfl : ⌊beta a⌋ = (a : ℤ) := by
      rw [Int.floor_eq_iff]
      simp only [Int.cast_natCast]
      constructor <;> linarith
    have hfr : Int.fract (beta a) = (beta a)⁻¹ := by
      rw [Int.fract, hfl, Int.cast_natCast]
      exact hba
    simp [hfl, hfr]
  induction n with
  | zero =>
    have h0 : GenContFract.IntFractPair.stream (beta a)⁻¹ 0 = some ⟨0, (beta a)⁻¹⟩ := by
      rw [GenContFract.IntFractPair.stream_zero]
      unfold GenContFract.IntFractPair.of
      have hfl0 : ⌊(beta a)⁻¹⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hb_inv.1.le, hb_inv.2⟩
      have hfr0 : Int.fract (beta a)⁻¹ = (beta a)⁻¹ := by
        rw [Int.fract, hfl0, Int.cast_zero, sub_zero]
      simp [hfl0, hfr0]
    rw [GenContFract.IntFractPair.stream_succ_of_some h0 hb_inv.1.ne', inv_inv, hstep]
  | succ k ih =>
    rw [GenContFract.IntFractPair.stream_succ_of_some ih hb_inv.1.ne', inv_inv, hstep]

lemma metallic_cfPartQuot {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    cfPartQuot (beta a)⁻¹ (metallic_inv_irrational ha) n = a := by
  have hst := stream_eq_some_cfPair (metallic_inv_irrational ha) (n + 1)
  rw [metallic_stream_succ ha n] at hst
  have hpair := Option.some.inj hst
  unfold cfPartQuot
  rw [← hpair]
  simp

lemma metallic_cfQ_eq_ostQ {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    cfQ (beta a)⁻¹ (metallic_inv_irrational ha) n = ostQ a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 =>
      rw [cfQ_one]
      unfold ostQ
      simp [show a ≠ 1 by omega, metallic_cfPartQuot ha 0]
    | k + 2 =>
      rw [cfQ_succ_succ, ostQ_succ_succ, metallic_cfPartQuot ha (k + 1),
          ih (k + 1) (by omega), ih k (by omega)]

/-- **Direct bridge to `DigitSums.D14Ostrowski`**:
For every `a ≥ 2` and every divisor `d ∣ a` with `d ≥ 2` (in particular the silver ratio `a = 2, d = 2`),
the `D14Ostrowski` digit sum `ostSum a n` satisfies the exact Line I Case B congruence
  `ostSum a n ≡ n + ⌊(n + 1) / β_a⌋ [ZMOD d]` for every `n : ℕ`. -/
theorem d14_metallic_ostrowski_congruence {a d : ℕ} (ha : 2 ≤ a) (hd2 : 2 ≤ d) (hda : d ∣ a) (n : ℕ) :
    (ostSum a n : ℤ) ≡ (n : ℤ) + ⌊((n + 1 : ℕ) : ℝ) * (beta a)⁻¹⌋ [ZMOD (d : ℤ)] := by
  have ha1 : 1 ≤ a := by omega
  have hirr := metallic_inv_irrational ha
  have hb := metallic_inv_bounds ha
  have hdiv : ∀ i : ℕ, d ∣ cfPartQuot (beta a)⁻¹ hirr i := fun i => by
    rw [metallic_cfPartQuot ha i]; exact hda
  have hcong := (ostrowski_caseB_L0_zero hirr hb.1 hb.2 hd2 hdiv).2.2.2 n
  obtain ⟨hadm_gen, N, hN_zero, hN_sum⟩ := ostrowskiDigit_spec hirr n
  have hadm_d14 : IsOstrowskiAdmissible a (ostrowskiDigit (beta a)⁻¹ hirr n) := by
    refine ⟨⟨N, hN_zero⟩, ?_⟩
    simp only [show a ≠ 1 by omega, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · simpa [metallic_cfPartQuot ha 0] using hadm_gen.2.1
    · intro i; simpa [metallic_cfPartQuot ha i] using hadm_gen.2.2.1 i
    · intro i hi; exact hadm_gen.2.2.2 i (by simpa [metallic_cfPartQuot ha (i + 1)] using hi)
  have hsum_d14 : ∑ i ∈ range N, ostrowskiDigit (beta a)⁻¹ hirr n i * ostQ a i = n := by
    calc ∑ i ∈ range N, ostrowskiDigit (beta a)⁻¹ hirr n i * ostQ a i
        = ∑ i ∈ range N, ostrowskiDigit (beta a)⁻¹ hirr n i * cfQ (beta a)⁻¹ hirr i :=
            Finset.sum_congr rfl fun i _ => by rw [metallic_cfQ_eq_ostQ ha i]
      _ = n := hN_sum
  have hdig_eq : ostDigit a n = ostrowskiDigit (beta a)⁻¹ hirr n :=
    ostDigit_eq_of_admissible ha1 hadm_d14 hN_zero hsum_d14
  have hsum_eq : ostSum a n = ostrowskiSum (beta a)⁻¹ hirr n := by
    rw [ostSum_eq_sum_range ha1 (N := N) (fun i hi => by rw [hdig_eq]; exact hN_zero i hi),
        ostrowskiSum_eq_sum_range hirr hN_zero, hdig_eq]
  rwa [hsum_eq]

end D14Bridge

#print axioms cf_determinant_int
#print axioms ostrowski_alt_theta_bounds
#print axioms ostrowski_floor_identity
#print axioms ostrowskiDigit_floor_identity
#print axioms ostrowski_caseB_uv_exists_unique
#print axioms ostrowski_caseB_congruence
#print axioms ostrowski_caseB_L0_zero
#print axioms d14_metallic_ostrowski_congruence

end DigitSums.LineIOstrowskiCongruence
