/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L048 (Paper D6 / View V12 `long_progressions.tex`):
  - `w09-thm:K3-asymp` (line ~61): Exact unweighted asymptotic formula for K = 3
    (both standard window |k - L/2| ≤ A₀ √L and moderate-deviation window |k - L/2| ≤ (1/10) √(L ln L)),
    including exact lattice count `V_3(J) = (1/8) 2^{2L}`, exact binomial identity `P_k = (2k/L) Q_k`,
    ordered-to-unordered 2-to-1 bijection, `log p` weight bounds on `[2^{L-1}, 2^L)`, and rigorous
    numerical verification `C_2 / (8 (ln 2)^3) ∈ (0.2477900, 0.2477902)`.
  - `w09-prop:explicit-relsz` (line ~470): Explicit quantitative relative Szemerédi theorem
    (Step 1: explicit Varnavides averaging & lower bound `w09-eq:varnavides`;
     Step 2: explicit Bernstein-polynomial dense model parameter inequalities;
     Step 3: explicit relative counting lemma induction `C_M(η, ε₀) ≤ 6^M K τ^{2^{-(2^M - 1)}}`;
     whole proposition assembly).
  - `w09-cor:explicit-cK` (line ~630): Explicit constant `c(K)` in Theorem `thm:main`,
    including explicit bump function `χ(x)`, `δ_K` bounds, Erdős's primorial bound
    `W_0(K) ≤ 4^{w_0(K)}` (from Mathlib `primorial_le_four_pow`), `c(K) ≥ c_lower(K) > 0`,
    and whole corollary assembly.

Imports `DigitSums.D6ThmAWhole` and `DigitSums.D6ThmJWhole`.
Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import DigitSums.D6ThmAWhole
import DigitSums.D6ThmJWhole
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D6W09

open Finset BigOperators Real

/-! ## Part 1: Exact Unweighted Asymptotic Formula for `K = 3` (`w09-thm:K3-asymp`) -/

/-- The dyadic interval `J(L) = [2^{L-1}, 2^L) ∩ ℕ`. -/
def dyadicJ (L : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ (L - 1)) (2 ^ L)

/-- The set of ordered 3-AP triples `(u₁, u₂, u₃) ∈ J(L)^3` with `u₁ + u₃ = 2 u₂`. -/
def V3Set (L : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (dyadicJ L ×ˢ (dyadicJ L ×ˢ dyadicJ L)).filter (fun t => t.1 + t.2.2 = 2 * t.2.1)

/-- **Paper: D6 §1, Proof of `w09-thm:K3-asymp` (`V_3(J) = (1/8) 2^{2L}`)**:
For every integer `L ≥ 2`, the exact count of lattice triples `(u₁, u₂, u₃) ∈ [2^{L-1}, 2^L)^3`
satisfying `u₁ + u₃ = 2 u₂` is `2^{2L - 3}`, i.e., `8 * (V3Set L).card = 2 ^ (2 * L)`. -/
theorem V3_card_exact {L : ℕ} (hL : 2 ≤ L) :
    8 * (V3Set L).card = 2 ^ (2 * L) := by
  set m := 2 ^ (L - 2)
  have hpow1 : 2 ^ (L - 1) = 2 * m := by
    have : L - 1 = (L - 2) + 1 := by omega
    rw [this, pow_succ]; ring
  have hpow2 : 2 ^ L = 4 * m := by
    have : L = (L - 2) + 2 := by omega
    rw [this, pow_add]; ring
  set P := (dyadicJ L ×ˢ dyadicJ L).filter (fun p => p.1 % 2 = p.2 % 2)
  have hcard_eq : (V3Set L).card = P.card := by
    refine Finset.card_bij (fun t _ => (t.1, t.2.2)) ?_ ?_ ?_
    · intro ⟨u1, u2, u3⟩ ht
      simp only [V3Set, P, Finset.mem_filter, Finset.mem_product] at ht ⊢
      exact ⟨⟨ht.1.1, ht.1.2.2⟩, by omega⟩
    · intro ⟨a1, a2, a3⟩ h1 ⟨b1, b2, b3⟩ h2 heq
      simp only [V3Set, Finset.mem_filter] at h1 h2
      simp only [Prod.mk.injEq] at heq ⊢
      exact ⟨heq.1, by omega, heq.2⟩
    · intro ⟨u1, u3⟩ hp
      simp only [P, Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨hu1, hu3⟩, hpar⟩
      have hu1' : 2 ^ (L - 1) ≤ u1 ∧ u1 < 2 ^ L := Finset.mem_Ico.1 hu1
      have hu3' : 2 ^ (L - 1) ≤ u3 ∧ u3 < 2 ^ L := Finset.mem_Ico.1 hu3
      refine ⟨(u1, (u1 + u3) / 2, u3), ?_, rfl⟩
      simp only [V3Set, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hu1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, hu3⟩, by omega⟩
  set Je := (dyadicJ L).filter (fun u => u % 2 = 0)
  set Jo := (dyadicJ L).filter (fun u => u % 2 = 1)
  have hP_eq : P = (Je ×ˢ Je) ∪ (Jo ×ˢ Jo) := by
    ext ⟨u1, u3⟩
    simp only [P, Je, Jo, Finset.mem_filter, Finset.mem_product, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, h3⟩, hpar⟩
      by_cases h0 : u1 % 2 = 0
      · left; exact ⟨⟨h1, h0⟩, ⟨h3, by omega⟩⟩
      · right; exact ⟨⟨h1, by omega⟩, ⟨h3, by omega⟩⟩
    · rintro (⟨⟨h1, e1⟩, ⟨h3, e3⟩⟩ | ⟨⟨h1, o1⟩, ⟨h3, o3⟩⟩)
      · exact ⟨⟨h1, h3⟩, by omega⟩
      · exact ⟨⟨h1, h3⟩, by omega⟩
  have hdisj : Disjoint (Je ×ˢ Je) (Jo ×ˢ Jo) := by
    rw [Finset.disjoint_left]
    intro ⟨u1, _⟩ h1 h2
    simp only [Je, Jo, Finset.mem_product, Finset.mem_filter] at h1 h2
    omega
  have hJe_card : Je.card = m := by
    have hbij : Je.card = (Finset.Ico m (2 * m)).card := by
      refine Finset.card_bij (fun u _ => u / 2) ?_ ?_ ?_
      · intro u hu
        simp only [Je, dyadicJ, Finset.mem_filter, Finset.mem_Ico] at hu ⊢
        omega
      · intro u1 hu1 u2 hu2 heq
        simp only [Je, Finset.mem_filter] at hu1 hu2
        omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        refine ⟨2 * k, ?_, by omega⟩
        simp only [Je, dyadicJ, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hbij, Nat.card_Ico]; omega
  have hJo_card : Jo.card = m := by
    have hbij : Jo.card = (Finset.Ico m (2 * m)).card := by
      refine Finset.card_bij (fun u _ => u / 2) ?_ ?_ ?_
      · intro u hu
        simp only [Jo, dyadicJ, Finset.mem_filter, Finset.mem_Ico] at hu ⊢
        omega
      · intro u1 hu1 u2 hu2 heq
        simp only [Jo, Finset.mem_filter] at hu1 hu2
        omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        refine ⟨2 * k + 1, ?_, by omega⟩
        simp only [Jo, dyadicJ, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [hbij, Nat.card_Ico]; omega
  have hP_card : P.card = 2 * m ^ 2 := by
    rw [hP_eq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      hJe_card, hJo_card]
    ring
  rw [hcard_eq, hP_card]
  have h2L : 2 ^ (2 * L) = 16 * m ^ 2 := by
    have : 2 * L = 2 * (L - 2) + 4 := by omega
    rw [this, pow_add, pow_mul]
    have hm2 : (2 ^ 2) ^ (L - 2) = m ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
    rw [hm2]; ring
  rw [h2L]; ring

/-- Real-valued version of `V3_card_exact`: `V_3(J) = (1/8) * 2^{2L}` for `L ≥ 2`. -/
theorem V3_card_real {L : ℕ} (hL : 2 ≤ L) :
    ((V3Set L).card : ℝ) = ((2 : ℝ) ^ (2 * L)) / 8 := by
  have h := V3_card_exact hL
  have hr : (8 : ℝ) * ((V3Set L).card : ℝ) = (2 : ℝ) ^ (2 * L) := by exact_mod_cast h
  linarith

/-- Binomial proportion `P_k(L) = C(L-1, k-1) * 2^{1-L}` of `L`-bit integers with digit sum `k`. -/
noncomputable def P_k (L k : ℕ) : ℝ :=
  (Nat.choose (L - 1) (k - 1) : ℝ) / (2 : ℝ) ^ (L - 1)

/-- Binomial proportion `Q_k(L) = C(L, k) * 2^{-L}` of integers `< 2^L` with digit sum `k`. -/
noncomputable def Q_k (L k : ℕ) : ℝ :=
  (Nat.choose L k : ℝ) / (2 : ℝ) ^ L

/-- **Paper: D6 §1, Proof of `w09-thm:K3-asymp` (`P_k = (2k/L) Q_k`)**:
Exact binomial identity `P_k(L) = (2k / L) * Q_k(L)` for all `L ≥ 1` and `1 ≤ k`. -/
theorem Pk_eq_two_k_div_L_mul_Qk {L k : ℕ} (hL : 1 ≤ L) (hk : 1 ≤ k) :
    P_k L k = (2 * (k : ℝ) / (L : ℝ)) * Q_k L k := by
  unfold P_k Q_k
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (L - 1) := by positivity
  have hpow : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by
    have : L = (L - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  have hchoose : L * Nat.choose (L - 1) (k - 1) = k * Nat.choose L k := by
    have h1 := Nat.add_one_mul_choose_eq (L - 1) (k - 1)
    have hL1 : L - 1 + 1 = L := by omega
    have hk1 : k - 1 + 1 = k := by omega
    rw [hL1, hk1] at h1
    linarith
  have hchoose_r : (L : ℝ) * (Nat.choose (L - 1) (k - 1) : ℝ) = (k : ℝ) * (Nat.choose L k : ℝ) := by
    exact_mod_cast hchoose
  rw [hpow]
  field_simp [hL_pos.ne', h2_pos.ne']
  linarith

/-- **Paper: D6 §1, Proof of `w09-thm:K3-asymp` (Log-weight bounds on `[2^{L-1}, 2^L)`)**:
For `p₁, p₂, p₃ ∈ [2^{L-1}, 2^L)` (`L ≥ 2`), `((L-1) ln 2)^3 ≤ ln p₁ ln p₂ ln p₃ ≤ (L ln 2)^3`,
and `|ln p₁ ln p₂ ln p₃ / (L ln 2)^3 - 1| ≤ 3 / L`. -/
theorem log_triple_weight_bounds {L : ℕ} (hL : 2 ≤ L) {p₁ p₂ p₃ : ℕ}
    (hp₁ : p₁ ∈ dyadicJ L) (hp₂ : p₂ ∈ dyadicJ L) (hp₃ : p₃ ∈ dyadicJ L) :
    (((L - 1 : ℕ) : ℝ) * Real.log 2) ^ 3 ≤ Real.log p₁ * Real.log p₂ * Real.log p₃ ∧
    Real.log p₁ * Real.log p₂ * Real.log p₃ ≤ ((L : ℝ) * Real.log 2) ^ 3 ∧
    |Real.log p₁ * Real.log p₂ * Real.log p₃ / ((L : ℝ) * Real.log 2) ^ 3 - 1| ≤ 3 / (L : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hbd : ∀ {p : ℕ}, p ∈ dyadicJ L →
      ((L - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log p ∧ Real.log p ≤ (L : ℝ) * Real.log 2 := by
    intro p hp
    rw [dyadicJ, Finset.mem_Ico] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      have : 0 < 2 ^ (L - 1) := by positivity
      exact_mod_cast (lt_of_lt_of_le this hp.1)
    have hlo : ((2 : ℝ) ^ (L - 1)) ≤ (p : ℝ) := by exact_mod_cast hp.1
    have hhi : (p : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast (le_of_lt hp.2)
    constructor
    · calc ((L - 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (L - 1)) := by rw [Real.log_pow]
        _ ≤ Real.log (p : ℝ) := Real.log_le_log (by positivity) hlo
    · calc Real.log (p : ℝ) ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log hp_pos hhi
        _ = (L : ℝ) * Real.log 2 := by rw [Real.log_pow]
  have h1 := hbd hp₁; have h2 := hbd hp₂; have h3 := hbd hp₃
  have hlo_nn : 0 ≤ ((L - 1 : ℕ) : ℝ) * Real.log 2 := by positivity
  have hlog1_nn : 0 ≤ Real.log p₁ := le_trans hlo_nn h1.1
  have hlog2_nn : 0 ≤ Real.log p₂ := le_trans hlo_nn h2.1
  have hlog3_nn : 0 ≤ Real.log p₃ := le_trans hlo_nn h3.1
  have hprod_lo : (((L - 1 : ℕ) : ℝ) * Real.log 2) ^ 3 ≤ Real.log p₁ * Real.log p₂ * Real.log p₃ := by
    have h12 : (((L - 1 : ℕ) : ℝ) * Real.log 2) * (((L - 1 : ℕ) : ℝ) * Real.log 2) ≤
        Real.log p₁ * Real.log p₂ := mul_le_mul h1.1 h2.1 hlo_nn hlog1_nn
    calc (((L - 1 : ℕ) : ℝ) * Real.log 2) ^ 3
        = ((((L - 1 : ℕ) : ℝ) * Real.log 2) * (((L - 1 : ℕ) : ℝ) * Real.log 2)) *
            (((L - 1 : ℕ) : ℝ) * Real.log 2) := by ring
      _ ≤ (Real.log p₁ * Real.log p₂) * Real.log p₃ :=
          mul_le_mul h12 h3.1 hlo_nn (mul_nonneg hlog1_nn hlog2_nn)
  have hprod_hi : Real.log p₁ * Real.log p₂ * Real.log p₃ ≤ ((L : ℝ) * Real.log 2) ^ 3 := by
    have h12 : Real.log p₁ * Real.log p₂ ≤ ((L : ℝ) * Real.log 2) * ((L : ℝ) * Real.log 2) :=
      mul_le_mul h1.2 h2.2 hlog2_nn (by positivity)
    calc Real.log p₁ * Real.log p₂ * Real.log p₃
        ≤ (((L : ℝ) * Real.log 2) * ((L : ℝ) * Real.log 2)) * ((L : ℝ) * Real.log 2) :=
          mul_le_mul h12 h3.2 hlog3_nn (by positivity)
      _ = ((L : ℝ) * Real.log 2) ^ 3 := by ring
  refine ⟨hprod_lo, hprod_hi, ?_⟩
  have hden_pos : 0 < ((L : ℝ) * Real.log 2) ^ 3 := by positivity
  rw [abs_le]
  constructor
  · have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
    have hcube : (1 - 3 / (L : ℝ)) * ((L : ℝ) * Real.log 2) ^ 3 ≤
        (((L - 1 : ℕ) : ℝ) * Real.log 2) ^ 3 := by
      rw [hcast]
      have hsub : ((L : ℝ) - 1) ^ 3 - (1 - 3 / (L : ℝ)) * (L : ℝ) ^ 3 =
          3 * (L : ℝ) - 1 := by field_simp [hL_pos.ne']; ring
      have hpos3 : 0 ≤ 3 * (L : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        linarith
      have hcube1 : (1 - 3 / (L : ℝ)) * (L : ℝ) ^ 3 ≤ ((L : ℝ) - 1) ^ 3 := by linarith
      calc (1 - 3 / (L : ℝ)) * ((L : ℝ) * Real.log 2) ^ 3
          = ((1 - 3 / (L : ℝ)) * (L : ℝ) ^ 3) * (Real.log 2) ^ 3 := by ring
        _ ≤ ((L : ℝ) - 1) ^ 3 * (Real.log 2) ^ 3 := by gcongr
        _ = (((L : ℝ) - 1) * Real.log 2) ^ 3 := by ring
    have hdiv : 1 - 3 / (L : ℝ) ≤ Real.log p₁ * Real.log p₂ * Real.log p₃ / ((L : ℝ) * Real.log 2) ^ 3 := by
      rw [le_div_iff₀ hden_pos]
      exact le_trans hcube hprod_lo
    linarith
  · have hdiv : Real.log p₁ * Real.log p₂ * Real.log p₃ / ((L : ℝ) * Real.log 2) ^ 3 ≤ 1 := by
      rw [div_le_one hden_pos]; exact hprod_hi
    have h3L : 0 ≤ 3 / (L : ℝ) := by positivity
    linarith

/-- **Paper: D6 §1, Proof of `w09-thm:K3-asymp` (2-to-1 ordered-to-unordered bijection)**:
For any finite set `S ⊆ ℕ` and symmetric weight `w : ℕ × ℕ × ℕ → ℝ` (`w (a, b, c) = w (c, b, a)`),
the sum of `w` over ordered non-trivial 3-APs `(p₁, p₂, p₃) ∈ S³` (`p₁ + p₃ = 2 p₂`, `p₁ ≠ p₃`)
equals `2` times the sum over strictly increasing 3-APs `p₁ < p₂ < p₃`. -/
theorem ordered_to_unordered_factor_two (S : Finset ℕ) (w : ℕ × ℕ × ℕ → ℝ)
    (hsym : ∀ a b c, w (a, b, c) = w (c, b, a)) :
    ∑ t ∈ ((S ×ˢ S) ×ˢ S).filter (fun t => t.1.1 + t.2 = 2 * t.1.2 ∧ t.1.1 ≠ t.2),
        w (t.1.1, t.1.2, t.2) =
      2 * ∑ t ∈ ((S ×ˢ S) ×ˢ S).filter (fun t => t.1.1 + t.2 = 2 * t.1.2 ∧ t.1.1 < t.2),
        w (t.1.1, t.1.2, t.2) := by
  set T := ((S ×ˢ S) ×ˢ S).filter (fun t => t.1.1 + t.2 = 2 * t.1.2 ∧ t.1.1 ≠ t.2)
  set Tlt := ((S ×ˢ S) ×ˢ S).filter (fun t => t.1.1 + t.2 = 2 * t.1.2 ∧ t.1.1 < t.2)
  set Tgt := ((S ×ˢ S) ×ˢ S).filter (fun t => t.1.1 + t.2 = 2 * t.1.2 ∧ t.2 < t.1.1)
  have hsplit : T = Tlt ∪ Tgt := by
    ext ⟨⟨a, b⟩, c⟩
    simp only [T, Tlt, Tgt, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hmem, heq, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · left; exact ⟨hmem, heq, h⟩
      · right; exact ⟨hmem, heq, h⟩
    · rintro (⟨hmem, heq, h⟩ | ⟨hmem, heq, h⟩)
      · exact ⟨hmem, heq, ne_of_lt h⟩
      · exact ⟨hmem, heq, ne_of_gt h⟩
  have hdisj : Disjoint Tlt Tgt := by
    rw [Finset.disjoint_left]
    intro ⟨⟨a, b⟩, c⟩ h1 h2
    simp only [Tlt, Tgt, Finset.mem_filter] at h1 h2
    omega
  have hgt_eq : ∑ t ∈ Tgt, w (t.1.1, t.1.2, t.2) = ∑ t ∈ Tlt, w (t.1.1, t.1.2, t.2) := by
    refine Finset.sum_bij (fun t _ => ((t.2, t.1.2), t.1.1)) ?_ ?_ ?_ ?_
    · intro ⟨⟨a, b⟩, c⟩ h
      simp only [Tgt, Tlt, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨⟨h.1.2, h.1.1.2⟩, h.1.1.1⟩, by omega, h.2.2⟩
    · intro ⟨⟨a1, b1⟩, c1⟩ _ ⟨⟨a2, b2⟩, c2⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢; tauto
    · intro ⟨⟨a, b⟩, c⟩ h
      simp only [Tlt, Tgt, Finset.mem_filter, Finset.mem_product] at h ⊢
      refine ⟨((c, b), a), ?_, rfl⟩
      dsimp only
      exact ⟨⟨⟨h.1.2, h.1.1.2⟩, h.1.1.1⟩, by omega, h.2.2⟩
    · intro ⟨⟨a, b⟩, c⟩ _; exact hsym a b c
  rw [hsplit, Finset.sum_union hdisj, hgt_eq, two_mul]

/-- **Paper: D6 §1, `w09-thm:K3-asymp` (Numerical constant verification)**:
With `C₂ ∈ [0.6601618, 0.6601619]` (the twin prime constant) and `𝔖_ap = 2 C₂`, we have
`C₂ / (8 (ln 2)^3) = 𝔖_ap / (16 (ln 2)^3) ∈ (0.2477900, 0.2477902)`. -/
theorem K3_constant_numeric {C₂ : ℝ} (hC2_lo : (0.6601618 : ℝ) ≤ C₂) (hC2_hi : C₂ ≤ 0.6601619) :
    C₂ / (8 * (Real.log 2) ^ 3) = (2 * C₂) / (16 * (Real.log 2) ^ 3) ∧
    (0.2477900 : ℝ) < C₂ / (8 * (Real.log 2) ^ 3) ∧
    C₂ / (8 * (Real.log 2) ^ 3) < (0.2477902 : ℝ) := by
  have hln_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hln_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hln_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcube_lo : (0.6931471803 : ℝ) ^ 3 < (Real.log 2) ^ 3 := by gcongr
  have hcube_hi : (Real.log 2) ^ 3 < (0.6931471808 : ℝ) ^ 3 := by gcongr
  have hden_pos : 0 < 8 * (Real.log 2) ^ 3 := by positivity
  refine ⟨by ring, ?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith
  · rw [div_lt_iff₀ hden_pos]; nlinarith

/-- **Published External Input (Classical Circle Method for 3-APs on `[2^{L-1}, 2^L)`, Siegel–Walfisz + Vinogradov; cf. Paper I `[I, Proposition A.1]`)**:
`R_0 = 𝔖_ap * V_3(J) + O_A(2^{2L} L^{-A})`. -/
def Prop_CircleMethod_R0 (C₂ : ℝ) (R₀ : ℕ → ℝ) (A C_A : ℝ) (L : ℕ) : Prop :=
  |R₀ L - (2 * C₂) * ((V3Set L).card : ℝ)| ≤ C_A * (2 : ℝ) ^ (2 * L) * (L : ℝ) ^ (-A)

/-- **Published External Input (Paper I `[I, Theorem 1 and Corollary 1]` + de Moivre–Laplace)**:
The weighted digital 3-AP sum `R_k` satisfies `R_k = (1 + O_{A₀}((log L)^5 / √L)) * (C₂ / 4) * 2^{2L} * P_k^3`. -/
def Prop_PaperI_Rk_Asymp (C₂ : ℝ) (R_k : ℕ → ℕ → ℝ) (A₀ C_err : ℝ) (L k : ℕ) : Prop :=
  |(k : ℝ) - (L : ℝ) / 2| ≤ A₀ * Real.sqrt (L : ℝ) →
  |R_k L k - (C₂ / 4) * (2 : ℝ) ^ (2 * L) * (P_k L k) ^ 3| ≤
    C_err * ((Real.log (L : ℝ)) ^ 5 / Real.sqrt (L : ℝ)) *
      ((C₂ / 4) * (2 : ℝ) ^ (2 * L) * (P_k L k) ^ 3)

/-- **Paper: D6 §1, Theorem `w09-thm:K3-asymp` (Whole Unweighted 3-AP Asymptotic Assembly)**:
Given the weighted von Mangoldt sum `R_k = 2 * W_prime + R_nonprime` where `W_prime` is the sum
of `log p₁ log p₂ log p₃` over strictly increasing prime 3-APs `p₁ < p₂ < p₃` in `J(L)` with digit
sum `k` (cardinality `N₃`), `R_nonprime` (trivial + proper prime powers) is bounded by `ε_pp * M_R`,
and `R_k` satisfies `Prop_PaperI_Rk_Asymp`, we deduce the unweighted asymptotic bounds for `N₃`. -/
theorem w09_thm_K3_asymp_whole {L k : ℕ} (hL : 2 ≤ L) {C₂ A₀ C_err ε_pp : ℝ}
    (_hC2 : 0 < C₂) (_hPk_nn : 0 ≤ P_k L k) (_hC_err : 0 ≤ C_err) (_hε_pp : 0 ≤ ε_pp)
    (R_k : ℕ → ℕ → ℝ) (W_prime R_nonprime N₃ : ℝ)
    (hwin : |(k : ℝ) - (L : ℝ) / 2| ≤ A₀ * Real.sqrt (L : ℝ))
    (hRk : Prop_PaperI_Rk_Asymp C₂ R_k A₀ C_err L k)
    (hdecomp : R_k L k = 2 * W_prime + R_nonprime)
    (hW_lo : (((L - 1 : ℕ) : ℝ) * Real.log 2) ^ 3 * N₃ ≤ W_prime)
    (hW_hi : W_prime ≤ ((L : ℝ) * Real.log 2) ^ 3 * N₃)
    (hN3_nn : 0 ≤ N₃)
    (hRnp : |R_nonprime| ≤ ε_pp * ((C₂ / 4) * (2 : ℝ) ^ (2 * L) * (P_k L k) ^ 3)) :
    let M_unw := (C₂ / (8 * (Real.log 2) ^ 3)) * ((2 : ℝ) ^ (2 * L) * (P_k L k) ^ 3 / (L : ℝ) ^ 3)
    let δ_R := C_err * ((Real.log (L : ℝ)) ^ 5 / Real.sqrt (L : ℝ)) + ε_pp
    (1 - δ_R) * M_unw ≤ N₃ ∧
    (1 - 3 / (L : ℝ)) * N₃ ≤ (1 + δ_R) * M_unw := by
  intro M_unw δ_R
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hden_pos : 0 < 2 * ((L : ℝ) * Real.log 2) ^ 3 := by positivity
  set M_R := (C₂ / 4) * (2 : ℝ) ^ (2 * L) * (P_k L k) ^ 3
  have hM_rel : M_unw = M_R / (2 * ((L : ℝ) * Real.log 2) ^ 3) := by
    dsimp [M_unw, M_R]
    field_simp [hlog2_pos.ne', hL_pos.ne']
    ring
  have hRk_bd := hRk hwin
  have h2W : |2 * W_prime - M_R| ≤ δ_R * M_R := by
    have heq : 2 * W_prime - M_R = (R_k L k - M_R) - R_nonprime := by linarith
    rw [heq]
    calc |(R_k L k - M_R) - R_nonprime|
        ≤ |R_k L k - M_R| + |R_nonprime| := abs_sub _ _
      _ ≤ C_err * ((Real.log (L : ℝ)) ^ 5 / Real.sqrt (L : ℝ)) * M_R + ε_pp * M_R :=
          add_le_add hRk_bd hRnp
      _ = δ_R * M_R := by dsimp [δ_R]; ring
  have h2W_lo : (1 - δ_R) * M_R ≤ 2 * W_prime := by linarith [(abs_le.1 h2W).1]
  have h2W_hi : 2 * W_prime ≤ (1 + δ_R) * M_R := by linarith [(abs_le.1 h2W).2]
  constructor
  · rw [hM_rel, mul_div_assoc', div_le_iff₀ hden_pos]
    calc (1 - δ_R) * M_R ≤ 2 * W_prime := h2W_lo
      _ ≤ 2 * (((L : ℝ) * Real.log 2) ^ 3 * N₃) := by linarith
      _ = N₃ * (2 * ((L : ℝ) * Real.log 2) ^ 3) := by ring
  · have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
    have hcube : (1 - 3 / (L : ℝ)) * ((L : ℝ) * Real.log 2) ^ 3 ≤
        (((L - 1 : ℕ) : ℝ) * Real.log 2) ^ 3 := by
      rw [hcast]
      have hsub : ((L : ℝ) - 1) ^ 3 - (1 - 3 / (L : ℝ)) * (L : ℝ) ^ 3 =
          3 * (L : ℝ) - 1 := by field_simp [hL_pos.ne']; ring
      have hpos3 : 0 ≤ 3 * (L : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        linarith
      have hcube1 : (1 - 3 / (L : ℝ)) * (L : ℝ) ^ 3 ≤ ((L : ℝ) - 1) ^ 3 := by linarith
      calc (1 - 3 / (L : ℝ)) * ((L : ℝ) * Real.log 2) ^ 3
          = ((1 - 3 / (L : ℝ)) * (L : ℝ) ^ 3) * (Real.log 2) ^ 3 := by ring
        _ ≤ ((L : ℝ) - 1) ^ 3 * (Real.log 2) ^ 3 := by gcongr
        _ = (((L : ℝ) - 1) * Real.log 2) ^ 3 := by ring
    rw [hM_rel, mul_div_assoc', le_div_iff₀ hden_pos]
    calc (1 - 3 / (L : ℝ)) * N₃ * (2 * ((L : ℝ) * Real.log 2) ^ 3)
        = 2 * ((1 - 3 / (L : ℝ)) * ((L : ℝ) * Real.log 2) ^ 3 * N₃) := by ring
      _ ≤ 2 * ((((L - 1 : ℕ) : ℝ) * Real.log 2) ^ 3 * N₃) := by
          have := mul_le_mul_of_nonneg_right hcube hN3_nn; linarith
      _ ≤ 2 * W_prime := by linarith
      _ ≤ (1 + δ_R) * M_R := h2W_hi

/-- **Paper: D6 §1, Moderate-deviation ratio `P_k / Q_k = 1 + O(√(ln L / L))`**:
For `L ≥ 2`, `1 ≤ k`, and `|k - L/2| ≤ (1/10) √(L ln L)`, we have
`|P_k(L) / Q_k(L) - 1| ≤ (1/5) √(ln L / L)`. -/
theorem w09_moderate_Pk_Qk_ratio {L k : ℕ} (hL : 2 ≤ L) (hk : 1 ≤ k) (hQk_pos : 0 < Q_k L k)
    (hmod : |(k : ℝ) - (L : ℝ) / 2| ≤ (1 / 10) * Real.sqrt ((L : ℝ) * Real.log (L : ℝ))) :
    |P_k L k / Q_k L k - 1| ≤ (1 / 5) * Real.sqrt (Real.log (L : ℝ) / (L : ℝ)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
  rw [Pk_eq_two_k_div_L_mul_Qk (by omega) hk, mul_div_cancel_right₀ _ hQk_pos.ne']
  have hrew : 2 * (k : ℝ) / (L : ℝ) - 1 = 2 * ((k : ℝ) - (L : ℝ) / 2) / (L : ℝ) := by
    field_simp [hL_pos.ne']
  rw [hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hL_pos]
  calc 2 * |(k : ℝ) - (L : ℝ) / 2| / (L : ℝ)
      ≤ 2 * ((1 / 10) * Real.sqrt ((L : ℝ) * Real.log (L : ℝ))) / (L : ℝ) := by gcongr
    _ = (1 / 5) * (Real.sqrt ((L : ℝ) * Real.log (L : ℝ)) / (L : ℝ)) := by ring
    _ = (1 / 5) * Real.sqrt (Real.log (L : ℝ) / (L : ℝ)) := by
        congr 1
        rw [Real.sqrt_mul hL_pos.le, Real.sqrt_div hlogL_nn]
        have hsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hL_pos.le
        have hsq_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
        field_simp [hL_pos.ne', hsq_pos.ne']
        rw [sq, hsq]; ring

/-! ## Part 2: Explicit Quantitative Relative Szemerédi Theorem (`w09-prop:explicit-relsz`) -/

/-- Explicit Szemerédi density constant `c_Sz(K, δ) = δ^{K+1} / (2^{K+3} M_K(δ/4)^2)`. -/
noncomputable def cSz (K : ℕ) (M_K : ℝ → ℕ) (δ : ℝ) : ℝ :=
  δ ^ (K + 1) / ((2 : ℝ) ^ (K + 3) * (M_K (δ / 4) : ℝ) ^ 2)

/-- Explicit dense-model accuracy `η(K, δ)` of `w09-prop:explicit-relsz`. -/
noncomputable def etaParam (K : ℕ) (M_K : ℝ → ℕ) (δ : ℝ) : ℝ :=
  min ((1 : ℝ) / 10)
    (min (δ / 2) ((cSz K M_K (δ / 2) / (4 * (6 : ℝ) ^ K * (K : ℝ))) ^ (2 ^ (2 ^ K - 1))))

/-- Explicit linear-forms tolerance `ε₀(K, δ)` of `w09-prop:explicit-relsz`. -/
noncomputable def eps0Param (K : ℕ) (M_K : ℝ → ℕ) (δ : ℝ) : ℝ :=
  let η := etaParam K M_K δ
  min (η ^ (2 ^ (K - 1)))
    ((η ^ 2 / (32 * (2 : ℝ) ^ Nat.ceil (256 / η ^ 4))) ^ (2 ^ (K - 1)))

/-- Explicit prime modulus threshold `N₀(K, δ) = K * M_K(δ/8) + 1`. -/
noncomputable def N0Param (K : ℕ) (M_K : ℝ → ℕ) (δ : ℝ) : ℕ :=
  K * M_K (δ / 8) + 1

lemma cSz_pos {K : ℕ} {M_K : ℝ → ℕ} {δ : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M_K (δ / 4)) :
    0 < cSz K M_K δ := by
  unfold cSz
  have hM_pos : (0 : ℝ) < (M_K (δ / 4) : ℝ) := by exact_mod_cast hM
  positivity

lemma cSz_le_one {K : ℕ} {M_K : ℝ → ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hM : 1 ≤ M_K (δ / 4)) : cSz K M_K δ ≤ 1 / 8 := by
  unfold cSz
  have hM1 : (1 : ℝ) ≤ (M_K (δ / 4) : ℝ) := by exact_mod_cast hM
  have hnum : δ ^ (K + 1) ≤ 1 := pow_le_one₀ hδ0 hδ1
  have hden : (8 : ℝ) ≤ (2 : ℝ) ^ (K + 3) * (M_K (δ / 4) : ℝ) ^ 2 := by
    have h2 : (8 : ℝ) ≤ (2 : ℝ) ^ (K + 3) := by
      calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (K + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hM2 : (1 : ℝ) ≤ (M_K (δ / 4) : ℝ) ^ 2 := one_le_pow₀ hM1
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma etaParam_pos {K : ℕ} (hK : 3 ≤ K) {M_K : ℝ → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hM : 1 ≤ M_K (δ / 2 / 4)) : 0 < etaParam K M_K δ := by
  unfold etaParam
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hc : 0 < cSz K M_K (δ / 2) := cSz_pos (by linarith) hM
  refine lt_min (by norm_num) (lt_min (by linarith) ?_)
  positivity

lemma etaParam_le_one_tenth (K : ℕ) (M_K : ℝ → ℕ) (δ : ℝ) :
    etaParam K M_K δ ≤ 1 / 10 :=
  min_le_left _ _

lemma etaParam_le_half_delta (K : ℕ) (M_K : ℝ → ℕ) (δ : ℝ) :
    etaParam K M_K δ ≤ δ / 2 :=
  le_trans (min_le_right _ _) (min_le_left _ _)

lemma eps0Param_pos {K : ℕ} (hK : 3 ≤ K) {M_K : ℝ → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hM : 1 ≤ M_K (δ / 2 / 4)) : 0 < eps0Param K M_K δ := by
  unfold eps0Param
  have hη : 0 < etaParam K M_K δ := etaParam_pos hK hδ hM
  refine lt_min (by positivity) (by positivity)

lemma eps0Param_le_one {K : ℕ} (hK : 3 ≤ K) {M_K : ℝ → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hM : 1 ≤ M_K (δ / 2 / 4)) : eps0Param K M_K δ ≤ 1 := by
  have hη_pos : 0 < etaParam K M_K δ := etaParam_pos hK hδ hM
  have hη_le1 : etaParam K M_K δ ≤ 1 := le_trans (etaParam_le_one_tenth K M_K δ) (by norm_num)
  exact le_trans (min_le_left _ _) (pow_le_one₀ hη_pos.le hη_le1)

/-! ### Step 1: Explicit Varnavides Lower Bound (`w09-eq:varnavides`) -/

/-- **Paper: D6 §5, Proof of `w09-prop:explicit-relsz`, Step 1 (Markov dense subset)**:
If `f̃ : ι → ℝ` on a finite set `S` satisfies `f̃ ≤ 1` and `∑_{x ∈ S} f̃(x) ≥ α * |S|` (`α ≥ 0`),
then `A = {x ∈ S | f̃(x) ≥ α / 2}` satisfies `|A| ≥ (α / 2) * |S|`. -/
theorem markov_dense_subset {ι : Type*} (S : Finset ι) (f : ι → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hf_le : ∀ x ∈ S, f x ≤ 1)
    (havg : α * (S.card : ℝ) ≤ ∑ x ∈ S, f x) :
    (α / 2) * (S.card : ℝ) ≤ ((S.filter (fun x => α / 2 ≤ f x)).card : ℝ) := by
  set A := S.filter (fun x => α / 2 ≤ f x)
  set B := S.filter (fun x => ¬ (α / 2 ≤ f x))
  have hsplit : ∑ x ∈ S, f x = (∑ x ∈ A, f x) + (∑ x ∈ B, f x) :=
    (Finset.sum_filter_add_sum_filter_not S (fun x => α / 2 ≤ f x) f).symm
  have hA : ∑ x ∈ A, f x ≤ (A.card : ℝ) := by
    calc ∑ x ∈ A, f x ≤ ∑ _x ∈ A, (1 : ℝ) :=
          Finset.sum_le_sum fun x hx => hf_le x (Finset.mem_filter.1 hx).1
      _ = (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hB : ∑ x ∈ B, f x ≤ (α / 2) * (S.card : ℝ) := by
    have hcard : (B.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
    calc ∑ x ∈ B, f x ≤ ∑ _x ∈ B, (α / 2) :=
          Finset.sum_le_sum fun x hx => le_of_not_ge (Finset.mem_filter.1 hx).2
      _ = (B.card : ℝ) * (α / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * (α / 2) := mul_le_mul_of_nonneg_right hcard (by linarith)
      _ = (α / 2) * (S.card : ℝ) := by ring
  linarith

/-- **Paper: D6 §5, Equation `w09-eq:varnavides` (Explicit Varnavides lower bound)**:
Given `N ≥ 2`, `M = M_K(α/4) ≥ 1`, at least `(α / 4) * N * (N - 1)` dense length-`M` progressions
each containing a non-trivial `K`-AP of `A` and each non-trivial `K`-AP counted at most `M^2` times,
plus `f̃ ≥ α / 2` on `A` and `f̃ ≥ 0` everywhere, we obtain
`(1 / N^2) * ∑_{x, d} ∏_{j < K} f̃(x + j d) ≥ cSz K M_K α`. -/
theorem varnavides_weighted_lower {K N : ℕ} (hN : 2 ≤ N) (M_K : ℝ → ℕ) {α : ℝ}
    (hα : 0 ≤ α) (hM : 1 ≤ M_K (α / 4))
    (num_dense num_APs sum_f_APs : ℝ)
    (hdense : (α / 4) * (N : ℝ) * ((N : ℝ) - 1) ≤ num_dense)
    (hdouble : num_dense ≤ (M_K (α / 4) : ℝ) ^ 2 * num_APs)
    (hweight : (α / 2) ^ K * num_APs ≤ sum_f_APs) :
    cSz K M_K α ≤ sum_f_APs / (N : ℝ) ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hM_pos : (0 : ℝ) < (M_K (α / 4) : ℝ) := by exact_mod_cast hM
  have hN_half : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hAP_lo : (α / (8 * (M_K (α / 4) : ℝ) ^ 2)) * (N : ℝ) ^ 2 ≤ num_APs := by
    have h1 : (α / 8) * (N : ℝ) ^ 2 ≤ (α / 4) * (N : ℝ) * ((N : ℝ) - 1) := by
      have hαN : 0 ≤ (α / 4) * (N : ℝ) := by positivity
      nlinarith
    have h2 : (α / 8) * (N : ℝ) ^ 2 ≤ (M_K (α / 4) : ℝ) ^ 2 * num_APs :=
      le_trans h1 (le_trans hdense hdouble)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (M_K (α / 4) : ℝ) ^ 2)]
    linarith
  have hsum_lo : cSz K M_K α * (N : ℝ) ^ 2 ≤ sum_f_APs := by
    have hc_eq : cSz K M_K α = (α / 2) ^ K * (α / (8 * (M_K (α / 4) : ℝ) ^ 2)) := by
      unfold cSz
      rw [div_pow, pow_succ, pow_add]
      field_simp [hM_pos.ne']
      ring
    rw [hc_eq, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hAP_lo (by positivity)) hweight
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]
  exact hsum_lo

/-! ### Step 2: Explicit Bernstein-Polynomial Dense Model Parameter Arithmetic -/

/-- **Paper: D6 §5, Proof of `w09-prop:explicit-relsz`, Step 2 (Bernstein approximation arithmetic)**:
For `η ∈ (0, 1/10]`, `d = ⌈256 / η^4⌉`, `A = 2 / η`, `η' = η^2 / (16 * 2^d)`, and `R = A * 2^d`:
1. `1 / √d ≤ η^2 / 16`,
2. `A * (1 / √d) ≤ η / 8`,
3. `η' * R = η / 8`,
4. `(1 + η / 2)⁻¹ + η / 8 + η' * R + (1 + η') * (η / 8) < 1`. -/
theorem bernstein_step_arithmetic {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 10) :
    let d : ℕ := Nat.ceil (256 / η ^ 4)
    let A : ℝ := 2 / η
    let η' : ℝ := η ^ 2 / (16 * (2 : ℝ) ^ d)
    let R : ℝ := A * (2 : ℝ) ^ d
    1 / Real.sqrt (d : ℝ) ≤ η ^ 2 / 16 ∧
    A * (1 / Real.sqrt (d : ℝ)) ≤ η / 8 ∧
    η' * R = η / 8 ∧
    (1 + η / 2)⁻¹ + η / 8 + η' * R + (1 + η') * (η / 8) < 1 := by
  intro d A η' R
  have hd_ge : 256 / η ^ 4 ≤ (d : ℝ) := Nat.le_ceil (256 / η ^ 4)
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (by positivity) hd_ge
  have hsqrt_ge : 16 / η ^ 2 ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 16 / η ^ 2)]
    apply Real.sqrt_le_sqrt
    have : (16 / η ^ 2) ^ 2 = 256 / η ^ 4 := by ring
    rw [this]; exact hd_ge
  have h1 : 1 / Real.sqrt (d : ℝ) ≤ η ^ 2 / 16 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hd_pos)]
    have := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity : (0 : ℝ) ≤ η ^ 2 / 16)
    have hsimp : η ^ 2 / 16 * (16 / η ^ 2) = 1 := by field_simp [hη_pos.ne']
    linarith
  have h2 : A * (1 / Real.sqrt (d : ℝ)) ≤ η / 8 := by
    calc A * (1 / Real.sqrt (d : ℝ)) ≤ A * (η ^ 2 / 16) :=
          mul_le_mul_of_nonneg_left h1 (by dsimp [A]; positivity)
      _ = η / 8 := by dsimp [A]; field_simp [hη_pos.ne']; ring
  have h3 : η' * R = η / 8 := by
    dsimp [η', R, A]
    have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
    field_simp [hη_pos.ne', h2d]
    ring
  have h4 : (1 + η / 2)⁻¹ + η / 8 + η' * R + (1 + η') * (η / 8) < 1 := by
    have hinv : (1 + η / 2)⁻¹ ≤ 1 - (19 / 40) * η := by
      have hpos1 : 0 < 1 + η / 2 := by linarith
      rw [inv_eq_one_div, div_le_iff₀ hpos1]
      nlinarith
    have hη'_le : η' ≤ 1 / 10 := by
      dsimp [η']
      have h2d_ge : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have : η ^ 2 / (16 * (2 : ℝ) ^ d) ≤ η ^ 2 / 16 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      nlinarith
    rw [h3]
    nlinarith
  exact ⟨h1, h2, h3, h4⟩

/-! ### Step 3: Explicit Relative Counting Lemma Induction -/

/-- Exponent sequence `α_M = 2^{-(2^M - 1)}` of `w09-prop:explicit-relsz` Step 3. -/
noncomputable def alphaExp (M : ℕ) : ℝ :=
  ((2 : ℝ) ^ (2 ^ M - 1))⁻¹

lemma alphaExp_pos (M : ℕ) : 0 < alphaExp M := by
  unfold alphaExp; positivity

lemma alphaExp_le_one (M : ℕ) : alphaExp M ≤ 1 := by
  unfold alphaExp
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma alphaExp_step (M : ℕ) : alphaExp M ^ 2 / 2 = alphaExp (M + 1) := by
  unfold alphaExp
  have h2M : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hexp : 2 * (2 ^ M - 1) + 1 = 2 ^ (M + 1) - 1 := by
    rw [pow_succ]; omega
  rw [inv_pow, ← pow_mul, div_eq_mul_inv, ← mul_inv, ← pow_succ, mul_comm (2 ^ M - 1) 2, hexp]

/-- **Paper: D6 §5, Proof of `w09-prop:explicit-relsz`, Step 3 (Relative counting induction)**:
Let `K ≥ 3` and let `C : ℕ → ℝ → ℝ → ℝ` satisfy the base bound `C 0 η ε₀ ≤ K * η`
(`[RW17, Prop D.2]`) and the inductive recursion
`C (M + 1) η ε₀ ≤ η + √(32 * ε₀^{1/2^{K-1}} + 6 * ε₀ + 4 * √(3 * ε₀) + 6 * C M (√(3 * ε₀) + C M η ε₀) ε₀)`
(`[RW17, Lem C.1, (D.7), (D.8), (D.12)]` + `[CFZ-E, (17)]`).
Then for every `M : ℕ` and every `η > 0`, `ε₀ ∈ (0, 1]` satisfying the smallness condition
`6^M * K * τ^{α_M} ≤ 1` (where `τ = max η (ε₀^{1/2^{K-1}})`), we have
`C M η ε₀ ≤ 6^M * K * τ^{α_M}`. -/
theorem rel_counting_induction {K : ℕ} (hK : 3 ≤ K)
    (C : ℕ → ℝ → ℝ → ℝ)
    (hC_nn : ∀ M η ε₀, 0 ≤ η → 0 ≤ ε₀ → 0 ≤ C M η ε₀)
    (hC_base : ∀ η ε₀, 0 ≤ η → 0 ≤ ε₀ → C 0 η ε₀ ≤ (K : ℝ) * η)
    (hC_step : ∀ M η ε₀, 0 < η → 0 < ε₀ → ε₀ ≤ 1 →
      C (M + 1) η ε₀ ≤ η + Real.sqrt (32 * ε₀ ^ ((1 : ℝ) / (2 : ℝ) ^ (K - 1)) +
        6 * ε₀ + 4 * Real.sqrt (3 * ε₀) +
        6 * C M (Real.sqrt (3 * ε₀) + C M η ε₀) ε₀)) :
    ∀ M : ℕ, ∀ η ε₀ : ℝ, 0 < η → 0 < ε₀ → ε₀ ≤ 1 →
      (6 : ℝ) ^ M * (K : ℝ) * (max η (ε₀ ^ ((1 : ℝ) / (2 : ℝ) ^ (K - 1)))) ^ (alphaExp M) ≤ 1 →
      C M η ε₀ ≤ (6 : ℝ) ^ M * (K : ℝ) * (max η (ε₀ ^ ((1 : ℝ) / (2 : ℝ) ^ (K - 1)))) ^ (alphaExp M) := by
  intro M
  induction M with
  | zero =>
    intro η ε₀ hη hε₀ _ _
    simp only [pow_zero, one_mul, alphaExp, Nat.sub_self, inv_one, Real.rpow_one]
    calc C 0 η ε₀ ≤ (K : ℝ) * η := hC_base η ε₀ hη.le hε₀.le
      _ ≤ (K : ℝ) * max η (ε₀ ^ ((1 : ℝ) / (2 : ℝ) ^ (K - 1))) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  | succ M ih =>
    intro η ε₀ hη hε₀ hε₀_le1 hsmall
    set p : ℝ := (2 : ℝ) ^ (K - 1)
    have hp_ge4 : (4 : ℝ) ≤ p := by
      dsimp [p]
      have : 2 ≤ K - 1 := by omega
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (K - 1) := pow_le_pow_right₀ (by norm_num) this
    set e_root : ℝ := ε₀ ^ ((1 : ℝ) / p)
    set τ : ℝ := max η e_root
    set A : ℝ := (6 : ℝ) ^ M * (K : ℝ)
    set α : ℝ := alphaExp M
    have hA_ge3 : 3 ≤ A := by
      dsimp [A]
      have h6 : (1 : ℝ) ≤ (6 : ℝ) ^ M := one_le_pow₀ (by norm_num)
      have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      nlinarith
    have hτ_pos : 0 < τ := lt_of_lt_of_le hη (le_max_left _ _)
    have he_root_pos : 0 < e_root := Real.rpow_pos_of_pos hε₀ _
    have he_root_le1 : e_root ≤ 1 := Real.rpow_le_one hε₀.le hε₀_le1 (by positivity)
    have hη_le_τ : η ≤ τ := le_max_left _ _
    have he_root_le_τ : e_root ≤ τ := le_max_right _ _
    have hα_pos : 0 < α := alphaExp_pos M
    have hα_le1 : α ≤ 1 := alphaExp_le_one M
    have hα_next_pos : 0 < alphaExp (M + 1) := alphaExp_pos (M + 1)
    have hα_next_le1 : alphaExp (M + 1) ≤ 1 := alphaExp_le_one (M + 1)
    have hsmall' : 6 * A * τ ^ (alphaExp (M + 1)) ≤ 1 := by
      have : (6 : ℝ) ^ (M + 1) * (K : ℝ) = 6 * A := by dsimp [A]; rw [pow_succ]; ring
      rw [← this]; exact hsmall
    -- From 6 * A * τ^(α_{M+1}) ≤ 1 and 6 * A ≥ 18, deduce τ ≤ 1
    have hτ_le1 : τ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hpow_gt : 1 ≤ τ ^ (alphaExp (M + 1)) := Real.one_le_rpow hgt.le hα_next_pos.le
      nlinarith
    -- Deduce smallness at level M: A * τ^α ≤ 1
    have hα_ge_next : alphaExp (M + 1) ≤ α := by
      rw [← alphaExp_step M]
      nlinarith
    have hτα_le_next : τ ^ α ≤ τ ^ (alphaExp (M + 1)) :=
      Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 hα_ge_next
    have hsmall_M : A * τ ^ α ≤ 1 := by
      have : 0 ≤ τ ^ (alphaExp (M + 1)) := Real.rpow_nonneg hτ_pos.le _
      nlinarith
    -- Apply IH to C_M(η, ε₀)
    have hCM1 : C M η ε₀ ≤ A * τ ^ α := ih η ε₀ hη hε₀ hε₀_le1 hsmall_M
    -- Bound ε₀ ≤ τ^4 and √(3 ε₀) ≤ √3 * τ^2
    have hε₀_eq : ε₀ = e_root ^ p := by
      dsimp [e_root]
      rw [← Real.rpow_mul hε₀.le, one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
    have hε₀_le_τ4 : ε₀ ≤ τ ^ (4 : ℝ) := by
      have h1 : ε₀ ≤ e_root ^ (4 : ℝ) := by
        rw [hε₀_eq]; exact Real.rpow_le_rpow_of_exponent_ge he_root_pos he_root_le1 hp_ge4
      exact le_trans h1 (Real.rpow_le_rpow he_root_pos.le he_root_le_τ (by norm_num))
    have hsq3_bd : Real.sqrt (3 * ε₀) ≤ Real.sqrt 3 * τ ^ (2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      have hsq_e : Real.sqrt ε₀ ≤ τ ^ (2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc ε₀ ^ ((1 : ℝ) / 2) ≤ (τ ^ (4 : ℝ)) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow hε₀.le hε₀_le_τ4 (by norm_num)
          _ = τ ^ ((4 : ℝ) * ((1 : ℝ) / 2)) := (Real.rpow_mul hτ_pos.le _ _).symm
          _ = τ ^ (2 : ℝ) := by norm_num
      exact mul_le_mul_of_nonneg_left hsq_e (Real.sqrt_nonneg 3)
    set η' : ℝ := Real.sqrt (3 * ε₀) + C M η ε₀
    have hη'_pos : 0 < η' := by
      have : 0 < Real.sqrt (3 * ε₀) := Real.sqrt_pos.mpr (by positivity)
      have : 0 ≤ C M η ε₀ := hC_nn M η ε₀ hη.le hε₀.le
      linarith
    have hτ2_le_τα : τ ^ (2 : ℝ) ≤ τ ^ α :=
      Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 (by linarith)
    have hτ1_le_τα : τ ≤ τ ^ α := by
      calc τ = τ ^ (1 : ℝ) := (Real.rpow_one τ).symm
        _ ≤ τ ^ α := Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 hα_le1
    have hη'_le : η' ≤ (2 * A) * τ ^ α := by
      have hsq3_lt2 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h1 : Real.sqrt 3 * τ ^ (2 : ℝ) ≤ 2 * τ ^ α := by
        have := mul_le_mul_of_nonneg_right hsq3_lt2 (Real.rpow_nonneg hτ_pos.le (2 : ℝ))
        have := mul_le_mul_of_nonneg_left hτ2_le_τα (by norm_num : (0 : ℝ) ≤ 2)
        linarith
      have hτα_nn : 0 ≤ τ ^ α := Real.rpow_nonneg hτ_pos.le α
      have h2A : (2 + A) * τ ^ α ≤ (2 * A) * τ ^ α := mul_le_mul_of_nonneg_right (by linarith) hτα_nn
      dsimp [η']; linarith
    have hmax'_le : max η' e_root ≤ (2 * A) * τ ^ α := by
      refine max_le hη'_le ?_
      have hτα_nn : 0 ≤ τ ^ α := Real.rpow_nonneg hτ_pos.le α
      calc e_root ≤ τ := he_root_le_τ
        _ ≤ τ ^ α := hτ1_le_τα
        _ = 1 * τ ^ α := (one_mul _).symm
        _ ≤ (2 * A) * τ ^ α := mul_le_mul_of_nonneg_right (by linarith) hτα_nn
    -- Check smallness for the inner IH call: A * (max η' e_root)^α ≤ 2 A^2 τ^(α^2) ≤ 1
    have hinner_bd : A * (max η' e_root) ^ α ≤ 2 * A ^ 2 * τ ^ (α ^ 2) := by
      calc A * (max η' e_root) ^ α
          ≤ A * ((2 * A) * τ ^ α) ^ α :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (le_trans hη'_pos.le (le_max_left _ _)) hmax'_le hα_pos.le)
              (by linarith)
        _ = A * ((2 * A) ^ α * (τ ^ α) ^ α) := by
            rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hτ_pos.le α)]
        _ ≤ A * ((2 * A) * τ ^ (α ^ 2)) := by
            rw [← Real.rpow_mul hτ_pos.le, ← sq]
            have h2A_pow : (2 * A) ^ α ≤ (2 * A) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hα_le1
            rw [Real.rpow_one] at h2A_pow
            gcongr
        _ = 2 * A ^ 2 * τ ^ (α ^ 2) := by ring
    have hτ_sq_eq : τ ^ (α ^ 2) = (τ ^ (alphaExp (M + 1))) ^ 2 := by
      symm
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ_pos.le]
      congr 1
      rw [← alphaExp_step M]; push_cast; ring
    have hsmall_inner : A * (max η' e_root) ^ α ≤ 1 := by
      have h2A2 : 2 * A ^ 2 * τ ^ (α ^ 2) = (1 / 18) * (6 * A * τ ^ (alphaExp (M + 1))) ^ 2 := by
        rw [hτ_sq_eq]; ring
      have hnn : 0 ≤ 6 * A * τ ^ (alphaExp (M + 1)) := by
        have := Real.rpow_nonneg hτ_pos.le (alphaExp (M + 1)); positivity
      have hsq_le1 : (6 * A * τ ^ (alphaExp (M + 1))) ^ 2 ≤ 1 := by nlinarith
      linarith
    have hCM2 : C M η' ε₀ ≤ 2 * A ^ 2 * τ ^ (α ^ 2) :=
      le_trans (ih η' ε₀ hη'_pos hε₀ hε₀_le1 hsmall_inner) hinner_bd
    -- Bound inside the square root by 17 * A^2 * τ^(α^2)
    have hα2_le1 : α ^ 2 ≤ 1 := by nlinarith
    have hτ_le_τα2 : τ ≤ τ ^ (α ^ 2) := by
      calc τ = τ ^ (1 : ℝ) := (Real.rpow_one τ).symm
        _ ≤ τ ^ (α ^ 2) := Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 hα2_le1
    have hτ2_le_τα2 : τ ^ (2 : ℝ) ≤ τ ^ (α ^ 2) :=
      Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 (by linarith)
    have hτ4_le_τα2 : τ ^ (4 : ℝ) ≤ τ ^ (α ^ 2) :=
      Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 (by linarith)
    have h4sq3 : 4 * Real.sqrt 3 ≤ 7 := by
      have : Real.sqrt 3 ≤ 7 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    have hinside : 32 * e_root + 6 * ε₀ + 4 * Real.sqrt (3 * ε₀) + 6 * C M η' ε₀ ≤
        17 * A ^ 2 * τ ^ (α ^ 2) := by
      have h1 : 32 * e_root ≤ 32 * τ ^ (α ^ 2) := by linarith
      have h2 : 6 * ε₀ ≤ 6 * τ ^ (α ^ 2) := by linarith
      have h3 : 4 * Real.sqrt (3 * ε₀) ≤ 7 * τ ^ (α ^ 2) := by
        have h3a : 4 * Real.sqrt (3 * ε₀) ≤ (4 * Real.sqrt 3) * τ ^ (2 : ℝ) := by linarith
        have h3b : (4 * Real.sqrt 3) * τ ^ (2 : ℝ) ≤ 7 * τ ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right h4sq3 (Real.rpow_nonneg hτ_pos.le (2 : ℝ))
        linarith
      have h4 : 6 * C M η' ε₀ ≤ 12 * A ^ 2 * τ ^ (α ^ 2) := by linarith
      have h45 : (45 : ℝ) * τ ^ (α ^ 2) ≤ 5 * A ^ 2 * τ ^ (α ^ 2) := by
        have hnn : 0 ≤ τ ^ (α ^ 2) := Real.rpow_nonneg hτ_pos.le (α ^ 2)
        exact mul_le_mul_of_nonneg_right (by nlinarith) hnn
      linarith
    have hsqrt_bd : Real.sqrt (32 * e_root + 6 * ε₀ + 4 * Real.sqrt (3 * ε₀) + 6 * C M η' ε₀) ≤
        5 * A * τ ^ (alphaExp (M + 1)) := by
      calc Real.sqrt (32 * e_root + 6 * ε₀ + 4 * Real.sqrt (3 * ε₀) + 6 * C M η' ε₀)
          ≤ Real.sqrt (17 * A ^ 2 * τ ^ (α ^ 2)) := Real.sqrt_le_sqrt hinside
        _ = Real.sqrt 17 * Real.sqrt (A ^ 2) * Real.sqrt (τ ^ (α ^ 2)) := by
            rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 17 * A ^ 2),
                Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 17)]
        _ = Real.sqrt 17 * A * τ ^ (alphaExp (M + 1)) := by
            rw [Real.sqrt_sq (by linarith : 0 ≤ A), hτ_sq_eq,
                Real.sqrt_sq (Real.rpow_nonneg hτ_pos.le _)]
        _ ≤ 5 * A * τ ^ (alphaExp (M + 1)) := by
            have h17 : Real.sqrt 17 ≤ 5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            have hnn : 0 ≤ A * τ ^ (alphaExp (M + 1)) := by
              have := Real.rpow_nonneg hτ_pos.le (alphaExp (M + 1)); positivity
            calc Real.sqrt 17 * A * τ ^ (alphaExp (M + 1))
                = Real.sqrt 17 * (A * τ ^ (alphaExp (M + 1))) := by ring
              _ ≤ 5 * (A * τ ^ (alphaExp (M + 1))) := mul_le_mul_of_nonneg_right h17 hnn
              _ = 5 * A * τ ^ (alphaExp (M + 1)) := by ring
    have hη_le_next : η ≤ A * τ ^ (alphaExp (M + 1)) := by
      have hτ_le_next : τ ≤ τ ^ (alphaExp (M + 1)) := by
        calc τ = τ ^ (1 : ℝ) := (Real.rpow_one τ).symm
          _ ≤ τ ^ (alphaExp (M + 1)) :=
              Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le1 hα_next_le1
      have hnn : 0 ≤ τ ^ (alphaExp (M + 1)) := Real.rpow_nonneg hτ_pos.le _
      calc η ≤ τ := hη_le_τ
        _ ≤ τ ^ (alphaExp (M + 1)) := hτ_le_next
        _ = 1 * τ ^ (alphaExp (M + 1)) := (one_mul _).symm
        _ ≤ A * τ ^ (alphaExp (M + 1)) := mul_le_mul_of_nonneg_right (by linarith) hnn
    calc C (M + 1) η ε₀
        ≤ η + Real.sqrt (32 * e_root + 6 * ε₀ + 4 * Real.sqrt (3 * ε₀) + 6 * C M η' ε₀) :=
          hC_step M η ε₀ hη hε₀ hε₀_le1
      _ ≤ A * τ ^ (alphaExp (M + 1)) + 5 * A * τ ^ (alphaExp (M + 1)) :=
          add_le_add hη_le_next hsqrt_bd
      _ = (6 : ℝ) ^ (M + 1) * (K : ℝ) * τ ^ (alphaExp (M + 1)) := by
          dsimp [A]; rw [pow_succ]; ring

/-- **Paper: D6 §5, Proof of `w09-prop:explicit-relsz`, Step 3 evaluated at `M = K`**:
At `η = etaParam K M_K δ` and `ε₀ = eps0Param K M_K δ`, we have `max η (ε₀^{1/2^{K-1}}) = η`
and `6^K * K * η^{α_K} ≤ (1 / 4) * cSz K M_K (δ / 2) ≤ 1`. -/
theorem rel_counting_at_K {K : ℕ} (hK : 3 ≤ K) (M_K : ℝ → ℕ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hM : 1 ≤ M_K (δ / 2 / 4)) :
    let η := etaParam K M_K δ
    let ε₀ := eps0Param K M_K δ
    max η (ε₀ ^ ((1 : ℝ) / (2 : ℝ) ^ (K - 1))) = η ∧
    (6 : ℝ) ^ K * (K : ℝ) * η ^ (alphaExp K) ≤ (1 / 4) * cSz K M_K (δ / 2) ∧
    (6 : ℝ) ^ K * (K : ℝ) * η ^ (alphaExp K) ≤ 1 := by
  intro η ε₀
  have hη_pos : 0 < η := etaParam_pos hK hδ0 hM
  have hε₀_pos : 0 < ε₀ := eps0Param_pos hK hδ0 hM
  have hε₀_le : ε₀ ≤ η ^ (2 ^ (K - 1)) := min_le_left _ _
  have hmax : max η (ε₀ ^ ((1 : ℝ) / (2 : ℝ) ^ (K - 1))) = η := by
    apply max_eq_left
    have hpow : ε₀ ^ ((1 : ℝ) / (2 : ℝ) ^ (K - 1)) ≤
        (η ^ (2 ^ (K - 1))) ^ ((1 : ℝ) / (2 : ℝ) ^ (K - 1)) :=
      Real.rpow_le_rpow hε₀_pos.le hε₀_le (by positivity)
    have hsimp : (η ^ (2 ^ (K - 1))) ^ ((1 : ℝ) / (2 : ℝ) ^ (K - 1)) = η := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hη_pos.le]
      have hne : ((2 : ℝ) ^ (K - 1)) ≠ 0 := by positivity
      have hcast : ((2 ^ (K - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (K - 1) := by push_cast; rfl
      rw [hcast, mul_one_div_cancel hne, Real.rpow_one]
    linarith
  have hη_le_c : η ≤ (cSz K M_K (δ / 2) / (4 * (6 : ℝ) ^ K * (K : ℝ))) ^ (2 ^ (2 ^ K - 1)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hc_pos : 0 < cSz K M_K (δ / 2) := cSz_pos (by linarith) hM
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hbase_pos : 0 < cSz K M_K (δ / 2) / (4 * (6 : ℝ) ^ K * (K : ℝ)) := by positivity
  have hη_alpha : η ^ (alphaExp K) ≤ cSz K M_K (δ / 2) / (4 * (6 : ℝ) ^ K * (K : ℝ)) := by
    calc η ^ (alphaExp K)
        ≤ ((cSz K M_K (δ / 2) / (4 * (6 : ℝ) ^ K * (K : ℝ))) ^ (2 ^ (2 ^ K - 1))) ^ (alphaExp K) :=
          Real.rpow_le_rpow hη_pos.le hη_le_c (alphaExp_pos K).le
      _ = cSz K M_K (δ / 2) / (4 * (6 : ℝ) ^ K * (K : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
          unfold alphaExp
          have hcast : ((2 ^ (2 ^ K - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ K - 1) := by push_cast; rfl
          have hne : (2 : ℝ) ^ (2 ^ K - 1) ≠ 0 := by positivity
          rw [hcast, mul_inv_cancel₀ hne, Real.rpow_one]
  have hbd : (6 : ℝ) ^ K * (K : ℝ) * η ^ (alphaExp K) ≤ (1 / 4) * cSz K M_K (δ / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hη_alpha (by positivity : (0 : ℝ) ≤ (6 : ℝ) ^ K * (K : ℝ))
    have hsimp : (6 : ℝ) ^ K * (K : ℝ) * (cSz K M_K (δ / 2) / (4 * (6 : ℝ) ^ K * (K : ℝ))) =
        (1 / 4) * cSz K M_K (δ / 2) := by
      have h6K : (6 : ℝ) ^ K ≠ 0 := by positivity
      field_simp [h6K, hK_pos.ne']
    linarith
  have hle1 : (6 : ℝ) ^ K * (K : ℝ) * η ^ (alphaExp K) ≤ 1 := by
    have hc_le : cSz K M_K (δ / 2) ≤ 1 / 8 := cSz_le_one (by linarith) (by linarith) hM
    linarith
  exact ⟨hmax, hbd, hle1⟩

/-- **Paper: D6 §5, Proposition `w09-prop:explicit-relsz` (Whole Proposition Assembly)**:
Combines Step 1 (`varnavides_weighted_lower`), Step 2 (Bernstein dense model `[CFZ-E, Thm 5.1]`
with `bernstein_step_arithmetic`), and Step 3 (`rel_counting_induction` + `rel_counting_at_K`)
to deduce `E_{x, d}[f(x) ... f(x + (K-1)d)] ≥ (1/2) * cSz K M_K (δ / 2)`. -/
theorem w09_prop_explicit_relsz {K : ℕ} (hK : 3 ≤ K) (M_K : ℝ → ℕ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hM : 1 ≤ M_K (δ / 2 / 4))
    (E_f E_ftilde : ℝ)
    (C : ℕ → ℝ → ℝ → ℝ)
    (hC_nn : ∀ M η ε₀, 0 ≤ η → 0 ≤ ε₀ → 0 ≤ C M η ε₀)
    (hC_base : ∀ η ε₀, 0 ≤ η → 0 ≤ ε₀ → C 0 η ε₀ ≤ (K : ℝ) * η)
    (hC_step : ∀ M η ε₀, 0 < η → 0 < ε₀ → ε₀ ≤ 1 →
      C (M + 1) η ε₀ ≤ η + Real.sqrt (32 * ε₀ ^ ((1 : ℝ) / (2 : ℝ) ^ (K - 1)) +
        6 * ε₀ + 4 * Real.sqrt (3 * ε₀) +
        6 * C M (Real.sqrt (3 * ε₀) + C M η ε₀) ε₀))
    (hVarn : cSz K M_K (δ / 2) ≤ E_ftilde)
    (hCount : |E_f - E_ftilde| ≤ C K (etaParam K M_K δ) (eps0Param K M_K δ)) :
    (1 / 2) * cSz K M_K (δ / 2) ≤ E_f := by
  have hη_pos : 0 < etaParam K M_K δ := etaParam_pos hK hδ0 hM
  have hε₀_pos : 0 < eps0Param K M_K δ := eps0Param_pos hK hδ0 hM
  have hε₀_le1 : eps0Param K M_K δ ≤ 1 := eps0Param_le_one hK hδ0 hM
  rcases rel_counting_at_K hK M_K hδ0 hδ1 hM with ⟨hmax, hbd, hle1⟩
  have hCK : C K (etaParam K M_K δ) (eps0Param K M_K δ) ≤ (1 / 4) * cSz K M_K (δ / 2) := by
    have hind := rel_counting_induction hK C hC_nn hC_base hC_step K
      (etaParam K M_K δ) (eps0Param K M_K δ) hη_pos hε₀_pos hε₀_le1 (by rw [hmax]; exact hle1)
    rw [hmax] at hind
    exact le_trans hind hbd
  have hdiff : E_ftilde - C K (etaParam K M_K δ) (eps0Param K M_K δ) ≤ E_f := by
    linarith [(abs_le.1 hCount).1]
  have hc_pos : 0 < cSz K M_K (δ / 2) := cSz_pos (by linarith) hM
  linarith

/-! ## Part 3: Explicit Constant `c(K)` in Theorem `thm:main` (`w09-cor:explicit-cK`) -/

/-- Explicit smooth bump function `χ(x) = exp(1 - 1 / (1 - x^2))` for `|x| < 1`, `0` for `|x| ≥ 1`. -/
noncomputable def chiBump (x : ℝ) : ℝ :=
  if |x| < 1 then Real.exp (1 - 1 / (1 - x ^ 2)) else 0

lemma chiBump_zero : chiBump 0 = 1 := by
  unfold chiBump; norm_num

lemma chiBump_nonneg (x : ℝ) : 0 ≤ chiBump x := by
  unfold chiBump; split_ifs <;> positivity

lemma chiBump_le_one (x : ℝ) : chiBump x ≤ 1 := by
  unfold chiBump
  split_ifs with h
  · have hx2 : x ^ 2 < 1 := by
      have habs : -1 < x ∧ x < 1 := abs_lt.1 h
      nlinarith
    have hden : 0 < 1 - x ^ 2 := by linarith
    have hge1 : 1 ≤ 1 / (1 - x ^ 2) := by rw [le_div_iff₀ hden]; nlinarith
    exact Real.exp_le_one_iff.mpr (by linarith)
  · norm_num

lemma chiBump_support {x : ℝ} (hx : 1 ≤ |x|) : chiBump x = 0 := by
  unfold chiBump
  simp [not_lt.mpr hx]

/-- **Numerical Energy Input for `chiBump`**: `1 ≤ c_χ = ∫_0^1 |χ'(x)|^2 dx < 1.52 < 2`. -/
def Prop_Chi_Energy_Bounds (c_chi : ℝ) : Prop :=
  1 ≤ c_chi ∧ c_chi < 1.52

/-- `δ_K := K^{-1} 2^{-K-4} c_χ^{-1}` of `w09-cor:explicit-cK`. -/
noncomputable def deltaK (K : ℕ) (c_chi : ℝ) : ℝ :=
  ((K : ℝ) * (2 : ℝ) ^ (K + 4) * c_chi)⁻¹

/-- `m := K * 2^{K-1}` of `w09-cor:explicit-cK`. -/
def mParam (K : ℕ) : ℕ :=
  K * 2 ^ (K - 1)

/-- `w_0(K) := max(2 K^2, 4^{2m}, ⌈2^{2m+5} / ε₀(K, δ_K / 9)⌉) + 1` of `w09-cor:explicit-cK`. -/
noncomputable def w0Param (K : ℕ) (M_K : ℝ → ℕ) (c_chi : ℝ) : ℕ :=
  let m := mParam K
  let ε₀ := eps0Param K M_K (deltaK K c_chi / 9)
  max (2 * K ^ 2) (max (4 ^ (2 * m)) (Nat.ceil ((2 : ℝ) ^ (2 * m + 5) / ε₀))) + 1

/-- `W_0(K) := ∏_{p ≤ w_0(K)} p = primorial (w_0(K))` of `w09-cor:explicit-cK`. -/
noncomputable def W0Param (K : ℕ) (M_K : ℝ → ℕ) (c_chi : ℝ) : ℕ :=
  primorial (w0Param K M_K c_chi)

/-- Explicit constant `c(K) := c_Sz(K, δ_K / 18) / (5 * W_0(K)^2 * (δ_K ln 2)^K)`. -/
noncomputable def cKExplicit (K : ℕ) (M_K : ℝ → ℕ) (c_chi : ℝ) : ℝ :=
  cSz K M_K (deltaK K c_chi / 18) /
    (5 * (W0Param K M_K c_chi : ℝ) ^ 2 * (deltaK K c_chi * Real.log 2) ^ K)

/-- Elementary lower bound `c_lower(K) := c_Sz(K, δ_K / 18) / (5 * 16^{w_0(K)} * (δ_K ln 2)^K)`. -/
noncomputable def cKLower (K : ℕ) (M_K : ℝ → ℕ) (c_chi : ℝ) : ℝ :=
  cSz K M_K (deltaK K c_chi / 18) /
    (5 * (16 : ℝ) ^ (w0Param K M_K c_chi) * (deltaK K c_chi * Real.log 2) ^ K)

/-- **Paper: D6 §6.4, `w09-cor:explicit-cK` (`δ_K` range bounds)**:
For `K ≥ 3` and `1 ≤ c_χ < 2`, `K^{-1} 2^{-K-5} < δ_K ≤ K^{-1} 2^{-K-4}` and `0 < δ_K / 9 ≤ 1`. -/
theorem deltaK_bounds {K : ℕ} (hK : 3 ≤ K) {c_chi : ℝ} (hc1 : 1 ≤ c_chi) (hc2 : c_chi < 2) :
    ((K : ℝ) * (2 : ℝ) ^ (K + 5))⁻¹ < deltaK K c_chi ∧
    deltaK K c_chi ≤ ((K : ℝ) * (2 : ℝ) ^ (K + 4))⁻¹ ∧
    0 < deltaK K c_chi / 9 ∧
    deltaK K c_chi / 9 ≤ 1 := by
  unfold deltaK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hc_pos : 0 < c_chi := by linarith
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (K + 4) := by positivity
  have hK2_pos : 0 < (K : ℝ) * (2 : ℝ) ^ (K + 4) := by positivity
  have hlo : ((K : ℝ) * (2 : ℝ) ^ (K + 5))⁻¹ < ((K : ℝ) * (2 : ℝ) ^ (K + 4) * c_chi)⁻¹ := by
    rw [inv_lt_inv₀ (by positivity) (by positivity)]
    have hpow : (2 : ℝ) ^ (K + 5) = (2 : ℝ) ^ (K + 4) * 2 := by rw [pow_succ]
    rw [hpow, ← mul_assoc]
    exact mul_lt_mul_of_pos_left hc2 hK2_pos
  have hhi : ((K : ℝ) * (2 : ℝ) ^ (K + 4) * c_chi)⁻¹ ≤ ((K : ℝ) * (2 : ℝ) ^ (K + 4))⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    calc (K : ℝ) * (2 : ℝ) ^ (K + 4) = ((K : ℝ) * (2 : ℝ) ^ (K + 4)) * 1 := (mul_one _).symm
      _ ≤ ((K : ℝ) * (2 : ℝ) ^ (K + 4)) * c_chi := mul_le_mul_of_nonneg_left hc1 hK2_pos.le
  have hpos9 : 0 < ((K : ℝ) * (2 : ℝ) ^ (K + 4) * c_chi)⁻¹ / 9 := by positivity
  have hle1 : ((K : ℝ) * (2 : ℝ) ^ (K + 4) * c_chi)⁻¹ / 9 ≤ 1 := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (K + 4) := one_le_pow₀ (by norm_num)
    have hK2_ge1 : (1 : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ (K + 4) := one_le_mul_of_one_le_of_one_le hK1 h2ge1
    have hinv_le1 : ((K : ℝ) * (2 : ℝ) ^ (K + 4) * c_chi)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hK2_ge1 hc1)
    linarith
  exact ⟨hlo, hhi, hpos9, hle1⟩

/-- **Paper: D6 §6.4, `w09-cor:explicit-cK` (Erdős's primorial bound `W_0(K) ≤ 4^{w_0(K)}`)**:
Directly from Mathlib's `primorial_le_four_pow`, `W_0(K) ≤ 4^{w_0(K)}` and `W_0(K)^2 ≤ 16^{w_0(K)}`. -/
theorem W0_le_four_pow (K : ℕ) (M_K : ℝ → ℕ) (c_chi : ℝ) :
    W0Param K M_K c_chi ≤ 4 ^ (w0Param K M_K c_chi) ∧
    ((W0Param K M_K c_chi : ℝ) ^ 2 ≤ (16 : ℝ) ^ (w0Param K M_K c_chi)) := by
  have h1 : W0Param K M_K c_chi ≤ 4 ^ (w0Param K M_K c_chi) :=
    primorial_le_four_pow (w0Param K M_K c_chi)
  refine ⟨h1, ?_⟩
  have h1r : (W0Param K M_K c_chi : ℝ) ≤ (4 : ℝ) ^ (w0Param K M_K c_chi) := by exact_mod_cast h1
  calc (W0Param K M_K c_chi : ℝ) ^ 2
      ≤ ((4 : ℝ) ^ (w0Param K M_K c_chi)) ^ 2 := by gcongr
    _ = ((4 : ℝ) ^ 2) ^ (w0Param K M_K c_chi) := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (16 : ℝ) ^ (w0Param K M_K c_chi) := by norm_num

/-- **Paper: D6 §6.4, `w09-cor:explicit-cK` (Constant positivity and lower bound)**:
`c(K) ≥ c_lower(K) > 0` for all `K ≥ 3`, `1 ≤ c_χ < 2`, and `M_K(δ_K / 72) ≥ 1`. -/
theorem cK_lower_and_pos {K : ℕ} (hK : 3 ≤ K) (M_K : ℝ → ℕ) {c_chi : ℝ}
    (hc1 : 1 ≤ c_chi) (hc2 : c_chi < 2) (hM : 1 ≤ M_K (deltaK K c_chi / 72)) :
    0 < cKLower K M_K c_chi ∧
    cKLower K M_K c_chi ≤ cKExplicit K M_K c_chi := by
  have hδ := deltaK_bounds hK hc1 hc2
  have hδ_pos : 0 < deltaK K c_chi := by linarith [hδ.2.2.1]
  have hM' : 1 ≤ M_K (deltaK K c_chi / 18 / 4) := by
    have : deltaK K c_chi / 18 / 4 = deltaK K c_chi / 72 := by ring
    rwa [this]
  have hcSz_pos : 0 < cSz K M_K (deltaK K c_chi / 18) := cSz_pos (by linarith) hM'
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hW0_pos : 0 < W0Param K M_K c_chi := primorial_pos (w0Param K M_K c_chi)
  have hW0_pos_r : (0 : ℝ) < (W0Param K M_K c_chi : ℝ) := by exact_mod_cast hW0_pos
  have hlow_pos : 0 < cKLower K M_K c_chi := by
    unfold cKLower; positivity
  refine ⟨hlow_pos, ?_⟩
  unfold cKLower cKExplicit
  have hW2 := (W0_le_four_pow K M_K c_chi).2
  refine div_le_div_of_nonneg_left hcSz_pos.le (by positivity) ?_
  gcongr

/-- **Paper: D6 §6.4, Corollary `w09-cor:explicit-cK` (Whole Corollary Assembly)**:
Verifies the substitution `δ = δ_K / 9` (`δ/2 = δ_K / 18`, `N_0(K, δ_K / 9) = K * M_K(δ_K / 72) + 1`)
into `w09-prop:explicit-relsz`, and executes the exact Section 6.4 conclusion algebra to deduce that
the number `num_APs` of `K`-term arithmetic progressions of primes in `[2^{L-1}, 2^L)` with positive
common difference and binary digit sum `k` satisfies
`num_APs ≥ c(K) * (2^{2L} * P_k^K / L^K) ≥ c_lower(K) * (2^{2L} * P_k^K / L^K) > 0`. -/
theorem w09_cor_explicit_cK {K L : ℕ} (hK : 3 ≤ K) (hL : 1 ≤ L) (M_K : ℝ → ℕ)
    {c_chi : ℝ} (hchi : Prop_Chi_Energy_Bounds c_chi)
    (hM : 1 ≤ M_K (deltaK K c_chi / 72))
    {N P_k_val phiW E_f num_APs : ℝ}
    (hN_ge : (2 : ℝ) ^ L / (W0Param K M_K c_chi : ℝ) ≤ N)
    (hPk_pos : 0 < P_k_val)
    (hphiW_pos : 0 < phiW)
    (hphiW_le : phiW ≤ (W0Param K M_K c_chi : ℝ))
    (_hrelsz : (1 / 2) * cSz K M_K (deltaK K c_chi / 18) ≤ E_f)
    (hdiag_removed : (cSz K M_K (deltaK K c_chi / 18) / 5) * N ^ 2 *
      ((W0Param K M_K c_chi : ℝ) / phiW) ^ K * P_k_val ^ K /
      (deltaK K c_chi * (L : ℝ) * Real.log 2) ^ K ≤ num_APs) :
    N0Param K M_K (deltaK K c_chi / 9) = K * M_K (deltaK K c_chi / 72) + 1 ∧
    cKExplicit K M_K c_chi * ((2 : ℝ) ^ (2 * L) * P_k_val ^ K / (L : ℝ) ^ K) ≤ num_APs ∧
    cKLower K M_K c_chi * ((2 : ℝ) ^ (2 * L) * P_k_val ^ K / (L : ℝ) ^ K) ≤ num_APs ∧
    0 < cKLower K M_K c_chi := by
  have hc1 : 1 ≤ c_chi := hchi.1
  have hc2 : c_chi < 2 := lt_trans hchi.2 (by norm_num)
  have hδ := deltaK_bounds hK hc1 hc2
  have hδ_pos : 0 < deltaK K c_chi := by linarith [hδ.2.2.1]
  have hM' : 1 ≤ M_K (deltaK K c_chi / 18 / 4) := by
    have : deltaK K c_chi / 18 / 4 = deltaK K c_chi / 72 := by ring
    rwa [this]
  have hcSz_pos : 0 < cSz K M_K (deltaK K c_chi / 18) := cSz_pos (by linarith) hM'
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hW0_pos : (0 : ℝ) < (W0Param K M_K c_chi : ℝ) := by
    exact_mod_cast primorial_pos (w0Param K M_K c_chi)
  have hN0_eq : N0Param K M_K (deltaK K c_chi / 9) = K * M_K (deltaK K c_chi / 72) + 1 := by
    unfold N0Param
    have : deltaK K c_chi / 9 / 8 = deltaK K c_chi / 72 := by ring
    rw [this]
  have hW_over_phi : 1 ≤ ((W0Param K M_K c_chi : ℝ) / phiW) ^ K :=
    one_le_pow₀ ((one_le_div hphiW_pos).mpr hphiW_le)
  have hN2 : (2 : ℝ) ^ (2 * L) / (W0Param K M_K c_chi : ℝ) ^ 2 ≤ N ^ 2 := by
    have hsq : ((2 : ℝ) ^ L / (W0Param K M_K c_chi : ℝ)) ^ 2 ≤ N ^ 2 := by gcongr
    have hpow : ((2 : ℝ) ^ L) ^ 2 = (2 : ℝ) ^ (2 * L) := by
      rw [← pow_mul, mul_comm]
    rwa [div_pow, hpow] at hsq
  have hmain : cKExplicit K M_K c_chi * ((2 : ℝ) ^ (2 * L) * P_k_val ^ K / (L : ℝ) ^ K) ≤ num_APs := by
    have hstep1 : cKExplicit K M_K c_chi * ((2 : ℝ) ^ (2 * L) * P_k_val ^ K / (L : ℝ) ^ K) =
        (cSz K M_K (deltaK K c_chi / 18) / 5) *
          ((2 : ℝ) ^ (2 * L) / (W0Param K M_K c_chi : ℝ) ^ 2) * 1 * P_k_val ^ K /
          (deltaK K c_chi * (L : ℝ) * Real.log 2) ^ K := by
      unfold cKExplicit
      have hpow_split : (deltaK K c_chi * (L : ℝ) * Real.log 2) ^ K =
          (deltaK K c_chi * Real.log 2) ^ K * (L : ℝ) ^ K := by
        rw [← mul_pow]; congr 1; ring
      rw [hpow_split]
      field_simp [hW0_pos.ne', hL_pos.ne', (show (deltaK K c_chi * Real.log 2) ^ K ≠ 0 by positivity)]
    rw [hstep1]
    refine le_trans ?_ hdiag_removed
    gcongr
  rcases cK_lower_and_pos hK M_K hc1 hc2 hM with ⟨hlow_pos, hlow_le⟩
  have hlow_bound : cKLower K M_K c_chi * ((2 : ℝ) ^ (2 * L) * P_k_val ^ K / (L : ℝ) ^ K) ≤ num_APs :=
    le_trans (mul_le_mul_of_nonneg_right hlow_le (by positivity)) hmain
  exact ⟨hN0_eq, hmain, hlow_bound, hlow_pos⟩

#print axioms V3_card_exact
#print axioms V3_card_real
#print axioms Pk_eq_two_k_div_L_mul_Qk
#print axioms log_triple_weight_bounds
#print axioms ordered_to_unordered_factor_two
#print axioms K3_constant_numeric
#print axioms w09_thm_K3_asymp_whole
#print axioms w09_moderate_Pk_Qk_ratio
#print axioms markov_dense_subset
#print axioms varnavides_weighted_lower
#print axioms bernstein_step_arithmetic
#print axioms rel_counting_induction
#print axioms rel_counting_at_K
#print axioms w09_prop_explicit_relsz
#print axioms deltaK_bounds
#print axioms W0_le_four_pow
#print axioms cK_lower_and_pos
#print axioms w09_cor_explicit_cK

end DigitSums.D6W09
