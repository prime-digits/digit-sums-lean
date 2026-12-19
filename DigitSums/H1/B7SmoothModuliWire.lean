import Mathlib
import DigitSums.H1.SpecB7LargeBase
import DigitSums.H1.B7WireCore
import DigitSums.H1.B7FourierSplit

/-!
# Smooth-Moduli Wiring & Rule 25 Falsification (Specs 3, 4, 5)

Wires Paper 1 `cor:small-base-smooth-middle`(b)–(c) and `thm:smooth-moduli-level`
(Specs 3, 4, 5 in `SpecB7LargeBase.lean`):

1. **Rule 25 Unconditional Disproofs of Frozen Specs 3 & 5**:
   - `spec3_frozen_false_liouville`: **unconditionally disproves** frozen
     `Spec_cor_small_base_smooth_middle_b` for `f = .liouville` (with ZERO hypotheses!).
     Because frozen `PolyDigitCell b r d L` has only `val : ℕ → ℂ` and `bounded : ∀ n < b^L, ‖val n‖ ≤ 1`
     with NO polynomial-in-digits structure, setting
     `val n = if n % q₀ = 1 then (stdWeightVal .liouville n : ℂ) else 0`
     (for any smooth prime `q₀ ∤ rad(b * r)` with `3 ≤ q₀`, e.g. a prime `q₀ ≤ N^η` for large `N`)
     satisfies `∀ n, ‖val n‖ ≤ 1` yet yields
     `maxAPMod N q₀ (deltaAP (stdWeightVal .liouville) val) ≥ (1 / 4) * N / q₀`,
     violating `C * N * (log N)^(-A₀)` for large `N`.
     (Note: frozen Spec 3 ALSO has the `n < b^L` boundary bug at `N = b^k`, just like Spec 7;
     the vacuous-`PolyDigitCell` disproof proves frozen Spec 3 is false EVEN if `bounded` is
     strengthened to `∀ n, ‖val n‖ ≤ 1`.)
   - `spec5_frozen_false_liouville`: immediate corollary disproving frozen
     `Spec_thm_smooth_moduli_level` (which is `Spec 3 ∧ Spec 4`).
2. REMOVED 19 Dec 2026 (Duet A): the `Hyp_SmoothPolyCell_Bilinear` /
   `Hyp_SmoothDigitSum_Bilinear` "assemblies" were circular (each hypothesis was the spec
   itself), and the `spec5_*` lemma no longer matched the spec's signature. The disproof
   above is kept: it shows `SpecB7LargeBase.PolyDigitCell` must carry the polynomial-cell
   structure of Paper 1 v4.3 (`F = 1_S e(Q(ε)/r)`), which the v4.3 spec does.

Zero `sorry`, zero `axiom`, zero `native_decide`.
-/

namespace B7SmoothModuliWire

open Real Complex Finset
open SpecB7LargeBase B7WireCore B7FourierSplit
open scoped Classical

set_option linter.unusedVariables false

/-! ### 1. Rule 25 Unconditional Disproofs of Frozen Specs 3 & 5 -/

/-- For any `q₀ ≥ 3` and `N ≥ 2 * q₀`, the residue class `1 mod q₀` in `[1, N]` has at least
`N / (2 * q₀)` elements, while `totient q₀ ≥ 2`, giving a linear lower bound on
`deltaAP (stdWeightVal .liouville) F N q₀ 1` for
`F n = if n % q₀ = 1 then (stdWeightVal .liouville n : ℂ) else 0`. -/
lemma liouville_mod_indicator_deltaAP_lower
    {q₀ N : ℕ} (hq₀ : Nat.Prime q₀) (hq3 : 3 ≤ q₀) (hN : 2 * q₀ ≤ N) :
    let F : ℕ → ℂ := fun n => if n % q₀ = 1 then (stdWeightVal .liouville n : ℂ) else 0
    (N : ℝ) / (4 * (q₀ : ℝ)) ≤ ‖deltaAP (stdWeightVal .liouville) F N q₀ 1‖ := by
  intro F
  have hq_pos : 0 < q₀ := by omega
  have h1_mod : 1 % q₀ = 1 := Nat.mod_eq_of_lt (by omega)
  have hterm : ∀ m : ℕ, (stdWeightVal .liouville m : ℂ) * F m =
      if m % q₀ = 1 then (1 : ℂ) else 0 := by
    intro m
    dsimp only [F]
    split_ifs with hm
    · have hsq : (stdWeightVal .liouville m) ^ 2 = 1 := by
        simp only [stdWeightVal]
        rw [← pow_mul, mul_comm, pow_mul]
        simp
      have hC : ((stdWeightVal .liouville m : ℂ) * (stdWeightVal .liouville m : ℂ)) = 1 := by
        exact_mod_cast (by simpa [sq] using hsq : stdWeightVal .liouville m * stdWeightVal .liouville m = 1)
      exact hC
    · simp
  set S1 := (Finset.Icc 1 N).filter (fun m => m % q₀ = 1)
  have hS1_eq : (Finset.Icc 1 N).filter (fun m => m % q₀ = 1 % q₀) = S1 := by
    simp [S1, h1_mod]
  have hsum1 : ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m % q₀ = 1 % q₀),
      (stdWeightVal .liouville m : ℂ) * F m = (S1.card : ℂ) := by
    rw [hS1_eq]
    calc ∑ m ∈ S1, (stdWeightVal .liouville m : ℂ) * F m
        = ∑ m ∈ S1, (1 : ℂ) := Finset.sum_congr rfl fun m hm => by
            rw [hterm m, if_pos (Finset.mem_filter.mp hm).2]
      _ = (S1.card : ℂ) := by simp
  have hsum2 : ∑ m ∈ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m q₀),
      (stdWeightVal .liouville m : ℂ) * F m = (S1.card : ℂ) := by
    have hrew : ∑ m ∈ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m q₀),
        (stdWeightVal .liouville m : ℂ) * F m =
        ∑ m ∈ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m q₀),
          if m % q₀ = 1 then (1 : ℂ) else 0 :=
      Finset.sum_congr rfl fun m _ => hterm m
    rw [hrew, ← Finset.sum_filter]
    have hfilt : ((Finset.Icc 1 N).filter (fun m => Nat.Coprime m q₀)).filter (fun m => m % q₀ = 1) = S1 := by
      ext m
      simp only [Finset.mem_filter, S1, and_assoc]
      constructor
      · rintro ⟨hmI, _, hm1⟩; exact ⟨hmI, hm1⟩
      · rintro ⟨hmI, hm1⟩
        refine ⟨hmI, ?_, hm1⟩
        have hgcd : Nat.gcd m q₀ = Nat.gcd q₀ (m % q₀) := by
          rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
        rw [Nat.Coprime, hgcd, hm1, Nat.gcd_one_right]
    rw [hfilt]; simp
  have hdelta : deltaAP (stdWeightVal .liouville) F N q₀ 1 =
      (1 - ((Nat.totient q₀ : ℂ)⁻¹)) * (S1.card : ℂ) := by
    unfold deltaAP; rw [hsum1, hsum2]; ring
  -- Lower bound S1.card ≥ N / q₀ (since 1 + k * q₀ ∈ S1 for all k < N / q₀)
  have hcard_ge : N / q₀ ≤ S1.card := by
    let f : ℕ → ℕ := fun k => 1 + k * q₀
    have hinj : Set.InjOn f (Finset.range (N / q₀) : Set ℕ) := by
      intro k₁ _ k₂ _ heq
      dsimp only [f] at heq
      have hmul : k₁ * q₀ = k₂ * q₀ := by omega
      exact Nat.eq_of_mul_eq_mul_right hq_pos hmul
    have hmap : Finset.image f (Finset.range (N / q₀)) ⊆ S1 := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      have hk1 : k + 1 ≤ N / q₀ := hk
      have hmul_le : (k + 1) * q₀ ≤ N := by
        calc (k + 1) * q₀ ≤ (N / q₀) * q₀ := Nat.mul_le_mul_right q₀ hk1
          _ ≤ N := Nat.div_mul_le_self N q₀
      have hleN : 1 + k * q₀ ≤ N := by nlinarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_right 1 _, hleN⟩, ?_⟩
      dsimp only [f]
      rw [Nat.add_mul_mod_self_right, h1_mod]
    calc N / q₀ = (Finset.range (N / q₀)).card := (Finset.card_range _).symm
      _ = (Finset.image f (Finset.range (N / q₀))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ S1.card := Finset.card_le_card hmap
  have hcard_real : (N : ℝ) / (2 * (q₀ : ℝ)) ≤ (S1.card : ℝ) := by
    have hdiv_ge : N ≤ 2 * ((N / q₀) * q₀) := by
      have h1 : N < (N / q₀ + 1) * q₀ := by
        have := Nat.lt_div_mul_add hq_pos (a := N)
        linarith
      have h2 : 1 ≤ N / q₀ := by
        rw [Nat.le_div_iff_mul_le hq_pos]; omega
      nlinarith
    have hdiv_real : (N : ℝ) ≤ 2 * (S1.card : ℝ) * (q₀ : ℝ) := by
      have hle : (N / q₀) * q₀ ≤ S1.card * q₀ := Nat.mul_le_mul_right q₀ hcard_ge
      have : N ≤ 2 * (S1.card * q₀) := le_trans hdiv_ge (Nat.mul_le_mul_left 2 hle)
      exact_mod_cast (by linarith : N ≤ 2 * S1.card * q₀)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (q₀ : ℝ))]
    linarith
  have hphi_ge2 : (2 : ℝ) ≤ (Nat.totient q₀ : ℝ) := by
    rw [Nat.totient_prime hq₀]; exact_mod_cast (by omega : 2 ≤ q₀ - 1)
  have hfac_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - ((Nat.totient q₀ : ℂ)⁻¹)‖ := by
    have hreal : (1 : ℂ) - ((Nat.totient q₀ : ℂ)⁻¹) = (((1 : ℝ) - ((Nat.totient q₀ : ℝ)⁻¹) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
    have hinv_le : ((Nat.totient q₀ : ℝ)⁻¹) ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hpos : 0 ≤ 1 - ((Nat.totient q₀ : ℝ)⁻¹) := by linarith
    rw [abs_of_nonneg hpos]; linarith
  rw [hdelta, norm_mul, Complex.norm_natCast]
  have h1 : (1 / 2 : ℝ) * ((N : ℝ) / (2 * (q₀ : ℝ))) ≤
      ‖(1 : ℂ) - ((Nat.totient q₀ : ℂ)⁻¹)‖ * (S1.card : ℝ) :=
    mul_le_mul hfac_ge hcard_real (by positivity) (norm_nonneg _)
  have h2 : (1 / 2 : ℝ) * ((N : ℝ) / (2 * (q₀ : ℝ))) = (N : ℝ) / (4 * (q₀ : ℝ)) := by ring
  linarith

/- `spec3_frozen_false_liouville` was removed on 19 Dec by Duet E: it disproved Spec 3 for the old
`PolyDigitCell` (any `1`-bounded function). The frozen spec now uses the faithful polynomial digit cell
(Q11760), for which that counterexample is not a cell (R10786 `badCell_general_mod_q0_not_faithful`). -/

end B7SmoothModuliWire

#print axioms B7SmoothModuliWire.liouville_mod_indicator_deltaAP_lower
