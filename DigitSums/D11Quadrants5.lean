import Mathlib
import DigitSums.D11Quadrants4
import DigitSums.DivisorBound

/-!
# D11 (level 1/2 paper), §3/§5: Quadrants A and C wired into eq:E_all

Paper: `papers/D11-level-half/level_half.tex`, Lemmas `lem:quadA`, `lem:quadC`, Proposition
`prop:k2_universal` (eq:E_all), Lemma `lem:torus_2d`, Lemma `lem:j0_equi`. Work package A1.
Builds on `DigitSums.D11Quadrants4` (and through it `D11Quadrants3`, `D11Quadrants2`,
`D11Quadrants`, `D11Coupled`, `D11Params`, `ErdosTuran`, `ClassicalIneq`) and
`DigitSums.DivisorBound`, none edited.

Contents:
* Part 1. The divisor bound in the form `τ(Y) ≤ X^{0.01δ}` (`tau_le_rpow`, `tau_le_X001`), from
  `DigitSums.lemma_divisor`.
* Part 2. Lemma quadA (R4) and Lemma quadC (R3) on triples: the `(n, Y)` count with `Y ≥ D̃₂²`
  (`pair_count_R4`), the multiplicity transfer from pairs `(d₁, Y)` to triples
  (`fibre_card_le`, `triple_count_R4`), the density (`triple_density_R4`) and the paper's
  exponents (`quadA_R4_rpow`, `quadC_R3_rpow`).
* Part 3. Lemma quadC (R2) summed over `d₁` (`quadC_R2_rpow_sum`).
* Part 4. Lemma quadA (R2) on the paper's `𝒟`: `tau_smooth_le` (`τ(M) ≤ (log₂M + 1)^{ω(g)}` for
  `g`-smooth `M`), `K0_le`, `quadA_R2_density`.
* Part 5. Lemma quadA (R3) in powers of `X` (`R3_alg`, `quadA_R3_rpow`).
* Part 6. eq:E_all of Proposition `prop:k2_universal` for Quadrants A and C with every regime
  discharged (`E_all_quadA_wired`, `E_all_quadC_wired`); Quadrant B is
  `D11Quadrants4.E_all_quadB_smooth`.
* Part 7. Lemma `lem:torus_2d` on the off-diagonal tuples: `fibre_bad_count`,
  `torus_tuples_case_sum`, `torus_tuples_case_zero`, `torus_hE_tuples` (discharges the hypothesis
  `hE` of `D11Quadrants4.torus_2d_full`), `torus_eps_rpow`, `torus_2d_tuples` (bad set
  `≤ 1539κX^{-9.3795δ}|𝒯|`).
* Part 8. Lemma `lem:j0_equi` on the tuples: `j0_equi_tuples`, `j0_equi_rpow`.

No published theorem is taken as a hypothesis; what remains assumed is listed in each docstring
(large-`X` conditions, and in Parts 7–8 the fibre-size / multiplicity comparisons `κ`).
-/

namespace DigitSums
namespace D11Quadrants5

open Finset ComplexConjugate
open DigitSums.ErdosTuran DigitSums.D11 DigitSums.D11Quadrants DigitSums.D11Quadrants2
  DigitSums.D11Quadrants3 DigitSums.D11Quadrants4

/-! ## Part 1. The divisor bound `τ(Y) ≤ X^{0.01δ}` -/

/-- The constant `C(η) = (1 + 1/(η ln 2))^{2^{1/η}}` of `DigitSums.lemma_divisor`. -/
noncomputable def Cdiv (η : ℝ) : ℝ := (1 + 1 / (η * Real.log 2)) ^ ((2 : ℝ) ^ (1 / η))

lemma Cdiv_nonneg {η : ℝ} (hη : 0 < η) : 0 ≤ Cdiv η := by
  unfold Cdiv
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

/-- **The divisor bound in powers of `X`.** If `1 ≤ q ≤ X^a` and `C(η) ≤ X^b`, then
`τ(q) ≤ X^{b + aη}`. -/
theorem tau_le_rpow {q : ℕ} (hq : 1 ≤ q) {X a η b : ℝ} (hX : 1 ≤ X) (hη : 0 < η) (_ha : 0 ≤ a)
    (hqX : (q : ℝ) ≤ X ^ a) (hC : Cdiv η ≤ X ^ b) :
    (q.divisors.card : ℝ) ≤ X ^ (b + a * η) := by
  have hX0 : 0 < X := by linarith
  have h := lemma_divisor hη hq
  have hq0 : (0 : ℝ) ≤ q := by positivity
  calc (q.divisors.card : ℝ) ≤ Cdiv η * (q : ℝ) ^ η := h
    _ ≤ X ^ b * (X ^ a) ^ η := by
        apply mul_le_mul hC (Real.rpow_le_rpow hq0 hqX hη.le) (by positivity)
          (by positivity)
    _ = X ^ (b + a * η) := by rw [← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]

/-- **`r(Y) ≤ τ(Y) ≤ X^{0.01δ}`** (the paper's "`r(Y) ≪ X^{0.01δ}`" in Lemma `lem:quadA`(R4)): for
`1 ≤ Y ≤ X`, given the large-`X` condition `C(0.005δ) ≤ X^{0.005δ}`. -/
theorem tau_le_X001 {q : ℕ} (hq : 1 ≤ q) {X δ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ)
    (hqX : (q : ℝ) ≤ X) (hC : Cdiv (0.005 * δ) ≤ X ^ (0.005 * δ)) :
    (q.divisors.card : ℝ) ≤ X ^ (0.01 * δ) := by
  have h := tau_le_rpow hq hX (by positivity : (0 : ℝ) < 0.005 * δ) zero_le_one
    (by rw [Real.rpow_one]; exact hqX) hC
  rw [show 0.005 * δ + 1 * (0.005 * δ) = 0.01 * δ by ring] at h
  exact h

/-! ## Part 2. Lemma quadA (R4) and Lemma quadC (R3) on triples -/

open scoped Classical in
/-- **The `(n, Y)` count with `Y ≥ Y_lo`** (Lemma `lem:quadA`(R4), Lemma `lem:quadC`(R3)). As
`D11Quadrants.quadA_R4_count`, but with `Y ∈ [Y_lo, Y_m]` and the paper's condition
`ΔM < A D₁² Y_lo` (the paper: `Δ_A M₁' ≤ X^{-56δ}(D₁')²D̃₂² ≪ A d₁² Y` for `Y ∼ D̃₂²`).
`D11Quadrants.quadA_R4_count` assumes `ΔM < AD₁²` (it uses only `Y ≥ 1`), which fails in the
paper's range once `D̃₂ > X^{28δ}`; this version is the one that applies. -/
theorem pair_count_R4 (S₁ SY : Finset ℤ) (D₁ Ylo Ym A M Δ : ℝ) (hD : 0 < D₁) (hA : 0 < A)
    (hM : 0 < M) (hΔ : 0 ≤ Δ) (hS₁ : ∀ d ∈ S₁, D₁ ≤ d ∧ (d : ℝ) ≤ 2 * D₁)
    (hSY : ∀ y ∈ SY, Ylo ≤ y ∧ (y : ℝ) ≤ Ym) (hYlo : 0 < Ylo) (hYlom : Ylo ≤ Ym)
    (hn0 : Δ * M < A * D₁ ^ 2 * Ylo) :
    (((S₁ ×ˢ SY).filter fun p : ℤ × ℤ => nearInt Δ (A * (p.1 : ℝ) ^ 2 * p.2 / M)).card : ℝ) ≤
      S₁.card * ((4 * A * D₁ ^ 2 * Ym / M + Δ) * (2 * Δ * M / (A * D₁ ^ 2) + 1)) := by
  have hYm : 0 ≤ Ym := by linarith
  set Nn : ℕ := ⌊(4 * A * D₁ ^ 2 * Ym + Δ * M) / M⌋₊
  have hNn : (Nn : ℝ) ≤ 4 * A * D₁ ^ 2 * Ym / M + Δ := by
    have := Nat.floor_le (show (0 : ℝ) ≤ (4 * A * D₁ ^ 2 * Ym + Δ * M) / M by positivity)
    have e : (4 * A * D₁ ^ 2 * Ym + Δ * M) / M = 4 * A * D₁ ^ 2 * Ym / M + Δ := by field_simp
    linarith
  have hper : ∀ d ∈ S₁, ((SY.filter fun y : ℤ => nearInt Δ (A * (d : ℝ) ^ 2 * y / M)).card : ℝ) ≤
      (4 * A * D₁ ^ 2 * Ym / M + Δ) * (2 * Δ * M / (A * D₁ ^ 2) + 1) := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := hS₁ d hd
    have hdD : D₁ ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
    have hdD' : (d : ℝ) ^ 2 ≤ 4 * D₁ ^ 2 := by nlinarith
    have hc0 : 0 < A * (d : ℝ) ^ 2 := mul_pos hA (pow_pos (lt_of_lt_of_le hD hd1) 2)
    have hfilt : (SY.filter fun y : ℤ => nearInt Δ (A * (d : ℝ) ^ 2 * y / M)) =
        SY.filter fun y : ℤ => ∃ n : ℤ, |A * (d : ℝ) ^ 2 * y - n * M| ≤ Δ * M := by
      refine filter_congr fun y _ => ?_
      rw [← nearInt_div_iff _ _ _ hM, mul_div_cancel_right₀ _ hM.ne']
    rw [hfilt]
    have hrange : ∀ y ∈ SY, ∀ n : ℤ, |A * (d : ℝ) ^ 2 * y - n * M| ≤ Δ * M → 1 ≤ n ∧ n ≤ Nn := by
      intro y hy n hn
      obtain ⟨hy1, hy2⟩ := hSY y hy
      rw [abs_le] at hn
      have hlow : A * D₁ ^ 2 * Ylo ≤ A * (d : ℝ) ^ 2 * y := by
        have h1 : A * D₁ ^ 2 ≤ A * (d : ℝ) ^ 2 := by nlinarith
        have h2 : 0 ≤ A * D₁ ^ 2 := by positivity
        nlinarith
      constructor
      · have : (0 : ℝ) < n * M := by nlinarith
        have : (0 : ℝ) < n := pos_of_mul_pos_left this hM.le
        have : (0 : ℤ) < n := by exact_mod_cast this
        omega
      · have hup : A * (d : ℝ) ^ 2 * y ≤ 4 * A * D₁ ^ 2 * Ym := by
          have : (d : ℝ) ^ 2 * y ≤ 4 * D₁ ^ 2 * Ym := by
            have hy0 : (0 : ℝ) ≤ y := by linarith
            calc (d : ℝ) ^ 2 * y ≤ 4 * D₁ ^ 2 * y := mul_le_mul_of_nonneg_right hdD' hy0
              _ ≤ 4 * D₁ ^ 2 * Ym := mul_le_mul_of_nonneg_left hy2 (by positivity)
          nlinarith
        have h1 : (n : ℝ) * M ≤ 4 * A * D₁ ^ 2 * Ym + Δ * M := by linarith
        have h2 : (n : ℝ) ≤ (4 * A * D₁ ^ 2 * Ym + Δ * M) / M := by
          rw [le_div_iff₀ hM]; linarith
        have : (n : ℝ) < (Nn : ℝ) + 1 := lt_of_le_of_lt h2 (Nat.lt_floor_add_one _)
        have : (n : ℝ) < ((Nn : ℤ) : ℝ) + 1 := by exact_mod_cast this
        have : n < (Nn : ℤ) + 1 := by exact_mod_cast this
        omega
    have hc := card_near_multiple_le SY (fun y => A * (d : ℝ) ^ 2 * y) M (Δ * M) Nn
      (2 * (Δ * M) / (A * (d : ℝ) ^ 2) + 1) hrange (fun n _ _ =>
        card_lin_piece SY (A * (d : ℝ) ^ 2) (n * M) (Δ * M) hc0 (by positivity))
    have hpiece : 2 * (Δ * M) / (A * (d : ℝ) ^ 2) + 1 ≤ 2 * Δ * M / (A * D₁ ^ 2) + 1 := by
      have : 2 * (Δ * M) / (A * (d : ℝ) ^ 2) ≤ 2 * (Δ * M) / (A * D₁ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      linarith [show 2 * (Δ * M) / (A * D₁ ^ 2) = 2 * Δ * M / (A * D₁ ^ 2) by ring]
    calc _ ≤ (Nn : ℝ) * (2 * (Δ * M) / (A * (d : ℝ) ^ 2) + 1) := hc
      _ ≤ (4 * A * D₁ ^ 2 * Ym / M + Δ) * (2 * Δ * M / (A * D₁ ^ 2) + 1) :=
          mul_le_mul hNn hpiece (by positivity) (le_trans (Nat.cast_nonneg _) hNn)
  have hcp := card_pairs_le S₁ ((S₁ ×ˢ SY).filter fun p : ℤ × ℤ =>
      nearInt Δ (A * (p.1 : ℝ) ^ 2 * p.2 / M)) (fun i => {i})
    (fun i _ => SY.filter fun y : ℤ => nearInt Δ (A * (i : ℝ) ^ 2 * y / M))
    (fun x hx => by
      rw [mem_filter, mem_product] at hx
      exact ⟨x.1, hx.1.1, mem_singleton_self _, mem_filter.mpr ⟨hx.1.2, hx.2⟩⟩)
    (fun _ => 1) (fun _ => (4 * A * D₁ ^ 2 * Ym / M + Δ) * (2 * Δ * M / (A * D₁ ^ 2) + 1))
    (fun i _ => by positivity)
    (fun i _ => by simp) (fun i hi x hx => by
      rw [mem_singleton] at hx; subst hx; exact hper x hi)
  calc _ ≤ ∑ i ∈ S₁, (1 : ℝ) * ((4 * A * D₁ ^ 2 * Ym / M + Δ) *
        (2 * Δ * M / (A * D₁ ^ 2) + 1)) := hcp
    _ = _ := by rw [sum_const, nsmul_eq_mul, one_mul]

open scoped Classical in
/-- **The multiplicity `r(Y) ≤ τ(Y)`.** For `C ⊆ [1, ∞)`, the triples `(d₁, d̃₂, d̃₂')` of
`S₁ × C × C` with `(d₁, d̃₂d̃₂') = (d, Y)` number at most `τ(|Y|)`. -/
theorem fibre_card_le (S₁ C : Finset ℤ) (hC : ∀ y ∈ C, 1 ≤ y) (u : ℤ × ℤ) :
    ((S₁ ×ˢ (C ×ˢ C)).filter fun x => (x.1, x.2.1 * x.2.2) = u).card ≤
      (u.2.natAbs).divisors.card := by
  rcases Nat.eq_zero_or_pos u.2.natAbs with h0 | hpos
  · -- `Y = 0` is not a product of elements of `C`
    have : ((S₁ ×ˢ (C ×ˢ C)).filter fun x => (x.1, x.2.1 * x.2.2) = u) = ∅ := by
      rw [filter_eq_empty_iff]
      intro x hx he
      rw [mem_product, mem_product] at hx
      have h1 := hC _ hx.2.1; have h2 := hC _ hx.2.2
      have : x.2.1 * x.2.2 = u.2 := congrArg Prod.snd he
      have hu : u.2 = 0 := Int.natAbs_eq_zero.mp h0
      have : 0 < x.2.1 * x.2.2 := by positivity
      omega
    rw [this, card_empty]; exact Nat.zero_le _
  · refine card_le_card_of_injOn (fun x => x.2.1.natAbs) ?_ ?_
    · intro x hx
      simp only [coe_filter, Set.mem_setOf_eq, mem_product] at hx
      rw [mem_coe, Nat.mem_divisors]
      refine ⟨?_, Nat.pos_iff_ne_zero.mp hpos⟩
      have : x.2.1 * x.2.2 = u.2 := congrArg Prod.snd hx.2
      exact Int.natAbs_dvd_natAbs.mpr (Dvd.intro _ this)
    · intro x hx x' hx' hxx
      simp only [coe_filter, Set.mem_setOf_eq, mem_product] at hx hx'
      have h1 := hC _ hx.1.2.1; have h1' := hC _ hx'.1.2.1
      have e1 : x.2.1 = x'.2.1 := by
        simp only at hxx
        omega
      have ea : x.1 = x'.1 := (congrArg Prod.fst hx.2).trans (congrArg Prod.fst hx'.2).symm
      have eb : x.2.1 * x.2.2 = x'.2.1 * x'.2.2 :=
        (congrArg Prod.snd hx.2).trans (congrArg Prod.snd hx'.2).symm
      rw [e1] at eb
      have e2 : x.2.2 = x'.2.2 := mul_left_cancel₀ (by omega) eb
      exact Prod.ext ea (Prod.ext e1 e2)

open scoped Classical in
/-- **Lemma `lem:quadA`(R4) / Lemma `lem:quadC`(R3) on triples.** For `d₁ ∈ S₁ ⊆ [D₁, 2D₁]`,
`d̃₂, d̃₂' ∈ C ⊆ [D₂, 2D₂]` (`C ⊆ [1, ∞)`), `ΔM < A D₁² D₂²`, and `τ(Y) ≤ τ₀` for
`1 ≤ Y ≤ 4D₂²`:
`#{(d₁, d̃₂, d̃₂') : ‖A d₁² d̃₂ d̃₂'/M‖ ≤ Δ} ≤ τ₀ |S₁| (16AD₁²D₂²/M + Δ)(2ΔM/(AD₁²) + 1)`.
This is the paper's "summing `≤ 2Δ_A M₁'/(A(D₁')²) + 1` values of `Y` (with `r(Y) ≪ X^{0.01δ}`)
over `≤ 16A(D₁')²D̃₂²/M₁'` values of `n ≥ 1` and `d₁ ∼ D₁'`". -/
theorem triple_count_R4 (S₁ C : Finset ℤ) (D₁ D₂ τ₀ Δ : ℝ) (A M : ℤ) (hD₁ : 0 < D₁)
    (hD₂ : 0 < D₂) (hA : (0 : ℝ) < A) (hM : (0 : ℝ) < M) (hΔ : 0 ≤ Δ) (hτ₀ : 0 ≤ τ₀)
    (hS₁ : ∀ d ∈ S₁, D₁ ≤ d ∧ (d : ℝ) ≤ 2 * D₁) (hC : ∀ y ∈ C, D₂ ≤ y ∧ (y : ℝ) ≤ 2 * D₂)
    (hC1 : ∀ y ∈ C, 1 ≤ y) (hn0 : Δ * M < A * D₁ ^ 2 * D₂ ^ 2)
    (hτ : ∀ Y : ℕ, 1 ≤ Y → (Y : ℝ) ≤ 4 * D₂ ^ 2 → (Y.divisors.card : ℝ) ≤ τ₀) :
    (((S₁ ×ˢ (C ×ˢ C)).filter fun x =>
        nearInt Δ (((A * x.1 ^ 2 * x.2.1 * x.2.2 : ℤ) : ℝ) / M)).card : ℝ) ≤
      τ₀ * (S₁.card * ((4 * A * D₁ ^ 2 * (4 * D₂ ^ 2) / M + Δ) *
        (2 * Δ * M / (A * D₁ ^ 2) + 1))) := by
  set T := S₁ ×ˢ (C ×ˢ C)
  set φ : ℤ × ℤ × ℤ → ℤ × ℤ := fun x => (x.1, x.2.1 * x.2.2)
  set bad : ℤ × ℤ → Prop := fun u => nearInt Δ ((A : ℝ) * (u.1 : ℝ) ^ 2 * u.2 / M)
  set μ : ℕ := ⌊τ₀⌋₊
  have hfilt : (T.filter fun x => nearInt Δ (((A * x.1 ^ 2 * x.2.1 * x.2.2 : ℤ) : ℝ) / M)) =
      T.filter fun x => bad (φ x) := by
    refine filter_congr fun x _ => ?_
    simp only [bad, φ]
    rw [show (((A * x.1 ^ 2 * x.2.1 * x.2.2 : ℤ) : ℝ) / M) =
      (A : ℝ) * (x.1 : ℝ) ^ 2 * ((x.2.1 * x.2.2 : ℤ) : ℝ) / M by push_cast; ring]
  have hμ : ∀ u, (T.filter (fun x => φ x = u)).card ≤ μ := by
    intro u
    rcases (T.filter (fun x => φ x = u)).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · rw [he, card_empty]; exact Nat.zero_le _
    · refine le_trans (fibre_card_le S₁ C hC1 u) (Nat.le_floor ?_)
      rw [mem_filter, mem_product, mem_product] at hx
      have hu : x.2.1 * x.2.2 = u.2 := congrArg Prod.snd hx.2
      obtain ⟨a1, a2⟩ := hC _ hx.1.2.1
      obtain ⟨b1, b2⟩ := hC _ hx.1.2.2
      have p1 := hC1 _ hx.1.2.1; have p2 := hC1 _ hx.1.2.2
      have hpos : 0 < u.2 := by rw [← hu]; positivity
      have hnat : ((u.2.natAbs : ℕ) : ℝ) = (u.2 : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hpos)]
      apply hτ
      · omega
      · rw [hnat, ← hu]; push_cast
        have : (0 : ℝ) ≤ x.2.1 := by linarith
        have : (0 : ℝ) ≤ x.2.2 := by linarith
        nlinarith
  have hcomp := card_filter_comp_le T φ bad μ hμ
  set SY := (C ×ˢ C).image (fun p : ℤ × ℤ => p.1 * p.2)
  have hsub : (T.image φ).filter bad ⊆ (S₁ ×ˢ SY).filter bad := by
    intro u hu
    rw [mem_filter, mem_image] at hu
    obtain ⟨⟨x, hx, rfl⟩, hb⟩ := hu
    rw [mem_filter]
    refine ⟨?_, hb⟩
    rw [mem_product, mem_product] at hx
    rw [mem_product]
    exact ⟨hx.1, mem_image.mpr ⟨(x.2.1, x.2.2), mem_product.mpr hx.2, rfl⟩⟩
  have hSY : ∀ y ∈ SY, D₂ ^ 2 ≤ y ∧ (y : ℝ) ≤ 4 * D₂ ^ 2 := by
    intro y hy
    rw [mem_image] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    rw [mem_product] at hp
    obtain ⟨a1, a2⟩ := hC _ hp.1
    obtain ⟨b1, b2⟩ := hC _ hp.2
    push_cast
    constructor <;> nlinarith
  have hpair := pair_count_R4 S₁ SY D₁ (D₂ ^ 2) (4 * D₂ ^ 2) A M Δ hD₁ hA hM hΔ hS₁ hSY
    (by positivity) (by nlinarith) hn0
  have hμτ : (μ : ℝ) ≤ τ₀ := Nat.floor_le hτ₀
  rw [hfilt]
  calc ((T.filter fun x => bad (φ x)).card : ℝ) ≤ μ * (((T.image φ).filter bad).card : ℝ) := by
        exact_mod_cast hcomp
    _ ≤ μ * (((S₁ ×ˢ SY).filter bad).card : ℝ) := by
        gcongr
    _ ≤ τ₀ * (S₁.card * ((4 * A * D₁ ^ 2 * (4 * D₂ ^ 2) / M + Δ) *
        (2 * Δ * M / (A * D₁ ^ 2) + 1))) := by
        apply mul_le_mul hμτ hpair (by positivity) hτ₀

/-- The algebra of the (R4) density: with `u = AD₁²/M > 0` and `Δ/u ≤ D₂²`, `D₂ ≥ 1`,
`(16uD₂² + Δ)(2Δ/u + 1) ≤ (35Δ + 16u)D₂²`. -/
lemma R4_alg (A D₁ D₂ M Δ : ℝ) (hA : 0 < A) (hD₁ : 0 < D₁) (hD₂ : 1 ≤ D₂) (hM : 0 < M)
    (hΔ : 0 ≤ Δ) (hn0 : Δ * M ≤ A * D₁ ^ 2 * D₂ ^ 2) :
    (4 * A * D₁ ^ 2 * (4 * D₂ ^ 2) / M + Δ) * (2 * Δ * M / (A * D₁ ^ 2) + 1) ≤
      (35 * Δ + 16 * (A * D₁ ^ 2 / M)) * D₂ ^ 2 := by
  set u := A * D₁ ^ 2 / M with hu
  have hu0 : 0 < u := by positivity
  have e1 : 4 * A * D₁ ^ 2 * (4 * D₂ ^ 2) / M = 16 * u * D₂ ^ 2 := by rw [hu]; ring
  have e2 : 2 * Δ * M / (A * D₁ ^ 2) = 2 * (Δ / u) := by rw [hu]; field_simp
  have h3 : Δ / u ≤ D₂ ^ 2 := by
    rw [hu, div_div_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have h4 : 0 ≤ Δ / u := by positivity
  have hD2 : 1 ≤ D₂ ^ 2 := by nlinarith
  rw [e1, e2]
  have e3 : (16 * u * D₂ ^ 2 + Δ) * (2 * (Δ / u) + 1) =
      32 * D₂ ^ 2 * (u * (Δ / u)) + 16 * u * D₂ ^ 2 + 2 * Δ * (Δ / u) + Δ := by ring
  have e4 : u * (Δ / u) = Δ := by field_simp
  rw [e3, e4]
  nlinarith

open scoped Classical in
/-- **The (R4) density on triples.** Under the hypotheses of `triple_count_R4` (with
`ΔM ≤ AD₁²D₂²` strict), `D₂ ≥ 1` and `D₂ ≤ κ|C|`:
`|ℰ| ≤ τ₀κ²(35Δ + 16AD₁²/M)|S₁ × C × C|`, the paper's `≪_g X^{0.01δ}(Δ_A + A(D₁')²/M₁')`. -/
theorem triple_density_R4 (S₁ C : Finset ℤ) (D₁ D₂ τ₀ κ Δ : ℝ) (A M : ℤ) (hD₁ : 0 < D₁)
    (hD₂ : 1 ≤ D₂) (hA : (0 : ℝ) < A) (hM : (0 : ℝ) < M) (hΔ : 0 ≤ Δ) (hτ₀ : 0 ≤ τ₀)
    (hS₁ : ∀ d ∈ S₁, D₁ ≤ d ∧ (d : ℝ) ≤ 2 * D₁) (hC : ∀ y ∈ C, D₂ ≤ y ∧ (y : ℝ) ≤ 2 * D₂)
    (hC1 : ∀ y ∈ C, 1 ≤ y) (hn0 : Δ * M < A * D₁ ^ 2 * D₂ ^ 2)
    (hτ : ∀ Y : ℕ, 1 ≤ Y → (Y : ℝ) ≤ 4 * D₂ ^ 2 → (Y.divisors.card : ℝ) ≤ τ₀)
    (hκ : D₂ ≤ κ * C.card) :
    (((S₁ ×ˢ (C ×ˢ C)).filter fun x =>
        nearInt Δ (((A * x.1 ^ 2 * x.2.1 * x.2.2 : ℤ) : ℝ) / M)).card : ℝ) ≤
      τ₀ * κ ^ 2 * (35 * Δ + 16 * (A * D₁ ^ 2 / M)) * (S₁ ×ˢ (C ×ˢ C)).card := by
  have hcnt := triple_count_R4 S₁ C D₁ D₂ τ₀ Δ A M hD₁ (by linarith) hA hM hΔ hτ₀ hS₁ hC hC1
    hn0 hτ
  have halg := R4_alg A D₁ D₂ M Δ hA hD₁ hD₂ hM hΔ hn0.le
  have hcard : ((S₁ ×ˢ (C ×ˢ C)).card : ℝ) = S₁.card * (C.card * C.card) := by
    rw [card_product, card_product]; push_cast; ring
  have hκ2 : D₂ ^ 2 ≤ κ ^ 2 * (C.card : ℝ) ^ 2 := by
    have : 0 ≤ D₂ := by linarith
    calc D₂ ^ 2 ≤ (κ * C.card) ^ 2 := by gcongr
      _ = κ ^ 2 * (C.card : ℝ) ^ 2 := by ring
  have hs : (0 : ℝ) ≤ S₁.card := by positivity
  have hw : 0 ≤ 35 * Δ + 16 * (A * D₁ ^ 2 / M) := by positivity
  refine le_trans hcnt ?_
  rw [hcard]
  calc τ₀ * (S₁.card * ((4 * A * D₁ ^ 2 * (4 * D₂ ^ 2) / M + Δ) *
        (2 * Δ * M / (A * D₁ ^ 2) + 1)))
      ≤ τ₀ * (S₁.card * ((35 * Δ + 16 * (A * D₁ ^ 2 / M)) * D₂ ^ 2)) := by gcongr
    _ ≤ τ₀ * (S₁.card * ((35 * Δ + 16 * (A * D₁ ^ 2 / M)) * (κ ^ 2 * (C.card : ℝ) ^ 2))) := by
        gcongr
    _ = τ₀ * κ ^ 2 * (35 * Δ + 16 * (A * D₁ ^ 2 / M)) * (S₁.card * (C.card * C.card)) := by
        ring

/-! ### The paper's sets and exponents -/

/-- The set `𝒟 = {(d₁, d̃₂, d̃₂') : d₁ ∼ D₁', d̃₂, d̃₂' ∼ D̃₂, gcd(d₁d̃₂d̃₂', g) = 1}` of Quadrants A
and C (`∼` read as `[D, 2D)`), built from `D11Quadrants4.DB`. -/
def DAC (g D₁ D₂ : ℕ) : Finset (ℤ × ℤ × ℤ) := DB g D₁ ×ˢ (DB g D₂ ×ˢ DB g D₂)

lemma DB_bounds {g D : ℕ} {d : ℤ} (hd : d ∈ DB g D) : (D : ℝ) ≤ d ∧ (d : ℝ) ≤ 2 * D := by
  simp only [DB, mem_filter, mem_Ico] at hd
  constructor
  · exact_mod_cast hd.1.1
  · have : (d : ℝ) < (D : ℝ) + D := by exact_mod_cast hd.1.2
    linarith

lemma DB_one_le {g D : ℕ} (hD : 1 ≤ D) {d : ℤ} (hd : d ∈ DB g D) : 1 ≤ d := by
  simp only [DB, mem_filter, mem_Ico] at hd
  have : (1 : ℤ) ≤ D := by exact_mod_cast hD
  omega

lemma DB_gcd {g D : ℕ} {d : ℤ} (hd : d ∈ DB g D) : Int.gcd d g = 1 := by
  simp only [DB, mem_filter] at hd; exact hd.2

/-- Admissibility (`D11Quadrants4.AdmAC`) for the paper's `𝒟` and a `g`-smooth modulus. -/
lemma admAC_of_smooth (g D₁ D₂ k : ℕ) (A : ℤ) (M : ℕ) (hM2 : 2 ≤ M)
    (hcop : IsCoprime A (M : ℤ)) (hsm : (M : ℤ) ∣ (g : ℤ) ^ k) :
    AdmAC (DAC g D₁ D₂) A (M : ℤ) := by
  refine ⟨by exact_mod_cast hM2, hcop, fun x hx => ?_⟩
  simp only [DAC, mem_product] at hx
  exact ⟨coprime_of_smooth hsm (DB_gcd hx.1), coprime_of_smooth hsm (DB_gcd hx.2.1),
    coprime_of_smooth hsm (DB_gcd hx.2.2)⟩

open scoped Classical in
lemma EAC_DAC_eq (g D₁ D₂ : ℕ) (A M : ℤ) (Δ : ℝ) :
    EAC (DAC g D₁ D₂) A M Δ = (DB g D₁ ×ˢ (DB g D₂ ×ˢ DB g D₂)).filter fun x =>
      nearInt Δ (((A * x.1 ^ 2 * x.2.1 * x.2.2 : ℤ) : ℝ) / M) := by
  unfold EAC DAC; congr 1

/-- **The (R4)-type bound in powers of `X`**, generic in the exponent `e` of `AD₁²/M ≤ X^{-e}`.
For the paper's `𝒟` (`4g ≤ D₁, D₂`), `1 ≤ A`, `2 ≤ M ≤ X^{3δ}D₁²D₂²`, `X^{56δ} > 1`, `4D₂² ≤ X`,
`C(0.005δ) ≤ X^{0.005δ}`, `Δ = Δ_A = X^{-59δ}`, `e ≤ 59δ`:
`|ℰ_A^{AC}(M)| ≤ 459g² X^{0.01δ - e}|𝒟|`. -/
theorem R4_rpow_core (g D₁ D₂ : ℕ) (hg : 1 ≤ g) (hD₁g : 4 * g ≤ D₁) (hD₂g : 4 * g ≤ D₂)
    (A : ℤ) (hA1 : 1 ≤ A) (M : ℕ) (hM2 : 2 ≤ M) {X δ e : ℝ} (hX : 1 < X) (hδ : 0 < δ)
    (hMtop : (M : ℝ) ≤ X ^ (3 * δ) * D₁ ^ 2 * D₂ ^ 2) (hD₂X : 4 * (D₂ : ℝ) ^ 2 ≤ X)
    (hC : Cdiv (0.005 * δ) ≤ X ^ (0.005 * δ)) (he : e ≤ 59 * δ)
    (hu : (A : ℝ) * D₁ ^ 2 / M ≤ X ^ (-e)) :
    ((EAC (DAC g D₁ D₂) A M (X ^ (-59 * δ))).card : ℝ) ≤
      459 * (g : ℝ) ^ 2 * X ^ (0.01 * δ - e) * (DAC g D₁ D₂).card := by
  have hX0 : 0 < X := by linarith
  have xp : ∀ a b : ℝ, X ^ a * X ^ b = X ^ (a + b) := fun a b => (Real.rpow_add hX0 a b).symm
  have hD₁1 : 1 ≤ D₁ := by omega
  have hD₂1 : 1 ≤ D₂ := by omega
  have hD₁r : (0 : ℝ) < D₁ := by exact_mod_cast hD₁1
  have hD₂r : (1 : ℝ) ≤ D₂ := by exact_mod_cast hD₂1
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have hMr : (0 : ℝ) < ((M : ℤ) : ℝ) := by push_cast; exact_mod_cast (by omega : 0 < M)
  have hMc : ((M : ℤ) : ℝ) = (M : ℝ) := Int.cast_natCast M
  have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hn0 : X ^ (-59 * δ) * ((M : ℤ) : ℝ) < A * (D₁ : ℝ) ^ 2 * (D₂ : ℝ) ^ 2 := by
    rw [hMc]
    have hlt : X ^ (-56 * δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hX (by linarith)
    have hP : (0 : ℝ) < (D₁ : ℝ) ^ 2 * (D₂ : ℝ) ^ 2 := by positivity
    calc X ^ (-59 * δ) * (M : ℝ) ≤ X ^ (-59 * δ) * (X ^ (3 * δ) * D₁ ^ 2 * D₂ ^ 2) := by gcongr
      _ = X ^ (-56 * δ) * ((D₁ : ℝ) ^ 2 * (D₂ : ℝ) ^ 2) := by
          rw [show X ^ (3 * δ) * (D₁ : ℝ) ^ 2 * D₂ ^ 2 = X ^ (3 * δ) * (D₁ ^ 2 * D₂ ^ 2) by ring,
            ← mul_assoc, xp]; ring_nf
      _ < 1 * ((D₁ : ℝ) ^ 2 * (D₂ : ℝ) ^ 2) := by gcongr
      _ ≤ A * (D₁ : ℝ) ^ 2 * (D₂ : ℝ) ^ 2 := by nlinarith
  have hτ : ∀ Y : ℕ, 1 ≤ Y → (Y : ℝ) ≤ 4 * (D₂ : ℝ) ^ 2 →
      (Y.divisors.card : ℝ) ≤ X ^ (0.01 * δ) :=
    fun Y hY hYD => tau_le_X001 hY hX.le hδ (le_trans hYD hD₂X) hC
  have hκ : (D₂ : ℝ) ≤ (3 * g) * (DB g D₂).card := card_DB_ge g D₂ hg hD₂g
  have key := triple_density_R4 (DB g D₁) (DB g D₂) D₁ D₂ (X ^ (0.01 * δ)) (3 * g)
    (X ^ (-59 * δ)) A M hD₁r hD₂r (by exact_mod_cast (by omega : (0 : ℤ) < A)) hMr
    (by positivity) (by positivity) (fun d hd => DB_bounds hd) (fun d hd => DB_bounds hd)
    (fun d hd => DB_one_le hD₂1 hd) hn0 hτ hκ
  rw [EAC_DAC_eq]
  refine le_trans key ?_
  rw [hMc]
  have hΔe : X ^ (-59 * δ) ≤ X ^ (-e) := Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)
  have hw : 35 * X ^ (-59 * δ) + 16 * ((A : ℝ) * D₁ ^ 2 / M) ≤ 51 * X ^ (-e) := by linarith
  have hcard : (0 : ℝ) ≤ ((DB g D₁ ×ˢ (DB g D₂ ×ˢ DB g D₂)).card : ℝ) := by positivity
  change X ^ (0.01 * δ) * (3 * (g : ℝ)) ^ 2 * (35 * X ^ (-59 * δ) + 16 * ((A : ℝ) * D₁ ^ 2 / M)) *
      ((DB g D₁ ×ˢ (DB g D₂ ×ˢ DB g D₂)).card : ℝ) ≤
    459 * (g : ℝ) ^ 2 * X ^ (0.01 * δ - e) * ((DB g D₁ ×ˢ (DB g D₂ ×ˢ DB g D₂)).card : ℝ)
  have hsplit : X ^ (0.01 * δ - e) = X ^ (0.01 * δ) * X ^ (-e) := by rw [xp]; ring_nf
  rw [hsplit]
  calc X ^ (0.01 * δ) * (3 * (g : ℝ)) ^ 2 * (35 * X ^ (-59 * δ) + 16 * ((A : ℝ) * D₁ ^ 2 / M)) *
        ((DB g D₁ ×ˢ (DB g D₂ ×ˢ DB g D₂)).card : ℝ)
      ≤ X ^ (0.01 * δ) * (3 * (g : ℝ)) ^ 2 * (51 * X ^ (-e)) *
        ((DB g D₁ ×ˢ (DB g D₂ ×ˢ DB g D₂)).card : ℝ) := by gcongr
    _ = _ := by ring

/-- **Lemma `lem:quadA`(R4) in the paper's exponents** (Paper: D11 §3, Lemma `lem:quadA`(R4)). For
the paper's `𝒟`, `1 ≤ A ≤ X^{3.001δ}`, `D̃₂ ≥ X^{23.9995δ}`, and
`D₁'²D̃₂²X^{-5δ} ≤ M₁' ≤ X^{3δ}D₁'²D̃₂²` (the paper's upper end `g^{3W}(D₁')²D̃₂²`, `g^{3W} ≤ X^{3δ}`),
with the large-`X` conditions `X > 1`, `4D̃₂² ≤ X`, `C(0.005δ) ≤ X^{0.005δ}`:
`|ℰ_A^{AC}(M₁')| ≤ 459g² X^{-39.988δ}|𝒟|` (the paper: `≪_g X^{-39.98δ}`). -/
theorem quadA_R4_rpow (g D₁ D₂ : ℕ) (hg : 1 ≤ g) (hD₁g : 4 * g ≤ D₁) (hD₂g : 4 * g ≤ D₂)
    (A : ℤ) (hA1 : 1 ≤ A) (M : ℕ) (hM2 : 2 ≤ M) {X δ : ℝ} (hX : 1 < X) (hδ : 0 < δ)
    (hAX : (A : ℝ) ≤ X ^ (3.001 * δ)) (hD₂X0 : X ^ (23.9995 * δ) ≤ D₂)
    (hMlo : (D₁ : ℝ) ^ 2 * D₂ ^ 2 * X ^ (-5 * δ) ≤ M)
    (hMtop : (M : ℝ) ≤ X ^ (3 * δ) * D₁ ^ 2 * D₂ ^ 2) (hD₂X : 4 * (D₂ : ℝ) ^ 2 ≤ X)
    (hC : Cdiv (0.005 * δ) ≤ X ^ (0.005 * δ)) :
    ((EAC (DAC g D₁ D₂) A M (X ^ (-59 * δ))).card : ℝ) ≤
      459 * (g : ℝ) ^ 2 * X ^ (-39.988 * δ) * (DAC g D₁ D₂).card := by
  have hX0 : 0 < X := by linarith
  have xp : ∀ a b : ℝ, X ^ a * X ^ b = X ^ (a + b) := fun a b => (Real.rpow_add hX0 a b).symm
  have hD₁r : (0 : ℝ) < D₁ := by exact_mod_cast (by omega : 0 < D₁)
  have hD₂r : (0 : ℝ) < D₂ := by exact_mod_cast (by omega : 0 < D₂)
  have hMr : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hu : (A : ℝ) * D₁ ^ 2 / M ≤ X ^ (-(39.998 * δ)) := by
    rw [div_le_iff₀ hMr]
    have h1 : X ^ (47.999 * δ) ≤ (D₂ : ℝ) ^ 2 := by
      calc X ^ (47.999 * δ) = (X ^ (23.9995 * δ)) ^ 2 := by
            rw [rpow_pow_nat hX0]; push_cast; ring_nf
        _ ≤ (D₂ : ℝ) ^ 2 := by gcongr
    calc (A : ℝ) * D₁ ^ 2 ≤ X ^ (3.001 * δ) * D₁ ^ 2 := by gcongr
      _ = X ^ (-(39.998 * δ)) * (D₁ ^ 2 * X ^ (47.999 * δ) * X ^ (-5 * δ)) := by
          rw [show X ^ (-(39.998 * δ)) * ((D₁ : ℝ) ^ 2 * X ^ (47.999 * δ) * X ^ (-5 * δ)) =
            (X ^ (-(39.998 * δ)) * X ^ (47.999 * δ) * X ^ (-5 * δ)) * D₁ ^ 2 by ring, xp, xp]
          ring_nf
      _ ≤ X ^ (-(39.998 * δ)) * (D₁ ^ 2 * D₂ ^ 2 * X ^ (-5 * δ)) := by gcongr
      _ ≤ X ^ (-(39.998 * δ)) * M := by gcongr
  have := R4_rpow_core g D₁ D₂ hg hD₁g hD₂g A hA1 M hM2 hX hδ hMtop hD₂X hC (by linarith) hu
  rw [show 0.01 * δ - 39.998 * δ = -39.988 * δ by ring] at this
  exact this

/-- **Lemma `lem:quadC`(R3) in the paper's exponents** (Paper: D11 §3, Lemma `lem:quadC`(R3)). For
the paper's `𝒟`, `1 ≤ A ≤ X^{3.001δ}`, `D₁' ≤ X^{11δ}`, `D̃₂ ≥ X^{38.9995δ}`, and
`D̃₂²X^{-5δ} ≤ M₁' ≤ X^{3δ}D₁'²D̃₂²`, with the large-`X` conditions of `quadA_R4_rpow`:
`|ℰ_A^{AC}(M₁')| ≤ 459g² X^{-47.988δ}|𝒟|` (the paper: `≪ X^{-47δ}`). -/
theorem quadC_R3_rpow (g D₁ D₂ : ℕ) (hg : 1 ≤ g) (hD₁g : 4 * g ≤ D₁) (hD₂g : 4 * g ≤ D₂)
    (A : ℤ) (hA1 : 1 ≤ A) (M : ℕ) (hM2 : 2 ≤ M) {X δ : ℝ} (hX : 1 < X) (hδ : 0 < δ)
    (hAX : (A : ℝ) ≤ X ^ (3.001 * δ)) (hD₁X : (D₁ : ℝ) ≤ X ^ (11 * δ))
    (hD₂X0 : X ^ (38.9995 * δ) ≤ D₂) (hMlo : (D₂ : ℝ) ^ 2 * X ^ (-5 * δ) ≤ M)
    (hMtop : (M : ℝ) ≤ X ^ (3 * δ) * D₁ ^ 2 * D₂ ^ 2) (hD₂X : 4 * (D₂ : ℝ) ^ 2 ≤ X)
    (hC : Cdiv (0.005 * δ) ≤ X ^ (0.005 * δ)) :
    ((EAC (DAC g D₁ D₂) A M (X ^ (-59 * δ))).card : ℝ) ≤
      459 * (g : ℝ) ^ 2 * X ^ (-47.988 * δ) * (DAC g D₁ D₂).card := by
  have hX0 : 0 < X := by linarith
  have xp : ∀ a b : ℝ, X ^ a * X ^ b = X ^ (a + b) := fun a b => (Real.rpow_add hX0 a b).symm
  have hD₁r : (0 : ℝ) < D₁ := by exact_mod_cast (by omega : 0 < D₁)
  have hMr : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hu : (A : ℝ) * D₁ ^ 2 / M ≤ X ^ (-(47.998 * δ)) := by
    rw [div_le_iff₀ hMr]
    have h1 : X ^ (77.999 * δ) ≤ (D₂ : ℝ) ^ 2 := by
      calc X ^ (77.999 * δ) = (X ^ (38.9995 * δ)) ^ 2 := by
            rw [rpow_pow_nat hX0]; push_cast; ring_nf
        _ ≤ (D₂ : ℝ) ^ 2 := by gcongr
    have h2 : (D₁ : ℝ) ^ 2 ≤ X ^ (22 * δ) := by
      calc (D₁ : ℝ) ^ 2 ≤ (X ^ (11 * δ)) ^ 2 := by gcongr
        _ = X ^ (22 * δ) := by rw [rpow_pow_nat hX0]; push_cast; ring_nf
    calc (A : ℝ) * D₁ ^ 2 ≤ X ^ (3.001 * δ) * X ^ (22 * δ) := by gcongr
      _ = X ^ (-(47.998 * δ)) * (X ^ (77.999 * δ) * X ^ (-5 * δ)) := by
          rw [xp, xp, xp]; ring_nf
      _ ≤ X ^ (-(47.998 * δ)) * (D₂ ^ 2 * X ^ (-5 * δ)) := by gcongr
      _ ≤ X ^ (-(47.998 * δ)) * M := by gcongr
  have := R4_rpow_core g D₁ D₂ hg hD₁g hD₂g A hA1 M hM2 hX hδ hMtop hD₂X hC (by linarith) hu
  rw [show 0.01 * δ - 47.998 * δ = -47.988 * δ by ring] at this
  exact this

/-! ## Part 3. Lemma quadC (R2) summed over `d₁` -/

open scoped Classical in
lemma card_filter_product {α β : Type*} (S : Finset α) (T : Finset β) (P : α × β → Prop) :
    (((S ×ˢ T).filter P).card : ℝ) = ∑ s ∈ S, ((T.filter fun t => P (s, t)).card : ℝ) := by
  rw [card_filter, sum_product]
  push_cast
  refine sum_congr rfl fun s _ => ?_
  rw [card_filter]; push_cast; rfl

open scoped Classical in
/-- **Lemma `lem:quadC`(R2) on all of `𝒟`, in the paper's exponents** (Paper: D11 §3, Lemma
`lem:quadC`(R2)). `D11Quadrants3.quadC_R2_single` for each `d₁` (with `a₀ = A d₁²`, coprime to
`M` because `M` is `g`-smooth), summed over `d₁ ∈ 𝒟₁`. For the paper's `𝒟` (`4g ≤ D̃₂`),
`Q = X^{5δ}` with `H ≤ Q ≤ H + 1`, `Δ = Δ_A = X^{-59δ}`, `X^{5δ} ≤ D̃₂` and the paper's (R2) range
`gX^{10δ} ≤ M₁' ≤ D̃₂²X^{-5δ}`:
`|ℰ_A^{AC}(M₁')| ≤ X^{-5δ}(10 + 18g²τ(g)(4 + 2 log M₁')(1 + log H))|𝒟|`,
the paper's `≪_g X^{-5δ}(log X)²`. -/
theorem quadC_R2_rpow_sum (g D₁ D₂ k : ℕ) (hg : 1 ≤ g) (hD₂g : 4 * g ≤ D₂) (A : ℤ)
    (M H : ℕ) (hM : 1 ≤ M) (hH : 1 ≤ H) (hcop : IsCoprime A (M : ℤ))
    (hsm : (M : ℤ) ∣ (g : ℤ) ^ k) {X δ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ)
    (hHQ : (H : ℝ) ≤ X ^ (5 * δ)) (hQH : X ^ (5 * δ) ≤ H + 1) (hQD : X ^ (5 * δ) ≤ D₂)
    (hMlo : (g : ℝ) * X ^ (10 * δ) ≤ M) (hMhi : (M : ℝ) ≤ (D₂ : ℝ) ^ 2 * X ^ (-5 * δ)) :
    ((EAC (DAC g D₁ D₂) A M (X ^ (-59 * δ))).card : ℝ) ≤
      X ^ (-5 * δ) * (10 + 18 * (g : ℝ) ^ 2 * g.divisors.card * (4 + 2 * Real.log M) *
        (1 + Real.log H)) * (DAC g D₁ D₂).card := by
  have hX0 : 0 < X := by linarith
  have xp : ∀ a b : ℝ, X ^ a * X ^ b = X ^ (a + b) := fun a b => (Real.rpow_add hX0 a b).symm
  have hD₂1 : 1 ≤ D₂ := by omega
  set Q := X ^ (5 * δ) with hQ
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hX (by linarith)
  have hQ0 : 0 < Q := by linarith
  have hQ2 : Q ^ 2 = X ^ (10 * δ) := by rw [hQ, rpow_pow_nat hX0]; push_cast; ring_nf
  have hΔ : X ^ (-59 * δ) ≤ 1 / Q := by
    rw [hQ, one_div, ← Real.rpow_neg hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hQM : (g : ℝ) * Q ^ 2 ≤ M := by rw [hQ2]; exact hMlo
  have hMN : (M : ℝ) * Q ≤ (D₂ : ℝ) ^ 2 := by
    calc (M : ℝ) * Q ≤ (D₂ : ℝ) ^ 2 * X ^ (-5 * δ) * Q := by gcongr
      _ = (D₂ : ℝ) ^ 2 * (X ^ (-5 * δ) * X ^ (5 * δ)) := by rw [hQ]; ring
      _ = (D₂ : ℝ) ^ 2 := by rw [xp]; norm_num
  set C := DB g D₂ with hCdef
  set V : ℝ := ((C ×ˢ C).card : ℝ) * (10 / Q) +
    2 * ((g.divisors.card : ℝ) * ((D₂ : ℝ) ^ 2 * ((4 + 2 * Real.log M) / Q))) * (1 + Real.log H)
  have hper : ∀ d ∈ DB g D₁, (((C ×ˢ C).filter fun p : ℤ × ℤ =>
      nearInt (X ^ (-59 * δ)) (((A * (d, p).1 ^ 2 * (d, p).2.1 * (d, p).2.2 : ℤ) : ℝ) /
        ((M : ℤ) : ℝ))).card : ℝ) ≤ V := by
    intro d hd
    have hcop' : IsCoprime (A * d ^ 2) (M : ℤ) :=
      IsCoprime.mul_left hcop ((coprime_of_smooth hsm (DB_gcd hd)).pow_left)
    have key := quadC_R2_single g hg (A * d ^ 2) (D₂ : ℤ) (D₂ : ℤ) M D₂ H hM hD₂1 hH hcop' C
      (filter_subset _ _) (X ^ (-59 * δ)) Q (by positivity) hQ1 hHQ hQM hQD hMN
    have hft := first_terms_le H hQ0 hΔ hQH
    have heq : ((C ×ˢ C).filter fun p : ℤ × ℤ =>
        nearInt (X ^ (-59 * δ)) (((A * (d, p).1 ^ 2 * (d, p).2.1 * (d, p).2.2 : ℤ) : ℝ) /
          ((M : ℤ) : ℝ))) = ((C ×ˢ (Ico (D₂ : ℤ) (D₂ + D₂)).filter (fun d => Int.gcd d g = 1)).filter
          fun p : ℤ × ℤ => nearInt (X ^ (-59 * δ)) (((A * d ^ 2 * p.1 * p.2 : ℤ) : ℝ) / M)) := by
      refine filter_congr fun p _ => ?_
      simp only [Int.cast_natCast]
    rw [heq]
    refine le_trans key ?_
    have hC2 : (C ×ˢ (Ico (D₂ : ℤ) (D₂ + D₂)).filter (fun d => Int.gcd d g = 1)) = C ×ˢ C := rfl
    rw [hC2]
    have := mul_le_mul_of_nonneg_left hft (show (0 : ℝ) ≤ ((C ×ˢ C).card : ℝ) by positivity)
    simp only [V]; linarith
  rw [EAC_DAC_eq, card_filter_product]
  have hsum : ∑ d ∈ DB g D₁, (((C ×ˢ C).filter fun p : ℤ × ℤ =>
      nearInt (X ^ (-59 * δ)) (((A * (d, p).1 ^ 2 * (d, p).2.1 * (d, p).2.2 : ℤ) : ℝ) /
        ((M : ℤ) : ℝ))).card : ℝ) ≤ (DB g D₁).card * V := by
    calc _ ≤ ∑ _d ∈ DB g D₁, V := sum_le_sum hper
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  refine le_trans hsum ?_
  have hκ : (D₂ : ℝ) ≤ (3 * g) * C.card := card_DB_ge g D₂ hg hD₂g
  have hκ2 : (D₂ : ℝ) ^ 2 ≤ 9 * (g : ℝ) ^ 2 * ((C.card : ℝ) * C.card) := by
    have : (0 : ℝ) ≤ D₂ := by positivity
    calc (D₂ : ℝ) ^ 2 ≤ ((3 * g) * C.card) ^ 2 := by gcongr
      _ = 9 * (g : ℝ) ^ 2 * ((C.card : ℝ) * C.card) := by ring
  have hcard : ((DAC g D₁ D₂).card : ℝ) = (DB g D₁).card * ((C.card : ℝ) * C.card) := by
    simp only [DAC, card_product]; push_cast; ring
  have hCC : ((C ×ˢ C).card : ℝ) = (C.card : ℝ) * C.card := by
    rw [card_product]; push_cast; ring
  rw [hcard]
  have hlogM : 0 ≤ 4 + 2 * Real.log M := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ M by exact_mod_cast hM); linarith
  have hlogH : 0 ≤ 1 + Real.log H := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ H by exact_mod_cast hH); linarith
  have hQinv : X ^ (-5 * δ) = 1 / Q := by
    rw [hQ, one_div, ← Real.rpow_neg hX0.le]; ring_nf
  rw [hQinv]
  simp only [V, hCC]
  have hs : (0 : ℝ) ≤ (DB g D₁).card := by positivity
  have hτ : (0 : ℝ) ≤ g.divisors.card := by positivity
  have hcc : (0 : ℝ) ≤ (C.card : ℝ) * C.card := by positivity
  have h2 : 2 * ((g.divisors.card : ℝ) * ((D₂ : ℝ) ^ 2 * ((4 + 2 * Real.log M) / Q))) *
      (1 + Real.log H) ≤ 2 * ((g.divisors.card : ℝ) * ((9 * (g : ℝ) ^ 2 * ((C.card : ℝ) * C.card)) *
        ((4 + 2 * Real.log M) / Q))) * (1 + Real.log H) := by gcongr
  calc (DB g D₁).card * ((C.card : ℝ) * C.card * (10 / Q) +
        2 * ((g.divisors.card : ℝ) * ((D₂ : ℝ) ^ 2 * ((4 + 2 * Real.log M) / Q))) *
          (1 + Real.log H))
      ≤ (DB g D₁).card * ((C.card : ℝ) * C.card * (10 / Q) +
        2 * ((g.divisors.card : ℝ) * ((9 * (g : ℝ) ^ 2 * ((C.card : ℝ) * C.card)) *
          ((4 + 2 * Real.log M) / Q))) * (1 + Real.log H)) := by gcongr
    _ = 1 / Q * (10 + 18 * (g : ℝ) ^ 2 * g.divisors.card * (4 + 2 * Real.log M) *
        (1 + Real.log H)) * ((DB g D₁).card * ((C.card : ℝ) * C.card)) := by
        field_simp; ring

/-! ## Part 4. Lemma quadA (R2) on the paper's `𝒟`, with the `τ(M₁')` and log conversions -/

/-- **`τ(M₁') ≤ (log₂ M₁' + 1)^{ω(g)}` for `g`-smooth `M₁'`** (the paper: "`τ(M₁') ≤ (log X)^{ω(g)}`
for `g`-smooth `M₁' ≤ X^{O(1)}`"). -/
theorem tau_smooth_le {g M k : ℕ} (hg : 1 ≤ g) (hM : 1 ≤ M) (hsm : M ∣ g ^ k) :
    M.divisors.card ≤ (Nat.log 2 M + 1) ^ g.primeFactors.card := by
  have hM0 : M ≠ 0 := by omega
  rw [Nat.card_divisors hM0]
  have hfac : ∀ p ∈ M.primeFactors, M.factorization p + 1 ≤ Nat.log 2 M + 1 := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have h1 : p ^ M.factorization p ≤ M := Nat.ordProj_le p hM0
    have h2 : 2 ^ M.factorization p ≤ p ^ M.factorization p := Nat.pow_le_pow_left hp2 _
    have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (le_trans h2 h1)
    omega
  have hsub : M.primeFactors ⊆ g.primeFactors := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have : M = 1 := Nat.dvd_one.mp (by simpa using hsm)
      subst this; simp
    · have := Nat.primeFactors_mono hsm (pow_ne_zero _ (by omega))
      rwa [Nat.primeFactors_pow g (by omega)] at this
  calc ∏ p ∈ M.primeFactors, (M.factorization p + 1)
      ≤ (Nat.log 2 M + 1) ^ M.primeFactors.card := prod_le_pow_card _ _ _ hfac
    _ ≤ (Nat.log 2 M + 1) ^ g.primeFactors.card :=
        Nat.pow_le_pow_right (by omega) (card_le_card hsub)

/-- `log₂ M + 1 ≤ 2 + 2 log M` and `1 + log M ≤ 2 + 2 log M`. -/
lemma natlog_le (M : ℕ) (hM : 1 ≤ M) : ((Nat.log 2 M : ℕ) : ℝ) + 1 ≤ 2 + 2 * Real.log M := by
  have hM0 : M ≠ 0 := by omega
  have h1 : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 hM0
  have h2 : ((Nat.log 2 M : ℕ) : ℝ) * Real.log 2 ≤ Real.log M := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
  have hl := Real.log_two_gt_d9
  have hlM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hn : (0 : ℝ) ≤ (Nat.log 2 M : ℕ) := by positivity
  nlinarith

/-- `K₀(M) = 9 + 12τ(M) + 4τ(M)(1 + log M) + 2(1 + log M) ≤ 27Λ^{ω(g)+1}`, `Λ = 2 + 2 log M`, for
`g`-smooth `M`. -/
theorem K0_le {g M k : ℕ} (hg : 1 ≤ g) (hM : 1 ≤ M) (hsm : M ∣ g ^ k) :
    9 + 12 * (M.divisors.card : ℝ) + 4 * M.divisors.card * (1 + Real.log M) +
      2 * (1 + Real.log M) ≤ 27 * (2 + 2 * Real.log M) ^ (g.primeFactors.card + 1) := by
  set Λ := 2 + 2 * Real.log M
  set ω := g.primeFactors.card
  have hlM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hΛ1 : 1 ≤ Λ := by simp only [Λ]; linarith
  have hτ : (M.divisors.card : ℝ) ≤ Λ ^ ω := by
    have h := tau_smooth_le hg hM hsm
    have h' : (M.divisors.card : ℝ) ≤ (((Nat.log 2 M : ℕ) : ℝ) + 1) ^ ω := by exact_mod_cast h
    exact le_trans h' (pow_le_pow_left₀ (by positivity) (natlog_le M hM) ω)
  have h1 : 1 + Real.log M ≤ Λ := by simp only [Λ]; linarith
  have hp : Λ ^ ω ≤ Λ ^ (ω + 1) := pow_le_pow_right₀ hΛ1 (by omega)
  have hp1 : 1 ≤ Λ ^ ω := one_le_pow₀ hΛ1
  have hp2 : Λ ≤ Λ ^ (ω + 1) := by
    calc Λ = Λ ^ 1 := (pow_one Λ).symm
      _ ≤ Λ ^ (ω + 1) := pow_le_pow_right₀ hΛ1 (by omega)
  have hτ0 : (0 : ℝ) ≤ M.divisors.card := by positivity
  have e : Λ ^ (ω + 1) = Λ ^ ω * Λ := pow_succ Λ ω
  have h4 : 4 * (M.divisors.card : ℝ) * (1 + Real.log M) ≤ 4 * Λ ^ (ω + 1) := by
    rw [e]
    have : (M.divisors.card : ℝ) * (1 + Real.log M) ≤ Λ ^ ω * Λ :=
      mul_le_mul hτ h1 (by linarith) (by positivity)
    linarith
  nlinarith

open scoped Classical in
/-- **Lemma `lem:quadA`(R2) on the paper's `𝒟`, density form** (Paper: D11 §3, Lemma `lem:quadA`(R2)).
`D11Quadrants3.quadA_R2_rpow` with `C₁ = 𝒟₁`, `C₂ = 𝒟₂` and `|𝒟| ≥ D₁'D̃₂²/(27g³)` (`card_DB_ge`,
`4g ≤ D₁', D̃₂`). Hypotheses (the paper's Quadrant A and (R2) range): `D₁' ≥ X^{10δ}` (paper
`X^{11δ}`), `D̃₂ ≥ X^{7.5δ}` (paper `X^{23.9995δ}`), `M₁' ≥ X^{15δ}` (paper `X^{18.001δ}`),
`M₁' X^{10δ} ≤ D₁'D̃₂²`, `H ≤ X^{5δ} ≤ H + 1`:
`|ℰ_A^{AC}(M₁')| ≤ X^{-5δ}(10 + 108g³(1 + log 2D̃₂)√K₀(M₁')(1 + log H))|𝒟|`. -/
theorem quadA_R2_density (g D₁ D₂ : ℕ) (hg : 1 ≤ g) (hD₁g : 4 * g ≤ D₁) (hD₂g : 4 * g ≤ D₂)
    (A : ℤ) (M H : ℕ) (hM : 1 ≤ M) (hH : 1 ≤ H) (hcop : IsCoprime A (M : ℤ))
    {X δ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) (hHQ : (H : ℝ) ≤ X ^ (5 * δ))
    (hQH : X ^ (5 * δ) ≤ H + 1) (hN₁ : X ^ (10 * δ) ≤ D₁) (hMlo : X ^ (15 * δ) ≤ M)
    (hN₂ : X ^ (7.5 * δ) ≤ D₂) (hMhi : (M : ℝ) * X ^ (10 * δ) ≤ D₁ * D₂ ^ 2) :
    ((EAC (DAC g D₁ D₂) A M (X ^ (-59 * δ))).card : ℝ) ≤
      X ^ (-5 * δ) * (10 + 108 * (g : ℝ) ^ 3 * (1 + Real.log (2 * D₂)) *
        Real.sqrt (9 + 12 * M.divisors.card + 4 * M.divisors.card * (1 + Real.log M) +
          2 * (1 + Real.log M)) * (1 + Real.log H)) * (DAC g D₁ D₂).card := by
  have hX0 : 0 < X := by linarith
  have hD₂1 : 1 ≤ D₂ := by omega
  have key := quadA_R2_rpow (D₁ : ℤ) D₁ (DB g D₁) (filter_subset _ _) D₂ D₂ (DB g D₂)
    (filter_subset _ _) hD₂1 le_rfl A M H hM hH hcop hX hδ hHQ hQH hN₁ hMlo hN₂ hMhi
  have heq : EAC (DAC g D₁ D₂) A M (X ^ (-59 * δ)) =
      ((DB g D₁ ×ˢ (DB g D₂ ×ˢ DB g D₂)).filter fun p : ℤ × (ℤ × ℤ) =>
        nearInt (X ^ (-59 * δ)) (((A * p.1 ^ 2 * (p.2.1 * p.2.2) : ℤ) : ℝ) / M)) := by
    rw [EAC_DAC_eq]
    refine filter_congr fun p _ => ?_
    rw [show A * p.1 ^ 2 * p.2.1 * p.2.2 = A * p.1 ^ 2 * (p.2.1 * p.2.2) by ring,
      Int.cast_natCast]
  rw [heq]
  refine le_trans key ?_
  set C₁ := DB g D₁
  set C := DB g D₂
  have hcard : ((DAC g D₁ D₂).card : ℝ) = C₁.card * ((C.card : ℝ) * C.card) := by
    simp only [DAC, card_product]; push_cast; ring
  have hcard' : ((C₁ ×ˢ (C ×ˢ C)).card : ℝ) = C₁.card * ((C.card : ℝ) * C.card) := by
    simp only [card_product]; push_cast; ring
  have hκ1 : (D₁ : ℝ) ≤ (3 * g) * C₁.card := card_DB_ge g D₁ hg hD₁g
  have hκ2 : (D₂ : ℝ) ≤ (3 * g) * C.card := card_DB_ge g D₂ hg hD₂g
  have hvol : (D₁ : ℝ) * D₂ * (2 * D₂) ≤ 54 * (g : ℝ) ^ 3 * (C₁.card * ((C.card : ℝ) * C.card)) := by
    have h0 : (0 : ℝ) ≤ D₁ := by positivity
    have h0' : (0 : ℝ) ≤ D₂ := by positivity
    calc (D₁ : ℝ) * D₂ * (2 * D₂) = 2 * ((D₁ : ℝ) * (D₂ * D₂)) := by ring
      _ ≤ 2 * (((3 * g) * C₁.card) * (((3 * g) * C.card) * ((3 * g) * C.card))) := by gcongr
      _ = 54 * (g : ℝ) ^ 3 * (C₁.card * ((C.card : ℝ) * C.card)) := by ring
  rw [hcard', hcard]
  have hK : ((D₂ + D₂ : ℕ) : ℝ) = 2 * D₂ := by push_cast; ring
  rw [hK]
  set K₀ := Real.sqrt (9 + 12 * M.divisors.card + 4 * M.divisors.card * (1 + Real.log M) +
    2 * (1 + Real.log M))
  have hK₀ : 0 ≤ K₀ := Real.sqrt_nonneg _
  have hl2 : 0 ≤ 1 + Real.log (2 * (D₂ : ℝ)) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * D₂ by
      have : (1 : ℝ) ≤ D₂ := by exact_mod_cast hD₂1
      linarith)
    linarith
  have hlH : 0 ≤ 1 + Real.log H := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ H by exact_mod_cast hH); linarith
  have hQ0 : 0 < X ^ (5 * δ) := by positivity
  have hQinv : X ^ (-5 * δ) = 1 / X ^ (5 * δ) := by
    rw [one_div, ← Real.rpow_neg hX0.le]; ring_nf
  rw [hQinv]
  set V := C₁.card * ((C.card : ℝ) * C.card)
  have hV : 0 ≤ V := by positivity
  have hw : 0 ≤ (1 + Real.log (2 * (D₂ : ℝ))) * K₀ * (1 + Real.log H) := by positivity
  calc V * (10 / X ^ (5 * δ)) + 2 * ((D₁ : ℝ) * D₂ / X ^ (5 * δ) *
        (2 * D₂ * (1 + Real.log (2 * D₂)) * K₀)) * (1 + Real.log H)
      = 1 / X ^ (5 * δ) * (10 * V + 2 * ((D₁ : ℝ) * D₂ * (2 * D₂)) *
          ((1 + Real.log (2 * (D₂ : ℝ))) * K₀ * (1 + Real.log H))) := by
        field_simp
    _ ≤ 1 / X ^ (5 * δ) * (10 * V + 2 * (54 * (g : ℝ) ^ 3 * V) *
          ((1 + Real.log (2 * (D₂ : ℝ))) * K₀ * (1 + Real.log H))) := by gcongr
    _ = _ := by ring

/-! ## Part 5. Lemma quadA (R3) in powers of `X` -/

/-- The algebra of quadA (R3): the Weyl bound `B` of `D11Quadrants3.quadA_R3_count` against
`D₁'D̃₂²`, from the four ratios `HAD₁'D̃₂/M ≤ x`, `1/D₁' ≤ x`, `H/D̃₂ ≤ x`, `M/(D₁'²D̃₂²) ≤ x`
(the paper's terms `D₁'D̃₂H_ℰA/M₁'`, `1/D₁'`, `1/D̃₂`, `M₁'/(D₁'²D̃₂²)`). -/
lemma R3_alg (D₁ D₂ A M H g τ x ℓ L : ℝ) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hA : 1 ≤ A) (hM : 0 < M)
    (hH : 0 ≤ H) (hg : 1 ≤ g) (hτ : 0 ≤ τ) (hx : 0 ≤ x) (hℓ : 0 ≤ ℓ) (hℓL : ℓ ≤ L)
    (h1 : H * A * D₁ * D₂ ≤ x * M) (h2 : 1 ≤ x * D₁) (h3 : H ≤ x * D₂)
    (h4 : M ≤ x * (D₁ ^ 2 * D₂ ^ 2)) :
    D₂ * (τ * ((H * A * g * (D₂ + D₂) / M) * ((D₁ + D₁) ^ 2 - D₁ ^ 2) + 3) *
      (2 * D₂ + (1 / (2 * (A * D₂ / M) * D₁)) * (1 + ℓ))) ≤
      x * (τ * g * (18 + 5 * (1 + L))) * (D₁ * D₂ ^ 2) := by
  have hA0 : 0 < A := by linarith
  set T := (H * A * g * (D₂ + D₂) / M) * ((D₁ + D₁) ^ 2 - D₁ ^ 2)
  set U := 1 / (2 * (A * D₂ / M) * D₁)
  have eT : T = 6 * g * D₁ * (H * A * D₁ * D₂ / M) := by simp only [T]; field_simp; ring
  have eTU : D₂ * T * U = 3 * g * H * D₁ * D₂ := by simp only [T, U]; field_simp; ring
  have eU : D₂ * U = M / (2 * A * D₁) := by simp only [U]; field_simp
  have e : D₂ * (τ * (T + 3) * (2 * D₂ + U * (1 + ℓ))) =
      τ * (D₂ * T * (2 * D₂) + (D₂ * T * U) * (1 + ℓ) + 6 * D₂ ^ 2 + 3 * (D₂ * U) * (1 + ℓ)) := by
    ring
  rw [e, eTU, eU, eT]
  have r1 : H * A * D₁ * D₂ / M ≤ x := by rw [div_le_iff₀ hM]; linarith
  have hr0 : 0 ≤ H * A * D₁ * D₂ / M := by positivity
  have t1 : D₂ * (6 * g * D₁ * (H * A * D₁ * D₂ / M)) * (2 * D₂) ≤ 12 * g * x * (D₁ * D₂ ^ 2) := by
    have : D₂ * (6 * g * D₁ * (H * A * D₁ * D₂ / M)) * (2 * D₂) =
      12 * g * (D₁ * D₂ ^ 2) * (H * A * D₁ * D₂ / M) := by ring
    rw [this]
    have : 0 ≤ 12 * g * (D₁ * D₂ ^ 2) := by positivity
    nlinarith
  have hl1 : 1 + ℓ ≤ 1 + L := by linarith
  have hl0 : 0 ≤ 1 + ℓ := by linarith
  have t2 : 3 * g * H * D₁ * D₂ * (1 + ℓ) ≤ 3 * g * x * (D₁ * D₂ ^ 2) * (1 + L) := by
    have : 3 * g * H * D₁ * D₂ ≤ 3 * g * x * (D₁ * D₂ ^ 2) := by
      have : 0 ≤ 3 * g * D₁ * D₂ := by positivity
      nlinarith
    exact mul_le_mul this hl1 hl0 (by positivity)
  have t3 : 6 * D₂ ^ 2 ≤ 6 * x * (D₁ * D₂ ^ 2) := by
    have : 0 ≤ D₂ ^ 2 := by positivity
    nlinarith
  have t4 : 3 * (M / (2 * A * D₁)) * (1 + ℓ) ≤ 1.5 * x * (D₁ * D₂ ^ 2) * (1 + L) := by
    have : M / (2 * A * D₁) ≤ x * (D₁ * D₂ ^ 2) / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : x * (D₁ ^ 2 * D₂ ^ 2) ≤ x * (D₁ * D₂ ^ 2) / 2 * (2 * A * D₁) := by
        have e2 : x * (D₁ * D₂ ^ 2) / 2 * (2 * A * D₁) = A * (x * (D₁ ^ 2 * D₂ ^ 2)) := by ring
        rw [e2]
        have : 0 ≤ x * (D₁ ^ 2 * D₂ ^ 2) := by positivity
        nlinarith
      linarith
    have h0 : 0 ≤ M / (2 * A * D₁) := by positivity
    calc 3 * (M / (2 * A * D₁)) * (1 + ℓ) ≤ 3 * (x * (D₁ * D₂ ^ 2) / 2) * (1 + L) := by
          gcongr
      _ = 1.5 * x * (D₁ * D₂ ^ 2) * (1 + L) := by ring
  have hV : 0 ≤ x * (D₁ * D₂ ^ 2) := by positivity
  have hL : 0 ≤ 1 + L := by linarith
  have hgx : x * (D₁ * D₂ ^ 2) ≤ g * (x * (D₁ * D₂ ^ 2)) := le_mul_of_one_le_left hV hg
  have hfin : 12 * g * x * (D₁ * D₂ ^ 2) + 3 * g * x * (D₁ * D₂ ^ 2) * (1 + L) +
      6 * x * (D₁ * D₂ ^ 2) + 1.5 * x * (D₁ * D₂ ^ 2) * (1 + L) ≤
      x * (g * (18 + 5 * (1 + L))) * (D₁ * D₂ ^ 2) := by
    have e3 : x * (g * (18 + 5 * (1 + L))) * (D₁ * D₂ ^ 2) =
      18 * (g * (x * (D₁ * D₂ ^ 2))) + 5 * (g * (x * (D₁ * D₂ ^ 2))) * (1 + L) := by ring
    rw [e3]
    have : (x * (D₁ * D₂ ^ 2)) * (1 + L) ≤ (g * (x * (D₁ * D₂ ^ 2))) * (1 + L) :=
      mul_le_mul_of_nonneg_right hgx hL
    nlinarith
  calc τ * (D₂ * (6 * g * D₁ * (H * A * D₁ * D₂ / M)) * (2 * D₂) + 3 * g * H * D₁ * D₂ * (1 + ℓ) +
        6 * D₂ ^ 2 + 3 * (M / (2 * A * D₁)) * (1 + ℓ))
      ≤ τ * (12 * g * x * (D₁ * D₂ ^ 2) + 3 * g * x * (D₁ * D₂ ^ 2) * (1 + L) +
        6 * x * (D₁ * D₂ ^ 2) + 1.5 * x * (D₁ * D₂ ^ 2) * (1 + L)) := by
        gcongr
    _ ≤ τ * (x * (g * (18 + 5 * (1 + L))) * (D₁ * D₂ ^ 2)) := by gcongr
    _ = x * (τ * g * (18 + 5 * (1 + L))) * (D₁ * D₂ ^ 2) := by ring

open scoped Classical in
/-- **Lemma `lem:quadA`(R3) in the paper's exponents** (Paper: D11 §3, Lemma `lem:quadA`(R3)).
`D11Quadrants3.quadA_R3_count` on the paper's `𝒟` (`4g ≤ D₁', D̃₂`), converted with `R3_alg` and
`|𝒟| ≥ D₁'D̃₂²/(27g³)`. Hypotheses: Quadrant A (`D₁' ≥ X^{11δ}`, `D̃₂ ≥ X^{23.9995δ}`),
`1 ≤ A ≤ X^{3.001δ}`, the (R3) range `D₁'D̃₂X^{13.001δ} ≤ M₁' ≤ D₁'²D̃₂²X^{-5δ}`,
`H ≤ X^{5δ} ≤ H + 1`, and the large-`X` condition `8g ≤ X^{5δ}` (the paper's `θ₁ < 1/4`):
`|ℰ_A^{AC}(M₁')| ≤ X^{-5δ}(10 + 54g⁴τ(g)(23 + 5 log M₁')(1 + log H))|𝒟|`, the paper's
`≪_g X^{-5δ}(log X)²`. -/
theorem quadA_R3_rpow (g D₁ D₂ : ℕ) (hg : 1 ≤ g) (hD₁g : 4 * g ≤ D₁) (hD₂g : 4 * g ≤ D₂)
    (A : ℤ) (hA1 : 1 ≤ A) (M H : ℕ) (hM : 1 ≤ M) (hH : 1 ≤ H) {X δ : ℝ} (hX : 1 ≤ X)
    (hδ : 0 < δ) (hAX : (A : ℝ) ≤ X ^ (3.001 * δ)) (hHQ : (H : ℝ) ≤ X ^ (5 * δ))
    (hQH : X ^ (5 * δ) ≤ H + 1) (hD₁X : X ^ (11 * δ) ≤ D₁) (hD₂X : X ^ (23.9995 * δ) ≤ D₂)
    (hMlo : (D₁ : ℝ) * D₂ * X ^ (13.001 * δ) ≤ M)
    (hMhi : (M : ℝ) ≤ (D₁ : ℝ) ^ 2 * D₂ ^ 2 * X ^ (-5 * δ))
    (hXg : 8 * (g : ℝ) ≤ X ^ (5 * δ)) :
    ((EAC (DAC g D₁ D₂) A M (X ^ (-59 * δ))).card : ℝ) ≤
      X ^ (-5 * δ) * (10 + 54 * (g : ℝ) ^ 4 * g.divisors.card * (23 + 5 * Real.log M) *
        (1 + Real.log H)) * (DAC g D₁ D₂).card := by
  have hX0 : 0 < X := by linarith
  have xp : ∀ a b : ℝ, X ^ a * X ^ b = X ^ (a + b) := fun a b => (Real.rpow_add hX0 a b).symm
  have hD₁1 : 1 ≤ D₁ := by omega
  have hD₂1 : 1 ≤ D₂ := by omega
  have hD₁r : (0 : ℝ) < D₁ := by exact_mod_cast hD₁1
  have hD₂r : (0 : ℝ) < D₂ := by exact_mod_cast hD₂1
  have hD₁r1 : (1 : ℝ) ≤ D₁ := by exact_mod_cast hD₁1
  have hD₂r1 : (1 : ℝ) ≤ D₂ := by exact_mod_cast hD₂1
  have hAr : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hgr : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hHr : (0 : ℝ) ≤ H := by positivity
  set x := X ^ (-5 * δ) with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hxQ : x * X ^ (5 * δ) = 1 := by rw [hxdef, xp]; norm_num
  -- the four ratios
  have h1 : (H : ℝ) * A * D₁ * D₂ ≤ x * M := by
    calc (H : ℝ) * A * D₁ * D₂ ≤ X ^ (5 * δ) * X ^ (3.001 * δ) * D₁ * D₂ := by gcongr
      _ = x * (D₁ * D₂ * X ^ (13.001 * δ)) := by
          rw [xp, show x * ((D₁ : ℝ) * D₂ * X ^ (13.001 * δ)) =
            (x * X ^ (13.001 * δ)) * (D₁ * D₂) by ring, hxdef, xp]; ring_nf
      _ ≤ x * M := by gcongr
  have h2 : 1 ≤ x * D₁ := by
    calc (1 : ℝ) = x * X ^ (5 * δ) := hxQ.symm
      _ ≤ x * X ^ (11 * δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) hx0
      _ ≤ x * D₁ := by gcongr
  have h3 : (H : ℝ) ≤ x * D₂ := by
    calc (H : ℝ) ≤ X ^ (5 * δ) := hHQ
      _ = x * X ^ (10 * δ) := by rw [hxdef, xp]; ring_nf
      _ ≤ x * X ^ (23.9995 * δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) hx0
      _ ≤ x * D₂ := by gcongr
  have h4 : (M : ℝ) ≤ x * ((D₁ : ℝ) ^ 2 * D₂ ^ 2) := by rw [hxdef]; linarith
  have hθ : 4 * (((H * A : ℝ)) * g * ((D₂ : ℝ) + D₂) / M) * D₁ ≤ 1 := by
    have e : 4 * (((H : ℝ) * A) * g * ((D₂ : ℝ) + D₂) / M) * D₁ =
        8 * g * ((H : ℝ) * A * D₁ * D₂ / M) := by field_simp; ring
    rw [e]
    have r1 : (H : ℝ) * A * D₁ * D₂ / M ≤ x := by rw [div_le_iff₀ hMr]; linarith
    calc 8 * (g : ℝ) * ((H : ℝ) * A * D₁ * D₂ / M) ≤ 8 * g * x := by gcongr
      _ ≤ X ^ (5 * δ) * x := by gcongr
      _ = 1 := by rw [mul_comm]; exact hxQ
  have key := quadA_R3_count g hg D₁ D₁ hD₁1 (DB g D₁) (filter_subset _ _) D₂ D₂ hD₂1 A hA1 M H
    hM hH (X ^ (-59 * δ)) (by positivity) hθ
  have heq : EAC (DAC g D₁ D₂) A M (X ^ (-59 * δ)) =
      ((DB g D₁ ×ˢ (DB g D₂ ×ˢ DB g D₂)).filter fun p : ℤ × (ℤ × ℤ) =>
        nearInt (X ^ (-59 * δ)) (((A * p.1 ^ 2 * (p.2.1 * p.2.2) : ℤ) : ℝ) / M)) := by
    rw [EAC_DAC_eq]
    refine filter_congr fun p _ => ?_
    rw [show A * p.1 ^ 2 * p.2.1 * p.2.2 = A * p.1 ^ 2 * (p.2.1 * p.2.2) by ring,
      Int.cast_natCast]
  rw [heq]
  refine le_trans key ?_
  -- the log
  set ℓ := Real.log (1 / (4 * ((A : ℝ) * D₂ / M) * D₁))
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hℓ0 : 0 ≤ ℓ := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity), one_mul]
    have : 4 * ((A : ℝ) * D₂ / M) * D₁ = 4 * ((H : ℝ) * A * D₁ * D₂ / M) / H := by
      have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
      field_simp
    have r1 : (H : ℝ) * A * D₁ * D₂ / M ≤ x := by rw [div_le_iff₀ hMr]; linarith
    have hx1 : 8 * x ≤ 1 := by
      calc 8 * x ≤ 8 * g * x := by nlinarith
        _ ≤ X ^ (5 * δ) * x := by gcongr
        _ = 1 := by rw [mul_comm]; exact hxQ
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    rw [this, div_le_iff₀ (by linarith)]
    nlinarith
  have hℓL : ℓ ≤ Real.log M := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 4 * ((A : ℝ) * D₂ / M) * D₁ * M := by
      have e : 4 * ((A : ℝ) * D₂ / M) * D₁ * M = 4 * A * D₂ * D₁ := by field_simp
      rw [e]
      have a1 : (1 : ℝ) ≤ A * D₂ := one_le_mul_of_one_le_of_one_le hAr hD₂r1
      have a2 : (1 : ℝ) ≤ A * D₂ * D₁ := one_le_mul_of_one_le_of_one_le a1 hD₁r1
      linarith
    linarith [mul_comm (4 * ((A : ℝ) * D₂ / M) * D₁) (M : ℝ)]
  have halg := R3_alg D₁ D₂ A M H g g.divisors.card x ℓ (Real.log M) hD₁r hD₂r hAr hMr hHr hgr
    (by positivity) hx0 hℓ0 hℓL h1 h2 h3 h4
  have hΔQ : X ^ (-59 * δ) ≤ 1 / X ^ (5 * δ) := by
    rw [one_div, ← Real.rpow_neg hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hft := first_terms_le H (by positivity : (0 : ℝ) < X ^ (5 * δ)) hΔQ hQH
  have hCD : (Ico (D₂ : ℤ) (D₂ + D₂)).filter (fun d => Int.gcd d g = 1) = DB g D₂ := rfl
  rw [hCD]
  set C₁ := DB g D₁
  set C := DB g D₂
  have hcard : ((DAC g D₁ D₂).card : ℝ) = C₁.card * ((C.card : ℝ) * C.card) := by
    simp only [DAC, card_product]; push_cast; ring
  have hcard' : ((C₁ ×ˢ (C ×ˢ C)).card : ℝ) = C₁.card * ((C.card : ℝ) * C.card) := by
    simp only [card_product]; push_cast; ring
  have hκ1 : (D₁ : ℝ) ≤ (3 * g) * C₁.card := card_DB_ge g D₁ hg hD₁g
  have hκ2 : (D₂ : ℝ) ≤ (3 * g) * C.card := card_DB_ge g D₂ hg hD₂g
  have hvol : (D₁ : ℝ) * D₂ ^ 2 ≤ 27 * (g : ℝ) ^ 3 * (C₁.card * ((C.card : ℝ) * C.card)) := by
    have h0 : (0 : ℝ) ≤ D₁ := by positivity
    have h0' : (0 : ℝ) ≤ D₂ := by positivity
    calc (D₁ : ℝ) * D₂ ^ 2 = (D₁ : ℝ) * (D₂ * D₂) := by ring
      _ ≤ ((3 * g) * C₁.card) * (((3 * g) * C.card) * ((3 * g) * C.card)) := by gcongr
      _ = 27 * (g : ℝ) ^ 3 * (C₁.card * ((C.card : ℝ) * C.card)) := by ring
  rw [hcard', hcard]
  set V := C₁.card * ((C.card : ℝ) * C.card)
  have hV : 0 ≤ V := by positivity
  have hlH : 0 ≤ 1 + Real.log H := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ H by exact_mod_cast hH); linarith
  have hxinv : x = (X ^ (5 * δ))⁻¹ := by rw [hxdef, ← Real.rpow_neg hX0.le]; ring_nf
  have hx10 : 10 / X ^ (5 * δ) = 10 * x := by rw [hxinv]; ring
  rw [hx10] at hft
  have s1 := mul_le_mul_of_nonneg_left hft hV
  have s2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left halg (by norm_num : (0 : ℝ) ≤ 2))
    hlH
  have hW : 0 ≤ x * ((g.divisors.card : ℝ) * g * (18 + 5 * (1 + Real.log M))) := by positivity
  have s3 : 2 * (x * ((g.divisors.card : ℝ) * g * (18 + 5 * (1 + Real.log M))) *
      ((D₁ : ℝ) * D₂ ^ 2)) * (1 + Real.log H) ≤
      2 * (x * ((g.divisors.card : ℝ) * g * (18 + 5 * (1 + Real.log M))) *
        (27 * (g : ℝ) ^ 3 * V)) * (1 + Real.log H) := by
    apply mul_le_mul_of_nonneg_right _ hlH
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul_of_nonneg_left hvol hW
  have s4 : V * (10 * x) + 2 * (x * ((g.divisors.card : ℝ) * g * (18 + 5 * (1 + Real.log M))) *
        (27 * (g : ℝ) ^ 3 * V)) * (1 + Real.log H) =
      x * (10 + 54 * (g : ℝ) ^ 4 * g.divisors.card * (23 + 5 * Real.log M) *
        (1 + Real.log H)) * V := by ring
  linarith

/-! ## Part 6. eq:E_all for Quadrants A and C, wired to the Lean-checked regime bounds -/

lemma dens_le_of_log {X δ c₂ a n : ℝ} (hX : 1 ≤ X) (ha : a ≤ X ^ c₂) (hn : 0 ≤ n) :
    X ^ (-5 * δ) * a * n ≤ X ^ (-5 * δ + c₂) * n := by
  have hX0 : 0 < X := by linarith
  rw [Real.rpow_add hX0]
  have : 0 ≤ X ^ (-5 * δ) := by positivity
  gcongr

lemma dens_le_of_pow {X δ c₂ e K n : ℝ} (hX : 1 ≤ X) (hc₂ : 0 ≤ c₂) (hK : K ≤ X ^ (e - 5 * δ))
    (hn : 0 ≤ n) : K * X ^ (-e) * n ≤ X ^ (-5 * δ + c₂) * n := by
  have hX0 : 0 < X := by linarith
  apply mul_le_mul_of_nonneg_right _ hn
  calc K * X ^ (-e) ≤ X ^ (e - 5 * δ) * X ^ (-e) := by gcongr
    _ = X ^ (-5 * δ) := by rw [← Real.rpow_add hX0]; ring_nf
    _ ≤ X ^ (-5 * δ + c₂) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)

/-- **eq:E_all for Quadrant A, wired** (Paper: D11 §3, Proposition `prop:k2_universal`, eq:E_all,
Quadrant A). For the paper's `𝒟` and an index set `I` of choices `(j, S, m', h')` with multipliers
`1 ≤ A_i ≤ X^{3.001δ}` and `g`-smooth moduli `2 ≤ M_i ≤ min(X^{3δ}D₁'²D̃₂², X)` coprime to `A_i`,
`|I| ≤ X^{3δ+c₁}`, `c₁ + c₂ ≤ 0.009δ`: `|ℰ_all| ≤ X^{-1.99δ}|𝒟|`. All four regimes are the
Lean-checked bounds: (R1) `D11Quadrants.R1_empty` (inside `quadA_assembled`), (R2)
`quadA_R2_density` with `K0_le`, (R3) `quadA_R3_rpow`, (R4) `quadA_R4_rpow`. What is assumed:
Quadrant A (`D₁' ≥ X^{11δ}`, `D̃₂ ≥ X^{23.9995δ}`, `4g ≤ D₁', D̃₂`), `H ≤ X^{5δ} ≤ H + 1`, and the
large-`X` conditions `h2`, `hD₂X`, `hC`, `hXg`, `h459`, `hlog2`, `hlog3` (the last two say
`(log X)^{O_g(1)} ≤ X^{c₂}` with explicit polynomials in `log X`). -/
theorem E_all_quadA_wired {ι : Type*} (I : Finset ι) (g D₁ D₂ H k : ℕ) (hg : 1 ≤ g)
    (hD₁g : 4 * g ≤ D₁) (hD₂g : 4 * g ≤ D₂) (hH : 1 ≤ H) (Aof : ι → ℤ) (Mof : ι → ℕ)
    {X δ c₁ c₂ : ℝ} (hX : 1 < X) (hδ : 0 < δ) (hc : c₁ + c₂ ≤ 0.009 * δ) (hc₂ : 0 ≤ c₂)
    (hI : (I.card : ℝ) ≤ X ^ (3 * δ + c₁))
    (hA1 : ∀ i ∈ I, 1 ≤ Aof i) (hAX : ∀ i ∈ I, (Aof i : ℝ) ≤ X ^ (3.001 * δ))
    (hM2 : ∀ i ∈ I, 2 ≤ Mof i) (hcop : ∀ i ∈ I, IsCoprime (Aof i) (Mof i : ℤ))
    (hsm : ∀ i ∈ I, (Mof i : ℤ) ∣ (g : ℤ) ^ k)
    (hMtop : ∀ i ∈ I, (Mof i : ℝ) ≤ X ^ (3 * δ) * D₁ ^ 2 * D₂ ^ 2)
    (hMX : ∀ i ∈ I, (Mof i : ℝ) ≤ X)
    (hD₁X : X ^ (11 * δ) ≤ D₁) (hD₂X0 : X ^ (23.9995 * δ) ≤ D₂)
    (hHQ : (H : ℝ) ≤ X ^ (5 * δ)) (hQH : X ^ (5 * δ) ≤ H + 1)
    (h2 : 2 ≤ X ^ (40.999 * δ)) (hD₂X : 4 * (D₂ : ℝ) ^ 2 ≤ X)
    (hC : Cdiv (0.005 * δ) ≤ X ^ (0.005 * δ)) (hXg : 8 * (g : ℝ) ≤ X ^ (5 * δ))
    (h459 : 459 * (g : ℝ) ^ 2 ≤ X ^ (34.988 * δ))
    (hlog2 : 10 + 108 * (g : ℝ) ^ 3 * (1 + Real.log (2 * D₂)) *
      Real.sqrt (27 * (2 + 2 * Real.log X) ^ (g.primeFactors.card + 1)) * (1 + Real.log H) ≤ X ^ c₂)
    (hlog3 : 10 + 54 * (g : ℝ) ^ 4 * g.divisors.card * (23 + 5 * Real.log X) *
      (1 + Real.log H) ≤ X ^ c₂) :
    ((I.biUnion fun i => EAC (DAC g D₁ D₂) (Aof i) (Mof i) (X ^ (-59 * δ))).card : ℝ) ≤
      X ^ (-1.99 * δ) * (DAC g D₁ D₂).card := by
  classical
  have hX1 : 1 ≤ X := hX.le
  have hX0 : 0 < X := by linarith
  have xp : ∀ a b : ℝ, X ^ a * X ^ b = X ^ (a + b) := fun a b => (Real.rpow_add hX0 a b).symm
  have hD₁r : (0 : ℝ) < D₁ := by exact_mod_cast (by omega : 0 < D₁)
  have hn : (0 : ℝ) ≤ (DAC g D₁ D₂).card := by positivity
  have hlH : 0 ≤ 1 + Real.log H := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ H by exact_mod_cast hH); linarith
  refine E_all_union_rpow I (DAC g D₁ D₂) _ hX1 hδ hc hI fun i hi => ?_
  have hMc : ∀ M : ℕ, ((M : ℤ) : ℝ) = (M : ℝ) := fun M => Int.cast_natCast M
  have hMi1 : 1 ≤ Mof i := by have := hM2 i hi; omega
  have hsmN : Mof i ∣ g ^ k := by exact_mod_cast hsm i hi
  have hlogM : Real.log (Mof i) ≤ Real.log X :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < Mof i)) (hMX i hi)
  have hlogM0 : 0 ≤ Real.log (Mof i) := Real.log_nonneg (by exact_mod_cast hMi1)
  refine quadA_assembled (DAC g D₁ D₂) (Aof i) (Mof i)
    (admAC_of_smooth g D₁ D₂ k (Aof i) (Mof i) (hM2 i hi) (hcop i hi) (hsm i hi)) hX1
    (by positivity) hD₁r hD₂X0 h2 ?_ ?_ ?_
  · -- (R2)
    intro hlo hhi
    rw [hMc] at hlo hhi
    have hN₁ : X ^ (10 * δ) ≤ (D₁ : ℝ) :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) hD₁X
    have hMlo : X ^ (15 * δ) ≤ (Mof i : ℝ) :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) hlo
    have hN₂ : X ^ (7.5 * δ) ≤ (D₂ : ℝ) :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) hD₂X0
    have hMhi : (Mof i : ℝ) * X ^ (10 * δ) ≤ D₁ * D₂ ^ 2 := by
      calc (Mof i : ℝ) * X ^ (10 * δ) ≤ D₁ * D₂ ^ 2 * X ^ (-10 * δ) * X ^ (10 * δ) := by gcongr
        _ = D₁ * D₂ ^ 2 * (X ^ (-10 * δ) * X ^ (10 * δ)) := by ring
        _ = D₁ * D₂ ^ 2 := by rw [xp]; norm_num
    have key := quadA_R2_density g D₁ D₂ hg hD₁g hD₂g (Aof i) (Mof i) H hMi1 hH (hcop i hi) hX1
      hδ hHQ hQH hN₁ hMlo hN₂ hMhi
    refine le_trans key (dens_le_of_log hX1 (le_trans ?_ hlog2) hn)
    have hK := K0_le hg hMi1 hsmN
    have hK' : 27 * (2 + 2 * Real.log (Mof i)) ^ (g.primeFactors.card + 1) ≤
        27 * (2 + 2 * Real.log X) ^ (g.primeFactors.card + 1) := by
      gcongr
    have hsq := Real.sqrt_le_sqrt (le_trans hK hK')
    have hl2 : 0 ≤ 1 + Real.log (2 * (D₂ : ℝ)) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * D₂ by
        have : (1 : ℝ) ≤ D₂ := by exact_mod_cast (by omega : 1 ≤ D₂)
        linarith)
      linarith
    gcongr
  · -- (R3)
    intro hlo hhi
    rw [hMc] at hlo hhi
    have key := quadA_R3_rpow g D₁ D₂ hg hD₁g hD₂g (Aof i) (hA1 i hi) (Mof i) H hMi1 hH hX1 hδ
      (hAX i hi) hHQ hQH hD₁X hD₂X0 hlo hhi hXg
    refine le_trans key (dens_le_of_log hX1 (le_trans ?_ hlog3) hn)
    gcongr
  · -- (R4)
    intro hlo
    rw [hMc] at hlo
    have key := quadA_R4_rpow g D₁ D₂ hg hD₁g hD₂g (Aof i) (hA1 i hi) (Mof i) (hM2 i hi) hX hδ
      (hAX i hi) hD₂X0 hlo (hMtop i hi) hD₂X hC
    refine le_trans key ?_
    have := dens_le_of_pow (e := 39.988 * δ) (c₂ := c₂) (K := 459 * (g : ℝ) ^ 2) hX1 hc₂
      (by rw [show 39.988 * δ - 5 * δ = 34.988 * δ by ring]; exact h459) hn
    rw [show -(39.988 * δ) = -39.988 * δ by ring] at this
    exact this

/-- **eq:E_all for Quadrant C, wired** (Paper: D11 §3, Proposition `prop:k2_universal`, eq:E_all,
Quadrant C). As `E_all_quadA_wired`, with Quadrant C (`D₁' ≤ X^{11δ}`, `D̃₂ ≥ X^{38.9995δ}`) and the
three regimes of Lemma `lem:quadC`: (R1) inside `quadC_assembled`, (R2) `quadC_R2_rpow_sum`, (R3)
`quadC_R3_rpow`. Large-`X` conditions: `h2g`, `hD₂X`, `hC`, `h459`, `hlogC`. -/
theorem E_all_quadC_wired {ι : Type*} (I : Finset ι) (g D₁ D₂ H k : ℕ) (hg : 1 ≤ g)
    (hD₁g : 4 * g ≤ D₁) (hD₂g : 4 * g ≤ D₂) (hH : 1 ≤ H) (Aof : ι → ℤ) (Mof : ι → ℕ)
    {X δ c₁ c₂ : ℝ} (hX : 1 < X) (hδ : 0 < δ) (hc : c₁ + c₂ ≤ 0.009 * δ) (hc₂ : 0 ≤ c₂)
    (hI : (I.card : ℝ) ≤ X ^ (3 * δ + c₁))
    (hA1 : ∀ i ∈ I, 1 ≤ Aof i) (hAX : ∀ i ∈ I, (Aof i : ℝ) ≤ X ^ (3.001 * δ))
    (hM2 : ∀ i ∈ I, 2 ≤ Mof i) (hcop : ∀ i ∈ I, IsCoprime (Aof i) (Mof i : ℤ))
    (hsm : ∀ i ∈ I, (Mof i : ℤ) ∣ (g : ℤ) ^ k)
    (hMtop : ∀ i ∈ I, (Mof i : ℝ) ≤ X ^ (3 * δ) * D₁ ^ 2 * D₂ ^ 2)
    (hMX : ∀ i ∈ I, (Mof i : ℝ) ≤ X)
    (hD₁X : (D₁ : ℝ) ≤ X ^ (11 * δ)) (hD₂X0 : X ^ (38.9995 * δ) ≤ D₂)
    (hHQ : (H : ℝ) ≤ X ^ (5 * δ)) (hQH : X ^ (5 * δ) ≤ H + 1)
    (h2g : 2 * (g : ℝ) ≤ X ^ (49 * δ)) (hD₂X : 4 * (D₂ : ℝ) ^ 2 ≤ X)
    (hC : Cdiv (0.005 * δ) ≤ X ^ (0.005 * δ))
    (h459 : 459 * (g : ℝ) ^ 2 ≤ X ^ (34.988 * δ))
    (hlogC : 10 + 18 * (g : ℝ) ^ 2 * g.divisors.card * (4 + 2 * Real.log X) *
      (1 + Real.log H) ≤ X ^ c₂) :
    ((I.biUnion fun i => EAC (DAC g D₁ D₂) (Aof i) (Mof i) (X ^ (-59 * δ))).card : ℝ) ≤
      X ^ (-1.99 * δ) * (DAC g D₁ D₂).card := by
  classical
  have hX1 : 1 ≤ X := hX.le
  have hX0 : 0 < X := by linarith
  have hn : (0 : ℝ) ≤ (DAC g D₁ D₂).card := by positivity
  have hlH : 0 ≤ 1 + Real.log H := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ H by exact_mod_cast hH); linarith
  refine E_all_union_rpow I (DAC g D₁ D₂) _ hX1 hδ hc hI fun i hi => ?_
  have hMc : ∀ M : ℕ, ((M : ℤ) : ℝ) = (M : ℝ) := fun M => Int.cast_natCast M
  have hMi1 : 1 ≤ Mof i := by have := hM2 i hi; omega
  have hlogM : Real.log (Mof i) ≤ Real.log X :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < Mof i)) (hMX i hi)
  refine quadC_assembled (DAC g D₁ D₂) (Aof i) (Mof i) (D₂ := (D₂ : ℝ))
    (admAC_of_smooth g D₁ D₂ k (Aof i) (Mof i) (hM2 i hi) (hcop i hi) (hsm i hi)) hX1
    (by positivity) h2g ?_ ?_
  · -- (R2)
    intro hlo hhi
    rw [hMc] at hlo hhi
    have hQD : X ^ (5 * δ) ≤ (D₂ : ℝ) :=
      le_trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) hD₂X0
    have key := quadC_R2_rpow_sum g D₁ D₂ k hg hD₂g (Aof i) (Mof i) H hMi1 hH (hcop i hi)
      (hsm i hi) hX1 hδ hHQ hQH hQD hlo hhi
    refine le_trans key (dens_le_of_log hX1 (le_trans ?_ hlogC) hn)
    gcongr
  · -- (R3)
    intro hlo
    rw [hMc] at hlo
    have key := quadC_R3_rpow g D₁ D₂ hg hD₁g hD₂g (Aof i) (hA1 i hi) (Mof i) (hM2 i hi) hX hδ
      (hAX i hi) hD₁X hD₂X0 hlo (hMtop i hi) hD₂X hC
    refine le_trans key ?_
    have h459' : 459 * (g : ℝ) ^ 2 ≤ X ^ (47.988 * δ - 5 * δ) :=
      le_trans h459 (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    have := dens_le_of_pow (e := 47.988 * δ) (c₂ := c₂) (K := 459 * (g : ℝ) ^ 2) hX1 hc₂ h459' hn
    rw [show -(47.988 * δ) = -47.988 * δ by ring] at this
    exact this

/-! ## Part 7. Lemma `lem:torus_2d` applied to the off-diagonal tuples -/

open scoped Classical in
/-- **Fibred monotone step count.** If on each fibre `F τ = b` the value is `x₀(b) + t(τ)θ(b)`,
`τ ↦ t τ` is injective on the fibre with diameter `≤ ℓ`, and `θmin ≤ |θ(b)| ≤ θmax`, then
`#{τ : ‖val τ‖ < Δ} ≤ #fibres · (ℓθmax + 2Δ + 1)(2Δ/θmin + 1)`. -/
theorem fibre_bad_count {α β : Type*} [DecidableEq β] (𝒯 : Finset α) (F : α → β) (t : α → ℤ)
    (x₀ θ : β → ℝ) (val : α → ℝ) (hval : ∀ τ ∈ 𝒯, val τ = x₀ (F τ) + t τ * θ (F τ))
    (hinj : ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, F τ = F τ' → t τ = t τ' → τ = τ')
    (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hdiam : ∀ τ ∈ 𝒯, ∀ τ' ∈ 𝒯, F τ = F τ' → ((t τ - t τ' : ℤ) : ℝ) ≤ ℓ)
    (θmin θmax Δ : ℝ) (hθmin : 0 < θmin) (hΔ : 0 ≤ Δ)
    (hθ : ∀ τ ∈ 𝒯, θmin ≤ |θ (F τ)| ∧ |θ (F τ)| ≤ θmax) :
    ((𝒯.filter fun τ => dist0 (val τ) < Δ).card : ℝ) ≤
      (𝒯.image F).card * ((ℓ * θmax + 2 * Δ + 1) * (2 * Δ / θmin + 1)) := by
  set Bnd := (ℓ * θmax + 2 * Δ + 1) * (2 * Δ / θmin + 1)
  have hsub : (𝒯.filter fun τ => dist0 (val τ) < Δ) ⊆
      (𝒯.image F).biUnion (fun b => 𝒯.filter fun τ => F τ = b ∧ dist0 (val τ) < Δ) := by
    intro τ hτ
    rw [mem_filter] at hτ
    exact mem_biUnion.mpr ⟨F τ, mem_image_of_mem F hτ.1, mem_filter.mpr ⟨hτ.1, rfl, hτ.2⟩⟩
  have hfib : ∀ b ∈ 𝒯.image F,
      ((𝒯.filter fun τ => F τ = b ∧ dist0 (val τ) < Δ).card : ℝ) ≤ Bnd := by
    intro b hb
    obtain ⟨τ₀, hτ₀, rfl⟩ := mem_image.mp hb
    obtain ⟨hθ1, hθ2⟩ := hθ τ₀ hτ₀
    have hθ0 : θ (F τ₀) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hθ1; linarith
    set S := (𝒯.filter fun τ => F τ = F τ₀).image t
    have hinjOn : Set.InjOn t ↑(𝒯.filter fun τ => F τ = F τ₀ ∧ dist0 (val τ) < Δ) := by
      intro τ hτ τ' hτ' he
      simp only [coe_filter, Set.mem_setOf_eq] at hτ hτ'
      exact hinj τ hτ.1 τ' hτ'.1 (hτ.2.1.trans hτ'.2.1.symm) he
    rw [← card_image_of_injOn hinjOn]
    have himg : (𝒯.filter fun τ => F τ = F τ₀ ∧ dist0 (val τ) < Δ).image t ⊆
        S.filter (fun s : ℤ => nearInt Δ (x₀ (F τ₀) + s * θ (F τ₀))) := by
      intro s hs
      obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hs
      rw [mem_filter] at hτ
      rw [mem_filter]
      refine ⟨mem_image.mpr ⟨τ, mem_filter.mpr ⟨hτ.1, hτ.2.1⟩, rfl⟩, ?_⟩
      have := nearInt_of_dist0_lt hτ.2.2
      rwa [hval τ hτ.1, hτ.2.1] at this
    have hS : ∀ x ∈ S, ∀ y ∈ S, ((x - y : ℤ) : ℝ) ≤ ℓ := by
      intro x hx y hy
      obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hx
      obtain ⟨τ', hτ', rfl⟩ := mem_image.mp hy
      rw [mem_filter] at hτ hτ'
      exact hdiam τ hτ.1 τ' hτ'.1 (hτ.2.trans hτ'.2.symm)
    have hc := card_nearInt_signed S ℓ (θ (F τ₀)) Δ (x₀ (F τ₀)) hθ0 hΔ hℓ hS
    have habs : 0 < |θ (F τ₀)| := lt_of_lt_of_le hθmin hθ1
    calc (((𝒯.filter fun τ => F τ = F τ₀ ∧ dist0 (val τ) < Δ).image t).card : ℝ)
        ≤ ((S.filter (fun s : ℤ => nearInt Δ (x₀ (F τ₀) + s * θ (F τ₀)))).card : ℝ) := by
          exact_mod_cast card_le_card himg
      _ ≤ (ℓ * |θ (F τ₀)| + 2 * Δ + 1) * (2 * Δ / |θ (F τ₀)| + 1) := hc
      _ ≤ Bnd := by
          have hθmax : 0 ≤ θmax := le_trans (abs_nonneg _) hθ2
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · have := mul_le_mul_of_nonneg_left hθ2 hℓ; linarith
          · have : 2 * Δ / |θ (F τ₀)| ≤ 2 * Δ / θmin :=
              div_le_div_of_nonneg_left (by positivity) hθmin hθ1
            linarith
  calc ((𝒯.filter fun τ => dist0 (val τ) < Δ).card : ℝ)
      ≤ (((𝒯.image F).biUnion (fun b => 𝒯.filter fun τ => F τ = b ∧ dist0 (val τ) < Δ)).card
          : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ b ∈ 𝒯.image F, ((𝒯.filter fun τ => F τ = b ∧ dist0 (val τ) < Δ).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _b ∈ 𝒯.image F, Bnd := sum_le_sum hfib
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- The off-diagonal tuples: `τ = ((d₁, d₂, d₂'), k₁, k₂)`, with frequencies
`ξ_i = q(d₁, d₂, d₂') k_i` for a function `q` (the paper's `q = d₁[d₂, d₂']`). -/
abbrev Tup := (ℤ × ℤ × ℤ) × ℤ × ℤ

/-- The frequencies `ξ₁ = q k₁`, `ξ₂ = q k₂` of a tuple. -/
def xi1 (q : ℤ × ℤ × ℤ → ℤ) (τ : Tup) : ℝ := ((q τ.1 * τ.2.1 : ℤ) : ℝ)
def xi2 (q : ℤ × ℤ × ℤ → ℤ) (τ : Tup) : ℝ := ((q τ.1 * τ.2.2 : ℤ) : ℝ)

open scoped Classical in
/-- **`lem:torus_2d`, case `h₁ + h₂ ≠ 0`, on the tuples** (the paper's first bullet). Fibres: fix
`((d₁, d₂, d₂'), k₂ - k₁)`, vary `k₁` (in a window of length `ℓ`). With `q_min ≤ |q| ≤ q_max` on
`𝒯`, `|h₁ + h₂| ≤ 2H`, `B > 0`, the step `θ₁ = q(h₁+h₂)/B` has `q_min/B ≤ |θ₁| ≤ 2Hq_max/B`, and
`#{τ : ‖(h₁ξ₁ + h₂ξ₂)/B‖ < Δ} ≤ #fibres · (2ℓHq_max/B + 2Δ + 1)(2ΔB/q_min + 1)`. -/
theorem torus_tuples_case_sum (𝒯 : Finset Tup) (q : ℤ × ℤ × ℤ → ℤ) (K₀ ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hk : ∀ τ ∈ 𝒯, K₀ ≤ τ.2.1 ∧ (τ.2.1 : ℝ) ≤ K₀ + ℓ) (qmin qmax B Δ : ℝ) (hqmin : 0 < qmin)
    (hB : 0 < B) (hΔ : 0 ≤ Δ) (hq : ∀ τ ∈ 𝒯, qmin ≤ |(q τ.1 : ℝ)| ∧ |(q τ.1 : ℝ)| ≤ qmax)
    (Hc : ℕ) (h₁ h₂ : ℤ) (hh : h₁ + h₂ ≠ 0) (hh2 : |h₁ + h₂| ≤ 2 * Hc) :
    ((𝒯.filter fun τ => dist0 ((h₁ * xi1 q τ + h₂ * xi2 q τ) / B) < Δ).card : ℝ) ≤
      (𝒯.image fun τ => (τ.1, τ.2.2 - τ.2.1)).card *
        ((ℓ * (2 * Hc * qmax / B) + 2 * Δ + 1) * (2 * Δ / (qmin / B) + 1)) := by
  have hhr : (1 : ℝ) ≤ |((h₁ + h₂ : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hh
  have hhr2 : |((h₁ + h₂ : ℤ) : ℝ)| ≤ 2 * Hc := by rw [← Int.cast_abs]; exact_mod_cast hh2
  refine fibre_bad_count 𝒯 (fun τ => (τ.1, τ.2.2 - τ.2.1)) (fun τ => τ.2.1)
    (fun b => (q b.1 : ℝ) * h₂ * b.2 / B) (fun b => (q b.1 : ℝ) * ((h₁ + h₂ : ℤ) : ℝ) / B) _
    (fun τ _ => ?_) (fun τ _ τ' _ hF ht => ?_) ℓ hℓ (fun τ hτ τ' hτ' _ => ?_) (qmin / B)
    (2 * Hc * qmax / B) Δ (by positivity) hΔ (fun τ hτ => ?_)
  · simp only [xi1, xi2]; push_cast; field_simp; ring
  · simp only [Prod.mk.injEq] at hF
    have h2 : τ.2.2 = τ'.2.2 := by have := hF.2; omega
    exact Prod.ext hF.1 (Prod.ext ht h2)
  · have a := hk τ hτ; have b := hk τ' hτ'; push_cast; linarith
  · obtain ⟨hq1, hq2⟩ := hq τ hτ
    simp only
    rw [abs_div, abs_mul, abs_of_pos hB]
    constructor
    · apply div_le_div_of_nonneg_right _ hB.le
      calc qmin = qmin * 1 := (mul_one _).symm
        _ ≤ |(q τ.1 : ℝ)| * |((h₁ + h₂ : ℤ) : ℝ)| := mul_le_mul hq1 hhr (by norm_num) (abs_nonneg _)
    · apply div_le_div_of_nonneg_right _ hB.le
      calc |(q τ.1 : ℝ)| * |((h₁ + h₂ : ℤ) : ℝ)| ≤ qmax * (2 * Hc) :=
            mul_le_mul hq2 hhr2 (abs_nonneg _) (le_trans (abs_nonneg _) hq2)
        _ = 2 * Hc * qmax := by ring

open scoped Classical in
/-- **`lem:torus_2d`, case `h₁ + h₂ = 0`, on the tuples** (the paper's second bullet). With
`k₁ = k₂ + m ℓ'` (`m = m(d₁, d₂, d₂')`, the paper's `d₁g₀`, dividing `k₁ - k₂`), fibres fix
`((d₁, d₂, d₂'), k₂)` and vary `ℓ' = (k₁ - k₂)/m`, `|ℓ'| ≤ L_ℓ`. With `p_min ≤ |q m| ≤ p_max`,
`1 ≤ |h₁| ≤ H`, the step `θ_step = h₁ q m/B` has `p_min/B ≤ |θ_step| ≤ Hp_max/B`, and
`#{τ : ‖h₁(ξ₁ - ξ₂)/B‖ < Δ} ≤ #fibres · (2L_ℓHp_max/B + 2Δ + 1)(2ΔB/p_min + 1)`. -/
theorem torus_tuples_case_zero (𝒯 : Finset Tup) (q m : ℤ × ℤ × ℤ → ℤ) (Lℓ : ℝ) (hL : 0 ≤ Lℓ)
    (hm : ∀ τ ∈ 𝒯, m τ.1 ∣ τ.2.1 - τ.2.2)
    (hlen : ∀ τ ∈ 𝒯, |(((τ.2.1 - τ.2.2) / m τ.1 : ℤ) : ℝ)| ≤ Lℓ) (pmin pmax B Δ : ℝ)
    (hpmin : 0 < pmin) (hB : 0 < B) (hΔ : 0 ≤ Δ)
    (hp : ∀ τ ∈ 𝒯, pmin ≤ |((q τ.1 * m τ.1 : ℤ) : ℝ)| ∧ |((q τ.1 * m τ.1 : ℤ) : ℝ)| ≤ pmax)
    (Hc : ℕ) (h₁ : ℤ) (hh : h₁ ≠ 0) (hh2 : |h₁| ≤ Hc) :
    ((𝒯.filter fun τ => dist0 ((h₁ * xi1 q τ + (-h₁) * xi2 q τ) / B) < Δ).card : ℝ) ≤
      (𝒯.image fun τ => (τ.1, τ.2.2)).card *
        ((2 * Lℓ * (Hc * pmax / B) + 2 * Δ + 1) * (2 * Δ / (pmin / B) + 1)) := by
  have hhr : (1 : ℝ) ≤ |(h₁ : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hh
  have hhr2 : |(h₁ : ℝ)| ≤ Hc := by rw [← Int.cast_abs]; exact_mod_cast hh2
  refine fibre_bad_count 𝒯 (fun τ => (τ.1, τ.2.2)) (fun τ => (τ.2.1 - τ.2.2) / m τ.1)
    (fun _ => 0) (fun b => (h₁ : ℝ) * ((q b.1 * m b.1 : ℤ) : ℝ) / B) _
    (fun τ hτ => ?_) (fun τ hτ τ' hτ' hF ht => ?_) (2 * Lℓ) (by positivity)
    (fun τ hτ τ' hτ' _ => ?_) (pmin / B) (Hc * pmax / B) Δ (by positivity) hΔ (fun τ hτ => ?_)
  · simp only [xi1, xi2]
    obtain ⟨c, hc⟩ := hm τ hτ
    rcases eq_or_ne (m τ.1) 0 with h0 | h0
    · have : τ.2.1 = τ.2.2 := by rw [h0, zero_mul] at hc; omega
      rw [this, h0]; push_cast; ring
    · have hdiv : (τ.2.1 - τ.2.2) / m τ.1 = c := by rw [hc, Int.mul_ediv_cancel_left _ h0]
      rw [hdiv]
      have hk : τ.2.1 = τ.2.2 + m τ.1 * c := by omega
      rw [hk]; push_cast; ring
  · simp only [Prod.mk.injEq] at hF
    obtain ⟨c, hc⟩ := hm τ hτ
    obtain ⟨c', hc'⟩ := hm τ' hτ'
    rw [hF.1] at hc ht
    rcases eq_or_ne (m τ'.1) 0 with h0 | h0
    · rw [h0, zero_mul] at hc hc'
      exact Prod.ext hF.1 (Prod.ext (by omega) hF.2)
    · rw [hc, hc', Int.mul_ediv_cancel_left _ h0, Int.mul_ediv_cancel_left _ h0] at ht
      have : τ.2.1 = τ'.2.1 := by rw [hF.2] at hc; subst ht; omega
      exact Prod.ext hF.1 (Prod.ext this hF.2)
  · have a := hlen τ hτ; have b := hlen τ' hτ'
    push_cast
    have := abs_le.mp a; have := abs_le.mp b
    linarith
  · obtain ⟨hp1, hp2⟩ := hp τ hτ
    simp only
    rw [abs_div, abs_mul, abs_of_pos hB]
    constructor
    · apply div_le_div_of_nonneg_right _ hB.le
      calc pmin = 1 * pmin := (one_mul _).symm
        _ ≤ |(h₁ : ℝ)| * |((q τ.1 * m τ.1 : ℤ) : ℝ)| := mul_le_mul hhr hp1 hpmin.le (abs_nonneg _)
    · apply div_le_div_of_nonneg_right _ hB.le
      exact mul_le_mul hhr2 hp2 (abs_nonneg _) (by positivity)

open scoped Classical in
/-- **The per-frequency bad count of `torus_2d_full`, discharged on the tuples.** Every frequency
`0 ≠ (h₁, h₂)` in the box falls under `torus_tuples_case_sum` (`h₁ + h₂ ≠ 0`) or
`torus_tuples_case_zero` (`h₂ = -h₁`); if both fibred bounds are `≤ ε|𝒯|` (hypotheses `hε₁`,
`hε₂`), the hypothesis `hE` of `D11Quadrants4.torus_2d_full` holds with `ξ_i = q k_i`. -/
theorem torus_hE_tuples (𝒯 : Finset Tup) (q m : ℤ × ℤ × ℤ → ℤ) (K₀ ℓ Lℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hL : 0 ≤ Lℓ) (hk : ∀ τ ∈ 𝒯, K₀ ≤ τ.2.1 ∧ (τ.2.1 : ℝ) ≤ K₀ + ℓ)
    (hm : ∀ τ ∈ 𝒯, m τ.1 ∣ τ.2.1 - τ.2.2)
    (hlen : ∀ τ ∈ 𝒯, |(((τ.2.1 - τ.2.2) / m τ.1 : ℤ) : ℝ)| ≤ Lℓ)
    (qmin qmax pmin pmax B Δ ε : ℝ) (hqmin : 0 < qmin) (hpmin : 0 < pmin) (hB : 0 < B)
    (hΔ : 0 ≤ Δ) (hq : ∀ τ ∈ 𝒯, qmin ≤ |(q τ.1 : ℝ)| ∧ |(q τ.1 : ℝ)| ≤ qmax)
    (hp : ∀ τ ∈ 𝒯, pmin ≤ |((q τ.1 * m τ.1 : ℤ) : ℝ)| ∧ |((q τ.1 * m τ.1 : ℤ) : ℝ)| ≤ pmax)
    (Hc : ℕ)
    (hε₁ : ((𝒯.image fun τ => (τ.1, τ.2.2 - τ.2.1)).card : ℝ) *
        ((ℓ * (2 * Hc * qmax / B) + 2 * Δ + 1) * (2 * Δ / (qmin / B) + 1)) ≤ ε * 𝒯.card)
    (hε₂ : ((𝒯.image fun τ => (τ.1, τ.2.2)).card : ℝ) *
        ((2 * Lℓ * (Hc * pmax / B) + 2 * Δ + 1) * (2 * Δ / (pmin / B) + 1)) ≤ ε * 𝒯.card) :
    ∀ h ∈ (fbox Hc).erase (0, 0),
      ((𝒯.filter fun τ => dist0 ((h.1 * xi1 q τ + h.2 * xi2 q τ) / B) < Δ).card : ℝ) ≤
        ε * 𝒯.card := by
  intro h hh
  rw [mem_erase] at hh
  obtain ⟨hne, hbox⟩ := hh
  simp only [fbox, mem_product, mem_Icc] at hbox
  by_cases hs : h.1 + h.2 = 0
  · have h2 : h.2 = -h.1 := by omega
    have h10 : h.1 ≠ 0 := by
      intro h0; apply hne; rw [h0] at h2; simp at h2; exact Prod.ext h0 h2
    have hab : |h.1| ≤ Hc := abs_le.mpr ⟨by omega, by omega⟩
    have key := torus_tuples_case_zero 𝒯 q m Lℓ hL hm hlen pmin pmax B Δ hpmin hB hΔ hp Hc h.1 h10
      hab
    have heq : (𝒯.filter fun τ => dist0 ((h.1 * xi1 q τ + h.2 * xi2 q τ) / B) < Δ) =
        𝒯.filter fun τ => dist0 ((h.1 * xi1 q τ + (-h.1) * xi2 q τ) / B) < Δ := by
      refine filter_congr fun τ _ => ?_
      rw [h2]; push_cast; rfl
    rw [heq]
    exact le_trans key hε₂
  · have hab : |h.1 + h.2| ≤ 2 * Hc := abs_le.mpr ⟨by omega, by omega⟩
    exact le_trans (torus_tuples_case_sum 𝒯 q K₀ ℓ hℓ hk qmin qmax B Δ hqmin hB hΔ hq Hc h.1 h.2
      hs hab) hε₁

/-- The exponent arithmetic of the bad-tuple count: with `Y = g^ρ ∈ [1, X^{0.02δ}]`,
`G₁ = g^{ρ₁} ≤ X^{0.0005δ}`, `Δ = Δ_eq = X^{-9.5δ}`, a fibre length `K ≥ X^{9.5δ}` and `κ ≥ 0`:
`κ(16Y^{3/4} + 2Δ + 1)(8ΔKY^{5/4}G₁ + 1)/K ≤ 171κX^{-9.4595δ}`, the paper's
"`≪ g^{2ρ+ρ₁}Δ_eq + g^{0.75ρ}/K ≪ X^{-9.45δ}` per pair". -/
lemma torus_eps_rpow {X δ Y G₁ K κ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) (hY1 : 1 ≤ Y)
    (hY : Y ≤ X ^ (0.02 * δ)) (hG : 0 ≤ G₁) (hG1 : G₁ ≤ X ^ (0.0005 * δ))
    (hK : X ^ (9.5 * δ) ≤ K) (hκ : 0 ≤ κ) :
    κ * ((16 * Y ^ (0.75 : ℝ) + 2 * X ^ (-9.5 * δ) + 1) *
      (8 * X ^ (-9.5 * δ) * K * Y ^ (1.25 : ℝ) * G₁ + 1)) / K ≤ 171 * κ * X ^ (-9.4595 * δ) := by
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have xp : ∀ a b : ℝ, X ^ a * X ^ b = X ^ (a + b) := fun a b => (Real.rpow_add hX0 a b).symm
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  set Δ := X ^ (-9.5 * δ) with hΔdef
  have hΔ1 : Δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX (by linarith)
  have hΔ0 : 0 ≤ Δ := by positivity
  set a := Y ^ (0.75 : ℝ)
  set b := Y ^ (1.25 : ℝ)
  have ha1 : 1 ≤ a := Real.one_le_rpow hY1 (by norm_num)
  have hb0 : 0 ≤ b := by positivity
  have hab : a * b = Y ^ 2 := by
    rw [← Real.rpow_add hY0]; norm_num
  have haX : a ≤ X ^ (0.015 * δ) := by
    calc a ≤ (X ^ (0.02 * δ)) ^ (0.75 : ℝ) := Real.rpow_le_rpow hY0.le hY (by norm_num)
      _ = X ^ (0.015 * δ) := by rw [← Real.rpow_mul hX0.le]; ring_nf
  have hY2 : Y ^ 2 ≤ X ^ (0.04 * δ) := by
    calc Y ^ 2 ≤ (X ^ (0.02 * δ)) ^ 2 := by gcongr
      _ = X ^ (0.04 * δ) := by rw [rpow_pow_nat hX0]; push_cast; ring_nf
  have t1 : Δ * (a * b) * G₁ ≤ X ^ (-9.4595 * δ) := by
    rw [hab]
    calc Δ * Y ^ 2 * G₁ ≤ Δ * X ^ (0.04 * δ) * X ^ (0.0005 * δ) := by gcongr
      _ = X ^ (-9.4595 * δ) := by rw [hΔdef, xp, xp]; ring_nf
  have t2 : a / K ≤ X ^ (-9.4595 * δ) := by
    rw [div_le_iff₀ hK0]
    calc a ≤ X ^ (0.015 * δ) := haX
      _ = X ^ (-9.4595 * δ) * X ^ (9.4745 * δ) := by rw [xp]; ring_nf
      _ ≤ X ^ (-9.4595 * δ) * K := by
          gcongr
          exact le_trans (Real.rpow_le_rpow_of_exponent_le hX (by linarith)) hK
  have s1 : 16 * a + 2 * Δ + 1 ≤ 19 * a := by linarith
  have e : κ * ((19 * a) * (8 * Δ * K * b * G₁ + 1)) / K =
      κ * (152 * (Δ * (a * b) * G₁) + 19 * (a / K)) := by field_simp; ring
  calc κ * ((16 * a + 2 * Δ + 1) * (8 * Δ * K * b * G₁ + 1)) / K
      ≤ κ * ((19 * a) * (8 * Δ * K * b * G₁ + 1)) / K := by gcongr
    _ = κ * (152 * (Δ * (a * b) * G₁) + 19 * (a / K)) := e
    _ ≤ κ * (152 * X ^ (-9.4595 * δ) + 19 * X ^ (-9.4595 * δ)) := by gcongr
    _ = 171 * κ * X ^ (-9.4595 * δ) := by ring

open scoped Classical in
/-- **Lemma `lem:torus_2d` on the off-diagonal tuples, with the paper's exponent** (Paper: D11 §5.2,
Lemma `lem:torus_2d`, the statement and both bullets of its proof). Tuples `τ = ((d₁,d₂,d₂'),k₁,k₂)`,
`ξ_i = q k_i`, offsets `A_i(τ)`, `B = g^{B_top} > 0`, `H_cut = Hc ≤ Y²` (`Y = g^ρ`), `Δ = X^{-9.5δ}`.
Case `h₁ + h₂ ≠ 0` (fibres `((d's), k₂ - k₁)`, `k₁` in a window of length `ℓ`): the step sizes
`ℓ·2H_cut q_max/B ≤ 16Y^{3/4}` and `B/q_min ≤ 4KY^{5/4}G₁` (the paper's
`|θ₁| ∈ [¼K^{-1}g^{-1.25ρ-ρ₁}, 8K^{-1}g^{0.75ρ}]` and arc `≤ 16g^{0.75ρ}`). Case `h₁ + h₂ = 0`
(fibres `((d's), k₂)`, `k₁ = k₂ + mℓ'`, `|ℓ'| ≤ L_ℓ`): `2L_ℓ·H_cut p_max/B ≤ 16Y^{3/4}`,
`B/p_min ≤ 4L_ℓY^{5/4}G₁`. Fibre sizes (the paper's "dividing by `K`", resp. `L_ℓ`):
`#fibres₁·K ≤ κ|𝒯|`, `#fibres₂·L_ℓ ≤ κ|𝒯|`. Then outside a set of at most
`1539κX^{-9.3795δ}|𝒯|` tuples (the paper: `O_g(X^{-9δ})`), eq:torus_2d holds for every pair of
step functions, uniformly. -/
theorem torus_2d_tuples (𝒯 : Finset Tup) (q m : ℤ × ℤ × ℤ → ℤ) (A₁ A₂ : Tup → ℝ) (T : ℕ)
    (hT : 1 ≤ T) (K₀ ℓ Lℓ K : ℝ) (hℓ : 0 ≤ ℓ) (hL : 0 ≤ Lℓ)
    (hk : ∀ τ ∈ 𝒯, K₀ ≤ τ.2.1 ∧ (τ.2.1 : ℝ) ≤ K₀ + ℓ) (hm : ∀ τ ∈ 𝒯, m τ.1 ∣ τ.2.1 - τ.2.2)
    (hlen : ∀ τ ∈ 𝒯, |(((τ.2.1 - τ.2.2) / m τ.1 : ℤ) : ℝ)| ≤ Lℓ)
    (qmin qmax pmin pmax B : ℝ) (hqmin : 0 < qmin) (hpmin : 0 < pmin) (hB : 0 < B)
    (hq : ∀ τ ∈ 𝒯, qmin ≤ |(q τ.1 : ℝ)| ∧ |(q τ.1 : ℝ)| ≤ qmax)
    (hp : ∀ τ ∈ 𝒯, pmin ≤ |((q τ.1 * m τ.1 : ℤ) : ℝ)| ∧ |((q τ.1 * m τ.1 : ℤ) : ℝ)| ≤ pmax)
    (Hc : ℕ) (hHc : 1 ≤ Hc) {X δ Y G₁ κ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) (hY1 : 1 ≤ Y)
    (hY : Y ≤ X ^ (0.02 * δ)) (hHY : (Hc : ℝ) ≤ Y ^ 2) (hG : 0 ≤ G₁)
    (hG1 : G₁ ≤ X ^ (0.0005 * δ)) (hκ : 0 ≤ κ) (hK : X ^ (9.5 * δ) ≤ K)
    (hLX : X ^ (9.5 * δ) ≤ Lℓ)
    (hθ₁ : ℓ * (2 * Hc * qmax / B) ≤ 16 * Y ^ (0.75 : ℝ))
    (hθ₁' : B / qmin ≤ 4 * K * Y ^ (1.25 : ℝ) * G₁)
    (hθ₂ : 2 * Lℓ * (Hc * pmax / B) ≤ 16 * Y ^ (0.75 : ℝ))
    (hθ₂' : B / pmin ≤ 4 * Lℓ * Y ^ (1.25 : ℝ) * G₁)
    (hfib₁ : ((𝒯.image fun τ => (τ.1, τ.2.2 - τ.2.1)).card : ℝ) * K ≤ κ * 𝒯.card)
    (hfib₂ : ((𝒯.image fun τ => (τ.1, τ.2.2)).card : ℝ) * Lℓ ≤ κ * 𝒯.card)
    (ηsm : ℝ) (hη : 0 < ηsm) (hη2 : ηsm ≤ 1 / 2) :
    ∃ Bad ⊆ 𝒯, (Bad.card : ℝ) ≤ 1539 * κ * X ^ (-9.3795 * δ) * 𝒯.card ∧
      ∀ τ ∈ 𝒯, τ ∉ Bad → ∀ (F₁ F₂ : ℝ → ℂ) (cs₁ cs₂ : Finset ℝ), StepFn F₁ cs₁ → StepFn F₂ cs₂ →
        ‖(1 / (T : ℂ)) * ∑ t ∈ Ico (0 : ℤ) T,
            F₁ ((A₁ τ + xi1 q τ * t) / B) * conj (F₂ ((A₂ τ + xi2 q τ * t) / B)) -
            (∫ u in (0 : ℝ)..1, F₁ u) * ∫ u in (0 : ℝ)..1, conj (F₂ u)‖ ≤
          2 / ((Hc + 1) * ηsm) +
            2 * ((cs₁.card + cs₂.card) * (2 * ηsm + 8 / (Hc + 1) +
              (1 + Real.log Hc) / (T * X ^ (-9.5 * δ)))) +
            (2 * Hc + 1) / (2 * T * X ^ (-9.5 * δ)) := by
  have hX0 : 0 < X := by linarith
  have xp : ∀ a b : ℝ, X ^ a * X ^ b = X ^ (a + b) := fun a b => (Real.rpow_add hX0 a b).symm
  set Δ := X ^ (-9.5 * δ) with hΔdef
  have hΔ0 : 0 < Δ := by positivity
  set ε := 171 * κ * X ^ (-9.4595 * δ)
  have hn : (0 : ℝ) ≤ 𝒯.card := by positivity
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hL0 : 0 < Lℓ := lt_of_lt_of_le (by positivity) hLX
  have hY0 : 0 < Y := by linarith
  have hbY : 0 ≤ Y ^ (1.25 : ℝ) := by positivity
  -- the two fibred bounds
  have hB1 : (ℓ * (2 * Hc * qmax / B) + 2 * Δ + 1) * (2 * Δ / (qmin / B) + 1) ≤
      (16 * Y ^ (0.75 : ℝ) + 2 * Δ + 1) * (8 * Δ * K * Y ^ (1.25 : ℝ) * G₁ + 1) := by
    have : 2 * Δ / (qmin / B) ≤ 8 * Δ * K * Y ^ (1.25 : ℝ) * G₁ := by
      rw [div_div_eq_mul_div]
      calc 2 * Δ * B / qmin = 2 * Δ * (B / qmin) := by ring
        _ ≤ 2 * Δ * (4 * K * Y ^ (1.25 : ℝ) * G₁) := by gcongr
        _ = 8 * Δ * K * Y ^ (1.25 : ℝ) * G₁ := by ring
    have hpos : 0 ≤ 2 * Δ / (qmin / B) + 1 := by positivity
    have hpos2 : 0 ≤ 16 * Y ^ (0.75 : ℝ) + 2 * Δ + 1 := by positivity
    apply mul_le_mul (by linarith) (by linarith) hpos hpos2
  have hB2 : (2 * Lℓ * (Hc * pmax / B) + 2 * Δ + 1) * (2 * Δ / (pmin / B) + 1) ≤
      (16 * Y ^ (0.75 : ℝ) + 2 * Δ + 1) * (8 * Δ * Lℓ * Y ^ (1.25 : ℝ) * G₁ + 1) := by
    have : 2 * Δ / (pmin / B) ≤ 8 * Δ * Lℓ * Y ^ (1.25 : ℝ) * G₁ := by
      rw [div_div_eq_mul_div]
      calc 2 * Δ * B / pmin = 2 * Δ * (B / pmin) := by ring
        _ ≤ 2 * Δ * (4 * Lℓ * Y ^ (1.25 : ℝ) * G₁) := by gcongr
        _ = 8 * Δ * Lℓ * Y ^ (1.25 : ℝ) * G₁ := by ring
    have hpos : 0 ≤ 2 * Δ / (pmin / B) + 1 := by positivity
    have hpos2 : 0 ≤ 16 * Y ^ (0.75 : ℝ) + 2 * Δ + 1 := by positivity
    apply mul_le_mul (by linarith) (by linarith) hpos hpos2
  have he1 := torus_eps_rpow hX hδ hY1 hY hG hG1 hK hκ
  have he2 := torus_eps_rpow hX hδ hY1 hY hG hG1 hLX hκ
  have hfibε : ∀ (n Kf W : ℝ), 0 < Kf → 0 ≤ n → 0 ≤ W → n * Kf ≤ κ * 𝒯.card →
      κ * W / Kf ≤ ε → n * W ≤ ε * 𝒯.card := by
    intro n Kf W hKf hn0 hW hnK hWε
    have h1 : n ≤ κ * 𝒯.card / Kf := by rw [le_div_iff₀ hKf]; exact hnK
    calc n * W ≤ κ * 𝒯.card / Kf * W := by gcongr
      _ = κ * W / Kf * 𝒯.card := by ring
      _ ≤ ε * 𝒯.card := by gcongr
  have hε₁ : ((𝒯.image fun τ => (τ.1, τ.2.2 - τ.2.1)).card : ℝ) *
      ((ℓ * (2 * Hc * qmax / B) + 2 * Δ + 1) * (2 * Δ / (qmin / B) + 1)) ≤ ε * 𝒯.card := by
    refine le_trans (mul_le_mul_of_nonneg_left hB1 (by positivity)) ?_
    exact hfibε _ K _ hK0 (by positivity) (by positivity) hfib₁ he1
  have hε₂ : ((𝒯.image fun τ => (τ.1, τ.2.2)).card : ℝ) *
      ((2 * Lℓ * (Hc * pmax / B) + 2 * Δ + 1) * (2 * Δ / (pmin / B) + 1)) ≤ ε * 𝒯.card := by
    refine le_trans (mul_le_mul_of_nonneg_left hB2 (by positivity)) ?_
    exact hfibε _ Lℓ _ hL0 (by positivity) (by positivity) hfib₂ he2
  have hE := torus_hE_tuples 𝒯 q m K₀ ℓ Lℓ hℓ hL hk hm hlen qmin qmax pmin pmax B Δ ε hqmin
    hpmin hB hΔ0.le hq hp Hc hε₁ hε₂
  obtain ⟨Bad, hsub, hcard, hgood⟩ := torus_2d_full 𝒯 T hT A₁ A₂ (xi1 q) (xi2 q) B Hc hHc ηsm Δ ε
    hη hη2 hΔ0 hE
  refine ⟨Bad, hsub, le_trans hcard ?_, hgood⟩
  -- `(2H+1)² - 1 ≤ 9Y⁴ ≤ 9X^{0.08δ}`
  have hHr : (1 : ℝ) ≤ Hc := by exact_mod_cast hHc
  have hbox : ((2 * Hc + 1 : ℝ) ^ 2 - 1) ≤ 9 * X ^ (0.08 * δ) := by
    have h1 : ((2 * Hc + 1 : ℝ) ^ 2 - 1) ≤ 9 * (Hc : ℝ) ^ 2 := by nlinarith
    have h2 : (Hc : ℝ) ^ 2 ≤ (Y ^ 2) ^ 2 := by gcongr
    have h3 : (Y ^ 2) ^ 2 ≤ X ^ (0.08 * δ) := by
      calc (Y ^ 2) ^ 2 ≤ ((X ^ (0.02 * δ)) ^ 2) ^ 2 := by gcongr
        _ = X ^ (0.08 * δ) := by rw [rpow_pow_nat hX0, rpow_pow_nat hX0]; push_cast; ring_nf
    linarith
  have hε0 : 0 ≤ ε := by positivity
  calc ((2 * Hc + 1 : ℝ) ^ 2 - 1) * ε * 𝒯.card ≤ 9 * X ^ (0.08 * δ) * ε * 𝒯.card := by gcongr
    _ = 1539 * κ * (X ^ (0.08 * δ) * X ^ (-9.4595 * δ)) * 𝒯.card := by ring
    _ = 1539 * κ * X ^ (-9.3795 * δ) * 𝒯.card := by rw [xp]; ring_nf

/-! ## Part 8. Lemma `lem:j0_equi` on the tuples -/

open scoped Classical in
/-- **Lemma `lem:j0_equi` on the tuples** (Paper: D11 §5.2, Lemma `lem:j0_equi`). Tuples `τ ∈ 𝒯`
with `U(τ) = ξ₁ = qk₁` in a window `S` of diameter `≤ ℓ`; `N = g^{9W}`, `G = g^{B_top}`; for each
`1 ≤ h ≤ H` the period `P_h = G/gcd(hN, G)` satisfies `P₀ ≤ P_h ≤ ℓ` (as in
`D11Quadrants.j0_equi_count`); each value `U` is taken by at most `μ` tuples; and `μℓ ≤ κ|𝒯|`
(the paper's comparison of the `U`-range with the number of tuples, which carries the factors
`τ₅(U)`, `g₀ ≤ G₀` and the `k₂`-multiplicity). Then the tuples with
`‖hNξ₁/G‖ ≤ Δ` for some `1 ≤ |h| ≤ H` number at most `κH(4Δ + 1/P₀ + 1/ℓ)|𝒯|`. Negative `h`
cost nothing extra (`‖-y‖ = ‖y‖`). -/
theorem j0_equi_tuples {α : Type*} (𝒯 : Finset α) (U : α → ℤ) (S : Finset ℤ)
    (hUS : ∀ τ ∈ 𝒯, U τ ∈ S) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ((x - y : ℤ) : ℝ) ≤ ℓ) (N G : ℤ) (hG : 0 < G) (H : ℕ) (Δ : ℝ)
    (hΔ : 0 ≤ Δ) (P₀ : ℝ) (hP₀ : 0 < P₀)
    (hP : ∀ h ∈ Icc (1 : ℤ) H, P₀ ≤ ((G / (Int.gcd (h * N) G : ℤ) : ℤ) : ℝ) ∧
      ((G / (Int.gcd (h * N) G : ℤ) : ℤ) : ℝ) ≤ ℓ)
    (μ : ℕ) (hμ : ∀ u, (𝒯.filter fun τ => U τ = u).card ≤ μ) (κ : ℝ)
    (hvol : (μ : ℝ) * ℓ ≤ κ * 𝒯.card) :
    ((𝒯.filter fun τ => ∃ h : ℤ, h ≠ 0 ∧ |h| ≤ H ∧
        nearInt Δ (((h * N * U τ : ℤ) : ℝ) / G)).card : ℝ) ≤
      κ * H * (4 * Δ + 1 / P₀ + 1 / ℓ) * 𝒯.card := by
  set bad : ℤ → Prop := fun u => ∃ h : ℤ, h ≠ 0 ∧ |h| ≤ H ∧ nearInt Δ (((h * N * u : ℤ) : ℝ) / G)
  have hcomp := card_filter_comp_le 𝒯 U bad μ hμ
  have hsub : (𝒯.image U).filter bad ⊆
      S.filter fun u => ∃ h ∈ Icc (1 : ℤ) H, nearInt Δ (((h * N * u : ℤ) : ℝ) / G) := by
    intro u hu
    rw [mem_filter, mem_image] at hu
    obtain ⟨⟨τ, hτ, rfl⟩, h, hh0, hhH, hnear⟩ := hu
    rw [mem_filter]
    refine ⟨hUS τ hτ, ?_⟩
    rcases lt_or_gt_of_ne hh0 with hneg | hpos
    · refine ⟨-h, mem_Icc.mpr ⟨by omega, by rw [abs_of_neg hneg] at hhH; omega⟩, ?_⟩
      rw [← nearInt_neg]
      convert hnear using 2; push_cast; ring
    · exact ⟨h, mem_Icc.mpr ⟨by omega, by rw [abs_of_pos hpos] at hhH; omega⟩, hnear⟩
  have hj0 := j0_equi_count S ℓ hℓ.le hS N G hG H Δ hΔ P₀ hP₀ hP
  have hμ0 : (0 : ℝ) ≤ μ := by positivity
  calc ((𝒯.filter fun τ => bad (U τ)).card : ℝ) ≤ μ * (((𝒯.image U).filter bad).card : ℝ) := by
        exact_mod_cast hcomp
    _ ≤ μ * ((S.filter fun u => ∃ h ∈ Icc (1 : ℤ) H,
          nearInt Δ (((h * N * u : ℤ) : ℝ) / G)).card : ℝ) := by
        gcongr
    _ ≤ μ * (H * (4 * Δ * ℓ + ℓ / P₀ + 1)) := by gcongr
    _ = (μ * ℓ) * (H * (4 * Δ + 1 / P₀ + 1 / ℓ)) := by field_simp
    _ ≤ (κ * 𝒯.card) * (H * (4 * Δ + 1 / P₀ + 1 / ℓ)) := by gcongr
    _ = κ * H * (4 * Δ + 1 / P₀ + 1 / ℓ) * 𝒯.card := by ring

open scoped Classical in
/-- **Lemma `lem:j0_equi` with the paper's exponent.** `j0_equi_tuples` with `H = g^{2ρ} ≤ X^{0.04δ}`,
`Δ = g^{-⌊0.2δL⌋} ≤ X^{-0.1995δ}`, `1/P₀ ≤ X^{-0.1995δ}` (the paper: `P_h ≥ g^{B_top-9W-2ρ}`) and
`1/ℓ ≤ X^{-0.1995δ}` (the `U`-range): the bad tuples number at most `6κX^{-0.1595δ}|𝒯|`. With the
paper's `κ = X^{0.0005δ + o(1)}` this is its `O_g(X^{-0.159δ})`. -/
theorem j0_equi_rpow {α : Type*} (𝒯 : Finset α) (U : α → ℤ) (S : Finset ℤ)
    (hUS : ∀ τ ∈ 𝒯, U τ ∈ S) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ((x - y : ℤ) : ℝ) ≤ ℓ) (N G : ℤ) (hG : 0 < G) (H : ℕ) (Δ : ℝ)
    (hΔ : 0 ≤ Δ) (P₀ : ℝ) (hP₀ : 0 < P₀)
    (hP : ∀ h ∈ Icc (1 : ℤ) H, P₀ ≤ ((G / (Int.gcd (h * N) G : ℤ) : ℤ) : ℝ) ∧
      ((G / (Int.gcd (h * N) G : ℤ) : ℤ) : ℝ) ≤ ℓ)
    (μ : ℕ) (hμ : ∀ u, (𝒯.filter fun τ => U τ = u).card ≤ μ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hvol : (μ : ℝ) * ℓ ≤ κ * 𝒯.card) {X δ : ℝ} (hX : 1 ≤ X)
    (hH : (H : ℝ) ≤ X ^ (0.04 * δ)) (hΔX : Δ ≤ X ^ (-0.1995 * δ))
    (hPX : 1 / P₀ ≤ X ^ (-0.1995 * δ)) (hℓX : 1 / ℓ ≤ X ^ (-0.1995 * δ)) :
    ((𝒯.filter fun τ => ∃ h : ℤ, h ≠ 0 ∧ |h| ≤ H ∧
        nearInt Δ (((h * N * U τ : ℤ) : ℝ) / G)).card : ℝ) ≤
      6 * κ * X ^ (-0.1595 * δ) * 𝒯.card := by
  have hX0 : 0 < X := by linarith
  refine le_trans (j0_equi_tuples 𝒯 U S hUS ℓ hℓ hS N G hG H Δ hΔ P₀ hP₀ hP μ hμ κ hvol) ?_
  have hn : (0 : ℝ) ≤ 𝒯.card := by positivity
  have hw : 4 * Δ + 1 / P₀ + 1 / ℓ ≤ 6 * X ^ (-0.1995 * δ) := by linarith
  have hw0 : 0 ≤ 4 * Δ + 1 / P₀ + 1 / ℓ := by positivity
  calc κ * H * (4 * Δ + 1 / P₀ + 1 / ℓ) * 𝒯.card
      ≤ κ * X ^ (0.04 * δ) * (6 * X ^ (-0.1995 * δ)) * 𝒯.card := by gcongr
    _ = 6 * κ * (X ^ (0.04 * δ) * X ^ (-0.1995 * δ)) * 𝒯.card := by ring
    _ = 6 * κ * X ^ (-0.1595 * δ) * 𝒯.card := by rw [← Real.rpow_add hX0]; ring_nf

end D11Quadrants5
end DigitSums

#print axioms DigitSums.D11Quadrants5.tau_le_rpow
#print axioms DigitSums.D11Quadrants5.tau_le_X001
#print axioms DigitSums.D11Quadrants5.pair_count_R4
#print axioms DigitSums.D11Quadrants5.fibre_card_le
#print axioms DigitSums.D11Quadrants5.triple_count_R4
#print axioms DigitSums.D11Quadrants5.triple_density_R4
#print axioms DigitSums.D11Quadrants5.R4_rpow_core
#print axioms DigitSums.D11Quadrants5.quadA_R4_rpow
#print axioms DigitSums.D11Quadrants5.quadC_R3_rpow
#print axioms DigitSums.D11Quadrants5.quadC_R2_rpow_sum
#print axioms DigitSums.D11Quadrants5.tau_smooth_le
#print axioms DigitSums.D11Quadrants5.K0_le
#print axioms DigitSums.D11Quadrants5.quadA_R2_density
#print axioms DigitSums.D11Quadrants5.quadA_R3_rpow
#print axioms DigitSums.D11Quadrants5.E_all_quadA_wired
#print axioms DigitSums.D11Quadrants5.E_all_quadC_wired
#print axioms DigitSums.D11Quadrants5.fibre_bad_count
#print axioms DigitSums.D11Quadrants5.torus_tuples_case_sum
#print axioms DigitSums.D11Quadrants5.torus_tuples_case_zero
#print axioms DigitSums.D11Quadrants5.torus_hE_tuples
#print axioms DigitSums.D11Quadrants5.torus_eps_rpow
#print axioms DigitSums.D11Quadrants5.torus_2d_tuples
#print axioms DigitSums.D11Quadrants5.j0_equi_tuples
#print axioms DigitSums.D11Quadrants5.j0_equi_rpow
