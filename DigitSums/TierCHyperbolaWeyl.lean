/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L011 (Package 2 — Tier C shared tools T-PER and iterated T-VDC, `BLUEPRINT.md` §3):
1. **T-PER (Hyperbola Separation & Geometric-Block Decoupling)**:
   - `dirichlet_hyperbola_identity`: Exact Dirichlet hyperbola identity for `U * V ≤ X < (U + 1) * (V + 1)`.
   - `dirichlet_hyperbola_sqrt`: Exact specialization at `U = Nat.sqrt X, V = X / U`.
   - `hyperbola_block_decouple_diff`: Exact difference between a decoupled box `[M₀, M₁) × [1, X/M₀]`
     and the hyperbolic region `{(m, n) : m ∈ [M₀, M₁), 1 ≤ n ≤ X / m}`.
   - `hyperbola_block_decouple_bound`: Explicit boundary-strip norm bound on a single block.
   - `hyperbola_partition_decouple_bound`: Full geometric/monotone-partition hyperbola decoupling
     bound with explicit boundary-strip error (used in D11 §2, D12 §6, D10, D8).
2. **T-VDC (Iterated `s`-Fold Weyl / van der Corput Differencing — Cube Form `eq:weyl_cube`)**:
   - `diffOp`, `iterDiff`: Multiplicative discrete difference operator and `s`-fold iteration.
   - `iterDiff_eq_cube_prod`: Exact `{0, 1}^s`-cube product representation of `iterDiff`.
   - `van_der_corput_avg_step`: One-step uniform-average van der Corput inequality from
     `TierCVaughanVDC.van_der_corput_norm`.
   - `van_der_corput_iterated`: Exact `s`-fold iterated Weyl differencing inequality for arbitrary
     shift lengths `H : Fin s → ℕ` (`H j ≥ 1`) and arbitrary step sizes `K : Fin s → ℕ`.
   - `van_der_corput_iterated_split`: Diagonal-separated form splitting off degenerate faces
     (`∃ j, r j = 0`) with explicit bound `T * ∑ j, 1 / H j` when `‖Φ t‖ ≤ 1`.
-/
import Mathlib
import DigitSums.TierCVaughanVDC

set_option autoImplicit false

namespace DigitSums.TierCHyperbolaWeyl

open Finset BigOperators

/-! ## 1. T-PER: Hyperbola Separation and Geometric-Block Decoupling -/

/-- **T-PER (Dirichlet Hyperbola Identity)**:
For any `X U V : ℕ` satisfying `U * V ≤ X` and `X < (U + 1) * (V + 1)` and any `f g : ℕ → ℂ`:
`∑_{1 ≤ m ≤ X} ∑_{1 ≤ n ≤ X / m} f m * g n`
`= (∑_{1 ≤ m ≤ U} f m * ∑_{1 ≤ n ≤ X / m} g n)`
`+ (∑_{1 ≤ n ≤ V} g n * ∑_{1 ≤ m ≤ X / n} f m)`
`- (∑_{1 ≤ m ≤ U} f m) * (∑_{1 ≤ n ≤ V} g n)`. -/
theorem dirichlet_hyperbola_identity {X U V : ℕ}
    (hlo : U * V ≤ X) (hhi : X < (U + 1) * (V + 1)) (f g : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 (X / m), f m * g n =
      (∑ m ∈ Finset.Icc 1 U, f m * ∑ n ∈ Finset.Icc 1 (X / m), g n) +
      (∑ n ∈ Finset.Icc 1 V, g n * ∑ m ∈ Finset.Icc 1 (X / n), f m) -
      (∑ m ∈ Finset.Icc 1 U, f m) * (∑ n ∈ Finset.Icc 1 V, g n) := by
  let S : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter (fun p => p.1 * p.2 ≤ X)
  let A : Finset (ℕ × ℕ) := S.filter (fun p => p.1 ≤ U)
  let B : Finset (ℕ × ℕ) := S.filter (fun p => p.2 ≤ V)
  have hS_union : A ∪ B = S := by
    ext ⟨m, n⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
    · intro hS
      have hmul : m * n ≤ X := (Finset.mem_filter.1 hS).2
      by_cases hm : m ≤ U
      · left; exact ⟨hS, hm⟩
      · right
        refine ⟨hS, ?_⟩
        by_contra hn
        have h1 : U + 1 ≤ m := by omega
        have h2 : V + 1 ≤ n := by omega
        have hprod : (U + 1) * (V + 1) ≤ m * n := Nat.mul_le_mul h1 h2
        omega
  have hAB_inter : A ∩ B = Finset.Icc 1 U ×ˢ Finset.Icc 1 V := by
    ext ⟨m, n⟩
    simp only [A, B, S, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨⟨hm1, _⟩, ⟨hn1, _⟩⟩, _⟩, hmU⟩, ⟨_, hnV⟩⟩
      exact ⟨⟨hm1, hmU⟩, ⟨hn1, hnV⟩⟩
    · rintro ⟨⟨hm1, hmU⟩, ⟨hn1, hnV⟩⟩
      have hmn : m * n ≤ X := (Nat.mul_le_mul hmU hnV).trans hlo
      have hmX : m ≤ X := le_trans (Nat.le_mul_of_pos_right m (by omega)) hmn
      have hnX : n ≤ X := le_trans (Nat.le_mul_of_pos_left n (by omega)) hmn
      exact ⟨⟨⟨⟨⟨hm1, hmX⟩, ⟨hn1, hnX⟩⟩, hmn⟩, hmU⟩, ⟨⟨⟨⟨hm1, hmX⟩, ⟨hn1, hnX⟩⟩, hmn⟩, hnV⟩⟩
  have hincl := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun p : ℕ × ℕ => f p.1 * g p.2)
  rw [hS_union, hAB_inter] at hincl
  -- Express ∑ S as iterated sum over m ∈ Icc 1 X, n ∈ Icc 1 (X / m)
  have hS_eq : ∑ p ∈ S, f p.1 * g p.2 =
      ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 (X / m), f m * g n := by
    rw [Finset.sum_sigma' (Finset.Icc 1 X) (fun m => Finset.Icc 1 (X / m)) (fun m n => f m * g n)]
    refine Finset.sum_nbij' (fun p => ⟨p.1, p.2⟩) (fun q => (q.1, q.2)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨m, n⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      refine ⟨hp.1.1, hp.1.2.1, ?_⟩
      exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hp.2)
    · intro ⟨m, n⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hmul : m * n ≤ X := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le (by omega)).1 hq.2.2
      have hnX : n ≤ X := le_trans (Nat.le_mul_of_pos_left n (by omega)) hmul
      exact ⟨⟨hq.1, ⟨hq.2.1, hnX⟩⟩, hmul⟩
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl
  -- Express ∑ A as iterated sum over m ∈ Icc 1 U, n ∈ Icc 1 (X / m)
  have hA_eq : ∑ p ∈ A, f p.1 * g p.2 =
      ∑ m ∈ Finset.Icc 1 U, f m * ∑ n ∈ Finset.Icc 1 (X / m), g n := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma' (Finset.Icc 1 U) (fun m => Finset.Icc 1 (X / m)) (fun m n => f m * g n)]
    refine Finset.sum_nbij' (fun p => ⟨p.1, p.2⟩) (fun q => (q.1, q.2)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨m, n⟩ hp
      simp only [A, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      refine ⟨⟨hp.1.1.1.1, hp.2⟩, hp.1.1.2.1, ?_⟩
      exact (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hp.1.2)
    · intro ⟨m, n⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      simp only [A, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hmul : m * n ≤ X := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le (by omega)).1 hq.2.2
      have hmX : m ≤ X := le_trans (Nat.le_mul_of_pos_right m (by omega)) hmul
      have hnX : n ≤ X := le_trans (Nat.le_mul_of_pos_left n (by omega)) hmul
      exact ⟨⟨⟨⟨hq.1.1, hmX⟩, ⟨hq.2.1, hnX⟩⟩, hmul⟩, hq.1.2⟩
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; rfl
  -- Express ∑ B as iterated sum over n ∈ Icc 1 V, m ∈ Icc 1 (X / n)
  have hB_eq : ∑ p ∈ B, f p.1 * g p.2 =
      ∑ n ∈ Finset.Icc 1 V, g n * ∑ m ∈ Finset.Icc 1 (X / n), f m := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma' (Finset.Icc 1 V) (fun n => Finset.Icc 1 (X / n)) (fun n m => g n * f m)]
    refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun q => (q.2, q.1)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨m, n⟩ hp
      simp only [B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      refine ⟨⟨hp.1.1.2.1, hp.2⟩, hp.1.1.1.1, ?_⟩
      exact (Nat.le_div_iff_mul_le (by omega)).2 hp.1.2
    · intro ⟨n, m⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      simp only [B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hmul : m * n ≤ X := (Nat.le_div_iff_mul_le (by omega)).1 hq.2.2
      have hmX : m ≤ X := le_trans (Nat.le_mul_of_pos_right m (by omega)) hmul
      have hnX : n ≤ X := le_trans (Nat.le_mul_of_pos_left n (by omega)) hmul
      exact ⟨⟨⟨⟨hq.2.1, hmX⟩, ⟨hq.1.1, hnX⟩⟩, hmul⟩, hq.1.2⟩
    · intro _ _; rfl
    · intro _ _; rfl
    · intro _ _; exact mul_comm _ _
  have hAB_eq : ∑ p ∈ Finset.Icc 1 U ×ˢ Finset.Icc 1 V, f p.1 * g p.2 =
      (∑ m ∈ Finset.Icc 1 U, f m) * (∑ n ∈ Finset.Icc 1 V, g n) := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
  rw [hS_eq, hA_eq, hB_eq, hAB_eq] at hincl
  linear_combination hincl

/-- **T-PER**: Square-root specialization of Dirichlet's hyperbola identity (`U = ⌊√X⌋, V = ⌊X / U⌋`). -/
theorem dirichlet_hyperbola_sqrt {X : ℕ} (hX : 1 ≤ X) (f g : ℕ → ℂ) :
    let U := Nat.sqrt X
    let V := X / U
    ∑ m ∈ Finset.Icc 1 X, ∑ n ∈ Finset.Icc 1 (X / m), f m * g n =
      (∑ m ∈ Finset.Icc 1 U, f m * ∑ n ∈ Finset.Icc 1 (X / m), g n) +
      (∑ n ∈ Finset.Icc 1 V, g n * ∑ m ∈ Finset.Icc 1 (X / n), f m) -
      (∑ m ∈ Finset.Icc 1 U, f m) * (∑ n ∈ Finset.Icc 1 V, g n) := by
  intro U V
  have hU_pos : 1 ≤ U := Nat.le_sqrt.2 (by simpa using hX)
  have hlo : U * V ≤ X := Nat.mul_div_le X U
  have hhi : X < (U + 1) * (V + 1) := by
    have hdiv : X = U * V + X % U := (Nat.div_add_mod X U).symm
    have hmod : X % U < U := Nat.mod_lt X (by omega)
    have hexp : (U + 1) * (V + 1) = U * V + U + V + 1 := by ring
    linarith
  exact dirichlet_hyperbola_identity hlo hhi f g

/-- **T-PER (Single-Block Hyperbola Decoupling Identity)**:
On a block `m ∈ [M₀, M₁)` (`1 ≤ M₀ ≤ M₁`), the difference between the decoupled box
`n ∈ [1, X / M₀]` and the hyperbolic region `n ∈ [1, X / m]` is the exact boundary strip
`n ∈ (X / m, X / M₀]`. -/
theorem hyperbola_block_decouple_diff {M₀ M₁ X : ℕ} (hM₀ : 1 ≤ M₀)
    (α β : ℕ → ℂ) (F : ℕ → ℕ → ℂ) :
    (∑ m ∈ Finset.Ico M₀ M₁, ∑ n ∈ Finset.Icc 1 (X / M₀), α m * β n * F m n) -
    (∑ m ∈ Finset.Ico M₀ M₁, ∑ n ∈ Finset.Icc 1 (X / m), α m * β n * F m n) =
      ∑ m ∈ Finset.Ico M₀ M₁, ∑ n ∈ Finset.Ioc (X / m) (X / M₀), α m * β n * F m n := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hM₀_le : M₀ ≤ m := (Finset.mem_Ico.1 hm).1
  have hdiv : X / m ≤ X / M₀ := Nat.div_le_div_left hM₀_le (by omega)
  have hsplit : Finset.Icc 1 (X / M₀) = Finset.Icc 1 (X / m) ∪ Finset.Ioc (X / m) (X / M₀) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : n ≤ X / m
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨Nat.lt_of_not_ge h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans hdiv⟩
      · exact ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) h1), h2⟩
  have hdisj : Disjoint (Finset.Icc 1 (X / m)) (Finset.Ioc (X / m) (X / M₀)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]

/-- **T-PER (Single-Block Hyperbola Decoupling Bound)**:
For `1 ≤ M₀ ≤ M₁` and `‖F m n‖ ≤ 1`, replacing `m * n ≤ X` by `n ≤ X / M₀` on `m ∈ [M₀, M₁)`
incurs error at most `(∑_{m ∈ [M₀, M₁)} ‖α m‖) * (∑_{n ∈ (X / M₁, X / M₀]} ‖β n‖)`. -/
theorem hyperbola_block_decouple_bound {M₀ M₁ X : ℕ} (hM₀ : 1 ≤ M₀) (_hM : M₀ ≤ M₁)
    (α β : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (hF : ∀ m n, ‖F m n‖ ≤ 1) :
    ‖(∑ m ∈ Finset.Ico M₀ M₁, ∑ n ∈ Finset.Icc 1 (X / m), α m * β n * F m n) -
     (∑ m ∈ Finset.Ico M₀ M₁, ∑ n ∈ Finset.Icc 1 (X / M₀), α m * β n * F m n)‖ ≤
      (∑ m ∈ Finset.Ico M₀ M₁, ‖α m‖) *
        (∑ n ∈ Finset.Ioc (X / M₁) (X / M₀), ‖β n‖) := by
  rw [norm_sub_rev, hyperbola_block_decouple_diff hM₀, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  have hm_ge : M₀ ≤ m := (Finset.mem_Ico.1 hm).1
  have hm_lt : m < M₁ := (Finset.mem_Ico.1 hm).2
  have hsub : Finset.Ioc (X / m) (X / M₀) ⊆ Finset.Ioc (X / M₁) (X / M₀) := by
    intro n hn
    simp only [Finset.mem_Ioc] at hn ⊢
    have hdiv : X / M₁ ≤ X / m := Nat.div_le_div_left hm_lt.le (by omega)
    exact ⟨lt_of_le_of_lt hdiv hn.1, hn.2⟩
  calc ‖∑ n ∈ Finset.Ioc (X / m) (X / M₀), α m * β n * F m n‖
      ≤ ∑ n ∈ Finset.Ioc (X / m) (X / M₀), ‖α m * β n * F m n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc (X / m) (X / M₀), ‖α m‖ * ‖β n‖ := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [norm_mul, norm_mul]
        calc ‖α m‖ * ‖β n‖ * ‖F m n‖ ≤ ‖α m‖ * ‖β n‖ * 1 :=
              mul_le_mul_of_nonneg_left (hF m n) (by positivity)
          _ = ‖α m‖ * ‖β n‖ := mul_one _
    _ = ‖α m‖ * ∑ n ∈ Finset.Ioc (X / m) (X / M₀), ‖β n‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖α m‖ * ∑ n ∈ Finset.Ioc (X / M₁) (X / M₀), ‖β n‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _)
          (norm_nonneg _)

/-- Partitioning `[M 0, M R)` along any monotone sequence `M : ℕ → ℕ`. -/
private lemma sum_Ico_partition (R : ℕ) (M : ℕ → ℕ) (hmono : ∀ r < R, M r ≤ M (r + 1))
    (g : ℕ → ℂ) :
    ∑ m ∈ Finset.Ico (M 0) (M R), g m =
      ∑ r ∈ Finset.range R, ∑ m ∈ Finset.Ico (M r) (M (r + 1)), g m := by
  induction R with
  | zero => simp
  | succ R ih =>
    have h0R : M 0 ≤ M R := by
      clear ih
      induction R with
      | zero => exact le_rfl
      | succ k ihk =>
        exact (ihk (fun r hr => hmono r (by omega))).trans (hmono k (by omega))
    have hRR1 : M R ≤ M (R + 1) := hmono R (Nat.lt_succ_self R)
    rw [Finset.sum_range_succ, ← ih (fun r hr => hmono r (by omega))]
    exact (Finset.sum_Ico_consecutive g h0R hRR1).symm

/-- **T-PER (Partitioned Hyperbola Decoupling Bound)**:
For any monotone partition `1 ≤ M 0 ≤ M 1 ≤ ... ≤ M R` and `‖F m n‖ ≤ 1`, decoupling `m * n ≤ X`
into the `R` boxes `[M r, M (r + 1)) × [1, X / M r]` incurs error bounded by the sum of the
`R` boundary strips `(X / M (r + 1), X / M r]`. -/
theorem hyperbola_partition_decouple_bound {R X : ℕ} (M : ℕ → ℕ)
    (hM₀ : 1 ≤ M 0) (hmono : ∀ r < R, M r ≤ M (r + 1))
    (α β : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (hF : ∀ m n, ‖F m n‖ ≤ 1) :
    ‖(∑ m ∈ Finset.Ico (M 0) (M R), ∑ n ∈ Finset.Icc 1 (X / m), α m * β n * F m n) -
     (∑ r ∈ Finset.range R, ∑ m ∈ Finset.Ico (M r) (M (r + 1)),
        ∑ n ∈ Finset.Icc 1 (X / M r), α m * β n * F m n)‖ ≤
      ∑ r ∈ Finset.range R,
        (∑ m ∈ Finset.Ico (M r) (M (r + 1)), ‖α m‖) *
          (∑ n ∈ Finset.Ioc (X / M (r + 1)) (X / M r), ‖β n‖) := by
  rw [sum_Ico_partition R M hmono, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
  have hrlt : r < R := Finset.mem_range.1 hr
  have hMr_pos : 1 ≤ M r := by
    have h0r : M 0 ≤ M r := by
      clear hr
      induction r with
      | zero => exact le_rfl
      | succ k ihk =>
        exact (ihk (by omega)).trans (hmono k (by omega))
    omega
  exact hyperbola_block_decouple_bound hMr_pos (hmono r hrlt) α β F hF

/-! ## 2. T-VDC: Iterated `s`-Fold Weyl / van der Corput Differencing (`eq:weyl_cube`) -/

/-- One-step multiplicative discrete difference operator: `(Δ_d Φ)(t) = Φ(t + d) * conj(Φ(t))`. -/
def diffOp (d : ℤ) (Φ : ℤ → ℂ) : ℤ → ℂ :=
  fun t => Φ (t + d) * star (Φ t)

lemma diffOp_supp {T : ℕ} {d : ℤ} {Φ : ℤ → ℂ}
    (hsupp : ∀ t : ℤ, (t < 0 ∨ (T : ℤ) ≤ t) → Φ t = 0) :
    ∀ t : ℤ, (t < 0 ∨ (T : ℤ) ≤ t) → diffOp d Φ t = 0 := by
  intro t ht
  simp only [diffOp, hsupp t ht, star_zero, mul_zero]

lemma diffOp_norm_le_one {d : ℤ} {Φ : ℤ → ℂ} (hΦ : ∀ t, ‖Φ t‖ ≤ 1) (t : ℤ) :
    ‖diffOp d Φ t‖ ≤ 1 := by
  simp only [diffOp, norm_mul, norm_star]
  calc ‖Φ (t + d)‖ * ‖Φ t‖ ≤ 1 * 1 :=
        mul_le_mul (hΦ _) (hΦ _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma diffOp_comm (d₁ d₂ : ℤ) (Φ : ℤ → ℂ) :
    diffOp d₁ (diffOp d₂ Φ) = diffOp d₂ (diffOp d₁ Φ) := by
  funext t
  simp only [diffOp, star_mul, star_star]
  have hadd : t + d₁ + d₂ = t + d₂ + d₁ := by ring
  rw [hadd]
  ring

/-- `s`-fold iterated multiplicative discrete difference `Δ_{d_0} ⋯ Δ_{d_{s-1}} Φ`. -/
def iterDiff : (s : ℕ) → (Fin s → ℤ) → (ℤ → ℂ) → (ℤ → ℂ)
  | 0, _, Φ => Φ
  | s + 1, d, Φ => diffOp (d 0) (iterDiff s (fun i => d i.succ) Φ)

lemma iterDiff_supp {T : ℕ} (s : ℕ) (d : Fin s → ℤ) {Φ : ℤ → ℂ}
    (hsupp : ∀ t : ℤ, (t < 0 ∨ (T : ℤ) ≤ t) → Φ t = 0) :
    ∀ t : ℤ, (t < 0 ∨ (T : ℤ) ≤ t) → iterDiff s d Φ t = 0 := by
  induction s with
  | zero => exact hsupp
  | succ s ih => exact diffOp_supp (ih (fun i => d i.succ))

lemma iterDiff_norm_le_one (s : ℕ) (d : Fin s → ℤ) {Φ : ℤ → ℂ}
    (hΦ : ∀ t, ‖Φ t‖ ≤ 1) (t : ℤ) :
    ‖iterDiff s d Φ t‖ ≤ 1 := by
  induction s generalizing t with
  | zero => exact hΦ t
  | succ s ih => exact diffOp_norm_le_one (fun u => ih (fun i => d i.succ) u) t

lemma iterDiff_comm_diffOp (s : ℕ) (d : Fin s → ℤ) (d₀ : ℤ) (Φ : ℤ → ℂ) :
    iterDiff s d (diffOp d₀ Φ) = diffOp d₀ (iterDiff s d Φ) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [iterDiff]
    rw [ih (fun i => d i.succ), diffOp_comm]

/-- **T-VDC (Exact `{0, 1}^s`-Cube Product Formula)**:
`iterDiff s d Φ t` equals the alternating product over `ω : Fin s → Bool` of
`Φ(t + ∑_{ω i = true} d i)` (conjugated when the number of `false` coordinates of `ω` is odd). -/
theorem iterDiff_eq_cube_prod (s : ℕ) (d : Fin s → ℤ) (Φ : ℤ → ℂ) (t : ℤ) :
    iterDiff s d Φ t =
      ∏ ω : Fin s → Bool,
        (if (Finset.univ.filter (fun i : Fin s => ω i = false)).card % 2 = 0
         then Φ (t + ∑ i : Fin s, if ω i then d i else 0)
         else star (Φ (t + ∑ i : Fin s, if ω i then d i else 0))) := by
  induction s generalizing t with
  | zero =>
    simp [iterDiff]
  | succ s ih =>
    simp only [iterDiff, diffOp]
    rw [ih (fun i => d i.succ) (t + d 0), ih (fun i => d i.succ) t, star_prod]
    -- Reindex Fin (s + 1) → Bool as Bool × (Fin s → Bool) via Fin.cons
    let eEquiv : (Bool × (Fin s → Bool)) ≃ (Fin (s + 1) → Bool) :=
      { toFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
        invFun := fun ω => (ω 0, fun i => ω i.succ)
        left_inv := fun ⟨b, ω⟩ => by ext <;> simp
        right_inv := fun ω => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Equiv.prod_comp eEquiv]
    rw [Fintype.prod_prod_type, Fintype.prod_bool]
    congr 1
    · -- ω 0 = true
      refine Finset.prod_congr rfl fun ω _ => ?_
      have hcard : (Finset.univ.filter (fun i : Fin (s + 1) => Fin.cons (α := fun _ => Bool) true ω i = false)).card =
          (Finset.univ.filter (fun i : Fin s => ω i = false)).card := by
        rw [Fin.univ_succ, Finset.filter_cons]
        simp only [Fin.cons_zero, Bool.true_eq_false, ↓reduceIte]
        rw [Finset.filter_map, Finset.card_map]
        rfl
      have hsum : ∑ i : Fin (s + 1), (if Fin.cons (α := fun _ => Bool) true ω i then d i else 0) =
          d 0 + ∑ i : Fin s, (if ω i then d i.succ else 0) := by
        rw [Fin.sum_univ_succ]; simp
      dsimp only [eEquiv, Equiv.coe_fn_mk]
      simp only [hcard, hsum, add_assoc]
    · -- ω 0 = false
      refine Finset.prod_congr rfl fun ω _ => ?_
      have hcard : (Finset.univ.filter (fun i : Fin (s + 1) => Fin.cons (α := fun _ => Bool) false ω i = false)).card =
          (Finset.univ.filter (fun i : Fin s => ω i = false)).card + 1 := by
        rw [Fin.univ_succ, Finset.filter_cons]
        simp only [Fin.cons_zero, ↓reduceIte, Finset.card_cons]
        rw [Finset.filter_map, Finset.card_map]
        rfl
      have hsum : ∑ i : Fin (s + 1), (if Fin.cons (α := fun _ => Bool) false ω i then d i else 0) =
          ∑ i : Fin s, (if ω i then d i.succ else 0) := by
        rw [Fin.sum_univ_succ]; simp
      dsimp only [eEquiv, Equiv.coe_fn_mk]
      simp only [hcard, hsum]
      split_ifs with h1 h2
      · omega
      · rfl
      · simp
      · omega

/-- **T-VDC (One-Step Uniform-Average Form)**:
From `TierCVaughanVDC.van_der_corput_norm`, absorbing `r = 0` (`∑ ‖Φ t‖^2 = ‖∑ diffOp 0 Φ t‖`)
and bounding `1 - r / H ≤ 1` yields:
`‖∑_{t < T} Φ t‖^2 ≤ 2 * (T + (H - 1) * K) * ((1 / H) * ∑_{r < H} ‖∑_{t < T} diffOp (r * K) Φ t‖)`. -/
theorem van_der_corput_avg_step {T H K : ℕ} (hH : 1 ≤ H)
    (Φ : ℤ → ℂ) (hsupp : ∀ t : ℤ, (t < 0 ∨ (T : ℤ) ≤ t) → Φ t = 0) :
    ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), Φ t‖ ^ 2 ≤
      (2 * ((T + (H - 1) * K : ℕ) : ℝ)) *
        ((1 / (H : ℝ)) * ∑ r ∈ Finset.range H,
          ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), diffOp ((r * K : ℕ) : ℤ) Φ t‖) := by
  have h1 := DigitSums.TierCVaughanVDC.van_der_corput_norm (T := T) (H := H) (K := K) hH Φ hsupp
  have hHpos : (0 : ℝ) < (H : ℝ) := by positivity
  -- Identify r = 0 term: ∑ ‖Φ t‖^2 = ‖∑ diffOp 0 Φ t‖
  have hr0 : ∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), ‖Φ t‖ ^ 2 =
      ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), diffOp ((0 * K : ℕ) : ℤ) Φ t‖ := by
    have hsumC : ∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), diffOp ((0 * K : ℕ) : ℤ) Φ t =
        ((∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), ‖Φ t‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [diffOp, zero_mul, Nat.cast_zero, add_zero]
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]
    rw [hsumC, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  -- Split Finset.range H into {0} and Finset.Ico 1 H
  have hrange : Finset.range H = insert 0 (Finset.Ico 1 H) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not : (0 : ℕ) ∉ Finset.Ico 1 H := by simp
  have hbound_inner :
      (∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), ‖Φ t‖ ^ 2) +
        2 * ∑ r ∈ Finset.Ico 1 H, (1 - (r : ℝ) / (H : ℝ)) *
          ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), Φ (t + (r * K : ℕ)) * star (Φ t)‖ ≤
      2 * ∑ r ∈ Finset.range H,
        ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), diffOp ((r * K : ℕ) : ℤ) Φ t‖ := by
    rw [hrange, Finset.sum_insert h0_not, mul_add]
    apply add_le_add
    · rw [hr0]; linarith [norm_nonneg (∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), diffOp ((0 * K : ℕ) : ℤ) Φ t)]
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine Finset.sum_le_sum fun r _ => ?_
      have hw : 1 - (r : ℝ) / (H : ℝ) ≤ 1 := by
        have : 0 ≤ (r : ℝ) / (H : ℝ) := by positivity
        linarith
      exact mul_le_of_le_one_left (norm_nonneg _) hw
  have h2 : (H : ℝ) * ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), Φ t‖ ^ 2 ≤
      ((T + (H - 1) * K : ℕ) : ℝ) *
        (2 * ∑ r ∈ Finset.range H,
          ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), diffOp ((r * K : ℕ) : ℤ) Φ t‖) :=
    h1.trans (mul_le_mul_of_nonneg_left hbound_inner (by positivity))
  have h3 : ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), Φ t‖ ^ 2 ≤
      (((T + (H - 1) * K : ℕ) : ℝ) *
        (2 * ∑ r ∈ Finset.range H,
          ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), diffOp ((r * K : ℕ) : ℤ) Φ t‖)) / (H : ℝ) :=
    (le_div_iff₀ hHpos).2 (by linarith)
  refine h3.trans_eq ?_
  ring

/-- Power-mean (Jensen) inequality for exponent `2^s` on a uniform average over a nonempty finset:
`((1 / |S|) ∑_{x ∈ S} a x)^(2^s) ≤ (1 / |S|) ∑_{x ∈ S} (a x)^(2^s)` for `a x ≥ 0`. -/
private lemma avg_pow_two_pow_le {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (a : α → ℝ) (ha : ∀ x ∈ S, 0 ≤ a x) (s : ℕ) :
    ((1 / (S.card : ℝ)) * ∑ x ∈ S, a x) ^ (2 ^ s) ≤
      (1 / (S.card : ℝ)) * ∑ x ∈ S, (a x) ^ (2 ^ s) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, pow_mul, pow_two]
    have hnonneg : 0 ≤ ((1 / (S.card : ℝ)) * ∑ x ∈ S, a x) ^ (2 ^ s) :=
      pow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg ha)) _
    have hstep1 : (((1 / (S.card : ℝ)) * ∑ x ∈ S, a x) ^ (2 ^ s)) *
        (((1 / (S.card : ℝ)) * ∑ x ∈ S, a x) ^ (2 ^ s)) ≤
        ((1 / (S.card : ℝ)) * ∑ x ∈ S, (a x) ^ (2 ^ s)) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul ih ih hnonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun x hx => pow_nonneg (ha x hx) _))
    refine hstep1.trans ?_
    have hCS : (∑ x ∈ S, (a x) ^ (2 ^ s)) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, ((a x) ^ (2 ^ s)) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    calc ((1 / (S.card : ℝ)) * ∑ x ∈ S, (a x) ^ (2 ^ s)) ^ 2
        = (1 / (S.card : ℝ)) ^ 2 * (∑ x ∈ S, (a x) ^ (2 ^ s)) ^ 2 := mul_pow _ _ 2
      _ ≤ (1 / (S.card : ℝ)) ^ 2 * ((S.card : ℝ) * ∑ x ∈ S, ((a x) ^ (2 ^ s)) ^ 2) :=
          mul_le_mul_of_nonneg_left hCS (by positivity)
      _ = (1 / (S.card : ℝ)) * ∑ x ∈ S, (a x) ^ (2 ^ s * 2) := by
          have hpow : ∀ x, ((a x) ^ (2 ^ s)) ^ 2 = (a x) ^ (2 ^ s * 2) := fun x => (pow_mul _ _ _).symm
          simp_rw [hpow]
          field_simp

/-- **T-VDC (Iterated `s`-Fold Weyl / van der Corput Differencing Inequality, Cube Form `eq:weyl_cube`)**:
For any `s ≥ 0`, `T : ℕ`, shift lengths `H : Fin s → ℕ` with `H j ≥ 1`, step sizes `K : Fin s → ℕ`,
and `Φ : ℤ → ℂ` supported on `[0, T)`:
`‖∑_{t ∈ [0, T)} Φ t‖^(2^s) ≤ (∏_{j : Fin s} (2 * (T + (H j - 1) * K j))^(2^(s - 1 - j))) *`
`(1 / ∏_{j : Fin s} H j) * ∑_{r : Fin s → ℕ, r j < H j} ‖∑_{t ∈ [0, T)} iterDiff s (r_j K_j) Φ t‖`. -/
theorem van_der_corput_iterated (s : ℕ) {T : ℕ}
    (H K : Fin s → ℕ) (hH : ∀ j, 1 ≤ H j)
    (Φ : ℤ → ℂ) (hsupp : ∀ t : ℤ, (t < 0 ∨ (T : ℤ) ≤ t) → Φ t = 0) :
    ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), Φ t‖ ^ (2 ^ s) ≤
      (∏ j : Fin s, (2 * ((T + (H j - 1) * K j : ℕ) : ℝ)) ^ (2 ^ (s - 1 - j.1))) *
        ((1 / (∏ j : Fin s, (H j : ℝ))) *
          ∑ r ∈ Fintype.piFinset (fun j : Fin s => Finset.range (H j)),
            ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ),
              iterDiff s (fun j => ((r j * K j : ℕ) : ℤ)) Φ t‖) := by
  induction s generalizing Φ with
  | zero =>
    simp only [pow_zero, pow_one, Finset.univ_eq_empty, Finset.prod_empty, div_one, one_mul,
      iterDiff]
    have hcard : (Fintype.piFinset (fun j : Fin 0 => Finset.range (H j))).card = 1 := by
      rw [Fintype.card_piFinset]; simp
    have hne : (Fintype.piFinset (fun j : Fin 0 => Finset.range (H j))).Nonempty :=
      Finset.card_pos.1 (by omega)
    rw [Finset.sum_const, hcard, one_nsmul]
  | succ s ih =>
    -- Step 1: apply van_der_corput_avg_step at j = 0, then raise to power 2^s
    have hstep0 := van_der_corput_avg_step (T := T) (H := H 0) (K := K 0) (hH 0) Φ hsupp
    have hpow0 : (‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), Φ t‖ ^ 2) ^ (2 ^ s) ≤
        ((2 * ((T + (H 0 - 1) * K 0 : ℕ) : ℝ)) *
          ((1 / (H 0 : ℝ)) * ∑ r₀ ∈ Finset.range (H 0),
            ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), diffOp ((r₀ * K 0 : ℕ) : ℤ) Φ t‖)) ^ (2 ^ s) :=
      pow_le_pow_left₀ (sq_nonneg _) hstep0 (2 ^ s)
    rw [← pow_mul, mul_comm 2 (2 ^ s), ← pow_succ, mul_pow] at hpow0
    -- Step 2: apply avg_pow_two_pow_le over r₀ ∈ Finset.range (H 0)
    have hne0 : (Finset.range (H 0)).Nonempty := Finset.nonempty_range_iff.2 (by have := hH 0; omega)
    have hjensen := avg_pow_two_pow_le (Finset.range (H 0)) hne0
      (fun r₀ => ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), diffOp ((r₀ * K 0 : ℕ) : ℤ) Φ t‖)
      (fun _ _ => norm_nonneg _) s
    rw [Finset.card_range] at hjensen
    -- Step 3: apply IH to each diffOp (r₀ * K 0) Φ
    have hih_sum : ∑ r₀ ∈ Finset.range (H 0),
        ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), diffOp ((r₀ * K 0 : ℕ) : ℤ) Φ t‖ ^ (2 ^ s) ≤
        ∑ r₀ ∈ Finset.range (H 0),
          (∏ j : Fin s, (2 * ((T + (H j.succ - 1) * K j.succ : ℕ) : ℝ)) ^ (2 ^ (s - 1 - j.1))) *
            ((1 / (∏ j : Fin s, (H j.succ : ℝ))) *
              ∑ r' ∈ Fintype.piFinset (fun j : Fin s => Finset.range (H j.succ)),
                ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ),
                  iterDiff s (fun j => ((r' j * K j.succ : ℕ) : ℤ))
                    (diffOp ((r₀ * K 0 : ℕ) : ℤ) Φ) t‖) :=
      Finset.sum_le_sum fun r₀ _ =>
        ih (fun j => H j.succ) (fun j => K j.succ) (fun j => hH j.succ)
          (diffOp ((r₀ * K 0 : ℕ) : ℤ) Φ) (diffOp_supp hsupp)
    -- Rewrite the double sum over (r₀, r') as the single sum over piFinset (Fin (s + 1))
    have hpi_sum : ∑ r₀ ∈ Finset.range (H 0),
        ∑ r' ∈ Fintype.piFinset (fun j : Fin s => Finset.range (H j.succ)),
          ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ),
            iterDiff s (fun j => ((r' j * K j.succ : ℕ) : ℤ))
              (diffOp ((r₀ * K 0 : ℕ) : ℤ) Φ) t‖ =
        ∑ r ∈ Fintype.piFinset (fun j : Fin (s + 1) => Finset.range (H j)),
          ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ),
            iterDiff (s + 1) (fun j => ((r j * K j : ℕ) : ℤ)) Φ t‖ := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij'
        (fun p => Fin.cons p.1 p.2)
        (fun r => (r 0, fun j => r j.succ)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨r₀, r'⟩ hp
        simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
        intro j
        refine Fin.cases ?_ ?_ j
        · simpa using hp.1
        · intro i; simpa using hp.2 i
      · intro r hr
        simp only [Fintype.mem_piFinset, Finset.mem_product] at hr ⊢
        exact ⟨hr 0, fun j => hr j.succ⟩
      · intro ⟨r₀, r'⟩ _; ext <;> simp
      · intro r _; ext j; refine Fin.cases ?_ ?_ j <;> simp
      · intro ⟨r₀, r'⟩ _
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        have hcomm := congrFun (iterDiff_comm_diffOp s (fun j => ((r' j * K j.succ : ℕ) : ℤ))
          ((r₀ * K 0 : ℕ) : ℤ) Φ) t
        rw [hcomm]
        simp [iterDiff]
    -- Combine constants
    have hprod_A : ∏ j : Fin (s + 1), (2 * ((T + (H j - 1) * K j : ℕ) : ℝ)) ^ (2 ^ (s - j.1)) =
        (2 * ((T + (H 0 - 1) * K 0 : ℕ) : ℝ)) ^ (2 ^ s) *
          ∏ j : Fin s, (2 * ((T + (H j.succ - 1) * K j.succ : ℕ) : ℝ)) ^ (2 ^ (s - 1 - j.1)) := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have heq : s - (j.1 + 1) = s - 1 - j.1 := by omega
      rw [heq]
    have hprod_H : ∏ j : Fin (s + 1), (H j : ℝ) = (H 0 : ℝ) * ∏ j : Fin s, (H j.succ : ℝ) :=
      Fin.prod_univ_succ (fun j => (H j : ℝ))
    have hcombine :
        (2 * ((T + (H 0 - 1) * K 0 : ℕ) : ℝ)) ^ (2 ^ s) *
          ((1 / (H 0 : ℝ)) *
            ∑ r₀ ∈ Finset.range (H 0),
              (∏ j : Fin s, (2 * ((T + (H j.succ - 1) * K j.succ : ℕ) : ℝ)) ^ (2 ^ (s - 1 - j.1))) *
                ((1 / (∏ j : Fin s, (H j.succ : ℝ))) *
                  ∑ r' ∈ Fintype.piFinset (fun j : Fin s => Finset.range (H j.succ)),
                    ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ),
                      iterDiff s (fun j => ((r' j * K j.succ : ℕ) : ℤ))
                        (diffOp ((r₀ * K 0 : ℕ) : ℤ) Φ) t‖)) =
        (∏ j : Fin (s + 1), (2 * ((T + (H j - 1) * K j : ℕ) : ℝ)) ^ (2 ^ (s - j.1))) *
          ((1 / (∏ j : Fin (s + 1), (H j : ℝ))) *
            ∑ r ∈ Fintype.piFinset (fun j : Fin (s + 1) => Finset.range (H j)),
              ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ),
                iterDiff (s + 1) (fun j => ((r j * K j : ℕ) : ℤ)) Φ t‖) := by
      simp_rw [← Finset.mul_sum]
      rw [hpi_sum, hprod_A, hprod_H]
      ring
    calc ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), Φ t‖ ^ (2 ^ (s + 1))
        ≤ (2 * ((T + (H 0 - 1) * K 0 : ℕ) : ℝ)) ^ (2 ^ s) *
            ((1 / (H 0 : ℝ)) * ∑ r₀ ∈ Finset.range (H 0),
              ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), diffOp ((r₀ * K 0 : ℕ) : ℤ) Φ t‖) ^ (2 ^ s) := hpow0
      _ ≤ (2 * ((T + (H 0 - 1) * K 0 : ℕ) : ℝ)) ^ (2 ^ s) *
            ((1 / (H 0 : ℝ)) * ∑ r₀ ∈ Finset.range (H 0),
              ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), diffOp ((r₀ * K 0 : ℕ) : ℤ) Φ t‖ ^ (2 ^ s)) :=
          mul_le_mul_of_nonneg_left hjensen (by positivity)
      _ ≤ (2 * ((T + (H 0 - 1) * K 0 : ℕ) : ℝ)) ^ (2 ^ s) *
            ((1 / (H 0 : ℝ)) *
              ∑ r₀ ∈ Finset.range (H 0),
                (∏ j : Fin s, (2 * ((T + (H j.succ - 1) * K j.succ : ℕ) : ℝ)) ^ (2 ^ (s - 1 - j.1))) *
                  ((1 / (∏ j : Fin s, (H j.succ : ℝ))) *
                    ∑ r' ∈ Fintype.piFinset (fun j : Fin s => Finset.range (H j.succ)),
                      ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ),
                        iterDiff s (fun j => ((r' j * K j.succ : ℕ) : ℤ))
                          (diffOp ((r₀ * K 0 : ℕ) : ℤ) Φ) t‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hih_sum (by positivity)) (by positivity)
      _ = _ := by simpa only [Nat.add_sub_cancel] using hcombine

/-- **T-VDC (Diagonal-Separated `s`-Fold Weyl Differencing Inequality)**:
Under `‖Φ t‖ ≤ 1`, separating the degenerate faces (`∃ j, r j = 0`, bounded trivially by
`T * ∑ j, 1 / H j`) from the strictly positive shift tuples `r ∈ ∏_j [1, H j)` yields the
standard `eq:weyl_cube` bound ready for D11 §5 and D12 §5. -/
theorem van_der_corput_iterated_split (s : ℕ) {T : ℕ}
    (H K : Fin s → ℕ) (hH : ∀ j, 1 ≤ H j)
    (Φ : ℤ → ℂ) (hsupp : ∀ t : ℤ, (t < 0 ∨ (T : ℤ) ≤ t) → Φ t = 0)
    (hΦ : ∀ t, ‖Φ t‖ ≤ 1) :
    ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), Φ t‖ ^ (2 ^ s) ≤
      (∏ j : Fin s, (2 * ((T + (H j - 1) * K j : ℕ) : ℝ)) ^ (2 ^ (s - 1 - j.1))) *
        ((T : ℝ) * (∑ j : Fin s, (1 / (H j : ℝ))) +
          (1 / (∏ j : Fin s, (H j : ℝ))) *
            ∑ r ∈ Fintype.piFinset (fun j : Fin s => Finset.Ico 1 (H j)),
              ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ),
                iterDiff s (fun j => ((r j * K j : ℕ) : ℤ)) Φ t‖) := by
  refine (van_der_corput_iterated s H K hH Φ hsupp).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => by positivity)
  let All := Fintype.piFinset (fun j : Fin s => Finset.range (H j))
  let Pos := Fintype.piFinset (fun j : Fin s => Finset.Ico 1 (H j))
  have hsub : Pos ⊆ All := by
    intro r hr
    simp only [Pos, All, Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_range] at hr ⊢
    exact fun j => (hr j).2
  have hsplit : ∑ r ∈ All,
      ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), iterDiff s (fun j => ((r j * K j : ℕ) : ℤ)) Φ t‖ =
      (∑ r ∈ All \ Pos,
        ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), iterDiff s (fun j => ((r j * K j : ℕ) : ℤ)) Φ t‖) +
      (∑ r ∈ Pos,
        ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), iterDiff s (fun j => ((r j * K j : ℕ) : ℤ)) Φ t‖) :=
    (Finset.sum_sdiff hsub).symm
  rw [hsplit, mul_add]
  apply add_le_add _ le_rfl
  -- Bound each degenerate term by T
  have hterm : ∀ r ∈ All \ Pos,
      ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), iterDiff s (fun j => ((r j * K j : ℕ) : ℤ)) Φ t‖ ≤ (T : ℝ) := by
    intro r _
    calc ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), iterDiff s (fun j => ((r j * K j : ℕ) : ℤ)) Φ t‖
        ≤ ∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ), ‖iterDiff s (fun j => ((r j * K j : ℕ) : ℤ)) Φ t‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _t ∈ Finset.Ico (0 : ℤ) (T : ℤ), (1 : ℝ) :=
          Finset.sum_le_sum fun t _ => iterDiff_norm_le_one s _ hΦ t
      _ = (T : ℝ) := by simp [Int.card_Ico]
  -- Bound (All \ Pos).card ≤ ∑ j, (∏ i ≠ j, H i)
  have hdiag_cover : All \ Pos ⊆ Finset.univ.biUnion (fun j : Fin s => All.filter (fun r => r j = 0)) := by
    intro r hr
    rw [Finset.mem_sdiff] at hr
    have hnot : ¬ (∀ j, 1 ≤ r j ∧ r j < H j) := by
      simpa [Pos, Fintype.mem_piFinset, Finset.mem_Ico] using hr.2
    push Not at hnot
    obtain ⟨j, hj⟩ := hnot
    have hlt : r j < H j := Finset.mem_range.1 ((Fintype.mem_piFinset.1 hr.1) j)
    have h0 : r j = 0 := by
      have : ¬ (1 ≤ r j) := fun h1 => not_lt.2 (hj h1) hlt
      omega
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_filter.2 ⟨hr.1, h0⟩⟩
  have hface_card : ∀ j : Fin s,
      ((All.filter (fun r => r j = 0)).card : ℝ) * (H j : ℝ) = ∏ i : Fin s, (H i : ℝ) := by
    intro j
    have hfilt : All.filter (fun r => r j = 0) =
        Fintype.piFinset (fun i : Fin s => if i = j then ({0} : Finset ℕ) else Finset.range (H i)) := by
      ext r
      simp only [All, Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨hr, hj0⟩ i
        split_ifs with hij
        · subst hij; simp [hj0]
        · exact hr i
      · intro hr
        refine ⟨fun i => ?_, ?_⟩
        · have hi := hr i
          split_ifs at hi with hij
          · subst hij
            have h0 : r i = 0 := Finset.mem_singleton.1 hi
            rw [h0]; exact Finset.mem_range.2 (by have := hH i; omega)
          · exact hi
        · have hj := hr j
          simp only [↓reduceIte, Finset.mem_singleton] at hj
          exact hj
    rw [hfilt, Fintype.card_piFinset]
    have hprod_nat : (∏ i : Fin s, (if i = j then ({0} : Finset ℕ) else Finset.range (H i)).card) * H j =
        ∏ i : Fin s, H i := by
      rw [← Finset.prod_erase_mul Finset.univ (fun i => (if i = j then ({0} : Finset ℕ) else Finset.range (H i)).card)
        (Finset.mem_univ j)]
      simp only [↓reduceIte, Finset.card_singleton, mul_one]
      rw [← Finset.prod_erase_mul Finset.univ H (Finset.mem_univ j)]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ j := (Finset.mem_erase.1 hi).1
      simp [hne]
    exact_mod_cast hprod_nat
  have hprod_pos : (0 : ℝ) < ∏ i : Fin s, (H i : ℝ) :=
    Finset.prod_pos fun i _ => by have := hH i; positivity
  have hcard_le : ((All \ Pos).card : ℝ) / (∏ i : Fin s, (H i : ℝ)) ≤
      ∑ j : Fin s, (1 / (H j : ℝ)) := by
    have h1 : (All \ Pos).card ≤ ∑ j : Fin s, (All.filter (fun r => r j = 0)).card :=
      (Finset.card_le_card hdiag_cover).trans Finset.card_biUnion_le
    have h1R : ((All \ Pos).card : ℝ) ≤ ∑ j : Fin s, ((All.filter (fun r => r j = 0)).card : ℝ) := by
      exact_mod_cast h1
    calc ((All \ Pos).card : ℝ) / (∏ i : Fin s, (H i : ℝ))
        ≤ (∑ j : Fin s, ((All.filter (fun r => r j = 0)).card : ℝ)) / (∏ i : Fin s, (H i : ℝ)) :=
          div_le_div_of_nonneg_right h1R hprod_pos.le
      _ = ∑ j : Fin s, ((All.filter (fun r => r j = 0)).card : ℝ) / (∏ i : Fin s, (H i : ℝ)) :=
          Finset.sum_div _ _ _
      _ = ∑ j : Fin s, (1 / (H j : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hHj_pos : (H j : ℝ) ≠ 0 := by have := hH j; positivity
          have hf := hface_card j
          have hc_ne : ((All.filter (fun r => r j = 0)).card : ℝ) ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hf; exact hprod_pos.ne' hf.symm
          rw [← hf]
          field_simp
  calc (1 / (∏ i : Fin s, (H i : ℝ))) *
        ∑ r ∈ All \ Pos, ‖∑ t ∈ Finset.Ico (0 : ℤ) (T : ℤ),
          iterDiff s (fun j => ((r j * K j : ℕ) : ℤ)) Φ t‖
      ≤ (1 / (∏ i : Fin s, (H i : ℝ))) * ∑ _r ∈ All \ Pos, (T : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (T : ℝ) * (((All \ Pos).card : ℝ) / (∏ i : Fin s, (H i : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (T : ℝ) * ∑ j : Fin s, (1 / (H j : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard_le (by positivity)

end DigitSums.TierCHyperbolaWeyl

#print axioms DigitSums.TierCHyperbolaWeyl.dirichlet_hyperbola_identity
#print axioms DigitSums.TierCHyperbolaWeyl.dirichlet_hyperbola_sqrt
#print axioms DigitSums.TierCHyperbolaWeyl.hyperbola_block_decouple_diff
#print axioms DigitSums.TierCHyperbolaWeyl.hyperbola_block_decouple_bound
#print axioms DigitSums.TierCHyperbolaWeyl.hyperbola_partition_decouple_bound
#print axioms DigitSums.TierCHyperbolaWeyl.iterDiff_eq_cube_prod
#print axioms DigitSums.TierCHyperbolaWeyl.van_der_corput_avg_step
#print axioms DigitSums.TierCHyperbolaWeyl.van_der_corput_iterated
#print axioms DigitSums.TierCHyperbolaWeyl.van_der_corput_iterated_split
