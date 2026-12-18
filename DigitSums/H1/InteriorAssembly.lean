import Mathlib
import DigitSums.H1.RedMDefs
import DigitSums.H1.SpecFinal
import DigitSums.H1.LowerBlock
import DigitSums.H1.BoundedCoeffs
import DigitSums.H1.LogFreeFactor
import DigitSums.H1.TwoLongFactors
import DigitSums.H1.VaughanMu
import DigitSums.H1.VaughanLambda
import DigitSums.H1.LiouvilleSquares
import DigitSums.H1.SquareDiscard
import DigitSums.H1.PrimeTransfer
import DigitSums.H1.PrimesInRange

/-!
# `thm:interior` assembly (nodes I-A .. I-E)

Paper: `Paper1-v3.0.tex`, `thm:interior` l. 2094-2131, proof l. 2436-2475.

Main results (all in `DigitSums.H1.IntAsm`):
* `box_bound`      (I-B) a trilinear dyadic box saves a power (free factor / two long factors /
                    `prop:both` case split);
* `tri_assembly`   (I-A) dyadic decomposition of a filtered triple sum into `(K+1)³` boxes;
* `upper_mu_lam`, `upper_liou` (I-C) `S_μ, S_Λ, S_λ ≪ N^{1-c}` for `N^z ≤ Q ≤ 4N^z`;
* `lift_step`, `interior_large` (I-D) down to `1/2 ≤ Q ≤ N^θ` via the lower block lemma;
* `interior_of`    (I-E) `RedM.propBothStatement → SpecFinal.interiorFinalStatement`.

`RedM.propBothStatement` is used only as a hypothesis; no sorried theorem is used.
Every `N^{o(1)}` loss is explicit: `(Kn+1)³ ≤ 64 log³(128N)` boxes, coefficient bounds `B⁴`
(`B ≤ 2 log(128N)` for `Λ`, `B ≤ C_ε N^ε` for the grouped `λ` coefficient and for grouped
divisor-bounded coefficients), `log(128N)` from the `log`-weighted free factor, and the
`log L (1 + log(8Q'L)/log L) ≤ ℓ(1+ℓ)` factor of the lower block lemma; each is absorbed by a
fixed fraction of the power saving.
-/

/-! ## Part: FF -/
section

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace IntAsm


open FreeFactorAux in
theorem free_factor_quarter (σ η κ : ℝ) (hσ : 0 < σ) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ (N ξ Q U V : ℝ), 2 ≤ N → Spec.heightAtLeast N ξ (N ^ σ) →
      N ^ κ ≤ Q → 1 / 4 ≤ U → Q * N ^ η ≤ V → N ≤ U * V → U * V ≤ 4 * N →
    ∀ (α : ℕ → ℂ), (∀ u, ‖α u‖ ≤ 1) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L R : ℕ → ℝ),
      ∑ q ∈ Spec.dyadic Q,
          ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
              if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
              then α u * Spec.e (ξ * (u * v : ℕ)) else 0‖
        ≤ C * N ^ (1 - c) := by
  obtain ⟨c0, hc0, C0, hDM⟩ := diophantine_mean σ (min η κ) hσ (lt_min hη hκ)
  set ε := c0 / 2 with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨Cτ, hCτ, hτ⟩ := P2SubpowerAux.tau_bound ε hεpos
  set C0' := max C0 0 with hC0'
  refine ⟨c0 / 2, by positivity, 32 * Cτ * (16 : ℝ) ^ ε * C0', ?_⟩
  intro N ξ Q U V hN hH hQ hU hV hUV1 hUV2 α hα a ha L R
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hNκ : 0 < N ^ κ := Real.rpow_pos_of_pos hN0 κ
  have hQpos : 0 < Q := lt_of_lt_of_le hNκ hQ
  have hNη1 : 1 ≤ N ^ η := Real.one_le_rpow hN1 hη.le
  have hQV : Q ≤ V := by nlinarith
  have hU0 : 0 < U := by linarith
  set J := V / Q with hJdef
  set Y := 4 * Q * U with hYdef
  have hJpos : 0 < J := div_pos (by linarith) hQpos
  have hY0 : 0 ≤ Y := by positivity
  have hminη : N ^ (min η κ) ≤ N ^ η :=
    Real.rpow_le_rpow_of_exponent_le hN1 (min_le_left _ _)
  have hminκ : N ^ (min η κ) ≤ N ^ κ :=
    Real.rpow_le_rpow_of_exponent_le hN1 (min_le_right _ _)
  have hJ : N ^ (min η κ) ≤ J := by
    refine hminη.trans ?_
    rw [hJdef, le_div_iff₀ hQpos]; linarith
  have hY : N ^ (min η κ) ≤ Y := by
    refine hminκ.trans (hQ.trans ?_)
    rw [hYdef]; nlinarith
  have hJY' : J * Y = 4 * (U * V) := by
    rw [hJdef, hYdef]; field_simp
  have hJY : N ≤ J * Y := by rw [hJY']; nlinarith
  have hdm := hDM N ξ J Y hN hH hJ hY hJY
  set M := ⌊Y⌋₊ with hMdef
  set g : ℕ → ℝ := fun j => sawMin J ((j : ℝ) * ξ) with hg
  have hgnn : ∀ j, 0 ≤ g j := fun j => sawMin_nonneg _ _ hJpos.le
  -- Step A: inner bound
  have stepA : ∀ q ∈ Spec.dyadic Q,
      ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
          if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
          then α u * Spec.e (ξ * (u * v : ℕ)) else 0‖
        ≤ ∑ u ∈ Spec.dy U, (2 * J) * g (u * q) := by
    intro q hq
    have hqr := mem_dyadic_real Q hQpos.le q hq
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun u _ => ?_))
    have hfac : (∑ v ∈ Spec.dy V,
          if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
          then α u * Spec.e (ξ * (u * v : ℕ)) else 0)
        = α u * ∑ v ∈ Spec.dy V,
          (if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
          then Spec.e (ξ * ((u * v : ℕ) : ℝ)) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      split_ifs <;> simp
    rw [hfac, norm_mul]
    have hin := inner V Q ξ (L q) (R q) q u (a q) hQpos hqr.1 hQV (ha q)
    have hαu := hα u
    calc ‖α u‖ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hαu (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hin
  have hgroup := group (Spec.dyadic Q) (Spec.dy U) M g hgnn
    (fun q hq => by
      have := (mem_dyadic_real Q hQpos.le q hq).1
      have h0 : (0 : ℝ) < q := lt_trans hQpos this
      have : 0 < q := by exact_mod_cast h0
      omega)
    (fun u hu => by
      have := (mem_dy_real U hU0.le u hu).1
      have h0 : (0 : ℝ) < u := lt_trans hU0 this
      have : 0 < u := by exact_mod_cast h0
      omega)
    (fun q hq u hu => by
      have h1 := (mem_dyadic_real Q hQpos.le q hq).2
      have h2 := (mem_dy_real U hU0.le u hu).2
      rw [hMdef]
      apply Nat.le_floor
      push_cast
      have : (u : ℝ) * q ≤ (2 * U) * (2 * Q) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
      rw [hYdef]; linarith)
  -- tau step
  have hMY : (M : ℝ) ≤ Y := Nat.floor_le hY0
  have hY16 : Y ≤ 16 * N := by
    rw [hYdef]
    have : Q * U ≤ V * U := mul_le_mul_of_nonneg_right hQV hU0.le
    nlinarith
  have hMε : (M : ℝ) ^ ε ≤ (16 : ℝ) ^ ε * N ^ ε := by
    rw [← Real.mul_rpow (by norm_num) hN0.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (hMY.trans hY16) hεpos.le
  have htau : ∑ j ∈ Finset.Icc 1 M, ((j.divisors.card : ℕ) : ℝ) * g j
      ≤ Cτ * ((16 : ℝ) ^ ε * N ^ ε) * ∑ j ∈ Finset.Icc 1 M, g j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_Icc] at hj
    apply mul_le_mul_of_nonneg_right _ (hgnn j)
    refine (hτ j hj.1).trans ?_
    apply mul_le_mul_of_nonneg_left _ hCτ.le
    refine le_trans ?_ hMε
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj.2) hεpos.le
  have hdm' : ∑ j ∈ Finset.Icc 1 M, g j ≤ C0' * N ^ (-c0) * Y := by
    refine hdm.trans ?_
    apply mul_le_mul_of_nonneg_right _ hY0
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN0.le _)
  have hC0' : 0 ≤ C0' := le_max_right _ _
  have hexp : N ^ (1 - c0 / 2) = N * (N ^ ε * N ^ (-c0)) := by
    rw [← Real.rpow_add hN0]
    have h1 : (1 - c0 / 2) = 1 + (ε + -c0) := by rw [hε]; ring
    rw [h1, Real.rpow_add hN0, Real.rpow_one]
  have hP : 0 ≤ Cτ * (16 : ℝ) ^ ε * C0' * (N ^ ε * N ^ (-c0)) := by positivity
  calc _ ≤ ∑ q ∈ Spec.dyadic Q, ∑ u ∈ Spec.dy U, (2 * J) * g (u * q) :=
        Finset.sum_le_sum stepA
    _ = (2 * J) * ∑ q ∈ Spec.dyadic Q, ∑ u ∈ Spec.dy U, g (u * q) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun q _ => by rw [Finset.mul_sum])
    _ ≤ (2 * J) * ∑ j ∈ Finset.Icc 1 M, ((j.divisors.card : ℕ) : ℝ) * g j :=
        mul_le_mul_of_nonneg_left hgroup (by linarith)
    _ ≤ (2 * J) * (Cτ * ((16 : ℝ) ^ ε * N ^ ε) * (C0' * N ^ (-c0) * Y)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        refine htau.trans ?_
        apply mul_le_mul_of_nonneg_left hdm'
        positivity
    _ = (Cτ * (16 : ℝ) ^ ε * C0' * (N ^ ε * N ^ (-c0))) * (2 * (J * Y)) := by ring
    _ ≤ (Cτ * (16 : ℝ) ^ ε * C0' * (N ^ ε * N ^ (-c0))) * (32 * N) := by
        apply mul_le_mul_of_nonneg_left _ hP
        rw [hJY']; linarith
    _ = 32 * Cτ * (16 : ℝ) ^ ε * C0' * N ^ (1 - c0 / 2) := by rw [hexp]; ring



open FreeFactorAux LogFreeFactorAux in
theorem log_free_factor_quarter (σ η κ : ℝ) (hσ : 0 < σ) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ (N ξ Q U V : ℝ), 2 ≤ N → Spec.heightAtLeast N ξ (N ^ σ) →
      N ^ κ ≤ Q → 1 / 4 ≤ U → Q * N ^ η ≤ V → N ≤ U * V → U * V ≤ 4 * N →
    ∀ (α : ℕ → ℂ), (∀ u, ‖α u‖ ≤ 1) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L R : ℕ → ℝ),
      ∑ q ∈ Spec.dyadic Q,
          ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
              if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
              then α u * (Real.log v : ℂ) * Spec.e (ξ * (u * v : ℕ)) else 0‖
        ≤ C * Real.log (4 * N) * N ^ (1 - c) := by
  obtain ⟨c0, hc0, C0, hDM⟩ := diophantine_mean σ (min η κ) hσ (lt_min hη hκ)
  set ε := c0 / 2 with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨Cτ, hCτ, hτ⟩ := P2SubpowerAux.tau_bound ε hεpos
  set C0' := max C0 0 with hC0'
  refine ⟨c0 / 2, by positivity, 2 * (32 * Cτ * (16 : ℝ) ^ ε * C0'), ?_⟩
  intro N ξ Q U V hN hH hQ hU hV hUV1 hUV2 α hα a ha L R
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hNκ : 0 < N ^ κ := Real.rpow_pos_of_pos hN0 κ
  have hNκ1 : 1 ≤ N ^ κ := Real.one_le_rpow hN1 hκ.le
  have hQpos : 0 < Q := lt_of_lt_of_le hNκ hQ
  have hNη1 : 1 ≤ N ^ η := Real.one_le_rpow hN1 hη.le
  have hQV : Q ≤ V := by nlinarith
  have hV1 : 1 ≤ V := by linarith
  have hU0 : 0 < U := by linarith
  set J := V / Q with hJdef
  set Y := 4 * Q * U with hYdef
  have hJpos : 0 < J := div_pos (by linarith) hQpos
  have hY0 : 0 ≤ Y := by positivity
  have hminη : N ^ (min η κ) ≤ N ^ η :=
    Real.rpow_le_rpow_of_exponent_le hN1 (min_le_left _ _)
  have hminκ : N ^ (min η κ) ≤ N ^ κ :=
    Real.rpow_le_rpow_of_exponent_le hN1 (min_le_right _ _)
  have hJ : N ^ (min η κ) ≤ J := by
    refine hminη.trans ?_
    rw [hJdef, le_div_iff₀ hQpos]; linarith
  have hY : N ^ (min η κ) ≤ Y := by
    refine hminκ.trans (hQ.trans ?_)
    rw [hYdef]; nlinarith
  have hJY' : J * Y = 4 * (U * V) := by
    rw [hJdef, hYdef]; field_simp
  have hJY : N ≤ J * Y := by rw [hJY']; nlinarith
  have hdm := hDM N ξ J Y hN hH hJ hY hJY
  set M := ⌊Y⌋₊ with hMdef
  set g : ℕ → ℝ := fun j => sawMin J ((j : ℝ) * ξ) with hg
  have hgnn : ∀ j, 0 ≤ g j := fun j => sawMin_nonneg _ _ hJpos.le
  set lg := Real.log (2 * V) with hlg
  have hlg0 : 0 ≤ lg := Real.log_nonneg (by linarith)
  -- Step A: inner bound
  have stepA : ∀ q ∈ Spec.dyadic Q,
      ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
          if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
          then α u * (Real.log v : ℂ) * Spec.e (ξ * (u * v : ℕ)) else 0‖
        ≤ ∑ u ∈ Spec.dy U, lg * ((2 * J) * g (u * q)) := by
    intro q hq
    have hqr := mem_dyadic_real Q hQpos.le q hq
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun u _ => ?_))
    have hfac : (∑ v ∈ Spec.dy V,
          if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
          then α u * (Real.log v : ℂ) * Spec.e (ξ * (u * v : ℕ)) else 0)
        = α u * ∑ v ∈ Spec.dy V,
          (if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
          then (Real.log v : ℂ) * Spec.e (ξ * ((u * v : ℕ) : ℝ)) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      split_ifs <;> ring
    rw [hfac, norm_mul]
    have hin := inner_log V Q ξ (L q) (R q) q u (a q) hQpos hqr.1 hQV hV1 (ha q)
    have hαu := hα u
    calc ‖α u‖ * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hαu (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hin
  have hgroup := group (Spec.dyadic Q) (Spec.dy U) M g hgnn
    (fun q hq => by
      have := (mem_dyadic_real Q hQpos.le q hq).1
      have h0 : (0 : ℝ) < q := lt_trans hQpos this
      have : 0 < q := by exact_mod_cast h0
      omega)
    (fun u hu => by
      have := (mem_dy_real U hU0.le u hu).1
      have h0 : (0 : ℝ) < u := lt_trans hU0 this
      have : 0 < u := by exact_mod_cast h0
      omega)
    (fun q hq u hu => by
      have h1 := (mem_dyadic_real Q hQpos.le q hq).2
      have h2 := (mem_dy_real U hU0.le u hu).2
      rw [hMdef]
      apply Nat.le_floor
      push_cast
      have : (u : ℝ) * q ≤ (2 * U) * (2 * Q) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
      rw [hYdef]; linarith)
  -- tau step
  have hMY : (M : ℝ) ≤ Y := Nat.floor_le hY0
  have hY16 : Y ≤ 16 * N := by
    rw [hYdef]
    have : Q * U ≤ V * U := mul_le_mul_of_nonneg_right hQV hU0.le
    nlinarith
  have hMε : (M : ℝ) ^ ε ≤ (16 : ℝ) ^ ε * N ^ ε := by
    rw [← Real.mul_rpow (by norm_num) hN0.le]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (hMY.trans hY16) hεpos.le
  have htau : ∑ j ∈ Finset.Icc 1 M, ((j.divisors.card : ℕ) : ℝ) * g j
      ≤ Cτ * ((16 : ℝ) ^ ε * N ^ ε) * ∑ j ∈ Finset.Icc 1 M, g j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rw [Finset.mem_Icc] at hj
    apply mul_le_mul_of_nonneg_right _ (hgnn j)
    refine (hτ j hj.1).trans ?_
    apply mul_le_mul_of_nonneg_left _ hCτ.le
    refine le_trans ?_ hMε
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hj.2) hεpos.le
  have hdm' : ∑ j ∈ Finset.Icc 1 M, g j ≤ C0' * N ^ (-c0) * Y := by
    refine hdm.trans ?_
    apply mul_le_mul_of_nonneg_right _ hY0
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN0.le _)
  have hC0' : 0 ≤ C0' := le_max_right _ _
  have hexp : N ^ (1 - c0 / 2) = N * (N ^ ε * N ^ (-c0)) := by
    rw [← Real.rpow_add hN0]
    have h1 : (1 - c0 / 2) = 1 + (ε + -c0) := by rw [hε]; ring
    rw [h1, Real.rpow_add hN0, Real.rpow_one]
  have hP : 0 ≤ Cτ * (16 : ℝ) ^ ε * C0' * (N ^ ε * N ^ (-c0)) := by positivity
  have hmain : (2 * J) * ∑ q ∈ Spec.dyadic Q, ∑ u ∈ Spec.dy U, g (u * q)
      ≤ 32 * Cτ * (16 : ℝ) ^ ε * C0' * N ^ (1 - c0 / 2) := by
    calc (2 * J) * ∑ q ∈ Spec.dyadic Q, ∑ u ∈ Spec.dy U, g (u * q)
        ≤ (2 * J) * ∑ j ∈ Finset.Icc 1 M, ((j.divisors.card : ℕ) : ℝ) * g j :=
          mul_le_mul_of_nonneg_left hgroup (by linarith)
      _ ≤ (2 * J) * (Cτ * ((16 : ℝ) ^ ε * N ^ ε) * (C0' * N ^ (-c0) * Y)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          refine htau.trans ?_
          apply mul_le_mul_of_nonneg_left hdm'
          positivity
      _ = (Cτ * (16 : ℝ) ^ ε * C0' * (N ^ ε * N ^ (-c0))) * (2 * (J * Y)) := by ring
      _ ≤ (Cτ * (16 : ℝ) ^ ε * C0' * (N ^ ε * N ^ (-c0))) * (32 * N) := by
          apply mul_le_mul_of_nonneg_left _ hP
          rw [hJY']; linarith
      _ = 32 * Cτ * (16 : ℝ) ^ ε * C0' * N ^ (1 - c0 / 2) := by rw [hexp]; ring
  -- log bound
  have hV4 : V ≤ 16 * N := by nlinarith
  have hlgN : lg ≤ 2 * Real.log (4 * N) := by
    have h8 : lg ≤ Real.log (8 * (4 * N)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h8
    have h2 : Real.log 8 ≤ Real.log (4 * N) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hK : 0 ≤ 32 * Cτ * (16 : ℝ) ^ ε * C0' * N ^ (1 - c0 / 2) := by positivity
  calc _ ≤ ∑ q ∈ Spec.dyadic Q, ∑ u ∈ Spec.dy U, lg * ((2 * J) * g (u * q)) :=
        Finset.sum_le_sum stepA
    _ = lg * ((2 * J) * ∑ q ∈ Spec.dyadic Q, ∑ u ∈ Spec.dy U, g (u * q)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ (2 * Real.log (4 * N)) * (32 * Cτ * (16 : ℝ) ^ ε * C0' * N ^ (1 - c0 / 2)) :=
        mul_le_mul hlgN hmain (mul_nonneg (by linarith)
          (Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun u _ => hgnn _)))) (by linarith)
    _ = 2 * (32 * Cτ * (16 : ℝ) ^ ε * C0') * Real.log (4 * N) * N ^ (1 - c0 / 2) := by ring


end IntAsm
end DigitSums.H1
end

/-! ## Part: Tools -/
section

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace IntAsm

/-! ## Generic bilinear form, scale changes, and the three bilinear tools -/

/-- The bilinear inner sum for one modulus: `u ∼ U`, `v ∼ V`, `uv ∈ [L, R]`, `uv ≡ a (q)`. -/
def bil (U V ξ : ℝ) (α β : ℕ → ℂ) (q a : ℕ) (L R : ℝ) : ℂ :=
  ∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
    if L ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R ∧ u * v ≡ a [MOD q]
    then α u * β v * Spec.e (ξ * (u * v : ℕ)) else 0

/-- The modulus sum of `‖bil‖` over `q ∼ Q`. -/
def bilS (Q U V ξ : ℝ) (α β : ℕ → ℂ) (a : ℕ → ℕ) (L R : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Spec.dyadic Q, ‖bil U V ξ α β q (a q) (L q) (R q)‖

lemma mem_dy_iff {A : ℝ} (hA : 0 ≤ A) (m : ℕ) : m ∈ Spec.dy A ↔ A < m ∧ (m : ℝ) ≤ 2 * A := by
  unfold Spec.dy
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff (by linarith)]
  tauto

lemma pos_of_mem_dy {A : ℝ} (hA : 0 ≤ A) {m : ℕ} (h : m ∈ Spec.dy A) : 1 ≤ m := by
  have := ((mem_dy_iff hA m).1 h).1
  have : (0 : ℝ) < m := lt_of_le_of_lt hA this
  exact_mod_cast this

lemma bil_congr (U V ξ : ℝ) (α α' β β' : ℕ → ℂ) (q a : ℕ) (L R : ℝ)
    (hα : ∀ u ∈ Spec.dy U, α u = α' u) (hβ : ∀ v ∈ Spec.dy V, β v = β' v) :
    bil U V ξ α β q a L R = bil U V ξ α' β' q a L R := by
  unfold bil
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  rw [hα u hu, hβ v hv]

lemma bil_smul (U V ξ : ℝ) (α β : ℕ → ℂ) (k1 k2 : ℂ) (q a : ℕ) (L R : ℝ) :
    bil U V ξ (fun u => k1 * α u) (fun v => k2 * β v) q a L R
      = k1 * k2 * bil U V ξ α β q a L R := by
  unfold bil
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

lemma bil_sum_left {ι : Type*} (s : Finset ι) (U V ξ : ℝ) (α : ι → ℕ → ℂ) (β : ℕ → ℂ)
    (q a : ℕ) (L R : ℝ) :
    bil U V ξ (fun u => ∑ i ∈ s, α i u) β q a L R = ∑ i ∈ s, bil U V ξ (α i) β q a L R := by
  unfold bil
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [Finset.sum_mul, Finset.sum_mul]
  · simp

lemma bil_sum_right {ι : Type*} (s : Finset ι) (U V ξ : ℝ) (α : ℕ → ℂ) (β : ι → ℕ → ℂ)
    (q a : ℕ) (L R : ℝ) :
    bil U V ξ α (fun v => ∑ i ∈ s, β i v) q a L R = ∑ i ∈ s, bil U V ξ α (β i) q a L R := by
  unfold bil
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [Finset.mul_sum, Finset.sum_mul]
  · simp

/-! ### Real-analysis helpers -/

lemma eventually_rpow (t : ℝ) (ht : 0 < t) (M : ℝ) : ∃ N0 : ℝ, 1 ≤ N0 ∧ ∀ N, N0 ≤ N → M ≤ N ^ t := by
  refine ⟨max 1 (|M| ^ t⁻¹), le_max_left _ _, fun N hN => ?_⟩
  have h0 : 0 ≤ |M| ^ t⁻¹ := Real.rpow_nonneg (abs_nonneg _) _
  have h1 : |M| ^ t⁻¹ ≤ N := (le_max_right _ _).trans hN
  calc M ≤ |M| := le_abs_self M
    _ = (|M| ^ t⁻¹) ^ t := (Real.rpow_inv_rpow (abs_nonneg M) ht.ne').symm
    _ ≤ N ^ t := Real.rpow_le_rpow h0 h1 ht.le

/-- `(cN)^s ≤ c N^s` for `c ≥ 1`, `0 ≤ s ≤ 1`. -/
lemma rpow_mul_le (c N s : ℝ) (hc : 1 ≤ c) (hN : 0 ≤ N) (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (c * N) ^ s ≤ c * N ^ s := by
  rw [Real.mul_rpow (by linarith) hN]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN _)
  calc c ^ s ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc hs1
    _ = c := Real.rpow_one c

/-- Transfer of the saving from the scale `N'` to `N` (`1 ≤ N' ≤ 32 N`). -/
lemma scale_pow (K N N' c c' : ℝ) (hK : 0 ≤ K) (hN' : 1 ≤ N') (hNN : N' ≤ 32 * N)
    (hc' : 0 < c') (hc'2 : c' ≤ 1 / 2) (hcc : c' ≤ c) :
    K * N' ^ (1 - c) ≤ 32 * K * N ^ (1 - c') := by
  have hN : 0 ≤ N := by linarith
  have h1 : N' ^ (1 - c) ≤ N' ^ (1 - c') := Real.rpow_le_rpow_of_exponent_le hN' (by linarith)
  have h2 : N' ^ (1 - c') ≤ (32 * N) ^ (1 - c') :=
    Real.rpow_le_rpow (by linarith) hNN (by linarith)
  have h3 := rpow_mul_le 32 N (1 - c') (by norm_num) hN (by linarith) (by linarith)
  calc K * N' ^ (1 - c) ≤ K * (32 * N ^ (1 - c')) :=
        mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) hK
    _ = 32 * K * N ^ (1 - c') := by ring

/-- Height transfer between comparable scales. -/
lemma height_transfer {N N' ξ σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hN : 1 ≤ N)
    (h1 : N / 128 ≤ N') (h2 : N' ≤ 32 * N) (hbig : 4096 ≤ N ^ (σ / 2))
    (hH : Spec.heightAtLeast N ξ (N ^ σ)) : Spec.heightAtLeast N' ξ (N' ^ (σ / 2)) := by
  intro j hj
  have hHj := hH j hj
  have hN0 : 0 ≤ N := by linarith
  have hd : 0 ≤ Spec.dnint ((j : ℝ) * ξ) := abs_nonneg _
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hN'0 : 0 ≤ N' := le_trans (by positivity) h1
  have hA : N' ^ (σ / 2) ≤ 32 * N ^ (σ / 2) :=
    (Real.rpow_le_rpow hN'0 h2 (by linarith)).trans
      (rpow_mul_le 32 N (σ / 2) (by norm_num) hN0 (by linarith) (by linarith))
  have hB : N ^ σ = N ^ (σ / 2) * N ^ (σ / 2) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  have hC : (j : ℝ) + N * Spec.dnint ((j : ℝ) * ξ)
      ≤ 128 * ((j : ℝ) + N' * Spec.dnint ((j : ℝ) * ξ)) := by
    have : N * Spec.dnint ((j : ℝ) * ξ) ≤ 128 * (N' * Spec.dnint ((j : ℝ) * ξ)) := by
      have := mul_le_mul_of_nonneg_right h1 hd
      nlinarith
    nlinarith
  have hpos : 0 ≤ N ^ (σ / 2) := Real.rpow_nonneg hN0 _
  nlinarith

lemma tau2_eq (n : ℕ) : Spec.tauK 2 n = (n.divisors.card : ℝ) := by
  unfold Spec.tauK
  have : (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ 2 = ArithmeticFunction.sigma 0 := by
    rw [sq, ← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.pow_zero_eq_zeta]
  rw [this, ArithmeticFunction.sigma_zero_apply]

lemma one_le_tau2 {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Spec.tauK 2 n := by
  rw [tau2_eq]
  have : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
  exact_mod_cast this

lemma tau2_nonneg (n : ℕ) : 0 ≤ Spec.tauK 2 n := by rw [tau2_eq]; positivity

/-! ### Tool 1: free factor (`l. 2108`), rescaled -/

/-- Free-factor estimate (paper l. 2108) at a comparable scale `N' = UV ∈ [N/128, 32N]`,
coefficients bounded by `B`, `u` of length `U ≥ 1/4`. -/
theorem tool_free (σ η κ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℝ, ∀ N, N0 ≤ N →
    ∀ (ξ Q U V B : ℝ), Spec.heightAtLeast N ξ (N ^ σ) → N ^ κ ≤ Q → 1 / 4 ≤ U →
      8 * Q * N ^ η ≤ V → N / 128 ≤ U * V → U * V ≤ 32 * N → 1 ≤ B →
    ∀ (α : ℕ → ℂ), (∀ u, ‖α u‖ ≤ B) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L R : ℕ → ℝ),
      bilS Q U V ξ α (fun _ => 1) a L R ≤ C * B * N ^ (1 - c) := by
  obtain ⟨c, hc, C, h⟩ := free_factor_quarter (σ / 2) η (κ / 2) (by linarith) hη (by linarith)
  obtain ⟨N1, hN1, hN1'⟩ := eventually_rpow (σ / 2) (by linarith) 4096
  refine ⟨min c (1 / 2), lt_min hc (by norm_num), min_le_right _ _, 32 * max C 0 * 1,
    by positivity, max N1 256, fun N hN => ?_⟩
  intro ξ Q U V B hH hQ hU hV hUV1 hUV2 hB α hα a ha L R
  have hN256 : 256 ≤ N := (le_max_right _ _).trans hN
  have hN0 : 0 ≤ N := by linarith
  set N' := U * V with hN'
  have hN'2 : 2 ≤ N' := by linarith
  have hH' := height_transfer hσ hσ1 (by linarith) hUV1 hUV2 (hN1' N ((le_max_left _ _).trans hN)) hH
  have hQ' : N' ^ (κ / 2) ≤ Q := by
    refine le_trans ?_ hQ
    have : N' ≤ N * N := by nlinarith
    calc N' ^ (κ / 2) ≤ (N * N) ^ (κ / 2) := Real.rpow_le_rpow (by linarith) this (by linarith)
      _ = N ^ κ := by rw [Real.mul_rpow hN0 hN0, ← Real.rpow_add (by linarith)]; ring_nf
  have hQ0 : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) κ) hQ
  have hV' : Q * N' ^ η ≤ V := by
    refine le_trans ?_ hV
    have h32 : (32 : ℝ) ^ η ≤ 8 := by
      calc (32 : ℝ) ^ η ≤ 32 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hη1
        _ ≤ 8 := by
          rw [show (8 : ℝ) = (64 : ℝ) ^ (1 / 2 : ℝ) by
            rw [show (64 : ℝ) = 8 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
          exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    have : N' ^ η ≤ 8 * N ^ η := by
      calc N' ^ η ≤ (32 * N) ^ η := Real.rpow_le_rpow (by linarith) hUV2 hη.le
        _ = 32 ^ η * N ^ η := Real.mul_rpow (by norm_num) hN0
        _ ≤ 8 * N ^ η := mul_le_mul_of_nonneg_right h32 (Real.rpow_nonneg hN0 _)
    nlinarith
  have hB0 : 0 < B := by linarith
  have hα' : ∀ u, ‖(fun u => (B : ℂ)⁻¹ * α u) u‖ ≤ 1 := by
    intro u
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB0.le]
    rw [inv_mul_le_iff₀ hB0, mul_one]; exact hα u
  have key := h N' ξ Q U V hN'2 hH' hQ' hU hV' le_rfl (by linarith) _ hα' a ha L R
  have heq : ∀ q, ‖bil U V ξ α (fun _ => 1) q (a q) (L q) (R q)‖ = B *
      ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
          if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
          then (fun u => (B : ℂ)⁻¹ * α u) u * Spec.e (ξ * (u * v : ℕ)) else 0‖ := by
    intro q
    have e1 : (∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
          if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
          then (fun u => (B : ℂ)⁻¹ * α u) u * Spec.e (ξ * (u * v : ℕ)) else 0)
        = (B : ℂ)⁻¹ * bil U V ξ α (fun _ => 1) q (a q) (L q) (R q) := by
      unfold bil
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp; ring
    rw [e1, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB0.le]
    field_simp
  unfold bilS
  simp_rw [heq]
  rw [← Finset.mul_sum]
  have hsc := scale_pow (max C 0) N N' c (min c (1 / 2)) (le_max_right _ _) (by linarith) hUV2
    (lt_min hc (by norm_num)) (min_le_right _ _) (min_le_left _ _)
  calc B * _ ≤ B * (C * N' ^ (1 - c)) := mul_le_mul_of_nonneg_left key hB0.le
    _ ≤ B * (max C 0 * N' ^ (1 - c)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (by linarith) _)) hB0.le
    _ ≤ B * (32 * max C 0 * N ^ (1 - min c (1 / 2))) := mul_le_mul_of_nonneg_left hsc hB0.le
    _ = 32 * max C 0 * 1 * B * N ^ (1 - min c (1 / 2)) := by ring

end IntAsm
end DigitSums.H1
end

/-! ## Part: Tools2 -/
section

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace IntAsm

/-- Common scale facts used by the rescaled tools. -/
lemma scale_facts (κ η : ℝ) (hκ : 0 < κ) (hη : 0 < η) (hη1 : η ≤ 1 / 2) (N N' Q : ℝ)
    (hN : 256 ≤ N) (h1 : N / 128 ≤ N') (h2 : N' ≤ 32 * N) (hQ : N ^ κ ≤ Q) :
    2 ≤ N' ∧ N' ^ (κ / 2) ≤ Q ∧ 0 < Q ∧ N' ^ η ≤ 8 * N ^ η := by
  have hN0 : 0 ≤ N := by linarith
  refine ⟨by linarith, ?_, lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) κ) hQ, ?_⟩
  · refine le_trans ?_ hQ
    have : N' ≤ N * N := by nlinarith
    calc N' ^ (κ / 2) ≤ (N * N) ^ (κ / 2) := Real.rpow_le_rpow (by linarith) this (by linarith)
      _ = N ^ κ := by rw [Real.mul_rpow hN0 hN0, ← Real.rpow_add (by linarith)]; ring_nf
  · have h32 : (32 : ℝ) ^ η ≤ 8 := by
      calc (32 : ℝ) ^ η ≤ 32 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hη1
        _ ≤ 8 := by
          rw [show (8 : ℝ) = (64 : ℝ) ^ (1 / 2 : ℝ) by
            rw [show (64 : ℝ) = 8 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
          exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    calc N' ^ η ≤ (32 * N) ^ η := Real.rpow_le_rpow (by linarith) h2 hη.le
      _ = 32 ^ η * N ^ η := Real.mul_rpow (by norm_num) hN0
      _ ≤ 8 * N ^ η := mul_le_mul_of_nonneg_right h32 (Real.rpow_nonneg hN0 _)

/-! ### Tool 2: free factor with `log v` (`l. 2108`, "partial summation permits a logarithm") -/

theorem tool_logfree (σ η κ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℝ, ∀ N, N0 ≤ N →
    ∀ (ξ Q U V B : ℝ), Spec.heightAtLeast N ξ (N ^ σ) → N ^ κ ≤ Q → 1 / 4 ≤ U →
      8 * Q * N ^ η ≤ V → N / 128 ≤ U * V → U * V ≤ 32 * N → 1 ≤ B →
    ∀ (α : ℕ → ℂ), (∀ u, ‖α u‖ ≤ B) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L R : ℕ → ℝ),
      bilS Q U V ξ α (fun v => (Real.log v : ℂ)) a L R
        ≤ C * B * Real.log (128 * N) * N ^ (1 - c) := by
  obtain ⟨c, hc, C, h⟩ := log_free_factor_quarter (σ / 2) η (κ / 2) (by linarith) hη (by linarith)
  obtain ⟨N1, hN1, hN1'⟩ := eventually_rpow (σ / 2) (by linarith) 4096
  refine ⟨min c (1 / 2), lt_min hc (by norm_num), min_le_right _ _, 32 * max C 0,
    by positivity, max N1 256, fun N hN => ?_⟩
  intro ξ Q U V B hH hQ hU hV hUV1 hUV2 hB α hα a ha L R
  have hN256 : 256 ≤ N := (le_max_right _ _).trans hN
  set N' := U * V with hN'
  obtain ⟨hN'2, hQ', hQ0, hη'⟩ := scale_facts κ η hκ hη hη1 N N' Q hN256 hUV1 hUV2 hQ
  have hH' := height_transfer hσ hσ1 (by linarith) hUV1 hUV2 (hN1' N ((le_max_left _ _).trans hN)) hH
  have hV' : Q * N' ^ η ≤ V := by nlinarith
  have hB0 : 0 < B := by linarith
  have hα' : ∀ u, ‖(fun u => (B : ℂ)⁻¹ * α u) u‖ ≤ 1 := by
    intro u
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB0.le]
    rw [inv_mul_le_iff₀ hB0, mul_one]; exact hα u
  have key := h N' ξ Q U V hN'2 hH' hQ' hU hV' le_rfl (by linarith) _ hα' a ha L R
  have heq : ∀ q, ‖bil U V ξ α (fun v => (Real.log v : ℂ)) q (a q) (L q) (R q)‖ = B *
      ‖∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
          if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
          then (fun u => (B : ℂ)⁻¹ * α u) u * (Real.log v : ℂ) * Spec.e (ξ * (u * v : ℕ))
          else 0‖ := by
    intro q
    have e1 : (∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
          if L q ≤ ((u * v : ℕ) : ℝ) ∧ ((u * v : ℕ) : ℝ) ≤ R q ∧ u * v ≡ a q [MOD q]
          then (fun u => (B : ℂ)⁻¹ * α u) u * (Real.log v : ℂ) * Spec.e (ξ * (u * v : ℕ))
          else 0)
        = (B : ℂ)⁻¹ * bil U V ξ α (fun v => (Real.log v : ℂ)) q (a q) (L q) (R q) := by
      unfold bil
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp; ring
    rw [e1, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB0.le]
    field_simp
  unfold bilS
  simp_rw [heq]
  rw [← Finset.mul_sum]
  have hsc := scale_pow (max C 0) N N' c (min c (1 / 2)) (le_max_right _ _) (by linarith) hUV2
    (lt_min hc (by norm_num)) (min_le_right _ _) (min_le_left _ _)
  have hlog : Real.log (4 * N') ≤ Real.log (128 * N) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog0 : 0 ≤ Real.log (4 * N') := Real.log_nonneg (by linarith)
  have hrp : 0 ≤ N' ^ (1 - c) := Real.rpow_nonneg (by linarith) _
  calc B * _ ≤ B * (C * Real.log (4 * N') * N' ^ (1 - c)) := mul_le_mul_of_nonneg_left key hB0.le
    _ ≤ B * (Real.log (4 * N') * (max C 0 * N' ^ (1 - c))) := by
        apply mul_le_mul_of_nonneg_left _ hB0.le
        have := mul_le_mul_of_nonneg_right (le_max_left C 0) (mul_nonneg hlog0 hrp)
        nlinarith
    _ ≤ B * (Real.log (128 * N) * (32 * max C 0 * N ^ (1 - min c (1 / 2)))) := by
        apply mul_le_mul_of_nonneg_left _ hB0.le
        exact mul_le_mul hlog hsc (mul_nonneg (le_max_right _ _) hrp) (hlog0.trans hlog)
    _ = 32 * max C 0 * B * Real.log (128 * N) * N ^ (1 - min c (1 / 2)) := by ring

/-! ### Tool 3: two long factors (`l. 2110-2116`) -/

theorem tool_two (σ η κ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℝ, ∀ N, N0 ≤ N →
    ∀ (ξ Q U V B : ℝ), Spec.heightAtLeast N ξ (N ^ σ) → N ^ κ ≤ Q →
      8 * Q * N ^ η ≤ U → 8 * Q * N ^ η ≤ V → N / 128 ≤ U * V → U * V ≤ 32 * N → 1 ≤ B →
    ∀ (α β : ℕ → ℂ), (∀ u, ‖α u‖ ≤ B) → (∀ v, ‖β v‖ ≤ B) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L R : ℕ → ℝ),
      bilS Q U V ξ α β a L R ≤ C * B ^ 2 * N ^ (1 - c) := by
  obtain ⟨c, hc, C, h⟩ := two_long_factors_B (σ / 2) η (κ / 2) (by linarith) hη (by linarith)
  obtain ⟨N1, hN1, hN1'⟩ := eventually_rpow (σ / 2) (by linarith) 4096
  refine ⟨min c (1 / 2), lt_min hc (by norm_num), min_le_right _ _, 32 * max C 0,
    by positivity, max N1 256, fun N hN => ?_⟩
  intro ξ Q U V B hH hQ hU hV hUV1 hUV2 hB α β hα hβ a ha L R
  have hN256 : 256 ≤ N := (le_max_right _ _).trans hN
  set N' := U * V with hN'
  obtain ⟨hN'2, hQ', hQ0, hη'⟩ := scale_facts κ η hκ hη hη1 N N' Q hN256 hUV1 hUV2 hQ
  have hH' := height_transfer hσ hσ1 (by linarith) hUV1 hUV2 (hN1' N ((le_max_left _ _).trans hN)) hH
  have hU' : Q * N' ^ η ≤ U := by nlinarith
  have hV' : Q * N' ^ η ≤ V := by nlinarith
  have key := h N' ξ Q U V B hN'2 hH' hQ' hU' hV' le_rfl (by linarith) hB α β hα hβ a ha L R
  have hsc := scale_pow (max C 0 * B ^ 2) N N' c (min c (1 / 2)) (by positivity) (by linarith) hUV2
    (lt_min hc (by norm_num)) (min_le_right _ _) (min_le_left _ _)
  have hrp : 0 ≤ N' ^ (1 - c) := Real.rpow_nonneg (by linarith) _
  unfold bilS bil
  calc _ ≤ C * B ^ 2 * N' ^ (1 - c) := key
    _ ≤ max C 0 * B ^ 2 * N' ^ (1 - c) := by
        apply mul_le_mul_of_nonneg_right _ hrp
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ 32 * (max C 0 * B ^ 2) * N ^ (1 - min c (1 / 2)) := hsc
    _ = 32 * max C 0 * B ^ 2 * N ^ (1 - min c (1 / 2)) := by ring

end IntAsm
end DigitSums.H1
end

/-! ## Part: Cells -/
section

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace IntAsm

/-! ## Sub-dyadic cells: fitting a bilinear box into the exact shape of `prop:both`

`RedM.propBothStatement` sums `m ∼ A`, `y ∼ N/A` with `I_q ⊂ [N, 2N]`, so only products in the
lower half `(N, 2N]` of the box `(A,2A] × (N/A, 2N/A]` occur. A general box `(A,2A] × (B,2B]` is cut
into `4 × 4` cells of ratio `r = 2^{1/4}`; each cell lies in a box of the `prop:both` shape at a
comparable scale `N'`. -/

/-- `r = 2^{1/4}`. -/
def rr : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 4)

lemma rr_pow4 : rr ^ 4 = 2 := by
  unfold rr; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

lemma one_lt_rr : 1 < rr := Real.one_lt_rpow (by norm_num) (by norm_num)

lemma rr_pos : 0 < rr := by linarith [one_lt_rr]

lemma rr_sq_le : rr ^ 2 ≤ 2 := by
  rw [← rr_pow4]; exact pow_le_pow_right₀ one_lt_rr.le (by norm_num)

lemma rr_le_two : rr ≤ 2 := by
  have h := rr_sq_le
  nlinarith [one_lt_rr]

/-- The cell `A r^i < m ≤ A r^{i+1}`. -/
def cell (A : ℝ) (i m : ℕ) : Prop := A * rr ^ i < (m : ℝ) ∧ (m : ℝ) ≤ A * rr ^ (i + 1)

instance (A : ℝ) (i m : ℕ) : Decidable (cell A i m) := by unfold cell; infer_instance

/-- Restriction of a coefficient to a cell. -/
def cres (c : ℕ → ℂ) (A : ℝ) (i : ℕ) : ℕ → ℂ := fun m => if cell A i m then c m else 0

lemma cell_unique {A : ℝ} (hA : 0 < A) {i j m : ℕ} (hi : cell A i m) (hj : cell A j m) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : A * rr ^ (i + 1) ≤ A * rr ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_lt_rr.le h) hA.le
    linarith [hi.2, hj.1]
  · have : A * rr ^ (j + 1) ≤ A * rr ^ i :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_lt_rr.le h) hA.le
    linarith [hj.2, hi.1]

lemma cell_exists {A : ℝ} (_hA : 0 < A) {m : ℕ} (h1 : A < m) (h2 : (m : ℝ) ≤ 2 * A) :
    ∃ i ∈ range 4, cell A i m := by
  have r4 := rr_pow4
  by_cases c1 : (m : ℝ) ≤ A * rr ^ 1
  · exact ⟨0, by simp, by simp only [cell]; norm_num; exact ⟨h1, by simpa using c1⟩⟩
  by_cases c2 : (m : ℝ) ≤ A * rr ^ 2
  · exact ⟨1, by simp, lt_of_not_ge c1, c2⟩
  by_cases c3 : (m : ℝ) ≤ A * rr ^ 3
  · exact ⟨2, by simp, lt_of_not_ge c2, c3⟩
  · exact ⟨3, by simp, lt_of_not_ge c3, by rw [r4]; linarith⟩

lemma cell_sum {A : ℝ} (hA : 0 < A) {m : ℕ} (h1 : A < m) (h2 : (m : ℝ) ≤ 2 * A) (F : ℂ) :
    ∑ i ∈ range 4, (if cell A i m then F else 0) = F := by
  obtain ⟨i, hi, hc⟩ := cell_exists hA h1 h2
  rw [Finset.sum_eq_single_of_mem i hi, ite_eq_left_iff.mpr (fun h => absurd hc h)]
  intro b _ hb
  rw [ite_eq_right_iff]
  intro hcb
  exact absurd (cell_unique hA hcb hc) hb

lemma cell_bounds {A : ℝ} (hA : 0 < A) {i m : ℕ} (hi : i < 4) (h : cell A i m) :
    A < m ∧ (m : ℝ) ≤ 2 * A := by
  have h1 : A ≤ A * rr ^ i := le_mul_of_one_le_right hA.le (one_le_pow₀ one_lt_rr.le)
  have h2 : A * rr ^ (i + 1) ≤ A * rr ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_lt_rr.le (by omega)) hA.le
  rw [rr_pow4] at h2
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma cell_mem_dy {A : ℝ} (hA : 0 < A) {i m : ℕ} (hi : i < 4) (h : cell A i m) : m ∈ Spec.dy A :=
  (mem_dy_iff hA.le m).2 (cell_bounds hA hi h)

lemma cell_mem_dy' {A : ℝ} (hA : 0 < A) {i m : ℕ} (h : cell A i m) :
    m ∈ Spec.dy (A * rr ^ i / rr) := by
  have hp : 0 < A * rr ^ i := mul_pos hA (pow_pos rr_pos i)
  rw [mem_dy_iff (div_pos hp rr_pos).le]
  constructor
  · rw [div_lt_iff₀ rr_pos]
    have hm : (0 : ℝ) < m := lt_trans hp h.1
    have : (m : ℝ) < m * rr := lt_mul_of_one_lt_right hm one_lt_rr
    linarith [h.1]
  · have e : 2 * (A * rr ^ i / rr) = A * rr ^ i * (2 / rr) := by ring
    rw [e]
    have : rr ≤ 2 / rr := by rw [le_div_iff₀ rr_pos]; nlinarith [rr_sq_le]
    calc (m : ℝ) ≤ A * rr ^ (i + 1) := h.2
      _ = A * rr ^ i * rr := by ring
      _ ≤ A * rr ^ i * (2 / rr) := mul_le_mul_of_nonneg_left this hp.le

/-- Change of summation domain when the summand vanishes off a set on which both domains agree. -/
lemma sum_dom {M : Type*} [AddCommMonoid M] (s t : Finset ℕ) (f : ℕ → M) (p : ℕ → Prop)
    [DecidablePred p] (h0 : ∀ x, ¬ p x → f x = 0) (hst : ∀ x, p x → (x ∈ s ↔ x ∈ t)) :
    ∑ x ∈ s, f x = ∑ x ∈ t, f x := by
  rw [← Finset.sum_filter_of_ne (p := p) (fun x _ hx => by_contra fun h => hx (h0 x h)),
    ← Finset.sum_filter_of_ne (s := t) (p := p) (fun x _ hx => by_contra fun h => hx (h0 x h))]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(hst x h2).1 h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(hst x h2).2 h1, h2⟩

lemma sum_dom2 {M : Type*} [AddCommMonoid M] (s s' t t' : Finset ℕ) (F : ℕ → ℕ → M)
    (p p' : ℕ → Prop) [DecidablePred p] [DecidablePred p']
    (h0 : ∀ x y, (¬ p x ∨ ¬ p' y) → F x y = 0) (hs : ∀ x, p x → (x ∈ s ↔ x ∈ s'))
    (ht : ∀ y, p' y → (y ∈ t ↔ y ∈ t')) :
    ∑ x ∈ s, ∑ y ∈ t, F x y = ∑ x ∈ s', ∑ y ∈ t', F x y := by
  rw [Finset.sum_congr rfl fun x _ => sum_dom t t' (F x) p' (fun y hy => h0 x y (Or.inr hy)) ht]
  apply sum_dom s s' _ p _ hs
  intro x hx
  exact Finset.sum_eq_zero fun y _ => h0 x y (Or.inl hx)

/-- A bilinear sum with coefficients supported in the cells `(i, j)` is exactly a `prop:both`
inner sum at `A' = A r^{i-1}`, `N' = A' B r^{j-1}`, with the intervals intersected with `[N',2N']`. -/
lemma bil_cell_both {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {i j : ℕ} (hi : i < 4) (hj : j < 4)
    (ξ : ℝ) (c d : ℕ → ℂ) (hc : ∀ m, c m ≠ 0 → cell A i m) (hd : ∀ y, d y ≠ 0 → cell B j y)
    (q a : ℕ) (L R : ℝ) :
    bil A B ξ c d q a L R
      = RedM.bothInner (A * rr ^ i / rr) ((A * rr ^ i / rr) * (B * rr ^ j / rr)) ξ c d q a
          (max L ((A * rr ^ i / rr) * (B * rr ^ j / rr)))
          (min R (2 * ((A * rr ^ i / rr) * (B * rr ^ j / rr)))) := by
  have hA' : 0 < A * rr ^ i / rr := div_pos (mul_pos hA (pow_pos rr_pos i)) rr_pos
  have hB' : 0 < B * rr ^ j / rr := div_pos (mul_pos hB (pow_pos rr_pos j)) rr_pos
  unfold RedM.bothInner bil
  rw [mul_div_cancel_left₀ _ hA'.ne']
  set N' := (A * rr ^ i / rr) * (B * rr ^ j / rr) with hN'
  -- termwise equality of the summands
  have hterm : ∀ m y : ℕ,
      (if L ≤ ((m * y : ℕ) : ℝ) ∧ ((m * y : ℕ) : ℝ) ≤ R ∧ m * y ≡ a [MOD q]
        then c m * d y * Spec.e (ξ * (m * y : ℕ)) else 0)
      = (if max L N' ≤ ((m * y : ℕ) : ℝ) ∧ ((m * y : ℕ) : ℝ) ≤ min R (2 * N') ∧ m * y ≡ a [MOD q]
        then c m * d y * Spec.e (ξ * (m * y : ℕ)) else 0) := by
    intro m y
    by_cases hcm : c m = 0
    · simp [hcm]
    by_cases hdy : d y = 0
    · simp [hdy]
    have cm := hc m hcm
    have cy := hd y hdy
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    have hP : 0 < A * rr ^ i := mul_pos hA (pow_pos rr_pos i)
    have hP' : 0 < B * rr ^ j := mul_pos hB (pow_pos rr_pos j)
    have hlow : N' ≤ ((m * y : ℕ) : ℝ) := by
      push_cast
      have e1 : N' * rr ^ 2 = (A * rr ^ i) * (B * rr ^ j) := by
        have := rr_pos.ne'
        rw [hN']; field_simp
      have h1 : (A * rr ^ i) * (B * rr ^ j) ≤ (m : ℝ) * y :=
        mul_le_mul cm.1.le cy.1.le hP'.le hm0
      have h2 : N' ≤ N' * rr ^ 2 := le_mul_of_one_le_right (by rw [hN']; positivity)
        (one_le_pow₀ one_lt_rr.le)
      linarith
    have hhigh : ((m * y : ℕ) : ℝ) ≤ 2 * N' := by
      push_cast
      have e1 : 2 * N' = (A * rr ^ i * rr) * (B * rr ^ j * rr) := by
        have := rr_pos.ne'
        rw [hN', ← rr_pow4]; field_simp
      have h1 : (m : ℝ) * y ≤ (A * rr ^ i * rr) * (B * rr ^ j * rr) := by
        have a1 : (m : ℝ) ≤ A * rr ^ i * rr := by rw [mul_assoc, ← pow_succ]; exact cm.2
        have a2 : (y : ℝ) ≤ B * rr ^ j * rr := by rw [mul_assoc, ← pow_succ]; exact cy.2
        exact mul_le_mul a1 a2 hy0 (mul_pos hP rr_pos).le
      linarith
    have iff : (L ≤ ((m * y : ℕ) : ℝ) ∧ ((m * y : ℕ) : ℝ) ≤ R ∧ m * y ≡ a [MOD q]) ↔
        (max L N' ≤ ((m * y : ℕ) : ℝ) ∧ ((m * y : ℕ) : ℝ) ≤ min R (2 * N') ∧ m * y ≡ a [MOD q]) := by
      rw [max_le_iff, le_min_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, hlow⟩, ⟨h2, hhigh⟩, h3⟩
      · rintro ⟨⟨h1, _⟩, ⟨h2, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
    simp only [iff]
  simp_rw [hterm]
  apply sum_dom2 _ _ _ _ _ (fun m => cell A i m) (fun y => cell B j y)
  · intro m y h
    rcases h with h | h
    · have : c m = 0 := by by_contra h'; exact h (hc m h')
      simp [this]
    · have : d y = 0 := by by_contra h'; exact h (hd y h')
      simp [this]
  · intro m hm
    exact ⟨fun _ => cell_mem_dy' hA hm, fun _ => cell_mem_dy hA hi hm⟩
  · intro y hy
    exact ⟨fun _ => cell_mem_dy' hB hy, fun _ => cell_mem_dy hB hj hy⟩

end IntAsm
end DigitSums.H1
end

/-! ## Part: Both -/
section

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace IntAsm

lemma bil_cells {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (ξ : ℝ) (c d : ℕ → ℂ) (q a : ℕ) (L R : ℝ) :
    bil A B ξ c d q a L R
      = ∑ i ∈ range 4, ∑ j ∈ range 4, bil A B ξ (cres c A i) (cres d B j) q a L R := by
  rw [bil_congr A B ξ c (fun m => ∑ i ∈ range 4, cres c A i m) d
    (fun y => ∑ j ∈ range 4, cres d B j y) q a L R]
  · rw [bil_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bil_sum_right]
  · intro m hm
    have h := (mem_dy_iff hA.le m).1 hm
    exact (cell_sum hA h.1 h.2 (c m)).symm
  · intro y hy
    have h := (mem_dy_iff hB.le y).1 hy
    exact (cell_sum hB h.1 h.2 (d y)).symm

lemma rr_ratio {i : ℕ} (hi : i < 4) : 1 / 2 ≤ rr ^ i / rr ∧ rr ^ i / rr ≤ 2 := by
  have r1 := one_lt_rr
  have r2 := rr_le_two
  have hr0 := rr_pos
  constructor
  · rw [le_div_iff₀ hr0]
    have : 1 ≤ rr ^ i := one_le_pow₀ r1.le
    linarith
  · rw [div_le_iff₀ hr0]
    have h3 : rr ^ i ≤ rr ^ 3 := pow_le_pow_right₀ r1.le (by omega)
    have h4 : rr ^ 3 = rr ^ 2 * rr := by ring
    have := rr_sq_le
    nlinarith

set_option maxHeartbeats 1600000 in
/-- `prop:both` (l. 2119), used as a hypothesis, applied to a general bilinear box
`m ∼ A`, `y ∼ B` with `AB ≍ N`, coefficients bounded by `Bc · τ(·)`. The box is cut into 16
cells (`bil_cells`), each a `prop:both` sum at a scale `N' ∈ [N/64, 16N]` (`bil_cell_both`). -/
theorem tool_both (hPB : RedM.propBothStatement) (z σ : ℝ) (hz1 : 43 / 100 ≤ z) (hz2 : z < 4 / 9)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ N0 : ℝ, ∀ N, N0 ≤ N →
    ∀ (ξ Q A B Bc : ℝ), Spec.heightAtLeast N ξ (N ^ σ) → N ^ z ≤ Q → Q ≤ 4 * N ^ z →
      N ^ ((1 : ℝ) / 3) ≤ 4 * A → A ≤ N ^ (z + ε0) → N / 16 ≤ A * B → A * B ≤ 4 * N → 0 < B →
      1 ≤ Bc →
    ∀ (c d : ℕ → ℂ), (∀ m ∈ Spec.dy A, ‖c m‖ ≤ Bc * Spec.tauK 2 m) →
      (∀ y ∈ Spec.dy B, ‖d y‖ ≤ Bc * Spec.tauK 2 y) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L R : ℕ → ℝ),
      bilS Q A B ξ c d a L R ≤ K * Bc ^ 2 * N ^ (1 - δ) := by
  obtain ⟨ε0, hε0, δ, hδ, K, hK⟩ :=
    hPB z (σ / 2) (4 / 3 - 3 * z) hz1 (by linarith) (by linarith) (by linarith) 2 512 (by norm_num)
  obtain ⟨N1, hN1, hN1'⟩ := eventually_rpow (σ / 2) (by linarith) 4096
  set ε0' := min ε0 (1 / 2 - z) with hε0'
  set δ' := min δ (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  refine ⟨ε0', lt_min hε0 (by linarith), δ', hδ'0, min_le_right _ _,
    16 * (32 * max K 0), by positivity, max N1 256, fun N hN => ?_⟩
  intro ξ Q A B Bc hH hQ1 hQ2 hA1 hA2 hAB1 hAB2 hB hBc c d hc hd a ha L R
  have hN256 : 256 ≤ N := (le_max_right _ _).trans hN
  have hN0 : 0 < N := by linarith
  have hN1r : 1 < N := by linarith
  have hbig := hN1' N ((le_max_left _ _).trans hN)
  have hA0 : 0 < A := by
    have : 0 < N ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hN0 _
    linarith
  have hBc0 : 0 < Bc := by linarith
  -- the exponent `a` of `prop:both`
  set ex := max (1 / 3) (Real.logb N A) with hex
  have hlogb : Real.logb N A ≤ z + ε0' := by
    have h := (Real.logb_le_logb hN1r hA0 (Real.rpow_pos_of_pos hN0 _)).2 hA2
    rwa [Real.logb_rpow hN0 hN1r.ne'] at h
  have hex1 : 1 / 3 ≤ ex := le_max_left _ _
  have hex2 : ex ≤ z + ε0 := max_le (by linarith) (hlogb.trans (by linarith [min_le_left ε0 (1/2 - z)]))
  have hexle1 : ex ≤ 1 := max_le (by norm_num) (by linarith [min_le_right ε0 (1/2 - z)])
  have hex3 : 3 * z + (4 / 3 - 3 * z) ≤ 1 + ex := by linarith
  have hNA : A ≤ N ^ ex := by
    calc A = N ^ Real.logb N A := (Real.rpow_logb hN0 hN1r.ne' hA0).symm
      _ ≤ N ^ ex := Real.rpow_le_rpow_of_exponent_le hN1r.le (le_max_right _ _)
  have hNa : N ^ ex ≤ 4 * A := by
    rcases le_total (Real.logb N A) (1 / 3) with h | h
    · rw [hex, max_eq_left h]; exact hA1
    · rw [hex, max_eq_right h, Real.rpow_logb hN0 hN1r.ne' hA0]; linarith
  -- per-cell bound
  have hcell : ∀ i ∈ range 4, ∀ j ∈ range 4,
      ∑ q ∈ Spec.dyadic Q, ‖bil A B ξ (cres c A i) (cres d B j) q (a q) (L q) (R q)‖
        ≤ 32 * max K 0 * Bc ^ 2 * N ^ (1 - δ') := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    set A' := A * rr ^ i / rr with hA'
    set B' := B * rr ^ j / rr with hB'
    set N' := A' * B' with hN'
    obtain ⟨ri1, ri2⟩ := rr_ratio hi
    obtain ⟨rj1, rj2⟩ := rr_ratio hj
    have eA : A' = A * (rr ^ i / rr) := by rw [hA']; ring
    have eB : B' = B * (rr ^ j / rr) := by rw [hB']; ring
    have hA'1 : A / 2 ≤ A' := by rw [eA]; nlinarith
    have hA'2 : A' ≤ 2 * A := by rw [eA]; nlinarith
    have hB'1 : B / 2 ≤ B' := by rw [eB]; nlinarith
    have hB'2 : B' ≤ 2 * B := by rw [eB]; nlinarith
    have hA'0 : 0 < A' := by linarith
    have hB'0 : 0 < B' := by linarith
    have hN'1 : N / 128 ≤ N' := by
      have : A / 2 * (B / 2) ≤ N' := mul_le_mul hA'1 hB'1 (by linarith) hA'0.le
      nlinarith
    have hN'2 : N' ≤ 32 * N := by
      have : N' ≤ 2 * A * (2 * B) := mul_le_mul hA'2 hB'2 hB'0.le (by linarith)
      nlinarith
    have hN'0 : 0 < N' := by positivity
    -- normalized cell coefficients
    set c'' : ℕ → ℂ := fun m => (Bc : ℂ)⁻¹ * cres c A i m with hc''
    set d'' : ℕ → ℂ := fun y => (Bc : ℂ)⁻¹ * cres d B j y with hd''
    have hc''s : ∀ m, c'' m ≠ 0 → cell A i m := by
      intro m hm; by_contra h; apply hm; simp [hc'', cres, h]
    have hd''s : ∀ y, d'' y ≠ 0 → cell B j y := by
      intro y hy; by_contra h; apply hy; simp [hd'', cres, h]
    have hnorm : ∀ (e : ℕ → ℂ) (D : ℝ) (k : ℕ), k < 4 → 0 < D →
        (∀ m ∈ Spec.dy D, ‖e m‖ ≤ Bc * Spec.tauK 2 m) →
        ∀ m, ‖(fun m => (Bc : ℂ)⁻¹ * cres e D k m) m‖ ≤ Spec.tauK 2 m := by
      intro e D k hk hD he m
      simp only [cres]
      split_ifs with hcl
      · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hBc0.le,
          inv_mul_le_iff₀ hBc0]
        exact he m (cell_mem_dy hD hk hcl)
      · simp [tau2_nonneg]
    have hz0 : 0 ≤ z := by linarith
    have hex0 : 0 ≤ ex := by linarith
    have hQ' : N' ^ z ≤ 512 * Q := by
      calc N' ^ z ≤ (32 * N) ^ z := Real.rpow_le_rpow hN'0.le hN'2 hz0
        _ ≤ 32 * N ^ z := rpow_mul_le 32 N z (by norm_num) hN0.le hz0 (by linarith)
        _ ≤ 512 * Q := by linarith
    have hQ'' : Q ≤ 512 * N' ^ z := by
      have : N ^ z ≤ 128 * N' ^ z :=
        calc N ^ z ≤ (128 * N') ^ z := Real.rpow_le_rpow hN0.le (by linarith) hz0
          _ ≤ 128 * N' ^ z := rpow_mul_le 128 N' z (by norm_num) hN'0.le hz0 (by linarith)
      linarith
    have hA'e1 : N' ^ ex ≤ 512 * A' := by
      calc N' ^ ex ≤ (32 * N) ^ ex := Real.rpow_le_rpow hN'0.le hN'2 hex0
        _ ≤ 32 * N ^ ex := rpow_mul_le 32 N ex (by norm_num) hN0.le hex0 hexle1
        _ ≤ 512 * A' := by linarith
    have hA'e2 : A' ≤ 512 * N' ^ ex := by
      have : N ^ ex ≤ 128 * N' ^ ex :=
        calc N ^ ex ≤ (128 * N') ^ ex := Real.rpow_le_rpow hN0.le (by linarith) hex0
          _ ≤ 128 * N' ^ ex := rpow_mul_le 128 N' ex (by norm_num) hN'0.le hex0 hexle1
      linarith
    have hH' := height_transfer hσ hσ1 hN1r.le hN'1 hN'2 hbig hH
    have hN'2' : 2 ≤ N' := by linarith
    have key := hK ex hex1 hex2 hex3 N' Q A' ξ hN'2' hQ' hQ'' hA'e1 hA'e2 hH' c'' d''
      (hnorm c A i hi hA0 hc) (hnorm d B j hj hB hd) a ha (fun q => max (L q) N')
      (fun q => min (R q) (2 * N')) (fun q => ⟨le_max_right _ _, min_le_right _ _⟩)
    have heq : ∀ q, ‖bil A B ξ (cres c A i) (cres d B j) q (a q) (L q) (R q)‖
        = Bc ^ 2 * ‖RedM.bothInner A' N' ξ c'' d'' q (a q) (max (L q) N') (min (R q) (2 * N'))‖ := by
      intro q
      rw [← bil_cell_both hA0 hB hi hj ξ c'' d'' hc''s hd''s q (a q) (L q) (R q)]
      have hBcC : (Bc : ℂ) ≠ 0 := by exact_mod_cast hBc0.ne'
      rw [bil_congr A B ξ (cres c A i) (fun m => (Bc : ℂ) * c'' m) (cres d B j)
        (fun y => (Bc : ℂ) * d'' y) q (a q) (L q) (R q)
        (fun m _ => by simp only [hc'']; field_simp) (fun y _ => by simp only [hd'']; field_simp)]
      rw [bil_smul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hBc0.le]
      ring
    simp_rw [heq]
    rw [← Finset.mul_sum]
    have hsc := scale_pow (max K 0) N N' δ δ' (le_max_right _ _) (le_trans (by norm_num) hN'2') hN'2 hδ'0
      (min_le_right _ _) (min_le_left _ _)
    have hrp : 0 ≤ N' ^ (1 - δ) := Real.rpow_nonneg hN'0.le _
    calc Bc ^ 2 * _ ≤ Bc ^ 2 * (K * N' ^ (1 - δ)) := mul_le_mul_of_nonneg_left key (by positivity)
      _ ≤ Bc ^ 2 * (max K 0 * N' ^ (1 - δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hrp) (by positivity)
      _ ≤ Bc ^ 2 * (32 * max K 0 * N ^ (1 - δ')) := mul_le_mul_of_nonneg_left hsc (by positivity)
      _ = 32 * max K 0 * Bc ^ 2 * N ^ (1 - δ') := by ring
  unfold bilS
  calc ∑ q ∈ Spec.dyadic Q, ‖bil A B ξ c d q (a q) (L q) (R q)‖
      ≤ ∑ q ∈ Spec.dyadic Q, ∑ i ∈ range 4, ∑ j ∈ range 4,
          ‖bil A B ξ (cres c A i) (cres d B j) q (a q) (L q) (R q)‖ := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [bil_cells hA0 hB]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ = ∑ i ∈ range 4, ∑ j ∈ range 4, ∑ q ∈ Spec.dyadic Q,
          ‖bil A B ξ (cres c A i) (cres d B j) q (a q) (L q) (R q)‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ i ∈ range 4, ∑ j ∈ range 4, 32 * max K 0 * Bc ^ 2 * N ^ (1 - δ') :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hcell i hi j hj
    _ = 16 * (32 * max K 0) * Bc ^ 2 * N ^ (1 - δ') := by simp; ring

end IntAsm
end DigitSums.H1
end

/-! ## Part: Group -/
section

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace IntAsm

/-! ## Trilinear boxes and grouping two variables (paper l. 2441, "group against its complement",
"after grouping the other two") -/

/-- The trilinear box sum for one modulus: `x ∼ X`, `w ∼ W`, `y ∼ Y`, `xwy ∈ [L,R]`, `≡ a (q)`. -/
def tri (X W Y ξ : ℝ) (α β γ : ℕ → ℂ) (q a : ℕ) (L R : ℝ) : ℂ :=
  ∑ x ∈ Spec.dy X, ∑ w ∈ Spec.dy W, ∑ y ∈ Spec.dy Y,
    if L ≤ ((x * w * y : ℕ) : ℝ) ∧ ((x * w * y : ℕ) : ℝ) ≤ R ∧ x * w * y ≡ a [MOD q]
    then α x * β w * γ y * Spec.e (ξ * (x * w * y : ℕ)) else 0

/-- The selector-phase `F_q(n) = 1_{n ∈ [L,R], n ≡ a (q)} e(ξ n)`. -/
def Fq (ξ : ℝ) (q a : ℕ) (L R : ℝ) (n : ℕ) : ℂ :=
  if L ≤ (n : ℝ) ∧ (n : ℝ) ≤ R ∧ n ≡ a [MOD q] then Spec.e (ξ * n) else 0

/-- Grouped coefficient `Σ_{a ∈ S, b ∈ T, ab = v} f(a) g(b)`. -/
def grp (S T : Finset ℕ) (f g : ℕ → ℂ) (v : ℕ) : ℂ :=
  ∑ a ∈ S, ∑ b ∈ T, if a * b = v then f a * g b else 0

lemma tri_eq (X W Y ξ : ℝ) (α β γ : ℕ → ℂ) (q a : ℕ) (L R : ℝ) :
    tri X W Y ξ α β γ q a L R = ∑ x ∈ Spec.dy X, ∑ w ∈ Spec.dy W, ∑ y ∈ Spec.dy Y,
      Fq ξ q a L R (x * w * y) * (α x * β w * γ y) := by
  unfold tri Fq
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ =>
    Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

lemma bil_eq (U V ξ : ℝ) (α β : ℕ → ℂ) (q a : ℕ) (L R : ℝ) :
    bil U V ξ α β q a L R = ∑ u ∈ Spec.dy U, ∑ v ∈ Spec.dy V,
      Fq ξ q a L R (u * v) * (α u * β v) := by
  unfold bil Fq
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> ring

lemma group2 (S T V : Finset ℕ) (f g G : ℕ → ℂ) (hV : ∀ a ∈ S, ∀ b ∈ T, a * b ∈ V) :
    ∑ a ∈ S, ∑ b ∈ T, G (a * b) * (f a * g b) = ∑ v ∈ V, G v * grp S T f g v := by
  unfold grp
  symm
  calc ∑ v ∈ V, G v * ∑ a ∈ S, ∑ b ∈ T, (if a * b = v then f a * g b else 0)
      = ∑ v ∈ V, ∑ a ∈ S, ∑ b ∈ T, G v * (if a * b = v then f a * g b else 0) := by
        simp_rw [Finset.mul_sum]
    _ = ∑ a ∈ S, ∑ v ∈ V, ∑ b ∈ T, G v * (if a * b = v then f a * g b else 0) := Finset.sum_comm
    _ = ∑ a ∈ S, ∑ b ∈ T, ∑ v ∈ V, G v * (if a * b = v then f a * g b else 0) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a ∈ S, ∑ b ∈ T, G (a * b) * (f a * g b) := by
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        have : ∀ v, G v * (if a * b = v then f a * g b else 0)
            = if a * b = v then G (a * b) * (f a * g b) else 0 := by
          intro v; split_ifs with h <;> simp [h]
        simp_rw [this]
        rw [Finset.sum_ite_eq]
        simp [hV a ha b hb]

lemma prod_mem_blocks {X W : ℝ} (hX : 0 ≤ X) (hW : 0 ≤ W) (x w : ℕ) (hx : x ∈ Spec.dy X)
    (hw : w ∈ Spec.dy W) : x * w ∈ Spec.dy (X * W) ∪ Spec.dy (2 * (X * W)) := by
  rw [mem_dy_iff hX] at hx
  rw [mem_dy_iff hW] at hw
  have h1 : X * W < (x : ℝ) * w := mul_lt_mul'' hx.1 hw.1 hX hW
  have h2 : (x : ℝ) * w ≤ 2 * X * (2 * W) :=
    mul_le_mul hx.2 hw.2 (Nat.cast_nonneg _) (by linarith)
  rw [Finset.mem_union, mem_dy_iff (by positivity), mem_dy_iff (by positivity)]
  push_cast
  by_cases h : (x : ℝ) * w ≤ 2 * (X * W)
  · left; exact ⟨h1, h⟩
  · right; push Not at h; exact ⟨h, by nlinarith⟩

lemma blocks_disjoint (P : ℝ) (hP : 0 ≤ P) : Disjoint (Spec.dy P) (Spec.dy (2 * P)) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  rw [mem_dy_iff hP] at h1
  rw [mem_dy_iff (by linarith)] at h2
  linarith [h1.2, h2.1]

/-- The two dyadic blocks covering a product of two dyadic variables. -/
def blk (P : ℝ) : Finset ℝ := {P, 2 * P}

lemma sum_blocks {M : Type*} [AddCommMonoid M] (P : ℝ) (hP : 0 < P) (f : ℝ → M) :
    ∑ P' ∈ blk P, f P' = f P + f (2 * P) := by
  unfold blk
  rw [Finset.sum_pair]
  intro h; linarith

lemma sum_union_blocks {M : Type*} [AddCommMonoid M] (P : ℝ) (hP : 0 ≤ P) (f : ℕ → M) :
    ∑ v ∈ Spec.dy P ∪ Spec.dy (2 * P), f v = ∑ v ∈ Spec.dy P, f v + ∑ v ∈ Spec.dy (2 * P), f v :=
  Finset.sum_union (blocks_disjoint P hP)

/-! ### The four groupings -/

/-- (G1) `u = xw`, `v = y` (free variable `y`). -/
lemma tri_group_xw (X W Y ξ : ℝ) (hX : 0 ≤ X) (hW : 0 ≤ W) (α β γ : ℕ → ℂ) (q a : ℕ) (L R : ℝ) :
    tri X W Y ξ α β γ q a L R
      = bil (X * W) Y ξ (grp (Spec.dy X) (Spec.dy W) α β) γ q a L R
        + bil (2 * (X * W)) Y ξ (grp (Spec.dy X) (Spec.dy W) α β) γ q a L R := by
  rw [tri_eq, bil_eq, bil_eq, ← sum_union_blocks _ (by positivity)]
  have h1 : ∀ x ∈ Spec.dy X, ∀ w ∈ Spec.dy W, ∑ y ∈ Spec.dy Y,
      Fq ξ q a L R (x * w * y) * (α x * β w * γ y)
      = (∑ y ∈ Spec.dy Y, Fq ξ q a L R (x * w * y) * γ y) * (α x * β w) := by
    intro x _ w _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun w hw => h1 x hx w hw]
  rw [group2 (Spec.dy X) (Spec.dy W) _ α β (fun v => ∑ y ∈ Spec.dy Y, Fq ξ q a L R (v * y) * γ y)
    (fun x hx w hw => prod_mem_blocks hX hW x w hx hw)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- (G2) `u = x`, `v = wy`. -/
lemma tri_group_wy (X W Y ξ : ℝ) (hW : 0 ≤ W) (hY : 0 ≤ Y) (α β γ : ℕ → ℂ) (q a : ℕ) (L R : ℝ) :
    tri X W Y ξ α β γ q a L R
      = bil X (W * Y) ξ α (grp (Spec.dy W) (Spec.dy Y) β γ) q a L R
        + bil X (2 * (W * Y)) ξ α (grp (Spec.dy W) (Spec.dy Y) β γ) q a L R := by
  rw [tri_eq, bil_eq, bil_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← sum_union_blocks _ (by positivity)]
  have h1 : ∀ w ∈ Spec.dy W, ∀ y ∈ Spec.dy Y,
      Fq ξ q a L R (x * w * y) * (α x * β w * γ y)
      = (fun v => Fq ξ q a L R (x * v) * α x) (w * y) * (β w * γ y) := by
    intro w _ y _; beta_reduce; rw [mul_assoc x w y]; ring
  rw [Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun y hy => h1 w hw y hy]
  rw [group2 _ _ _ β γ (fun v => Fq ξ q a L R (x * v) * α x) (fun w hw y hy => prod_mem_blocks hW hY w y hw hy)]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- (G3) `u = w`, `v = xy`. -/
lemma tri_group_xy (X W Y ξ : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (α β γ : ℕ → ℂ) (q a : ℕ) (L R : ℝ) :
    tri X W Y ξ α β γ q a L R
      = bil W (X * Y) ξ β (grp (Spec.dy X) (Spec.dy Y) α γ) q a L R
        + bil W (2 * (X * Y)) ξ β (grp (Spec.dy X) (Spec.dy Y) α γ) q a L R := by
  rw [tri_eq, bil_eq, bil_eq, ← Finset.sum_add_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← sum_union_blocks _ (by positivity)]
  have h1 : ∀ x ∈ Spec.dy X, ∀ y ∈ Spec.dy Y,
      Fq ξ q a L R (x * w * y) * (α x * β w * γ y)
      = (fun v => Fq ξ q a L R (w * v) * β w) (x * y) * (α x * γ y) := by
    intro x _ y _; simp only []; rw [show x * w * y = w * (x * y) by ring]; ring
  rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => h1 x hx y hy]
  rw [group2 _ _ _ α γ (fun v => Fq ξ q a L R (w * v) * β w) (fun x hx y hy => prod_mem_blocks hX hY x y hx hy)]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- (G4) `u = y`, `v = xw`. -/
lemma tri_group_y (X W Y ξ : ℝ) (hX : 0 ≤ X) (hW : 0 ≤ W) (α β γ : ℕ → ℂ) (q a : ℕ) (L R : ℝ) :
    tri X W Y ξ α β γ q a L R
      = bil Y (X * W) ξ γ (grp (Spec.dy X) (Spec.dy W) α β) q a L R
        + bil Y (2 * (X * W)) ξ γ (grp (Spec.dy X) (Spec.dy W) α β) q a L R := by
  rw [tri_eq, bil_eq, bil_eq, ← Finset.sum_add_distrib]
  have hswap : ∑ x ∈ Spec.dy X, ∑ w ∈ Spec.dy W, ∑ y ∈ Spec.dy Y,
      Fq ξ q a L R (x * w * y) * (α x * β w * γ y)
      = ∑ y ∈ Spec.dy Y, ∑ x ∈ Spec.dy X, ∑ w ∈ Spec.dy W,
      Fq ξ q a L R (x * w * y) * (α x * β w * γ y) := by
    calc _ = ∑ x ∈ Spec.dy X, ∑ y ∈ Spec.dy Y, ∑ w ∈ Spec.dy W,
          Fq ξ q a L R (x * w * y) * (α x * β w * γ y) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← sum_union_blocks _ (by positivity)]
  have h1 : ∀ x ∈ Spec.dy X, ∀ w ∈ Spec.dy W,
      Fq ξ q a L R (x * w * y) * (α x * β w * γ y)
      = (fun v => Fq ξ q a L R (y * v) * γ y) (x * w) * (α x * β w) := by
    intro x _ w _; simp only []; rw [show x * w * y = y * (x * w) by ring]; ring
  rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun w hw => h1 x hx w hw]
  rw [group2 _ _ _ α β (fun v => Fq ξ q a L R (y * v) * γ y) (fun x hx w hw => prod_mem_blocks hX hW x w hx hw)]
  exact Finset.sum_congr rfl fun v _ => by ring

/-! ### Divisor bound for grouped coefficients (I-9, `l. 2140` "divisor-bounded") -/

lemma grp_norm_le (S T : Finset ℕ) (hS : ∀ a ∈ S, 1 ≤ a) (hT : ∀ b ∈ T, 1 ≤ b) (f g : ℕ → ℂ)
    (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) (hf : ∀ a ∈ S, ‖f a‖ ≤ Bf)
    (hg : ∀ b ∈ T, ‖g b‖ ≤ Bg) (v : ℕ) :
    ‖grp S T f g v‖ ≤ Bf * Bg * Spec.tauK 2 v := by
  rw [tau2_eq]
  unfold grp
  have hcard : ((S ×ˢ T).filter (fun p : ℕ × ℕ => p.1 * p.2 = v)).card ≤ v.divisors.card := by
    apply Finset.card_le_card_of_injOn (fun p => p.1)
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hp
      have h1 := hS _ hp.1.1
      have h2 := hT _ hp.1.2
      simp only [Finset.mem_coe, Nat.mem_divisors]
      refine ⟨⟨p.2, hp.2.symm⟩, ?_⟩
      rw [← hp.2]; exact Nat.mul_ne_zero (by omega) (by omega)
    · intro p hp p' hp' hpp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hp hp'
      simp only at hpp
      have h1 := hS _ hp.1.1
      have e : p.1 * p.2 = p.1 * p'.2 := by rw [hp.2, hpp, hp'.2]
      have := Nat.eq_of_mul_eq_mul_left (by omega) e
      exact Prod.ext hpp this
  calc ‖∑ a ∈ S, ∑ b ∈ T, (if a * b = v then f a * g b else 0)‖
      ≤ ∑ a ∈ S, ∑ b ∈ T, ‖(if a * b = v then f a * g b else 0)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
    _ ≤ ∑ a ∈ S, ∑ b ∈ T, (if a * b = v then Bf * Bg else 0) := by
        refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
        split_ifs
        · rw [norm_mul]; exact mul_le_mul (hf a ha) (hg b hb) (norm_nonneg _) hBf
        · simp
    _ = ∑ p ∈ S ×ˢ T, (if p.1 * p.2 = v then Bf * Bg else 0) := by
        rw [Finset.sum_product]
    _ = Bf * Bg * ((S ×ˢ T).filter (fun p : ℕ × ℕ => p.1 * p.2 = v)).card := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ Bf * Bg * v.divisors.card := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hBf hBg)
        exact_mod_cast hcard

end IntAsm
end DigitSums.H1
end

/-! ## Part: Box -/
section

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace IntAsm

/-! ## Node I-B: the exponent cover of a box (paper l. 2441) -/

lemma grp_global (S T : Finset ℕ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hS : ∀ a ∈ S, 1 ≤ a ∧ (a : ℝ) ≤ s) (hT : ∀ b ∈ T, 1 ≤ b ∧ (b : ℝ) ≤ t) (f g : ℕ → ℂ)
    (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) (hf : ∀ a ∈ S, ‖f a‖ ≤ Bf)
    (hg : ∀ b ∈ T, ‖g b‖ ≤ Bg) (Cτ ε : ℝ) (hε : 0 ≤ ε) (hCτ : 0 ≤ Cτ)
    (hτ : ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ Cτ * (n : ℝ) ^ ε) (v : ℕ) :
    ‖grp S T f g v‖ ≤ Bf * Bg * (Cτ * (s * t) ^ ε) := by
  by_cases hv : 1 ≤ v ∧ (v : ℝ) ≤ s * t
  · calc ‖grp S T f g v‖ ≤ Bf * Bg * Spec.tauK 2 v :=
          grp_norm_le S T (fun a ha => (hS a ha).1) (fun b hb => (hT b hb).1) f g Bf Bg hBf hBg
            hf hg v
      _ = Bf * Bg * ((v.divisors.card : ℕ) : ℝ) := by rw [tau2_eq]
      _ ≤ Bf * Bg * (Cτ * (s * t) ^ ε) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hBf hBg)
          refine (hτ v hv.1).trans (mul_le_mul_of_nonneg_left ?_ hCτ)
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) hv.2 hε
  · have h0 : grp S T f g v = 0 := by
      unfold grp
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      rw [ite_eq_right_iff]
      intro hab
      exfalso; apply hv
      have h1 := hS a ha
      have h2 := hT b hb
      refine ⟨by rw [← hab]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
      rw [← hab]; push_cast
      exact mul_le_mul h1.2 h2.2 (Nat.cast_nonneg _) hs
    rw [h0, norm_zero]
    have : 0 ≤ (s * t) ^ ε := Real.rpow_nonneg (mul_nonneg hs ht) _
    positivity

lemma dy_bounds {X : ℝ} (hX : 0 ≤ X) : ∀ a ∈ Spec.dy X, 1 ≤ a ∧ (a : ℝ) ≤ 2 * X :=
  fun a ha => ⟨pos_of_mem_dy hX ha, ((mem_dy_iff hX a).1 ha).2⟩

lemma cube_lb {N X W Y : ℝ} (hX : 0 < X) (hW : 0 < W) (hY : 0 < Y) (hN : 0 < N)
    (hWX : W ≤ X) (hYX : Y ≤ X) (h : N / 8 ≤ X * W * Y) : N ^ ((1 : ℝ) / 3) ≤ 4 * X := by
  by_contra hc
  push Not at hc
  have h3 : (N ^ ((1 : ℝ) / 3)) ^ 3 = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; norm_num
  have h4 : (4 * X) ^ 3 < (N ^ ((1 : ℝ) / 3)) ^ 3 :=
    pow_lt_pow_left₀ hc (by positivity) (by norm_num)
  rw [h3] at h4
  have h5 : X * W * Y ≤ X * X * X := by
    have := mul_le_mul hWX hYX hY.le hX.le
    nlinarith
  nlinarith

lemma rpow_split (N a b : ℝ) (hN : 0 < N) : N ^ (a + b) = N ^ a * N ^ b := Real.rpow_add hN a b

/-- `N^a · N^{1-c'} ≤ N^{1-c}` when `c + a ≤ c'`. -/
lemma exp_absorb {N a c c' : ℝ} (hN : 1 ≤ N) (h : c + a ≤ c') :
    N ^ a * N ^ (1 - c') ≤ N ^ (1 - c) := by
  rw [← Real.rpow_add (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

lemma sumq_split (D : Finset ℕ) (t b1 b2 : ℕ → ℂ) (h : ∀ q, t q = b1 q + b2 q) :
    ∑ q ∈ D, ‖t q‖ ≤ ∑ q ∈ D, ‖b1 q‖ + ∑ q ∈ D, ‖b2 q‖ := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun q _ => by rw [h q]; exact norm_add_le _ _

/-- Sum over `q` of a box, written via `bilS` blocks. -/
def triS (Q X W Y ξ : ℝ) (α β γ : ℕ → ℂ) (a : ℕ → ℕ) (L R : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Spec.dyadic Q, ‖tri X W Y ξ α β γ q (a q) (L q) (R q)‖

lemma triS_le_blocks {Q X W Y ξ : ℝ} {α β γ : ℕ → ℂ} {a : ℕ → ℕ} {L R : ℕ → ℝ}
    (U P : ℝ) (c d : ℕ → ℂ)
    (h : ∀ q, tri X W Y ξ α β γ q (a q) (L q) (R q)
      = bil U P ξ c d q (a q) (L q) (R q) + bil U (2 * P) ξ c d q (a q) (L q) (R q)) :
    triS Q X W Y ξ α β γ a L R ≤ bilS Q U P ξ c d a L R + bilS Q U (2 * P) ξ c d a L R :=
  sumq_split _ _ _ _ h

/-- Same with the coefficient roles swapped (`u` is the grouped variable). -/
lemma triS_le_blocks' {Q X W Y ξ : ℝ} {α β γ : ℕ → ℂ} {a : ℕ → ℕ} {L R : ℕ → ℝ}
    (P V : ℝ) (c d : ℕ → ℂ)
    (h : ∀ q, tri X W Y ξ α β γ q (a q) (L q) (R q)
      = bil P V ξ c d q (a q) (L q) (R q) + bil (2 * P) V ξ c d q (a q) (L q) (R q)) :
    triS Q X W Y ξ α β γ a L R ≤ bilS Q P V ξ c d a L R + bilS Q (2 * P) V ξ c d a L R :=
  sumq_split _ _ _ _ h

end IntAsm
end DigitSums.H1
end

/-! ## Part: Box2 -/
section

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace IntAsm

lemma rpow16 (N ε : ℝ) (hN : 0 ≤ N) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) : (16 * N) ^ ε ≤ 16 * N ^ ε :=
  rpow_mul_le 16 N ε (by norm_num) hN hε hε1

lemma fin1L {N B Cτ' ε c c' C L : ℝ} (hN : 1 ≤ N) (hB : 1 ≤ B) (hC : 0 ≤ C) (hCτ : 1 ≤ Cτ')
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hL : 0 ≤ L) (hc : c + ε ≤ c') :
    C * (B ^ 2 * (Cτ' * (16 * N) ^ ε)) * L * N ^ (1 - c')
      ≤ 16 * C * Cτ' * B ^ 4 * L * N ^ (1 - c) := by
  have h1 := rpow16 N ε (by linarith) hε hε1
  have hNe : 0 ≤ N ^ ε := Real.rpow_nonneg (by linarith) _
  have hN1 : 0 ≤ N ^ (1 - c') := Real.rpow_nonneg (by linarith) _
  have hB4 : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ hB (by norm_num)
  have hab := exp_absorb (a := ε) hN hc
  calc C * (B ^ 2 * (Cτ' * (16 * N) ^ ε)) * L * N ^ (1 - c')
      ≤ C * (B ^ 4 * (Cτ' * (16 * N ^ ε))) * L * N ^ (1 - c') := by
        gcongr
    _ = 16 * C * Cτ' * B ^ 4 * L * (N ^ ε * N ^ (1 - c')) := by ring
    _ ≤ 16 * C * Cτ' * B ^ 4 * L * N ^ (1 - c) := by gcongr

lemma fin2 {N B Cτ' ε c c' C L : ℝ} (hN : 1 ≤ N) (hB : 1 ≤ B) (hC : 0 ≤ C) (hCτ : 1 ≤ Cτ')
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hL : 1 ≤ L) (hc : c + 2 * ε ≤ c') :
    C * (B ^ 2 * (Cτ' * (16 * N) ^ ε)) ^ 2 * N ^ (1 - c')
      ≤ 256 * C * Cτ' ^ 2 * B ^ 4 * L * N ^ (1 - c) := by
  have h1 := rpow16 N ε (by linarith) hε (by linarith)
  have hNe : 0 ≤ N ^ ε := Real.rpow_nonneg (by linarith) _
  have hN1 : 0 ≤ N ^ (1 - c') := Real.rpow_nonneg (by linarith) _
  have hab := exp_absorb (a := 2 * ε) hN hc
  have hsq : N ^ (2 * ε) = N ^ ε * N ^ ε := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  have hB0 : 0 ≤ B ^ 4 := by positivity
  calc C * (B ^ 2 * (Cτ' * (16 * N) ^ ε)) ^ 2 * N ^ (1 - c')
      ≤ C * (B ^ 2 * (Cτ' * (16 * N ^ ε))) ^ 2 * N ^ (1 - c') := by
        gcongr
    _ = 256 * C * Cτ' ^ 2 * B ^ 4 * (N ^ (2 * ε) * N ^ (1 - c')) := by rw [hsq]; ring
    _ ≤ 256 * C * Cτ' ^ 2 * B ^ 4 * N ^ (1 - c) := by gcongr
    _ ≤ 256 * C * Cτ' ^ 2 * B ^ 4 * L * N ^ (1 - c) := by
        have : 0 ≤ 256 * C * Cτ' ^ 2 * B ^ 4 * N ^ (1 - c) := by
          have := Real.rpow_nonneg (show (0:ℝ) ≤ N by linarith) (1 - c); positivity
        nlinarith

lemma finPB {N B c δ K L : ℝ} (hN : 1 ≤ N) (hK : 0 ≤ K) (hL : 1 ≤ L) (hc : c ≤ δ) :
    K * (B ^ 2) ^ 2 * N ^ (1 - δ) ≤ K * B ^ 4 * L * N ^ (1 - c) := by
  have h1 : N ^ (1 - δ) ≤ N ^ (1 - c) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have h0 : 0 ≤ N ^ (1 - c) := Real.rpow_nonneg (by linarith) _
  have hB : 0 ≤ (B ^ 2) ^ 2 := by positivity
  calc K * (B ^ 2) ^ 2 * N ^ (1 - δ) ≤ K * (B ^ 2) ^ 2 * N ^ (1 - c) := by gcongr
    _ = K * B ^ 4 * 1 * N ^ (1 - c) := by ring
    _ ≤ K * B ^ 4 * L * N ^ (1 - c) := by gcongr

end IntAsm
end DigitSums.H1
end

/-! ## Part: BoxMain -/
section

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace IntAsm

set_option maxHeartbeats 4000000 in
/-- **Node I-B** (paper l. 2441, proof of `thm:interior`): every trilinear box
`x ∼ X`, `w ∼ W`, `y ∼ Y` with `XWY ≍ N`, weighted lengths `X, W ≤ N^{1/2+ν}` and `Q ≍ N^z`,
`.43 ≤ z < 4/9`, saves a power. Case cover, with `T = 32 N^{z+η}`:
* `Y ≥ T`: free factor `y` (free-factor estimate, or its `log` form for `M ∗ log`);
* `X ≥ T` or `W ≥ T`: that factor against its complement (two-long-factor estimate);
* otherwise the largest length `A` satisfies `N^{1/3} ≤ 4A ≤ 4T ≤ N^{z+ε₀}` and `3z < 1 + 1/3`:
  `prop:both` after grouping the other two.
Explicit losses: the coefficient bound `B` enters as `B^4`, grouped coefficients cost
`τ(v) ≤ C_ε N^ε` (`ε` a fixed fraction of the saving), and the log weight costs `log(128N)`. -/
theorem box_bound (hPB : RedM.propBothStatement) (z σ ν : ℝ) (hz1 : 43 / 100 ≤ z)
    (hz2 : z < 4 / 9) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hν : 0 ≤ ν) (hν2 : ν < 1 / 2 - z) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ N0 : ℝ, ∀ N, N0 ≤ N →
    ∀ (ξ Q X W Y B : ℝ), Spec.heightAtLeast N ξ (N ^ σ) → N ^ z ≤ Q → Q ≤ 4 * N ^ z →
      1 / 2 ≤ X → 1 / 2 ≤ W → 1 / 2 ≤ Y → N / 8 ≤ X * W * Y → X * W * Y ≤ 2 * N →
      X ≤ N ^ (1 / 2 + ν) → W ≤ N ^ (1 / 2 + ν) → 1 ≤ B →
    ∀ (α β γ : ℕ → ℂ), (∀ x, ‖α x‖ ≤ B) → (∀ w, ‖β w‖ ≤ B) → (∀ y ∈ Spec.dy Y, ‖γ y‖ ≤ B) →
      ((∀ y, γ y = 1) ∨ (∀ y, γ y = (Real.log y : ℂ))) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L R : ℕ → ℝ),
      triS Q X W Y ξ α β γ a L R ≤ K * B ^ 4 * Real.log (128 * N) * N ^ (1 - c) := by
  obtain ⟨ε0, hε0, δ, hδ, hδ2, Kb, hKb, Nb, hPBt⟩ := tool_both hPB z σ hz1 hz2 hσ hσ1
  set η := min (min (ε0 / 4) ((1 / 2 - z - ν) / 4)) (1 / 4) with hηdef
  have hη : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hη1 : η ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
  have hηε : η ≤ ε0 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hηg : η ≤ (1 / 2 - z - ν) / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hz0 : 0 < z := by linarith
  obtain ⟨c1, hc1, hc1', C1, hC1, N1, hF⟩ := tool_free σ η z hσ hσ1 hη hη1 hz0
  obtain ⟨c2, hc2, hc2', C2, hC2, N2, hLg⟩ := tool_logfree σ η z hσ hσ1 hη hη1 hz0
  obtain ⟨c3, hc3, hc3', C3, hC3, N3, hT⟩ := tool_two σ η z hσ hσ1 hη hη1 hz0
  set cm := min (min c1 c2) (min c3 δ) with hcmdef
  have hcm : 0 < cm := lt_min (lt_min hc1 hc2) (lt_min hc3 hδ)
  have hcm1 : cm ≤ c1 := (min_le_left _ _).trans (min_le_left _ _)
  have hcm2 : cm ≤ c2 := (min_le_left _ _).trans (min_le_right _ _)
  have hcm3 : cm ≤ c3 := (min_le_right _ _).trans (min_le_left _ _)
  have hcmδ : cm ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hcmh : cm ≤ 1 / 2 := hcm1.trans hc1'
  set ε := cm / 4 with hεdef
  have hε0' : 0 < ε := by positivity
  obtain ⟨Cτ, hCτ, hτ⟩ := P2SubpowerAux.tau_bound ε hε0'
  set Cτ' := max Cτ 1 with hCτ'def
  have hCτ'1 : 1 ≤ Cτ' := le_max_right _ _
  have hτ' : ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ Cτ' * (n : ℝ) ^ ε := by
    intro n hn
    exact (hτ n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  set g := 1 / 2 - ν - z - η with hgdef
  have hg : 0 < g := by linarith
  obtain ⟨E1, hE1, hE1'⟩ := eventually_rpow (ε0 - η) (by linarith) 32
  obtain ⟨E2, hE2, hE2'⟩ := eventually_rpow g hg 256
  refine ⟨cm / 2, by positivity,
    32 * C1 * Cτ' + 32 * C2 * Cτ' + 512 * C3 * Cτ' ^ 2 + 2 * Kb, by positivity,
    max (max (max Nb N1) (max N2 N3)) (max (max E1 E2) 256), ?_⟩
  intro N hN ξ Q X W Y B hH hQ1 hQ2 hX hW hY hXWY1 hXWY2 hXs hWs hB α β γ hα hβ hγ hγt a ha L R
  have hNb : Nb ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hN)
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hN)
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hN)
  have hN3 : N3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hN)
  have hNE1 : E1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hN)
  have hNE2 : E2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hN)
  have hN256 : 256 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hN0 : 0 < N := by linarith
  have hNone : 1 ≤ N := by linarith
  have hlog : 1 ≤ Real.log (128 * N) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hlog0 : 0 ≤ Real.log (128 * N) := by linarith
  have hB0 : 0 < B := by linarith
  have hX0 : 0 < X := by linarith
  have hW0 : 0 < W := by linarith
  have hY0 : 0 < Y := by linarith
  -- the threshold
  set T := 32 * N ^ (z + η) with hTdef
  have hTQ : 8 * Q * N ^ η ≤ T := by
    rw [hTdef, rpow_split N z η hN0]
    have : 0 ≤ N ^ η := Real.rpow_nonneg hN0.le _
    nlinarith
  have hTε : T ≤ N ^ (z + ε0) := by
    have h := hE1' N hNE1
    have e : N ^ (z + ε0) = N ^ (ε0 - η) * N ^ (z + η) := by
      rw [← Real.rpow_add hN0]; ring_nf
    rw [e, hTdef]
    have : 0 ≤ N ^ (z + η) := Real.rpow_nonneg hN0.le _
    nlinarith
  have hcomp : ∀ U P : ℝ, 0 < U → U ≤ N ^ (1 / 2 + ν) → N / 8 ≤ U * P → T ≤ P := by
    intro U P hU hUs hUP
    have h := hE2' N hNE2
    have e : N = N ^ (1 / 2 + ν) * (N ^ g * N ^ (z + η)) := by
      have h1 : (1 / 2 + ν) + (g + (z + η)) = 1 := by rw [hgdef]; ring
      rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, h1, Real.rpow_one]
    have hp : 0 ≤ N ^ (z + η) := Real.rpow_nonneg hN0.le _
    have hs : 0 < N ^ (1 / 2 + ν) := Real.rpow_pos_of_pos hN0 _
    have h1 : N ^ (1 / 2 + ν) * (256 * N ^ (z + η)) ≤ N := by
      calc N ^ (1 / 2 + ν) * (256 * N ^ (z + η))
          ≤ N ^ (1 / 2 + ν) * (N ^ g * N ^ (z + η)) := by
            apply mul_le_mul_of_nonneg_left _ hs.le
            exact mul_le_mul_of_nonneg_right h hp
        _ = N := e.symm
    have h2 : N / 8 ≤ N ^ (1 / 2 + ν) * P := by
      have : U * P ≤ N ^ (1 / 2 + ν) * P := by
        rcases le_or_gt P 0 with hP | hP
        · nlinarith
        · exact mul_le_mul_of_nonneg_right hUs hP.le
      linarith
    rw [hTdef]
    by_contra hc
    push Not at hc
    have : N ^ (1 / 2 + ν) * P < N ^ (1 / 2 + ν) * (32 * N ^ (z + η)) :=
      mul_lt_mul_of_pos_left hc hs
    nlinarith
  -- grouped coefficient bounds
  set B' := B ^ 2 * (Cτ' * (16 * N) ^ ε) with hB'def
  have h16 : 0 ≤ (16 * N) ^ ε := Real.rpow_nonneg (by positivity) _
  have h16' : 1 ≤ (16 * N) ^ ε := Real.one_le_rpow (by linarith) hε0'.le
  have hB'1 : 1 ≤ B' := by
    have : 1 ≤ B ^ 2 := one_le_pow₀ hB
    have : 1 ≤ Cτ' * (16 * N) ^ ε := one_le_mul_of_one_le_of_one_le hCτ'1 h16'
    nlinarith
  have hBB' : B ≤ B' := by
    have : B ≤ B ^ 2 := by nlinarith
    have : B ^ 2 ≤ B' := le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le hCτ'1 h16')
    linarith
  have hglob : ∀ (U V : ℝ) (f g' : ℕ → ℂ), 0 ≤ U → 0 ≤ V → U * V ≤ 4 * N →
      (∀ a ∈ Spec.dy U, ‖f a‖ ≤ B) → (∀ b ∈ Spec.dy V, ‖g' b‖ ≤ B) →
      ∀ v, ‖grp (Spec.dy U) (Spec.dy V) f g' v‖ ≤ B' := by
    intro U V f g' hU hV hUV hf hg v
    refine (grp_global _ _ (2 * U) (2 * V) (by linarith) (by linarith) (dy_bounds hU)
      (dy_bounds hV) f g' B B hB0.le hB0.le hf hg Cτ' ε hε0'.le (by linarith) hτ' v).trans ?_
    rw [hB'def, sq]
    have h4 : 2 * U * (2 * V) ≤ 16 * N := by nlinarith
    have := Real.rpow_le_rpow (by positivity) h4 hε0'.le
    have := mul_le_mul_of_nonneg_left this (le_trans zero_le_one hCτ'1)
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hτloc : ∀ (U V : ℝ) (f g' : ℕ → ℂ), 0 ≤ U → 0 ≤ V →
      (∀ a ∈ Spec.dy U, ‖f a‖ ≤ B) → (∀ b ∈ Spec.dy V, ‖g' b‖ ≤ B) →
      ∀ v ∈ Spec.dy (U * V) ∪ Spec.dy (2 * (U * V)),
        ‖grp (Spec.dy U) (Spec.dy V) f g' v‖ ≤ B ^ 2 * Spec.tauK 2 v := by
    intro U V f g' hU hV hf hg v _
    rw [sq]
    exact grp_norm_le _ _ (fun a ha => (dy_bounds hU a ha).1) (fun b hb => (dy_bounds hV b hb).1)
      f g' B B hB0.le hB0.le hf hg v
  have hτm : ∀ (U : ℝ) (f : ℕ → ℂ), 0 ≤ U → (∀ m ∈ Spec.dy U, ‖f m‖ ≤ B) →
      ∀ m ∈ Spec.dy U, ‖f m‖ ≤ B ^ 2 * Spec.tauK 2 m := by
    intro U f hU hf m hm
    have h1 := one_le_tau2 (pos_of_mem_dy hU hm)
    have : B ≤ B ^ 2 := by nlinarith
    calc ‖f m‖ ≤ B := hf m hm
      _ ≤ B ^ 2 * 1 := by linarith
      _ ≤ B ^ 2 * Spec.tauK 2 m := by gcongr
  have hXW4 : X * W ≤ 4 * N := by nlinarith
  have hWY4 : W * Y ≤ 4 * N := by nlinarith
  have hXY4 : X * Y ≤ 4 * N := by nlinarith
  have hKsum : 0 ≤ 16 * C1 * Cτ' := by positivity
  have hKsum2 : 0 ≤ 16 * C2 * Cτ' := by positivity
  have hKsum3 : 0 ≤ 256 * C3 * Cτ' ^ 2 := by positivity
  have hBL : 0 ≤ B ^ 4 * Real.log (128 * N) * N ^ (1 - cm / 2) := by
    have := Real.rpow_nonneg hN0.le (1 - cm / 2); positivity
  -- convenient rewriting of the target constant
  have hKexp : ∀ K1 : ℝ, K1 ≤ 32 * C1 * Cτ' + 32 * C2 * Cτ' + 512 * C3 * Cτ' ^ 2 + 2 * Kb →
      ∀ S : ℝ, S ≤ K1 * B ^ 4 * Real.log (128 * N) * N ^ (1 - cm / 2) →
      S ≤ (32 * C1 * Cτ' + 32 * C2 * Cτ' + 512 * C3 * Cτ' ^ 2 + 2 * Kb) * B ^ 4 *
        Real.log (128 * N) * N ^ (1 - cm / 2) := by
    intro K1 hK1 S hS
    refine hS.trans ?_
    have := mul_le_mul_of_nonneg_right hK1 hBL
    nlinarith
  by_cases case1 : T ≤ Y
  · -- free factor `y`
    have hsplit := triS_le_blocks' (Q := Q) (a := a) (L := L) (R := R) (X * W) Y
      (grp (Spec.dy X) (Spec.dy W) α β) γ
      (fun q => tri_group_xw X W Y ξ hX0.le hW0.le α β γ q (a q) (L q) (R q))
    have hgb := hglob X W α β hX0.le hW0.le hXW4 (fun x _ => hα x) (fun w _ => hβ w)
    have hU1 : 1 / 4 ≤ X * W := by nlinarith
    have hU2 : 1 / 4 ≤ 2 * (X * W) := by nlinarith
    have hV : 8 * Q * N ^ η ≤ Y := hTQ.trans case1
    have hp1 : N / 128 ≤ X * W * Y := by linarith
    have hp2 : X * W * Y ≤ 32 * N := by linarith
    have hp3 : N / 128 ≤ 2 * (X * W) * Y := by linarith
    have hp4 : 2 * (X * W) * Y ≤ 32 * N := by linarith
    rcases hγt with hγ1 | hγl
    · have hγe : γ = fun _ => 1 := funext hγ1
      subst hγe
      have b1 := hF N hN1 ξ Q (X * W) Y B' hH hQ1 hU1 hV hp1 hp2 hB'1 _ hgb a ha L R
      have b2 := hF N hN1 ξ Q (2 * (X * W)) Y B' hH hQ1 hU2 hV hp3 hp4 hB'1 _ hgb a ha L R
      have f1 := fin1L (L := 1) hNone hB hC1 hCτ'1 hε0'.le (by linarith) (by norm_num)
        (show cm / 2 + ε ≤ c1 by rw [hεdef]; linarith)
      apply hKexp (2 * (16 * C1 * Cτ')) (by linarith)
      have : 16 * C1 * Cτ' * B ^ 4 * 1 * N ^ (1 - cm / 2)
          ≤ 16 * C1 * Cτ' * B ^ 4 * Real.log (128 * N) * N ^ (1 - cm / 2) := by
        have := Real.rpow_nonneg hN0.le (1 - cm / 2)
        gcongr
      rw [hB'def] at b1 b2
      linarith
    · have hγe : γ = fun y : ℕ => ((Real.log y : ℝ) : ℂ) := funext hγl
      subst hγe
      have b1 := hLg N hN2 ξ Q (X * W) Y B' hH hQ1 hU1 hV hp1 hp2 hB'1 _ hgb a ha L R
      have b2 := hLg N hN2 ξ Q (2 * (X * W)) Y B' hH hQ1 hU2 hV hp3 hp4 hB'1 _ hgb a ha L R
      have f1 := fin1L (L := Real.log (128 * N)) hNone hB hC2 hCτ'1 hε0'.le (by linarith) hlog0
        (show cm / 2 + ε ≤ c2 by rw [hεdef]; linarith)
      apply hKexp (2 * (16 * C2 * Cτ')) (by linarith)
      rw [hB'def] at b1 b2
      linarith
  by_cases case2 : T ≤ X
  · -- two long factors: `x` against `wy`
    have hsplit := triS_le_blocks (Q := Q) (a := a) (L := L) (R := R) X (W * Y) α
      (grp (Spec.dy W) (Spec.dy Y) β γ)
      (fun q => tri_group_wy X W Y ξ hW0.le hY0.le α β γ q (a q) (L q) (R q))
    have hgb := hglob W Y β γ hW0.le hY0.le hWY4 (fun w _ => hβ w) hγ
    have hP : T ≤ W * Y := hcomp X (W * Y) hX0 hXs (by linarith)
    have hU : 8 * Q * N ^ η ≤ X := hTQ.trans case2
    have hV1 : 8 * Q * N ^ η ≤ W * Y := hTQ.trans hP
    have hV2 : 8 * Q * N ^ η ≤ 2 * (W * Y) := by
      have : 0 ≤ 8 * Q * N ^ η := by
        have := Real.rpow_nonneg hN0.le η
        have : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 z) hQ1
        positivity
      linarith
    have hα' : ∀ u, ‖α u‖ ≤ B' := fun u => (hα u).trans hBB'
    have b1 := hT N hN3 ξ Q X (W * Y) B' hH hQ1 hU hV1 (by linarith) (by linarith) hB'1 α _ hα'
      hgb a ha L R
    have b2 := hT N hN3 ξ Q X (2 * (W * Y)) B' hH hQ1 hU hV2 (by linarith) (by linarith) hB'1 α _
      hα' hgb a ha L R
    have f2 := fin2 (L := Real.log (128 * N)) hNone hB hC3 hCτ'1 hε0'.le (by linarith) hlog
      (show cm / 2 + 2 * ε ≤ c3 by rw [hεdef]; linarith)
    apply hKexp (2 * (256 * C3 * Cτ' ^ 2)) (by linarith)
    rw [hB'def] at b1 b2
    linarith
  by_cases case3 : T ≤ W
  · -- two long factors: `w` against `xy`
    have hsplit := triS_le_blocks (Q := Q) (a := a) (L := L) (R := R) W (X * Y) β
      (grp (Spec.dy X) (Spec.dy Y) α γ)
      (fun q => tri_group_xy X W Y ξ hX0.le hY0.le α β γ q (a q) (L q) (R q))
    have hgb := hglob X Y α γ hX0.le hY0.le hXY4 (fun x _ => hα x) hγ
    have hP : T ≤ X * Y := hcomp W (X * Y) hW0 hWs (by linarith)
    have hU : 8 * Q * N ^ η ≤ W := hTQ.trans case3
    have hV1 : 8 * Q * N ^ η ≤ X * Y := hTQ.trans hP
    have hV2 : 8 * Q * N ^ η ≤ 2 * (X * Y) := by
      have : 0 ≤ 8 * Q * N ^ η := by
        have := Real.rpow_nonneg hN0.le η
        have : 0 < Q := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 z) hQ1
        positivity
      linarith
    have hβ' : ∀ u, ‖β u‖ ≤ B' := fun u => (hβ u).trans hBB'
    have b1 := hT N hN3 ξ Q W (X * Y) B' hH hQ1 hU hV1 (by linarith) (by linarith) hB'1 β _ hβ'
      hgb a ha L R
    have b2 := hT N hN3 ξ Q W (2 * (X * Y)) B' hH hQ1 hU hV2 (by linarith) (by linarith) hB'1 β _
      hβ' hgb a ha L R
    have f2 := fin2 (L := Real.log (128 * N)) hNone hB hC3 hCτ'1 hε0'.le (by linarith) hlog
      (show cm / 2 + 2 * ε ≤ c3 by rw [hεdef]; linarith)
    apply hKexp (2 * (256 * C3 * Cτ' ^ 2)) (by linarith)
    rw [hB'def] at b1 b2
    linarith
  -- `prop:both`: all three lengths are below `T`
  push Not at case1 case2 case3
  have hB21 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hPBN := hPBt N hNb ξ Q
  have fP := finPB (B := B) (L := Real.log (128 * N)) hNone hKb hlog
    (show cm / 2 ≤ δ by linarith)
  apply hKexp (2 * Kb) (by linarith)
  rcases le_total W X with hWX | hXW
  · rcases le_total Y X with hYX | hXY
    · -- `x` is the longest variable
      have hsplit := triS_le_blocks (Q := Q) (a := a) (L := L) (R := R) X (W * Y) α
        (grp (Spec.dy W) (Spec.dy Y) β γ)
        (fun q => tri_group_wy X W Y ξ hW0.le hY0.le α β γ q (a q) (L q) (R q))
      have hcube := cube_lb hX0 hW0 hY0 hN0 hWX hYX hXWY1
      have hm := hτm X α hX0.le (fun x _ => hα x)
      have hd := hτloc W Y β γ hW0.le hY0.le (fun w _ => hβ w) hγ
      have b1 := hPBN X (W * Y) (B ^ 2) hH hQ1 hQ2 hcube (case2.le.trans hTε) (by linarith)
        (by linarith) (by positivity) hB21 α _ hm
        (fun y hy => hd y (Finset.mem_union_left _ hy)) a ha L R
      have b2 := hPBN X (2 * (W * Y)) (B ^ 2) hH hQ1 hQ2 hcube (case2.le.trans hTε) (by linarith)
        (by linarith) (by positivity) hB21 α _ hm
        (fun y hy => hd y (Finset.mem_union_right _ hy)) a ha L R
      linarith
    · -- `y` is the longest variable
      have hsplit := triS_le_blocks (Q := Q) (a := a) (L := L) (R := R) Y (X * W) γ
        (grp (Spec.dy X) (Spec.dy W) α β)
        (fun q => tri_group_y X W Y ξ hX0.le hW0.le α β γ q (a q) (L q) (R q))
      have hcube := cube_lb (X := Y) (W := X) (Y := W) hY0 hX0 hW0 hN0 hXY (hWX.trans hXY)
        (by linarith)
      have hm := hτm Y γ hY0.le hγ
      have hd := hτloc X W α β hX0.le hW0.le (fun x _ => hα x) (fun w _ => hβ w)
      have b1 := hPBN Y (X * W) (B ^ 2) hH hQ1 hQ2 hcube (case1.le.trans hTε) (by linarith)
        (by linarith) (by positivity) hB21 γ _ hm
        (fun y hy => hd y (Finset.mem_union_left _ hy)) a ha L R
      have b2 := hPBN Y (2 * (X * W)) (B ^ 2) hH hQ1 hQ2 hcube (case1.le.trans hTε) (by linarith)
        (by linarith) (by positivity) hB21 γ _ hm
        (fun y hy => hd y (Finset.mem_union_right _ hy)) a ha L R
      linarith
  · rcases le_total Y W with hYW | hWY
    · -- `w` is the longest variable
      have hsplit := triS_le_blocks (Q := Q) (a := a) (L := L) (R := R) W (X * Y) β
        (grp (Spec.dy X) (Spec.dy Y) α γ)
        (fun q => tri_group_xy X W Y ξ hX0.le hY0.le α β γ q (a q) (L q) (R q))
      have hcube := cube_lb (X := W) (W := X) (Y := Y) hW0 hX0 hY0 hN0 hXW hYW (by linarith)
      have hm := hτm W β hW0.le (fun w _ => hβ w)
      have hd := hτloc X Y α γ hX0.le hY0.le (fun x _ => hα x) hγ
      have b1 := hPBN W (X * Y) (B ^ 2) hH hQ1 hQ2 hcube (case3.le.trans hTε) (by linarith)
        (by linarith) (by positivity) hB21 β _ hm
        (fun y hy => hd y (Finset.mem_union_left _ hy)) a ha L R
      have b2 := hPBN W (2 * (X * Y)) (B ^ 2) hH hQ1 hQ2 hcube (case3.le.trans hTε) (by linarith)
        (by linarith) (by positivity) hB21 β _ hm
        (fun y hy => hd y (Finset.mem_union_right _ hy)) a ha L R
      linarith
    · -- `y` is the longest variable
      have hsplit := triS_le_blocks (Q := Q) (a := a) (L := L) (R := R) Y (X * W) γ
        (grp (Spec.dy X) (Spec.dy W) α β)
        (fun q => tri_group_y X W Y ξ hX0.le hW0.le α β γ q (a q) (L q) (R q))
      have hcube := cube_lb (X := Y) (W := X) (Y := W) hY0 hX0 hW0 hN0 (hXW.trans hWY) hWY
        (by linarith)
      have hm := hτm Y γ hY0.le hγ
      have hd := hτloc X W α β hX0.le hW0.le (fun x _ => hα x) (fun w _ => hβ w)
      have b1 := hPBN Y (X * W) (B ^ 2) hH hQ1 hQ2 hcube (case1.le.trans hTε) (by linarith)
        (by linarith) (by positivity) hB21 γ _ hm
        (fun y hy => hd y (Finset.mem_union_left _ hy)) a ha L R
      have b2 := hPBN Y (2 * (X * W)) (B ^ 2) hH hQ1 hQ2 hcube (case1.le.trans hTε) (by linarith)
        (by linarith) (by positivity) hB21 γ _ hm
        (fun y hy => hd y (Finset.mem_union_right _ hy)) a ha L R
      linarith

end IntAsm
end DigitSums.H1
end

/-! ## Part: Expand -/
section

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace IntAsm

/-- Divisor pairs of `n` as a filtered double sum over `[1, M]²` (`1 ≤ n ≤ M`). -/
lemma antidiag_sum {R : Type*} [AddCommMonoid R] (n M : ℕ) (h1 : 1 ≤ n) (hM : n ≤ M)
    (G : ℕ → ℕ → R) :
    ∑ p ∈ n.divisorsAntidiagonal, G p.1 p.2
      = ∑ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M, if a * b = n then G a b else 0 := by
  rw [← Finset.sum_product' (f := fun a b => if a * b = n then G a b else 0), ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext ⟨a, b⟩
  simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨hab, -⟩
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hab; omega)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hab; omega)
    have h1' : a ≤ n := hab ▸ Nat.le_mul_of_pos_right a hb
    have h2' : b ≤ n := hab ▸ Nat.le_mul_of_pos_left b ha
    exact ⟨⟨⟨ha, by omega⟩, ⟨hb, by omega⟩⟩, hab⟩
  · rintro ⟨-, hab⟩
    exact ⟨hab, by omega⟩

/-- Reordering four finite sums. -/
lemma sum4_comm {R : Type*} [AddCommMonoid R] (A B C D : Finset ℕ) (T : ℕ → ℕ → ℕ → ℕ → R) :
    ∑ a ∈ A, ∑ y ∈ B, ∑ x ∈ C, ∑ w ∈ D, T a y x w
      = ∑ x ∈ C, ∑ w ∈ D, ∑ y ∈ B, ∑ a ∈ A, T a y x w := by
  calc ∑ a ∈ A, ∑ y ∈ B, ∑ x ∈ C, ∑ w ∈ D, T a y x w
      = ∑ a ∈ A, ∑ x ∈ C, ∑ y ∈ B, ∑ w ∈ D, T a y x w :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x ∈ C, ∑ a ∈ A, ∑ y ∈ B, ∑ w ∈ D, T a y x w := Finset.sum_comm
    _ = ∑ x ∈ C, ∑ a ∈ A, ∑ w ∈ D, ∑ y ∈ B, T a y x w :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x ∈ C, ∑ w ∈ D, ∑ a ∈ A, ∑ y ∈ B, T a y x w :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x ∈ C, ∑ w ∈ D, ∑ y ∈ B, ∑ a ∈ A, T a y x w :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Triple Dirichlet convolution as a filtered triple sum over `[1, M]³` (`1 ≤ n ≤ M`). -/
lemma conv3 {R : Type*} [CommSemiring R] (f g h : ArithmeticFunction R) (n M : ℕ) (h1 : 1 ≤ n)
    (hM : n ≤ M) :
    (f * g * h) n = ∑ x ∈ Icc 1 M, ∑ w ∈ Icc 1 M, ∑ y ∈ Icc 1 M,
      if x * w * y = n then f x * g w * h y else 0 := by
  rw [ArithmeticFunction.mul_apply, antidiag_sum n M h1 hM (fun a b => (f * g) a * h b)]
  have step : ∀ a ∈ Icc 1 M, ∀ y ∈ Icc 1 M,
      (if a * y = n then (f * g) a * h y else 0)
        = ∑ x ∈ Icc 1 M, ∑ w ∈ Icc 1 M,
            if x * w = a then (if a * y = n then f x * g w * h y else 0) else 0 := by
    intro a ha y hy
    by_cases hay : a * y = n
    · have ha1 : 1 ≤ a := (Finset.mem_Icc.1 ha).1
      have haM : a ≤ M := (Finset.mem_Icc.1 ha).2
      rw [if_pos hay, ArithmeticFunction.mul_apply, antidiag_sum a M ha1 haM (fun x w => f x * g w),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hxw : x * w = a
      · rw [if_pos hxw, if_pos hxw, if_pos hay]
      · rw [if_neg hxw, if_neg hxw, zero_mul]
    · rw [if_neg hay]
      symm
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro w _
      split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun y hy => step a ha y hy,
    sum4_comm]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun w hw =>
    Finset.sum_congr rfl fun y hy => ?_
  have e : ∀ a, (if x * w = a then (if a * y = n then f x * g w * h y else 0) else 0)
      = if x * w = a then (if x * w * y = n then f x * g w * h y else 0) else 0 := by
    intro a
    by_cases hxa : x * w = a
    · rw [if_pos hxa, if_pos hxa, hxa]
    · rw [if_neg hxa, if_neg hxa]
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_ite_eq]
  by_cases hxwy : x * w * y = n
  · have hx1 : 1 ≤ x := (Finset.mem_Icc.1 hx).1
    have hw1 : 1 ≤ w := (Finset.mem_Icc.1 hw).1
    have hy1 : 1 ≤ y := (Finset.mem_Icc.1 hy).1
    have : x * w ≤ x * w * y := Nat.le_mul_of_pos_right _ hy1
    have hmem : x * w ∈ Icc 1 M := Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (by omega) (by omega)), by omega⟩
    rw [if_pos hmem]
  · rw [if_neg hxwy]; split_ifs <;> rfl

/-- Swapping the outer `n`-sum with a triple sum representing a coefficient. -/
lemma sum_swap3 (S I : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (F : ℕ → ℕ → ℕ → ℂ)
    (E : ℕ → ℂ) :
    ∑ n ∈ S, (if P n then (∑ x ∈ I, ∑ w ∈ I, ∑ y ∈ I,
        if x * w * y = n then F x w y else 0) * E n else 0)
      = ∑ x ∈ I, ∑ w ∈ I, ∑ y ∈ I,
          if P (x * w * y) ∧ x * w * y ∈ S then F x w y * E (x * w * y) else 0 := by
  have h1 : ∀ n, (if P n then (∑ x ∈ I, ∑ w ∈ I, ∑ y ∈ I,
        if x * w * y = n then F x w y else 0) * E n else 0)
      = ∑ x ∈ I, ∑ w ∈ I, ∑ y ∈ I,
          if x * w * y = n then (if P (x * w * y) then F x w y * E (x * w * y) else 0) else 0 := by
    intro n
    by_cases hP : P n
    · rw [if_pos hP, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : x * w * y = n
      · rw [if_pos h, if_pos h, h, if_pos hP]
      · rw [if_neg h, if_neg h, zero_mul]
    · rw [if_neg hP]
      symm
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro w _
      apply Finset.sum_eq_zero; intro y _
      by_cases h : x * w * y = n
      · rw [if_pos h, h, if_neg hP]
      · rw [if_neg h]
  rw [Finset.sum_congr rfl fun n _ => h1 n]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_eq]
  by_cases hm : x * w * y ∈ S
  · rw [if_pos hm]
    by_cases hP : P (x * w * y)
    · rw [if_pos hP, if_pos ⟨hP, hm⟩]
    · rw [if_neg hP, if_neg (fun h => hP h.1)]
  · rw [if_neg hm, if_neg (fun h => hm h.2)]

/-- Dyadic block lengths `2^i / 2`. -/
def bx (i : ℕ) : ℝ := (2 : ℝ) ^ i / 2

lemma bx_pos (i : ℕ) : 0 < bx i := by unfold bx; positivity

lemma dy_bx_succ (i : ℕ) : Spec.dy (bx (i + 1)) = Finset.Ioc (2 ^ i) (2 ^ (i + 1)) := by
  ext m
  rw [mem_dy_iff (bx_pos _).le, Finset.mem_Ioc]
  unfold bx
  have e1 : (2 : ℝ) ^ (i + 1) / 2 = ((2 ^ i : ℕ) : ℝ) := by push_cast; ring
  have e2 : 2 * ((2 ^ i : ℕ) : ℝ) = ((2 ^ (i + 1) : ℕ) : ℝ) := by push_cast; ring
  rw [e1, e2, Nat.cast_lt, Nat.cast_le]

lemma dy_bx_zero : Spec.dy (bx 0) = {1} := by
  ext m
  rw [mem_dy_iff (bx_pos _).le, Finset.mem_singleton]
  unfold bx
  norm_num
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : m ≤ 1 := by exact_mod_cast h2
    interval_cases m
    · norm_num at h1
    · rfl
  · rintro rfl; norm_num

/-- `[1, 2^K]` is the disjoint union of the blocks `(2^{i-1}, 2^i]`, `i ≤ K`. -/
lemma sum_icc_blocks {R : Type*} [AddCommMonoid R] (G : ℕ → R) (K : ℕ) :
    ∑ x ∈ Icc 1 (2 ^ K), G x = ∑ i ∈ range (K + 1), ∑ x ∈ Spec.dy (bx i), G x := by
  induction K with
  | zero =>
    simp [dy_bx_zero]
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih, dy_bx_succ]
    have hu : Icc 1 (2 ^ (K + 1)) = Icc 1 (2 ^ K) ∪ Ioc (2 ^ K) (2 ^ (K + 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have : 2 ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      omega
    rw [hu, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega

/-- The triple sum over `[1, 2^K]³` as a sum of `(K+1)³` boxes. -/
lemma triple_blocks (K : ℕ) (T : ℕ → ℕ → ℕ → ℂ) :
    ∑ x ∈ Icc 1 (2 ^ K), ∑ w ∈ Icc 1 (2 ^ K), ∑ y ∈ Icc 1 (2 ^ K), T x w y
      = ∑ i ∈ range (K + 1), ∑ j ∈ range (K + 1), ∑ k ∈ range (K + 1),
          ∑ x ∈ Spec.dy (bx i), ∑ w ∈ Spec.dy (bx j), ∑ y ∈ Spec.dy (bx k), T x w y := by
  rw [sum_icc_blocks]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun x _ => sum_icc_blocks (fun w => ∑ y ∈ Icc 1 (2 ^ K), T x w y) K,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ =>
    sum_icc_blocks (fun y => T x w y) K]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]

end IntAsm
end DigitSums.H1
end

/-! ## Part: Asm -/
section

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace IntAsm

lemma bx_ge (i : ℕ) : 1 / 2 ≤ bx i := by
  unfold bx
  have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  linarith

lemma prod_bounds {X W Y : ℝ} (hX : 0 ≤ X) (hW : 0 ≤ W) (hY : 0 ≤ Y) {x w y : ℕ}
    (hx : x ∈ Spec.dy X) (hw : w ∈ Spec.dy W) (hy : y ∈ Spec.dy Y) :
    X * W * Y < ((x * w * y : ℕ) : ℝ) ∧ ((x * w * y : ℕ) : ℝ) ≤ 8 * (X * W * Y) := by
  rw [mem_dy_iff hX] at hx
  rw [mem_dy_iff hW] at hw
  rw [mem_dy_iff hY] at hy
  push_cast
  have h1 : X * W < (x : ℝ) * w := mul_lt_mul'' hx.1 hw.1 hX hW
  have h2 : X * W * Y < (x : ℝ) * w * y := mul_lt_mul'' h1 hy.1 (by positivity) hY
  have h3 : (x : ℝ) * w ≤ (2 * X) * (2 * W) := mul_le_mul hx.2 hw.2 (by positivity) (by positivity)
  have h4 : (x : ℝ) * w * y ≤ (2 * X) * (2 * W) * (2 * Y) :=
    mul_le_mul h3 hy.2 (by positivity) (by positivity)
  constructor
  · exact h2
  · linarith

lemma tri_eq_zero {X W Y ξ : ℝ} {α β γ : ℕ → ℂ} {q a : ℕ} {L R : ℝ}
    (h : ∀ x ∈ Spec.dy X, ∀ w ∈ Spec.dy W, ∀ y ∈ Spec.dy Y,
      ¬ (L ≤ ((x * w * y : ℕ) : ℝ) ∧ ((x * w * y : ℕ) : ℝ) ≤ R) ∨ α x * β w * γ y = 0) :
    tri X W Y ξ α β γ q a L R = 0 := by
  unfold tri
  apply Finset.sum_eq_zero; intro x hx
  apply Finset.sum_eq_zero; intro w hw
  apply Finset.sum_eq_zero; intro y hy
  rcases h x hx w hw y hy with h1 | h1
  · rw [if_neg (fun h2 => h1 ⟨h2.1, h2.2.1⟩)]
  · split_ifs
    · rw [h1, zero_mul]
    · rfl

lemma triS_eq_zero {Q X W Y ξ : ℝ} {α β γ : ℕ → ℂ} {a : ℕ → ℕ} {L R : ℕ → ℝ}
    (h : ∀ q, tri X W Y ξ α β γ q (a q) (L q) (R q) = 0) : triS Q X W Y ξ α β γ a L R = 0 := by
  unfold triS
  apply Finset.sum_eq_zero; intro q _
  rw [h q, norm_zero]

/-- **Node I-A** (paper l. 2436-2441: "split all variables dyadically"): a filtered trilinear sum
over `x, w, y ∈ [1, 2^K]`, with `α, β` supported on `[1, S]`, `S ≤ N^{1/2+ν}`, is a sum of
`(K+1)³` dyadic boxes; boxes with `XWY ∉ [N/8, 2N)` or `X ≥ S` or `W ≥ S` vanish and the others
are bounded by `box_bound`. The `(K+1)³` box count is the explicit `N^{o(1)}` loss of this step. -/
theorem tri_assembly (hPB : RedM.propBothStatement) (z σ ν : ℝ) (hz1 : 43 / 100 ≤ z)
    (hz2 : z < 4 / 9) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hν : 0 ≤ ν) (hν2 : ν < 1 / 2 - z) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ N0 : ℝ, ∀ N, N0 ≤ N →
    ∀ (ξ Q B S : ℝ) (Kn : ℕ), Spec.heightAtLeast N ξ (N ^ σ) → N ^ z ≤ Q → Q ≤ 4 * N ^ z →
      1 ≤ B → S ≤ N ^ (1 / 2 + ν) →
    ∀ (α β γ : ℕ → ℂ), (∀ x, ‖α x‖ ≤ B) → (∀ w, ‖β w‖ ≤ B) →
      (∀ y : ℕ, (y : ℝ) ≤ 16 * N → ‖γ y‖ ≤ B) →
      ((∀ y, γ y = 1) ∨ (∀ y, γ y = (Real.log y : ℂ))) →
      (∀ x : ℕ, S < x → α x = 0) → (∀ w : ℕ, S < w → β w = 0) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L R : ℕ → ℝ), (∀ q, N ≤ L q ∧ R q ≤ 2 * N) →
      ∑ q ∈ Spec.dyadic Q, ‖∑ x ∈ Icc 1 (2 ^ Kn), ∑ w ∈ Icc 1 (2 ^ Kn), ∑ y ∈ Icc 1 (2 ^ Kn),
        (if L q ≤ ((x * w * y : ℕ) : ℝ) ∧ ((x * w * y : ℕ) : ℝ) ≤ R q ∧ x * w * y ≡ a q [MOD q]
          then α x * β w * γ y * Spec.e (ξ * (x * w * y : ℕ)) else 0)‖
        ≤ ((Kn : ℝ) + 1) ^ 3 * (K * B ^ 4 * Real.log (128 * N) * N ^ (1 - c)) := by
  obtain ⟨c, hc, K, hK, N0, hbox⟩ := box_bound hPB z σ ν hz1 hz2 hσ hσ1 hν hν2
  refine ⟨c, hc, K, hK, max N0 1, ?_⟩
  intro N hN ξ Q B S Kn hH hQ1 hQ2 hB hS α β γ hα hβ hγ hγt hαS hβS a ha L R hLR
  have hN0 : N0 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  set bd := K * B ^ 4 * Real.log (128 * N) * N ^ (1 - c) with hbd
  have hbd0 : 0 ≤ bd := by
    have : 0 ≤ Real.log (128 * N) := Real.log_nonneg (by linarith)
    have := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ N) (1 - c)
    have : 0 ≤ B := by linarith
    positivity
  -- each box
  have hboxes : ∀ i j k : ℕ, triS Q (bx i) (bx j) (bx k) ξ α β γ a L R ≤ bd := by
    intro i j k
    set X := bx i
    set W := bx j
    set Y := bx k
    have hX := bx_ge i
    have hW := bx_ge j
    have hY := bx_ge k
    have hX0 : 0 ≤ X := by linarith
    have hW0 : 0 ≤ W := by linarith
    have hY0 : 0 ≤ Y := by linarith
    by_cases hXS : S ≤ X
    · rw [triS_eq_zero (fun q => tri_eq_zero (fun x hx w _ y _ => Or.inr (by
        rw [hαS x (lt_of_le_of_lt hXS ((mem_dy_iff hX0 x).1 hx).1), zero_mul, zero_mul])))]
      exact hbd0
    by_cases hWS : S ≤ W
    · rw [triS_eq_zero (fun q => tri_eq_zero (fun x _ w hw y _ => Or.inr (by
        rw [hβS w (lt_of_le_of_lt hWS ((mem_dy_iff hW0 w).1 hw).1), mul_zero, zero_mul])))]
      exact hbd0
    push Not at hXS hWS
    by_cases hbig : 2 * N ≤ X * W * Y
    · rw [triS_eq_zero (fun q => tri_eq_zero (fun x hx w hw y hy => Or.inl (by
        have := (prod_bounds hX0 hW0 hY0 hx hw hy).1
        have := (hLR q).2
        intro h; linarith [h.2])))]
      exact hbd0
    by_cases hsmall : 8 * (X * W * Y) < N
    · rw [triS_eq_zero (fun q => tri_eq_zero (fun x hx w hw y hy => Or.inl (by
        have := (prod_bounds hX0 hW0 hY0 hx hw hy).2
        have := (hLR q).1
        intro h; linarith [h.1])))]
      exact hbd0
    push Not at hbig hsmall
    have hXW : 1 / 4 ≤ X * W := by nlinarith
    have hY8 : Y ≤ 8 * N := by nlinarith
    have hγY : ∀ y ∈ Spec.dy Y, ‖γ y‖ ≤ B := by
      intro y hy
      apply hγ
      have := ((mem_dy_iff hY0 y).1 hy).2
      linarith
    exact hbox N hN0 ξ Q X W Y B hH hQ1 hQ2 hX hW hY (by linarith) hbig.le (hXS.le.trans hS)
      (hWS.le.trans hS) hB α β γ hα hβ hγY hγt a ha L R
  -- decomposition
  have hdec : ∀ q, ‖∑ x ∈ Icc 1 (2 ^ Kn), ∑ w ∈ Icc 1 (2 ^ Kn), ∑ y ∈ Icc 1 (2 ^ Kn),
        (if L q ≤ ((x * w * y : ℕ) : ℝ) ∧ ((x * w * y : ℕ) : ℝ) ≤ R q ∧ x * w * y ≡ a q [MOD q]
          then α x * β w * γ y * Spec.e (ξ * (x * w * y : ℕ)) else 0)‖
      ≤ ∑ i ∈ range (Kn + 1), ∑ j ∈ range (Kn + 1), ∑ k ∈ range (Kn + 1),
          ‖tri (bx i) (bx j) (bx k) ξ α β γ q (a q) (L q) (R q)‖ := by
    intro q
    rw [triple_blocks]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rfl
  refine (Finset.sum_le_sum fun q _ => hdec q).trans ?_
  rw [Finset.sum_comm]
  have h1 : ∀ i ∈ range (Kn + 1), ∑ q ∈ Spec.dyadic Q, ∑ j ∈ range (Kn + 1),
      ∑ k ∈ range (Kn + 1), ‖tri (bx i) (bx j) (bx k) ξ α β γ q (a q) (L q) (R q)‖
      ≤ ((Kn : ℝ) + 1) ^ 2 * bd := by
    intro i _
    rw [Finset.sum_comm]
    calc ∑ j ∈ range (Kn + 1), ∑ q ∈ Spec.dyadic Q, ∑ k ∈ range (Kn + 1),
          ‖tri (bx i) (bx j) (bx k) ξ α β γ q (a q) (L q) (R q)‖
        = ∑ j ∈ range (Kn + 1), ∑ k ∈ range (Kn + 1),
            triS Q (bx i) (bx j) (bx k) ξ α β γ a L R := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]; rfl
      _ ≤ ∑ j ∈ range (Kn + 1), ∑ k ∈ range (Kn + 1), bd :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hboxes i j k
      _ = ((Kn : ℝ) + 1) ^ 2 * bd := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  refine (Finset.sum_le_sum h1).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  apply le_of_eq; ring

end IntAsm
end DigitSums.H1
end

/-! ## Part: Arith -/
section

open Finset ArithmeticFunction
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace IntAsm

/-- The inner progression sum of `S_f`. -/
def inn (g : ℕ → ℂ) (N ξ : ℝ) (q a : ℕ) (L U : ℝ) : ℂ :=
  ∑ n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊, if L ≤ n ∧ (n : ℝ) ≤ U ∧ n ≡ a [MOD q] then g n * Spec.e (ξ * n) else 0

lemma sf_eq_inn (f : ℕ → ℂ) (N Q ξ : ℝ) (a : ℕ → ℕ) (L U : ℕ → ℝ) :
    Spec.SfChoice f N Q ξ a L U = ∑ q ∈ Spec.dyadic Q, ‖inn f N ξ q (a q) (L q) (U q)‖ := rfl

lemma inn_congr {f g : ℕ → ℂ} {N : ℝ} (h : ∀ n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊, f n = g n) (ξ : ℝ) (q a : ℕ)
    (L U : ℝ) : inn f N ξ q a L U = inn g N ξ q a L U := by
  unfold inn
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [h n hn]

lemma inn_add (f g : ℕ → ℂ) (N ξ : ℝ) (q a : ℕ) (L U : ℝ) :
    inn (fun n => f n + g n) N ξ q a L U = inn f N ξ q a L U + inn g N ξ q a L U := by
  unfold inn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> ring

lemma inn_smul (s : ℂ) (f : ℕ → ℂ) (N ξ : ℝ) (q a : ℕ) (L U : ℝ) :
    inn (fun n => s * f n) N ξ q a L U = s * inn f N ξ q a L U := by
  unfold inn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> ring

/-- Opening a triple-sum coefficient inside the progression sum (paper l. 2436). -/
lemma inn_tri {N : ℝ} (hN : 0 ≤ N) (Kn : ℕ) (F : ℕ → ℕ → ℕ → ℂ) (ξ : ℝ) (q a : ℕ) {L U : ℝ}
    (hL : N ≤ L) (hU : U ≤ 2 * N) :
    inn (fun n => ∑ x ∈ Icc 1 (2 ^ Kn), ∑ w ∈ Icc 1 (2 ^ Kn), ∑ y ∈ Icc 1 (2 ^ Kn),
        if x * w * y = n then F x w y else 0) N ξ q a L U
      = ∑ x ∈ Icc 1 (2 ^ Kn), ∑ w ∈ Icc 1 (2 ^ Kn), ∑ y ∈ Icc 1 (2 ^ Kn),
        (if L ≤ ((x * w * y : ℕ) : ℝ) ∧ ((x * w * y : ℕ) : ℝ) ≤ U ∧ x * w * y ≡ a [MOD q]
          then F x w y * Spec.e (ξ * (x * w * y : ℕ)) else 0) := by
  unfold inn
  rw [sum_swap3 (Icc ⌈N⌉₊ ⌊2 * N⌋₊) (Icc 1 (2 ^ Kn))
    (fun n : ℕ => L ≤ (n : ℝ) ∧ (n : ℝ) ≤ U ∧ n ≡ a [MOD q]) F (fun n : ℕ => Spec.e (ξ * n))]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ =>
    Finset.sum_congr rfl fun y _ => ?_
  by_cases hP : L ≤ ((x * w * y : ℕ) : ℝ) ∧ ((x * w * y : ℕ) : ℝ) ≤ U ∧ x * w * y ≡ a [MOD q]
  · have hm : x * w * y ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊ := by
      rw [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by linarith)]
      exact ⟨by linarith [hP.1], by linarith [hP.2.1]⟩
    rw [if_pos ⟨hP, hm⟩, if_pos hP]
  · rw [if_neg (fun h => hP h.1), if_neg hP]

/-! ### The three Vaughan-type expansions on `[N, 2N]` -/

lemma sqrt_lt_of {N : ℝ} (hN : 3 ≤ N) {n : ℕ} (hn : N ≤ n) : Real.sqrt (2 * N) < n := by
  have h : Real.sqrt (2 * N) < N := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  linarith

lemma mem_range_facts {N : ℝ} (hN : 3 ≤ N) {n : ℕ} (hn : n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊) :
    N ≤ n ∧ (n : ℝ) ≤ 2 * N ∧ 1 ≤ n := by
  rw [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by linarith)] at hn
  refine ⟨hn.1, hn.2, ?_⟩
  have : (1 : ℝ) ≤ n := by linarith [hn.1]
  exact_mod_cast this

lemma le_two_pow {N : ℝ} (hN : 3 ≤ N) {n : ℕ} (hn : n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊) (Kn : ℕ)
    (hK : ⌊2 * N⌋₊ ≤ 2 ^ Kn) : n ≤ 2 ^ Kn :=
  le_trans (Finset.mem_Icc.1 hn).2 hK

/-- Möbius coefficient of the Vaughan expansion, as a complex function. -/
def mC (N : ℝ) (x : ℕ) : ℂ := ((Mtr N x : ℤ) : ℂ)

lemma mC_norm (N : ℝ) (x : ℕ) : ‖mC N x‖ ≤ 1 := by
  unfold mC
  rw [Complex.norm_intCast]
  show |((Mtr N x : ℤ) : ℝ)| ≤ 1
  have : Mtr N x = if (x : ℝ) ≤ Real.sqrt (2 * N) then moebius x else 0 := rfl
  rw [this]
  split_ifs
  · exact_mod_cast abs_moebius_le_one
  · simp

lemma mC_supp (N : ℝ) (x : ℕ) (hx : Real.sqrt (2 * N) < x) : mC N x = 0 := by
  unfold mC
  have : Mtr N x = if (x : ℝ) ≤ Real.sqrt (2 * N) then moebius x else 0 := rfl
  rw [this, if_neg (not_le.2 hx)]; simp

/-- **μ on `[N, 2N]`** (paper l. 2437, Vaughan with `U = V = √(2N)`):
`μ(n) = -Σ_{xwy=n} μ_{≤√2N}(x) μ_{≤√2N}(w)`. -/
lemma mu_tri {N : ℝ} (hN : 3 ≤ N) (Kn : ℕ) (hK : ⌊2 * N⌋₊ ≤ 2 ^ Kn) :
    ∀ n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊, Spec.moebiusC n = -1 * ∑ x ∈ Icc 1 (2 ^ Kn),
      ∑ w ∈ Icc 1 (2 ^ Kn), ∑ y ∈ Icc 1 (2 ^ Kn),
        if x * w * y = n then mC N x * mC N w * (fun _ => (1 : ℂ)) y else 0 := by
  intro n hn
  obtain ⟨h1, h2, h3⟩ := mem_range_facts hN hn
  have hM : Mtr N n = 0 := by
    have : Mtr N n = if (n : ℝ) ≤ Real.sqrt (2 * N) then moebius n else 0 := rfl
    rw [this, if_neg (not_le.2 (sqrt_lt_of hN h1))]
  have hv := vaughanMu N n h2
  rw [hM, mul_zero, zero_sub] at hv
  have hc := conv3 (Mtr N) (Mtr N) (ArithmeticFunction.zeta : ArithmeticFunction ℤ) n (2 ^ Kn) h3
    (le_two_pow hN hn Kn hK)
  unfold Spec.moebiusC
  rw [hv, hc]
  push_cast
  rw [neg_one_mul, neg_inj]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ =>
    Finset.sum_congr rfl fun y hy => ?_
  have hy0 : y ≠ 0 := by have := (Finset.mem_Icc.1 hy).1; omega
  split_ifs
  · simp [mC, natCoe_apply, zeta_apply, hy0]
  · rfl

/-- Real-valued truncated Möbius and von Mangoldt pieces, as complex functions. -/
def mR (N : ℝ) (x : ℕ) : ℂ := ((MtrR N x : ℝ) : ℂ)
def jR (N : ℝ) (x : ℕ) : ℂ := ((JtrR N x : ℝ) : ℂ)
def oneC (x : ℕ) : ℂ := if x = 1 then 1 else 0
def logC (y : ℕ) : ℂ := ((Real.log y : ℝ) : ℂ)

lemma mR_norm (N : ℝ) (x : ℕ) : ‖mR N x‖ ≤ 1 := by
  unfold mR
  rw [Complex.norm_real, Real.norm_eq_abs]
  rw [VaughanLambdaAux.Mtr_apply]
  split_ifs
  · have := @abs_moebius_le_one x
    have h : |((moebius x : ℤ) : ℝ)| = ((|moebius x| : ℤ) : ℝ) := by push_cast; rfl
    rw [show ((moebius : ArithmeticFunction ℤ) x : ℝ) = ((moebius x : ℤ) : ℝ) from rfl, h]
    exact_mod_cast this
  · simp

lemma mR_supp (N : ℝ) (x : ℕ) (hx : Real.sqrt (2 * N) < x) : mR N x = 0 := by
  unfold mR; rw [VaughanLambdaAux.Mtr_apply, if_neg (not_le.2 hx)]; simp

lemma jR_norm {N : ℝ} (hN : 1 ≤ N) (x : ℕ) : ‖jR N x‖ ≤ Real.log (2 * N) := by
  unfold jR
  rw [Complex.norm_real, Real.norm_eq_abs, VaughanLambdaAux.Jtr_apply]
  have hl : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  split_ifs with h
  · rw [abs_of_nonneg vonMangoldt_nonneg]
    refine vonMangoldt_le_log.trans ?_
    rcases Nat.eq_zero_or_pos x with hx | hx
    · subst hx; simp [hl]
    · apply Real.log_le_log (by exact_mod_cast hx)
      have : Real.sqrt (2 * N) ≤ 2 * N := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      linarith
  · simp [hl]

lemma jR_supp (N : ℝ) (x : ℕ) (hx : Real.sqrt (2 * N) < x) : jR N x = 0 := by
  unfold jR; rw [VaughanLambdaAux.Jtr_apply, if_neg (not_le.2 hx)]; simp

lemma oneC_norm (x : ℕ) : ‖oneC x‖ ≤ 1 := by unfold oneC; split_ifs <;> simp

lemma oneC_supp (x : ℕ) (hx : 1 < x) : oneC x = 0 := by unfold oneC; rw [if_neg (by omega)]

lemma logC_norm {N : ℝ} (hN : 1 ≤ N) (y : ℕ) (hy : (y : ℝ) ≤ 16 * N) :
    ‖logC y‖ ≤ Real.log (16 * N) := by
  unfold logC
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg y)]
  rcases Nat.eq_zero_or_pos y with h | h
  · subst h; simp; exact Real.log_nonneg (by linarith)
  · exact Real.log_le_log (by exact_mod_cast h) hy

/-- **Λ on `[N, 2N]`** (paper l. 2438): `Λ(n) = Σ_{xwy=n} μ_{≤√2N}(x)·1_{w=1}·log y
 - Σ_{xwy=n} μ_{≤√2N}(x) Λ_{≤√2N}(w)`. -/
lemma lam_tri {N : ℝ} (hN : 3 ≤ N) (Kn : ℕ) (hK : ⌊2 * N⌋₊ ≤ 2 ^ Kn) :
    ∀ n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊, Spec.vonMangoldtC n =
      (∑ x ∈ Icc 1 (2 ^ Kn), ∑ w ∈ Icc 1 (2 ^ Kn), ∑ y ∈ Icc 1 (2 ^ Kn),
        if x * w * y = n then mR N x * oneC w * logC y else 0) +
      -1 * ∑ x ∈ Icc 1 (2 ^ Kn), ∑ w ∈ Icc 1 (2 ^ Kn), ∑ y ∈ Icc 1 (2 ^ Kn),
        if x * w * y = n then mR N x * jR N w * (fun _ => (1 : ℂ)) y else 0 := by
  intro n hn
  obtain ⟨h1, h2, h3⟩ := mem_range_facts hN hn
  have hJ : JtrR N n = 0 := by
    rw [VaughanLambdaAux.Jtr_apply, if_neg (not_le.2 (sqrt_lt_of hN h1))]
  have hv := vaughanLambda N n h2
  rw [hJ, add_zero] at hv
  have hc1 := conv3 (MtrR N) (1 : ArithmeticFunction ℝ) ArithmeticFunction.log n (2 ^ Kn) h3
    (le_two_pow hN hn Kn hK)
  have hc2 := conv3 (MtrR N) (JtrR N) (ArithmeticFunction.zeta : ArithmeticFunction ℝ) n (2 ^ Kn) h3
    (le_two_pow hN hn Kn hK)
  rw [mul_one] at hc1
  unfold Spec.vonMangoldtC
  rw [hv, hc1, hc2]
  push_cast
  rw [neg_one_mul, ← sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ =>
      Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · simp only [mR, oneC, logC, ArithmeticFunction.one_apply, log_apply]
      split_ifs <;> push_cast <;> ring
    · rfl
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ =>
      Finset.sum_congr rfl fun y hy => ?_
    have hy0 : y ≠ 0 := by have := (Finset.mem_Icc.1 hy).1; omega
    split_ifs
    · simp [mR, jR, natCoe_apply, zeta_apply, hy0]
    · rfl

end IntAsm
end DigitSums.H1
end

/-! ## Part: UpperML -/
section

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace IntAsm

/-- `log(128N) ≤ N^t` eventually. -/
lemma log_le_rpow_eventually (t : ℝ) (ht : 0 < t) :
    ∃ N1 : ℝ, 1 ≤ N1 ∧ ∀ N, N1 ≤ N → Real.log (128 * N) ≤ N ^ t := by
  obtain ⟨N1, hN1, h⟩ := eventually_rpow (t / 2) (by linarith) ((128 : ℝ) ^ (t / 2) / (t / 2))
  refine ⟨N1, hN1, fun N hN => ?_⟩
  have hN0 : 0 ≤ N := by linarith
  have h1 := Real.log_le_rpow_div (x := 128 * N) (ε := t / 2) (by positivity) (by linarith)
  rw [Real.mul_rpow (by norm_num) hN0] at h1
  have h2 := h N hN
  have e : N ^ t = N ^ (t / 2) * N ^ (t / 2) := by rw [← Real.rpow_add' hN0 (by linarith)]; ring_nf
  have hp : 0 ≤ N ^ (t / 2) := Real.rpow_nonneg hN0 _
  calc Real.log (128 * N) ≤ 128 ^ (t / 2) * N ^ (t / 2) / (t / 2) := h1
    _ = (128 ^ (t / 2) / (t / 2)) * N ^ (t / 2) := by ring
    _ ≤ N ^ (t / 2) * N ^ (t / 2) := mul_le_mul_of_nonneg_right h2 hp
    _ = N ^ t := e.symm

/-- The number of dyadic scales: `Kn = log₂⌊2N⌋ + 1` has `⌊2N⌋ ≤ 2^Kn` and `Kn + 1 ≤ 4 log(128N)`. -/
lemma kn_facts {N : ℝ} (hN : 1 ≤ N) :
    ⌊2 * N⌋₊ ≤ 2 ^ (Nat.log 2 ⌊2 * N⌋₊ + 1) ∧
      ((Nat.log 2 ⌊2 * N⌋₊ + 1 : ℕ) : ℝ) + 1 ≤ 4 * Real.log (128 * N) := by
  refine ⟨(Nat.lt_pow_succ_log_self (by norm_num) _).le, ?_⟩
  set m := ⌊2 * N⌋₊
  have hm : m ≠ 0 := by
    have : (1 : ℝ) ≤ m := by
      have := Nat.lt_floor_add_one (2 * N)
      have h2 : (2 : ℝ) ≤ 2 * N := by linarith
      have : (1 : ℕ) ≤ m := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast this
    intro h; rw [h] at this; norm_num at this
  have hpow := Nat.pow_log_le_self 2 hm
  have hmN : (m : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
  have hk : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log (128 * N) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    have : ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ m := by exact_mod_cast hpow
    push_cast at this
    linarith
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hl : 1 ≤ Real.log (128 * N) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hk0 : (0 : ℝ) ≤ Nat.log 2 m := Nat.cast_nonneg _
  have : (Nat.log 2 m : ℝ) ≤ 2 * Real.log (128 * N) := by nlinarith
  push_cast
  linarith

/-- `√(2N) ≤ N^{1/2+ν}` once `√2 ≤ N^ν`. -/
lemma sqrt_le_rpow {N ν : ℝ} (hN : 0 < N) (h : Real.sqrt 2 ≤ N ^ ν) :
    Real.sqrt (2 * N) ≤ N ^ (1 / 2 + ν) := by
  rw [Real.rpow_add hN, Real.sqrt_mul (by norm_num), ← Real.sqrt_eq_rpow, mul_comm]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

/-- **Node I-C, upper block for `μ` and `Λ`** (paper l. 2436-2445): for `.43 ≤ z < 4/9` and
`N^z ≤ Q ≤ 4N^z`, `S_μ, S_Λ ≪ N^{1-c}`. The Vaughan expansion gives at most two trilinear
pieces; dyadic splitting costs `(Kn+1)³ ≤ 64 log³(128N)`, coefficients cost
`B⁴ ≤ 16 log⁴(128N)`, and `box_bound` costs `log(128N)`: all absorbed by `N^{c₀/2}`. -/
theorem upper_mu_lam (hPB : RedM.propBothStatement) (z σ : ℝ) (hz1 : 43 / 100 ≤ z)
    (hz2 : z < 4 / 9) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ N0 : ℝ, ∀ N, N0 ≤ N →
    ∀ (ξ Q : ℝ), Spec.heightAtLeast N ξ (N ^ σ) → N ^ z ≤ Q → Q ≤ 4 * N ^ z →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L U : ℕ → ℝ), (∀ q, N ≤ L q ∧ U q ≤ 2 * N) →
      Spec.SfChoice Spec.moebiusC N Q ξ a L U ≤ K * N ^ (1 - c) ∧
      Spec.SfChoice Spec.vonMangoldtC N Q ξ a L U ≤ K * N ^ (1 - c) := by
  set ν := (1 / 2 - z) / 2 with hνdef
  have hν0 : 0 < ν := by rw [hνdef]; linarith
  obtain ⟨c0, hc0, K0, hK0, N0, hasm⟩ :=
    tri_assembly hPB z σ ν hz1 hz2 hσ hσ1 hν0.le (by rw [hνdef]; linarith)
  obtain ⟨N1, hN1, hlog⟩ := log_le_rpow_eventually (c0 / 16) (by positivity)
  obtain ⟨N2, hN2, hsq⟩ := eventually_rpow ν hν0 (Real.sqrt 2)
  refine ⟨c0 / 2, by positivity, 2048 * K0, by positivity, max (max N0 N1) (max N2 3), ?_⟩
  intro N hN ξ Q hH hQ1 hQ2 a ha L U hLU
  have hN0' : N0 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1' : N1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2' : N2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : 0 < N := by linarith
  set ℓ := Real.log (128 * N) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hℓN : ℓ ≤ N ^ (c0 / 16) := hlog N hN1'
  obtain ⟨hK, hKℓ⟩ := kn_facts (N := N) (by linarith)
  set Kn := Nat.log 2 ⌊2 * N⌋₊ + 1 with hKn
  have hS : Real.sqrt (2 * N) ≤ N ^ (1 / 2 + ν) := sqrt_le_rpow hNpos (hsq N hN2')
  -- absorption of all logarithmic losses
  have hNc : 0 ≤ N ^ (1 - c0) := Real.rpow_nonneg hNpos.le _
  have habs : ℓ ^ 8 * N ^ (1 - c0) ≤ N ^ (1 - c0 / 2) := by
    have h8 : ℓ ^ 8 ≤ (N ^ (c0 / 16)) ^ 8 := pow_le_pow_left₀ (by linarith) hℓN 8
    have e : (N ^ (c0 / 16)) ^ 8 * N ^ (1 - c0) = N ^ (1 - c0 / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]; ring_nf
    calc ℓ ^ 8 * N ^ (1 - c0) ≤ (N ^ (c0 / 16)) ^ 8 * N ^ (1 - c0) :=
          mul_le_mul_of_nonneg_right h8 hNc
      _ = N ^ (1 - c0 / 2) := e
  have hKn3 : ((Kn : ℝ) + 1) ^ 3 ≤ 64 * ℓ ^ 3 := by
    have h0 : (0 : ℝ) ≤ (Kn : ℝ) + 1 := by positivity
    calc ((Kn : ℝ) + 1) ^ 3 ≤ (4 * ℓ) ^ 3 := pow_le_pow_left₀ h0 hKℓ 3
      _ = 64 * ℓ ^ 3 := by ring
  have hpiece : ∀ B : ℝ, 1 ≤ B → B ≤ 2 * ℓ →
      ((Kn : ℝ) + 1) ^ 3 * (K0 * B ^ 4 * ℓ * N ^ (1 - c0)) ≤ 1024 * K0 * N ^ (1 - c0 / 2) := by
    intro B hB1 hB2
    have hB4 : B ^ 4 ≤ (2 * ℓ) ^ 4 := pow_le_pow_left₀ (by linarith) hB2 4
    have hX : 0 ≤ K0 * B ^ 4 * ℓ * N ^ (1 - c0) := by positivity
    calc ((Kn : ℝ) + 1) ^ 3 * (K0 * B ^ 4 * ℓ * N ^ (1 - c0))
        ≤ 64 * ℓ ^ 3 * (K0 * B ^ 4 * ℓ * N ^ (1 - c0)) := mul_le_mul_of_nonneg_right hKn3 hX
      _ ≤ 64 * ℓ ^ 3 * (K0 * (2 * ℓ) ^ 4 * ℓ * N ^ (1 - c0)) := by gcongr
      _ = 1024 * K0 * (ℓ ^ 8 * N ^ (1 - c0)) := by ring
      _ ≤ 1024 * K0 * N ^ (1 - c0 / 2) := by gcongr
  have hγ1 : ∀ y : ℕ, (y : ℝ) ≤ 16 * N → ‖(fun _ => (1 : ℂ)) y‖ ≤ 1 := fun y _ => by simp
  constructor
  · -- μ
    rw [sf_eq_inn]
    have hq : ∀ q ∈ Spec.dyadic Q, ‖inn Spec.moebiusC N ξ q (a q) (L q) (U q)‖ =
        ‖∑ x ∈ Icc 1 (2 ^ Kn), ∑ w ∈ Icc 1 (2 ^ Kn), ∑ y ∈ Icc 1 (2 ^ Kn),
          (if L q ≤ ((x * w * y : ℕ) : ℝ) ∧ ((x * w * y : ℕ) : ℝ) ≤ U q ∧
              x * w * y ≡ a q [MOD q]
            then mC N x * mC N w * (fun _ => (1 : ℂ)) y * Spec.e (ξ * (x * w * y : ℕ)) else 0)‖ := by
      intro q _
      rw [inn_congr (mu_tri hN3 Kn hK), inn_smul, inn_tri hNpos.le Kn _ ξ q (a q) (hLU q).1
        (hLU q).2, norm_mul]
      simp
    rw [Finset.sum_congr rfl hq]
    have h := hasm N hN0' ξ Q 1 (Real.sqrt (2 * N)) Kn hH hQ1 hQ2 le_rfl hS (mC N) (mC N)
      (fun _ => 1) (mC_norm N) (mC_norm N) hγ1 (Or.inl fun _ => rfl) (mC_supp N) (mC_supp N)
      a ha L U hLU
    refine h.trans ((hpiece 1 le_rfl (by linarith)).trans ?_)
    have := Real.rpow_nonneg hNpos.le (1 - c0 / 2)
    nlinarith
  · -- Λ
    rw [sf_eq_inn]
    set B := 1 + Real.log (16 * N) with hBdef
    have hl16 : 0 ≤ Real.log (16 * N) := Real.log_nonneg (by linarith)
    have hB1 : 1 ≤ B := by linarith
    have hB2 : B ≤ 2 * ℓ := by
      have : Real.log (16 * N) ≤ ℓ := Real.log_le_log (by positivity) (by linarith)
      linarith
    have hl2 : Real.log (2 * N) ≤ B := by
      have : Real.log (2 * N) ≤ Real.log (16 * N) := Real.log_le_log (by positivity) (by linarith)
      linarith
    have hq : ∀ q ∈ Spec.dyadic Q, ‖inn Spec.vonMangoldtC N ξ q (a q) (L q) (U q)‖ ≤
        ‖∑ x ∈ Icc 1 (2 ^ Kn), ∑ w ∈ Icc 1 (2 ^ Kn), ∑ y ∈ Icc 1 (2 ^ Kn),
          (if L q ≤ ((x * w * y : ℕ) : ℝ) ∧ ((x * w * y : ℕ) : ℝ) ≤ U q ∧
              x * w * y ≡ a q [MOD q]
            then mR N x * oneC w * logC y * Spec.e (ξ * (x * w * y : ℕ)) else 0)‖ +
        ‖∑ x ∈ Icc 1 (2 ^ Kn), ∑ w ∈ Icc 1 (2 ^ Kn), ∑ y ∈ Icc 1 (2 ^ Kn),
          (if L q ≤ ((x * w * y : ℕ) : ℝ) ∧ ((x * w * y : ℕ) : ℝ) ≤ U q ∧
              x * w * y ≡ a q [MOD q]
            then mR N x * jR N w * (fun _ => (1 : ℂ)) y * Spec.e (ξ * (x * w * y : ℕ))
            else 0)‖ := by
      intro q _
      rw [inn_congr (lam_tri hN3 Kn hK), inn_add, inn_smul,
        inn_tri hNpos.le Kn _ ξ q (a q) (hLU q).1 (hLU q).2,
        inn_tri hNpos.le Kn _ ξ q (a q) (hLU q).1 (hLU q).2]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul]; simp
    refine (Finset.sum_le_sum hq).trans ?_
    rw [Finset.sum_add_distrib]
    have h1 := hasm N hN0' ξ Q B (Real.sqrt (2 * N)) Kn hH hQ1 hQ2 hB1 hS (mR N) oneC logC
      (fun x => (mR_norm N x).trans hB1) (fun w => (oneC_norm w).trans hB1)
      (fun y hy => (logC_norm (by linarith) y hy).trans (by linarith))
      (Or.inr fun _ => rfl) (mR_supp N)
      (fun w hw => oneC_supp w (by
        have : (1 : ℝ) < w := lt_of_le_of_lt (by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith) hw
        exact_mod_cast this))
      a ha L U hLU
    have h2 := hasm N hN0' ξ Q B (Real.sqrt (2 * N)) Kn hH hQ1 hQ2 hB1 hS (mR N) (jR N)
      (fun _ => 1) (fun x => (mR_norm N x).trans hB1)
      (fun w => (jR_norm (by linarith) w).trans hl2) (fun y hy => (hγ1 y hy).trans hB1)
      (Or.inl fun _ => rfl) (mR_supp N) (jR_supp N) a ha L U hLU
    have p1 := hpiece B hB1 hB2
    linarith

end IntAsm
end DigitSums.H1
end

/-! ## Part: Liou -/
section

open Finset ArithmeticFunction
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace IntAsm

/-- Indicator of the nonzero squares `t ≤ D²`. -/
def sqD (D : ℝ) : ArithmeticFunction ℤ :=
  ⟨fun t => if t ≠ 0 ∧ IsSquare t ∧ (t : ℝ) ≤ D ^ 2 then 1 else 0, by simp⟩

lemma sqD_apply (D : ℝ) (t : ℕ) :
    sqD D t = if t ≠ 0 ∧ IsSquare t ∧ (t : ℝ) ≤ D ^ 2 then 1 else 0 := rfl

/-- The grouped middle coefficient `β(v) = Σ_{w t = v, t = d², d ≤ D} μ_{≤√2N}(w)`. -/
def bC (N D : ℝ) (v : ℕ) : ℂ := (((Mtr N * sqD D) v : ℤ) : ℂ)

/-- The square-divisor tail `Σ_{d² | n, d > D} μ(n/d²)`. -/
def tailC (D : ℝ) (n : ℕ) : ℂ :=
  ∑ t ∈ n.divisors.filter (fun t : ℕ => IsSquare t ∧ ¬ (t : ℝ) ≤ D ^ 2),
    ((moebius (n / t : ℕ) : ℤ) : ℂ)

lemma conv_div_sum (f g : ArithmeticFunction ℤ) (n : ℕ) :
    (f * g) n = ∑ t ∈ n.divisors, f t * g (n / t) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b)]

set_option maxHeartbeats 1000000 in
/-- **λ on `[N, 2N]`** (paper l. 2439, via `λ = Σ_{d²|n} μ(n/d²)` and Vaughan for μ):
`λ(n) = -Σ_{xvy=n} μ_{≤√2N}(x) β(v) + tail(n)`, valid when `D² √(2N) < N`. -/
lemma liou_tri {N D : ℝ} (hN : 3 ≤ N) (hD : 1 ≤ D) (hD2 : D ^ 2 * Real.sqrt (2 * N) < N)
    (Kn : ℕ) (hK : ⌊2 * N⌋₊ ≤ 2 ^ Kn) :
    ∀ n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊, Spec.liouville n = -1 * ∑ x ∈ Icc 1 (2 ^ Kn),
      ∑ w ∈ Icc 1 (2 ^ Kn), ∑ y ∈ Icc 1 (2 ^ Kn),
        (if x * w * y = n then mC N x * bC N D w * (fun _ => (1 : ℂ)) y else 0) + tailC D n := by
  intro n hn
  obtain ⟨h1, h2, h3⟩ := mem_range_facts hN hn
  rw [liouville_eq_sum n h3,
    ← Finset.sum_filter_add_sum_filter_not _ (fun t : ℕ => (t : ℝ) ≤ D ^ 2),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  -- the head
  have hhead : (sqD D * moebius) n = -(Mtr N * (Mtr N * sqD D) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n := by
    have e1 : (sqD D * moebius) n = (sqD D * -(Mtr N * Mtr N *
        (ArithmeticFunction.zeta : ArithmeticFunction ℤ))) n := by
      rw [conv_div_sum, conv_div_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht0 : t ≠ 0 := (Nat.pos_of_mem_divisors ht).ne'
      have htn : t ∣ n := Nat.dvd_of_mem_divisors ht
      by_cases hs : IsSquare t ∧ (t : ℝ) ≤ D ^ 2
      · have htpos : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero ht0
        have hcast : ((n / t : ℕ) : ℝ) = (n : ℝ) / t := Nat.cast_div htn htpos.ne'
        have hle : ((n / t : ℕ) : ℝ) ≤ 2 * N := by
          rw [hcast]
          have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ht0
          have : (n : ℝ) / t ≤ n := div_le_self (by positivity) ht1
          linarith
        have hgt : Real.sqrt (2 * N) < ((n / t : ℕ) : ℝ) := by
          rw [hcast]
          have hD0 : 0 < D ^ 2 := by positivity
          have hq : (n : ℝ) / t * D ^ 2 ≥ n := by
            have : (n : ℝ) / t * t = n := div_mul_cancel₀ _ htpos.ne'
            have h0 : (0 : ℝ) ≤ n / t := by positivity
            nlinarith [hs.2]
          by_contra hc; push Not at hc
          have : (n : ℝ) / t * D ^ 2 ≤ Real.sqrt (2 * N) * D ^ 2 :=
            mul_le_mul_of_nonneg_right hc hD0.le
          nlinarith
        have hv := vaughanMu N (n / t) hle
        have hM : Mtr N (n / t) = 0 := by
          have : Mtr N (n / t) = if ((n / t : ℕ) : ℝ) ≤ Real.sqrt (2 * N)
            then moebius (n / t) else 0 := rfl
          rw [this, if_neg (not_le.2 hgt)]
        have key : moebius (n / t) = (-(Mtr N * Mtr N *
            (ArithmeticFunction.zeta : ArithmeticFunction ℤ))) (n / t) := by
          rw [ArithmeticFunction.neg_apply, hv, hM]; ring
        rw [key]
      · have h0 : sqD D t = 0 := by
          rw [sqD_apply]; split_ifs with h
          · exact absurd ⟨h.2.1, h.2.2⟩ hs
          · rfl
        rw [h0, zero_mul, zero_mul]
    rw [e1]
    have e2 : sqD D * -(Mtr N * Mtr N * (ArithmeticFunction.zeta : ArithmeticFunction ℤ))
        = -(Mtr N * (Mtr N * sqD D) * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) := by
      ring
    rw [e2, ArithmeticFunction.neg_apply]
  have hsum : ∑ t ∈ n.divisors.filter (fun t : ℕ => IsSquare t ∧ (t : ℝ) ≤ D ^ 2),
      ((moebius (n / t : ℕ) : ℤ) : ℂ) = (((sqD D * moebius) n : ℤ) : ℂ) := by
    rw [conv_div_sum, Finset.sum_filter]
    push_cast
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht0 : t ≠ 0 := (Nat.pos_of_mem_divisors ht).ne'
    by_cases hs : IsSquare t ∧ (t : ℝ) ≤ D ^ 2
    · rw [if_pos hs, sqD_apply, if_pos ⟨ht0, hs⟩]; simp
    · rw [if_neg hs, sqD_apply, if_neg (by tauto)]; simp
  rw [hsum, hhead,
    conv3 (Mtr N) (Mtr N * sqD D) (ArithmeticFunction.zeta : ArithmeticFunction ℤ) n (2 ^ Kn) h3
      (le_two_pow hN hn Kn hK)]
  push_cast
  rw [neg_one_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ =>
    Finset.sum_congr rfl fun y hy => ?_
  have hy0 : y ≠ 0 := by have := (Finset.mem_Icc.1 hy).1; omega
  split_ifs
  · simp [mC, bC, natCoe_apply, zeta_apply, hy0]
  · rfl

lemma card_antidiag (v : ℕ) : (v.divisorsAntidiagonal.card : ℝ) = (v.divisors.card : ℝ) := by
  rw [← Nat.map_div_right_divisors, Finset.card_map]

lemma bC_norm_le_card (N D : ℝ) (v : ℕ) : ‖bC N D v‖ ≤ (v.divisors.card : ℝ) := by
  unfold bC
  rw [Complex.norm_intCast, ← card_antidiag, ArithmeticFunction.mul_apply]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [abs_mul]
  have h1 : |((Mtr N p.1 : ℤ) : ℝ)| ≤ 1 := by
    have : Mtr N p.1 = if (p.1 : ℝ) ≤ Real.sqrt (2 * N) then moebius p.1 else 0 := rfl
    rw [this]; split_ifs
    · exact_mod_cast abs_moebius_le_one
    · simp
  have h2 : |((sqD D p.2 : ℤ) : ℝ)| ≤ 1 := by rw [sqD_apply]; split_ifs <;> simp
  push_cast
  nlinarith [abs_nonneg ((Mtr N p.1 : ℤ) : ℝ), abs_nonneg ((sqD D p.2 : ℤ) : ℝ)]

lemma bC_supp (N D : ℝ) (hD : 0 ≤ D) (v : ℕ) (hv : Real.sqrt (2 * N) * D ^ 2 < v) :
    bC N D v = 0 := by
  unfold bC
  rw [ArithmeticFunction.mul_apply, Finset.sum_eq_zero]
  · simp
  intro p hp
  rw [Nat.mem_divisorsAntidiagonal] at hp
  by_contra hne
  have hA : Mtr N p.1 ≠ 0 := left_ne_zero_of_mul hne
  have hB : sqD D p.2 ≠ 0 := right_ne_zero_of_mul hne
  have h1 : (p.1 : ℝ) ≤ Real.sqrt (2 * N) := by
    by_contra h
    apply hA
    have : Mtr N p.1 = if (p.1 : ℝ) ≤ Real.sqrt (2 * N) then moebius p.1 else 0 := rfl
    rw [this, if_neg h]
  have h2 : (p.2 : ℝ) ≤ D ^ 2 := by
    by_contra h
    apply hB
    rw [sqD_apply, if_neg (by tauto)]
  have hv' : (v : ℝ) = p.1 * p.2 := by rw [← hp.1]; push_cast; ring
  have : (p.1 : ℝ) * p.2 ≤ Real.sqrt (2 * N) * D ^ 2 :=
    mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  linarith

/-- Global bound `‖β(v)‖ ≤ C_τ S^ε` with `S = √(2N) D²` (divisor bound; explicit `N^ε` loss). -/
lemma bC_norm (N D : ℝ) (hD : 0 ≤ D) (ε Cτ : ℝ) (hε : 0 ≤ ε) (hCτ : 0 ≤ Cτ)
    (hτ : ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ Cτ * (n : ℝ) ^ ε) (v : ℕ) :
    ‖bC N D v‖ ≤ Cτ * (Real.sqrt (2 * N) * D ^ 2) ^ ε := by
  have hS : 0 ≤ Real.sqrt (2 * N) * D ^ 2 := by positivity
  by_cases hv : Real.sqrt (2 * N) * D ^ 2 < v
  · rw [bC_supp N D hD v hv, norm_zero]; positivity
  push Not at hv
  rcases Nat.eq_zero_or_pos v with h0 | hpos
  · subst h0
    have : bC N D 0 = 0 := by simp [bC]
    rw [this, norm_zero]; positivity
  refine (bC_norm_le_card N D v).trans ((hτ v hpos).trans ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hv hε) hCτ

/-- The tail at a single `n ≤ 2N` is at most the number of `d ∈ (D, √(2N)]` with `d² | n`. -/
lemma tail_norm {N D : ℝ} (hD : 0 ≤ D) {n : ℕ} (hn : (n : ℝ) ≤ 2 * N) :
    ‖tailC D n‖ ≤ ∑ d ∈ (Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun d : ℕ => D < d),
      (if d ^ 2 ∣ n then (1 : ℝ) else 0) := by
  unfold tailC
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ t ∈ n.divisors.filter (fun t : ℕ => IsSquare t ∧ ¬ (t : ℝ) ≤ D ^ 2),
      ‖((moebius (n / t : ℕ) : ℤ) : ℂ)‖ ≤ 1 := by
    intro t _
    rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_one,
    Finset.filter_filter]
  have hinj := Finset.card_le_card_of_injOn (fun t : ℕ => Nat.sqrt t)
    (s := n.divisors.filter (fun t : ℕ => IsSquare t ∧ ¬ (t : ℝ) ≤ D ^ 2))
    (t := (Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun d : ℕ => D < d ∧ d ^ 2 ∣ n))
    (by
      intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at ht
      obtain ⟨⟨htn, hn0⟩, ⟨r, hr⟩, hbig⟩ := ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      rw [hr, Nat.sqrt_eq]
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr; subst hr; simp at hbig; nlinarith
      have hrr : (r : ℝ) * r = t := by rw [hr]; push_cast; ring
      have hDr : D < r := by
        by_contra h; push Not at h
        apply hbig
        rw [← hrr]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have htle : (t : ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) htn
      have hr2 : (r : ℝ) ≤ Real.sqrt (2 * N) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (by nlinarith)]
        nlinarith
      refine ⟨⟨Nat.one_le_iff_ne_zero.2 hr0, Nat.le_floor hr2⟩, hDr, ?_⟩
      rw [sq, ← hr]; exact htn)
    (by
      intro t ht t' ht' h
      simp only [Finset.mem_coe, Finset.mem_filter] at ht ht'
      obtain ⟨r, hr⟩ := ht.2.1
      obtain ⟨r', hr'⟩ := ht'.2.1
      simp only at h
      rw [hr, hr', Nat.sqrt_eq, Nat.sqrt_eq] at h
      rw [hr, hr', h])
  exact_mod_cast hinj

/-- The tail over all `q ∼ Q` is controlled by `square_discard`. -/
lemma tail_sum {N D : ℝ} (hN : 1 ≤ N) (hD : 0 ≤ D) (Q ξ : ℝ) (a : ℕ → ℕ) (L U : ℕ → ℝ) :
    ∑ q ∈ Spec.dyadic Q, ‖inn (tailC D) N ξ q (a q) (L q) (U q)‖ ≤
      ∑ q ∈ Spec.dyadic Q, ∑ d ∈ (Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun d : ℕ => D < d),
        (((Icc ⌈N⌉₊ ⌊2 * N⌋₊).filter (fun n : ℕ => d ^ 2 ∣ n ∧ n ≡ a q [MOD q])).card : ℝ) := by
  refine Finset.sum_le_sum fun q _ => ?_
  unfold inn
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊,
      ‖if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then tailC D n * Spec.e (ξ * n) else 0‖
      ≤ ∑ d ∈ (Icc 1 ⌊Real.sqrt (2 * N)⌋₊).filter (fun d : ℕ => D < d),
          (if d ^ 2 ∣ n ∧ n ≡ a q [MOD q] then (1 : ℝ) else 0) := by
    intro n hn
    have hn2 : (n : ℝ) ≤ 2 * N := by
      rw [Finset.mem_Icc, Nat.le_floor_iff (by linarith)] at hn; exact hn.2
    split_ifs with hP
    · rw [norm_mul, LowerBlockAux.norm_e, mul_one]
      refine (tail_norm hD hn2).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : d ^ 2 ∣ n
      · rw [if_pos hd, if_pos ⟨hd, hP.2.2⟩]
      · rw [if_neg hd, if_neg (fun h => hd h.1)]
    · rw [norm_zero]
      exact Finset.sum_nonneg fun d _ => by split_ifs <;> norm_num
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.card_filter]; push_cast; rfl

end IntAsm
end DigitSums.H1
end

/-! ## Part: Liou2 -/
section

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace IntAsm

/-- **Node I-C, upper block for `λ`** (paper l. 2436-2445 with `λ = Σ_{d²|n} μ(n/d²)`):
for `.43 ≤ z < 4/9` and `N^z ≤ Q ≤ 4N^z`, `S_λ ≪ N^{1-c}`. Squares `d ≤ D = N^{d₀}` are folded
into the middle Vaughan variable (support `≤ √(2N) D²`, coefficient `≤ C_ε N^ε`); squares
`d > D` are discarded by `square_discard` at cost `N/D + Q√N`. -/
theorem upper_liou (hPB : RedM.propBothStatement) (z σ : ℝ) (hz1 : 43 / 100 ≤ z)
    (hz2 : z < 4 / 9) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ N0 : ℝ, ∀ N, N0 ≤ N →
    ∀ (ξ Q : ℝ), Spec.heightAtLeast N ξ (N ^ σ) → N ^ z ≤ Q → Q ≤ 4 * N ^ z →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L U : ℕ → ℝ), (∀ q, N ≤ L q ∧ U q ≤ 2 * N) →
      Spec.SfChoice Spec.liouville N Q ξ a L U ≤ K * N ^ (1 - c) := by
  set ν := (1 / 2 - z) / 2 with hνdef
  have hν0 : 0 < ν := by rw [hνdef]; linarith
  have hν1 : ν < 1 / 4 := by rw [hνdef]; linarith
  obtain ⟨c0, hc0, K0, hK0, N0, hasm⟩ :=
    tri_assembly hPB z σ ν hz1 hz2 hσ hσ1 hν0.le (by rw [hνdef]; linarith)
  set ε := c0 / 16 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨Cτ, hCτ, hτ⟩ := P2SubpowerAux.tau_bound ε hε
  set Cτ' := max Cτ 1 with hCτ'
  have hCτ'1 : 1 ≤ Cτ' := le_max_right _ _
  set d0 := min (ν / 4) (c0 / 16) with hd0def
  have hd0 : 0 < d0 := lt_min (by positivity) (by positivity)
  have hd0ν : d0 ≤ ν / 4 := min_le_left _ _
  have hd0c : d0 ≤ c0 / 16 := min_le_right _ _
  obtain ⟨N1, hN1, hlog⟩ := log_le_rpow_eventually (c0 / 16) (by positivity)
  obtain ⟨N2, hN2, hsq⟩ := eventually_rpow (ν / 2) (by positivity) (Real.sqrt 2)
  obtain ⟨N3, hN3, hsq3⟩ := eventually_rpow (1 / 2 - ν) (by linarith) (2 * Real.sqrt 2)
  refine ⟨d0, hd0, 64 * K0 * Cτ' ^ 4 + 19, by positivity,
    max (max N0 N1) (max (max N2 N3) 3), ?_⟩
  intro N hN ξ Q hH hQ1 hQ2 a ha L U hLU
  have hN0' : N0 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1' : N1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2' : N2 ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hN
  have hN3' : N3 ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hN
  have hN3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : 0 < N := by linarith
  have hN1r : 1 ≤ N := by linarith
  set ℓ := Real.log (128 * N) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hℓN : ℓ ≤ N ^ (c0 / 16) := hlog N hN1'
  obtain ⟨hK, hKℓ⟩ := kn_facts hN1r
  set Kn := Nat.log 2 ⌊2 * N⌋₊ + 1 with hKn
  -- the cut-off `D = N^{d₀}`
  set D := N ^ d0 with hDdef
  have hD1 : 1 ≤ D := Real.one_le_rpow hN1r hd0.le
  have hD2 : D ^ 2 ≤ N ^ (ν / 2) := by
    rw [hDdef, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1r (by push_cast; linarith)
  have hsqrt : Real.sqrt (2 * N) = Real.sqrt 2 * N ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
    congr 1
    exact Real.sqrt_eq_rpow N
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hNh : 0 < N ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hNν2 : 0 < N ^ (ν / 2) := Real.rpow_pos_of_pos hNpos _
  have hsqν := hsq N hN2'
  have hS : Real.sqrt (2 * N) * D ^ 2 ≤ N ^ (1 / 2 + ν) := by
    have e : N ^ (1 / 2 + ν) = N ^ (ν / 2) * N ^ (1 / 2 : ℝ) * N ^ (ν / 2) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; ring_nf
    rw [hsqrt, e]
    have h1 : Real.sqrt 2 * N ^ (1 / 2 : ℝ) ≤ N ^ (ν / 2) * N ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hsqν hNh.le
    calc Real.sqrt 2 * N ^ (1 / 2 : ℝ) * D ^ 2
        ≤ N ^ (ν / 2) * N ^ (1 / 2 : ℝ) * N ^ (ν / 2) :=
          mul_le_mul h1 hD2 (by positivity) (by positivity)
      _ = _ := rfl
  have hDN : D ^ 2 * Real.sqrt (2 * N) < N := by
    have h3 := hsq3 N hN3'
    have eN : N = N ^ (1 / 2 - ν) * N ^ ν * N ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; ring_nf; rw [Real.rpow_one]
    have hνν : N ^ (ν / 2) ≤ N ^ ν := Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
    have hNν : 0 < N ^ ν := Real.rpow_pos_of_pos hNpos _
    rw [hsqrt]
    calc D ^ 2 * (Real.sqrt 2 * N ^ (1 / 2 : ℝ)) ≤ N ^ ν * (Real.sqrt 2 * N ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (hD2.trans hνν) (by positivity)
      _ < 2 * Real.sqrt 2 * N ^ ν * N ^ (1 / 2 : ℝ) := by nlinarith
      _ ≤ N ^ (1 / 2 - ν) * N ^ ν * N ^ (1 / 2 : ℝ) := by gcongr
      _ = N := eN.symm
  -- the coefficient bound
  set S := Real.sqrt (2 * N) * D ^ 2 with hSdef
  have hS1 : 1 ≤ S := by
    have : 1 ≤ Real.sqrt (2 * N) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have : 1 ≤ D ^ 2 := one_le_pow₀ hD1
    nlinarith
  set Bl := Cτ' * S ^ ε with hBl
  have hSε : 1 ≤ S ^ ε := Real.one_le_rpow hS1 hε.le
  have hBl1 : 1 ≤ Bl := one_le_mul_of_one_le_of_one_le hCτ'1 hSε
  have hSN : S ≤ N := hS.trans (by
    calc N ^ (1 / 2 + ν) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
      _ = N := Real.rpow_one N)
  have hBl4 : Bl ^ 4 ≤ Cτ' ^ 4 * N ^ (c0 / 4) := by
    have h1 : S ^ ε ≤ N ^ ε := Real.rpow_le_rpow (by linarith) hSN hε.le
    have h2 : (N ^ ε) ^ 4 = N ^ (c0 / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, hεdef]; ring_nf
    calc Bl ^ 4 = Cτ' ^ 4 * (S ^ ε) ^ 4 := by rw [hBl]; ring
      _ ≤ Cτ' ^ 4 * (N ^ ε) ^ 4 := by gcongr
      _ = Cτ' ^ 4 * N ^ (c0 / 4) := by rw [h2]
  have hβ : ∀ v, ‖bC N D v‖ ≤ Bl := fun v =>
    (bC_norm N D (by linarith) ε Cτ hε.le hCτ.le hτ v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hγ1 : ∀ y : ℕ, (y : ℝ) ≤ 16 * N → ‖(fun _ => (1 : ℂ)) y‖ ≤ Bl := fun y _ => by
    simpa using hBl1
  -- splitting `S_λ`
  rw [sf_eq_inn]
  have hq : ∀ q ∈ Spec.dyadic Q, ‖inn Spec.liouville N ξ q (a q) (L q) (U q)‖ ≤
      ‖∑ x ∈ Icc 1 (2 ^ Kn), ∑ w ∈ Icc 1 (2 ^ Kn), ∑ y ∈ Icc 1 (2 ^ Kn),
        (if L q ≤ ((x * w * y : ℕ) : ℝ) ∧ ((x * w * y : ℕ) : ℝ) ≤ U q ∧
            x * w * y ≡ a q [MOD q]
          then mC N x * bC N D w * (fun _ => (1 : ℂ)) y * Spec.e (ξ * (x * w * y : ℕ))
          else 0)‖ + ‖inn (tailC D) N ξ q (a q) (L q) (U q)‖ := by
    intro q _
    rw [inn_congr (liou_tri hN3 hD1 hDN Kn hK), inn_add, inn_smul,
      inn_tri hNpos.le Kn _ ξ q (a q) (hLU q).1 (hLU q).2]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul]; simp
  refine (Finset.sum_le_sum hq).trans ?_
  rw [Finset.sum_add_distrib]
  have hmain := hasm N hN0' ξ Q Bl S Kn hH hQ1 hQ2 hBl1 hS (mC N) (bC N D) (fun _ => 1)
    (fun x => (mC_norm N x).trans hBl1) hβ hγ1 (Or.inl fun _ => rfl)
    (fun x hx => mC_supp N x (lt_of_le_of_lt (le_mul_of_one_le_right (Real.sqrt_nonneg _)
      (one_le_pow₀ hD1)) hx))
    (fun w hw => bC_supp N D (by linarith) w hw) a ha L U hLU
  have hQ1' : 1 ≤ Q := le_trans (Real.one_le_rpow hN1r (by linarith)) hQ1
  have htail := (tail_sum hN1r (by linarith : (0:ℝ) ≤ D) Q ξ a L U).trans
    (square_discard N Q D hN1r hQ1' hD1 a ha)
  -- numerics
  have hNd : 0 < N ^ (1 - d0) := Real.rpow_pos_of_pos hNpos _
  have hmain' : ((Kn : ℝ) + 1) ^ 3 * (K0 * Bl ^ 4 * ℓ * N ^ (1 - c0))
      ≤ 64 * K0 * Cτ' ^ 4 * N ^ (1 - d0) := by
    have hKn3 : ((Kn : ℝ) + 1) ^ 3 ≤ 64 * ℓ ^ 3 := by
      have h0 : (0 : ℝ) ≤ (Kn : ℝ) + 1 := by positivity
      calc ((Kn : ℝ) + 1) ^ 3 ≤ (4 * ℓ) ^ 3 := pow_le_pow_left₀ h0 hKℓ 3
        _ = 64 * ℓ ^ 3 := by ring
    have hℓ4 : ℓ ^ 4 ≤ N ^ (c0 / 4) := by
      calc ℓ ^ 4 ≤ (N ^ (c0 / 16)) ^ 4 := pow_le_pow_left₀ (by linarith) hℓN 4
        _ = N ^ (c0 / 4) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; ring_nf
    have hNc : 0 ≤ N ^ (1 - c0) := Real.rpow_nonneg hNpos.le _
    have e : N ^ (c0 / 4) * N ^ (c0 / 4) * N ^ (1 - c0) = N ^ (1 - c0 / 2) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; ring_nf
    have hexp : N ^ (1 - c0 / 2) ≤ N ^ (1 - d0) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
    have hX : 0 ≤ K0 * Bl ^ 4 * ℓ * N ^ (1 - c0) := by positivity
    have hc4 : 0 ≤ N ^ (c0 / 4) := Real.rpow_nonneg hNpos.le _
    calc ((Kn : ℝ) + 1) ^ 3 * (K0 * Bl ^ 4 * ℓ * N ^ (1 - c0))
        ≤ 64 * ℓ ^ 3 * (K0 * Bl ^ 4 * ℓ * N ^ (1 - c0)) := mul_le_mul_of_nonneg_right hKn3 hX
      _ = 64 * K0 * Bl ^ 4 * ℓ ^ 4 * N ^ (1 - c0) := by ring
      _ ≤ 64 * K0 * (Cτ' ^ 4 * N ^ (c0 / 4)) * N ^ (c0 / 4) * N ^ (1 - c0) := by gcongr
      _ = 64 * K0 * Cτ' ^ 4 * (N ^ (c0 / 4) * N ^ (c0 / 4) * N ^ (1 - c0)) := by ring
      _ = 64 * K0 * Cτ' ^ 4 * N ^ (1 - c0 / 2) := by rw [e]
      _ ≤ 64 * K0 * Cτ' ^ 4 * N ^ (1 - d0) := by gcongr
  have htail' : 4 * N / D + 2 * Q * Real.sqrt (2 * N) + 2 * Real.sqrt (2 * N)
      ≤ 19 * N ^ (1 - d0) := by
    have e1 : N / D = N ^ (1 - d0) := by
      rw [hDdef, Real.rpow_sub hNpos, Real.rpow_one]
    have hs15 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hz : N ^ z * N ^ (1 / 2 : ℝ) ≤ N ^ (1 - d0) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1r (by rw [hνdef] at hd0ν; linarith)
    have hh : N ^ (1 / 2 : ℝ) ≤ N ^ (1 - d0) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
    have hNz : 0 ≤ N ^ z := Real.rpow_nonneg hNpos.le _
    have hA0 : 0 ≤ N ^ (1 - d0) := hNd.le
    have hX0 : 0 ≤ N ^ z * N ^ (1 / 2 : ℝ) := by positivity
    have hQs : Q * Real.sqrt (2 * N) ≤ 6 * N ^ (1 - d0) := by
      rw [hsqrt]
      have h1 : Q * (Real.sqrt 2 * N ^ (1 / 2 : ℝ)) ≤ (4 * N ^ z) * (Real.sqrt 2 * N ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hQ2 (by positivity)
      have h2 : Real.sqrt 2 * (N ^ z * N ^ (1 / 2 : ℝ)) ≤ 3 / 2 * N ^ (1 - d0) :=
        mul_le_mul hs15.le hz hX0 (by norm_num)
      have e : (4 * N ^ z) * (Real.sqrt 2 * N ^ (1 / 2 : ℝ))
          = 4 * (Real.sqrt 2 * (N ^ z * N ^ (1 / 2 : ℝ))) := by ring
      linarith
    have hs : Real.sqrt (2 * N) ≤ 3 / 2 * N ^ (1 - d0) := by
      rw [hsqrt]; exact mul_le_mul hs15.le hh hNh.le (by norm_num)
    have e2 : 4 * N / D = 4 * (N / D) := by ring
    rw [e2, e1]
    have : 2 * Q * Real.sqrt (2 * N) = 2 * (Q * Real.sqrt (2 * N)) := by ring
    linarith
  linarith

end IntAsm
end DigitSums.H1
end

/-! ## Part: LBH -/
section

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace IntAsm

/-- `|{q : Q < q ≤ 2Q}| ≤ 2Q` already for `Q ≥ 1/2`. -/
lemma card_dyadic_half (Q : ℝ) (hQ : 1 / 2 ≤ Q) : ((Spec.dyadic Q).card : ℝ) ≤ 2 * Q := by
  by_cases h1 : 1 ≤ Q
  · exact LowerBlockAux.card_dyadic_le Q h1
  push Not at h1
  unfold Spec.dyadic
  rw [Nat.card_Ioc]
  have h0 : ⌊Q⌋₊ = 0 := Nat.floor_eq_zero.2 h1
  rw [h0, Nat.sub_zero]
  exact Nat.floor_le (by linarith)

open LowerBlockAux in
/-- `lower_block` (LowerBlock.lean l. 361) with `1 ≤ Q'` relaxed to `1/2 ≤ Q'`: verbatim copy of
its proof, whose only use of `1 ≤ Q'` was `|dyadic Q'| ≤ 2Q'`. This covers the moduli `q = 1`
(`Q' ∈ [1/2, 1)`), which the paper's lifting step (l. 2446-2460) treats implicitly. -/
theorem lower_block_half : ∃ C : ℝ, ∀ (f : ℕ → ℂ), (∀ n, ‖f n‖ ≤ 1) →
    ∀ (N Q' L ξ B : ℝ), 2 ≤ N → 1 / 2 ≤ Q' → 10 ^ 8 ≤ L →
    (∀ (a' : ℕ → ℕ), (∀ m, Nat.Coprime (a' m) m) → ∀ (L' U' : ℕ → ℝ), (∀ m, N ≤ L' m ∧ U' m ≤ 2 * N) →
      ∑ m ∈ Finset.Ioc ⌊Q' * L⌋₊ ⌊8 * Q' * L⌋₊,
        ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L' m ≤ n ∧ (n : ℝ) ≤ U' m ∧ n ≡ a' m [MOD m] then f n * Spec.e (ξ * n) else 0‖ ≤ B) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (Lq Uq : ℕ → ℝ), (∀ q, N ≤ Lq q ∧ Uq q ≤ 2 * N) →
      Spec.SfChoice f N Q' ξ a Lq Uq
        ≤ C * Real.log L * (1 + Real.log (8 * Q' * L) / Real.log L) * B + C * (N / L + Q') := by
  obtain ⟨K, hK0, hK⟩ := primes_lower
  refine ⟨K + 4, ?_⟩
  intro f hf N Q' L ξ B hN hQ hL H a ha Lq Uq hLU
  set D := Spec.dyadic Q' with hD
  set P := PL L with hPdef
  set M := Finset.Ioc ⌊Q' * L⌋₊ ⌊8 * Q' * L⌋₊ with hM
  have hL1 : (1:ℝ) < L := by linarith
  have hL0 : (0:ℝ) < L := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos hL1
  have hP : ∀ p ∈ P, 0 < p := fun p hp => (mem_PL hL0.le hp).1.pos
  have H' : ∀ (a' : ℕ → ℕ), (∀ m, Nat.Coprime (a' m) m) → ∀ (L' U' : ℕ → ℝ),
      (∀ m, N ≤ L' m ∧ U' m ≤ 2 * N) →
      ∑ m ∈ M, ‖T f N ξ (L' m) (U' m) (a' m) m‖ ≤ B := fun a' ha' L' U' hLU' =>
    H a' ha' L' U' hLU'
  obtain ⟨V, hV0, hVsum, hV⟩ := choice f N ξ B M P hP Lq Uq hLU H'
  -- B ≥ 0
  have hB0 : 0 ≤ B := by
    have := H' (fun _ => 1) (fun m => Nat.coprime_one_left m) (fun _ => N) (fun _ => 2 * N)
      (fun _ => ⟨le_refl _, le_refl _⟩)
    exact le_trans (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) this
  set R := 1 + Real.log (8 * Q' * L) / Real.log L with hRdef
  have h8 : (1:ℝ) ≤ 8 * Q' * L := by nlinarith
  have hR0 : 0 ≤ R := by
    have : 0 ≤ Real.log (8 * Q' * L) / Real.log L :=
      div_nonneg (Real.log_nonneg h8) hlogL.le
    linarith
  have hmemD : ∀ q ∈ D, Q' < (q : ℝ) ∧ (q : ℝ) ≤ 2 * Q' ∧ 1 ≤ q := by
    intro q hq
    simp only [hD, Spec.dyadic, Finset.mem_Ioc] at hq
    refine ⟨(Nat.floor_lt (by linarith)).1 hq.1, (Nat.le_floor_iff (by linarith)).1 hq.2, ?_⟩
    have := hq.1
    omega
  have hmaps : ∀ q ∈ D, ∀ p ∈ P, p * q ∈ M := by
    intro q hq p hp
    obtain ⟨hq1, hq2, _⟩ := hmemD q hq
    obtain ⟨_, hp1, hp2⟩ := mem_PL hL0.le hp
    simp only [hM, Finset.mem_Ioc]
    constructor
    · apply (Nat.floor_lt (by positivity)).2
      push_cast
      have : Q' * L < (q : ℝ) * p := mul_lt_mul'' hq1 hp1 (by linarith) (by linarith)
      linarith
    · apply Nat.le_floor
      push_cast
      have : (p : ℝ) * q ≤ 4 * L * (2 * Q') :=
        mul_le_mul hp2 hq2 (by positivity) (by linarith)
      linarith
  have hRb : ∀ m ∈ M, ((P.filter (· ∣ m)).card : ℝ) ≤ R := by
    intro m hm
    simp only [hM, Finset.mem_Ioc] at hm
    have hm1 : 1 ≤ m := by omega
    have hmX : (m : ℝ) ≤ 8 * Q' * L := (Nat.le_floor_iff (by linarith)).1 hm.2
    have := rcount L (8 * Q' * L) hL1 m hm1 hmX
    linarith
  have hfib := fiber_sum D P M V hV0 hP hmaps R hRb
  have hVV : ∑ q ∈ D, ∑ p ∈ P, V (p * q) ≤ R * B :=
    hfib.trans (mul_le_mul_of_nonneg_left hVsum hR0)
  -- per (q,p) bound
  set c0 := N / (L * Q') + 2 with hc0
  have hper : ∀ q ∈ D, ∀ p ∈ P,
      ‖T f N ξ (Lq q) (Uq q) (a q) q‖ ≤ 4 * L * V (p * q) + c0 := by
    intro q hq p hp
    obtain ⟨hq1, _, hq1'⟩ := hmemD q hq
    obtain ⟨hpr, hp1, hp2⟩ := mem_PL hL0.le hp
    have := per_pq f hf N ξ (Lq q) (Uq q) hN p q (a q) hpr hq1' (ha q) (V (p * q)) (hV0 _)
      (fun c hc hcop => hV p hp q c hc hcop)
    refine this.trans ?_
    have h1 : (p : ℝ) * V (p * q) ≤ 4 * L * V (p * q) :=
      mul_le_mul_of_nonneg_right hp2 (hV0 _)
    have h2 : N / ((p * q : ℕ) : ℝ) ≤ N / (L * Q') := by
      apply div_le_div_of_nonneg_left (by linarith) (by positivity)
      push_cast
      exact (mul_lt_mul'' hp1 hq1 (by linarith) (by linarith)).le
    simp only [hc0]
    linarith
  set π' := ((P.card : ℕ) : ℝ) with hπ
  have hπ1 : 0 < π' := by
    have h := hK L hL
    change 4 * L ≤ K * Real.log L * π' at h
    have hcard0 : (0:ℝ) ≤ π' := by positivity
    rcases hcard0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h; linarith
    · exact h0
  have hsumq : ∀ q ∈ D, π' * ‖T f N ξ (Lq q) (Uq q) (a q) q‖ ≤
      4 * L * ∑ p ∈ P, V (p * q) + π' * c0 := by
    intro q hq
    have := Finset.sum_le_sum (hper q hq)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum] at this
    linarith
  have hS : Spec.SfChoice f N Q' ξ a Lq Uq = ∑ q ∈ D, ‖T f N ξ (Lq q) (Uq q) (a q) q‖ := rfl
  have htot : π' * Spec.SfChoice f N Q' ξ a Lq Uq ≤
      4 * L * (R * B) + π' * (D.card * c0) := by
    have := Finset.sum_le_sum hsumq
    have e1 : ∑ q ∈ D, π' * ‖T f N ξ (Lq q) (Uq q) (a q) q‖ =
        π' * ∑ q ∈ D, ‖T f N ξ (Lq q) (Uq q) (a q) q‖ := (Finset.mul_sum _ _ _).symm
    have e2 : ∑ q ∈ D, (4 * L * ∑ p ∈ P, V (p * q) + π' * c0) =
        4 * L * ∑ q ∈ D, ∑ p ∈ P, V (p * q) + π' * (D.card * c0) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    rw [e1, e2] at this
    rw [hS]
    have h4 : 4 * L * ∑ q ∈ D, ∑ p ∈ P, V (p * q) ≤ 4 * L * (R * B) :=
      mul_le_mul_of_nonneg_left hVV (by linarith)
    linarith
  have hDc : (D.card : ℝ) * c0 ≤ 2 * N / L + 4 * Q' := by
    have hD2 := card_dyadic_half Q' hQ
    have hc0nn : 0 ≤ c0 := by simp only [hc0]; positivity
    have : (D.card : ℝ) * c0 ≤ 2 * Q' * c0 := mul_le_mul_of_nonneg_right hD2 hc0nn
    have h3 : 2 * Q' * c0 = 2 * N / L + 4 * Q' := by
      simp only [hc0]; field_simp; ring
    linarith
  have hKL : 4 * L ≤ K * Real.log L * π' := hK L hL
  have hRB : 0 ≤ R * B := mul_nonneg hR0 hB0
  -- 4 L R B ≤ K log L π' R B
  have h5 : 4 * L * (R * B) ≤ π' * (K * Real.log L * R * B) := by
    have := mul_le_mul_of_nonneg_right hKL hRB
    nlinarith
  have h6 : π' * Spec.SfChoice f N Q' ξ a Lq Uq ≤
      π' * (K * Real.log L * R * B + (2 * N / L + 4 * Q')) := by
    have := mul_le_mul_of_nonneg_left hDc hπ1.le
    nlinarith
  have h7 := le_of_mul_le_mul_left h6 hπ1
  have hlogRB : 0 ≤ Real.log L * R * B := by positivity
  have hNL : 0 ≤ N / L := by positivity
  have h8' : K * Real.log L * R * B ≤ (K + 4) * Real.log L * R * B := by nlinarith
  have h9 : 2 * N / L + 4 * Q' ≤ (K + 4) * (N / L + Q') := by
    have : 2 * N / L = 2 * (N / L) := by ring
    nlinarith
  linarith


end IntAsm
end DigitSums.H1
end

/-! ## Part: Lift -/
section

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace IntAsm

lemma dyadic_two (x : ℝ) : Spec.dyadic (2 * x) = Ioc ⌊2 * x⌋₊ ⌊4 * x⌋₊ := by
  unfold Spec.dyadic; rw [show 2 * (2 * x) = 4 * x by ring]

lemma dyadic_four (x : ℝ) : Spec.dyadic (4 * x) = Ioc ⌊4 * x⌋₊ ⌊8 * x⌋₊ := by
  unfold Spec.dyadic; rw [show 2 * (4 * x) = 8 * x by ring]

/-- **Node I-D, lifting step** (paper l. 2446-2460): with `L = N^z/Q'`, the lower block lemma
turns the bound `Bup` at the three moduli scales `N^z, 2N^z, 4N^z` into a bound for every
`1/2 ≤ Q' ≤ N^θ`, at the explicit cost `log L (1 + log(8Q'L)/log L) ≤ ℓ(1+ℓ)`,
`ℓ = log(128N)`, plus the trivial terms `N/L + Q'`. -/
lemma lift_step (C : ℝ) (hC : ∀ (f : ℕ → ℂ), (∀ n, ‖f n‖ ≤ 1) →
    ∀ (N Q' L ξ B : ℝ), 2 ≤ N → 1 / 2 ≤ Q' → 10 ^ 8 ≤ L →
    (∀ (a' : ℕ → ℕ), (∀ m, Nat.Coprime (a' m) m) → ∀ (L' U' : ℕ → ℝ),
      (∀ m, N ≤ L' m ∧ U' m ≤ 2 * N) →
      ∑ m ∈ Finset.Ioc ⌊Q' * L⌋₊ ⌊8 * Q' * L⌋₊,
        ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L' m ≤ n ∧ (n : ℝ) ≤ U' m ∧ n ≡ a' m [MOD m] then f n * Spec.e (ξ * n) else 0‖ ≤ B) →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (Lq Uq : ℕ → ℝ),
      (∀ q, N ≤ Lq q ∧ Uq q ≤ 2 * N) →
      Spec.SfChoice f N Q' ξ a Lq Uq
        ≤ C * Real.log L * (1 + Real.log (8 * Q' * L) / Real.log L) * B + C * (N / L + Q'))
    {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1) {N z θ ξ Bup : ℝ} (hN : 2 ≤ N) (hθ : 0 ≤ θ) (hθz : θ ≤ z)
    (hz : z ≤ 1) (hBup : 0 ≤ Bup) (hL8 : 10 ^ 8 ≤ N ^ (z - θ))
    (hup : ∀ (Q : ℝ) (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L U : ℕ → ℝ),
      (∀ q, N ≤ L q ∧ U q ≤ 2 * N) → N ^ z ≤ Q → Q ≤ 4 * N ^ z →
      Spec.SfChoice g N Q ξ a L U ≤ Bup)
    (Q' : ℝ) (hQ' : 1 / 2 ≤ Q') (hQ'θ : Q' ≤ N ^ θ) (a : ℕ → ℕ) (ha : ∀ q, Nat.Coprime (a q) q)
    (Lq Uq : ℕ → ℝ) (hLU : ∀ q, N ≤ Lq q ∧ Uq q ≤ 2 * N) :
    Spec.SfChoice g N Q' ξ a Lq Uq ≤ max C 0 * (Real.log (128 * N) * (1 + Real.log (128 * N)) *
      (3 * Bup) + 2 * N ^ (1 - (z - θ))) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hQ0 : 0 < Q' := by linarith
  set x := N ^ z with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos hN0 _
  set L := x / Q' with hLdef
  have hQL : Q' * L = x := by rw [hLdef]; field_simp
  have hQL8 : 8 * Q' * L = 8 * x := by rw [mul_assoc, hQL]
  have hNθ : 0 < N ^ θ := Real.rpow_pos_of_pos hN0 _
  have hLlow : N ^ (z - θ) ≤ L := by
    rw [hLdef, le_div_iff₀ hQ0, Real.rpow_sub hN0, hx]
    rw [div_mul_eq_mul_div, div_le_iff₀ hNθ]
    exact mul_le_mul_of_nonneg_left hQ'θ (Real.rpow_nonneg hN0.le _)
  have hL : 10 ^ 8 ≤ L := hL8.trans hLlow
  have hL1 : 1 < L := by linarith
  have hxN : x ≤ N := by
    rw [hx]; calc N ^ z ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hz
      _ = N := Real.rpow_one N
  have hLup : L ≤ 2 * N := by
    rw [hLdef, div_le_iff₀ hQ0]; nlinarith
  -- the hypothesis of the lower block lemma
  have H : ∀ (a' : ℕ → ℕ), (∀ m, Nat.Coprime (a' m) m) → ∀ (L' U' : ℕ → ℝ),
      (∀ m, N ≤ L' m ∧ U' m ≤ 2 * N) →
      ∑ m ∈ Finset.Ioc ⌊Q' * L⌋₊ ⌊8 * Q' * L⌋₊,
        ‖∑ n ∈ Finset.Icc ⌈N⌉₊ ⌊2 * N⌋₊,
            if L' m ≤ n ∧ (n : ℝ) ≤ U' m ∧ n ≡ a' m [MOD m] then g n * Spec.e (ξ * n) else 0‖
        ≤ 3 * Bup := by
    intro a' ha' L' U' hLU'
    rw [hQL, hQL8]
    have f1 : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_le_floor (by linarith)
    have f2 : ⌊2 * x⌋₊ ≤ ⌊4 * x⌋₊ := Nat.floor_le_floor (by linarith)
    have f3 : ⌊4 * x⌋₊ ≤ ⌊8 * x⌋₊ := Nat.floor_le_floor (by linarith)
    rw [← Finset.sum_Ioc_consecutive _ (f1.trans f2) f3, ← Finset.sum_Ioc_consecutive _ f1 f2]
    have b1 := hup x a' ha' L' U' hLU' le_rfl (by linarith)
    have b2 := hup (2 * x) a' ha' L' U' hLU' (by linarith) (by linarith)
    have b3 := hup (4 * x) a' ha' L' U' hLU' (by linarith) le_rfl
    unfold Spec.SfChoice at b1 b2 b3
    rw [dyadic_two] at b2
    rw [dyadic_four] at b3
    unfold Spec.dyadic at b1
    linarith
  have hmain := hC g hg N Q' L ξ (3 * Bup) hN hQ' hL H a ha Lq Uq hLU
  -- numerics
  set ℓ := Real.log (128 * N) with hℓ
  have hlogL : 0 < Real.log L := Real.log_pos hL1
  have hlogL1 : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hlogLℓ : Real.log L ≤ ℓ := Real.log_le_log (by linarith) (by linarith)
  have h8 : Real.log (8 * Q' * L) ≤ ℓ := by
    rw [hQL8]; exact Real.log_le_log (by positivity) (by linarith)
  have h80 : 0 ≤ Real.log (8 * Q' * L) := by rw [hQL8]; exact Real.log_nonneg (by nlinarith)
  have hratio : Real.log (8 * Q' * L) / Real.log L ≤ ℓ := by
    rw [div_le_iff₀ hlogL]; nlinarith
  have hratio0 : 0 ≤ Real.log (8 * Q' * L) / Real.log L := div_nonneg h80 hlogL.le
  have hfac : Real.log L * (1 + Real.log (8 * Q' * L) / Real.log L) ≤ ℓ * (1 + ℓ) :=
    mul_le_mul hlogLℓ (by linarith) (by linarith) (by linarith)
  have hNL : N / L ≤ N ^ (1 - (z - θ)) := by
    rw [Real.rpow_sub hN0, Real.rpow_one, div_le_div_iff₀ (by linarith)
      (Real.rpow_pos_of_pos hN0 _)]
    nlinarith
  have hQθ : Q' ≤ N ^ (1 - (z - θ)) :=
    hQ'θ.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
  have hX : 0 ≤ Real.log L * (1 + Real.log (8 * Q' * L) / Real.log L) * (3 * Bup) + (N / L + Q') :=
    by positivity
  calc Spec.SfChoice g N Q' ξ a Lq Uq
      ≤ C * Real.log L * (1 + Real.log (8 * Q' * L) / Real.log L) * (3 * Bup) + C * (N / L + Q') :=
        hmain
    _ = C * (Real.log L * (1 + Real.log (8 * Q' * L) / Real.log L) * (3 * Bup) + (N / L + Q')) := by
        ring
    _ ≤ max C 0 * (Real.log L * (1 + Real.log (8 * Q' * L) / Real.log L) * (3 * Bup)
          + (N / L + Q')) := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
    _ ≤ max C 0 * (ℓ * (1 + ℓ) * (3 * Bup) + 2 * N ^ (1 - (z - θ))) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
        have : Real.log L * (1 + Real.log (8 * Q' * L) / Real.log L) * (3 * Bup)
            ≤ ℓ * (1 + ℓ) * (3 * Bup) := mul_le_mul_of_nonneg_right hfac (by linarith)
        linarith

end IntAsm
end DigitSums.H1
end

/-! ## Part: Final -/
section

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1
namespace IntAsm

/-- Trivial bound `S_f ≤ 2N(2N+1) B` when `‖f(n)‖ ≤ B` on `[1, 2N]` and `1/2 ≤ Q ≤ N`. -/
lemma sf_trivial {f : ℕ → ℂ} {N Q ξ B : ℝ} (hN : 1 ≤ N) (hQ : 1 / 2 ≤ Q) (hQN : Q ≤ N)
    (hB : 0 ≤ B) (hf : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * N → ‖f n‖ ≤ B) (a : ℕ → ℕ)
    (L U : ℕ → ℝ) :
    Spec.SfChoice f N Q ξ a L U ≤ 2 * N * (2 * N + 1) * B := by
  unfold Spec.SfChoice
  have hI : ∀ q ∈ Spec.dyadic Q, ‖∑ n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊,
      (if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then f n * Spec.e (ξ * n) else 0)‖
      ≤ (2 * N + 1) * B := by
    intro q _
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊,
        ‖(if L q ≤ n ∧ (n : ℝ) ≤ U q ∧ n ≡ a q [MOD q] then f n * Spec.e (ξ * n) else 0)‖ ≤ B := by
      intro n hn
      rw [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by linarith)] at hn
      have hn1 : 1 ≤ n := by
        have : (1 : ℝ) ≤ n := by linarith [hn.1]
        exact_mod_cast this
      split_ifs
      · rw [norm_mul, LowerBlockAux.norm_e, mul_one]; exact hf n hn1 hn.2
      · rw [norm_zero]; exact hB
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hB
    rw [Nat.card_Icc]
    have : ⌊2 * N⌋₊ + 1 - ⌈N⌉₊ ≤ ⌊2 * N⌋₊ + 1 := Nat.sub_le _ _
    have h2 : ((⌊2 * N⌋₊ + 1 - ⌈N⌉₊ : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) + 1 := by exact_mod_cast this
    have h3 : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
    linarith
  refine (Finset.sum_le_sum hI).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc := card_dyadic_half Q hQ
  have : 0 ≤ (2 * N + 1) * B := by positivity
  calc ((Spec.dyadic Q).card : ℝ) * ((2 * N + 1) * B) ≤ (2 * Q) * ((2 * N + 1) * B) :=
        mul_le_mul_of_nonneg_right hc this
    _ ≤ (2 * N) * ((2 * N + 1) * B) := mul_le_mul_of_nonneg_right (by linarith) this
    _ = 2 * N * (2 * N + 1) * B := by ring

lemma vm_norm {N : ℝ} (hN : 1 ≤ N) (n : ℕ) (hn : 1 ≤ n) (hn2 : (n : ℝ) ≤ 2 * N) :
    ‖Spec.vonMangoldtC n‖ ≤ Real.log (2 * N) := by
  unfold Spec.vonMangoldtC
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast hn) hn2)

lemma mu_norm (n : ℕ) : ‖Spec.moebiusC n‖ ≤ 1 := by
  unfold Spec.moebiusC
  rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one

lemma liou_norm (n : ℕ) : ‖Spec.liouville n‖ ≤ 1 := by
  unfold Spec.liouville; simp

lemma prime_norm (n : ℕ) : ‖Spec.primeInd n‖ ≤ 1 := by
  unfold Spec.primeInd; split_ifs <;> simp

/-- `Λ/log(2N)` cut off at `2N`: a `1`-bounded function with `S_Λ = log(2N) · S_{Λ/log 2N}`. -/
def vmN (N : ℝ) (n : ℕ) : ℂ :=
  if (n : ℝ) ≤ 2 * N then ((ArithmeticFunction.vonMangoldt n / Real.log (2 * N) : ℝ) : ℂ) else 0

lemma vmN_norm {N : ℝ} (hN : 2 ≤ N) (n : ℕ) : ‖vmN N n‖ ≤ 1 := by
  unfold vmN
  have hl : 0 < Real.log (2 * N) := Real.log_pos (by linarith)
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg
      ArithmeticFunction.vonMangoldt_nonneg hl.le), div_le_one hl]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp; exact hl.le
    · exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hpos) h)
  · simp

lemma sf_vm_eq {N : ℝ} (hN : 2 ≤ N) (Q ξ : ℝ) (a : ℕ → ℕ) (L U : ℕ → ℝ) :
    Spec.SfChoice Spec.vonMangoldtC N Q ξ a L U
      = Real.log (2 * N) * Spec.SfChoice (vmN N) N Q ξ a L U := by
  have hl : 0 < Real.log (2 * N) := Real.log_pos (by linarith)
  rw [sf_eq_inn, sf_eq_inn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h : ∀ n ∈ Icc ⌈N⌉₊ ⌊2 * N⌋₊, Spec.vonMangoldtC n = (Real.log (2 * N) : ℂ) * vmN N n := by
    intro n hn
    rw [Finset.mem_Icc, Nat.le_floor_iff (by linarith)] at hn
    unfold vmN Spec.vonMangoldtC
    rw [if_pos hn.2]
    push_cast
    field_simp [Complex.ofReal_ne_zero.2 hl.ne']
  rw [inn_congr h, inn_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]

/-- **Node I-D/I-E for `Λ, μ, λ`** (paper l. 2436-2475): for `0 < θ < 4/9` and every large `N`,
`S_f(Q, ξ) ≪ N^{1-c}` uniformly in `1/2 ≤ Q ≤ N^θ`. Here `z = (max(θ, .43) + 4/9)/2`; the
upper block runs at `Q ≍ N^z` and `lift_step` brings it down to `Q ≤ N^θ`. -/
theorem interior_large (hPB : RedM.propBothStatement) (θ σ : ℝ) (hθ : 0 < θ) (hθ2 : θ < 4 / 9)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 ≤ K ∧ ∃ N0 : ℝ, 2 ≤ N0 ∧ ∀ N, N0 ≤ N →
    ∀ (ξ Q : ℝ), Spec.heightAtLeast N ξ (N ^ σ) → 1 / 2 ≤ Q → Q ≤ N ^ θ →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L U : ℕ → ℝ), (∀ q, N ≤ L q ∧ U q ≤ 2 * N) →
      Spec.SfChoice Spec.vonMangoldtC N Q ξ a L U ≤ K * N ^ (1 - c) ∧
      Spec.SfChoice Spec.moebiusC N Q ξ a L U ≤ K * N ^ (1 - c) ∧
      Spec.SfChoice Spec.liouville N Q ξ a L U ≤ K * N ^ (1 - c) := by
  set z := (max θ (43 / 100) + 4 / 9) / 2 with hzdef
  have hm1 : θ ≤ max θ (43 / 100) := le_max_left _ _
  have hm2 : 43 / 100 ≤ max θ (43 / 100) := le_max_right _ _
  have hm3 : max θ (43 / 100) < 4 / 9 := max_lt hθ2 (by norm_num)
  have hz1 : 43 / 100 ≤ z := by rw [hzdef]; linarith
  have hz2 : z < 4 / 9 := by rw [hzdef]; linarith
  have hθz : θ < z := by rw [hzdef]; linarith
  obtain ⟨c1, hc1, K1, hK1, N1, h1⟩ := upper_mu_lam hPB z σ hz1 hz2 hσ hσ1
  obtain ⟨c2, hc2, K2, hK2, N2, h2⟩ := upper_liou hPB z σ hz1 hz2 hσ hσ1
  obtain ⟨C, hC⟩ := lower_block_half
  set cu := min c1 c2 with hcu
  have hcu0 : 0 < cu := lt_min hc1 hc2
  set g := z - θ with hgdef
  have hg : 0 < g := by rw [hgdef]; linarith
  set c := min cu g with hcdef
  have hc0 : 0 < c := lt_min hcu0 hg
  obtain ⟨N3, hN3, hL8⟩ := eventually_rpow g hg (10 ^ 8)
  obtain ⟨N4, hN4, hlog⟩ := log_le_rpow_eventually (c / 6) (by positivity)
  set C' := max C 0 with hC'
  set Ku := K1 + K2 with hKu
  refine ⟨c / 2, by positivity, C' * (6 * Ku + 2), by positivity,
    max (max (max N1 N2) (max N3 N4)) 2, le_max_right _ _, ?_⟩
  intro N hN ξ Q hH hQ hQθ a ha L U hLU
  have hN1' : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hN
  have hN2' : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hN
  have hN3' : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hN
  have hN4' : N4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : 0 < N := by linarith
  have hN1r : 1 ≤ N := by linarith
  set Bup := Ku * N ^ (1 - cu) with hBup
  have hBup0 : 0 ≤ Bup := by have := Real.rpow_nonneg hNpos.le (1 - cu); positivity
  have hcmp : ∀ (ci Ki : ℝ), cu ≤ ci → 0 ≤ Ki → Ki ≤ Ku → Ki * N ^ (1 - ci) ≤ Bup := by
    intro ci Ki hci hKi hKiu
    have : N ^ (1 - ci) ≤ N ^ (1 - cu) := Real.rpow_le_rpow_of_exponent_le hN1r (by linarith)
    have hp : 0 ≤ N ^ (1 - ci) := Real.rpow_nonneg hNpos.le _
    calc Ki * N ^ (1 - ci) ≤ Ku * N ^ (1 - ci) := mul_le_mul_of_nonneg_right hKiu hp
      _ ≤ Bup := mul_le_mul_of_nonneg_left this (by positivity)
  have hupMu : ∀ (Q : ℝ) (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L U : ℕ → ℝ),
      (∀ q, N ≤ L q ∧ U q ≤ 2 * N) → N ^ z ≤ Q → Q ≤ 4 * N ^ z →
      Spec.SfChoice Spec.moebiusC N Q ξ a L U ≤ Bup := fun Q a ha L U hLU hq1 hq2 =>
    ((h1 N hN1' ξ Q hH hq1 hq2 a ha L U hLU).1).trans
      (hcmp c1 K1 (min_le_left _ _) hK1 (by linarith))
  have hupVm : ∀ (Q : ℝ) (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L U : ℕ → ℝ),
      (∀ q, N ≤ L q ∧ U q ≤ 2 * N) → N ^ z ≤ Q → Q ≤ 4 * N ^ z →
      Spec.SfChoice (vmN N) N Q ξ a L U ≤ Bup := by
    intro Q a ha L U hLU hq1 hq2
    have hb := ((h1 N hN1' ξ Q hH hq1 hq2 a ha L U hLU).2).trans
      (hcmp c1 K1 (min_le_left _ _) hK1 (by linarith))
    rw [sf_vm_eq hN2] at hb
    have hl : 1 ≤ Real.log (2 * N) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    have h0 : 0 ≤ Spec.SfChoice (vmN N) N Q ξ a L U :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    nlinarith
  have hupLi : ∀ (Q : ℝ) (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) → ∀ (L U : ℕ → ℝ),
      (∀ q, N ≤ L q ∧ U q ≤ 2 * N) → N ^ z ≤ Q → Q ≤ 4 * N ^ z →
      Spec.SfChoice Spec.liouville N Q ξ a L U ≤ Bup := fun Q a ha L U hLU hq1 hq2 =>
    (h2 N hN2' ξ Q hH hq1 hq2 a ha L U hLU).trans
      (hcmp c2 K2 (min_le_right _ _) hK2 (by linarith))
  have hL8' : 10 ^ 8 ≤ N ^ (z - θ) := hL8 N hN3'
  -- the common final estimate
  set ℓ := Real.log (128 * N) with hℓ
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hfin : ℓ * (C' * (ℓ * (1 + ℓ) * (3 * Bup) + 2 * N ^ (1 - (z - θ))))
      ≤ C' * (6 * Ku + 2) * N ^ (1 - c / 2) := by
    have hA1 : N ^ (1 - cu) ≤ N ^ (1 - c) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (by linarith [min_le_left cu g])
    have hA2 : N ^ (1 - (z - θ)) ≤ N ^ (1 - c) :=
      Real.rpow_le_rpow_of_exponent_le hN1r (by linarith [min_le_right cu g])
    have hA0 : 0 ≤ N ^ (1 - c) := Real.rpow_nonneg hNpos.le _
    have hℓ3 : ℓ ^ 3 * N ^ (1 - c) ≤ N ^ (1 - c / 2) := by
      have h3 : ℓ ^ 3 ≤ (N ^ (c / 6)) ^ 3 := pow_le_pow_left₀ (by linarith) (hlog N hN4') 3
      have e : (N ^ (c / 6)) ^ 3 * N ^ (1 - c) = N ^ (1 - c / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]; ring_nf
      calc ℓ ^ 3 * N ^ (1 - c) ≤ (N ^ (c / 6)) ^ 3 * N ^ (1 - c) :=
            mul_le_mul_of_nonneg_right h3 hA0
        _ = _ := e
    have hKu0 : 0 ≤ Ku := by positivity
    have hB' : Bup ≤ Ku * N ^ (1 - c) := mul_le_mul_of_nonneg_left hA1 hKu0
    have hinner : ℓ * (ℓ * (1 + ℓ) * (3 * Bup) + 2 * N ^ (1 - (z - θ)))
        ≤ (6 * Ku + 2) * (ℓ ^ 3 * N ^ (1 - c)) := by
      have e1 : ℓ * (1 + ℓ) ≤ 2 * ℓ ^ 2 := by nlinarith
      have e2 : ℓ * (1 + ℓ) * (3 * Bup) ≤ 2 * ℓ ^ 2 * (3 * (Ku * N ^ (1 - c))) :=
        mul_le_mul e1 (by linarith) (by positivity) (by positivity)
      have e3 : ℓ ≤ ℓ ^ 3 := by nlinarith
      have e4 : ℓ * (2 * N ^ (1 - (z - θ))) ≤ ℓ ^ 3 * (2 * N ^ (1 - c)) :=
        mul_le_mul e3 (by linarith) (by positivity) (by positivity)
      have e5 : ℓ * (ℓ * (1 + ℓ) * (3 * Bup)) ≤ ℓ * (2 * ℓ ^ 2 * (3 * (Ku * N ^ (1 - c)))) :=
        mul_le_mul_of_nonneg_left e2 (by linarith)
      nlinarith
    calc ℓ * (C' * (ℓ * (1 + ℓ) * (3 * Bup) + 2 * N ^ (1 - (z - θ))))
        = C' * (ℓ * (ℓ * (1 + ℓ) * (3 * Bup) + 2 * N ^ (1 - (z - θ)))) := by ring
      _ ≤ C' * ((6 * Ku + 2) * (ℓ ^ 3 * N ^ (1 - c))) :=
          mul_le_mul_of_nonneg_left hinner (le_max_right _ _)
      _ ≤ C' * ((6 * Ku + 2) * N ^ (1 - c / 2)) := by gcongr
      _ = C' * (6 * Ku + 2) * N ^ (1 - c / 2) := by ring
  have hR0 : 0 ≤ C' * (ℓ * (1 + ℓ) * (3 * Bup) + 2 * N ^ (1 - (z - θ))) := by
    have := Real.rpow_nonneg hNpos.le (1 - (z - θ)); positivity
  have hRℓ : C' * (ℓ * (1 + ℓ) * (3 * Bup) + 2 * N ^ (1 - (z - θ)))
      ≤ ℓ * (C' * (ℓ * (1 + ℓ) * (3 * Bup) + 2 * N ^ (1 - (z - θ)))) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [sf_vm_eq hN2]
    have hb := lift_step C hC (vmN_norm hN2) hN2 hθ.le hθz.le (by linarith) hBup0 hL8' hupVm Q hQ
      hQθ a ha L U hLU
    have hl : Real.log (2 * N) ≤ ℓ := Real.log_le_log (by positivity) (by linarith)
    have hl0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have h0 : 0 ≤ Spec.SfChoice (vmN N) N Q ξ a L U := Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc Real.log (2 * N) * Spec.SfChoice (vmN N) N Q ξ a L U
        ≤ ℓ * (C' * (ℓ * (1 + ℓ) * (3 * Bup) + 2 * N ^ (1 - (z - θ)))) :=
          mul_le_mul hl hb h0 (by linarith)
      _ ≤ _ := hfin
  · have hb := lift_step C hC mu_norm hN2 hθ.le hθz.le (by linarith) hBup0 hL8' hupMu Q hQ
      hQθ a ha L U hLU
    exact hb.trans (hRℓ.trans hfin)
  · have hb := lift_step C hC liou_norm hN2 hθ.le hθz.le (by linarith) hBup0 hL8' hupLi Q hQ
      hQθ a ha L U hLU
    exact hb.trans (hRℓ.trans hfin)

/-- **Node I-E: `thm:interior`** (paper l. 2094-2131, proof l. 2436-2475), unconditional for
`0 < θ < 4/9` modulo `prop:both`: `RedM.propBothStatement → SpecFinal.interiorFinalStatement`.
The four functions: `Λ, μ, λ` by `interior_large`; `1_P` by `prime_transfer` from `Λ`;
`2 ≤ N < N₀` by the trivial bound, absorbed into `K`. -/
theorem interior_of (hPB : RedM.propBothStatement) : SpecFinal.interiorFinalStatement := by
  intro θ hθ hθ2 σ hσ hσ2
  obtain ⟨c, hc, K, hK, N0, hN0, hlarge⟩ := interior_large hPB θ σ hθ hθ2 hσ (by linarith)
  set cP := (1 / 2 - θ) / 2 with hcP
  have hcP0 : 0 < cP := by rw [hcP]; linarith
  obtain ⟨N3, hN3, hlog⟩ := log_le_rpow_eventually cP hcP0
  set M := max N0 N3 with hM
  have hM2 : 2 ≤ M := le_trans hN0 (le_max_left _ _)
  set Ktriv := 2 * M * (2 * M + 1) * (1 + Real.log (2 * M)) with hKtriv
  have hKtriv0 : 0 ≤ Ktriv := by
    have : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
    positivity
  refine ⟨min c cP, lt_min hc hcP0, max (4 * K + 18) Ktriv, ?_⟩
  intro N Q ξ hN hQ hQθ hH f hf a ha L U hLU
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hcs : min c cP ≤ cP := min_le_right _ _
  have hcP4 : cP < 1 / 4 := by rw [hcP]; linarith
  have hNc1 : 1 ≤ N ^ (1 - min c cP) := Real.one_le_rpow hN1 (by linarith)
  have hKmax : 0 ≤ max (4 * K + 18) Ktriv := le_trans hKtriv0 (le_max_right _ _)
  by_cases hsmall : N < M
  · -- small `N`: the trivial bound
    have hQN : Q ≤ N := hQθ.trans (by
      calc N ^ θ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        _ = N := Real.rpow_one N)
    have hlN : Real.log (2 * N) ≤ Real.log (2 * M) := Real.log_le_log (by positivity)
      (by linarith)
    have hl0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have hfb : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * N → ‖f n‖ ≤ 1 + Real.log (2 * N) := by
      intro n hn1 hn2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · have := vm_norm hN1 n hn1 hn2; linarith
      · have := mu_norm n; linarith
      · have := liou_norm n; linarith
      · have := prime_norm n; linarith
    have ht := sf_trivial (ξ := ξ) hN1 hQ hQN (by linarith) hfb a L U
    have hmono : 2 * N * (2 * N + 1) * (1 + Real.log (2 * N)) ≤ Ktriv := by
      rw [hKtriv]
      have h1 : 2 * N * (2 * N + 1) ≤ 2 * M * (2 * M + 1) := by nlinarith
      exact mul_le_mul h1 (by linarith) (by linarith) (by positivity)
    calc Spec.SfChoice f N Q ξ a L U ≤ Ktriv := ht.trans hmono
      _ ≤ max (4 * K + 18) Ktriv := le_max_right _ _
      _ ≤ max (4 * K + 18) Ktriv * N ^ (1 - min c cP) := le_mul_of_one_le_right hKmax hNc1
  push Not at hsmall
  have hNN0 : N0 ≤ N := le_trans (le_max_left _ _) hsmall
  have hNN3 : N3 ≤ N := le_trans (le_max_right _ _) hsmall
  have hexp : K * N ^ (1 - c) ≤ max (4 * K + 18) Ktriv * N ^ (1 - min c cP) := by
    have : N ^ (1 - c) ≤ N ^ (1 - min c cP) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_left c cP])
    have hp : 0 ≤ N ^ (1 - c) := Real.rpow_nonneg hNpos.le _
    calc K * N ^ (1 - c) ≤ (4 * K + 18) * N ^ (1 - c) := by nlinarith
      _ ≤ max (4 * K + 18) Ktriv * N ^ (1 - min c cP) :=
          mul_le_mul (le_max_left _ _) this hp hKmax
  have hL := hlarge N hNN0 ξ Q hH hQ hQθ a ha L U hLU
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact hL.1.trans hexp
  · exact hL.2.1.trans hexp
  · exact hL.2.2.trans hexp
  · -- `1_P` from `Λ`
    have hPT := prime_transfer N Q ξ (K * N ^ (1 - c)) hN hQ
      (fun a' ha' L' U' hLU' => (hlarge N hNN0 ξ Q hH hQ hQθ a' ha' L' U' hLU').1) a ha L U hLU
    have hlN : 1 / 2 < Real.log N := by
      have := Real.log_two_gt_d9
      have : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
      linarith
    have hl2 : 1 / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hB0 : 0 ≤ K * N ^ (1 - c) := by have := Real.rpow_nonneg hNpos.le (1 - c); positivity
    have t1 : 2 * (K * N ^ (1 - c)) / Real.log N ≤ 4 * (K * N ^ (1 - c)) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    set ℓ := Real.log (128 * N) with hℓ
    have hℓ1 : 1 ≤ ℓ := by
      rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
      have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    have hl2N : Real.log (2 * N) ≤ ℓ := Real.log_le_log (by positivity) (by linarith)
    have hl2N0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
    have t2 : Real.log (2 * N) / Real.log 2 + 1 ≤ 3 * ℓ := by
      rw [div_add_one (by linarith), div_le_iff₀ (by linarith)]; nlinarith
    have hNθ1 : 1 ≤ N ^ θ := Real.one_le_rpow hN1 hθ.le
    have t3 : 2 * Q + 1 ≤ 3 * N ^ θ := by linarith
    have hsq : Real.sqrt (2 * N) ≤ 2 * N ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), ← Real.sqrt_eq_rpow]
      have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    have hℓP : ℓ ≤ N ^ cP := hlog N hNN3
    have hNh : 0 ≤ N ^ (1 / 2 : ℝ) := Real.rpow_nonneg hNpos.le _
    have hNθ0 : 0 ≤ N ^ θ := by linarith
    have t4 : (2 * Q + 1) * Real.sqrt (2 * N) * (Real.log (2 * N) / Real.log 2 + 1)
        ≤ 18 * N ^ (1 - cP) := by
      have e : N ^ θ * N ^ (1 / 2 : ℝ) * N ^ cP = N ^ (1 - cP) := by
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, hcP]; ring_nf
      have hsq0 : 0 ≤ Real.sqrt (2 * N) := Real.sqrt_nonneg _
      calc (2 * Q + 1) * Real.sqrt (2 * N) * (Real.log (2 * N) / Real.log 2 + 1)
          ≤ (3 * N ^ θ) * (2 * N ^ (1 / 2 : ℝ)) * (3 * ℓ) := by
            apply mul_le_mul (mul_le_mul t3 hsq hsq0 (by positivity)) t2 (by positivity)
              (by positivity)
        _ ≤ (3 * N ^ θ) * (2 * N ^ (1 / 2 : ℝ)) * (3 * N ^ cP) := by gcongr
        _ = 18 * (N ^ θ * N ^ (1 / 2 : ℝ) * N ^ cP) := by ring
        _ = 18 * N ^ (1 - cP) := by rw [e]
    have hexpP : N ^ (1 - cP) ≤ N ^ (1 - min c cP) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hexpc : N ^ (1 - c) ≤ N ^ (1 - min c cP) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_left c cP])
    have hfinal : 4 * (K * N ^ (1 - c)) + 18 * N ^ (1 - cP)
        ≤ (4 * K + 18) * N ^ (1 - min c cP) := by nlinarith
    calc Spec.SfChoice Spec.primeInd N Q ξ a L U
        ≤ 2 * (K * N ^ (1 - c)) / Real.log N
          + (2 * Q + 1) * Real.sqrt (2 * N) * (Real.log (2 * N) / Real.log 2 + 1) := hPT
      _ ≤ 4 * (K * N ^ (1 - c)) + 18 * N ^ (1 - cP) := by linarith
      _ ≤ (4 * K + 18) * N ^ (1 - min c cP) := hfinal
      _ ≤ max (4 * K + 18) Ktriv * N ^ (1 - min c cP) := by
          have := Real.rpow_nonneg hNpos.le (1 - min c cP)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) this

end IntAsm
end DigitSums.H1
end

#print axioms DigitSums.H1.IntAsm.box_bound
#print axioms DigitSums.H1.IntAsm.tri_assembly
#print axioms DigitSums.H1.IntAsm.upper_mu_lam
#print axioms DigitSums.H1.IntAsm.upper_liou
#print axioms DigitSums.H1.IntAsm.lower_block_half
#print axioms DigitSums.H1.IntAsm.lift_step
#print axioms DigitSums.H1.IntAsm.interior_large
#print axioms DigitSums.H1.IntAsm.interior_of
