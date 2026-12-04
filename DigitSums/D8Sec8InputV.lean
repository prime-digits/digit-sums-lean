import DigitSums.D8RowB2m
import DigitSums.D8RowB2f
import DigitSums.D8RowB2o
import DigitSums.UstarBlock
import DigitSums.D8DivMoments
import DigitSums.ParityCarries

/-!
# Explicit-threshold Input V (`LV = 2 ^ 16`) for Paper D8 Section 8

`D8RowB2n.inputV_of_lemma17m` proves `D8RowB2b.InputV` by witnessing `LV = 2 ^ 16`,
but hides `2 ^ 16` behind an existential `∃ LV`. This module exports the identical
estimate with the explicit threshold `LV = 2 ^ 16` visible in the theorem statement,
discharging `Lemma17m` via `D8RowB2o.lemma17m`.
-/

namespace DigitSums.D8Sec8InputV

open Finset BigOperators ArithmeticFunction ClassicalIneq
open DigitSums.D8Analytic
open DigitSums.D8Coverage
open DigitSums.D8RowB2
open DigitSums.D8RowB2b
open DigitSums.D8RowB2e
open DigitSums.D8RowB2i
open DigitSums.D8RowB2m
open DigitSums.D8DivMoments

/-- Explicit-threshold version of `D8RowB2b.InputV` at threshold `LV`. -/
def InputVAt (LV : ℕ) : Prop :=
  ∀ L ≥ LV, ∀ n : ℕ, InRange n L → ∀ k : ℤ, ∀ τ ρ σ1 σ2 M : ℕ,
    0 < τ → 0 < ρ → 0 < σ1 → 0 < σ2 → 0 < M →
    c2L3 L ≤ σ1 → 2 * τ + 2 ≤ ρ → σ1 + 2 * ρ ≤ σ2 → σ2 + ρ + 40 * ρ ≤ L →
    M ≤ fT n L σ1 (σ1 + ρ) → M ≤ fT n L σ2 (σ2 + ρ) →
    ∀ Fmax : ℝ,
      (∀ ν1 : ℕ, 1 ≤ ν1 → ((L : ℤ) - τ - 4) / 2 - 2 * ρ ≤ ν1 → ν1 + 2 * ρ ≤ σ2 → ∀ c : ℤ,
        wien (σ2 + 2 * ρ + 2) (Fw n ν1 (σ2 + 2 * ρ + 2) c) ≤
          (2 : ℝ) ^ ((max 0 ((cL2 L : ℤ) - 2 * ρ - ν1) : ℤ) / (2 : ℝ)) * Fmax) →
      ‖D8RowB2b.Sk n L k‖ ≤ n * (L : ℝ) ^ 8 *
        (Real.exp (-(c1 * M)) + (2 : ℝ) ^ (-(c2 * ρ)) + (2 : ℝ) ^ (-(c2 * τ)) +
          (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) +
          (Fmax ^ 2 * (4 * L) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + 7 * ρ + 6)) ^ (1 / 4 : ℝ))

private theorem vonMangoldt_le_L {L m : ℕ} (hm : m ≤ 2 ^ L) :
    (Λ m : ℝ) ≤ (L : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  have h1 : (Λ m : ℝ) ≤ Real.log (m : ℝ) := ArithmeticFunction.vonMangoldt_le_log
  have h2 : Real.log (m : ℝ) ≤ Real.log ((2 ^ L : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hm)
  have h3 : Real.log ((2 ^ L : ℕ) : ℝ) = (L : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hL0 : (0 : ℝ) ≤ L := by positivity
  nlinarith

private theorem sum_Icc_vonMangoldt_le (L x : ℕ) (hx : x ≤ 2 ^ L) :
    ∑ m ∈ Icc 1 x, (Λ m : ℝ) ≤ (x : ℝ) * (L : ℝ) := by
  calc ∑ m ∈ Icc 1 x, (Λ m : ℝ)
      ≤ ∑ _m ∈ Icc 1 x, (L : ℝ) := sum_le_sum fun m hm => vonMangoldt_le_L ((mem_Icc.1 hm).2.trans hx)
    _ = (x : ℝ) * (L : ℝ) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp

private theorem sum_tau_sq_Ioc_le {L μ : ℕ} (hL : 200 ≤ L) (hμ1 : 1 ≤ μ) (hμL : μ ≤ L) :
    ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), ((tauk 2 a : ℝ)) ^ 2 ≤
      ((2 ^ (μ - 1) : ℕ) : ℝ) * (L : ℝ) ^ 3 := by
  set A := 2 ^ (μ - 1)
  have h2A : 2 * A = 2 ^ μ := by
    simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
  have h1 : ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 2 ≤
      ∑ a ∈ Ioc 0 (2 * A), ((tauk 2 a : ℝ)) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le A)) (fun _ _ _ => sq_nonneg _)
  have hX1 : (1 : ℝ) ≤ ((2 * A : ℕ) : ℝ) := by
    have : 1 ≤ 2 * A := by rw [h2A]; exact Nat.one_le_two_pow
    exact_mod_cast this
  have h2 := D8DivMoments.sum_tau_sq_le (X := ((2 * A : ℕ) : ℝ)) hX1
  rw [Nat.floor_natCast] at h2
  have hlog : Real.log ((2 * A : ℕ) : ℝ) + 3 ≤ (L : ℝ) := by
    have hle : Real.log ((2 * A : ℕ) : ℝ) ≤ (L : ℝ) * Real.log 2 := by
      rw [h2A, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hμL) (Real.log_nonneg (by norm_num))
    have hlog2 : Real.log 2 ≤ 0.7 := by have := Real.log_two_lt_d9; linarith
    have hL200 : (200 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    nlinarith
  have hcube : (Real.log ((2 * A : ℕ) : ℝ) + 3) ^ 3 ≤ (L : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by have := Real.log_nonneg hX1; linarith) hlog 3
  have hA0 : (0 : ℝ) ≤ (A : ℝ) := by positivity
  calc ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 2
      ≤ (1 / 6) * ((2 * A : ℕ) : ℝ) * (Real.log ((2 * A : ℕ) : ℝ) + 3) ^ 3 := h1.trans h2
    _ ≤ (A : ℝ) * (L : ℝ) ^ 3 := by
        have hA2 : (1 / 6 : ℝ) * ((2 * A : ℕ) : ℝ) ≤ (A : ℝ) := by
          have hA2R : ((2 * A : ℕ) : ℝ) = 2 * (A : ℝ) := by push_cast; ring
          rw [hA2R]; linarith
        exact mul_le_mul hA2 hcube (by positivity) (by positivity)

private theorem sum_tau_pow_four_Ioc_le {L μ : ℕ} (hL : 200 ≤ L) (hμ1 : 1 ≤ μ) (hμL : μ ≤ L) :
    ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), ((tauk 2 a : ℝ)) ^ 4 ≤
      ((2 ^ (μ - 1) : ℕ) : ℝ) * (L : ℝ) ^ 15 := by
  set A := 2 ^ (μ - 1)
  have h2A : 2 * A = 2 ^ μ := by
    simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
  have h1 : ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 4 ≤
      ∑ a ∈ Ioc 0 (2 * A), ((tauk 2 a : ℝ)) ^ 4 :=
    sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le A)) (fun _ _ _ => by positivity)
  have hX1 : (1 : ℝ) ≤ ((2 * A : ℕ) : ℝ) := by
    have : 1 ≤ 2 * A := by rw [h2A]; exact Nat.one_le_two_pow
    exact_mod_cast this
  have h2 := D8DivMoments.sum_tau_pow_four_le (X := ((2 * A : ℕ) : ℝ)) hX1
  rw [Nat.floor_natCast] at h2
  have hlog : Real.log ((2 * A : ℕ) : ℝ) + 15 ≤ (L : ℝ) := by
    have hle : Real.log ((2 * A : ℕ) : ℝ) ≤ (L : ℝ) * Real.log 2 := by
      rw [h2A, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hμL) (Real.log_nonneg (by norm_num))
    have hlog2 : Real.log 2 ≤ 0.7 := by have := Real.log_two_lt_d9; linarith
    have hL200 : (200 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    nlinarith
  have hpow15 : (Real.log ((2 * A : ℕ) : ℝ) + 15) ^ 15 ≤ (L : ℝ) ^ 15 :=
    pow_le_pow_left₀ (by have := Real.log_nonneg hX1; linarith) hlog 15
  have hfac : (1 / ((15 : ℕ).factorial : ℝ)) * ((2 * A : ℕ) : ℝ) ≤ (A : ℝ) := by
    have h15 : (2 : ℝ) ≤ ((15 : ℕ).factorial : ℝ) := by norm_num [Nat.factorial]
    push_cast
    have hA0 : (0 : ℝ) ≤ (A : ℝ) := by positivity
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  calc ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 4
      ≤ (1 / ((15 : ℕ).factorial : ℝ)) * ((2 * A : ℕ) : ℝ) * (Real.log ((2 * A : ℕ) : ℝ) + 15) ^ 15 := h1.trans h2
    _ ≤ (A : ℝ) * (L : ℝ) ^ 15 :=
        mul_le_mul hfac hpow15 (by positivity) (by positivity)

private theorem sum_vonMangoldt_sq_Ioc_le {L μ : ℕ} (hμ18 : 18 ≤ μ) (hμL : μ ≤ L) :
    ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (Λ a : ℝ) ^ 2 ≤
      2 * ((2 ^ (μ - 1) : ℕ) : ℝ) * (L : ℝ) := by
  set A := 2 ^ (μ - 1)
  have h2A : 2 * A = 2 ^ μ := by
    simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
  have hsub : Ioc A (2 * A) ⊆ Icc 1 (2 ^ μ) := by
    intro a ha; simp only [mem_Ioc, mem_Icc] at ha ⊢
    have hA1 : 1 ≤ A := Nat.one_le_two_pow
    omega
  calc ∑ a ∈ Ioc A (2 * A), (Λ a : ℝ) ^ 2
      ≤ ∑ a ∈ Icc 1 (2 ^ μ), (Λ a : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ ≤ (2 : ℝ) ^ μ * (μ : ℝ) := DigitSums.sum_vonMangoldt_sq_le hμ18
    _ ≤ (2 : ℝ) ^ μ * (L : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hμL) (by positivity)
    _ = 2 * (A : ℝ) * (L : ℝ) := by
        have : (2 : ℝ) ^ μ = 2 * (A : ℝ) := by simp only [A]; push_cast; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
        rw [this]

/-- Dyadic partition of `Ioc (2^k1) (2^k2)` into `k ∈ Icc (k1 + 1) k2` of `Ioc (2^(k-1)) (2^k)`. -/
private theorem sum_Ioc_dyadic {α : Type*} [AddCommMonoid α] (k1 k2 : ℕ) (hk : k1 ≤ k2) (g : ℕ → α) :
    ∑ m ∈ Ioc (2 ^ k1) (2 ^ k2), g m =
      ∑ k ∈ Icc (k1 + 1) k2, ∑ m ∈ Ioc (2 ^ (k - 1)) (2 * 2 ^ (k - 1)), g m := by
  induction k2, hk using Nat.le_induction with
  | base =>
    simp [Ioc_eq_empty (lt_irrefl _)]
  | succ m hm ih =>
    have hsplit : Ioc (2 ^ k1) (2 ^ (m + 1)) = Ioc (2 ^ k1) (2 ^ m) ∪ Ioc (2 ^ m) (2 ^ (m + 1)) := by
      ext x; simp only [mem_Ioc, mem_union]
      have h1 : 2 ^ k1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hdisj : Disjoint (Ioc (2 ^ k1) (2 ^ m)) (Ioc (2 ^ m) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Ioc] at hx1 hx2; omega
    have hIcc : Icc (k1 + 1) (m + 1) = insert (m + 1) (Icc (k1 + 1) m) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : m + 1 ∉ Icc (k1 + 1) m := by simp [mem_Icc]
    rw [hsplit, sum_union hdisj, ih, hIcc, sum_insert hnotmem, add_comm]
    congr 1
    rw [Nat.add_sub_cancel]
    have h2m : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [← pow_succ']
    rw [h2m]

/-- Abel partial summation bound for `∑_{b=1}^{T} (log b) * g b`: bounded by
`2 * (log T) * ‖∑_{b=1}^{t_max} g b‖` for an attained maximizer `t_max ∈ Icc 1 T`. -/
private theorem abel_log_sum_le (T : ℕ) (hT : 1 ≤ T) (g : ℕ → ℂ) :
    ∃ t_max ∈ Icc 1 T,
      ‖∑ b ∈ Icc 1 T, (Real.log (b : ℝ) : ℂ) * g b‖ ≤
        2 * Real.log (T : ℝ) * ‖∑ b ∈ Icc 1 t_max, g b‖ := by
  have hne : (Icc 1 T).Nonempty := ⟨1, mem_Icc.2 ⟨le_rfl, hT⟩⟩
  obtain ⟨t_max, ht_mem, ht_max⟩ := Finset.exists_max_image (Icc 1 T) (fun t => ‖∑ b ∈ Icc 1 t, g b‖) hne
  refine ⟨t_max, ht_mem, ?_⟩
  set M := ‖∑ b ∈ Icc 1 t_max, g b‖
  have hM0 : 0 ≤ M := norm_nonneg _
  -- Partial summation identity by induction on `T ≥ 1`
  have habel : ∀ N : ℕ, 1 ≤ N →
      ∑ b ∈ Icc 1 N, (Real.log (b : ℝ) : ℂ) * g b =
        (Real.log (N : ℝ) : ℂ) * (∑ b ∈ Icc 1 N, g b) -
        ∑ t ∈ Ico 1 N, ((Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) : ℝ) : ℂ) * (∑ b ∈ Icc 1 t, g b) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext b; simp only [mem_Icc, mem_insert]; omega
      have hnot : k + 1 ∉ Icc 1 k := by simp [mem_Icc]
      have hIco : Ico 1 (k + 1) = insert k (Ico 1 k) := by
        ext t; simp only [mem_Ico, mem_insert]; omega
      have hnot2 : k ∉ Ico 1 k := by simp [mem_Ico]
      rw [hIcc, sum_insert hnot, ih, sum_insert hnot, hIco, sum_insert hnot2]
      push_cast; ring
  rw [habel T hT]
  have h1 : ‖(Real.log (T : ℝ) : ℂ) * ∑ b ∈ Icc 1 T, g b‖ ≤ Real.log (T : ℝ) * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hT))]
    exact mul_le_mul_of_nonneg_left (ht_max T (mem_Icc.2 ⟨hT, le_rfl⟩)) (Real.log_nonneg (by exact_mod_cast hT))
  have h2 : ‖∑ t ∈ Ico 1 T, ((Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) : ℝ) : ℂ) * (∑ b ∈ Icc 1 t, g b)‖ ≤
      Real.log (T : ℝ) * M := by
    calc _ ≤ ∑ t ∈ Ico 1 T, ‖((Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) : ℝ) : ℂ) * (∑ b ∈ Icc 1 t, g b)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ t ∈ Ico 1 T, (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) * M := by
          apply sum_le_sum; intro t ht
          have ht1 : 1 ≤ t ∧ t < T := mem_Ico.1 ht
          have hdiff0 : 0 ≤ Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) := by
            have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
            have htle : (t : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ t
            linarith [Real.log_le_log htpos htle]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff0]
          exact mul_le_mul_of_nonneg_left (ht_max t (mem_Icc.2 ⟨ht1.1, ht1.2.le⟩)) hdiff0
      _ = (∑ t ∈ Ico 1 T, (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ))) * M := (sum_mul _ _ _).symm
      _ = Real.log (T : ℝ) * M := by
          have htel : ∀ N : ℕ, 1 ≤ N → ∑ t ∈ Ico 1 N, (Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ)) = Real.log (N : ℝ) := by
            intro N hN
            induction N, hN using Nat.le_induction with
            | base => simp
            | succ k hk ih =>
              have hIco : Ico 1 (k + 1) = insert k (Ico 1 k) := by
                ext t; simp only [mem_Ico, mem_insert]; omega
              have hnot : k ∉ Ico 1 k := by simp only [mem_Ico]; omega
              rw [hIco, sum_insert hnot, ih]; ring
          rw [htel T hT]
  calc ‖(Real.log (T : ℝ) : ℂ) * ∑ b ∈ Icc 1 T, g b - _‖
      ≤ ‖(Real.log (T : ℝ) : ℂ) * ∑ b ∈ Icc 1 T, g b‖ +
        ‖∑ t ∈ Ico 1 T, ((Real.log ((t + 1 : ℕ) : ℝ) - Real.log (t : ℝ) : ℝ) : ℂ) * (∑ b ∈ Icc 1 t, g b)‖ :=
        norm_sub_le _ _
    _ ≤ Real.log (T : ℝ) * M + Real.log (T : ℝ) * M := add_le_add h1 h2
    _ = 2 * Real.log (T : ℝ) * M := by ring

/-! ## Part 2: Vaughan identity split on `Icc 1 x` -/

/-- Vaughan's identity (`UstarBlock.vaughan_identity'`) applied to `∑_{m=1}^x Λ(m) f(m)` with
cutoff `U ≤ x`. Splits into:
* `S_small`: `m ≤ U`
* `S_I1`: `∑_{a=1}^U μ(a) ∑_{b=1}^{x/a} (log b) f(ab)`
* `- S_I2`: `- ∑_{a=1}^U c_{GF}(a) ∑_{b=1}^{x/a} f(ab)`
* `- S_II1`: `- ∑_{U < a ≤ U^2} c_{GF}(a) ∑_{b=1}^{x/a} f(ab)`
* `S_II2`: `∑_{U < a ≤ x} a'(a) ∑_{U < b ≤ x/a} Λ(b) f(ab)`
where `c_{GF}(a) = ∑_{d ∣ a, d ≤ U, a/d ≤ U} μ(d) Λ(a/d)` and `a'(a) = ∑_{d ∣ a, d > U} μ(d)`. -/
private theorem vaughan_split_Icc (x U : ℕ) (hU1 : 1 ≤ U) (hUx : U ≤ x) (f : ℕ → ℂ) :
    let F : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then Λ n else 0, by simp⟩
    let G : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then (moebius n : ℝ) else 0, by simp⟩
    let cGF : ℕ → ℝ := fun a => (G * F) a
    let apr : ℕ → ℝ := fun a => (((moebius : ArithmeticFunction ℝ) - G) * (zeta : ArithmeticFunction ℝ)) a
    ∑ m ∈ Icc 1 x, (Λ m : ℂ) * f m =
      (∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m) +
      (∑ a ∈ Icc 1 U, ((moebius a : ℝ) : ℂ) * ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b)) -
      (∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)) -
      (∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)) +
      (∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b)) := by
  intro F G cGF apr
  have hvid := UstarBlock.vaughan_identity' F G
  have hpt : ∀ m ∈ Icc 1 x, (Λ m : ℂ) * f m =
      ((F m : ℝ) : ℂ) * f m +
      (((G * ArithmeticFunction.log) m : ℝ) : ℂ) * f m -
      ((((G * F) * (zeta : ArithmeticFunction ℝ)) m : ℝ) : ℂ) * f m +
      (((((moebius : ArithmeticFunction ℝ) - G) * ((Λ - F) * (zeta : ArithmeticFunction ℝ))) m : ℝ) : ℂ) * f m := by
    intro m _
    have hm : Λ m = F m + (G * ArithmeticFunction.log) m - ((G * F) * (zeta : ArithmeticFunction ℝ)) m +
        (((moebius : ArithmeticFunction ℝ) - G) * ((Λ - F) * (zeta : ArithmeticFunction ℝ))) m := by
      exact congrArg (fun (h : ArithmeticFunction ℝ) => h m) hvid
    rw [hm]; push_cast; ring
  rw [sum_congr rfl hpt, sum_add_distrib, sum_sub_distrib, sum_add_distrib]
  -- Helper for Dirichlet convolution sum over `m ∈ Icc 1 x`
  have hconv : ∀ (h1 h2 : ArithmeticFunction ℝ),
      ∑ m ∈ Icc 1 x, (((h1 * h2) m : ℝ) : ℂ) * f m =
        ∑ a ∈ Icc 1 x, (h1 a : ℂ) * ∑ b ∈ Icc 1 (x / a), (h2 b : ℂ) * f (a * b) := by
    intro h1 h2
    have h1' : ∑ m ∈ Icc 1 x, (((h1 * h2) m : ℝ) : ℂ) * f m =
        ∑ m ∈ Icc 1 x, ∑ p ∈ Nat.divisorsAntidiagonal m, (h1 p.1 : ℂ) * (h2 p.2 : ℂ) * f m := by
      apply sum_congr rfl; intro m _
      rw [ArithmeticFunction.mul_apply]; push_cast; rw [sum_mul]
    rw [h1']
    have hsig1 : ∑ m ∈ Icc 1 x, ∑ p ∈ Nat.divisorsAntidiagonal m, (h1 p.1 : ℂ) * (h2 p.2 : ℂ) * f m =
        ∑ q ∈ (Icc 1 x).sigma Nat.divisorsAntidiagonal, (h1 q.2.1 : ℂ) * (h2 q.2.2 : ℂ) * f q.1 :=
      (Finset.sum_sigma (Icc 1 x) Nat.divisorsAntidiagonal (fun q => (h1 q.2.1 : ℂ) * (h2 q.2.2 : ℂ) * f q.1)).symm
    rw [hsig1]
    have h2' : ∑ a ∈ Icc 1 x, (h1 a : ℂ) * ∑ b ∈ Icc 1 (x / a), (h2 b : ℂ) * f (a * b) =
        ∑ p ∈ (Icc 1 x).sigma (fun a => Icc 1 (x / a)), (h1 p.1 : ℂ) * (h2 p.2 : ℂ) * f (p.1 * p.2) := by
      rw [sum_sigma]
      apply sum_congr rfl; intro a _
      rw [mul_sum]; apply sum_congr rfl; intro b _; ring
    rw [h2']
    refine Finset.sum_bij (fun q _ => ⟨q.2.1, q.2.2⟩) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hq ⊢
      have hmul : q.2.1 * q.2.2 = q.1 := hq.2.1
      have hne : q.1 ≠ 0 := by omega
      have h1pos : 1 ≤ q.2.1 := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at hmul; exact hne hmul.symm)
      have h2pos : 1 ≤ q.2.2 := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hmul; exact hne hmul.symm)
      have h1le : q.2.1 ≤ x := by nlinarith
      have h2le : q.2.2 ≤ x / q.2.1 := (Nat.le_div_iff_mul_le h1pos).2 (by nlinarith)
      exact ⟨⟨h1pos, h1le⟩, ⟨h2pos, h2le⟩⟩
    · intro q1 hq1 q2 hq2 heq
      simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hq1 hq2
      have hf : q1.2.1 = q2.2.1 := congrArg Sigma.fst heq
      have hs : q1.2.2 = q2.2.2 := by simpa using congrArg Sigma.snd heq
      have hm : q1.1 = q2.1 := by rw [← hq1.2.1, ← hq2.2.1, hf, hs]
      cases q1; cases q2; simp only at hm hf hs
      subst hm; congr 1; exact Prod.ext hf hs
    · intro p hp
      simp only [mem_sigma, mem_Icc] at hp
      have hmul_le : p.1 * p.2 ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.1.1).1 hp.2.2
      have hmul_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos hp.1.1 hp.2.1
      refine ⟨⟨p.1 * p.2, (p.1, p.2)⟩, ?_, rfl⟩
      exact mem_sigma.2 ⟨mem_Icc.2 ⟨hmul_pos, hmul_le⟩, Nat.mem_divisorsAntidiagonal.2 ⟨rfl, Nat.ne_of_gt hmul_pos⟩⟩
    · intro q hq
      simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hq
      rw [hq.2.1]
  -- Term 1: `F`
  have hT1 : ∑ m ∈ Icc 1 x, ((F m : ℝ) : ℂ) * f m = ∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m := by
    rw [← sum_subset (Icc_subset_Icc_right hUx)]
    · apply sum_congr rfl; intro m hm; simp only [F, ArithmeticFunction.coe_mk, (mem_Icc.1 hm).2, ↓reduceIte]
    · intro m hm hnot; simp only [mem_Icc] at hm hnot
      have hgt : ¬ m ≤ U := by omega
      simp [F, hgt]
  -- Term 2: `G * log`
  have hT2 : ∑ m ∈ Icc 1 x, (((G * ArithmeticFunction.log) m : ℝ) : ℂ) * f m =
      ∑ a ∈ Icc 1 U, ((moebius a : ℝ) : ℂ) * ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b) := by
    rw [hconv G ArithmeticFunction.log, ← sum_subset (Icc_subset_Icc_right hUx)]
    · apply sum_congr rfl; intro a ha
      simp only [G, ArithmeticFunction.coe_mk, (mem_Icc.1 ha).2, ↓reduceIte]
      simp [ArithmeticFunction.log_apply]
    · intro a ha hnot; simp only [mem_Icc] at ha hnot
      have hgt : ¬ a ≤ U := by omega
      simp [G, hgt]
  -- Term 3: `(G * F) * ζ` split at `U` and `U^2`
  have hcGF_zero : ∀ a, U ^ 2 < a → cGF a = 0 := by
    intro a ha
    dsimp only [cGF]; rw [ArithmeticFunction.mul_apply]
    apply sum_eq_zero; intro p hp
    rw [Nat.mem_divisorsAntidiagonal] at hp
    by_cases h1 : p.1 ≤ U
    · by_cases h2 : p.2 ≤ U
      · exfalso; have : p.1 * p.2 ≤ U * U := Nat.mul_le_mul h1 h2; rw [hp.1] at this; nlinarith
      · simp [F, h2]
    · simp [G, h1]
  have hT3 : ∑ m ∈ Icc 1 x, ((((G * F) * (zeta : ArithmeticFunction ℝ)) m : ℝ) : ℂ) * f m =
      (∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)) +
      (∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)) := by
    rw [hconv (G * F) (zeta : ArithmeticFunction ℝ)]
    have hzeta : ∀ a, ∑ b ∈ Icc 1 (x / a), (((zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) * f (a * b) =
        ∑ b ∈ Icc 1 (x / a), f (a * b) := by
      intro a; apply sum_congr rfl; intro b hb
      have hb0 : b ≠ 0 := by have := (mem_Icc.1 hb).1; omega
      rw [UstarBlock.zeta_apply_pos hb0]; simp
    simp_rw [hzeta]
    have hsplit : Icc 1 x = Icc 1 U ∪ Ioc U x := by
      ext a; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    have hdisj : Disjoint (Icc 1 U) (Ioc U x) := by
      rw [Finset.disjoint_left]; intro a h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
    rw [hsplit, sum_union hdisj]; congr 1
    -- Restrict `Ioc U x` to `Ioc U (U^2)` (for `a > U^2`, `cGF a = 0`; for `a > x`, `x / a = 0` so inner sum is 0)
    have hmin : ∑ a ∈ Ioc U x, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) =
        ∑ a ∈ Ioc U (min x (U ^ 2)), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) := by
      rw [← sum_subset (Ioc_subset_Ioc_right (min_le_left x (U ^ 2)))]
      intro a ha hnot; simp only [mem_Ioc] at ha hnot
      have hgt : U ^ 2 < a := by omega
      rw [hcGF_zero a hgt]; simp
    have hmin2 : ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) =
        ∑ a ∈ Ioc U (min x (U ^ 2)), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) := by
      rw [← sum_subset (Ioc_subset_Ioc_right (min_le_right x (U ^ 2)))]
      intro a ha hnot; simp only [mem_Ioc] at ha hnot
      have hgt : x < a := by omega
      have hdiv0 : x / a = 0 := Nat.div_eq_of_lt hgt
      rw [hdiv0]; simp
    rw [hmin, hmin2]
  -- Term 4: `((moebius - G) * ((Λ - F) * ζ)) = (((moebius - G) * ζ) * (Λ - F))` by associativity & commutativity!
  have hT4 : ∑ m ∈ Icc 1 x, (((((moebius : ArithmeticFunction ℝ) - G) * ((Λ - F) * (zeta : ArithmeticFunction ℝ))) m : ℝ) : ℂ) * f m =
      ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) := by
    have hassoc : ((moebius : ArithmeticFunction ℝ) - G) * ((Λ - F) * (zeta : ArithmeticFunction ℝ)) =
        (((moebius : ArithmeticFunction ℝ) - G) * (zeta : ArithmeticFunction ℝ)) * (Λ - F) := by ring
    rw [hassoc, hconv]
    have hapr0 : ∀ a, a ≤ U → apr a = 0 := by
      intro a ha; dsimp only [apr]; rw [ArithmeticFunction.mul_apply]
      apply sum_eq_zero; intro p hp
      rw [Nat.mem_divisorsAntidiagonal] at hp
      have hp1 : p.1 ≤ U := by
        have hpos : 1 ≤ p.2 := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hp; exact hp.2 hp.1.symm)
        nlinarith
      have hsub0 : ((moebius : ArithmeticFunction ℝ) - G) p.1 = 0 := by
        change (moebius p.1 : ℝ) - G p.1 = 0
        simp [G, hp1]
      rw [hsub0, zero_mul]
    have hsub1 : Ioc U x ⊆ Icc 1 x := by
      intro a ha; simp only [mem_Ioc, mem_Icc] at ha ⊢; omega
    rw [← sum_subset hsub1]
    · apply sum_congr rfl; intro a ha
      have ha1 : U < a ∧ a ≤ x := mem_Ioc.1 ha
      congr 1
      have hflt : (Ioc U x).filter (fun b => a * b ≤ x) = Ioc U (x / a) := by
        ext b; simp only [mem_filter, mem_Ioc]
        constructor
        · rintro ⟨⟨hb1, _⟩, hmul⟩; exact ⟨hb1, (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hmul)⟩
        · rintro ⟨hb1, hb2⟩
          have hmul : a * b ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).1 hb2
          have hble : b ≤ x := by nlinarith
          exact ⟨⟨hb1, hble⟩, hmul⟩
      rw [hflt]
      have hsub2 : Ioc U (x / a) ⊆ Icc 1 (x / a) := by
        intro b hb; simp only [mem_Ioc, mem_Icc] at hb ⊢; omega
      rw [← sum_subset hsub2]
      · apply sum_congr rfl; intro b hb
        have hbgt : ¬ b ≤ U := by have := (mem_Ioc.1 hb).1; omega
        have hsub : (Λ - F) b = Λ b := by change Λ b - F b = Λ b; simp [F, hbgt]
        rw [hsub]
      · intro b hb hnot; simp only [mem_Icc, mem_Ioc] at hb hnot
        have hble : b ≤ U := by omega
        have hsub : (Λ - F) b = 0 := by change Λ b - F b = 0; simp [F, hble]
        rw [hsub]; simp
    · intro a ha hnot; simp only [mem_Icc, mem_Ioc] at ha hnot
      have hale : a ≤ U := by omega
      change (apr a : ℂ) * _ = 0; rw [hapr0 a hale]; simp
  rw [hT1, hT2, hT3, hT4]; ring

/-! ## Part 3: Coefficient bounds for `μ`, `cGF`, and `apr` -/

private theorem abs_moebius_le_one (n : ℕ) : |(moebius n : ℝ)| ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp

private theorem abs_cGF_le_L (L U a : ℕ) (ha : a ≤ 2 ^ L) :
    let F : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then Λ n else 0, by simp⟩
    let G : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then (moebius n : ℝ) else 0, by simp⟩
    |(G * F) a| ≤ (L : ℝ) := by
  intro F G
  by_cases ha0 : a = 0
  · subst ha0; simp
  rw [ArithmeticFunction.mul_apply]
  have h1 : |∑ p ∈ Nat.divisorsAntidiagonal a, G p.1 * F p.2| ≤
      ∑ p ∈ Nat.divisorsAntidiagonal a, |G p.1 * F p.2| := abs_sum_le_sum_abs _ _
  have h2 : ∑ p ∈ Nat.divisorsAntidiagonal a, |G p.1 * F p.2| ≤
      ∑ p ∈ Nat.divisorsAntidiagonal a, (Λ p.2 : ℝ) := by
    apply sum_le_sum; intro p _
    rw [abs_mul]
    have hG : |G p.1| ≤ 1 := by
      simp only [G, ArithmeticFunction.coe_mk]
      split_ifs
      · exact abs_moebius_le_one p.1
      · norm_num
    have hF : |F p.2| ≤ Λ p.2 := by
      simp only [F, ArithmeticFunction.coe_mk]
      split_ifs
      · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      · simp [ArithmeticFunction.vonMangoldt_nonneg]
    calc |G p.1| * |F p.2| ≤ 1 * |F p.2| := mul_le_mul_of_nonneg_right hG (abs_nonneg _)
      _ = |F p.2| := one_mul _
      _ ≤ Λ p.2 := hF
  have h3 : ∑ p ∈ Nat.divisorsAntidiagonal a, (Λ p.2 : ℝ) = Real.log (a : ℝ) := by
    rw [← ArithmeticFunction.vonMangoldt_sum]
    refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
    · intro p hp; rw [Nat.mem_divisorsAntidiagonal] at hp
      exact Nat.mem_divisors.2 ⟨⟨p.1, by linarith [hp.1]⟩, hp.2⟩
    · intro p1 hp1 p2 hp2 heq
      rw [Nat.mem_divisorsAntidiagonal] at hp1 hp2
      have hpos : 0 < p1.2 := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hp1; exact hp1.2 hp1.1.symm)
      have h1' : p1.1 = p2.1 := Nat.eq_of_mul_eq_mul_right hpos (by rw [hp1.1, heq, hp2.1])
      exact Prod.ext h1' heq
    · intro d hd
      obtain ⟨⟨k, hk⟩, hne⟩ := Nat.mem_divisors.1 hd
      refine ⟨(k, d), Nat.mem_divisorsAntidiagonal.2 ⟨by linarith, hne⟩, rfl⟩
    · intro _ _; rfl
  have h4 : Real.log (a : ℝ) ≤ (L : ℝ) := by
    have hle : Real.log (a : ℝ) ≤ Real.log ((2 ^ L : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast ha)
    have hpow : Real.log ((2 ^ L : ℕ) : ℝ) = (L : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have hL0 : (0 : ℝ) ≤ L := by positivity
    nlinarith
  exact h1.trans (h2.trans (h3.le.trans h4))

private theorem abs_apr_le_tauk2 (U a : ℕ) :
    let G : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then (moebius n : ℝ) else 0, by simp⟩
    |((((moebius : ArithmeticFunction ℝ) - G) * (zeta : ArithmeticFunction ℝ)) a)| ≤ (tauk 2 a : ℝ) := by
  intro G
  by_cases ha0 : a = 0
  · subst ha0; simp
  rw [ArithmeticFunction.mul_apply]
  have h1 : |∑ p ∈ Nat.divisorsAntidiagonal a, ((moebius : ArithmeticFunction ℝ) - G) p.1 * (zeta : ArithmeticFunction ℝ) p.2| ≤
      ∑ p ∈ Nat.divisorsAntidiagonal a, |((moebius : ArithmeticFunction ℝ) - G) p.1 * (zeta : ArithmeticFunction ℝ) p.2| :=
    abs_sum_le_sum_abs _ _
  have h2 : ∑ p ∈ Nat.divisorsAntidiagonal a, |((moebius : ArithmeticFunction ℝ) - G) p.1 * (zeta : ArithmeticFunction ℝ) p.2| ≤
      ∑ _p ∈ Nat.divisorsAntidiagonal a, (1 : ℝ) := by
    apply sum_le_sum; intro p hp
    rw [Nat.mem_divisorsAntidiagonal] at hp
    have hp2 : p.2 ≠ 0 := fun h => by rw [h, mul_zero] at hp; exact hp.2 hp.1.symm
    rw [UstarBlock.zeta_apply_pos hp2, mul_one]
    change |(moebius p.1 : ℝ) - G p.1| ≤ 1
    simp only [G, ArithmeticFunction.coe_mk]
    split_ifs
    · simp
    · rw [sub_zero]; exact abs_moebius_le_one p.1
  have h3 : (∑ _p ∈ Nat.divisorsAntidiagonal a, (1 : ℝ)) = (tauk 2 a : ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Nat.divisorsAntidiagonal a).card = tauk 2 a := by
      have htau : tauk 2 a = a.divisors.card := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, D8DivMoments.tauk_succ_apply]
        have h1' : ∀ d ∈ a.divisors, tauk 1 d = 1 := by
          intro d hd
          have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
          unfold tauk; simp [pow_one, ArithmeticFunction.zeta_apply, hd0]
        rw [sum_congr rfl h1', sum_const, smul_eq_mul, mul_one]
      rw [htau]
      exact Finset.card_bij (fun p _ => p.1)
        (fun p hp => Nat.mem_divisors.2 ⟨⟨p.2, (Nat.mem_divisorsAntidiagonal.1 hp).1.symm⟩, (Nat.mem_divisorsAntidiagonal.1 hp).2⟩)
        (fun p1 hp1 p2 hp2 heq => by
          rw [Nat.mem_divisorsAntidiagonal] at hp1 hp2
          have hpos : 0 < p1.1 := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at hp1; exact hp1.2 hp1.1.symm)
          exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hpos (by rw [hp1.1, heq, hp2.1])))
        (fun d hd => by
          obtain ⟨⟨k, hk⟩, hne⟩ := Nat.mem_divisors.1 hd
          exact ⟨(d, k), Nat.mem_divisorsAntidiagonal.2 ⟨hk.symm, hne⟩, rfl⟩)
    exact_mod_cast hcard
  exact h1.trans (h2.trans h3.le)

/-! ## Part 4: Unified dyadic box bound for Type II sums -/

/-- Swapping `a` and `b` in a filtered dyadic bilinear sum. -/
private theorem bilinear_swap (A B x : ℕ) (α β f : ℕ → ℂ) :
    ∑ a ∈ Ioc A (2 * A), α a * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), β b * f (a * b) =
      ∑ b ∈ Ioc B (2 * B), β b * ∑ a ∈ (Ioc A (2 * A)).filter (fun a => b * a ≤ x), α a * f (b * a) := by
  have h1 : ∀ a ∈ Ioc A (2 * A),
      α a * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), β b * f (a * b) =
        ∑ b ∈ Ioc B (2 * B), if a * b ≤ x then α a * β b * f (a * b) else 0 := by
    intro a _; rw [mul_sum, sum_filter]
    apply sum_congr rfl; intro b _; split_ifs <;> ring
  have h2 : ∀ b ∈ Ioc B (2 * B),
      β b * ∑ a ∈ (Ioc A (2 * A)).filter (fun a => b * a ≤ x), α a * f (b * a) =
        ∑ a ∈ Ioc A (2 * A), if a * b ≤ x then α a * β b * f (a * b) else 0 := by
    intro b _; rw [mul_sum, sum_filter]
    apply sum_congr rfl; intro a _; rw [mul_comm b a]; split_ifs <;> ring
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_comm]

set_option maxHeartbeats 600000 in
/-- Single surviving dyadic box bound using `D8RowB2m.lemma_typeII` when `μ ≤ ν` and
`B2 ≤ 2 * B * L ^ 3`, `A2 ≤ 2 * A * L ^ 3`, `A4 ≤ A * L ^ 15`, `B2 ^ 2 * A4 ≤ 4 * B ^ 2 * A * L ^ 17`. -/
private theorem typeII_box_ordered (h17m : Lemma17m) (L n τ ρ σ2 M μ ν x : ℕ) (ϑ Fmax : ℝ)
    (α β : ℕ → ℂ)
    (hL : 200 ≤ L) (hn : InRange n L) (hρ : 24 ≤ ρ) (hτ : 4 ≤ τ) (h2τ : 2 * τ + 2 ≤ ρ)
    (hμν : μ ≤ ν) (hνσ : ν ≤ σ2) (hμ38 : 38 * ρ ≤ μ)
    (hμν_lo : L - τ - 2 ≤ μ + ν) (hμν_hi : μ + ν ≤ L + 1)
    (hE' : σ2 + ρ + 40 * ρ ≤ L) (hM : M ≤ fT n L σ2 (σ2 + ρ))
    (hFmax0 : 0 ≤ Fmax)
    (hFmax : ∀ ν1 : ℕ, 1 ≤ ν1 → ((L : ℤ) - τ - 4) / 2 - 2 * ρ ≤ ν1 → ν1 + 2 * ρ ≤ σ2 → ∀ c : ℤ,
      wien (σ2 + 2 * ρ + 2) (Fw n ν1 (σ2 + 2 * ρ + 2) c) ≤
        (2 : ℝ) ^ ((max 0 ((cL2 L : ℤ) - 2 * ρ - ν1) : ℤ) / (2 : ℝ)) * Fmax)
    (hBA2 : (∑ b ∈ Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1)), ‖β b‖ ^ 2) *
            (∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), ‖α a‖ ^ 2) ≤
            4 * ((2 ^ (ν - 1) : ℕ) : ℝ) * ((2 ^ (μ - 1) : ℕ) : ℝ) * (L : ℝ) ^ 4)
    (hBA4 : (∑ b ∈ Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1)), ‖β b‖ ^ 2) ^ 2 *
            (∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), ‖α a‖ ^ 4) ≤
            4 * ((2 ^ (ν - 1) : ℕ) : ℝ) ^ 2 * ((2 ^ (μ - 1) : ℕ) : ℝ) * (L : ℝ) ^ 17) :
    let A := 2 ^ (μ - 1)
    let B := 2 ^ (ν - 1)
    let Off0 : ℝ := Fmax ^ 2 * (4 * (L : ℝ)) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + 7 * ρ + 6)
    ‖∑ a ∈ Ioc A (2 * A), α a *
        ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x),
          β b * ((-1 : ℂ) ^ Cb n L (a * b) * eC (ϑ * ((a * b : ℕ) : ℝ)))‖ ≤
      30 * (n : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ) *
        (Real.exp (-((2 : ℝ) ^ (-29 : ℤ) * (M : ℝ))) +
          (2 : ℝ) ^ (-(ρ : ℝ) / 8) + Off0 ^ (1 / 4 : ℝ)) := by
  intro A B Off0
  have hFν : ∀ c : ℤ, wien (σ2 + 2 * ρ + 2) (Fw n (ν - 2 * ρ) (σ2 + 2 * ρ + 2) c) ≤
      (2 : ℝ) ^ ((max 0 ((cL2 L : ℤ) - 2 * ρ - (ν - 2 * ρ : ℕ)) : ℤ) / (2 : ℝ)) * Fmax := by
    apply hFmax (ν - 2 * ρ) (by omega) _ (by omega)
    have h2ν : (L : ℤ) - (τ : ℤ) - 4 ≤ 2 * (ν : ℤ) := by omega
    omega
  have hII := lemma_typeII h17m L n τ ρ σ2 M μ ν x ϑ Fmax α β
    hL hρ hτ h2τ hμν hνσ hμ38 hμν_lo hμν_hi hE' hM hFmax0 hFν
  set j : ℕ := L - (μ + ν)
  set B2 := ∑ b ∈ Ioc B (2 * B), ‖β b‖ ^ 2
  set A2 := ∑ a ∈ Ioc A (2 * A), ‖α a‖ ^ 2
  set A4 := ∑ a ∈ Ioc A (2 * A), ‖α a‖ ^ 4
  have hB2nn : 0 ≤ B2 := sum_nonneg fun _ _ => sq_nonneg _
  have hA2nn : 0 ≤ A2 := sum_nonneg fun _ _ => sq_nonneg _
  have hA4nn : 0 ≤ A4 := sum_nonneg fun _ _ => by positivity
  -- Bound `A * B ≤ n * 2^(-j)`
  have hAB_le : (A : ℝ) * (B : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) := by
    have hn_ge : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hAB_eq : (A : ℝ) * (B : ℝ) = (2 : ℝ) ^ ((μ + ν - 2 : ℕ) : ℝ) := by
      simp only [A, B]; push_cast; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      congr 1; rw [Nat.cast_sub (by omega)]; push_cast
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hexp : ((μ + ν - 2 : ℕ) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) + -(j : ℝ) := by
      have h1 : μ + ν - 2 + j ≤ L - 1 := by omega
      have h1R : ((μ + ν - 2 : ℕ) : ℝ) + (j : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    calc (A : ℝ) * (B : ℝ)
        = (2 : ℝ) ^ ((μ + ν - 2 : ℕ) : ℝ) := hAB_eq
      _ ≤ (2 : ℝ) ^ (((L - 1 : ℕ) : ℝ) + -(j : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (2 : ℝ) ^ (L - 1) * (2 : ℝ) ^ (-(j : ℝ)) := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
      _ ≤ (n : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) := mul_le_mul_of_nonneg_right hn_ge (by positivity)
  have hAB_le_n : (A : ℝ) * (B : ℝ) ≤ (n : ℝ) := by
    refine hAB_le.trans (mul_le_of_le_one_right (by positivity) ?_)
    calc (2 : ℝ) ^ (-(j : ℝ)) ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
      _ = 1 := by norm_num
  have hAB_j : (A : ℝ) * (B : ℝ) * (2 : ℝ) ^ (3 * (j : ℝ) / 8) ≤ (n : ℝ) := by
    calc (A : ℝ) * (B : ℝ) * (2 : ℝ) ^ (3 * (j : ℝ) / 8)
        ≤ (n : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (3 * (j : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right hAB_le (by positivity)
      _ = (n : ℝ) * (2 : ℝ) ^ (-(j : ℝ) + 3 * (j : ℝ) / 8) := by rw [mul_assoc, ← Real.rpow_add (by norm_num)]
      _ ≤ (n : ℝ) * (2 : ℝ) ^ (0 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])) (by positivity)
      _ = (n : ℝ) := by norm_num
  -- Bound the two factors in `lemma_typeII`
  have hF1 : ((A : ℝ) * (B : ℝ) * B2 * A2) ^ (1 / 2 : ℝ) ≤ 2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 2 := by
    have hmul : (A : ℝ) * (B : ℝ) * B2 * A2 ≤ (2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 2) ^ 2 := by
      have hBA2' : B2 * A2 ≤ 4 * (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 := by
        simpa [A, B, B2, A2] using hBA2
      have h1 : (A : ℝ) * (B : ℝ) * (B2 * A2) ≤ (A : ℝ) * (B : ℝ) * (4 * (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left hBA2' (by positivity)
      linarith
    calc ((A : ℝ) * (B : ℝ) * B2 * A2) ^ (1 / 2 : ℝ)
        ≤ ((2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 2) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hmul (by norm_num)
      _ = 2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hF2 : ((A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4) ^ (1 / 4 : ℝ) ≤ 2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ (17 / 4 : ℝ) := by
    have hmul : (A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4 ≤ (2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ (17 / 4 : ℝ)) ^ 4 := by
      have hL17 : ((L : ℝ) ^ (17 / 4 : ℝ)) ^ 4 = (L : ℝ) ^ 17 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hBA4' : B2 ^ 2 * A4 ≤ 4 * (B : ℝ) ^ 2 * (A : ℝ) * (L : ℝ) ^ 17 := by
        simpa [A, B, B2, A4] using hBA4
      have h1 : (A : ℝ) ^ 3 * (B : ℝ) ^ 2 * (B2 ^ 2 * A4) ≤
          (A : ℝ) ^ 3 * (B : ℝ) ^ 2 * (4 * (B : ℝ) ^ 2 * (A : ℝ) * (L : ℝ) ^ 17) :=
        mul_le_mul_of_nonneg_left hBA4' (by positivity)
      have h2 : (2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ (17 / 4 : ℝ)) ^ 4 =
          16 * (A : ℝ) ^ 4 * (B : ℝ) ^ 4 * (L : ℝ) ^ 17 := by
        rw [mul_pow, mul_pow, mul_pow, hL17]; ring
      have hnn : 0 ≤ (A : ℝ) ^ 4 * (B : ℝ) ^ 4 * (L : ℝ) ^ 17 := by positivity
      linarith
    calc ((A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4) ^ (1 / 4 : ℝ)
        ≤ ((2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ (17 / 4 : ℝ)) ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hmul (by norm_num)
      _ = 2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ (17 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hL2_le : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ (37 / 8 : ℝ) := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hL17_le : (L : ℝ) ^ (17 / 4 : ℝ) ≤ (L : ℝ) ^ (37 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hL17_38 : (L : ℝ) ^ (17 / 4 : ℝ) * (L : ℝ) ^ (3 / 8 : ℝ) = (L : ℝ) ^ (37 / 8 : ℝ) := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hρ_le : (2 : ℝ) ^ (-(ρ : ℝ) / 2) ≤ (2 : ℝ) ^ (-(ρ : ℝ) / 8) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) ρ])
  -- Assemble the final bound
  refine hII.trans ?_
  have ht1 : 2 * ((A : ℝ) * (B : ℝ) * B2 * A2) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) ≤
      4 * (n : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 8) := by
    calc _ ≤ 2 * (2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 2) * (2 : ℝ) ^ (-(ρ : ℝ) / 8) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hF1 (by norm_num)) hρ_le (by positivity) (by positivity)
      _ = 4 * ((A : ℝ) * (B : ℝ)) * (L : ℝ) ^ 2 * (2 : ℝ) ^ (-(ρ : ℝ) / 8) := by ring
      _ ≤ 4 * (n : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hAB_le_n (by norm_num)) hL2_le (by positivity) (by positivity))
            (by positivity)
  have ht2 : 12 * ((A : ℝ) ^ 3 * (B : ℝ) ^ 2 * B2 ^ 2 * A4) ^ (1 / 4 : ℝ) *
        (Real.exp (-((2 : ℝ) ^ (-29 : ℤ) * (M : ℝ))) +
          (L : ℝ) ^ (3 / 8 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 8) +
          (2 : ℝ) ^ (3 * (j : ℝ) / 8) * Off0 ^ (1 / 4 : ℝ)) ≤
      24 * (n : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ) *
        (Real.exp (-((2 : ℝ) ^ (-29 : ℤ) * (M : ℝ))) +
          (2 : ℝ) ^ (-(ρ : ℝ) / 8) + Off0 ^ (1 / 4 : ℝ)) := by
    calc _ ≤ 12 * (2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ (17 / 4 : ℝ)) *
            (Real.exp (-((2 : ℝ) ^ (-29 : ℤ) * (M : ℝ))) +
              (L : ℝ) ^ (3 / 8 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 8) +
              (2 : ℝ) ^ (3 * (j : ℝ) / 8) * Off0 ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF2 (by norm_num)) (by positivity)
      _ = 24 * ((A : ℝ) * (B : ℝ)) * (L : ℝ) ^ (17 / 4 : ℝ) * Real.exp (-((2 : ℝ) ^ (-29 : ℤ) * (M : ℝ))) +
          24 * ((A : ℝ) * (B : ℝ)) * ((L : ℝ) ^ (17 / 4 : ℝ) * (L : ℝ) ^ (3 / 8 : ℝ)) * (2 : ℝ) ^ (-(ρ : ℝ) / 8) +
          24 * ((A : ℝ) * (B : ℝ) * (2 : ℝ) ^ (3 * (j : ℝ) / 8)) * (L : ℝ) ^ (17 / 4 : ℝ) * Off0 ^ (1 / 4 : ℝ) := by ring
      _ ≤ 24 * (n : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ) * Real.exp (-((2 : ℝ) ^ (-29 : ℤ) * (M : ℝ))) +
          24 * (n : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 8) +
          24 * (n : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ) * Off0 ^ (1 / 4 : ℝ) := by
          rw [hL17_38]
          apply add_le_add (add_le_add _ _) _
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hAB_le_n (by norm_num)) hL17_le (by positivity) (by positivity))
              (by positivity)
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB_le_n (by norm_num)) (by positivity))
              (by positivity)
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hAB_j (by norm_num)) hL17_le (by positivity) (by positivity))
              (by positivity)
      _ = _ := by ring
  have hE10 : 0 ≤ (n : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ) * Real.exp (-((2 : ℝ) ^ (-29 : ℤ) * (M : ℝ))) := by positivity
  have hE20 : 0 ≤ (n : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 8) := by positivity
  have hE30 : 0 ≤ (n : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ) * Off0 ^ (1 / 4 : ℝ) := by positivity
  linarith

/-! ## Part 5: Main theorems (`inputV_of_lemma17m` and `thmBsup_of_lemma17m`) -/

set_option maxHeartbeats 2000000 in
/-- **Proposition `pviv-prop:inputV` (Input V)** proved from `D8RowB2e.Lemma17m` via Vaughan's
identity (`vaughan_split_Icc`), `D8RowB2i.lemma_typeI`, and `D8RowB2m.lemma_typeII`. -/
theorem inputV_at_2pow16 (h17m : Lemma17m) : InputVAt (2 ^ 16) := by
  intro L hL n hn k τ ρ σ1 σ2 M hτ0 hρ0 hσ10 hσ20 hM0 hσ1 h2τ hσ12 hE' hW1 hW2 Fmax hFmax
  have hL200 : 200 ≤ L := by omega
  have hn_pos : 1 ≤ n := by
    have : 2 ^ (L - 1) ≤ n := hn.1
    exact le_trans Nat.one_le_two_pow this
  have hn_ge2 : 2 ≤ n := by
    have : 2 ^ (L - 1) ≤ n := hn.1
    have h2 : 2 ^ 1 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set x := n - 1
  have hx_lt : x < 2 ^ L := by have := hn.2; omega
  have hx_le : x ≤ 2 ^ L := hx_lt.le
  set ϑ : ℝ := (k : ℝ) / (2 : ℝ) ^ L
  set f : ℕ → ℂ := fun m => (-1 : ℂ) ^ Cb n L m * eC (ϑ * (m : ℝ))
  have hf1 : ∀ m, ‖f m‖ ≤ 1 := fun m => by
    simp only [f, norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_eC, mul_one, le_refl]
  -- Rewrite `D8RowB2b.Sk n L k = ∑ m ∈ Icc 1 x, (Λ m : ℂ) * f m`
  have hSk_eq : D8RowB2b.Sk n L k = ∑ m ∈ Icc 1 x, (Λ m : ℂ) * f m := by
    unfold D8RowB2b.Sk
    have hset : Ico 1 n = Icc 1 x := by ext m; simp only [mem_Ico, mem_Icc]; omega
    rw [hset]
    apply sum_congr rfl; intro m _
    simp only [f, eC, ϑ]
    rw [mul_assoc]; congr 2; push_cast; ring
  -- Deduce `0 ≤ Fmax` from `hFmax` at `ν1 = σ2 - 2 * ρ, c = 0`
  have hσ1_ge : 2 * L ≤ 3 * σ1 := by
    have h1 : (2 : ℝ) * (L : ℝ) / 3 ≤ (c2L3 L : ℝ) := Nat.le_ceil _
    have h2 : (c2L3 L : ℝ) ≤ (σ1 : ℝ) := by exact_mod_cast hσ1
    have h3 : (2 : ℝ) * (L : ℝ) ≤ 3 * (σ1 : ℝ) := by linarith
    exact_mod_cast h3
  have hFmax0 : 0 ≤ Fmax := by
    have hW := hFmax (σ2 - 2 * ρ) (by omega) (by omega) (by omega) 0
    have hW0 : 0 ≤ wien (σ2 + 2 * ρ + 2) (Fw n (σ2 - 2 * ρ) (σ2 + 2 * ρ + 2) 0) := by
      unfold wien D8Analytic5.W; exact sum_nonneg fun _ _ => norm_nonneg _
    have hpow0 : (0 : ℝ) < (2 : ℝ) ^ ((max 0 ((cL2 L : ℤ) - 2 * ρ - (σ2 - 2 * ρ : ℕ)) : ℤ) / (2 : ℝ)) := by positivity
    nlinarith
  set Off0 : ℝ := Fmax ^ 2 * (4 * (L : ℝ)) * (2 : ℝ) ^ (-((L : ℝ) - σ2 - ρ) + 7 * ρ + 6)
  set Br : ℝ := Real.exp (-(c1 * M)) + (2 : ℝ) ^ (-(c2 * ρ)) + (2 : ℝ) ^ (-(c2 * τ)) +
      (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) + Off0 ^ (1 / 4 : ℝ)
  have hBr_nn : 0 ≤ Br := by positivity
  -- Trivial case: `ρ < 24 ∨ τ < 4 ∨ M < 48`
  by_cases hsmall : ρ < 24 ∨ τ < 4 ∨ M < 48
  · have hSk_triv : ‖D8RowB2b.Sk n L k‖ ≤ (n : ℝ) * (L : ℝ) := by
      rw [hSk_eq]
      calc ‖∑ m ∈ Icc 1 x, (Λ m : ℂ) * f m‖
          ≤ ∑ m ∈ Icc 1 x, ‖(Λ m : ℂ) * f m‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Icc 1 x, (Λ m : ℝ) := by
            apply sum_le_sum; intro m _
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hf1 m)
        _ ≤ (x : ℝ) * (L : ℝ) := sum_Icc_vonMangoldt_le L x hx_le
        _ ≤ (n : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (by positivity)
    have hBr_ge : (1 / 8 : ℝ) ≤ Br := by
      rcases hsmall with hρs | hτs | hMs
      · have h1 : (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (-(c2 * ρ)) := by
          have h2 : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) := by norm_num
          rw [h2]; apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hρR : (ρ : ℝ) ≤ 24 := by exact_mod_cast hρs.le
          unfold c2; linarith
        dsimp only [Br]; linarith [Real.exp_pos (-(c1 * M)),
          show (0 : ℝ) ≤ (2 : ℝ) ^ (-(c2 * τ)) by positivity,
          show (0 : ℝ) ≤ (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) by positivity,
          show (0 : ℝ) ≤ Off0 ^ (1 / 4 : ℝ) by positivity]
      · have h1 : (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (-(c2 * τ)) := by
          have h2 : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) := by norm_num
          rw [h2]; apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hτR : (τ : ℝ) ≤ 4 := by exact_mod_cast hτs.le
          unfold c2; linarith
        dsimp only [Br]; linarith [Real.exp_pos (-(c1 * M)),
          show (0 : ℝ) ≤ (2 : ℝ) ^ (-(c2 * ρ)) by positivity,
          show (0 : ℝ) ≤ (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) by positivity,
          show (0 : ℝ) ≤ Off0 ^ (1 / 4 : ℝ) by positivity]
      · have h1 : (1 / 8 : ℝ) ≤ Real.exp (-(c1 * M)) := by
          have hexp : -(c1 * (M : ℝ)) + 1 ≤ Real.exp (-(c1 * M)) := Real.add_one_le_exp _
          have hMR : (M : ℝ) ≤ 48 := by exact_mod_cast hMs.le
          have hc1 : c1 * (M : ℝ) ≤ 1 / 2 := by
            have : c1 = 1 / 2 ^ 29 := by unfold c1; norm_num
            rw [this]; linarith
          linarith
        dsimp only [Br]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(c2 * ρ)) by positivity,
          show (0 : ℝ) ≤ (2 : ℝ) ^ (-(c2 * τ)) by positivity,
          show (0 : ℝ) ≤ (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) by positivity,
          show (0 : ℝ) ≤ Off0 ^ (1 / 4 : ℝ) by positivity]
    have hL7 : (8 : ℝ) ≤ (L : ℝ) ^ 7 := by
      have h1 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2 ≤ L)
      calc (8 : ℝ) ≤ (2 : ℝ) ^ 7 := by norm_num
        _ ≤ (L : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) h1 7
    have hnL : 0 ≤ (n : ℝ) * (L : ℝ) := by positivity
    calc ‖D8RowB2b.Sk n L k‖ ≤ (n : ℝ) * (L : ℝ) := hSk_triv
      _ ≤ (n : ℝ) * (L : ℝ) * ((L : ℝ) ^ 7 * (1 / 8)) := by nlinarith
      _ ≤ (n : ℝ) * (L : ℝ) * ((L : ℝ) ^ 7 * Br) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBr_ge (by positivity)) hnL
      _ = (n : ℝ) * (L : ℝ) ^ 8 * Br := by ring
  -- Main case: `24 ≤ ρ ∧ 4 ≤ τ ∧ 48 ≤ M`
  push Not at hsmall
  obtain ⟨hρ24, hτ4, hM48⟩ := hsmall
  set uL := L - σ1 - ρ - 2 * τ
  set U := 2 ^ uL
  have huL_lo : 41 * ρ ≤ uL := by omega
  have huL_hi : 3 * uL + 3 * ρ + 6 * τ ≤ L := by omega
  have hU1 : 1 ≤ U := Nat.one_le_two_pow
  have hU_le_x : U ≤ x := by
    have h1 : 2 ^ uL ≤ 2 ^ (L - 1) - 1 := by
      have h2 : uL + 1 ≤ L - 1 := by omega
      have h3 : 2 ^ uL * 2 ≤ 2 ^ (L - 1) := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) h2
      have h4 : 1 ≤ 2 ^ uL := Nat.one_le_two_pow
      omega
    have := hn.1; omega
  have hU2_le : U ^ 2 ≤ 2 ^ L := by
    have h1 : U ^ 2 = 2 ^ (2 * uL) := by simp only [U, ← pow_mul, mul_comm]
    rw [h1]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  -- Apply `vaughan_split_Icc`
  let F : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then Λ m else 0, by simp⟩
  let G : ArithmeticFunction ℝ := ⟨fun m => if m ≤ U then (moebius m : ℝ) else 0, by simp⟩
  let cGF : ℕ → ℝ := fun a => (G * F) a
  let apr : ℕ → ℝ := fun a => (((moebius : ArithmeticFunction ℝ) - G) * (zeta : ArithmeticFunction ℝ)) a
  have hVsplit := vaughan_split_Icc x U hU1 hU_le_x f
  -- Bound the 5 pieces!
  -- Piece 1: `S_small`
  have hP1 : ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m‖ ≤ (n : ℝ) * (L : ℝ) * (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) := by
    have h1 : ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m‖ ≤ (U : ℝ) * (L : ℝ) := by
      calc _ ≤ ∑ m ∈ Icc 1 U, ‖(Λ m : ℂ) * f m‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Icc 1 U, (Λ m : ℝ) := by
            apply sum_le_sum; intro m _
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hf1 m)
        _ ≤ (U : ℝ) * (L : ℝ) := sum_Icc_vonMangoldt_le L U (hU_le_x.trans hx_le)
    have hU_le_n : (U : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) := by
      have hn_ge : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
      have hUR : (U : ℝ) = (2 : ℝ) ^ (uL : ℝ) := by simp only [U, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      rw [hUR]
      have hexp : (uL : ℝ) ≤ ((L - 1 : ℕ) : ℝ) + -(((L : ℝ) - σ2 - ρ - 2) / 4) := by
        have hnat : 4 * uL + (L - σ2 - ρ) ≤ 4 * (L - 1) := by omega
        have hnatR : 4 * (uL : ℝ) + ((L - σ2 - ρ : ℕ) : ℝ) ≤ 4 * ((L - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        have hsub : ((L - σ2 - ρ : ℕ) : ℝ) = (L : ℝ) - (σ2 : ℝ) - (ρ : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        rw [hsub] at hnatR; linarith
      calc (2 : ℝ) ^ (uL : ℝ)
          ≤ (2 : ℝ) ^ (((L - 1 : ℕ) : ℝ) + -(((L : ℝ) - σ2 - ρ - 2) / 4)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = (2 : ℝ) ^ (L - 1) * (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
        _ ≤ (n : ℝ) * (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) :=
            mul_le_mul_of_nonneg_right hn_ge (by positivity)
    calc ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m‖ ≤ (U : ℝ) * (L : ℝ) := h1
      _ ≤ (n : ℝ) * (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) * (L : ℝ) :=
          mul_le_mul_of_nonneg_right hU_le_n (by positivity)
      _ = _ := by ring
  -- Helper comparing Type I bracket `E_I` to `Br`
  have hEI_le_Br : Real.exp (-(2 ^ (-20 : ℤ) * (M : ℝ))) + (2 : ℝ) ^ (-(ρ : ℝ) / 2) + (2 : ℝ) ^ (-(τ : ℝ) / 4) ≤ Br := by
    have h1 : Real.exp (-(2 ^ (-20 : ℤ) * (M : ℝ))) ≤ Real.exp (-(c1 * M)) := by
      apply Real.exp_le_exp.2
      have h20 : (2 : ℝ) ^ (-20 : ℤ) = 1 / 2 ^ 20 := by norm_num
      have hc1 : c1 = 1 / 2 ^ 29 := by unfold c1; norm_num
      rw [h20, hc1]; nlinarith [Nat.cast_nonneg (α := ℝ) M]
    have h2 : (2 : ℝ) ^ (-(ρ : ℝ) / 2) ≤ (2 : ℝ) ^ (-(c2 * ρ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num); unfold c2
      linarith [Nat.cast_nonneg (α := ℝ) ρ]
    have h3 : (2 : ℝ) ^ (-(τ : ℝ) / 4) ≤ (2 : ℝ) ^ (-(c2 * τ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num); unfold c2
      linarith [Nat.cast_nonneg (α := ℝ) τ]
    have h123 := add_le_add (add_le_add h1 h2) h3
    have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) := by positivity
    have h5 : (0 : ℝ) ≤ Off0 ^ (1 / 4 : ℝ) := by positivity
    dsimp only [Br]
    linarith
  -- Piece 2: `S_I1` via Abel summation + `lemma_typeI`
  have hP2 : ‖∑ a ∈ Icc 1 U, ((moebius a : ℝ) : ℂ) * ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b)‖ ≤
      8192 * (n : ℝ) * (L : ℝ) ^ 3 * Br := by
    have hex : ∀ a : ℕ, ∃ t_a : ℕ, (1 ≤ a → a ≤ U → 1 ≤ t_a ∧ t_a ≤ x / a ∧
        ‖∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b)‖ ≤
          2 * (L : ℝ) * ‖∑ b ∈ Icc 1 t_a, f (a * b)‖) := by
      intro a
      by_cases ha : 1 ≤ a ∧ a ≤ U
      · have hT1 : 1 ≤ x / a := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
        obtain ⟨t_max, ht_mem, ht_le⟩ := abel_log_sum_le (x / a) hT1 (fun b => f (a * b))
        refine ⟨t_max, fun _ _ => ⟨(mem_Icc.1 ht_mem).1, (mem_Icc.1 ht_mem).2, ht_le.trans ?_⟩⟩
        have hlog_le : Real.log ((x / a : ℕ) : ℝ) ≤ (L : ℝ) := by
          have hle : x / a ≤ 2 ^ L := (Nat.div_le_self x a).trans hx_le
          have h1 : Real.log ((x / a : ℕ) : ℝ) ≤ Real.log ((2 ^ L : ℕ) : ℝ) :=
            Real.log_le_log (by exact_mod_cast hT1) (by exact_mod_cast hle)
          have hpow : Real.log ((2 ^ L : ℕ) : ℝ) = (L : ℝ) * Real.log 2 := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) L]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) (norm_nonneg _)
      · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ ha⟩
    choose t_max ht_spec using hex
    have hI := lemma_typeI L n τ ρ σ1 σ2 M ϑ (fun a => ((moebius a : ℝ) : ℂ)) t_max
      hL200 hn hτ0 hρ0 hM0 hσ1 h2τ hσ12 hE' hW1
      (fun a _ _ => by
        rw [Complex.norm_real]; exact (abs_moebius_le_one a).trans (by exact_mod_cast (by omega : 1 ≤ L)))
      (fun a h1 h2 => (ht_spec a h1 h2).1)
      (fun a h1 h2 => (ht_spec a h1 h2).2.1)
    calc ‖∑ a ∈ Icc 1 U, ((moebius a : ℝ) : ℂ) * ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b)‖
        ≤ ∑ a ∈ Icc 1 U, ‖((moebius a : ℝ) : ℂ)‖ * ‖∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b)‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          apply sum_congr rfl; intro a _; exact norm_mul _ _
      _ ≤ ∑ a ∈ Icc 1 U, ‖((moebius a : ℝ) : ℂ)‖ * (2 * (L : ℝ) * ‖∑ b ∈ Icc 1 (t_max a), f (a * b)‖) := by
          apply sum_le_sum; intro a ha
          exact mul_le_mul_of_nonneg_left (ht_spec a (mem_Icc.1 ha).1 (mem_Icc.1 ha).2).2.2 (norm_nonneg _)
      _ = 2 * (L : ℝ) * ∑ a ∈ Icc 1 U, ‖((moebius a : ℝ) : ℂ)‖ * ‖∑ b ∈ Icc 1 (t_max a), f (a * b)‖ := by
          rw [mul_sum]; apply sum_congr rfl; intro a _; ring
      _ ≤ 2 * (L : ℝ) * (4096 * (n : ℝ) * (L : ℝ) ^ 2 *
            (Real.exp (-(2 ^ (-20 : ℤ) * (M : ℝ))) + (2 : ℝ) ^ (-(ρ : ℝ) / 2) + (2 : ℝ) ^ (-(τ : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_left hI (by positivity)
      _ ≤ 2 * (L : ℝ) * (4096 * (n : ℝ) * (L : ℝ) ^ 2 * Br) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEI_le_Br (by positivity)) (by positivity)
      _ = 8192 * (n : ℝ) * (L : ℝ) ^ 3 * Br := by ring
  -- Piece 3: `S_I2` via `lemma_typeI` directly
  have hP3 : ‖∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)‖ ≤
      4096 * (n : ℝ) * (L : ℝ) ^ 2 * Br := by
    have hI := lemma_typeI L n τ ρ σ1 σ2 M ϑ (fun a => (cGF a : ℂ)) (fun a => x / a)
      hL200 hn hτ0 hρ0 hM0 hσ1 h2τ hσ12 hE' hW1
      (fun a _ h2 => by rw [Complex.norm_real]; exact abs_cGF_le_L L U a (h2.trans (hU_le_x.trans hx_le)))
      (fun a h1 h2 => (Nat.le_div_iff_mul_le (by omega)).2 (by rw [one_mul]; exact h2.trans hU_le_x))
      (fun _ _ _ => le_rfl)
    calc ‖∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)‖
        ≤ ∑ a ∈ Icc 1 U, ‖(cGF a : ℂ)‖ * ‖∑ b ∈ Icc 1 (x / a), f (a * b)‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          apply sum_congr rfl; intro a _; exact norm_mul _ _
      _ ≤ 4096 * (n : ℝ) * (L : ℝ) ^ 2 *
            (Real.exp (-(2 ^ (-20 : ℤ) * (M : ℝ))) + (2 : ℝ) ^ (-(ρ : ℝ) / 2) + (2 : ℝ) ^ (-(τ : ℝ) / 4)) := hI
      _ ≤ 4096 * (n : ℝ) * (L : ℝ) ^ 2 * Br := mul_le_mul_of_nonneg_left hEI_le_Br (by positivity)
  -- Helper: `Br` dominates the Type II bracket
  have hEII_le_Br : Real.exp (-((2 : ℝ) ^ (-29 : ℤ) * (M : ℝ))) + (2 : ℝ) ^ (-(ρ : ℝ) / 8) + Off0 ^ (1 / 4 : ℝ) ≤ Br := by
    have h1 : Real.exp (-((2 : ℝ) ^ (-29 : ℤ) * (M : ℝ))) = Real.exp (-(c1 * M)) := by unfold c1; congr 1; norm_num
    have h2 : (2 : ℝ) ^ (-(ρ : ℝ) / 8) = (2 : ℝ) ^ (-(c2 * ρ)) := by unfold c2; congr 1; ring
    rw [h1, h2]; dsimp only [Br]
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(c2 * τ)) by positivity,
      show (0 : ℝ) ≤ (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) by positivity]
  -- Piece 4: `S_II1 = ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)`
  have hP4 : ‖∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)‖ ≤
      32 * (n : ℝ) * (L : ℝ) ^ (53 / 8 : ℝ) * Br := by
    -- Split `b = 1` vs `b ∈ Ioc 1 (2^L)` (with `a * b ≤ x`), then dyadic partition!
    have hrewrite : ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) =
        (∑ a ∈ Ioc U (U ^ 2), if a ≤ x then (cGF a : ℂ) * f a else 0) +
        ∑ μ ∈ Icc (uL + 1) (2 * uL), ∑ ν ∈ Icc 1 L,
          ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (cGF a : ℂ) *
            ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), f (a * b) := by
      have hper_a : ∀ a ∈ Ioc U (U ^ 2),
          (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b) =
            (if a ≤ x then (cGF a : ℂ) * f a else 0) +
            (cGF a : ℂ) * ∑ b ∈ (Ioc (2 ^ 0) (2 ^ L)).filter (fun b => a * b ≤ x), f (a * b) := by
        intro a ha
        have ha1 : 1 ≤ a := by have := (mem_Ioc.1 ha).1; omega
        by_cases hax : a ≤ x
        · simp only [hax, ↓reduceIte]
          have hdiv1 : 1 ≤ x / a := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
          have hspl : Icc 1 (x / a) = insert 1 (Ioc 1 (x / a)) := by
            ext b; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
          have hflt : (Ioc (2 ^ 0) (2 ^ L)).filter (fun b => a * b ≤ x) = Ioc 1 (x / a) := by
            ext b; simp only [mem_filter, mem_Ioc, pow_zero]
            constructor
            · rintro ⟨⟨hb1, _⟩, hmul⟩; exact ⟨hb1, (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hmul)⟩
            · rintro ⟨hb1, hb2⟩
              have hmul : a * b ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).1 hb2
              have hble : b ≤ 2 ^ L := le_trans (by nlinarith) hx_le
              exact ⟨⟨hb1, hble⟩, hmul⟩
          rw [hspl, sum_insert (by simp [mem_Ioc]), mul_add, mul_one, hflt]
        · simp only [hax, ↓reduceIte, zero_add]
          have hdiv0 : x / a = 0 := Nat.div_eq_of_lt (by omega)
          have hemp : (Ioc (2 ^ 0) (2 ^ L)).filter (fun b => a * b ≤ x) = ∅ := by
            rw [filter_eq_empty_iff]; intro b hb; simp only [mem_Ioc, pow_zero] at hb; nlinarith
          rw [hdiv0, hemp]; simp
      rw [sum_congr rfl hper_a, sum_add_distrib]; congr 1
      have hU2 : U ^ 2 = 2 ^ (2 * uL) := by simp only [U, ← pow_mul, mul_comm]
      rw [hU2, sum_Ioc_dyadic uL (2 * uL) (by omega)]
      apply sum_congr rfl; intro μ _
      have hdyad_b : ∀ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)),
          (cGF a : ℂ) * ∑ b ∈ (Ioc (2 ^ 0) (2 ^ L)).filter (fun b => a * b ≤ x), f (a * b) =
            ∑ ν ∈ Icc 1 L, (cGF a : ℂ) *
              ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), f (a * b) := by
        intro a _
        rw [← mul_sum]
        refine congrArg ((cGF a : ℂ) * ·) ?_
        simp_rw [sum_filter]
        exact sum_Ioc_dyadic 0 L (by omega) (fun b => if a * b ≤ x then f (a * b) else 0)
      rw [sum_congr rfl hdyad_b, sum_comm]
    rw [hrewrite]
    -- Bound the `b = 1` term
    have hb1_le : ‖∑ a ∈ Ioc U (U ^ 2), if a ≤ x then (cGF a : ℂ) * f a else 0‖ ≤ (n : ℝ) * (L : ℝ) * Br := by
      have hU2_le_n : ((U ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) := by
        have hn_ge : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
        have hU2R : ((U ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ ((2 * uL : ℕ) : ℝ) := by
          have : U ^ 2 = 2 ^ (2 * uL) := by simp only [U, ← pow_mul, mul_comm]
          rw [this, Real.rpow_natCast]; push_cast; rfl
        rw [hU2R]
        have hexp : ((2 * uL : ℕ) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) + -(((L : ℝ) - σ2 - ρ - 2) / 4) := by
          have hnat : 4 * (2 * uL) + (L - σ2 - ρ) ≤ 4 * (L - 1) := by omega
          have hnatR : 4 * ((2 * uL : ℕ) : ℝ) + ((L - σ2 - ρ : ℕ) : ℝ) ≤ 4 * ((L - 1 : ℕ) : ℝ) := by
            exact_mod_cast hnat
          have hsub : ((L - σ2 - ρ : ℕ) : ℝ) = (L : ℝ) - (σ2 : ℝ) - (ρ : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          rw [hsub] at hnatR; linarith
        calc (2 : ℝ) ^ ((2 * uL : ℕ) : ℝ)
            ≤ (2 : ℝ) ^ (((L - 1 : ℕ) : ℝ) + -(((L : ℝ) - σ2 - ρ - 2) / 4)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = (2 : ℝ) ^ (L - 1) * (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) := by
              rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
          _ ≤ (n : ℝ) * (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) :=
              mul_le_mul_of_nonneg_right hn_ge (by positivity)
      have hBr_E : (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) ≤ Br := by
        dsimp only [Br]; linarith [Real.exp_pos (-(c1 * M)),
          show (0 : ℝ) ≤ (2 : ℝ) ^ (-(c2 * ρ)) by positivity,
          show (0 : ℝ) ≤ (2 : ℝ) ^ (-(c2 * τ)) by positivity,
          show (0 : ℝ) ≤ Off0 ^ (1 / 4 : ℝ) by positivity]
      calc ‖∑ a ∈ Ioc U (U ^ 2), if a ≤ x then (cGF a : ℂ) * f a else 0‖
          ≤ ∑ a ∈ Ioc U (U ^ 2), ‖if a ≤ x then (cGF a : ℂ) * f a else 0‖ := norm_sum_le _ _
        _ ≤ ∑ _a ∈ Ioc U (U ^ 2), (L : ℝ) := by
            apply sum_le_sum; intro a ha
            split_ifs with hax
            · rw [norm_mul, Complex.norm_real]
              exact (mul_le_of_le_one_right (abs_nonneg _) (hf1 a)).trans (abs_cGF_le_L L U a (hax.trans hx_le))
            · simp
        _ = ((Ioc U (U ^ 2)).card : ℝ) * (L : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((U ^ 2 : ℕ) : ℝ) * (L : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le (U ^ 2) U
        _ ≤ (n : ℝ) * (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right hU2_le_n (by positivity)
        _ ≤ (n : ℝ) * Br * (L : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBr_E (by positivity)) (by positivity)
        _ = _ := by ring
    -- Bound each dyadic box `(μ, ν)` by `30 * n * L^(37/8) * Br`
    have hbox : ∀ μ ∈ Icc (uL + 1) (2 * uL), ∀ ν ∈ Icc 1 L,
        ‖∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (cGF a : ℂ) *
          ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), f (a * b)‖ ≤
          30 * (n : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ) * Br := by
      intro μ hμ ν hν
      simp only [mem_Icc] at hμ hν
      set A := 2 ^ (μ - 1)
      set B := 2 ^ (ν - 1)
      by_cases hdrop : μ + ν ≤ L - τ - 3
      · -- Dropped box: `A * B = 2^(μ + ν - 2) ≤ 2^(L - 1) * 2^(-τ) ≤ n * 2^(-τ)`
        have hAB_drop : (A : ℝ) * (B : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (-(c2 * τ)) := by
          have hn_ge : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
          have hAB_eq : (A : ℝ) * (B : ℝ) = (2 : ℝ) ^ ((μ + ν - 2 : ℕ) : ℝ) := by
            simp only [A, B]; push_cast; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
            congr 1; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          have hexp : ((μ + ν - 2 : ℕ) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) + -(c2 * (τ : ℝ)) := by
            have hnat : μ + ν - 2 + τ ≤ L - 1 := by omega
            have hnatR : ((μ + ν - 2 : ℕ) : ℝ) + (τ : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
            unfold c2; linarith [Nat.cast_nonneg (α := ℝ) τ]
          calc (A : ℝ) * (B : ℝ)
              = (2 : ℝ) ^ ((μ + ν - 2 : ℕ) : ℝ) := hAB_eq
            _ ≤ (2 : ℝ) ^ (((L - 1 : ℕ) : ℝ) + -(c2 * (τ : ℝ))) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
            _ = (2 : ℝ) ^ (L - 1) * (2 : ℝ) ^ (-(c2 * (τ : ℝ))) := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
            _ ≤ (n : ℝ) * (2 : ℝ) ^ (-(c2 * (τ : ℝ))) := mul_le_mul_of_nonneg_right hn_ge (by positivity)
        have hBr_τ : (2 : ℝ) ^ (-(c2 * τ)) ≤ Br := by
          dsimp only [Br]; linarith [Real.exp_pos (-(c1 * M)),
            show (0 : ℝ) ≤ (2 : ℝ) ^ (-(c2 * ρ)) by positivity,
            show (0 : ℝ) ≤ (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) by positivity,
            show (0 : ℝ) ≤ Off0 ^ (1 / 4 : ℝ) by positivity]
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
        have hL_le : (L : ℝ) ≤ 30 * (L : ℝ) ^ (37 / 8 : ℝ) := by
          have : (L : ℝ) ≤ (L : ℝ) ^ (37 / 8 : ℝ) := by
            conv_lhs => rw [← Real.rpow_one (L : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
          linarith
        calc ‖∑ a ∈ Ioc A (2 * A), (cGF a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), f (a * b)‖
            ≤ ∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), ‖f (a * b)‖ := by
              refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
          _ ≤ ∑ _a ∈ Ioc A (2 * A), (L : ℝ) * (B : ℝ) := by
              apply sum_le_sum; intro a ha
              have ha_le : a ≤ 2 ^ L := by
                have h1 : a ≤ 2 * A := (mem_Ioc.1 ha).2
                have h2 : 2 * A = 2 ^ μ := by simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
                exact h1.trans (by rw [h2]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
              have hc : ‖(cGF a : ℂ)‖ ≤ (L : ℝ) := by rw [Complex.norm_real]; exact abs_cGF_le_L L U a ha_le
              have hb : ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), ‖f (a * b)‖ ≤ (B : ℝ) := by
                calc _ ≤ ∑ _b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (1 : ℝ) := sum_le_sum fun b _ => hf1 (a * b)
                  _ = (((Ioc B (2 * B)).filter (fun b => a * b ≤ x)).card : ℝ) := by simp
                  _ ≤ ((Ioc B (2 * B)).card : ℝ) := by exact_mod_cast card_le_card (filter_subset _ _)
                  _ = (B : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast (show 2 * B - B = B by omega)
              exact mul_le_mul hc hb (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
          _ = (A : ℝ) * (B : ℝ) * (L : ℝ) := by
              rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
              have : ((2 * A - A : ℕ) : ℝ) = (A : ℝ) := by exact_mod_cast (show 2 * A - A = A by omega)
              rw [this]; ring
          _ ≤ (n : ℝ) * Br * (L : ℝ) :=
              mul_le_mul_of_nonneg_right (hAB_drop.trans (mul_le_mul_of_nonneg_left hBr_τ (by positivity))) (by positivity)
          _ ≤ (n : ℝ) * Br * (30 * (L : ℝ) ^ (37 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_left hL_le (by positivity)
          _ = _ := by ring
      · push Not at hdrop
        by_cases hhi : L + 2 ≤ μ + ν
        · -- Empty box (`A * B = 2^(μ + ν - 2) ≥ 2^L > x`)
          have hemp : ∀ a ∈ Ioc A (2 * A), (Ioc B (2 * B)).filter (fun b => a * b ≤ x) = ∅ := by
            intro a ha; rw [filter_eq_empty_iff]; intro b hb
            have h1 : A < a := (mem_Ioc.1 ha).1
            have h2 : B < b := (mem_Ioc.1 hb).1
            have hAB : 2 ^ L ≤ A * B := by
              simp only [A, B, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
            have : A * B < a * b := Nat.mul_lt_mul'' h1 h2
            omega
          have hz : ∑ a ∈ Ioc A (2 * A), (cGF a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), f (a * b) = 0 := by
            apply sum_eq_zero; intro a ha; rw [hemp a ha]; simp
          rw [hz, norm_zero]; positivity
        · push Not at hhi
          -- Surviving box: `L - τ - 2 ≤ μ + ν ≤ L + 1`!
          have hcardA : ((Ioc A (2 * A)).card : ℝ) = (A : ℝ) := by
            rw [Nat.card_Ioc]; exact_mod_cast (show 2 * A - A = A by omega)
          have hcardB : ((Ioc B (2 * B)).card : ℝ) = (B : ℝ) := by
            rw [Nat.card_Ioc]; exact_mod_cast (show 2 * B - B = B by omega)
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
          have hc2 : ∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2 ≤ (A : ℝ) * (L : ℝ) ^ 2 := by
            calc _ ≤ ∑ _a ∈ Ioc A (2 * A), (L : ℝ) ^ 2 := by
                  apply sum_le_sum; intro a ha
                  have ha_le : a ≤ 2 ^ L := by
                    have h1 : a ≤ 2 * A := (mem_Ioc.1 ha).2
                    have h2 : 2 * A = 2 ^ μ := by simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
                    exact h1.trans (by rw [h2]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
                  rw [Complex.norm_real]
                  exact pow_le_pow_left₀ (abs_nonneg _) (abs_cGF_le_L L U a ha_le) 2
              _ = (A : ℝ) * (L : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul, hcardA]
          have hc4 : ∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 4 ≤ (A : ℝ) * (L : ℝ) ^ 4 := by
            calc _ ≤ ∑ _a ∈ Ioc A (2 * A), (L : ℝ) ^ 4 := by
                  apply sum_le_sum; intro a ha
                  have ha_le : a ≤ 2 ^ L := by
                    have h1 : a ≤ 2 * A := (mem_Ioc.1 ha).2
                    have h2 : 2 * A = 2 ^ μ := by simp only [A]; rw [← pow_succ', show μ - 1 + 1 = μ by omega]
                    exact h1.trans (by rw [h2]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
                  rw [Complex.norm_real]
                  exact pow_le_pow_left₀ (abs_nonneg _) (abs_cGF_le_L L U a ha_le) 4
              _ = (A : ℝ) * (L : ℝ) ^ 4 := by rw [sum_const, nsmul_eq_mul, hcardA]
          have h12 : ∑ _b ∈ Ioc B (2 * B), ‖(1 : ℂ)‖ ^ 2 = (B : ℝ) := by
            rw [sum_const, nsmul_eq_mul, norm_one, one_pow, mul_one, hcardB]
          have h14 : ∑ _b ∈ Ioc B (2 * B), ‖(1 : ℂ)‖ ^ 4 = (B : ℝ) := by
            rw [sum_const, nsmul_eq_mul, norm_one, one_pow, mul_one, hcardB]
          have hrew1 : ∑ a ∈ Ioc A (2 * A), (cGF a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), f (a * b) =
              ∑ a ∈ Ioc A (2 * A), (cGF a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (1 : ℂ) * f (a * b) := by
            apply sum_congr rfl; intro a _
            refine congrArg ((cGF a : ℂ) * ·) ?_
            apply sum_congr rfl; intro b _; ring
          rw [hrew1]
          have hL24 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
          have hL417 : (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 17 := pow_le_pow_right₀ hL1 (by norm_num)
          by_cases hord : μ ≤ ν
          · have hBA2_c : (∑ _b ∈ Ioc B (2 * B), ‖(1 : ℂ)‖ ^ 2) * (∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2) ≤
                4 * (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 := by
              rw [h12]
              calc (B : ℝ) * ∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2
                  ≤ (B : ℝ) * ((A : ℝ) * (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hc2 (by positivity)
                _ ≤ (B : ℝ) * ((A : ℝ) * (L : ℝ) ^ 4) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL24 (by positivity)) (by positivity)
                _ ≤ 4 * (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 := by linarith [show (0 : ℝ) ≤ (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 by positivity]
            have hBA4_c : (∑ _b ∈ Ioc B (2 * B), ‖(1 : ℂ)‖ ^ 2) ^ 2 * (∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 4) ≤
                4 * (B : ℝ) ^ 2 * (A : ℝ) * (L : ℝ) ^ 17 := by
              rw [h12]
              calc (B : ℝ) ^ 2 * ∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 4
                  ≤ (B : ℝ) ^ 2 * ((A : ℝ) * (L : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hc4 (by positivity)
                _ ≤ (B : ℝ) ^ 2 * ((A : ℝ) * (L : ℝ) ^ 17) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL417 (by positivity)) (by positivity)
                _ ≤ 4 * (B : ℝ) ^ 2 * (A : ℝ) * (L : ℝ) ^ 17 := by linarith [show (0 : ℝ) ≤ (B : ℝ) ^ 2 * (A : ℝ) * (L : ℝ) ^ 17 by positivity]
            have hbox' := typeII_box_ordered h17m L n τ ρ σ2 M μ ν x ϑ Fmax
              (fun a => (cGF a : ℂ)) (fun _ => (1 : ℂ))
              hL200 hn hρ24 hτ4 h2τ hord (by omega) (by omega) (by omega) (by omega) hE' hW2 hFmax0 hFmax hBA2_c hBA4_c
            exact hbox'.trans (mul_le_mul_of_nonneg_left hEII_le_Br (by positivity))
          · rw [bilinear_swap A B x (fun a => (cGF a : ℂ)) (fun _ => (1 : ℂ)) f]
            have hBA2_c : (∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2) * (∑ _b ∈ Ioc B (2 * B), ‖(1 : ℂ)‖ ^ 2) ≤
                4 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by
              rw [h12]
              calc (∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2) * (B : ℝ)
                  ≤ ((A : ℝ) * (L : ℝ) ^ 2) * (B : ℝ) := mul_le_mul_of_nonneg_right hc2 (by positivity)
                _ ≤ ((A : ℝ) * (L : ℝ) ^ 4) * (B : ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL24 (by positivity)) (by positivity)
                _ ≤ 4 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by linarith [show (0 : ℝ) ≤ (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 by positivity]
            have hBA4_c : (∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2) ^ 2 * (∑ _b ∈ Ioc B (2 * B), ‖(1 : ℂ)‖ ^ 4) ≤
                4 * (A : ℝ) ^ 2 * (B : ℝ) * (L : ℝ) ^ 17 := by
              rw [h14]
              have hc2_sq : (∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2) ^ 2 ≤ ((A : ℝ) * (L : ℝ) ^ 2) ^ 2 :=
                pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hc2 2
              calc (∑ a ∈ Ioc A (2 * A), ‖(cGF a : ℂ)‖ ^ 2) ^ 2 * (B : ℝ)
                  ≤ ((A : ℝ) * (L : ℝ) ^ 2) ^ 2 * (B : ℝ) := mul_le_mul_of_nonneg_right hc2_sq (by positivity)
                _ = (A : ℝ) ^ 2 * (B : ℝ) * (L : ℝ) ^ 4 := by ring
                _ ≤ (A : ℝ) ^ 2 * (B : ℝ) * (L : ℝ) ^ 17 := mul_le_mul_of_nonneg_left hL417 (by positivity)
                _ ≤ 4 * (A : ℝ) ^ 2 * (B : ℝ) * (L : ℝ) ^ 17 := by linarith [show (0 : ℝ) ≤ (A : ℝ) ^ 2 * (B : ℝ) * (L : ℝ) ^ 17 by positivity]
            have hbox' := typeII_box_ordered h17m L n τ ρ σ2 M ν μ x ϑ Fmax
              (fun _ => (1 : ℂ)) (fun a => (cGF a : ℂ))
              hL200 hn hρ24 hτ4 h2τ (by omega) (by omega) (by omega) (by omega) (by omega) hE' hW2 hFmax0 hFmax hBA2_c hBA4_c
            exact hbox'.trans (mul_le_mul_of_nonneg_left hEII_le_Br (by positivity))
    -- Sum `hbox` over `μ ∈ Icc (uL + 1) (2 * uL)` (card ≤ L) and `ν ∈ Icc 1 L` (card = L)
    have hsum_box : ‖∑ μ ∈ Icc (uL + 1) (2 * uL), ∑ ν ∈ Icc 1 L,
          ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (cGF a : ℂ) *
            ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), f (a * b)‖ ≤
        30 * (n : ℝ) * (L : ℝ) ^ (53 / 8 : ℝ) * Br := by
      calc _ ≤ ∑ μ ∈ Icc (uL + 1) (2 * uL), ∑ ν ∈ Icc 1 L, (30 * (n : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ) * Br) :=
            (norm_sum_le _ _).trans (sum_le_sum fun μ hμ => (norm_sum_le _ _).trans (sum_le_sum fun ν hν => hbox μ hμ ν hν))
        _ = ((Icc (uL + 1) (2 * uL)).card : ℝ) * ((Icc 1 L).card : ℝ) * (30 * (n : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ) * Br) := by
            simp_rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ (L : ℝ) * (L : ℝ) * (30 * (n : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ) * Br) := by
            have hc1 : ((Icc (uL + 1) (2 * uL)).card : ℝ) ≤ (L : ℝ) := by
              rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * uL + 1 - (uL + 1) ≤ L)
            have hc2 : ((Icc 1 L).card : ℝ) = (L : ℝ) := by
              rw [Nat.card_Icc]; exact_mod_cast (show L + 1 - 1 = L by omega)
            rw [hc2]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 (by positivity)) (by positivity)
        _ = 30 * (n : ℝ) * ((L : ℝ) ^ (2 : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ)) * Br := by
            rw [show (L : ℝ) ^ (2 : ℝ) = (L : ℝ) * (L : ℝ) by rw [Real.rpow_two]; ring]; ring
        _ = 30 * (n : ℝ) * (L : ℝ) ^ (53 / 8 : ℝ) * Br := by
            rw [← Real.rpow_add (by positivity)]; norm_num
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have hL_le : (L : ℝ) ≤ (L : ℝ) ^ (53 / 8 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (L : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hnb1 : (n : ℝ) * (L : ℝ) * Br ≤ (n : ℝ) * (L : ℝ) ^ (53 / 8 : ℝ) * Br :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le (by positivity)) hBr_nn
    have hnn : 0 ≤ (n : ℝ) * (L : ℝ) ^ (53 / 8 : ℝ) * Br := by positivity
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (n : ℝ) * (L : ℝ) * Br + 30 * (n : ℝ) * (L : ℝ) ^ (53 / 8 : ℝ) * Br := add_le_add hb1_le hsum_box
      _ ≤ 32 * (n : ℝ) * (L : ℝ) ^ (53 / 8 : ℝ) * Br := by linarith
  -- Piece 5: `S_II2 = ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b)`
  have hP5 : ‖∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b)‖ ≤
      30 * (n : ℝ) * (L : ℝ) ^ (53 / 8 : ℝ) * Br := by
    -- Enlarge `Ioc U x` to `Ioc U (2^L)` (for `a > x` or `b > x`, `a * b ≤ x` is false!) and dyadic partition!
    have hrewrite : ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) =
        ∑ μ ∈ Icc (uL + 1) L, ∑ ν ∈ Icc (uL + 1) L,
          ∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (apr a : ℂ) *
            ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) := by
      have h1 : ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) =
          ∑ a ∈ Ioc (2 ^ uL) (2 ^ L), (apr a : ℂ) * ∑ b ∈ (Ioc (2 ^ uL) (2 ^ L)).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) := by
        rw [← sum_subset (Ioc_subset_Ioc_right hx_le)]
        · apply sum_congr rfl; intro a ha
          refine congrArg ((apr a : ℂ) * ·) ?_
          refine sum_congr ?_ (fun _ _ => rfl)
          ext b; simp only [mem_filter, mem_Ioc]
          have ha1 : 1 ≤ a := by have := (mem_Ioc.1 ha).1; omega
          constructor
          · rintro ⟨⟨hb1, hb2⟩, hmul⟩; exact ⟨⟨hb1, hb2.trans hx_le⟩, hmul⟩
          · rintro ⟨⟨hb1, _⟩, hmul⟩; exact ⟨⟨hb1, by nlinarith⟩, hmul⟩
        · intro a ha hnot; simp only [mem_Ioc] at ha hnot
          have hax : x < a := by omega
          have hemp : (Ioc (2 ^ uL) (2 ^ L)).filter (fun b => a * b ≤ x) = ∅ := by
            rw [filter_eq_empty_iff]; intro b hb; simp only [mem_Ioc] at hb
            have : 1 ≤ b := by omega
            nlinarith
          rw [hemp]; simp
      rw [h1, sum_Ioc_dyadic uL L (by omega)]
      apply sum_congr rfl; intro μ _
      have hdyad_b : ∀ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)),
          (apr a : ℂ) * ∑ b ∈ (Ioc (2 ^ uL) (2 ^ L)).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) =
            ∑ ν ∈ Icc (uL + 1) L, (apr a : ℂ) *
              ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) := by
        intro a _
        rw [← mul_sum]
        refine congrArg ((apr a : ℂ) * ·) ?_
        simp_rw [sum_filter]
        exact sum_Ioc_dyadic uL L (by omega) (fun b => if a * b ≤ x then (Λ b : ℂ) * f (a * b) else 0)
      rw [sum_congr rfl hdyad_b, sum_comm]
    rw [hrewrite]
    -- Bound each dyadic box `(μ, ν)` by `30 * n * L^(37/8) * Br`
    have hbox : ∀ μ ∈ Icc (uL + 1) L, ∀ ν ∈ Icc (uL + 1) L,
        ‖∑ a ∈ Ioc (2 ^ (μ - 1)) (2 * 2 ^ (μ - 1)), (apr a : ℂ) *
          ∑ b ∈ (Ioc (2 ^ (ν - 1)) (2 * 2 ^ (ν - 1))).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b)‖ ≤
          30 * (n : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ) * Br := by
      intro μ hμ ν hν
      simp only [mem_Icc] at hμ hν
      set A := 2 ^ (μ - 1)
      set B := 2 ^ (ν - 1)
      by_cases hdrop : μ + ν ≤ L - τ - 3
      · -- Dropped box: `∑ |apr a| ≤ ∑ (tauk 2 a)^2 ≤ A * L^3`, `∑ Λ b ≤ B * L`
        have hAB_drop : (A : ℝ) * (B : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ (-(c2 * τ)) := by
          have hn_ge : (2 : ℝ) ^ (L - 1) ≤ (n : ℝ) := by exact_mod_cast hn.1
          have hAB_eq : (A : ℝ) * (B : ℝ) = (2 : ℝ) ^ ((μ + ν - 2 : ℕ) : ℝ) := by
            simp only [A, B]; push_cast; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
            congr 1; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          have hexp : ((μ + ν - 2 : ℕ) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) + -(c2 * (τ : ℝ)) := by
            have hnat : μ + ν - 2 + τ ≤ L - 1 := by omega
            have hnatR : ((μ + ν - 2 : ℕ) : ℝ) + (τ : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
            unfold c2; linarith [Nat.cast_nonneg (α := ℝ) τ]
          calc (A : ℝ) * (B : ℝ)
              = (2 : ℝ) ^ ((μ + ν - 2 : ℕ) : ℝ) := hAB_eq
            _ ≤ (2 : ℝ) ^ (((L - 1 : ℕ) : ℝ) + -(c2 * (τ : ℝ))) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
            _ = (2 : ℝ) ^ (L - 1) * (2 : ℝ) ^ (-(c2 * (τ : ℝ))) := by rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
            _ ≤ (n : ℝ) * (2 : ℝ) ^ (-(c2 * (τ : ℝ))) := mul_le_mul_of_nonneg_right hn_ge (by positivity)
        have hBr_τ : (2 : ℝ) ^ (-(c2 * τ)) ≤ Br := by
          dsimp only [Br]; linarith [Real.exp_pos (-(c1 * M)),
            show (0 : ℝ) ≤ (2 : ℝ) ^ (-(c2 * ρ)) by positivity,
            show (0 : ℝ) ≤ (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) by positivity,
            show (0 : ℝ) ≤ Off0 ^ (1 / 4 : ℝ) by positivity]
        have hsum_a : ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ≤ (A : ℝ) * (L : ℝ) ^ 3 := by
          calc ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖
              ≤ ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 2 := by
                apply sum_le_sum; intro a _
                rw [Complex.norm_real]
                have h1 := abs_apr_le_tauk2 U a
                have h2 : (tauk 2 a : ℝ) ≤ ((tauk 2 a : ℝ)) ^ 2 := by
                  have : tauk 2 a ≤ (tauk 2 a) ^ 2 := Nat.le_self_pow (by norm_num) _
                  exact_mod_cast this
                exact h1.trans h2
            _ ≤ (A : ℝ) * (L : ℝ) ^ 3 := sum_tau_sq_Ioc_le hL200 (by omega) hμ.2
        have hsum_b : ∀ a, ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), ‖(Λ b : ℂ) * f (a * b)‖ ≤ (B : ℝ) * (L : ℝ) := by
          intro a
          calc _ ≤ ∑ _b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (L : ℝ) := by
                apply sum_le_sum; intro b hb
                have hb_le : b ≤ 2 ^ L := by
                  have h1 : b ≤ 2 * B := (mem_Ioc.1 (mem_filter.1 hb).1).2
                  have h2 : 2 * B = 2 ^ ν := by simp only [B]; rw [← pow_succ', show ν - 1 + 1 = ν by omega]
                  exact h1.trans (by rw [h2]; exact Nat.pow_le_pow_right (by norm_num) hν.2)
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hf1 (a * b))).trans (vonMangoldt_le_L hb_le)
            _ = (((Ioc B (2 * B)).filter (fun b => a * b ≤ x)).card : ℝ) * (L : ℝ) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ ((Ioc B (2 * B)).card : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset _ _)) (by positivity)
            _ = (B : ℝ) * (L : ℝ) := by rw [Nat.card_Ioc, show 2 * B - B = B by omega]
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
        have hL4_le : (L : ℝ) ^ 4 ≤ 30 * (L : ℝ) ^ (37 / 8 : ℝ) := by
          have : (L : ℝ) ^ 4 ≤ (L : ℝ) ^ (37 / 8 : ℝ) := by
            rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
          have hnn : (0 : ℝ) ≤ (L : ℝ) ^ (37 / 8 : ℝ) := by positivity
          linarith
        calc ‖∑ a ∈ Ioc A (2 * A), (apr a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b)‖
            ≤ ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), ‖(Λ b : ℂ) * f (a * b)‖ := by
              refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
              rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
          _ ≤ ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ * ((B : ℝ) * (L : ℝ)) :=
              sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hsum_b a) (norm_nonneg _)
          _ = (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖) * ((B : ℝ) * (L : ℝ)) := (sum_mul _ _ _).symm
          _ ≤ ((A : ℝ) * (L : ℝ) ^ 3) * ((B : ℝ) * (L : ℝ)) := mul_le_mul_of_nonneg_right hsum_a (by positivity)
          _ = (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by ring
          _ ≤ (n : ℝ) * Br * (L : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_right (hAB_drop.trans (mul_le_mul_of_nonneg_left hBr_τ (by positivity))) (by positivity)
          _ ≤ (n : ℝ) * Br * (30 * (L : ℝ) ^ (37 / 8 : ℝ)) := mul_le_mul_of_nonneg_left hL4_le (by positivity)
          _ = _ := by ring
      · push Not at hdrop
        by_cases hhi : L + 2 ≤ μ + ν
        · have hemp : ∀ a ∈ Ioc A (2 * A), (Ioc B (2 * B)).filter (fun b => a * b ≤ x) = ∅ := by
            intro a ha; rw [filter_eq_empty_iff]; intro b hb
            have h1 : A < a := (mem_Ioc.1 ha).1
            have h2 : B < b := (mem_Ioc.1 hb).1
            have hAB : 2 ^ L ≤ A * B := by
              simp only [A, B, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
            have : A * B < a * b := Nat.mul_lt_mul'' h1 h2
            omega
          have hz : ∑ a ∈ Ioc A (2 * A), (apr a : ℂ) * ∑ b ∈ (Ioc B (2 * B)).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b) = 0 := by
            apply sum_eq_zero; intro a ha; rw [hemp a ha]; simp
          rw [hz, norm_zero]; positivity
        · push Not at hhi
          -- Surviving box: `L - τ - 2 ≤ μ + ν ≤ L + 1`, `μ, ν ≥ uL + 1 ≥ 38*ρ`, `μ, ν ≤ L - uL < σ2`!
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
          have hapr2 : ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2 ≤ (A : ℝ) * (L : ℝ) ^ 3 := by
            calc _ ≤ ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 2 := by
                  apply sum_le_sum; intro a _; rw [Complex.norm_real]
                  exact pow_le_pow_left₀ (abs_nonneg _) (abs_apr_le_tauk2 U a) 2
              _ ≤ (A : ℝ) * (L : ℝ) ^ 3 := sum_tau_sq_Ioc_le hL200 (by omega) hμ.2
          have hapr4 : ∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 4 ≤ (A : ℝ) * (L : ℝ) ^ 15 := by
            calc _ ≤ ∑ a ∈ Ioc A (2 * A), ((tauk 2 a : ℝ)) ^ 4 := by
                  apply sum_le_sum; intro a _; rw [Complex.norm_real]
                  exact pow_le_pow_left₀ (abs_nonneg _) (abs_apr_le_tauk2 U a) 4
              _ ≤ (A : ℝ) * (L : ℝ) ^ 15 := sum_tau_pow_four_Ioc_le hL200 (by omega) hμ.2
          have hΛ2 : ∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2 ≤ 2 * (B : ℝ) * (L : ℝ) := by
            have heq : ∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2 = ∑ b ∈ Ioc B (2 * B), (Λ b : ℝ) ^ 2 := by
              apply sum_congr rfl; intro b _; rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            rw [heq]; exact sum_vonMangoldt_sq_Ioc_le (by omega) hν.2
          have hΛ4 : ∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 4 ≤ 2 * (B : ℝ) * (L : ℝ) ^ 3 := by
            calc ∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 4
                ≤ ∑ b ∈ Ioc B (2 * B), (L : ℝ) ^ 2 * ‖(Λ b : ℂ)‖ ^ 2 := by
                  apply sum_le_sum; intro b hb
                  have hb_le : b ≤ 2 ^ L := by
                    have h1 : b ≤ 2 * B := (mem_Ioc.1 hb).2
                    have h2 : 2 * B = 2 ^ ν := by simp only [B]; rw [← pow_succ', show ν - 1 + 1 = ν by omega]
                    exact h1.trans (by rw [h2]; exact Nat.pow_le_pow_right (by norm_num) hν.2)
                  have hLb : ‖(Λ b : ℂ)‖ ≤ (L : ℝ) := by
                    rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
                    exact vonMangoldt_le_L hb_le
                  have hsq : ‖(Λ b : ℂ)‖ ^ 2 ≤ (L : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hLb 2
                  have : ‖(Λ b : ℂ)‖ ^ 4 = ‖(Λ b : ℂ)‖ ^ 2 * ‖(Λ b : ℂ)‖ ^ 2 := by ring
                  rw [this]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
              _ = (L : ℝ) ^ 2 * ∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2 := (mul_sum _ _ _).symm
              _ ≤ (L : ℝ) ^ 2 * (2 * (B : ℝ) * (L : ℝ)) := mul_le_mul_of_nonneg_left hΛ2 (by positivity)
              _ = 2 * (B : ℝ) * (L : ℝ) ^ 3 := by ring
          by_cases hord : μ ≤ ν
          · have hBA2_p : (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2) * (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2) ≤
                4 * (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 := by
              calc (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2) * (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2)
                  ≤ (2 * (B : ℝ) * (L : ℝ)) * ((A : ℝ) * (L : ℝ) ^ 3) :=
                    mul_le_mul hΛ2 hapr2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
                _ = 2 * (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 := by ring
                _ ≤ 4 * (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 := by linarith [show (0 : ℝ) ≤ (B : ℝ) * (A : ℝ) * (L : ℝ) ^ 4 by positivity]
            have hBA4_p : (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2) ^ 2 * (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 4) ≤
                4 * (B : ℝ) ^ 2 * (A : ℝ) * (L : ℝ) ^ 17 := by
              have hΛ2sq : (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2) ^ 2 ≤ (2 * (B : ℝ) * (L : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hΛ2 2
              calc (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2) ^ 2 * (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 4)
                  ≤ (2 * (B : ℝ) * (L : ℝ)) ^ 2 * ((A : ℝ) * (L : ℝ) ^ 15) :=
                    mul_le_mul hΛ2sq hapr4 (sum_nonneg fun _ _ => by positivity) (by positivity)
                _ = 4 * (B : ℝ) ^ 2 * (A : ℝ) * (L : ℝ) ^ 17 := by ring
            have hbox' := typeII_box_ordered h17m L n τ ρ σ2 M μ ν x ϑ Fmax
              (fun a => (apr a : ℂ)) (fun b => (Λ b : ℂ))
              hL200 hn hρ24 hτ4 h2τ hord (by omega) (by omega) (by omega) (by omega) hE' hW2 hFmax0 hFmax hBA2_p hBA4_p
            exact hbox'.trans (mul_le_mul_of_nonneg_left hEII_le_Br (by positivity))
          · rw [bilinear_swap A B x (fun a => (apr a : ℂ)) (fun b => (Λ b : ℂ)) f]
            have hBA2_p : (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2) * (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2) ≤
                4 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by
              calc (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2) * (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 2)
                  ≤ ((A : ℝ) * (L : ℝ) ^ 3) * (2 * (B : ℝ) * (L : ℝ)) :=
                    mul_le_mul hapr2 hΛ2 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
                _ = 2 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by ring
                _ ≤ 4 * (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 := by linarith [show (0 : ℝ) ≤ (A : ℝ) * (B : ℝ) * (L : ℝ) ^ 4 by positivity]
            have hBA4_p : (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2) ^ 2 * (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 4) ≤
                4 * (A : ℝ) ^ 2 * (B : ℝ) * (L : ℝ) ^ 17 := by
              have hapr2sq : (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2) ^ 2 ≤ ((A : ℝ) * (L : ℝ) ^ 3) ^ 2 :=
                pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hapr2 2
              have hL917 : (L : ℝ) ^ 9 ≤ (L : ℝ) ^ 17 := pow_le_pow_right₀ hL1 (by norm_num)
              calc (∑ a ∈ Ioc A (2 * A), ‖(apr a : ℂ)‖ ^ 2) ^ 2 * (∑ b ∈ Ioc B (2 * B), ‖(Λ b : ℂ)‖ ^ 4)
                  ≤ ((A : ℝ) * (L : ℝ) ^ 3) ^ 2 * (2 * (B : ℝ) * (L : ℝ) ^ 3) :=
                    mul_le_mul hapr2sq hΛ4 (sum_nonneg fun _ _ => by positivity) (by positivity)
                _ = 2 * (A : ℝ) ^ 2 * (B : ℝ) * (L : ℝ) ^ 9 := by ring
                _ ≤ 2 * (A : ℝ) ^ 2 * (B : ℝ) * (L : ℝ) ^ 17 := mul_le_mul_of_nonneg_left hL917 (by positivity)
                _ ≤ 4 * (A : ℝ) ^ 2 * (B : ℝ) * (L : ℝ) ^ 17 := by linarith [show (0 : ℝ) ≤ (A : ℝ) ^ 2 * (B : ℝ) * (L : ℝ) ^ 17 by positivity]
            have hbox' := typeII_box_ordered h17m L n τ ρ σ2 M ν μ x ϑ Fmax
              (fun b => (Λ b : ℂ)) (fun a => (apr a : ℂ))
              hL200 hn hρ24 hτ4 h2τ (by omega) (by omega) (by omega) (by omega) (by omega) hE' hW2 hFmax0 hFmax hBA2_p hBA4_p
            exact hbox'.trans (mul_le_mul_of_nonneg_left hEII_le_Br (by positivity))
    -- Sum `hbox` over `μ, ν ∈ Icc (uL + 1) L` (each card ≤ L)
    calc ‖∑ μ ∈ Icc (uL + 1) L, ∑ ν ∈ Icc (uL + 1) L, _‖
        ≤ ∑ μ ∈ Icc (uL + 1) L, ∑ ν ∈ Icc (uL + 1) L, (30 * (n : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ) * Br) :=
          (norm_sum_le _ _).trans (sum_le_sum fun μ hμ => (norm_sum_le _ _).trans (sum_le_sum fun ν hν => hbox μ hμ ν hν))
      _ = ((Icc (uL + 1) L).card : ℝ) * ((Icc (uL + 1) L).card : ℝ) * (30 * (n : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ) * Br) := by
          simp_rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ (L : ℝ) * (L : ℝ) * (30 * (n : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ) * Br) := by
          have hc : ((Icc (uL + 1) L).card : ℝ) ≤ (L : ℝ) := by
            rw [Nat.card_Icc]; exact_mod_cast (by omega : L + 1 - (uL + 1) ≤ L)
          exact mul_le_mul_of_nonneg_right (mul_le_mul hc hc (by positivity) (by positivity)) (by positivity)
      _ = 30 * (n : ℝ) * ((L : ℝ) ^ (2 : ℝ) * (L : ℝ) ^ (37 / 8 : ℝ)) * Br := by
          rw [show (L : ℝ) ^ (2 : ℝ) = (L : ℝ) * (L : ℝ) by rw [Real.rpow_two]; ring]; ring
      _ = 30 * (n : ℝ) * (L : ℝ) ^ (53 / 8 : ℝ) * Br := by
          rw [← Real.rpow_add (by positivity)]; norm_num
  -- Combine all 5 pieces and absorb absolute constant into `L ^ (11 / 8)` (since `L ≥ 2^16`)!
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hP1' : ‖∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m‖ ≤ (n : ℝ) * (L : ℝ) ^ (53 / 8 : ℝ) * Br := by
    have hBr_E : (2 : ℝ) ^ (-(((L : ℝ) - σ2 - ρ - 2) / 4)) ≤ Br := by
      dsimp only [Br]; linarith [Real.exp_pos (-(c1 * M)),
        show (0 : ℝ) ≤ (2 : ℝ) ^ (-(c2 * ρ)) by positivity,
        show (0 : ℝ) ≤ (2 : ℝ) ^ (-(c2 * τ)) by positivity,
        show (0 : ℝ) ≤ Off0 ^ (1 / 4 : ℝ) by positivity]
    have hL_le : (L : ℝ) ≤ (L : ℝ) ^ (53 / 8 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (L : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    exact hP1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hL_le (by positivity)) hBr_E (by positivity) (by positivity))
  have hP2' : ‖∑ a ∈ Icc 1 U, ((moebius a : ℝ) : ℂ) * ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b)‖ ≤
      8192 * (n : ℝ) * (L : ℝ) ^ (53 / 8 : ℝ) * Br := by
    have hL3 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ (53 / 8 : ℝ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    exact hP2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL3 (by positivity)) hBr_nn)
  have hP3' : ‖∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)‖ ≤
      4096 * (n : ℝ) * (L : ℝ) ^ (53 / 8 : ℝ) * Br := by
    have hL2 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ (53 / 8 : ℝ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    exact hP3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (by positivity)) hBr_nn)
  -- `12351 * L^(53/8) ≤ L^8` for `L ≥ 2^16` (since `(2^16)^(11/8) = 2^22 = 4194304 ≥ 12351`)
  have habsorb : 12351 * (L : ℝ) ^ (53 / 8 : ℝ) ≤ (L : ℝ) ^ 8 := by
    have hL11 : (12351 : ℝ) ≤ (L : ℝ) ^ (11 / 8 : ℝ) := by
      have h1 : (2 : ℝ) ^ (16 : ℝ) ≤ (L : ℝ) := by
        rw [show (2 : ℝ) ^ (16 : ℝ) = ((2 ^ 16 : ℕ) : ℝ) by norm_num]
        exact_mod_cast hL
      calc (12351 : ℝ) ≤ (2 : ℝ) ^ (22 : ℝ) := by norm_num
        _ = ((2 : ℝ) ^ (16 : ℝ)) ^ (11 / 8 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (L : ℝ) ^ (11 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    calc 12351 * (L : ℝ) ^ (53 / 8 : ℝ)
        ≤ (L : ℝ) ^ (11 / 8 : ℝ) * (L : ℝ) ^ (53 / 8 : ℝ) := mul_le_mul_of_nonneg_right hL11 (by positivity)
      _ = (L : ℝ) ^ (8 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
      _ = (L : ℝ) ^ 8 := by norm_cast
  rw [hSk_eq, hVsplit]
  set T1 := ∑ m ∈ Icc 1 U, (Λ m : ℂ) * f m
  set T2 := ∑ a ∈ Icc 1 U, ((moebius a : ℝ) : ℂ) * ∑ b ∈ Icc 1 (x / a), (Real.log (b : ℝ) : ℂ) * f (a * b)
  set T3 := ∑ a ∈ Icc 1 U, (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)
  set T4 := ∑ a ∈ Ioc U (U ^ 2), (cGF a : ℂ) * ∑ b ∈ Icc 1 (x / a), f (a * b)
  set T5 := ∑ a ∈ Ioc U x, (apr a : ℂ) * ∑ b ∈ (Ioc U x).filter (fun b => a * b ≤ x), (Λ b : ℂ) * f (a * b)
  have htri : ‖T1 + T2 - T3 - T4 + T5‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ + ‖T4‖ + ‖T5‖ := by
    calc ‖T1 + T2 - T3 - T4 + T5‖
        ≤ ‖T1 + T2 - T3 - T4‖ + ‖T5‖ := norm_add_le _ _
      _ ≤ (‖T1 + T2 - T3‖ + ‖T4‖) + ‖T5‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ ((‖T1 + T2‖ + ‖T3‖) + ‖T4‖) + ‖T5‖ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ (((‖T1‖ + ‖T2‖) + ‖T3‖) + ‖T4‖) + ‖T5‖ := add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
      _ = _ := by ring
  calc ‖T1 + T2 - T3 - T4 + T5‖
      ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ + ‖T4‖ + ‖T5‖ := htri
    _ ≤ (n : ℝ) * (L : ℝ) ^ (53 / 8 : ℝ) * Br +
        8192 * (n : ℝ) * (L : ℝ) ^ (53 / 8 : ℝ) * Br +
        4096 * (n : ℝ) * (L : ℝ) ^ (53 / 8 : ℝ) * Br +
        32 * (n : ℝ) * (L : ℝ) ^ (53 / 8 : ℝ) * Br +
        30 * (n : ℝ) * (L : ℝ) ^ (53 / 8 : ℝ) * Br := by linarith [hP1', hP2', hP3', hP4, hP5]
    _ = (n : ℝ) * (12351 * (L : ℝ) ^ (53 / 8 : ℝ)) * Br := by ring
    _ ≤ (n : ℝ) * (L : ℝ) ^ 8 * Br :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habsorb (by positivity)) hBr_nn

/-- Unconditional explicit-threshold Input V at `L ≥ 2 ^ 16`. -/
theorem inputV_at_2pow16_uncond : InputVAt (2 ^ 16) :=
  inputV_at_2pow16 DigitSums.D8RowB2o.lemma17m

end DigitSums.D8Sec8InputV
