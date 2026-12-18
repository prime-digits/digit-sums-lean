import Mathlib
import DigitSums.H1A.VaughanEngine
/-!
# The Vaughan engine (Q9117 persist round, NEXT-ATTACK Target B step 2)

Unconditional reduction of a von Mangoldt sum against an arbitrary weight `E` to
* the small-prime part, bounded trivially by `M₀ · U · log U`;
* Type I column sums `∑_{b : ab ∈ S} E(ab)` and `∑_{b : ab ∈ S} log b · E(ab)` for `a ≤ U V`;
* one Type II bilinear form `∑_{a > U} Λ(a) ∑_b (μ_{>V} * 1)(b) E(ab)`.

`vaughan_engine`: if every Type I column (`a ≤ UV`) has norm `≤ τ₁` and the Type II form has
norm `≤ τ₂`, then `‖∑_{m∈S} Λ(m)E(m)‖ ≤ M₀ U log U + τ₁ (V + U V log(UV)) + τ₂`.
This is the skeleton of both open nodes of Paper 1 v2 `thm:main` (sampler, ll. 336–362; one-letter
estimate, ll. 830–850) with the arithmetic bookkeeping done.
-/

namespace H1AVaughan

open Finset ArithmeticFunction
open scoped BigOperators

noncomputable section

theorem muLe_eq_zero {V a : ℕ} (h : V < a) : muLe V a = 0 := by
  show (if a ≤ V then ((ArithmeticFunction.moebius a : ℤ) : ℝ) else 0) = 0
  rw [if_neg (by omega)]

theorem abs_muLe_le_one (V a : ℕ) : |muLe V a| ≤ 1 := by
  show |(if a ≤ V then ((ArithmeticFunction.moebius a : ℤ) : ℝ) else 0)| ≤ 1
  split_ifs
  · exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp

theorem lamLe_nonneg (U e : ℕ) : 0 ≤ lamLe U e := by
  show 0 ≤ (if e ≤ U then ArithmeticFunction.vonMangoldt e else 0)
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem lamLe_le (U e : ℕ) : lamLe U e ≤ ArithmeticFunction.vonMangoldt e := by
  show (if e ≤ U then ArithmeticFunction.vonMangoldt e else 0) ≤ _
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

theorem lamLe_eq_zero {U e : ℕ} (h : U < e) : lamLe U e = 0 := by
  show (if e ≤ U then ArithmeticFunction.vonMangoldt e else 0) = 0
  rw [if_neg (by omega)]

/-- `|(μ_{≤V} * Λ_{≤U})(a)| ≤ log a`. -/
theorem abs_muLe_lamLe_le (U V a : ℕ) : |(muLe V * lamLe U) a| ≤ Real.log a := by
  rw [ArithmeticFunction.mul_apply]
  calc |∑ x ∈ a.divisorsAntidiagonal, muLe V x.1 * lamLe U x.2|
      ≤ ∑ x ∈ a.divisorsAntidiagonal, |muLe V x.1 * lamLe U x.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ a.divisorsAntidiagonal, ArithmeticFunction.vonMangoldt x.2 := by
        refine sum_le_sum fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (lamLe_nonneg U x.2)]
        calc |muLe V x.1| * lamLe U x.2 ≤ 1 * lamLe U x.2 :=
              mul_le_mul_of_nonneg_right (abs_muLe_le_one V x.1) (lamLe_nonneg U x.2)
          _ ≤ ArithmeticFunction.vonMangoldt x.2 := by rw [one_mul]; exact lamLe_le U x.2
    _ = ∑ i ∈ a.divisors, ArithmeticFunction.vonMangoldt i := by
        exact Nat.sum_divisorsAntidiagonal' (f := fun _ e => ArithmeticFunction.vonMangoldt e)
    _ = Real.log a := ArithmeticFunction.vonMangoldt_sum

/-- `(μ_{≤V} * Λ_{≤U})(a) = 0` for `a > U V`. -/
theorem muLe_lamLe_eq_zero {U V a : ℕ} (h : U * V < a) : (muLe V * lamLe U) a = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun x hx => ?_
  have hx' := (Nat.mem_divisorsAntidiagonal.mp hx).1
  by_cases h1 : V < x.1
  · rw [muLe_eq_zero h1, zero_mul]
  · by_cases h2 : U < x.2
    · rw [lamLe_eq_zero h2, mul_zero]
    · exfalso
      have : x.1 * x.2 ≤ V * U := Nat.mul_le_mul (by omega) (by omega)
      rw [hx'] at this; rw [Nat.mul_comm] at h; omega

/-- **The Vaughan engine.** -/
theorem vaughan_engine (U V N : ℕ) (hU : 1 ≤ U) (E : ℕ → ℂ) (S : Finset ℕ)
    (hS : ∀ m ∈ S, 1 ≤ m ∧ m ≤ N) (M₀ τ₁ τ₂ : ℝ) (hM₀ : 0 ≤ M₀) (hτ₁ : 0 ≤ τ₁)
    (hE : ∀ m ∈ S, ‖E m‖ ≤ M₀)
    (hI₁ : ∀ a ∈ Icc 1 N, a ≤ V →
      ‖∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
        ((ArithmeticFunction.log b : ℝ) : ℂ) * E (a * b)‖ ≤ τ₁)
    (hI₂ : ∀ a ∈ Icc 1 N, a ≤ U * V →
      ‖∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
        (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) * E (a * b)‖ ≤ τ₁)
    (hII : ‖∑ a ∈ Icc 1 N, ((lamGt U a : ℝ) : ℂ) *
          ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
            (((muGt V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ) *
              E (a * b)‖ ≤ τ₂) :
    ‖∑ m ∈ S, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E m‖ ≤
      M₀ * U * Real.log U + τ₁ * (V + U * V * Real.log (U * V)) + τ₂ := by
  refine le_trans (vaughan_triangle U V E S N hS) ?_
  -- small primes
  have hA : ‖∑ m ∈ S, ((lamLe U m : ℝ) : ℂ) * E m‖ ≤ M₀ * U * Real.log U := by
    have hlogU : 0 ≤ Real.log U := Real.log_nonneg (by exact_mod_cast hU)
    calc ‖∑ m ∈ S, ((lamLe U m : ℝ) : ℂ) * E m‖
        ≤ ∑ m ∈ S, ‖((lamLe U m : ℝ) : ℂ) * E m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ (range (U + 1)).filter (fun m => m ∈ S), M₀ * Real.log U := by
          rw [← sum_filter_add_sum_filter_not S (fun m => m ≤ U)]
          have hz : ∑ m ∈ S.filter (fun m => ¬ m ≤ U), ‖((lamLe U m : ℝ) : ℂ) * E m‖ = 0 :=
            sum_eq_zero fun m hm => by
              rw [lamLe_eq_zero (by have := (mem_filter.mp hm).2; omega)]; simp
          rw [hz, add_zero]
          have hset : S.filter (fun m => m ≤ U) = (range (U + 1)).filter (fun m => m ∈ S) := by
            ext m; simp only [mem_filter, mem_range]; constructor
            · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
            · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
          rw [hset]
          refine sum_le_sum fun m hm => ?_
          have hmS := (mem_filter.mp hm).2
          have hmU : m ≤ U := by have := (mem_filter.mp hm).1; rw [mem_range] at this; omega
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lamLe_nonneg U m), mul_comm]
          refine mul_le_mul (hE m hmS) ?_ (lamLe_nonneg U m) hM₀
          calc lamLe U m ≤ ArithmeticFunction.vonMangoldt m := lamLe_le U m
            _ ≤ Real.log m := ArithmeticFunction.vonMangoldt_le_log
            _ ≤ Real.log U := by
                rcases Nat.eq_zero_or_pos m with h0 | hpos
                · rw [h0]; simp; exact hlogU
                · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hmU)
      _ ≤ ∑ _m ∈ Icc 1 U, M₀ * Real.log U := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro m hm
            have hmS := (mem_filter.mp hm).2
            have hmU := (mem_filter.mp hm).1; rw [mem_range] at hmU
            exact mem_Icc.mpr ⟨(hS m hmS).1, by omega⟩
          · intro _ _ _; exact mul_nonneg hM₀ hlogU
      _ = M₀ * U * Real.log U := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
  -- Type I₁: a ≤ V
  have hB : ∑ a ∈ Icc 1 N, |muLe V a| *
        ‖∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
          ((ArithmeticFunction.log b : ℝ) : ℂ) * E (a * b)‖ ≤ τ₁ * V := by
    calc _ ≤ ∑ a ∈ (Icc 1 N).filter (fun a => a ≤ V), τ₁ := by
          rw [← sum_filter_add_sum_filter_not (Icc 1 N) (fun a => a ≤ V)]
          have hz : ∑ a ∈ (Icc 1 N).filter (fun a => ¬ a ≤ V), |muLe V a| *
              ‖∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
                ((ArithmeticFunction.log b : ℝ) : ℂ) * E (a * b)‖ = 0 :=
            sum_eq_zero fun a ha => by
              rw [muLe_eq_zero (by have := (mem_filter.mp ha).2; omega)]; simp
          rw [hz, add_zero]
          refine sum_le_sum fun a ha => ?_
          have ha' := mem_filter.mp ha
          calc |muLe V a| * _ ≤ 1 * τ₁ :=
                mul_le_mul (abs_muLe_le_one V a) (hI₁ a ha'.1 ha'.2) (norm_nonneg _) zero_le_one
            _ = τ₁ := one_mul _
      _ ≤ ∑ _a ∈ Icc 1 V, τ₁ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro a ha; have ha' := mem_filter.mp ha
            exact mem_Icc.mpr ⟨(mem_Icc.mp ha'.1).1, ha'.2⟩
          · intro _ _ _; exact hτ₁
      _ = τ₁ * V := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
  -- Type I₂: a ≤ U V, coefficient ≤ log a ≤ log(UV)
  have hC : ∑ a ∈ Icc 1 N, |(muLe V * lamLe U) a| *
        ‖∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
          (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) * E (a * b)‖ ≤
        τ₁ * (U * V * Real.log (U * V)) := by
    have hlogUV : 0 ≤ Real.log ((U : ℝ) * V) := by
      rcases Nat.eq_zero_or_pos V with h0 | hpos
      · rw [h0]; simp
      · exact Real.log_nonneg (by
          have : (1 : ℝ) ≤ U := by exact_mod_cast hU
          have : (1 : ℝ) ≤ V := by exact_mod_cast hpos
          nlinarith)
    calc _ ≤ ∑ a ∈ (Icc 1 N).filter (fun a => a ≤ U * V), Real.log (U * V) * τ₁ := by
          rw [← sum_filter_add_sum_filter_not (Icc 1 N) (fun a => a ≤ U * V)]
          have hz : ∑ a ∈ (Icc 1 N).filter (fun a => ¬ a ≤ U * V), |(muLe V * lamLe U) a| *
              ‖∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ S),
                (((ArithmeticFunction.zeta : ArithmeticFunction ℝ) b : ℝ) : ℂ) * E (a * b)‖ = 0 :=
            sum_eq_zero fun a ha => by
              rw [muLe_lamLe_eq_zero (by have := (mem_filter.mp ha).2; omega)]; simp
          rw [hz, add_zero]
          refine sum_le_sum fun a ha => ?_
          have ha' := mem_filter.mp ha
          have h1a : 1 ≤ a := (mem_Icc.mp ha'.1).1
          refine mul_le_mul ?_ (hI₂ a ha'.1 ha'.2) (norm_nonneg _) hlogUV
          calc |(muLe V * lamLe U) a| ≤ Real.log a := abs_muLe_lamLe_le U V a
            _ ≤ Real.log (U * V) := Real.log_le_log (by exact_mod_cast h1a)
                (by exact_mod_cast ha'.2)
      _ ≤ ∑ _a ∈ Icc 1 (U * V), Real.log (U * V) * τ₁ := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro a ha; have ha' := mem_filter.mp ha
            exact mem_Icc.mpr ⟨(mem_Icc.mp ha'.1).1, ha'.2⟩
          · intro _ _ _; exact mul_nonneg hlogUV hτ₁
      _ = τ₁ * (U * V * Real.log (U * V)) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
  nlinarith [hA, hB, hC, hII]

end

end H1AVaughan

#print axioms H1AVaughan.vaughan_engine
