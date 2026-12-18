import DigitSums.H4P.HL.C_L1b
import DigitSums.H4P.HL.C_T7b

/-!
# Node L4.5 (Duet C): the analytic core of Step 5 (fourth moment, energy, Cauchy–Schwarz)

Blueprint node **L4.5** (paper v3, lines 490–503; `BLUEPRINT.md` §1d), Step 5 of
`lem:w-uniform-peluse`: "Applying Cauchy–Schwarz in `α` together with
`∫_𝕋 |ĥ(α)|⁴ dα = |J_i|³ ‖h‖_{U²(J_i)}⁴` and `|J_i| = 6M'` …", with
`‖K_{M'}‖_{L²(𝕋)} ≪_ψ (M')^{-1/2}`.

Parseval in residue classes (`1_{z≡v (q₀)} = q₀^{-1}∑_a e(a(z−v)/q₀)` and Parseval in
`v₂ mod q₀`) is Duet A's `H4P.HL.parseval_residue` (node T7a) and is not repeated.

Formalized here, for a finite trigonometric polynomial `ĥ(α) = ∑_{n∈s} a(n) e(nα)`, `s ⊆ ℕ`:
* `conv a s m = ∑_{n₁+n₂=m, nᵢ∈s} a(n₁)a(n₂)` and `sq_expSum`: `ĥ(α)² = ∑_m conv(m) e(mα)`;
* `fourth_moment` (**`∫|ĥ|⁴` = additive energy**):
  `∫_t^{t+1} |ĥ(α)|⁴ dα = ∑_m |∑_{n₁+n₂=m} a(n₁)a(n₂)|²`
  (this energy is the unnormalised `|J|³‖h‖_{U²(J)}⁴` of the paper);
* `energy_le`: `∑_m |conv(m)|² ≤ #s · (∑_n |a(n)|²)²`;
* `fourth_moment_le`: hence `∫|ĥ|⁴ ≤ #s (∑|a|²)²`; with `a(m) = M'^{-1} ψ(m/M')`,
  `|ψ| ≤ 1`, `#s ≤ 4M'+1` this is the paper's `‖K_{M'}‖²_{L²} ≪ (M')^{-1}`
  (`kernel_L2_le`, with `K = |ĥ|²`);
* `integral_mul_sq_le` (Cauchy–Schwarz on `[t, t+1]` for continuous functions):
  `(∫ f g)² ≤ (∫ f²)(∫ g²)`;
* `step5_cauchy_schwarz`: `(∫_t^{t+1} |ĥ|² K)² ≤ (∑_m |conv_a(m)|²) · ∫ K²` for continuous `K`.
-/

open Finset MeasureTheory

namespace DigitSums.H4P.HL.C

open H4P.SpecHL

/-- `conv a s m = ∑_{(n₁,n₂) ∈ s×s, n₁+n₂ = m} a(n₁) a(n₂)`. -/
noncomputable def conv (a : ℕ → ℂ) (s : Finset ℕ) (m : ℕ) : ℂ :=
  ∑ p ∈ (s ×ˢ s).filter (fun p => p.1 + p.2 = m), a p.1 * a p.2

/-- The sumset `s + s`. -/
def sumset (s : Finset ℕ) : Finset ℕ := (s ×ˢ s).image (fun p => p.1 + p.2)

/-- `ĥ(α)² = ∑_{m ∈ s+s} conv(m) e(mα)`. -/
theorem sq_expSum (a : ℕ → ℂ) (s : Finset ℕ) (α : ℝ) :
    (∑ n ∈ s, a n * e (n * α)) ^ 2 = ∑ m ∈ sumset s, conv a s m * e (m * α) := by
  rw [sq, sum_mul_sum, ← sum_product']
  have hmap : ∀ p ∈ s ×ˢ s, (fun p : ℕ × ℕ => p.1 + p.2) p ∈ sumset s :=
    fun p hp => mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl; intro m _
  rw [conv, sum_mul]
  apply sum_congr rfl; intro p hp
  have hpm : p.1 + p.2 = m := (mem_filter.mp hp).2
  have : e ((p.1 : ℝ) * α) * e ((p.2 : ℝ) * α) = e ((m : ℝ) * α) := by
    rw [← e_add, ← hpm]; push_cast; ring_nf
  rw [← this]; ring

/-- **L4.5, `∫|ĥ|⁴` is the additive energy.** -/
theorem fourth_moment (a : ℕ → ℂ) (s : Finset ℕ) (t : ℝ) :
    ∫ α in t..t + 1, ‖∑ n ∈ s, a n * e (n * α)‖ ^ 4 = ∑ m ∈ sumset s, ‖conv a s m‖ ^ 2 := by
  have h : ∀ α : ℝ, ‖∑ n ∈ s, a n * e (n * α)‖ ^ 4 =
      ‖∑ m ∈ sumset s, conv a s m * e (m * α)‖ ^ 2 := by
    intro α
    rw [← sq_expSum, norm_pow, ← pow_mul]
  simp_rw [h]
  exact parseval_torus (sumset s) (conv a s) t

/-- **L4.5, energy bound.** `∑_m |conv(m)|² ≤ #s (∑ |a|²)²`. -/
theorem energy_le (a : ℕ → ℂ) (s : Finset ℕ) :
    ∑ m ∈ sumset s, ‖conv a s m‖ ^ 2 ≤ (s.card : ℝ) * (∑ n ∈ s, ‖a n‖ ^ 2) ^ 2 := by
  set F : ℕ → Finset (ℕ × ℕ) := fun m => (s ×ˢ s).filter (fun p => p.1 + p.2 = m) with hF
  have hcard : ∀ m, ((F m).card : ℝ) ≤ s.card := by
    intro m
    have : (F m).card ≤ s.card := by
      apply card_le_card_of_injOn (fun p => p.1)
      · intro p hp
        exact (mem_product.mp (mem_filter.mp hp).1).1
      · intro p hp p' hp' hpp
        have h1 := (mem_filter.mp hp).2
        have h2 := (mem_filter.mp hp').2
        simp only at hpp
        ext
        · exact hpp
        · omega
    exact_mod_cast this
  have hterm : ∀ m, ‖conv a s m‖ ^ 2 ≤
      (s.card : ℝ) * ∑ p ∈ F m, (‖a p.1‖ ^ 2 * ‖a p.2‖ ^ 2) := by
    intro m
    have h1 : ‖conv a s m‖ ≤ ∑ p ∈ F m, ‖a p.1‖ * ‖a p.2‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply sum_congr rfl; intro p _; rw [norm_mul]
    calc ‖conv a s m‖ ^ 2 ≤ (∑ p ∈ F m, ‖a p.1‖ * ‖a p.2‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ ((F m).card : ℝ) * ∑ p ∈ F m, (‖a p.1‖ * ‖a p.2‖) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (s.card : ℝ) * ∑ p ∈ F m, (‖a p.1‖ ^ 2 * ‖a p.2‖ ^ 2) := by
          rw [show ∑ p ∈ F m, (‖a p.1‖ * ‖a p.2‖) ^ 2 =
            ∑ p ∈ F m, (‖a p.1‖ ^ 2 * ‖a p.2‖ ^ 2) from sum_congr rfl fun p _ => by ring]
          exact mul_le_mul_of_nonneg_right (hcard m) (sum_nonneg fun p _ => by positivity)
  refine (sum_le_sum fun m _ => hterm m).trans (le_of_eq ?_)
  rw [← mul_sum]
  congr 1
  have hmap : ∀ p ∈ s ×ˢ s, (fun p : ℕ × ℕ => p.1 + p.2) p ∈ sumset s :=
    fun p hp => mem_image_of_mem _ hp
  rw [hF]; simp only
  rw [sum_fiberwise_of_maps_to hmap (fun p => ‖a p.1‖ ^ 2 * ‖a p.2‖ ^ 2), sum_product,
    sq, sum_mul_sum]

/-- `∫|ĥ|⁴ ≤ #s (∑|a|²)²`. -/
theorem fourth_moment_le (a : ℕ → ℂ) (s : Finset ℕ) (t : ℝ) :
    ∫ α in t..t + 1, ‖∑ n ∈ s, a n * e (n * α)‖ ^ 4 ≤
      (s.card : ℝ) * (∑ n ∈ s, ‖a n‖ ^ 2) ^ 2 := by
  rw [fourth_moment]; exact energy_le a s

/-- **L4.5, `‖K_{M'}‖²_{L²} ≪ (M')^{-1}`.** If `|a(n)| ≤ A` on `s` and `#s ≤ R` then
`∫_t^{t+1} (|ĥ|²)² ≤ R³ A⁴`; for `K_{M'} = |M'^{-1}∑_m ψ(m/M') e(mα)|²` with `|ψ| ≤ 1`
supported in `[-2, 2]` (`A = 1/M'`, `R = 4M'+1`) this is `≤ (4M'+1)³/M'⁴ ≪ 1/M'`. -/
theorem kernel_L2_le (a : ℕ → ℂ) (s : Finset ℕ) (t A R : ℝ) (hA : ∀ n ∈ s, ‖a n‖ ≤ A)
    (hR : (s.card : ℝ) ≤ R) :
    ∫ α in t..t + 1, (‖∑ n ∈ s, a n * e (n * α)‖ ^ 2) ^ 2 ≤ R ^ 3 * A ^ 4 := by
  have h4 : ∀ α : ℝ, (‖∑ n ∈ s, a n * e (n * α)‖ ^ 2) ^ 2 = ‖∑ n ∈ s, a n * e (n * α)‖ ^ 4 := by
    intro α; ring
  simp_rw [h4]
  refine (fourth_moment_le a s t).trans ?_
  rcases s.eq_empty_or_nonempty with hs | hs
  · subst hs
    simp only [card_empty, Nat.cast_zero, zero_mul]
    have hR0 : 0 ≤ R := by simpa using hR
    have hA0 : 0 ≤ A ^ 4 := by positivity
    positivity
  obtain ⟨n0, hn0⟩ := hs
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA n0 hn0)
  have hc0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  have hsum : ∑ n ∈ s, ‖a n‖ ^ 2 ≤ R * A ^ 2 := by
    calc ∑ n ∈ s, ‖a n‖ ^ 2 ≤ ∑ _n ∈ s, A ^ 2 :=
          sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hA n hn) 2
      _ = (s.card : ℝ) * A ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ R * A ^ 2 := mul_le_mul_of_nonneg_right hR (by positivity)
  have hs0 : 0 ≤ ∑ n ∈ s, ‖a n‖ ^ 2 := sum_nonneg fun _ _ => by positivity
  calc (s.card : ℝ) * (∑ n ∈ s, ‖a n‖ ^ 2) ^ 2 ≤ R * (R * A ^ 2) ^ 2 :=
        mul_le_mul hR (pow_le_pow_left₀ hs0 hsum 2) (by positivity) (hc0.trans hR)
    _ = R ^ 3 * A ^ 4 := by ring

/-- Cauchy–Schwarz on `[t, t+1]` for continuous real functions: `(∫ fg)² ≤ (∫ f²)(∫ g²)`. -/
theorem integral_mul_sq_le (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    (∫ α in t..t + 1, f α * g α) ^ 2 ≤
      (∫ α in t..t + 1, f α ^ 2) * ∫ α in t..t + 1, g α ^ 2 := by
  set a := ∫ α in t..t + 1, f α ^ 2
  set b := ∫ α in t..t + 1, f α * g α
  set c := ∫ α in t..t + 1, g α ^ 2
  have hq : ∀ x : ℝ, 0 ≤ a * (x * x) + (-2 * b) * x + c := by
    intro x
    have h0 : 0 ≤ ∫ α in t..t + 1, (x * f α - g α) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
    have hexp : ∫ α in t..t + 1, (x * f α - g α) ^ 2 = a * (x * x) + (-2 * b) * x + c := by
      have e1 : ∀ α, (x * f α - g α) ^ 2 = (x * x) * f α ^ 2 + ((-2 * x) * (f α * g α) + g α ^ 2) := by
        intro α; ring
      simp_rw [e1]
      have i1 : IntervalIntegrable (fun α => (x * x) * f α ^ 2) volume t (t + 1) :=
        (continuous_const.mul (hf.pow 2)).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun α => (-2 * x) * (f α * g α)) volume t (t + 1) :=
        (continuous_const.mul (hf.mul hg)).intervalIntegrable _ _
      have i3 : IntervalIntegrable (fun α => g α ^ 2) volume t (t + 1) :=
        (hg.pow 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_add i1 (i2.add i3), intervalIntegral.integral_add i2 i3,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [← hexp]; exact h0
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith

/-- **L4.5, Cauchy–Schwarz against the kernel.** For a continuous `K`,
`(∫_t^{t+1} |ĥ(α)|² K(α) dα)² ≤ (∑_m |conv_a(m)|²) · ∫_t^{t+1} K²`, i.e. the paper's
`∫|ĥ|² K ≤ (|J|³‖h‖_{U²}⁴)^{1/2} ‖K‖_{L²}`. -/
theorem step5_cauchy_schwarz (a : ℕ → ℂ) (s : Finset ℕ) (K : ℝ → ℝ) (hK : Continuous K)
    (t : ℝ) :
    (∫ α in t..t + 1, ‖∑ n ∈ s, a n * e (n * α)‖ ^ 2 * K α) ^ 2 ≤
      (∑ m ∈ sumset s, ‖conv a s m‖ ^ 2) * ∫ α in t..t + 1, K α ^ 2 := by
  have hc : Continuous (fun α : ℝ => ‖∑ n ∈ s, a n * e (n * α)‖ ^ 2) := by
    apply Continuous.pow; apply Continuous.norm
    exact continuous_finsetSum _ (fun n _ =>
      continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id)))
  refine (integral_mul_sq_le _ K hc hK t).trans (le_of_eq ?_)
  congr 1
  rw [← fourth_moment a s t]
  apply intervalIntegral.integral_congr; intro α _; simp only; ring

end DigitSums.H4P.HL.C

#print axioms DigitSums.H4P.HL.C.sq_expSum
#print axioms DigitSums.H4P.HL.C.fourth_moment
#print axioms DigitSums.H4P.HL.C.energy_le
#print axioms DigitSums.H4P.HL.C.fourth_moment_le
#print axioms DigitSums.H4P.HL.C.kernel_L2_le
#print axioms DigitSums.H4P.HL.C.integral_mul_sq_le
#print axioms DigitSums.H4P.HL.C.step5_cauchy_schwarz
