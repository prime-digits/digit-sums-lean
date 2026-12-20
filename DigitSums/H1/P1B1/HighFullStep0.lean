import Mathlib
import DigitSums.H1.App1219.HighFullRepaired

/-!
# prop:high-full Step 0: direct sums (Duet E, thread p1b1, 20 Dec 2026)

Paper 1 (v4.2, prop:high-full, Step 0): "Removing `(m,q) > 1` from `∑_{(m,q)=1} Λ(m)E(m)` costs
`O(M₀ n²)`, and the remaining `q = 1` sum is bounded by Proposition prop:sampler; multiplying by
`∑_{q∼Q} |λ_q|/φ(q) ≪ n^{2C₀+1}` preserves the target bound. It therefore suffices to bound the
direct sum `ℰ₁(Q) = ∑_q c_q ∑_{m ∈ I, m ≡ a_q (q)} Λ(m)E(m)`."

* `delta_split`: `Δ_{f,E}(I;q,a) = ∑_{m≡a} fE − φ(q)⁻¹ ∑_{m∈I} fE + φ(q)⁻¹ ∑_{m∈I,(m,q)>1} fE`.
* `nonunit_vonMangoldt_le`: for `I ⊆ [1, X]`, `∑_{m∈I, (m,q)>1} Λ(m) ≤ ⌊log₂ X⌋ log q`.
* `high_full_step0`: `|∑_q λ_q Δ_E(I;q,a_q)| ≤ |ℰ₁| + (∑_q |λ_q|/φ(q)) |∑_{m∈I} Λ E|
  + M₀ ⌊log₂ X⌋ ∑_q |λ_q| log q/φ(q)` when `|E| ≤ M₀` on `I`.

This also records how the main term `φ(q)⁻¹ ∑_{(m,q)=1}` enters: through the single `q = 1` sum,
not through the Type I boxes (Q11751's `hTypeI_eq` leaves it inside the box sum).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.HighFullStep0

open scoped BigOperators
open Real Finset
open DigitSums.H1.Q11751.HighFullRepaired

/-- The unit-centred discrepancy split into the progression sum, the full (`q = 1`) sum and the
non-unit correction. -/
theorem delta_split (f F : ℕ → ℂ) (I : Finset ℕ) (q a : ℕ) :
    Delta_gen f F I q a =
      (∑ m ∈ I.filter (fun m => m % q = a % q), f m * F m) -
        ((q.totient : ℂ))⁻¹ * (∑ m ∈ I, f m * F m) +
        ((q.totient : ℂ))⁻¹ * ∑ m ∈ I.filter (fun m => ¬ Nat.Coprime m q), f m * F m := by
  unfold Delta_gen
  rw [← sum_filter_add_sum_filter_not I (fun m => Nat.Coprime m q)]
  ring

/-- Prime powers sharing a factor with `q` carry little `Λ`-mass. -/
theorem nonunit_vonMangoldt_le {I : Finset ℕ} {X q : ℕ} (hI : I ⊆ Icc 1 X) (hq : 1 ≤ q) :
    ∑ m ∈ I.filter (fun m => ¬ Nat.Coprime m q), ArithmeticFunction.vonMangoldt m ≤
      (Nat.log 2 X : ℝ) * Real.log q := by
  classical
  have hsplit : ∑ m ∈ I.filter (fun m => ¬ Nat.Coprime m q), ArithmeticFunction.vonMangoldt m =
      ∑ m ∈ (I.filter (fun m => ¬ Nat.Coprime m q)).filter (fun m => IsPrimePow m),
        Real.log (m.minFac) := by
    rw [sum_filter (s := I.filter (fun m => ¬ Nat.Coprime m q))]
    refine sum_congr rfl fun m _ => ?_
    rw [ArithmeticFunction.vonMangoldt_apply]
  rw [hsplit]
  set S := (I.filter (fun m => ¬ Nat.Coprime m q)).filter (fun m => IsPrimePow m) with hSdef
  have hmaps : ∀ m ∈ S, m.minFac ∈ q.primeFactors := by
    intro m hm
    rw [hSdef, mem_filter, mem_filter] at hm
    obtain ⟨⟨_, hnc⟩, hpp⟩ := hm
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    rw [Nat.Prime.pow_minFac hp hk.ne']
    refine Nat.mem_primeFactors.2 ⟨hp, ?_, by omega⟩
    by_contra hnd
    exact hnc (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd))
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ p ∈ q.primeFactors,
      ∑ m ∈ S.filter (fun m => m.minFac = p), Real.log (m.minFac) ≤
        (Nat.log 2 X : ℝ) * Real.log p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hsub : S.filter (fun m => m.minFac = p) ⊆ (Icc 1 (Nat.log 2 X)).image (fun k => p ^ k) := by
      intro m hm
      rw [mem_filter, hSdef, mem_filter, mem_filter] at hm
      obtain ⟨⟨⟨hmI, _⟩, hpp'⟩, hmin⟩ := hm
      obtain ⟨p', k, hp', hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp'
      rw [Nat.Prime.pow_minFac hp' hk.ne'] at hmin
      subst hmin
      refine mem_image.2 ⟨k, mem_Icc.2 ⟨hk, ?_⟩, rfl⟩
      have hX : p' ^ k ≤ X := (mem_Icc.1 (hI hmI)).2
      have h2 : 2 ^ k ≤ X := le_trans (Nat.pow_le_pow_left hp'.two_le k) hX
      exact Nat.le_log_of_pow_le (by norm_num) h2
    have hcard : (S.filter (fun m => m.minFac = p)).card ≤ Nat.log 2 X :=
      (card_le_card hsub).trans (card_image_le.trans (by simp))
    calc ∑ m ∈ S.filter (fun m => m.minFac = p), Real.log (m.minFac)
        = ∑ m ∈ S.filter (fun m => m.minFac = p), Real.log p :=
          sum_congr rfl fun m hm => by rw [(mem_filter.1 hm).2]
      _ = ((S.filter (fun m => m.minFac = p)).card : ℝ) * Real.log p := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (Nat.log 2 X : ℝ) * Real.log p := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          exact Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
  calc ∑ p ∈ q.primeFactors, ∑ m ∈ S.filter (fun m => m.minFac = p), Real.log (m.minFac)
      ≤ ∑ p ∈ q.primeFactors, (Nat.log 2 X : ℝ) * Real.log p := sum_le_sum hfib
    _ = (Nat.log 2 X : ℝ) * Real.log (∏ p ∈ q.primeFactors, p : ℕ) := by
        rw [← mul_sum, Nat.cast_prod, Real.log_prod]
        intro p hp; exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    _ ≤ (Nat.log 2 X : ℝ) * Real.log q := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply Real.log_le_log
        · exact_mod_cast Nat.pos_of_ne_zero (prod_ne_zero_iff.2 fun p hp =>
            (Nat.prime_of_mem_primeFactors hp).ne_zero)
        · exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)

/-- **Step 0 of prop:high-full.** -/
theorem high_full_step0 (E : ℕ → ℂ) (I : Finset ℕ) {X : ℕ} (hI : I ⊆ Icc 1 X) {M0 : ℝ}
    (hM0 : 0 ≤ M0) (hE : ∀ m ∈ I, ‖E m‖ ≤ M0) (Qset : Finset ℕ) (hQ : ∀ q ∈ Qset, 1 ≤ q)
    (lam : ℕ → ℂ) (a_q : ℕ → ℕ) :
    ‖∑ q ∈ Qset, lam q * Delta_Lambda E I q (a_q q)‖ ≤
      ‖∑ q ∈ Qset, lam q * ∑ m ∈ I.filter (fun m => m % q = a_q q % q),
          (ArithmeticFunction.vonMangoldt m : ℂ) * E m‖ +
        (∑ q ∈ Qset, ‖lam q‖ / (q.totient : ℝ)) *
          ‖∑ m ∈ I, (ArithmeticFunction.vonMangoldt m : ℂ) * E m‖ +
        M0 * (Nat.log 2 X : ℝ) * ∑ q ∈ Qset, ‖lam q‖ * Real.log q / (q.totient : ℝ) := by
  set Λc : ℕ → ℂ := fun m => (ArithmeticFunction.vonMangoldt m : ℂ)
  set P := ∑ q ∈ Qset, lam q * ∑ m ∈ I.filter (fun m => m % q = a_q q % q), Λc m * E m
  set S1 := ∑ m ∈ I, Λc m * E m
  have hsplit : ∑ q ∈ Qset, lam q * Delta_Lambda E I q (a_q q) =
      P - (∑ q ∈ Qset, lam q * ((q.totient : ℂ))⁻¹) * S1 +
        ∑ q ∈ Qset, lam q * (((q.totient : ℂ))⁻¹ *
          ∑ m ∈ I.filter (fun m => ¬ Nat.Coprime m q), Λc m * E m) := by
    simp only [Delta_Lambda]
    rw [sum_congr rfl fun q _ => by rw [delta_split]]
    simp only [P, S1, Λc, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, sum_mul]
    congr 1; congr 1; refine sum_congr rfl fun q _ => by ring
  rw [hsplit]
  have hnu : ∀ q ∈ Qset, ‖∑ m ∈ I.filter (fun m => ¬ Nat.Coprime m q), Λc m * E m‖ ≤
      M0 * ((Nat.log 2 X : ℝ) * Real.log q) := by
    intro q hq
    calc ‖∑ m ∈ I.filter (fun m => ¬ Nat.Coprime m q), Λc m * E m‖
        ≤ ∑ m ∈ I.filter (fun m => ¬ Nat.Coprime m q), ‖Λc m * E m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ I.filter (fun m => ¬ Nat.Coprime m q), M0 * ArithmeticFunction.vonMangoldt m := by
          refine sum_le_sum fun m hm => ?_
          rw [norm_mul]
          have hΛ : ‖Λc m‖ = ArithmeticFunction.vonMangoldt m := by
            simp only [Λc, Complex.norm_real, Real.norm_eq_abs]
            exact abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg
          rw [hΛ, mul_comm]
          exact mul_le_mul_of_nonneg_right (hE m (mem_filter.1 hm).1)
            ArithmeticFunction.vonMangoldt_nonneg
      _ = M0 * ∑ m ∈ I.filter (fun m => ¬ Nat.Coprime m q), ArithmeticFunction.vonMangoldt m := by
          rw [mul_sum]
      _ ≤ M0 * ((Nat.log 2 X : ℝ) * Real.log q) :=
          mul_le_mul_of_nonneg_left (nonunit_vonMangoldt_le hI (hQ q hq)) hM0
  have hT2 : ‖(∑ q ∈ Qset, lam q * ((q.totient : ℂ))⁻¹) * S1‖ ≤
      (∑ q ∈ Qset, ‖lam q‖ / (q.totient : ℝ)) * ‖S1‖ := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun q _ => ?_))
    rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_mul_inv]
  have hT3 : ‖∑ q ∈ Qset, lam q * (((q.totient : ℂ))⁻¹ *
        ∑ m ∈ I.filter (fun m => ¬ Nat.Coprime m q), Λc m * E m)‖ ≤
      M0 * (Nat.log 2 X : ℝ) * ∑ q ∈ Qset, ‖lam q‖ * Real.log q / (q.totient : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    have htot : (0 : ℝ) ≤ ((q.totient : ℕ) : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    calc ‖lam q‖ * (((q.totient : ℕ) : ℝ)⁻¹ *
          ‖∑ m ∈ I.filter (fun m => ¬ Nat.Coprime m q), Λc m * E m‖)
        ≤ ‖lam q‖ * (((q.totient : ℕ) : ℝ)⁻¹ * (M0 * ((Nat.log 2 X : ℝ) * Real.log q))) := by
          gcongr; exact hnu q hq
      _ = M0 * (Nat.log 2 X : ℝ) * (‖lam q‖ * Real.log q / (q.totient : ℝ)) := by
          rw [div_eq_mul_inv]; ring
  calc ‖P - (∑ q ∈ Qset, lam q * ((q.totient : ℂ))⁻¹) * S1 + ∑ q ∈ Qset, lam q *
        (((q.totient : ℂ))⁻¹ * ∑ m ∈ I.filter (fun m => ¬ Nat.Coprime m q), Λc m * E m)‖
      ≤ ‖P‖ + ‖(∑ q ∈ Qset, lam q * ((q.totient : ℂ))⁻¹) * S1‖ + ‖∑ q ∈ Qset, lam q *
        (((q.totient : ℂ))⁻¹ * ∑ m ∈ I.filter (fun m => ¬ Nat.Coprime m q), Λc m * E m)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by linarith

end DigitSums.H1.P1B1.HighFullStep0

#print axioms DigitSums.H1.P1B1.HighFullStep0.delta_split
#print axioms DigitSums.H1.P1B1.HighFullStep0.nonunit_vonMangoldt_le
#print axioms DigitSums.H1.P1B1.HighFullStep0.high_full_step0
