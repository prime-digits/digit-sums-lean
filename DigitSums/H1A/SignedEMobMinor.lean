import Mathlib
import DigitSums.H1A.SignedEMobId
import DigitSums.H1A.LetterRedMinorE
/-!
# Signed minor arcs for `μ`: Type II and the `τ`-weighted Type I (`SignedEMobMinor`)

Ingredients of `SignedMinorAPBound weightMob` (v4.3 ll. 1012–1077), on a progression
`m ≡ x (q)` in `[X, X + Y)`:

* `typeII_total_mob`: the Type II term `muGt R ⋆ (muGt R ⋆ ζ)` of `mob_identity`, the proof of
  `LetterRed.typeII_total` with `Λ_{>R}` replaced by `μ_{>R}` (`|μ_{>R}|² ≤ 1 ≤ log² K` on the
  blocks that occur, `K > R ≥ 3`);
* `tau_sq_inv_sum`: `Σ_{a ≤ M} τ(a)²/a ≤ 2 (log₂ M + 1) H(2M)³` (dyadic, from
  `H1ADivisor.divisor_sq_sum`);
* `tau_typeI`: the `τ`-weighted Type I sum by Cauchy–Schwarz (v4.3: "majorized by `τ₃`, second
  moment `O(A log⁸ X)`"): `Σ_{a ≤ M} τ(a) F(a) ≤ √((Y' T + 3 M H(M)³) · S)` where `S` is the
  unweighted bound of `LetterRed.typeI_sum` and `F ≤ kern(Y'/a + 3, ‖aα‖)`.
-/

namespace SignedE

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler ComplexConjugate
  H1AVaughan H1ADivisor LetterRed
open scoped BigOperators

noncomputable section

lemma one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

lemma muGt_sq_sum_le {R K : ℕ} (hR3 : 3 ≤ R) (hRK : R < K) :
    ∑ a ∈ Icc 1 K, ‖((muGt R a : ℝ) : ℂ)‖ ^ 2 ≤ (K : ℝ) * Real.log K ^ 2 := by
  have hlog : 1 ≤ Real.log K := by
    have : Real.log 3 ≤ Real.log K :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ K by omega))
    linarith [one_lt_log_three]
  have h1 : ∀ a ∈ Icc 1 K, ‖((muGt R a : ℝ) : ℂ)‖ ^ 2 ≤ Real.log K ^ 2 := by
    intro a _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h := abs_muGt_le_one R a
    have : muGt R a ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (muGt R a)]
    nlinarith
  refine le_trans (sum_le_sum h1) ?_
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp

theorem typeII_total_mob {N X Y q x R : ℕ} (hR3 : 3 ≤ R) (hN1 : 1 ≤ N) (hX : 1 ≤ X) (hNX : N ≤ 4 * X)
    (hXY : X + Y ≤ N) (hq : 1 ≤ q) (hx : Nat.Coprime x q) (θ : ℝ) (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v)
    (hcop : IsCoprime a₀ (v : ℤ)) (happ : |(q : ℝ) ^ 2 * θ - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) :
    ‖∑ a ∈ Icc 1 N, ((muGt R a : ℝ) : ℂ) *
        ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ apS X Y q x),
          (((muGt R * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ) *
            eC (θ * ((a * b : ℕ) : ℝ))‖ ≤
      ∑ j ∈ range (Nat.log 2 N + 1),
        (if R < 2 * 2 ^ j ∧ R < N / 2 ^ j then
          Real.sqrt (((N / 2 ^ j : ℕ) : ℝ) * Real.log ((N / 2 ^ j : ℕ) : ℝ) ^ 2 *
            (((2 * 2 ^ j : ℕ) : ℝ) * Hs (2 * 2 ^ j) ^ 3) * bracketII N Y q (2 ^ j) v)
        else 0) := by
  set α : ℕ → ℂ := fun a => ((muGt R a : ℝ) : ℂ)
  set β : ℕ → ℂ := fun b =>
    (((muGt R * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b : ℝ) : ℂ)
  have hinner : ∀ a ∈ Icc 1 N,
      ∑ b ∈ (Icc 1 N).filter (fun b => a * b ∈ apS X Y q x), β b * eC (θ * ((a * b : ℕ) : ℝ)) =
        ∑ b ∈ Icc 1 N, β b * Fs X Y q x θ (a * b) := by
    intro a _
    rw [sum_filter]
    refine sum_congr rfl fun b _ => ?_
    unfold Fs; split_ifs <;> simp
  rw [sum_congr rfl fun a ha => by rw [hinner a ha]]
  have hsplit : ∑ a ∈ Icc 1 N, α a * ∑ b ∈ Icc 1 N, β b * Fs X Y q x θ (a * b) =
      ∑ j ∈ range (Nat.log 2 N + 1), ∑ a ∈ Icc 1 N, α a *
        ∑ b ∈ H1AVinogradov.blk N j, β b * Fs X Y q x θ (a * b) := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [H1AVinogradov.sum_dyadic N (fun b => β b * Fs X Y q x θ (a * b)), mul_sum]
  rw [hsplit]
  refine le_trans (norm_sum_le _ _) (sum_le_sum fun j _ => ?_)
  set K := N / 2 ^ j
  set B := 2 ^ j
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  have hrestrict : ∑ a ∈ Icc 1 N, α a * ∑ b ∈ H1AVinogradov.blk N j, β b * Fs X Y q x θ (a * b) =
      ∑ a ∈ Icc 1 K, α a * ∑ b ∈ H1AVinogradov.blk N j, β b * Fs X Y q x θ (a * b) := by
    symm
    apply sum_subset
    · intro a ha; exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1, le_trans (mem_Icc.mp ha).2 (Nat.div_le_self _ _)⟩
    · intro a haN haK
      have haK' : K < a := by
        by_contra h; push Not at h
        exact haK (mem_Icc.mpr ⟨(mem_Icc.mp haN).1, h⟩)
      refine mul_eq_zero_of_right _ (sum_eq_zero fun b hb => ?_)
      have hbB := (mem_Ico.mp (H1AVinogradov.blk_sub N j hb)).1
      unfold Fs
      rw [if_neg, mul_zero]
      intro hm
      have hm' := (mem_Ico.1 (mem_filter.1 hm).1).2
      have h2 : N < a * B := (Nat.div_lt_iff_lt_mul (by positivity)).mp haK'
      have : a * B ≤ a * b := Nat.mul_le_mul_left _ hbB
      omega
  rw [hrestrict]
  split_ifs with hcond
  swap
  · -- a vanishing block
    rw [not_and_or] at hcond
    rcases hcond with h | h
    · push Not at h
      rw [sum_eq_zero, norm_zero]
      intro a _
      refine mul_eq_zero_of_right _ (sum_eq_zero fun b hb => ?_)
      have hbB := (mem_Ico.mp (H1AVinogradov.blk_sub N j hb)).2
      simp only [β, H1AVinogradov.muGt_zeta_zero (show b ≤ R by omega)]; simp
    · push Not at h
      rw [sum_eq_zero, norm_zero]
      intro a ha
      have := (mem_Icc.1 ha).2
      simp only [α, muGt_eq_zero (show a ≤ R by omega)]; simp
  have hblock := typeII_block hN1 hX hNX hq hx hB1 (H1AVinogradov.blk N j)
    (H1AVinogradov.blk_sub N j) θ a₀ v hv hcop happ α β (K := K) (X := X) (Y := Y) (x := x)
  have hα : ∑ a ∈ Icc 1 K, ‖α a‖ ^ 2 ≤ (K : ℝ) * Real.log K ^ 2 := muGt_sq_sum_le hR3 hcond.2
  have hβpt : ∀ b, ‖β b‖ ^ 2 ≤ (b.divisors.card : ℝ) ^ 2 := by
    intro b
    simp only [β]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h := H1AVinogradov.abs_muGt_zeta_le R b
    have h0 := abs_nonneg ((muGt R * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b)
    nlinarith [sq_abs ((muGt R * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) b)]
  have hβ : ∑ b ∈ H1AVinogradov.blk N j, ‖β b‖ ^ 2 ≤ ((2 * B : ℕ) : ℝ) * Hs (2 * B) ^ 3 := by
    calc ∑ b ∈ H1AVinogradov.blk N j, ‖β b‖ ^ 2
        ≤ ∑ b ∈ H1AVinogradov.blk N j, (b.divisors.card : ℝ) ^ 2 := sum_le_sum fun b _ => hβpt b
      _ ≤ ∑ b ∈ Icc 1 (2 * B), (b.divisors.card : ℝ) ^ 2 := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
          intro b hb
          have := mem_Ico.mp (H1AVinogradov.blk_sub N j hb)
          have h1 := (mem_Icc.mp (mem_filter.mp hb).1).1
          exact mem_Icc.mpr ⟨h1, by omega⟩
      _ ≤ _ := divisor_sq_sum _
  have hbr : 0 ≤ bracketII N Y q B v := by unfold bracketII Hv; positivity
  rw [← Real.sqrt_sq (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  refine le_trans hblock ?_
  unfold bracketII at hbr ⊢
  apply mul_le_mul_of_nonneg_right _ hbr
  exact mul_le_mul hα hβ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

lemma Hs_mono {B B' : ℕ} (h : B ≤ B') : Hs B ≤ Hs B' := by
  unfold Hs
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) (fun _ _ _ => by positivity)

/-- `Σ_{1 ≤ a ≤ M} τ(a)²/a ≤ 2 (log₂ M + 1) H(2M)³`. -/
lemma tau_sq_inv_sum (M : ℕ) :
    ∑ a ∈ Icc 1 M, (a.divisors.card : ℝ) ^ 2 / a ≤
      2 * ((Nat.log 2 M : ℝ) + 1) * Hs (2 * M) ^ 3 := by
  rw [sum_dyadic_real]
  have hblk : ∀ j ∈ range (Nat.log 2 M + 1),
      ∑ a ∈ H1AVinogradov.blk M j, (a.divisors.card : ℝ) ^ 2 / a ≤ 2 * Hs (2 * M) ^ 3 := by
    intro j hj
    by_cases hne : (H1AVinogradov.blk M j).Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.1 hne, sum_empty]; have := H1ADivisor.Hs_nonneg (2 * M); positivity
    obtain ⟨a0, ha0⟩ := hne
    have hjM : 2 ^ j ≤ M := by
      have h1 := (mem_Ico.1 (H1AVinogradov.blk_sub M j ha0)).1
      have h2 := (mem_Icc.1 (mem_filter.1 ha0).1).2
      omega
    have hpj : (0 : ℝ) < 2 ^ j := by positivity
    calc ∑ a ∈ H1AVinogradov.blk M j, (a.divisors.card : ℝ) ^ 2 / a
        ≤ ∑ a ∈ H1AVinogradov.blk M j, (a.divisors.card : ℝ) ^ 2 / 2 ^ j := by
          refine sum_le_sum fun a ha => ?_
          have h1 := (mem_Ico.1 (H1AVinogradov.blk_sub M j ha)).1
          exact div_le_div_of_nonneg_left (by positivity) hpj (by exact_mod_cast h1)
      _ = (∑ a ∈ H1AVinogradov.blk M j, (a.divisors.card : ℝ) ^ 2) / 2 ^ j := by
          rw [sum_div]
      _ ≤ (∑ a ∈ Icc 1 (2 * 2 ^ j), (a.divisors.card : ℝ) ^ 2) / 2 ^ j := by
          apply div_le_div_of_nonneg_right _ hpj.le
          apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
          intro a ha
          have h1 := mem_Ico.1 (H1AVinogradov.blk_sub M j ha)
          have h2 := (mem_Icc.1 (mem_filter.1 ha).1).1
          exact mem_Icc.2 ⟨h2, by omega⟩
      _ ≤ (((2 * 2 ^ j : ℕ) : ℝ) * Hs (2 * 2 ^ j) ^ 3) / 2 ^ j :=
          div_le_div_of_nonneg_right (divisor_sq_sum _) hpj.le
      _ ≤ 2 * Hs (2 * M) ^ 3 := by
          rw [div_le_iff₀ hpj]
          have hH : Hs (2 * 2 ^ j) ^ 3 ≤ Hs (2 * M) ^ 3 :=
            pow_le_pow_left₀ (H1ADivisor.Hs_nonneg _) (Hs_mono (by omega)) 3
          push_cast
          nlinarith [H1ADivisor.Hs_nonneg (2 * 2 ^ j), pow_nonneg (H1ADivisor.Hs_nonneg (2 * 2 ^ j)) 3]
  refine le_trans (sum_le_sum hblk) ?_
  rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring_nf; exact le_rfl

/-- **`τ`-weighted Type I sum** (Cauchy–Schwarz against `typeI_sum`). -/
lemma tau_typeI (α : ℝ) (a₀ : ℤ) (v : ℕ) (hv : 2 ≤ v) (hcop : IsCoprime a₀ (v : ℤ))
    (happ : |α - a₀ / v| ≤ 1 / (v : ℝ) ^ 2) (Yq : ℝ) (hYq : 0 ≤ Yq) (M : ℕ) (F : ℕ → ℝ)
    (hF : ∀ a ∈ Icc 1 M, 0 ≤ F a ∧ F a ≤ kern (Yq / a + 3) (distInt ((a : ℝ) * α))) :
    ∑ a ∈ Icc 1 M, (a.divisors.card : ℝ) * F a ≤
      Real.sqrt ((Yq * (2 * ((Nat.log 2 M : ℝ) + 1) * Hs (2 * M) ^ 3) + 3 * (M * Hs M ^ 3)) *
        (((Nat.log 2 M : ℝ) + 1) * (24 * Yq / v + 4 * v * Hv v + 6) + 112 * Hv v * M)) := by
  have hS := typeI_sum α a₀ v hv hcop happ Yq hYq M F hF
  have hF0 : ∀ a ∈ Icc 1 M, 0 ≤ F a := fun a ha => (hF a ha).1
  have hFU : ∀ a ∈ Icc 1 M, F a ≤ Yq / a + 3 := fun a ha => (hF a ha).2.trans (kern_le_U _ _)
  -- Cauchy–Schwarz
  have hCS := sum_mul_sq_le_sq_mul_sq (Icc 1 M) (fun a => (a.divisors.card : ℝ) * Real.sqrt (F a))
    (fun a => Real.sqrt (F a))
  have e1 : ∑ a ∈ Icc 1 M, (a.divisors.card : ℝ) * Real.sqrt (F a) * Real.sqrt (F a) =
      ∑ a ∈ Icc 1 M, (a.divisors.card : ℝ) * F a := by
    refine sum_congr rfl fun a ha => ?_
    rw [mul_assoc, Real.mul_self_sqrt (hF0 a ha)]
  have e2 : ∑ a ∈ Icc 1 M, ((a.divisors.card : ℝ) * Real.sqrt (F a)) ^ 2 =
      ∑ a ∈ Icc 1 M, (a.divisors.card : ℝ) ^ 2 * F a := by
    refine sum_congr rfl fun a ha => ?_
    rw [mul_pow, Real.sq_sqrt (hF0 a ha)]
  have e3 : ∑ a ∈ Icc 1 M, Real.sqrt (F a) ^ 2 = ∑ a ∈ Icc 1 M, F a :=
    sum_congr rfl fun a ha => Real.sq_sqrt (hF0 a ha)
  rw [e1, e2, e3] at hCS
  have hT2 : ∑ a ∈ Icc 1 M, (a.divisors.card : ℝ) ^ 2 * F a ≤
      Yq * (2 * ((Nat.log 2 M : ℝ) + 1) * Hs (2 * M) ^ 3) + 3 * (M * Hs M ^ 3) := by
    calc ∑ a ∈ Icc 1 M, (a.divisors.card : ℝ) ^ 2 * F a
        ≤ ∑ a ∈ Icc 1 M, (Yq * ((a.divisors.card : ℝ) ^ 2 / a) + 3 * (a.divisors.card : ℝ) ^ 2) := by
          refine sum_le_sum fun a ha => ?_
          have := mul_le_mul_of_nonneg_left (hFU a ha) (sq_nonneg (a.divisors.card : ℝ))
          have e : (a.divisors.card : ℝ) ^ 2 * (Yq / a + 3) =
              Yq * ((a.divisors.card : ℝ) ^ 2 / a) + 3 * (a.divisors.card : ℝ) ^ 2 := by ring
          linarith
      _ = Yq * ∑ a ∈ Icc 1 M, (a.divisors.card : ℝ) ^ 2 / a +
            3 * ∑ a ∈ Icc 1 M, (a.divisors.card : ℝ) ^ 2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ _ := by
          gcongr
          · exact tau_sq_inv_sum M
          · exact divisor_sq_sum M
  have hP : 0 ≤ ∑ a ∈ Icc 1 M, (a.divisors.card : ℝ) * F a :=
    sum_nonneg fun a ha => mul_nonneg (by positivity) (hF0 a ha)
  have hSF : 0 ≤ ∑ a ∈ Icc 1 M, F a := sum_nonneg hF0
  apply Real.le_sqrt_of_sq_le
  refine le_trans hCS ?_
  exact mul_le_mul hT2 hS hSF (by
    have := H1ADivisor.Hs_nonneg M; have := H1ADivisor.Hs_nonneg (2 * M); positivity)


end

end SignedE

#print axioms SignedE.typeII_total_mob
#print axioms SignedE.tau_typeI
