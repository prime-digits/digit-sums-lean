import DigitSums.H1.D1220.B3PCFL6

/-!
# D1220 / (b3): Q13198, kernel reduction: `typeIAbs ≤ 2 Σ_q (class bound)`

The unit-averaged second term of `kernAbs` is dominated by the maximum of the class sums, so
`typeIAbs` is bounded by twice the sum over `q` of any uniform bound `B q` on the per-class sums
`S(q,a) = Σ_{m∈I} H(m) Σ_{u ≤ U0, (u,q)=1} w(u) 1[u ∣ m, m ≡ a (q)]`.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

/-- The class sum `S(q, a)`. -/
noncomputable def classSum (H : ℕ → ℝ) (I : Finset ℕ) (U0 : ℕ) (w : ℕ → ℝ) (q a : ℕ) : ℝ :=
  ∑ m ∈ I, H m * ∑ u ∈ (Finset.Icc 1 U0).filter (fun u => Nat.Coprime u q),
    w u * (if u ∣ m ∧ m % q = a % q then 1 else 0)

theorem unit_indicator_sum (q m u : ℕ) (hq : 0 < q) :
    ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      (if u ∣ m ∧ m % q = a % q then (1 : ℝ) else 0) =
    if u ∣ m ∧ Nat.Coprime m q then 1 else 0 := by
  by_cases hu : u ∣ m
  · simp only [hu, true_and]
    have e : ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        (if m % q = a % q then (1 : ℝ) else 0) = if m % q = a then 1 else 0 := by
      intro a ha
      rw [mem_filter, mem_range] at ha
      rw [Nat.mod_eq_of_lt ha.1]
    have key : Nat.Coprime (m % q) q ↔ Nat.Coprime m q := by
      unfold Nat.Coprime; rw [← Nat.gcd_rec, Nat.gcd_comm]
    rw [sum_congr rfl e, sum_ite_eq]
    by_cases hc : Nat.Coprime m q
    · rw [if_pos, if_pos hc]
      rw [mem_filter, mem_range]
      exact ⟨Nat.mod_lt _ hq, key.2 hc⟩
    · rw [if_neg, if_neg hc]
      rw [mem_filter, mem_range]
      exact fun h => hc (key.1 h.2)
  · simp [hu]

/-- The unit-averaged part equals the sum of the class sums over units. -/
theorem avg_term_eq (H : ℕ → ℝ) (I : Finset ℕ) (U0 : ℕ) (w : ℕ → ℝ) (q : ℕ) (hq : 0 < q) :
    ∑ m ∈ I, H m * ∑ u ∈ (Finset.Icc 1 U0).filter (fun u => Nat.Coprime u q),
        w u * (if u ∣ m ∧ Nat.Coprime m q then 1 else 0) =
      ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), classSum H I U0 w q a := by
  unfold classSum
  have hm : ∀ m ∈ I, H m * ∑ u ∈ (Finset.Icc 1 U0).filter (fun u => Nat.Coprime u q),
        w u * (if u ∣ m ∧ Nat.Coprime m q then 1 else 0) =
      ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        H m * ∑ u ∈ (Finset.Icc 1 U0).filter (fun u => Nat.Coprime u q),
          w u * (if u ∣ m ∧ m % q = a % q then 1 else 0) := by
    intro m _
    rw [← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_sum, unit_indicator_sum q m u hq]
  rw [sum_congr rfl hm, sum_comm]

theorem kernAbs_split (U0 : ℕ) (w : ℕ → ℝ) (q a m : ℕ) :
    kernAbs U0 w q a m =
      ∑ u ∈ (Finset.Icc 1 U0).filter (fun u => Nat.Coprime u q),
          w u * (if u ∣ m ∧ m % q = a % q then 1 else 0) +
      (Nat.totient q : ℝ)⁻¹ * ∑ u ∈ (Finset.Icc 1 U0).filter (fun u => Nat.Coprime u q),
          w u * (if u ∣ m ∧ Nat.Coprime m q then 1 else 0) := by
  unfold kernAbs
  simp_rw [mul_add, sum_add_distrib]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  ring

/-- **Kernel reduction.** -/
theorem typeIAbs_le_classSum (W : ℕ) (H : ℕ → ℝ) (I : Finset ℕ) (U0 Q0 : ℕ) (w : ℕ → ℝ)
    (hH : ∀ m, 0 ≤ H m) (hw : ∀ u, 0 ≤ w u) (B : ℕ → ℝ) (hB0 : ∀ q, 0 ≤ B q)
    (hB : ∀ q ∈ (Finset.Icc 1 Q0).filter (fun q => Nat.Coprime q W), ∀ a, Nat.Coprime a q → a < q →
      classSum H I U0 w q a ≤ B q) :
    typeIAbs W H I U0 Q0 w ≤ ∑ q ∈ (Finset.Icc 1 Q0).filter (fun q => Nat.Coprime q W), 2 * B q := by
  unfold typeIAbs
  refine sum_le_sum fun q hq => ?_
  have hq1 : 0 < q := (mem_Icc.1 (mem_filter.1 hq).1).1
  refine maxUnitNorm_le (by linarith [hB0 q]) fun a ha => ?_
  rw [mem_filter, mem_range] at ha
  have hcl : ∀ a' ∈ (range q).filter (fun a => Nat.Coprime a q), classSum H I U0 w q a' ≤ B q :=
    fun a' ha' => by
      rw [mem_filter, mem_range] at ha'
      exact hB q hq a' ha'.2 ha'.1
  set Fu := (Finset.Icc 1 U0).filter (fun u => Nat.Coprime u q)
  have hexp : ∑ m ∈ I, H m * kernAbs U0 w q a m =
      classSum H I U0 w q a + ((Nat.totient q : ℝ)⁻¹ *
        ∑ m ∈ I, H m * ∑ u ∈ Fu, w u * (if u ∣ m ∧ Nat.Coprime m q then 1 else 0)) := by
    unfold classSum
    simp_rw [kernAbs_split, mul_add, sum_add_distrib]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    ring
  have hT : ∑ m ∈ I, H m * ∑ u ∈ Fu, w u * (if u ∣ m ∧ Nat.Coprime m q then 1 else 0) ≤
      (Nat.totient q : ℝ) * B q := by
    rw [avg_term_eq H I U0 w q hq1]
    refine (sum_le_sum hcl).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcard : ((range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
      rw [Nat.totient_eq_card_coprime]
      exact congrArg _ (filter_congr fun a _ => Nat.coprime_comm)
    rw [hcard]
  have hphi : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq1
  have hS0 : 0 ≤ ∑ m ∈ I, H m * kernAbs U0 w q a m :=
    sum_nonneg fun m _ => mul_nonneg (hH m) (kernAbs_nonneg U0 w hw q a m)
  rw [Complex.norm_real, Real.norm_of_nonneg hS0, hexp]
  have h1 : classSum H I U0 w q a ≤ B q := hB q hq a ha.2 ha.1
  have h2 : (Nat.totient q : ℝ)⁻¹ * ∑ m ∈ I, H m * ∑ u ∈ Fu, w u *
      (if u ∣ m ∧ Nat.Coprime m q then 1 else 0) ≤ B q := by
    rw [inv_mul_le_iff₀ hphi]; exact hT
  linarith

end D1220.B3
