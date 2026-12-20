import Mathlib
import DigitSums.H1.B1B5.SpecB1B5

/-!
# D1220.B3Div — divisor-moment lemmas (copied from B2Divisor.lean, 20 Dec, so that the B3 row does not depend on a file in flux) for `SpecB1B5.tauK`

Elementary inputs of the trivial bounds in the proof of `thm:level-signed`
(Paper 1 v4.3, ll.2014–2031):

* `tauK_mul_le'`: `τ_k(de) ≤ τ_k(d) τ_k(e)`;
* `sum_tauK_mul_le`: for `g ≥ 0` submultiplicative with `g(1) ≤ 1`,
  `Σ_{q ≤ Q} τ_j(q) g(q)/q ≤ (Σ_{q ≤ Q} g(q)/q)^j`;
* `le_totient_mul_tauK2`: `q ≤ φ(q) τ(q)`, so `1/φ(q) ≤ τ(q)/q`;
* the corollaries `Σ τ_j/q ≤ (1+log Q)^j`, `Σ τ_j τ_2/q ≤ (1+log Q)^{2j}`,
  `Σ τ_j/φ ≤ (1+log Q)^{2j}`, `Σ τ_j ≤ Q (1+log Q)^j`, and the divisor moment
  `Σ τ_j²/q ≤ (1+log Q)^{j²}` (the paper's `Σ_{q≤Q₀} τ_{2C₀}(q)²/q ≪ n^{4C₀²}`).
-/

namespace D1220.B3Div

open SpecB1B5 Finset

lemma dv_tauK_one {m : ℕ} (hm : m ≠ 0) : tauK 1 m = 1 := by
  simp only [tauK]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro d _ hd; simp [hd]
  · intro h; exact absurd (Nat.one_mem_divisors.mpr hm) h

lemma dv_tauK_succ (k m : ℕ) : tauK (k + 1) m = ∑ d ∈ m.divisors, tauK k d := rfl

lemma dv_tauK_at_one (k : ℕ) : tauK k 1 = 1 := by
  induction k with
  | zero => simp [tauK]
  | succ k ih => simp [dv_tauK_succ, ih]

lemma tauK_two_eq_card (m : ℕ) : tauK 2 m = m.divisors.card := by
  rw [dv_tauK_succ, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun d hd => dv_tauK_one (Nat.pos_of_mem_divisors hd).ne'

/-- **Submultiplicativity** `τ_k(de) ≤ τ_k(d) τ_k(e)`. -/
theorem tauK_mul_le' (k d e : ℕ) : tauK k (d * e) ≤ tauK k d * tauK k e := by
  induction k generalizing d e with
  | zero =>
    simp only [tauK]
    split_ifs with h1 h2 h3 <;> simp_all [mul_eq_one]
  | succ k ih =>
    rw [dv_tauK_succ, dv_tauK_succ, dv_tauK_succ, Nat.divisors_mul, Finset.sum_mul_sum,
      Finset.mul_def, ← Finset.sum_product']
    refine (Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans ?_
    exact Finset.sum_le_sum fun x _ => ih x.1 x.2

lemma tauK_mul_le_real (k d e : ℕ) : (tauK k (d * e) : ℝ) ≤ (tauK k d : ℝ) * (tauK k e : ℝ) := by
  exact_mod_cast tauK_mul_le' k d e

/-- **Mean value with a submultiplicative weight.**
`Σ_{q ≤ Q} τ_j(q) g(q)/q ≤ (Σ_{q ≤ Q} g(q)/q)^j`. -/
theorem sum_tauK_mul_le (g : ℕ → ℝ) (hg0 : ∀ q, 0 ≤ g q) (hg1 : g 1 ≤ 1)
    (hgm : ∀ d e, g (d * e) ≤ g d * g e) (Q j : ℕ) :
    ∑ q ∈ Icc 1 Q, (tauK j q : ℝ) * g q / q ≤ (∑ q ∈ Icc 1 Q, g q / q) ^ j := by
  have hS0 : 0 ≤ ∑ q ∈ Icc 1 Q, g q / q :=
    Finset.sum_nonneg fun q _ => div_nonneg (hg0 q) (Nat.cast_nonneg q)
  induction j with
  | zero =>
    rw [pow_zero]
    calc ∑ q ∈ Icc 1 Q, (tauK 0 q : ℝ) * g q / q
        = ∑ q ∈ Icc 1 Q, if 1 = q then g 1 else 0 := by
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hq : q = 1
          · subst hq; simp [tauK]
          · simp [tauK, hq, Ne.symm hq]
      _ = if 1 ∈ Icc 1 Q then g 1 else 0 := Finset.sum_ite_eq _ _ _
      _ ≤ 1 := by split_ifs; exacts [hg1, zero_le_one]
  | succ j ih =>
    -- the two arithmetic functions
    let Fa : ArithmeticFunction ℝ := ⟨fun d => (tauK j d : ℝ) * g d / d, by simp⟩
    let Ga : ArithmeticFunction ℝ := ⟨fun d => g d / d, by simp⟩
    have hFa : ∀ d, Fa d = (tauK j d : ℝ) * g d / d := fun _ => rfl
    have hGa : ∀ d, Ga d = g d / d := fun _ => rfl
    have hpt : ∀ q ∈ Icc 1 Q, (tauK (j + 1) q : ℝ) * g q / q ≤ (Fa * Ga) q := by
      intro q _
      rw [ArithmeticFunction.mul_apply, dv_tauK_succ,
        ← Nat.sum_divisorsAntidiagonal (fun a _ => tauK j a)]
      push_cast
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_le_sum fun x hx => ?_
      have hx' := Nat.mem_divisorsAntidiagonal.mp hx
      rw [hFa, hGa, ← hx'.1]
      have h1 : (0 : ℝ) ≤ tauK j x.1 := Nat.cast_nonneg _
      have hx1 : x.1 ≠ 0 := fun h => hx'.2 (by rw [← hx'.1, h, zero_mul])
      have hx2 : x.2 ≠ 0 := fun h => hx'.2 (by rw [← hx'.1, h, mul_zero])
      have hx1' : (0 : ℝ) < x.1 := by exact_mod_cast Nat.pos_of_ne_zero hx1
      have hx2' : (0 : ℝ) < x.2 := by exact_mod_cast Nat.pos_of_ne_zero hx2
      push_cast
      rw [div_mul_div_comm, mul_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (hgm x.1 x.2) h1
    have hIcc : Icc 1 Q = Ioc 0 Q := rfl
    calc ∑ q ∈ Icc 1 Q, (tauK (j + 1) q : ℝ) * g q / q
        ≤ ∑ q ∈ Icc 1 Q, (Fa * Ga) q := Finset.sum_le_sum hpt
      _ = ∑ x ∈ (Ioc 0 Q ×ˢ Ioc 0 Q).filter (fun x => x.1 * x.2 ≤ Q), Fa x.1 * Ga x.2 := by
          rw [hIcc, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
      _ ≤ ∑ x ∈ Ioc 0 Q ×ˢ Ioc 0 Q, Fa x.1 * Ga x.2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => ?_
          rw [hFa, hGa]
          exact mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hg0 _)) (Nat.cast_nonneg _))
            (div_nonneg (hg0 _) (Nat.cast_nonneg _))
      _ = (∑ q ∈ Icc 1 Q, (tauK j q : ℝ) * g q / q) * ∑ q ∈ Icc 1 Q, g q / q := by
          rw [Finset.sum_product, Finset.sum_mul, hIcc]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => rfl
      _ ≤ (∑ q ∈ Icc 1 Q, g q / q) ^ j * ∑ q ∈ Icc 1 Q, g q / q :=
          mul_le_mul_of_nonneg_right ih hS0
      _ = _ := (pow_succ _ _).symm

/-- `q ≤ φ(q) τ(q)` (from `Σ_{d | q} φ(d) = q`). -/
lemma le_totient_mul_tauK2 (q : ℕ) : q ≤ Nat.totient q * tauK 2 q := by
  rw [tauK_two_eq_card]
  conv_lhs => rw [← Nat.sum_totient q]
  rw [Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  rw [mul_one]
  have hq : 0 < q := Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.pos_of_ne_zero
    (by rintro rfl; simp at hd)))
  exact Nat.le_of_dvd (Nat.totient_pos.2 hq) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))

lemma inv_totient_le {q : ℕ} (hq : 1 ≤ q) : (1 : ℝ) / Nat.totient q ≤ (tauK 2 q : ℝ) / q := by
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_div_iff₀ hφ hq', one_mul]
  have := le_totient_mul_tauK2 q
  calc (q : ℝ) ≤ ((Nat.totient q * tauK 2 q : ℕ) : ℝ) := by exact_mod_cast this
    _ = _ := by push_cast; ring

/-- The harmonic sum `Σ_{q ≤ Q} 1/q ≤ 1 + log Q`. -/
lemma sum_inv_le_log (Q : ℕ) : ∑ q ∈ Icc 1 Q, (1 : ℝ) / q ≤ 1 + Real.log Q := by
  have h := harmonic_le_one_add_log Q
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

/-- `L(Q) := 1 + log Q`. -/
noncomputable def Lg (Q : ℕ) : ℝ := 1 + Real.log Q

lemma one_le_Lg (Q : ℕ) : 1 ≤ Lg Q := by
  unfold Lg
  have : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
  linarith

lemma Lg_nonneg (Q : ℕ) : 0 ≤ Lg Q := le_trans zero_le_one (one_le_Lg Q)

lemma Lg_mono {Q Q' : ℕ} (h : Q ≤ Q') : Lg Q ≤ Lg Q' := by
  unfold Lg
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · have : 0 ≤ Real.log Q' := Real.log_natCast_nonneg Q'
    simp; linarith
  · have := Real.log_le_log (by exact_mod_cast hQ) (by exact_mod_cast h : (Q : ℝ) ≤ Q')
    linarith

/-- `Σ_{q ≤ Q} τ_j(q)/q ≤ (1 + log Q)^j`. -/
theorem sum_tauK_div_le (Q j : ℕ) : ∑ q ∈ Icc 1 Q, (tauK j q : ℝ) / q ≤ Lg Q ^ j := by
  have h := sum_tauK_mul_le (fun _ => 1) (fun _ => zero_le_one) le_rfl (fun _ _ => by norm_num) Q j
  simp only [mul_one] at h
  refine h.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) ?_ j)
  exact sum_inv_le_log Q

/-- `Σ_{q ≤ Q} τ(q)/q ≤ (1 + log Q)^2`. -/
lemma sum_tauK2_div_le (Q : ℕ) : ∑ q ∈ Icc 1 Q, (tauK 2 q : ℝ) / q ≤ Lg Q ^ 2 :=
  sum_tauK_div_le Q 2

/-- `Σ_{q ≤ Q} τ_j(q) τ_k(q)/q ≤ (1 + log Q)^{jk}`. -/
theorem sum_tauK_mul_tauK_div_le (Q j k : ℕ) :
    ∑ q ∈ Icc 1 Q, (tauK j q : ℝ) * (tauK k q : ℝ) / q ≤ Lg Q ^ (k * j) := by
  have h := sum_tauK_mul_le (fun q => (tauK k q : ℝ)) (fun _ => Nat.cast_nonneg _)
    (by simp [dv_tauK_at_one]) (tauK_mul_le_real k) Q j
  refine h.trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (sum_tauK_div_le Q k) j

/-- **Divisor moment.** `Σ_{q ≤ Q} τ_j(q)²/q ≤ (1 + log Q)^{j²}`. -/
theorem sum_tauK_sq_div_le (Q j : ℕ) :
    ∑ q ∈ Icc 1 Q, (tauK j q : ℝ) ^ 2 / q ≤ Lg Q ^ (j * j) := by
  simpa [sq] using sum_tauK_mul_tauK_div_le Q j j

/-- `Σ_{q ≤ Q} τ_j(q)/φ(q) ≤ (1 + log Q)^{2j}`. -/
theorem sum_tauK_div_totient_le (Q j : ℕ) :
    ∑ q ∈ Icc 1 Q, (tauK j q : ℝ) / Nat.totient q ≤ Lg Q ^ (2 * j) := by
  refine le_trans ?_ (sum_tauK_mul_tauK_div_le Q j 2)
  refine Finset.sum_le_sum fun q hq => ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have := inv_totient_le hq1
  have h0 : (0 : ℝ) ≤ tauK j q := Nat.cast_nonneg _
  calc (tauK j q : ℝ) / Nat.totient q = (tauK j q : ℝ) * (1 / Nat.totient q) := by ring
    _ ≤ (tauK j q : ℝ) * ((tauK 2 q : ℝ) / q) := mul_le_mul_of_nonneg_left this h0
    _ = _ := by ring

/-- `Σ_{q ≤ Q} τ_j(q) ≤ Q (1 + log Q)^j`. -/
theorem sum_tauK_le (Q j : ℕ) : ∑ q ∈ Icc 1 Q, (tauK j q : ℝ) ≤ Q * Lg Q ^ j := by
  calc ∑ q ∈ Icc 1 Q, (tauK j q : ℝ) ≤ ∑ q ∈ Icc 1 Q, (Q : ℝ) * ((tauK j q : ℝ) / q) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq1 := Finset.mem_Icc.mp hq
        have hq' : (0 : ℝ) < q := by exact_mod_cast hq1.1
        rw [mul_div_assoc', le_div_iff₀ hq', mul_comm]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq1.2) (Nat.cast_nonneg _)
    _ = Q * ∑ q ∈ Icc 1 Q, (tauK j q : ℝ) / q := by rw [Finset.mul_sum]
    _ ≤ Q * Lg Q ^ j := mul_le_mul_of_nonneg_left (sum_tauK_div_le Q j) (Nat.cast_nonneg _)

end D1220.B3Div
