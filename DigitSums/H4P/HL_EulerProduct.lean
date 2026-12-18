import Mathlib

/-!
# HL_EulerProduct — blueprint node L3b (the majorant's Euler-product bound)

Paper: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3), proof of `lem:majorant`,
line 393: "For `p > w` with `p ∤ y`, … local factor `1 + O_L(1/p²)`, whose product over
`p > w`, `p ∤ y` is `1 + O_L(w^{-1})`. For `p > w` with `p ∣ y`, … local factor `1 + O_L(1/p)`;
because `y ∉ E_w`, we have `∑_{p∣y, p>w} 1/p ≤ w^{-1/2}`, so the product over all `p ∣ y`,
`p > w` is `∏ (1 + O_L(1/p)) = exp(O_L(w^{-1/2})) = 1 + O_L(w^{-1/2})` … Multiplying both
products over `p > w` yields `1 + O_L(w^{-1/2})`."

The local factors themselves (their derivation from the linear forms) are not part of this node;
the node is the product estimate, stated for arbitrary real local factors `c_p` with the two size
hypotheses, over an arbitrary finite set of primes `p > w` (uniformly in the set, so it applies
to every truncation of the infinite product). The constant is explicit: `K = C e^C (2 + C e^C)`.

What is proved (PROVED, complete proofs):
* `abs_prod_sub_one_le` : `|∏(1+ε_i) - 1| ≤ exp(∑|ε_i|) - 1`.
* `sum_inv_sq_gt_le` : `∑_{w<n≤N} 1/n² ≤ 1/w`.
* `prod_coprime_part` : `|∏_{p∤y} c_p - 1| ≤ (C/w) e^{C}` (the `1 + O_L(w^{-1})` of line 393).
* `prod_divisor_part` : `|∏_{p∣y} c_p - 1| ≤ (C/√w) e^{C}` when `∑_{p∣y,p>w} 1/p ≤ w^{-1/2}`.
* `euler_product_bound` : `|∏_{p} c_p - 1| ≤ C e^C (2 + C e^C) / √w` (both parts together).
* `euler_product_bound_of_notMem_E` : the same with the paper's condition `y ∉ E_w`, i.e.
  `∑_{p ∣ y, p > w} 1/p ≤ w^{-1/2}` over all primes dividing `y ≠ 0`.
-/

open Finset

namespace H4P.HL

theorem abs_prod_sub_one_le {ι : Type*} (s : Finset ι) (ε : ι → ℝ) :
    |∏ i ∈ s, (1 + ε i) - 1| ≤ ∏ i ∈ s, (1 + |ε i|) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    set P := ∏ i ∈ s, (1 + ε i)
    set Q := ∏ i ∈ s, (1 + |ε i|)
    have hP : |P| ≤ Q := by
      have := abs_sub_abs_le_abs_sub P 1
      simp at this; linarith
    have : (1 + ε a) * P - 1 = (P - 1) + ε a * P := by ring
    rw [this]
    calc |(P - 1) + ε a * P| ≤ |P - 1| + |ε a| * |P| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ (Q - 1) + |ε a| * Q := by gcongr
      _ = (1 + |ε a|) * Q - 1 := by ring

theorem prod_one_add_abs_le_exp {ι : Type*} (s : Finset ι) (ε : ι → ℝ) :
    ∏ i ∈ s, (1 + |ε i|) ≤ Real.exp (∑ i ∈ s, |ε i|) := by
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => by positivity)
    fun i _ => by linarith [Real.add_one_le_exp (|ε i|)]

theorem exp_sub_one_le (x : ℝ) (_hx : 0 ≤ x) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have he : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x]

/-- `|∏(1+ε_i) - 1| ≤ M e^{M}` whenever `∑ |ε_i| ≤ M`. -/
theorem abs_prod_sub_one_le_of_sum {ι : Type*} (s : Finset ι) (ε : ι → ℝ) (M : ℝ)
    (hM : ∑ i ∈ s, |ε i| ≤ M) : |∏ i ∈ s, (1 + ε i) - 1| ≤ M * Real.exp M := by
  have h0 : 0 ≤ ∑ i ∈ s, |ε i| := sum_nonneg fun i _ => abs_nonneg _
  have hM0 : 0 ≤ M := h0.trans hM
  calc |∏ i ∈ s, (1 + ε i) - 1| ≤ ∏ i ∈ s, (1 + |ε i|) - 1 := abs_prod_sub_one_le s ε
    _ ≤ Real.exp (∑ i ∈ s, |ε i|) - 1 := by linarith [prod_one_add_abs_le_exp s ε]
    _ ≤ (∑ i ∈ s, |ε i|) * Real.exp (∑ i ∈ s, |ε i|) := exp_sub_one_le _ h0
    _ ≤ M * Real.exp M := by
        gcongr

/-- `∑_{w < n ≤ N} 1/n² ≤ 1/w` for `w ≥ 1`. -/
theorem sum_inv_sq_gt_le (w N : ℕ) (hw : 1 ≤ w) :
    ∑ n ∈ Ioc w N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (w : ℝ) := by
  have key : ∀ m : ℕ, ∑ n ∈ Ioc w (w + m), (1 : ℝ) / (n : ℝ) ^ 2 ≤
      1 / (w : ℝ) - 1 / ((w + m : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show w + (m + 1) = (w + m) + 1 by ring, Finset.sum_Ioc_succ_top (by omega)]
      have ht : (1 : ℝ) ≤ ((w + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ w + m)
      have hstep : (1 : ℝ) / (((w + m : ℕ) : ℝ) + 1) ^ 2 ≤
          1 / ((w + m : ℕ) : ℝ) - 1 / (((w + m : ℕ) : ℝ) + 1) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      push_cast at hstep ih ⊢
      linarith
  by_cases hN : N ≤ w
  · rw [Finset.Ioc_eq_empty (by omega), sum_empty]; positivity
  · have := key (N - w)
    rw [show w + (N - w) = N by omega] at this
    have : 0 ≤ 1 / ((N : ℕ) : ℝ) := by positivity
    linarith

/-- **Coprime part** (v3 line 393): for a finite set `Pset` of primes `> w` and local factors
with `|c_p - 1| ≤ C/p²`, `|∏_{p∈Pset} c_p - 1| ≤ (C/w) e^{C/w} ≤ (C/w) e^{C}`. -/
theorem prod_coprime_part (C : ℝ) (hC : 0 ≤ C) (w : ℕ) (hw : 1 ≤ w) (Pset : Finset ℕ)
    (hP : ∀ p ∈ Pset, w < p) (c : ℕ → ℝ) (hc : ∀ p ∈ Pset, |c p - 1| ≤ C / (p : ℝ) ^ 2) :
    |∏ p ∈ Pset, c p - 1| ≤ C / w * Real.exp C := by
  have hwpos : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hsum : ∑ p ∈ Pset, |c p - 1| ≤ C / w := by
    obtain ⟨N, hN⟩ : ∃ N, ∀ p ∈ Pset, p ≤ N := ⟨Pset.sup id, fun p hp => le_sup (f := id) hp⟩
    calc ∑ p ∈ Pset, |c p - 1| ≤ ∑ p ∈ Pset, C / (p : ℝ) ^ 2 := sum_le_sum hc
      _ ≤ ∑ n ∈ Ioc w N, C / (n : ℝ) ^ 2 := by
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
          simp only [mem_Ioc]; exact ⟨hP p hp, hN p hp⟩
      _ = C * ∑ n ∈ Ioc w N, 1 / (n : ℝ) ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun n _ => ?_; ring
      _ ≤ C * (1 / w) := mul_le_mul_of_nonneg_left (sum_inv_sq_gt_le w N hw) hC
      _ = C / w := by ring
  have h := abs_prod_sub_one_le_of_sum Pset (fun p => c p - 1) (C / w) hsum
  simp only [add_sub_cancel] at h
  refine h.trans ?_
  have : C / w ≤ C := div_le_self hC hwpos
  have : 0 ≤ C / w := by positivity
  gcongr

/-- **Divisor part** (v3 line 393): for local factors with `|c_p - 1| ≤ C/p` on a finite set of
primes with `∑ 1/p ≤ w^{-1/2}`, `|∏ c_p - 1| ≤ (C/√w) e^{C}`. -/
theorem prod_divisor_part (C : ℝ) (hC : 0 ≤ C) (w : ℕ) (hw : 1 ≤ w) (Pset : Finset ℕ)
    (c : ℕ → ℝ) (hc : ∀ p ∈ Pset, |c p - 1| ≤ C / (p : ℝ))
    (hy : ∑ p ∈ Pset, (1 : ℝ) / p ≤ 1 / Real.sqrt w) :
    |∏ p ∈ Pset, c p - 1| ≤ C / Real.sqrt w * Real.exp C := by
  have hsw : (1 : ℝ) ≤ Real.sqrt w := by
    rw [Real.one_le_sqrt]; exact_mod_cast hw
  have hsum : ∑ p ∈ Pset, |c p - 1| ≤ C / Real.sqrt w := by
    calc ∑ p ∈ Pset, |c p - 1| ≤ ∑ p ∈ Pset, C / (p : ℝ) := sum_le_sum hc
      _ = C * ∑ p ∈ Pset, 1 / (p : ℝ) := by
          rw [mul_sum]; refine sum_congr rfl fun n _ => ?_; ring
      _ ≤ C * (1 / Real.sqrt w) := mul_le_mul_of_nonneg_left hy hC
      _ = C / Real.sqrt w := by ring
  have h := abs_prod_sub_one_le_of_sum Pset (fun p => c p - 1) (C / Real.sqrt w) hsum
  simp only [add_sub_cancel] at h
  refine h.trans ?_
  have : C / Real.sqrt w ≤ C := div_le_self hC hsw
  have : 0 ≤ C / Real.sqrt w := by positivity
  gcongr

/-- **The majorant's Euler-product bound** (v3 line 393): for a finite set `Pset` of primes
`> w`, an integer `y`, and local factors with `|c_p - 1| ≤ C/p²` (`p ∤ y`) and `|c_p - 1| ≤ C/p`
(`p ∣ y`), if `∑_{p∈Pset, p∣y} 1/p ≤ w^{-1/2}` then
`|∏_{p∈Pset} c_p - 1| ≤ K/√w` with `K = C e^C (2 + C e^C)`. -/
theorem euler_product_bound (C : ℝ) (hC : 0 ≤ C) (w : ℕ) (hw : 1 ≤ w) (y : ℤ)
    (Pset : Finset ℕ) (hP : ∀ p ∈ Pset, w < p) (c : ℕ → ℝ)
    (hc1 : ∀ p ∈ Pset, ¬ (p : ℤ) ∣ y → |c p - 1| ≤ C / (p : ℝ) ^ 2)
    (hc2 : ∀ p ∈ Pset, (p : ℤ) ∣ y → |c p - 1| ≤ C / (p : ℝ))
    (hy : ∑ p ∈ Pset.filter (fun p : ℕ => ((p : ℤ) ∣ y)), (1 : ℝ) / p ≤ 1 / Real.sqrt w) :
    |∏ p ∈ Pset, c p - 1| ≤ C * Real.exp C * (2 + C * Real.exp C) / Real.sqrt w := by
  classical
  have hsw : (1 : ℝ) ≤ Real.sqrt w := by rw [Real.one_le_sqrt]; exact_mod_cast hw
  have hwpos : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hsqle : Real.sqrt w ≤ w := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  set A := Pset.filter (fun p : ℕ => ¬ ((p : ℤ) ∣ y))
  set B := Pset.filter (fun p : ℕ => ((p : ℤ) ∣ y))
  have hsplit : ∏ p ∈ Pset, c p = (∏ p ∈ A, c p) * ∏ p ∈ B, c p := by
    rw [mul_comm]; exact (prod_filter_mul_prod_filter_not Pset _ c).symm
  have hA := prod_coprime_part C hC w hw A (fun p hp => hP p (mem_filter.1 hp).1) c
    (fun p hp => hc1 p (mem_filter.1 hp).1 (mem_filter.1 hp).2)
  have hB := prod_divisor_part C hC w hw B c
    (fun p hp => hc2 p (mem_filter.1 hp).1 (mem_filter.1 hp).2) hy
  -- `|ab - 1| ≤ |a-1| + |b-1| + |a-1||b-1|`
  set a := ∏ p ∈ A, c p
  set b := ∏ p ∈ B, c p
  have hA' : |a - 1| ≤ C / Real.sqrt w * Real.exp C := by
    refine hA.trans ?_
    gcongr
  have key : |a * b - 1| ≤ |a - 1| + |b - 1| + |a - 1| * |b - 1| := by
    have : a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) := by ring
    rw [this, ← abs_mul]
    exact (abs_add_le _ _).trans (by linarith [abs_add_le (a - 1) (b - 1)])
  set t := C / Real.sqrt w * Real.exp C
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ C * Real.exp C := by
    have : C / Real.sqrt w ≤ C := div_le_self hC hsw
    show C / Real.sqrt w * Real.exp C ≤ C * Real.exp C
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos C).le
  rw [hsplit]
  calc |a * b - 1| ≤ t + t + t * t := by
        refine key.trans ?_
        have h1 := abs_nonneg (a - 1); have h2 := abs_nonneg (b - 1)
        nlinarith [mul_le_mul hA' hB h2 ht0]
    _ = t * (2 + t) := by ring
    _ ≤ t * (2 + C * Real.exp C) := by gcongr
    _ = C * Real.exp C * (2 + C * Real.exp C) / Real.sqrt w := by ring

/-- The paper's form (v3 line 393): the hypothesis on `y` is `y ∉ E_w`'s second clause,
`∑_{p ∣ y, p > w} 1/p ≤ w^{-1/2}` summed over *all* prime divisors `p > w` of `y ≠ 0`; the
product is over any finite set of primes `p > w`. -/
theorem euler_product_bound_of_notMem_E (C : ℝ) (hC : 0 ≤ C) (w : ℕ) (hw : 1 ≤ w) (y : ℤ)
    (hy0 : y ≠ 0) (Pset : Finset ℕ) (hPp : ∀ p ∈ Pset, p.Prime) (hP : ∀ p ∈ Pset, w < p)
    (c : ℕ → ℝ)
    (hc1 : ∀ p ∈ Pset, ¬ (p : ℤ) ∣ y → |c p - 1| ≤ C / (p : ℝ) ^ 2)
    (hc2 : ∀ p ∈ Pset, (p : ℤ) ∣ y → |c p - 1| ≤ C / (p : ℝ))
    (hE : ∑ p ∈ y.natAbs.primeFactors.filter (fun p => w < p), (1 : ℝ) / p ≤ 1 / Real.sqrt w) :
    |∏ p ∈ Pset, c p - 1| ≤ C * Real.exp C * (2 + C * Real.exp C) / Real.sqrt w := by
  refine euler_product_bound C hC w hw y Pset hP c hc1 hc2 (le_trans ?_ hE)
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [mem_filter] at hp ⊢
    refine ⟨Nat.mem_primeFactors.mpr ⟨hPp p hp.1, Int.ofNat_dvd_left.mp hp.2,
      Int.natAbs_ne_zero.mpr hy0⟩, hP p hp.1⟩
  · intro p _ _; positivity

end H4P.HL

#print axioms H4P.HL.abs_prod_sub_one_le
#print axioms H4P.HL.sum_inv_sq_gt_le
#print axioms H4P.HL.prod_coprime_part
#print axioms H4P.HL.prod_divisor_part
#print axioms H4P.HL.euler_product_bound
#print axioms H4P.HL.euler_product_bound_of_notMem_E
