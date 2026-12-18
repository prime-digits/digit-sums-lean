import DigitSums.H4P.HL_ExceptionalSet

/-!
# R7 — the exceptional shift set `E_w^cont` (v7.1, `lem:majorant-m4` and the contradiction step)

Paper: `notes/duet/out/lean-h4c/final-papers/v7.1/H4-final-v7.1.tex`.

* Definition, l.455–457 (inside `lem:majorant-m4`):
  `E_w^cont := { |y| < X' : y = 0  or  ∑_{p ∣ y, p > w(X)} 1/p > w(X)^{-1/2} }`.
* Claim, l.458: `|E_w^cont| ≪ w(X)^{-1/2} X' = o(X')`; proof, l.471 ("exactly as in
  Lemma `lem:majorant`") pointing to the Markov argument of l.606.
* Use, l.534 (contradiction step of the proof of Thms 1.1/1.2): "Selberg's upper sieve ... and
  Cauchy–Schwarz against `|E_w^cont|/X' ≪ w(X)^{-1/2} = o(1)` ... the `y ∈ E_w^cont` terms in
  eq:fubini-peluse contribute `o(1)`".

Lean conventions. `w` and `X'` are real (the paper's `w(X)`, `X' = X/W`); primes `p > w` are
compared in `ℝ`; `w^{-1/2}` is written `1/√w`. The integer range `|y| < X'` is
`Ioo (-⌈X'⌉₊) ⌈X'⌉₊` (`mem_EwCont_iff` restates membership in the paper's words).
`∑_{p ∣ y}` is over the prime factors of `|y|` (`y` and `-y` have the same prime divisors).

Main results.
* `card_EwCont_le`     : `w ≥ 1, X' ≥ 0 ⇒ |E_w^cont| ≤ 1 + 4(X'+1)/√w`.
* `card_EwCont_le_mul` : `w ≥ 1, X' ≥ √w ⇒ |E_w^cont| ≤ 9 w^{-1/2} X'`  (the `≪` of l.458).
* `tendsto_card_EwCont_div` : `w → ∞, X' → ∞ ⇒ |E_w^cont|/X' → 0`  (the `= o(X')` of l.458).
* `exceptional_contribution_tendsto_zero` : the l.534 step. If the pair set `U` (the `u`-range
  `(X' − N_*, 2X']`) has `|U| ≤ K X'`, and the `(X')^{-2}`-normalised second moment over all
  `|y| < X'`, `u ∈ U` of the summands `F` of eq:fubini-peluse is `≤ C` (the Selberg upper-sieve
  input, a hypothesis here), then `(X')^{-2} ∑_{y ∈ E_w^cont, u ∈ U} |F(y,u)| → 0`.
-/

open Finset Filter Topology

namespace H4P.HL.C3

/-- `S_w(n) = ∑_{p ∣ n, p prime, p > w} 1/p` for a real threshold `w` (empty for `n = 0`). -/
noncomputable def SwR (w : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), (1 : ℝ) / (p : ℝ)

theorem SwR_nonneg (w : ℝ) (n : ℕ) : 0 ≤ SwR w n := sum_nonneg fun _ _ => by positivity

/-- For `w ≥ 0`, the real-threshold sum is Duet A's `Sw` at `⌊w⌋₊`. -/
theorem SwR_eq_Sw (w : ℝ) (hw : 0 ≤ w) (n : ℕ) : SwR w n = H4P.HL.Sw ⌊w⌋₊ n := by
  unfold SwR H4P.HL.Sw
  congr 1
  ext p
  simp only [mem_filter]
  rw [Nat.floor_lt hw]

/-- The exceptional set `E_w^cont` of v7.1 `lem:majorant-m4` (l.456). -/
noncomputable def EwCont (w X' : ℝ) : Finset ℤ :=
  (Ioo (-(⌈X'⌉₊ : ℤ)) ⌈X'⌉₊).filter (fun y => y = 0 ∨ 1 / Real.sqrt w < SwR w y.natAbs)

theorem mem_Ioo_ceil_iff (X' : ℝ) (y : ℤ) :
    y ∈ Ioo (-(⌈X'⌉₊ : ℤ)) ⌈X'⌉₊ ↔ |(y : ℝ)| < X' := by
  have h1 : y ∈ Ioo (-(⌈X'⌉₊ : ℤ)) ⌈X'⌉₊ ↔ y.natAbs < ⌈X'⌉₊ := by
    rw [mem_Ioo]; omega
  rw [h1, Nat.lt_ceil, Nat.cast_natAbs, Int.cast_abs]

/-- Membership in `E_w^cont`, in the paper's words (l.456). -/
theorem mem_EwCont_iff (w X' : ℝ) (y : ℤ) :
    y ∈ EwCont w X' ↔ |(y : ℝ)| < X' ∧ (y = 0 ∨ 1 / Real.sqrt w <
      ∑ p ∈ y.natAbs.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), (1 : ℝ) / (p : ℝ)) := by
  unfold EwCont
  rw [mem_filter, mem_Ioo_ceil_iff]
  rfl

theorem EwCont_subset (w X' : ℝ) : EwCont w X' ⊆ Ioo (-(⌈X'⌉₊ : ℤ)) ⌈X'⌉₊ := filter_subset _ _

/-- `⌊w⌋₊ ≥ w/2` for `w ≥ 1`. -/
theorem half_le_floor (w : ℝ) (hw : 1 ≤ w) : w / 2 ≤ (⌊w⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ ⌊w⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hw
  have h2 := Nat.lt_floor_add_one w
  linarith

/-- Markov step (v7.1 l.471 → l.606), real `w`:
`#{|y| < X' : S_w(|y|) > w^{-1/2}} ≤ 4⌈X'⌉₊/√w`. -/
theorem card_markov_real (w X' : ℝ) (hw : 1 ≤ w) :
    ((#((Ioo (-(⌈X'⌉₊ : ℤ)) ⌈X'⌉₊).filter (fun y => 1 / Real.sqrt w < SwR w y.natAbs)) : ℕ) : ℝ)
      ≤ 4 * ⌈X'⌉₊ / Real.sqrt w := by
  classical
  set M : ℕ := ⌈X'⌉₊
  set F := (Ioo (-(M : ℤ)) M).filter (fun y => 1 / Real.sqrt w < SwR w y.natAbs)
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hwpos : (0 : ℝ) < w := by linarith
  have hfl1 : 1 ≤ ⌊w⌋₊ := Nat.floor_pos.mpr hw
  have hflpos : (0 : ℝ) < ⌊w⌋₊ := by exact_mod_cast hfl1
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr hwpos
  have hsq : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw0
  have hsum : (#F : ℝ) * (1 / Real.sqrt w) ≤ 2 * M / ⌊w⌋₊ := by
    calc (#F : ℝ) * (1 / Real.sqrt w) = ∑ y ∈ F, 1 / Real.sqrt w := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ F, SwR w y.natAbs := sum_le_sum fun y hy => (mem_filter.mp hy).2.le
      _ ≤ ∑ y ∈ Ioo (-(M : ℤ)) M, SwR w y.natAbs :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => SwR_nonneg _ _
      _ = ∑ y ∈ Ioo (-(M : ℤ)) M, H4P.HL.Sw ⌊w⌋₊ y.natAbs := by
          refine sum_congr rfl fun y _ => SwR_eq_Sw w hw0 _
      _ ≤ 2 * ∑ n ∈ range M, H4P.HL.Sw ⌊w⌋₊ n :=
          H4P.HL.sum_natAbs_le _ (H4P.HL.Sw_nonneg _) M
      _ ≤ 2 * ((M : ℝ) / ⌊w⌋₊) := by gcongr; exact H4P.HL.sum_Sw_range _ M hfl1
      _ = 2 * M / ⌊w⌋₊ := by ring
  have hF : (#F : ℝ) ≤ 2 * M / ⌊w⌋₊ * Real.sqrt w := by
    have h := mul_le_mul_of_nonneg_right hsum hsw.le
    rwa [mul_assoc, one_div, inv_mul_cancel₀ hsw.ne', mul_one] at h
  -- `2M√w/⌊w⌋₊ ≤ 2M√w/(w/2) = 4M/√w`
  have hhalf := half_le_floor w hw
  have hM0 : (0 : ℝ) ≤ M := by positivity
  calc (#F : ℝ) ≤ 2 * M / ⌊w⌋₊ * Real.sqrt w := hF
    _ ≤ 2 * M / (w / 2) * Real.sqrt w := by
        gcongr
    _ = 4 * M / Real.sqrt w := by
        field_simp
        rw [Real.sq_sqrt hw0]
        ring

/-- v7.1 l.458, explicit form: `|E_w^cont| ≤ 1 + 4(X' + 1)/√w` for `w ≥ 1`, `X' ≥ 0`
(the `1` is the point `y = 0`). -/
theorem card_EwCont_le (w X' : ℝ) (hw : 1 ≤ w) (hX : 0 ≤ X') :
    ((#(EwCont w X') : ℕ) : ℝ) ≤ 1 + 4 * (X' + 1) / Real.sqrt w := by
  classical
  set Y := Ioo (-(⌈X'⌉₊ : ℤ)) ⌈X'⌉₊
  have hor : EwCont w X' = Y.filter (fun y : ℤ => y = 0) ∪
      Y.filter (fun y => 1 / Real.sqrt w < SwR w y.natAbs) := by
    unfold EwCont; rw [filter_or]
  have hc := card_union_le (Y.filter (fun y : ℤ => y = 0))
    (Y.filter (fun y => 1 / Real.sqrt w < SwR w y.natAbs))
  rw [← hor] at hc
  have h0 : #(Y.filter (fun y : ℤ => y = 0)) ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    rw [mem_filter] at ha hb
    rw [ha.2, hb.2]
  have hc' : ((#(EwCont w X') : ℕ) : ℝ) ≤ 1 +
      ((#(Y.filter (fun y => 1 / Real.sqrt w < SwR w y.natAbs)) : ℕ) : ℝ) := by
    have : #(EwCont w X') ≤ 1 + #(Y.filter (fun y => 1 / Real.sqrt w < SwR w y.natAbs)) := by
      omega
    exact_mod_cast this
  have hm := card_markov_real w X' hw
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr (by linarith)
  have hceil : (⌈X'⌉₊ : ℝ) ≤ X' + 1 := (Nat.ceil_lt_add_one hX).le
  have : 4 * (⌈X'⌉₊ : ℝ) / Real.sqrt w ≤ 4 * (X' + 1) / Real.sqrt w := by gcongr
  linarith

/-- v7.1 l.458, `|E_w^cont| ≪ w^{-1/2} X'` with explicit constant `9`, in the range
`X' ≥ √w` (true in the paper's regime `W ≤ (log log X)^{1/100}`, `X' = X/W`). -/
theorem card_EwCont_le_mul (w X' : ℝ) (hw : 1 ≤ w) (hX : Real.sqrt w ≤ X') :
    ((#(EwCont w X') : ℕ) : ℝ) ≤ 9 * X' / Real.sqrt w := by
  have hsw : 0 < Real.sqrt w := Real.sqrt_pos.mpr (by linarith)
  have hs1 : 1 ≤ Real.sqrt w := by rw [Real.one_le_sqrt]; exact hw
  have hX0 : 0 ≤ X' := by linarith
  have h := card_EwCont_le w X' hw hX0
  have h1 : 1 ≤ X' / Real.sqrt w := by rw [le_div_iff₀ hsw]; linarith
  have h2 : 4 / Real.sqrt w ≤ 4 * X' / Real.sqrt w := by
    gcongr; linarith
  have h3 : 4 * (X' + 1) / Real.sqrt w = 4 * X' / Real.sqrt w + 4 / Real.sqrt w := by ring
  have h4 : 9 * X' / Real.sqrt w = X' / Real.sqrt w + 4 * X' / Real.sqrt w +
      4 * X' / Real.sqrt w := by ring
  linarith

/-- v7.1 l.458 "`= o(X')`" (as used at l.534): if `w(X) → ∞` and `X' → ∞` then
`|E_w^cont|/X' → 0`. -/
theorem tendsto_card_EwCont_div {ι : Type*} {l : Filter ι} (w X' : ι → ℝ)
    (hw : Tendsto w l atTop) (hX : Tendsto X' l atTop) :
    Tendsto (fun i => ((#(EwCont (w i) (X' i)) : ℕ) : ℝ) / X' i) l (𝓝 0) := by
  have hsq : Tendsto (fun i => Real.sqrt (w i)) l atTop := Real.tendsto_sqrt_atTop.comp hw
  have hA : Tendsto (fun i => (X' i)⁻¹ + 8 * (Real.sqrt (w i))⁻¹) l (𝓝 0) := by
    have h1 := tendsto_inv_atTop_zero.comp hX
    have h2 := (tendsto_inv_atTop_zero.comp hsq).const_mul 8
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA ?_ ?_
  · filter_upwards [hX.eventually_ge_atTop 1] with i hi
    positivity
  · filter_upwards [hX.eventually_ge_atTop 1, hw.eventually_ge_atTop 1] with i hXi hwi
    have hsw : 0 < Real.sqrt (w i) := Real.sqrt_pos.mpr (by linarith)
    have hXpos : 0 < X' i := by linarith
    have hc := card_EwCont_le (w i) (X' i) hwi hXpos.le
    rw [div_le_iff₀ hXpos]
    -- `1 + 4(X'+1)/√w ≤ (1/X' + 8/√w) X' = 1 + 8X'/√w`
    have e : ((X' i)⁻¹ + 8 * (Real.sqrt (w i))⁻¹) * X' i = 1 + 8 * X' i / Real.sqrt (w i) := by
      field_simp
    rw [e]
    have : 4 * (X' i + 1) / Real.sqrt (w i) ≤ 8 * X' i / Real.sqrt (w i) := by
      exact div_le_div_of_nonneg_right (by linarith) hsw.le
    linarith

/-- Cauchy–Schwarz on a finset: `∑ |f| ≤ √#s · √(∑ f²)`. -/
theorem sum_abs_le_sqrt_card_mul {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∑ i ∈ s, |f i| ≤ Real.sqrt (#s) * Real.sqrt (∑ i ∈ s, f i ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => |f i|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  exact h

/-- The contradiction step, v7.1 l.534: "Cauchy–Schwarz against `|E_w^cont|/X' = o(1)` ... the
`y ∈ E_w^cont` terms in eq:fubini-peluse contribute `o(1)`".

`F i (y, u)` is the summand of eq:fubini-peluse (`Λ^{N_*,H_*'}_{P_k,…,P_d}(F^{(y)}_{0,u}, …)`) at
parameter `i` (the sequence `X → ∞`), `U i` the `u`-range `(X' − N_*, 2X']` (so `|U| ≤ K X'`
with `K = 2^d + 2`, say), and `hL2` is the second-moment bound from Selberg's upper sieve
(`(X')^{-2} ∑_{|y|<X', u ∈ U} F² ≤ C`), a hypothesis of this node. -/
theorem exceptional_contribution_tendsto_zero {ι : Type*} {l : Filter ι}
    (w X' : ι → ℝ) (U : ι → Finset ℤ) (F : ι → ℤ × ℤ → ℝ) (K C : ℝ)
    (hw : Tendsto w l atTop) (hX : Tendsto X' l atTop)
    (hU : ∀ᶠ i in l, ((#(U i) : ℕ) : ℝ) ≤ K * X' i)
    (hL2 : ∀ᶠ i in l, (X' i)⁻¹ ^ 2 *
      ∑ p ∈ Ioo (-(⌈X' i⌉₊ : ℤ)) ⌈X' i⌉₊ ×ˢ U i, F i p ^ 2 ≤ C) :
    Tendsto (fun i => (X' i)⁻¹ ^ 2 * ∑ p ∈ EwCont (w i) (X' i) ×ˢ U i, |F i p|) l (𝓝 0) := by
  have hr := tendsto_card_EwCont_div w X' hw hX
  -- bound: `2 * √(K C) * √(|E|/X')`; we use `√(K⁺ C⁺)` to stay nonnegative.
  set K' := max K 0
  set C' := max C 0
  have hB : Tendsto (fun i => Real.sqrt (K' * C') *
      Real.sqrt (((#(EwCont (w i) (X' i)) : ℕ) : ℝ) / X' i)) l (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hr
    simp only [Real.sqrt_zero] at this
    simpa using this.const_mul (Real.sqrt (K' * C'))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB ?_ ?_
  · filter_upwards with i
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
  · filter_upwards [hX.eventually_ge_atTop 1, hU, hL2] with i hXi hUi hL2i
    set E := EwCont (w i) (X' i)
    set Y := Ioo (-(⌈X' i⌉₊ : ℤ)) ⌈X' i⌉₊
    have hXpos : 0 < X' i := by linarith
    have hcs := sum_abs_le_sqrt_card_mul (E ×ˢ U i) (F i)
    have hsub : ∑ p ∈ E ×ˢ U i, F i p ^ 2 ≤ ∑ p ∈ Y ×ˢ U i, F i p ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (product_subset_product_left (EwCont_subset _ _))
        fun _ _ _ => sq_nonneg _
    have hYsq : ∑ p ∈ Y ×ˢ U i, F i p ^ 2 ≤ C' * X' i ^ 2 := by
      have h := hL2i
      have hpos : 0 < (X' i)⁻¹ ^ 2 := by positivity
      have : ∑ p ∈ Y ×ˢ U i, F i p ^ 2 ≤ C * X' i ^ 2 := by
        rw [← div_le_iff₀ (by positivity)]
        rw [div_eq_mul_inv, ← inv_pow, mul_comm]; exact h
      exact this.trans (by gcongr; exact le_max_left _ _)
    have hcard : ((#(E ×ˢ U i) : ℕ) : ℝ) ≤ ((#E : ℕ) : ℝ) * (K' * X' i) := by
      rw [card_product]; push_cast
      gcongr
      exact hUi.trans (by gcongr; exact le_max_left _ _)
    have hEn : (0 : ℝ) ≤ ((#E : ℕ) : ℝ) := by positivity
    have hK' : 0 ≤ K' := le_max_right _ _
    have hC' : 0 ≤ C' := le_max_right _ _
    -- `∑|F| ≤ √(#E K' X') √(C' X'^2) = √(K'C') √(#E/X') X'^2`
    have key : ∑ p ∈ E ×ˢ U i, |F i p| ≤
        Real.sqrt (K' * C') * Real.sqrt (((#E : ℕ) : ℝ) / X' i) * X' i ^ 2 := by
      calc ∑ p ∈ E ×ˢ U i, |F i p|
          ≤ Real.sqrt (#(E ×ˢ U i)) * Real.sqrt (∑ p ∈ E ×ˢ U i, F i p ^ 2) := hcs
        _ ≤ Real.sqrt (((#E : ℕ) : ℝ) * (K' * X' i)) * Real.sqrt (C' * X' i ^ 2) := by
            gcongr
            exact hsub.trans hYsq
        _ = Real.sqrt ((K' * C') * (((#E : ℕ) : ℝ) / X' i) * (X' i ^ 2) ^ 2) := by
            rw [← Real.sqrt_mul (by positivity)]
            congr 1
            field_simp
        _ = Real.sqrt (K' * C') * Real.sqrt (((#E : ℕ) : ℝ) / X' i) * X' i ^ 2 := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_sq (by positivity)]
    calc (X' i)⁻¹ ^ 2 * ∑ p ∈ E ×ˢ U i, |F i p|
        ≤ (X' i)⁻¹ ^ 2 *
          (Real.sqrt (K' * C') * Real.sqrt (((#E : ℕ) : ℝ) / X' i) * X' i ^ 2) := by
          gcongr
      _ = Real.sqrt (K' * C') * Real.sqrt (((#E : ℕ) : ℝ) / X' i) := by
          field_simp

end H4P.HL.C3
