import Mathlib

/-!
# Node T6 (Duet C): the sliding-interval average `eq:y-m-avg`

Blueprint node **T6** (paper v3, lines 315–321; `BLUEPRINT.md` §1c). With `N = H^k/W`, the
`y`-differenced first moment of `eq:y-diff` is rewritten as an average over sliding intervals
`I_u = (u, u + N]`, `u ∈ (X', 2X']`, of the interval counting operators `Λ_{I_u}`, at the cost of
a boundary error `O(N/X')`.

Formalized here:
* `sliding_avg` (abstract core): for `G : ℤ → ℝ` supported on `(A, A + X']` and `N ≥ 1`,
  `|X'^{-1} ∑_{x} G(x) - X'^{-1} ∑_{u ∈ (A, A+X']} N^{-1} ∑_{x ∈ (u, u+N]} G(x)|
     ≤ X'^{-1} ∑_{x ∈ (A, A+N]} |G(x)|`;
* `sliding_avg_of_bound`: if moreover `|G| ≤ B`, the error is `≤ N B / X'`;
* `y_m_avg_fixed_y`: the identity for the inner sum of `eq:y-diff` at one `y`, with
  `Λ_I(F_0,…,F_k) = (|I| H')^{-1} ∑_{x ∈ I} ∑_{m=1}^{H'} ∏_{j=0}^{k} F_j(x + P_j(m))`
  (`countOp`), when `F_0` is supported on `(X', 2X']` (as in the paper: `F_0^{(y)}` enforces
  `x' ∈ (X', 2X']`) and `|F_j| ≤ B_j`: error `≤ N ∏ B_j / X'`;
* `y_m_avg`: `eq:y-m-avg` itself, averaged over `|y| < X'` with the normalisation `1/X'`,
  for any family `F_j^{(y)}` with these properties: error `≤ 2 N B / X'` where
  `B` bounds `∏_j |F_j^{(y)}|` uniformly.

The quantities are arbitrary real-valued functions (no `SpecHL` object is needed).
Round 2: the paper's alternative "`I_u = (X', 3X']` when `N ≥ X'/2` at `k = d`" is
`y_m_full_fixed_y` / `y_m_full`: with the single interval `I = (X', 3X']` (so `|I| = 2X'`) the
inner first moment equals `2 Λ_I(F^{(y)})` *exactly* (no boundary error), because `F_0^{(y)}`
vanishes on `(2X', 3X']`; `y_m_full_avg` writes it in the sliding-average shape of `eq:y-m-avg`
with the constant family `I_u = (X', 3X']`.
-/

open Finset

namespace DigitSums.H4P.HL.C

/-- Shifted window sum: `∑_{x ∈ (u, u+N]} G x = ∑_{i < N} G (u + 1 + i)`. -/
lemma sum_Ioc_eq_sum_range (G : ℤ → ℝ) (u : ℤ) (N : ℕ) :
    ∑ x ∈ Ioc u (u + N), G x = ∑ i ∈ range N, G (u + 1 + i) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    have h : Ioc u (u + ((n + 1 : ℕ) : ℤ)) = insert (u + n + 1) (Ioc u (u + n)) := by
      ext x; simp only [mem_Ioc, mem_insert]; push_cast; omega
    rw [h, sum_insert (by simp)]
    rw [add_comm]; congr 1; ring_nf

/-- For `G` supported on `(A, A+X']` and `0 ≤ k`, the window `(A+k, A+k+X']` misses only the
initial piece `(A, A+k]`. -/
lemma sum_shift_window (G : ℤ → ℝ) (A : ℤ) (X' k : ℕ)
    (hsupp : ∀ x, x ∉ Ioc A (A + X') → G x = 0) :
    ∑ x ∈ Ioc (A + k) (A + k + X'), G x =
      ∑ x ∈ Ioc A (A + X'), G x - ∑ x ∈ Ioc A (A + X'), (if x ≤ A + k then G x else 0) := by
  rw [← sum_sub_distrib]
  have h1 : ∑ x ∈ Ioc (A + k) (A + k + X'), G x =
      ∑ x ∈ Ioc (A + k) (A + k + X'), (if x ≤ A + X' then G x else 0) := by
    apply sum_congr rfl
    intro x hx
    split_ifs with h
    · rfl
    · exact hsupp x (by simp only [mem_Ioc]; omega)
  rw [h1, ← sum_filter]
  have h2 : ∑ x ∈ Ioc A (A + X'), (G x - if x ≤ A + k then G x else 0) =
      ∑ x ∈ Ioc A (A + X'), (if A + k < x then G x else 0) := by
    apply sum_congr rfl
    intro x _
    split_ifs <;> first | (exfalso; omega) | ring
  rw [h2, ← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext x; simp only [mem_filter, mem_Ioc]; omega

/-- **T6, abstract core.** Sliding-interval averaging with boundary error controlled by the mass
of `G` on the first `N` points. -/
theorem sliding_avg (G : ℤ → ℝ) (A : ℤ) (X' N : ℕ) (hN : 0 < N)
    (hsupp : ∀ x, x ∉ Ioc A (A + X') → G x = 0) :
    |(1 / (X' : ℝ)) * ∑ x ∈ Ioc A (A + X'), G x -
        (1 / (X' : ℝ)) * ∑ u ∈ Ioc A (A + X'), (1 / (N : ℝ)) * ∑ x ∈ Ioc u (u + N), G x|
      ≤ (1 / (X' : ℝ)) * ∑ x ∈ Ioc A (A + N), |G x| := by
  set S := ∑ x ∈ Ioc A (A + X'), G x with hS
  set E : ℕ → ℝ := fun k => ∑ x ∈ Ioc A (A + X'), (if x ≤ A + ((k + 1 : ℕ) : ℤ) then G x else 0)
    with hE
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  -- swap the order of summation
  have hswap : ∑ u ∈ Ioc A (A + X'), (1 / (N : ℝ)) * ∑ x ∈ Ioc u (u + N), G x =
      (1 / (N : ℝ)) * ∑ k ∈ range N, (S - E k) := by
    rw [← mul_sum]
    congr 1
    simp_rw [sum_Ioc_eq_sum_range]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← sum_shift_window G A X' (k + 1) hsupp]
    rw [sum_Ioc_eq_sum_range]
    apply sum_congr rfl; intro i _; congr 1; push_cast; ring
  rw [hswap]
  have hSS : (1 / (N : ℝ)) * ∑ k ∈ range N, S = S := by
    rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  have key : (1 / (X' : ℝ)) * S - (1 / (X' : ℝ)) * ((1 / (N : ℝ)) * ∑ k ∈ range N, (S - E k)) =
      (1 / (X' : ℝ)) * ((1 / (N : ℝ)) * ∑ k ∈ range N, E k) := by
    rw [sum_sub_distrib, mul_sub (1 / (N : ℝ)), hSS]
    ring
  rw [key]
  -- each `|E k| ≤ ∑_{(A, A+N]} |G|`
  have hEk : ∀ k ∈ range N, |E k| ≤ ∑ x ∈ Ioc A (A + N), |G x| := by
    intro k hk
    have hk' : k < N := mem_range.mp hk
    simp only [hE]
    rw [← sum_filter]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [mem_filter, mem_Ioc] at hx ⊢
      omega
    · intro _ _ _; exact abs_nonneg _
  have hX0 : (0 : ℝ) ≤ 1 / (X' : ℝ) := by positivity
  rw [abs_mul, abs_of_nonneg hX0]
  apply mul_le_mul_of_nonneg_left _ hX0
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
  calc (1 / (N : ℝ)) * |∑ k ∈ range N, E k|
      ≤ (1 / (N : ℝ)) * ∑ k ∈ range N, |E k| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (N : ℝ)) * ∑ k ∈ range N, ∑ x ∈ Ioc A (A + N), |G x| :=
        mul_le_mul_of_nonneg_left (sum_le_sum hEk) (by positivity)
    _ = ∑ x ∈ Ioc A (A + N), |G x| := by
        rw [sum_const, card_range, nsmul_eq_mul]; field_simp

/-- **T6, with a pointwise bound.** If `|G| ≤ B` the boundary error is `≤ N B / X'`. -/
theorem sliding_avg_of_bound (G : ℤ → ℝ) (A : ℤ) (X' N : ℕ) (hN : 0 < N) (B : ℝ)
    (hB : ∀ x, |G x| ≤ B) (hsupp : ∀ x, x ∉ Ioc A (A + X') → G x = 0) :
    |(1 / (X' : ℝ)) * ∑ x ∈ Ioc A (A + X'), G x -
        (1 / (X' : ℝ)) * ∑ u ∈ Ioc A (A + X'), (1 / (N : ℝ)) * ∑ x ∈ Ioc u (u + N), G x|
      ≤ (N : ℝ) * B / X' := by
  refine (sliding_avg G A X' N hN hsupp).trans ?_
  have : ∑ x ∈ Ioc A (A + N), |G x| ≤ N * B := by
    calc ∑ x ∈ Ioc A (A + N), |G x| ≤ ∑ x ∈ Ioc A (A + N), B := sum_le_sum (fun x _ => hB x)
      _ = N * B := by rw [sum_const, Int.card_Ioc, nsmul_eq_mul]; simp
  calc (1 / (X' : ℝ)) * ∑ x ∈ Ioc A (A + N), |G x| ≤ (1 / (X' : ℝ)) * (N * B) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = (N : ℝ) * B / X' := by ring

/-- The interval counting operator
`Λ_I(F_0, …, F_k) = (|I| H')^{-1} ∑_{x ∈ I} ∑_{m=1}^{H'} ∏_{j=0}^{k} F_j(x + P_j(m))`. -/
noncomputable def countOp (I : Finset ℤ) (H' k : ℕ) (P : ℕ → ℕ → ℤ) (F : ℕ → ℤ → ℝ) : ℝ :=
  (1 / ((I.card : ℝ) * H')) *
    ∑ x ∈ I, ∑ m ∈ Icc 1 H', ∏ j ∈ range (k + 1), F j (x + P j m)

/-- **T6 at a fixed `y`.** The inner first moment of `eq:y-diff` equals the sliding average of
`Λ_{I_u}` over `u ∈ (X', 2X']`, `I_u = (u, u+N]`, up to `N ∏_j B_j / X'`, provided
`F_0` vanishes off `(X', 2X']`, `P_0 = 0`, and `|F_j| ≤ B_j`. -/
theorem y_m_avg_fixed_y (X' H' N k : ℕ) (hN : 0 < N) (P : ℕ → ℕ → ℤ) (F : ℕ → ℤ → ℝ)
    (hP0 : ∀ m, P 0 m = 0)
    (hF0 : ∀ x, x ∉ Ioc (X' : ℤ) (2 * X') → F 0 x = 0)
    (Bd : ℕ → ℝ) (hBd : ∀ j x, |F j x| ≤ Bd j) :
    |(1 / ((X' : ℝ) * H')) *
        ∑ x ∈ Ioc (X' : ℤ) (2 * X'), ∑ m ∈ Icc 1 H', ∏ j ∈ range (k + 1), F j (x + P j m) -
      (1 / (X' : ℝ)) * ∑ u ∈ Ioc (X' : ℤ) (2 * X'), countOp (Ioc u (u + N)) H' k P F|
      ≤ (N : ℝ) * (∏ j ∈ range (k + 1), Bd j) / X' := by
  set G : ℤ → ℝ := fun x =>
    (1 / (H' : ℝ)) * ∑ m ∈ Icc 1 H', ∏ j ∈ range (k + 1), F j (x + P j m) with hG
  have hwin : Ioc (X' : ℤ) (2 * X') = Ioc (X' : ℤ) (X' + X') := by
    congr 1; ring
  have hsupp : ∀ x, x ∉ Ioc (X' : ℤ) ((X' : ℤ) + X') → G x = 0 := by
    intro x hx
    rw [← hwin] at hx
    simp only [hG]
    rw [sum_eq_zero, mul_zero]
    intro m _
    apply prod_eq_zero (mem_range.mpr (Nat.succ_pos k))
    rw [hP0, add_zero]; exact hF0 x hx
  have hB : ∀ x, |G x| ≤ ∏ j ∈ range (k + 1), Bd j := by
    intro x
    have hBd0 : ∀ j, 0 ≤ Bd j := fun j => (abs_nonneg _).trans (hBd j 0)
    simp only [hG]
    rcases Nat.eq_zero_or_pos H' with h0 | hpos
    · subst h0; simp; exact prod_nonneg (fun j _ => hBd0 j)
    have hH : (0 : ℝ) < H' := by exact_mod_cast hpos
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (H' : ℝ))]
    calc (1 / (H' : ℝ)) * |∑ m ∈ Icc 1 H', ∏ j ∈ range (k + 1), F j (x + P j m)|
        ≤ (1 / (H' : ℝ)) * ∑ m ∈ Icc 1 H', ∏ j ∈ range (k + 1), Bd j := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
          rw [abs_prod]
          exact Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hBd j _)
      _ = ∏ j ∈ range (k + 1), Bd j := by
          rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; field_simp
  have main := sliding_avg_of_bound G (X' : ℤ) X' N hN _ hB hsupp
  rw [← hwin] at main
  convert main using 3
  · simp only [hG]; rw [← mul_sum]; ring
  · congr 1; apply sum_congr rfl; intro u _
    simp only [countOp, hG, Int.card_Ioc]
    have : ((u + N - u).toNat : ℝ) = N := by simp
    rw [this, ← mul_sum]; ring

/-- **T6, `eq:y-m-avg`.** For families `F_j^{(y)}`, `|y| < X'`, with `F_0^{(y)}` vanishing off
`(X', 2X']`, `P_0 = 0`, and `|F_j^{(y)}| ≤ B_j` (uniformly in `y`),
`X'^{-1} ∑_{|y|<X'} (X'H')^{-1} ∑_{x'} ∑_m ∏_j F_j^{(y)}(x'+P_j(m))
   = X'^{-1} ∑_{|y|<X'} X'^{-1} ∑_{u ∈ (X',2X']} Λ_{I_u}(F^{(y)}) + O(N/X')`,
with the explicit error `≤ 2 N ∏_j B_j / X'`. -/
theorem y_m_avg (X' H' N k : ℕ) (hN : 0 < N) (P : ℕ → ℕ → ℤ) (F : ℤ → ℕ → ℤ → ℝ)
    (hP0 : ∀ m, P 0 m = 0)
    (hF0 : ∀ y x, x ∉ Ioc (X' : ℤ) (2 * X') → F y 0 x = 0)
    (Bd : ℕ → ℝ) (hBd : ∀ y j x, |F y j x| ≤ Bd j) :
    |(1 / (X' : ℝ)) * ∑ y ∈ Ioo (-(X' : ℤ)) X', (1 / ((X' : ℝ) * H')) *
          ∑ x ∈ Ioc (X' : ℤ) (2 * X'), ∑ m ∈ Icc 1 H', ∏ j ∈ range (k + 1), F y j (x + P j m) -
      (1 / (X' : ℝ)) * ∑ y ∈ Ioo (-(X' : ℤ)) X',
        (1 / (X' : ℝ)) * ∑ u ∈ Ioc (X' : ℤ) (2 * X'), countOp (Ioc u (u + N)) H' k P (F y)|
      ≤ 2 * (N : ℝ) * (∏ j ∈ range (k + 1), Bd j) / X' := by
  rw [← mul_sub, ← sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (X' : ℝ))]
  have hBd0 : ∀ j, 0 ≤ Bd j := fun j => (abs_nonneg _).trans (hBd 0 j 0)
  have hprod0 : 0 ≤ ∏ j ∈ range (k + 1), Bd j := prod_nonneg (fun j _ => hBd0 j)
  have hcard : ((Ioo (-(X' : ℤ)) X').card : ℝ) ≤ 2 * X' := by
    rw [Int.card_Ioo]
    have : (X' - -(X' : ℤ) - 1).toNat ≤ 2 * X' := by omega
    exact_mod_cast this
  calc (1 / (X' : ℝ)) * |∑ y ∈ Ioo (-(X' : ℤ)) X', _|
      ≤ (1 / (X' : ℝ)) * ∑ y ∈ Ioo (-(X' : ℤ)) X',
          (N : ℝ) * (∏ j ∈ range (k + 1), Bd j) / X' := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
        exact y_m_avg_fixed_y X' H' N k hN P (F y) hP0 (hF0 y) Bd (hBd y)
    _ = (1 / (X' : ℝ)) * ((Ioo (-(X' : ℤ)) X').card *
          ((N : ℝ) * (∏ j ∈ range (k + 1), Bd j) / X')) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (1 / (X' : ℝ)) * (2 * X' * ((N : ℝ) * (∏ j ∈ range (k + 1), Bd j) / X')) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ 2 * (N : ℝ) * (∏ j ∈ range (k + 1), Bd j) / X' := by
        rcases Nat.eq_zero_or_pos X' with h0 | hpos
        · subst h0; simp
        · have : (0 : ℝ) < X' := by exact_mod_cast hpos
          apply le_of_eq; field_simp

/-- **T6, alternative `I_u = (X', 3X']`, fixed `y`.** Exact identity:
`(X'H')^{-1} ∑_{x ∈ (X',2X']} ∑_m ∏_j F_j(x + P_j m) = 2 Λ_{(X',3X']}(F)`. -/
theorem y_m_full_fixed_y (X' H' k : ℕ) (hX : 0 < X') (P : ℕ → ℕ → ℤ) (F : ℕ → ℤ → ℝ)
    (hP0 : ∀ m, P 0 m = 0)
    (hF0 : ∀ x, x ∉ Ioc (X' : ℤ) (2 * X') → F 0 x = 0) :
    (1 / ((X' : ℝ) * H')) *
        ∑ x ∈ Ioc (X' : ℤ) (2 * X'), ∑ m ∈ Icc 1 H', ∏ j ∈ range (k + 1), F j (x + P j m) =
      2 * countOp (Ioc (X' : ℤ) (3 * X')) H' k P F := by
  have hsub : Ioc (X' : ℤ) (2 * X') ⊆ Ioc (X' : ℤ) (3 * X') := by
    intro x; simp only [mem_Ioc]; omega
  have hext : ∑ x ∈ Ioc (X' : ℤ) (2 * X'), ∑ m ∈ Icc 1 H', ∏ j ∈ range (k + 1), F j (x + P j m) =
      ∑ x ∈ Ioc (X' : ℤ) (3 * X'), ∑ m ∈ Icc 1 H', ∏ j ∈ range (k + 1), F j (x + P j m) := by
    apply sum_subset hsub
    intro x _ hx
    apply sum_eq_zero; intro m _
    apply prod_eq_zero (mem_range.mpr (Nat.succ_pos k))
    rw [hP0, add_zero]; exact hF0 x hx
  have hcard : ((Ioc (X' : ℤ) (3 * X')).card : ℝ) = 2 * X' := by
    rw [Int.card_Ioc]
    have : ((3 * (X' : ℤ) - X').toNat) = 2 * X' := by omega
    rw [this]; push_cast; ring
  rw [hext, countOp, hcard]
  have hXr : (0 : ℝ) < X' := by exact_mod_cast hX
  rcases Nat.eq_zero_or_pos H' with h0 | hpos
  · subst h0; simp
  · have : (0 : ℝ) < H' := by exact_mod_cast hpos
    field_simp

/-- **T6, alternative `I_u = (X', 3X']`, averaged over `y`.** Exact form of `eq:y-m-avg`
with the constant interval family: no error term. -/
theorem y_m_full (X' H' k : ℕ) (hX : 0 < X') (P : ℕ → ℕ → ℤ) (F : ℤ → ℕ → ℤ → ℝ)
    (hP0 : ∀ m, P 0 m = 0)
    (hF0 : ∀ y x, x ∉ Ioc (X' : ℤ) (2 * X') → F y 0 x = 0) :
    (1 / (X' : ℝ)) * ∑ y ∈ Ioo (-(X' : ℤ)) X', (1 / ((X' : ℝ) * H')) *
          ∑ x ∈ Ioc (X' : ℤ) (2 * X'), ∑ m ∈ Icc 1 H', ∏ j ∈ range (k + 1), F y j (x + P j m) =
      (1 / (X' : ℝ)) * ∑ y ∈ Ioo (-(X' : ℤ)) X',
        2 * countOp (Ioc (X' : ℤ) (3 * X')) H' k P (F y) := by
  congr 1; apply sum_congr rfl; intro y _
  exact y_m_full_fixed_y X' H' k hX P (F y) hP0 (hF0 y)

/-- The same, in the shape `X'^{-1} ∑_y X'^{-1} ∑_{u ∈ (X',2X']} Λ_{I_u}` of `eq:y-m-avg` with
`I_u = (X', 3X']` for every `u`, up to the normalising factor `2 = |I_u|/X'`. -/
theorem y_m_full_avg (X' H' k : ℕ) (hX : 0 < X') (P : ℕ → ℕ → ℤ) (F : ℤ → ℕ → ℤ → ℝ)
    (hP0 : ∀ m, P 0 m = 0)
    (hF0 : ∀ y x, x ∉ Ioc (X' : ℤ) (2 * X') → F y 0 x = 0) :
    (1 / (X' : ℝ)) * ∑ y ∈ Ioo (-(X' : ℤ)) X', (1 / ((X' : ℝ) * H')) *
          ∑ x ∈ Ioc (X' : ℤ) (2 * X'), ∑ m ∈ Icc 1 H', ∏ j ∈ range (k + 1), F y j (x + P j m) =
      2 * ((1 / (X' : ℝ)) * ∑ y ∈ Ioo (-(X' : ℤ)) X',
        (1 / (X' : ℝ)) * ∑ _u ∈ Ioc (X' : ℤ) (2 * X'),
          countOp (Ioc (X' : ℤ) (3 * X')) H' k P (F y)) := by
  rw [y_m_full X' H' k hX P F hP0 hF0]
  have hXr : (0 : ℝ) < X' := by exact_mod_cast hX
  have hc : ((Ioc (X' : ℤ) (2 * X')).card : ℝ) = X' := by
    rw [Int.card_Ioc]
    have : ((2 * (X' : ℤ) - X').toNat) = X' := by omega
    rw [this]
  simp_rw [sum_const, nsmul_eq_mul, hc, mul_sum]
  apply sum_congr rfl; intro y _
  field_simp

end DigitSums.H4P.HL.C

#print axioms DigitSums.H4P.HL.C.sliding_avg
#print axioms DigitSums.H4P.HL.C.sliding_avg_of_bound
#print axioms DigitSums.H4P.HL.C.y_m_avg_fixed_y
#print axioms DigitSums.H4P.HL.C.y_m_avg
#print axioms DigitSums.H4P.HL.C.y_m_full_fixed_y
#print axioms DigitSums.H4P.HL.C.y_m_full
#print axioms DigitSums.H4P.HL.C.y_m_full_avg
