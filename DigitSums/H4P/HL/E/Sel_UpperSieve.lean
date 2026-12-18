import DigitSums.H4P.HL.C3.R1_ReduceToL2
import DigitSums.H4P.HL.E.Sel_HR57

/-!
# Duet E seat `Sel_`: `SelbergUpperSieve` as a proved node from HR Thm 5.7

Moderator ruling (PR 39, 18 Dec 02:12): HR Thm 5.7 (`Sel_HR57.HR_Thm5_7`) becomes the Input; "the
corrected bound (prime-power count, `𝔖 = 0` case, log weights) becomes a proved node".

Paper: H4 v7.3 (`notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex`), Section 3, l.250–252: "By Selberg's
upper bound sieve [HR74, Theorem 5.7] …, the number of `X < x ≤ 2X` for which all of them are prime
is `≪_d 𝔖_d(h) X (log X)^{-d-1}`, uniformly for `2 ≤ h ≤ X^{1/d}` with `𝔖_d(h) > 0`; if
`𝔖_d(h) = 0`, then some prime `p ≤ d+1` divides one of the `d+1` numbers for every `x`, so for
`X > d+1` there are no such `x`. The `x` for which some `x + h^j` is a prime power `p^k` with
`k ≥ 2` number `≪_d X^{1/2} log X`. Since every factor `Λ(·)` in `T_d(X;h)` is at most
`log(3X)`, it follows that `X^{-1} T_d(X;h) ≪_d 𝔖_d(h) + X^{-1/3}`."

Main result:
* `selbergUpperSieve_of_HR : HR_Thm5_7 → ∀ d ≥ 1, C3.Inputs.SelbergUpperSieve d` — exactly the
  Lean statement `C3.Inputs.SelbergUpperSieve d` (`HL/C3/R1_ReduceToL2.lean` l.62–64) that every
  consumer takes (`moment_bound`, `hlUniform_of_two`, `reduction_of_L2`, `R16_Assembly`,
  `R15_Contradiction`, `R13_PairCorr`, `E/H0d_ChainScale`, `E/H0d_MidDegree`, all through
  `moment_bound`).
* `selbergUpperSieve_all : HR_Thm5_7 → ∀ d, 2 ≤ d → C3.Inputs.SelbergUpperSieve d` — the form
  the consumers' `hsieve` argument has.

Proof (for `X ≥ max(3, d+1)` large and `2 ≤ h ≤ X^{1/d}`, `g = d+1`, `L = log 3X`):
1. `T_le` (log weights): every term of `T_d(X;h)` is `≤ L^g`, and it vanishes unless every
   `x + shift h j` is a prime power; so `T_d ≤ L^g (#A + g · P(⌊3X⌋))`, where `A` = the `x` with all
   `x + shift h j` prime and `P(N)` = number of proper prime powers `p^k ≤ N`, `k ≥ 2`.
2. `ppCount_le`, `ppCount_real_le` (prime-power count): `P(N) ≤ (⌊√N⌋+1)(log₂ N + 1)`, so
   `P(⌊3X⌋) ≤ 9 √X L`; with `eventually_B`, `g L^g P ≤ X^{2/3}` for large `X`.
3. `𝔖 > 0` case (every `ν_p(h) < p`): HR Thm 5.7 with `a_i = 1`, `b_i = shift h i`, `x = 2X`,
   `y = X`. Here `ρ(p) = ν_p(h)` (`rho_eq_nu`), HR's product is `𝔖_d(h)` (`HR_prod_eq`),
   `E ≠ 0` (`E_ne_zero`), `|E| ≤ X^{g²}` (`E_abs_le`), so the error factor is `≤ 1 + K⁺(g² + 3)`.
4. `𝔖 = 0` case (some `ν_p(h) = p`, hence `p ≤ d + 1`): `#A = 0` for `X ≥ d + 1` (`Aset_card_zero`).
5. Assembly: `T_d/X ≤ 4^g g! M 𝔖_d(h) + X^{-1/3} ≤ C (𝔖_d(h) + X^{-1/3})`.

Status: DRAFT (written without compiling; `/home/claude/gate/READY` was absent).
-/

open Filter Finset Real
open H4P.SpecHL

namespace H4P.HL.E.Sel

/-! ### Elementary facts -/

theorem one_lt_log_three : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact Real.exp_one_lt_d9.trans (by norm_num)

theorem shift_le (h d j : ℕ) (hh : 1 ≤ h) (hj : j ≤ d) : shift h j ≤ h ^ d := by
  unfold shift
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.pow_le_pow_right (by omega) hj

theorem shift_inj (h : ℕ) (hh : 2 ≤ h) {i j : ℕ} (hij : shift h i = shift h j) : i = j := by
  have hp : ∀ k, h ^ k ≠ 0 := fun k => (pow_pos (by omega : 0 < h) k).ne'
  unfold shift at hij
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · omega
  · rw [if_pos hi, if_neg hj] at hij; exact absurd hij.symm (hp j)
  · rw [if_neg hi, if_pos hj] at hij; exact absurd hij (hp i)
  · rw [if_neg hi, if_neg hj] at hij; exact Nat.pow_right_injective hh hij

/-- `h ≤ X^{1/d}` gives `h^d ≤ X`. -/
theorem pow_le_of_le_rpow {d h : ℕ} {X : ℝ} (hd : 1 ≤ d) (hX : 0 ≤ X)
    (hhX : (h : ℝ) ≤ X ^ (1 / (d : ℝ))) : (h : ℝ) ^ d ≤ X := by
  calc (h : ℝ) ^ d ≤ (X ^ (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg h) hhX d
    _ = X := by rw [one_div]; exact Real.rpow_inv_natCast_pow hX (by omega)

theorem shift_real_le (d h : ℕ) (X : ℝ) (hh : 1 ≤ h) (hhd : (h : ℝ) ^ d ≤ X) :
    ∀ j ∈ range (d + 1), (shift h j : ℝ) ≤ X := by
  intro j hj
  have h1 : ((shift h j : ℕ) : ℝ) ≤ ((h ^ d : ℕ) : ℝ) :=
    Nat.cast_le.mpr (shift_le h d j hh (by rw [mem_range] at hj; omega))
  rw [Nat.cast_pow] at h1
  linarith

theorem win_bounds (X : ℝ) (hX : 0 ≤ X) : ∀ x ∈ win X, X < (x : ℝ) ∧ (x : ℝ) ≤ 2 * X := by
  intro x hx
  unfold win at hx
  rw [mem_Ioc] at hx
  exact ⟨(Nat.floor_lt hX).mp hx.1, (Nat.cast_le.mpr hx.2).trans (Nat.floor_le (by linarith))⟩

/-! ### 1. Proper prime powers are rare -/

/-- `P(N) = #{1 ≤ n ≤ N : n = p^k, k ≥ 2}` (prime powers that are not primes). -/
def ppCount (N : ℕ) : ℕ := ((Icc 1 N).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card

/-- `P(N) ≤ (⌊√N⌋ + 1)(⌊log₂ N⌋ + 1)`: `p^k ↦ (p, k)` is injective, with `p² ≤ N`, `2^k ≤ N`. -/
theorem ppCount_le (N : ℕ) : ppCount N ≤ (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by
  unfold ppCount
  calc ((Icc 1 N).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)).card
      ≤ (range (Nat.sqrt N + 1) ×ˢ range (Nat.log 2 N + 1)).card := by
        refine card_le_card_of_injOn (fun n => (n.minFac, n.factorization n.minFac)) ?_ ?_
        · intro n hn
          have hn' := mem_filter.mp (mem_coe.mp hn)
          rw [mem_Icc] at hn'
          obtain ⟨⟨_, hnN⟩, hpp, hnp⟩ := hn'
          obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
          have hk1 : k ≠ 1 := by
            rintro rfl
            exact hnp (by rwa [pow_one])
          have hk2 : 2 ≤ k := by omega
          apply mem_coe.mpr
          simp only [mem_product, mem_range, hp.pow_minFac (by omega : k ≠ 0),
            hp.factorization_pow, Finsupp.single_eq_same]
          constructor
          · have h1 : p * p ≤ N :=
              calc p * p = p ^ 2 := (sq p).symm
                _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
                _ ≤ N := hnN
            have := Nat.le_sqrt.mpr h1
            omega
          · have h1 : 2 ^ k ≤ N := (Nat.pow_le_pow_left hp.two_le k).trans hnN
            have := Nat.le_log_of_pow_le (by norm_num) h1
            omega
        · intro m hm n hn hmn
          have hm' := (mem_filter.mp (mem_coe.mp hm)).2.1
          have hn' := (mem_filter.mp (mem_coe.mp hn)).2.1
          simp only [Prod.mk.injEq] at hmn
          calc m = m.minFac ^ m.factorization m.minFac := hm'.minFac_pow_factorization_eq.symm
            _ = n.minFac ^ n.factorization n.minFac := congrArg₂ (· ^ ·) hmn.1 hmn.2
            _ = n := hn'.minFac_pow_factorization_eq
    _ = (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by rw [card_product, card_range, card_range]

/-- `P(⌊3X⌋) ≤ 9 √X log(3X)` for `X ≥ 1`. -/
theorem ppCount_real_le (X : ℝ) (hX : 1 ≤ X) :
    (ppCount ⌊3 * X⌋₊ : ℝ) ≤ 9 * √X * Real.log (3 * X) := by
  have hX0 : 0 ≤ X := by linarith
  set N := ⌊3 * X⌋₊ with hN
  have hN3 : 3 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hNX : (N : ℝ) ≤ 3 * X := Nat.floor_le (by linarith)
  have hL1 : 1 ≤ Real.log (3 * X) :=
    (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by linarith))).le
  -- `⌊√N⌋ ≤ 2 √X`
  have hs : (Nat.sqrt N : ℝ) ≤ 2 * √X := by
    have h1 : (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) ≤ N := by exact_mod_cast Nat.sqrt_le N
    have h2 : (2 * √X) * (2 * √X) = 4 * X := by
      calc (2 * √X) * (2 * √X) = 4 * (√X * √X) := by ring
        _ = 4 * X := by rw [Real.mul_self_sqrt hX0]
    have h3 : 0 ≤ 2 * √X := by positivity
    have h4 : (0 : ℝ) ≤ Nat.sqrt N := Nat.cast_nonneg _
    nlinarith
  -- `⌊log₂ N⌋ ≤ 2 log(3X)`
  have hl : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (3 * X) := by
    have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h2 : (2 : ℝ) ^ Nat.log 2 N ≤ 3 * X := by
      have : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
      push_cast at this
      linarith
    have h3 : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (3 * X) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
    have hk0 : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hk0
    linarith
  have hc : (ppCount N : ℝ) ≤ ((Nat.sqrt N : ℝ) + 1) * ((Nat.log 2 N : ℝ) + 1) := by
    exact_mod_cast ppCount_le N
  have hsX : 1 ≤ √X := Real.one_le_sqrt.mpr hX
  calc (ppCount N : ℝ) ≤ ((Nat.sqrt N : ℝ) + 1) * ((Nat.log 2 N : ℝ) + 1) := hc
    _ ≤ (3 * √X) * (3 * Real.log (3 * X)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = 9 * √X * Real.log (3 * X) := by ring

/-- For large `X`: `g · log(3X)^g · 9 √X log(3X) ≤ X^{2/3}`. -/
theorem eventually_B (g : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      (g : ℝ) * Real.log (3 * X) ^ g * (9 * √X * Real.log (3 * X)) ≤ X ^ (2 / 3 : ℝ) := by
  have h1 := H4P.HL.C3.eventually_log_pow_le g (1 / 12) 1 0 (by norm_num) one_pos le_rfl
  have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 12 by norm_num)).eventually_ge_atTop
    (9 * (g : ℝ) / 2)
  filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with X hX1 hX2 hX
  rw [add_zero, rpow_one] at hX1
  have hX0 : 0 < X := by linarith
  have hr0 : 0 ≤ X ^ (1 / 12 : ℝ) := rpow_nonneg hX0.le _
  have hL0 : 0 ≤ Real.log (3 * X) := Real.log_nonneg (by linarith)
  have hp : 0 ≤ 2 * Real.log (3 * X) ^ (g + 1) := mul_nonneg (by norm_num) (pow_nonneg hL0 _)
  have hm : (9 * (g : ℝ) / 2) * (2 * Real.log (3 * X) ^ (g + 1)) ≤
      X ^ (1 / 12 : ℝ) * X ^ (1 / 12 : ℝ) := mul_le_mul hX2 hX1 hp hr0
  calc (g : ℝ) * Real.log (3 * X) ^ g * (9 * √X * Real.log (3 * X))
      = (9 * (g : ℝ) / 2) * (2 * Real.log (3 * X) ^ (g + 1)) * √X := by ring
    _ ≤ (X ^ (1 / 12 : ℝ) * X ^ (1 / 12 : ℝ)) * √X :=
        mul_le_mul_of_nonneg_right hm (Real.sqrt_nonneg X)
    _ = X ^ (2 / 3 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← rpow_add hX0, ← rpow_add hX0]; norm_num

/-! ### 2. Log weights: `T_d ≤ L^g (#A + g · P(⌊3X⌋))` -/

/-- `A`: the `x ∈ (X, 2X]` with every `x + shift h j` (`0 ≤ j ≤ d`) prime. -/
noncomputable def Aset (d : ℕ) (X : ℝ) (h : ℕ) : Finset ℕ :=
  (win X).filter (fun x => ∀ j ∈ range (d + 1), (x + shift h j).Prime)

theorem T_le (d : ℕ) (X : ℝ) (hX : 1 ≤ X) (h : ℕ) (hh : 1 ≤ h) (hhd : (h : ℝ) ^ d ≤ X) :
    T d X h ≤ Real.log (3 * X) ^ (d + 1) *
      (((Aset d X h).card : ℝ) + ((d + 1 : ℕ) : ℝ) * (ppCount ⌊3 * X⌋₊ : ℝ)) := by
  set L := Real.log (3 * X) with hLdef
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hsh := shift_real_le d h X hh hhd
  have hwin := win_bounds X (by linarith)
  have hn3 : ∀ x ∈ win X, ∀ j ∈ range (d + 1), ((x + shift h j : ℕ) : ℝ) ≤ 3 * X := by
    intro x hx j hj
    push_cast
    linarith [(hwin x hx).2, hsh j hj]
  have hxpos : ∀ x ∈ win X, 0 < x := by
    intro x hx
    have : (0 : ℝ) < x := by linarith [(hwin x hx).1]
    exact_mod_cast this
  have hvM : ∀ x ∈ win X, ∀ j ∈ range (d + 1), vM (x + shift h j) ≤ L := by
    intro x hx j hj
    have hpos : 0 < x + shift h j := by have := hxpos x hx; omega
    try unfold vM
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    exact Real.log_le_log (by exact_mod_cast hpos) (hn3 x hx j hj)
  -- pointwise bound
  have hpt : ∀ x ∈ win X, ∏ j ∈ range (d + 1), vM (x + shift h j) ≤
      L ^ (d + 1) * ((if (∀ j ∈ range (d + 1), (x + shift h j).Prime) then (1 : ℝ) else 0) +
        ∑ j ∈ range (d + 1),
          if (IsPrimePow (x + shift h j) ∧ ¬ (x + shift h j).Prime) then (1 : ℝ) else 0) := by
    intro x hx
    have hLp : 0 ≤ L ^ (d + 1) := pow_nonneg hL0 _
    have hle : ∏ j ∈ range (d + 1), vM (x + shift h j) ≤ L ^ (d + 1) := by
      calc ∏ j ∈ range (d + 1), vM (x + shift h j) ≤ ∏ _j ∈ range (d + 1), L :=
            prod_le_prod₀ (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) (hvM x hx)
        _ = L ^ (d + 1) := by rw [prod_const, card_range]
    have hS0 : 0 ≤ ∑ j ∈ range (d + 1),
        (if (IsPrimePow (x + shift h j) ∧ ¬ (x + shift h j).Prime) then (1 : ℝ) else 0) :=
      sum_nonneg fun _ _ => by split_ifs <;> norm_num
    by_cases hA : ∀ j ∈ range (d + 1), (x + shift h j).Prime
    · rw [if_pos hA]
      nlinarith [mul_nonneg hLp hS0, hle]
    · rw [if_neg hA, zero_add]
      obtain ⟨j, hj, hnp⟩ : ∃ j ∈ range (d + 1), ¬ (x + shift h j).Prime := by
        push_neg at hA; exact hA
      by_cases hpp : IsPrimePow (x + shift h j)
      · have hfj : (if (IsPrimePow (x + shift h j) ∧ ¬ (x + shift h j).Prime) then (1 : ℝ)
            else 0) = 1 := if_pos ⟨hpp, hnp⟩
        have h1 : (1 : ℝ) ≤ ∑ i ∈ range (d + 1),
            (if (IsPrimePow (x + shift h i) ∧ ¬ (x + shift h i).Prime) then (1 : ℝ) else 0) :=
          hfj.symm.le.trans (single_le_sum
            (f := fun i => if (IsPrimePow (x + shift h i) ∧ ¬ (x + shift h i).Prime) then (1 : ℝ)
              else 0)
            (fun i _ => by split_ifs <;> norm_num) hj)
        calc ∏ i ∈ range (d + 1), vM (x + shift h i) ≤ L ^ (d + 1) := hle
          _ = L ^ (d + 1) * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 hLp
      · have h0 : ∏ i ∈ range (d + 1), vM (x + shift h i) = 0 :=
          prod_eq_zero hj (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp)
        rw [h0]
        exact mul_nonneg hLp hS0
  -- sum over `x`
  have hsum : T d X h ≤ L ^ (d + 1) *
      (∑ x ∈ win X, (if (∀ j ∈ range (d + 1), (x + shift h j).Prime) then (1 : ℝ) else 0) +
        ∑ j ∈ range (d + 1), ∑ x ∈ win X,
          (if (IsPrimePow (x + shift h j) ∧ ¬ (x + shift h j).Prime) then (1 : ℝ) else 0)) := by
    calc T d X h = ∑ x ∈ win X, ∏ j ∈ range (d + 1), vM (x + shift h j) := rfl
      _ ≤ ∑ x ∈ win X, L ^ (d + 1) *
            ((if (∀ j ∈ range (d + 1), (x + shift h j).Prime) then (1 : ℝ) else 0) +
              ∑ j ∈ range (d + 1),
                if (IsPrimePow (x + shift h j) ∧ ¬ (x + shift h j).Prime) then (1 : ℝ)
                else 0) := sum_le_sum hpt
      _ = _ := by rw [← mul_sum, sum_add_distrib, sum_comm]
  have hA' : ∑ x ∈ win X, (if (∀ j ∈ range (d + 1), (x + shift h j).Prime) then (1 : ℝ) else 0)
      = ((Aset d X h).card : ℝ) := by
    rw [sum_boole]; try rfl
  have hB' : ∑ j ∈ range (d + 1), ∑ x ∈ win X,
        (if (IsPrimePow (x + shift h j) ∧ ¬ (x + shift h j).Prime) then (1 : ℝ) else 0)
      ≤ ((d + 1 : ℕ) : ℝ) * (ppCount ⌊3 * X⌋₊ : ℝ) := by
    calc _ ≤ ∑ _j ∈ range (d + 1), (ppCount ⌊3 * X⌋₊ : ℝ) := by
          apply sum_le_sum
          intro j hj
          rw [sum_boole]
          have hcard : ((win X).filter
              (fun x => IsPrimePow (x + shift h j) ∧ ¬ (x + shift h j).Prime)).card
              ≤ ppCount ⌊3 * X⌋₊ := by
            unfold ppCount
            refine card_le_card_of_injOn (fun x => x + shift h j) ?_ ?_
            · intro x hx
              have hx' := mem_filter.mp (mem_coe.mp hx)
              simp only [mem_coe, mem_filter, mem_Icc]
              refine ⟨⟨?_, Nat.le_floor (hn3 x hx'.1 j hj)⟩, hx'.2⟩
              have := hxpos x hx'.1
              omega
            · intro a _ b _ hab
              exact Nat.add_right_cancel hab
          exact_mod_cast hcard
      _ = ((d + 1 : ℕ) : ℝ) * (ppCount ⌊3 * X⌋₊ : ℝ) := by
          rw [sum_const, card_range, nsmul_eq_mul]
  rw [hA'] at hsum
  calc T d X h ≤ _ := hsum
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hL0 _)

/-! ### 3. The forms `x, x + h, …, x + h^d` in HR's notation -/

/-- `a_i = 1`. -/
def aOne (d : ℕ) : Fin (d + 1) → ℤ := fun _ => 1

/-- `b_i = shift h i` (`= 0, h, h², …, h^d`). -/
def bSh (d h : ℕ) : Fin (d + 1) → ℤ := fun i => ((shift h i : ℕ) : ℤ)

/-- `E ≠ 0`: the shifts `0, h, …, h^d` are distinct for `h ≥ 2`. -/
theorem E_ne_zero (d h : ℕ) (hh : 2 ≤ h) : HR_E (aOne d) (bSh d h) ≠ 0 := by
  unfold HR_E aOne bSh
  simp only [prod_const_one, one_mul]
  rw [prod_ne_zero_iff]
  intro q hq h0
  have hlt : q.1 < q.2 := (mem_filter.mp hq).2
  have h1 : shift h q.2 = shift h q.1 := by
    have := sub_eq_zero.mp h0
    exact_mod_cast this
  have h2 : (q.2 : ℕ) = q.1 := shift_inj h hh h1
  rw [Fin.lt_def] at hlt
  omega

/-- `|E| ≤ X^{g²}` when all shifts lie in `[0, X]`. -/
theorem E_abs_le (d h : ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hsh : ∀ j ∈ range (d + 1), (shift h j : ℝ) ≤ X) :
    |(HR_E (aOne d) (bSh d h) : ℝ)| ≤ X ^ ((d + 1) * (d + 1)) := by
  unfold HR_E aOne bSh
  simp only [prod_const_one, one_mul]
  push_cast
  rw [abs_prod]
  calc ∏ q ∈ (univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun q => q.1 < q.2),
        |(shift h q.2 : ℝ) - (shift h q.1 : ℝ)|
      ≤ ∏ _q ∈ (univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun q => q.1 < q.2), X := by
        apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro q _
        have h2 := hsh q.2 (mem_range.mpr q.2.isLt)
        have h1 := hsh q.1 (mem_range.mpr q.1.isLt)
        have h2' : (0 : ℝ) ≤ shift h q.2 := Nat.cast_nonneg _
        have h1' : (0 : ℝ) ≤ shift h q.1 := Nat.cast_nonneg _
        rw [abs_le]; constructor <;> linarith
    _ = X ^ ((univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun q => q.1 < q.2)).card :=
        prod_const _
    _ ≤ X ^ ((d + 1) * (d + 1)) := by
        apply pow_le_pow_right₀ hX
        calc ((univ : Finset (Fin (d + 1) × Fin (d + 1))).filter (fun q => q.1 < q.2)).card
            ≤ (univ : Finset (Fin (d + 1) × Fin (d + 1))).card := card_filter_le _ _
          _ = (d + 1) * (d + 1) := by simp

/-- `ρ(p) = ν_p(h)`: the roots of `∏ (n + shift h i) mod p` are the `−shift h i`. -/
theorem rho_eq_nu (d h p : ℕ) (hp : p.Prime) : HR_rho (aOne d) (bSh d h) p = nu d h p := by
  haveI := Fact.mk hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hinj : Set.InjOn (fun n : ℕ => -((n : ZMod p))) ((range p : Finset ℕ) : Set ℕ) := by
    intro m hm n hn hmn
    have hm' : m < p := mem_range.mp (mem_coe.mp hm)
    have hn' : n < p := mem_range.mp (mem_coe.mp hn)
    have h1 : (m : ZMod p) = n := neg_inj.mp hmn
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hm', Nat.mod_eq_of_lt hn'] at h1
    exact h1
  unfold HR_rho nu
  rw [← card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset _ _)))]
  congr 1
  ext z
  simp only [mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨n, ⟨_, hprod⟩, rfl⟩
    simp only [aOne, bSh, Int.cast_prod, Int.cast_add, Int.cast_mul, Int.cast_one,
      Int.cast_natCast, one_mul] at hprod
    obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.mp hprod
    exact ⟨(i : ℕ), i.isLt, by linear_combination hi⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(-((shift h j : ℕ) : ZMod p)).val, ⟨ZMod.val_lt _, ?_⟩, ?_⟩
    · simp only [aOne, bSh, Int.cast_prod, Int.cast_add, Int.cast_mul, Int.cast_one,
        Int.cast_natCast, one_mul, ZMod.natCast_zmod_val]
      exact prod_eq_zero (mem_univ (⟨j, hj⟩ : Fin (d + 1))) (by simp)
    · simp only [ZMod.natCast_zmod_val, neg_neg]

/-- HR's product is the singular series: `(1 − (ν−1)/(p−1))(1 − 1/p)^{−d} = (1 − ν/p)(1 − 1/p)^{−(d+1)}`. -/
theorem HR_prod_eq (d h : ℕ) : HR_prod (aOne d) (bSh d h) = Sd d h := by
  unfold HR_prod Sd
  apply tprod_congr
  intro p
  rw [rho_eq_nu d h p p.2, Nat.add_sub_cancel]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast p.2.two_le
  have hP0 : (p : ℝ) ≠ 0 := by linarith
  have hP1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have key : 1 - ((nu d h p : ℝ) - 1) / ((p : ℝ) - 1)
      = (1 - (nu d h p : ℝ) / (p : ℝ)) / (1 - 1 / (p : ℝ)) := by
    field_simp
    ring
  rw [key, div_div, ← pow_succ']

/-- The sifted set `A` injects into HR's count with `x = 2X`, `y = X`. -/
theorem Aset_card_le (d : ℕ) (X : ℝ) (h : ℕ) (hX : 0 ≤ X) :
    (Aset d X h).card ≤ HR_count (aOne d) (bSh d h) (2 * X) X := by
  unfold HR_count Aset
  refine card_le_card_of_injOn (fun x : ℕ => (x : ℤ)) ?_ ?_
  · intro x hx
    have hx' := mem_filter.mp (mem_coe.mp hx)
    have hb := win_bounds X hX x hx'.1
    apply mem_coe.mpr
    simp only [mem_filter, mem_Ioc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [show 2 * X - X = X by ring, Int.floor_lt]; push_cast; exact hb.1
    · rw [Int.le_floor]; push_cast; exact hb.2
    · intro i
      have hpr := hx'.2 i (mem_range.mpr i.isLt)
      have he : aOne d i * (x : ℤ) + bSh d h i = ((x + shift h i : ℕ) : ℤ) := by
        simp [aOne, bSh]
      rw [he, Int.natAbs_natCast]
      exact ⟨by exact_mod_cast hpr.pos, hpr⟩
  · intro a _ b _ hab
    exact Nat.cast_injective hab

/-- **The `𝔖 = 0` case.** If `ν_p(h) = p` for a prime `p` (so `p ≤ d + 1` and every residue class
mod `p` is hit by a shift), then for `X ≥ d + 1` no `x ∈ (X, 2X]` has all `x + shift h j` prime. -/
theorem Aset_card_zero (d : ℕ) (X : ℝ) (h p : ℕ) (hp : p.Prime) (hnu : p ≤ nu d h p)
    (hXd : (d : ℝ) + 1 ≤ X) : (Aset d X h).card = 0 := by
  haveI := Fact.mk hp
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hX : 0 ≤ X := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hnu' : nu d h p = p := le_antisymm (H4P.HL2b.nu_le_p d h p hp) hnu
  have hpd : p ≤ d + 1 := hnu' ▸ H4P.HL2b.nu_le_succ d h p
  have huniv : (range (d + 1)).image (fun j => ((shift h j : ℕ) : ZMod p)) = univ := by
    apply eq_univ_of_card
    rw [ZMod.card]
    exact hnu'
  rw [card_eq_zero, Aset, filter_eq_empty_iff]
  intro x hx hall
  have hz : ∃ j ∈ range (d + 1), ((shift h j : ℕ) : ZMod p) = -((x : ℕ) : ZMod p) := by
    have := mem_univ (-((x : ℕ) : ZMod p))
    rw [← huniv, mem_image] at this
    exact this
  obtain ⟨j, hj, hjx⟩ := hz
  have hdvd : p ∣ x + shift h j := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    linear_combination hjx
  have heq : p = x + shift h j := (Nat.prime_dvd_prime_iff_eq hp (hall j hj)).mp hdvd
  have hb := win_bounds X hX x hx
  have hxp : (x : ℝ) ≤ (p : ℝ) := by
    have : x ≤ p := by omega
    exact_mod_cast this
  have hpd' : (p : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hpd
  linarith [hb.1]

/-! ### 4. Assembly -/

/-- **`SelbergUpperSieve` is a proved node** (CONDITIONAL on the Input `HR_Thm5_7` only): for every
`d ≥ 1` there is `C = C(d)` with `X^{-1} T_d(X;h) ≤ C (𝔖_d(h) + X^{-1/3})` for all large `X` and all
`2 ≤ h ≤ X^{1/d}` — exactly `C3.Inputs.SelbergUpperSieve d`. -/
theorem selbergUpperSieve_of_HR (hHR : HR_Thm5_7) (d : ℕ) (hd : 1 ≤ d) :
    H4P.HL.C3.Inputs.SelbergUpperSieve d := by
  obtain ⟨K, hK⟩ := hHR (d + 1) (by omega)
  set M : ℝ := 1 + max K 0 * (((d : ℝ) + 1) * ((d : ℝ) + 1) + 3) with hMdef
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (by positivity))
  set C0 : ℝ := 2 ^ (d + 1) * 2 ^ (d + 1) * ((d + 1).factorial : ℝ) * M with hC0def
  have hC01 : 1 ≤ C0 := by
    have h2 : (1 : ℝ) ≤ 2 ^ (d + 1) := one_le_pow₀ (by norm_num)
    have hf : (1 : ℝ) ≤ ((d + 1).factorial : ℝ) := by
      have : 1 ≤ (d + 1).factorial := Nat.factorial_pos (d + 1)
      exact_mod_cast this
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 h2) hf) hM1
  refine ⟨C0, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_ge_atTop ((d : ℝ) + 1),
    eventually_B (d + 1)] with X hX3 hXd hB
  intro h hh2 hhX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hh1 : 1 ≤ h := by omega
  have hhd : (h : ℝ) ^ d ≤ X := pow_le_of_le_rpow hd hX0.le hhX
  have hS : 0 ≤ Sd d h := H4P.HL2b.Sd_nonneg d h
  have hsh := shift_real_le d h X hh1 hhd
  have hℓ : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog3 : Real.log 3 ≤ Real.log X := Real.log_le_log (by norm_num) hX3
  have hL2 : Real.log (3 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith
  have hL1 : 1 ≤ Real.log (3 * X) :=
    (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by linarith))).le
  have hL0 : 0 ≤ Real.log (3 * X) := by linarith
  set MainA : ℝ := 2 ^ (d + 1) * ((d + 1).factorial : ℝ) * Sd d h * (X / Real.log X ^ (d + 1))
    with hMainA
  have hMainA0 : 0 ≤ MainA :=
    mul_nonneg (mul_nonneg (by positivity) hS) (div_nonneg hX0.le (pow_nonneg hℓ.le _))
  -- the sifted count `#A`
  have hAb : ((Aset d X h).card : ℝ) ≤ MainA * M := by
    by_cases hall : ∀ p : ℕ, p.Prime → nu d h p < p
    · -- `𝔖_d(h) > 0`: HR Thm 5.7
      have hρ : ∀ p : ℕ, p.Prime → HR_rho (aOne d) (bSh d h) p < p := fun p hp => by
        rw [rho_eq_nu d h p hp]; exact hall p hp
      have hc := hK (aOne d) (bSh d h) (E_ne_zero d h hh2) hρ (2 * X) X (by linarith)
        (by linarith)
      rw [HR_prod_eq] at hc
      have hE1 : (1 : ℝ) ≤ |(HR_E (aOne d) (bSh d h) : ℝ)| := by
        have := Int.one_le_abs (E_ne_zero d h hh2)
        exact_mod_cast this
      have hEX := E_abs_le d h X hX1 hsh
      have hlE1 : 1 ≤ Real.log (3 * |(HR_E (aOne d) (bSh d h) : ℝ)|) :=
        (one_lt_log_three.trans_le (Real.log_le_log (by norm_num) (by linarith))).le
      -- the error term `s = (log log 3y + log log 3|E|)/log y` at `y = X`
      have hs0 : 0 ≤ (Real.log (Real.log (3 * X)) +
          Real.log (Real.log (3 * |(HR_E (aOne d) (bSh d h) : ℝ)|))) / Real.log X :=
        div_nonneg (add_nonneg (Real.log_nonneg hL1) (Real.log_nonneg hlE1)) hℓ.le
      have hs1 : (Real.log (Real.log (3 * X)) +
          Real.log (Real.log (3 * |(HR_E (aOne d) (bSh d h) : ℝ)|))) / Real.log X ≤
          ((d : ℝ) + 1) * ((d : ℝ) + 1) + 3 := by
        rw [div_le_iff₀ hℓ]
        have e1 : Real.log (Real.log (3 * X)) ≤ 2 * Real.log X :=
          (Real.log_le_self hL0).trans hL2
        have hn : (((d + 1) * (d + 1) : ℕ) : ℝ) = ((d : ℝ) + 1) * ((d : ℝ) + 1) := by
          norm_cast
        have e2 : Real.log (3 * |(HR_E (aOne d) (bSh d h) : ℝ)|) ≤
            Real.log 3 + ((d : ℝ) + 1) * ((d : ℝ) + 1) * Real.log X := by
          calc Real.log (3 * |(HR_E (aOne d) (bSh d h) : ℝ)|)
              ≤ Real.log (3 * X ^ ((d + 1) * (d + 1))) :=
                Real.log_le_log (by linarith) (by linarith)
            _ = Real.log 3 + ((d : ℝ) + 1) * ((d : ℝ) + 1) * Real.log X := by
                rw [Real.log_mul (by norm_num) (pow_ne_zero _ hX0.ne'), Real.log_pow, hn]
        have e3 : Real.log (Real.log (3 * |(HR_E (aOne d) (bSh d h) : ℝ)|)) ≤
            Real.log (3 * |(HR_E (aOne d) (bSh d h) : ℝ)|) := Real.log_le_self (by linarith)
        linarith
      have hF : 1 + K * ((Real.log (Real.log (3 * X)) +
          Real.log (Real.log (3 * |(HR_E (aOne d) (bSh d h) : ℝ)|))) / Real.log X) ≤ M := by
        have f1 := mul_le_mul_of_nonneg_right (le_max_left K 0) hs0
        have f2 := mul_le_mul_of_nonneg_left hs1 (le_max_right K 0)
        rw [hMdef]; linarith
      calc ((Aset d X h).card : ℝ) ≤ (HR_count (aOne d) (bSh d h) (2 * X) X : ℝ) := by
            exact_mod_cast Aset_card_le d X h hX0.le
        _ ≤ MainA * (1 + K * ((Real.log (Real.log (3 * X)) +
              Real.log (Real.log (3 * |(HR_E (aOne d) (bSh d h) : ℝ)|))) / Real.log X)) := hc
        _ ≤ MainA * M := mul_le_mul_of_nonneg_left hF hMainA0
    · -- `𝔖_d(h) = 0`: no `x` at all
      push_neg at hall
      obtain ⟨p, hp, hnu⟩ := hall
      rw [Aset_card_zero d X h p hp hnu hXd]
      push_cast
      exact mul_nonneg hMainA0 (by linarith)
  -- the main term
  have hApart : Real.log (3 * X) ^ (d + 1) * ((Aset d X h).card : ℝ) ≤ C0 * Sd d h * X := by
    have hratio : Real.log (3 * X) ^ (d + 1) / Real.log X ^ (d + 1) ≤ 2 ^ (d + 1) := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (div_nonneg hL0 hℓ.le) (by rw [div_le_iff₀ hℓ]; linarith) _
    have hK0 : 0 ≤ 2 ^ (d + 1) * ((d + 1).factorial : ℝ) * Sd d h * M * X :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hS) (by linarith)) hX0.le
    calc Real.log (3 * X) ^ (d + 1) * ((Aset d X h).card : ℝ)
        ≤ Real.log (3 * X) ^ (d + 1) * (MainA * M) :=
          mul_le_mul_of_nonneg_left hAb (pow_nonneg hL0 _)
      _ = (2 ^ (d + 1) * ((d + 1).factorial : ℝ) * Sd d h * M * X) *
            (Real.log (3 * X) ^ (d + 1) / Real.log X ^ (d + 1)) := by rw [hMainA]; ring
      _ ≤ (2 ^ (d + 1) * ((d + 1).factorial : ℝ) * Sd d h * M * X) * 2 ^ (d + 1) :=
          mul_le_mul_of_nonneg_left hratio hK0
      _ = C0 * Sd d h * X := by rw [hC0def]; ring
  -- the prime-power term
  have hBpart : Real.log (3 * X) ^ (d + 1) * (((d + 1 : ℕ) : ℝ) * (ppCount ⌊3 * X⌋₊ : ℝ)) ≤
      X ^ (2 / 3 : ℝ) := by
    have hP := ppCount_real_le X hX1
    calc Real.log (3 * X) ^ (d + 1) * (((d + 1 : ℕ) : ℝ) * (ppCount ⌊3 * X⌋₊ : ℝ))
        = ((d + 1 : ℕ) : ℝ) * Real.log (3 * X) ^ (d + 1) * (ppCount ⌊3 * X⌋₊ : ℝ) := by ring
      _ ≤ ((d + 1 : ℕ) : ℝ) * Real.log (3 * X) ^ (d + 1) * (9 * √X * Real.log (3 * X)) :=
          mul_le_mul_of_nonneg_left hP (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hL0 _))
      _ ≤ X ^ (2 / 3 : ℝ) := hB
  have hT := T_le d X hX1 h hh1 hhd
  rw [div_le_iff₀ hX0]
  have hx23 : X ^ (2 / 3 : ℝ) = X ^ (-(1 / 3 : ℝ)) * X := by
    rw [show (2 / 3 : ℝ) = -(1 / 3) + 1 by norm_num, rpow_add hX0, rpow_one]
  have hrX : 0 ≤ X ^ (-(1 / 3 : ℝ)) * X := mul_nonneg (rpow_nonneg hX0.le _) hX0.le
  have hmono : X ^ (-(1 / 3 : ℝ)) * X ≤ C0 * (X ^ (-(1 / 3 : ℝ)) * X) :=
    le_mul_of_one_le_left hrX hC01
  calc T d X h ≤ Real.log (3 * X) ^ (d + 1) *
        (((Aset d X h).card : ℝ) + ((d + 1 : ℕ) : ℝ) * (ppCount ⌊3 * X⌋₊ : ℝ)) := hT
    _ = Real.log (3 * X) ^ (d + 1) * ((Aset d X h).card : ℝ) +
          Real.log (3 * X) ^ (d + 1) * (((d + 1 : ℕ) : ℝ) * (ppCount ⌊3 * X⌋₊ : ℝ)) := by ring
    _ ≤ C0 * Sd d h * X + X ^ (2 / 3 : ℝ) := add_le_add hApart hBpart
    _ ≤ C0 * (Sd d h + X ^ (-(1 / 3 : ℝ))) * X := by rw [hx23]; linarith

/-- The form taken by every consumer (`hsieve : ∀ d, 2 ≤ d → C3.Inputs.SelbergUpperSieve d`). -/
theorem selbergUpperSieve_all (hHR : HR_Thm5_7) :
    ∀ d : ℕ, 2 ≤ d → H4P.HL.C3.Inputs.SelbergUpperSieve d :=
  fun d hd => selbergUpperSieve_of_HR hHR d (by omega)

end H4P.HL.E.Sel
