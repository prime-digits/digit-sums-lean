import Mathlib
import DigitSums.D8RowMidband6
import DigitSums.D8RowB2h
import DigitSums.D8RowB2k
import DigitSums.D8RowResidual10

/-!
# D8 Row 4 (`L003`, part 1): Lemma `pvmb-lem:typeI` (Lemma 6.27) and shared parity-cancellation bridges

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
Subsection `pv-sec-midband`, Lemma `pvmb-lem:typeI` (Lemma 6.27).

Proves:
* Part 1: `Flo`–`Vl` bridge (`Flo_eq_sign_Vl`, `Flo_mul_Flo_eq_Vl_mul_Vl`), dilation identity
  (`Flo_dilate`), and `Vl` averages from `D8RowMidband6.parityCancelBound` for `k = 1, 2`
  (`parityCancel_Vl_one`, `parityCancel_Vl_two`).
* Part 2: Greedy extraction of 12-separated transition subsets (`greedy_sep12`), and exact
  averaging over disjoint 12-bit blocks in 1 and 2 variables (`sum_prod_blocks12_one`,
  `sum_prod_blocks12_two`).
* Part 3: Type I Beatty 2-to-1 average (`sum_EI_midband_le`) and complete-block borrow truncation
  (`typeI_corr_trunc_le`).
* Part 4: Lemma `pvmb-lem:typeI` for unit weight (`typeI_bound_unit`) and `log k` weight
  (`typeI_bound_log`).
-/

set_option autoImplicit false

namespace DigitSums.D8RowMidband7

open Finset BigOperators ClassicalIneq
open DigitSums.D8RowMidband DigitSums.D8RowMidband2 DigitSums.D8RowMidband5 DigitSums.D8RowMidband6
open DigitSums.D8RowB2b DigitSums.D8RowB2g DigitSums.D8RowB2h
open DigitSums.D8Analytic DigitSums.D8Windows2

private abbrev conj (z : ℂ) : ℂ := starRingEnd ℂ z

private lemma norm_neg_one_pow (k : ℕ) : ‖(-1 : ℂ) ^ k‖ = 1 := by
  rw [norm_pow, norm_neg, norm_one, one_pow]

/-! ## Part 1: `Flo`–`Vl` bridge, dilation, and `parityCancelBound` for `Vl` -/

theorem Flo_eq_sign_Vl (n a' x : ℕ) (ha' : 1 ≤ a') (hx : x ≤ n) :
    Flo n a' x = (-1 : ℂ) ^ s (n % 2 ^ a') * Vl n a' x := by
  have hpa := parity_trunc_a n a' x ha'
  have hs1 : D8Interfaces.sQ a' (x : ℤ) = s (x % 2 ^ a') := sQ_nat a' x
  have hs2 : D8Interfaces.sQ a' ((n : ℤ) - x) = s ((n - x) % 2 ^ a') := by
    have hsub : (n : ℤ) - (x : ℤ) = ((n - x : ℕ) : ℤ) := (Nat.cast_sub hx).symm
    rw [hsub, sQ_nat]
  rw [hs1, hs2] at hpa
  unfold Flo
  rw [hpa, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

theorem Flo_mul_Flo_eq_Vl_mul_Vl (n a' x y : ℕ) (ha' : 1 ≤ a') (hx : x ≤ n) (hy : y ≤ n) :
    Flo n a' x * Flo n a' y = Vl n a' x * Vl n a' y := by
  rw [Flo_eq_sign_Vl n a' x ha' hx, Flo_eq_sign_Vl n a' y ha' hy]
  set u : ℂ := (-1 : ℂ) ^ s (n % 2 ^ a')
  have hu : u * u = 1 := by
    simp only [u, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc u * Vl n a' x * (u * Vl n a' y) = (u * u) * (Vl n a' x * Vl n a' y) := by ring
    _ = Vl n a' x * Vl n a' y := by rw [hu, one_mul]

theorem s_two_pow_mul (v u : ℕ) : s (2 ^ v * u) = s u := by
  have h := D8Exhaustive.s_add_two_pow_mul v 0 u (by positivity)
  simpa using h

/-- **Dilation identity for `Flo`**: for `2^v * u ≤ n` and `v < a'`,
`Flo n a' (2^v * u) = (-1)^{s(n mod 2^v)} * Flo (n / 2^v) (a' - v) u`. -/
theorem Flo_dilate (n a' v u : ℕ) (hva' : v < a') (hu : 2 ^ v * u ≤ n) :
    Flo n a' (2 ^ v * u) = (-1 : ℂ) ^ s (n % 2 ^ v) * Flo (n / 2 ^ v) (a' - v) u := by
  unfold Flo
  have hpow : 2 ^ a' = 2 ^ v * 2 ^ (a' - v) := by
    rw [← pow_add, show v + (a' - v) = a' by omega]
  have h1 : (2 ^ v * u) % 2 ^ a' = 2 ^ v * (u % 2 ^ (a' - v)) := by
    rw [hpow, Nat.mul_mod_mul_left]
  have hs1 : s ((2 ^ v * u) % 2 ^ a') = s (u % 2 ^ (a' - v)) := by
    rw [h1, s_two_pow_mul]
  have hu_le : u ≤ n / 2 ^ v := (Nat.le_div_iff_mul_le (by positivity)).2 (by linarith)
  have hsub : n - 2 ^ v * u = n % 2 ^ v + 2 ^ v * (n / 2 ^ v - u) := by
    have hdiv := Nat.div_add_mod n (2 ^ v)
    have hmul : 2 ^ v * (n / 2 ^ v - u) = 2 ^ v * (n / 2 ^ v) - 2 ^ v * u := Nat.mul_sub_left_distrib _ _ _
    have hle : 2 ^ v * u ≤ 2 ^ v * (n / 2 ^ v) := Nat.mul_le_mul_left _ hu_le
    omega
  have h2 : (n - 2 ^ v * u) % 2 ^ a' = n % 2 ^ v + 2 ^ v * ((n / 2 ^ v - u) % 2 ^ (a' - v)) := by
    rw [hsub, hpow]
    set r := n % 2 ^ v
    set q := n / 2 ^ v - u
    set M := 2 ^ (a' - v)
    have hr : r < 2 ^ v := Nat.mod_lt n (by positivity)
    have hq : q = q % M + M * (q / M) := by have := Nat.div_add_mod q M; omega
    have hrew : r + 2 ^ v * q = (r + 2 ^ v * (q % M)) + (2 ^ v * M) * (q / M) := by
      calc r + 2 ^ v * q = r + 2 ^ v * (q % M + M * (q / M)) := by rw [← hq]
        _ = _ := by ring
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have hqm : q % M < M := Nat.mod_lt q (by positivity)
    have h1' : q % M + 1 ≤ M := hqm
    have h2' : 2 ^ v * (q % M + 1) ≤ 2 ^ v * M := Nat.mul_le_mul_left _ h1'
    rw [mul_add, mul_one] at h2'
    omega
  have hs2 : s ((n - 2 ^ v * u) % 2 ^ a') = s (n % 2 ^ v) + s ((n / 2 ^ v - u) % 2 ^ (a' - v)) := by
    rw [h2]
    exact D8Exhaustive.s_add_two_pow_mul v (n % 2 ^ v) ((n / 2 ^ v - u) % 2 ^ (a' - v))
      (Nat.mod_lt n (by positivity))
  rw [hs1, hs2, ← pow_add]
  congr 1; ring

theorem bit_div_two_pow (n v j : ℕ) (hvj : v ≤ j) :
    bit (n / 2 ^ v) (j - v) = bit n j := by
  unfold bit
  rw [Nat.div_div_eq_div_mul, ← pow_add, show v + (j - v) = j by omega]

theorem Vl_avg_bound_one (lam N h0 : ℕ) (Bs : Finset ℕ) (hlam1 : 1 ≤ lam)
    (hlam : ∀ lo ∈ Bs, lo + 12 ≤ lam)
    (hgap : ∀ lo ∈ Bs, ∀ lo' ∈ Bs, lo < lo' → lo + 12 ≤ lo')
    (htr : ∀ lo ∈ Bs, bit N (lo + 7) ≠ bit N (lo + 8))
    (hh : ∀ lo ∈ Bs, h0 / 2 ^ lo % 4096 = 16) :
    ‖((1 / (2 ^ lam : ℝ)) : ℂ) * ∑ Y ∈ range (2 ^ lam), Vl N lam (Y + h0) * Vl N lam Y‖ ≤
      (1 - 2 ^ (-11 : ℤ)) ^ Bs.card := by
  have hpb := D8RowMidband6.parityCancelBound (k := 1) (Or.inl rfl) lam N 0 ![h0] Bs
    hlam hgap htr (fun lo hlo i => by fin_cases i; exact hh lo hlo) (fun lo _ => by positivity)
  have heq : ((1 / (2 ^ lam : ℝ)) : ℂ) * ∑ Y ∈ range (2 ^ lam), Vl N lam (Y + h0) * Vl N lam Y =
      (((1 / (2 ^ lam : ℝ)) * ∑ Y ∈ range (2 ^ lam), (-1 : ℝ) ^ (∑ ε : Fin 1 → Bool,
        (s ((Y + xe ![h0] 0 ε) % 2 ^ lam) +
          s (Int.toNat (((N : ℤ) - Y - xe ![h0] 0 ε) % 2 ^ lam)))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    · push_cast; rfl
    apply sum_congr rfl; intro Y _
    rw [parity_trunc_a N lam (Y + h0) hlam1, parity_trunc_a N lam Y hlam1]
    set u : ℂ := (-1 : ℂ) ^ s (N % 2 ^ lam)
    have hu : u * u = 1 := by
      simp only [u, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    set eA := D8Interfaces.sQ lam ((Y + h0 : ℕ) : ℤ) + D8Interfaces.sQ lam ((N : ℤ) - (Y + h0 : ℕ))
    set eB := D8Interfaces.sQ lam (Y : ℤ) + D8Interfaces.sQ lam ((N : ℤ) - Y)
    have hmul : u * (-1 : ℂ) ^ eA * (u * (-1 : ℂ) ^ eB) = (-1 : ℂ) ^ (eA + eB) := by
      calc u * (-1 : ℂ) ^ eA * (u * (-1 : ℂ) ^ eB) = (u * u) * ((-1 : ℂ) ^ eA * (-1 : ℂ) ^ eB) := by ring
        _ = (-1 : ℂ) ^ (eA + eB) := by rw [hu, one_mul, ← pow_add]
    rw [hmul]
    push_cast
    congr 1
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => false, fun _ => true} := by
      ext ε; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      by_cases h : ε 0 = false
      · left; funext i; fin_cases i; exact h
      · right; funext i; fin_cases i; cases h0' : ε 0 <;> simp_all
    rw [huniv, sum_pair (by intro h; have := congrFun h 0; simp at this)]
    have hx0 : xe ![h0] 0 (fun _ => false) = 0 := by unfold xe; simp
    have hx1 : xe ![h0] 0 (fun _ => true) = h0 := by unfold xe; simp
    rw [hx0, hx1]
    simp only [eA, eB, add_zero, Nat.cast_zero, sub_zero]
    rw [sQ_nat lam (Y + h0), sQ_nat lam Y]
    simp only [D8Interfaces.sQ]
    have hsub1 : (N : ℤ) - (Y : ℤ) - (h0 : ℤ) = (N : ℤ) - ((Y + h0 : ℕ) : ℤ) := by push_cast; ring
    rw [hsub1]; ring
  rw [heq, Complex.norm_real]
  exact hpb

theorem Vl_avg_bound_two (lam N h1 h2 e1 : ℕ) (Bs : Finset ℕ) (hlam1 : 1 ≤ lam)
    (hlam : ∀ lo ∈ Bs, lo + 12 ≤ lam)
    (hgap : ∀ lo ∈ Bs, ∀ lo' ∈ Bs, lo < lo' → lo + 12 ≤ lo')
    (htr : ∀ lo ∈ Bs, bit N (lo + 7) ≠ bit N (lo + 8))
    (hh1 : ∀ lo ∈ Bs, h1 / 2 ^ lo % 4096 = 16)
    (hh2 : ∀ lo ∈ Bs, h2 / 2 ^ lo % 4096 = 16)
    (he : ∀ lo ∈ Bs, e1 < 2 ^ lo) :
    ‖((1 / (2 ^ lam : ℝ)) : ℂ) * ∑ Y ∈ range (2 ^ lam),
        Vl N lam (Y + h1 + h2 + e1) * Vl N lam (Y + h1) * Vl N lam (Y + h2) * Vl N lam Y‖ ≤
      (1 - 2 ^ (-11 : ℤ)) ^ Bs.card := by
  have hpb := D8RowMidband6.parityCancelBound (k := 2) (Or.inr rfl) lam N e1 ![h1, h2] Bs
    hlam hgap htr
    (fun lo hlo i => by fin_cases i; exact hh1 lo hlo; exact hh2 lo hlo) he
  have heq : ((1 / (2 ^ lam : ℝ)) : ℂ) * ∑ Y ∈ range (2 ^ lam),
        Vl N lam (Y + h1 + h2 + e1) * Vl N lam (Y + h1) * Vl N lam (Y + h2) * Vl N lam Y =
      (((1 / (2 ^ lam : ℝ)) * ∑ Y ∈ range (2 ^ lam), (-1 : ℝ) ^ (∑ ε : Fin 2 → Bool,
        (s ((Y + xe ![h1, h2] e1 ε) % 2 ^ lam) +
          s (Int.toNat (((N : ℤ) - Y - xe ![h1, h2] e1 ε) % 2 ^ lam)))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    · push_cast; rfl
    apply sum_congr rfl; intro Y _
    rw [parity_trunc_a N lam (Y + h1 + h2 + e1) hlam1, parity_trunc_a N lam (Y + h1) hlam1,
        parity_trunc_a N lam (Y + h2) hlam1, parity_trunc_a N lam Y hlam1]
    set u : ℂ := (-1 : ℂ) ^ s (N % 2 ^ lam)
    have hu : u * u = 1 := by
      simp only [u, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    set eA := D8Interfaces.sQ lam ((Y + h1 + h2 + e1 : ℕ) : ℤ) + D8Interfaces.sQ lam ((N : ℤ) - (Y + h1 + h2 + e1 : ℕ))
    set eB := D8Interfaces.sQ lam ((Y + h1 : ℕ) : ℤ) + D8Interfaces.sQ lam ((N : ℤ) - (Y + h1 : ℕ))
    set eC := D8Interfaces.sQ lam ((Y + h2 : ℕ) : ℤ) + D8Interfaces.sQ lam ((N : ℤ) - (Y + h2 : ℕ))
    set eD := D8Interfaces.sQ lam (Y : ℤ) + D8Interfaces.sQ lam ((N : ℤ) - Y)
    have hmul :
        u * (-1 : ℂ) ^ eA * (u * (-1 : ℂ) ^ eB) * (u * (-1 : ℂ) ^ eC) * (u * (-1 : ℂ) ^ eD) =
        (-1 : ℂ) ^ (eA + eB + eC + eD) := by
      calc _ = (u * u) * (u * u) * ((-1 : ℂ) ^ eA * (-1 : ℂ) ^ eB * (-1 : ℂ) ^ eC * (-1 : ℂ) ^ eD) := by ring
        _ = (-1 : ℂ) ^ (eA + eB + eC + eD) := by rw [hu, one_mul, one_mul, ← pow_add, ← pow_add, ← pow_add]
    rw [hmul]
    push_cast
    congr 1
    set ε00 : Fin 2 → Bool := ![false, false]
    set ε10 : Fin 2 → Bool := ![true, false]
    set ε01 : Fin 2 → Bool := ![false, true]
    set ε11 : Fin 2 → Bool := ![true, true]
    have huniv : (Finset.univ : Finset (Fin 2 → Bool)) = {ε00, ε10, ε01, ε11} := by
      ext ε; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      cases h0 : ε 0 <;> cases h1' : ε 1
      · left; funext i; fin_cases i <;> simp [ε00, h0, h1']
      · right; right; left; funext i; fin_cases i <;> simp [ε01, h0, h1']
      · right; left; funext i; fin_cases i <;> simp [ε10, h0, h1']
      · right; right; right; funext i; fin_cases i <;> simp [ε11, h0, h1']
    have hne1 : ε00 ≠ ε10 := by intro h; have := congrFun h 0; simp [ε00, ε10] at this
    have hne2 : ε00 ≠ ε01 := by intro h; have := congrFun h 1; simp [ε00, ε01] at this
    have hne3 : ε00 ≠ ε11 := by intro h; have := congrFun h 0; simp [ε00, ε11] at this
    have hne4 : ε10 ≠ ε01 := by intro h; have := congrFun h 0; simp [ε10, ε01] at this
    have hne5 : ε10 ≠ ε11 := by intro h; have := congrFun h 1; simp [ε10, ε11] at this
    have hne6 : ε01 ≠ ε11 := by intro h; have := congrFun h 0; simp [ε01, ε11] at this
    rw [huniv,
        sum_insert (by simp [hne1, hne2, hne3]),
        sum_insert (by simp [hne4, hne5]),
        sum_pair hne6]
    have hx00 : xe ![h1, h2] e1 ε00 = 0 := by
      unfold xe; rw [Fin.sum_univ_two]
      have hne : ε00 ≠ one 2 := by intro h; have := congrFun h 0; simp [ε00, one] at this
      simp [ε00, hne]
    have hx10 : xe ![h1, h2] e1 ε10 = h1 := by
      unfold xe; rw [Fin.sum_univ_two]
      have hne : ε10 ≠ one 2 := by intro h; have := congrFun h 1; simp [ε10, one] at this
      simp [ε10, hne]
    have hx01 : xe ![h1, h2] e1 ε01 = h2 := by
      unfold xe; rw [Fin.sum_univ_two]
      have hne : ε01 ≠ one 2 := by intro h; have := congrFun h 0; simp [ε01, one] at this
      simp [ε01, hne]
    have hx11 : xe ![h1, h2] e1 ε11 = h1 + h2 + e1 := by
      unfold xe; rw [Fin.sum_univ_two]
      have hone : ε11 = one 2 := by funext i; fin_cases i <;> rfl
      simp [ε11, hone, one]
    rw [hx00, hx10, hx01, hx11]
    simp only [eA, eB, eC, eD, add_zero, Nat.cast_zero, sub_zero]
    rw [sQ_nat lam (Y + h1 + h2 + e1), sQ_nat lam (Y + h1), sQ_nat lam (Y + h2), sQ_nat lam Y]
    simp only [D8Interfaces.sQ]
    have ha1 : Y + (h1 + h2 + e1) = Y + h1 + h2 + e1 := by omega
    have hs1 : (N : ℤ) - (Y : ℤ) - ((h1 + h2 + e1 : ℕ) : ℤ) = (N : ℤ) - ((Y + h1 + h2 + e1 : ℕ) : ℤ) := by push_cast; ring
    have hs2 : (N : ℤ) - (Y : ℤ) - (h1 : ℤ) = (N : ℤ) - ((Y + h1 : ℕ) : ℤ) := by push_cast; ring
    have hs3 : (N : ℤ) - (Y : ℤ) - (h2 : ℤ) = (N : ℤ) - ((Y + h2 : ℕ) : ℤ) := by push_cast; ring
    rw [ha1, hs1, hs2, hs3]; ring
  rw [heq, Complex.norm_real]
  exact hpb

/-! ## Part 2: Greedy 12-separated subset & exact averaging over disjoint 12-bit blocks -/

/-- Greedy extraction of a 12-separated subset `T ⊆ S` with `S.card ≤ 12 * T.card`. -/
theorem greedy_sep12 (S : Finset ℕ) :
    ∃ T ⊆ S, (∀ a ∈ T, ∀ b ∈ T, a < b → a + 12 ≤ b) ∧ S.card ≤ 12 * T.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases hne : S.Nonempty
    · set a0 := S.min' hne
      have ha0 : a0 ∈ S := S.min'_mem hne
      set S' := S.filter (fun x => a0 + 12 ≤ x)
      have hS'sub : S' ⊆ S := filter_subset _ _
      have ha0_not : a0 ∉ S' := by simp [S']
      have hS'lt : S'.card < k := by
        rw [← hn]
        exact card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hS'sub, fun h => ha0_not (h ▸ ha0)⟩)
      obtain ⟨T', hT'sub, hT'gap, hT'card⟩ := ih S'.card hS'lt S' rfl
      have ha0_notT' : a0 ∉ T' := fun h => ha0_not (hT'sub h)
      refine ⟨insert a0 T', insert_subset ha0 (hT'sub.trans hS'sub), ?_, ?_⟩
      · intro a ha b hb hab
        simp only [mem_insert] at ha hb
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · omega
        · exact (mem_filter.1 (hT'sub hb')).2
        · have := S.min'_le a (hS'sub (hT'sub ha')); omega
        · exact hT'gap a ha' b hb' hab
      · have hdiff_sub : S \ S' ⊆ Ico a0 (a0 + 12) := by
          intro x hx
          simp only [mem_sdiff, S', mem_filter, mem_Ico] at hx ⊢
          have hle := S.min'_le x hx.1
          have hnot : ¬ (a0 + 12 ≤ x) := fun h => hx.2 ⟨hx.1, h⟩
          omega
        have hdiff_card : (S \ S').card ≤ 12 := by
          exact (card_le_card hdiff_sub).trans (by rw [Nat.card_Ico]; omega)
        have hunion : S = S' ∪ (S \ S') := (union_sdiff_of_subset hS'sub).symm
        have hScard : S.card ≤ S'.card + 12 := by
          calc S.card = (S' ∪ (S \ S')).card := by rw [← hunion]
            _ ≤ S'.card + (S \ S').card := card_union_le _ _
            _ ≤ S'.card + 12 := Nat.add_le_add_left hdiff_card _
        rw [card_insert_of_notMem ha0_notT']
        omega
    · rw [not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Subset.refl _, by simp, by simp [← hn]⟩

/-- Exact 1-variable averaging over disjoint 12-bit blocks inside `[0, ρ)`:
for reverse-sorted `L` with `b + 12 ≤ ρ` and `b' + 12 ≤ b`,
`∑_{x < 2^ρ} ∏_{b ∈ L} (1 - c · 1[x / 2^b % 4096 = 16]) = 2^ρ (1 - c / 4096)^{L.length}`. -/
theorem sum_prod_blocks12_one_list (c : ℝ) :
    ∀ (L : List ℕ) (ρ : ℕ),
      (∀ b ∈ L, b + 12 ≤ ρ) → L.Pairwise (fun a b => b + 12 ≤ a) →
      ∑ x ∈ range (2 ^ ρ), (L.map (fun b => 1 - c * if x / 2 ^ b % 4096 = 16 then 1 else 0)).prod =
        (2 : ℝ) ^ ρ * (1 - c / 4096) ^ L.length
  | [], ρ, _, _ => by simp
  | b :: rest, ρ, hρ, hpw => by
    rw [List.pairwise_cons] at hpw
    have hbρ : b + 12 ≤ ρ := hρ b List.mem_cons_self
    have ih := sum_prod_blocks12_one_list c rest b
      (fun b' hb' => hpw.1 b' hb') hpw.2
    -- Biject `range (2 ^ ρ)` with `range (2 ^ b) × range 4096 × range (2 ^ (ρ - (b + 12)))`
    set P := 2 ^ b
    set Q := 2 ^ (ρ - (b + 12))
    have hPpos : 0 < P := by positivity
    have hpow : 2 ^ ρ = P * (4096 * Q) := by
      simp only [P, Q, show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_add]
      congr 1; omega
    have hsplit : ∑ x ∈ range (2 ^ ρ),
        ((b :: rest).map (fun b' => 1 - c * if x / 2 ^ b' % 4096 = 16 then 1 else 0)).prod =
        (∑ _xh ∈ range Q, (1 : ℝ)) *
        (∑ d ∈ range 4096, (1 - c * if d = 16 then (1 : ℝ) else 0)) *
        (∑ xl ∈ range P, (rest.map (fun b' => 1 - c * if xl / 2 ^ b' % 4096 = 16 then 1 else 0)).prod) := by
      rw [sum_mul_sum, ← sum_product', sum_mul_sum, ← sum_product']
      refine sum_bij (fun x _ => ((x / (P * 4096), x / P % 4096), x % P)) ?_ ?_ ?_ ?_
      · intro x hx
        have hxlt : x < P * 4096 * Q := by rw [mul_assoc, ← hpow]; exact mem_range.1 hx
        refine mem_product.2 ⟨mem_product.2 ⟨mem_range.2 ?_, mem_range.2 (Nat.mod_lt _ (by norm_num))⟩,
          mem_range.2 (Nat.mod_lt _ hPpos)⟩
        exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by linarith)
      · intro x1 _ x2 _ heq
        have h1 : x1 / (P * 4096) = x2 / (P * 4096) := congrArg (fun p => p.1.1) heq
        have h2 : x1 / P % 4096 = x2 / P % 4096 := congrArg (fun p => p.1.2) heq
        have h3 : x1 % P = x2 % P := congrArg Prod.snd heq
        have hdiv : ∀ x, x = x % P + P * (x / P % 4096) + P * 4096 * (x / (P * 4096)) := by
          intro x
          have ha := Nat.div_add_mod x P
          have hb := Nat.div_add_mod (x / P) 4096
          rw [Nat.div_div_eq_div_mul] at hb
          nlinarith
        rw [hdiv x1, hdiv x2, h1, h2, h3]
      · rintro ⟨⟨xh, d⟩, xl⟩ hmem
        simp only [mem_product, mem_range] at hmem
        obtain ⟨⟨hxh, hd⟩, hxl⟩ := hmem
        set x := xl + P * d + P * 4096 * xh
        have hxlt : x < 2 ^ ρ := by
          rw [hpow]
          have h1 : xl + P * d < P * 4096 := by nlinarith
          have h2 : x = (xl + P * d) + P * 4096 * xh := rfl
          nlinarith
        refine ⟨x, mem_range.2 hxlt, ?_⟩
        have hmodP : x % P = xl := by
          have : x = xl + P * (d + 4096 * xh) := by simp only [x]; ring
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxl]
        have hdivP : x / P = d + 4096 * xh := by
          have : x = xl + P * (d + 4096 * xh) := by simp only [x]; ring
          rw [this, Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hxl, zero_add]
        have hd' : x / P % 4096 = d := by
          rw [hdivP, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
        have hxh' : x / (P * 4096) = xh := by
          rw [← Nat.div_div_eq_div_mul, hdivP, Nat.add_mul_div_left _ _ (by norm_num),
            Nat.div_eq_of_lt hd, zero_add]
        ext <;> simp [hmodP, hd', hxh']
      · intro x _
        simp only [List.map_cons, List.prod_cons, one_mul]
        congr 1
        apply congrArg List.prod
        apply List.map_congr_left
        intro b' hb'
        have hb'b : b' + 12 ≤ b := hpw.1 b' hb'
        have hEq : x / 2 ^ b' % 4096 = (x % P) / 2 ^ b' % 4096 := by
          have hd : 2 ^ b' * 4096 ∣ P := by
            simp only [P, show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_add]
            exact pow_dvd_pow 2 hb'b
          have hx : x = x % P + P * (x / P) := by have := Nat.div_add_mod x P; omega
          obtain ⟨k, hk⟩ := hd
          have hrew : x = x % P + 2 ^ b' * (4096 * (k * (x / P))) := by
            calc x = x % P + P * (x / P) := hx
              _ = x % P + (2 ^ b' * 4096 * k) * (x / P) := by rw [hk]
              _ = _ := by ring
          conv_lhs => rw [hrew]
          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
        rw [hEq]
    rw [hsplit, ih]
    have hsum_d : ∑ d ∈ range 4096, (1 - c * if d = 16 then (1 : ℝ) else 0) = 4096 * (1 - c / 4096) := by
      rw [sum_sub_distrib, ← mul_sum]
      have h1 : ∑ d ∈ range 4096, (if d = 16 then (1 : ℝ) else 0) = 1 := by
        rw [sum_ite_eq', if_pos (mem_range.2 (by norm_num))]
      rw [h1]; simp; ring
    rw [hsum_d]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one, List.length_cons, pow_succ']
    have hpowR : (2 : ℝ) ^ ρ = (Q : ℝ) * 4096 * (2 : ℝ) ^ b := by
      have : (2 : ℝ) ^ ρ = (P : ℝ) * (4096 * (Q : ℝ)) := by exact_mod_cast hpow
      simp only [P, Nat.cast_pow, Nat.cast_ofNat] at this; linarith
    rw [hpowR]; ring

/-- Exact 1-variable averaging over a `Finset ℕ` of 12-separated block starts inside `[0, ρ)`. -/
theorem sum_prod_blocks12_one (c : ℝ) (Bs0 : Finset ℕ) (ρ : ℕ)
    (hρ : ∀ b ∈ Bs0, b + 12 ≤ ρ)
    (hgap : ∀ b ∈ Bs0, ∀ b' ∈ Bs0, b < b' → b + 12 ≤ b') :
    ∑ x ∈ range (2 ^ ρ), ∏ b ∈ Bs0, (1 - c * if x / 2 ^ b % 4096 = 16 then 1 else 0) =
      (2 : ℝ) ^ ρ * (1 - c / 4096) ^ Bs0.card := by
  set L := (Bs0.sort (· ≤ ·)).reverse
  have hmem : ∀ b, b ∈ L ↔ b ∈ Bs0 := fun b => by
    simp only [L, List.mem_reverse, Finset.mem_sort]
  have hlen : L.length = Bs0.card := by
    simp only [L, List.length_reverse, Finset.length_sort]
  have hnd : L.Nodup := by
    simp only [L, List.nodup_reverse]; exact Finset.sort_nodup _ _
  have hpw : L.Pairwise (fun a b => b + 12 ≤ a) := by
    have hs : (Bs0.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort Bs0).pairwise
    rw [List.pairwise_reverse]
    exact hs.imp_of_mem (fun {a b} ha hb hab =>
      hgap a ((Finset.mem_sort _).1 ha) b ((Finset.mem_sort _).1 hb) hab)
  have hprod : ∀ x, ∏ b ∈ Bs0, (1 - c * if x / 2 ^ b % 4096 = 16 then 1 else 0) =
      (L.map (fun b => 1 - c * if x / 2 ^ b % 4096 = 16 then 1 else 0)).prod := by
    intro x
    have hto : L.toFinset = Bs0 := by ext b; simp [hmem]
    rw [← hto, List.prod_toFinset _ hnd]
  simp_rw [hprod]
  rw [sum_prod_blocks12_one_list c L ρ (fun b hb => hρ b ((hmem b).1 hb)) hpw, hlen]

/-- Exact 2-variable averaging over disjoint 12-bit blocks inside `[0, ρ)`:
`∑_{x1 < 2^ρ} ∑_{x2 < 2^ρ} ∏_{b ∈ L} (1 - c · 1[x1/2^b % 4096 = 16 ∧ x2/2^b % 4096 = 16]) = 2^{2ρ} (1 - c / 4096²)^{L.length}`. -/
theorem sum_prod_blocks12_two_list (c : ℝ) :
    ∀ (L : List ℕ) (ρ : ℕ),
      (∀ b ∈ L, b + 12 ≤ ρ) → L.Pairwise (fun a b => b + 12 ≤ a) →
      ∑ x1 ∈ range (2 ^ ρ), ∑ x2 ∈ range (2 ^ ρ),
        (L.map (fun b => 1 - c * if x1 / 2 ^ b % 4096 = 16 ∧ x2 / 2 ^ b % 4096 = 16 then 1 else 0)).prod =
        (2 : ℝ) ^ ρ * (2 : ℝ) ^ ρ * (1 - c / 4096 ^ 2) ^ L.length
  | [], ρ, _, _ => by simp
  | b :: rest, ρ, hρ, hpw => by
    rw [List.pairwise_cons] at hpw
    have hbρ : b + 12 ≤ ρ := hρ b List.mem_cons_self
    have ih := sum_prod_blocks12_two_list c rest b (fun b' hb' => hpw.1 b' hb') hpw.2
    set P := 2 ^ b
    set Q := 2 ^ (ρ - (b + 12))
    have hPpos : 0 < P := by positivity
    have hpow : 2 ^ ρ = P * (4096 * Q) := by
      simp only [P, Q, show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_add]
      congr 1; omega
    -- Reuse the 1-variable bijection on each coordinate `x1, x2`
    have hbi1 : ∀ (f : ℕ → ℝ),
        ∑ x ∈ range (2 ^ ρ), f x =
          ∑ p ∈ (range Q ×ˢ range 4096) ×ˢ range P, f (p.2 + P * p.1.2 + P * 4096 * p.1.1) := by
      intro f
      refine sum_bij (fun x _ => ((x / (P * 4096), x / P % 4096), x % P)) ?_ ?_ ?_ ?_
      · intro x hx
        have hxlt : x < P * 4096 * Q := by rw [mul_assoc, ← hpow]; exact mem_range.1 hx
        refine mem_product.2 ⟨mem_product.2 ⟨mem_range.2 ?_, mem_range.2 (Nat.mod_lt _ (by norm_num))⟩,
          mem_range.2 (Nat.mod_lt _ hPpos)⟩
        exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by linarith)
      · intro x1 _ x2 _ heq
        have h1 : x1 / (P * 4096) = x2 / (P * 4096) := congrArg (fun p => p.1.1) heq
        have h2 : x1 / P % 4096 = x2 / P % 4096 := congrArg (fun p => p.1.2) heq
        have h3 : x1 % P = x2 % P := congrArg Prod.snd heq
        have hdiv : ∀ x, x = x % P + P * (x / P % 4096) + P * 4096 * (x / (P * 4096)) := by
          intro x; have ha := Nat.div_add_mod x P; have hb := Nat.div_add_mod (x / P) 4096
          rw [Nat.div_div_eq_div_mul] at hb; nlinarith
        rw [hdiv x1, hdiv x2, h1, h2, h3]
      · rintro ⟨⟨xh, d⟩, xl⟩ hmem
        simp only [mem_product, mem_range] at hmem
        obtain ⟨⟨hxh, hd⟩, hxl⟩ := hmem
        set x := xl + P * d + P * 4096 * xh
        have hxlt : x < 2 ^ ρ := by
          rw [hpow]
          have h1 : xl + P * d < P * 4096 := by nlinarith
          have h2 : x = (xl + P * d) + P * 4096 * xh := rfl
          nlinarith
        refine ⟨x, mem_range.2 hxlt, ?_⟩
        have hmodP : x % P = xl := by
          have : x = xl + P * (d + 4096 * xh) := by simp only [x]; ring
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxl]
        have hdivP : x / P = d + 4096 * xh := by
          have : x = xl + P * (d + 4096 * xh) := by simp only [x]; ring
          rw [this, Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hxl, zero_add]
        have hd' : x / P % 4096 = d := by rw [hdivP, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
        have hxh' : x / (P * 4096) = xh := by
          rw [← Nat.div_div_eq_div_mul, hdivP, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hd, zero_add]
        ext <;> simp [hmodP, hd', hxh']
      · intro x _
        congr 1
        have ha := Nat.div_add_mod x P; have hb := Nat.div_add_mod (x / P) 4096
        rw [Nat.div_div_eq_div_mul] at hb; nlinarith
    have hdig_b : ∀ xh d xl, d < 4096 → xl < P → (xl + P * d + P * 4096 * xh) / P % 4096 = d := by
      intro xh d xl hd hxl
      have : xl + P * d + P * 4096 * xh = xl + P * (d + 4096 * xh) := by ring
      rw [this, Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hxl, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    have hdig_rest : ∀ b' ∈ rest, ∀ xh d xl,
        (xl + P * d + P * 4096 * xh) / 2 ^ b' % 4096 = xl / 2 ^ b' % 4096 := by
      intro b' hb' xh d xl
      have hb'b : b' + 12 ≤ b := hpw.1 b' hb'
      have hd : 2 ^ b' * 4096 ∣ P := by
        simp only [P, show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_add]; exact pow_dvd_pow 2 hb'b
      obtain ⟨k, hk⟩ := hd
      have hrew : xl + P * d + P * 4096 * xh = xl + 2 ^ b' * (4096 * (k * (d + 4096 * xh))) := by
        rw [hk]; ring
      rw [hrew, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
    rw [hbi1]
    simp_rw [hbi1]
    rw [sum_product, sum_product]
    simp_rw [sum_product]
    have hsimp : ∑ xh1 ∈ range Q, ∑ d1 ∈ range 4096, ∑ xl1 ∈ range P,
          ∑ xh2 ∈ range Q, ∑ d2 ∈ range 4096, ∑ xl2 ∈ range P,
            ((b :: rest).map (fun b' => 1 - c *
              if (xl1 + P * d1 + P * 4096 * xh1) / 2 ^ b' % 4096 = 16 ∧
                 (xl2 + P * d2 + P * 4096 * xh2) / 2 ^ b' % 4096 = 16 then 1 else 0)).prod =
        (Q : ℝ) * (Q : ℝ) *
        (∑ d1 ∈ range 4096, ∑ d2 ∈ range 4096, (1 - c * if d1 = 16 ∧ d2 = 16 then (1 : ℝ) else 0)) *
        (∑ xl1 ∈ range P, ∑ xl2 ∈ range P,
          (rest.map (fun b' => 1 - c * if xl1 / 2 ^ b' % 4096 = 16 ∧ xl2 / 2 ^ b' % 4096 = 16 then 1 else 0)).prod) := by
      have hbody : ∀ xh1 ∈ range Q, ∀ d1 ∈ range 4096, ∀ xl1 ∈ range P,
          ∀ xh2 ∈ range Q, ∀ d2 ∈ range 4096, ∀ xl2 ∈ range P,
            ((b :: rest).map (fun b' => 1 - c *
              if (xl1 + P * d1 + P * 4096 * xh1) / 2 ^ b' % 4096 = 16 ∧
                 (xl2 + P * d2 + P * 4096 * xh2) / 2 ^ b' % 4096 = 16 then 1 else 0)).prod =
            (1 - c * if d1 = 16 ∧ d2 = 16 then (1 : ℝ) else 0) *
            (rest.map (fun b' => 1 - c * if xl1 / 2 ^ b' % 4096 = 16 ∧ xl2 / 2 ^ b' % 4096 = 16 then 1 else 0)).prod := by
        intro xh1 _ d1 hd1 xl1 hxl1 xh2 _ d2 hd2 xl2 hxl2
        simp only [List.map_cons, List.prod_cons]
        rw [hdig_b xh1 d1 xl1 (mem_range.1 hd1) (mem_range.1 hxl1),
            hdig_b xh2 d2 xl2 (mem_range.1 hd2) (mem_range.1 hxl2)]
        congr 1
        apply congrArg List.prod
        apply List.map_congr_left
        intro b' hb'
        rw [hdig_rest b' hb' xh1 d1 xl1, hdig_rest b' hb' xh2 d2 xl2]
      have h1 : ∑ xh1 ∈ range Q, ∑ d1 ∈ range 4096, ∑ xl1 ∈ range P,
            ∑ xh2 ∈ range Q, ∑ d2 ∈ range 4096, ∑ xl2 ∈ range P,
              ((b :: rest).map (fun b' => 1 - c *
                if (xl1 + P * d1 + P * 4096 * xh1) / 2 ^ b' % 4096 = 16 ∧
                   (xl2 + P * d2 + P * 4096 * xh2) / 2 ^ b' % 4096 = 16 then 1 else 0)).prod =
          ∑ _xh1 ∈ range Q, ∑ d1 ∈ range 4096, ∑ xl1 ∈ range P,
            ∑ _xh2 ∈ range Q, ∑ d2 ∈ range 4096, ∑ xl2 ∈ range P,
              (1 - c * if d1 = 16 ∧ d2 = 16 then (1 : ℝ) else 0) *
              (rest.map (fun b' => 1 - c * if xl1 / 2 ^ b' % 4096 = 16 ∧ xl2 / 2 ^ b' % 4096 = 16 then 1 else 0)).prod :=
        sum_congr rfl fun xh1 hxh1 => sum_congr rfl fun d1 hd1 => sum_congr rfl fun xl1 hxl1 =>
          sum_congr rfl fun xh2 hxh2 => sum_congr rfl fun d2 hd2 => sum_congr rfl fun xl2 hxl2 =>
            hbody xh1 hxh1 d1 hd1 xl1 hxl1 xh2 hxh2 d2 hd2 xl2 hxl2
      rw [h1]
      simp_rw [← mul_sum, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← sum_mul]
      rw [sum_comm (s := range 4096) (t := range P)]
      simp_rw [← sum_mul]
      rw [← mul_sum]
      ring
    rw [hsimp, ih]
    have hsum_d2 : ∑ d1 ∈ range 4096, ∑ d2 ∈ range 4096, (1 - c * if d1 = 16 ∧ d2 = 16 then (1 : ℝ) else 0) =
        4096 ^ 2 * (1 - c / 4096 ^ 2) := by
      have h1 : ∀ d1 ∈ range 4096, ∑ d2 ∈ range 4096, (1 - c * if d1 = 16 ∧ d2 = 16 then (1 : ℝ) else 0) =
          4096 - c * (if d1 = 16 then 1 else 0) := by
        intro d1 _
        rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one]
        by_cases h : d1 = 16
        · subst h; simp only [true_and, if_true, mul_one]
          have : ∑ d2 ∈ range 4096, (if d2 = 16 then (1 : ℝ) else 0) = 1 := by
            rw [sum_ite_eq', if_pos (mem_range.2 (by norm_num))]
          rw [this]; ring
        · simp only [h, false_and, ↓reduceIte, mul_zero, sub_zero, sum_const, card_range, nsmul_eq_mul, mul_one]; ring
      rw [sum_congr rfl h1, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      have h2 : ∑ d1 ∈ range 4096, (if d1 = 16 then (1 : ℝ) else 0) = 1 := by
        rw [sum_ite_eq', if_pos (mem_range.2 (by norm_num))]
      rw [h2]; ring
    rw [hsum_d2]
    simp only [List.length_cons, pow_succ']
    have hpowR : (2 : ℝ) ^ ρ = (Q : ℝ) * 4096 * (2 : ℝ) ^ b := by
      have : (2 : ℝ) ^ ρ = (P : ℝ) * (4096 * (Q : ℝ)) := by exact_mod_cast hpow
      simp only [P, Nat.cast_pow, Nat.cast_ofNat] at this; linarith
    rw [hpowR]; ring

/-- Exact 2-variable averaging over a `Finset ℕ` of 12-separated block starts inside `[0, ρ)`. -/
theorem sum_prod_blocks12_two (c : ℝ) (Bs0 : Finset ℕ) (ρ : ℕ)
    (hρ : ∀ b ∈ Bs0, b + 12 ≤ ρ)
    (hgap : ∀ b ∈ Bs0, ∀ b' ∈ Bs0, b < b' → b + 12 ≤ b') :
    ∑ x1 ∈ range (2 ^ ρ), ∑ x2 ∈ range (2 ^ ρ),
      ∏ b ∈ Bs0, (1 - c * if x1 / 2 ^ b % 4096 = 16 ∧ x2 / 2 ^ b % 4096 = 16 then 1 else 0) =
      (2 : ℝ) ^ ρ * (2 : ℝ) ^ ρ * (1 - c / 4096 ^ 2) ^ Bs0.card := by
  set L := (Bs0.sort (· ≤ ·)).reverse
  have hmem : ∀ b, b ∈ L ↔ b ∈ Bs0 := fun b => by simp only [L, List.mem_reverse, Finset.mem_sort]
  have hlen : L.length = Bs0.card := by simp only [L, List.length_reverse, Finset.length_sort]
  have hnd : L.Nodup := by simp only [L, List.nodup_reverse]; exact Finset.sort_nodup _ _
  have hpw : L.Pairwise (fun a b => b + 12 ≤ a) := by
    have hs : (Bs0.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort Bs0).pairwise
    rw [List.pairwise_reverse]
    exact hs.imp_of_mem (fun {a b} ha hb hab =>
      hgap a ((Finset.mem_sort _).1 ha) b ((Finset.mem_sort _).1 hb) hab)
  have hprod : ∀ x1 x2, ∏ b ∈ Bs0, (1 - c * if x1 / 2 ^ b % 4096 = 16 ∧ x2 / 2 ^ b % 4096 = 16 then 1 else 0) =
      (L.map (fun b => 1 - c * if x1 / 2 ^ b % 4096 = 16 ∧ x2 / 2 ^ b % 4096 = 16 then 1 else 0)).prod := by
    intro x1 x2
    have hto : L.toFinset = Bs0 := by ext b; simp [hmem]
    rw [← hto, List.prod_toFinset _ hnd]
  simp_rw [hprod]
  rw [sum_prod_blocks12_two_list c L ρ (fun b hb => hρ b ((hmem b).1 hb)) hpw, hlen]

/-! ## Part 3: Type I Beatty 2-to-1 average and complete-block borrow truncation -/

/-- **Type I Beatty average for Lemma `pvmb-lem:typeI`**:
for `m' ∈ (2^{μ' - 1}, 2^{μ'}]`, `μ' ≤ j₀'`, `j₀' + ρ ≤ lam`, and 12-separated blocks `Bs' ⊂ [j₀', j₀' + ρ - 12]`
centered at bit transitions of `N'`:
`∑_{1 ≤ r < 2^ρ} |E_I(r)| ≤ 2 * 2^ρ * (1 - 2^{-23})^{Bs'.card}`. -/
theorem sum_EI_midband_le (lam N' j0' ρ μ' m' : ℕ) (Bs' : Finset ℕ)
    (hρ : 12 ≤ ρ) (hμ' : μ' ≤ j0') (hlam : j0' + ρ ≤ lam)
    (hm1 : 2 ^ μ' < 2 * m') (hm2 : m' ≤ 2 ^ μ')
    (hBs_lo : ∀ lo ∈ Bs', j0' ≤ lo) (hBs_hi : ∀ lo ∈ Bs', lo + 12 ≤ j0' + ρ)
    (hBs_gap : ∀ lo ∈ Bs', ∀ lo' ∈ Bs', lo < lo' → lo + 12 ≤ lo')
    (hBs_tr : ∀ lo ∈ Bs', bit N' (lo + 7) ≠ bit N' (lo + 8)) :
    ∑ r ∈ Ico 1 (2 ^ ρ),
        ‖((1 / (2 ^ lam : ℝ)) : ℂ) * ∑ Y ∈ range (2 ^ lam),
          Vl N' lam (Y + m' * (2 ^ (j0' - μ') * r)) * Vl N' lam Y‖ ≤
      2 * (2 : ℝ) ^ ρ * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card := by
  classical
  set Bs0 := Bs'.image (fun lo => lo - j0')
  have hBs0_card : Bs0.card = Bs'.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    have h1 := hBs_lo a ha; have h2 := hBs_lo b hb; dsimp only at hab; omega
  have hBs0_hi : ∀ b ∈ Bs0, b + 12 ≤ ρ := by
    intro b hb; obtain ⟨lo, hlo, rfl⟩ := mem_image.1 hb
    have := hBs_lo lo hlo; have := hBs_hi lo hlo; omega
  have hBs0_gap : ∀ b ∈ Bs0, ∀ b' ∈ Bs0, b < b' → b + 12 ≤ b' := by
    intro b hb b' hb' hlt
    obtain ⟨lo, hlo, rfl⟩ := mem_image.1 hb
    obtain ⟨lo', hlo', rfl⟩ := mem_image.1 hb'
    have h1 := hBs_lo lo hlo; have h2 := hBs_lo lo' hlo'
    have := hBs_gap lo hlo lo' hlo' (by omega); omega
  set c : ℝ := 2 ^ (-11 : ℤ)
  set f : ℕ → ℝ := fun x => ∏ b ∈ Bs0, (1 - c * if x / 2 ^ b % 4096 = 16 then 1 else 0)
  set τ : ℕ → ℕ := fun r => m' * r / 2 ^ μ'
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x; apply prod_nonneg; intro b _; split_ifs <;> norm_num [c, zpow_neg]
  have hpt : ∀ r ∈ Ico 1 (2 ^ ρ),
      ‖((1 / (2 ^ lam : ℝ)) : ℂ) * ∑ Y ∈ range (2 ^ lam),
        Vl N' lam (Y + m' * (2 ^ (j0' - μ') * r)) * Vl N' lam Y‖ ≤ f (τ r) := by
    intro r hr
    have hrlt : r < 2 ^ ρ := (mem_Ico.1 hr).2
    set h := m' * (2 ^ (j0' - μ') * r)
    set Bs_hit := Bs'.filter (fun lo => h / 2 ^ lo % 4096 = 16)
    have h1 := Vl_avg_bound_one lam N' h Bs_hit (by omega)
      (fun lo hlo => by have h1 := hBs_hi lo (mem_filter.1 hlo).1; omega)
      (fun lo hlo lo' hlo' hlt => hBs_gap lo (mem_filter.1 hlo).1 lo' (mem_filter.1 hlo').1 hlt)
      (fun lo hlo => hBs_tr lo (mem_filter.1 hlo).1)
      (fun lo hlo => (mem_filter.1 hlo).2)
    refine h1.trans (le_of_eq ?_)
    -- Show `h / 2^lo % 4096 = τ r / 2^(lo - j0') % 4096` for `lo ∈ Bs'`
    have hdig : ∀ lo ∈ Bs', h / 2 ^ lo % 4096 = τ r / 2 ^ (lo - j0') % 4096 := by
      intro lo hlo
      have hlo1 := hBs_lo lo hlo
      have hlo2 := hBs_hi lo hlo
      have hdiv_eq : h / 2 ^ j0' = τ r := by
        simp only [h, τ]
        have hpow : 2 ^ j0' = 2 ^ (j0' - μ') * 2 ^ μ' := by rw [← pow_add]; congr 1; omega
        rw [hpow, show m' * (2 ^ (j0' - μ') * r) = 2 ^ (j0' - μ') * (m' * r) by ring,
          Nat.mul_div_mul_left _ _ (by positivity)]
      rw [← hdiv_eq, Nat.div_div_eq_div_mul, ← pow_add, show j0' + (lo - j0') = lo by omega]
    -- Match `(1 - c)^Bs_hit.card = ∏ b ∈ Bs0, (1 - c * if τ r / 2^b % 4096 = 16 then 1 else 0)`
    have hprod_eq : (1 - c) ^ Bs_hit.card =
        ∏ lo ∈ Bs', (1 - c * if h / 2 ^ lo % 4096 = 16 then 1 else 0) := by
      rw [← prod_const, prod_filter]
      apply prod_congr rfl; intro lo _; split_ifs <;> ring
    rw [hprod_eq]
    simp only [f, Bs0]
    rw [Finset.prod_image (fun a ha b hb hab => by have := hBs_lo a ha; have := hBs_lo b hb; omega)]
    apply prod_congr rfl; intro lo hlo
    rw [hdig lo hlo]
  have hR2 : 2 ≤ 2 ^ ρ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ρ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hV : (Ico 1 (2 ^ ρ)).Nonempty := ⟨1, by simp; omega⟩
  have hVpos : (0 : ℝ) < ((2 ^ ρ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 ^ ρ - 1 by omega)
  have hτ_lt : ∀ v ∈ Ico 1 (2 ^ ρ), τ v ∈ range (2 ^ ρ) := by
    intro v hv
    rw [mem_range]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (lt_of_le_of_lt (Nat.mul_le_mul_right v hm2) (by rw [mul_comm (2 ^ ρ) (2 ^ μ')]; exact Nat.mul_lt_mul_of_pos_left (mem_Ico.1 hv).2 (by positivity)))
  have hτ_2to1 : ∀ x ∈ range (2 ^ ρ), ((Ico 1 (2 ^ ρ)).filter (fun v => τ v = x)).card ≤ 2 := by
    intro x _
    by_contra hgt
    push Not at hgt
    have hcard : 3 ≤ ((Ico 1 (2 ^ ρ)).filter (fun v => τ v = x)).card := hgt
    set Sx := (Ico 1 (2 ^ ρ)).filter (fun v => τ v = x)
    have hne : Sx.Nonempty := Finset.card_pos.1 (by omega)
    set v0 := Sx.min' hne
    set v1 := Sx.max' hne
    have hv0 : v0 ∈ Sx := Sx.min'_mem hne
    have hv1 : v1 ∈ Sx := Sx.max'_mem hne
    have hsub : Sx ⊆ Icc v0 v1 := fun v hv => mem_Icc.2 ⟨Sx.min'_le v hv, Sx.le_max' v hv⟩
    have hgap : 2 ≤ v1 - v0 := by
      have := (card_le_card hsub).trans (by rw [Nat.card_Icc])
      omega
    have heq0 : m' * v0 / 2 ^ μ' = x := (mem_filter.1 hv0).2
    have heq1 : m' * v1 / 2 ^ μ' = x := (mem_filter.1 hv1).2
    have hlo : x * 2 ^ μ' ≤ m' * v0 := by rw [← heq0, mul_comm]; exact Nat.mul_div_le _ _
    have hhi : m' * v1 < (x + 1) * 2 ^ μ' := by
      have := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ μ')).1 (show m' * v1 / 2 ^ μ' < x + 1 by omega)
      linarith
    have hdiff : 2 * m' ≤ m' * v1 - m' * v0 := by
      have : v0 + 2 ≤ v1 := by omega
      have h1 := Nat.mul_le_mul_left m' this
      rw [mul_add] at h1; omega
    have hspan : (x + 1) * 2 ^ μ' = x * 2 ^ μ' + 2 ^ μ' := by ring
    omega
  have h2to1 := D8Analytic.avg_two_to_one (Ico 1 (2 ^ ρ)) (range (2 ^ ρ)) τ hτ_lt hτ_2to1 hV f (fun x _ => hf0 x)
  rw [card_range, Nat.card_Ico] at h2to1
  have h1' : ∑ v ∈ Ico 1 (2 ^ ρ), f (τ v) ≤ 2 * ∑ x ∈ range (2 ^ ρ), f x := by
    have := mul_le_mul_of_nonneg_right h2to1 hVpos.le
    rw [div_mul_cancel₀ _ hVpos.ne'] at this
    refine this.trans (le_of_eq ?_)
    have hRne : ((2 ^ ρ : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have havg := sum_prod_blocks12_one c Bs0 ρ hBs0_hi hBs0_gap
  have hc_eq : 1 - c / 4096 = 1 - (2 : ℝ) ^ (-23 : ℤ) := by
    simp only [c, zpow_neg]; norm_num
  calc ∑ r ∈ Ico 1 (2 ^ ρ), _
      ≤ ∑ r ∈ Ico 1 (2 ^ ρ), f (τ r) := sum_le_sum hpt
    _ ≤ 2 * ∑ x ∈ range (2 ^ ρ), f x := h1'
    _ = 2 * ((2 : ℝ) ^ ρ * (1 - c / 4096) ^ Bs0.card) := by rw [havg]
    _ = 2 * (2 : ℝ) ^ ρ * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card := by rw [hc_eq, hBs0_card]; ring

set_option maxHeartbeats 600000 in
/-- **Complete-block borrow truncation for Type I**:
for odd `m'`, `1 ≤ lam < a''`, `h < 2^{lam - ρ - 4}`, `m' * t' + h ≤ N'`:
`‖∑_{k ∈ Icc 1 t'} Flo N' a'' (m' * k + h) * Flo N' a'' (m' * k)‖ ≤ t' * |E_I| + t' * 2^{-ρ} + 2^lam`. -/
theorem typeI_corr_trunc_le (N' a'' lam ρ m' h t' : ℕ)
    (hm_odd : Odd m') (hlam1 : 1 ≤ lam) (hlam_a : lam ≤ a'') (hρ4 : ρ + 4 ≤ lam)
    (hh : h < 2 ^ (lam - ρ - 4)) (htN : m' * t' + h ≤ N') :
    ‖∑ k ∈ Icc 1 t', Flo N' a'' (m' * k + h) * Flo N' a'' (m' * k)‖ ≤
      (t' : ℝ) * ‖((1 / (2 ^ lam : ℝ)) : ℂ) * ∑ Y ∈ range (2 ^ lam), Vl N' lam (Y + h) * Vl N' lam Y‖ +
      (t' : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) + (2 : ℝ) ^ lam := by
  set Q := 2 ^ lam
  set B := 2 ^ (lam - ρ - 4)
  have hQpos : 0 < Q := by positivity
  have hB_le_Q : B ≤ Q := Nat.pow_le_pow_right (by norm_num) (by omega)
  set q := t' / Q
  set E : ℂ := ((1 / (Q : ℝ)) : ℂ) * ∑ Y ∈ range Q, Vl N' lam (Y + h) * Vl N' lam Y
  -- Split `Icc 1 t'` into `q` complete blocks of length `Q` and a tail of length `< Q`
  have hsplit : ∑ k ∈ Icc 1 t', Flo N' a'' (m' * k + h) * Flo N' a'' (m' * k) =
      (∑ b ∈ range q, ∑ k ∈ Icc (b * Q + 1) ((b + 1) * Q),
        Flo N' a'' (m' * k + h) * Flo N' a'' (m' * k)) +
      ∑ k ∈ Icc (q * Q + 1) t', Flo N' a'' (m' * k + h) * Flo N' a'' (m' * k) := by
    have hqQ : q * Q ≤ t' := Nat.div_mul_le_self t' Q
    have hdisj : Disjoint (Icc 1 (q * Q)) (Icc (q * Q + 1) t') := by
      rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
    have hunion : Icc 1 t' = Icc 1 (q * Q) ∪ Icc (q * Q + 1) t' := by
      ext k; simp only [mem_Icc, mem_union]; omega
    rw [hunion, sum_union hdisj]
    congr 1
    clear hdisj hunion hqQ htN
    induction q with
    | zero => simp
    | succ q ih =>
      rw [sum_range_succ, ← ih]
      have h1 : Icc 1 ((q + 1) * Q) = Icc 1 (q * Q) ∪ Icc (q * Q + 1) ((q + 1) * Q) := by
        ext k; simp only [mem_Icc, mem_union]
        have : q * Q ≤ (q + 1) * Q := Nat.mul_le_mul_right Q (Nat.le_succ q)
        omega
      have hd : Disjoint (Icc 1 (q * Q)) (Icc (q * Q + 1) ((q + 1) * Q)) := by
        rw [disjoint_left]; intro k h1' h2'; simp only [mem_Icc] at h1' h2'; omega
      rw [h1, sum_union hd]
  -- Bound each complete block `b ∈ range q`
  have hcop : Nat.Coprime m' Q := Nat.Coprime.pow_right lam (Nat.coprime_two_right.2 hm_odd)
  have hblk : ∀ b ∈ range q,
      ‖∑ k ∈ Icc (b * Q + 1) ((b + 1) * Q), Flo N' a'' (m' * k + h) * Flo N' a'' (m' * k)‖ ≤
        (Q : ℝ) * ‖E‖ + 4 * (B : ℝ) := by
    intro b hb
    have hb_lt : b < q := mem_range.1 hb
    have hupper : (b + 1) * Q ≤ t' :=
      (Nat.mul_le_mul_right Q hb_lt).trans (Nat.div_mul_le_self t' Q)
    -- On this block, `Vl` sum equals `Q * E` (since `k ↦ (m' * k) % Q` is a bijection onto `range Q`)
    have hVl_blk : ∑ k ∈ Icc (b * Q + 1) ((b + 1) * Q),
        Vl N' lam (m' * k + h) * Vl N' lam (m' * k) = (Q : ℂ) * E := by
      have hper : ∀ u : ℕ, Vl N' lam (u % Q) = Vl N' lam u := by
        intro u; unfold Vl; congr 1; apply sum_congr rfl; intro j hj
        have hj' : j ≤ lam := by simp only [mem_Ico] at hj; omega
        exact D8RowB2k.bor_eq_of_mod_eq N' j (u % Q) u (Nat.mod_mod_of_dvd u (pow_dvd_pow 2 hj'))
      have hper2 : ∀ u : ℕ, Vl N' lam (u % Q + h) = Vl N' lam (u + h) := by
        intro u
        rw [← hper (u % Q + h), ← hper (u + h)]
        congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hbij : ∑ k ∈ Icc (b * Q + 1) ((b + 1) * Q), Vl N' lam (m' * k + h) * Vl N' lam (m' * k) =
          ∑ Y ∈ range Q, Vl N' lam (Y + h) * Vl N' lam Y := by
        haveI : NeZero Q := ⟨hQpos.ne'⟩
        refine sum_bij (fun k _ => (m' * k) % Q) ?_ ?_ ?_ ?_
        · intro k _; exact mem_range.2 (Nat.mod_lt _ hQpos)
        · intro k1 hk1 k2 hk2 heq
          simp only [mem_Icc] at hk1 hk2
          have hzm : ((m' * k1 : ℕ) : ZMod Q) = ((m' * k2 : ℕ) : ZMod Q) :=
            (ZMod.natCast_eq_natCast_iff' _ _ _).2 heq
          have hkzm : (k1 : ZMod Q) = (k2 : ZMod Q) := by
            push_cast at hzm
            have h3 := congrArg (fun z => (m' : ZMod Q)⁻¹ * z) hzm
            simp only [← mul_assoc, mul_comm ((m' : ZMod Q)⁻¹) (m' : ZMod Q),
              ZMod.coe_mul_inv_eq_one m' hcop, one_mul] at h3
            exact h3
          have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hkzm
          -- `k1, k2 ∈ Icc (b*Q + 1) ((b+1)*Q)` with `k1 % Q = k2 % Q` implies `k1 = k2`
          have hmul_eq : (b + 1) * Q = b * Q + Q := by ring
          have hdvd : (Q : ℤ) ∣ ((k1 : ℤ) - (k2 : ℤ)) := by
            rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
            exact_mod_cast hmod
          have hnat : Q ∣ ((k1 : ℤ) - (k2 : ℤ)).natAbs := Int.natCast_dvd.1 hdvd
          have hlt : ((k1 : ℤ) - (k2 : ℤ)).natAbs < Q := by omega
          have hzero := Nat.eq_zero_of_dvd_of_lt hnat hlt
          omega
        · intro Y hY
          have hYlt : Y < Q := mem_range.1 hY
          set minv := ((m' : ZMod Q)⁻¹).val
          set r := (minv * Y) % Q
          set k := if r = 0 then (b + 1) * Q else b * Q + r
          have hk_mem : k ∈ Icc (b * Q + 1) ((b + 1) * Q) := by
            simp only [k, mem_Icc]
            split_ifs with hr0
            · exact ⟨by nlinarith, le_rfl⟩
            · have hrlt : r < Q := Nat.mod_lt _ hQpos
              exact ⟨by omega, by nlinarith⟩
          have hk_mod : k % Q = r := by
            simp only [k]; split_ifs with hr0
            · rw [hr0, Nat.mul_mod_left]
            · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hQpos)]
          refine ⟨k, hk_mem, ?_⟩
          have hzm : ((m' * k : ℕ) : ZMod Q) = (Y : ZMod Q) := by
            have hk_eq : (k : ZMod Q) = (r : ZMod Q) := by
              rw [← ZMod.natCast_mod k Q, hk_mod, ZMod.natCast_mod]
            rw [Nat.cast_mul, hk_eq]
            simp only [r, minv, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc]
            rw [ZMod.coe_mul_inv_eq_one m' hcop, one_mul]
          have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hzm
          rwa [Nat.mod_eq_of_lt hYlt] at this
        · intro k _; rw [hper2, hper]
      rw [hbij]
      simp only [E]
      have hQne : (Q : ℂ) ≠ 0 := by exact_mod_cast hQpos.ne'
      push_cast; field_simp
    -- Compare `Flo * Flo` with `Vl * Vl` via `parity_trunc_c_prod`
    set Bad : ℕ → Prop := fun Y => Q - B ≤ Y ∨ (N' + Q - Y) % Q < B
    classical
    have hdiff : ‖(∑ k ∈ Icc (b * Q + 1) ((b + 1) * Q), Flo N' a'' (m' * k + h) * Flo N' a'' (m' * k)) -
        (∑ k ∈ Icc (b * Q + 1) ((b + 1) * Q), Vl N' lam (m' * k + h) * Vl N' lam (m' * k))‖ ≤
        4 * (B : ℝ) := by
      rw [← sum_sub_distrib]
      have hpt : ∀ k ∈ Icc (b * Q + 1) ((b + 1) * Q),
          ‖Flo N' a'' (m' * k + h) * Flo N' a'' (m' * k) - Vl N' lam (m' * k + h) * Vl N' lam (m' * k)‖ ≤
          if Bad ((m' * k) % Q) then (2 : ℝ) else 0 := by
        intro k hk
        have hkt : k ≤ t' := (mem_Icc.1 hk).2.trans hupper
        by_cases hbad : Bad ((m' * k) % Q)
        · rw [if_pos hbad]
          refine (norm_sub_le _ _).trans ?_
          simp only [Flo, Vl, norm_mul, norm_neg_one_pow]; norm_num
        · rw [if_neg hbad]
          have h1 : (m' * k) % Q + B < Q := by
            have : ¬ (Q - B ≤ (m' * k) % Q) := fun h => hbad (Or.inl h)
            omega
          have h2 : (B : ℤ) ≤ ((N' : ℤ) - (m' * k : ℕ)) % (2 ^ lam : ℤ) := by
            have hnb : ¬ ((N' + Q - (m' * k) % Q) % Q < B) := fun h => hbad (Or.inr h)
            have hmod_eq : (((N' + Q - (m' * k) % Q) % Q : ℕ) : ℤ) = ((N' : ℤ) - (m' * k : ℕ)) % (2 ^ lam : ℤ) := by
              have hlt : (m' * k) % Q < Q := Nat.mod_lt _ hQpos
              have ha : (N' + Q - (m' * k) % Q : ℕ) = N' + (Q - (m' * k) % Q) := by omega
              have hb : (((N' + Q - (m' * k) % Q : ℕ) : ℤ)) % (Q : ℤ) = ((N' : ℤ) - (m' * k : ℕ)) % (Q : ℤ) := by
                rw [ha, Nat.cast_add, Nat.cast_sub hlt.le]
                have h3 : (N' : ℤ) + ((Q : ℤ) - ((m' * k) % Q : ℕ)) =
                    ((N' : ℤ) - (m' * k : ℕ)) + (Q : ℤ) * (((m' * k) / Q : ℕ) + 1) := by
                  have hd := Nat.div_add_mod (m' * k) Q
                  have hdZ : (Q : ℤ) * ((m' * k) / Q : ℕ) + ((m' * k) % Q : ℕ) = (m' * k : ℕ) := by exact_mod_cast hd
                  linarith
                rw [h3, Int.add_mul_emod_self_left]
              exact_mod_cast hb
            rw [← hmod_eq]
            exact_mod_cast (show B ≤ (N' + Q - (m' * k) % Q) % Q by omega)
          have hmkh : m' * k + h ≤ N' := (Nat.add_le_add_right (Nat.mul_le_mul_left m' hkt) h).trans htN
          have hmk : m' * k ≤ N' := (Nat.le_add_right _ h).trans hmkh
          rw [Flo_mul_Flo_eq_Vl_mul_Vl N' a'' (m' * k + h) (m' * k) (by omega) hmkh hmk]
          have hptc := parity_trunc_c_prod (Finset.univ : Finset (Fin 2)) (by decide) N' a'' lam B (m' * k)
            (fun i => if i = 0 then h else 0)
            (fun i _ => by fin_cases i <;> simp [hh]; positivity)
            hlam1 hlam_a h1 h2
          norm_num [Fin.prod_univ_two] at hptc
          change ‖(-1 : ℂ) ^ Cb N' a'' (m' * k + h) * (-1 : ℂ) ^ Cb N' a'' (m' * k) -
              Vl N' lam (m' * k + h) * Vl N' lam (m' * k)‖ ≤ 0
          rw [hptc, sub_self, norm_zero]
      calc ‖∑ k ∈ Icc (b * Q + 1) ((b + 1) * Q), _‖
          ≤ ∑ k ∈ Icc (b * Q + 1) ((b + 1) * Q), if Bad ((m' * k) % Q) then (2 : ℝ) else 0 :=
            (norm_sum_le _ _).trans (sum_le_sum hpt)
        _ = ∑ Y ∈ range Q, if Bad Y then (2 : ℝ) else 0 := by
            -- Same bijection `k ↦ (m' * k) % Q`!
            haveI : NeZero Q := ⟨hQpos.ne'⟩
            refine sum_bij (fun k _ => (m' * k) % Q) ?_ ?_ ?_ ?_
            · intro k _; exact mem_range.2 (Nat.mod_lt _ hQpos)
            · intro k1 hk1 k2 hk2 heq
              simp only [mem_Icc] at hk1 hk2
              have hzm : ((m' * k1 : ℕ) : ZMod Q) = ((m' * k2 : ℕ) : ZMod Q) :=
                (ZMod.natCast_eq_natCast_iff' _ _ _).2 heq
              have hkzm : (k1 : ZMod Q) = (k2 : ZMod Q) := by
                push_cast at hzm
                have h3 := congrArg (fun z => (m' : ZMod Q)⁻¹ * z) hzm
                simp only [← mul_assoc, mul_comm ((m' : ZMod Q)⁻¹) (m' : ZMod Q),
                  ZMod.coe_mul_inv_eq_one m' hcop, one_mul] at h3
                exact h3
              have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hkzm
              have hdvd : (Q : ℤ) ∣ ((k1 : ℤ) - (k2 : ℤ)) := by
                rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
                exact_mod_cast hmod
              have hmul_eq : (b + 1) * Q = b * Q + Q := by ring
              have hnat : Q ∣ ((k1 : ℤ) - (k2 : ℤ)).natAbs := Int.natCast_dvd.1 hdvd
              have hzero := Nat.eq_zero_of_dvd_of_lt hnat (by omega)
              omega
            · intro Y hY
              have hYlt : Y < Q := mem_range.1 hY
              set minv := ((m' : ZMod Q)⁻¹).val
              set r := (minv * Y) % Q
              set k := if r = 0 then (b + 1) * Q else b * Q + r
              have hk_mem : k ∈ Icc (b * Q + 1) ((b + 1) * Q) := by
                simp only [k, mem_Icc]; split_ifs with hr0
                · exact ⟨by nlinarith, le_rfl⟩
                · have hrlt : r < Q := Nat.mod_lt _ hQpos; exact ⟨by omega, by nlinarith⟩
              have hk_mod : k % Q = r := by
                simp only [k]; split_ifs with hr0
                · rw [hr0, Nat.mul_mod_left]
                · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hQpos)]
              refine ⟨k, hk_mem, ?_⟩
              have hzm : ((m' * k : ℕ) : ZMod Q) = (Y : ZMod Q) := by
                have hk_eq : (k : ZMod Q) = (r : ZMod Q) := by
                  rw [← ZMod.natCast_mod k Q, hk_mod, ZMod.natCast_mod]
                rw [Nat.cast_mul, hk_eq]
                simp only [r, minv, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ← mul_assoc]
                rw [ZMod.coe_mul_inv_eq_one m' hcop, one_mul]
              have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hzm
              rwa [Nat.mod_eq_of_lt hYlt] at this
            · intro _ _; rfl
        _ = 2 * (((range Q).filter Bad).card : ℝ) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * (2 * (B : ℝ)) := by
            gcongr
            have hunion : (range Q).filter Bad ⊆
                (range Q).filter (fun Y => Q - B ≤ Y) ∪ (range Q).filter (fun Y => (N' + Q - Y) % Q < B) := by
              intro Y hY; simp only [mem_filter, mem_range, mem_union, Bad] at hY ⊢
              rcases hY.2 with h1 | h2
              · exact Or.inl ⟨hY.1, h1⟩
              · exact Or.inr ⟨hY.1, h2⟩
            have hc1 : ((range Q).filter (fun Y => Q - B ≤ Y)).card ≤ B := by
              have hsub1 : (range Q).filter (fun Y => Q - B ≤ Y) ⊆ Ico (Q - B) Q := by
                intro Y hY; simp only [mem_filter, mem_range, mem_Ico] at hY ⊢; omega
              exact (card_le_card hsub1).trans (by rw [Nat.card_Ico]; omega)
            have hc2 : ((range Q).filter (fun Y => (N' + Q - Y) % Q < B)).card ≤ B := by
              have hinj : Set.InjOn (fun Y => (N' + Q - Y) % Q)
                  (((range Q).filter (fun Y => (N' + Q - Y) % Q < B)) : Set ℕ) := by
                intro r1 hr1 r2 hr2 heq
                simp only [mem_coe, mem_filter, mem_range] at hr1 hr2
                have h1 : (N' + Q - r1 + r1) % Q = (N' + Q - r2 + r2) % Q := by
                  rw [show N' + Q - r1 + r1 = N' + Q by omega, show N' + Q - r2 + r2 = N' + Q by omega]
                have h2 : ((N' + Q - r1) % Q + r1) % Q = ((N' + Q - r2) % Q + r2) % Q := by
                  simpa [Nat.add_mod] using h1
                dsimp only at heq; rw [heq] at h2
                set c0 := (N' + Q - r2) % Q
                have hZ : ((c0 + r1 : ℕ) : ℤ) % (Q : ℤ) = ((c0 + r2 : ℕ) : ℤ) % (Q : ℤ) := by exact_mod_cast h2
                have hdvd : (Q : ℤ) ∣ ((r1 : ℤ) - (r2 : ℤ)) := by
                  have := Int.dvd_iff_emod_eq_zero.2 (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hZ)
                  simpa [show ((c0 + r1 : ℕ) : ℤ) - ((c0 + r2 : ℕ) : ℤ) = (r1 : ℤ) - (r2 : ℤ) by push_cast; ring] using this
                have hzero := Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.1 hdvd) (by omega)
                omega
              calc ((range Q).filter (fun Y => (N' + Q - Y) % Q < B)).card
                  = (((range Q).filter (fun Y => (N' + Q - Y) % Q < B)).image (fun Y => (N' + Q - Y) % Q)).card :=
                    (card_image_of_injOn hinj).symm
                _ ≤ (range B).card := card_le_card (by
                    intro y hy; obtain ⟨r, hr, rfl⟩ := mem_image.1 hy; exact mem_range.2 (mem_filter.1 hr).2)
                _ = B := card_range B
            have htot_c : ((range Q).filter Bad).card ≤ 2 * B := by
              have := (card_le_card hunion).trans (card_union_le _ _); omega
            exact_mod_cast htot_c
        _ = 4 * (B : ℝ) := by ring
    calc ‖∑ k ∈ Icc (b * Q + 1) ((b + 1) * Q), Flo N' a'' (m' * k + h) * Flo N' a'' (m' * k)‖
        = ‖((∑ k ∈ Icc (b * Q + 1) ((b + 1) * Q), Flo N' a'' (m' * k + h) * Flo N' a'' (m' * k)) -
            (∑ k ∈ Icc (b * Q + 1) ((b + 1) * Q), Vl N' lam (m' * k + h) * Vl N' lam (m' * k))) +
            (Q : ℂ) * E‖ := by rw [hVl_blk]; ring_nf
      _ ≤ ‖_ - _‖ + ‖(Q : ℂ) * E‖ := norm_add_le _ _
      _ ≤ 4 * (B : ℝ) + (Q : ℝ) * ‖E‖ := by
          rw [norm_mul, Complex.norm_natCast]; linarith
      _ = (Q : ℝ) * ‖E‖ + 4 * (B : ℝ) := by ring
  -- Bound the tail block
  have htail : ‖∑ k ∈ Icc (q * Q + 1) t', Flo N' a'' (m' * k + h) * Flo N' a'' (m' * k)‖ ≤ (Q : ℝ) := by
    calc _ ≤ ∑ _k ∈ Icc (q * Q + 1) t', (1 : ℝ) :=
          (norm_sum_le _ _).trans (sum_le_sum fun k _ => by simp only [Flo, norm_mul, norm_neg_one_pow]; norm_num)
      _ = ((Icc (q * Q + 1) t').card : ℝ) := by simp
      _ ≤ (Q : ℝ) := by
          rw [Nat.card_Icc]
          have h1 := Nat.div_add_mod t' Q
          have h2 := Nat.mod_lt t' hQpos
          have h3 : q * Q = Q * (t' / Q) := mul_comm q Q
          have h4 : t' < q * Q + Q := by linarith
          exact_mod_cast (show t' + 1 - (q * Q + 1) ≤ Q by omega)
  -- Combine complete blocks and tail
  have hqQ_le : (q : ℝ) * (Q : ℝ) ≤ (t' : ℝ) := by exact_mod_cast Nat.div_mul_le_self t' Q
  have h4B : 4 * (B : ℝ) ≤ (Q : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) := by
    have h1 : 4 * B * 2 ^ ρ ≤ Q := by
      simp only [B, Q]
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact_mod_cast h1
  rw [hsplit]
  calc ‖(∑ b ∈ range q, _) + _‖
      ≤ (∑ b ∈ range q, ‖∑ k ∈ Icc (b * Q + 1) ((b + 1) * Q), Flo N' a'' (m' * k + h) * Flo N' a'' (m' * k)‖) +
          ‖∑ k ∈ Icc (q * Q + 1) t', Flo N' a'' (m' * k + h) * Flo N' a'' (m' * k)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
    _ ≤ (∑ _b ∈ range q, ((Q : ℝ) * ‖E‖ + 4 * (B : ℝ))) + (Q : ℝ) :=
        add_le_add (sum_le_sum hblk) htail
    _ = (q : ℝ) * (Q : ℝ) * ‖E‖ + (q : ℝ) * (4 * (B : ℝ)) + (Q : ℝ) := by
        rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ (t' : ℝ) * ‖E‖ + (q : ℝ) * ((Q : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) + (Q : ℝ) := by
        gcongr
    _ ≤ (t' : ℝ) * ‖E‖ + (t' : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) + (Q : ℝ) := by
        rw [← mul_assoc]; gcongr
    _ = _ := by simp only [E, Q, Nat.cast_pow, Nat.cast_ofNat]

/-! ## Part 4: Lemma `pvmb-lem:typeI` (odd `m'`, unit weight, and `log k` weight) -/

set_option maxHeartbeats 800000 in
/-- Core Type I bound for odd `m'` and unit weight. -/
theorem typeI_odd_bound (N' a'' j0' ρ μ' m' t : ℕ) (Bs' : Finset ℕ) (ϑ' : ℝ)
    (hρ : 12 ≤ ρ) (hμ' : μ' ≤ j0') (ha'' : j0' + 2 * ρ + 4 ≤ a'')
    (hm1 : 2 ^ μ' < 2 * m') (hm2 : m' ≤ 2 ^ μ') (hm_odd : Odd m') (htN : m' * t ≤ N')
    (hBs_lo : ∀ lo ∈ Bs', j0' ≤ lo) (hBs_hi : ∀ lo ∈ Bs', lo + 12 ≤ j0' + ρ)
    (hBs_gap : ∀ lo ∈ Bs', ∀ lo' ∈ Bs', lo < lo' → lo + 12 ≤ lo')
    (hBs_tr : ∀ lo ∈ Bs', bit N' (lo + 7) ≠ bit N' (lo + 8)) :
    let lam := j0' + 2 * ρ + 4
    ‖∑ k ∈ Icc 1 t, Flo N' a'' (m' * k) * eC (ϑ' * k)‖ ≤
      2 * (t : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) +
      3 * Real.sqrt ((t : ℝ) * (2 : ℝ) ^ lam) +
      2 * (2 : ℝ) ^ lam +
      2 * (t : ℝ) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (Bs'.card / 2) := by
  intro lam
  by_cases ht0 : t = 0
  · subst ht0
    have h0 : 0 ≤ (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (Bs'.card / 2) := pow_nonneg (by rw [zpow_neg]; norm_num) _
    simp only [show Icc 1 0 = ∅ from rfl, sum_empty, norm_zero, Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero, zero_add, add_zero]
    positivity
  set R := 2 ^ ρ
  set d := 2 ^ (j0' - μ')
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hd1 : 1 ≤ d := Nat.one_le_two_pow
  -- Van der Corput along step `d` and length `R`
  set w : ℤ → ℂ := fun k =>
    if 1 ≤ k ∧ k ≤ t then Flo N' a'' (m' * k.toNat) * eC (ϑ' * (k.toNat : ℝ)) else 0
  have hsum_eq : ∑ k ∈ Icc 1 t, Flo N' a'' (m' * k) * eC (ϑ' * k) = ∑ k ∈ Ico (1 : ℤ) (1 + t), w k := by
    refine sum_bij (fun (k : ℕ) _ => (k : ℤ)) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc, mem_Ico] at hk ⊢; omega
    · intro k1 _ k2 _ h; omega
    · intro k hk; simp only [mem_Ico] at hk; refine ⟨k.toNat, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; simp only [mem_Icc] at hk; simp only [w, Int.toNat_natCast]; rw [if_pos ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩]
  have hw0 : ∀ k, k ∉ Ico (1 : ℤ) (1 + t) → w k = 0 := by
    intro k hk; simp only [mem_Ico] at hk; simp only [w]; rw [if_neg (by omega)]
  have hvdc := (D8Analytic.vdc_jackson_a w 1 t d R hd1 hR1 hw0).1
  rw [← hsum_eq] at hvdc
  -- Rewrite `fejerCorr` into diagonal `r = 0` plus `2 * Re ∑_{1 ≤ r < R}`
  have hcorr_bd : (fejerCorr w (Ico (1 : ℤ) (1 + t)) d R).re ≤
      (t : ℝ) + 2 * ∑ r ∈ Ico 1 R,
        ‖∑ k ∈ Icc 1 (t - d * r), Flo N' a'' (m' * k + m' * (d * r)) * Flo N' a'' (m' * k)‖ := by
    unfold fejerCorr
    have hsplit : Ioo (-(R : ℤ)) (R : ℤ) = insert 0 (Ico (1 : ℤ) (R : ℤ) ∪ Ico (-(R : ℤ) + 1) 0) := by
      ext r; simp only [mem_Ioo, mem_insert, mem_union, mem_Ico]; omega
    have h0not : (0 : ℤ) ∉ Ico (1 : ℤ) (R : ℤ) ∪ Ico (-(R : ℤ) + 1) 0 := by
      simp only [mem_union, mem_Ico]; omega
    have hdj : Disjoint (Ico (1 : ℤ) (R : ℤ)) (Ico (-(R : ℤ) + 1) 0) := by
      rw [disjoint_left]; intro r h1 h2; simp only [mem_Ico] at h1 h2; omega
    rw [hsplit, sum_insert h0not, sum_union hdj, Complex.add_re, Complex.add_re]
    -- `r = 0` term is `≤ t`
    have hr0 : ((1 - |(0 : ℤ)| / (R : ℝ) : ℝ) * corr w (Ico (1 : ℤ) (1 + t)) (d * 0)).re ≤ (t : ℝ) := by
      simp only [abs_zero, Int.cast_zero, zero_div, sub_zero, Complex.ofReal_one, one_mul, mul_zero]
      unfold corr
      rw [Complex.re_sum]
      calc ∑ k ∈ Ico (1 : ℤ) (1 + t), (w (k + 0) * conj (w k)).re
          ≤ ∑ _k ∈ Ico (1 : ℤ) (1 + t), (1 : ℝ) := by
            apply sum_le_sum; intro k hk
            simp only [add_zero, w, mem_Ico] at hk ⊢
            rw [if_pos ⟨by omega, by omega⟩]
            refine (Complex.re_le_norm _).trans ?_
            simp only [Flo, norm_mul, Complex.norm_conj, norm_neg_one_pow, norm_eC]; norm_num
        _ = (t : ℝ) := by simp
    -- Negative `r` terms equal conjugate of positive `r` terms, so same real part!
    have hneg : (∑ s ∈ Ico (-(R : ℤ) + 1) 0, ((1 - |(s : ℝ)| / R : ℝ) : ℂ) * corr w (Ico (1 : ℤ) (1 + t)) (d * s)).re =
        (∑ s ∈ Ico (1 : ℤ) (R : ℤ), ((1 - |(s : ℝ)| / R : ℝ) : ℂ) * corr w (Ico (1 : ℤ) (1 + t)) (d * s)).re := by
      rw [Complex.re_sum, Complex.re_sum]
      refine sum_bij (fun s _ => -s) ?_ ?_ ?_ ?_
      · intro s hs; simp only [mem_Ico] at hs ⊢; omega
      · intro s1 _ s2 _ h; omega
      · intro r hr; simp only [mem_Ico] at hr; exact ⟨-r, mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
      · intro s _
        simp only [Int.cast_neg, abs_neg, Complex.re_ofReal_mul]
        congr 1
        have hcs : corr w (Ico (1 : ℤ) (1 + t)) ((d : ℤ) * s) =
            conj (corr w (Ico (1 : ℤ) (1 + t)) ((d : ℤ) * (-s))) := by
          -- `∑_k w(k + ds) conj(w k) = conj(∑_j w(j - ds) conj(w j))` by substituting `j = k + ds`
          unfold corr
          simp only [conj, map_sum]
          have h1 : ∑ k ∈ Ico (1 : ℤ) (1 + t), w (k + (d : ℤ) * s) * conj (w k) =
              ∑ k ∈ Ico (1 : ℤ) (1 + t),
                if 1 ≤ k + (d : ℤ) * s ∧ k + (d : ℤ) * s < 1 + t then w (k + (d : ℤ) * s) * conj (w k) else 0 := by
            apply sum_congr rfl; intro k _
            split_ifs with h
            · rfl
            · rw [hw0 _ (by simp only [mem_Ico]; exact h), zero_mul]
          have h2 : ∑ j ∈ Ico (1 : ℤ) (1 + t), conj (w (j + (d : ℤ) * -s) * conj (w j)) =
              ∑ j ∈ Ico (1 : ℤ) (1 + t),
                if 1 ≤ j - (d : ℤ) * s ∧ j - (d : ℤ) * s < 1 + t then w j * conj (w (j - (d : ℤ) * s)) else 0 := by
            apply sum_congr rfl; intro j _
            have hmul : (d : ℤ) * -s = -((d : ℤ) * s) := by ring
            rw [hmul, ← sub_eq_add_neg]
            simp only [conj, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
            split_ifs with h
            · rfl
            · rw [hw0 (j - s * (d : ℤ)) (by simp only [mem_Ico]; exact h), map_zero, mul_zero]
          rw [h1, h2, ← sum_filter, ← sum_filter]
          refine sum_bij (fun k _ => k + (d : ℤ) * s) ?_ ?_ ?_ ?_
          · intro k hk; simp only [mem_filter, mem_Ico] at hk ⊢; omega
          · intro k1 _ k2 _ h; omega
          · intro j hj; simp only [mem_filter, mem_Ico] at hj
            exact ⟨j - (d : ℤ) * s, mem_filter.2 ⟨mem_Ico.2 ⟨hj.2.1, hj.2.2⟩, by omega, by omega⟩, by omega⟩
          · intro k _; simp
        rw [hcs, Complex.conj_re]
    -- Positive `r` terms: pull out constant phase `eC (ϑ' * d * r)`
    have hpos : (∑ s ∈ Ico (1 : ℤ) (R : ℤ), ((1 - |(s : ℝ)| / R : ℝ) : ℂ) * corr w (Ico (1 : ℤ) (1 + t)) (d * s)).re ≤
        ∑ r ∈ Ico 1 R, ‖∑ k ∈ Icc 1 (t - d * r), Flo N' a'' (m' * k + m' * (d * r)) * Flo N' a'' (m' * k)‖ := by
      rw [Complex.re_sum]
      have hbi : ∑ s ∈ Ico (1 : ℤ) (R : ℤ), (((1 - |(s : ℝ)| / R : ℝ) : ℂ) * corr w (Ico (1 : ℤ) (1 + t)) (d * s)).re =
          ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) * (corr w (Ico (1 : ℤ) (1 + t)) (d * r)).re := by
        refine sum_bij (fun s _ => s.toNat) ?_ ?_ ?_ ?_
        · intro s hs; simp only [mem_Ico] at hs ⊢; omega
        · intro s1 hs1 s2 hs2 h; simp only [mem_Ico] at hs1 hs2; omega
        · intro r hr; simp only [mem_Ico] at hr; exact ⟨(r : ℤ), mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
        · intro s hs
          simp only [mem_Ico] at hs
          rw [Complex.re_ofReal_mul, abs_of_nonneg (by exact_mod_cast (show 0 ≤ s by omega))]
          have : ((s.toNat : ℕ) : ℤ) = s := by omega
          have hR' : ((s.toNat : ℕ) : ℝ) = (s : ℝ) := by exact_mod_cast this
          rw [hR', this]
      rw [hbi]
      apply sum_le_sum; intro r hr
      have hr' := mem_Ico.1 hr
      have h1 : 0 ≤ 1 - (r : ℝ) / R := by
        have : (r : ℝ) / R ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hr'.2.le
        linarith
      have h2 : 1 - (r : ℝ) / R ≤ 1 := by linarith [show (0 : ℝ) ≤ (r : ℝ) / R by positivity]
      have hcorr_eq : corr w (Ico (1 : ℤ) (1 + t)) ((d : ℤ) * (r : ℤ)) =
          eC (ϑ' * ((d * r : ℕ) : ℝ)) *
            ∑ k ∈ Icc 1 (t - d * r), Flo N' a'' (m' * k + m' * (d * r)) * Flo N' a'' (m' * k) := by
        unfold corr
        have hstep : ∑ k ∈ Ico (1 : ℤ) (1 + t), w (k + (d : ℤ) * (r : ℤ)) * conj (w k) =
            ∑ k ∈ Icc 1 t, if k + d * r ≤ t then
              eC (ϑ' * ((d * r : ℕ) : ℝ)) * (Flo N' a'' (m' * k + m' * (d * r)) * Flo N' a'' (m' * k))
            else 0 := by
          refine sum_bij (fun k _ => k.toNat) ?_ ?_ ?_ ?_
          · intro k hk; simp only [mem_Ico, mem_Icc] at hk ⊢; omega
          · intro k1 hk1 k2 hk2 h; simp only [mem_Ico] at hk1 hk2; omega
          · intro k hk; simp only [mem_Icc] at hk; exact ⟨(k : ℤ), mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
          · intro k hk
            simp only [mem_Ico] at hk
            set kn := k.toNat
            have hkn : (kn : ℤ) = k := Int.toNat_of_nonneg (by omega)
            have haddZ : k + (d : ℤ) * (r : ℤ) = ((kn + d * r : ℕ) : ℤ) := by push_cast; linarith
            have hto : (k + (d : ℤ) * (r : ℤ)).toNat = kn + d * r := by rw [haddZ, Int.toNat_natCast]
            have hk_cond : (1 : ℤ) ≤ k ∧ k ≤ (t : ℤ) := ⟨by omega, by omega⟩
            simp only [w]
            rw [if_pos hk_cond]
            by_cases hle : kn + d * r ≤ t
            · have hcond : (1 : ℤ) ≤ k + (d : ℤ) * (r : ℤ) ∧ k + (d : ℤ) * (r : ℤ) ≤ (t : ℤ) :=
                ⟨by linarith [show (0 : ℤ) ≤ (d : ℤ) * (r : ℤ) by positivity], by rw [haddZ]; exact_mod_cast hle⟩
              rw [if_pos hle, if_pos hcond, hto]
              have hconj : conj (Flo N' a'' (m' * kn) * eC (ϑ' * (kn : ℝ))) =
                  Flo N' a'' (m' * kn) * eC (-(ϑ' * (kn : ℝ))) := by
                simp only [conj, Flo, map_mul, map_pow, map_neg, map_one, D8RowB2e.conj_eC]
              rw [hconj]
              have heC : eC (ϑ' * ((kn + d * r : ℕ) : ℝ)) * eC (-(ϑ' * (kn : ℝ))) = eC (ϑ' * ((d * r : ℕ) : ℝ)) := by
                rw [← eC_add]; congr 1; push_cast; ring
              rw [show m' * (kn + d * r) = m' * kn + m' * (d * r) by ring]
              calc Flo N' a'' (m' * kn + m' * (d * r)) * eC (ϑ' * ((kn + d * r : ℕ) : ℝ)) *
                    (Flo N' a'' (m' * kn) * eC (-(ϑ' * (kn : ℝ))))
                  = (eC (ϑ' * ((kn + d * r : ℕ) : ℝ)) * eC (-(ϑ' * (kn : ℝ)))) *
                    (Flo N' a'' (m' * kn + m' * (d * r)) * Flo N' a'' (m' * kn)) := by ring
                _ = _ := by rw [heC]
            · have hnc : ¬ ((1 : ℤ) ≤ k + (d : ℤ) * (r : ℤ) ∧ k + (d : ℤ) * (r : ℤ) ≤ (t : ℤ)) := by
                intro hc; have : ((kn + d * r : ℕ) : ℤ) ≤ (t : ℤ) := by rw [← haddZ]; exact hc.2
                exact hle (by exact_mod_cast this)
              rw [if_neg hle, if_neg hnc, zero_mul]
        rw [hstep, mul_sum, ← sum_filter]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext k; simp only [mem_filter, mem_Icc]; omega
      calc (1 - (r : ℝ) / R) * (corr w (Ico (1 : ℤ) (1 + t)) ((d : ℤ) * (r : ℤ))).re
          ≤ (1 - (r : ℝ) / R) * ‖corr w (Ico (1 : ℤ) (1 + t)) ((d : ℤ) * (r : ℤ))‖ :=
            mul_le_mul_of_nonneg_left (Complex.re_le_norm _) h1
        _ ≤ 1 * ‖corr w (Ico (1 : ℤ) (1 + t)) ((d : ℤ) * (r : ℤ))‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = ‖∑ k ∈ Icc 1 (t - d * r), Flo N' a'' (m' * k + m' * (d * r)) * Flo N' a'' (m' * k)‖ := by
            rw [one_mul, hcorr_eq, norm_mul, norm_eC, one_mul]
    linarith
  -- Apply `typeI_corr_trunc_le` to each `1 ≤ r < R`
  have htrunc_sum : ∑ r ∈ Ico 1 R,
      ‖∑ k ∈ Icc 1 (t - d * r), Flo N' a'' (m' * k + m' * (d * r)) * Flo N' a'' (m' * k)‖ ≤
      (t : ℝ) * (2 * (R : ℝ) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card) +
      (t : ℝ) + (R : ℝ) * (2 : ℝ) ^ lam := by
    have hper : ∀ r ∈ Ico 1 R,
        ‖∑ k ∈ Icc 1 (t - d * r), Flo N' a'' (m' * k + m' * (d * r)) * Flo N' a'' (m' * k)‖ ≤
        (t : ℝ) * ‖((1 / (2 ^ lam : ℝ)) : ℂ) * ∑ Y ∈ range (2 ^ lam),
            Vl N' lam (Y + m' * (d * r)) * Vl N' lam Y‖ +
        (t : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) + (2 : ℝ) ^ lam := by
      intro r hr
      by_cases hdr : t ≤ d * r
      · rw [Nat.sub_eq_zero_of_le hdr]; simp; positivity
      push Not at hdr
      have hrlt : r < 2 ^ ρ := (mem_Ico.1 hr).2
      have hh : m' * (d * r) < 2 ^ (lam - ρ - 4) := by
        have h1 : m' * d ≤ 2 ^ j0' := by
          calc m' * d ≤ 2 ^ μ' * 2 ^ (j0' - μ') := Nat.mul_le_mul_right _ hm2
            _ = 2 ^ j0' := by rw [← pow_add, show μ' + (j0' - μ') = j0' by omega]
        have h2 : m' * (d * r) < 2 ^ j0' * 2 ^ ρ := by
          rw [← mul_assoc]
          exact lt_of_le_of_lt (Nat.mul_le_mul_right r h1) (Nat.mul_lt_mul_of_pos_left hrlt (by positivity))
        rw [← pow_add] at h2
        have hlam_eq : lam - ρ - 4 = j0' + ρ := by omega
        rw [hlam_eq]; exact h2
      have htN' : m' * (t - d * r) + m' * (d * r) ≤ N' := by
        rw [← mul_add, Nat.sub_add_cancel hdr.le]; exact htN
      refine (typeI_corr_trunc_le N' a'' lam ρ m' (m' * (d * r)) (t - d * r) hm_odd
        (by omega) ha'' (by omega) hh htN').trans ?_
      have hsub_le : ((t - d * r : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.sub_le t (d * r)
      gcongr
    have hEI := sum_EI_midband_le lam N' j0' ρ μ' m' Bs' hρ hμ' (by omega) hm1 hm2
      hBs_lo hBs_hi hBs_gap hBs_tr
    calc ∑ r ∈ Ico 1 R, _
        ≤ ∑ r ∈ Ico 1 R, ((t : ℝ) * ‖((1 / (2 ^ lam : ℝ)) : ℂ) * ∑ Y ∈ range (2 ^ lam),
            Vl N' lam (Y + m' * (d * r)) * Vl N' lam Y‖ + (t : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) + (2 : ℝ) ^ lam) :=
          sum_le_sum hper
      _ = (t : ℝ) * (∑ r ∈ Ico 1 R, ‖((1 / (2 ^ lam : ℝ)) : ℂ) * ∑ Y ∈ range (2 ^ lam),
            Vl N' lam (Y + m' * (d * r)) * Vl N' lam Y‖) +
          ((R - 1 : ℕ) : ℝ) * ((t : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) + ((R - 1 : ℕ) : ℝ) * (2 : ℝ) ^ lam := by
          simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
      _ ≤ (t : ℝ) * (2 * (R : ℝ) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card) +
          (R : ℝ) * ((t : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) + (R : ℝ) * (2 : ℝ) ^ lam := by
          have hRle : ((R - 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.sub_le R 1
          have hEI' : ∑ r ∈ Ico 1 R, ‖((1 / (2 ^ lam : ℝ)) : ℂ) * ∑ Y ∈ range (2 ^ lam), Vl N' lam (Y + m' * (d * r)) * Vl N' lam Y‖ ≤ 2 * (R : ℝ) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card :=
            by simpa only [R, d, Nat.cast_pow, Nat.cast_ofNat] using hEI
          have h1 := mul_le_mul_of_nonneg_left hEI' (Nat.cast_nonneg t)
          have h2 := mul_le_mul_of_nonneg_right hRle (show 0 ≤ (t : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) by positivity)
          have h3 := mul_le_mul_of_nonneg_right hRle (show 0 ≤ (2 : ℝ) ^ lam by positivity)
          linarith
      _ = (t : ℝ) * (2 * (R : ℝ) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card) +
          (t : ℝ) + (R : ℝ) * (2 : ℝ) ^ lam := by
          have hRR : (R : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ)) = 1 := by
            simp only [R, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 ρ, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            simp
          have hRt : (R : ℝ) * ((t : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) = (t : ℝ) := by
            calc _ = (t : ℝ) * ((R : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ))) := by ring
              _ = (t : ℝ) := by rw [hRR, mul_one]
          rw [hRt]
  -- Combine `hvdc`, `hcorr_bd`, `htrunc_sum`
  have hdR_le : (d : ℝ) * (R : ℝ) ≤ (2 : ℝ) ^ lam := by
    have h1 : d * R ≤ 2 ^ lam := by
      simp only [d, R, lam]; rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h1
  have hpre : ((t + d * (R - 1) : ℕ) : ℝ) / R ≤ (t : ℝ) / R + d := by
    have h1 : t + d * (R - 1) ≤ t + d * R := Nat.add_le_add_left (Nat.mul_le_mul_left d (Nat.sub_le R 1)) t
    have h2 : ((t + d * (R - 1) : ℕ) : ℝ) ≤ (t : ℝ) + (d : ℝ) * (R : ℝ) := by exact_mod_cast h1
    rw [div_le_iff₀ (by positivity)]
    calc ((t + d * (R - 1) : ℕ) : ℝ) ≤ (t : ℝ) + (d : ℝ) * (R : ℝ) := h2
      _ = ((t : ℝ) / R + d) * R := by field_simp
  have hsq : ‖∑ k ∈ Icc 1 t, Flo N' a'' (m' * k) * eC (ϑ' * k)‖ ^ 2 ≤
      3 * (t : ℝ) ^ 2 / R + 9 * (t : ℝ) * (2 : ℝ) ^ lam + 2 * ((2 : ℝ) ^ lam) ^ 2 +
      4 * (t : ℝ) ^ 2 * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card := by
    have hinner : (fejerCorr w (Ico (1 : ℤ) (1 + t)) d R).re ≤
        3 * (t : ℝ) + 2 * (R : ℝ) * (2 : ℝ) ^ lam +
        4 * (t : ℝ) * (R : ℝ) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card := by linarith
    have hc_le1 : (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card ≤ 1 :=
      pow_le_one₀ (by rw [zpow_neg]; norm_num) (by rw [zpow_neg]; norm_num)
    have hRne : (R : ℝ) ≠ 0 := by positivity
    calc ‖∑ k ∈ Icc 1 t, Flo N' a'' (m' * k) * eC (ϑ' * k)‖ ^ 2
        ≤ ((t + d * (R - 1) : ℕ) : ℝ) / R * (fejerCorr w (Ico (1 : ℤ) (1 + t)) d R).re := hvdc
      _ ≤ ((t : ℝ) / R + d) * (3 * (t : ℝ) + 2 * (R : ℝ) * (2 : ℝ) ^ lam +
            4 * (t : ℝ) * (R : ℝ) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card) :=
          mul_le_mul hpre hinner (by linarith [ClassicalIneq.vdc_step_nonneg w 1 t d R hR1 hw0 |>.2]) (by positivity)
      _ = 3 * (t : ℝ) ^ 2 / R + 2 * (t : ℝ) * (2 : ℝ) ^ lam +
          4 * (t : ℝ) ^ 2 * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card +
          3 * (d : ℝ) * (t : ℝ) + 2 * ((d : ℝ) * (R : ℝ)) * (2 : ℝ) ^ lam +
          4 * (t : ℝ) * ((d : ℝ) * (R : ℝ)) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card := by
          field_simp; ring
      _ ≤ 3 * (t : ℝ) ^ 2 / R + 2 * (t : ℝ) * (2 : ℝ) ^ lam +
          4 * (t : ℝ) ^ 2 * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card +
          3 * (2 : ℝ) ^ lam * (t : ℝ) + 2 * ((2 : ℝ) ^ lam) * (2 : ℝ) ^ lam +
          4 * (t : ℝ) * (2 : ℝ) ^ lam * 1 := by
          have hd_le : (d : ℝ) ≤ (2 : ℝ) ^ lam := by
            have : (d : ℝ) * 1 ≤ (d : ℝ) * (R : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hR1) (by positivity)
            linarith
          have h1 : 3 * (d : ℝ) * (t : ℝ) ≤ 3 * (2 : ℝ) ^ lam * (t : ℝ) := by gcongr
          have h2 : 2 * ((d : ℝ) * (R : ℝ)) * (2 : ℝ) ^ lam ≤ 2 * (2 : ℝ) ^ lam * (2 : ℝ) ^ lam := by gcongr
          have h3 : 4 * (t : ℝ) * ((d : ℝ) * (R : ℝ)) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card ≤
              4 * (t : ℝ) * (2 : ℝ) ^ lam * 1 := by
            have hnn : (0 : ℝ) ≤ (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card :=
              pow_nonneg (by rw [zpow_neg]; norm_num) _
            have h3a : 4 * (t : ℝ) * ((d : ℝ) * (R : ℝ)) ≤ 4 * (t : ℝ) * (2 : ℝ) ^ lam := by gcongr
            calc 4 * (t : ℝ) * ((d : ℝ) * (R : ℝ)) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card
                ≤ 4 * (t : ℝ) * ((d : ℝ) * (R : ℝ)) * 1 := mul_le_mul_of_nonneg_left hc_le1 (by positivity)
              _ ≤ 4 * (t : ℝ) * (2 : ℝ) ^ lam * 1 := mul_le_mul_of_nonneg_right h3a zero_le_one
          exact add_le_add (add_le_add (add_le_add le_rfl h1) h2) h3
      _ = _ := by ring
  -- Take square roots: `a² ≤ A² + B² + C² + D² ≤ (A + B + C + D)²`
  set A1 := 2 * (t : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2)
  set A2 := 3 * Real.sqrt ((t : ℝ) * (2 : ℝ) ^ lam)
  set A3 := 2 * (2 : ℝ) ^ lam
  set A4 := 2 * (t : ℝ) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (Bs'.card / 2)
  have hA1sq : 3 * (t : ℝ) ^ 2 / R ≤ A1 ^ 2 := by
    have hpow : ((2 : ℝ) ^ (-(ρ : ℝ) / 2)) ^ 2 = 1 / (R : ℝ) := by
      simp only [R, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show (-(ρ : ℝ) / 2) * (2 : ℕ) = -(ρ : ℝ) by push_cast; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    calc 3 * (t : ℝ) ^ 2 / R ≤ 4 * (t : ℝ) ^ 2 / R := by gcongr; norm_num
      _ = 4 * (t : ℝ) ^ 2 * (1 / R) := by ring
      _ = A1 ^ 2 := by simp only [A1, mul_pow, hpow]; ring
  have hA2sq : 9 * (t : ℝ) * (2 : ℝ) ^ lam = A2 ^ 2 := by
    simp only [A2, mul_pow]
    rw [Real.sq_sqrt (by positivity)]; ring
  have hA3sq : 2 * ((2 : ℝ) ^ lam) ^ 2 ≤ A3 ^ 2 := by
    simp only [A3, mul_pow]; nlinarith [sq_nonneg ((2 : ℝ) ^ lam)]
  have hA4sq : 4 * (t : ℝ) ^ 2 * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card ≤ A4 ^ 2 := by
    have hpow : (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card ≤ ((1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (Bs'.card / 2)) ^ 2 := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by rw [zpow_neg]; norm_num) (by rw [zpow_neg]; norm_num) (by omega)
    simp only [A4, mul_pow]
    calc 4 * (t : ℝ) ^ 2 * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card
        = 2 ^ 2 * (t : ℝ) ^ 2 * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card := by norm_num
      _ ≤ 2 ^ 2 * (t : ℝ) ^ 2 * ((1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (Bs'.card / 2)) ^ 2 := by gcongr
  have hnn1 : 0 ≤ A1 := by positivity
  have hnn2 : 0 ≤ A2 := by positivity
  have hnn3 : 0 ≤ A3 := by positivity
  have hnn4 : 0 ≤ A4 := by
    have : 0 ≤ (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (Bs'.card / 2) := pow_nonneg (by rw [zpow_neg]; norm_num) _
    positivity
  have htot_sq : ‖∑ k ∈ Icc 1 t, Flo N' a'' (m' * k) * eC (ϑ' * k)‖ ^ 2 ≤ (A1 + A2 + A3 + A4) ^ 2 := by
    have hsum4 : 3 * (t : ℝ) ^ 2 / R + 9 * (t : ℝ) * (2 : ℝ) ^ lam + 2 * ((2 : ℝ) ^ lam) ^ 2 +
        4 * (t : ℝ) ^ 2 * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ Bs'.card ≤ A1 ^ 2 + A2 ^ 2 + A3 ^ 2 + A4 ^ 2 :=
      add_le_add (add_le_add (add_le_add hA1sq hA2sq.le) hA3sq) hA4sq
    have hcross : A1 ^ 2 + A2 ^ 2 + A3 ^ 2 + A4 ^ 2 ≤ (A1 + A2 + A3 + A4) ^ 2 := by nlinarith only [hnn1, hnn2, hnn3, hnn4]
    exact (hsq.trans hsum4).trans hcross
  nlinarith [norm_nonneg (∑ k ∈ Icc 1 t, Flo N' a'' (m' * k) * eC (ϑ' * k))]

/-- **Lemma `pvmb-lem:typeI` (unit weight)** for arbitrary `m ≥ 1` with `m ≤ 2^{j0}` and
`j0 + 2ρ + 4 ≤ a'`: uses dilation `m = 2^v m'` and `typeI_odd_bound`. -/
theorem typeI_bound_unit (n a' j0 ρ m t : ℕ) (Bs : Finset ℕ) (ϑ : ℝ)
    (hρ : 12 ≤ ρ) (hm1 : 1 ≤ m) (hm_j0 : m ≤ 2 ^ j0) (ha' : j0 + 2 * ρ + 4 ≤ a')
    (htn : m * t ≤ n)
    (hBs_lo : ∀ lo ∈ Bs, j0 ≤ lo) (hBs_hi : ∀ lo ∈ Bs, lo + 12 ≤ j0 + ρ)
    (hBs_gap : ∀ lo ∈ Bs, ∀ lo' ∈ Bs, lo < lo' → lo + 12 ≤ lo')
    (hBs_tr : ∀ lo ∈ Bs, bit n (lo + 7) ≠ bit n (lo + 8)) :
    let lam0 := j0 + 2 * ρ + 4
    ‖∑ k ∈ Icc 1 t, Flo n a' (m * k) * eC (ϑ * (m * k : ℕ))‖ ≤
      2 * (t : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) +
      3 * Real.sqrt ((t : ℝ) * (2 : ℝ) ^ lam0) +
      2 * (2 : ℝ) ^ lam0 +
      2 * (t : ℝ) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (Bs.card / 2) := by
  intro lam0
  set v := m.factorization 2
  set m' := m / 2 ^ v
  have hm_eq : m = 2 ^ v * m' := (Nat.mul_div_cancel' (Nat.ordProj_dvd m 2)).symm
  have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.ordProj_le 2 (by omega)) (by positivity)
  have hm'_odd : Odd m' := by
    rw [Nat.odd_iff]
    by_contra h
    have h2 : 2 ∣ m' := by omega
    obtain ⟨q, hq⟩ := h2
    have hdvd : 2 ^ (v + 1) ∣ m := ⟨q, by rw [hm_eq, hq, pow_succ]; ring⟩
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : m ≠ 0)).1 hdvd
    omega
  have hv_le_j0 : v ≤ j0 := by
    have h1 : 2 ^ v ≤ 2 ^ j0 := (Nat.ordProj_le 2 (by omega)).trans hm_j0
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  -- Choose `μ' = Nat.clog 2 m'` so `2^{μ'-1} < m' ≤ 2^{μ'}` and `μ' ≤ j0 - v`
  set μ' := Nat.clog 2 m'
  have hm'_le_pow : m' ≤ 2 ^ μ' := Nat.le_pow_clog (by norm_num) m'
  have hm'_gt_half : 2 ^ μ' < 2 * m' := by
    by_cases h1 : m' = 1
    · simp only [μ', h1]; norm_num
    · have hμ1 : 1 ≤ μ' := by
        have := Nat.clog_pos (by norm_num : 1 < 2) (by omega : 1 < m'); omega
      have hlt : 2 ^ (μ' - 1) < m' := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < m')
      have hpow : 2 ^ μ' = 2 * 2 ^ (μ' - 1) := by rw [← pow_succ', show μ' - 1 + 1 = μ' by omega]
      omega
  have hμ'_le : μ' ≤ j0 - v := by
    refine Nat.clog_le_of_le_pow ?_
    have h1 : 2 ^ v * m' ≤ 2 ^ v * 2 ^ (j0 - v) := by
      rw [← hm_eq, ← pow_add, show v + (j0 - v) = j0 by omega]; exact hm_j0
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  -- Dilate `Flo n a' (m * k) = (-1)^s(n % 2^v) * Flo (n / 2^v) (a' - v) (m' * k)`
  have hdil : ∑ k ∈ Icc 1 t, Flo n a' (m * k) * eC (ϑ * (m * k : ℕ)) =
      (-1 : ℂ) ^ s (n % 2 ^ v) *
        ∑ k ∈ Icc 1 t, Flo (n / 2 ^ v) (a' - v) (m' * k) * eC ((ϑ * (m : ℝ)) * k) := by
    rw [mul_sum]
    apply sum_congr rfl; intro k hk
    have hmk_le : 2 ^ v * (m' * k) ≤ n := by
      rw [← mul_assoc, ← hm_eq]; exact (Nat.mul_le_mul_left m (mem_Icc.1 hk).2).trans htn
    rw [show m * k = 2 ^ v * (m' * k) by rw [hm_eq]; ring,
        Flo_dilate n a' v (m' * k) (by omega) hmk_le]
    have harg : ϑ * ((2 ^ v * (m' * k) : ℕ) : ℝ) = (ϑ * (m : ℝ)) * (k : ℝ) := by
      rw [show 2 ^ v * (m' * k) = m * k by rw [hm_eq]; ring]; push_cast; ring
    rw [harg]; ring
  rw [hdil, norm_mul, norm_neg_one_pow, one_mul]
  -- Shift `Bs` down by `v`
  set Bs' := Bs.image (fun lo => lo - v)
  have hBs'_card : Bs'.card = Bs.card := by
    apply card_image_of_injOn; intro a ha b hb hab
    have := hBs_lo a ha; have := hBs_lo b hb; have := hv_le_j0; dsimp only at hab; omega
  have hodd := typeI_odd_bound (n / 2 ^ v) (a' - v) (j0 - v) ρ μ' m' t Bs' (ϑ * (m : ℝ))
    hρ hμ'_le (by omega) hm'_gt_half hm'_le_pow hm'_odd
    ((Nat.le_div_iff_mul_le (by positivity)).2 (by rw [mul_comm, ← mul_assoc, ← hm_eq]; exact htn))
    (fun lo' hlo' => by obtain ⟨lo, hlo, rfl⟩ := mem_image.1 hlo'; have := hBs_lo lo hlo; omega)
    (fun lo' hlo' => by obtain ⟨lo, hlo, rfl⟩ := mem_image.1 hlo'; have := hBs_lo lo hlo; have := hBs_hi lo hlo; omega)
    (fun lo1 hlo1 lo2 hlo2 hlt => by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hlo1; obtain ⟨b, hb, rfl⟩ := mem_image.1 hlo2
      have := hBs_lo a ha; have := hBs_lo b hb; have := hBs_gap a ha b hb (by omega); omega)
    (fun lo' hlo' => by
      obtain ⟨lo, hlo, rfl⟩ := mem_image.1 hlo'
      have hlo_v : v ≤ lo := le_trans hv_le_j0 (hBs_lo lo hlo)
      rw [show lo - v + 7 = lo + 7 - v by omega, show lo - v + 8 = lo + 8 - v by omega,
          bit_div_two_pow n v (lo + 7) (by omega), bit_div_two_pow n v (lo + 8) (by omega)]
      exact hBs_tr lo hlo)
  refine hodd.trans ?_
  rw [hBs'_card]
  have hpow_le : (2 : ℝ) ^ (j0 - v + 2 * ρ + 4) ≤ (2 : ℝ) ^ lam0 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  gcongr

/-- **Lemma `pvmb-lem:typeI` (`log k` weight)** via Abel partial summation
(`D8RowResidual10.partial_summation_log`) applied to `typeI_bound_unit`. -/
theorem typeI_bound_log (n a' j0 ρ m t : ℕ) (Bs : Finset ℕ) (ϑ : ℝ)
    (hρ : 12 ≤ ρ) (hm1 : 1 ≤ m) (hm_j0 : m ≤ 2 ^ j0) (ha' : j0 + 2 * ρ + 4 ≤ a')
    (htn : m * t ≤ n)
    (hBs_lo : ∀ lo ∈ Bs, j0 ≤ lo) (hBs_hi : ∀ lo ∈ Bs, lo + 12 ≤ j0 + ρ)
    (hBs_gap : ∀ lo ∈ Bs, ∀ lo' ∈ Bs, lo < lo' → lo + 12 ≤ lo')
    (hBs_tr : ∀ lo ∈ Bs, bit n (lo + 7) ≠ bit n (lo + 8)) :
    let lam0 := j0 + 2 * ρ + 4
    ‖∑ k ∈ Icc 1 t, ((Real.log (k : ℝ) : ℝ) : ℂ) * (Flo n a' (m * k) * eC (ϑ * (m * k : ℕ)))‖ ≤
      2 * Real.log ((max t 1 : ℕ) : ℝ) *
        (2 * (t : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) +
         3 * Real.sqrt ((t : ℝ) * (2 : ℝ) ^ lam0) +
         2 * (2 : ℝ) ^ lam0 +
         2 * (t : ℝ) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (Bs.card / 2)) := by
  intro lam0
  set M : ℝ := 2 * (t : ℝ) * (2 : ℝ) ^ (-(ρ : ℝ) / 2) +
      3 * Real.sqrt ((t : ℝ) * (2 : ℝ) ^ lam0) +
      2 * (2 : ℝ) ^ lam0 +
      2 * (t : ℝ) * (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (Bs.card / 2)
  have hM_nn : 0 ≤ M := by
    have : 0 ≤ (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (Bs.card / 2) := pow_nonneg (by rw [zpow_neg]; norm_num) _
    positivity
  refine D8RowResidual10.partial_summation_log t (fun k => Flo n a' (m * k) * eC (ϑ * (m * k : ℕ))) hM_nn ?_
  intro u hu
  have hut : u ≤ t := (mem_Icc.1 hu).2
  have hun : m * u ≤ n := (Nat.mul_le_mul_left m hut).trans htn
  refine (typeI_bound_unit n a' j0 ρ m u Bs ϑ hρ hm1 hm_j0 ha' hun hBs_lo hBs_hi hBs_gap hBs_tr).trans ?_
  have huR : (u : ℝ) ≤ (t : ℝ) := by exact_mod_cast hut
  have hc_nn : 0 ≤ (1 - (2 : ℝ) ^ (-23 : ℤ)) ^ (Bs.card / 2) := pow_nonneg (by rw [zpow_neg]; norm_num) _
  simp only [M, lam0]; gcongr

end DigitSums.D8RowMidband7

#print axioms DigitSums.D8RowMidband7.Flo_dilate
#print axioms DigitSums.D8RowMidband7.Vl_avg_bound_one
#print axioms DigitSums.D8RowMidband7.Vl_avg_bound_two
#print axioms DigitSums.D8RowMidband7.greedy_sep12
#print axioms DigitSums.D8RowMidband7.sum_prod_blocks12_one
#print axioms DigitSums.D8RowMidband7.sum_prod_blocks12_two
#print axioms DigitSums.D8RowMidband7.typeI_bound_unit
#print axioms DigitSums.D8RowMidband7.typeI_bound_log
