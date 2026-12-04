import DigitSums.SquarefreeFourier

/-!
# Paper III, Lemma `lem:padic` (a) and (b): the borrows of a 2-adic subtraction

Paper: `papers/paper-III-every-n/prime_plus_integer_every_n.tex`, Lemma `lem:padic`.

A 2-adic integer `N` is given by its digits `N 0, N 1, …` (`ℕ → Bool`); `ℤ₂^*` is the set of `N`
with infinitely many digits `1` (`InZ2star`). The borrows of `N - u` are `c_0 = 0` and
`c_{j+1} = 1` if `N_j - u_j - c_j < 0` (`borrow`), and `β_N(u)` is the number of `j` with
`c_{j+1} = 1` (`betaN`, a `Set.ncard`; the set is finite for `N ∈ ℤ₂^*`, `betaN_finite`).

* `borrow_eq`: `c_j = 1` exactly when `N mod 2^j < u mod 2^j`.
* (a) `lemma_padic_a`: if `n < 2^Q` and `N ≡ n (mod 2^Q)`, then for `0 ≤ u ≤ n`, `β_N(u)` is the
  number of borrows in `n - u` and `s(u) + s(n - u) = s(n) + β_N(u)`; hence
  `e(α (s(u) - s(n - u))) = e(-α s(n)) f_{N,α}(u)` (`ee_D_eq`) and `|S_n(α)| = |S_N(n - 1, 0)|`
  for `n ≥ 1` (`lemma_padic_a_sum`). The paper assumes `n ≥ 1` throughout (a); the identities
  hold for `n = 0` too.
* (b) `lemma_padic_b`: if `N_J = 1` for some `J ≥ L(X)` (the paper takes the least such `J`) and
  `N'` has the digits of `N` at all positions `≤ J`, then `β_{N'}(u) = β_N(u)` for `u ≤ X`.

The proofs are the paper's; "the number of carries in `u + (n - u)`" is Kummer's theorem
(Mathlib's `multiplicity_choose` and `s_add`). Part (c) rests on Lemma A and is in
`PaperIIILemma13c.lean`.
-/

namespace DigitSums

open Finset

/-- `N mod 2^j`, for the 2-adic integer with digits `N 0, N 1, …`. -/
def lowPart (N : ℕ → Bool) (j : ℕ) : ℕ := ∑ i ∈ range j, (N i).toNat * 2 ^ i

/-- The borrows of `N - u`: `c_0 = 0`, `c_{j+1} = 1` iff `N_j - u_j - c_j < 0`. -/
def borrow (N : ℕ → Bool) (u : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => decide ((N j).toNat < u / 2 ^ j % 2 + (borrow N u j).toNat)

/-- `β_N(u)`: the number of `j` with `c_{j+1} = 1`. -/
noncomputable def betaN (N : ℕ → Bool) (u : ℕ) : ℕ := Set.ncard {j | borrow N u (j + 1) = true}

/-- `ℤ₂^*`: the 2-adic integers with infinitely many digits `1`. -/
def InZ2star (N : ℕ → Bool) : Prop := Set.Infinite {j | N j = true}

theorem lowPart_succ (N : ℕ → Bool) (j : ℕ) :
    lowPart N (j + 1) = lowPart N j + (N j).toNat * 2 ^ j := by
  simp only [lowPart, sum_range_succ]

theorem lowPart_lt (N : ℕ → Bool) : ∀ j, lowPart N j < 2 ^ j
  | 0 => by simp [lowPart]
  | j + 1 => by
    rw [lowPart_succ, pow_succ]
    have h1 := lowPart_lt N j
    have h2 : (N j).toNat ≤ 1 := Bool.toNat_le _
    nlinarith

theorem lowPart_mono (N : ℕ → Bool) {j k : ℕ} (h : j ≤ k) : lowPart N j ≤ lowPart N k :=
  sum_le_sum_of_subset (range_subset_range.2 h)

theorem lowPart_ge (N : ℕ → Bool) {J k : ℕ} (hNJ : N J = true) (hJk : J < k) :
    2 ^ J ≤ lowPart N k := by
  have := single_le_sum (f := fun i => (N i).toNat * 2 ^ i) (fun i _ => Nat.zero_le _)
    (mem_range.2 hJk)
  simpa [lowPart, hNJ] using this

theorem lowPart_testBit (n : ℕ) : ∀ j, lowPart (fun i => n.testBit i) j = n % 2 ^ j
  | 0 => by simp [lowPart, Nat.mod_one]
  | j + 1 => by
    rw [lowPart_succ, lowPart_testBit n j, Nat.mod_pow_succ, Nat.toNat_testBit]; ring

theorem lowPart_congr {N N' : ℕ → Bool} {j : ℕ} (h : ∀ i < j, N' i = N i) :
    lowPart N' j = lowPart N j :=
  sum_congr rfl (fun i hi => by rw [h i (mem_range.1 hi)])

/-- `c_j = 1` exactly when `N mod 2^j < u mod 2^j`. -/
theorem borrow_eq (N : ℕ → Bool) (u : ℕ) : ∀ j, borrow N u j = decide (lowPart N j < u % 2 ^ j)
  | 0 => by simp [borrow, lowPart, Nat.mod_one]
  | j + 1 => by
    rw [borrow, borrow_eq N u j, lowPart_succ, Nat.mod_pow_succ]
    have hA := lowPart_lt N j
    have hB := Nat.mod_lt u (show 0 < 2 ^ j by positivity)
    rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ j) with hy | hy <;> rw [hy] <;>
      generalize lowPart N j = A at * <;> generalize u % 2 ^ j = B at * <;>
      generalize (2 : ℕ) ^ j = X at * <;>
      cases N j <;> by_cases hAB : A < B <;> simp [hAB] <;> omega

/-- No borrow leaves a position `j ≥ J` when `N_J = 1` and `u < 2^J`. -/
theorem borrow_false_of_ge {N : ℕ → Bool} {u J j : ℕ} (hNJ : N J = true) (hu : u < 2 ^ J)
    (hj : J ≤ j) : borrow N u (j + 1) = false := by
  rw [borrow_eq]
  have h1 := lowPart_ge N hNJ (show J < j + 1 by omega)
  have h2 : u % 2 ^ (j + 1) ≤ u := Nat.mod_le _ _
  simp only [decide_eq_false_iff_not, not_lt]
  omega

/-- `β_N(u)` as a finite count, when no borrow leaves a position `≥ K`. -/
theorem betaN_eq_card {N : ℕ → Bool} {u K : ℕ} (hK : ∀ j, K ≤ j → borrow N u (j + 1) = false) :
    betaN N u = ((range K).filter (fun j => borrow N u (j + 1) = true)).card := by
  unfold betaN
  rw [← Set.ncard_coe_finset]
  congr 1
  ext j
  simp only [Set.mem_ofPred_eq, coe_filter, mem_range]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hc
    rw [hK j (by omega)] at h
    exact Bool.false_ne_true h
  · exact fun h => h.2

/-- For `N ∈ ℤ₂^*` the set of borrows is finite. -/
theorem betaN_finite {N : ℕ → Bool} (hN : InZ2star N) (u : ℕ) :
    Set.Finite {j | borrow N u (j + 1) = true} := by
  obtain ⟨J, hJ, hJu⟩ := hN.exists_gt u
  apply (finite_toSet (range J)).subset
  intro j hj
  simp only [Set.mem_ofPred_eq] at hJ hj
  simp only [coe_range, Set.mem_Iio]
  by_contra hc
  have hu : u < 2 ^ J := lt_of_lt_of_le hJu (Nat.lt_two_pow_self).le
  rw [borrow_false_of_ge hJ hu (by omega)] at hj
  exact Bool.false_ne_true hj

/-- `M ≤ a mod M + b mod M` (a carry at `M`) iff `(a + b) mod M < a mod M` (a borrow in
`(a + b) - a`). -/
theorem mod_carry_iff {M a b : ℕ} (hM : 0 < M) : M ≤ a % M + b % M ↔ (a + b) % M < a % M := by
  rw [Nat.add_mod]
  have ha := Nat.mod_lt a hM
  have hb := Nat.mod_lt b hM
  generalize a % M = x at *
  generalize b % M = y at *
  rcases lt_or_ge (x + y) M with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega

/-- The borrows of `n - u` for `u ≤ n < 2^Q`, for any `N ≡ n (mod 2^Q)`. -/
theorem betaN_eq_of_low {n Q u : ℕ} {N : ℕ → Bool} (hnQ : n < 2 ^ Q)
    (hN : ∀ j < Q, N j = n.testBit j) (hu : u ≤ n) :
    betaN N u = ((range Q).filter (fun j => n % 2 ^ (j + 1) < u % 2 ^ (j + 1))).card := by
  have hlow : ∀ j ≤ Q, lowPart N j = n % 2 ^ j := by
    intro j hj
    rw [← lowPart_testBit n j]
    exact lowPart_congr (fun i hi => hN i (by omega))
  have hK : ∀ j, Q ≤ j → borrow N u (j + 1) = false := by
    intro j hj
    rw [borrow_eq]
    have h1 : n ≤ lowPart N (j + 1) := by
      have := lowPart_mono N (show Q ≤ j + 1 by omega)
      rwa [hlow Q le_rfl, Nat.mod_eq_of_lt hnQ] at this
    have h2 : u % 2 ^ (j + 1) ≤ u := Nat.mod_le _ _
    simp only [decide_eq_false_iff_not, not_lt]
    omega
  rw [betaN_eq_card hK]
  congr 1
  apply filter_congr
  intro j hj
  rw [borrow_eq, hlow (j + 1) (by simp at hj; omega), decide_eq_true_iff]

/-- **Lemma `lem:padic` (a)**: for `n < 2^Q`, `N ≡ n (mod 2^Q)` and `0 ≤ u ≤ n`, `β_N(u)` is the
number of borrows in `n - u`, and `s(u) + s(n - u) = s(n) + β_N(u)`. -/
theorem lemma_padic_a {n Q u : ℕ} {N : ℕ → Bool} (hnQ : n < 2 ^ Q)
    (hN : ∀ j < Q, N j = n.testBit j) (hu : u ≤ n) :
    betaN N u = betaN (fun j => n.testBit j) u ∧ s u + s (n - u) = s n + betaN N u := by
  have h1 := betaN_eq_of_low hnQ hN hu
  have h2 := betaN_eq_of_low (N := fun j => n.testBit j) hnQ (fun j _ => rfl) hu
  refine ⟨h1.trans h2.symm, ?_⟩
  have hk := s_add u (n - u)
  rw [show u + (n - u) = n by omega, Nat.padicValNat_def] at hk
  have hlog : Nat.log 2 n < Q + 1 :=
    Nat.log_lt_of_lt_pow' (by omega) (lt_of_lt_of_le hnQ (Nat.pow_le_pow_right (by norm_num)
      (by omega)))
  rw [multiplicity_choose (p := 2) hu hlog] at hk
  rw [hk, h1]
  congr 1
  apply card_nbij' (fun i => i - 1) (fun j => j + 1)
  · intro i hi
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hi
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    refine ⟨by omega, ?_⟩
    rw [show i - 1 + 1 = i by omega]
    have := (mod_carry_iff (a := u) (b := n - u) (M := 2 ^ i) (by positivity)).1 hi.2
    rwa [show u + (n - u) = n by omega] at this
  · intro j hj
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    apply (mod_carry_iff (a := u) (b := n - u) (M := 2 ^ (j + 1)) (by positivity)).2
    rw [show u + (n - u) = n by omega]; exact hj.2
  · intro i hi
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hi
    show i - 1 + 1 = i
    omega
  · intro j _
    show j + 1 - 1 = j
    omega

/-- `f_{N,α}(u) = e(α (2 s(u) - β_N(u)))`. The paper defines it for `N ∈ ℤ₂^*`; for other `N`,
`β_N(u)` is a `Set.ncard` and is `0` when the set of borrows is infinite, so a use outside
`ℤ₂^*` must check finiteness (`betaN_finite`, or `betaN_eq_card`). -/
noncomputable def fNα (N : ℕ → Bool) (α : ℝ) (u : ℕ) : ℂ :=
  ee (α * (2 * (s u : ℝ) - betaN N u))

/-- `S_n(α) = Σ_{u ≤ n - 1} Λ(u) e(α (s(u) - s(n - u)))`. -/
noncomputable def Sn (n : ℕ) (α : ℝ) : ℂ :=
  ∑ u ∈ range n, (ArithmeticFunction.vonMangoldt u : ℂ) * ee (α * ((s u : ℝ) - s (n - u)))

/-- `S_N(x, ϑ) = Σ_{u ≤ x} Λ(u) f_{N,α}(u) e(ϑ u)`. -/
noncomputable def SN (N : ℕ → Bool) (α : ℝ) (x : ℕ) (ϑ : ℝ) : ℂ :=
  ∑ u ∈ range (x + 1), (ArithmeticFunction.vonMangoldt u : ℂ) * fNα N α u * ee (ϑ * u)

/-- `e(α (s(u) - s(n - u))) = e(-α s(n)) f_{N,α}(u)` for `u ≤ n`, in the setting of (a). -/
theorem ee_D_eq {n Q u : ℕ} {N : ℕ → Bool} (hnQ : n < 2 ^ Q)
    (hN : ∀ j < Q, N j = n.testBit j) (hu : u ≤ n) (α : ℝ) :
    ee (α * ((s u : ℝ) - s (n - u))) = ee (-(α * s n)) * fNα N α u := by
  have h := (lemma_padic_a hnQ hN hu).2
  have hR : (s (n - u) : ℝ) = s n + betaN N u - s u := by
    have : ((s u + s (n - u) : ℕ) : ℝ) = ((s n + betaN N u : ℕ) : ℝ) := by rw [h]
    push_cast at this; linarith
  rw [fNα, ← ee_add, hR]
  exact congrArg ee (by ring)

/-- **Lemma `lem:padic` (a), last sentence**: `|S_n(α)| = |S_N(n - 1, 0)|` for `1 ≤ n < 2^Q` and
`N ≡ n (mod 2^Q)`. -/
theorem lemma_padic_a_sum {n Q : ℕ} {N : ℕ → Bool} (hn : 1 ≤ n) (hnQ : n < 2 ^ Q)
    (hN : ∀ j < Q, N j = n.testBit j) (α : ℝ) : ‖Sn n α‖ = ‖SN N α (n - 1) 0‖ := by
  have hS : Sn n α = ee (-(α * s n)) * SN N α (n - 1) 0 := by
    rw [Sn, SN, show n - 1 + 1 = n by omega, mul_sum]
    apply sum_congr rfl; intro u hu
    rw [ee_D_eq hnQ hN (by simp at hu; omega) α, zero_mul, ee_zero, mul_one]; ring
  rw [hS, norm_mul, norm_ee, one_mul]

/-- **Lemma `lem:padic` (b)**: if `N_J = 1` with `J ≥ L(X)` and `N'` agrees with `N` at all
positions `≤ J`, then `β_{N'}(u) = β_N(u)` for every `u ≤ X`. -/
theorem lemma_padic_b {N N' : ℕ → Bool} {X J : ℕ} (hJ : X.size ≤ J) (hNJ : N J = true)
    (hagree : ∀ j ≤ J, N' j = N j) {u : ℕ} (hu : u ≤ X) : betaN N' u = betaN N u := by
  have huJ : u < 2 ^ J :=
    lt_of_le_of_lt hu (lt_of_lt_of_le (Nat.lt_size_self X) (Nat.pow_le_pow_right (by norm_num) hJ))
  have hN'J : N' J = true := by rw [hagree J le_rfl, hNJ]
  rw [betaN_eq_card (K := J) (fun j hj => borrow_false_of_ge hN'J huJ hj),
    betaN_eq_card (K := J) (fun j hj => borrow_false_of_ge hNJ huJ hj)]
  congr 1
  apply filter_congr
  intro j hj
  have hjJ : j < J := mem_range.1 hj
  rw [borrow_eq, borrow_eq, lowPart_congr (fun i hi => hagree i (by omega))]

end DigitSums

#print axioms DigitSums.lemma_padic_a
#print axioms DigitSums.lemma_padic_a_sum
#print axioms DigitSums.lemma_padic_b
#print axioms DigitSums.betaN_finite
