import Mathlib

/-!
# Paper IV, Lemma `lem:forcing`: forcing blocks

Paper: `papers/paper-IV-progressions/long_progressions.tex`, Section `sec:carrylemma`,
Lemma `lem:forcing`.

Setting (Section `sec:setting`): `c_1, …, c_m ∈ ℤ^t ∖ {0}` with entries of absolute value at most
`C₀`, an integer `W ≥ 1` (in the paper the product of the primes up to `w`), `A_t = t C₀ W`. On a
block of `r` levels inside a run of levels on which the digits of `β_j` are constant, the
(relabeled, if the digits of `β_j` are `1`) carry leaving the block is `⌊(W c_j · U + κ)/2^r⌋` for
the content `U` and the (relabeled) entering carry `κ ∈ [-A_t - 2, A_t + 1]` (`blockCarry`); this
formula, the level-by-level recursion it comes from and the range of the carries are the paper's
text before the lemma and are not formalized: the formula is the definition here.

`exists_v0`: for `t ≥ 1` and `m ≤ m'` there is `v₀ ∈ {0, …, m'}^t` with `c_j · v₀ ≠ 0` for all `j`.
`lemma_forcing`: with `2^r ≥ 4 W (C₀ + 2)² t m'`, `U₀ = (C₀ + 2) v₀` and `U₁ = U₀ + e_e`:
(i) two consecutive blocks with content `U₀` leave the carry `c*_j` (`0` if `c_j · v₀ > 0`,
`-1` if `c_j · v₀ < 0`) whatever the entering carry in `[-A_t - 2, A_t + 1]`; (ii) a block with
content `U₀` or `U₁` entered with `c*_j` leaves `c*_j`.
The proofs are the paper's.
-/

namespace DigitSums

open Finset

/-- The dot product `c · v` of an integer vector with a natural one. -/
def dotZ {t : ℕ} (c : Fin t → ℤ) (v : Fin t → ℕ) : ℤ := ∑ e, c e * (v e : ℤ)

/-- The carry leaving a block of `r` levels: `⌊(W c · U + κ)/2^r⌋`. -/
def blockCarry {t : ℕ} (W r : ℕ) (c : Fin t → ℤ) (U : Fin t → ℕ) (κ : ℤ) : ℤ :=
  ((W : ℤ) * dotZ c U + κ) / 2 ^ r

/-- `|c · v| ≤ C₀ t m'` for `|c_e| ≤ C₀` and `v ∈ {0, …, m'}^t`. -/
theorem abs_dotZ_le {t C₀ m' : ℕ} {c : Fin t → ℤ} {v : Fin t → ℕ}
    (hc : ∀ e, |c e| ≤ C₀) (hv : ∀ e, v e ≤ m') : |dotZ c v| ≤ (C₀ * t * m' : ℕ) := by
  unfold dotZ
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ e, |c e * (v e : ℤ)| ≤ ∑ _e : Fin t, ((C₀ : ℤ) * m') := by
        apply sum_le_sum; intro e _
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul (hc e) (by exact_mod_cast hv e) (by positivity) (by positivity)
    _ = (C₀ * t * m' : ℕ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- For a nonzero `c`, at most `(m' + 1)^{t-1}` points of `{0, …, m'}^t` lie on `c^⊥`. -/
theorem card_hyperplane_le {t m' : ℕ} {c : Fin t → ℤ} (hc : c ≠ 0) :
    ((Fintype.piFinset (fun _ : Fin t => range (m' + 1))).filter (fun v => dotZ c v = 0)).card ≤
      (m' + 1) ^ (t - 1) := by
  classical
  obtain ⟨e, he⟩ : ∃ e, c e ≠ 0 := by
    by_contra h; push Not at h; exact hc (funext h)
  set G' := Fintype.piFinset (fun e' : Fin t => if e' = e then ({0} : Finset ℕ) else range (m' + 1))
  have hG' : G'.card = (m' + 1) ^ (t - 1) := by
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card, card_singleton, card_range]
    rw [prod_ite, prod_const_one, one_mul, prod_const]
    congr 1
    rw [show (univ.filter fun i : Fin t => ¬ i = e) = univ.erase e by ext; simp,
      card_erase_of_mem (mem_univ e), card_univ, Fintype.card_fin]
  rw [← hG']
  apply card_le_card_of_injOn (fun v => Function.update v e 0)
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq] at hv
    have hv1 := Fintype.mem_piFinset.1 hv.1
    simp only [G', Finset.mem_coe, Fintype.mem_piFinset]
    intro e'
    by_cases h : e' = e
    · subst h; simp
    · rw [Function.update_of_ne h, ite_eq_right h]; exact hv1 e'
  · intro v hv w hw hvw
    simp only [coe_filter, Set.mem_ofPred_eq] at hv hw
    have hoff : ∀ e', e' ≠ e → v e' = w e' := by
      intro e' h
      have := congrFun hvw e'
      simpa [Function.update_of_ne h] using this
    -- the coordinate `e` is determined by the others
    have hsplit : ∀ x : Fin t → ℕ, dotZ c x =
        c e * x e + ∑ e' ∈ univ.erase e, c e' * (x e' : ℤ) := by
      intro x; unfold dotZ; rw [← add_sum_erase _ _ (mem_univ e)]
    have hrest : ∑ e' ∈ univ.erase e, c e' * (v e' : ℤ) = ∑ e' ∈ univ.erase e, c e' * (w e' : ℤ) :=
      sum_congr rfl (fun e' he' => by rw [hoff e' (ne_of_mem_erase he')])
    have h1 := hsplit v
    have h2 := hsplit w
    rw [hv.2] at h1; rw [hw.2] at h2
    have hve : c e * (v e : ℤ) = c e * (w e : ℤ) := by linarith
    have : (v e : ℤ) = w e := mul_left_cancel₀ he hve
    funext e'
    by_cases h : e' = e
    · subst h; exact_mod_cast this
    · exact hoff e' h

/-- **The vector `v₀`**: for `m ≤ m'` there is `v₀ ∈ {0, …, m'}^t` with `c_j · v₀ ≠ 0` for every
`j`. -/
theorem exists_v0 {t m m' : ℕ} (ht : 1 ≤ t) (hm : m ≤ m') (c : Fin m → Fin t → ℤ)
    (hc : ∀ j, c j ≠ 0) : ∃ v₀ : Fin t → ℕ, (∀ e, v₀ e ≤ m') ∧ ∀ j, dotZ (c j) v₀ ≠ 0 := by
  classical
  set G := Fintype.piFinset (fun _ : Fin t => range (m' + 1))
  have hG : G.card = (m' + 1) ^ t := by
    rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin]
  set H := univ.biUnion (fun j : Fin m => G.filter (fun v => dotZ (c j) v = 0))
  have hH : H.card ≤ m * (m' + 1) ^ (t - 1) := by
    calc H.card ≤ ∑ j : Fin m, (G.filter (fun v => dotZ (c j) v = 0)).card := card_biUnion_le
      _ ≤ ∑ _j : Fin m, (m' + 1) ^ (t - 1) := sum_le_sum (fun j _ => card_hyperplane_le (hc j))
      _ = m * (m' + 1) ^ (t - 1) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hlt : H.card < G.card := by
    rw [hG]
    have : (m' + 1) ^ t = (m' + 1) * (m' + 1) ^ (t - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]
    calc H.card ≤ m * (m' + 1) ^ (t - 1) := hH
      _ < (m' + 1) * (m' + 1) ^ (t - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  obtain ⟨v, hvG, hvH⟩ := exists_of_ssubset (ssubset_of_subset_of_ne
    (show H ⊆ G from biUnion_subset.2 (fun j _ => filter_subset _ _)) (by
      intro h; rw [h] at hlt; exact lt_irrefl _ hlt))
  refine ⟨v, ?_, ?_⟩
  · intro e
    have := (Fintype.mem_piFinset.1 hvG) e
    simp only [mem_range] at this; omega
  · intro j hj
    exact hvH (mem_biUnion.2 ⟨j, mem_univ j, mem_filter.2 ⟨hvG, hj⟩⟩)

/-- The forced carry `c*_j`: `0` if `c_j · v₀ > 0`, `-1` if `c_j · v₀ < 0`. -/
def cstar {t : ℕ} (c : Fin t → ℤ) (v₀ : Fin t → ℕ) : ℤ := if 0 < dotZ c v₀ then 0 else -1

/-- **Lemma `lem:forcing`** (Paper IV). Let `c ∈ ℤ^t`, `|c_e| ≤ C₀`, `W ≥ 1`, `A_t = t C₀ W`,
`v₀ ∈ {0, …, m'}^t` with `c · v₀ ≠ 0`, `2^r ≥ 4 W (C₀ + 2)² t m'`, `U₀ = (C₀ + 2) v₀`,
`U₁ = U₀ + e_e`.
(i) Two consecutive blocks with content `U₀` leave the carry `c*` whatever the carry
`κ ∈ [-A_t - 2, A_t + 1]` entering the first; (ii) a block with content `U₀` or `U₁` entered with
`c*` leaves `c*`. -/
theorem lemma_forcing {t C₀ W m' r : ℕ} (hW : 1 ≤ W) (c : Fin t → ℤ) (hc : ∀ e, |c e| ≤ C₀)
    (v₀ : Fin t → ℕ) (hv : ∀ e, v₀ e ≤ m') (hcv : dotZ c v₀ ≠ 0)
    (hr : 4 * W * (C₀ + 2) ^ 2 * t * m' ≤ 2 ^ r) :
    (∀ κ : ℤ, -((t * C₀ * W : ℕ) : ℤ) - 2 ≤ κ → κ ≤ (t * C₀ * W : ℕ) + 1 →
      blockCarry W r c (fun e => (C₀ + 2) * v₀ e)
        (blockCarry W r c (fun e => (C₀ + 2) * v₀ e) κ) = cstar c v₀) ∧
    blockCarry W r c (fun e => (C₀ + 2) * v₀ e) (cstar c v₀) = cstar c v₀ ∧
    (∀ e₀ : Fin t, blockCarry W r c (Function.update (fun e => (C₀ + 2) * v₀ e) e₀
      ((C₀ + 2) * v₀ e₀ + 1)) (cstar c v₀) = cstar c v₀) := by
  set d := dotZ c v₀
  set R : ℤ := 2 ^ r
  have hR : (R : ℤ) = ((2 ^ r : ℕ) : ℤ) := by simp [R]
  set At : ℤ := ((t * C₀ * W : ℕ) : ℤ)
  have hWZ : (1 : ℤ) ≤ W := by exact_mod_cast hW
  -- `A = W c · U₀ = W (C₀ + 2) d`
  have hdotU0 : dotZ c (fun e => (C₀ + 2) * v₀ e) = ((C₀ + 2 : ℕ) : ℤ) * d := by
    simp only [dotZ, d, mul_sum]; apply sum_congr rfl; intro e _; push_cast; ring
  have hd1 : 1 ≤ |d| := Int.one_le_abs hcv
  have hdle : |d| ≤ ((C₀ * t * m' : ℕ) : ℤ) := abs_dotZ_le hc hv
  set A : ℤ := (W : ℤ) * (((C₀ + 2 : ℕ) : ℤ) * d)
  have hAeq : (W : ℤ) * dotZ c (fun e => (C₀ + 2) * v₀ e) = A := by rw [hdotU0]
  have hAabs : |A| = (W : ℤ) * ((C₀ + 2 : ℕ) : ℤ) * |d| := by
    simp only [A, abs_mul, Nat.abs_cast]; ring
  -- the size bounds
  have hdle' : |d| ≤ (C₀ : ℤ) * t * m' := by exact_mod_cast hdle
  have htm : (1 : ℤ) ≤ (t : ℤ) * m' := by
    have h1 : (1 : ℤ) ≤ (C₀ : ℤ) * t * m' := hd1.trans hdle'
    by_contra h
    push Not at h
    have ht0 : (0 : ℤ) ≤ (t : ℤ) * m' := by positivity
    have : (t : ℤ) * m' = 0 := by omega
    have : (C₀ : ℤ) * t * m' = 0 := by rw [mul_assoc, this, mul_zero]
    omega
  have hm1 : (1 : ℤ) ≤ m' := by
    by_contra h; push Not at h
    have : (m' : ℤ) = 0 := by omega
    rw [this, mul_zero] at htm; omega
  set P : ℤ := (W : ℤ) * ((C₀ + 2 : ℕ) : ℤ) with hPdef
  have hP2 : 2 ≤ P := by
    simp only [P]; push_cast
    have : (0 : ℤ) ≤ C₀ := by positivity
    nlinarith
  have hAt0 : 0 ≤ At := by positivity
  have hAtle : At ≤ P * ((t : ℤ) * m') := by
    simp only [At, P]; push_cast
    have hC : (0 : ℤ) ≤ C₀ := by positivity
    have ht : (0 : ℤ) ≤ t := by positivity
    have h1 : (t : ℤ) * C₀ * W ≤ (t : ℤ) * (C₀ + 2) * W := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) ht
    have h2 : (t : ℤ) * (C₀ + 2) * W ≤ (t : ℤ) * (C₀ + 2) * W * m' :=
      le_mul_of_one_le_right (by positivity) hm1
    nlinarith
  have hbig : |A| + At + 2 < R := by
    have h2r : ((4 * W * (C₀ + 2) ^ 2 * t * m' : ℕ) : ℤ) ≤ R := by
      rw [hR]; exact_mod_cast hr
    have e2r : ((4 * W * (C₀ + 2) ^ 2 * t * m' : ℕ) : ℤ) =
        4 * ((C₀ + 2 : ℕ) : ℤ) * (P * ((t : ℤ) * m')) := by
      simp only [P]; push_cast; ring
    rw [e2r] at h2r
    have hA1 : |A| ≤ P * ((C₀ : ℤ) * ((t : ℤ) * m')) := by
      rw [hAabs]
      have : (C₀ : ℤ) * t * m' = (C₀ : ℤ) * ((t : ℤ) * m') := by ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left hdle' (by positivity)
    set X := P * ((t : ℤ) * m')
    have hX2 : 2 ≤ X := by
      simp only [X]; nlinarith
    have eA : P * ((C₀ : ℤ) * ((t : ℤ) * m')) = (C₀ : ℤ) * X := by simp only [X]; ring
    rw [eA] at hA1
    have hC0 : (0 : ℤ) ≤ C₀ := by positivity
    have : (C₀ : ℤ) * X + X + X < 4 * ((C₀ + 2 : ℕ) : ℤ) * X := by
      push_cast; nlinarith
    linarith
  have hsmall : P ≤ |A| := by
    rw [hAabs]
    have : (0 : ℤ) ≤ P := by linarith
    simp only [P] at this ⊢
    nlinarith
  have hRpos : 0 < R := by positivity
  -- floor division facts
  have hdiv0 : ∀ x : ℤ, 0 ≤ x → x < R → x / R = 0 := fun x h1 h2 => Int.ediv_eq_zero_of_lt h1 h2
  have hdivm1 : ∀ x : ℤ, -R ≤ x → x < 0 → x / R = -1 := by
    intro x h1 h2
    have e := Int.add_mul_ediv_right x 1 hRpos.ne'
    have h0 : (x + 1 * R) / R = 0 := Int.ediv_eq_zero_of_lt (by linarith) (by linarith)
    linarith
  have hcs : cstar c v₀ = 0 ∨ cstar c v₀ = -1 := by unfold cstar; split_ifs <;> simp
  have hWpos : (0 : ℤ) < W := by omega
  have hsign : (0 < d → 0 < A) ∧ (d < 0 → A < 0) := by
    have hPpos : 0 < P := by linarith
    constructor
    · intro h; simp only [A]; rw [← mul_assoc]; exact mul_pos hPpos h
    · intro h; simp only [A]; rw [← mul_assoc]; exact mul_neg_of_pos_of_neg hPpos h
  -- (ii) for `U₀`, and the second block of (i)
  have hfix : ∀ κ : ℤ, (κ = 0 ∨ κ = -1) → blockCarry W r c (fun e => (C₀ + 2) * v₀ e) κ =
      cstar c v₀ := by
    intro κ hκ
    unfold blockCarry
    rw [hAeq, show (2 : ℤ) ^ r = R from rfl]
    unfold cstar
    by_cases hpos : 0 < d
    · rw [ite_eq_left hpos]
      have hA := hsign.1 hpos
      rw [abs_of_pos hA] at hsmall hbig
      apply hdiv0 <;> rcases hκ with rfl | rfl <;> linarith
    · rw [ite_eq_right hpos]
      have hneg : d < 0 := lt_of_le_of_ne (not_lt.1 hpos) hcv
      have hA := hsign.2 hneg
      rw [abs_of_neg hA] at hsmall hbig
      apply hdivm1 <;> rcases hκ with rfl | rfl <;> linarith
  refine ⟨?_, hfix _ hcs, ?_⟩
  · -- (i)
    intro κ h1 h2
    apply hfix
    unfold blockCarry
    rw [hAeq, show (2 : ℤ) ^ r = R from rfl]
    have hAb : -|A| ≤ A ∧ A ≤ |A| := ⟨neg_abs_le A, le_abs_self A⟩
    rcases lt_or_ge (A + κ) 0 with h | h
    · right; apply hdivm1 <;> linarith
    · left; apply hdiv0 <;> linarith
  · -- (ii) for `U₁`
    intro e₀
    unfold blockCarry
    have hdotU1 : dotZ c (Function.update (fun e => (C₀ + 2) * v₀ e) e₀ ((C₀ + 2) * v₀ e₀ + 1)) =
        dotZ c (fun e => (C₀ + 2) * v₀ e) + c e₀ := by
      unfold dotZ
      rw [← add_sum_erase _ _ (mem_univ e₀), ← add_sum_erase _ _ (mem_univ e₀)]
      simp only [Function.update_self]
      rw [sum_congr rfl (fun e he => by rw [Function.update_of_ne (ne_of_mem_erase he)])]
      push_cast; ring
    rw [hdotU1, mul_add, hAeq, show (2 : ℤ) ^ r = R from rfl]
    have hce : |(W : ℤ) * c e₀| ≤ (W : ℤ) * C₀ := by
      rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left (hc e₀) (by positivity)
    have hce' := abs_le.1 hce
    have hWC : (W : ℤ) * C₀ + 2 ≤ P := by
      simp only [P]; push_cast; nlinarith
    have hWCt : (W : ℤ) * C₀ ≤ At := by
      have : (W : ℤ) * C₀ ≤ P * ((t : ℤ) * m') := by nlinarith
      simp only [At]; push_cast
      have ht1 : (1 : ℤ) ≤ t := by
        by_contra h; push Not at h
        have : (t : ℤ) = 0 := by omega
        rw [this, zero_mul] at htm; omega
      nlinarith [(show (0 : ℤ) ≤ C₀ by positivity)]
    unfold cstar
    by_cases hpos : 0 < d
    · rw [ite_eq_left hpos]
      have hA := hsign.1 hpos
      rw [abs_of_pos hA] at hsmall hbig
      apply hdiv0 <;> linarith
    · rw [ite_eq_right hpos]
      have hneg : d < 0 := lt_of_le_of_ne (not_lt.1 hpos) hcv
      have hA := hsign.2 hneg
      rw [abs_of_neg hA] at hsmall hbig
      apply hdivm1 <;> linarith

end DigitSums

#print axioms DigitSums.lemma_forcing
#print axioms DigitSums.exists_v0
