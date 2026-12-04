import Mathlib
import DigitSums.D9Complete

/-!
# D9 §4.18 (Part 1): Squarefree pairs — carry parity, counterexamples, and closed forms

Paper: `papers/D9-carries/carries_every_base.tex`, Section 4.18:
* `lem:bgr-sq-carry`: `lem_bgr_sq_carry` — for every `g ≥ 2`, `k ≥ 3`, non-special
  `M ∈ [g^k, g^(k+1))`, and both `π ∈ {0, 1}`, at least `(g-1)^2 / g^4 · g^k` integers
  `x ∈ [0, g^k)` have `c_M(x) ≡ π (mod 2)`.
* `prop:bgr-sq-cex`: `prop_bgr_sq_cex` (general) and `cex_27_54_sol`, `cex_27_54_Zsq` (kernel
  `decide` for `g = 27, n = 54`) — for `g ≡ 3 (mod 4)` not squarefree, `d ≡ 2 (mod 4)`, `K` odd,
  `n = d g^K` has `Sol_{S₂}(n) ≠ ∅` but `Z^{sq}_g(n) = 0`.
* `thm:bgr-sq-closed`: `thm_bgr_sq_closed_i` and `thm_bgr_sq_closed_ii` — complete closed-form
  classification of local admissibility and non-rule-solvability for `S₂` and `S̃₂(n)`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D9BgrSq

open Finset DigitSums.D9
open scoped BigOperators

/-! ## Carry indicator identity `cg_eq_sum_carryIn` -/

/-- Exact carry-count identity: for `g ≥ 2`, `c ≤ 1`, and `x + c ≤ M < g^(k+1)`,
`cg g x (M - c - x) c = ∑ j ∈ Icc 1 k, (if M % g^j < x % g^j + c then 1 else 0)`. -/
theorem cg_eq_sum_carryIn {g : ℕ} (hg : 2 ≤ g) :
    ∀ k M c x : ℕ, c ≤ 1 → x + c ≤ M → M < g ^ (k + 1) →
      cg g x (M - c - x) c = ∑ j ∈ Icc 1 k, if M % g ^ j < x % g ^ j + c then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro M c x hc hx hM
    simp only [pow_one] at hM
    have h1 := cg_step hg (x0 := x) (y0 := M - c - x) (c := c) (by omega) (by omega) hc 0 0
    simp only [mul_zero, add_zero] at h1
    rw [h1, show x + (M - c - x) + c = M by omega, Nat.div_eq_of_lt hM, zero_add,
      cg_zero_left]
    simp
  | succ k ih =>
    intro M c x hc hx hM
    have hgpos : 0 < g := by omega
    set x0 := x % g
    set a := x / g
    set m0 := M % g
    set M' := M / g
    have hx0 : x0 < g := Nat.mod_lt x hgpos
    have hm0 : m0 < g := Nat.mod_lt M hgpos
    have hx_eq : x = x0 + g * a := (Nat.mod_add_div x g).symm
    have hM_eq : M = m0 + g * M' := (Nat.mod_add_div M g).symm
    set e := if m0 < x0 + c then 1 else 0
    have he1 : e ≤ 1 := by dsimp [e]; split_ifs <;> omega
    have hae : a + e ≤ M' := by
      dsimp [e]; split_ifs with hlt
      · by_contra h; push Not at h
        have : g * M' + g ≤ g * a := by
          have := Nat.mul_le_mul_left g (show M' + 1 ≤ a by omega); rw [mul_add, mul_one] at this; exact this
        omega
      · by_contra h; push Not at h
        have : g * (M' + 1) ≤ g * a := Nat.mul_le_mul_left g (by omega)
        rw [mul_add, mul_one] at this; omega
    have hM'_lt : M' < g ^ (k + 1) := by
      rw [pow_succ'] at hM
      exact Nat.div_lt_of_lt_mul hM
    have hy0 : m0 + g * e - c - x0 < g := by dsimp [e]; split_ifs <;> omega
    have hy_eq : M - c - x = (m0 + g * e - c - x0) + g * (M' - e - a) := by
      have : g * M' = g * (M' - e - a) + g * e + g * a := by
        rw [← mul_add, ← mul_add]; congr 1; omega
      dsimp [e] at this ⊢; split_ifs <;> omega
    have hdiv_e : (x0 + (m0 + g * e - c - x0) + c) / g = e := by
      have h1 : x0 + (m0 + g * e - c - x0) + c = m0 + g * e := by
        dsimp [e]; split_ifs <;> omega
      rw [h1, Nat.add_mul_div_left _ _ hgpos, Nat.div_eq_of_lt hm0, zero_add]
    have hstep : cg g x (M - c - x) c = e + cg g a (M' - e - a) e := by
      conv_lhs => rw [hx_eq, hy_eq]
      rw [cg_step hg hx0 hy0 hc, hdiv_e]
    rw [hstep, ih M' e a he1 hae hM'_lt]
    -- Split `Icc 1 (k + 1)` into `1` and `Icc 2 (k + 1)`
    have hIcc : Icc 1 (k + 1) = insert 1 ((Icc 1 k).image (· + 1)) := by
      ext j; simp only [mem_Icc, mem_insert, mem_image]; constructor
      · rintro ⟨h1, h2⟩
        by_cases hj : j = 1
        · exact Or.inl hj
        · exact Or.inr ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨i, ⟨h1, h2⟩, rfl⟩) <;> omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_image (fun i _ j _ h => by omega)]
    congr 1
    · simp only [pow_one]; rfl
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hmodM : M % g ^ (j + 1) = m0 + g * (M' % g ^ j) := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      have hmodx : x % g ^ (j + 1) = x0 + g * (a % g ^ j) := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      rw [hmodM, hmodx]
      have hiff : M' % g ^ j < a % g ^ j + e ↔ m0 + g * (M' % g ^ j) < x0 + g * (a % g ^ j) + c := by
        dsimp [e]; split_ifs with hlt
        · constructor
          · intro h
            have : g * (M' % g ^ j) + g ≤ g * (a % g ^ j + 1) := by
              have := Nat.mul_le_mul_left g h; rw [mul_add, mul_one] at this; omega
            rw [mul_add, mul_one] at this; omega
          · intro h; by_contra hle; push Not at hle
            have : g * (a % g ^ j + 1) ≤ g * (M' % g ^ j) := Nat.mul_le_mul_left g hle
            rw [mul_add, mul_one] at this; omega
        · constructor
          · intro h
            have : g * (M' % g ^ j) + g ≤ g * (a % g ^ j) := by
              have := Nat.mul_le_mul_left g (show M' % g ^ j + 1 ≤ a % g ^ j by omega)
              rw [mul_add, mul_one] at this; exact this
            omega
          · intro h; by_contra hle; push Not at hle
            have : g * (a % g ^ j) ≤ g * (M' % g ^ j) := Nat.mul_le_mul_left g hle
            omega
      simp only [hiff]

/-! ## Part 1: Lemma `lem:bgr-sq-carry` -/

/-- Base-`g` digit of `n` at position `j`. -/
def dig (g n j : ℕ) : ℕ := (n / g ^ j) % g

private lemma dig_lt {g : ℕ} (hg : 2 ≤ g) (n j : ℕ) : dig g n j < g :=
  Nat.mod_lt _ (by omega)

private lemma mod_pow_succ_eq {g : ℕ} (n j : ℕ) :
    n % g ^ (j + 1) = n % g ^ j + g ^ j * dig g n j := by
  unfold dig
  rw [pow_succ, Nat.mod_mul_left_div_self]

/-- Carry into position `j` of `x + (M - x) = M`. -/
def cin (g M x j : ℕ) : ℕ := if M % g ^ j < x % g ^ j then 1 else 0

private lemma cin_zero (g M x : ℕ) : cin g M x 0 = 0 := by
  simp [cin]

private lemma cin_succ {g : ℕ} (hg : 2 ≤ g) (M x j : ℕ) :
    cin g M x (j + 1) =
      if dig g M j < dig g x j + cin g M x j then 1 else 0 := by
  unfold cin
  rw [mod_pow_succ_eq M j, mod_pow_succ_eq x j]
  have hgj : 0 < g ^ j := pow_pos (by omega) j
  have hMlt : M % g ^ j < g ^ j := Nat.mod_lt M hgj
  have hxlt : x % g ^ j < g ^ j := Nat.mod_lt x hgj
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    have : g ^ j * dig g x j + g ^ j ≤ g ^ j * dig g M j := by
      have := Nat.mul_le_mul_left (g ^ j) (show dig g x j + 1 ≤ dig g M j by omega)
      rw [mul_add, mul_one] at this; exact this
    omega
  · rfl
  · exfalso
    have : g ^ j * dig g M j + g ^ j ≤ g ^ j * dig g x j := by
      have := Nat.mul_le_mul_left (g ^ j) (show dig g M j + 1 ≤ dig g x j by omega)
      rw [mul_add, mul_one] at this; exact this
    omega
  · exfalso
    have : g ^ j * dig g x j + g ^ j ≤ g ^ j * dig g M j := by
      have := Nat.mul_le_mul_left (g ^ j) (show dig g x j + 1 ≤ dig g M j by omega)
      rw [mul_add, mul_one] at this; exact this
    omega
  · rfl
  · exfalso
    have : g ^ j * dig g M j ≤ g ^ j * dig g x j := Nat.mul_le_mul_left (g ^ j) (by omega)
    omega
  · rfl

private lemma cin_zero_above_of_all_g1 {g M x : ℕ} (hg : 2 ≤ g) {a b : ℕ}
    (hM : ∀ j, a ≤ j → j < b → dig g M j = g - 1)
    (h0 : cin g M x a = 0) :
    ∀ j, a ≤ j → j ≤ b → cin g M x j = 0 := by
  intro j hja hjb
  induction j with
  | zero => have : a = 0 := by omega; subst this; exact h0
  | succ j ih =>
    by_cases h : a = j + 1
    · subst h; exact h0
    · have ih' := ih (by omega) (by omega)
      rw [cin_succ hg, ih', add_zero, hM j (by omega) (by omega)]
      have := dig_lt hg x j
      split_ifs <;> omega

private lemma cin_one_above_of_all_zero {g M x : ℕ} (hg : 2 ≤ g) {a b : ℕ}
    (hM : ∀ j, a ≤ j → j < b → dig g M j = 0)
    (h1 : cin g M x a = 1) :
    ∀ j, a ≤ j → j ≤ b → cin g M x j = 1 := by
  intro j hja hjb
  induction j with
  | zero => have : a = 0 := by omega; subst this; exact h1
  | succ j ih =>
    by_cases h : a = j + 1
    · subst h; exact h1
    · have ih' := ih (by omega) (by omega)
      rw [cin_succ hg, ih', hM j (by omega) (by omega)]
      split_ifs <;> omega

/-- Splitting `x ∈ [0, g^k)` at a single digit `d` at position `p < k`:
`x_lo + d * g^p + x_hi * g^(p+1)` gives `g^(k-1)` distinct integers in `[0, g^k)` with fixed
digit `d` at position `p` and unchanged lower/higher digits. -/
private lemma dig_of_split {g : ℕ} (hg : 2 ≤ g) {p : ℕ} {lo d hi : ℕ}
    (hlo : lo < g ^ p) (hd : d < g) :
    (lo + g ^ p * (d + g * hi)) % g ^ p = lo ∧
    dig g (lo + g ^ p * (d + g * hi)) p = d ∧
    (lo + g ^ p * (d + g * hi)) / g ^ (p + 1) = hi := by
  have hgp : 0 < g ^ p := pow_pos (by omega) p
  refine ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo], ?_, ?_⟩
  · unfold dig
    rw [Nat.add_mul_div_left _ _ hgp, Nat.div_eq_of_lt hlo, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
  · rw [show lo + g ^ p * (d + g * hi) = (lo + g ^ p * d) + g ^ (p + 1) * hi by
      rw [pow_succ]; ring]
    have hlt : lo + g ^ p * d < g ^ (p + 1) := by
      have : g ^ p * (d + 1) ≤ g ^ p * g := Nat.mul_le_mul_left _ (by omega)
      rw [mul_add, mul_one, ← pow_succ] at this; omega
    rw [Nat.add_mul_div_left _ _ (pow_pos (by omega) (p + 1)), Nat.div_eq_of_lt hlt, zero_add]

/-- Helper: counting `x ∈ [0, g^k)` matching constraints on at most 3 positions `p₁, p₂, p₃`.
Instead of a general tuple builder, we build an explicit injection from `Finset`s of allowed
digit choices directly into `(range (g^k)).filter ...`. -/
private lemma card_filter_ge_of_inj {α : Type*} [DecidableEq α] {S : Finset α}
    {P : ℕ → Prop} [DecidablePred P] {k g : ℕ} (f : α → ℕ)
    (hmem : ∀ a ∈ S, f a < g ^ k ∧ P (f a))
    (hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) :
    S.card ≤ ((range (g ^ k)).filter P).card := by
  have hsub : S.image f ⊆ (range (g ^ k)).filter P := by
    intro x hx
    rcases mem_image.1 hx with ⟨a, ha, rfl⟩
    exact mem_filter.2 ⟨mem_range.2 (hmem a ha).1, (hmem a ha).2⟩
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((range (g ^ k)).filter P).card := Finset.card_le_card hsub

/-- Non-special `M ∈ [g^k, g^(k+1))` has a digit `< g - 1` at some position `< k`. -/
private lemma exists_ne_g1_of_not_special {g k M : ℕ} (hg : 2 ≤ g)
    (hlo : g ^ k ≤ M) (hhi : M < g ^ (k + 1)) (hns : ¬ IsSpecial g M) :
    ∃ j < k, dig g M j ≠ g - 1 := by
  by_contra hall; push Not at hall
  have hmod : M % g ^ k = g ^ k - 1 := by
    suffices ∀ m ≤ k, M % g ^ m = g ^ m - 1 from this k le_rfl
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [mod_pow_succ_eq, ih (by omega), hall m (by omega)]
      have h1 : 1 ≤ g ^ m := Nat.one_le_pow m g (by omega)
      rw [pow_succ, Nat.mul_sub_one]; omega
  set d := M / g ^ k
  have hd1 : 1 ≤ d := Nat.div_pos hlo (pow_pos (by omega) k)
  have hd2 : d ≤ g - 1 := by
    have : d < g := by rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) k), ← pow_succ]; exact hhi
    omega
  apply hns
  refine ⟨d, k, hd1, hd2, ?_⟩
  have hdiv := Nat.mod_add_div M (g ^ k)
  rw [hmod] at hdiv
  have h1 : 1 ≤ g ^ k := Nat.one_le_pow k g (by omega)
  rw [add_mul, one_mul, mul_comm d]; omega

/-- **Lemma `lem:bgr-sq-carry`** (D9 §4.18):
For every `g ≥ 2`, `k ≥ 3`, non-special `M ∈ [g^k, g^(k+1))`, and both `π ∈ {0, 1}`,
`# {0 ≤ x < g^k : c_M(x) ≡ π (mod 2)} ≥ ((g - 1)² / g⁴) · g^k` (stated integrally as
`(g - 1)² · g^k ≤ card · g⁴`). -/
theorem lem_bgr_sq_carry {g k M : ℕ} (hg : 2 ≤ g) (hk : 3 ≤ k)
    (hlo : g ^ k ≤ M) (hhi : M < g ^ (k + 1)) (hns : ¬ IsSpecial g M)
    (π : ℕ) (hπ : π ≤ 1) :
    (g - 1) ^ 2 * g ^ k ≤
      ((range (g ^ k)).filter (fun x => cg g x (M - x) 0 % 2 = π)).card * g ^ 4 := by
  have hgpos : 0 < g := by omega
  -- Helper: `cg g x (M - x) 0 = ∑ j ∈ Icc 1 k, cin g M x j` for `x < g^k`
  have hcg : ∀ x < g ^ k, cg g x (M - x) 0 = ∑ j ∈ Icc 1 k, cin g M x j := fun x hx => by
    have h := cg_eq_sum_carryIn hg k M 0 x (by omega) (by omega) hhi
    simpa [cin] using h
  -- Let `j0` be the largest index `< k` with `dig g M j0 ≠ g - 1`
  have hex := exists_ne_g1_of_not_special hg hlo hhi hns
  let S_ne := (range k).filter (fun j => dig g M j ≠ g - 1)
  have hS_ne : S_ne.Nonempty := by
    rcases hex with ⟨j, hj, hne⟩; exact ⟨j, mem_filter.2 ⟨mem_range.2 hj, hne⟩⟩
  let j0 := S_ne.max' hS_ne
  have hj0_mem : j0 ∈ S_ne := Finset.max'_mem S_ne hS_ne
  have hj0_lt : j0 < k := mem_range.1 (mem_filter.1 hj0_mem).1
  have hj0_ne : dig g M j0 ≠ g - 1 := (mem_filter.1 hj0_mem).2
  have hj0_hi : ∀ j, j0 < j → j < k → dig g M j = g - 1 := by
    intro j hj1 hj2
    by_contra hne
    have hle := Finset.le_max' S_ne j (mem_filter.2 ⟨mem_range.2 hj2, hne⟩)
    omega
  -- For any `x < g^k`, `x % g^j` determines `cin g M x j`.
  -- Key counting helper: if for every `lo < g^p` (with `p + w ≤ k`), there are `α` choices
  -- of `mid < g^w` such that EVERY `hi < g^(k - p - w)` gives `x = lo + g^p * (mid + g^w * hi)`
  -- having `cg g x (M - x) 0 % 2 = π`, then `α * g^(k - w) ≤ card`.
  have hcount : ∀ (p w α : ℕ), p + w ≤ k →
      (∀ lo < g ^ p, ∃ mid_set : Finset ℕ, mid_set.card = α ∧
        ∀ mid ∈ mid_set, mid < g ^ w ∧
          ∀ hi < g ^ (k - p - w),
            cg g (lo + g ^ p * (mid + g ^ w * hi)) (M - (lo + g ^ p * (mid + g ^ w * hi))) 0 % 2 = π) →
      α * g ^ (k - w) ≤ ((range (g ^ k)).filter (fun x => cg g x (M - x) 0 % 2 = π)).card := by
    intro p w α hpw hchoose
    choose F hFcard hFprop using hchoose
    -- Build the finset of triples `(lo, mid, hi)`
    let T := (range (g ^ p)).biUnion fun lo =>
      if h : lo < g ^ p then
        (F lo h).biUnion fun mid =>
          (range (g ^ (k - p - w))).image fun hi => lo + g ^ p * (mid + g ^ w * hi)
      else ∅
    have hT_sub : T ⊆ (range (g ^ k)).filter (fun x => cg g x (M - x) 0 % 2 = π) := by
      intro x hx
      simp only [T, mem_biUnion, mem_range] at hx
      rcases hx with ⟨lo, hlo, hx⟩
      rw [dif_pos hlo] at hx
      simp only [mem_biUnion, mem_image, mem_range] at hx
      rcases hx with ⟨mid, hmid, hi, hhi', rfl⟩
      have hmid_lt := (hFprop lo hlo mid hmid).1
      have hpar := (hFprop lo hlo mid hmid).2 hi hhi'
      have hx_lt : lo + g ^ p * (mid + g ^ w * hi) < g ^ k := by
        have h1 : mid + g ^ w * hi < g ^ (k - p) := by
          have : g ^ (k - p) = g ^ w * g ^ (k - p - w) := by
            rw [← pow_add]; congr 1; omega
          rw [this]
          have : g ^ w * (hi + 1) ≤ g ^ w * g ^ (k - p - w) := Nat.mul_le_mul_left _ (by omega)
          rw [mul_add, mul_one] at this; omega
        have : g ^ p * (mid + g ^ w * hi + 1) ≤ g ^ p * g ^ (k - p) := Nat.mul_le_mul_left _ (by omega)
        rw [mul_add, mul_one, ← pow_add, show p + (k - p) = k by omega] at this
        omega
      exact mem_filter.2 ⟨mem_range.2 hx_lt, hpar⟩
    have hT_card : T.card = α * g ^ (k - w) := by
      have hdisj1 : Set.PairwiseDisjoint (range (g ^ p) : Set ℕ) (fun lo =>
          if h : lo < g ^ p then
            (F lo h).biUnion fun mid =>
              (range (g ^ (k - p - w))).image fun hi => lo + g ^ p * (mid + g ^ w * hi)
          else ∅) := by
        intro lo1 h1 lo2 h2 hne
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hlo1 : lo1 < g ^ p := mem_range.1 h1
        have hlo2 : lo2 < g ^ p := mem_range.1 h2
        rw [dif_pos hlo1] at hx1; rw [dif_pos hlo2] at hx2
        simp only [mem_biUnion, mem_image, mem_range] at hx1 hx2
        rcases hx1 with ⟨m1, _, hi1, _, rfl⟩
        rcases hx2 with ⟨m2, _, hi2, _, heq⟩
        have hmod1 : (lo1 + g ^ p * (m1 + g ^ w * hi1)) % g ^ p = lo1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo1]
        have hmod2 : (lo2 + g ^ p * (m2 + g ^ w * hi2)) % g ^ p = lo2 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo2]
        rw [heq] at hmod2; exact hne (hmod1.symm.trans hmod2)
      rw [Finset.card_biUnion hdisj1]
      have hinner : ∀ lo ∈ range (g ^ p),
          (if h : lo < g ^ p then
            (F lo h).biUnion fun mid =>
              (range (g ^ (k - p - w))).image fun hi => lo + g ^ p * (mid + g ^ w * hi)
          else ∅).card = α * g ^ (k - p - w) := by
        intro lo hlo_mem
        have hlo : lo < g ^ p := mem_range.1 hlo_mem
        rw [dif_pos hlo]
        have hdisj2 : Set.PairwiseDisjoint (F lo hlo : Set ℕ) (fun mid =>
            (range (g ^ (k - p - w))).image fun hi => lo + g ^ p * (mid + g ^ w * hi)) := by
          intro m1 hm1 m2 hm2 hne
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [mem_image, mem_range] at hx1 hx2
          rcases hx1 with ⟨hi1, _, rfl⟩
          rcases hx2 with ⟨hi2, _, heq⟩
          have hgp : 0 < g ^ p := pow_pos hgpos p
          have hdiv : m1 + g ^ w * hi1 = m2 + g ^ w * hi2 := by
            have := congrArg (fun z => (z - lo) / g ^ p) heq
            simp only [Nat.add_sub_cancel_left, Nat.mul_div_right _ hgp] at this
            exact this.symm
          have hm1_lt := (hFprop lo hlo m1 hm1).1
          have hm2_lt := (hFprop lo hlo m2 hm2).1
          have hmod1 : (m1 + g ^ w * hi1) % g ^ w = m1 := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm1_lt]
          have hmod2 : (m2 + g ^ w * hi2) % g ^ w = m2 := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm2_lt]
          rw [hdiv] at hmod1; exact hne (hmod1.symm.trans hmod2)
        rw [Finset.card_biUnion hdisj2]
        have hhi_card : ∀ mid ∈ F lo hlo,
            ((range (g ^ (k - p - w))).image fun hi => lo + g ^ p * (mid + g ^ w * hi)).card =
            g ^ (k - p - w) := by
          intro mid _
          rw [Finset.card_image_of_injective _ (fun a b hab => by
            have hgp : 0 < g ^ p := pow_pos hgpos p
            have hgw : 0 < g ^ w := pow_pos hgpos w
            have h1 : mid + g ^ w * a = mid + g ^ w * b := by
              have := congrArg (fun z => (z - lo) / g ^ p) hab
              simp only [Nat.add_sub_cancel_left, Nat.mul_div_right _ hgp] at this
              exact this
            have h2 : g ^ w * a = g ^ w * b := by omega
            exact Nat.eq_of_mul_eq_mul_left hgw h2), card_range]
        rw [Finset.sum_congr rfl hhi_card, Finset.sum_const, smul_eq_mul, hFcard lo hlo]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_range, smul_eq_mul]
      calc g ^ p * (α * g ^ (k - p - w)) = α * (g ^ p * g ^ (k - p - w)) := by ring
        _ = α * g ^ (k - w) := by rw [← pow_add]; congr 2; omega
    calc α * g ^ (k - w) = T.card := hT_card.symm
      _ ≤ _ := Finset.card_le_card hT_sub
  -- Helper: split `∑ j ∈ Icc 1 k, cin g M x j` at `p` (`p ≤ k`)
  have hsum_split : ∀ p ≤ k, ∀ x,
      ∑ j ∈ Icc 1 k, cin g M x j =
      (∑ j ∈ Icc 1 p, cin g M x j) + ∑ j ∈ Icc (p + 1) k, cin g M x j := by
    intro p hp x
    have hdisj : Disjoint (Icc 1 p) (Icc (p + 1) k) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Icc] at h1 h2; omega
    have hunion : Icc 1 p ∪ Icc (p + 1) k = Icc 1 k := by
      ext j; simp only [mem_union, mem_Icc]; omega
    rw [← Finset.sum_union hdisj, hunion]
  -- Helper: `cin g M (lo + g^p * y) j = cin g M lo j` for `j ≤ p` and `lo < g^p`
  have hcin_lo : ∀ p lo y j, lo < g ^ p → j ≤ p →
      cin g M (lo + g ^ p * y) j = cin g M lo j := by
    intro p lo y j hlo hjp
    unfold cin
    have hdvd : g ^ j ∣ g ^ p := pow_dvd_pow g hjp
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, mul_assoc, Nat.add_mul_mod_self_left]
  -- Helper: `(g - 1)^2 * g^k ≤ α * g^(k - w) * g^4` when `w ≤ 4` and `(g - 1)^2 ≤ α * g^(4 - w)`
  have hfinish : ∀ w α, w ≤ 4 → w ≤ k → (g - 1) ^ 2 ≤ α * g ^ (4 - w) →
      α * g ^ (k - w) ≤ ((range (g ^ k)).filter (fun x => cg g x (M - x) 0 % 2 = π)).card →
      (g - 1) ^ 2 * g ^ k ≤
        ((range (g ^ k)).filter (fun x => cg g x (M - x) 0 % 2 = π)).card * g ^ 4 := by
    intro w α hw4 hwk hα hle
    calc (g - 1) ^ 2 * g ^ k
        ≤ (α * g ^ (4 - w)) * g ^ k := Nat.mul_le_mul_right _ hα
      _ = α * g ^ (k - w) * g ^ 4 := by
          have : g ^ (4 - w) * g ^ k = g ^ (k - w) * g ^ 4 := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          linarith [show (α * g ^ (4 - w)) * g ^ k = α * (g ^ (4 - w) * g ^ k) by ring,
            show α * g ^ (k - w) * g ^ 4 = α * (g ^ (k - w) * g ^ 4) by ring]
      _ ≤ _ := Nat.mul_le_mul_right _ hle
  -- Now split into the 3 cases of `lem:bgr-sq-carry`!
  by_cases hcase1 : 1 ≤ dig g M j0
  · -- Case 1: `1 ≤ dig g M j0 ≤ g - 2`
    by_cases hj0_top : j0 = k - 1
    · -- `j0 = k - 1`: `w = 1`, `p = k - 1`. For each `lo < g^(k-1)`, `d = 0` gives `cin k = 0`
      -- and `d = g - 1` gives `cin k = 1`, so at least 1 choice works -> `α = 1`, `w = 1`.
      refine hfinish 1 1 (by omega) (by omega) (by
        have : (g - 1) ^ 2 ≤ g ^ 3 := by
          have h1 : g - 1 ≤ g := by omega
          calc (g - 1) ^ 2 ≤ g ^ 2 := Nat.pow_le_pow_left h1 2
            _ ≤ g ^ 3 := Nat.pow_le_pow_right hgpos (by omega)
        simpa using this) ?_
      refine hcount (k - 1) 1 1 (by omega) fun lo hlo => ?_
      have hlo_sum : ∀ d < g, ∀ hi < g ^ (k - (k - 1) - 1),
          cg g (lo + g ^ (k - 1) * (d + g ^ 1 * hi))
               (M - (lo + g ^ (k - 1) * (d + g ^ 1 * hi))) 0 =
          (∑ j ∈ Icc 1 (k - 1), cin g M lo j) +
          (if dig g M (k - 1) < d + cin g M lo (k - 1) then 1 else 0) := by
        intro d hd hi hhi'
        have hhi0 : hi = 0 := by
          have : k - (k - 1) - 1 = 0 := by omega
          rw [this, pow_zero] at hhi'; omega
        subst hhi0
        have hxlt : lo + g ^ (k - 1) * (d + g ^ 1 * 0) < g ^ k := by
          simp only [mul_zero, add_zero]
          have : g ^ (k - 1) * (d + 1) ≤ g ^ (k - 1) * g := Nat.mul_le_mul_left _ (by omega)
          rw [mul_add, mul_one, ← pow_succ, Nat.sub_add_cancel (by omega)] at this; omega
        rw [hcg _ hxlt, hsum_split (k - 1) (by omega)]
        congr 1
        · refine Finset.sum_congr rfl fun j hj => hcin_lo (k - 1) lo _ j hlo (mem_Icc.1 hj).2
        · have hI : Icc (k - 1 + 1) k = {k} := by
            ext j; simp only [mem_Icc, mem_singleton]; omega
          rw [hI, Finset.sum_singleton, show k = (k - 1) + 1 by omega, cin_succ hg,
            hcin_lo (k - 1) lo _ (k - 1) hlo le_rfl]
          have hdig := (dig_of_split hg (p := k - 1) (lo := lo) (d := d) (hi := 0) hlo hd).2.1
          simp only [pow_one] at hdig ⊢
          rw [hdig]
      by_cases hpar : (∑ j ∈ Icc 1 (k - 1), cin g M lo j) % 2 = π
      · refine ⟨{0}, by simp, fun d hd => ?_⟩
        simp only [mem_singleton] at hd; subst hd
        refine ⟨hgpos, fun hi hhi' => ?_⟩
        rw [hlo_sum 0 hgpos hi hhi']
        have hcin1 : cin g M lo (k - 1) ≤ 1 := by unfold cin; split_ifs <;> omega
        rw [if_neg (by omega : ¬ dig g M (k - 1) < 0 + cin g M lo (k - 1))]; omega
      · refine ⟨{g - 1}, by simp, fun d hd => ?_⟩
        simp only [mem_singleton] at hd; subst hd
        refine ⟨by omega, fun hi hhi' => ?_⟩
        rw [hlo_sum (g - 1) (by omega) hi hhi']
        have hlt : dig g M (k - 1) < (g - 1) + cin g M lo (k - 1) := by
          have := dig_lt hg M (k - 1); omega
        rw [if_pos hlt]; omega
    · -- `j0 ≤ k - 2`: `w = 2`, `p = j0`.
      -- `mid = 0` (`d0 = 0, d1 = 0`) gives `∑_{j > j0} cin = 0`.
      -- `mid = g - 1` (`d0 = g - 1, d1 = 0`) gives `cin(j0+1) = 1`, `cin(j0+2) = 0`, all above `0`, so `∑_{j > j0} cin = 1`.
      -- So `α = 1`, `w = 2`, `(g - 1)^2 ≤ 1 * g^2`.
      refine hfinish 2 1 (by omega) (by omega) (by
        have h1 : g - 1 ≤ g := by omega
        simpa using Nat.pow_le_pow_left h1 2) ?_
      refine hcount j0 2 1 (by omega) fun lo hlo => ?_
      have hmid_val : ∀ d0 d1, d0 < g → d1 < g → ∀ hi < g ^ (k - j0 - 2),
          let x := lo + g ^ j0 * ((d0 + g * d1) + g ^ 2 * hi)
          x < g ^ k ∧
          (d0 = 0 → cg g x (M - x) 0 = ∑ j ∈ Icc 1 j0, cin g M lo j) ∧
          (d0 = g - 1 → d1 = 0 → cg g x (M - x) 0 = (∑ j ∈ Icc 1 j0, cin g M lo j) + 1) := by
        intro d0 d1 hd0 hd1 hi hhi'
        set mid := d0 + g * d1
        have hmid_lt : mid < g ^ 2 := by
          have : g * (d1 + 1) ≤ g * g := Nat.mul_le_mul_left g (by omega)
          rw [mul_add, mul_one, ← pow_two] at this; omega
        set x := lo + g ^ j0 * (mid + g ^ 2 * hi)
        have hxlt : x < g ^ k := by
          have h1 : mid + g ^ 2 * hi < g ^ (k - j0) := by
            have : g ^ (k - j0) = g ^ 2 * g ^ (k - j0 - 2) := by rw [← pow_add]; congr 1; omega
            rw [this]
            have := Nat.mul_le_mul_left (g ^ 2) (show hi + 1 ≤ g ^ (k - j0 - 2) by omega)
            rw [mul_add, mul_one] at this; omega
          have := Nat.mul_le_mul_left (g ^ j0) (show mid + g ^ 2 * hi + 1 ≤ g ^ (k - j0) by omega)
          rw [mul_add, mul_one, ← pow_add, show j0 + (k - j0) = k by omega] at this; omega
        have hdig0 : dig g x j0 = d0 := by
          have h1 : x = lo + g ^ j0 * (d0 + g * (d1 + g * hi)) := by simp only [x, mid, pow_two]; ring
          rw [h1]; exact (dig_of_split hg hlo hd0).2.1
        have hdig1 : dig g x (j0 + 1) = d1 := by
          have hlo1 : lo + g ^ j0 * d0 < g ^ (j0 + 1) := by
            have := Nat.mul_le_mul_left (g ^ j0) (show d0 + 1 ≤ g by omega)
            rw [mul_add, mul_one, ← pow_succ] at this; omega
          have h1 : x = (lo + g ^ j0 * d0) + g ^ (j0 + 1) * (d1 + g * hi) := by
            simp only [x, mid, pow_succ, pow_two]; ring
          rw [h1]; exact (dig_of_split hg hlo1 hd1).2.1
        have hlo_eq : ∑ j ∈ Icc 1 j0, cin g M x j = ∑ j ∈ Icc 1 j0, cin g M lo j :=
          Finset.sum_congr rfl fun j hj => hcin_lo j0 lo _ j hlo (mem_Icc.1 hj).2
        have hcin_j0 : cin g M x j0 = cin g M lo j0 := hcin_lo j0 lo _ j0 hlo le_rfl
        refine ⟨hxlt, fun hd0_0 => ?_, fun hd0_g1 hd1_0 => ?_⟩
        · rw [hcg x hxlt, hsum_split j0 (by omega), hlo_eq]
          have hc1 : cin g M x (j0 + 1) = 0 := by
            rw [cin_succ hg, hdig0, hd0_0, hcin_j0]
            have : cin g M lo j0 ≤ 1 := by unfold cin; split_ifs <;> omega
            rw [if_neg (by omega)]
          have hall0 : ∀ j, j0 + 1 ≤ j → j ≤ k → cin g M x j = 0 :=
            cin_zero_above_of_all_g1 hg (fun j h1 h2 => hj0_hi j (by omega) h2) hc1
          rw [Finset.sum_eq_zero (fun j hj => hall0 j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2), add_zero]
        · rw [hcg x hxlt, hsum_split j0 (by omega), hlo_eq]
          have hc1 : cin g M x (j0 + 1) = 1 := by
            rw [cin_succ hg, hdig0, hd0_g1, hcin_j0]
            rw [if_pos (by omega)]
          have hc2 : cin g M x (j0 + 2) = 0 := by
            rw [cin_succ hg, hdig1, hd1_0, hc1, hj0_hi (j0 + 1) (by omega) (by omega)]
            rw [if_neg (by omega)]
          have hall0 : ∀ j, j0 + 2 ≤ j → j ≤ k → cin g M x j = 0 :=
            cin_zero_above_of_all_g1 hg (fun j h1 h2 => hj0_hi j (by omega) h2) hc2
          have hI : Icc (j0 + 1) k = insert (j0 + 1) (Icc (j0 + 2) k) := by
            ext j; simp only [mem_Icc, mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp), hc1,
            Finset.sum_eq_zero (fun j hj => hall0 j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2), add_zero]
      by_cases hpar : (∑ j ∈ Icc 1 j0, cin g M lo j) % 2 = π
      · refine ⟨{0}, by simp, fun mid hm => ?_⟩
        simp only [mem_singleton] at hm; subst hm
        refine ⟨by positivity, fun hi hhi' => ?_⟩
        have h := (hmid_val 0 0 hgpos hgpos hi hhi').2.1 rfl
        simp only [mul_zero, add_zero] at h
        rw [h]; exact hpar
      · refine ⟨{g - 1}, by simp, fun mid hm => ?_⟩
        simp only [mem_singleton] at hm; subst hm
        refine ⟨by
          have : g ≤ g ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right g hgpos
          omega, fun hi hhi' => ?_⟩
        have h := (hmid_val (g - 1) 0 (by omega) hgpos hi hhi').2.2 rfl rfl
        simp only [mul_zero, add_zero] at h
        rw [h]; omega
  · -- `dig g M j0 = 0`
    have hj0_zero : dig g M j0 = 0 := by omega
    by_cases hcase2 : j0 + 3 ≤ k
    · -- Case 2: `dig g M j0 = 0` and `j0 ≤ k - 3`, so `w = 3`, `p = j0`, `α = 1` gives
      -- `1 * g^(4 - 3) = g` — not enough! We need `α = (g - 1)^2` or `α = g - 1` (since `(g - 1) * g ≥ (g - 1)^2`!).
      -- Check: `w = 3`, `α = g - 1`: `α * g^(4 - 3) = (g - 1) * g ≥ (g - 1)^2`!
      -- Even better: for `d0 = 1`, `d1 = 0`, `d2 ∈ {0, ..., g-1}` (`g` choices!) gives `∑_{j > j0} cin = 1`;
      -- for `d0 = 1`, `d1 = g - 1`, `d2 ∈ {0, ..., g - 2}` (`g - 1` choices!) gives `∑_{j > j0} cin = 2`!
      -- So BOTH parities have at least `g - 1` choices of `mid < g^3`, and `(g - 1) * g ≥ (g - 1)^2`!
      refine hfinish 3 (g - 1) (by omega) (by omega) (by
        have h1 : g - 1 ≤ g := by omega
        calc (g - 1) ^ 2 = (g - 1) * (g - 1) := sq (g - 1)
          _ ≤ (g - 1) * g := Nat.mul_le_mul_left _ h1
          _ = (g - 1) * g ^ (4 - 3) := by simp) ?_
      refine hcount j0 3 (g - 1) (by omega) fun lo hlo => ?_
      have hmid_val : ∀ d0 d1 d2, d0 < g → d1 < g → d2 < g → ∀ hi < g ^ (k - j0 - 3),
          let mid := d0 + g * (d1 + g * d2)
          let x := lo + g ^ j0 * (mid + g ^ 3 * hi)
          mid < g ^ 3 ∧ x < g ^ k ∧
          (d0 = 1 → d1 = 0 → cg g x (M - x) 0 = (∑ j ∈ Icc 1 j0, cin g M lo j) + 1) ∧
          (d0 = 1 → d1 = g - 1 → d2 ≤ g - 2 →
            cg g x (M - x) 0 = (∑ j ∈ Icc 1 j0, cin g M lo j) + 2) := by
        intro d0 d1 d2 hd0 hd1 hd2 hi hhi'
        set mid := d0 + g * (d1 + g * d2)
        have hmid_lt : mid < g ^ 3 := by
          have h1 : d1 + g * d2 < g ^ 2 := by
            have := Nat.mul_le_mul_left g (show d2 + 1 ≤ g by omega)
            rw [mul_add, mul_one, ← pow_two] at this; omega
          have := Nat.mul_le_mul_left g (show d1 + g * d2 + 1 ≤ g ^ 2 by omega)
          rw [mul_add, mul_one, ← pow_succ'] at this; omega
        set x := lo + g ^ j0 * (mid + g ^ 3 * hi)
        have hxlt : x < g ^ k := by
          have h1 : mid + g ^ 3 * hi < g ^ (k - j0) := by
            have : g ^ (k - j0) = g ^ 3 * g ^ (k - j0 - 3) := by rw [← pow_add]; congr 1; omega
            rw [this]
            have := Nat.mul_le_mul_left (g ^ 3) (show hi + 1 ≤ g ^ (k - j0 - 3) by omega)
            rw [mul_add, mul_one] at this; omega
          have := Nat.mul_le_mul_left (g ^ j0) (show mid + g ^ 3 * hi + 1 ≤ g ^ (k - j0) by omega)
          rw [mul_add, mul_one, ← pow_add, show j0 + (k - j0) = k by omega] at this; omega
        have hdig0 : dig g x j0 = d0 := by
          have h1 : x = lo + g ^ j0 * (d0 + g * (d1 + g * (d2 + g * hi))) := by
            simp only [x, mid]; ring
          rw [h1]; exact (dig_of_split hg hlo hd0).2.1
        have hdig1 : dig g x (j0 + 1) = d1 := by
          have hlo1 : lo + g ^ j0 * d0 < g ^ (j0 + 1) := by
            have := Nat.mul_le_mul_left (g ^ j0) (show d0 + 1 ≤ g by omega)
            rw [mul_add, mul_one, ← pow_succ] at this; omega
          have h1 : x = (lo + g ^ j0 * d0) + g ^ (j0 + 1) * (d1 + g * (d2 + g * hi)) := by
            simp only [x, mid, pow_succ]; ring
          rw [h1]; exact (dig_of_split hg hlo1 hd1).2.1
        have hdig2 : dig g x (j0 + 2) = d2 := by
          have hlo2 : lo + g ^ j0 * (d0 + g * d1) < g ^ (j0 + 2) := by
            have h1 : d0 + g * d1 < g ^ 2 := by
              have := Nat.mul_le_mul_left g (show d1 + 1 ≤ g by omega)
              rw [mul_add, mul_one, ← pow_two] at this; omega
            have := Nat.mul_le_mul_left (g ^ j0) (show d0 + g * d1 + 1 ≤ g ^ 2 by omega)
            rw [mul_add, mul_one, ← pow_add] at this; omega
          have h1 : x = (lo + g ^ j0 * (d0 + g * d1)) + g ^ (j0 + 2) * (d2 + g * hi) := by
            simp only [x, mid, pow_add, pow_two]; ring
          rw [h1]; exact (dig_of_split hg hlo2 hd2).2.1
        have hlo_eq : ∑ j ∈ Icc 1 j0, cin g M x j = ∑ j ∈ Icc 1 j0, cin g M lo j :=
          Finset.sum_congr rfl fun j hj => hcin_lo j0 lo _ j hlo (mem_Icc.1 hj).2
        refine ⟨hmid_lt, hxlt, fun hd0_1 hd1_0 => ?_, fun hd0_1 hd1_g1 hd2_le => ?_⟩
        · rw [hcg x hxlt, hsum_split j0 (by omega), hlo_eq]
          have hc1 : cin g M x (j0 + 1) = 1 := by
            rw [cin_succ hg, hdig0, hd0_1, hj0_zero]; rw [if_pos (by omega)]
          have hc2 : cin g M x (j0 + 2) = 0 := by
            rw [cin_succ hg, hdig1, hd1_0, hc1, hj0_hi (j0 + 1) (by omega) (by omega)]
            rw [if_neg (by omega)]
          have hall0 := cin_zero_above_of_all_g1 hg (fun j h1 h2 => hj0_hi j (by omega) h2) hc2
          have hI : Icc (j0 + 1) k = insert (j0 + 1) (Icc (j0 + 2) k) := by
            ext j; simp only [mem_Icc, mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp), hc1,
            Finset.sum_eq_zero (fun j hj => hall0 j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2), add_zero]
        · rw [hcg x hxlt, hsum_split j0 (by omega), hlo_eq]
          have hc1 : cin g M x (j0 + 1) = 1 := by
            rw [cin_succ hg, hdig0, hd0_1, hj0_zero]; rw [if_pos (by omega)]
          have hc2 : cin g M x (j0 + 2) = 1 := by
            rw [cin_succ hg, hdig1, hd1_g1, hc1, hj0_hi (j0 + 1) (by omega) (by omega)]
            rw [if_pos (by omega)]
          have hc3 : cin g M x (j0 + 3) = 0 := by
            rw [cin_succ hg, hdig2, hc2, hj0_hi (j0 + 2) (by omega) (by omega)]
            rw [if_neg (by omega)]
          have hall0 := cin_zero_above_of_all_g1 hg (fun j h1 h2 => hj0_hi j (by omega) h2) hc3
          have hI : Icc (j0 + 1) k = insert (j0 + 1) (insert (j0 + 2) (Icc (j0 + 3) k)) := by
            ext j; simp only [mem_Icc, mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hc1, hc2,
            Finset.sum_eq_zero (fun j hj => hall0 j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2), add_zero]
          omega
      by_cases hpar : (∑ j ∈ Icc 1 j0, cin g M lo j) % 2 = π
      · -- Need `+ 2` carries: `d0 = 1, d1 = g - 1, d2 ∈ range (g - 1)`
        refine ⟨(range (g - 1)).image (fun d2 => 1 + g * ((g - 1) + g * d2)), ?_, fun mid hm => ?_⟩
        · rw [Finset.card_image_of_injective _ (fun a b hab => by
            have h1 : g * ((g - 1) + g * a) = g * ((g - 1) + g * b) := by omega
            have h2 := Nat.eq_of_mul_eq_mul_left hgpos h1
            have h3 : g * a = g * b := by omega
            exact Nat.eq_of_mul_eq_mul_left hgpos h3), card_range]
        · rcases mem_image.1 hm with ⟨d2, hd2, rfl⟩
          have hd2' := mem_range.1 hd2
          have h := hmid_val 1 (g - 1) d2 (by omega) (by omega) (by omega)
          refine ⟨(h 0 (pow_pos hgpos _)).1, fun hi hhi' => ?_⟩
          rw [(h hi hhi').2.2.2 rfl rfl (by omega)]; omega
      · -- Need `+ 1` carry: `d0 = 1, d1 = 0, d2 ∈ range (g - 1)`
        refine ⟨(range (g - 1)).image (fun d2 => 1 + g * (0 + g * d2)), ?_, fun mid hm => ?_⟩
        · rw [Finset.card_image_of_injective _ (fun a b hab => by
            have h1 : g * (0 + g * a) = g * (0 + g * b) := by omega
            have h2 := Nat.eq_of_mul_eq_mul_left hgpos h1
            have h3 : g * a = g * b := by omega
            exact Nat.eq_of_mul_eq_mul_left hgpos h3), card_range]
        · rcases mem_image.1 hm with ⟨d2, hd2, rfl⟩
          have hd2' := mem_range.1 hd2
          have h := hmid_val 1 0 d2 (by omega) hgpos (by omega)
          refine ⟨(h 0 (pow_pos hgpos _)).1, fun hi hhi' => ?_⟩
          rw [(h hi hhi').2.2.1 rfl rfl]; omega
    · -- Case 3: `dig g M j0 = 0` and `j0 ∈ {k - 2, k - 1}`.
      -- Note: if `j0 = k - 2`, we fix `x_{k-1} = 0` (so `cin g M x k = 0`), or better:
      -- we only ever constrain `x_{k-1} ∈ range (g - 1)` when `j0 = k - 2`!
      -- Even simpler: let `S_pos := (range j0).filter (fun i => 1 ≤ dig g M i)`.
      -- Notice `k ≥ 3` and `j0 ≥ k - 2 ≥ 1`.
      -- Sub-claim: for `x < g^(j0 + 1)` (i.e., working on the bottom `j0 + 1` digits),
      -- at least `(g - 1) * g^(j0 + 1) / g^3` values of `x_bot < g^(j0 + 1)` have
      -- `(∑ j ∈ Icc 1 (j0 + 1), cin g M x_bot j) % 2 = π`!
      -- Then:
      -- - if `j0 = k - 1`: `j0 + 1 = k`, so `x = x_bot` directly gives `≥ (g - 1) * g^k / g^3 ≥ (g - 1)^2 * g^k / g^4`!
      -- - if `j0 = k - 2`: `j0 + 1 = k - 1`, and pairing `x_bot` with `x_{k-1} ∈ range (g - 1)` gives
      --   `cin g M x k = 0` (since `dig g M (k - 1) = g - 1` and `x_{k-1} ≤ g - 2`), so
      --   `cg g x (M - x) 0 = ∑ j ∈ Icc 1 (k - 1), cin g M x_bot j`!
      --   That multiplies the count by `g - 1` and divides by `g`, giving `≥ (g - 1)^2 * g^k / g^4`!
      have hbot : (g - 1) * g ^ (j0 + 1) ≤
          ((range (g ^ (j0 + 1))).filter
            (fun y => (∑ j ∈ Icc 1 (j0 + 1), cin g M y j) % 2 = π)).card * g ^ 3 := by
        -- Same `hcount` style helper on `j0 + 1` digits
        have hcount_bot : ∀ (p w α : ℕ), p + w ≤ j0 + 1 →
            (∀ lo < g ^ p, ∃ mid_set : Finset ℕ, mid_set.card = α ∧
              ∀ mid ∈ mid_set, mid < g ^ w ∧
                ∀ hi < g ^ (j0 + 1 - p - w),
                  (∑ j ∈ Icc 1 (j0 + 1), cin g M (lo + g ^ p * (mid + g ^ w * hi)) j) % 2 = π) →
            α * g ^ (j0 + 1 - w) ≤
              ((range (g ^ (j0 + 1))).filter
                (fun y => (∑ j ∈ Icc 1 (j0 + 1), cin g M y j) % 2 = π)).card := by
          intro p w α hpw hchoose
          choose F hFcard hFprop using hchoose
          let T := (range (g ^ p)).biUnion fun lo =>
            if h : lo < g ^ p then
              (F lo h).biUnion fun mid =>
                (range (g ^ (j0 + 1 - p - w))).image fun hi => lo + g ^ p * (mid + g ^ w * hi)
            else ∅
          have hT_sub : T ⊆ (range (g ^ (j0 + 1))).filter
              (fun y => (∑ j ∈ Icc 1 (j0 + 1), cin g M y j) % 2 = π) := by
            intro y hy
            simp only [T, mem_biUnion, mem_range] at hy
            rcases hy with ⟨lo, hlo, hy⟩
            rw [dif_pos hlo] at hy
            simp only [mem_biUnion, mem_image, mem_range] at hy
            rcases hy with ⟨mid, hmid, hi, hhi', rfl⟩
            have hmid_lt := (hFprop lo hlo mid hmid).1
            have hpar := (hFprop lo hlo mid hmid).2 hi hhi'
            have hy_lt : lo + g ^ p * (mid + g ^ w * hi) < g ^ (j0 + 1) := by
              have h1 : mid + g ^ w * hi < g ^ (j0 + 1 - p) := by
                have : g ^ (j0 + 1 - p) = g ^ w * g ^ (j0 + 1 - p - w) := by
                  rw [← pow_add]; congr 1; omega
                rw [this]
                have := Nat.mul_le_mul_left (g ^ w) (show hi + 1 ≤ g ^ (j0 + 1 - p - w) by omega)
                rw [mul_add, mul_one] at this; omega
              have := Nat.mul_le_mul_left (g ^ p) (show mid + g ^ w * hi + 1 ≤ g ^ (j0 + 1 - p) by omega)
              rw [mul_add, mul_one, ← pow_add, show p + (j0 + 1 - p) = j0 + 1 by omega] at this; omega
            exact mem_filter.2 ⟨mem_range.2 hy_lt, hpar⟩
          have hT_card : T.card = α * g ^ (j0 + 1 - w) := by
            have hdisj1 : Set.PairwiseDisjoint (range (g ^ p) : Set ℕ) (fun lo =>
                if h : lo < g ^ p then
                  (F lo h).biUnion fun mid =>
                    (range (g ^ (j0 + 1 - p - w))).image fun hi => lo + g ^ p * (mid + g ^ w * hi)
                else ∅) := by
              intro lo1 h1 lo2 h2 hne
              rw [Finset.disjoint_left]; intro y hy1 hy2
              have hlo1 : lo1 < g ^ p := mem_range.1 h1
              have hlo2 : lo2 < g ^ p := mem_range.1 h2
              rw [dif_pos hlo1] at hy1; rw [dif_pos hlo2] at hy2
              simp only [mem_biUnion, mem_image, mem_range] at hy1 hy2
              rcases hy1 with ⟨m1, _, hi1, _, rfl⟩
              rcases hy2 with ⟨m2, _, hi2, _, heq⟩
              have hmod1 : (lo1 + g ^ p * (m1 + g ^ w * hi1)) % g ^ p = lo1 := by
                rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo1]
              have hmod2 : (lo2 + g ^ p * (m2 + g ^ w * hi2)) % g ^ p = lo2 := by
                rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo2]
              rw [heq] at hmod2; exact hne (hmod1.symm.trans hmod2)
            rw [Finset.card_biUnion hdisj1]
            have hinner : ∀ lo ∈ range (g ^ p),
                (if h : lo < g ^ p then
                  (F lo h).biUnion fun mid =>
                    (range (g ^ (j0 + 1 - p - w))).image fun hi => lo + g ^ p * (mid + g ^ w * hi)
                else ∅).card = α * g ^ (j0 + 1 - p - w) := by
              intro lo hlo_mem
              have hlo : lo < g ^ p := mem_range.1 hlo_mem
              rw [dif_pos hlo]
              have hdisj2 : Set.PairwiseDisjoint (F lo hlo : Set ℕ) (fun mid =>
                  (range (g ^ (j0 + 1 - p - w))).image fun hi => lo + g ^ p * (mid + g ^ w * hi)) := by
                intro m1 hm1 m2 hm2 hne
                rw [Finset.disjoint_left]; intro y hy1 hy2
                simp only [mem_image, mem_range] at hy1 hy2
                rcases hy1 with ⟨hi1, _, rfl⟩
                rcases hy2 with ⟨hi2, _, heq⟩
                have hgp : 0 < g ^ p := pow_pos hgpos p
                have hdiv : m1 + g ^ w * hi1 = m2 + g ^ w * hi2 := by
                  have := congrArg (fun z => (z - lo) / g ^ p) heq
                  simp only [Nat.add_sub_cancel_left, Nat.mul_div_right _ hgp] at this
                  exact this.symm
                have hm1_lt := (hFprop lo hlo m1 hm1).1
                have hm2_lt := (hFprop lo hlo m2 hm2).1
                have hmod1 : (m1 + g ^ w * hi1) % g ^ w = m1 := by
                  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm1_lt]
                have hmod2 : (m2 + g ^ w * hi2) % g ^ w = m2 := by
                  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm2_lt]
                rw [hdiv] at hmod1; exact hne (hmod1.symm.trans hmod2)
              rw [Finset.card_biUnion hdisj2]
              have hhi_card : ∀ mid ∈ F lo hlo,
                  ((range (g ^ (j0 + 1 - p - w))).image fun hi =>
                    lo + g ^ p * (mid + g ^ w * hi)).card = g ^ (j0 + 1 - p - w) := by
                intro mid _
                rw [Finset.card_image_of_injective _ (fun a b hab => by
                  have hgp : 0 < g ^ p := pow_pos hgpos p
                  have hgw : 0 < g ^ w := pow_pos hgpos w
                  have h1 : mid + g ^ w * a = mid + g ^ w * b := by
                    have := congrArg (fun z => (z - lo) / g ^ p) hab
                    simp only [Nat.add_sub_cancel_left, Nat.mul_div_right _ hgp] at this
                    exact this
                  have h2 : g ^ w * a = g ^ w * b := by omega
                  exact Nat.eq_of_mul_eq_mul_left hgw h2), card_range]
              rw [Finset.sum_congr rfl hhi_card, Finset.sum_const, smul_eq_mul, hFcard lo hlo]
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_range, smul_eq_mul]
            calc g ^ p * (α * g ^ (j0 + 1 - p - w)) = α * (g ^ p * g ^ (j0 + 1 - p - w)) := by ring
              _ = α * g ^ (j0 + 1 - w) := by rw [← pow_add]; congr 2; omega
          calc α * g ^ (j0 + 1 - w) = T.card := hT_card.symm
            _ ≤ _ := Finset.card_le_card hT_sub
        have hbot_finish : ∀ w α, w ≤ 3 → w ≤ j0 + 1 → g - 1 ≤ α * g ^ (3 - w) →
            α * g ^ (j0 + 1 - w) ≤
              ((range (g ^ (j0 + 1))).filter
                (fun y => (∑ j ∈ Icc 1 (j0 + 1), cin g M y j) % 2 = π)).card →
            (g - 1) * g ^ (j0 + 1) ≤
              ((range (g ^ (j0 + 1))).filter
                (fun y => (∑ j ∈ Icc 1 (j0 + 1), cin g M y j) % 2 = π)).card * g ^ 3 := by
          intro w α hw3 hwj hα hle
          calc (g - 1) * g ^ (j0 + 1)
              ≤ (α * g ^ (3 - w)) * g ^ (j0 + 1) := Nat.mul_le_mul_right _ hα
            _ = α * g ^ (j0 + 1 - w) * g ^ 3 := by
                have : g ^ (3 - w) * g ^ (j0 + 1) = g ^ (j0 + 1 - w) * g ^ 3 := by
                  rw [← pow_add, ← pow_add]; congr 1; omega
                linarith [show (α * g ^ (3 - w)) * g ^ (j0 + 1) = α * (g ^ (3 - w) * g ^ (j0 + 1)) by ring,
                  show α * g ^ (j0 + 1 - w) * g ^ 3 = α * (g ^ (j0 + 1 - w) * g ^ 3) by ring]
            _ ≤ _ := Nat.mul_le_mul_right _ hle
        let S_pos := (range j0).filter (fun i => 1 ≤ dig g M i)
        by_cases hSpos : S_pos.Nonempty
        · let i0 := S_pos.max' hSpos
          have hi0_mem := Finset.max'_mem S_pos hSpos
          have hi0_lt : i0 < j0 := mem_range.1 (mem_filter.1 hi0_mem).1
          have hi0_pos : 1 ≤ dig g M i0 := (mem_filter.1 hi0_mem).2
          have hi0_zero : ∀ j, i0 < j → j ≤ j0 → dig g M j = 0 := by
            intro j hj1 hj2
            by_cases hjeq : j = j0
            · subst hjeq; exact hj0_zero
            · by_contra hne
              have hle := Finset.le_max' S_pos j (mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩)
              omega
          by_cases hi0_adj : i0 + 1 = j0
          · -- `i0 = j0 - 1`: `p = i0`, `w = 2`, `α = 1` (`1 * g ≥ g - 1`)
            refine hbot_finish 2 1 (by omega) (by omega) (by simp; omega) ?_
            refine hcount_bot i0 2 1 (by omega) fun lo hlo => ?_
            have hval : ∀ d1 < g, ∀ hi < g ^ (j0 + 1 - i0 - 2),
                let y := lo + g ^ i0 * ((0 + g * d1) + g ^ 2 * hi)
                ∑ j ∈ Icc 1 (j0 + 1), cin g M y j =
                (∑ j ∈ Icc 1 i0, cin g M lo j) + (if d1 = 0 then 0 else 1) := by
              intro d1 hd1 hi hhi'
              set y := lo + g ^ i0 * ((0 + g * d1) + g ^ 2 * hi)
              have hdig0 : dig g y i0 = 0 := by
                have h1 : y = lo + g ^ i0 * (0 + g * (d1 + g * hi)) := by simp only [y, pow_two]; ring
                rw [h1]; exact (dig_of_split hg hlo hgpos).2.1
              have hdig1 : dig g y (i0 + 1) = d1 := by
                have hlo1 : lo < g ^ (i0 + 1) := lt_of_lt_of_le hlo (Nat.pow_le_pow_right hgpos (by omega))
                have h1 : y = (lo + g ^ i0 * 0) + g ^ (i0 + 1) * (d1 + g * hi) := by
                  simp only [y, pow_succ, pow_two]; ring
                rw [h1]; exact (dig_of_split hg (by simpa using hlo1) hd1).2.1
              have hdisj : Disjoint (Icc 1 i0) (Icc (i0 + 1) (j0 + 1)) := by
                rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Icc] at h1 h2; omega
              have hunion : Icc 1 i0 ∪ Icc (i0 + 1) (j0 + 1) = Icc 1 (j0 + 1) := by
                ext j; simp only [mem_union, mem_Icc]; omega
              rw [← hunion, Finset.sum_union hdisj]
              have hlo_eq : ∑ j ∈ Icc 1 i0, cin g M y j = ∑ j ∈ Icc 1 i0, cin g M lo j :=
                Finset.sum_congr rfl fun j hj => hcin_lo i0 lo _ j hlo (mem_Icc.1 hj).2
              rw [hlo_eq]
              have hc1 : cin g M y (i0 + 1) = 0 := by
                rw [cin_succ hg, hdig0, hcin_lo i0 lo _ i0 hlo le_rfl]
                have : cin g M lo i0 ≤ 1 := by unfold cin; split_ifs <;> omega
                rw [if_neg (by omega)]
              have hc2 : cin g M y (i0 + 2) = if d1 = 0 then 0 else 1 := by
                rw [cin_succ hg, hdig1, hc1, add_zero, show i0 + 1 = j0 by omega, hj0_zero]
                split_ifs <;> omega
              have hI : Icc (i0 + 1) (j0 + 1) = {i0 + 1, i0 + 2} := by
                ext j; simp only [mem_Icc, mem_insert, mem_singleton]; omega
              rw [hI, Finset.sum_pair (by omega), hc1, zero_add, hc2]
            by_cases hpar : (∑ j ∈ Icc 1 i0, cin g M lo j) % 2 = π
            · refine ⟨{0}, by simp, fun mid hm => ?_⟩
              simp only [mem_singleton] at hm; subst hm
              refine ⟨by positivity, fun hi hhi' => ?_⟩
              have h := hval 0 hgpos hi hhi'
              simp only [mul_zero, add_zero, ↓reduceIte] at h
              rw [h]; exact hpar
            · refine ⟨{g}, by simp, fun mid hm => ?_⟩
              simp only [mem_singleton] at hm; subst hm
              refine ⟨by rw [pow_two]; exact Nat.lt_mul_of_one_lt_right hgpos (by omega), fun hi hhi' => ?_⟩
              have h := hval 1 (by omega) hi hhi'
              simp only [mul_one, zero_add, one_ne_zero, ↓reduceIte] at h
              rw [h]; omega
          · -- `i0 + 2 ≤ j0`: `p = i0`, `w = 3`, `α = g - 1` (`(g - 1) * 1 ≥ g - 1`).
            -- `d0 = 0`, `d1 = 1, d2 ∈ range (g - 1)` gives `j0 - i0` carries above `i0`.
            -- `d0 = 0`, `d1 = 0, d2 ∈ Ico 1 g` gives `j0 - i0 - 1` carries above `i0`.
            refine hbot_finish 3 (g - 1) (by omega) (by omega) (by simp) ?_
            refine hcount_bot i0 3 (g - 1) (by omega) fun lo hlo => ?_
            have hval : ∀ d1 d2, d1 < g → d2 < g → ∀ hi < g ^ (j0 + 1 - i0 - 3),
                let mid := 0 + g * (d1 + g * d2)
                let y := lo + g ^ i0 * (mid + g ^ 3 * hi)
                mid < g ^ 3 ∧
                (d1 = 1 → ∑ j ∈ Icc 1 (j0 + 1), cin g M y j =
                  (∑ j ∈ Icc 1 i0, cin g M lo j) + (j0 - i0)) ∧
                (d1 = 0 → 1 ≤ d2 → ∑ j ∈ Icc 1 (j0 + 1), cin g M y j =
                  (∑ j ∈ Icc 1 i0, cin g M lo j) + (j0 - i0 - 1)) := by
              intro d1 d2 hd1 hd2 hi hhi'
              set mid := 0 + g * (d1 + g * d2)
              have hmid_lt : mid < g ^ 3 := by
                have h1 : d1 + g * d2 < g ^ 2 := by
                  have := Nat.mul_le_mul_left g (show d2 + 1 ≤ g by omega)
                  rw [mul_add, mul_one, ← pow_two] at this; omega
                have := Nat.mul_le_mul_left g h1
                rw [← pow_succ'] at this; omega
              set y := lo + g ^ i0 * (mid + g ^ 3 * hi)
              have hdig0 : dig g y i0 = 0 := by
                have h1 : y = lo + g ^ i0 * (0 + g * (d1 + g * (d2 + g * hi))) := by
                  simp only [y, mid]; ring
                rw [h1]; exact (dig_of_split hg hlo hgpos).2.1
              have hdig1 : dig g y (i0 + 1) = d1 := by
                have hlo1 : lo < g ^ (i0 + 1) := lt_of_lt_of_le hlo (Nat.pow_le_pow_right hgpos (by omega))
                have h1 : y = (lo + g ^ i0 * 0) + g ^ (i0 + 1) * (d1 + g * (d2 + g * hi)) := by
                  simp only [y, mid, pow_succ]; ring
                rw [h1]; exact (dig_of_split hg (by simpa using hlo1) hd1).2.1
              have hdig2 : dig g y (i0 + 2) = d2 := by
                have hlo2 : lo + g ^ i0 * (0 + g * d1) < g ^ (i0 + 2) := by
                  have h1 : 0 + g * d1 < g ^ 2 := by
                    have := Nat.mul_le_mul_left g hd1
                    rw [← pow_two] at this; omega
                  have := Nat.mul_le_mul_left (g ^ i0) (show 0 + g * d1 + 1 ≤ g ^ 2 by omega)
                  rw [mul_add, mul_one, ← pow_add] at this; omega
                have h1 : y = (lo + g ^ i0 * (0 + g * d1)) + g ^ (i0 + 2) * (d2 + g * hi) := by
                  simp only [y, mid, pow_add, pow_two]; ring
                rw [h1]; exact (dig_of_split hg hlo2 hd2).2.1
              have hdisj : Disjoint (Icc 1 i0) (Icc (i0 + 1) (j0 + 1)) := by
                rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Icc] at h1 h2; omega
              have hunion : Icc 1 i0 ∪ Icc (i0 + 1) (j0 + 1) = Icc 1 (j0 + 1) := by
                ext j; simp only [mem_union, mem_Icc]; omega
              have hlo_eq : ∑ j ∈ Icc 1 i0, cin g M y j = ∑ j ∈ Icc 1 i0, cin g M lo j :=
                Finset.sum_congr rfl fun j hj => hcin_lo i0 lo _ j hlo (mem_Icc.1 hj).2
              have hc1 : cin g M y (i0 + 1) = 0 := by
                rw [cin_succ hg, hdig0, hcin_lo i0 lo _ i0 hlo le_rfl]
                have : cin g M lo i0 ≤ 1 := by unfold cin; split_ifs <;> omega
                rw [if_neg (by omega)]
              refine ⟨hmid_lt, fun hd1_1 => ?_, fun hd1_0 hd2_1 => ?_⟩
              · rw [← hunion, Finset.sum_union hdisj, hlo_eq]
                have hc2 : cin g M y (i0 + 2) = 1 := by
                  rw [cin_succ hg, hdig1, hd1_1, hc1, hi0_zero (i0 + 1) (by omega) (by omega)]
                  rw [if_pos (by omega)]
                have hall1 := cin_one_above_of_all_zero hg (fun j h1 h2 => hi0_zero j (by omega) (by omega)) hc2
                have hI : Icc (i0 + 1) (j0 + 1) = insert (i0 + 1) (Icc (i0 + 2) (j0 + 1)) := by
                  ext j; simp only [mem_Icc, mem_insert]; omega
                rw [hI, Finset.sum_insert (by simp), hc1, zero_add,
                  Finset.sum_congr rfl (fun j hj => hall1 j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2),
                  Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
                congr 1; omega
              · rw [← hunion, Finset.sum_union hdisj, hlo_eq]
                have hc2 : cin g M y (i0 + 2) = 0 := by
                  rw [cin_succ hg, hdig1, hd1_0, hc1, hi0_zero (i0 + 1) (by omega) (by omega)]
                  rw [if_neg (by omega)]
                have hc3 : cin g M y (i0 + 3) = 1 := by
                  rw [cin_succ hg, hdig2, hc2, hi0_zero (i0 + 2) (by omega) (by omega)]
                  rw [if_pos (by omega)]
                have hall1 := cin_one_above_of_all_zero hg (fun j h1 h2 => hi0_zero j (by omega) (by omega)) hc3
                have hI : Icc (i0 + 1) (j0 + 1) = insert (i0 + 1) (insert (i0 + 2) (Icc (i0 + 3) (j0 + 1))) := by
                  ext j; simp only [mem_Icc, mem_insert]; omega
                rw [hI, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hc1, hc2, zero_add, zero_add,
                  Finset.sum_congr rfl (fun j hj => hall1 j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2),
                  Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
                congr 1; omega
            by_cases hpar : ((∑ j ∈ Icc 1 i0, cin g M lo j) + (j0 - i0)) % 2 = π
            · refine ⟨(range (g - 1)).image (fun d2 => 0 + g * (1 + g * d2)), ?_, fun mid hm => ?_⟩
              · rw [Finset.card_image_of_injective _ (fun a b hab => by
                  simp only [zero_add] at hab
                  have h2 := Nat.eq_of_mul_eq_mul_left hgpos hab
                  have h3 : g * a = g * b := by omega
                  exact Nat.eq_of_mul_eq_mul_left hgpos h3), card_range]
              · rcases mem_image.1 hm with ⟨d2, hd2, rfl⟩
                have hd2' := mem_range.1 hd2
                have h := hval 1 d2 (by omega) (by omega)
                refine ⟨(h 0 (pow_pos hgpos _)).1, fun hi hhi' => ?_⟩
                rw [(h hi hhi').2.1 rfl]; exact hpar
            · refine ⟨(range (g - 1)).image (fun d2 => 0 + g * (0 + g * (d2 + 1))), ?_, fun mid hm => ?_⟩
              · rw [Finset.card_image_of_injective _ (fun a b hab => by
                  simp only [zero_add] at hab
                  have h2 := Nat.eq_of_mul_eq_mul_left hgpos hab
                  have h3 := Nat.eq_of_mul_eq_mul_left hgpos h2
                  omega), card_range]
              · rcases mem_image.1 hm with ⟨d2, hd2, rfl⟩
                have hd2' := mem_range.1 hd2
                have h := hval 0 (d2 + 1) hgpos (by omega)
                refine ⟨(h 0 (pow_pos hgpos _)).1, fun hi hhi' => ?_⟩
                rw [(h hi hhi').2.2 rfl (by omega)]; omega
        · -- `S_pos` is empty: `dig g M j = 0` for all `j ≤ j0` (`j0 ≥ 1`).
          have hall0 : ∀ j, j ≤ j0 → dig g M j = 0 := by
            intro j hj
            by_cases hjeq : j = j0
            · subst hjeq; exact hj0_zero
            · by_contra hne
              exact hSpos ⟨j, mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩⟩
          -- `p = 0`, `w = 2`, `α = 1` (`1 * g ≥ g - 1`)!
          -- `mid = 1` (`d0 = 1, d1 = 0`) gives `cin 1 = 1`, hence all `cin 1..j0+1 = 1` (sum = `j0 + 1`).
          -- `mid = g` (`d0 = 0, d1 = 1`) gives `cin 1 = 0`, `cin 2 = 1`, hence `cin 2..j0+1 = 1` (sum = `j0`).
          refine hbot_finish 2 1 (by omega) (by omega) (by simp; omega) ?_
          refine hcount_bot 0 2 1 (by omega) fun lo hlo => ?_
          have hlo0 : lo = 0 := by simp at hlo; exact hlo
          subst hlo0
          have hval : ∀ d0 d1, d0 < g → d1 < g → ∀ hi < g ^ (j0 + 1 - 0 - 2),
              let y := 0 + g ^ 0 * ((d0 + g * d1) + g ^ 2 * hi)
              (d0 = 1 → ∑ j ∈ Icc 1 (j0 + 1), cin g M y j = j0 + 1) ∧
              (d0 = 0 → d1 = 1 → ∑ j ∈ Icc 1 (j0 + 1), cin g M y j = j0) := by
            intro d0 d1 hd0 hd1 hi hhi'
            set y := 0 + g ^ 0 * ((d0 + g * d1) + g ^ 2 * hi)
            have hdig0 : dig g y 0 = d0 := by
              have h1 : y = 0 + g ^ 0 * (d0 + g * (d1 + g * hi)) := by simp only [y, pow_two]; ring
              rw [h1]; exact (dig_of_split hg (by simp) hd0).2.1
            have hdig1 : dig g y 1 = d1 := by
              have h1 : y = d0 + g ^ 1 * (d1 + g * hi) := by simp only [y, pow_zero, pow_one, pow_two]; ring
              rw [h1]; exact (dig_of_split hg (by simpa using hd0) hd1).2.1
            refine ⟨fun hd0_1 => ?_, fun hd0_0 hd1_1 => ?_⟩
            · have hc1 : cin g M y 1 = 1 := by
                rw [cin_succ hg, cin_zero, hdig0, hd0_1, hall0 0 (by omega)]; rw [if_pos (by omega)]
              have h1s := cin_one_above_of_all_zero hg (fun j _ h2 => hall0 j (by omega)) hc1
              rw [Finset.sum_congr rfl (fun j hj => h1s j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2),
                Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; omega
            · have hc1 : cin g M y 1 = 0 := by
                rw [cin_succ hg, cin_zero, hdig0, hd0_0, hall0 0 (by omega)]; rw [if_neg (by omega)]
              have hc2 : cin g M y 2 = 1 := by
                rw [cin_succ hg, hdig1, hd1_1, hc1, hall0 1 (by omega)]; rw [if_pos (by omega)]
              have h1s := cin_one_above_of_all_zero hg (fun j _ h2 => hall0 j (by omega)) hc2
              have hI : Icc 1 (j0 + 1) = insert 1 (Icc 2 (j0 + 1)) := by
                ext j; simp only [mem_Icc, mem_insert]; omega
              rw [hI, Finset.sum_insert (by simp), hc1, zero_add,
                Finset.sum_congr rfl (fun j hj => h1s j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2),
                Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; omega
          by_cases hpar : (j0 + 1) % 2 = π
          · refine ⟨{1}, by simp, fun mid hm => ?_⟩
            simp only [mem_singleton] at hm; subst hm
            refine ⟨by have : 1 < g ^ 2 := by nlinarith; exact this, fun hi hhi' => ?_⟩
            have h := (hval 1 0 (by omega) hgpos hi hhi').1 rfl
            simp only [mul_zero, add_zero] at h
            rw [h]; exact hpar
          · refine ⟨{g}, by simp, fun mid hm => ?_⟩
            simp only [mem_singleton] at hm; subst hm
            refine ⟨by rw [pow_two]; exact Nat.lt_mul_of_one_lt_right hgpos (by omega), fun hi hhi' => ?_⟩
            have h := (hval 0 1 hgpos (by omega) hi hhi').2 rfl rfl
            simp only [mul_one, zero_add] at h
            rw [h]; omega
      -- Now lift `hbot` from `j0 + 1` digits to `k` digits!
      by_cases hj0_eq : j0 = k - 1
      · have hjk : j0 + 1 = k := by omega
        rw [hjk] at hbot
        have heq : ((range (g ^ k)).filter (fun y => (∑ j ∈ Icc 1 k, cin g M y j) % 2 = π)) =
            ((range (g ^ k)).filter (fun x => cg g x (M - x) 0 % 2 = π)) := by
          refine Finset.filter_congr fun x hx => ?_
          rw [hcg x (mem_range.1 hx)]
        rw [heq] at hbot
        calc (g - 1) ^ 2 * g ^ k
            = (g - 1) * ((g - 1) * g ^ k) := by ring
          _ ≤ g * (((range (g ^ k)).filter (fun x => cg g x (M - x) 0 % 2 = π)).card * g ^ 3) :=
              Nat.mul_le_mul (by omega) hbot
          _ = ((range (g ^ k)).filter (fun x => cg g x (M - x) 0 % 2 = π)).card * g ^ 4 := by ring
      · have hj0_k2 : j0 + 1 = k - 1 := by omega
        rw [hj0_k2] at hbot
        let Y := (range (g ^ (k - 1))).filter
          (fun y => (∑ j ∈ Icc 1 (k - 1), cin g M y j) % 2 = π)
        let S := Y ×ˢ range (g - 1)
        have hS_le : S.card ≤ ((range (g ^ k)).filter (fun x => cg g x (M - x) 0 % 2 = π)).card := by
          refine card_filter_ge_of_inj (fun p : ℕ × ℕ => p.1 + g ^ (k - 1) * p.2) ?_ ?_
          · intro ⟨y, d⟩ hp
            simp only [S, mem_product, Y, mem_filter, mem_range] at hp
            obtain ⟨⟨hy_lt, hy_par⟩, hd_lt⟩ := hp
            have hx_lt : y + g ^ (k - 1) * d < g ^ k := by
              have := Nat.mul_le_mul_left (g ^ (k - 1)) (show d + 1 ≤ g by omega)
              rw [mul_add, mul_one, ← pow_succ, Nat.sub_add_cancel (by omega)] at this; omega
            refine ⟨hx_lt, ?_⟩
            rw [hcg _ hx_lt, hsum_split (k - 1) (by omega)]
            have hlo_eq : ∑ j ∈ Icc 1 (k - 1), cin g M (y + g ^ (k - 1) * d) j =
                ∑ j ∈ Icc 1 (k - 1), cin g M y j :=
              Finset.sum_congr rfl fun j hj => hcin_lo (k - 1) y d j hy_lt (mem_Icc.1 hj).2
            have hI : Icc (k - 1 + 1) k = {k} := by ext j; simp only [mem_Icc, mem_singleton]; omega
            have hck : cin g M (y + g ^ (k - 1) * d) k = 0 := by
              rw [show k = (k - 1) + 1 by omega, cin_succ hg,
                hj0_hi (k - 1) (by omega) (by omega),
                hcin_lo (k - 1) y d (k - 1) hy_lt le_rfl]
              have hdig : dig g (y + g ^ (k - 1) * d) (k - 1) = d := by
                have := (dig_of_split hg (p := k - 1) (lo := y) (d := d) (hi := 0) hy_lt (by omega)).2.1
                simpa using this
              rw [hdig]
              have : cin g M y (k - 1) ≤ 1 := by unfold cin; split_ifs <;> omega
              rw [if_neg (by omega)]
            rw [hlo_eq, hI, Finset.sum_singleton, hck, add_zero]
            exact hy_par
          · intro ⟨y1, d1⟩ h1 ⟨y2, d2⟩ h2 heq
            simp only [S, mem_product, Y, mem_filter, mem_range] at h1 h2
            have hgp := pow_pos hgpos (k - 1)
            have hy : y1 = y2 := by
              have := congrArg (· % g ^ (k - 1)) heq
              simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1.1.1, Nat.mod_eq_of_lt h2.1.1] using this
            subst hy
            have hd : g ^ (k - 1) * d1 = g ^ (k - 1) * d2 := by omega
            exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hgp hd)
        have hS_card : S.card = Y.card * (g - 1) := by simp [S, card_product, card_range]
        calc (g - 1) ^ 2 * g ^ k
            = (g - 1) * ((g - 1) * g ^ (k - 1)) * g := by
                have : g ^ k = g ^ (k - 1) * g := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
                rw [this]; ring
          _ ≤ (g - 1) * (Y.card * g ^ 3) * g :=
              Nat.mul_le_mul_right g (Nat.mul_le_mul_left (g - 1) hbot)
          _ = (Y.card * (g - 1)) * g ^ 4 := by ring
          _ ≤ ((range (g ^ k)).filter (fun x => cg g x (M - x) 0 % 2 = π)).card * g ^ 4 :=
              Nat.mul_le_mul_right _ (hS_card ▸ hS_le)

/-! ## Part 2: Models `S₂`, `S̃₂(n)`, `Z^{sq}_g(n)`, and Proposition `prop:bgr-sq-cex` -/

/-- `X_{S₂}`: residues not divisible by `p²` for any prime `p ∣ g`. -/
def S2X (g : ℕ) : Set ℕ := {w | ∀ p : ℕ, p.Prime → p ∣ g → ¬ p ^ 2 ∣ w}

/-- `R_{S₂}`: residues mod `g - 1` not divisible by `q²` for any prime `q` with `q² ∣ g - 1`. -/
def S2R (g : ℕ) : Set ℤ := {a | ∀ q : ℕ, q.Prime → q ^ 2 ∣ g - 1 → ¬ ((q ^ 2 : ℕ) : ℤ) ∣ a}

/-- The model `S₂` (D9 §2, before Conjecture L). -/
def S2 (g : ℕ) : AdmData := ⟨2, S2X g, S2X g, S2R g⟩

/-- `R_{S̃₂}(n)`: `R_{S₂}` restricted to odd classes when `g ≡ 3 (mod 4)` and `n ≡ 2 (mod 4)`. -/
def S2TildeR (g n : ℕ) : Set ℤ :=
  if g % 4 = 3 ∧ n % 4 = 2 then {a | a ∈ S2R g ∧ a % 2 = 1} else S2R g

/-- The model `S̃₂(n)` (D9 §2 & §4.18). -/
def S2Tilde (g n : ℕ) : AdmData := ⟨2, S2X g, S2X g, S2TildeR g n⟩

/-- `Z^{sq}_g(n)`: number of `1 ≤ u < n` with `s_g(u) = s_g(n - u)` and `p² ∤ u, p² ∤ n - u`
for every prime `p ∣ g(g - 1)`. -/
noncomputable def Zsq (g n : ℕ) : ℕ := by
  classical
  exact ((Ioo 0 n).filter (fun u => sg g u = sg g (n - u) ∧
    ∀ p : ℕ, p.Prime → p ∣ g * (g - 1) → ¬ p ^ 2 ∣ u ∧ ¬ p ^ 2 ∣ (n - u))).card

/-- Decidable version of `Zsq` for kernel `decide` checks on concrete `(g, n)`. -/
def ZsqDec (g n : ℕ) : ℕ :=
  ((Ioo 0 n).filter (fun u => sg g u = sg g (n - u) ∧
    ∀ p ∈ (range (g * (g - 1) + 1)).filter Nat.Prime,
      p ∣ g * (g - 1) → ¬ p ^ 2 ∣ u ∧ ¬ p ^ 2 ∣ (n - u))).card

lemma Zsq_eq_ZsqDec {g : ℕ} (hg : 2 ≤ g) (n : ℕ) : Zsq g n = ZsqDec g n := by
  classical
  unfold Zsq ZsqDec
  congr 1; ext u
  simp only [mem_filter, mem_Ioo, mem_range]
  have hGpos : 0 < g * (g - 1) := Nat.mul_pos (by omega) (by omega)
  constructor
  · rintro ⟨hu, hs, hall⟩
    exact ⟨hu, hs, fun p hp hdvd => hall p hp.2 hdvd⟩
  · rintro ⟨hu, hs, hall⟩
    exact ⟨hu, hs, fun p hp hdvd => hall p ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hGpos hdvd), hp⟩ hdvd⟩

/-- **Proposition `prop:bgr-sq-cex`** (D9 §4.18):
If `g ≡ 3 (mod 4)` is not squarefree (least such `g` is `27`), `1 ≤ d ≤ g - 1` with `d ≡ 2 (mod 4)`
and `q² ∤ d` for every prime `q` with `q² ∣ g - 1`, and `K ≥ 1` is odd, then for `n = d g^K`:
(i) `Sol_{S₂}(n) ≠ ∅`;
(ii) `Z^{sq}_g(n) = 0`, and in particular no squarefree `a, b ≥ 1` have `a + b = n` and
`s_g(a) = s_g(b)`. -/
theorem prop_bgr_sq_cex {g d K : ℕ} (hg4 : g % 4 = 3) (hnsq : ¬ Squarefree g)
    (hd1 : 1 ≤ d) (hd2 : d ≤ g - 1) (hd4 : d % 4 = 2)
    (hdq : ∀ q : ℕ, q.Prime → q ^ 2 ∣ g - 1 → ¬ q ^ 2 ∣ d)
    (hK1 : 1 ≤ K) (hKodd : K % 2 = 1) :
    (Sol g (S2 g) (d * g ^ K)).Nonempty ∧
    Zsq g (d * g ^ K) = 0 ∧
    ¬ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Squarefree a ∧ Squarefree b ∧ a + b = d * g ^ K ∧
      sg g a = sg g b := by
  have hg3 : 3 ≤ g := by omega
  have hg2 : 2 ≤ g := by omega
  -- `g` not squarefree gives a prime `p₀` with `p₀^2 ∣ g`
  have hp0_ex : ∃ p0 : ℕ, p0.Prime ∧ p0 ^ 2 ∣ g := by
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    rcases hnsq with ⟨p0, hp0, hdvd⟩
    exact ⟨p0, hp0, by simpa [sq] using hdvd⟩
  -- Helper: `S = d/2 + (g-1)/2 * K` lies in `S2R g`
  have hS_mem : ∀ S : ℕ, 2 * S = d + (g - 1) * K → ((S : ℤ) % ((g : ℤ) - 1)) ∈ S2R g := by
    intro S h2S q hq hq2 hdvd
    have hq_odd : q ≠ 2 := by
      rintro rfl; norm_num at hq2; omega
    have hq2_div_half : q ^ 2 ∣ (g - 1) / 2 := by
      have hcop : Nat.Coprime (q ^ 2) 2 :=
        (Nat.coprime_two_right.2 (hq.odd_of_ne_two hq_odd)).pow_left 2
      have hmul : q ^ 2 ∣ 2 * ((g - 1) / 2) := by
        rw [show 2 * ((g - 1) / 2) = g - 1 by omega]; exact hq2
      exact hcop.dvd_of_dvd_mul_left hmul
    have hq2_Z : ((q ^ 2 : ℕ) : ℤ) ∣ ((g : ℤ) - 1) := by
      have : ((g : ℤ) - 1) = ((g - 1 : ℕ) : ℤ) := by omega
      rw [this]; exact_mod_cast hq2
    have hq2_S : ((q ^ 2 : ℕ) : ℤ) ∣ (S : ℤ) := by
      have hrem : (S : ℤ) = ((g : ℤ) - 1) * ((S : ℤ) / ((g : ℤ) - 1)) + (S : ℤ) % ((g : ℤ) - 1) :=
        (Int.ediv_add_emod _ _).symm
      rw [hrem]; exact dvd_add (dvd_mul_of_dvd_left hq2_Z _) hdvd
    have hq2_S_nat : q ^ 2 ∣ S := by exact_mod_cast hq2_S
    have h2S' : S = d / 2 + ((g - 1) / 2) * K := by omega
    have hq2_d2 : q ^ 2 ∣ d / 2 := by
      have h1 : q ^ 2 ∣ ((g - 1) / 2) * K := dvd_mul_of_dvd_left hq2_div_half K
      have h2 : d / 2 = S - ((g - 1) / 2) * K := by omega
      rw [h2]; exact Nat.dvd_sub hq2_S_nat h1
    have hq2_d : q ^ 2 ∣ d := by
      rw [show d = 2 * (d / 2) by omega]; exact dvd_mul_of_dvd_right hq2_d2 2
    exact hdq q hq hq2 hq2_d
  -- Helper: any `w` with `Nat.Coprime w g` lies in `S2X g`
  have hcop_S2X : ∀ w, Nat.Coprime w g → w ∈ S2X g := by
    intro w hcop p hp hpg hp2
    have hpw : p ∣ w := dvd_trans (dvd_pow_self p (by norm_num)) hp2
    have := Nat.dvd_gcd hpw hpg
    rw [hcop.gcd_eq_one] at this
    exact absurd (Nat.le_of_dvd one_pos this) (by have := hp.two_le; omega)
  -- Helper: `(g + 1) / 2` and `(g - 1) / 2` are coprime to `g`
  have hcop_gp : Nat.Coprime ((g + 1) / 2) g := by
    have h2 : 2 * ((g + 1) / 2) = g + 1 := by omega
    have hcop1 : Nat.Coprime (2 * ((g + 1) / 2)) g := by rw [h2]; simp
    exact hcop1.coprime_mul_left_right
  have hcop_gm : Nat.Coprime ((g - 1) / 2) g := by
    have h2 : 2 * ((g - 1) / 2) = g - 1 := by omega
    have hcop1 : Nat.Coprime (2 * ((g - 1) / 2)) g := by
      rw [h2]; exact (D9.coprime_g_pred hg2).symm
    exact hcop1.coprime_mul_left_right
  -- Part (i): `Sol g (S2 g) (d * g^K)` is nonempty
  have hpart1 : (Sol g (S2 g) (d * g ^ K)).Nonempty := by
    by_cases hK : K = 1
    · subst hK
      set a := (d - 2) / 2 * g + (g + 1) / 2
      set b := d / 2 * g + (g - 1) / 2
      have hab : a + b = d * g ^ 1 := by
        simp only [a, b, pow_one]
        have h1 : (d - 2) / 2 + d / 2 = d - 1 := by omega
        have h2 : (g + 1) / 2 + (g - 1) / 2 = g := by omega
        calc (d - 2) / 2 * g + (g + 1) / 2 + (d / 2 * g + (g - 1) / 2)
            = ((d - 2) / 2 + d / 2) * g + ((g + 1) / 2 + (g - 1) / 2) := by ring
          _ = (d - 1) * g + g := by rw [h1, h2]
          _ = d * g := by cases d <;> [omega; simp [Nat.succ_mul]]
      have hsa : sg g a = (d - 2) / 2 + (g + 1) / 2 := by
        rw [show a = (g + 1) / 2 + g * ((d - 2) / 2) by simp only [a]; ring,
          sg_step hg2 (by omega), sg_lt hg2 (by omega)]; ring
      have hsb : sg g b = d / 2 + (g - 1) / 2 := by
        rw [show b = (g - 1) / 2 + g * (d / 2) by simp only [b]; ring,
          sg_step hg2 (by omega), sg_lt hg2 (by omega)]; ring
      have hseq : sg g a = sg g b := by rw [hsa, hsb]; omega
      have ha_lt : a < g ^ 2 := by
        rw [pow_two]
        have : ((d - 2) / 2 + 1) * g ≤ g * g := Nat.mul_le_mul_right g (by omega)
        rw [add_mul, one_mul] at this; omega
      have hb_lt : b < g ^ 2 := by
        rw [pow_two]
        have : (d / 2 + 1) * g ≤ g * g := Nat.mul_le_mul_right g (by omega)
        rw [add_mul, one_mul] at this; omega
      have hcop_a : Nat.Coprime a g := by
        rw [show a = (g + 1) / 2 + (d - 2) / 2 * g by simp only [a]; ring]
        exact (Nat.coprime_add_mul_right_left _ _ _).2 hcop_gp
      have hcop_b : Nat.Coprime b g := by
        rw [show b = (g - 1) / 2 + d / 2 * g by simp only [b]; ring]
        exact (Nat.coprime_add_mul_right_left _ _ _).2 hcop_gm
      refine ⟨(a, b), hab, hseq, ?_, ?_, ?_⟩
      · show a % g ^ 2 ∈ S2X g; rw [Nat.mod_eq_of_lt ha_lt]; exact hcop_S2X a hcop_a
      · show b % g ^ 2 ∈ S2X g; rw [Nat.mod_eq_of_lt hb_lt]; exact hcop_S2X b hcop_b
      · show (sg g a : ℤ) % ((g : ℤ) - 1) ∈ S2R g
        exact hS_mem (sg g a) (by rw [hsa]; omega)
    · -- `K ≥ 3`
      have hK3 : 3 ≤ K := by omega
      set u := (g - 1) / 2 * g + (g + 1) / 2
      set v := (g - 1) / 2 * g + (g - 1) / 2
      have hu_lt : u < g ^ 2 := by
        rw [pow_two]
        have : ((g - 1) / 2 + 1) * g ≤ g * g := Nat.mul_le_mul_right g (by omega)
        rw [add_mul, one_mul] at this; omega
      have hv_lt : v < g ^ 2 := by
        rw [pow_two]
        have : ((g - 1) / 2 + 1) * g ≤ g * g := Nat.mul_le_mul_right g (by omega)
        rw [add_mul, one_mul] at this; omega
      have huv : u + v = g ^ 2 := by
        simp only [u, v, pow_two]
        have h1 : (g - 1) / 2 + (g - 1) / 2 = g - 1 := by omega
        have h2 : (g + 1) / 2 + (g - 1) / 2 = g := by omega
        calc (g - 1) / 2 * g + (g + 1) / 2 + ((g - 1) / 2 * g + (g - 1) / 2)
            = ((g - 1) / 2 + (g - 1) / 2) * g + ((g + 1) / 2 + (g - 1) / 2) := by ring
          _ = (g - 1) * g + g := by rw [h1, h2]
          _ = g * g := by cases g <;> [omega; simp [Nat.succ_mul]]
      have hsu : sg g u = g := by
        rw [show u = (g + 1) / 2 + g * ((g - 1) / 2) by simp only [u]; ring,
          sg_step hg2 (by omega), sg_lt hg2 (by omega)]; omega
      have hsv : sg g v = g - 1 := by
        rw [show v = (g - 1) / 2 + g * ((g - 1) / 2) by simp only [v]; ring,
          sg_step hg2 (by omega), sg_lt hg2 (by omega)]; omega
      have hcop_u : Nat.Coprime u g := by
        rw [show u = (g + 1) / 2 + (g - 1) / 2 * g by simp only [u]; ring]
        exact (Nat.coprime_add_mul_right_left _ _ _).2 hcop_gp
      have hcop_v : Nat.Coprime v g := by
        rw [show v = (g - 1) / 2 + (g - 1) / 2 * g by simp only [v]; ring]
        exact (Nat.coprime_add_mul_right_left _ _ _).2 hcop_gm
      have hn_eq : d * g ^ K = g ^ 2 * (d * g ^ (K - 2)) := by
        rw [show g ^ K = g ^ 2 * g ^ (K - 2) by rw [← pow_add]; congr 1; omega]; ring
      have hn_mod : (d * g ^ K) % g ^ 2 = 0 := by rw [hn_eq, Nat.mul_mod_right]
      have hn_div : (d * g ^ K) / g ^ 2 = d * g ^ (K - 2) := by
        rw [hn_eq, Nat.mul_div_right _ (pow_pos (by omega) 2)]
      set M := d * g ^ (K - 2) - 1
      have hM_sp : IsSpecial g M :=
        ⟨d - 1, K - 2, by omega, by omega, by simp only [M, Nat.sub_add_cancel hd1]⟩
      have hsM : sg g M = (d - 1) + (K - 2) * (g - 1) := by
        have := sg_special hg2 (d := d - 1) (by omega) (by omega) (K - 2)
        simpa only [Nat.sub_add_cancel hd1] using this
      obtain ⟨hv0, hall⟩ := flip_a hg2 hM_sp
      rw [criterion_varpi g hg2 (S2 g) (d * g ^ K)]
      refine ⟨u, v, 1, 0, hcop_S2X u hcop_u, hcop_S2X v hcop_v, hu_lt, hv_lt, le_rfl, ?_, ?_,
        Nat.zero_le 1, ?_, ?_, _, hv0, by simp [cnum], ?_⟩
      · rw [hn_div]; exact Nat.mul_pos hd1 (pow_pos (by omega) (K - 2))
      · rw [hn_mod]; simp [huv]
      · rw [hn_div, hsu, hsv, hsM]
        have h1 : (K - 2) * (g - 1) % 2 = 0 := by
          rw [Nat.mul_mod, show (g - 1) % 2 = 0 by omega]; simp
        omega
      · rw [hn_div, hsu, hsv, hsM]
        set S := g + (d - 1 + (K - 2) * (g - 1) - 1) / 2
        have hcast : ((g : ℤ) + (((d - 1 + (K - 2) * (g - 1) : ℕ) : ℤ) + ((g : ℤ) - 1) * (0 : ℕ) -
            ((g : ℤ) - ((g - 1 : ℕ) : ℤ))) / 2) = (S : ℤ) := by
          have h1 : (K - 2) * (g - 1) % 2 = 0 := by
            rw [Nat.mul_mod, show (g - 1) % 2 = 0 by omega]; simp
          have h2 : 1 ≤ d - 1 + (K - 2) * (g - 1) := by omega
          simp only [S]; omega
        rw [hcast]
        refine hS_mem S ?_
        have h1 : (K - 2) * (g - 1) % 2 = 0 := by
          rw [Nat.mul_mod, show (g - 1) % 2 = 0 by omega]; simp
        have h2 : (K - 2) * (g - 1) + 2 * (g - 1) = (g - 1) * K := by
          have : K - 2 + 2 = K := by omega
          calc (K - 2) * (g - 1) + 2 * (g - 1) = (K - 2 + 2) * (g - 1) := by ring
            _ = K * (g - 1) := by rw [this]
            _ = (g - 1) * K := by ring
        omega
      · rw [hn_div, (hall _ hv0).2, hsu, hsv, hsM]
        have h1 : 1 ≤ (K - 2) * (g - 1) := Nat.mul_pos (by omega) (by omega)
        have : |(g : ℤ) - ((g - 1 : ℕ) : ℤ)| = 1 := by omega
        rw [this]; omega
  -- Part (ii): `Zsq g (d * g^K) = 0`
  have hno_u : ∀ u, 1 ≤ u → u < d * g ^ K → sg g u = sg g (d * g ^ K - u) →
      (∀ p : ℕ, p.Prime → p ∣ g * (g - 1) → ¬ p ^ 2 ∣ u ∧ ¬ p ^ 2 ∣ (d * g ^ K - u)) → False := by
    intro u hu1 hult hs hall
    rcases hp0_ex with ⟨p0, hp0, hp02⟩
    have hp0G : p0 ∣ g * (g - 1) := dvd_mul_of_dvd_left (dvd_trans (dvd_pow_self p0 (by norm_num)) hp02) _
    have hu_mod_ne : u % g ≠ 0 := by
      intro h0
      have hgu : g ∣ u := Nat.dvd_of_mod_eq_zero h0
      exact (hall p0 hp0 hp0G).1 (dvd_trans hp02 hgu)
    -- Every `j ∈ Icc 1 K` has `n % g^j = 0 < u % g^j`
    have hlt_pow : d * g ^ K < g ^ (K + 1) := by
      rw [pow_succ', mul_comm d]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega) K)
    have hcg_eq : cg g u (d * g ^ K - u) 0 = K := by
      rw [cg_eq_sum_carryIn hg2 K (d * g ^ K) 0 u (by omega) (by omega) hlt_pow]
      have hterm : ∀ j ∈ Icc 1 K, (if (d * g ^ K) % g ^ j < u % g ^ j + 0 then 1 else 0) = 1 := by
        intro j hj
        have h1 : g ^ j ∣ d * g ^ K := dvd_mul_of_dvd_right (pow_dvd_pow g (mem_Icc.1 hj).2) d
        rw [Nat.mod_eq_zero_of_dvd h1, add_zero]
        have hu_pos : 0 < u % g ^ j := by
          by_contra h0; push Not at h0
          have h0' : u % g ^ j = 0 := by omega
          have hgj : g ∣ g ^ j := dvd_pow_self g (by have := (mem_Icc.1 hj).1; omega)
          have hgu : g ∣ u := dvd_trans hgj (Nat.dvd_of_mod_eq_zero h0')
          exact hu_mod_ne (Nat.mod_eq_zero_of_dvd hgu)
        rw [if_pos hu_pos]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; omega
    have hs_n : sg g (d * g ^ K) = d := by
      rw [show d * g ^ K = 0 + g ^ K * d by ring, sg_split hg2 K 0 d (pow_pos (by omega) K),
        sg_zero, zero_add, sg_lt hg2 (by omega)]
    have hid := sg_add_carries hg2 (d * g ^ K) u (d * g ^ K - u) 0 (by omega) (by omega)
    rw [show u + (d * g ^ K - u) + 0 = d * g ^ K by omega, Nat.add_zero, hs_n, hcg_eq, ← hs] at hid
    -- `2 * sg g u = d + (g - 1) * K ≡ 2 + 2 * 1 = 0 (mod 4)`, so `sg g u` is even!
    have h4 : (d + (g - 1) * K) % 4 = 0 := by
      have : ((g - 1) * K) % 4 = 2 := by
        rw [Nat.mul_mod, show (g - 1) % 4 = 2 by omega]
        rcases Nat.mod_two_eq_zero_or_one (K / 2) with h | h <;> omega
      omega
    have hsu_even : sg g u % 2 = 0 := by omega
    have hu_even : u % 2 = 0 := by
      have := sg_mod_two_of_odd hg3 (by omega) u; omega
    have hv_even : (d * g ^ K - u) % 2 = 0 := by
      have := sg_mod_two_of_odd hg3 (by omega) (d * g ^ K - u); omega
    have hn_mod4 : (d * g ^ K) % 4 = 2 := by
      have hgK_odd : (g ^ K) % 2 = 1 := by
        rw [Nat.pow_mod, show g % 2 = 1 by omega]; simp
      have : (d * g ^ K) % 4 = (2 * (g ^ K % 4)) % 4 := by rw [Nat.mul_mod, hd4]
      rw [this]; omega
    have h2G : 2 ∣ g * (g - 1) := dvd_mul_of_dvd_right ⟨(g - 1) / 2, by omega⟩ g
    have hnot4 := hall 2 Nat.prime_two h2G
    norm_num at hnot4
    have h4u : ¬ 4 ∣ u := hnot4.1
    have h4v : ¬ 4 ∣ (d * g ^ K - u) := hnot4.2
    omega
  have hpart2 : Zsq g (d * g ^ K) = 0 := by
    classical
    unfold Zsq
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu
    simp only [mem_Ioo] at hu
    rintro ⟨hs, hall⟩
    exact hno_u u hu.1 hu.2 hs hall
  have hpart3 : ¬ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Squarefree a ∧ Squarefree b ∧
      a + b = d * g ^ K ∧ sg g a = sg g b := by
    rintro ⟨a, b, ha1, hb1, hsqa, hsqb, hab, hs⟩
    have hb_eq : b = d * g ^ K - a := by omega
    subst hb_eq
    refine hno_u a ha1 (by omega) hs fun p hp _ => ?_
    rw [Nat.squarefree_iff_prime_squarefree] at hsqa hsqb
    exact ⟨by simpa [sq] using hsqa p hp, by simpa [sq] using hsqb p hp⟩
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Concrete kernel-verified counterexample for the smallest base `g = 27`, `d = 2`, `K = 1`
(`n = 54`): `(14, 40) ∈ Sol_{S₂}(54)` while `Z^{sq}_{27}(54) = 0`. -/
theorem cex_27_54_Zsq : Zsq 27 54 = 0 := by
  rw [Zsq_eq_ZsqDec (by norm_num)]
  decide

theorem cex_27_54_sol : (14, 40) ∈ Sol 27 (S2 27) 54 := by
  refine ⟨by norm_num, by decide, ?_, ?_, ?_⟩
  · intro p hp hpg hp2
    have hple : p ≤ 27 := Nat.le_of_dvd (by norm_num) hpg
    have h14 : p ^ 2 ≤ 14 := Nat.le_of_dvd (by norm_num) hp2
    have hp3 : p ≤ 3 := by nlinarith
    have := hp.two_le
    interval_cases p <;> omega
  · intro p hp hpg hp2
    have h40 : p ^ 2 ≤ 40 := Nat.le_of_dvd (by norm_num) hp2
    have hp6 : p ≤ 6 := by nlinarith
    have := hp.two_le
    interval_cases p <;> omega
  · intro q hq hq2
    have h26 : q ^ 2 ≤ 26 := Nat.le_of_dvd (by norm_num) hq2
    have hq5 : q ≤ 5 := by nlinarith
    have := hq.two_le
    interval_cases q <;> omega

/-! ## Part 3: Theorem `thm:bgr-sq-closed` -/

/-- Elementary Estermann lemma: every integer `m ≥ 2` is a sum of two positive squarefree
integers (proved directly by the odd-prime telescoping bound `2 ∑_{p prime} 1/p² < 1`). -/
theorem exists_two_squarefree_sum {m : ℕ} (hm : 2 ≤ m) :
    ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u + v = m ∧ Squarefree u ∧ Squarefree v := by
  -- For `m ≤ 12` check by `decide` / explicit witnesses; for `m ≥ 13`, count bad `u ∈ [1, m-1]`
  -- where `p² ∣ u` or `p² ∣ m - u` for some prime `p` with `p² ≤ m`.
  -- Wait: the same counting bound works for ALL `m ≥ 2` using `⌊(m-1)/p²⌋`!
  let S := Ico 1 m
  let P := (range (m + 1)).filter Nat.Prime
  let Bad := P.biUnion fun p => S.filter (fun u => p ^ 2 ∣ u ∨ p ^ 2 ∣ (m - u))
  -- Any `u ∈ S \ Bad` gives `(u, m - u)` both squarefree!
  suffices hlt : Bad.card < S.card by
    have hne : (S \ Bad).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.card_sdiff_add_card_inter S Bad
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := Bad))
      omega
    obtain ⟨u, hu⟩ := hne
    rw [mem_sdiff] at hu
    have huS := mem_Ico.1 hu.1
    refine ⟨u, m - u, huS.1, by omega, by omega, ?_, ?_⟩
    · rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hp2
      have hple : p ≤ m := le_trans (by nlinarith [hp.two_le]) (Nat.le_of_dvd (by omega) (by simpa [sq] using hp2))
      apply hu.2
      exact mem_biUnion.2 ⟨p, mem_filter.2 ⟨mem_range.2 (by omega), hp⟩,
        mem_filter.2 ⟨hu.1, Or.inl (by simpa [sq] using hp2)⟩⟩
    · rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hp2
      have hple : p ≤ m := le_trans (by nlinarith [hp.two_le]) (Nat.le_of_dvd (by omega) (by simpa [sq] using hp2))
      apply hu.2
      exact mem_biUnion.2 ⟨p, mem_filter.2 ⟨mem_range.2 (by omega), hp⟩,
        mem_filter.2 ⟨hu.1, Or.inr (by simpa [sq] using hp2)⟩⟩
  -- Bound `Bad.card ≤ ∑_{p ∈ P} 2 * ((m - 1) / p²)`
  have hBad_le : Bad.card ≤ ∑ p ∈ P, 2 * ((m - 1) / p ^ 2) := by
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun p hp => ?_)
    have hsub : S.filter (fun u => p ^ 2 ∣ u ∨ p ^ 2 ∣ (m - u)) ⊆
        S.filter (fun u => p ^ 2 ∣ u) ∪ S.filter (fun u => p ^ 2 ∣ (m - u)) := by
      intro u hu; simp only [mem_filter, mem_union] at hu ⊢
      rcases hu.2 with h | h; exact Or.inl ⟨hu.1, h⟩; exact Or.inr ⟨hu.1, h⟩
    have hcard1 : (S.filter (fun u => p ^ 2 ∣ u)).card ≤ (m - 1) / p ^ 2 := by
      have hp2_pos : 0 < p ^ 2 := pow_pos (mem_filter.1 hp).2.pos 2
      have hsub' : S.filter (fun u => p ^ 2 ∣ u) ⊆
          (Icc 1 ((m - 1) / p ^ 2)).image (fun k => k * p ^ 2) := by
        intro u hu
        simp only [mem_filter, S, mem_Ico, mem_image, mem_Icc] at hu ⊢
        rcases hu.2 with ⟨k, rfl⟩
        refine ⟨k, ⟨?_, ?_⟩, mul_comm _ _⟩
        · by_contra h0; push Not at h0; have : k = 0 := by omega; subst this; simp at hu
        · rw [Nat.le_div_iff_mul_le hp2_pos, mul_comm]; omega
      exact le_trans (Finset.card_le_card hsub') (le_trans Finset.card_image_le (by simp))
    have hcard2 : (S.filter (fun u => p ^ 2 ∣ (m - u))).card ≤ (m - 1) / p ^ 2 := by
      have hbij : (S.filter (fun u => p ^ 2 ∣ (m - u))).card =
          (S.filter (fun u => p ^ 2 ∣ u)).card := by
        refine Finset.card_bij (fun u _ => m - u) ?_ ?_ ?_
        · intro u hu; simp only [S, mem_filter, mem_Ico] at hu ⊢; exact ⟨⟨by omega, by omega⟩, hu.2⟩
        · intro u1 h1 u2 h2 heq; simp only [S, mem_filter, mem_Ico] at h1 h2; omega
        · intro v hv; simp only [S, mem_filter, mem_Ico] at hv ⊢
          exact ⟨m - v, ⟨⟨by omega, by omega⟩, by rwa [Nat.sub_sub_self (by omega)]⟩, by omega⟩
      rw [hbij]; exact hcard1
    have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  -- Real-valued bound: `∑_{p ∈ P} 1/p² < 1/2`
  have hsum_inv : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 < 1 / 2 := by
    -- Split `P` into `{2, 3, 5, 7, 11}` and odd primes `≥ 13`
    have hP_sub : P ⊆ ({2, 3, 5, 7, 11} : Finset ℕ) ∪
        (Icc 6 (m + 1)).image (fun j => 2 * j + 1) := by
      intro p hp
      have hp' := mem_filter.1 hp
      have hpr := hp'.2
      have hpm := mem_range.1 hp'.1
      by_cases h11 : p ≤ 11
      · apply mem_union_left
        have := hpr.two_le
        interval_cases p <;> simp_all
      · apply mem_union_right
        have hodd := hpr.odd_of_ne_two (by omega)
        rcases hodd with ⟨j, rfl⟩
        exact mem_image.2 ⟨j, mem_Icc.2 ⟨by omega, by omega⟩, by ring⟩
    have hle1 : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤
        ∑ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), (1 : ℝ) / (p : ℝ) ^ 2 +
        ∑ p ∈ (Icc 6 (m + 1)).image (fun j => 2 * j + 1), (1 : ℝ) / (p : ℝ) ^ 2 := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ => by positivity)) ?_
      exact Finset.sum_union_le (fun _ => by positivity)
    have hsmall : ∑ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), (1 : ℝ) / (p : ℝ) ^ 2 < 0.44 := by
      norm_num
    have htail : ∑ p ∈ (Icc 6 (m + 1)).image (fun j => 2 * j + 1), (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 22 := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      have hterm : ∀ j ∈ Icc 6 (m + 1),
          (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 ≤
          (1 / 2 : ℝ) * (1 / (2 * (j : ℝ) - 1) - 1 / (2 * (j : ℝ) + 1)) := by
        intro j hj
        have hj6 : (6 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
        push_cast
        have h1 : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
        have h2 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by linarith
        have hdiff : (1 / 2 : ℝ) * (1 / (2 * (j : ℝ) - 1) - 1 / (2 * (j : ℝ) + 1)) =
            1 / ((2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1)) := by field_simp; ring
        rw [hdiff, one_div_le_one_div (by positivity) (by positivity)]
        nlinarith
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [← Finset.mul_sum]
      -- Telescope `∑_{j ∈ Icc 6 (m+1)} (1/(2j-1) - 1/(2j+1))`
      have htele : ∑ j ∈ Icc 6 (m + 1), (1 / (2 * (j : ℝ) - 1) - 1 / (2 * (j : ℝ) + 1)) ≤ 1 / 11 := by
        by_cases hm5 : m + 1 < 6
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
        · push Not at hm5
          have hI : Icc 6 (m + 1) = (range (m + 1 - 6 + 1)).image (fun k => 6 + k) := by
            ext j; simp only [mem_Icc, mem_image, mem_range]; constructor
            · rintro ⟨h1, h2⟩; exact ⟨j - 6, by omega, by omega⟩
            · rintro ⟨k, hk, rfl⟩; omega
          rw [hI, Finset.sum_image (fun a _ b _ h => by omega)]
          have hrew : ∀ k, (1 / (2 * ((6 + k : ℕ) : ℝ) - 1) - 1 / (2 * ((6 + k : ℕ) : ℝ) + 1)) =
              (fun i : ℕ => -1 / (2 * (i : ℝ) + 11)) (k + 1) -
              (fun i : ℕ => -1 / (2 * (i : ℝ) + 11)) k := by
            intro k; push_cast; ring
          rw [Finset.sum_congr rfl (fun k _ => hrew k),
            Finset.sum_range_sub (fun i : ℕ => -1 / (2 * (i : ℝ) + 11))]
          have hpos : (0 : ℝ) < 2 * ((m + 1 - 6 + 1 : ℕ) : ℝ) + 11 := by positivity
          have : (0 : ℝ) ≤ 1 / (2 * ((m + 1 - 6 + 1 : ℕ) : ℝ) + 11) := by positivity
          simp only [Nat.cast_zero, mul_zero, zero_add]
          linarith
      linarith
    linarith
  have hS_card : S.card = m - 1 := by simp [S]
  rw [hS_card]
  have hBad_r : (Bad.card : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have h1 : (Bad.card : ℝ) ≤ ∑ p ∈ P, (2 : ℝ) * (((m - 1) / p ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hBad_le
    have h2 : ∑ p ∈ P, (2 : ℝ) * (((m - 1) / p ^ 2 : ℕ) : ℝ) ≤
        2 * ((m - 1 : ℕ) : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      have hdiv : (((m - 1) / p ^ 2 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
        simpa [Nat.cast_pow] using (Nat.cast_div_le (m := m - 1) (n := p ^ 2) (α := ℝ))
      linarith [show 2 * ((m - 1 : ℕ) : ℝ) * (1 / (p : ℝ) ^ 2) = 2 * (((m - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) by ring]
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    nlinarith
  exact_mod_cast hBad_r

/-- Every integer `l ∈ [2, g^2 - 1]` is `u + v` with `u, v ∈ S2X g`, `u, v < g^2`. -/
lemma S2_lowPair_e0_iff {g : ℕ} (hg : 2 ≤ g) (n : ℕ) :
    (∃ u v, LowPair g (S2 g) n u v 0) ↔ 2 ≤ n % g ^ 2 := by
  have hg2 : 4 ≤ g ^ 2 := by nlinarith
  constructor
  · rintro ⟨u, v, huX, hvX, -, -, -, -, huv⟩
    simp only [S2, zero_mul, add_zero] at huX hvX huv
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (by omega : g ≠ 1)
    have hu0 : u ≠ 0 := by rintro rfl; exact huX p hp hpg (dvd_zero _)
    have hv0 : v ≠ 0 := by rintro rfl; exact hvX p hp hpg (dvd_zero _)
    omega
  · intro hl
    obtain ⟨u, v, hu1, hv1, huv, hsqu, hsqv⟩ := exists_two_squarefree_sum hl
    have hl_lt : n % g ^ 2 < g ^ 2 := Nat.mod_lt n (by positivity)
    refine ⟨u, v, ?_, ?_, by omega, by omega, by omega, by omega, by simp [S2, huv]⟩
    · intro p hp _ hp2; rw [Nat.squarefree_iff_prime_squarefree] at hsqu
      exact hsqu p hp (by simpa [sq] using hp2)
    · intro p hp _ hp2; rw [Nat.squarefree_iff_prime_squarefree] at hsqv
      exact hsqv p hp (by simpa [sq] using hp2)

/-- `w ↦ g^2 - w` preserves `S2X g` for `w < g^2`. -/
lemma S2X_sub_self {g w : ℕ} (hw : w ≤ g ^ 2) (hwX : w ∈ S2X g) : g ^ 2 - w ∈ S2X g := by
  intro p hp hpg hp2
  have hp2g : p ^ 2 ∣ g ^ 2 := pow_dvd_pow_of_dvd hpg 2
  have hpw : p ^ 2 ∣ w := by
    have := Nat.dvd_sub hp2g hp2
    rwa [Nat.sub_sub_self hw] at this
  exact hwX p hp hpg hpw

/-- Every `l ∈ [0, g^2 - 2]` with `h ≥ 1` has a low pair with `e = 1` in `S2 g`. -/
lemma S2_lowPair_e1_iff {g : ℕ} (hg : 2 ≤ g) (n : ℕ) :
    (∃ u v, LowPair g (S2 g) n u v 1) ↔ n % g ^ 2 ≤ g ^ 2 - 2 ∧ 1 ≤ n / g ^ 2 := by
  have hg2 : 4 ≤ g ^ 2 := by nlinarith
  have hl_lt : n % g ^ 2 < g ^ 2 := Nat.mod_lt n (by positivity)
  constructor
  · rintro ⟨u, v, huX, hvX, hu_lt, hv_lt, -, hh, huv⟩
    simp only [S2, one_mul] at huX hvX hu_lt hv_lt hh huv
    refine ⟨?_, hh⟩
    by_contra hgt; push Not at hgt
    have hl_eq : n % g ^ 2 = g ^ 2 - 1 := by omega
    -- Then `u + v = 2 g^2 - 1`, impossible since `u, v ≤ g^2 - 1`!
    omega
  · rintro ⟨hl_le, hh⟩
    have hm : 2 ≤ g ^ 2 - n % g ^ 2 := by omega
    obtain ⟨u', v', hu1, hv1, huv, hsqu, hsqv⟩ := exists_two_squarefree_sum hm
    have hu'_lt : u' < g ^ 2 := by omega
    have hv'_lt : v' < g ^ 2 := by omega
    have hu'X : u' ∈ S2X g := fun p hp _ hp2 => by
      rw [Nat.squarefree_iff_prime_squarefree] at hsqu; exact hsqu p hp (by simpa [sq] using hp2)
    have hv'X : v' ∈ S2X g := fun p hp _ hp2 => by
      rw [Nat.squarefree_iff_prime_squarefree] at hsqv; exact hsqv p hp (by simpa [sq] using hp2)
    refine ⟨g ^ 2 - u', g ^ 2 - v', S2X_sub_self hu'_lt.le hu'X, S2X_sub_self hv'_lt.le hv'X,
      by omega, by omega, le_rfl, hh, ?_⟩
    simp only [S2, one_mul]; omega

/-- **Theorem `thm:bgr-sq-closed`(i)** (D9 §4.18):
Every residue mod `g^2` is a sum of two elements of `S2X g`, and local admissibility for both
`S2 g` and `S2Tilde g n` is characterized explicitly. -/
theorem thm_bgr_sq_closed_i {g : ℕ} (hg : 2 ≤ g) (n : ℕ) :
    (∃ u ∈ S2X g, ∃ v ∈ S2X g, (u + v) % g ^ 2 = n % g ^ 2) ∧
    (LocAdm g (S2 g) n ↔ LocAdm g (S2Tilde g n) n) ∧
    (g % 2 = 0 → (LocAdm g (S2 g) n ↔
      ∀ q : ℕ, q.Prime → q ^ 2 ∣ g - 1 → ¬ q ^ 2 ∣ n)) ∧
    (g % 2 = 1 → (LocAdm g (S2 g) n ↔
      n % 2 = 0 ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ g - 1 → ¬ q ^ 2 ∣ n / 2) ∧
      (8 ∣ g - 1 → ¬ 4 ∣ n / 2))) := by
  have hg2 : 4 ≤ g ^ 2 := by nlinarith
  have hsum_mod : ∃ u ∈ S2X g, ∃ v ∈ S2X g, (u + v) % g ^ 2 = n % g ^ 2 := by
    by_cases h2 : 2 ≤ n % g ^ 2
    · obtain ⟨u, v, huX, hvX, -, -, -, -, huv⟩ := (S2_lowPair_e0_iff hg n).2 h2
      exact ⟨u, huX, v, hvX, by simp only [S2, zero_mul, add_zero] at huv; rw [huv, Nat.mod_mod]⟩
    · have hl : n % g ^ 2 ≤ g ^ 2 - 2 := by omega
      have h2' : 2 ≤ g ^ 2 - n % g ^ 2 := by omega
      obtain ⟨u', v', hu1, hv1, huv, hsqu, hsqv⟩ := exists_two_squarefree_sum h2'
      have hu'X : u' ∈ S2X g := fun p hp _ hp2 => by
        rw [Nat.squarefree_iff_prime_squarefree] at hsqu; exact hsqu p hp (by simpa [sq] using hp2)
      have hv'X : v' ∈ S2X g := fun p hp _ hp2 => by
        rw [Nat.squarefree_iff_prime_squarefree] at hsqv; exact hsqv p hp (by simpa [sq] using hp2)
      refine ⟨g ^ 2 - u', S2X_sub_self (by omega) hu'X, g ^ 2 - v', S2X_sub_self (by omega) hv'X, ?_⟩
      have heq : (g ^ 2 - u') + (g ^ 2 - v') = n % g ^ 2 + g ^ 2 := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_mod]
  -- CRT helper: for any `A` with `A.r = 2, A.X = S2X g, A.Y = S2X g`,
  -- `LocAdm g A n ↔ ∃ t : ℕ, (2 * t) % (g - 1) = n % (g - 1) ∧ ((t : ℤ) % ((g : ℤ) - 1)) ∈ A.R`
  have hloc_iff : ∀ R : Set ℤ,
      LocAdm g ⟨2, S2X g, S2X g, R⟩ n ↔
      ∃ t : ℕ, (2 * t) % (g - 1) = n % (g - 1) ∧ ((t : ℤ) % ((g : ℤ) - 1)) ∈ R := by
    intro R
    constructor
    · rintro ⟨a, b, hab, -, -, hmod, hR⟩
      refine ⟨a, ?_, hR⟩
      have hdvd : g - 1 ∣ g ^ 2 * (g - 1) := dvd_mul_left _ _
      have hab1 : (a + b) % (g - 1) = n % (g - 1) := by
        have := congrArg (· % (g - 1)) hab
        simpa [Nat.mod_mod_of_dvd _ hdvd] using this
      rw [← hab1, two_mul, Nat.add_mod, hmod, ← Nat.add_mod]
    · rintro ⟨t, ht, hR⟩
      obtain ⟨u, huX, v, hvX, huv⟩ := hsum_mod
      have hcop := D9.coprime_pow_pred hg 2
      -- CRT for `a ≡ u (mod g^2), a ≡ t (mod g-1)` and `b ≡ v (mod g^2), b ≡ t (mod g-1)`
      obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder hcop u t
      obtain ⟨b, hb1, hb2⟩ := Nat.chineseRemainder hcop v t
      refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
      · show (a + b) % (g ^ 2 * (g - 1)) = n % (g ^ 2 * (g - 1))
        apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).1
        constructor
        · change (a + b) % g ^ 2 = n % g ^ 2
          rw [Nat.add_mod, ha1, hb1, ← Nat.add_mod, huv]
        · change (a + b) % (g - 1) = n % (g - 1)
          rw [Nat.add_mod, ha2, hb2, ← Nat.add_mod, ← two_mul, ht]
      · show a % g ^ 2 ∈ S2X g
        have h1 : a % g ^ 2 = u % g ^ 2 := ha1
        rw [h1]
        intro p hp hpg hp2
        have hp2g : p ^ 2 ∣ g ^ 2 := pow_dvd_pow_of_dvd hpg 2
        have hpu : p ^ 2 ∣ u := by
          have := Nat.mod_add_div u (g ^ 2)
          rw [← this]; exact dvd_add hp2 (dvd_mul_of_dvd_left hp2g _)
        exact huX p hp hpg hpu
      · show b % g ^ 2 ∈ S2X g
        have h1 : b % g ^ 2 = v % g ^ 2 := hb1
        rw [h1]
        intro p hp hpg hp2
        have hp2g : p ^ 2 ∣ g ^ 2 := pow_dvd_pow_of_dvd hpg 2
        have hpv : p ^ 2 ∣ v := by
          have := Nat.mod_add_div v (g ^ 2)
          rw [← this]; exact dvd_add hp2 (dvd_mul_of_dvd_left hp2g _)
        exact hvX p hp hpg hpv
      · show a % (g - 1) = b % (g - 1); rw [ha2, hb2]
      · show ((a : ℤ) % ((g : ℤ) - 1)) ∈ R
        have hcast : ((a : ℤ) % ((g : ℤ) - 1)) = ((t : ℤ) % ((g : ℤ) - 1)) := by
          have hq : ((g : ℤ) - 1) = ((g - 1 : ℕ) : ℤ) := by omega
          rw [hq]; exact_mod_cast ha2
        rw [hcast]; exact hR
  -- Characterization of `LocAdm g (S2 g) n` for even `g`
  have heven : g % 2 = 0 → (LocAdm g (S2 g) n ↔ ∀ q : ℕ, q.Prime → q ^ 2 ∣ g - 1 → ¬ q ^ 2 ∣ n) := by
    intro hg_ev
    rw [hloc_iff (S2R g)]
    constructor
    · rintro ⟨t, ht, htR⟩ q hq hq2 hqn
      have hq_odd : q ≠ 2 := by rintro rfl; norm_num at hq2; omega
      have hq2_2t : q ^ 2 ∣ 2 * t := by
        have h1 : (2 * t) % q ^ 2 = n % q ^ 2 := by
          have := congrArg (· % q ^ 2) ht
          simpa [Nat.mod_mod_of_dvd _ hq2] using this
        rw [Nat.mod_eq_zero_of_dvd hqn] at h1
        exact Nat.dvd_of_mod_eq_zero h1
      have hcop : Nat.Coprime (q ^ 2) 2 :=
        (Nat.coprime_two_right.2 (hq.odd_of_ne_two hq_odd)).pow_left 2
      have hq2_t : q ^ 2 ∣ t := hcop.dvd_of_dvd_mul_left hq2_2t
      have hq2_Z : ((q ^ 2 : ℕ) : ℤ) ∣ ((t : ℤ) % ((g : ℤ) - 1)) := by
        have hrem := Int.ediv_add_emod (t : ℤ) ((g : ℤ) - 1)
        have h1 : ((q ^ 2 : ℕ) : ℤ) ∣ (t : ℤ) := by exact_mod_cast hq2_t
        have h2 : ((q ^ 2 : ℕ) : ℤ) ∣ ((g : ℤ) - 1) := by
          have : ((g : ℤ) - 1) = ((g - 1 : ℕ) : ℤ) := by omega
          rw [this]; exact_mod_cast hq2
        have h3 : (t : ℤ) % ((g : ℤ) - 1) = (t : ℤ) - ((g : ℤ) - 1) * ((t : ℤ) / ((g : ℤ) - 1)) := by linarith
        rw [h3]; exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)
      exact htR q hq hq2 hq2_Z
    · intro hno
      -- Take `t = n * ((g - 1 + 1) / 2)` = `n * (g / 2)`: then `2 * t = n * g ≡ n (mod g - 1)`!
      refine ⟨n * (g / 2), ?_, ?_⟩
      · have : 2 * (n * (g / 2)) = n + n * (g - 1) := by
          have h2 : 2 * (g / 2) = g := by omega
          calc 2 * (n * (g / 2)) = n * (2 * (g / 2)) := by ring
            _ = n * g := by rw [h2]
            _ = n + n * (g - 1) := by cases g <;> [omega; simp [Nat.mul_succ]; ring]
        rw [this, Nat.add_mul_mod_self_right]
      · intro q hq hq2 hdvd
        have hq2_Z : ((q ^ 2 : ℕ) : ℤ) ∣ ((g : ℤ) - 1) := by
          have : ((g : ℤ) - 1) = ((g - 1 : ℕ) : ℤ) := by omega
          rw [this]; exact_mod_cast hq2
        have hq2_tZ : ((q ^ 2 : ℕ) : ℤ) ∣ ((n * (g / 2) : ℕ) : ℤ) := by
          have hrem := (Int.ediv_add_emod ((n * (g / 2) : ℕ) : ℤ) ((g : ℤ) - 1)).symm
          rw [hrem]; exact dvd_add (dvd_mul_of_dvd_left hq2_Z _) hdvd
        have hq2_t : q ^ 2 ∣ n * (g / 2) := by exact_mod_cast hq2_tZ
        have hq2_2t : q ^ 2 ∣ 2 * (n * (g / 2)) := dvd_mul_of_dvd_right hq2_t 2
        have h2t : 2 * (n * (g / 2)) = n + n * (g - 1) := by
          have h2 : 2 * (g / 2) = g := by omega
          calc 2 * (n * (g / 2)) = n * (2 * (g / 2)) := by ring
            _ = n * g := by rw [h2]
            _ = n + n * (g - 1) := by cases g <;> [omega; simp [Nat.mul_succ]; ring]
        rw [h2t] at hq2_2t
        have hq2_n : q ^ 2 ∣ n := (Nat.dvd_add_left (dvd_mul_of_dvd_right hq2 n)).1 hq2_2t
        exact hno q hq hq2 hq2_n
  -- Characterization of `LocAdm g (S2 g) n` for odd `g`
  have hodd : g % 2 = 1 → (LocAdm g (S2 g) n ↔
      n % 2 = 0 ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ g - 1 → ¬ q ^ 2 ∣ n / 2) ∧
      (8 ∣ g - 1 → ¬ 4 ∣ n / 2)) := by
    intro hg_odd
    rw [hloc_iff (S2R g)]
    constructor
    · rintro ⟨t, ht, htR⟩
      have h2g : 2 ∣ g - 1 := ⟨(g - 1) / 2, by omega⟩
      have hn_ev : n % 2 = 0 := by
        have := congrArg (· % 2) ht
        simp only [Nat.mod_mod_of_dvd _ h2g, Nat.mul_mod_right] at this
        omega
      refine ⟨hn_ev, ?_, ?_⟩
      · intro q hq hq2ne hq2 hq2n
        have hq2_half : q ^ 2 ∣ (g - 1) / 2 := by
          have hcop : Nat.Coprime (q ^ 2) 2 :=
            (Nat.coprime_two_right.2 (hq.odd_of_ne_two hq2ne)).pow_left 2
          exact hcop.dvd_of_dvd_mul_left (by rwa [show 2 * ((g - 1) / 2) = g - 1 by omega])
        have hmod : t % ((g - 1) / 2) = (n / 2) % ((g - 1) / 2) := by
          have h1 : (2 * t) % (2 * ((g - 1) / 2)) = (2 * (n / 2)) % (2 * ((g - 1) / 2)) := by
            rwa [show 2 * ((g - 1) / 2) = g - 1 by omega, show 2 * (n / 2) = n by omega]
          rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
          exact Nat.eq_of_mul_eq_mul_left (by norm_num) h1
        have hq2_t : q ^ 2 ∣ t := by
          have := congrArg (· % q ^ 2) hmod
          simp only [Nat.mod_mod_of_dvd _ hq2_half, Nat.mod_eq_zero_of_dvd hq2n] at this
          exact Nat.dvd_of_mod_eq_zero this
        have hq2_Z : ((q ^ 2 : ℕ) : ℤ) ∣ ((t : ℤ) % ((g : ℤ) - 1)) := by
          have h1 : ((q ^ 2 : ℕ) : ℤ) ∣ (t : ℤ) := by exact_mod_cast hq2_t
          have h2 : ((q ^ 2 : ℕ) : ℤ) ∣ ((g : ℤ) - 1) := by
            have : ((g : ℤ) - 1) = ((g - 1 : ℕ) : ℤ) := by omega
            rw [this]; exact_mod_cast hq2
          have h3 : (t : ℤ) % ((g : ℤ) - 1) = (t : ℤ) - ((g : ℤ) - 1) * ((t : ℤ) / ((g : ℤ) - 1)) := by
            linarith [Int.ediv_add_emod (t : ℤ) ((g : ℤ) - 1)]
          rw [h3]; exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)
        exact htR q hq hq2 hq2_Z
      · intro h8 h4n
        have h4half : 4 ∣ (g - 1) / 2 := by rcases h8 with ⟨k, hk⟩; exact ⟨k, by omega⟩
        have hmod : t % ((g - 1) / 2) = (n / 2) % ((g - 1) / 2) := by
          have h1 : (2 * t) % (2 * ((g - 1) / 2)) = (2 * (n / 2)) % (2 * ((g - 1) / 2)) := by
            rwa [show 2 * ((g - 1) / 2) = g - 1 by omega, show 2 * (n / 2) = n by omega]
          rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
          exact Nat.eq_of_mul_eq_mul_left (by norm_num) h1
        have h4t : 4 ∣ t := by
          have := congrArg (· % 4) hmod
          simp only [Nat.mod_mod_of_dvd _ h4half, Nat.mod_eq_zero_of_dvd h4n] at this
          exact Nat.dvd_of_mod_eq_zero this
        have h4g : 2 ^ 2 ∣ g - 1 := dvd_trans (by norm_num : 2 ^ 2 ∣ 8) h8
        have h4Z : ((2 ^ 2 : ℕ) : ℤ) ∣ ((t : ℤ) % ((g : ℤ) - 1)) := by
          have h1 : ((2 ^ 2 : ℕ) : ℤ) ∣ (t : ℤ) := by exact_mod_cast h4t
          have h2 : ((2 ^ 2 : ℕ) : ℤ) ∣ ((g : ℤ) - 1) := by
            have : ((g : ℤ) - 1) = ((g - 1 : ℕ) : ℤ) := by omega
            rw [this]; exact_mod_cast h4g
          have h3 : (t : ℤ) % ((g : ℤ) - 1) = (t : ℤ) - ((g : ℤ) - 1) * ((t : ℤ) / ((g : ℤ) - 1)) := by
            linarith [Int.ediv_add_emod (t : ℤ) ((g : ℤ) - 1)]
          rw [h3]; exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)
        exact htR 2 Nat.prime_two h4g h4Z
    · rintro ⟨hn_ev, hq_no, h8_no⟩
      -- Choose `t = n / 2` or `t = n / 2 + (g - 1) / 2` so that `4 ∤ t` when `4 ∣ g - 1`.
      set t := if 4 ∣ g - 1 ∧ 4 ∣ n / 2 then n / 2 + (g - 1) / 2 else n / 2
      refine ⟨t, ?_, ?_⟩
      · dsimp [t]; split_ifs
        · rw [show 2 * (n / 2 + (g - 1) / 2) = n + (g - 1) by omega, Nat.add_mod_right]
        · rw [show 2 * (n / 2) = n by omega]
      · intro q hq hq2 hdvd
        have hq2_Z : ((q ^ 2 : ℕ) : ℤ) ∣ ((g : ℤ) - 1) := by
          have : ((g : ℤ) - 1) = ((g - 1 : ℕ) : ℤ) := by omega
          rw [this]; exact_mod_cast hq2
        have hq2_t : q ^ 2 ∣ t := by
          have h1 : ((q ^ 2 : ℕ) : ℤ) ∣ (t : ℤ) := by
            rw [← Int.ediv_add_emod (t : ℤ) ((g : ℤ) - 1)]
            exact dvd_add (dvd_mul_of_dvd_left hq2_Z _) hdvd
          exact_mod_cast h1
        by_cases hq2' : q = 2
        · subst hq2'; norm_num at hq2 hq2_t
          dsimp [t] at hq2_t; split_ifs at hq2_t with hcond
          · have hnot8 : ¬ 8 ∣ g - 1 := fun h8 => h8_no h8 hcond.2
            have hhalf4 : ¬ 4 ∣ (g - 1) / 2 := fun h => hnot8 (by rcases h with ⟨k, hk⟩; exact ⟨k, by omega⟩)
            exact hhalf4 ((Nat.dvd_add_right hcond.2).1 hq2_t)
          · exact hcond ⟨hq2, hq2_t⟩
        · have hq2_half : q ^ 2 ∣ (g - 1) / 2 := by
            have hcop : Nat.Coprime (q ^ 2) 2 :=
              (Nat.coprime_two_right.2 (hq.odd_of_ne_two hq2')).pow_left 2
            exact hcop.dvd_of_dvd_mul_left (by rwa [show 2 * ((g - 1) / 2) = g - 1 by omega])
          have hq2_n2 : q ^ 2 ∣ n / 2 := by
            dsimp [t] at hq2_t; split_ifs at hq2_t
            · exact (Nat.dvd_add_left hq2_half).1 hq2_t
            · exact hq2_t
          exact hq_no q hq hq2' hq2 hq2_n2
  -- Equivalence of `LocAdm g (S2 g) n` and `LocAdm g (S2Tilde g n) n`
  have hloc_eq : LocAdm g (S2 g) n ↔ LocAdm g (S2Tilde g n) n := by
    unfold S2 S2Tilde S2TildeR
    split_ifs with hcond
    · rw [hloc_iff, hloc_iff]
      constructor
      · rintro ⟨t, ht, htR⟩
        -- Since `g ≡ 3 (mod 4)`, `(g - 1) / 2` is odd, so one of `t`, `t + (g - 1) / 2` is odd!
        set t' := if t % 2 = 1 then t else t + (g - 1) / 2
        refine ⟨t', ?_, ?_, ?_⟩
        · dsimp [t']; split_ifs
          · exact ht
          · rw [show 2 * (t + (g - 1) / 2) = 2 * t + (g - 1) by omega, Nat.add_mod_right]; exact ht
        · intro q hq hq2 hdvd
          have hq_odd : q ≠ 2 := by rintro rfl; norm_num at hq2; omega
          have hq2_half : q ^ 2 ∣ (g - 1) / 2 := by
            have hcop : Nat.Coprime (q ^ 2) 2 :=
              (Nat.coprime_two_right.2 (hq.odd_of_ne_two hq_odd)).pow_left 2
            exact hcop.dvd_of_dvd_mul_left (by rwa [show 2 * ((g - 1) / 2) = g - 1 by omega])
          have hq2_Z : ((q ^ 2 : ℕ) : ℤ) ∣ ((g : ℤ) - 1) := by
            have : ((g : ℤ) - 1) = ((g - 1 : ℕ) : ℤ) := by omega
            rw [this]; exact_mod_cast hq2
          have hq2_t' : q ^ 2 ∣ t' := by
            have h1 : ((q ^ 2 : ℕ) : ℤ) ∣ (t' : ℤ) := by
              rw [← Int.ediv_add_emod (t' : ℤ) ((g : ℤ) - 1)]
              exact dvd_add (dvd_mul_of_dvd_left hq2_Z _) hdvd
            exact_mod_cast h1
          have hq2_t : q ^ 2 ∣ t := by
            dsimp [t'] at hq2_t'; split_ifs at hq2_t'
            · exact hq2_t'
            · exact (Nat.dvd_add_left hq2_half).1 hq2_t'
          have hq2_tZ : ((q ^ 2 : ℕ) : ℤ) ∣ ((t : ℤ) % ((g : ℤ) - 1)) := by
            have h1 : ((q ^ 2 : ℕ) : ℤ) ∣ (t : ℤ) := by exact_mod_cast hq2_t
            have h3 : (t : ℤ) % ((g : ℤ) - 1) = (t : ℤ) - ((g : ℤ) - 1) * ((t : ℤ) / ((g : ℤ) - 1)) := by
              linarith [Int.ediv_add_emod (t : ℤ) ((g : ℤ) - 1)]
            rw [h3]; exact dvd_sub h1 (dvd_mul_of_dvd_left hq2_Z _)
          exact htR q hq hq2 hq2_tZ
        · have h2g : (2 : ℤ) ∣ ((g : ℤ) - 1) := ⟨((g - 1) / 2 : ℕ), by omega⟩
          have hrem : ((t' : ℤ) % ((g : ℤ) - 1)) % 2 = (t' : ℤ) % 2 := Int.emod_emod_of_dvd _ h2g
          rw [hrem]
          have : t' % 2 = 1 := by dsimp [t']; split_ifs <;> omega
          exact_mod_cast this
      · rintro ⟨t, ht, htR, -⟩; exact ⟨t, ht, htR⟩
    · rfl
  exact ⟨hsum_mod, hloc_eq, heven, hodd⟩

/-- The exceptional forms (F1) and (F2) of Theorem `thm:bgr-sq-closed`(ii) for a residue set
`R ⊆ ℤ / (g-1)ℤ`. -/
def IsSqFormF1 (g : ℕ) (R : Set ℤ) (n : ℕ) : Prop :=
  ∃ d K, 1 ≤ d ∧ d ≤ g - 1 ∧ 3 ≤ K ∧ n = (d + 1) * g ^ K - 1 ∧
    ((g % 2 = 0 ∧ (d + K) % 2 = 1) ∨
     (g % 2 = 1 ∧ d % 2 = 0 ∧
       ((((d + (g - 1) * K) / 2 : ℕ) : ℤ) % ((g : ℤ) - 1)) ∉ R))

def IsSqFormF2 (g : ℕ) (R : Set ℤ) (n : ℕ) : Prop :=
  ∃ d K l, 1 ≤ d ∧ d ≤ g - 1 ∧ 3 ≤ K ∧ l ≤ 1 ∧ n = d * g ^ K + l ∧
    ((g = 2 ∧ l = 1 ∧ K % 2 = 0) ∨
     (4 ≤ g ∧ g % 2 = 0 ∧ ¬ Squarefree g ∧ (d + l + K) % 2 = 1) ∨
     (9 ≤ g ∧ g % 2 = 1 ∧ ¬ Squarefree g ∧ (d + l) % 2 = 0 ∧
       ((((d + l + (g - 1) * K) / 2 : ℕ) : ℤ) % ((g : ℤ) - 1)) ∉ R))

/-- **Theorem `thm:bgr-sq-closed`(ii)** (D9 §4.18):
For `g ≥ 2`, `R = S2R g` or `R = S2TildeR g n` (setting `A = ⟨2, S2X g, S2X g, R⟩`),
and every locally admissible `n ≥ g^3`:
`¬ RuleSolvable g A n ↔ IsSqFormF1 g R n ∨ IsSqFormF2 g R n`,
and every locally admissible `n ≥ g^11` without (F1)/(F2) has `(Sol g A n).Nonempty`. -/
theorem thm_bgr_sq_closed_ii {g n : ℕ} (hg : 2 ≤ g) (hn3 : g ^ 3 ≤ n)
    (R : Set ℤ) (hR_mod : ∀ a b : ℤ, a % ((g : ℤ) - 1) = b % ((g : ℤ) - 1) → (a ∈ R ↔ b ∈ R))
    (hR_eq : R = S2R g ∨ R = S2TildeR g n)
    (hloc : LocAdm g ⟨2, S2X g, S2X g, R⟩ n) :
    (¬ RuleSolvable g ⟨2, S2X g, S2X g, R⟩ n ↔ IsSqFormF1 g R n ∨ IsSqFormF2 g R n) ∧
    (g ^ 11 ≤ n → ¬ IsSqFormF1 g R n → ¬ IsSqFormF2 g R n →
      (Sol g ⟨2, S2X g, S2X g, R⟩ n).Nonempty) := by
  set A : AdmData := ⟨2, S2X g, S2X g, R⟩
  have hg2 : 4 ≤ g ^ 2 := by nlinarith
  have hh_ge : g ≤ n / g ^ 2 := by
    rw [Nat.le_div_iff_mul_le (by positivity), show g * g ^ 2 = g ^ 3 by ring]; exact hn3
  -- From `hloc`, `LocAdm g A n` gives `∃ t, (2 * t) % (g - 1) = n % (g - 1) ∧ t % (g-1) ∈ R`
  have ht_ex : ∃ t : ℕ, (2 * t) % (g - 1) = n % (g - 1) ∧ ((t : ℤ) % ((g : ℤ) - 1)) ∈ R := by
    rcases hloc with ⟨a, b, hab, -, -, hmod, hR⟩
    refine ⟨a, ?_, hR⟩
    have hdvd : g - 1 ∣ g ^ 2 * (g - 1) := dvd_mul_left _ _
    have hab1 : (a + b) % (g - 1) = n % (g - 1) := by
      have := congrArg (· % (g - 1)) hab
      simpa [Nat.mod_mod_of_dvd _ hdvd] using this
    rw [← hab1, two_mul, Nat.add_mod, hmod, ← Nat.add_mod]
  -- Step 2: every low pair of a locally admissible `n` has `∃ π ≤ 1, PiCond g A n u v e π`!
  have hlow_pi : ∀ u v e, LowPair g A n u v e → ∃ π ≤ 1, PiCond g A n u v e π := by
    intro u v e hlp
    obtain ⟨huX, hvX, hu_lt, hv_lt, he1, heh, huv⟩ := hlp
    obtain ⟨t, ht, htR⟩ := ht_ex
    set M := n / g ^ 2 - e
    have hM_mod : (u + v + M) % (g - 1) = n % (g - 1) := by
      have hdiv := Nat.mod_add_div n (g ^ 2)
      have h1 : n = u + v + g ^ 2 * M + (g ^ 2 - 1) * 0 := by
        have : g ^ 2 * (n / g ^ 2) = g ^ 2 * M + e * g ^ 2 := by
          rw [mul_comm e, ← mul_add]; congr 1; omega
        simp only [A] at huv; omega
      have h2 : g ^ 2 % (g - 1) = 1 % (g - 1) := by
        have hgm : (g - 1) ∣ (g ^ 2 - 1) := ⟨g + 1, by
          have : (g - 1) * (g + 1) = g ^ 2 - 1 := by
            cases g <;> [omega; simp [Nat.succ_mul, Nat.mul_succ]; ring]
          omega⟩
        have h1' : g ^ 2 = 1 + (g ^ 2 - 1) := by omega
        rw [h1', Nat.add_mod, Nat.mod_eq_zero_of_dvd hgm, add_zero, Nat.mod_mod]
      rw [h1, mul_zero, add_zero, Nat.add_mod, Nat.mul_mod, h2, one_mul, Nat.mod_mod, ← Nat.add_mod]
    have hsM_mod : ((sg g u + sg g v + sg g M : ℕ) : ℤ) % ((g : ℤ) - 1) = (n : ℤ) % ((g : ℤ) - 1) := by
      have hq : ((g : ℤ) - 1) = ((g - 1 : ℕ) : ℤ) := by omega
      rw [hq]; norm_cast
      rw [← hM_mod, Nat.add_mod, Nat.add_mod (sg g u), ← sg_modEq g hg u, ← sg_modEq g hg v,
        ← sg_modEq g hg M, ← Nat.add_mod, ← Nat.add_mod]
    rcases Nat.mod_two_eq_zero_or_one g with hg_ev | hg_odd
    · -- `g` even: unique `π ∈ {0, 1}` makes `sg M + (g-1)*π - (sg u - sg v)` even, and `2 * S_π ≡ n (mod g-1)`,
      -- hence `S_π ≡ t (mod g-1)` since `g - 1` is odd!
      set π := if ((sg g M : ℤ) - ((sg g u : ℤ) - sg g v)) % 2 = 0 then 0 else 1
      have hπ1 : π ≤ 1 := by dsimp [π]; split_ifs <;> omega
      have hpar : ((sg g M : ℤ) + ((g : ℤ) - 1) * π - ((sg g u : ℤ) - sg g v)) % 2 = 0 := by
        dsimp [π]; split_ifs <;> omega
      refine ⟨π, hπ1, hpar, ?_⟩
      set S := (sg g u : ℤ) + ((sg g M : ℤ) + ((g : ℤ) - 1) * π - ((sg g u : ℤ) - sg g v)) / 2
      have h2S : 2 * S = (sg g u : ℤ) + sg g v + sg g M + ((g : ℤ) - 1) * π := by
        dsimp [S]; omega
      have h2S_mod : (2 * S) % ((g : ℤ) - 1) = (2 * (t : ℤ)) % ((g : ℤ) - 1) := by
        have hq : ((g : ℤ) - 1) = ((g - 1 : ℕ) : ℤ) := by omega
        have h1 : (2 * S) % ((g : ℤ) - 1) = ((sg g u + sg g v + sg g M : ℕ) : ℤ) % ((g : ℤ) - 1) := by
          rw [h2S]; push_cast; rw [Int.add_mul_emod_self_left]
        rw [h1, hsM_mod, hq]; exact_mod_cast ht.symm
      have hdvd2 : ((g : ℤ) - 1) ∣ 2 * (S - t) := by
        have h1 : (2 * S - 2 * (t : ℤ)) % ((g : ℤ) - 1) = 0 := by
          rw [Int.sub_emod, h2S_mod, sub_self, Int.zero_emod]
        rw [show 2 * (S - t) = 2 * S - 2 * t by ring]; exact Int.dvd_of_emod_eq_zero h1
      have hcop : IsCoprime ((g : ℤ) - 1) 2 := by
        have : Nat.Coprime (g - 1) 2 := Nat.coprime_two_right.2 (by rw [Nat.odd_iff]; omega)
        have h1 := this.isCoprime
        have hq : ((g : ℤ) - 1) = ((g - 1 : ℕ) : ℤ) := by omega
        rwa [hq]
      have hdvd : ((g : ℤ) - 1) ∣ (S - t) := hcop.dvd_of_dvd_mul_left hdvd2
      have hS_mod : S % ((g : ℤ) - 1) = (t : ℤ) % ((g : ℤ) - 1) := by
        have := Int.emod_eq_zero_of_dvd hdvd
        rw [Int.sub_emod] at this
        have hpos : (0 : ℤ) < (g : ℤ) - 1 := by omega
        have h1 := Int.emod_nonneg S hpos.ne'
        have h2 := Int.emod_lt_of_pos S hpos
        have h3 := Int.emod_nonneg (t : ℤ) hpos.ne'
        have h4 := Int.emod_lt_of_pos (t : ℤ) hpos
        omega
      rw [hS_mod]; exact htR
    · -- `g` odd: both `π = 0, 1` make `sg M + (g-1)*π - (sg u - sg v)` even, and `{S_0, S_1}` are
      -- the two solutions of `2 S ≡ n (mod g-1)`, so one of them equals `t mod (g-1)`.
      have hn_ev : n % 2 = 0 := by
        have h2g : 2 ∣ g - 1 := ⟨(g - 1) / 2, by omega⟩
        have := congrArg (· % 2) ht
        simp only [Nat.mod_mod_of_dvd _ h2g, Nat.mul_mod_right] at this; omega
      have hpar0 : ((sg g M : ℤ) + ((g : ℤ) - 1) * (0 : ℕ) - ((sg g u : ℤ) - sg g v)) % 2 = 0 := by
        have h2g : (2 : ℤ) ∣ ((g : ℤ) - 1) := ⟨((g - 1) / 2 : ℕ), by omega⟩
        have h1 := congrArg (· % 2) hsM_mod
        rw [Int.emod_emod_of_dvd _ h2g, Int.emod_emod_of_dvd _ h2g] at h1
        have h2 : (n : ℤ) % 2 = 0 := by exact_mod_cast hn_ev
        omega
      set S0 := (sg g u : ℤ) + ((sg g M : ℤ) + ((g : ℤ) - 1) * (0 : ℕ) - ((sg g u : ℤ) - sg g v)) / 2
      have h2S0 : 2 * S0 = (sg g u : ℤ) + sg g v + sg g M := by dsimp [S0]; omega
      have h2S0_mod : (2 * S0) % ((g : ℤ) - 1) = (2 * (t : ℤ)) % ((g : ℤ) - 1) := by
        have hq : ((g : ℤ) - 1) = ((g - 1 : ℕ) : ℤ) := by omega
        rw [h2S0]; push_cast; rw [hsM_mod, hq]; exact_mod_cast ht.symm
      have hdvd2 : ((g : ℤ) - 1) ∣ 2 * (S0 - t) := by
        have h1 : (2 * S0 - 2 * (t : ℤ)) % ((g : ℤ) - 1) = 0 := by
          rw [Int.sub_emod, h2S0_mod, sub_self, Int.zero_emod]
        rw [show 2 * (S0 - t) = 2 * S0 - 2 * t by ring]; exact Int.dvd_of_emod_eq_zero h1
      have hhalf : (((g - 1) / 2 : ℕ) : ℤ) ∣ (S0 - t) := by
        rcases hdvd2 with ⟨k, hk⟩
        refine ⟨k, ?_⟩; omega
      rcases hhalf with ⟨k, hk⟩
      by_cases hk_ev : k % 2 = 0
      · refine ⟨0, Nat.zero_le 1, hpar0, ?_⟩
        have hdvd : ((g : ℤ) - 1) ∣ (S0 - t) := ⟨k / 2, by omega⟩
        have hmod : S0 % ((g : ℤ) - 1) = (t : ℤ) % ((g : ℤ) - 1) := by
          have := Int.emod_eq_zero_of_dvd hdvd
          rw [Int.sub_emod] at this
          have hpos : (0 : ℤ) < (g : ℤ) - 1 := by omega
          have := Int.emod_nonneg S0 hpos.ne'; have := Int.emod_lt_of_pos S0 hpos
          have := Int.emod_nonneg (t : ℤ) hpos.ne'; have := Int.emod_lt_of_pos (t : ℤ) hpos
          omega
        change S0 % ((g : ℤ) - 1) ∈ R; rw [hmod]; exact htR
      · refine ⟨1, le_rfl, by omega, ?_⟩
        set S1 := (sg g u : ℤ) + ((sg g M : ℤ) + ((g : ℤ) - 1) * (1 : ℕ) - ((sg g u : ℤ) - sg g v)) / 2
        have hS1_eq : S1 = S0 + ((g - 1) / 2 : ℕ) := by dsimp [S1, S0]; omega
        have hdvd : ((g : ℤ) - 1) ∣ (S1 - t) := ⟨(k + 1) / 2, by omega⟩
        have hmod : S1 % ((g : ℤ) - 1) = (t : ℤ) % ((g : ℤ) - 1) := by
          have := Int.emod_eq_zero_of_dvd hdvd
          rw [Int.sub_emod] at this
          have hpos : (0 : ℤ) < (g : ℤ) - 1 := by omega
          have := Int.emod_nonneg S1 hpos.ne'; have := Int.emod_lt_of_pos S1 hpos
          have := Int.emod_nonneg (t : ℤ) hpos.ne'; have := Int.emod_lt_of_pos (t : ℤ) hpos
          omega
        change S1 % ((g : ℤ) - 1) ∈ R; rw [hmod]; exact htR
  -- Step 4 helper: characterizing `PiCond g A n u v e 0` when `M = h - e` is special
  -- Note: for `n = l + g^2 * h`, `u + v = l + e * g^2`, `sg u + sg v + sg M = sg n + (g - 1) * c`
  -- where `c` is the number of carries of `u + v = l + e * g^2` plus `e * (K - 2)` if `h = d * g^(K-2)`.
  -- More directly: `2 * S_0 = sg u + sg v + sg (h - e)`.
  have hpi0_iff : ∀ u v e, LowPair g A n u v e →
      (PiCond g A n u v e 0 ↔
        (sg g u + sg g v + sg g (n / g ^ 2 - e)) % 2 = 0 ∧
        ((((sg g u + sg g v + sg g (n / g ^ 2 - e)) / 2 : ℕ) : ℤ) % ((g : ℤ) - 1)) ∈ R) := by
    intro u v e _
    unfold PiCond
    simp only [Nat.cast_zero, mul_zero, add_zero]
    constructor
    · rintro ⟨h1, h2⟩
      have hev : (sg g u + sg g v + sg g (n / g ^ 2 - e)) % 2 = 0 := by omega
      refine ⟨hev, ?_⟩
      have heq : (sg g u : ℤ) + ((sg g (n / g ^ 2 - e) : ℤ) - ((sg g u : ℤ) - sg g v)) / 2 =
          (((sg g u + sg g v + sg g (n / g ^ 2 - e)) / 2 : ℕ) : ℤ) := by omega
      rwa [heq] at h2
    · rintro ⟨hev, h2⟩
      refine ⟨by omega, ?_⟩
      have heq : (sg g u : ℤ) + ((sg g (n / g ^ 2 - e) : ℤ) - ((sg g u : ℤ) - sg g v)) / 2 =
          (((sg g u + sg g v + sg g (n / g ^ 2 - e)) / 2 : ℕ) : ℤ) := by omega
      rwa [heq]
  -- Also for even `g`, whenever `(sg u + sg v + sg M)` is even, `S_0 % (g - 1) ∈ R` AUTOMATICALLY!
  have heven_S0_auto : g % 2 = 0 → ∀ u v e, LowPair g A n u v e →
      (sg g u + sg g v + sg g (n / g ^ 2 - e)) % 2 = 0 →
      PiCond g A n u v e 0 := by
    intro hg_ev u v e hlp hev
    obtain ⟨π, hπ, hpi⟩ := hlow_pi u v e hlp
    have hπ0 : π = 0 := by
      have := hpi.1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hπ with rfl | rfl
      · rfl
      · exfalso; omega
    subst hπ0; exact hpi
  -- Main equivalence for `¬ RuleSolvable g A n`
  have hmain : ¬ RuleSolvable g A n ↔ IsSqFormF1 g R n ∨ IsSqFormF2 g R n := by
    constructor
    · intro hno
      -- By `structure_iii_cover`, either `h` is special, `h - 1` is special, or neither!
      rcases D9.structure_iii_cover hg hh_ge with ⟨hns1, hns2⟩ | ⟨d, k, hd1, hd2, hk1, hh_eq⟩ |
          ⟨d, k, hd1, hd2, hk1, hh_eq⟩
      · -- Neither `h` nor `h - 1` is special: pick any low pair (`e = 0` or `e = 1`) -> contradiction!
        exfalso; apply hno
        by_cases h2 : 2 ≤ n % g ^ 2
        · obtain ⟨u, v, hlp⟩ := (S2_lowPair_e0_iff hg n).2 h2
          have hlp' : LowPair g A n u v 0 := hlp
          exact ⟨u, v, 0, hlp', hlow_pi u v 0 hlp', Or.inl (by
            rintro (h0 | hsp); · omega; · exact hns1 hsp)⟩
        · obtain ⟨u, v, hlp⟩ := (S2_lowPair_e1_iff hg n).2 ⟨by omega, by omega⟩
          have hlp' : LowPair g A n u v 1 := hlp
          exact ⟨u, v, 1, hlp', hlow_pi u v 1 hlp', Or.inl (by
            rintro (h0 | hsp); · omega; · exact hns2 hsp)⟩
      · -- `h = (d + 1) * g^k - 1` (`k ≥ 1`): `h - 1` is not special (by `not_both_special`).
        -- If `n % g^2 ≤ g^2 - 2`, there is a low pair with `e = 1` -> rule-solvable, contradiction!
        have hl_eq : n % g ^ 2 = g ^ 2 - 1 := by
          by_contra hne
          have hl_lt := Nat.mod_lt n (pow_pos (show 0 < g by omega) 2)
          obtain ⟨u, v, hlp⟩ := (S2_lowPair_e1_iff hg n).2 ⟨by omega, by omega⟩
          have hlp' : LowPair g A n u v 1 := hlp
          have hns : ¬ IsSpecial g (n / g ^ 2 - 1) := by
            intro hsp
            exact D9.not_both_special hg hh_ge ⟨⟨d, k, hd1, hd2, hh_eq⟩, hsp⟩
          exact hno ⟨u, v, 1, hlp', hlow_pi u v 1 hlp', Or.inl (by
            rintro (h0 | hsp); · omega; · exact hns hsp)⟩
        -- So `n = (d + 1) * g^(k + 2) - 1`, form (F1)!
        left
        have hn_eq : n = (d + 1) * g ^ (k + 2) - 1 := by
          have hdiv := Nat.mod_add_div n (g ^ 2)
          rw [hl_eq, hh_eq] at hdiv
          have h1 : 1 ≤ (d + 1) * g ^ k := Nat.mul_pos (by omega) (pow_pos (by omega) k)
          have h2 : g ^ 2 * ((d + 1) * g ^ k - 1) = (d + 1) * g ^ (k + 2) - g ^ 2 := by
            rw [Nat.mul_sub_one, show g ^ 2 * ((d + 1) * g ^ k) = (d + 1) * g ^ (k + 2) by
              rw [pow_add]; ring]
          have h3 : g ^ 2 ≤ (d + 1) * g ^ (k + 2) := by
            rw [show (d + 1) * g ^ (k + 2) = g ^ 2 * ((d + 1) * g ^ k) by rw [pow_add]; ring]
            exact Nat.le_mul_of_pos_right _ h1
          omega
        -- Pick any `e = 0` low pair `(u, v)` (exists since `g^2 - 1 ≥ 2`)
        obtain ⟨u, v, hlp⟩ := (S2_lowPair_e0_iff hg n).2 (by omega)
        have hlp' : LowPair g A n u v 0 := hlp
        have hnot0 : ¬ PiCond g A n u v 0 0 := fun h0 =>
          hno ⟨u, v, 0, hlp', ⟨0, Nat.zero_le 1, h0⟩, Or.inr h0⟩
        -- Compute `sg u + sg v = 2 * (g - 1)` (since `u + v = g^2 - 1` is carry-free!)
        have huv : u + v = g ^ 2 - 1 := by simp only [S2, zero_mul, add_zero] at hlp; omega
        have hsuv : sg g u + sg g v = 2 * (g - 1) := by
          have hsp2 := cg_special hg (d := g - 1) (by omega) le_rfl 1 u (by
            have : (g - 1 + 1) * g ^ 1 - 1 = g ^ 2 - 1 := by
              rw [Nat.sub_add_cancel (by omega), pow_one, pow_two]
            omega)
          have hid := sg_add_carries hg (g ^ 2 - 1) u v 0 huv (by omega)
          have hsp2' : cg g u v 0 = 0 := by
            have : (g - 1 + 1) * g ^ 1 - 1 = g ^ 2 - 1 := by
              rw [Nat.sub_add_cancel (by omega), pow_one, pow_two]
            rw [this, show g ^ 2 - 1 - u = v by omega] at hsp2; exact hsp2
          rw [huv, Nat.add_zero, Nat.add_zero, hsp2', mul_zero, add_zero, sg_pow_sub_one hg 2] at hid
          exact hid
        have hsM : sg g (n / g ^ 2 - 0) = d + k * (g - 1) := by
          rw [Nat.sub_zero, hh_eq, sg_special hg hd1 hd2 k]
        have hsum_eq : sg g u + sg g v + sg g (n / g ^ 2 - 0) = d + (g - 1) * (k + 2) := by
          rw [hsuv, hsM]; ring
        refine ⟨d, k + 2, hd1, hd2, by omega, hn_eq, ?_⟩
        rcases Nat.mod_two_eq_zero_or_one g with hg_ev | hg_odd
        · left; refine ⟨hg_ev, ?_⟩
          by_contra hev
          have h1 : (sg g u + sg g v + sg g (n / g ^ 2 - 0)) % 2 = 0 := by
            rw [hsum_eq, Nat.add_mod, Nat.mul_mod, show (g - 1) % 2 = 1 by omega]; omega
          exact hnot0 (heven_S0_auto hg_ev u v 0 hlp' h1)
        · right
          have hn_ev : n % 2 = 0 := by
            obtain ⟨t, ht, -⟩ := ht_ex
            have h2g : 2 ∣ g - 1 := ⟨(g - 1) / 2, by omega⟩
            have := congrArg (· % 2) ht
            simp only [Nat.mod_mod_of_dvd _ h2g, Nat.mul_mod_right] at this; omega
          have hd_ev : d % 2 = 0 := by
            have hpow_odd : (g ^ (k + 2)) % 2 = 1 := by rw [Nat.pow_mod, hg_odd]; simp
            have h1 : (d + 1) * g ^ (k + 2) ≥ 1 := Nat.mul_pos (by omega) (pow_pos (by omega) _)
            have h2 : ((d + 1) * g ^ (k + 2)) % 2 = (d + 1) % 2 := by
              rw [Nat.mul_mod, hpow_odd, mul_one, Nat.mod_mod]
            omega
          refine ⟨hg_odd, hd_ev, ?_⟩
          intro hmem
          apply hnot0
          rw [hpi0_iff u v 0 hlp', hsum_eq]
          refine ⟨?_, hmem⟩
          rw [Nat.add_mod, Nat.mul_mod, show (g - 1) % 2 = 0 by omega]; omega
      · -- `h = d * g^k` (`k ≥ 1`, so `h - 1` is special and `h` is not special).
        -- If `2 ≤ n % g^2`, there is a low pair with `e = 0` -> rule-solvable, contradiction!
        have hl_le1 : n % g ^ 2 ≤ 1 := by
          by_contra hgt; push Not at hgt
          obtain ⟨u, v, hlp⟩ := (S2_lowPair_e0_iff hg n).2 (by omega)
          have hlp' : LowPair g A n u v 0 := hlp
          have hns : ¬ IsSpecial g (n / g ^ 2 - 0) := by
            rw [Nat.sub_zero]; intro hsp
            exact D9.not_both_special hg hh_ge ⟨hsp, ⟨d - 1, k, by omega, by omega, by
              rw [hh_eq, Nat.sub_add_cancel hd1]⟩⟩
          exact hno ⟨u, v, 0, hlp', hlow_pi u v 0 hlp', Or.inl (by
            rintro (h0 | hsp); · omega; · exact hns hsp)⟩
        set l := n % g ^ 2
        have hn_eq : n = d * g ^ (k + 2) + l := by
          have hdiv := Nat.mod_add_div n (g ^ 2)
          rw [hh_eq] at hdiv
          have : g ^ 2 * (d * g ^ k) = d * g ^ (k + 2) := by rw [pow_add]; ring
          omega
        have hsM : sg g (n / g ^ 2 - 1) = (d - 1) + k * (g - 1) := by
          rw [hh_eq]
          have := sg_special hg (d := d - 1) (by omega) (by omega) k
          simpa only [Nat.sub_add_cancel hd1] using this
        -- For any `e = 1` low pair `(u, v)`, `u + v = l + g^2`, and
        -- `sg u + sg v + sg M = d + l + (g - 1) * (k + 1 + c1)` where `c1 = if l < u % g then 1 else 0`.
        have hsum_c1 : ∀ u v, u < g ^ 2 → v < g ^ 2 → u + v = l + g ^ 2 →
            sg g u + sg g v + sg g (n / g ^ 2 - 1) =
              d + l + (g - 1) * (k + 1 + if l < u % g then 1 else 0) := by
          intro u v hu hv huv
          have hcg_uv : cg g u v 0 = 1 + if l < u % g then 1 else 0 := by
            have h1 := cg_eq_sum_carryIn hg 2 (l + g ^ 2) 0 u (by omega) (by omega) (by
              rw [pow_succ]; have : 2 * g ^ 2 ≤ g ^ 2 * g := Nat.mul_le_mul_left _ hg; omega)
            rw [show l + g ^ 2 - 0 - u = v by omega] at h1
            rw [h1, show Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by omega)]
            have hm1 : (l + g ^ 2) % g ^ 1 = l := by
              rw [pow_one, show l + g ^ 2 = l + g * g by rw [pow_two], Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt (by omega)]
            have hm2 : (l + g ^ 2) % g ^ 2 = l := by
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hu2 : u % g ^ 2 = u := Nat.mod_eq_of_lt hu
            rw [hm1, hm2, hu2, pow_one, add_zero, add_zero, if_pos (by omega : l < u)]; ring
          have hid := sg_add_carries hg (l + g ^ 2) u v 0 huv (by omega)
          have hsl : sg g (l + g ^ 2) = l + 1 := by
            rw [show l + g ^ 2 = l + g ^ 2 * 1 by ring, sg_split hg 2 l 1 (by omega),
              sg_lt hg (by omega), sg_lt hg (by omega)]
          rw [huv, Nat.add_zero, Nat.add_zero, hsl, hcg_uv] at hid
          rw [hid, hsM]; omega
        -- Check `g = 2` vs `g ≥ 3` squarefree vs `g ≥ 4` non-squarefree
        right
        refine ⟨d, k + 2, l, hd1, hd2, by omega, hl_le1, hn_eq, ?_⟩
        by_cases hg_eq2 : g = 2
        · -- `g = 2`: `l = 0` has `(1, 3)` (`c1 = 1`) and `(2, 2)` (`c1 = 0`), one gives even sum -> contradiction!
          subst hg_eq2
          have hl1 : l = 1 := by
            by_contra hl0
            have hl0' : l = 0 := by omega
            have hlp1 : LowPair 2 A n 1 3 1 := ⟨fun p hp hpg hp2 => by
              have := Nat.le_of_dvd one_pos hp2; have := hp.two_le; nlinarith,
              fun p hp hpg hp2 => by
                have := Nat.le_of_dvd (by norm_num) hp2; have := hp.two_le; nlinarith,
              by norm_num, by norm_num, le_rfl, by omega, by simp [A]; omega⟩
            have hlp2 : LowPair 2 A n 2 2 1 := ⟨fun p hp hpg hp2 => by
              have := Nat.le_of_dvd (by norm_num) hp2; have := hp.two_le; nlinarith,
              fun p hp hpg hp2 => by
                have := Nat.le_of_dvd (by norm_num) hp2; have := hp.two_le; nlinarith,
              by norm_num, by norm_num, le_rfl, by omega, by simp [A]; omega⟩
            have hs1 := hsum_c1 1 3 (by norm_num) (by norm_num) (by omega)
            have hs2 := hsum_c1 2 2 (by norm_num) (by norm_num) (by omega)
            rw [hl0'] at hs1 hs2
            by_cases hpar : (d + 0 + (2 - 1) * (k + 1 + 1)) % 2 = 0
            · have h0 := heven_S0_auto rfl 1 3 1 hlp1 (by rw [hs1]; exact hpar)
              exact hno ⟨1, 3, 1, hlp1, ⟨0, Nat.zero_le 1, h0⟩, Or.inr h0⟩
            · have h0 := heven_S0_auto rfl 2 2 1 hlp2 (by rw [hs2]; omega)
              exact hno ⟨2, 2, 1, hlp2, ⟨0, Nat.zero_le 1, h0⟩, Or.inr h0⟩
          left; refine ⟨rfl, hl1, ?_⟩
          have hlp : LowPair 2 A n 2 3 1 := ⟨fun p hp _ hp2 => by
            have := Nat.le_of_dvd (by norm_num) hp2; have := hp.two_le; nlinarith,
            fun p hp _ hp2 => by
              have := Nat.le_of_dvd (by norm_num) hp2; have := hp.two_le; nlinarith,
            by norm_num, by norm_num, le_rfl, by omega, by simp [A]; omega⟩
          have hs := hsum_c1 2 3 (by norm_num) (by norm_num) (by omega)
          rw [hl1] at hs
          by_contra hodd_k
          have h0 := heven_S0_auto rfl 2 3 1 hlp (by rw [hs]; omega)
          exact hno ⟨2, 3, 1, hlp, ⟨0, Nat.zero_le 1, h0⟩, Or.inr h0⟩
        · have hg3 : 3 ≤ g := by omega
          -- `u1 = 1 + l, v1 = g^2 - 1` lies in `S2X g` (for `g ≥ 3`, `1 + l ∈ {1, 2}` has no `p^2 ∣ 1 + l`,
          -- and `g^2 - 1` is coprime to `g`) and has `l < (1 + l) % g`, so `c1 = 1`!
          have hlp1 : LowPair g A n (1 + l) (g ^ 2 - 1) 1 := by
            refine ⟨fun p hp _ hp2 => ?_, fun p hp hpg hp2 => ?_, by nlinarith, by omega,
              le_rfl, by omega, by simp only [A, one_mul]; omega⟩
            · have := Nat.le_of_dvd (by omega) hp2; have := hp.two_le; nlinarith
            · have hp2g : p ^ 2 ∣ g ^ 2 := pow_dvd_pow_of_dvd hpg 2
              have h1 : p ^ 2 ∣ 1 := by
                have := Nat.dvd_sub hp2g hp2
                rwa [Nat.sub_sub_self (by nlinarith : 1 ≤ g ^ 2)] at this
              have := Nat.le_of_dvd one_pos h1; have := hp.two_le; nlinarith
          have hs1 : sg g (1 + l) + sg g (g ^ 2 - 1) + sg g (n / g ^ 2 - 1) =
              d + l + (g - 1) * (k + 2) := by
            have h := hsum_c1 (1 + l) (g ^ 2 - 1) (by nlinarith) (by omega) (by omega)
            rw [Nat.mod_eq_of_lt (by omega : 1 + l < g), if_pos (by omega)] at h
            exact h
          -- If `g` is squarefree, `(g, g^2 - g + l)` is ALSO a low pair with `c1 = 0`!
          -- So both `c = k + 1` and `c = k + 2` occur -> rule-solvable, contradiction!
          have hnsq : ¬ Squarefree g := by
            intro hsq
            have hlp0 : LowPair g A n g (g ^ 2 - g + l) 1 := by
              refine ⟨fun p hp _ hp2 => ?_, fun p hp hpg hp2 => ?_, by nlinarith, by nlinarith,
                le_rfl, by omega, by simp only [A, one_mul]; omega⟩
              · rw [Nat.squarefree_iff_prime_squarefree] at hsq
                exact hsq p hp (by simpa [sq] using hp2)
              · by_cases hl0 : l = 0
                · rw [hl0, add_zero] at hp2
                  have hp2g : p ^ 2 ∣ g ^ 2 := pow_dvd_pow_of_dvd hpg 2
                  have hp2g' : p ^ 2 ∣ g := by
                    have := Nat.dvd_sub hp2g hp2
                    rwa [Nat.sub_sub_self (by nlinarith : g ≤ g ^ 2)] at this
                  rw [Nat.squarefree_iff_prime_squarefree] at hsq
                  exact hsq p hp (by simpa [sq] using hp2g')
                · have hl1 : l = 1 := by omega
                  rw [hl1] at hp2
                  have hpg' : p ∣ g ^ 2 - g := Nat.dvd_sub (dvd_pow hpg (by norm_num)) hpg
                  have hp1 : p ∣ 1 := (Nat.dvd_add_right hpg').1 (dvd_trans (dvd_pow_self p (by norm_num)) hp2)
                  have := Nat.le_of_dvd one_pos hp1; have := hp.two_le; omega
            have hs0 : sg g g + sg g (g ^ 2 - g + l) + sg g (n / g ^ 2 - 1) =
                d + l + (g - 1) * (k + 1) := by
              have h := hsum_c1 g (g ^ 2 - g + l) (by nlinarith) (by nlinarith) (by omega)
              rw [Nat.mod_self, if_neg (by omega)] at h
              simpa using h
            -- One of `hlp1` (`c = k + 2`) and `hlp0` (`c = k + 1`) gives `PiCond ... 0`!
            rcases Nat.mod_two_eq_zero_or_one g with hg_ev | hg_odd
            · by_cases hpar : (d + l + (g - 1) * (k + 2)) % 2 = 0
              · have h0 := heven_S0_auto hg_ev _ _ 1 hlp1 (by rw [hs1]; exact hpar)
                exact hno ⟨_, _, 1, hlp1, ⟨0, Nat.zero_le 1, h0⟩, Or.inr h0⟩
              · have h0 := heven_S0_auto hg_ev _ _ 1 hlp0 (by
                  rw [hs0]; have : (g - 1) % 2 = 1 := by omega
                  have : d + l + (g - 1) * (k + 2) = d + l + (g - 1) * (k + 1) + (g - 1) := by ring
                  omega)
                exact hno ⟨_, _, 1, hlp0, ⟨0, Nat.zero_le 1, h0⟩, Or.inr h0⟩
            · -- `g` odd: `hlp0` with `π = 0` has the SAME `S` as `hlp1` with `π = 1`!
              obtain ⟨π, hπ, hpi⟩ := hlow_pi _ _ 1 hlp1
              rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hπ with rfl | rfl
              · exact hno ⟨_, _, 1, hlp1, ⟨0, Nat.zero_le 1, hpi⟩, Or.inr hpi⟩
              · -- `π = 1` for `hlp1` gives `S = (sg (1+l) + sg (g^2-1) + sg M + (g-1)) / 2`
                -- `= (d + l + (g-1)*(k+3)) / 2 ≡ (d + l + (g-1)*(k+1)) / 2 (mod g-1)`, which is `π = 0` for `hlp0`!
                have h0 : PiCond g A n g (g ^ 2 - g + l) 1 0 := by
                  rw [hpi0_iff _ _ 1 hlp0, hs0]
                  have hpar1 := hpi.1
                  have hR1 := hpi.2
                  have hpar' : (d + l + (g - 1) * (k + 1)) % 2 = 0 := by
                    have : (sg g (n / g ^ 2 - 1) : ℤ) + ((g : ℤ) - 1) * (1 : ℕ) -
                        ((sg g (1 + l) : ℤ) - sg g (g ^ 2 - 1)) =
                        ((d + l + (g - 1) * (k + 2) + (g - 1) : ℕ) : ℤ) - 2 * sg g (1 + l) := by
                      have : (d + l + (g - 1) * (k + 2) : ℤ) =
                          sg g (1 + l) + sg g (g ^ 2 - 1) + sg g (n / g ^ 2 - 1) := by exact_mod_cast hs1.symm
                      push_cast; linarith
                    omega
                  refine ⟨hpar', ?_⟩
                  have heq_mod : ((((d + l + (g - 1) * (k + 1)) / 2 : ℕ) : ℤ)) % ((g : ℤ) - 1) =
                      ((sg g (1 + l) : ℤ) + ((sg g (n / g ^ 2 - 1) : ℤ) + ((g : ℤ) - 1) * (1 : ℕ) -
                        ((sg g (1 + l) : ℤ) - sg g (g ^ 2 - 1))) / 2) % ((g : ℤ) - 1) := by
                    have hnum : (sg g (1 + l) : ℤ) + ((sg g (n / g ^ 2 - 1) : ℤ) + ((g : ℤ) - 1) * (1 : ℕ) -
                        ((sg g (1 + l) : ℤ) - sg g (g ^ 2 - 1))) / 2 =
                        (((d + l + (g - 1) * (k + 1)) / 2 : ℕ) : ℤ) + ((g : ℤ) - 1) := by
                      have h1 : (d + l + (g - 1) * (k + 2) : ℤ) =
                          sg g (1 + l) + sg g (g ^ 2 - 1) + sg g (n / g ^ 2 - 1) := by exact_mod_cast hs1.symm
                      have h2 : (d + l + (g - 1) * (k + 2) + (g - 1) : ℤ) =
                          (d + l + (g - 1) * (k + 1) : ℤ) + 2 * ((g : ℤ) - 1) := by ring
                      omega
                    rw [hnum, Int.add_emod_right]
                  rwa [heq_mod]
                exact hno ⟨_, _, 1, hlp0, ⟨0, Nat.zero_le 1, h0⟩, Or.inr h0⟩
          -- Now `g ≥ 4` is not squarefree!
          have hnot0 : ¬ PiCond g A n (1 + l) (g ^ 2 - 1) 1 0 := fun h0 =>
            hno ⟨_, _, 1, hlp1, ⟨0, Nat.zero_le 1, h0⟩, Or.inr h0⟩
          rcases Nat.mod_two_eq_zero_or_one g with hg_ev | hg_odd
          · right; left; refine ⟨by omega, hg_ev, hnsq, ?_⟩
            by_contra hev
            have h1 : (sg g (1 + l) + sg g (g ^ 2 - 1) + sg g (n / g ^ 2 - 1)) % 2 = 0 := by
              rw [hs1, Nat.add_mod, Nat.mul_mod, show (g - 1) % 2 = 1 by omega]; omega
            exact hnot0 (heven_S0_auto hg_ev _ _ 1 hlp1 h1)
          · right; right
            have hg9 : 9 ≤ g := by
              by_contra hlt; push Not at hlt
              have hsq : Squarefree g := by
                interval_cases g <;> (try omega) <;> decide
              exact hnsq hsq
            have hn_ev : n % 2 = 0 := by
              obtain ⟨t, ht, -⟩ := ht_ex
              have h2g : 2 ∣ g - 1 := ⟨(g - 1) / 2, by omega⟩
              have := congrArg (· % 2) ht
              simp only [Nat.mod_mod_of_dvd _ h2g, Nat.mul_mod_right] at this; omega
            have hdl_ev : (d + l) % 2 = 0 := by
              have hpow_odd : (g ^ (k + 2)) % 2 = 1 := by rw [Nat.pow_mod, hg_odd]; simp
              have h1 : (d * g ^ (k + 2) + l) % 2 = (d + l) % 2 := by
                rw [Nat.add_mod, Nat.mul_mod, hpow_odd, mul_one, Nat.mod_mod, ← Nat.add_mod]
              omega
            refine ⟨hg9, hg_odd, hnsq, hdl_ev, ?_⟩
            intro hmem
            apply hnot0
            rw [hpi0_iff _ _ 1 hlp1, hs1]
            refine ⟨?_, hmem⟩
            rw [Nat.add_mod, Nat.mul_mod, show (g - 1) % 2 = 0 by omega]; omega
    · -- Converse: (F1) or (F2) implies `¬ RuleSolvable g A n`!
      rintro (⟨d, K, hd1, hd2, hK3, hn_eq, hcond⟩ | ⟨d, K, l, hd1, hd2, hK3, hl1, hn_eq, hcond⟩)
      · -- (F1): `n = (d + 1) * g^K - 1`. Then `n % g^2 = g^2 - 1` and `n / g^2 = (d + 1) * g^(K-2) - 1`.
        have hl_eq : n % g ^ 2 = g ^ 2 - 1 := by
          have h1 : (d + 1) * g ^ K - 1 = (g ^ 2 - 1) + g ^ 2 * ((d + 1) * g ^ (K - 2) - 1) := by
            have hpos : 1 ≤ (d + 1) * g ^ (K - 2) := Nat.mul_pos (by omega) (pow_pos (by omega) _)
            have hmul : g ^ 2 * ((d + 1) * g ^ (K - 2) - 1) = (d + 1) * g ^ K - g ^ 2 := by
              rw [Nat.mul_sub_one, show g ^ 2 * ((d + 1) * g ^ (K - 2)) = (d + 1) * g ^ K by
                rw [show g ^ K = g ^ 2 * g ^ (K - 2) by rw [← pow_add]; congr 1; omega]; ring]
            have hle : g ^ 2 ≤ (d + 1) * g ^ K := by
              rw [show (d + 1) * g ^ K = g ^ 2 * ((d + 1) * g ^ (K - 2)) by
                rw [show g ^ K = g ^ 2 * g ^ (K - 2) by rw [← pow_add]; congr 1; omega]; ring]
              exact Nat.le_mul_of_pos_right _ hpos
            omega
          rw [hn_eq, h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hh_eq : n / g ^ 2 = (d + 1) * g ^ (K - 2) - 1 := by
          have h1 : (d + 1) * g ^ K - 1 = (g ^ 2 - 1) + g ^ 2 * ((d + 1) * g ^ (K - 2) - 1) := by
            have hpos : 1 ≤ (d + 1) * g ^ (K - 2) := Nat.mul_pos (by omega) (pow_pos (by omega) _)
            have hmul : g ^ 2 * ((d + 1) * g ^ (K - 2) - 1) = (d + 1) * g ^ K - g ^ 2 := by
              rw [Nat.mul_sub_one, show g ^ 2 * ((d + 1) * g ^ (K - 2)) = (d + 1) * g ^ K by
                rw [show g ^ K = g ^ 2 * g ^ (K - 2) by rw [← pow_add]; congr 1; omega]; ring]
            have hle : g ^ 2 ≤ (d + 1) * g ^ K := by
              rw [show (d + 1) * g ^ K = g ^ 2 * ((d + 1) * g ^ (K - 2)) by
                rw [show g ^ K = g ^ 2 * g ^ (K - 2) by rw [← pow_add]; congr 1; omega]; ring]
              exact Nat.le_mul_of_pos_right _ hpos
            omega
          rw [hn_eq, h1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
        rintro ⟨u, v, e, hlp, -, hsp⟩
        have he0 : e = 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hlp.2.2.2.2.1 with rfl | rfl
          · rfl
          · have := hlp.2.2.2.2.2.2; simp only [A, one_mul] at this
            have := hlp.2.2.1; have := hlp.2.2.2.1; simp only [A] at this; omega
        subst he0
        have hM_sp : Special g (n / g ^ 2 - 0) :=
          Or.inr ⟨d, K - 2, hd1, hd2, by rw [Nat.sub_zero, hh_eq]⟩
        have hpi0 := hsp.resolve_left (not_not.mpr hM_sp)
        rw [hpi0_iff u v 0 hlp] at hpi0
        have huv : u + v = g ^ 2 - 1 := by
          have := hlp.2.2.2.2.2.2; simp only [A, zero_mul, add_zero] at this; omega
        have hsuv : sg g u + sg g v = 2 * (g - 1) := by
          have hsp2 := cg_special hg (d := g - 1) (by omega) le_rfl 1 u (by
            have : (g - 1 + 1) * g ^ 1 - 1 = g ^ 2 - 1 := by
              rw [Nat.sub_add_cancel (by omega), pow_one, pow_two]
            omega)
          have hid := sg_add_carries hg (g ^ 2 - 1) u v 0 huv (by omega)
          have hsp2' : cg g u v 0 = 0 := by
            have : (g - 1 + 1) * g ^ 1 - 1 = g ^ 2 - 1 := by
              rw [Nat.sub_add_cancel (by omega), pow_one, pow_two]
            rw [this, show g ^ 2 - 1 - u = v by omega] at hsp2; exact hsp2
          rw [huv, Nat.add_zero, Nat.add_zero, hsp2', mul_zero, add_zero, sg_pow_sub_one hg 2] at hid
          exact hid
        have hsM : sg g (n / g ^ 2 - 0) = d + (K - 2) * (g - 1) := by
          rw [Nat.sub_zero, hh_eq, sg_special hg hd1 hd2 (K - 2)]
        have hsum_eq : sg g u + sg g v + sg g (n / g ^ 2 - 0) = d + (g - 1) * K := by
          rw [hsuv, hsM]
          have : 2 * (g - 1) + (K - 2) * (g - 1) = (g - 1) * K := by
            calc 2 * (g - 1) + (K - 2) * (g - 1) = (2 + (K - 2)) * (g - 1) := by ring
              _ = K * (g - 1) := by rw [show 2 + (K - 2) = K by omega]
              _ = (g - 1) * K := by ring
          omega
        rw [hsum_eq] at hpi0
        rcases hcond with ⟨hg_ev, hoddK⟩ | ⟨-, -, hnotR⟩
        · have : (d + (g - 1) * K) % 2 = (d + K) % 2 := by
            rw [Nat.add_mod, Nat.mul_mod, show (g - 1) % 2 = 1 by omega, one_mul, Nat.mod_mod, ← Nat.add_mod]
          omega
        · exact hnotR hpi0.2
      · -- (F2): `n = d * g^K + l`, `l ≤ 1`. Then `n % g^2 = l` and `n / g^2 = d * g^(K - 2)`.
        have hl_eq : n % g ^ 2 = l := by
          have h1 : d * g ^ K + l = l + g ^ 2 * (d * g ^ (K - 2)) := by
            rw [show g ^ K = g ^ 2 * g ^ (K - 2) by rw [← pow_add]; congr 1; omega]; ring
          rw [hn_eq, h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hh_eq : n / g ^ 2 = d * g ^ (K - 2) := by
          have h1 : d * g ^ K + l = l + g ^ 2 * (d * g ^ (K - 2)) := by
            rw [show g ^ K = g ^ 2 * g ^ (K - 2) by rw [← pow_add]; congr 1; omega]; ring
          rw [hn_eq, h1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by omega), zero_add]
        rintro ⟨u, v, e, hlp, -, hsp⟩
        have he1 : e = 1 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hlp.2.2.2.2.1 with rfl | rfl
          · exfalso
            have h2 := (S2_lowPair_e0_iff hg n).1 ⟨u, v, hlp⟩
            omega
          · rfl
        subst he1
        have hM_sp : Special g (n / g ^ 2 - 1) :=
          Or.inr ⟨d - 1, K - 2, by omega, by omega, by rw [hh_eq, Nat.sub_add_cancel hd1]⟩
        have hpi0 := hsp.resolve_left (not_not.mpr hM_sp)
        rw [hpi0_iff u v 1 hlp] at hpi0
        have hu_lt : u < g ^ 2 := hlp.2.2.1
        have hv_lt : v < g ^ 2 := hlp.2.2.2.1
        have huv : u + v = l + g ^ 2 := by
          have := hlp.2.2.2.2.2.2; simp only [A, one_mul] at this; omega
        have hsM : sg g (n / g ^ 2 - 1) = (d - 1) + (K - 2) * (g - 1) := by
          rw [hh_eq]
          have := sg_special hg (d := d - 1) (by omega) (by omega) (K - 2)
          simpa only [Nat.sub_add_cancel hd1] using this
        have hsum_c1 : sg g u + sg g v + sg g (n / g ^ 2 - 1) =
            d + l + (g - 1) * (K - 1 + if l < u % g then 1 else 0) := by
          have hcg_uv : cg g u v 0 = 1 + if l < u % g then 1 else 0 := by
            have h1 := cg_eq_sum_carryIn hg 2 (l + g ^ 2) 0 u (by omega) (by omega) (by
              rw [pow_succ]; have : 2 * g ^ 2 ≤ g ^ 2 * g := Nat.mul_le_mul_left _ hg; omega)
            rw [show l + g ^ 2 - 0 - u = v by omega] at h1
            rw [h1, show Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by omega)]
            have hm1 : (l + g ^ 2) % g ^ 1 = l := by
              rw [pow_one, show l + g ^ 2 = l + g * g by rw [pow_two], Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt (by omega)]
            have hm2 : (l + g ^ 2) % g ^ 2 = l := by
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hu2 : u % g ^ 2 = u := Nat.mod_eq_of_lt hu_lt
            rw [hm1, hm2, hu2, pow_one, add_zero, add_zero, if_pos (by omega : l < u)]; ring
          have hid := sg_add_carries hg (l + g ^ 2) u v 0 huv (by omega)
          have hsl : sg g (l + g ^ 2) = l + 1 := by
            rw [show l + g ^ 2 = l + g ^ 2 * 1 by ring, sg_split hg 2 l 1 (by omega),
              sg_lt hg (by omega), sg_lt hg (by omega)]
          rw [huv, Nat.add_zero, Nat.add_zero, hsl, hcg_uv] at hid
          rw [hid, hsM]
          have : (g - 1) * (1 + if l < u % g then 1 else 0) + (K - 2) * (g - 1) =
              (g - 1) * (K - 1 + if l < u % g then 1 else 0) := by
            have h1 : 1 + (K - 2) = K - 1 := by omega
            calc (g - 1) * (1 + if l < u % g then 1 else 0) + (K - 2) * (g - 1)
                = (g - 1) * (1 + (K - 2) + if l < u % g then 1 else 0) := by ring
              _ = (g - 1) * (K - 1 + if l < u % g then 1 else 0) := by rw [h1]
          omega
        rw [hsum_c1] at hpi0
        rcases hcond with ⟨rfl, rfl, hK_ev⟩ | ⟨_, hg_ev, hnsq, hodd⟩ | ⟨_, hg_odd, hnsq, hdl_ev, hnotR⟩
        · -- `g = 2, l = 1, K` even: `u, v ∈ {1, 2, 3}` with `u + v = 5`, so `u % 2 ≤ 1`, hence `¬ (1 < u % 2)`!
          have hu_mod : ¬ (1 < u % 2) := by omega
          rw [if_neg hu_mod, add_zero] at hpi0
          have : d = 1 := by omega
          omega
        · -- `g ≥ 4` even, not squarefree: `u % g ≠ 0` and `v % g ≠ 0` (since `∃ p₀, p₀² ∣ g` and `u, v ∈ S2X g`),
          -- so `l < u % g` is forced (if `u % g ≤ l ≤ 1`, then `u % g = 1, l = 1`, giving `v % g = 0`, contradiction)!
          have hlu : l < u % g := by
            rw [Nat.squarefree_iff_prime_squarefree] at hnsq; push Not at hnsq
            rcases hnsq with ⟨p0, hp0, hp02⟩
            have hu_ne : u % g ≠ 0 := fun h0 =>
              hlp.1 p0 hp0 (dvd_trans (dvd_pow_self p0 (by norm_num)) (by simpa [sq] using hp02))
                (dvd_trans (by simpa [sq] using hp02) (Nat.dvd_of_mod_eq_zero h0))
            have hv_ne : v % g ≠ 0 := fun h0 =>
              hlp.2.1 p0 hp0 (dvd_trans (dvd_pow_self p0 (by norm_num)) (by simpa [sq] using hp02))
                (dvd_trans (by simpa [sq] using hp02) (Nat.dvd_of_mod_eq_zero h0))
            have hsum_mod : (u + v) % g = l := by
              rw [huv, show l + g ^ 2 = l + g * g by rw [pow_two], Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt (by omega)]
            by_contra hle; push Not at hle
            have : u % g = 1 ∧ l = 1 := by omega
            have hv0 : v % g = 0 := by
              rw [Nat.add_mod] at hsum_mod
              have := Nat.mod_lt v (show 0 < g by omega)
              omega
            exact hv_ne hv0
          rw [if_pos hlu, show K - 1 + 1 = K by omega] at hpi0
          have : (d + l + (g - 1) * K) % 2 = (d + l + K) % 2 := by
            rw [Nat.add_mod, Nat.mul_mod, show (g - 1) % 2 = 1 by omega, one_mul, Nat.mod_mod, ← Nat.add_mod]
          omega
        · -- `g ≥ 9` odd, not squarefree: same proof that `l < u % g`!
          have hlu : l < u % g := by
            rw [Nat.squarefree_iff_prime_squarefree] at hnsq; push Not at hnsq
            rcases hnsq with ⟨p0, hp0, hp02⟩
            have hu_ne : u % g ≠ 0 := fun h0 =>
              hlp.1 p0 hp0 (dvd_trans (dvd_pow_self p0 (by norm_num)) (by simpa [sq] using hp02))
                (dvd_trans (by simpa [sq] using hp02) (Nat.dvd_of_mod_eq_zero h0))
            have hv_ne : v % g ≠ 0 := fun h0 =>
              hlp.2.1 p0 hp0 (dvd_trans (dvd_pow_self p0 (by norm_num)) (by simpa [sq] using hp02))
                (dvd_trans (by simpa [sq] using hp02) (Nat.dvd_of_mod_eq_zero h0))
            have hsum_mod : (u + v) % g = l := by
              rw [huv, show l + g ^ 2 = l + g * g by rw [pow_two], Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt (by omega)]
            by_contra hle; push Not at hle
            have : u % g = 1 ∧ l = 1 := by omega
            have hv0 : v % g = 0 := by
              rw [Nat.add_mod] at hsum_mod
              have := Nat.mod_lt v (show 0 < g by omega)
              omega
            exact hv_ne hv0
          rw [if_pos hlu, show K - 1 + 1 = K by omega] at hpi0
          exact hnotR hpi0.2
  refine ⟨hmain, fun hn11 hnf1 hnf2 => ?_⟩
  have hrs : RuleSolvable g A n := by
    by_contra hno
    rcases hmain.1 hno with h | h
    · exact hnf1 h
    · exact hnf2 h
  exact D9.structure_ii g hg A n (by simpa [A] using hn11) hrs

end DigitSums.D9BgrSq

#print axioms DigitSums.D9BgrSq.cg_eq_sum_carryIn
#print axioms DigitSums.D9BgrSq.lem_bgr_sq_carry
#print axioms DigitSums.D9BgrSq.prop_bgr_sq_cex
#print axioms DigitSums.D9BgrSq.cex_27_54_Zsq
#print axioms DigitSums.D9BgrSq.cex_27_54_sol
#print axioms DigitSums.D9BgrSq.exists_two_squarefree_sum
#print axioms DigitSums.D9BgrSq.thm_bgr_sq_closed_i
#print axioms DigitSums.D9BgrSq.thm_bgr_sq_closed_ii
