import Mathlib

/-!
# P22 / D18 KMP Failure-Transition Majorization and Bell-Pattern Reduction (`L064`, Parts 2 & 3)

Formalizes the KMP failure-transition majorization and Bell-pattern reductions from
Theorem `thm:asymp_base10_all` and Lemma `lem:d18-kmp-tree` in
`notes/round4-2026-11-25/papers-staging/D18-forbidden-substring-primes/forbidden_substring_primes.tex`
(MD5 `c12ab6c59f82f908cad1636dba9911ac`):

1. `kmpFail`: the KMP failure function `π : Fin L → Fin L` sending `s > 0` to the longest proper
   border length `t < s` of `w[:s]` (and `0 ↦ 0`), with `kmpFail_lt` (`π(s) ≤ s - 1` for `s > 0`)
   and `kmpFail_le` (`π(s) ≤ s` for all `s`).
2. `wordFailureMatrix` & `majorantMatrix`: explicit definitions of the word-specific nonnegative
   matrix `A_w` (distributing failure-transition mass `c i s ≥ 0` from state `s` to `f s ≤ s`)
   and the shift-to-`s` majorant `M_ub`.
3. `failure_majorize_vec`, `kmp_failure_majorize_vec`, and `collatz_wielandt_majorize`:
   for any non-decreasing vector `u : Fin L → ℝ`, `(A_w u)_i ≤ (M_ub u)_i` for all `i`, transferring
   any Collatz–Wielandt upper bound `M_ub u ≤ Λ u` to `A_w u ≤ Λ u` word-independently.
4. `SameEqPattern`, `kmpFail_eq_of_sameEqPattern`, and `borders_eq_of_sameEqPattern`:
   for ALL lengths `L` and ALL bases `b`, both the KMP failure function `π` and the border set
   `Borders(w)` depend only on the equality pattern `w i = w j`.
5. `bell4_card` (`Bell(4) = 15`) and `nonconst_bell4_card` (`Bell(4) - 1 = 14`), proved by `decide`
   over canonical restricted growth functions on `Fin 4`.
-/

namespace DigitSums.D18FailureMajorize

open scoped BigOperators

/-! ### Part 1: KMP failure function `π(s) ≤ s - 1` and borders -/

/-- `isBorder w m t` holds when `t < m`, `m ≤ L`, and `w[:t] = w[m - t : m]`. -/
def isBorder {L b : ℕ} (w : Fin L → Fin b) (m t : ℕ) : Prop :=
  ∃ (hm : m ≤ L) (ht : t < m),
  ∀ k : ℕ, (hk : k < t) →
    w ⟨k, by omega⟩ = w ⟨m - t + k, by omega⟩

instance instDecidableIsBorder {L b : ℕ} (w : Fin L → Fin b) (m t : ℕ) :
    Decidable (isBorder w m t) := by
  unfold isBorder
  infer_instance

lemma isBorder_zero {L b : ℕ} (w : Fin L → Fin b) {m : ℕ} (hm0 : 0 < m) (hmL : m ≤ L) :
    isBorder w m 0 :=
  ⟨hmL, hm0, fun k hk => by omega⟩

/-- Set of proper border lengths `t < s` of `w[:s]` (for `s : Fin L`). -/
def failBorderSet {L b : ℕ} (w : Fin L → Fin b) (s : Fin L) : Finset ℕ :=
  (Finset.range s.val).filter (fun t => isBorder w s.val t)

lemma zero_mem_failBorderSet {L b : ℕ} (w : Fin L → Fin b) {s : Fin L} (hs : 0 < s.val) :
    0 ∈ failBorderSet w s := by
  simp only [failBorderSet, Finset.mem_filter, Finset.mem_range]
  exact ⟨hs, isBorder_zero w hs (le_of_lt s.isLt)⟩

/-- The KMP failure function `π : Fin L → Fin L`:
    for `s = 0`, `π(0) = 0`; for `s > 0`, `π(s)` is the largest proper border length `t < s`
    of `w[:s]`. -/
def kmpFail {L b : ℕ} (w : Fin L → Fin b) (s : Fin L) : Fin L :=
  if hs : 0 < s.val then
    let t := (failBorderSet w s).max' ⟨0, zero_mem_failBorderSet w hs⟩
    have ht_mem : t ∈ failBorderSet w s := Finset.max'_mem _ _
    have ht_lt : t < s.val := (Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1)
    ⟨t, lt_trans ht_lt s.isLt⟩
  else
    s

/-- **Strict decrease of the KMP failure function:** `π(s) < s` (i.e. `π(s) ≤ s - 1`) for `s > 0`. -/
theorem kmpFail_lt {L b : ℕ} (w : Fin L → Fin b) {s : Fin L} (hs : 0 < s.val) :
    (kmpFail w s).val < s.val := by
  unfold kmpFail
  simp only [hs, ↓reduceDIte]
  have ht_mem := Finset.max'_mem (failBorderSet w s) ⟨0, zero_mem_failBorderSet w hs⟩
  exact Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1

/-- **Non-strict bound:** `π(s) ≤ s` for every state `s : Fin L`. -/
theorem kmpFail_le {L b : ℕ} (w : Fin L → Fin b) (s : Fin L) :
    (kmpFail w s).val ≤ s.val := by
  by_cases hs : 0 < s.val
  · exact le_of_lt (kmpFail_lt w hs)
  · unfold kmpFail
    simp only [hs, ↓reduceDIte, le_rfl]

/-- The full-word border set `Borders(w) := {1 ≤ t < L : w[:t] = w[L - t :]}` from `lem:d18-kmp-tree`. -/
def borders {L b : ℕ} (w : Fin L → Fin b) : Finset ℕ :=
  (Finset.Ico 1 L).filter (fun t => isBorder w L t)

/-! ### Part 2: Failure-transition majorization `(A_w u)_i ≤ (M_ub u)_i` -/

/-- Word-specific nonnegative matrix `A_w` combining direct/common transitions `B i j` with
    failure transitions `s → f s` carrying nonnegative weight `c i s`. -/
def wordFailureMatrix {L : ℕ} (B c : Matrix (Fin L) (Fin L) ℝ) (f : Fin L → Fin L) :
    Matrix (Fin L) (Fin L) ℝ :=
  fun i j => B i j + ∑ s : Fin L, if f s = j then c i s else 0

/-- Word-independent shift-to-`s` majorant matrix `M_ub`: replaces each failure target `f s ≤ s`
    by `s` itself. -/
def majorantMatrix {L : ℕ} (B c : Matrix (Fin L) (Fin L) ℝ) :
    Matrix (Fin L) (Fin L) ℝ :=
  fun i j => B i j + c i j

/-- **Failure-transition majorization:** for any nonnegative failure weights `c i s ≥ 0`,
    any failure map `f` with `f s ≤ s`, and any non-decreasing vector `u : Fin L → ℝ`,
    `(A_w u)_i ≤ (M_ub u)_i` for every state `i : Fin L`. -/
theorem failure_majorize_vec {L : ℕ}
    (B c : Matrix (Fin L) (Fin L) ℝ)
    (hc : ∀ i s, 0 ≤ c i s)
    (f : Fin L → Fin L)
    (hf : ∀ s, (f s).val ≤ s.val)
    (u : Fin L → ℝ)
    (hu : Monotone u) (i : Fin L) :
    ∑ j : Fin L, wordFailureMatrix B c f i j * u j
      ≤ ∑ j : Fin L, majorantMatrix B c i j * u j := by
  unfold wordFailureMatrix majorantMatrix
  simp_rw [add_mul, Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hcollapse :
      ∀ s : Fin L,
        (∑ j : Fin L, (if f s = j then c i s else 0) * u j) = c i s * u (f s) := by
    intro s
    have hrew :
        (∑ j : Fin L, (if f s = j then c i s else 0) * u j)
          = ∑ j : Fin L, if j = f s then c i s * u j else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : f s = j
      · subst h; simp
      · have h' : j ≠ f s := fun heq => h heq.symm
        simp [h, h']
    rw [hrew, Finset.sum_ite_eq']
    simp
  simp_rw [hcollapse]
  refine Finset.sum_le_sum fun s _ => ?_
  exact mul_le_mul_of_nonneg_left (hu (hf s)) (hc i s)

/-- Specialization of `failure_majorize_vec` to the KMP failure function `f = kmpFail w`. -/
theorem kmp_failure_majorize_vec {L b : ℕ} (w : Fin L → Fin b)
    (B c : Matrix (Fin L) (Fin L) ℝ)
    (hc : ∀ i s, 0 ≤ c i s)
    (u : Fin L → ℝ)
    (hu : Monotone u) (i : Fin L) :
    ∑ j : Fin L, wordFailureMatrix B c (kmpFail w) i j * u j
      ≤ ∑ j : Fin L, majorantMatrix B c i j * u j :=
  failure_majorize_vec B c hc (kmpFail w) (kmpFail_le w) u hu i

/-- **Collatz–Wielandt transfer:** any word-independent upper bound `(M_ub u)_i ≤ Λ u_i` on a
    non-decreasing witness vector `u` immediately certifies `(A_w u)_i ≤ Λ u_i` for every word `w`. -/
theorem collatz_wielandt_majorize {L b : ℕ} (w : Fin L → Fin b)
    (B c : Matrix (Fin L) (Fin L) ℝ)
    (hc : ∀ i s, 0 ≤ c i s)
    (u : Fin L → ℝ) (hu : Monotone u) (Λ : ℝ)
    (hCW : ∀ i, ∑ j : Fin L, majorantMatrix B c i j * u j ≤ Λ * u i) :
    ∀ i, ∑ j : Fin L, wordFailureMatrix B c (kmpFail w) i j * u j ≤ Λ * u i :=
  fun i => le_trans (kmp_failure_majorize_vec w B c hc u hu i) (hCW i)

/-! ### Part 3: Equality-pattern dependence (all `L`) and `Bell(4) - 1 = 14` -/

/-- Two words `w₁, w₂` of length `L` have the same equality pattern iff `w₁ i = w₁ j ↔ w₂ i = w₂ j`. -/
def SameEqPattern {L b₁ b₂ : ℕ} (w₁ : Fin L → Fin b₁) (w₂ : Fin L → Fin b₂) : Prop :=
  ∀ i j : Fin L, w₁ i = w₁ j ↔ w₂ i = w₂ j

lemma isBorder_eq_of_sameEqPattern {L b₁ b₂ : ℕ}
    {w₁ : Fin L → Fin b₁} {w₂ : Fin L → Fin b₂}
    (hpat : SameEqPattern w₁ w₂) (m t : ℕ) :
    isBorder w₁ m t ↔ isBorder w₂ m t := by
  unfold isBorder
  constructor <;> rintro ⟨hm, ht, hEq⟩ <;> refine ⟨hm, ht, fun k hk => ?_⟩
  · exact (hpat ⟨k, by omega⟩ ⟨m - t + k, by omega⟩).mp (hEq k hk)
  · exact (hpat ⟨k, by omega⟩ ⟨m - t + k, by omega⟩).mpr (hEq k hk)

/-- **Pattern dependence of KMP failure transitions (all `L`):**
    if `w₁` and `w₂` have the same equality pattern, their KMP failure functions are identical. -/
theorem kmpFail_eq_of_sameEqPattern {L b₁ b₂ : ℕ}
    {w₁ : Fin L → Fin b₁} {w₂ : Fin L → Fin b₂}
    (hpat : SameEqPattern w₁ w₂) :
    kmpFail w₁ = kmpFail w₂ := by
  funext s
  unfold kmpFail
  by_cases hs : 0 < s.val
  · simp only [hs, ↓reduceDIte]
    have hset : failBorderSet w₁ s = failBorderSet w₂ s := by
      ext t
      simp only [failBorderSet, Finset.mem_filter, Finset.mem_range,
        isBorder_eq_of_sameEqPattern hpat]
    ext
    simp only [hset]
  · simp only [hs, ↓reduceDIte]

/-- **Pattern dependence of `Borders(w)` (all `L`):**
    if `w₁` and `w₂` have the same equality pattern, `Borders(w₁) = Borders(w₂)`. -/
theorem borders_eq_of_sameEqPattern {L b₁ b₂ : ℕ}
    {w₁ : Fin L → Fin b₁} {w₂ : Fin L → Fin b₂}
    (hpat : SameEqPattern w₁ w₂) :
    borders w₁ = borders w₂ := by
  ext t
  simp only [borders, Finset.mem_filter, Finset.mem_Ico, isBorder_eq_of_sameEqPattern hpat]

/-- Canonical restricted growth function (RGF) predicate on `Fin 4`, representing set partitions
    (equality patterns) of `{0, 1, 2, 3}` bijectively. -/
def isRGF4 (f : Fin 4 → Fin 4) : Bool :=
  (f 0).val == 0 &&
  (f 1).val ≤ 1 &&
  (f 2).val ≤ max (f 0).val (f 1).val + 1 &&
  (f 3).val ≤ max (max (f 0).val (f 1).val) (f 2).val + 1

/-- Every word `w : Fin 4 → Fin b` has the same equality pattern as a unique canonical RGF `f`.
    The total number of equality patterns on length `L = 4` is `Bell(4) = 15`. -/
theorem bell4_card :
    (Finset.univ.filter (fun f : Fin 4 → Fin 4 => isRGF4 f = true)).card = 15 := by
  decide

/-- The number of non-constant (`non-aaaa`) equality patterns of length `L = 4` is
    `Bell(4) - 1 = 14`. -/
theorem nonconst_bell4_card :
    (Finset.univ.filter (fun f : Fin 4 → Fin 4 => isRGF4 f = true ∧ ∃ i : Fin 4, f i ≠ 0)).card = 14 := by
  decide

#print axioms kmpFail_lt
#print axioms kmpFail_le
#print axioms failure_majorize_vec
#print axioms kmp_failure_majorize_vec
#print axioms collatz_wielandt_majorize
#print axioms kmpFail_eq_of_sameEqPattern
#print axioms borders_eq_of_sameEqPattern
#print axioms bell4_card
#print axioms nonconst_bell4_card

end DigitSums.D18FailureMajorize
