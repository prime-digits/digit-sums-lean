import DigitSums.D9Zpoly

/-!
# D9 (View M2): `lem:bgr-pairing-nonflat`, `tab:bgr-cases`, and `thm:bgr-conjL-all-n`

Paper: `papers/D9-carries/carries_every_base.tex` (View M2: §4.15 `lem:bgr-pairing-nonflat`,
§4.18 `tab:bgr-cases`, and Theorem `\ref{thm:bgr-conjL-all-n}`).

This module formalizes:
1. **Target 2 (`lem:bgr-pairing-nonflat`)**:
   - `lem_bgr_pairing_nonflat`: single-block non-flat pairing (`|Ψ(Y₂) - Ψ(Y₁)| = g - 1`) for
     `g ≥ 3`, `k ∈ {1, 2}`, `N_I < g^5`, `(n_2, n_3) ∉ {(0,0), (g-1,g-1)}`, `c_ε ≤ 3`, `d_ε ≤ 4`
     (reusing `D9Finish5.pairing_nonflat`).
   - `nonflat_block_tiling_count`: explicit 5-offset pigeonhole tiling of any digit window
     `[σ₀, lam)` producing disjoint 5-digit blocks `js` (`ValidBlocks σ₀ lam Q js`) with at least
     `(N_nf(n; [σ₀, lam)) - 10) / 5` good (non-flat or above-`Q`) blocks.
   - `lem_bgr_pairing_nonflat_coset`: coset exponential-sum contraction bound
     `(1 - 2 g^{-5} (1 - |cos(π(g-1)α)|))^{K_nf}` (reusing `D9PairingWired.lem_bgr_pairing_coset`).
2. **Target 3 (`tab:bgr-cases` & `thm:bgr-conjL-all-n`)**:
   - `IsFlatExtremeRun` and `row5_flat_run_pigeonhole`: non-vacuous pigeonhole bound on the actual
     base-`g` digits `digit g n` showing that any window `[A, B)` with `(N_nf(n; [A, B)) + 1) * R ≤ B - A`
     and `2 ≤ R` contains a monochromatic extreme-digit run (`0` or `g - 1`) of length `R`.
   - `InRow1`..`InRow5` and `tab_bgr_cases_exhaustive`: the five-class partition of `tab:bgr-cases`
     as stated in D9, proved exhaustive unconditionally.
   - Named `Prop` specifications for the D9 analytic inputs (`Prop_thm_bgr_Rpoly`, `Prop_cor_bgr_WS`,
     `Prop_cor_bgr_topband`, `Prop_thm_bgr_midband`, `Prop_thm_bgr_waveguide_L1`,
     `Prop_thm_bgr_even_arcs`, `Prop_thm_bgr_N`, `Prop_lem_bgr_int_active`), zero `axiom`s.
   - `thm_bgr_conjL_all_n`: the full five-class assembly, equivalence `(i) ↔ (ii) ↔ (iii)` (reusing
     `D9EveryN.thm_closed_b`), prime-weighted asymptotic, and unconditional lower bound
     `≥ c*(g) n / √(log_g n)` with `c*(g) = (1/√2) min(c_R(g), c_0(g)/2)`.

All digit, carry, local-admissibility, and solution definitions are reused directly from
`D9EveryN`, `D9Finish5`, `D9Contraction`, `D9PairingWired`, and `D9Zpoly`.
-/

namespace DigitSums
namespace D9M2CaseSplitWhole

open DigitSums.D9 DigitSums.D9Complete DigitSums.D9EveryN DigitSums.D9Finish5
open DigitSums.D9Contraction DigitSums.D9PairingWired DigitSums.D9Combinatorics DigitSums.D9Zpoly
open Finset Real

/-! ## 1. Target 2: `lem:bgr-pairing-nonflat` and 5-offset non-flat block tiling count -/

/-- **Lemma `lem:bgr-pairing-nonflat` (single-block algebraic pairing).**
Paper: D9 §4.15, Lemma \ref{lem:bgr-pairing-nonflat}:
Let `g ≥ 3`, `k ∈ {1, 2}`, and `N_I < g^5` have `(n_2, n_3) ∉ {(0,0), (g-1,g-1)}`.
For any incoming carries `c_ε ≤ 3` and incoming borrows `d_ε ≤ 4`, there exist `Y_1 ≠ Y_2 ∈ [0, g^5)`
with identical outgoing carries and borrows for every `ε` and `|Ψ(Y_2) - Ψ(Y_1)| = g - 1`. -/
theorem lem_bgr_pairing_nonflat {g NI k : ℕ} (hg : 3 ≤ g) (hNI : NI < g ^ 5)
    (hk : k = 1 ∨ k = 2) (c d : Finset (Fin k) → ℕ)
    (hc : ∀ ε, c ε ≤ 3) (hd : ∀ ε, d ε ≤ 4)
    (hnf : IsNonFlat g (n2 g NI) (n3 g NI)) :
    PairConcl g NI k c d ((g : ℤ) - 1) :=
  pairing_nonflat hg hNI hk c d hc hd hnf

/-- Bridge between the 5-digit block extractor `n2` and `digit g n (j + 2)`. -/
theorem n2_block_eq_digit {g : ℕ} (_hg : 2 ≤ g) (n j : ℕ) :
    n2 g (n / g ^ j % g ^ 5) = digit g n (j + 2) := by
  unfold n2 digit
  have h1 : n / g ^ j % g ^ 5 / g ^ 2 % g = (n / g ^ j / g ^ 2) % g := by
    have hpow : g ^ 5 = (g * g ^ 2) * g ^ 2 := by ring
    rw [hpow, Nat.mod_mul_left_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_right g _)]
  rw [h1, Nat.div_div_eq_div_mul, ← pow_add]

/-- Bridge between the 5-digit block extractor `n3` and `digit g n (j + 3)`. -/
theorem n3_block_eq_digit {g : ℕ} (_hg : 2 ≤ g) (n j : ℕ) :
    n3 g (n / g ^ j % g ^ 5) = digit g n (j + 3) := by
  unfold n3 digit
  have h1 : n / g ^ j % g ^ 5 / g ^ 3 % g = (n / g ^ j / g ^ 3) % g := by
    have hpow : g ^ 5 = (g * g) * g ^ 3 := by ring
    rw [hpow, Nat.mod_mul_left_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_right g _)]
  rw [h1, Nat.div_div_eq_div_mul, ← pow_add]

/-- Every block `[j, j + 5)` whose middle pair `(n_{j+2}, n_{j+3})` is non-flat is a good block. -/
theorem isGoodBlock_of_nonFlat {g n Q j : ℕ} (hg : 2 ≤ g)
    (hnf : IsNonFlat g (digit g n (j + 2)) (digit g n (j + 3))) :
    IsGoodBlock g n Q j := by
  right
  rw [n2_block_eq_digit hg n j, n3_block_eq_digit hg n j]
  exact hnf

/-- Helper: constructing a valid list of 5-spaced blocks from a sorted list of indices. -/
private theorem validBlocks_of_chain {lam Q : ℕ} :
    ∀ (l : List ℕ) (σ : ℕ),
      σ ≤ lam →
      (∀ j ∈ l, σ ≤ j ∧ j + 5 ≤ lam ∧ (j + 5 ≤ Q ∨ Q ≤ j)) →
      l.Pairwise (fun a b => a + 5 ≤ b) →
      ValidBlocks σ lam Q l := by
  intro l
  induction l with
  | nil => intro σ hσ _ _; exact hσ
  | cons j rest ih =>
    intro σ hσ hall hpw
    have hj := hall j (by simp)
    rw [List.pairwise_cons] at hpw
    refine ⟨hj.1, hj.2.1, hj.2.2, ih (j + 5) hj.2.1 ?_ hpw.2⟩
    intro x hx
    have hx_all := hall x (by simp [hx])
    exact ⟨hpw.1 x hx, hx_all.2.1, hx_all.2.2⟩

/-- **Non-flat 5-digit block tiling count (5-offset pigeonhole).**
For any `g ≥ 3`, `n`, window `[σ₀, lam)` with `σ₀ ≤ lam`, and cutoff `Q`, there exists a list
`js` of disjoint 5-digit blocks inside `[σ₀, lam)` avoiding straddling `Q` (`ValidBlocks σ₀ lam Q js`)
with at least `(N_nf(n; [σ₀, lam)) - 10) / 5` good (non-flat or above-`Q`) blocks. -/
theorem nonflat_block_tiling_count {g n σ₀ lam Q : ℕ} (hg : 3 ≤ g) (hσ : σ₀ ≤ lam) :
    ∃ js : List ℕ,
      ValidBlocks σ₀ lam Q js ∧
      (Nnf g n σ₀ lam - 10) / 5 ≤ (js.filter (fun j => decide (IsGoodBlock g n Q j))).length := by
  -- For each offset `r ∈ {0, 1, 2, 3, 4}`, build the 5-spaced block list `blocks r`
  let blocks : ℕ → List ℕ := fun r =>
    ((List.range (lam / 5 + 1)).map (fun m => σ₀ + r + 5 * m)).filter
      (fun j => decide (j + 5 ≤ lam ∧ (j + 5 ≤ Q ∨ Q ≤ j)))
  have hvalid : ∀ r, ValidBlocks σ₀ lam Q (blocks r) := by
    intro r
    refine validBlocks_of_chain (blocks r) σ₀ hσ ?_ ?_
    · intro j hj
      simp only [blocks, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq] at hj
      rcases hj.1 with ⟨m, -, rfl⟩
      exact ⟨by omega, hj.2.1, hj.2.2⟩
    · apply List.Pairwise.filter
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (fun {a b} hab => by omega)
  -- Interior non-flat pairs in `[σ₀ + 2, lam - 3)` not straddling `Q`
  set NF := (range (lam - σ₀ - 1)).filter
    (fun k => IsNonFlat g (digit g n (σ₀ + k)) (digit g n (σ₀ + k + 1)))
  have hNF_card : NF.card = Nnf g n σ₀ lam := rfl
  -- Excluded indices: `k < 2`, `lam - σ₀ - 3 ≤ k`, or `σ₀ + k - 2 < Q < σ₀ + k + 3` (at most 5 values)
  set Excl : Finset ℕ :=
    (range (lam - σ₀ - 1)).filter (fun k =>
      k < 2 ∨ lam - σ₀ ≤ k + 3 ∨ (σ₀ + k < Q + 2 ∧ Q < σ₀ + k + 3))
  have hExcl_card : Excl.card ≤ 10 := by
    set E1 : Finset ℕ := {0, 1}
    set E2 : Finset ℕ := {lam - σ₀ - 3, lam - σ₀ - 2, lam - σ₀ - 1}
    set E3 : Finset ℕ := {Q - σ₀ - 2, Q - σ₀ - 1, Q - σ₀, Q - σ₀ + 1, Q - σ₀ + 2}
    have hsub : Excl ⊆ E1 ∪ (E2 ∪ E3) := by
      intro k hk
      simp only [Excl, mem_filter, mem_range] at hk
      simp only [E1, E2, E3, mem_union, mem_insert, mem_singleton]
      rcases hk.2 with h1 | h2 | ⟨h3, h4⟩
      · left; omega
      · right; left; omega
      · right; right; omega
    have c1 : E1.card ≤ 2 := (card_insert_le _ _).trans (by simp)
    have c2 : E2.card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
    have c3 : E3.card ≤ 5 := by
      have a1 : ({Q - σ₀ + 1, Q - σ₀ + 2} : Finset ℕ).card ≤ 2 := (card_insert_le _ _).trans (by simp)
      have a2 : ({Q - σ₀, Q - σ₀ + 1, Q - σ₀ + 2} : Finset ℕ).card ≤ 3 :=
        (card_insert_le _ _).trans (by omega)
      have a3 : ({Q - σ₀ - 1, Q - σ₀, Q - σ₀ + 1, Q - σ₀ + 2} : Finset ℕ).card ≤ 4 :=
        (card_insert_le _ _).trans (by omega)
      exact (card_insert_le _ _).trans (by omega)
    have cu1 := card_le_card hsub
    have cu2 := card_union_le E1 (E2 ∪ E3)
    have cu3 := card_union_le E2 E3
    omega
  set GoodIdx := NF \ Excl
  have hGoodIdx_card : Nnf g n σ₀ lam - 10 ≤ GoodIdx.card := by
    have h1 : NF.card ≤ GoodIdx.card + Excl.card := by
      have hsub : NF ⊆ GoodIdx ∪ Excl := fun k hk => by
        by_cases he : k ∈ Excl
        · exact mem_union_right _ he
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hk, he⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    omega
  -- Map each `k ∈ GoodIdx` to `(r, j)` where `r = (k - 2) % 5` and `j = σ₀ + k - 2 ∈ blocks r`
  have hgood_sum : GoodIdx.card ≤
      ∑ r ∈ range 5, ((blocks r).filter (fun j => decide (IsGoodBlock g n Q j))).length := by
    have hpart : GoodIdx.card = ∑ r ∈ range 5, (GoodIdx.filter (fun k => (k - 2) % 5 = r)).card := by
      exact Finset.card_eq_sum_card_fiberwise (f := fun k => (k - 2) % 5) (s := GoodIdx)
        (t := range 5) (fun k _ => mem_range.mpr (Nat.mod_lt _ (by omega)))
    rw [hpart]
    refine sum_le_sum fun r hr => ?_
    have hr5 : r < 5 := mem_range.mp hr
    set Gr := GoodIdx.filter (fun k => (k - 2) % 5 = r)
    set Lr := (blocks r).filter (fun j => decide (IsGoodBlock g n Q j))
    have hnodup : Lr.Nodup := by
      apply List.Nodup.filter
      apply List.Nodup.filter
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro a _ b _ heq; omega
    rw [← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_le_card_of_injOn (fun k => σ₀ + k - 2) ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, Gr, GoodIdx, NF, Excl, mem_filter, mem_sdiff, mem_range] at hk
      have hk_ge2 : 2 ≤ k := by by_contra h; exact hk.1.2 ⟨hk.1.1.1, Or.inl (by omega)⟩
      have hk_hi : k + 3 < lam - σ₀ := by by_contra h; exact hk.1.2 ⟨hk.1.1.1, Or.inr (Or.inl (by omega))⟩
      have hk_Q : σ₀ + k - 2 + 5 ≤ Q ∨ Q ≤ σ₀ + k - 2 := by
        by_contra h
        push Not at h
        exact hk.1.2 ⟨hk.1.1.1, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
      have hj_eq : σ₀ + k - 2 = σ₀ + r + 5 * ((k - 2) / 5) := by omega
      have hm_lt : (k - 2) / 5 < lam / 5 + 1 := by omega
      simp only [Finset.mem_coe, Lr, blocks, List.mem_toFinset, List.mem_filter, List.mem_map,
        List.mem_range, decide_eq_true_eq]
      refine ⟨⟨⟨(k - 2) / 5, hm_lt, hj_eq.symm⟩, by omega, hk_Q⟩, ?_⟩
      apply isGoodBlock_of_nonFlat (by omega)
      have e1 : σ₀ + k - 2 + 2 = σ₀ + k := by omega
      have e2 : σ₀ + k - 2 + 3 = σ₀ + k + 1 := by omega
      rw [e1, e2]; exact hk.1.1.2
    · intro k1 hk1 k2 hk2 heq
      dsimp only at heq
      simp only [Finset.mem_coe, Gr, GoodIdx, NF, Excl, mem_filter, mem_sdiff, mem_range] at hk1 hk2
      have h1 : 2 ≤ k1 := by by_contra h; exact hk1.1.2 ⟨hk1.1.1.1, Or.inl (by omega)⟩
      have h2 : 2 ≤ k2 := by by_contra h; exact hk2.1.2 ⟨hk2.1.1.1, Or.inl (by omega)⟩
      omega
  -- Pigeonhole over `r ∈ range 5`
  have hex_r : ∃ r ∈ range 5,
      (Nnf g n σ₀ lam - 10) / 5 ≤ ((blocks r).filter (fun j => decide (IsGoodBlock g n Q j))).length := by
    by_contra hnone
    push Not at hnone
    have hlt_sum : ∑ r ∈ range 5, ((blocks r).filter (fun j => decide (IsGoodBlock g n Q j))).length ≤
        5 * ((Nnf g n σ₀ lam - 10) / 5) - 5 := by
      -- Actually if `(Nnf - 10) / 5 = 0`, `hnone` gives `< 0` which is already absurd!
      have hpos : 1 ≤ (Nnf g n σ₀ lam - 10) / 5 := by
        have := hnone 0 (by simp); omega
      calc ∑ r ∈ range 5, ((blocks r).filter (fun j => decide (IsGoodBlock g n Q j))).length
          ≤ ∑ _r ∈ range 5, ((Nnf g n σ₀ lam - 10) / 5 - 1) :=
            sum_le_sum fun r hr => by have := hnone r hr; omega
        _ = 5 * ((Nnf g n σ₀ lam - 10) / 5 - 1) := by simp
        _ = 5 * ((Nnf g n σ₀ lam - 10) / 5) - 5 := by rw [Nat.mul_sub_left_distrib, mul_one]
    have hpos : 1 ≤ (Nnf g n σ₀ lam - 10) / 5 := by
      have := hnone 0 (by simp); omega
    omega
  obtain ⟨r, -, hr_ge⟩ := hex_r
  exact ⟨blocks r, hvalid r, hr_ge⟩

/-- **Lemma `lem:bgr-pairing-nonflat` (coset exponential-sum contraction).**
Paper: D9 §4.15: combining `D9PairingWired.lem_bgr_pairing_coset` with the non-flat block count
`K_nf = (js.filter (IsGoodBlock g N Q)).length` gives contraction
`(1 - 2 g^{-5} (1 - |cos(π(g-1)α)|))^{K_nf}` on every coset `y₀ + g^{σ₀} x`. -/
theorem lem_bgr_pairing_nonflat_coset {g k lam Q N σ₀ y₀ : ℕ} (hg : 3 ≤ g) (hk : k = 1 ∨ k = 2)
    (hy₀ : y₀ < g ^ σ₀) (α : ℝ) (js : List ℕ) (h : Finset (Fin k) → ℕ)
    (hvalid : ValidBlocks σ₀ lam Q js)
    (hshifts : ShiftsMatchBlocks g k σ₀ (fun ε => h ε / g ^ σ₀) js)
    (hQσ : Q = 0 ∨ σ₀ ≤ Q) :
    ‖(1 / ((g ^ (lam - σ₀) : ℕ) : ℂ)) *
        ∑ x ∈ Finset.range (g ^ (lam - σ₀)),
          ee (α * (cosetPhase g k lam (min lam Q) N h (fun _ => 0) (fun _ => 0) (y₀ + g ^ σ₀ * x) : ℝ))‖ ≤
      (1 - 2 / ((g ^ 5 : ℕ) : ℝ) * (1 - |Real.cos (Real.pi * ((g : ℝ) - 1) * α)|)) ^
        (js.filter (fun j => decide (IsGoodBlock g N Q j))).length :=
  (lem_bgr_pairing_coset hg hk hy₀ α js h hvalid hshifts hQσ).2

/-! ## 2. Target 3 (Part A): Non-vacuous Row-5 flat extreme-digit run pigeonhole bound -/

/-- A flat extreme-digit run `[a, b)` in the base-`g` expansion of `n`: every digit in `[a, b)`
equals a single extreme digit `d ∈ {0, g - 1}`. -/
def IsFlatExtremeRun (g n a b : ℕ) : Prop :=
  a ≤ b ∧ ∃ d, (d = 0 ∨ d = g - 1) ∧ ∀ j, a ≤ j → j < b → digit g n j = d

/-- If an interval `[a, a + R)` of length `R ≥ 2` contains no non-flat adjacent pair,
then it is a flat extreme-digit run (`IsFlatExtremeRun g n a (a + R)`). -/
theorem isFlatExtremeRun_of_no_nonFlat {g n a R : ℕ} (_hg : 3 ≤ g) (hR : 2 ≤ R)
    (hflat : ∀ k < R - 1, ¬ IsNonFlat g (digit g n (a + k)) (digit g n (a + k + 1))) :
    IsFlatExtremeRun g n a (a + R) := by
  have h0 := hflat 0 (by omega)
  unfold IsNonFlat at h0
  push Not at h0
  have hpair : ∀ k < R - 1,
      (digit g n (a + k) = 0 ∧ digit g n (a + k + 1) = 0) ∨
      (digit g n (a + k) = g - 1 ∧ digit g n (a + k + 1) = g - 1) := by
    intro k hk
    have h := hflat k hk
    unfold IsNonFlat at h
    by_cases h0' : digit g n (a + k) = 0 ∧ digit g n (a + k + 1) = 0
    · exact Or.inl h0'
    · exact Or.inr (by tauto)
  refine ⟨by omega, digit g n a, ?_, ?_⟩
  · rcases hpair 0 (by omega) with ⟨h, -⟩ | ⟨h, -⟩
    · left; simpa using h
    · right; simpa using h
  · intro j hja hjb
    have haux : ∀ m < R, digit g n (a + m) = digit g n a := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        rcases hpair k (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [show a + (k + 1) = a + k + 1 by omega, h2, ← h1, hprev]
        · rw [show a + (k + 1) = a + k + 1 by omega, h2, ← h1, hprev]
    have := haux (j - a) (by omega)
    rwa [show a + (j - a) = j by omega] at this

/-- **Row-5 flat extreme-digit run pigeonhole bound (non-vacuous, on actual `digit g n`).**
Paper: D9 §4.18 (Row 5 of `tab:bgr-cases`, proof of `thm:bgr-conjL-all-n`):
In any base `g ≥ 3`, if a digit window `[A, B)` has `N_nf(n; [A, B))` non-flat adjacent pairs
and `(N_nf(n; [A, B)) + 1) * R ≤ B - A` with `2 ≤ R`, then `[A, B)` contains a flat extreme-digit
run `[a, a + R)` of length `R` (`IsFlatExtremeRun g n a (a + R)`). -/
theorem row5_flat_run_pigeonhole {g n A B R : ℕ} (hg : 3 ≤ g) (hR : 2 ≤ R)
    (hlen : (Nnf g n A B + 1) * R ≤ B - A) :
    ∃ a, A ≤ a ∧ a + R ≤ B ∧ IsFlatExtremeRun g n a (a + R) := by
  by_contra hnone
  push Not at hnone
  have hpos_len : 2 ≤ (Nnf g n A B + 1) * R := by nlinarith
  have hAB : A + (Nnf g n A B + 1) * R ≤ B := by omega
  -- Every block `m ∈ range (Nnf g n A B + 1)` has `A + m * R + R ≤ B`, hence contains a non-flat pair!
  have hblock_nf : ∀ m < Nnf g n A B + 1,
      ∃ k < R - 1, IsNonFlat g (digit g n (A + m * R + k)) (digit g n (A + m * R + k + 1)) := by
    intro m hm
    have hle : A + m * R + R ≤ B := by
      have : (m + 1) * R ≤ (Nnf g n A B + 1) * R := Nat.mul_le_mul_right R (by omega)
      have : m * R + R = (m + 1) * R := by ring
      omega
    have hnot_flat := hnone (A + m * R) (by omega) hle
    by_contra hno
    push Not at hno
    exact hnot_flat (isFlatExtremeRun_of_no_nonFlat hg hR hno)
  choose k_of hk_lt hk_nf using hblock_nf
  -- Map `m ↦ m * R + k_of m` injectively into the `Nnf g n A B`-element set of non-flat pairs in `[A, B)`!
  set NF := (range (B - A - 1)).filter
    (fun idx => IsNonFlat g (digit g n (A + idx)) (digit g n (A + idx + 1)))
  have hNF_card : NF.card = Nnf g n A B := rfl
  have hcard : Nnf g n A B + 1 ≤ NF.card := by
    rw [← card_range (Nnf g n A B + 1)]
    refine Finset.card_le_card_of_injOn
      (fun m => if hm : m < Nnf g n A B + 1 then m * R + k_of m hm else 0) ?_ ?_
    · intro m hm
      have hm' : m < Nnf g n A B + 1 := mem_range.mp (Finset.mem_coe.mp hm)
      simp only [hm', ↓reduceDIte, Finset.mem_coe, NF, mem_filter, mem_range]
      have hkm : k_of m hm' < R - 1 := hk_lt m hm'
      have hmul : m * R + R ≤ B - A := by
        have : (m + 1) * R ≤ B - A := le_trans (Nat.mul_le_mul_right R (by omega)) hlen
        have : m * R + R = (m + 1) * R := by ring
        omega
      refine ⟨by omega, ?_⟩
      have e1 : A + (m * R + k_of m hm') = A + m * R + k_of m hm' := by omega
      rw [e1]; exact hk_nf m hm'
    · intro m1 hm1 m2 hm2 heq
      have h1 : m1 < Nnf g n A B + 1 := mem_range.mp (Finset.mem_coe.mp hm1)
      have h2 : m2 < Nnf g n A B + 1 := mem_range.mp (Finset.mem_coe.mp hm2)
      dsimp only at heq
      simp only [h1, h2, ↓reduceDIte] at heq
      have hk1 : k_of m1 h1 < R := lt_trans (hk_lt m1 h1) (by omega)
      have hk2 : k_of m2 h2 < R := lt_trans (hk_lt m2 h2) (by omega)
      have hdiv : m1 = m2 := by
        have d1 : (m1 * R + k_of m1 h1) / R = m1 := by
          rw [mul_comm, Nat.mul_add_div (by omega : 0 < R), Nat.div_eq_of_lt hk1, add_zero]
        have d2 : (m2 * R + k_of m2 h2) / R = m2 := by
          rw [mul_comm, Nat.mul_add_div (by omega : 0 < R), Nat.div_eq_of_lt hk2, add_zero]
        rw [← d1, ← d2, heq]
      exact hdiv
  omega

/-! ## 3. Target 3 (Part B): Exhaustive 5-class partition (`tab:bgr-cases`) -/

/-- Upper-mid cutoff `L - ⌈(ln L)^6⌉` from `tab:bgr-cases`. -/
noncomputable def topCutoff (L : ℕ) : ℕ :=
  L - Nat.ceil ((Real.log L) ^ 6)

/-- Lower-mid start `⌊0.26 L⌋` from `tab:bgr-cases`. -/
noncomputable def loMidStart (L : ℕ) : ℕ :=
  Nat.floor ((26 / 100 : ℝ) * (L : ℝ))

/-- Middle-band upper end `⌊0.74 L⌋` from `tab:bgr-cases`. -/
noncomputable def midEnd (L : ℕ) : ℕ :=
  Nat.floor ((74 / 100 : ℝ) * (L : ℝ))

/-- `⌈L / 2⌉` from `tab:bgr-cases`. -/
def halfCeil (L : ℕ) : ℕ := (L + 1) / 2

/-- `⌈2 L / 3⌉` from `tab:bgr-cases`. -/
def twoThirdsCeil (L : ℕ) : ℕ := (2 * L + 2) / 3

/-- **Row 1 of `tab:bgr-cases` (`thm:bgr-Rpoly`, locked)**: `N_nf(n) ≤ L^κ`. -/
def InRow1 (g n L : ℕ) (κ : ℝ) : Prop :=
  (NnfAll g n L : ℝ) ≤ (L : ℝ) ^ κ

/-- **Row 2 of `tab:bgr-cases` (`cor:bgr-WS`, `A = 1`, active middle)**:
`N_nf(n; [L/2, 0.74 L)) ≥ C_WS(g, 1) (ln L)^2`. -/
def InRow2 (g n L : ℕ) (C_WS : ℝ) : Prop :=
  C_WS * (Real.log L) ^ 2 ≤ (Nnf g n (L / 2) (midEnd L) : ℝ)

/-- **Row 3 of `tab:bgr-cases` (`cor:bgr-topband`, active top)**:
`N_nf(n; [⌈L/2⌉, ⌈2L/3⌉)) ≤ (ln L)^3 - 1` and `N_nf(n; [⌈2L/3⌉, L - ⌈(ln L)^6⌉)) ≥ T₂(g, L)`. -/
def InRow3 (g n L : ℕ) (T2 : ℝ) : Prop :=
  (Nnf g n (halfCeil L) (twoThirdsCeil L) : ℝ) ≤ (Real.log L) ^ 3 - 1 ∧
  T2 ≤ (Nnf g n (twoThirdsCeil L) (topCutoff L) : ℝ)

/-- **Row 4 of `tab:bgr-cases` (`thm:bgr-midband`, active mid-band)**:
`N_nf(n; [L/2, L - ⌈(ln L)^6⌉)) < C₀(g) (ln L)^4` and `N_nf(n; [0.26 L, L/2)) ≥ (ln L)^13`. -/
def InRow4 (g n L : ℕ) (C0 : ℝ) : Prop :=
  (Nnf g n (L / 2) (topCutoff L) : ℝ) < C0 * (Real.log L) ^ 4 ∧
  (Real.log L) ^ 13 ≤ (Nnf g n (loMidStart L) (L / 2) : ℝ)

/-- **Row 5 of `tab:bgr-cases` (`thm:bgr-waveguide-L1`, active quiet-middle)**:
`N_nf(n) > L^κ`, `N_nf(n; [L/2, L - ⌈(ln L)^6⌉)) < C₀(g) (ln L)^4`, and
`N_nf(n; [0.26 L, L/2)) < (ln L)^13`. -/
def InRow5 (g n L : ℕ) (κ C0 : ℝ) : Prop :=
  (L : ℝ) ^ κ < (NnfAll g n L : ℝ) ∧
  (Nnf g n (L / 2) (topCutoff L) : ℝ) < C0 * (Real.log L) ^ 4 ∧
  (Nnf g n (loMidStart L) (L / 2) : ℝ) < (Real.log L) ^ 13

/-- Monotonicity of `Nnf g n a b` in the interval `[a, b)`. -/
theorem Nnf_mono {g n a1 b1 a2 b2 : ℕ} (ha : a2 ≤ a1) (hb : b1 ≤ b2) :
    Nnf g n a1 b1 ≤ Nnf g n a2 b2 := by
  unfold Nnf countNonFlat
  refine Finset.card_le_card_of_injOn (fun k => k + (a1 - a2)) ?_ (fun _ _ _ _ h => by dsimp at h; omega)
  intro k hk
  simp only [Finset.mem_coe, mem_filter, mem_range] at hk ⊢
  refine ⟨by omega, ?_⟩
  have e1 : a2 + (k + (a1 - a2)) = a1 + k := by omega
  rw [e1]; exact hk.2

/-- Subadditivity of `Nnf` across an adjacent split `[a, b)` + `[b, c)` (plus at most 1 boundary pair). -/
theorem Nnf_split_le {g n a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    Nnf g n a c ≤ Nnf g n a b + Nnf g n b c + 1 := by
  unfold Nnf countNonFlat
  set S := (range (c - a - 1)).filter (fun k => IsNonFlat g (digit g n (a + k)) (digit g n (a + k + 1)))
  set S1 := (range (b - a - 1)).filter (fun k => IsNonFlat g (digit g n (a + k)) (digit g n (a + k + 1)))
  set S2 := (range (c - b - 1)).filter (fun k => IsNonFlat g (digit g n (b + k)) (digit g n (b + k + 1)))
  have hsub : S ⊆ S1 ∪ (S2.image (· + (b - a))) ∪ {b - a - 1} := by
    intro k hk
    simp only [S, mem_filter, mem_range] at hk
    by_cases h1 : k < b - a - 1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr h1, hk.2⟩))
    · by_cases h2 : k = b - a - 1
      · exact mem_union_right _ (mem_singleton.mpr h2)
      · apply mem_union_left; apply mem_union_right
        simp only [mem_image, S2, mem_filter, mem_range]
        refine ⟨k - (b - a), ⟨by omega, ?_⟩, by omega⟩
        have e1 : b + (k - (b - a)) = a + k := by omega
        rw [e1]; exact hk.2
  have hc1 := card_le_card hsub
  have hc2 := card_union_le (S1 ∪ S2.image (· + (b - a))) {b - a - 1}
  have hc3 := card_union_le S1 (S2.image (· + (b - a)))
  have hc4 : (S2.image (· + (b - a))).card ≤ S2.card := card_image_le
  simp only [card_singleton] at hc2
  omega

/-- **Exhaustiveness of `tab:bgr-cases` (five-class partition).**
Paper: D9 §4.18, proof of `thm:bgr-conjL-all-n` (Table `tab:bgr-cases`):
With `C₀(g) = C_IV(g) + 1` and `T₂(g, L) ≤ C_IV(g) (ln L)^4`, for any `L` large enough that
`L/2 ≤ ⌈L/2⌉ ≤ ⌈2L/3⌉ ≤ ⌊0.74 L⌋ ≤ L - ⌈(ln L)^6⌉`,
`C_WS (ln L)^2 ≤ (ln L)^3 - 1`, and `C_WS (ln L)^2 + 1 < (ln L)^4`,
every integer `n` falls into at least one of Rows 1–5 of `tab:bgr-cases`.  100% unconditional. -/
theorem tab_bgr_cases_exhaustive {g n L : ℕ} {κ C_WS T2 C_IV : ℝ}
    (h1 : L / 2 ≤ halfCeil L) (h2 : halfCeil L ≤ twoThirdsCeil L)
    (h3 : twoThirdsCeil L ≤ midEnd L) (h4 : midEnd L ≤ topCutoff L)
    (hT2 : T2 ≤ C_IV * (Real.log L) ^ 4)
    (hWS_cube : C_WS * (Real.log L) ^ 2 ≤ (Real.log L) ^ 3 - 1)
    (hWS_four : C_WS * (Real.log L) ^ 2 + 1 < (Real.log L) ^ 4) :
    InRow1 g n L κ ∨
    InRow2 g n L C_WS ∨
    InRow3 g n L T2 ∨
    InRow4 g n L (C_IV + 1) ∨
    InRow5 g n L κ (C_IV + 1) := by
  by_cases r1 : InRow1 g n L κ
  · exact Or.inl r1
  · by_cases r2 : InRow2 g n L C_WS
    · exact Or.inr (Or.inl r2)
    · -- Not Row 2: `Nnf(L/2, 0.74 L) < C_WS (ln L)^2`, so `Nnf(⌈L/2⌉, ⌈2L/3⌉) ≤ (ln L)^3 - 1`
      have hnot2 : (Nnf g n (L / 2) (midEnd L) : ℝ) < C_WS * (Real.log L) ^ 2 := not_le.mp r2
      have hmid_le : Nnf g n (halfCeil L) (twoThirdsCeil L) ≤ Nnf g n (L / 2) (midEnd L) :=
        Nnf_mono h1 (le_trans h3 (le_refl _))
      have hmid_leR : (Nnf g n (halfCeil L) (twoThirdsCeil L) : ℝ) ≤ (Nnf g n (L / 2) (midEnd L) : ℝ) := by
        exact_mod_cast hmid_le
      have hsmall_mid : (Nnf g n (halfCeil L) (twoThirdsCeil L) : ℝ) ≤ (Real.log L) ^ 3 - 1 := by
        linarith
      by_cases r3 : InRow3 g n L T2
      · exact Or.inr (Or.inr (Or.inl r3))
      · -- Not Row 3: `Nnf(⌈2L/3⌉, topCutoff L) < T2 ≤ C_IV (ln L)^4`
        have hnot3 : (Nnf g n (twoThirdsCeil L) (topCutoff L) : ℝ) < T2 := by
          by_contra hge
          push Not at hge
          exact r3 ⟨hsmall_mid, hge⟩
        -- Combine `[L/2, ⌈2L/3⌉)` (⊆ `[L/2, 0.74 L)`) and `[⌈2L/3⌉, topCutoff L)` via `Nnf_split_le`!
        have hsplit := Nnf_split_le (g := g) (n := n) (le_trans h1 h2) (le_trans h3 h4)
        have hleft : Nnf g n (L / 2) (twoThirdsCeil L) ≤ Nnf g n (L / 2) (midEnd L) :=
          Nnf_mono le_rfl h3
        have htop_lt : (Nnf g n (L / 2) (topCutoff L) : ℝ) < (C_IV + 1) * (Real.log L) ^ 4 := by
          have hcast : (Nnf g n (L / 2) (topCutoff L) : ℝ) ≤
              (Nnf g n (L / 2) (midEnd L) : ℝ) + (Nnf g n (twoThirdsCeil L) (topCutoff L) : ℝ) + 1 := by
            exact_mod_cast (hsplit.trans (by omega :
              Nnf g n (L / 2) (twoThirdsCeil L) + Nnf g n (twoThirdsCeil L) (topCutoff L) + 1 ≤
              Nnf g n (L / 2) (midEnd L) + Nnf g n (twoThirdsCeil L) (topCutoff L) + 1))
          linarith
        by_cases r4 : (Real.log L) ^ 13 ≤ (Nnf g n (loMidStart L) (L / 2) : ℝ)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨htop_lt, r4⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨not_le.mp r1, htop_lt, not_le.mp r4⟩)))

/-- In Row 5, `row5_flat_run_pigeonhole` immediately produces long flat extreme-digit runs
in both the upper mid-band `[L/2, topCutoff L)` and the lower mid-band `[0.26 L, L/2)`. -/
theorem row5_two_flat_runs {g n L R_hi R_lo : ℕ} {κ C0 : ℝ} (hg : 3 ≤ g)
    (hRhi : 2 ≤ R_hi) (hRlo : 2 ≤ R_lo)
    (_hrow5 : InRow5 g n L κ C0)
    (hhi_len : (Nnf g n (L / 2) (topCutoff L) + 1) * R_hi ≤ topCutoff L - L / 2)
    (hlo_len : (Nnf g n (loMidStart L) (L / 2) + 1) * R_lo ≤ L / 2 - loMidStart L) :
    (∃ a, L / 2 ≤ a ∧ a + R_hi ≤ topCutoff L ∧ IsFlatExtremeRun g n a (a + R_hi)) ∧
    (∃ b, loMidStart L ≤ b ∧ b + R_lo ≤ L / 2 ∧ IsFlatExtremeRun g n b (b + R_lo)) :=
  ⟨row5_flat_run_pigeonhole hg hRhi hhi_len, row5_flat_run_pigeonhole hg hRlo hlo_len⟩

/-! ## 4. Target 3 (Part C): Named D9 analytic input `Prop`s and `thm:bgr-conjL-all-n` -/

/-- The prime-weighted representation count of `thm:bgr-conjL-all-n`:
`∑_{p < n, p ∤ G, s_g(p) = s_g(n - p)} log p` where `G = g(g - 1)`. -/
noncomputable def PrimeWeightSum (g n : ℕ) : ℝ :=
  ∑ p ∈ (Ico 1 n).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ g * (g - 1)) ∧ sg g p = sg g (n - p)),
    Real.log p

/-- The closed-form exceptional family of Theorem `thm:closed`(b) (matching `D9EveryN.thm_closed_b`). -/
def IsClosedFormB (g n : ℕ) : Prop :=
  (g % 2 = 0 ∧ ∃ d K, 1 ≤ d ∧ d ≤ g - 1 ∧ (d + K) % 2 = 1 ∧
    (n = d * g ^ K ∨ n = (d + 1) * g ^ K - 1)) ∨
  (g % 4 = 3 ∧ ∃ d K, 1 ≤ d ∧ d ≤ g - 1 ∧ d % 2 = 0 ∧ K % 2 = (d / 2) % 2 ∧
    (n = d * g ^ K ∨ n = (d + 1) * g ^ K - 1))

/-- Named D9 analytic input 1: **Theorem `thm:bgr-Rpoly`** (Row 1 — locked regime).
Paper: D9 §4.17, Theorem \ref{thm:bgr-Rpoly}: for `g ≥ 3` and `n ∈ [g^{L-1}, g^L)` locally
admissible with `5 ≤ N_nf(n) ≤ L^{1/4}` (and `N_nf(n) ≤ L^κ`), the prime-weighted sum equals
`(G / φ(G)) Z_g(n) + O_g(n (log log n)^4 / log n)` and is `≥ c_R(g) n / √L`. -/
def Prop_thm_bgr_Rpoly (g : ℕ) (κ c_R C_err : ℝ) (L_an : ℕ) : Prop :=
  ∀ L ≥ L_an, ∀ n, g ^ (L - 1) ≤ n → n < g ^ L →
    LocAdm g (M1 g) n → ¬ IsClosedFormB g n → InRow1 g n L κ →
    |PrimeWeightSum g n - ((g * (g - 1) : ℝ) / (Nat.totient (g * (g - 1)) : ℝ)) * (Zg g n : ℝ)| ≤
      C_err * (n : ℝ) * (Real.log (Real.log n)) ^ 4 / Real.log n ∧
    c_R * (n : ℝ) / Real.sqrt L ≤ PrimeWeightSum g n

/-- Named D9 analytic input 2: **Corollary `cor:bgr-WS` (`A = 1`)** (Row 2 — active middle).
Paper: D9 §4.18, Corollary \ref{cor:bgr-WS}: in Row 2 (`N_nf(n; [L/2, 0.74 L)) ≥ C_WS (ln L)^2`),
the active-regime minor-arc integral is `O_g(n (log log n)^4 / log n)`. -/
def Prop_cor_bgr_WS (g : ℕ) (C_WS C_err : ℝ) (L_an : ℕ) : Prop :=
  ∀ L ≥ L_an, ∀ n, g ^ (L - 1) ≤ n → n < g ^ L →
    LocAdm g (M1 g) n → ¬ IsClosedFormB g n → InRow2 g n L C_WS →
    |PrimeWeightSum g n - ((g * (g - 1) : ℝ) / (Nat.totient (g * (g - 1)) : ℝ)) * (Zg g n : ℝ)| ≤
      C_err * (n : ℝ) * (Real.log (Real.log n)) ^ 4 / Real.log n

/-- Named D9 analytic input 3: **Corollary `cor:bgr-topband`** (Row 3 — active top).
Paper: D9 §4.18, Corollary \ref{cor:bgr-topband}: in Row 3, the active-regime asymptotic holds. -/
def Prop_cor_bgr_topband (g : ℕ) (T2 : ℕ → ℝ) (C_err : ℝ) (L_an : ℕ) : Prop :=
  ∀ L ≥ L_an, ∀ n, g ^ (L - 1) ≤ n → n < g ^ L →
    LocAdm g (M1 g) n → ¬ IsClosedFormB g n → InRow3 g n L (T2 L) →
    |PrimeWeightSum g n - ((g * (g - 1) : ℝ) / (Nat.totient (g * (g - 1)) : ℝ)) * (Zg g n : ℝ)| ≤
      C_err * (n : ℝ) * (Real.log (Real.log n)) ^ 4 / Real.log n

/-- Named D9 analytic input 4: **Theorem `thm:bgr-midband`** (Row 4 — active mid-band).
Paper: D9 §4.18, Theorem \ref{thm:bgr-midband}: in Row 4, the active-regime asymptotic holds. -/
def Prop_thm_bgr_midband (g : ℕ) (C0 C_err : ℝ) (L_an : ℕ) : Prop :=
  ∀ L ≥ L_an, ∀ n, g ^ (L - 1) ≤ n → n < g ^ L →
    LocAdm g (M1 g) n → ¬ IsClosedFormB g n → InRow4 g n L C0 →
    |PrimeWeightSum g n - ((g * (g - 1) : ℝ) / (Nat.totient (g * (g - 1)) : ℝ)) * (Zg g n : ℝ)| ≤
      C_err * (n : ℝ) * (Real.log (Real.log n)) ^ 4 / Real.log n

/-- Named D9 analytic input 5: **Theorem `thm:bgr-waveguide-L1`** (Row 5 — active quiet-middle).
Paper: D9 §4.18, Theorem \ref{thm:bgr-waveguide-L1}: in Row 5, using the flat runs from
`row5_flat_run_pigeonhole`, the active-regime asymptotic holds. -/
def Prop_thm_bgr_waveguide_L1 (g : ℕ) (κ C0 C_err : ℝ) (L_an : ℕ) : Prop :=
  ∀ L ≥ L_an, ∀ n, g ^ (L - 1) ≤ n → n < g ^ L →
    LocAdm g (M1 g) n → ¬ IsClosedFormB g n → InRow5 g n L κ C0 →
    |PrimeWeightSum g n - ((g * (g - 1) : ℝ) / (Nat.totient (g * (g - 1)) : ℝ)) * (Zg g n : ℝ)| ≤
      C_err * (n : ℝ) * (Real.log (Real.log n)) ^ 4 / Real.log n

/-- Named D9 analytic input 6: **Theorem `thm:bgr-N` + `lem:bgr-int-active`** (active-regime
main-term lower bound).
Paper: D9 §4.18: whenever `N_nf(n) > L^κ` (Rows 2–5) and `n` is locally admissible,
`(G / φ(G)) Z_g(n) ≥ c_0(g) n / √L`. -/
def Prop_active_Zg_lower (g : ℕ) (κ c_0 : ℝ) (L_an : ℕ) : Prop :=
  ∀ L ≥ L_an, ∀ n, g ^ (L - 1) ≤ n → n < g ^ L →
    LocAdm g (M1 g) n → ¬ IsClosedFormB g n → ¬ InRow1 g n L κ →
    c_0 * (n : ℝ) / Real.sqrt L ≤
      ((g * (g - 1) : ℝ) / (Nat.totient (g * (g - 1)) : ℝ)) * (Zg g n : ℝ)

/-- Bundled analytic inputs for `thm:bgr-conjL-all-n` (explicit `Prop` structure, zero `axiom`s). -/
structure D9AnalyticInputs (g : ℕ) where
  κ : ℝ
  c_R : ℝ
  c_0 : ℝ
  C_WS : ℝ
  C_IV : ℝ
  C_err : ℝ
  T2 : ℕ → ℝ
  L_an : ℕ
  hcR : 0 < c_R
  hc0 : 0 < c_0
  hCerr : 0 ≤ C_err
  hT2_ub : ∀ L ≥ L_an, T2 L ≤ C_IV * (Real.log L) ^ 4
  hRpoly : Prop_thm_bgr_Rpoly g κ c_R C_err L_an
  hWS : Prop_cor_bgr_WS g C_WS C_err L_an
  hTop : Prop_cor_bgr_topband g T2 C_err L_an
  hMid : Prop_thm_bgr_midband g (C_IV + 1) C_err L_an
  hWave : Prop_thm_bgr_waveguide_L1 g κ (C_IV + 1) C_err L_an
  hActiveLower : Prop_active_Zg_lower g κ c_0 L_an

/-- Helper: equivalence `(ii) ↔ (iii)` for all `n ≥ g^8` directly from `D9EveryN.thm_closed_b`. -/
theorem sol_nonempty_iff_locAdm_not_closed {g n : ℕ} (hg : 2 ≤ g) (hn : g ^ 8 ≤ n) :
    (Sol g (M1 g) n).Nonempty ↔ LocAdm g (M1 g) n ∧ ¬ IsClosedFormB g n := by
  obtain ⟨heven, hodd3, hodd1, -⟩ := thm_closed_b g hg
  have hsol_adm : (Sol g (M1 g) n).Nonempty → LocAdm g (M1 g) n :=
    (threeshapes_i_ii g hg (M1 g) n).1
  rcases Nat.mod_two_eq_zero_or_one g with hge | hgo
  · obtain ⟨-, hclosed_empty, hempty_closed⟩ := heven hge
    constructor
    · intro hne
      refine ⟨hsol_adm hne, ?_⟩
      rintro (⟨-, d, K, hd1, hdg, hpar, hform⟩ | ⟨h3, -⟩)
      · exact hne.ne_empty (hclosed_empty n d K hd1 hdg hpar hform (hsol_adm hne))
      · omega
    · rintro ⟨hadm, hnot⟩
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨d, K, hd1, hdg, hpar, hform⟩ := hempty_closed n hn hadm hempty
      exact hnot (Or.inl ⟨hge, d, K, hd1, hdg, hpar, hform⟩)
  · have hmod4 : g % 4 = 1 ∨ g % 4 = 3 := by omega
    rcases hmod4 with hg1 | hg3
    · obtain ⟨-, hall⟩ := hodd1 hg1
      constructor
      · intro hne
        refine ⟨hsol_adm hne, ?_⟩
        rintro (⟨hge, -⟩ | ⟨h3, -⟩) <;> omega
      · rintro ⟨hadm, -⟩
        exact hall n hn hadm
    · obtain ⟨-, hclosed_empty, hempty_closed⟩ := hodd3 hg3
      constructor
      · intro hne
        refine ⟨hsol_adm hne, ?_⟩
        rintro (⟨hge, -⟩ | ⟨-, d, K, hd1, hdg, hd2, hK2, hform⟩)
        · omega
        · exact hne.ne_empty (hclosed_empty n d K hd1 hdg hd2 hK2 hform (hsol_adm hne))
      · rintro ⟨hadm, hnot⟩
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        obtain ⟨d, K, hd1, hdg, hd2, hK2, hform⟩ := hempty_closed n hn hadm hempty
        exact hnot (Or.inr ⟨hg3, d, K, hd1, hdg, hd2, hK2, hform⟩)

/-- Helper: every prime `p < n` with `p ∤ G` and `s_g(p) = s_g(n - p)` lies in `Sol g (M1 g) n`. -/
theorem prime_mem_sol_M1 {g n p : ℕ} (hg : 2 ≤ g) (hp : Nat.Prime p) (hpn : p < n)
    (hndvd : ¬ (p ∣ g * (g - 1))) (heq : sg g p = sg g (n - p)) :
    (Sol g (M1 g) n).Nonempty := by
  refine ⟨(p, n - p), ?_⟩
  have hcop : Nat.Coprime p (g * (g - 1)) :=
    (hp.coprime_iff_not_dvd).mpr hndvd
  have hcop_g : Nat.Coprime p g := (Nat.coprime_mul_iff_right.mp hcop).1
  have hcop_g1 : Nat.Coprime p (g - 1) := (Nat.coprime_mul_iff_right.mp hcop).2
  refine ⟨Nat.add_sub_of_le (le_of_lt hpn), heq, ?_, ?_, ?_⟩
  · show p % g ^ 1 ∈ {u | 1 ≤ u ∧ u < g ∧ Nat.Coprime u g}
    rw [pow_one]
    have hmod_ne : p % g ≠ 0 := by
      intro h0
      have hdvd : g ∣ p := Nat.dvd_of_mod_eq_zero h0
      have := Nat.dvd_gcd hdvd (dvd_refl g)
      rw [hcop_g.gcd_eq_one] at this
      have := Nat.le_of_dvd (by omega) this; omega
    have hcop_mod : Nat.Coprime (p % g) g := by
      rw [Nat.Coprime, ← Nat.gcd_rec g p, Nat.gcd_comm]
      exact hcop_g.gcd_eq_one
    exact ⟨by omega, Nat.mod_lt _ (by omega), hcop_mod⟩
  · show (n - p) % g ^ 1 < g
    rw [pow_one]; exact Nat.mod_lt _ (by omega)
  · show Int.gcd ((sg g p : ℤ) % ((g : ℤ) - 1)) ((g : ℤ) - 1) = 1
    rw [D9Complete.gcd_int_nat hg]
    have hmod : Nat.ModEq (g - 1) (sg g p) p := (sg_modEq g hg p).symm
    rw [hmod.gcd_eq]
    exact hcop_g1.gcd_eq_one

/-- Asymptotic threshold lemma for `thm:bgr-conjL-all-n`: for sufficiently large `L`,
the `tab:bgr-cases` inequalities hold and the error term `C_err (log log n)^4 / log n`
is at most `(c_0 / 2) / √L`. -/
private theorem exists_conjL_L0 {g : ℕ} (hg : 3 ≤ g) (A : D9AnalyticInputs g) :
    ∃ L0 : ℕ, max 10 A.L_an ≤ L0 ∧ ∀ L ≥ L0,
      (L / 2 ≤ halfCeil L ∧ halfCeil L ≤ twoThirdsCeil L ∧
        twoThirdsCeil L ≤ midEnd L ∧ midEnd L ≤ topCutoff L) ∧
      (A.C_WS * (Real.log L) ^ 2 ≤ (Real.log L) ^ 3 - 1) ∧
      (A.C_WS * (Real.log L) ^ 2 + 1 < (Real.log L) ^ 4) ∧
      (∀ n, g ^ (L - 1) ≤ n → n < g ^ L →
        A.C_err * (n : ℝ) * (Real.log (Real.log n)) ^ 4 / Real.log n ≤
          (A.c_0 / 2) * (n : ℝ) / Real.sqrt L) := by
  have hg_gt1 : (1 : ℝ) < g := by exact_mod_cast (show 1 < g by omega)
  have hlogg_pos : 0 < Real.log g := Real.log_pos hg_gt1
  -- 1. `log L → ∞` gives the polynomial-in-`log L` inequalities and `(ln L)^6 / L → 0`
  have hlog_tend : Filter.Tendsto (fun L : ℕ => Real.log (L : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog6_div : Filter.Tendsto (fun L : ℕ => (Real.log (L : ℝ)) ^ 6 / (L : ℝ)) Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 6 (by norm_num : (1 : ℝ) ≠ 0)
    have h2 : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 6 / x) Filter.atTop (nhds 0) := by
      simpa using h1
    exact h2.comp tendsto_natCast_atTop_atTop
  -- 2. `(log (L * log g))^4 / (√L * log g) → 0` gives the error-term domination
  have herr_tend : Filter.Tendsto
      (fun L : ℕ => (Real.log ((L : ℝ) * Real.log g)) ^ 4 / (Real.sqrt L)) Filter.atTop (nhds 0) := by
    have h8 : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 8 / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 8 (by norm_num : (1 : ℝ) ≠ 0)
    have h1 : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 4 / Real.sqrt x) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun x : ℝ => Real.sqrt ((Real.log x) ^ 8 / x)) Filter.atTop (nhds 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp h8)
      refine hsq.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hnn : 0 ≤ (Real.log x) ^ 4 := by positivity
      rw [Real.sqrt_div (by positivity), show (Real.log x) ^ 8 = ((Real.log x) ^ 4) ^ 2 by ring,
        Real.sqrt_sq hnn]
    have h2 : Filter.Tendsto (fun L : ℕ => (L : ℝ) * Real.log g) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const hlogg_pos tendsto_natCast_atTop_atTop
    have h3 := (h1.comp h2).const_mul (Real.sqrt (Real.log g))
    simp only [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL1
    have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL1
    simp only [Function.comp_def]
    rw [Real.sqrt_mul (le_of_lt hL_pos)]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hlogg_pos), ne_of_gt (Real.sqrt_pos.mpr hL_pos)]
  have hev_log : ∀ᶠ L : ℕ in Filter.atTop,
      max (max 2 (|A.C_WS| + 2)) (Real.log g + 1) ≤ Real.log (L : ℝ) :=
    hlog_tend.eventually (Filter.eventually_ge_atTop _)
  have hev_top : ∀ᶠ L : ℕ in Filter.atTop, (Real.log (L : ℝ)) ^ 6 / (L : ℝ) < 1 / 5 :=
    hlog6_div.eventually (gt_mem_nhds (by norm_num))
  have hev_err : ∀ᶠ L : ℕ in Filter.atTop,
      (Real.log ((L : ℝ) * Real.log g)) ^ 4 / Real.sqrt L <
        (A.c_0 * Real.log g) / (4 * (A.C_err + 1)) :=
    herr_tend.eventually (gt_mem_nhds (by
      have := A.hc0; have := A.hCerr; positivity))
  have hev_all : ∀ᶠ L : ℕ in Filter.atTop,
      max 100 A.L_an ≤ L ∧
      max (max 2 (|A.C_WS| + 2)) (Real.log g + 1) ≤ Real.log (L : ℝ) ∧
      (Real.log (L : ℝ)) ^ 6 / (L : ℝ) < 1 / 5 ∧
      (Real.log ((L : ℝ) * Real.log g)) ^ 4 / Real.sqrt L <
        (A.c_0 * Real.log g) / (4 * (A.C_err + 1)) :=
    (Filter.eventually_ge_atTop (max 100 A.L_an)).and (hev_log.and (hev_top.and hev_err))
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨L0, hL0⟩ := hev_all
  have hL0_ge : max 10 A.L_an ≤ L0 := by
    have := (hL0 L0 le_rfl).1; omega
  refine ⟨L0, hL0_ge, fun L hL => ?_⟩
  obtain ⟨hL100, hlog_ge, htop_lt, herr_lt⟩ := hL0 L hL
  have hL_ge100 : 100 ≤ L := le_trans (le_max_left _ _) hL100
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hlog2 : (2 : ℝ) ≤ Real.log L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlog_ge
  have hlogC : |A.C_WS| + 2 ≤ Real.log L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlog_ge
  have hWS_le : A.C_WS ≤ |A.C_WS| := le_abs_self _
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · unfold halfCeil; omega
  · unfold halfCeil twoThirdsCeil; omega
  · unfold twoThirdsCeil midEnd
    apply Nat.le_floor
    have h1 : ((2 * L + 2) / 3 : ℕ) * 3 ≤ 2 * L + 2 := Nat.div_mul_le_self _ _
    have h1R : (((2 * L + 2) / 3 : ℕ) : ℝ) * 3 ≤ 2 * (L : ℝ) + 2 := by exact_mod_cast h1
    have hLR : (100 : ℝ) ≤ L := by exact_mod_cast hL_ge100
    linarith
  · unfold midEnd topCutoff
    have hmid_le : (Nat.floor ((74 / 100 : ℝ) * (L : ℝ)) : ℝ) ≤ (74 / 100 : ℝ) * (L : ℝ) :=
      Nat.floor_le (by positivity)
    have hceil_lt : (Nat.ceil ((Real.log L) ^ 6) : ℝ) < (L : ℝ) / 5 + 1 := by
      have h1 : (Real.log L) ^ 6 < (L : ℝ) / 5 := by
        rw [div_lt_iff₀ hL_pos] at htop_lt; linarith
      have h2 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (Real.log L) ^ 6)
      linarith
    have hLR : (100 : ℝ) ≤ L := by exact_mod_cast hL_ge100
    have hsum_lt : (Nat.floor ((74 / 100 : ℝ) * (L : ℝ)) : ℝ) + (Nat.ceil ((Real.log L) ^ 6) : ℝ) ≤ (L : ℝ) := by
      linarith
    have hsum_nat : Nat.floor ((74 / 100 : ℝ) * (L : ℝ)) + Nat.ceil ((Real.log L) ^ 6) ≤ L := by
      exact_mod_cast hsum_lt
    omega
  · have hsq : (0 : ℝ) ≤ (Real.log L) ^ 2 := by positivity
    nlinarith
  · have hsq : (0 : ℝ) ≤ (Real.log L) ^ 2 := by positivity
    have hcube : (Real.log L) ^ 3 = (Real.log L) ^ 2 * Real.log L := by ring
    have hfour : (Real.log L) ^ 4 = (Real.log L) ^ 3 * Real.log L := by ring
    have h3 : (Real.log L) ^ 2 ≤ (Real.log L) ^ 3 := by nlinarith
    have h4 : (Real.log L) ^ 3 ≤ (Real.log L) ^ 4 := by nlinarith
    nlinarith
  · intro n hn_lo hn_hi
    have hn_pos : (0 : ℝ) < n := by
      have : 0 < g ^ (L - 1) := pow_pos (by omega) _
      exact_mod_cast lt_of_lt_of_le this hn_lo
    have hlogn_lo : (L : ℝ) / 2 * Real.log g ≤ Real.log n := by
      have h1 : ((g ^ (L - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lo
      have h2 := Real.log_le_log (by positivity) h1
      rw [Nat.cast_pow, Real.log_pow] at h2
      have hL2 : (L : ℝ) / 2 ≤ ((L - 1 : ℕ) : ℝ) := by
        have : L ≤ 2 * (L - 1) := by omega
        have : (L : ℝ) ≤ 2 * ((L - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    have hlogn_hi : Real.log n ≤ (L : ℝ) * Real.log g := by
      have h1 : (n : ℝ) ≤ ((g ^ L : ℕ) : ℝ) := by exact_mod_cast (le_of_lt hn_hi)
      have h2 := Real.log_le_log hn_pos h1
      rwa [Nat.cast_pow, Real.log_pow] at h2
    have hlogn_ge1 : (1 : ℝ) ≤ Real.log n := by
      have : (1 : ℝ) < Real.log g := by
        have h3 : (3 : ℝ) ≤ g := by exact_mod_cast hg
        have he : Real.exp 1 < 3 := by
          have := Real.exp_one_lt_d9; linarith
        have := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he h3)
        rwa [Real.log_exp] at this
      have hLR : (100 : ℝ) ≤ L := by exact_mod_cast hL_ge100
      nlinarith
    have hll_nn : 0 ≤ Real.log (Real.log n) := Real.log_nonneg hlogn_ge1
    have hll_hi : Real.log (Real.log n) ≤ Real.log ((L : ℝ) * Real.log g) :=
      Real.log_le_log (by linarith) hlogn_hi
    have hll4 : (Real.log (Real.log n)) ^ 4 ≤ (Real.log ((L : ℝ) * Real.log g)) ^ 4 :=
      pow_le_pow_left₀ hll_nn hll_hi 4
    have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have hlogn_pos : 0 < Real.log n := by linarith
    have hCerr1 : A.C_err ≤ A.C_err + 1 := by linarith
    have hC_pos : 0 < A.C_err + 1 := by linarith [A.hCerr]
    have h1 : A.C_err * (Real.log (Real.log n)) ^ 4 / Real.log n ≤
        (A.C_err + 1) * (Real.log ((L : ℝ) * Real.log g)) ^ 4 / ((L : ℝ) / 2 * Real.log g) := by
      have hnum : A.C_err * (Real.log (Real.log n)) ^ 4 ≤
          (A.C_err + 1) * (Real.log ((L : ℝ) * Real.log g)) ^ 4 :=
        mul_le_mul hCerr1 hll4 (by positivity) (le_of_lt hC_pos)
      exact div_le_div₀ (by positivity) hnum (by positivity) hlogn_lo
    have h2 : (A.C_err + 1) * (Real.log ((L : ℝ) * Real.log g)) ^ 4 / ((L : ℝ) / 2 * Real.log g) ≤
        (A.c_0 / 2) / Real.sqrt L := by
      -- Since `(log (L log g))^4 / √L < c_0 log g / (4 (C_err + 1))` and `L ≥ √L`!
      have hL_ge_sqrt : Real.sqrt L ≤ L := by
        have h1' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
        have h2' : Real.sqrt L ≤ Real.sqrt ((L : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_sq (le_of_lt hL_pos)] at h2'
      have hmul : (Real.log ((L : ℝ) * Real.log g)) ^ 4 * (4 * (A.C_err + 1)) <
          (A.c_0 * Real.log g) * Real.sqrt L := by
        rw [div_lt_div_iff₀ hsqrtL_pos (by positivity)] at herr_lt
        linarith
      rw [div_le_div_iff₀ (by positivity) hsqrtL_pos]
      have hsq : Real.sqrt L * Real.sqrt L = (L : ℝ) := Real.mul_self_sqrt (le_of_lt hL_pos)
      have hbound : (A.C_err + 1) * (Real.log ((L : ℝ) * Real.log g)) ^ 4 * Real.sqrt L ≤
          (A.c_0 / 2) * (Real.sqrt L * Real.sqrt L / 2 * Real.log g) := by
        nlinarith [mul_le_mul_of_nonneg_right (le_of_lt hmul) (le_of_lt hsqrtL_pos)]
      rwa [hsq] at hbound
    have hcomb := h1.trans h2
    have hmul_n := mul_le_mul_of_nonneg_left hcomb (le_of_lt hn_pos)
    calc A.C_err * (n : ℝ) * (Real.log (Real.log n)) ^ 4 / Real.log n
        = (n : ℝ) * (A.C_err * (Real.log (Real.log n)) ^ 4 / Real.log n) := by ring
      _ ≤ (n : ℝ) * ((A.c_0 / 2) / Real.sqrt L) := hmul_n
      _ = (A.c_0 / 2) * (n : ℝ) / Real.sqrt L := by ring

/-- **Theorem `thm:bgr-conjL-all-n` (D9 main theorem, View M2 five-class assembly).**
Paper: D9 §4.18, Theorem \ref{thm:bgr-conjL-all-n}:
Let `g ≥ 3` and `G = g(g - 1)`. Given the named D9 analytic inputs `A : D9AnalyticInputs g`,
there exist `n*(g)` and `c*(g) = (1 / √2) * min(c_R(g), c_0(g) / 2) > 0` such that for every
`n ≥ n*(g)`:
1. `(∃ p < n, p prime ∧ p ∤ G ∧ s_g(p) = s_g(n - p)) ↔ (Sol g (M1 g) n).Nonempty ↔ (LocAdm g (M1 g) n ∧ ¬ IsClosedFormB g n)`.
2. Whenever these equivalent conditions hold:
   - `|PrimeWeightSum g n - (G / φ(G)) Z_g(n)| ≤ C_err * n (log log n)^4 / log n`, and
   - `PrimeWeightSum g n ≥ c*(g) * n / √(log_g n)`. -/
theorem thm_bgr_conjL_all_n (g : ℕ) (hg : 3 ≤ g) (A : D9AnalyticInputs g) :
    ∃ (nStar : ℕ) (cStar : ℝ),
      0 < cStar ∧ cStar = (1 / Real.sqrt 2) * min A.c_R (A.c_0 / 2) ∧
      ∀ n : ℕ, nStar ≤ n →
        ((∃ p < n, Nat.Prime p ∧ ¬ (p ∣ g * (g - 1)) ∧ sg g p = sg g (n - p)) ↔
          (Sol g (M1 g) n).Nonempty) ∧
        ((Sol g (M1 g) n).Nonempty ↔ (LocAdm g (M1 g) n ∧ ¬ IsClosedFormB g n)) ∧
        (LocAdm g (M1 g) n → ¬ IsClosedFormB g n →
          |PrimeWeightSum g n -
              ((g * (g - 1) : ℝ) / (Nat.totient (g * (g - 1)) : ℝ)) * (Zg g n : ℝ)| ≤
            A.C_err * (n : ℝ) * (Real.log (Real.log n)) ^ 4 / Real.log n ∧
          cStar * (n : ℝ) / Real.sqrt (Real.log n / Real.log g) ≤ PrimeWeightSum g n) := by
  obtain ⟨L0, hL0_ge, hL0_spec⟩ := exists_conjL_L0 hg A
  set cStar : ℝ := (1 / Real.sqrt 2) * min A.c_R (A.c_0 / 2)
  have hcStar_pos : 0 < cStar := by
    have h1 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2 : 0 < min A.c_R (A.c_0 / 2) := lt_min A.hcR (by linarith [A.hc0])
    positivity
  refine ⟨g ^ L0, cStar, hcStar_pos, rfl, fun n hn => ?_⟩
  have hL0_10 : 10 ≤ L0 := le_trans (le_max_left _ _) hL0_ge
  have hn_g8 : g ^ 8 ≤ n := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hn
  -- Compute digit length `L = Nat.log g n + 1 ≥ L0 + 1 ≥ L0` so `g^{L-1} ≤ n < g^L`
  set L := Nat.log g n + 1
  have hn_pos_nat : 0 < n := lt_of_lt_of_le (pow_pos (by omega) L0) hn
  have hL_ge : L0 ≤ L := by
    have : L0 ≤ Nat.log g n := Nat.le_log_of_pow_le (by omega) hn
    omega
  have hn_lo : g ^ (L - 1) ≤ n := by
    simp only [L, Nat.add_sub_cancel]
    exact Nat.pow_log_le_self g (ne_of_gt hn_pos_nat)
  have hn_hi : n < g ^ L := Nat.lt_pow_succ_log_self (by omega) n
  have hL_an : A.L_an ≤ L := le_trans (le_trans (le_max_right _ _) hL0_ge) hL_ge
  obtain ⟨⟨h1, h2, h3, h4⟩, hWS_cube, hWS_four, herr_dom⟩ := hL0_spec L hL_ge
  -- Prove the asymptotic and lower bound whenever `LocAdm ∧ ¬ IsClosedFormB`
  have hmain : LocAdm g (M1 g) n → ¬ IsClosedFormB g n →
      |PrimeWeightSum g n -
          ((g * (g - 1) : ℝ) / (Nat.totient (g * (g - 1)) : ℝ)) * (Zg g n : ℝ)| ≤
        A.C_err * (n : ℝ) * (Real.log (Real.log n)) ^ 4 / Real.log n ∧
      cStar * (n : ℝ) / Real.sqrt (Real.log n / Real.log g) ≤ PrimeWeightSum g n := by
    intro hadm hnot
    -- Apply exhaustive 5-class partition `tab:bgr-cases`!
    have hcases := tab_bgr_cases_exhaustive (g := g) (n := n) (L := L) (κ := A.κ)
      (C_WS := A.C_WS) (T2 := A.T2 L) (C_IV := A.C_IV)
      h1 h2 h3 h4 (A.hT2_ub L hL_an) hWS_cube hWS_four
    -- Obtain both the asymptotic and `min(c_R, c_0 / 2) * n / √L ≤ PrimeWeightSum g n`
    have hboth :
        |PrimeWeightSum g n -
            ((g * (g - 1) : ℝ) / (Nat.totient (g * (g - 1)) : ℝ)) * (Zg g n : ℝ)| ≤
          A.C_err * (n : ℝ) * (Real.log (Real.log n)) ^ 4 / Real.log n ∧
        min A.c_R (A.c_0 / 2) * (n : ℝ) / Real.sqrt L ≤ PrimeWeightSum g n := by
      rcases hcases with r1 | r2 | r3 | r4 | r5
      · -- Row 1 (locked): `thm:bgr-Rpoly`
        obtain ⟨hasym, hlb⟩ := A.hRpoly L hL_an n hn_lo hn_hi hadm hnot r1
        refine ⟨hasym, ?_⟩
        have hmin : min A.c_R (A.c_0 / 2) ≤ A.c_R := min_le_left _ _
        have hstep : min A.c_R (A.c_0 / 2) * (n : ℝ) / Real.sqrt L ≤ A.c_R * (n : ℝ) / Real.sqrt L := by
          gcongr
        exact hstep.trans hlb
      · -- Rows 2–5 (active): if also in Row 1, use Row 1; else active lower bound minus error!
        by_cases r1' : InRow1 g n L A.κ
        · obtain ⟨hasym, hlb⟩ := A.hRpoly L hL_an n hn_lo hn_hi hadm hnot r1'
          refine ⟨hasym, (by gcongr; exact min_le_left _ _ : _ ≤ A.c_R * (n : ℝ) / Real.sqrt L).trans hlb⟩
        · have hasym := A.hWS L hL_an n hn_lo hn_hi hadm hnot r2
          have hZg := A.hActiveLower L hL_an n hn_lo hn_hi hadm hnot r1'
          have herr := herr_dom n hn_lo hn_hi
          have habs := (abs_le.mp hasym).1
          have hlb : (A.c_0 / 2) * (n : ℝ) / Real.sqrt L ≤ PrimeWeightSum g n := by
            have : (A.c_0 / 2) * (n : ℝ) / Real.sqrt L =
                A.c_0 * (n : ℝ) / Real.sqrt L - (A.c_0 / 2) * (n : ℝ) / Real.sqrt L := by ring
            linarith
          exact ⟨hasym, (by gcongr; exact min_le_right _ _ : _ ≤ (A.c_0 / 2) * (n : ℝ) / Real.sqrt L).trans hlb⟩
      · by_cases r1' : InRow1 g n L A.κ
        · obtain ⟨hasym, hlb⟩ := A.hRpoly L hL_an n hn_lo hn_hi hadm hnot r1'
          refine ⟨hasym, (by gcongr; exact min_le_left _ _ : _ ≤ A.c_R * (n : ℝ) / Real.sqrt L).trans hlb⟩
        · have hasym := A.hTop L hL_an n hn_lo hn_hi hadm hnot r3
          have hZg := A.hActiveLower L hL_an n hn_lo hn_hi hadm hnot r1'
          have herr := herr_dom n hn_lo hn_hi
          have habs := (abs_le.mp hasym).1
          have hlb : (A.c_0 / 2) * (n : ℝ) / Real.sqrt L ≤ PrimeWeightSum g n := by
            have : (A.c_0 / 2) * (n : ℝ) / Real.sqrt L =
                A.c_0 * (n : ℝ) / Real.sqrt L - (A.c_0 / 2) * (n : ℝ) / Real.sqrt L := by ring
            linarith
          exact ⟨hasym, (by gcongr; exact min_le_right _ _ : _ ≤ (A.c_0 / 2) * (n : ℝ) / Real.sqrt L).trans hlb⟩
      · by_cases r1' : InRow1 g n L A.κ
        · obtain ⟨hasym, hlb⟩ := A.hRpoly L hL_an n hn_lo hn_hi hadm hnot r1'
          refine ⟨hasym, (by gcongr; exact min_le_left _ _ : _ ≤ A.c_R * (n : ℝ) / Real.sqrt L).trans hlb⟩
        · have hasym := A.hMid L hL_an n hn_lo hn_hi hadm hnot r4
          have hZg := A.hActiveLower L hL_an n hn_lo hn_hi hadm hnot r1'
          have herr := herr_dom n hn_lo hn_hi
          have habs := (abs_le.mp hasym).1
          have hlb : (A.c_0 / 2) * (n : ℝ) / Real.sqrt L ≤ PrimeWeightSum g n := by
            have : (A.c_0 / 2) * (n : ℝ) / Real.sqrt L =
                A.c_0 * (n : ℝ) / Real.sqrt L - (A.c_0 / 2) * (n : ℝ) / Real.sqrt L := by ring
            linarith
          exact ⟨hasym, (by gcongr; exact min_le_right _ _ : _ ≤ (A.c_0 / 2) * (n : ℝ) / Real.sqrt L).trans hlb⟩
      · have r1' : ¬ InRow1 g n L A.κ := not_le.mpr r5.1
        have hasym := A.hWave L hL_an n hn_lo hn_hi hadm hnot r5
        have hZg := A.hActiveLower L hL_an n hn_lo hn_hi hadm hnot r1'
        have herr := herr_dom n hn_lo hn_hi
        have habs := (abs_le.mp hasym).1
        have hlb : (A.c_0 / 2) * (n : ℝ) / Real.sqrt L ≤ PrimeWeightSum g n := by
          have : (A.c_0 / 2) * (n : ℝ) / Real.sqrt L =
              A.c_0 * (n : ℝ) / Real.sqrt L - (A.c_0 / 2) * (n : ℝ) / Real.sqrt L := by ring
          linarith
        exact ⟨hasym, (by gcongr; exact min_le_right _ _ : _ ≤ (A.c_0 / 2) * (n : ℝ) / Real.sqrt L).trans hlb⟩
    -- Convert `1 / √L ≥ (1 / √2) / √(log_g n)` since `L - 1 ≤ log_g n` and `L ≤ 2 (L - 1)`!
    refine ⟨hboth.1, ?_⟩
    have hlogg_pos : 0 < Real.log g := Real.log_pos (by exact_mod_cast (show 1 < g by omega))
    have hlog_ge : (L : ℝ) / 2 ≤ Real.log n / Real.log g := by
      rw [le_div_iff₀ hlogg_pos]
      have h1 : ((g ^ (L - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_lo
      have h2 := Real.log_le_log (by positivity) h1
      rw [Nat.cast_pow, Real.log_pow] at h2
      have hL2 : (L : ℝ) / 2 ≤ ((L - 1 : ℕ) : ℝ) := by
        have : L ≤ 2 * (L - 1) := by omega
        have : (L : ℝ) ≤ 2 * ((L - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      nlinarith
    have hsqrt_le : Real.sqrt L / Real.sqrt 2 ≤ Real.sqrt (Real.log n / Real.log g) := by
      rw [← Real.sqrt_div (by positivity : (0 : ℝ) ≤ L)]
      exact Real.sqrt_le_sqrt hlog_ge
    have hinv : (1 / Real.sqrt 2) / Real.sqrt (Real.log n / Real.log g) ≤ 1 / Real.sqrt L := by
      have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
      have hsqL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
      have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsqlog : 0 < Real.sqrt (Real.log n / Real.log g) :=
        Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hlog_ge)
      rw [div_le_div_iff₀ hsqlog hsqL, one_mul]
      rw [div_le_iff₀ hsq2] at hsqrt_le
      have : 1 / Real.sqrt 2 * Real.sqrt L = Real.sqrt L / Real.sqrt 2 := by ring
      rw [this]; rw [div_le_iff₀ hsq2]; linarith
    have hstep : cStar * (n : ℝ) / Real.sqrt (Real.log n / Real.log g) ≤
        min A.c_R (A.c_0 / 2) * (n : ℝ) / Real.sqrt L := by
      have hmin_nn : 0 ≤ min A.c_R (A.c_0 / 2) := le_of_lt (lt_min A.hcR (by linarith [A.hc0]))
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc cStar * (n : ℝ) / Real.sqrt (Real.log n / Real.log g)
          = (min A.c_R (A.c_0 / 2) * (n : ℝ)) *
              ((1 / Real.sqrt 2) / Real.sqrt (Real.log n / Real.log g)) := by simp only [cStar]; ring
        _ ≤ (min A.c_R (A.c_0 / 2) * (n : ℝ)) * (1 / Real.sqrt L) :=
            mul_le_mul_of_nonneg_left hinv (mul_nonneg hmin_nn hn_nn)
        _ = min A.c_R (A.c_0 / 2) * (n : ℝ) / Real.sqrt L := by ring
    exact hstep.trans hboth.2
  -- Finally prove `(i) ↔ (ii) ↔ (iii)`!
  have hii_iii := sol_nonempty_iff_locAdm_not_closed (by omega : 2 ≤ g) hn_g8
  refine ⟨?_, hii_iii, hmain⟩
  constructor
  · rintro ⟨p, hpn, hp, hndvd, heq⟩
    exact prime_mem_sol_M1 (by omega) hp hpn hndvd heq
  · intro hne
    obtain ⟨hadm, hnot⟩ := hii_iii.mp hne
    have hlb := (hmain hadm hnot).2
    have hpos : 0 < PrimeWeightSum g n := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos_nat
      have hlogg_pos : 0 < Real.log g := Real.log_pos (by exact_mod_cast (show 1 < g by omega))
      have hlogn_pos : 0 < Real.log n := Real.log_pos (by
        have : 1 < g ^ 8 := one_lt_pow₀ (by omega : 1 < g) (by omega)
        exact_mod_cast lt_of_lt_of_le this hn_g8)
      have hnum : 0 < cStar * (n : ℝ) / Real.sqrt (Real.log n / Real.log g) := by positivity
      linarith
    -- Since `PrimeWeightSum g n > 0`, the filtered set of primes is nonempty!
    by_contra hnone
    push Not at hnone
    have hzero : PrimeWeightSum g n = 0 := by
      unfold PrimeWeightSum
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [mem_filter, mem_Ico] at hp
      exact absurd hp.2.2.2 (hnone p hp.1.2 hp.2.1 hp.2.2.1)
    linarith

end D9M2CaseSplitWhole
end DigitSums

#print axioms DigitSums.D9M2CaseSplitWhole.lem_bgr_pairing_nonflat
#print axioms DigitSums.D9M2CaseSplitWhole.nonflat_block_tiling_count
#print axioms DigitSums.D9M2CaseSplitWhole.lem_bgr_pairing_nonflat_coset
#print axioms DigitSums.D9M2CaseSplitWhole.row5_flat_run_pigeonhole
#print axioms DigitSums.D9M2CaseSplitWhole.tab_bgr_cases_exhaustive
#print axioms DigitSums.D9M2CaseSplitWhole.row5_two_flat_runs
#print axioms DigitSums.D9M2CaseSplitWhole.thm_bgr_conjL_all_n
