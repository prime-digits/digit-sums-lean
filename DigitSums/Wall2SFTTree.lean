import Mathlib

/-!
# Wall 2 SFT-Tree Counting Core & Exact Breakpoint Certificate (`L074`, v2 + v1)

Formalizes Theorem `W2-SFT-TREE` from:
- Primary source (per Moderator Addendum): `notes/exchange/in/wall2/wall2_sft_tree_v2.md`
  (MD5 `47ae26b0fb8314e87b6274f1b11994d1`), and
- Original v1 closed-form rational kill bound & 5-row table:
  `notes/exchange/in/wall2/wall2_sft_tree_length2.md` (MD5 `c56bf095`).

## Summary of Results & Audit Findings
1. **Piece 1 — Same-generation gap spacing (`spacing_lemma_rat`, for all `b ≥ 2, L ≥ 1`):**
   Generation-`j` (`j ≥ L`) forbidden cylinders `[m b^{-j}, (m+1) b^{-j}]` (`m = p b^L + w`,
   `0 ≤ w < b^L`, `0 ≤ p < b^{j-L}`) lie in `[0, 1]` and satisfy
   `|m₁ b^{-j} - m₂ b^{-j}| ≥ b^L b^{-j}` over `ℚ` whenever `p₁ ≠ p₂`.
2. **Piece 2 (v2) — Per-generation sub-interval & gap-count bounds:**
   - `gap_touches_subintervals_card_le`: an open gap `(y, y + x L₁)` (`L₁ > 0, x > 0`) meets at
     most `⌈x⌉₊ + 1` closed sub-intervals `[a + c L₁, a + (c+1) L₁]` (`0 ≤ c < M`). (We also record
     `closed_gap_closed_subintervals_three_hits` showing that closed-gap-vs-closed-subinterval hits
     `⌈1⌉₊ + 2 = 3` at `x = 1`, confirming open Cantor gaps are used.)
   - `same_gen_gaps_card_le`: any finite family of gaps `[y_i, y_i + x L₁]` with left endpoints
     pairwise separated by `≥ b^L x L₁` that meet `[a, a + M L₁]` has cardinality at most
     `⌊(M + x) / (b^L x)⌋₊ + 1`.
   - **Piece 2 (v1) — Closed-form rational `K_kill` bound (`v1_kKill_geom_bound`):**
     Defines `K_gen(b, M)` without logarithms (proving `K_gen` is the exact least `k` with
     `b^k > M`) and proves the closed-form geometric-progression inequality `∑ ≤ K_kill` with no
     extra hypotheses needed.
3. **Piece 3 (v2 & v1) — Exact finite-breakpoint/midpoint theorem & corollary tables:**
   - `kKillExact_eq_max_testPoints`: proves that the continuous supremum `K_kill^exact(b, L; M, ρ)`
     over `u ∈ (1/ρ, b/ρ]` equals the maximum over the explicit finite set `testPointsRatSet`
     consisting of all rational breakpoints (`x_j ∈ ℤ`, `(M + x_j)/(b^L x_j) ∈ ℤ`, `x_j = M/ρ`, and
     `u = b/ρ`) **plus** all midpoints between consecutive sorted breakpoints, and equals the
     logarithmic-depth `Bool`/`ℕ` binary-tree evaluator `bpMaxFast`.
   - **Audit discrepancy found in Row 6 of `wall2_sft_tree_v2.md` (`v2_table_eight_rows_S`,
     `v2_row6_witness_1148`):**
     For `(7, L=2) ∩ (5, L=2)` at `(M, ρ₁, ρ₂) = (2048, 5, 7/2)`, `K_kill^exact(7, 2; 2048, 5) = 639`
     and `K_kill^exact(5, 2; 2048, 7/2) = 1148` (attained on `u ∈ (179/625, 2048/7149]`, e.g.
     `u = 2048/7149`: `574 + 174 + 108 + 111 + 181 = 1148`), so the exact surviving count is
     **`S = 259`** (`259 ≥ 2`), NOT `260` as printed in `wall2_sft_tree_v2.md`! All other 7 rows of
     the v2 table (`290, 158, 1104, 1291, 1679, 897, 58`) and all 5 rows of the v1 table
     (`134, 956, 1315, 258, 2825`) match their stated `S` values exactly.
   - **Base-case & `J₀` length audit (`exists_base_interval_J0`, `v2_all_rows_base_and_J0`,
     `caseB_b11_b5_counterexample`):** Proves `L₀ ≥ 1/8` (Rows 1–5, for all `λ ∈ (1/2, b₂/2]`) and
     `L₀ ≥ 1/4` (Rows 6–8, for all `λ ∈ [1, b₂)` and Case A `λ ∈ [1, b₂/2]`), plus all base-case
     gap inequalities; and exhibits an explicit coprime counterexample `(b₁ = 11, b₂ = 5, L₁ = L₂ = 1,
     λ = 5^{10}/11^7 ∈ (1/2, 1), w₁ = 1, w₂ = 3)` where Case B's general prose condition `b₁ ≥ 10`
     without `2 b₁^{-L₁} + b₂^{-L₂} ≤ 1/4` leaves every complementary subinterval of `[0, λ]` of
     length `< 1/8`.
-/

namespace DigitSums.Wall2SFTTree

open scoped BigOperators

/-! ## 1. Piece 1: Generation-`j` Forbidden Cylinder Spacing over `ℚ` (`L ≥ 1`) -/

/-- Left endpoint `(p * b^L + w) / b^j` over `ℚ` of a generation-`j` forbidden cylinder. -/
def forbCylLeft (b L w j p : ℕ) : ℚ :=
  ((p * b ^ L + w : ℕ) : ℚ) / (b : ℚ) ^ j

/-- Right endpoint `(p * b^L + w + 1) / b^j` over `ℚ` of a generation-`j` forbidden cylinder. -/
def forbCylRight (b L w j p : ℕ) : ℚ :=
  ((p * b ^ L + w + 1 : ℕ) : ℚ) / (b : ℚ) ^ j

/-- Every generation-`j` forbidden cylinder (`j ≥ L`, `w < b^L`, `p < b^(j - L)`) lies in `[0, 1]`. -/
theorem forbCyl_in_unit_interval {b L w j p : ℕ}
    (hb : 2 ≤ b) (hw : w < b ^ L) (hj : L ≤ j) (hp : p < b ^ (j - L)) :
    0 ≤ forbCylLeft b L w j p ∧ forbCylRight b L w j p ≤ 1 := by
  have hb_pos : (0 : ℚ) < (b : ℚ) ^ j := pow_pos (by exact_mod_cast (by omega : 0 < b)) j
  constructor
  · unfold forbCylLeft; positivity
  · unfold forbCylRight
    rw [div_le_one hb_pos]
    have hpow : b ^ (j - L) * b ^ L = b ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
    have hlt : p * b ^ L + w + 1 ≤ b ^ j := by
      have hp1 : (p + 1) * b ^ L ≤ b ^ (j - L) * b ^ L :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hp)
      rw [hpow, add_mul, one_mul] at hp1
      omega
    exact_mod_cast hlt

/-- **Piece 1 (`spacing_lemma_rat`):** For `b ≥ 2`, `L ≥ 1`, `w < b^L`, `j ≥ L`, and distinct prefixes
    `p₁ ≠ p₂`, the left endpoints of the corresponding generation-`j` forbidden cylinders are at
    distance at least `b^L / b^j` over `ℚ`. -/
theorem spacing_lemma_rat {b L w j p1 p2 : ℕ}
    (hb : 2 ≤ b) (_hL : 1 ≤ L) (_hw : w < b ^ L) (_hj : L ≤ j) (hp : p1 ≠ p2) :
    |(forbCylLeft b L w j p1) - (forbCylLeft b L w j p2)| ≥ (b : ℚ) ^ L / (b : ℚ) ^ j := by
  have hbj_pos : (0 : ℚ) < (b : ℚ) ^ j := pow_pos (by exact_mod_cast (by omega : 0 < b)) j
  have hbL_pos : (0 : ℚ) ≤ (b : ℚ) ^ L := by positivity
  unfold forbCylLeft
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · have hp_diff : (1 : ℚ) ≤ (p2 : ℚ) - (p1 : ℚ) := by
      have : p1 + 1 ≤ p2 := Nat.succ_le_of_lt hlt
      have hq : (p1 : ℚ) + 1 ≤ (p2 : ℚ) := by exact_mod_cast this
      linarith
    have hdiff : ((p1 * b ^ L + w : ℕ) : ℚ) / (b : ℚ) ^ j -
        ((p2 * b ^ L + w : ℕ) : ℚ) / (b : ℚ) ^ j =
        -(((p2 : ℚ) - (p1 : ℚ)) * (b : ℚ) ^ L / (b : ℚ) ^ j) := by
      push_cast; ring
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) hbL_pos) hbj_pos.le)]
    exact div_le_div_of_nonneg_right (by nlinarith) hbj_pos.le
  · have hp_diff : (1 : ℚ) ≤ (p1 : ℚ) - (p2 : ℚ) := by
      have : p2 + 1 ≤ p1 := Nat.succ_le_of_lt hgt
      have hq : (p2 : ℚ) + 1 ≤ (p1 : ℚ) := by exact_mod_cast this
      linarith
    have hdiff : ((p1 * b ^ L + w : ℕ) : ℚ) / (b : ℚ) ^ j -
        ((p2 * b ^ L + w : ℕ) : ℚ) / (b : ℚ) ^ j =
        ((p1 : ℚ) - (p2 : ℚ)) * (b : ℚ) ^ L / (b : ℚ) ^ j := by
      push_cast; ring
    rw [hdiff, abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) hbL_pos) hbj_pos.le)]
    exact div_le_div_of_nonneg_right (by nlinarith) hbj_pos.le

/-! ## 2. Piece 2 (v2 & v1): Per-Generation Touching/Gap Bounds & `K_gen` / `K_kill` -/

section RealBounds
open scoped Classical

/-- **Piece 2a (v2) — Sub-interval touching bound (`gap_touches_subintervals_card_le`):**
    Subdivide `[a, a + M * L₁]` (`L₁ > 0`) into the `M` closed sub-intervals
    `[a + c * L₁, a + (c + 1) * L₁]` (`0 ≤ c < M`). Any open gap `(y, y + x * L₁)` of length
    `x * L₁` (`x > 0`) meets at most `⌈x⌉₊ + 1` of these sub-intervals. -/
theorem gap_touches_subintervals_card_le
    (M : ℕ) (a L1 y x : ℝ) (hL1 : 0 < L1) (_hx : 0 < x) :
    let hits := (Finset.range M).filter (fun c : ℕ =>
      (Set.Icc (a + (c : ℝ) * L1) (a + ((c : ℝ) + 1) * L1) ∩
        Set.Ioo y (y + x * L1)).Nonempty)
    hits.card ≤ ⌈x⌉₊ + 1 := by
  intro hits
  by_cases hne : hits.Nonempty
  · set c0 := hits.min' hne
    have hc0_mem : c0 ∈ hits := Finset.min'_mem hits hne
    have hc0_inter : (Set.Icc (a + (c0 : ℝ) * L1) (a + ((c0 : ℝ) + 1) * L1) ∩
        Set.Ioo y (y + x * L1)).Nonempty := (Finset.mem_filter.mp hc0_mem).2
    rcases hc0_inter with ⟨z0, hz0_sub, hz0_gap⟩
    have hy_lt : y < a + ((c0 : ℝ) + 1) * L1 := lt_of_lt_of_le hz0_gap.1 hz0_sub.2
    have hsub : hits ⊆ Finset.Icc c0 (c0 + ⌈x⌉₊) := by
      intro c hc
      rw [Finset.mem_Icc]
      refine ⟨Finset.min'_le hits c hc, ?_⟩
      rcases (Finset.mem_filter.mp hc).2 with ⟨z, hz_sub, hz_gap⟩
      have ha_lt : a + (c : ℝ) * L1 < y + x * L1 := lt_of_le_of_lt hz_sub.1 hz_gap.2
      have hmul_lt : ((c : ℝ) - (c0 : ℝ) - 1) * L1 < x * L1 := by linarith
      have hdiff_lt : (c : ℝ) - (c0 : ℝ) - 1 < x := by nlinarith
      have hx_le : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
      have hc_lt_real : (c : ℝ) < ((c0 + ⌈x⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hc_lt_nat : c < c0 + ⌈x⌉₊ + 1 := by exact_mod_cast hc_lt_real
      omega
    calc hits.card ≤ (Finset.Icc c0 (c0 + ⌈x⌉₊)).card := Finset.card_le_card hsub
      _ = ⌈x⌉₊ + 1 := by simp; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp

/-- Note on endpoint convention: if BOTH the gap `[y, y + x * L₁]` and the sub-intervals are taken
    closed, `x = 1` can meet `3 = ⌈1⌉₊ + 2` closed sub-intervals (`c = 0, 1, 2` at `y = L₁`). -/
theorem closed_gap_closed_subintervals_three_hits :
    ((Finset.range 4).filter (fun c : ℕ =>
      (Set.Icc ((c : ℝ)) ((c : ℝ) + 1) ∩ Set.Icc (1 : ℝ) 2).Nonempty)).card = 3 := by
  have heq : (Finset.range 4).filter (fun c : ℕ =>
      (Set.Icc ((c : ℝ)) ((c : ℝ) + 1) ∩ Set.Icc (1 : ℝ) 2).Nonempty) = {0, 1, 2} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_range, Set.Nonempty, Set.mem_inter_iff, Set.mem_Icc,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, z, ⟨hz1, hz2⟩, ⟨hz3, hz4⟩⟩
      have hc2 : (c : ℝ) ≤ 2 := by linarith
      have hc_nat : c ≤ 2 := by exact_mod_cast hc2
      omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨by norm_num, 1, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      · exact ⟨by norm_num, 1, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      · exact ⟨by norm_num, 2, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  rw [heq]
  decide

/-- Helper lemma: any nonempty `D`-separated `Finset ℝ` (`D > 0`) spans at least `(|T| - 1) * D`. -/
lemma spaced_finset_span :
    ∀ (n : ℕ) (T : Finset ℝ), T.card = n → ∀ {D : ℝ}, 0 < D →
    (∀ u ∈ T, ∀ v ∈ T, u ≠ v → |u - v| ≥ D) →
    (hT : T.Nonempty) → ((n - 1 : ℕ) : ℝ) * D ≤ T.max' hT - T.min' hT
  | 0, T, hcard, _, _, _, hT => by
    exfalso; exact Nat.ne_of_gt (Finset.card_pos.mpr hT) hcard
  | 1, T, _, D, _, _, hT => by
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul]
    linarith [Finset.min'_le T (T.max' hT) (Finset.max'_mem T hT)]
  | k + 2, T, hcard, D, hD, hsp, hT => by
    set m := T.max' hT
    have hm_mem : m ∈ T := Finset.max'_mem T hT
    set T' := T.erase m
    have hcard' : T'.card = k + 1 := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]; rfl
    have hT' : T'.Nonempty := Finset.card_pos.mp (by omega)
    have hsp' : ∀ u ∈ T', ∀ v ∈ T', u ≠ v → |u - v| ≥ D := fun u hu v hv huv =>
      hsp u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) huv
    have ih := spaced_finset_span (k + 1) T' hcard' hD hsp' hT'
    set m' := T'.max' hT'
    have hm'_mem_T' : m' ∈ T' := Finset.max'_mem T' hT'
    have hm'_mem_T : m' ∈ T := Finset.mem_of_mem_erase hm'_mem_T'
    have hm'_ne : m' ≠ m := Finset.ne_of_mem_erase hm'_mem_T'
    have hm'_le : m' ≤ m := Finset.le_max' T m' hm'_mem_T
    have hgap : D ≤ m - m' := by
      have h1 := hsp m hm_mem m' hm'_mem_T hm'_ne.symm
      rwa [abs_of_nonneg (by linarith)] at h1
    have hmin_le : T.min' hT ≤ T'.min' hT' :=
      Finset.min'_le T (T'.min' hT') (Finset.mem_of_mem_erase (Finset.min'_mem T' hT'))
    have hcast : ((k + 2 - 1 : ℕ) : ℝ) * D = ((k + 1 - 1 : ℕ) : ℝ) * D + D := by
      push_cast; ring
    linarith

/-- **Piece 2b (v2) — Same-generation gap count bound (`same_gen_gaps_card_le`):**
    Let `G : Finset ι` index gaps `[y i, y i + x * L₁]` (`L₁ > 0, x > 0, bL > 0`) whose left
    endpoints satisfy `|y i - y j| ≥ bL * x * L₁` for `i ≠ j` and which each intersect
    `[a, a + M * L₁]`. Then `G.card ≤ ⌊(M + x) / (bL * x)⌋₊ + 1`. -/
theorem same_gen_gaps_card_le {ι : Type*} [DecidableEq ι]
    (G : Finset ι) (y : ι → ℝ) (M : ℕ) (a L1 x bL : ℝ)
    (hL1 : 0 < L1) (hx : 0 < x) (hbL : 0 < bL)
    (hsp : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → |y i - y j| ≥ bL * x * L1)
    (hinter : ∀ i ∈ G, (Set.Icc (y i) (y i + x * L1) ∩ Set.Icc a (a + (M : ℝ) * L1)).Nonempty) :
    G.card ≤ ⌊((M : ℝ) + x) / (bL * x)⌋₊ + 1 := by
  by_cases hG : G.Nonempty
  · have hD : 0 < bL * x * L1 := mul_pos (mul_pos hbL hx) hL1
    have hinj : Set.InjOn y G := by
      intro i hi j hj hij
      by_contra hne
      have h1 := hsp i hi j hj hne
      rw [hij, sub_self, abs_zero] at h1
      linarith
    set T := G.image y
    have hT_card : T.card = G.card := Finset.card_image_of_injOn hinj
    have hT : T.Nonempty := hG.image y
    have hspT : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → |u - v| ≥ bL * x * L1 := by
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      exact hsp i hi j hj (fun heq => huv (congr_arg y heq))
    have hspan := spaced_finset_span T.card T rfl hD hspT hT
    rcases Finset.mem_image.mp (Finset.max'_mem T hT) with ⟨imax, himax, himax_eq⟩
    rcases Finset.mem_image.mp (Finset.min'_mem T hT) with ⟨imin, himin, himin_eq⟩
    rcases hinter imax himax with ⟨zmax, hzmax1, hzmax2⟩
    rcases hinter imin himin with ⟨zmin, hzmin1, hzmin2⟩
    have hmax_ub : T.max' hT ≤ a + (M : ℝ) * L1 := by linarith [himax_eq, hzmax1.1, hzmax2.2]
    have hmin_lb : a - x * L1 ≤ T.min' hT := by linarith [himin_eq, hzmin1.2, hzmin2.1]
    have hprod_le : ((G.card - 1 : ℕ) : ℝ) * (bL * x * L1) ≤ ((M : ℝ) + x) * L1 := by
      rw [← hT_card]; linarith
    have hdiv_le : ((G.card - 1 : ℕ) : ℝ) ≤ ((M : ℝ) + x) / (bL * x) := by
      rw [le_div_iff₀ (mul_pos hbL hx)]
      nlinarith
    have hnat_le : G.card - 1 ≤ ⌊((M : ℝ) + x) / (bL * x)⌋₊ := Nat.le_floor hdiv_le
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hG
    rw [hG]; simp

end RealBounds

/-- Computable loop finding the least `k` such that `M < b ^ k` (`K_gen = ⌊log_b M⌋ + 1`,
    zero real logarithms). -/
def kGenAux (b M : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc => if Nat.blt M (b ^ acc) then acc else kGenAux b M fuel (acc + 1)

/-- `K_gen(b, M)` = least `k : ℕ` with `M < b ^ k`. -/
def K_gen (b M : ℕ) : ℕ := kGenAux b M (M + 1) 0

lemma two_pow_gt_self : ∀ n : ℕ, n < 2 ^ (n + 1)
  | 0 => by norm_num
  | n + 1 => by
    have ih := two_pow_gt_self n
    calc n + 1 < 2 ^ (n + 1) + 1 := by omega
      _ ≤ 2 ^ (n + 1) + 2 ^ (n + 1) := by
          have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
          omega
      _ = 2 ^ (n + 2) := by ring

lemma kGenAux_spec {b M : ℕ} :
    ∀ (fuel acc : ℕ), M < b ^ (acc + fuel) →
    (∀ j < acc, b ^ j ≤ M) →
    M < b ^ (kGenAux b M fuel acc) ∧ ∀ j < kGenAux b M fuel acc, b ^ j ≤ M
  | 0, acc, hgt, hle => by
    simp only [kGenAux, add_zero] at hgt ⊢
    exact ⟨hgt, hle⟩
  | fuel + 1, acc, hgt, hle => by
    simp only [kGenAux]
    cases hblt : Nat.blt M (b ^ acc)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hge : b ^ acc ≤ M := by
        have hnot : ¬ (M < b ^ acc) := by simp [← Nat.blt_eq, hblt]
        omega
      apply kGenAux_spec fuel (acc + 1)
      · simpa [Nat.add_assoc, Nat.add_comm 1 fuel] using hgt
      · intro j hj
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact hle j hlt
        · exact hge
    · simp only [↓reduceIte]
      exact ⟨by simpa [Nat.blt_eq] using hblt, hle⟩

/-- `K_gen b M` is the exact least exponent `k` with `b ^ k > M` (`Nat.find` characterization). -/
theorem K_gen_spec {b : ℕ} (M : ℕ) (hb : 2 ≤ b) :
    M < b ^ (K_gen b M) ∧ ∀ j < K_gen b M, b ^ j ≤ M := by
  apply kGenAux_spec (M + 1) 0
  · simp only [zero_add]
    exact lt_of_lt_of_le (two_pow_gt_self M) (Nat.pow_le_pow_left hb (M + 1))
  · intro j hj; omega

/-- **Piece 2 (v1) — Closed-form rational `K_kill` (`wall2_sft_tree_length2.md` §2):** -/
def K_kill_v1 (b L M : ℕ) (rho : ℚ) : ℚ :=
  (K_gen b M : ℚ) * ((M : ℚ) / (b : ℚ) ^ L + 2 * (1 + 1 / (b : ℚ) ^ L)) +
  ((2 * (M : ℚ) * rho) / (b : ℚ) ^ L + (1 + 1 / (b : ℚ) ^ L) * ((M : ℚ) / rho)) *
    ((b : ℚ) / ((b : ℚ) - 1))

lemma geom_inv_sum_le {b : ℝ} (hb : 2 ≤ b) :
    ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 / b) ^ j ≤ b / (b - 1)
  | 0 => by
    simp
    exact div_nonneg (by linarith) (by linarith)
  | m + 1 => by
    have hb_pos : 0 < b := by linarith
    have hb1_pos : 0 < b - 1 := by linarith
    have hmul : (1 - 1 / b) * (∑ j ∈ Finset.range (m + 1), (1 / b) ^ j) =
        1 - (1 / b) ^ (m + 1) := by
      have h := geom_sum_mul_neg (1 / b) (m + 1)
      linarith
    have hle1 : (1 - 1 / b) * (∑ j ∈ Finset.range (m + 1), (1 / b) ^ j) ≤ 1 := by
      have hpow_nonneg : 0 ≤ (1 / b) ^ (m + 1) := by positivity
      linarith
    have hfac : 1 - 1 / b = (b - 1) / b := by field_simp [hb_pos.ne']
    rw [hfac] at hle1
    rw [le_div_iff₀ hb1_pos]
    have h2 : ((b - 1) / b) * (∑ j ∈ Finset.range (m + 1), (1 / b) ^ j) * b ≤ 1 * b :=
      mul_le_mul_of_nonneg_right hle1 hb_pos.le
    have h3 : ((b - 1) / b) * (∑ j ∈ Finset.range (m + 1), (1 / b) ^ j) * b =
        (∑ j ∈ Finset.range (m + 1), (1 / b) ^ j) * (b - 1) := by
      field_simp [hb_pos.ne']
    linarith

/-- **Piece 2 (v1) Theorem (`v1_kKill_geom_bound`):**
    For `b ≥ 2`, `L ≥ 1`, `M ≥ 1`, `ρ > 0`, and ANY geometric progression `x_j = x₀ * b^j`
    (`0 ≤ j < m`) lying in `(1/ρ, M/ρ]`, automatically `m ≤ K_gen b M` and
    `∑_{j < m} (M/(b^L x_j) + 1 + 1/b^L)(x_j + 2) ≤ K_kill_v1 b L M ρ` (zero extra hypotheses!). -/
theorem v1_kKill_geom_bound {b L M m : ℕ} (hb : 2 ≤ b) (_hL : 1 ≤ L) (rho : ℚ) (hrho : 0 < rho)
    (x0 : ℝ) (hx_lo : ∀ j < m, (1 : ℝ) / (rho : ℝ) < x0 * (b : ℝ) ^ j)
    (hx_hi : ∀ j < m, x0 * (b : ℝ) ^ j ≤ (M : ℝ) / (rho : ℝ)) :
    m ≤ K_gen b M ∧
    (∑ j ∈ Finset.range m,
      ((M : ℝ) / ((b : ℝ) ^ L * (x0 * (b : ℝ) ^ j)) + 1 + 1 / (b : ℝ) ^ L) *
        (x0 * (b : ℝ) ^ j + 2)) ≤ (K_kill_v1 b L M rho : ℝ) := by
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hrho_real : (0 : ℝ) < (rho : ℝ) := by exact_mod_cast hrho
  have hm_le : m ≤ K_gen b M := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact Nat.zero_le _
    · have h0 := hx_lo 0 hm_pos
      have hlast := hx_hi (m - 1) (by omega)
      simp only [pow_zero, mul_one] at h0
      have hpow_lt : (b : ℝ) ^ (m - 1) < (M : ℝ) := by
        have h1 : ((1 : ℝ) / (rho : ℝ)) * (b : ℝ) ^ (m - 1) < x0 * (b : ℝ) ^ (m - 1) :=
          mul_lt_mul_of_pos_right h0 (pow_pos hb_pos _)
        have h2 : ((1 : ℝ) / (rho : ℝ)) * (b : ℝ) ^ (m - 1) < (M : ℝ) / (rho : ℝ) :=
          lt_of_lt_of_le h1 hlast
        have h3 : (b : ℝ) ^ (m - 1) / (rho : ℝ) < (M : ℝ) / (rho : ℝ) := by
          rwa [one_div_mul_eq_div] at h2
        exact (div_lt_div_iff_of_pos_right hrho_real).mp h3
      have hpow_nat : b ^ (m - 1) < M := by exact_mod_cast hpow_lt
      by_contra hcontra
      have hkg_le : K_gen b M ≤ m - 1 := by omega
      have hpow_mono : b ^ (K_gen b M) ≤ b ^ (m - 1) := Nat.pow_le_pow_right (by omega) hkg_le
      have hgt := (K_gen_spec M hb).1
      omega
  refine ⟨hm_le, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Finset.range_zero, Finset.sum_empty]
    unfold K_kill_v1
    push_cast
    have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by linarith
    positivity
  · have hx0_gt : (1 : ℝ) / (rho : ℝ) < x0 := by simpa using hx_lo 0 hm_pos
    have hx0_pos : 0 < x0 := lt_trans (by positivity) hx0_gt
    have hinv_x0 : 1 / x0 ≤ (rho : ℝ) := by
      rw [div_le_iff₀ hx0_pos]
      have := (div_lt_iff₀ hrho_real).mp hx0_gt
      linarith
    have hlast_le : x0 * (b : ℝ) ^ (m - 1) ≤ (M : ℝ) / (rho : ℝ) := hx_hi (m - 1) (by omega)
    have hsum_expand : (∑ j ∈ Finset.range m,
        ((M : ℝ) / ((b : ℝ) ^ L * (x0 * (b : ℝ) ^ j)) + 1 + 1 / (b : ℝ) ^ L) *
          (x0 * (b : ℝ) ^ j + 2)) =
        (m : ℝ) * ((M : ℝ) / (b : ℝ) ^ L + 2 * (1 + 1 / (b : ℝ) ^ L)) +
        ((2 * (M : ℝ)) / (b : ℝ) ^ L) * ((1 / x0) * ∑ j ∈ Finset.range m, (1 / (b : ℝ)) ^ j) +
        (1 + 1 / (b : ℝ) ^ L) * ∑ j ∈ Finset.range m, (x0 * (b : ℝ) ^ j) := by
      have hbL_ne : (b : ℝ) ^ L ≠ 0 := pow_ne_zero L hb_pos.ne'
      have hterm : ∀ j : ℕ,
          ((M : ℝ) / ((b : ℝ) ^ L * (x0 * (b : ℝ) ^ j)) + 1 + 1 / (b : ℝ) ^ L) *
            (x0 * (b : ℝ) ^ j + 2) =
          ((M : ℝ) / (b : ℝ) ^ L + 2 * (1 + 1 / (b : ℝ) ^ L)) +
          ((2 * (M : ℝ)) / (b : ℝ) ^ L) * ((1 / x0) * (1 / (b : ℝ)) ^ j) +
          (1 + 1 / (b : ℝ) ^ L) * (x0 * (b : ℝ) ^ j) := by
        intro j
        have hbj_ne : (b : ℝ) ^ j ≠ 0 := pow_ne_zero j hb_pos.ne'
        rw [one_div_pow]
        field_simp [hbL_ne, hbj_ne, hx0_pos.ne']
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    rw [hsum_expand]
    have hsum_inv : (1 / x0) * (∑ j ∈ Finset.range m, (1 / (b : ℝ)) ^ j) ≤
        (rho : ℝ) * ((b : ℝ) / ((b : ℝ) - 1)) := by
      exact mul_le_mul hinv_x0 (geom_inv_sum_le hb_real m)
        (Finset.sum_nonneg fun _ _ => by positivity) hrho_real.le
    have hsum_pos : (∑ j ∈ Finset.range m, (x0 * (b : ℝ) ^ j)) ≤
        ((M : ℝ) / (rho : ℝ)) * ((b : ℝ) / ((b : ℝ) - 1)) := by
      have hreindex : (∑ j ∈ Finset.range m, (x0 * (b : ℝ) ^ j)) =
          ∑ i ∈ Finset.range m, (x0 * (b : ℝ) ^ (m - 1)) * (1 / (b : ℝ)) ^ i := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < m := Finset.mem_range.mp hi
        have hpow_split : (b : ℝ) ^ (m - 1) = (b : ℝ) ^ (m - 1 - i) * (b : ℝ) ^ i := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [one_div_pow, hpow_split]
        field_simp [pow_ne_zero i hb_pos.ne']
      rw [hreindex, ← Finset.mul_sum]
      exact mul_le_mul hlast_le (geom_inv_sum_le hb_real m)
        (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    have hm_real : (m : ℝ) ≤ (K_gen b M : ℝ) := by exact_mod_cast hm_le
    have hconst_le : (m : ℝ) * ((M : ℝ) / (b : ℝ) ^ L + 2 * (1 + 1 / (b : ℝ) ^ L)) ≤
        (K_gen b M : ℝ) * ((M : ℝ) / (b : ℝ) ^ L + 2 * (1 + 1 / (b : ℝ) ^ L)) :=
      mul_le_mul_of_nonneg_right hm_real (by positivity)
    have ht2 : ((2 * (M : ℝ)) / (b : ℝ) ^ L) * ((1 / x0) * ∑ j ∈ Finset.range m, (1 / (b : ℝ)) ^ j) ≤
        ((2 * (M : ℝ) * (rho : ℝ)) / (b : ℝ) ^ L) * ((b : ℝ) / ((b : ℝ) - 1)) := by
      have h := mul_le_mul_of_nonneg_left hsum_inv (by positivity : (0 : ℝ) ≤ (2 * (M : ℝ)) / (b : ℝ) ^ L)
      linarith [ (by ring : ((2 * (M : ℝ)) / (b : ℝ) ^ L) * ((rho : ℝ) * ((b : ℝ) / ((b : ℝ) - 1))) =
        ((2 * (M : ℝ) * (rho : ℝ)) / (b : ℝ) ^ L) * ((b : ℝ) / ((b : ℝ) - 1))) ]
    have ht3 : (1 + 1 / (b : ℝ) ^ L) * (∑ j ∈ Finset.range m, (x0 * (b : ℝ) ^ j)) ≤
        (1 + 1 / (b : ℝ) ^ L) * ((M : ℝ) / (rho : ℝ)) * ((b : ℝ) / ((b : ℝ) - 1)) := by
      have h := mul_le_mul_of_nonneg_left hsum_pos (by positivity : (0 : ℝ) ≤ 1 + 1 / (b : ℝ) ^ L)
      linarith [ (by ring : (1 + 1 / (b : ℝ) ^ L) * (((M : ℝ) / (rho : ℝ)) * ((b : ℝ) / ((b : ℝ) - 1))) =
        (1 + 1 / (b : ℝ) ^ L) * ((M : ℝ) / (rho : ℝ)) * ((b : ℝ) / ((b : ℝ) - 1))) ]
    unfold K_kill_v1
    push_cast
    linarith

/-! ## 3. Piece 3 (v2): Exact Finite-Breakpoint + Midpoint Reduction of `K_kill^exact` -/

/-- Primitive `Bool`-backed pure-`ℕ` evaluation of the per-step kill sum at `u = num / den`
    (zero `Decidable` dictionary construction inside kernel WHNF). -/
def killSumFrac (b L M rNum rDen num den : ℕ) : ℕ :=
  (List.range (K_gen b M)).foldl (fun acc j =>
    let xNum := num * b ^ j
    if Nat.ble (xNum * rNum) (M * rDen * den) then
      let fl := (M * den + xNum) / (b ^ L * xNum)
      let ce := (xNum + den - 1) / den
      acc + (fl + 1) * (ce + 1)
    else acc) 0

/-- Primitive `Bool` domain check `0 < num ∧ 0 < den ∧ 1/ρ < num/den ≤ b/ρ`. -/
def inDomFracB (b rNum rDen num den : ℕ) : Bool :=
  Nat.blt 0 num && Nat.blt 0 den &&
  Nat.blt (rDen * den) (rNum * num) && Nat.ble (rNum * num) (b * rDen * den)

/-- Logarithmic-depth (`d`-level binary tree) maximum of `f` over `[lo, lo + 2^d)`.
    Keeps Lean 4 kernel recursion depth `≤ 12` for `M ≤ 4096` without `native_decide`! -/
def rangeMaxPow2 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, lo => f lo
  | d + 1, lo => max (rangeMaxPow2 f d lo) (rangeMaxPow2 f d (lo + 2 ^ d))

/-- Evaluate `killSumFrac` if `inDomFracB`, else `0`. -/
def evalCandFrac (b L M rNum rDen num den : ℕ) : ℕ :=
  if inDomFracB b rNum rDen num den then
    killSumFrac b L M rNum rDen num den
  else 0

/-- Per-generation lower bound `⌊b^j / ρ⌋ + 1` on integer `x_j = k`. -/
def kCeilLo (b rNum rDen j : ℕ) : ℕ := (b ^ j * rDen) / rNum + 1

/-- Per-generation count of integer `x_j = k` candidates (`k ∈ [kCeilLo, min(⌈b^{j+1}/ρ⌉, ⌈M/ρ⌉)]`). -/
def kCeilLen (b M rNum rDen j : ℕ) : ℕ :=
  min ((b ^ (j + 1) * rDen + rNum - 1) / rNum) ((M * rDen + rNum - 1) / rNum) + 1 -
    kCeilLo b rNum rDen j

/-- Per-generation upper bound `⌊M ρ / (b^L b^j)⌋ + 1` on integer `(M + x_j)/(b^L x_j) = k`. -/
def kFloorLen (b L M rNum rDen j : ℕ) : ℕ :=
  (M * rNum) / (rDen * b ^ L * b ^ j) + 1

/-- Per-generation maximum over all candidate breakpoints in generation `j`. -/
def genMaxFast (b L M rNum rDen j : ℕ) : ℕ :=
  let bj := b ^ j
  let cLen := kCeilLen b M rNum rDen j
  let fLen := kFloorLen b L M rNum rDen j
  let cLo := kCeilLo b rNum rDen j
  let cCut := evalCandFrac b L M rNum rDen (M * rDen) (rNum * bj)
  let cInt := rangeMaxPow2 (fun i =>
    if Nat.blt i cLen then evalCandFrac b L M rNum rDen (cLo + i) bj else 0)
    (K_gen 2 cLen) 0
  let cFl := rangeMaxPow2 (fun i =>
    if Nat.blt i fLen then evalCandFrac b L M rNum rDen M (((i + 1) * b ^ L - 1) * bj) else 0)
    (K_gen 2 fLen) 0
  max cCut (max cInt cFl)

/-- **Logarithmic-depth `Bool`/`ℕ` evaluator `bpMaxFast` for `K_kill^exact(b, L; M, ρ)`:** -/
def bpMaxFast (b L M rNum rDen : ℕ) : ℕ :=
  (List.range (K_gen b M)).foldl
    (fun best j => max best (genMaxFast b L M rNum rDen j))
    (evalCandFrac b L M rNum rDen (b * rDen) rNum)

section ExactReduction
open scoped Classical

/-- The exact v2 single-phase kill sum at `u : ℝ` (`ρ = rNum / rDen`):
    `∑_{j < K_gen(b, M), u b^j ≤ M / ρ} (⌊(M + u b^j)/(b^L u b^j)⌋₊ + 1)(⌈u b^j⌉₊ + 1)`. -/
noncomputable def killSumReal (b L M rNum rDen : ℕ) (u : ℝ) : ℕ :=
  ∑ j ∈ Finset.range (K_gen b M),
    if u * (b : ℝ) ^ j ≤ ((M : ℝ) * (rDen : ℝ)) / (rNum : ℝ) then
      (⌊((M : ℝ) + u * (b : ℝ) ^ j) / ((b : ℝ) ^ L * (u * (b : ℝ) ^ j))⌋₊ + 1) *
        (⌈u * (b : ℝ) ^ j⌉₊ + 1)
    else 0

/-- Confirmation that no generation `j ≥ K_gen b M` can satisfy `u * b^j ≤ M / ρ` when `u > 1 / ρ`. -/
theorem killSumReal_no_higher_gen {b M rNum rDen j : ℕ} (hb : 2 ≤ b)
    (hrNum : 0 < rNum) (hrDen : 0 < rDen) {u : ℝ}
    (hu : (rDen : ℝ) / (rNum : ℝ) < u) (hj : K_gen b M ≤ j) :
    ¬ (u * (b : ℝ) ^ j ≤ ((M : ℝ) * (rDen : ℝ)) / (rNum : ℝ)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hgt_M : (M : ℝ) < (b : ℝ) ^ j := by
    have h1 : M < b ^ (K_gen b M) := (K_gen_spec M hb).1
    have h2 : b ^ (K_gen b M) ≤ b ^ j := Nat.pow_le_pow_right (by omega) hj
    exact_mod_cast (lt_of_lt_of_le h1 h2)
  have hrNum_pos : (0 : ℝ) < (rNum : ℝ) := by exact_mod_cast hrNum
  have hrDen_pos : (0 : ℝ) < (rDen : ℝ) := by exact_mod_cast hrDen
  have h1 : ((rDen : ℝ) / (rNum : ℝ)) * (b : ℝ) ^ j < u * (b : ℝ) ^ j :=
    mul_lt_mul_of_pos_right hu (pow_pos hb_pos j)
  have h2 : ((M : ℝ) * (rDen : ℝ)) / (rNum : ℝ) < ((rDen : ℝ) / (rNum : ℝ)) * (b : ℝ) ^ j := by
    have h3 : (M : ℝ) * (rDen : ℝ) < (b : ℝ) ^ j * (rDen : ℝ) :=
      mul_lt_mul_of_pos_right hgt_M hrDen_pos
    calc ((M : ℝ) * (rDen : ℝ)) / (rNum : ℝ) < ((b : ℝ) ^ j * (rDen : ℝ)) / (rNum : ℝ) :=
          (div_lt_div_iff_of_pos_right hrNum_pos).mpr h3
      _ = ((rDen : ℝ) / (rNum : ℝ)) * (b : ℝ) ^ j := by ring
  linarith

lemma nat_ceil_div_eq (A B : ℕ) (hB : 0 < B) :
    ⌈(A : ℝ) / (B : ℝ)⌉₊ = (A + B - 1) / B := by
  have hB_real : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · simp only [Nat.cast_zero, zero_div, Nat.ceil_zero, zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  · apply le_antisymm
    · rw [Nat.ceil_le, div_le_iff₀ hB_real]
      have hmod := Nat.div_add_mod (A + B - 1) B
      have hrem : (A + B - 1) % B < B := Nat.mod_lt _ hB
      have hnat : A ≤ ((A + B - 1) / B) * B := by
        have : B * ((A + B - 1) / B) = ((A + B - 1) / B) * B := Nat.mul_comm _ _
        omega
      exact_mod_cast hnat
    · by_contra hlt
      push Not at hlt
      set q := (A + B - 1) / B
      have hceil_le : ⌈(A : ℝ) / (B : ℝ)⌉₊ ≤ q - 1 := by omega
      have hle_real : (A : ℝ) / (B : ℝ) ≤ ((q - 1 : ℕ) : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hceil_le)
      rw [div_le_iff₀ hB_real] at hle_real
      have hnat : A ≤ (q - 1) * B := by exact_mod_cast hle_real
      have hq_pos : 1 ≤ q := by
        dsimp [q]; rw [Nat.le_div_iff_mul_le hB]; omega
      have hmod : B * q + (A + B - 1) % B = A + B - 1 := Nat.div_add_mod (A + B - 1) B
      have hmul : B * q = (q - 1) * B + B := by
        have hq1 : q = (q - 1) + 1 := by omega
        calc B * q = B * ((q - 1) + 1) := by rw [← hq1]
          _ = (q - 1) * B + B := by ring
      omega

lemma foldl_add_eq_sum {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ), l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum
  | [], _ => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [foldl_add_eq_sum f xs (init + f x)]
    omega

lemma list_map_range_sum (f : ℕ → ℕ) :
    ∀ n : ℕ, ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, list_map_range_sum f n]

/-- Exact agreement between `killSumFrac` (`Bool`/`ℕ`-arithmetic) and `killSumReal` (`ℝ`-arithmetic). -/
theorem killSumFrac_eq_killSumReal {b L M rNum rDen num den : ℕ}
    (_hb : 2 ≤ b) (hrNum : 0 < rNum) (_hnum : 0 < num) (hden : 0 < den) :
    killSumFrac b L M rNum rDen num den =
      killSumReal b L M rNum rDen ((num : ℝ) / (den : ℝ)) := by
  unfold killSumFrac killSumReal
  let f : ℕ → ℕ := fun j =>
    let xNum := num * b ^ j
    if Nat.ble (xNum * rNum) (M * rDen * den) = true then
      ((M * den + xNum) / (b ^ L * xNum) + 1) * (((xNum + den - 1) / den) + 1)
    else 0
  have hfold : (List.range (K_gen b M)).foldl (fun acc j =>
      let xNum := num * b ^ j
      if (Nat.ble (xNum * rNum) (M * rDen * den)) = true then
        let fl := (M * den + xNum) / (b ^ L * xNum)
        let ce := (xNum + den - 1) / den
        acc + (fl + 1) * (ce + 1)
      else acc) 0 = ((List.range (K_gen b M)).map f).sum := by
    have hcongr : (fun acc j =>
        let xNum := num * b ^ j
        if (Nat.ble (xNum * rNum) (M * rDen * den)) = true then
          let fl := (M * den + xNum) / (b ^ L * xNum)
          let ce := (xNum + den - 1) / den
          acc + (fl + 1) * (ce + 1)
        else acc) = (fun acc j => acc + f j) := by
      funext acc j
      dsimp [f]
      cases Nat.ble (num * b ^ j * rNum) (M * rDen * den) <;> simp
    rw [hcongr, foldl_add_eq_sum, zero_add]
  rw [hfold, list_map_range_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [f]
  have hrNum_pos : (0 : ℝ) < (rNum : ℝ) := by exact_mod_cast hrNum
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hxj_eq : ((num : ℝ) / (den : ℝ)) * (b : ℝ) ^ j =
      ((num * b ^ j : ℕ) : ℝ) / (den : ℝ) := by push_cast; ring
  have hcond : (num * b ^ j * rNum ≤ M * rDen * den) ↔
      (((num : ℝ) / (den : ℝ)) * (b : ℝ) ^ j ≤ ((M : ℝ) * (rDen : ℝ)) / (rNum : ℝ)) := by
    rw [hxj_eq, div_le_div_iff₀ hden_pos hrNum_pos]
    constructor
    · intro h; exact_mod_cast h
    · intro h
      have hcast : ((num * b ^ j * rNum : ℕ) : ℝ) ≤ ((M * rDen * den : ℕ) : ℝ) := by
        push_cast at h ⊢; linarith
      exact_mod_cast hcast
  by_cases hle : num * b ^ j * rNum ≤ M * rDen * den
  · have hble : Nat.ble (num * b ^ j * rNum) (M * rDen * den) = true := by simp [Nat.ble_eq, hle]
    have hreal : ((num : ℝ) / (den : ℝ)) * (b : ℝ) ^ j ≤ ((M : ℝ) * (rDen : ℝ)) / (rNum : ℝ) :=
      hcond.mp hle
    simp only [hble, hreal, ↓reduceIte]
    have hfl : ⌊((M : ℝ) + ((num : ℝ) / (den : ℝ)) * (b : ℝ) ^ j) /
        ((b : ℝ) ^ L * (((num : ℝ) / (den : ℝ)) * (b : ℝ) ^ j))⌋₊ =
        (M * den + num * b ^ j) / (b ^ L * (num * b ^ j)) := by
      rw [hxj_eq]
      have heq : ((M : ℝ) + ((num * b ^ j : ℕ) : ℝ) / (den : ℝ)) /
          ((b : ℝ) ^ L * (((num * b ^ j : ℕ) : ℝ) / (den : ℝ))) =
          ((M * den + num * b ^ j : ℕ) : ℝ) / ((b ^ L * (num * b ^ j) : ℕ) : ℝ) := by
        push_cast
        field_simp [hden_pos.ne']
      rw [heq, Nat.floor_div_eq_div]
    have hce : ⌈((num : ℝ) / (den : ℝ)) * (b : ℝ) ^ j⌉₊ =
        (num * b ^ j + den - 1) / den := by
      rw [hxj_eq, nat_ceil_div_eq (num * b ^ j) den hden]
    rw [hfl, hce]
  · have hble : Nat.ble (num * b ^ j * rNum) (M * rDen * den) = false :=
      Bool.eq_false_iff.mpr (by simp [Nat.ble_eq, hle])
    have hreal : ¬ (((num : ℝ) / (den : ℝ)) * (b : ℝ) ^ j ≤ ((M : ℝ) * (rDen : ℝ)) / (rNum : ℝ)) :=
      fun h => hle (hcond.mpr h)
    simp [hble, hreal]

lemma rangeMaxPow2_spec (f : ℕ → ℕ) :
    ∀ (d lo : ℕ),
      (∀ i < 2 ^ d, f (lo + i) ≤ rangeMaxPow2 f d lo) ∧
      ∃ i < 2 ^ d, rangeMaxPow2 f d lo = f (lo + i)
  | 0, lo => ⟨fun i hi => by
      have hi0 : i = 0 := by omega
      rw [hi0, add_zero, rangeMaxPow2],
      ⟨0, by norm_num, by simp [rangeMaxPow2]⟩⟩
  | d + 1, lo => by
    simp only [rangeMaxPow2]
    obtain ⟨hub1, ⟨i1, hi1, hw1⟩⟩ := rangeMaxPow2_spec f d lo
    obtain ⟨hub2, ⟨i2, hi2, hw2⟩⟩ := rangeMaxPow2_spec f d (lo + 2 ^ d)
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    refine ⟨fun i hi => ?_, ?_⟩
    · by_cases hlt : i < 2 ^ d
      · exact le_trans (hub1 i hlt) (le_max_left _ _)
      · have hi' : i - 2 ^ d < 2 ^ d := by omega
        have heq : lo + i = (lo + 2 ^ d) + (i - 2 ^ d) := by omega
        rw [heq]
        exact le_trans (hub2 (i - 2 ^ d) hi') (le_max_right _ _)
    · rcases max_choice (rangeMaxPow2 f d lo) (rangeMaxPow2 f d (lo + 2 ^ d)) with hm | hm
      · exact ⟨i1, by omega, by rw [hm, hw1]⟩
      · refine ⟨2 ^ d + i2, by omega, ?_⟩
        rw [hm, hw2, Nat.add_assoc]

lemma inDomFracB_iff {b rNum rDen num den : ℕ} :
    inDomFracB b rNum rDen num den = true ↔
      (0 < num ∧ 0 < den ∧ rDen * den < rNum * num ∧ rNum * num ≤ b * rDen * den) := by
  unfold inDomFracB
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, and_assoc]

lemma inDomFracB_iff_real {b rNum rDen num den : ℕ}
    (hrNum : 0 < rNum) (hnum : 0 < num) (hden : 0 < den) :
    inDomFracB b rNum rDen num den = true ↔
      ((rDen : ℝ) / (rNum : ℝ) < (num : ℝ) / (den : ℝ) ∧
        (num : ℝ) / (den : ℝ) ≤ ((b : ℝ) * (rDen : ℝ)) / (rNum : ℝ)) := by
  rw [inDomFracB_iff]
  have hrNum_pos : (0 : ℝ) < (rNum : ℝ) := by exact_mod_cast hrNum
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  rw [div_lt_div_iff₀ hrNum_pos hden_pos, div_le_div_iff₀ hden_pos hrNum_pos]
  constructor
  · rintro ⟨_, _, h1, h2⟩
    have h1' : (rDen : ℝ) * (den : ℝ) < (num : ℝ) * (rNum : ℝ) := by
      have : rDen * den < num * rNum := by linarith
      exact_mod_cast this
    have h2' : (num : ℝ) * (rNum : ℝ) ≤ (b : ℝ) * (rDen : ℝ) * (den : ℝ) := by
      have : num * rNum ≤ b * rDen * den := by linarith
      exact_mod_cast this
    exact ⟨h1', h2'⟩
  · rintro ⟨h1, h2⟩
    have h1n : rDen * den < num * rNum := by exact_mod_cast h1
    have h2c : ((num * rNum : ℕ) : ℝ) ≤ ((b * rDen * den : ℕ) : ℝ) := by push_cast; linarith
    have h2n : num * rNum ≤ b * rDen * den := by exact_mod_cast h2c
    exact ⟨hnum, hden, by linarith, by linarith⟩

/-- Raw candidate fraction set before domain filtering. -/
def rawCandFinset (b L M rNum rDen : ℕ) : Finset (ℕ × ℕ) :=
  insert (b * rDen, rNum) <|
    (Finset.range (K_gen b M)).biUnion (fun j =>
      insert (M * rDen, rNum * b ^ j) <|
        ((Finset.range (kCeilLen b M rNum rDen j)).image
          (fun i => (kCeilLo b rNum rDen j + i, b ^ j))) ∪
        ((Finset.range (kFloorLen b L M rNum rDen j)).image
          (fun i => (M, ((i + 1) * b ^ L - 1) * b ^ j))))

/-- Explicit `Finset (ℕ × ℕ)` of all breakpoint fraction pairs `(num, den)` in `(1/ρ, b/ρ]`. -/
def bpFracFinset (b L M rNum rDen : ℕ) : Finset (ℕ × ℕ) :=
  (rawCandFinset b L M rNum rDen).filter (fun p => inDomFracB b rNum rDen p.1 p.2 = true)

/-- The `Finset ℚ` of rational breakpoints in `(1/ρ, b/ρ]`. -/
def bpRatSet (b L M rNum rDen : ℕ) : Finset ℚ :=
  (bpFracFinset b L M rNum rDen).image (fun p => (p.1 : ℚ) / (p.2 : ℚ))

/-- Consecutive midpoints `(a + c) / 2` of a sorted `List ℚ`. -/
def adjMidpoints : List ℚ → List ℚ
  | a :: c :: rest => ((a + c) / 2) :: adjMidpoints (c :: rest)
  | _ => []

/-- The full finite set of test points in `(1/ρ, b/ρ]` specified in `L074` Moderator Addendum:
    all rational breakpoints in `(1/ρ, b/ρ]` **plus** all midpoints between consecutive breakpoints. -/
noncomputable def testPointsRatSet (b L M rNum rDen : ℕ) : Finset ℚ :=
  let bps := bpRatSet b L M rNum rDen
  let grid := (insert ((rDen : ℚ) / (rNum : ℚ)) bps).sort (· ≤ ·)
  let mids := (adjMidpoints grid).toFinset.filter (fun q =>
    (rDen : ℚ) / (rNum : ℚ) < q ∧ q ≤ ((b : ℚ) * (rDen : ℚ)) / (rNum : ℚ))
  bps ∪ mids

lemma topPt_mem_bpFracFinset {b L M rNum rDen : ℕ}
    (hb : 2 ≤ b) (hrNum : 0 < rNum) (hrDen : 0 < rDen) :
    (b * rDen, rNum) ∈ bpFracFinset b L M rNum rDen := by
  unfold bpFracFinset rawCandFinset
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_insert_self _ _, inDomFracB_iff.mpr ?_⟩
  dsimp
  refine ⟨Nat.mul_pos (by omega) hrDen, hrNum, ?_, (by ring : rNum * (b * rDen) = b * rDen * rNum).le⟩
  calc rDen * rNum = 1 * (rDen * rNum) := (one_mul _).symm
    _ < b * (rDen * rNum) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos hrDen hrNum)
    _ = rNum * (b * rDen) := by ring

lemma bpRatSet_nonempty {b L M rNum rDen : ℕ}
    (hb : 2 ≤ b) (hrNum : 0 < rNum) (hrDen : 0 < rDen) :
    (bpRatSet b L M rNum rDen).Nonempty := by
  refine ⟨((b * rDen : ℕ) : ℚ) / (rNum : ℚ), ?_⟩
  unfold bpRatSet
  exact Finset.mem_image.mpr ⟨(b * rDen, rNum), topPt_mem_bpFracFinset hb hrNum hrDen, rfl⟩

lemma testPointsRatSet_nonempty {b L M rNum rDen : ℕ}
    (hb : 2 ≤ b) (hrNum : 0 < rNum) (hrDen : 0 < rDen) :
    (testPointsRatSet b L M rNum rDen).Nonempty := by
  rcases bpRatSet_nonempty (b := b) (L := L) (M := M) hb hrNum hrDen with ⟨q, hq⟩
  exact ⟨q, Finset.mem_union_left _ hq⟩

lemma testPointsRatSet_mem_Ioc {b L M rNum rDen : ℕ} (hrNum : 0 < rNum) {q : ℚ}
    (hq : q ∈ testPointsRatSet b L M rNum rDen) :
    (rDen : ℝ) / (rNum : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ ((b : ℝ) * (rDen : ℝ)) / (rNum : ℝ) := by
  unfold testPointsRatSet at hq
  rcases Finset.mem_union.mp hq with hbp | hmid
  · unfold bpRatSet at hbp
    rcases Finset.mem_image.mp hbp with ⟨p, hp, rfl⟩
    have hdomB := (Finset.mem_filter.mp hp).2
    have hdom := inDomFracB_iff.mp hdomB
    have hreal := (inDomFracB_iff_real hrNum hdom.1 hdom.2.1).mp hdomB
    push_cast
    exact hreal
  · have hfilt := (Finset.mem_filter.mp hmid).2
    have h1 : (((rDen : ℚ) / (rNum : ℚ) : ℚ) : ℝ) < (q : ℝ) := Rat.cast_lt.mpr hfilt.1
    have h2 : (q : ℝ) ≤ ((((b : ℚ) * (rDen : ℚ)) / (rNum : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr hfilt.2
    push_cast at h1 h2
    exact ⟨h1, h2⟩

/-- Core piecewise-constancy lemma: for EVERY `u ∈ (1/ρ, b/ρ]`, taking the least breakpoint
    `p* ∈ bpFracFinset` with `u ≤ p*.1 / p*.2` yields `killSumReal u = killSumReal (p*.1 / p*.2)`. -/
theorem exists_bp_eq_killSumReal {b L M rNum rDen : ℕ}
    (hb : 2 ≤ b) (hL : 1 ≤ L) (hM : 1 ≤ M) (hrNum : 0 < rNum) (hrDen : 0 < rDen)
    {u : ℝ} (hu_lo : (rDen : ℝ) / (rNum : ℝ) < u)
    (hu_hi : u ≤ ((b : ℝ) * (rDen : ℝ)) / (rNum : ℝ)) :
    ∃ p ∈ bpFracFinset b L M rNum rDen,
      killSumReal b L M rNum rDen u =
        killSumReal b L M rNum rDen ((p.1 : ℝ) / (p.2 : ℝ)) := by
  have hrNum_pos : (0 : ℝ) < (rNum : ℝ) := by exact_mod_cast hrNum
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  set S := (bpFracFinset b L M rNum rDen).filter (fun p => u ≤ (p.1 : ℝ) / (p.2 : ℝ))
  have hS_ne : S.Nonempty :=
    ⟨(b * rDen, rNum), Finset.mem_filter.mpr ⟨topPt_mem_bpFracFinset hb hrNum hrDen,
      by push_cast; exact hu_hi⟩⟩
  obtain ⟨pStar, hpStar_mem, hpStar_min⟩ :=
    Finset.exists_min_image S (fun p => (p.1 : ℚ) / (p.2 : ℚ)) hS_ne
  have hpStar_bp : pStar ∈ bpFracFinset b L M rNum rDen := (Finset.mem_filter.mp hpStar_mem).1
  have hpStar_ge : u ≤ (pStar.1 : ℝ) / (pStar.2 : ℝ) := (Finset.mem_filter.mp hpStar_mem).2
  have hpStar_domB := (Finset.mem_filter.mp hpStar_bp).2
  have hpStar_dom := inDomFracB_iff.mp hpStar_domB
  set qStar : ℝ := (pStar.1 : ℝ) / (pStar.2 : ℝ)
  have hqStar_hi : qStar ≤ ((b : ℝ) * (rDen : ℝ)) / (rNum : ℝ) :=
    ((inDomFracB_iff_real hrNum hpStar_dom.1 hpStar_dom.2.1).mp hpStar_domB).2
  have no_cand_between : ∀ (num den : ℕ), 0 < num → 0 < den →
      (num, den) ∈ rawCandFinset b L M rNum rDen →
      u ≤ (num : ℝ) / (den : ℝ) → (num : ℝ) / (den : ℝ) < qStar → False := by
    intro num den hnum hden hraw hge hlt
    have hdomB : inDomFracB b rNum rDen num den = true :=
      (inDomFracB_iff_real hrNum hnum hden).mpr
        ⟨lt_of_lt_of_le hu_lo hge, le_trans hlt.le hqStar_hi⟩
    have hbp : (num, den) ∈ bpFracFinset b L M rNum rDen := Finset.mem_filter.mpr ⟨hraw, hdomB⟩
    have hS : (num, den) ∈ S := Finset.mem_filter.mpr ⟨hbp, hge⟩
    have hmin_q := hpStar_min (num, den) hS
    have hmin_r : ((((pStar.1 : ℚ) / (pStar.2 : ℚ)) : ℚ) : ℝ) ≤
        ((((num : ℚ) / (den : ℚ)) : ℚ) : ℝ) := Rat.cast_le.mpr hmin_q
    push_cast at hmin_r
    dsimp [qStar] at hlt
    linarith
  refine ⟨pStar, hpStar_bp, ?_⟩
  unfold killSumReal
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_lt : j < K_gen b M := Finset.mem_range.mp hj
  have hbj_pos_nat : 0 < b ^ j := Nat.pow_pos (by omega)
  have hbj_pos : (0 : ℝ) < (b : ℝ) ^ j := pow_pos hb_pos j
  set xu := u * (b : ℝ) ^ j
  set xq := qStar * (b : ℝ) ^ j
  have hxu_gt : ((b ^ j * rDen : ℕ) : ℝ) / (rNum : ℝ) < xu := by
    have h1 := mul_lt_mul_of_pos_right hu_lo hbj_pos
    dsimp [xu]
    push_cast
    linarith [ (by ring : ((rDen : ℝ) / (rNum : ℝ)) * (b : ℝ) ^ j =
      ((b : ℝ) ^ j * (rDen : ℝ)) / (rNum : ℝ)) ]
  have hxu_hi_b : xu ≤ ((b ^ (j + 1) * rDen : ℕ) : ℝ) / (rNum : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hu_hi hbj_pos.le
    dsimp [xu]
    push_cast [pow_succ]
    linarith [ (by ring : (((b : ℝ) * (rDen : ℝ)) / (rNum : ℝ)) * (b : ℝ) ^ j =
      ((b : ℝ) ^ j * (b : ℝ) * (rDen : ℝ)) / (rNum : ℝ)) ]
  have hxu_pos : 0 < xu := lt_of_le_of_lt (by positivity) hxu_gt
  have hxu_le_xq : xu ≤ xq := mul_le_mul_of_nonneg_right hpStar_ge hbj_pos.le
  by_cases hxu_cut : xu ≤ ((M : ℝ) * (rDen : ℝ)) / (rNum : ℝ)
  · have hxq_cut : xq ≤ ((M : ℝ) * (rDen : ℝ)) / (rNum : ℝ) := by
      by_contra hgt
      push Not at hgt
      have hu_le_c : u ≤ ((M * rDen : ℕ) : ℝ) / ((rNum * b ^ j : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast (Nat.mul_pos hrNum hbj_pos_nat))]
        have h1 := (le_div_iff₀ hrNum_pos).mp hxu_cut
        dsimp [xu] at h1
        push_cast
        linarith
      have hc_lt_q : ((M * rDen : ℕ) : ℝ) / ((rNum * b ^ j : ℕ) : ℝ) < qStar := by
        rw [div_lt_iff₀ (by exact_mod_cast (Nat.mul_pos hrNum hbj_pos_nat))]
        have h1 := (div_lt_iff₀ hrNum_pos).mp hgt
        dsimp [xq] at h1
        push_cast
        linarith
      apply no_cand_between (M * rDen) (rNum * b ^ j) (Nat.mul_pos hM hrDen)
        (Nat.mul_pos hrNum hbj_pos_nat) _ hu_le_c hc_lt_q
      unfold rawCandFinset
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_insert_self _ _⟩)
    simp only [hxu_cut, hxq_cut, ↓reduceIte]
    have hceil_eq : ⌈xu⌉₊ = ⌈xq⌉₊ := by
      apply le_antisymm (Nat.ceil_mono hxu_le_xq)
      by_contra hlt
      push Not at hlt
      set k := ⌈xu⌉₊
      have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr hxu_pos
      have hxu_le_k : xu ≤ (k : ℝ) := Nat.ceil_le.mp le_rfl
      have hk_lt_xq : (k : ℝ) < xq := by
        by_contra hge; push Not at hge
        have : ⌈xq⌉₊ ≤ k := Nat.ceil_le.mpr hge
        omega
      have hk_lo : kCeilLo b rNum rDen j ≤ k := by
        unfold kCeilLo
        have hlt_k : ((b ^ j * rDen : ℕ) : ℝ) / (rNum : ℝ) < (k : ℝ) := lt_of_lt_of_le hxu_gt hxu_le_k
        have hmul_k : ((b ^ j * rDen : ℕ) : ℝ) < (k : ℝ) * (rNum : ℝ) := (div_lt_iff₀ hrNum_pos).mp hlt_k
        have hnat_k : b ^ j * rDen < k * rNum := by exact_mod_cast hmul_k
        have hdiv : (b ^ j * rDen) / rNum < k :=
          Nat.div_lt_of_lt_mul (by linarith)
        omega
      have hk_hi1 : k ≤ (b ^ (j + 1) * rDen + rNum - 1) / rNum := by
        rw [← nat_ceil_div_eq (b ^ (j + 1) * rDen) rNum hrNum]
        exact Nat.ceil_mono hxu_hi_b
      have hk_hi2 : k ≤ (M * rDen + rNum - 1) / rNum := by
        rw [← nat_ceil_div_eq (M * rDen) rNum hrNum]
        exact Nat.ceil_mono (by push_cast; exact hxu_cut)
      have hk_len : k - kCeilLo b rNum rDen j < kCeilLen b M rNum rDen j := by
        unfold kCeilLen
        have : k ≤ min ((b ^ (j + 1) * rDen + rNum - 1) / rNum) ((M * rDen + rNum - 1) / rNum) :=
          le_min hk_hi1 hk_hi2
        omega
      have hu_le_k : u ≤ (k : ℝ) / ((b ^ j : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast hbj_pos_nat)]; push_cast; exact hxu_le_k
      have hk_lt_q : (k : ℝ) / ((b ^ j : ℕ) : ℝ) < qStar := by
        rw [div_lt_iff₀ (by exact_mod_cast hbj_pos_nat)]; push_cast; exact hk_lt_xq
      apply no_cand_between k (b ^ j) hk_pos hbj_pos_nat _ hu_le_k hk_lt_q
      unfold rawCandFinset
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hj,
        Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)⟩)
      exact Finset.mem_image.mpr ⟨k - kCeilLo b rNum rDen j, Finset.mem_range.mpr hk_len,
        Prod.ext (by omega) rfl⟩
    have hfloor_eq : ⌊((M : ℝ) + xu) / ((b : ℝ) ^ L * xu)⌋₊ =
        ⌊((M : ℝ) + xq) / ((b : ℝ) ^ L * xq)⌋₊ := by
      have hbL_pos : (0 : ℝ) < (b : ℝ) ^ L := pow_pos hb_pos L
      have hxq_pos : 0 < xq := lt_of_lt_of_le hxu_pos hxu_le_xq
      have hy_anti : ((M : ℝ) + xq) / ((b : ℝ) ^ L * xq) ≤ ((M : ℝ) + xu) / ((b : ℝ) ^ L * xu) := by
        have heq1 : ((M : ℝ) + xq) / ((b : ℝ) ^ L * xq) =
            (M : ℝ) / ((b : ℝ) ^ L * xq) + 1 / (b : ℝ) ^ L := by
          field_simp [hbL_pos.ne', hxq_pos.ne']
        have heq2 : ((M : ℝ) + xu) / ((b : ℝ) ^ L * xu) =
            (M : ℝ) / ((b : ℝ) ^ L * xu) + 1 / (b : ℝ) ^ L := by
          field_simp [hbL_pos.ne', hxu_pos.ne']
        rw [heq1, heq2]
        have hdiv : (M : ℝ) / ((b : ℝ) ^ L * xq) ≤ (M : ℝ) / ((b : ℝ) ^ L * xu) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg M) (mul_pos hbL_pos hxu_pos)
            (mul_le_mul_of_nonneg_left hxu_le_xq hbL_pos.le)
        linarith
      apply le_antisymm
      · by_contra hlt
        push Not at hlt
        set k := ⌊((M : ℝ) + xu) / ((b : ℝ) ^ L * xu)⌋₊
        have hk_pos : 1 ≤ k := by omega
        have hk_le_yu : (k : ℝ) ≤ ((M : ℝ) + xu) / ((b : ℝ) ^ L * xu) :=
          Nat.floor_le (by positivity)
        have hyq_lt_k : ((M : ℝ) + xq) / ((b : ℝ) ^ L * xq) < (k : ℝ) :=
          Nat.lt_of_floor_lt hlt
        have hbL_ge2 : 2 ≤ b ^ L := le_trans hb (Nat.le_self_pow (by omega) b)
        have hden_k_pos : 0 < k * b ^ L - 1 := by
          have : 2 ≤ k * b ^ L := le_trans hbL_ge2 (Nat.le_mul_of_pos_left _ hk_pos)
          omega
        have hcast_k : ((k * b ^ L - 1 : ℕ) : ℝ) = (k : ℝ) * (b : ℝ) ^ L - 1 := by
          have h1 : 1 ≤ k * b ^ L := by omega
          rw [Nat.cast_sub h1]; push_cast; rfl
        have hmul_u : ((k * b ^ L - 1 : ℕ) : ℝ) * xu ≤ (M : ℝ) := by
          have h1 := (le_div_iff₀ (mul_pos hbL_pos hxu_pos)).mp hk_le_yu
          rw [hcast_k]; linarith
        have hmul_q : (M : ℝ) < ((k * b ^ L - 1 : ℕ) : ℝ) * xq := by
          have h1 := (div_lt_iff₀ (mul_pos hbL_pos hxq_pos)).mp hyq_lt_k
          rw [hcast_k]; linarith
        have hk_max : k - 1 < kFloorLen b L M rNum rDen j := by
          unfold kFloorLen
          have hlt_r : ((k * b ^ L - 1 : ℕ) : ℝ) * (((b ^ j * rDen : ℕ) : ℝ) / (rNum : ℝ)) < (M : ℝ) :=
            lt_of_lt_of_le (mul_lt_mul_of_pos_left hxu_gt (by exact_mod_cast hden_k_pos)) hmul_u
          have hlt_r2 : ((k * b ^ L - 1 : ℕ) : ℝ) * ((b ^ j * rDen : ℕ) : ℝ) < (M : ℝ) * (rNum : ℝ) := by
            have hdiv1 : (((k * b ^ L - 1 : ℕ) : ℝ) * ((b ^ j * rDen : ℕ) : ℝ)) / (rNum : ℝ) < (M : ℝ) := by
              rwa [← mul_div_assoc] at hlt_r
            exact (div_lt_iff₀ hrNum_pos).mp hdiv1
          have hlt_nat : (k * b ^ L - 1) * (b ^ j * rDen) < M * rNum := by exact_mod_cast hlt_r2
          have hk_mul : (k - 1) * (rDen * b ^ L * b ^ j) ≤ M * rNum := by
            have hsub : (k - 1) * b ^ L ≤ k * b ^ L - 1 := by
              have : k * b ^ L = (k - 1) * b ^ L + b ^ L := by
                have hk1 : k = (k - 1) + 1 := by omega
                calc k * b ^ L = ((k - 1) + 1) * b ^ L := by rw [← hk1]
                  _ = (k - 1) * b ^ L + b ^ L := by ring
              omega
            have hcomm : (k - 1) * (rDen * b ^ L * b ^ j) = ((k - 1) * b ^ L) * (b ^ j * rDen) := by ring
            rw [hcomm]
            exact le_trans (Nat.mul_le_mul_right _ hsub) (by omega)
          have hdiv : k - 1 ≤ (M * rNum) / (rDen * b ^ L * b ^ j) :=
            (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos hrDen (by omega)) hbj_pos_nat)).mpr hk_mul
          omega
        have hden_full_pos : 0 < (k * b ^ L - 1) * b ^ j := Nat.mul_pos hden_k_pos hbj_pos_nat
        have hu_le_f : u ≤ (M : ℝ) / (((k * b ^ L - 1) * b ^ j : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by exact_mod_cast hden_full_pos)]
          push_cast at hmul_u ⊢
          dsimp [xu] at hmul_u
          linarith [ (by ring : u * (((k * b ^ L - 1 : ℕ) : ℝ) * (b : ℝ) ^ j) =
            ((k * b ^ L - 1 : ℕ) : ℝ) * (u * (b : ℝ) ^ j)) ]
        have hf_lt_q : (M : ℝ) / (((k * b ^ L - 1) * b ^ j : ℕ) : ℝ) < qStar := by
          rw [div_lt_iff₀ (by exact_mod_cast hden_full_pos)]
          push_cast at hmul_q ⊢
          dsimp [xq] at hmul_q
          linarith [ (by ring : qStar * (((k * b ^ L - 1 : ℕ) : ℝ) * (b : ℝ) ^ j) =
            ((k * b ^ L - 1 : ℕ) : ℝ) * (qStar * (b : ℝ) ^ j)) ]
        apply no_cand_between M ((k * b ^ L - 1) * b ^ j) hM hden_full_pos _ hu_le_f hf_lt_q
        unfold rawCandFinset
        refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hj,
          Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)⟩)
        exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr hk_max,
          Prod.ext rfl (by dsimp; rw [Nat.sub_add_cancel hk_pos])⟩
      · exact Nat.floor_mono hy_anti
    rw [hceil_eq, hfloor_eq]
  · have hnot_q : ¬ (xq ≤ ((M : ℝ) * (rDen : ℝ)) / (rNum : ℝ)) :=
      fun h => hxu_cut (le_trans hxu_le_xq h)
    simp only [hxu_cut, hnot_q, ↓reduceIte]

lemma foldl_max_spec {α : Type*} (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ), init ≤ l.foldl (fun acc x => max acc (f x)) init ∧
    (∀ x ∈ l, f x ≤ l.foldl (fun acc x => max acc (f x)) init) ∧
    (l.foldl (fun acc x => max acc (f x)) init = init ∨
      ∃ x ∈ l, l.foldl (fun acc x => max acc (f x)) init = f x)
  | [], init => ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h), Or.inl rfl⟩
  | x :: xs, init => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := foldl_max_spec f xs (max init (f x))
    refine ⟨le_trans (le_max_left _ _) h1, fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact le_trans (le_max_right _ _) h1
      · exact h2 y hy'
    · rcases h3 with heq | ⟨z, hz, heq⟩
      · rcases max_choice init (f x) with hmax | hmax
        · left; rw [heq, hmax]
        · right; exact ⟨x, List.mem_cons_self, by rw [heq, hmax]⟩
      · right; exact ⟨z, List.mem_cons_of_mem x hz, heq⟩

/-- `bpMaxFast` equals the maximum of `killSumFrac` over `bpFracFinset`. -/
lemma bpMaxFast_bounds {b L M rNum rDen : ℕ}
    (_hb : 2 ≤ b) (_hrNum : 0 < rNum) (_hrDen : 0 < rDen) :
    (∀ p ∈ bpFracFinset b L M rNum rDen,
      killSumFrac b L M rNum rDen p.1 p.2 ≤ bpMaxFast b L M rNum rDen) ∧
    (bpMaxFast b L M rNum rDen = 0 ∨
      ∃ p ∈ bpFracFinset b L M rNum rDen,
        bpMaxFast b L M rNum rDen = killSumFrac b L M rNum rDen p.1 p.2) := by
  unfold bpMaxFast
  obtain ⟨hinit_le, hstep_ub, hfold_wit⟩ :=
    foldl_max_spec (genMaxFast b L M rNum rDen) (List.range (K_gen b M))
      (evalCandFrac b L M rNum rDen (b * rDen) rNum)
  constructor
  · intro p hp
    unfold bpFracFinset rawCandFinset at hp
    obtain ⟨hp_raw, hp_dom⟩ := Finset.mem_filter.mp hp
    have heval : killSumFrac b L M rNum rDen p.1 p.2 = evalCandFrac b L M rNum rDen p.1 p.2 := by
      unfold evalCandFrac; simp [hp_dom]
    rw [heval]
    rcases Finset.mem_insert.mp hp_raw with rfl | hbi
    · exact hinit_le
    · rcases Finset.mem_biUnion.mp hbi with ⟨j, hj, hj_mem⟩
      have hj_list : j ∈ List.range (K_gen b M) := List.mem_range.mpr (Finset.mem_range.mp hj)
      refine le_trans ?_ (hstep_ub j hj_list)
      dsimp only [genMaxFast]
      rcases Finset.mem_insert.mp hj_mem with rfl | hunion
      · exact le_max_left _ _
      · refine le_trans ?_ (le_max_right _ _)
        rcases Finset.mem_union.mp hunion with hint | hfl
        · rcases Finset.mem_image.mp hint with ⟨i, hi, rfl⟩
          have hi_lt : i < kCeilLen b M rNum rDen j := Finset.mem_range.mp hi
          have hd_gt : kCeilLen b M rNum rDen j < 2 ^ (K_gen 2 (kCeilLen b M rNum rDen j)) :=
            (K_gen_spec _ (by norm_num)).1
          have hub := (rangeMaxPow2_spec (fun i =>
            if Nat.blt i (kCeilLen b M rNum rDen j) = true then
              evalCandFrac b L M rNum rDen (kCeilLo b rNum rDen j + i) (b ^ j) else 0)
            (K_gen 2 (kCeilLen b M rNum rDen j)) 0).1 i (lt_trans hi_lt hd_gt)
          have hblt : Nat.blt i (kCeilLen b M rNum rDen j) = true := by simp [Nat.blt_eq, hi_lt]
          simp only [zero_add, hblt, ↓reduceIte] at hub
          exact le_trans hub (le_max_left _ _)
        · rcases Finset.mem_image.mp hfl with ⟨i, hi, rfl⟩
          have hi_lt : i < kFloorLen b L M rNum rDen j := Finset.mem_range.mp hi
          have hd_gt : kFloorLen b L M rNum rDen j < 2 ^ (K_gen 2 (kFloorLen b L M rNum rDen j)) :=
            (K_gen_spec _ (by norm_num)).1
          have hub := (rangeMaxPow2_spec (fun i =>
            if Nat.blt i (kFloorLen b L M rNum rDen j) = true then
              evalCandFrac b L M rNum rDen M (((i + 1) * b ^ L - 1) * b ^ j) else 0)
            (K_gen 2 (kFloorLen b L M rNum rDen j)) 0).1 i (lt_trans hi_lt hd_gt)
          have hblt : Nat.blt i (kFloorLen b L M rNum rDen j) = true := by simp [Nat.blt_eq, hi_lt]
          simp only [zero_add, hblt, ↓reduceIte] at hub
          exact le_trans hub (le_max_right _ _)
  · set F := (List.range (K_gen b M)).foldl
      (fun acc x => max acc (genMaxFast b L M rNum rDen x))
      (evalCandFrac b L M rNum rDen (b * rDen) rNum)
    have cand_wit : ∀ (num den : ℕ),
        (num, den) ∈ rawCandFinset b L M rNum rDen →
        F = evalCandFrac b L M rNum rDen num den →
        F = 0 ∨ ∃ p ∈ bpFracFinset b L M rNum rDen, F = killSumFrac b L M rNum rDen p.1 p.2 := by
      intro num den hraw heq
      unfold evalCandFrac at heq
      cases hdom : inDomFracB b rNum rDen num den
      · left; simpa [hdom] using heq
      · right
        exact ⟨(num, den), Finset.mem_filter.mpr ⟨hraw, hdom⟩, by simpa [hdom] using heq⟩
    rcases hfold_wit with heq_init | ⟨j, hj_list, heq_j⟩
    · apply cand_wit (b * rDen) rNum (Finset.mem_insert_self _ _) heq_init
    · have hj : j ∈ Finset.range (K_gen b M) := Finset.mem_range.mpr (List.mem_range.mp hj_list)
      dsimp only [genMaxFast] at heq_j
      rcases max_choice
          (evalCandFrac b L M rNum rDen (M * rDen) (rNum * b ^ j))
          (max (rangeMaxPow2 (fun i =>
              if Nat.blt i (kCeilLen b M rNum rDen j) = true then
                evalCandFrac b L M rNum rDen (kCeilLo b rNum rDen j + i) (b ^ j) else 0)
              (K_gen 2 (kCeilLen b M rNum rDen j)) 0)
            (rangeMaxPow2 (fun i =>
              if Nat.blt i (kFloorLen b L M rNum rDen j) = true then
                evalCandFrac b L M rNum rDen M (((i + 1) * b ^ L - 1) * b ^ j) else 0)
              (K_gen 2 (kFloorLen b L M rNum rDen j)) 0)) with hcut | hrest
      · apply cand_wit (M * rDen) (rNum * b ^ j)
        · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_insert_self _ _⟩)
        · omega
      · rw [hrest] at heq_j
        rcases max_choice
            (rangeMaxPow2 (fun i =>
              if Nat.blt i (kCeilLen b M rNum rDen j) = true then
                evalCandFrac b L M rNum rDen (kCeilLo b rNum rDen j + i) (b ^ j) else 0)
              (K_gen 2 (kCeilLen b M rNum rDen j)) 0)
            (rangeMaxPow2 (fun i =>
              if Nat.blt i (kFloorLen b L M rNum rDen j) = true then
                evalCandFrac b L M rNum rDen M (((i + 1) * b ^ L - 1) * b ^ j) else 0)
              (K_gen 2 (kFloorLen b L M rNum rDen j)) 0) with hint | hfl
        · obtain ⟨i, _, hi_eq⟩ := (rangeMaxPow2_spec (fun i =>
            if Nat.blt i (kCeilLen b M rNum rDen j) = true then
              evalCandFrac b L M rNum rDen (kCeilLo b rNum rDen j + i) (b ^ j) else 0)
            (K_gen 2 (kCeilLen b M rNum rDen j)) 0).2
          simp only [zero_add] at hi_eq
          cases hblt : Nat.blt i (kCeilLen b M rNum rDen j)
          · left; simp only [hblt, Bool.false_eq_true, ↓reduceIte] at hi_eq; omega
          · apply cand_wit (kCeilLo b rNum rDen j + i) (b ^ j)
            · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hj,
                Finset.mem_insert_of_mem (Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by simpa [Nat.blt_eq] using hblt), rfl⟩))⟩)
            · simp only [hblt, ↓reduceIte] at hi_eq; omega
        · obtain ⟨i, _, hi_eq⟩ := (rangeMaxPow2_spec (fun i =>
            if Nat.blt i (kFloorLen b L M rNum rDen j) = true then
              evalCandFrac b L M rNum rDen M (((i + 1) * b ^ L - 1) * b ^ j) else 0)
            (K_gen 2 (kFloorLen b L M rNum rDen j)) 0).2
          simp only [zero_add] at hi_eq
          cases hblt : Nat.blt i (kFloorLen b L M rNum rDen j)
          · left; simp only [hblt, Bool.false_eq_true, ↓reduceIte] at hi_eq; omega
          · apply cand_wit M (((i + 1) * b ^ L - 1) * b ^ j)
            · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨j, hj,
                Finset.mem_insert_of_mem (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by simpa [Nat.blt_eq] using hblt), rfl⟩))⟩)
            · simp only [hblt, ↓reduceIte] at hi_eq; omega

/-- **Piece 3 (v2) Main Breakpoint + Midpoint Supremum Theorem (`kKillExact_eq_max_testPoints`):**
    For `b ≥ 2`, `L ≥ 1`, `M ≥ 1`, `rNum, rDen > 0`:
    1. `killSumReal` on `Set.Ioc (rDen / rNum) (b * rDen / rNum)` is bounded above and attains its
       supremum on `testPointsRatSet` (breakpoints + midpoints between consecutive breakpoints);
    2. That maximum on `testPointsRatSet` equals the fast `ℕ`-evaluator `bpMaxFast`. -/
theorem kKillExact_eq_max_testPoints {b L M rNum rDen : ℕ}
    (hb : 2 ≤ b) (hL : 1 ≤ L) (hM : 1 ≤ M) (hrNum : 0 < rNum) (hrDen : 0 < rDen) :
    let dom := Set.Ioc ((rDen : ℝ) / (rNum : ℝ)) (((b : ℝ) * (rDen : ℝ)) / (rNum : ℝ))
    let tp := testPointsRatSet b L M rNum rDen
    let tpMax := tp.sup' (testPointsRatSet_nonempty hb hrNum hrDen)
      (fun q => killSumReal b L M rNum rDen (q : ℝ))
    BddAbove (killSumReal b L M rNum rDen '' dom) ∧
    sSup (killSumReal b L M rNum rDen '' dom) = tpMax ∧
    tpMax = bpMaxFast b L M rNum rDen := by
  intro dom tp tpMax
  obtain ⟨hbp_ub, hbp_wit⟩ := bpMaxFast_bounds (b := b) (L := L) (M := M) hb hrNum hrDen
  have hdom_le_tp : ∀ u ∈ dom, killSumReal b L M rNum rDen u ≤ tpMax := by
    intro u hu
    obtain ⟨p, hp, heq⟩ := exists_bp_eq_killSumReal hb hL hM hrNum hrDen hu.1 hu.2
    have hq_bp : ((p.1 : ℚ) / (p.2 : ℚ)) ∈ bpRatSet b L M rNum rDen :=
      Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hq_tp : ((p.1 : ℚ) / (p.2 : ℚ)) ∈ tp := Finset.mem_union_left _ hq_bp
    have hle := Finset.le_sup' (f := fun q : ℚ => killSumReal b L M rNum rDen (q : ℝ)) hq_tp
    have hcast : ((((p.1 : ℚ) / (p.2 : ℚ) : ℚ) : ℝ)) = (p.1 : ℝ) / (p.2 : ℝ) := by push_cast; rfl
    rw [hcast] at hle
    omega
  have htp_le_bp : tpMax ≤ bpMaxFast b L M rNum rDen := by
    refine Finset.sup'_le _ _ fun q hq => ?_
    have hq_dom := testPointsRatSet_mem_Ioc hrNum hq
    obtain ⟨p, hp, heq⟩ := exists_bp_eq_killSumReal hb hL hM hrNum hrDen hq_dom.1 hq_dom.2
    have hp_dom := inDomFracB_iff.mp (Finset.mem_filter.mp hp).2
    have hfrac := killSumFrac_eq_killSumReal (b := b) (L := L) (M := M) (rDen := rDen)
      hb hrNum hp_dom.1 hp_dom.2.1
    have hub := hbp_ub p hp
    omega
  have hbp_le_tp : bpMaxFast b L M rNum rDen ≤ tpMax := by
    rcases hbp_wit with hzero | ⟨p, hp, heq⟩
    · omega
    · have hp_dom := inDomFracB_iff.mp (Finset.mem_filter.mp hp).2
      have hfrac := killSumFrac_eq_killSumReal (b := b) (L := L) (M := M) (rDen := rDen)
        hb hrNum hp_dom.1 hp_dom.2.1
      have hq_bp : ((p.1 : ℚ) / (p.2 : ℚ)) ∈ bpRatSet b L M rNum rDen :=
        Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hq_tp : ((p.1 : ℚ) / (p.2 : ℚ)) ∈ tp := Finset.mem_union_left _ hq_bp
      have hle := Finset.le_sup' (f := fun q : ℚ => killSumReal b L M rNum rDen (q : ℝ)) hq_tp
      have hcast : ((((p.1 : ℚ) / (p.2 : ℚ) : ℚ) : ℝ)) = (p.1 : ℝ) / (p.2 : ℝ) := by push_cast; rfl
      rw [hcast] at hle
      omega
  have htp_eq_bp : tpMax = bpMaxFast b L M rNum rDen := le_antisymm htp_le_bp hbp_le_tp
  have hbdd : BddAbove (killSumReal b L M rNum rDen '' dom) := by
    refine ⟨tpMax, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hdom_le_tp u hu
  have hsup_eq : sSup (killSumReal b L M rNum rDen '' dom) = tpMax := by
    apply le_antisymm
    · have hne_img : (killSumReal b L M rNum rDen '' dom).Nonempty := by
        rcases testPointsRatSet_nonempty (b := b) (L := L) (M := M) hb hrNum hrDen with ⟨q, hq⟩
        exact ⟨_, ⟨(q : ℝ), testPointsRatSet_mem_Ioc hrNum hq, rfl⟩⟩
      exact csSup_le hne_img (by rintro _ ⟨u, hu, rfl⟩; exact hdom_le_tp u hu)
    · refine Finset.sup'_le _ _ fun q hq => ?_
      exact le_csSup hbdd ⟨(q : ℝ), testPointsRatSet_mem_Ioc hrNum hq, rfl⟩
  exact ⟨hbdd, hsup_eq, htp_eq_bp⟩

end ExactReduction

/-! ## 4. Piece 3: Exact Evaluation of All 8 Rows of `wall2_sft_tree_v2.md` & All 5 Rows of v1 -/

/-- Surviving sub-interval count `S = M - (K₁ + K₂ + 2)` (with `ℤ` cast to avoid `ℕ` truncation). -/
def survivingS_v2 (b1 L1 b2 L2 M r1Num r1Den r2Num r2Den : ℕ) : ℤ :=
  (M : ℤ) - ((bpMaxFast b1 L1 M r1Num r1Den : ℤ) + (bpMaxFast b2 L2 M r2Num r2Den : ℤ) + 2)

private lemma k_21_1_4096_7_2 : bpMaxFast 21 1 4096 7 2 = 1886 := by decide
private lemma k_20_1_4096_7_2 : bpMaxFast 20 1 4096 7 2 = 1918 := by decide
private lemma k_26_1_512_7_2  : bpMaxFast 26 1 512 7 2 = 176 := by decide
private lemma k_25_1_512_7_2  : bpMaxFast 25 1 512 7 2 = 176 := by decide
private lemma k_51_1_2048_5_1 : bpMaxFast 51 1 2048 5 1 = 471 := by decide
private lemma k_50_1_2048_5_1 : bpMaxFast 50 1 2048 5 1 = 471 := by decide
private lemma k_10_2_4096_7_1 : bpMaxFast 10 2 4096 7 1 = 854 := by decide
private lemma k_19_1_4096_3_1 : bpMaxFast 19 1 4096 3 1 = 1949 := by decide
private lemma k_29_1_4096_4_1 : bpMaxFast 29 1 4096 4 1 = 1561 := by decide
private lemma k_7_2_2048_5_1  : bpMaxFast 7 2 2048 5 1 = 639 := by decide
private lemma k_5_2_2048_7_2  : bpMaxFast 5 2 2048 7 2 = 1148 := by decide
private lemma k_10_2_2048_7_1 : bpMaxFast 10 2 2048 7 1 = 510 := by decide
private lemma k_10_2_512_7_1  : bpMaxFast 10 2 512 7 1 = 100 := by decide
private lemma k_3_3_512_4_1   : bpMaxFast 3 3 512 4 1 = 352 := by decide

/-- **All 8 rows of `wall2_sft_tree_v2.md` §2 evaluated by kernel `decide` (zero `native_decide`):**
    - Rows 1, 2, 3, 4, 5, 7, 8 match `290, 158, 1104, 1291, 1679, 897, 58` exactly (`S ≥ 2`).
    - **Row 6 (`(7, L=2) ∩ (5, L=2)`, `M = 2048, ρ₁ = 5, ρ₂ = 7/2`) equals `259` (`639 + 1148 + 2 = 1789`,
      `2048 - 1789 = 259 ≥ 2`), NOT `260`!** -/
theorem v2_table_eight_rows_S :
    bpMaxFast 21 1 4096 7 2 = 1886 ∧ bpMaxFast 20 1 4096 7 2 = 1918 ∧
    survivingS_v2 21 1 20 1 4096 7 2 7 2 = 290 ∧
    bpMaxFast 26 1 512 7 2 = 176 ∧ bpMaxFast 25 1 512 7 2 = 176 ∧
    survivingS_v2 26 1 25 1 512 7 2 7 2 = 158 ∧
    bpMaxFast 51 1 2048 5 1 = 471 ∧ bpMaxFast 50 1 2048 5 1 = 471 ∧
    survivingS_v2 51 1 50 1 2048 5 1 5 1 = 1104 ∧
    bpMaxFast 10 2 4096 7 1 = 854 ∧ bpMaxFast 19 1 4096 3 1 = 1949 ∧
    survivingS_v2 10 2 19 1 4096 7 1 3 1 = 1291 ∧
    bpMaxFast 29 1 4096 4 1 = 1561 ∧
    survivingS_v2 10 2 29 1 4096 7 1 4 1 = 1679 ∧
    bpMaxFast 7 2 2048 5 1 = 639 ∧ bpMaxFast 5 2 2048 7 2 = 1148 ∧
    survivingS_v2 7 2 5 2 2048 5 1 7 2 = 259 ∧
    bpMaxFast 10 2 2048 7 1 = 510 ∧
    survivingS_v2 10 2 7 2 2048 7 1 5 1 = 897 ∧
    bpMaxFast 10 2 512 7 1 = 100 ∧ bpMaxFast 3 3 512 4 1 = 352 ∧
    survivingS_v2 10 2 3 3 512 7 1 4 1 = 58 := by
  unfold survivingS_v2
  simp only [k_21_1_4096_7_2, k_20_1_4096_7_2, k_26_1_512_7_2, k_25_1_512_7_2,
    k_51_1_2048_5_1, k_50_1_2048_5_1, k_10_2_4096_7_1, k_19_1_4096_3_1,
    k_29_1_4096_4_1, k_7_2_2048_5_1, k_5_2_2048_7_2, k_10_2_2048_7_1,
    k_10_2_512_7_1, k_3_3_512_4_1]
  norm_num

/-- Explicit rational phase witness `u = 2048 / 7149 ∈ (2/7, 10/7]` proving directly in `ℝ` that
    `killSumReal 5 2 2048 7 2 (2048 / 7149) = 1148`, confirming Row 6 has `S = 259` rather than `260`. -/
theorem v2_row6_witness_1148 :
    ((2 : ℝ) / 7 < (2048 : ℝ) / 7149 ∧ (2048 : ℝ) / 7149 ≤ (10 : ℝ) / 7) ∧
    killSumReal 5 2 2048 7 2 ((2048 : ℝ) / 7149) = 1148 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  have h := killSumFrac_eq_killSumReal (b := 5) (L := 2) (M := 2048) (rNum := 7) (rDen := 2)
    (num := 2048) (den := 7149) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  rw [← h]
  decide

/-- **All 5 rows of `wall2_sft_tree_length2.md` §3 (`134, 956, 1315, 258, 2825`), `S ≥ 2`,
    `4 ρ ≤ min(b₁^{L₁+1}, b₂^{L₂})`, and `b₁^{-L₁} + b₂^{1-L₂} ≤ 1/4`:** -/
theorem v1_table_five_rows :
    (2048 : ℤ) - ⌊K_kill_v1 10 2 2048 6 + K_kill_v1 7 2 2048 6 + 2⌋ = 134 ∧
    (4 * 6 : ℕ) ≤ min (10 ^ 3) (7 ^ 2) ∧ (1 : ℚ) / 10 ^ 2 + 1 / 7 ^ 1 ≤ 1 / 4 ∧
    (4096 : ℤ) - ⌊K_kill_v1 10 2 4096 7 + K_kill_v1 9 2 4096 7 + 2⌋ = 956 ∧
    (4 * 7 : ℕ) ≤ min (10 ^ 3) (9 ^ 2) ∧ (1 : ℚ) / 10 ^ 2 + 1 / 9 ^ 1 ≤ 1 / 4 ∧
    (4096 : ℤ) - ⌊K_kill_v1 10 2 4096 7 + K_kill_v1 11 2 4096 7 + 2⌋ = 1315 ∧
    (4 * 7 : ℕ) ≤ min (10 ^ 3) (11 ^ 2) ∧ (1 : ℚ) / 10 ^ 2 + 1 / 11 ^ 1 ≤ 1 / 4 ∧
    (4096 : ℤ) - ⌊K_kill_v1 10 2 4096 7 + K_kill_v1 3 4 4096 7 + 2⌋ = 258 ∧
    (4 * 7 : ℕ) ≤ min (10 ^ 3) (3 ^ 4) ∧ (1 : ℚ) / 10 ^ 2 + 1 / 3 ^ 3 ≤ 1 / 4 ∧
    (4096 : ℤ) - ⌊K_kill_v1 10 3 4096 16 + K_kill_v1 7 3 4096 16 + 2⌋ = 2825 ∧
    (4 * 16 : ℕ) ≤ min (10 ^ 4) (7 ^ 3) ∧ (1 : ℚ) / 10 ^ 3 + 1 / 7 ^ 2 ≤ 1 / 4 := by
  have hk1 : K_gen 10 2048 = 4 := by decide
  have hk2 : K_gen 7 2048 = 4 := by decide
  have hk3 : K_gen 10 4096 = 4 := by decide
  have hk4 : K_gen 9 4096 = 4 := by decide
  have hk5 : K_gen 11 4096 = 4 := by decide
  have hk6 : K_gen 3 4096 = 8 := by decide
  have hk7 : K_gen 7 4096 = 5 := by decide
  unfold K_kill_v1
  rw [hk1, hk2, hk3, hk4, hk5, hk6, hk7]
  norm_num

/-! ## 5. Base-Case Inequalities, `J₀` Length Theorem (`L₀ ≥ 1/8` or `1/4`), & Case B Counterexample -/

/-- General 3-piece pigeonhole lemma for `J₀`: removing any two open intervals `(a₁, c₁)` (`c₁ - a₁ ≤ g₁`)
    and `(a₂, c₂)` (`c₂ - a₂ ≤ g₂`) from `[0, B]` (`0 ≤ g₁, g₂`, `0 < B - g₁ - g₂`) leaves a closed
    interval `[u, v] ⊆ [0, B]` disjoint from `(a₁, c₁)` and `(a₂, c₂)` with `v - u ≥ (B - g₁ - g₂) / 3`. -/
theorem exists_base_interval_J0 {B a1 c1 a2 c2 g1 g2 : ℝ}
    (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hpos : 0 < B - g1 - g2)
    (h1 : c1 - a1 ≤ g1) (h2 : c2 - a2 ≤ g2) :
    ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ B ∧ (B - g1 - g2) / 3 ≤ v - u ∧
      Disjoint (Set.Icc u v) (Set.Ioo a1 c1) ∧
      Disjoint (Set.Icc u v) (Set.Ioo a2 c2) := by
  have hB : 0 ≤ B := by linarith
  wlog hle : a1 ≤ a2 generalizing a1 c1 a2 c2 g1 g2
  · obtain ⟨u, v, hu, huv, hv, hlen, hd2, hd1⟩ :=
      this hg2 hg1 (by linarith) h2 h1 (le_of_not_ge hle)
    exact ⟨u, v, hu, huv, hv, by linarith, hd1, hd2⟩
  set p1 := min B (max 0 a1)
  set q1 := min B (max p1 c1)
  set p2 := min B (max q1 a2)
  set q2 := min B (max p2 c2)
  have hbds : 0 ≤ p1 ∧ p1 ≤ q1 ∧ q1 ≤ p2 ∧ p2 ≤ q2 ∧ q2 ≤ B := by
    refine ⟨le_min hB (le_max_left _ _), le_min (min_le_left _ _) (le_max_left _ _),
      le_min (min_le_left _ _) (le_max_left _ _), le_min (min_le_left _ _) (le_max_left _ _),
      min_le_left _ _⟩
  have hlen1 : q1 - p1 ≤ g1 := by
    dsimp [p1, q1]
    rcases le_total c1 (min B (max 0 a1)) with hc | hc
    · rw [max_eq_left hc, min_eq_right (min_le_left _ _), sub_self]; exact hg1
    · rw [max_eq_right hc]
      have hmin : min B c1 ≤ c1 := min_le_right _ _
      rcases le_total B (max 0 a1) with hBa | hBa
      · have hBc1 : B ≤ c1 := by rwa [min_eq_left hBa] at hc
        rw [min_eq_left hBa, min_eq_left hBc1, sub_self]; exact hg1
      · rw [min_eq_right hBa]; linarith [le_max_right 0 a1]
  have hlen2 : q2 - p2 ≤ g2 := by
    dsimp [p2, q2]
    rcases le_total c2 (min B (max q1 a2)) with hc | hc
    · rw [max_eq_left hc, min_eq_right (min_le_left _ _), sub_self]; exact hg2
    · rw [max_eq_right hc]
      have hmin : min B c2 ≤ c2 := min_le_right _ _
      rcases le_total B (max q1 a2) with hBa | hBa
      · have hBc2 : B ≤ c2 := by rwa [min_eq_left hBa] at hc
        rw [min_eq_left hBa, min_eq_left hBc2, sub_self]; exact hg2
      · rw [min_eq_right hBa]; linarith [le_max_right q1 a2]
  have hsum : p1 + (p2 - q1) + (B - q2) ≥ B - g1 - g2 := by linarith
  have hmax3 : (B - g1 - g2) / 3 ≤ p1 ∨ (B - g1 - g2) / 3 ≤ p2 - q1 ∨
      (B - g1 - g2) / 3 ≤ B - q2 := by
    by_contra hall; push Not at hall; linarith
  rcases hmax3 with hseg1 | hseg2 | hseg3
  · have hp1_pos : 0 < p1 := by linarith
    have hp1_le_a1 : p1 ≤ a1 := by
      have hmax_pos : 0 < max 0 a1 := lt_of_lt_of_le hp1_pos (min_le_right _ _)
      have ha1_pos : 0 < a1 := by
        rcases max_choice 0 a1 with hm | hm <;> linarith
      calc p1 ≤ max 0 a1 := min_le_right _ _
        _ = a1 := max_eq_right ha1_pos.le
    refine ⟨0, p1, le_rfl, hp1_pos, by linarith [hbds.2.1, hbds.2.2.1, hbds.2.2.2.1, hbds.2.2.2.2],
      by linarith, ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro x ⟨_, hxp1⟩ ⟨hxa1, _⟩; linarith
    · rw [Set.disjoint_left]; rintro x ⟨_, hxp1⟩ ⟨hxa2, _⟩; linarith
  · have hq1_lt_p2 : q1 < p2 := by linarith
    have hq1_lt_B : q1 < B := lt_of_lt_of_le hq1_lt_p2 (by linarith [hbds.2.2.2])
    have hc1_le_q1 : c1 ≤ q1 := by
      have hnot_B : ¬ max p1 c1 ≥ B := by
        intro hge; have : q1 = B := min_eq_left hge; linarith
      push Not at hnot_B
      calc c1 ≤ max p1 c1 := le_max_right _ _
        _ = q1 := (min_eq_right hnot_B.le).symm
    have hp2_le_a2 : p2 ≤ a2 := by
      have h1' : p2 ≤ max q1 a2 := min_le_right _ _
      rcases max_choice q1 a2 with hm | hm <;> linarith
    refine ⟨q1, p2, le_trans hbds.1 hbds.2.1, hq1_lt_p2,
      le_trans hbds.2.2.2.1 hbds.2.2.2.2, hseg2, ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro x ⟨hxq1, _⟩ ⟨_, hxc1⟩; linarith
    · rw [Set.disjoint_left]; rintro x ⟨_, hxp2⟩ ⟨hxa2, _⟩; linarith
  · have hq2_lt_B : q2 < B := by linarith
    have hq1_lt_B : q1 < B := lt_of_le_of_lt (le_trans hbds.2.2.1 hbds.2.2.2.1) hq2_lt_B
    have hc1_le_q1 : c1 ≤ q1 := by
      have hnot_B : ¬ max p1 c1 ≥ B := by
        intro hge; have : q1 = B := min_eq_left hge; linarith
      push Not at hnot_B
      calc c1 ≤ max p1 c1 := le_max_right _ _
        _ = q1 := (min_eq_right hnot_B.le).symm
    have hc2_le_q2 : c2 ≤ q2 := by
      have hnot_B : ¬ max p2 c2 ≥ B := by
        intro hge; have : q2 = B := min_eq_left hge; linarith
      push Not at hnot_B
      calc c2 ≤ max p2 c2 := le_max_right _ _
        _ = q2 := (min_eq_right hnot_B.le).symm
    refine ⟨q2, B, by linarith [hbds.1, hbds.2.1, hbds.2.2.1, hbds.2.2.2.1], hq2_lt_B,
      le_rfl, hseg3, ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro x ⟨hxq2, _⟩ ⟨_, hxc1⟩
      linarith [hbds.2.2.1, hbds.2.2.2.1]
    · rw [Set.disjoint_left]; rintro x ⟨hxq2, _⟩ ⟨_, hxc2⟩; linarith

/-- **All 8 rows of `wall2_sft_tree_v2.md`: base-case inequalities & `J₀` length bounds (`L₀ ≥ 1/8` or `1/4`):** -/
theorem v2_all_rows_base_and_J0 :
    (8 * (7 / 2 : ℚ) ≤ 21 ^ 2 ∧ 4 * (7 / 2 : ℚ) ≤ 20 ^ 1 ∧ 8 * (7 / 2 : ℚ) ≤ 20 ^ 2 ∧
      (∀ lam : ℝ, 1 / 2 < lam → lam ≤ 20 / 2 →
        1 / 8 ≤ (min 1 lam - 1 / 21 ^ 1 - lam / 20 ^ 1) / 3)) ∧
    (8 * (7 / 2 : ℚ) ≤ 26 ^ 2 ∧ 4 * (7 / 2 : ℚ) ≤ 25 ^ 1 ∧ 8 * (7 / 2 : ℚ) ≤ 25 ^ 2 ∧
      (∀ lam : ℝ, 1 / 2 < lam → lam ≤ 25 / 2 →
        1 / 8 ≤ (min 1 lam - 1 / 26 ^ 1 - lam / 25 ^ 1) / 3)) ∧
    (8 * (5 : ℚ) ≤ 51 ^ 2 ∧ 4 * (5 : ℚ) ≤ 50 ^ 1 ∧ 8 * (5 : ℚ) ≤ 50 ^ 2 ∧
      (∀ lam : ℝ, 1 / 2 < lam → lam ≤ 50 / 2 →
        1 / 8 ≤ (min 1 lam - 1 / 51 ^ 1 - lam / 50 ^ 1) / 3)) ∧
    (8 * (7 : ℚ) ≤ 10 ^ 3 ∧ 4 * (3 : ℚ) ≤ 19 ^ 1 ∧ 8 * (3 : ℚ) ≤ 19 ^ 2 ∧
      (∀ lam : ℝ, 1 / 2 < lam → lam ≤ 19 / 2 →
        1 / 8 ≤ (min 1 lam - 1 / 10 ^ 2 - lam / 19 ^ 1) / 3)) ∧
    (8 * (7 : ℚ) ≤ 10 ^ 3 ∧ 4 * (4 : ℚ) ≤ 29 ^ 1 ∧ 8 * (4 : ℚ) ≤ 29 ^ 2 ∧
      (∀ lam : ℝ, 1 / 2 < lam → lam ≤ 29 / 2 →
        1 / 8 ≤ (min 1 lam - 1 / 10 ^ 2 - lam / 29 ^ 1) / 3)) ∧
    (4 * (5 : ℚ) ≤ 7 ^ 3 ∧ 4 * (7 / 2 : ℚ) ≤ 5 ^ 2 ∧ (1 : ℚ) / 7 ^ 2 + 1 / 5 ^ 1 ≤ 1 / 4 ∧
      (∀ lam : ℝ, 1 ≤ lam → lam < 5 →
        1 / 4 ≤ (1 - 1 / 7 ^ 2 - lam / 5 ^ 2) / 3)) ∧
    (4 * (7 : ℚ) ≤ 10 ^ 3 ∧ 4 * (5 : ℚ) ≤ 7 ^ 2 ∧ (1 : ℚ) / 10 ^ 2 + 1 / 7 ^ 1 ≤ 1 / 4 ∧
      (∀ lam : ℝ, 1 ≤ lam → lam < 7 →
        1 / 4 ≤ (1 - 1 / 10 ^ 2 - lam / 7 ^ 2) / 3)) ∧
    (4 * (7 : ℚ) ≤ 10 ^ 3 ∧ 4 * (4 : ℚ) ≤ 3 ^ 3 ∧ (1 : ℚ) / 10 ^ 2 + 1 / 3 ^ 2 ≤ 1 / 4 ∧
      (∀ lam : ℝ, 1 ≤ lam → lam < 3 →
        1 / 4 ≤ (1 - 1 / 10 ^ 2 - lam / 3 ^ 3) / 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, fun lam hlo hhi => ?_⟩
    rcases le_total 1 lam with h1 | h1 <;> [rw [min_eq_left h1]; rw [min_eq_right h1]] <;> linarith
  · refine ⟨by norm_num, by norm_num, by norm_num, fun lam hlo hhi => ?_⟩
    rcases le_total 1 lam with h1 | h1 <;> [rw [min_eq_left h1]; rw [min_eq_right h1]] <;> linarith
  · refine ⟨by norm_num, by norm_num, by norm_num, fun lam hlo hhi => ?_⟩
    rcases le_total 1 lam with h1 | h1 <;> [rw [min_eq_left h1]; rw [min_eq_right h1]] <;> linarith
  · refine ⟨by norm_num, by norm_num, by norm_num, fun lam hlo hhi => ?_⟩
    rcases le_total 1 lam with h1 | h1 <;> [rw [min_eq_left h1]; rw [min_eq_right h1]] <;> linarith
  · refine ⟨by norm_num, by norm_num, by norm_num, fun lam hlo hhi => ?_⟩
    rcases le_total 1 lam with h1 | h1 <;> [rw [min_eq_left h1]; rw [min_eq_right h1]] <;> linarith
  · exact ⟨by norm_num, by norm_num, by norm_num, fun lam _ hhi => by linarith⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, fun lam _ hhi => by linarith⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, fun lam _ hhi => by linarith⟩

/-- **Case B General-Prose Boundary Counterexample (`caseB_b11_b5_counterexample`):** -/
theorem caseB_b11_b5_counterexample :
    let lam : ℝ := (5 : ℝ) ^ 10 / (11 : ℝ) ^ 7
    Nat.Coprime 11 5 ∧
    (1 / 2 : ℝ) < lam ∧ lam < 1 ∧
    (8 * (11 / 10 : ℝ) ≤ (11 : ℝ) ^ 2 ∧ 4 * (11 / 10 : ℝ) ≤ (5 : ℝ) ^ 1) ∧
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ lam →
      Disjoint (Set.Icc u v) (Set.Ioo ((1 : ℝ) / 11) ((2 : ℝ) / 11)) →
      Disjoint (Set.Icc u v) (Set.Ioo (3 * lam / 5) (4 * lam / 5)) →
      v - u < 1 / 8 := by
  intro lam
  refine ⟨by decide, by dsimp [lam]; norm_num, by dsimp [lam]; norm_num,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  intro u v hu huv hv hd1 hd2
  rcases eq_or_lt_of_le huv with rfl | hlt_uv
  · norm_num
  · have hdisj_split : ∀ a c : ℝ, a < c → Disjoint (Set.Icc u v) (Set.Ioo a c) →
        v ≤ a ∨ c ≤ u := by
      intro a c hac hd
      by_contra h
      push Not at h
      have hmax_lt_min : max u a < min v c := max_lt (lt_min hlt_uv h.2) (lt_min h.1 hac)
      let m := (max u a + min v c) / 2
      have hm_uv : m ∈ Set.Icc u v := by
        dsimp [m]
        exact ⟨by linarith [le_max_left u a], by linarith [min_le_left v c]⟩
      have hm_ac : m ∈ Set.Ioo a c := by
        dsimp [m]
        exact ⟨by linarith [le_max_right u a], by linarith [min_le_right v c]⟩
      exact Set.disjoint_left.mp hd hm_uv hm_ac
    have hs1 := hdisj_split ((1 : ℝ) / 11) ((2 : ℝ) / 11) (by norm_num) hd1
    have hs2 := hdisj_split (3 * lam / 5) (4 * lam / 5) (by dsimp [lam]; norm_num) hd2
    dsimp [lam] at hv hs2
    rcases hs1 with hv1 | hu1
    · linarith
    · rcases hs2 with hv2 | hu2 <;> linarith

#print axioms forbCyl_in_unit_interval
#print axioms spacing_lemma_rat
#print axioms gap_touches_subintervals_card_le
#print axioms closed_gap_closed_subintervals_three_hits
#print axioms same_gen_gaps_card_le
#print axioms K_gen_spec
#print axioms v1_kKill_geom_bound
#print axioms killSumReal_no_higher_gen
#print axioms killSumFrac_eq_killSumReal
#print axioms exists_bp_eq_killSumReal
#print axioms kKillExact_eq_max_testPoints
#print axioms v2_table_eight_rows_S
#print axioms v2_row6_witness_1148
#print axioms v1_table_five_rows
#print axioms exists_base_interval_J0
#print axioms v2_all_rows_base_and_J0
#print axioms caseB_b11_b5_counterexample

end DigitSums.Wall2SFTTree
