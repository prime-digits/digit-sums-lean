import DigitSums.D8TheoremRpoly7

/-!
# D8 §4: Theorem R^poly — Lemma `lem:wg14-dec`: the block identity and the block decomposition
(work package D8-R7)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`
(md5 9f926721…), Section `sec:few`, proof of Lemma `lem:wg14-dec`: "For each `k` with `t_k = 1` let
`t' = ⌊t/2^{k+1}⌋ 2^{k+1}`; the blocks `{t' + u : 0 ≤ u < 2^k}` partition `[0, t)` … For `m = t' + u`
in it … the chain above `k` is determined by `c_k` … Hence `D(m) = D_k(u) + h(c_k(u))`".

* `blk_identity`: for `m = u + 2^k q ≤ n < 2^L`, `u < 2^k`, `k < L`:
  `D(m) = Y_k(u) + h(c_k(u))` with an explicit `h = hblk n L k q`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8TheoremRpoly8

open Finset Real DigitSums
open DigitSums.D8TheoremRpoly7 (cind cind_le cind_low Yk)

/-! ## Part 1: the block identity -/

/-- The comparison of two numbers written as `r + P N` and `u + P Q` with `r, u < P`. -/
lemma cmp_split {P r u N Q : ℕ} (hr : r < P) (hu : u < P) :
    r + P * N < u + P * Q ↔ N < Q ∨ (N = Q ∧ r < u) := by
  constructor
  · intro h
    rcases lt_trichotomy N Q with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by subst h1; omega⟩
    · exfalso
      have : P * (Q + 1) ≤ P * N := Nat.mul_le_mul_left P h1
      rw [Nat.mul_succ] at this; omega
  · rintro (h1 | ⟨rfl, h2⟩)
    · have : P * (N + 1) ≤ P * Q := Nat.mul_le_mul_left P h1
      rw [Nat.mul_succ] at this; omega
    · omega

lemma mod_split (x k d : ℕ) : x % 2 ^ (k + d) = x % 2 ^ k + 2 ^ k * (x / 2 ^ k % 2 ^ d) := by
  rw [pow_add]; exact Nat.mod_mul

/-- The carry above the block: `c_i(t' + u)` for `i ≥ k` as a function of `c_k(u)`. -/
def ctop (n k q i c : ℕ) : ℕ :=
  if n / 2 ^ k % 2 ^ (i - k) < q % 2 ^ (i - k) then 1
  else if n / 2 ^ k % 2 ^ (i - k) = q % 2 ^ (i - k) then c else 0

lemma cind_top {n k q i u : ℕ} (hu : u < 2 ^ k) (hki : k ≤ i) :
    cind n (u + 2 ^ k * q) i = ctop n k q i (cind n u k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hki
  unfold cind ctop
  rw [mod_split n k d, mod_split (u + 2 ^ k * q) k d, Nat.add_sub_cancel_left]
  have h1 : (u + 2 ^ k * q) % 2 ^ k = u := by
    rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hu
  have h2 : (u + 2 ^ k * q) / 2 ^ k = q := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hu, zero_add]
  have h3 : u % 2 ^ k = u := Nat.mod_eq_of_lt hu
  rw [h1, h2, h3]
  have hc := cmp_split (P := 2 ^ k) (r := n % 2 ^ k) (u := u) (N := n / 2 ^ k % 2 ^ d)
    (Q := q % 2 ^ d) (Nat.mod_lt _ (by positivity)) hu
  simp only [hc]
  by_cases hlt : n / 2 ^ k % 2 ^ d < q % 2 ^ d
  · simp [hlt]
  · by_cases heq : n / 2 ^ k % 2 ^ d = q % 2 ^ d
    · simp [heq]
    · simp only [hlt, heq, false_or, false_and, if_false]

/-- `h(c) = 2 s(q) - s(n) - Σ_{k < i < L} c_i`, the part of `D` above the block. -/
def hblk (n L k q c : ℕ) : ℤ := 2 * (s q : ℤ) - s n - ∑ i ∈ Ico (k + 1) L, (ctop n k q i c : ℤ)

/-- **The block identity** (proof of `lem:wg14-dec`, "`D(m) = D_k(u) + h(c_k(u))`"): for
`m = u + 2^k q ≤ n < 2^L` with `u < 2^k` and `k < L`, `s(m) - s(n-m) = Y_k(u) + h(c_k(u))`. -/
theorem blk_identity {n L k q u : ℕ} (hkL : k < L) (hn : n < 2 ^ L) (hu : u < 2 ^ k)
    (hm : u + 2 ^ k * q ≤ n) :
    ((s (u + 2 ^ k * q) : ℤ) - s (n - (u + 2 ^ k * q))) =
      Yk n k u + hblk n L k q (cind n u k) := by
  have hL : 1 ≤ L := by omega
  rw [D8TheoremRpoly.eqD hL hn hm]
  have hC : (D8TheoremRpoly.carryC n L (u + 2 ^ k * q) : ℤ) =
      ∑ i ∈ Ico 1 L, (cind n (u + 2 ^ k * q) i : ℤ) := by
    unfold D8TheoremRpoly.carryC cind
    rw [card_eq_sum_ones, sum_filter]; push_cast
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [hC, ← sum_Ico_consecutive _ (show 1 ≤ k + 1 by omega) (show k + 1 ≤ L by omega)]
  have hlow : ∑ i ∈ Ico 1 (k + 1), (cind n (u + 2 ^ k * q) i : ℤ) =
      ∑ i ∈ Ico 1 (k + 1), (cind n u i : ℤ) :=
    sum_congr rfl fun i hi => by rw [cind_low (by simp at hi; omega)]
  have hhigh : ∑ i ∈ Ico (k + 1) L, (cind n (u + 2 ^ k * q) i : ℤ) =
      ∑ i ∈ Ico (k + 1) L, (ctop n k q i (cind n u k) : ℤ) :=
    sum_congr rfl fun i hi => by rw [cind_top hu (by simp at hi; omega)]
  rw [hlow, hhigh, s_add_two_pow_mul hu]
  unfold Yk hblk; push_cast; ring

/-! ## Part 2: the block decomposition of `[0, t)` -/

/-- **The block decomposition** (proof of `lem:wg14-dec`, "the blocks `{t' + u : 0 ≤ u < 2^k}`
partition `[0, t)`"), as a bound: if every dyadic block `[2^k q, 2^k (q+1)) ⊆ [0, T)` has
`|Σ_{u<2^k} g(2^k q + u)| ≤ β_k` (`β ≥ 0`), then `|Σ_{m<t} g(m)| ≤ Σ_{k<K} β_k` for `t < 2^K`,
`t ≤ T`. -/
theorem sum_blocks_le (g : ℕ → ℂ) (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) (T : ℕ)
    (H : ∀ k q, 2 ^ k * (q + 1) ≤ T → ‖∑ u ∈ range (2 ^ k), g (2 ^ k * q + u)‖ ≤ β k) :
    ∀ K p t, t < 2 ^ K → 2 ^ K * p + t ≤ T →
      ‖∑ m ∈ range t, g (2 ^ K * p + m)‖ ≤ ∑ k ∈ range K, β k := by
  intro K
  induction K with
  | zero => intro p t ht _; simp at ht; subst ht; simp
  | succ K ih =>
    intro p t ht hT
    rw [sum_range_succ]
    have hK0 := hβ K
    rcases Nat.lt_or_ge t (2 ^ K) with h | h
    · have := ih (2 * p) t h (by rw [pow_succ] at hT; nlinarith)
      rw [show 2 ^ (K + 1) * p = 2 ^ K * (2 * p) by ring]
      linarith
    · obtain ⟨t₀, rfl⟩ := Nat.exists_eq_add_of_le h
      have ht₀ : t₀ < 2 ^ K := by rw [pow_succ] at ht; omega
      rw [sum_range_add]
      have h1 := H K (2 * p) (by rw [pow_succ] at hT; nlinarith)
      have h2 := ih (2 * p + 1) t₀ ht₀ (by rw [pow_succ] at hT; nlinarith)
      have e1 : ∑ m ∈ range (2 ^ K), g (2 ^ (K + 1) * p + m) =
          ∑ u ∈ range (2 ^ K), g (2 ^ K * (2 * p) + u) := by
        refine sum_congr rfl fun u _ => by congr 1; ring
      have e2 : ∑ m ∈ range t₀, g (2 ^ (K + 1) * p + (2 ^ K + m)) =
          ∑ m ∈ range t₀, g (2 ^ K * (2 * p + 1) + m) := by
        refine sum_congr rfl fun u _ => by congr 1; ring
      rw [e1, e2]
      refine (norm_add_le _ _).trans ?_
      linarith

/-! ## Part 3: one odd block -/

open DigitSums.D8TheoremRpoly7 (okb lam block_sum_le Yk)

lemma okb_one_one {k u : ℕ} (hk : 1 ≤ k) : okb 1 1 k u ↔ u % 2 = 1 := by
  unfold okb
  rw [show min k 1 = 1 by omega]
  simp [bit]

/-- **One odd block** (proof of `lem:wg14-dec`, block bound): for `k ≥ 1` and a block
`[2^k q, 2^k(q+1)) ⊆ [0, n]`, `n < 2^L`,
`|Σ_{u<2^k, m = 2^k q + u odd} e(bm/d) e(α D(m))| ≤ 2 Π_{j<k} λ_j(θ = b/d)`. -/
theorem odd_block_le {n L k q : ℕ} (hn : n < 2 ^ L) (hk : 1 ≤ k) (hq : 2 ^ k * (q + 1) ≤ n)
    (θ α : ℝ) :
    ‖∑ u ∈ range (2 ^ k), (if (2 ^ k * q + u) % 2 = 1 then
        ee (θ * (2 ^ k * q + u : ℕ)) * ee (α * D8TheoremRpoly4.Dr n (2 ^ k * q + u)) else 0)‖ ≤
      2 * ∏ j ∈ range k, lam n 1 1 θ α j := by
  have hkL : k < L := by
    by_contra h
    have : 2 ^ L ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith [Nat.one_le_two_pow (n := k)]
  have hrw : ∀ u ∈ range (2 ^ k), (if (2 ^ k * q + u) % 2 = 1 then
      ee (θ * (2 ^ k * q + u : ℕ)) * ee (α * D8TheoremRpoly4.Dr n (2 ^ k * q + u)) else 0) =
      ee (θ * (2 ^ k * q : ℕ)) * (if okb 1 1 k u then
        ee (θ * u + α * ((Yk n k u : ℝ) + (hblk n L k q (cind n u k) : ℝ))) else 0) := by
    intro u hu
    have hu' : u < 2 ^ k := mem_range.1 hu
    have hodd : (2 ^ k * q + u) % 2 = u % 2 := by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
      rw [this, mul_assoc]; omega
    by_cases h : u % 2 = 1
    · rw [if_pos (by rw [hodd]; exact h), if_pos ((okb_one_one hk).2 h)]
      have hid := blk_identity hkL hn hu' (by rw [add_comm]; nlinarith)
      rw [← ee_add, ← ee_add]
      congr 1
      unfold D8TheoremRpoly4.Dr
      rw [show 2 ^ k * q + u = u + 2 ^ k * q by ring]
      have : ((s (u + 2 ^ k * q) : ℝ) - s (n - (u + 2 ^ k * q))) =
          ((Yk n k u + hblk n L k q (cind n u k) : ℤ) : ℝ) := by exact_mod_cast hid
      rw [this]; push_cast; ring
    · rw [if_neg (by rw [hodd]; exact h), if_neg (fun h' => h ((okb_one_one hk).1 h')), mul_zero]
  rw [sum_congr rfl hrw, ← mul_sum, norm_mul, norm_ee, one_mul]
  exact block_sum_le n 1 1 θ α k (fun c => (hblk n L k q c : ℝ))

lemma sum_two_pow_le (K : ℕ) : ∑ k ∈ range K, (2 : ℝ) ^ k ≤ 2 ^ K := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_range_succ, pow_succ]; nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) K]

lemma lam_prod_nonneg (n R σ : ℕ) (θ α : ℝ) (k : ℕ) :
    0 ≤ ∏ j ∈ range k, lam n R σ θ α j :=
  prod_nonneg fun j _ => DigitSums.D8TheoremRpoly7.lam_nonneg _ _ _ _ _ _

/-- **Lemma `lem:wg14-dec`, odd form, before the count of good positions**: for `t ≤ n < 2^L` and
`k* ≥ 1`, `|Σ_{m<t odd} e(θm) e(αD(m))| ≤ 2^{k*} + Σ_{k*≤k<L} 2 Π_{j<k} λ_j`. (The paper:
`|Σ_{m<t, m≡σ (8)} e(bm/d) e(αD(m))| ≤ 2^{k*} + Σ_{k ≥ k*} 2^k 2^r ρ₀^{⌊(k-3)/B_d⌋}`; the factors
`λ_j` are bounded by `prod_lam_le`.) -/
theorem dec_odd {n L t : ℕ} (hn : n < 2 ^ L) (ht : t ≤ n) (θ α : ℝ) {kstar : ℕ} (hks : 1 ≤ kstar) :
    ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1),
        ee (θ * m) * ee (α * D8TheoremRpoly4.Dr n m)‖ ≤
      2 ^ kstar + ∑ k ∈ (range L).filter (fun k => kstar ≤ k),
        2 * ∏ j ∈ range k, lam n 1 1 θ α j := by
  set g : ℕ → ℂ := fun m => if m % 2 = 1 then
    ee (θ * (m : ℕ)) * ee (α * D8TheoremRpoly4.Dr n m) else 0 with hg
  set β : ℕ → ℝ := fun k => if k < kstar then 2 ^ k else 2 * ∏ j ∈ range k, lam n 1 1 θ α j
    with hβdef
  have hβ : ∀ k, 0 ≤ β k := fun k => by
    simp only [hβdef]; split_ifs
    · positivity
    · have := lam_prod_nonneg n 1 1 θ α k; linarith
  have H : ∀ k q, 2 ^ k * (q + 1) ≤ t → ‖∑ u ∈ range (2 ^ k), g (2 ^ k * q + u)‖ ≤ β k := by
    intro k q hq
    simp only [hβdef]
    split_ifs with hk
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ u ∈ range (2 ^ k), ‖g (2 ^ k * q + u)‖ ≤ ∑ _u ∈ range (2 ^ k), (1 : ℝ) :=
            sum_le_sum fun u _ => by
              simp only [hg]; split_ifs
              · rw [norm_mul, norm_ee, norm_ee, one_mul]
              · simp
        _ = 2 ^ k := by simp
    · exact odd_block_le hn (by omega) (by omega) θ α
  have hmain := sum_blocks_le g β hβ t H L 0 t (by omega) (by simp)
  have e : ∑ m ∈ (range t).filter (fun m => m % 2 = 1),
      ee (θ * m) * ee (α * D8TheoremRpoly4.Dr n m) = ∑ m ∈ range t, g (2 ^ L * 0 + m) := by
    rw [sum_filter]; simp [hg]
  rw [e]
  refine hmain.trans ?_
  have hsplit : ∑ k ∈ range L, β k =
      ∑ k ∈ (range L).filter (fun k => k < kstar), (2 : ℝ) ^ k +
        ∑ k ∈ (range L).filter (fun k => ¬ k < kstar), 2 * ∏ j ∈ range k, lam n 1 1 θ α j := by
    rw [← sum_ite]
  rw [hsplit]
  have h1 : ∑ k ∈ (range L).filter (fun k => k < kstar), (2 : ℝ) ^ k ≤ 2 ^ kstar := by
    refine le_trans ?_ (sum_two_pow_le kstar)
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
    simp only [mem_filter, mem_range] at hk ⊢; exact hk.2
  have h2 : ∑ k ∈ (range L).filter (fun k => ¬ k < kstar), 2 * ∏ j ∈ range k, lam n 1 1 θ α j =
      ∑ k ∈ (range L).filter (fun k => kstar ≤ k), 2 * ∏ j ∈ range k, lam n 1 1 θ α j := by
    congr 1; ext k; simp only [mem_filter, not_lt]
  linarith

/-! ## Part 4: the good positions -/

lemma dnorm_le_half (x : ℝ) : dnorm x ≤ 1 / 2 := abs_sub_round x

/-- `‖b 2^j / d‖ ≥ 1/d` for odd `d` with `d ∤ b`. -/
lemma dnorm_theta_ge {d : ℕ} (hd : Odd d) {b : ℤ} (hb : ¬ (d : ℤ) ∣ b) (j : ℕ) :
    1 / (d : ℝ) ≤ dnorm ((b : ℝ) / d * 2 ^ j) := by
  have hcop : IsCoprime (d : ℤ) ((2 ^ j : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.pow_right j (Nat.coprime_two_right.2 hd)
  have hnd : ¬ (d : ℤ) ∣ b * (2 ^ j : ℕ) := fun h => hb (hcop.dvd_of_dvd_mul_right h)
  have := dnorm_div_ge (h := b * (2 ^ j : ℕ)) (q := d) hd.pos hnd
  convert this using 2
  push_cast; ring

/-- **Every `B` consecutive positions contain a good one** (`‖θ_j‖ ≥ 1/4`), when `d ≤ 2^B`
(proof of `lem:wg14-dec`: "`‖θ_{j+1}‖ = 2‖θ_j‖` when `‖θ_j‖ < 1/4`, so every `B_d` consecutive
positions contain a good one"). -/
lemma good_in_window {d : ℕ} (hd : Odd d) {b : ℤ} (hb : ¬ (d : ℤ) ∣ b) {B : ℕ}
    (hB : d ≤ 2 ^ B) (j : ℕ) :
    ∃ i ∈ Ico j (j + B), 1 / 4 ≤ dnorm ((b : ℝ) / d * 2 ^ i) := by
  by_contra hno
  push_neg at hno
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.pos
  have hdbl : ∀ i ≤ B, dnorm ((b : ℝ) / d * 2 ^ (j + i)) = 2 ^ i * dnorm ((b : ℝ) / d * 2 ^ j) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hlt := hno (j + i) (mem_Ico.2 ⟨by omega, by omega⟩)
      rw [show j + (i + 1) = (j + i) + 1 by ring, pow_succ,
        show (b : ℝ) / d * (2 ^ (j + i) * 2) = 2 * ((b : ℝ) / d * 2 ^ (j + i)) by ring,
        dnorm_two_mul hlt, ih (by omega), pow_succ]
      ring
  have h1 := hdbl B le_rfl
  have h2 := dnorm_theta_ge hd hb j
  have h3 := dnorm_le_half ((b : ℝ) / d * 2 ^ (j + B))
  have hBr : (d : ℝ) ≤ 2 ^ B := by exact_mod_cast hB
  have : (1 : ℝ) ≤ 2 ^ B * dnorm ((b : ℝ) / d * 2 ^ j) := by
    calc (1 : ℝ) = d * (1 / d) := by field_simp
      _ ≤ 2 ^ B * dnorm ((b : ℝ) / d * 2 ^ j) :=
          mul_le_mul hBr h2 (by positivity) (by positivity)
  linarith

/-- **The count of good positions**: `#{j ∈ [R, R + Bm) : ‖θ_j‖ ≥ 1/4} ≥ m`. -/
lemma card_good_ge {d : ℕ} (hd : Odd d) {b : ℤ} (hb : ¬ (d : ℤ) ∣ b) {B : ℕ}
    (hB : d ≤ 2 ^ B) (R : ℕ) : ∀ m : ℕ,
    m ≤ ((Ico R (R + B * m)).filter (fun j => 1 / 4 ≤ dnorm ((b : ℝ) / d * 2 ^ j))).card
  | 0 => by simp
  | m + 1 => by
    have ih := card_good_ge hd hb hB R m
    obtain ⟨i, hi, hgood⟩ := good_in_window hd hb hB (R + B * m)
    have hsplit : Ico R (R + B * (m + 1)) = Ico R (R + B * m) ∪ Ico (R + B * m) (R + B * (m + 1)) :=
      (Ico_union_Ico_eq_Ico (by omega) (by nlinarith)).symm
    rw [hsplit, filter_union, card_union_of_disjoint
      (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _))]
    have : 1 ≤ ((Ico (R + B * m) (R + B * (m + 1))).filter
        (fun j => 1 / 4 ≤ dnorm ((b : ℝ) / d * 2 ^ j))).card := by
      apply card_pos.2
      exact ⟨i, mem_filter.2 ⟨by
        rw [mem_Ico] at hi ⊢; constructor <;> [omega; (rw [Nat.mul_succ]; omega)], hgood⟩⟩
    omega

/-- At a good position, `|cos π(θ_j + 2α)| ≤ cos(π/5)` when `‖2α‖ ≤ 1/20`. -/
lemma cos_good_le {x y : ℝ} (hx : 1 / 4 ≤ dnorm x) (hy : dnorm y ≤ 1 / 20) :
    |Real.cos (Real.pi * (x + y))| ≤ Real.cos (Real.pi / 5) := by
  have h : 1 / 5 ≤ dnorm (x + y) := by
    have := dnorm_add_le (x + y) (-y)
    rw [add_neg_cancel_right, dnorm_neg] at this
    linarith
  have := abs_cos_le_cos_of_dnorm (v := x + y) (a := 1 / 5) (by norm_num) h
  rwa [show Real.pi * (1 / 5) = Real.pi / 5 by ring] at this

lemma three_quarters_le_cos : (3 : ℝ) / 4 ≤ Real.cos (Real.pi / 5) := by
  rw [Real.cos_pi_div_five]
  have : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

lemma cos_pi_div_five_le_one : Real.cos (Real.pi / 5) ≤ 1 := Real.cos_le_one _

lemma Tb_mono (n : ℕ) {k L : ℕ} (h : k ≤ L) : DigitSums.D8TheoremRpoly7.Tb n k ≤
    DigitSums.D8TheoremRpoly7.Tb n L := by
  unfold DigitSums.D8TheoremRpoly7.Tb
  exact card_le_card (filter_subset_filter _ (range_subset_range.2 h))

/-- **Lemma `lem:wg14-dec`, odd form** (D8 §4): for `t ≤ n < 2^L`, `d` odd, `d ∤ b`, `d ≤ 2^B`
(`B ≥ 1`), `‖2α‖ ≤ 1/20`, `1 ≤ k*`, and `T` the number of transitions of `n`,
`|Σ_{m<t odd} e(bm/d) e(αD(m))| ≤ 2^{k*} + 2L 2^L 2^T ρ^{⌊(k*-1)/B⌋ - T}` with `ρ = cos(π/5)`.
(The paper: `|Σ_{m<t, m≡σ (8)} …| ≤ 2^{k*} + 2^{L+r} ρ₀^{⌊(k*-3)/B_d⌋}` with `ρ₀ = cos(0.23π)`,
`‖2α‖ ≤ 1/50`; here the odd classes, `ρ = cos(π/5) ≥ 3/4`, and an extra `2L (2/ρ)^T`.) -/
theorem dec_odd_final {n L t : ℕ} (hn : n < 2 ^ L) (ht : t ≤ n) {d : ℕ} (hd : Odd d) {b : ℤ}
    (hb : ¬ (d : ℤ) ∣ b) {B : ℕ} (hB : d ≤ 2 ^ B) {α : ℝ}
    (hα : dnorm (2 * α) ≤ 1 / 20) {kstar : ℕ} (hks : 1 ≤ kstar) :
    ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1),
        ee ((b : ℝ) * m / d) * ee (α * D8TheoremRpoly4.Dr n m)‖ ≤
      2 ^ kstar + 2 * L * 2 ^ L * 2 ^ DigitSums.D8TheoremRpoly7.Tb n L *
        Real.cos (Real.pi / 5) ^ ((kstar - 1) / B - DigitSums.D8TheoremRpoly7.Tb n L) := by
  set θ : ℝ := (b : ℝ) / d with hθ
  set ρ := Real.cos (Real.pi / 5) with hρ
  set T := DigitSums.D8TheoremRpoly7.Tb n L
  have hρ34 : 3 / 4 ≤ ρ := three_quarters_le_cos
  have hρ1 : ρ ≤ 1 := cos_pi_div_five_le_one
  have hρ0 : 0 ≤ ρ := by linarith
  have e : ∑ m ∈ (range t).filter (fun m => m % 2 = 1),
      ee ((b : ℝ) * m / d) * ee (α * D8TheoremRpoly4.Dr n m) =
      ∑ m ∈ (range t).filter (fun m => m % 2 = 1), ee (θ * m) * ee (α * D8TheoremRpoly4.Dr n m) := by
    refine sum_congr rfl fun m _ => ?_; rw [hθ]; congr 2; ring
  rw [e]
  refine (dec_odd hn ht θ α hks).trans ?_
  gcongr
  have hterm : ∀ k ∈ (range L).filter (fun k => kstar ≤ k),
      2 * ∏ j ∈ range k, lam n 1 1 θ α j ≤ 2 * 2 ^ L * 2 ^ T * ρ ^ ((kstar - 1) / B - T) := by
    intro k hk
    rw [mem_filter, mem_range] at hk
    set m := (k - 1) / B
    set G := (Ico 1 (1 + B * m)).filter (fun j => 1 / 4 ≤ dnorm (θ * 2 ^ j))
    have hBm : B * m ≤ k - 1 := Nat.mul_div_le (k - 1) B
    have hG : ∀ j ∈ G, 1 ≤ j ∧ j < k ∧ |Real.cos (Real.pi * (θ * 2 ^ j + 2 * α))| ≤ ρ := by
      intro j hj
      rw [mem_filter, mem_Ico] at hj
      exact ⟨hj.1.1, by omega, cos_good_le hj.2 hα⟩
    have hcard : m ≤ G.card := card_good_ge hd hb hB 1 m
    have hp := DigitSums.D8TheoremRpoly7.prod_lam_le n 1 1 θ α k hρ34 hρ1 G hG
    have hTk : DigitSums.D8TheoremRpoly7.Tb n k ≤ T := Tb_mono n hk.1.le
    have hm : (kstar - 1) / B ≤ m := Nat.div_le_div_right (by omega)
    have h1 : (2 : ℝ) ^ k ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) hk.1.le
    have h2 : (2 : ℝ) ^ DigitSums.D8TheoremRpoly7.Tb n k ≤ 2 ^ T :=
      pow_le_pow_right₀ (by norm_num) hTk
    have h3 : ρ ^ (G.card - DigitSums.D8TheoremRpoly7.Tb n k) ≤ ρ ^ ((kstar - 1) / B - T) :=
      pow_le_pow_of_le_one hρ0 hρ1 (by omega)
    calc 2 * ∏ j ∈ range k, lam n 1 1 θ α j
        ≤ 2 * (2 ^ k * 2 ^ DigitSums.D8TheoremRpoly7.Tb n k *
            ρ ^ (G.card - DigitSums.D8TheoremRpoly7.Tb n k)) := by linarith
      _ ≤ 2 * (2 ^ L * 2 ^ T * ρ ^ ((kstar - 1) / B - T)) := by gcongr
      _ = _ := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hc : (((range L).filter (fun k => kstar ≤ k)).card : ℝ) ≤ L := by
    exact_mod_cast (card_filter_le _ _).trans (card_range L).le
  have : 0 ≤ 2 * 2 ^ L * 2 ^ T * ρ ^ ((kstar - 1) / B - T) := by positivity
  nlinarith

/-! ## Part 5: `I₁` with the twisted sums only on the support -/

open DigitSums.D8TheoremRpoly5 (sieve_error_le gcd_divisors sum_ee_bm odd_Podd)

/-- (Variant of `D8TheoremRpoly5.I1_main` with the twisted sums needed only on the support of `λ⁺`.)
**The main term of `I₁`** (D8 §4, proof of `thm:wg14-poly`, "For `I₁`, expand
`1_{d∣m} = (1/d) Σ_{b mod d} e(bm/d)`; the term `b = 0` gives `(1/d) Σ_{m odd} E(m)`, and the
others are bounded by Lemma `lem:wg14-dec`"): with the sieve weights of `sieve_error_le`, for
`|E| ≤ 1` and a bound `Δ` on every twisted sum `Σ_{m<t odd} e(bm/d) E(m)` (`d ∣ P`, `0 < b < d`),
`|Σ_{m<t odd} 1_{(m,P)=1} E(m) - (Σ_{d∣P} λ⁺_d/d) Σ_{m<t odd} E(m)|
  ≤ (t/2)|Σ_{d∣P} (λ⁺_d-λ⁻_d)/d| + Σ_{d∣P} |λ⁺_d-λ⁻_d| + Σ_{d∣P} |λ⁺_d| Δ`. -/
theorem I1_main' {P : ℕ} (hP : Odd P) (lp lm : ℕ → ℝ)
    (hconv : ∀ k, k ∣ P → D8TheoremRpoly.convOne lm k ≤ (if k = 1 then 1 else 0) ∧
      (if k = 1 then 1 else 0) ≤ D8TheoremRpoly.convOne lp k)
    (t : ℕ) (E : ℕ → ℂ) (hE : ∀ m, ‖E m‖ ≤ 1) (Δ : ℝ)
    (hdec : ∀ d ∈ P.divisors, lp d ≠ 0 → ∀ b, 1 ≤ b → b < d →
      ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1), ee ((b : ℝ) * m / d) * E m‖ ≤ Δ)
    (hΔ : 0 ≤ Δ) :
    ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1), (if Nat.Coprime m P then (1 : ℂ) else 0) * E m -
        ((∑ d ∈ P.divisors, lp d / d : ℝ) : ℂ) *
          ∑ m ∈ (range t).filter (fun m => m % 2 = 1), E m‖ ≤
      t / 2 * |∑ d ∈ P.divisors, (lp d - lm d) / d| + ∑ d ∈ P.divisors, |lp d - lm d| +
        ∑ d ∈ P.divisors, |lp d| * Δ := by
  have hP0 : P ≠ 0 := by rintro rfl; exact absurd hP (by decide)
  set S := (range t).filter (fun m => m % 2 = 1) with hS
  have hsv := sieve_error_le hP lp lm hconv t E hE
  -- the convolution part
  set T : ℕ → ℕ → ℂ := fun d b => ∑ m ∈ S, ee ((b : ℝ) * m / d) * E m with hT
  have hconvsum : ∑ m ∈ S, ((D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * E m =
      ∑ d ∈ P.divisors, ((lp d : ℝ) : ℂ) * ∑ m ∈ S, (if d ∣ m then E m else 0) := by
    have : ∀ m, ((D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * E m =
        ∑ d ∈ P.divisors, ((lp d : ℝ) : ℂ) * (if d ∣ m then E m else 0) := by
      intro m
      unfold D8TheoremRpoly.convOne
      rw [gcd_divisors hP0, sum_filter, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun d _ => ?_
      split_ifs <;> simp
    simp_rw [this]; rw [sum_comm]; simp_rw [mul_sum]
  have hdm : ∀ d ∈ P.divisors, ∑ m ∈ S, (if d ∣ m then E m else 0) =
      (1 / (d : ℂ)) * (∑ m ∈ S, E m + ∑ b ∈ Ico 1 d, T d b) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hsplit : ∑ b ∈ range d, T d b = T d 0 + ∑ b ∈ Ico 1 d, T d b := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    have hT0 : T d 0 = ∑ m ∈ S, E m := by
      simp only [hT, Nat.cast_zero, zero_mul, zero_div, ee_zero, one_mul]
    have horth : ∑ b ∈ range d, T d b = (d : ℂ) * ∑ m ∈ S, (if d ∣ m then E m else 0) := by
      simp only [hT]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [← sum_mul, sum_ee_bm hd1]
      split_ifs <;> simp
    rw [← hT0, ← hsplit, horth]; field_simp
  have hmain : ∑ m ∈ S, ((D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * E m =
      ((∑ d ∈ P.divisors, lp d / d : ℝ) : ℂ) * ∑ m ∈ S, E m +
        ∑ d ∈ P.divisors, ((lp d / d : ℝ) : ℂ) * ∑ b ∈ Ico 1 d, T d b := by
    rw [hconvsum, sum_congr rfl (fun d hd => by rw [hdm d hd]), Complex.ofReal_sum, sum_mul,
      ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    push_cast; ring
  have hdec' : ‖∑ d ∈ P.divisors, ((lp d / d : ℝ) : ℂ) * ∑ b ∈ Ico 1 d, T d b‖ ≤
      ∑ d ∈ P.divisors, |lp d| * Δ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
    by_cases hl : lp d = 0
    · rw [hl]; simp
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hdr]
    have hb : ‖∑ b ∈ Ico 1 d, T d b‖ ≤ (d - 1 : ℕ) * Δ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ b ∈ Ico 1 d, ‖T d b‖ ≤ ∑ _b ∈ Ico 1 d, Δ :=
            sum_le_sum fun b hb => hdec d hd hl b (mem_Ico.1 hb).1 (mem_Ico.1 hb).2
        _ = (d - 1 : ℕ) * Δ := by simp
    have hlp := abs_nonneg (lp d)
    calc |lp d| / d * ‖∑ b ∈ Ico 1 d, T d b‖ ≤ |lp d| / d * ((d - 1 : ℕ) * Δ) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ ≤ |lp d| * Δ := by
          have : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
          rw [div_mul_eq_mul_div, div_le_iff₀ hdr]
          have : |lp d| * (((d - 1 : ℕ) : ℝ) * Δ) ≤ |lp d| * (d * Δ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hΔ) hlp
          linarith
  have hsplit : ∑ m ∈ S, (if Nat.Coprime m P then (1 : ℂ) else 0) * E m =
      ∑ m ∈ S, (((((if Nat.Coprime m P then 1 else 0 : ℝ) -
          D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * E m)) +
        ∑ m ∈ S, ((D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * E m := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    split_ifs <;> push_cast <;> ring
  rw [hsplit, hmain]
  calc _ = ‖∑ m ∈ S, (((((if Nat.Coprime m P then 1 else 0 : ℝ) -
          D8TheoremRpoly.convOne lp (Nat.gcd m P) : ℝ) : ℂ) * E m)) +
        ∑ d ∈ P.divisors, ((lp d / d : ℝ) : ℂ) * ∑ b ∈ Ico 1 d, T d b‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hsv hdec')

/-- (Variant of `D8TheoremRpoly5.I1_FL`: twisted sums needed only for `d ≤ w^s`.)
**`I₁` with FL** (D8 §4, proof of `thm:wg14-poly`): with the weights of FL for `P = Podd w`
(`s ≥ 10`, `D₁ = w^s`) and `V = Vodd w = ∏_{3≤p≤w}(1-1/p)`: there is `|θ| ≤ 1` with
`|Σ_{m<t odd} 1_{(m,P)=1} E(m) - (1 + θ C₇ e^{-s}) V Σ_{m<t odd} E(m)| ≤ t C₇ e^{-s} V + 2D₁ + D₁Δ`
for `|E| ≤ 1` and twisted sums bounded by `Δ ≥ 0`. (The paper's `|I₁ - M| ≤ 3C₇e^{-s}n + 4V'D₁ + 8V'D₁Δ*`
follows on multiplying by `2V' = 2/V` and comparing the main terms.) -/
theorem I1_FL' {C₇ : ℝ} (hFL : D8TheoremRpoly.FLK C₇) (hC₇ : 0 ≤ C₇) {w : ℝ} (hw : 2 ≤ w)
    {s : ℝ} (hs : 10 ≤ s) (t : ℕ) (E : ℕ → ℂ) (hE : ∀ m, ‖E m‖ ≤ 1) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hdec : ∀ d ∈ (D8TheoremRpoly.Podd w).divisors, (d : ℝ) ≤ w ^ s → ∀ b, 1 ≤ b → b < d →
      ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1), ee ((b : ℝ) * m / d) * E m‖ ≤ Δ) :
    ∃ θ : ℝ, |θ| ≤ 1 ∧
      ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1),
          (if Nat.Coprime m (D8TheoremRpoly.Podd w) then (1 : ℂ) else 0) * E m -
        (((1 + θ * C₇ * Real.exp (-s)) * D8TheoremRpoly.Vodd w : ℝ) : ℂ) *
          ∑ m ∈ (range t).filter (fun m => m % 2 = 1), E m‖ ≤
      t * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) + 2 * w ^ s + w ^ s * Δ := by
  obtain ⟨lp, lm, hsp, hsm, hbp, hbm, hconv, ⟨θp, hθp, hp⟩, ⟨θm, hθm, hm⟩⟩ := hFL w hw s hs
  refine ⟨θp, hθp, ?_⟩
  have h := I1_main' (odd_Podd w) lp lm hconv t E hE Δ (fun d hd hl => hdec d hd (hsp d hl).2) hΔ
  rw [hp] at h
  have hdiff : ∑ d ∈ (D8TheoremRpoly.Podd w).divisors, (lp d - lm d) / d =
      (θp - θm) * C₇ * Real.exp (-s) * D8TheoremRpoly.Vodd w := by
    rw [show (fun d : ℕ => (lp d - lm d) / d) = fun d => lp d / d - lm d / d by
      funext d; ring, sum_sub_distrib, hp, hm]; ring
  have hD : 0 ≤ w ^ s := Real.rpow_nonneg (by linarith) s
  have h1 : t / 2 * |∑ d ∈ (D8TheoremRpoly.Podd w).divisors, (lp d - lm d) / d| ≤
      t * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) := by
    rw [hdiff, abs_mul, abs_mul, abs_mul, abs_of_nonneg hC₇, abs_of_pos (Real.exp_pos _)]
    have : |θp - θm| ≤ 2 := (abs_sub _ _).trans (by linarith)
    have ht : (0 : ℝ) ≤ t := by positivity
    have hX : 0 ≤ C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w| := by positivity
    calc (t : ℝ) / 2 * (|θp - θm| * C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|)
        = t / 2 * |θp - θm| * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) := by ring
      _ ≤ t / 2 * 2 * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) := by gcongr
      _ = _ := by ring
  have h2 : ∑ d ∈ (D8TheoremRpoly.Podd w).divisors, |lp d - lm d| ≤ 2 * w ^ s := by
    refine D8TheoremRpoly5.sum_supp_le (w ^ s) hD (fun d => lp d - lm d) (by norm_num) (fun d hd => ?_) (fun d => ?_)
    · by_cases h : lp d = 0
      · have : lm d ≠ 0 := by intro h'; apply hd; simp [h, h']
        exact (hsm d this).2
      · exact (hsp d h).2
    · exact (abs_sub _ _).trans (by linarith [hbp d, hbm d])
  have h3 : ∑ d ∈ (D8TheoremRpoly.Podd w).divisors, |lp d| * Δ ≤ w ^ s * Δ := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (by
      simpa using D8TheoremRpoly5.sum_supp_le (P := D8TheoremRpoly.Podd w) (w ^ s) hD lp (c := 1) (by norm_num)
        (fun d hd => (hsp d hd).2) hbp) hΔ
  linarith


/-- The bound `Δ` of Lemma `lem:wg14-dec` (odd form). -/
noncomputable def DeltaDec (n L kstar B : ℕ) : ℝ :=
  2 ^ kstar + 2 * L * 2 ^ L * 2 ^ DigitSums.D8TheoremRpoly7.Tb n L *
    Real.cos (Real.pi / 5) ^ ((kstar - 1) / B - DigitSums.D8TheoremRpoly7.Tb n L)

lemma DeltaDec_nonneg (n L kstar B : ℕ) : 0 ≤ DeltaDec n L kstar B := by
  unfold DeltaDec
  have : 0 ≤ Real.cos (Real.pi / 5) := by linarith [three_quarters_le_cos]
  positivity

/-- **`I₁` complete** (D8 §4, proof of `thm:wg14-poly`, "For `I₁` … `|I₁ - M(α)| ≤ …`"): with FL
(`s ≥ 10`, `w ≥ 2`, `w^s ≤ 2^B`), `t ≤ n < 2^L`, `‖2α‖ ≤ 1/20` and `k* ≥ 1`, there is `|θ| ≤ 1` with
`|Σ_{m<t odd} 1_{(m,W')=1} e(αD(m)) - (1+θC₇e^{-s}) V Σ_{m<t odd} e(αD(m))|
  ≤ t C₇ e^{-s} V + 2w^s + w^s Δ`, `Δ = 2^{k*} + 2L 2^L 2^T cos(π/5)^{⌊(k*-1)/B⌋ - T}`. -/
theorem I1_complete {C₇ : ℝ} (hFL : D8TheoremRpoly.FLK C₇) (hC₇ : 0 ≤ C₇) {w : ℝ} (hw : 2 ≤ w)
    {s : ℝ} (hs : 10 ≤ s) {B : ℕ} (hB : w ^ s ≤ 2 ^ B) {n L t : ℕ} (hn : n < 2 ^ L) (ht : t ≤ n)
    {α : ℝ} (hα : dnorm (2 * α) ≤ 1 / 20) {kstar : ℕ} (hks : 1 ≤ kstar) :
    ∃ θ : ℝ, |θ| ≤ 1 ∧
      ‖∑ m ∈ (range t).filter (fun m => m % 2 = 1),
          (if Nat.Coprime m (D8TheoremRpoly.Podd w) then (1 : ℂ) else 0) *
            ee (α * D8TheoremRpoly4.Dr n m) -
        (((1 + θ * C₇ * Real.exp (-s)) * D8TheoremRpoly.Vodd w : ℝ) : ℂ) *
          ∑ m ∈ (range t).filter (fun m => m % 2 = 1), ee (α * D8TheoremRpoly4.Dr n m)‖ ≤
      t * (C₇ * Real.exp (-s) * |D8TheoremRpoly.Vodd w|) + 2 * w ^ s +
        w ^ s * DeltaDec n L kstar B := by
  refine I1_FL' hFL hC₇ hw hs t _ (fun m => by rw [norm_ee]) _ (DeltaDec_nonneg _ _ _ _) ?_
  intro d hd hdw b hb1 hbd
  have hdo : Odd d := Odd.of_dvd_nat (odd_Podd w) (Nat.dvd_of_mem_divisors hd)
  have hndvd : ¬ (d : ℤ) ∣ ((b : ℕ) : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    intro h; have := Nat.le_of_dvd (by omega) h; omega
  have hdB : d ≤ 2 ^ B := by
    have : (d : ℝ) ≤ 2 ^ B := hdw.trans hB
    exact_mod_cast this
  have h := dec_odd_final hn ht hdo hndvd hdB hα hks
  push_cast at h
  exact h

end DigitSums.D8TheoremRpoly8

#print axioms DigitSums.D8TheoremRpoly8.blk_identity
#print axioms DigitSums.D8TheoremRpoly8.sum_blocks_le
#print axioms DigitSums.D8TheoremRpoly8.odd_block_le
#print axioms DigitSums.D8TheoremRpoly8.dec_odd
#print axioms DigitSums.D8TheoremRpoly8.card_good_ge
#print axioms DigitSums.D8TheoremRpoly8.cos_good_le
#print axioms DigitSums.D8TheoremRpoly8.dec_odd_final
#print axioms DigitSums.D8TheoremRpoly8.I1_FL'
#print axioms DigitSums.D8TheoremRpoly8.I1_complete
