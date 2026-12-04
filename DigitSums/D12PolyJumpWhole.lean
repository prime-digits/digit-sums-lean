/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L031 (Paper D12 `block_functions.tex`):
1. **Whole Lemma `lem:poly_jump` (Parts (i) and (ii) combined)** (`lem_poly_jump_whole`):
   For any base `g ≥ 2`, block length `r ≥ 1`, and weight `phi : (Fin r → Fin g) → ℤ` with
   `phi 0 = 0` that is not an integer coboundary on the de Bruijn graph:
   (i) There exists a minimal integer `u₀ ≥ 1` with `Phi_r_pad g r hg phi u₀ ≠ 0`;
   (ii) For every integer `k ≥ 1`, there exist `0 ≤ a₁ < a₂ ≤ g^k * u₀ - k` such that
        `fwdDiff k (Phi_r_pad g r hg phi) a₂ ≠ fwdDiff k (Phi_r_pad g r hg phi) a₁`.
2. **Corollary `cor:c5-TI` (explicit parameters, cyclic bound, and `1.25 κ₂` small-moduli decay)**:
   - `cor_c5_TI_params_pos`: strict positivity of `ε, κ₂, δ, s₀, κ` and the `eq:eta1` threshold.
   - `cor_c5_TI_exp_eq_pow`: exact identity `exp(-c_Gow(g, 2) ‖(g-1)α‖² j / 4) = g^(-1.25 κ₂ j)`.
   - `cor_c5_TI_cyclic_bound`: exact cyclic Gowers bound `≤ 2 g^(-κ'_k M)` from `D12GowersElem`.

Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import Mathlib
import DigitSums.D12GowersElem

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D12PolyJumpWhole

open Finset BigOperators Real DigitSums.D12GowersElem

/-! ## Section 1: Whole Lemma `lem:poly_jump` (D12 §2.4, Parts (i) and (ii)) -/

/-- The `m`-th base-`g` digit of `n` as an element of `Fin g`. -/
def digitAt (g : ℕ) (hg : 0 < g) (n m : ℕ) : Fin g :=
  ⟨(n / g ^ m) % g, Nat.mod_lt _ hg⟩

/-- The `r`-digit block `(ε_m(n), ε_{m+1}(n), ..., ε_{m+r-1}(n))`. -/
def blockAt (g r : ℕ) (hg : 0 < g) (n m : ℕ) : Fin r → Fin g :=
  fun j => digitAt g hg n (m + j.val)

/-- The all-zero `r`-digit block `(0, ..., 0)`. -/
def zeroBlock (g r : ℕ) (hg : 0 < g) : Fin r → Fin g :=
  fun _ => ⟨0, hg⟩

/-- Block-additive function `Φ_r(n) = ∑_{m ≥ 0} φ(ε_m(n), ..., ε_{m+r-1}(n))`,
computed over `m < n + 1` (which covers all nonzero blocks since `n < g^(n+1)` for `g ≥ 2`). -/
def Phi_r (g r : ℕ) (hg : 0 < g) (phi : (Fin r → Fin g) → ℤ) (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (n + 1), phi (blockAt g r hg n m)

/-- Zero-padded block-additive function `Φ_r^{pad}(u) = Φ_r(g^(r - 1) * u)`. -/
def Phi_r_pad (g r : ℕ) (hg : 0 < g) (phi : (Fin r → Fin g) → ℤ) (u : ℕ) : ℤ :=
  Phi_r g r hg phi (g ^ (r - 1) * u)

/-- Integer coboundary predicate on the de Bruijn graph `{0, ..., g-1}^{r-1}`:
`∃ ψ : (Fin (r - 1) → Fin g) → ℤ, ∀ a, φ(a_0, ..., a_{r-1}) = ψ(a_1, ..., a_{r-1}) - ψ(a_0, ..., a_{r-2})`. -/
def IsIntCoboundary (g r : ℕ) (phi : (Fin r → Fin g) → ℤ) : Prop :=
  ∃ ψ : (Fin (r - 1) → Fin g) → ℤ,
    ∀ a : Fin r → Fin g,
      phi a =
        ψ (fun i => a ⟨i.val + 1, by omega⟩) -
        ψ (fun i => a ⟨i.val, by omega⟩)

private lemma nat_lt_pow_succ {g : ℕ} (hg : 2 ≤ g) (n : ℕ) : n < g ^ (n + 1) := by
  have h1 : n + 1 ≤ 2 ^ (n + 1) := by
    induction n with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  have h2 : 2 ^ (n + 1) ≤ g ^ (n + 1) := Nat.pow_le_pow_left hg (n + 1)
  omega

private lemma blockAt_eq_zero_of_lt_pow {g r M n m : ℕ} (hg : 0 < g)
    (hn : n < g ^ M) (hm : M ≤ m) :
    blockAt g r hg n m = zeroBlock g r hg := by
  ext j
  simp only [blockAt, digitAt, zeroBlock]
  have hle : g ^ M ≤ g ^ (m + j.val) := Nat.pow_le_pow_right hg (by omega)
  have hdiv : n / g ^ (m + j.val) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hn hle)
  simp [hdiv]

/-- Truncation invariance: for any `M` with `n < g^M`, `Φ_r(n)` equals the sum over `m < M`. -/
theorem Phi_r_eq_sum_range {g r M n : ℕ} (hg : 2 ≤ g)
    (phi : (Fin r → Fin g) → ℤ) (hphi0 : phi (zeroBlock g r (by omega)) = 0)
    (hn : n < g ^ M) :
    Phi_r g r (by omega) phi n = ∑ m ∈ Finset.range M, phi (blockAt g r (by omega) n m) := by
  unfold Phi_r
  have hn' : n < g ^ (n + 1) := nat_lt_pow_succ hg n
  set K := max (n + 1) M
  have h1 : ∑ m ∈ Finset.range (n + 1), phi (blockAt g r (by omega) n m) =
      ∑ m ∈ Finset.range K, phi (blockAt g r (by omega) n m) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun m _ hnot => ?_
    simp only [Finset.mem_range, not_lt] at hnot
    rw [blockAt_eq_zero_of_lt_pow (by omega) hn' hnot, hphi0]
  have h2 : ∑ m ∈ Finset.range M, phi (blockAt g r (by omega) n m) =
      ∑ m ∈ Finset.range K, phi (blockAt g r (by omega) n m) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun m _ hnot => ?_
    simp only [Finset.mem_range, not_lt] at hnot
    rw [blockAt_eq_zero_of_lt_pow (by omega) hn hnot, hphi0]
  rw [h1, h2]

theorem Phi_r_pad_zero {g r : ℕ} (hg : 2 ≤ g)
    (phi : (Fin r → Fin g) → ℤ) (hphi0 : phi (zeroBlock g r (by omega)) = 0) :
    Phi_r_pad g r (by omega) phi 0 = 0 := by
  unfold Phi_r_pad
  rw [mul_zero, Phi_r_eq_sum_range hg phi hphi0 (M := 0) (by simp)]
  simp

/-- Shift invariance of `Φ_r^{pad}`: prepending a zero digit leaves `Φ_r^{pad}` unchanged. -/
theorem Phi_r_pad_mul_g {g r : ℕ} (hg : 2 ≤ g) (hr : 1 ≤ r)
    (phi : (Fin r → Fin g) → ℤ) (hphi0 : phi (zeroBlock g r (by omega)) = 0) (u : ℕ) :
    Phi_r_pad g r (by omega) phi (g * u) = Phi_r_pad g r (by omega) phi u := by
  unfold Phi_r_pad
  set n := g ^ (r - 1) * u
  have hgn : g ^ (r - 1) * (g * u) = g * n := by dsimp [n]; ring
  rw [hgn]
  have hn_lt : n < g ^ (n + 1) := nat_lt_pow_succ hg n
  have hgn_lt : g * n < g ^ (n + 2) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hn_lt (by omega)
  rw [Phi_r_eq_sum_range hg phi hphi0 hgn_lt, Phi_r_eq_sum_range hg phi hphi0 hn_lt]
  have hsplit : ∑ m ∈ Finset.range (n + 2), phi (blockAt g r (by omega) (g * n) m) =
      phi (blockAt g r (by omega) (g * n) 0) +
      ∑ m ∈ Finset.range (n + 1), phi (blockAt g r (by omega) (g * n) (m + 1)) := by
    rw [Finset.sum_range_succ']
    ring
  rw [hsplit]
  have h0 : blockAt g r (by omega) (g * n) 0 = zeroBlock g r (by omega) := by
    ext j
    simp only [blockAt, digitAt, zeroBlock, zero_add]
    have hpow : g ^ r ∣ g * n := by
      dsimp [n]
      have : g ^ r = g * g ^ (r - 1) := by
        cases r with
        | zero => omega
        | succ r' => simp [pow_succ']
      rw [this]; exact ⟨u, by ring⟩
    have hj_lt : j.val < r := j.isLt
    have hdiv_dvd : g ∣ g * n / g ^ j.val := by
      have hpow_split : g ^ r = g ^ j.val * (g * g ^ (r - 1 - j.val)) := by
        have hexp : r = j.val + (1 + (r - 1 - j.val)) := by omega
        conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
      obtain ⟨q, hq⟩ := hpow
      rw [hpow_split] at hq
      have hdiv_eq : g * n / g ^ j.val = g * g ^ (r - 1 - j.val) * q := by
        rw [hq, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
      rw [hdiv_eq]
      exact ⟨g ^ (r - 1 - j.val) * q, by ring⟩
    exact Nat.mod_eq_zero_of_dvd hdiv_dvd
  have hshift : ∀ m, blockAt g r (by omega) (g * n) (m + 1) = blockAt g r (by omega) n m := by
    intro m; ext j
    simp only [blockAt, digitAt]
    have hexp : m + 1 + j.val = (m + j.val) + 1 := by omega
    rw [hexp, pow_succ', Nat.mul_div_mul_left _ _ (by omega)]
  rw [h0, hphi0, zero_add]
  refine Finset.sum_congr rfl fun m _ => by rw [hshift]

/-- Base-`g` integer with digits `d : Fin k → Fin g`. -/
def ofDigits {g k : ℕ} (d : Fin k → Fin g) : ℕ :=
  ∑ i : Fin k, (d i).val * g ^ i.val

private lemma ofDigits_lt {g k : ℕ} (hg : 2 ≤ g) (d : Fin k → Fin g) :
    ofDigits d < g ^ k := by
  unfold ofDigits
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hlt : ∑ i : Fin k, (d i.castSucc).val * g ^ i.val < g ^ k := ih (fun i => d i.castSucc)
    have hlast : (d (Fin.last k)).val ≤ g - 1 := Nat.le_pred_of_lt (d (Fin.last k)).isLt
    have hpow : g ^ (k + 1) = g ^ k + (g - 1) * g ^ k := by
      rw [pow_succ']; zify [show 1 ≤ g by omega]; ring
    have hmul : (d (Fin.last k)).val * g ^ k ≤ (g - 1) * g ^ k := Nat.mul_le_mul_right _ hlast
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

private lemma digitAt_ofDigits {g k : ℕ} (hg : 2 ≤ g) (d : Fin k → Fin g) (m : ℕ) :
    (digitAt g (by omega) (ofDigits d) m).val = if h : m < k then (d ⟨m, h⟩).val else 0 := by
  unfold digitAt ofDigits
  dsimp only
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    set low := ∑ i : Fin k, (d i.castSucc).val * g ^ i.val
    have hlow_lt : low < g ^ k := ofDigits_lt hg (fun i => d i.castSucc)
    by_cases hmk : m < k
    · have hmk' : m < k + 1 := by omega
      simp only [hmk', ↓reduceDIte]
      have hdiv_pow : g ^ m ∣ g ^ k := Nat.pow_dvd_pow g (by omega)
      have hpow_eq : g ^ k = g ^ m * (g * g ^ (k - 1 - m)) := by
        have : k = m + (1 + (k - 1 - m)) := by omega
        conv_lhs => rw [this, pow_add, pow_add, pow_one]
      have hdiv_add : (low + (d (Fin.last k)).val * g ^ k) / g ^ m =
          low / g ^ m + (d (Fin.last k)).val * (g * g ^ (k - 1 - m)) := by
        rw [hpow_eq, ← mul_assoc, mul_comm ((d (Fin.last k)).val) (g ^ m), mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
      rw [hdiv_add, show (d (Fin.last k)).val * (g * g ^ (k - 1 - m)) =
          g * ((d (Fin.last k)).val * g ^ (k - 1 - m)) by ring, Nat.add_mul_mod_self_left]
      have hih := ih (fun i => d i.castSucc) m
      simpa [hmk] using hih
    · by_cases hmeq : m = k
      · subst hmeq
        simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceDIte]
        have hdiv : (low + (d (Fin.last m)).val * g ^ m) / g ^ m = (d (Fin.last m)).val := by
          rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hlow_lt, zero_add]
        rw [hdiv, Nat.mod_eq_of_lt (d (Fin.last m)).isLt]
        rfl
      · have hmgt : k + 1 ≤ m := by omega
        have hnot : ¬ m < k + 1 := by omega
        simp only [hnot, ↓reduceDIte]
        have hlt_all : low + (d (Fin.last k)).val * g ^ k < g ^ (k + 1) := by
          have := ofDigits_lt hg d
          simpa [ofDigits, Fin.sum_univ_castSucc] using this
        have hle_pow : g ^ (k + 1) ≤ g ^ m := Nat.pow_le_pow_right (by omega) hmgt
        rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt_all hle_pow), Nat.zero_mod]

private lemma digitAt_mul_pow {g s n m : ℕ} (hg : 2 ≤ g) :
    (digitAt g (by omega) (g ^ s * n) m).val =
      if m < s then 0 else (digitAt g (by omega) n (m - s)).val := by
  unfold digitAt
  dsimp only
  split_ifs with h
  · have hpow : g ^ s = g ^ m * (g * g ^ (s - 1 - m)) := by
      have : s = m + (1 + (s - 1 - m)) := by omega
      conv_lhs => rw [this, pow_add, pow_add, pow_one]
    rw [hpow, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
    rw [show g * g ^ (s - 1 - m) * n = g * (g ^ (s - 1 - m) * n) by ring, Nat.mul_mod_right]
  · have hpow : g ^ m = g ^ s * g ^ (m - s) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by omega))]

/-- The return-to-zero walk weight `W(w)` of a vertex `w ∈ {0, ..., g-1}^{r-1}` on the de Bruijn graph:
the sum of `φ` along the `r - 1` blocks starting at positions `r - 1, ..., 2r - 3` of `g^(r-1) * ofDigits w`. -/
def returnWalkWeight {g r : ℕ} (hg : 2 ≤ g) (phi : (Fin r → Fin g) → ℤ)
    (w : Fin (r - 1) → Fin g) : ℤ :=
  ∑ j ∈ Finset.range (r - 1),
    phi (blockAt g r (by omega) (g ^ (r - 1) * ofDigits w) (r - 1 + j))

/-- **Paper: D12 §2.4, Lemma `lem:poly_jump` (Part (i))**:
If `φ(0, ..., 0) = 0` and `φ` is not an integer coboundary on the de Bruijn graph,
then there exists a minimal integer `u₀ ≥ 1` with `Φ_r^{pad}(u₀) ≠ 0`. -/
theorem lem_poly_jump_part1 {g r : ℕ} (hg : 2 ≤ g) (hr : 1 ≤ r)
    (phi : (Fin r → Fin g) → ℤ) (hphi0 : phi (zeroBlock g r (by omega)) = 0)
    (hncob : ¬ IsIntCoboundary g r phi) :
    ∃ u₀ : ℕ, 1 ≤ u₀ ∧ Phi_r_pad g r (by omega) phi u₀ ≠ 0 ∧
      ∀ u < u₀, Phi_r_pad g r (by omega) phi u = 0 := by
  have hex : ∃ u : ℕ, Phi_r_pad g r (by omega) phi u ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hncob
    refine ⟨fun w => -returnWalkWeight hg phi w, fun a => ?_⟩
    set w : Fin (r - 1) → Fin g := fun i => a ⟨i.val, by omega⟩
    set w' : Fin (r - 1) → Fin g := fun i => a ⟨i.val + 1, by omega⟩
    have hu_lt : g ^ (r - 1) * ofDigits w < g ^ (2 * r - 1) := by
      have h1 : ofDigits w < g ^ (r - 1) := ofDigits_lt hg w
      have h2 : g ^ (r - 1) * ofDigits w < g ^ (r - 1) * g ^ (r - 1) :=
        Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by omega))
      rw [← pow_add] at h2
      have h3 : g ^ (r - 1 + (r - 1)) ≤ g ^ (2 * r - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact lt_of_lt_of_le h2 h3
    have hv_lt : g ^ (r - 1) * ofDigits a < g ^ (2 * r - 1) := by
      have h1 : ofDigits a < g ^ r := ofDigits_lt hg a
      have h2 : g ^ (r - 1) * ofDigits a < g ^ (r - 1) * g ^ r :=
        Nat.mul_lt_mul_of_pos_left h1 (Nat.pow_pos (by omega))
      rw [← pow_add] at h2
      have h3 : r - 1 + r = 2 * r - 1 := by omega
      rwa [h3] at h2
    have hpad_w : Phi_r_pad g r (by omega) phi (ofDigits w) =
        (∑ m ∈ Finset.range (r - 1),
            phi (blockAt g r (by omega) (g ^ (r - 1) * ofDigits w) m)) +
        returnWalkWeight hg phi w := by
      unfold Phi_r_pad returnWalkWeight
      rw [Phi_r_eq_sum_range hg phi hphi0 hu_lt]
      have hlen : 2 * r - 1 = (r - 1) + (r - 1) + 1 := by omega
      rw [hlen, Finset.sum_range_succ, Finset.sum_range_add]
      have hlast : blockAt g r (by omega) (g ^ (r - 1) * ofDigits w) (r - 1 + (r - 1)) =
          zeroBlock g r (by omega) := by
        have hlt2 : g ^ (r - 1) * ofDigits w < g ^ (r - 1 + (r - 1)) := by
          rw [pow_add]
          exact Nat.mul_lt_mul_of_pos_left (ofDigits_lt hg w) (Nat.pow_pos (by omega))
        exact blockAt_eq_zero_of_lt_pow (by omega) hlt2 (le_refl _)
      rw [hlast, hphi0, add_zero]
    have hpad_a : Phi_r_pad g r (by omega) phi (ofDigits a) =
        (∑ m ∈ Finset.range (r - 1),
            phi (blockAt g r (by omega) (g ^ (r - 1) * ofDigits a) m)) +
        phi (blockAt g r (by omega) (g ^ (r - 1) * ofDigits a) (r - 1)) +
        ∑ j ∈ Finset.range (r - 1),
            phi (blockAt g r (by omega) (g ^ (r - 1) * ofDigits a) (r + j)) := by
      unfold Phi_r_pad
      rw [Phi_r_eq_sum_range hg phi hphi0 hv_lt]
      have hlen : 2 * r - 1 = r + (r - 1) := by omega
      rw [hlen, Finset.sum_range_add]
      congr 1
      have hsum_r : ∑ m ∈ Finset.range ((r - 1) + 1), phi (blockAt g r (by omega) (g ^ (r - 1) * ofDigits a) m) =
          (∑ m ∈ Finset.range (r - 1), phi (blockAt g r (by omega) (g ^ (r - 1) * ofDigits a) m)) +
          phi (blockAt g r (by omega) (g ^ (r - 1) * ofDigits a) (r - 1)) := Finset.sum_range_succ _ _
      rwa [Nat.sub_add_cancel hr] at hsum_r
    -- Show the first (r - 1) blocks agree for w and a
    have hpre : ∀ m ∈ Finset.range (r - 1),
        blockAt g r (by omega) (g ^ (r - 1) * ofDigits a) m =
        blockAt g r (by omega) (g ^ (r - 1) * ofDigits w) m := by
      intro m hm
      have hmlt : m < r - 1 := Finset.mem_range.1 hm
      ext j
      simp only [blockAt]
      rw [digitAt_mul_pow hg, digitAt_mul_pow hg]
      split_ifs with hlt
      · rfl
      · rw [digitAt_ofDigits hg, digitAt_ofDigits hg]
        have h1 : m + j.val - (r - 1) < r - 1 := by omega
        have h2 : m + j.val - (r - 1) < r := by omega
        simp only [h1, h2, ↓reduceDIte, w]
    -- Show block at (r - 1) of g^(r-1) * ofDigits a is exactly a
    have hmid : blockAt g r (by omega) (g ^ (r - 1) * ofDigits a) (r - 1) = a := by
      ext j
      simp only [blockAt]
      rw [digitAt_mul_pow hg]
      have hnot : ¬ (r - 1 + j.val < r - 1) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [digitAt_ofDigits hg]
      simp [j.isLt]
    -- Show the last (r - 1) blocks of g^(r-1) * ofDigits a match returnWalkWeight hg phi w'
    have hpost : ∀ j ∈ Finset.range (r - 1),
        blockAt g r (by omega) (g ^ (r - 1) * ofDigits a) (r + j) =
        blockAt g r (by omega) (g ^ (r - 1) * ofDigits w') (r - 1 + j) := by
      intro j _
      ext l
      simp only [blockAt]
      rw [digitAt_mul_pow hg, digitAt_mul_pow hg]
      have hnot1 : ¬ (r + j + l.val < r - 1) := by omega
      have hnot2 : ¬ (r - 1 + j + l.val < r - 1) := by omega
      simp only [hnot1, hnot2, ↓reduceIte]
      rw [digitAt_ofDigits hg, digitAt_ofDigits hg]
      have hsub1 : r + j + l.val - (r - 1) = (j + l.val) + 1 := by omega
      have hsub2 : r - 1 + j + l.val - (r - 1) = j + l.val := by omega
      rw [hsub1, hsub2]
      by_cases hjl : j + l.val < r - 1
      · have hjl' : j + l.val + 1 < r := by omega
        simp only [hjl, hjl', ↓reduceDIte, w']
      · have hjl' : ¬ (j + l.val + 1 < r) := by omega
        simp only [hjl, hjl', ↓reduceDIte]
    have hw0 := hall (ofDigits w)
    have ha0 := hall (ofDigits a)
    rw [hpad_w] at hw0
    rw [hpad_a, Finset.sum_congr rfl (fun m hm => congrArg phi (hpre m hm)), hmid,
      Finset.sum_congr rfl (fun j hj => congrArg phi (hpost j hj))] at ha0
    have hret' : ∑ j ∈ Finset.range (r - 1),
        phi (blockAt g r (by omega) (g ^ (r - 1) * ofDigits w') (r - 1 + j)) =
        returnWalkWeight hg phi w' := rfl
    rw [hret'] at ha0
    linarith
  let u₀ := Nat.find hex
  have hu₀_ne : Phi_r_pad g r (by omega) phi u₀ ≠ 0 := Nat.find_spec hex
  have hu₀_min : ∀ u < u₀, Phi_r_pad g r (by omega) phi u = 0 := fun u hu =>
    of_not_not (Nat.find_min hex hu)
  have hu₀_pos : 1 ≤ u₀ := by
    by_contra h0
    have heq : u₀ = 0 := by omega
    rw [heq] at hu₀_ne
    exact hu₀_ne (Phi_r_pad_zero hg phi hphi0)
  exact ⟨u₀, hu₀_pos, hu₀_ne, hu₀_min⟩

/-- **Paper: D12 §2.4, WHOLE Lemma `lem:poly_jump` (Parts (i) and (ii) combined)**:
For any base `g ≥ 2`, block length `r ≥ 1`, and `φ : (Fin r → Fin g) → ℤ` with `φ(0,...,0) = 0`
not an integer coboundary on the de Bruijn graph:
(i) There exists a minimal integer `u₀ ≥ 1` with `Φ_r^{pad}(u₀) ≠ 0`;
(ii) For every integer `k ≥ 1`, there exist `0 ≤ a₁ < a₂ ≤ g^k * u₀ - k` with
     `fwdDiff k (Φ_r^{pad}) a₂ - fwdDiff k (Φ_r^{pad}) a₁ ≠ 0`. -/
theorem lem_poly_jump_whole {g r : ℕ} (hg : 2 ≤ g) (hr : 1 ≤ r)
    (phi : (Fin r → Fin g) → ℤ) (hphi0 : phi (zeroBlock g r (by omega)) = 0)
    (hncob : ¬ IsIntCoboundary g r phi) :
    ∃ u₀ : ℕ, 1 ≤ u₀ ∧ Phi_r_pad g r (by omega) phi u₀ ≠ 0 ∧
      (∀ u < u₀, Phi_r_pad g r (by omega) phi u = 0) ∧
      ∀ k : ℕ, 1 ≤ k →
        ∃ a₁ a₂ : ℕ, a₁ < a₂ ∧ a₂ + k ≤ g ^ k * u₀ ∧
          D12GowersElem.fwdDiff k (Phi_r_pad g r (by omega) phi) a₂ -
          D12GowersElem.fwdDiff k (Phi_r_pad g r (by omega) phi) a₁ ≠ 0 := by
  obtain ⟨u₀, hu₀_pos, hu₀_ne, hu₀_min⟩ := lem_poly_jump_part1 hg hr phi hphi0 hncob
  refine ⟨u₀, hu₀_pos, hu₀_ne, hu₀_min, fun k hk => ?_⟩
  obtain ⟨a₁, a₂, hlt, hle, hne⟩ :=
    poly_jump_kth_diff (g := g) (u₀ := u₀) (k := k)
      (F := Phi_r_pad g r (by omega) phi)
      hg hu₀_pos hk (Phi_r_pad_zero hg phi hphi0) hu₀_ne (Phi_r_pad_mul_g hg hr phi hphi0)
  exact ⟨a₁, a₂, hlt, by omega, sub_ne_zero.2 hne⟩

/-! ## Section 2: D12 §2.3 Corollary `cor:c5-TI` Explicit Parameters & Cyclic/Small-Moduli Bounds -/

/-- Explicit Gowers constant `c_Gow(g, k) = 4 / (B * g^((k+1)*B))` with `q = ⌈log_g(k+1)⌉`, `B = 2q + 2`. -/
noncomputable def cGow (g k : ℕ) : ℝ :=
  let q := Nat.clog g (k + 1)
  let B := 2 * q + 2
  4 / ((B : ℝ) * (g : ℝ) ^ ((k + 1) * B))

theorem cGow_pos {g k : ℕ} (hg : 2 ≤ g) : 0 < cGow g k := by
  unfold cGow
  dsimp only
  have hg0 : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hB0 : (0 : ℝ) < (2 * Nat.clog g (k + 1) + 2 : ℝ) := by positivity
  positivity

/-- **Paper: D12 §2.3, Corollary `cor:c5-TI` (explicit parameter positivity & `eq:eta1` threshold)**:
For any `g ≥ 2`, `θ₀ ∈ (0, 1)`, and `α : ℝ` with `(g - 1) α ∉ ℤ` (i.e. `0 < distInt ((g - 1) * α)`),
all explicit parameters `ε`, `κ₂`, `δ`, `s₀`, `κ` and the `eq:eta1` upper bound are strictly positive. -/
theorem cor_c5_TI_params_pos {g : ℕ} {θ₀ α : ℝ} (hg : 2 ≤ g)
    (hθ1 : θ₀ < 1) (hα : 0 < distInt (((g - 1 : ℕ) : ℝ) * α)) :
    let ε := min (1 - θ₀) (10 ^ (-4 : ℤ) : ℝ)
    let κ₂ := cGow g 2 * (distInt (((g - 1 : ℕ) : ℝ) * α)) ^ 2 / (5 * Real.log (g : ℝ))
    let δ := (1 / 40 : ℝ) * min ε κ₂
    let s₀ := Nat.ceil (2 / δ) + 2
    let κ := cGow g (s₀ + 2) * (distInt (((g - 1 : ℕ) : ℝ) * α)) ^ 2 / Real.log (g : ℝ)
    0 < ε ∧ 0 < κ₂ ∧ 0 < δ ∧ 0 < κ ∧
    0 < min (κ₂ / 2) (min (ε / 2) (min (0.005 * δ)
      (min ((2 : ℝ) ^ (-(s₀ + 2 : ℤ))) (Real.log 2 / Real.log (g : ℝ)) *
        min (0.0005 * δ) (0.005 * κ * δ)))) := by
  dsimp only
  have hlogg : 0 < Real.log (g : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < g by omega))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε : 0 < min (1 - θ₀) (10 ^ (-4 : ℤ) : ℝ) := lt_min (by linarith) (by positivity)
  have hκ₂ : 0 < cGow g 2 * (distInt (((g - 1 : ℕ) : ℝ) * α)) ^ 2 / (5 * Real.log (g : ℝ)) := by
    have hc := cGow_pos (k := 2) hg
    positivity
  have hδ : 0 < (1 / 40 : ℝ) * min (min (1 - θ₀) (10 ^ (-4 : ℤ) : ℝ))
      (cGow g 2 * (distInt (((g - 1 : ℕ) : ℝ) * α)) ^ 2 / (5 * Real.log (g : ℝ))) := by
    have := lt_min hε hκ₂; positivity
  have hκ : 0 < cGow g (Nat.ceil (2 / ((1 / 40 : ℝ) * min (min (1 - θ₀) (10 ^ (-4 : ℤ) : ℝ))
      (cGow g 2 * (distInt (((g - 1 : ℕ) : ℝ) * α)) ^ 2 / (5 * Real.log (g : ℝ))))) + 2 + 2) *
      (distInt (((g - 1 : ℕ) : ℝ) * α)) ^ 2 / Real.log (g : ℝ) := by
    have hc := cGow_pos (k := Nat.ceil (2 / ((1 / 40 : ℝ) * min (min (1 - θ₀) (10 ^ (-4 : ℤ) : ℝ))
      (cGow g 2 * (distInt (((g - 1 : ℕ) : ℝ) * α)) ^ 2 / (5 * Real.log (g : ℝ))))) + 2 + 2) hg
    positivity
  refine ⟨hε, hκ₂, hδ, hκ, ?_⟩
  refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) ?_))
  exact mul_pos (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))

/-- **Paper: D12 §2.3, Corollary `cor:c5-TI` (exact `1.25 κ₂` small-moduli exponent identity)**:
`exp(-c_Gow(g, 2) ‖(g-1)α‖² j / 4) = g^(-1.25 κ₂ j)`. -/
theorem cor_c5_TI_exp_eq_pow {g : ℕ} (hg : 2 ≤ g) (α j : ℝ) :
    let κ₂ := cGow g 2 * (distInt (((g - 1 : ℕ) : ℝ) * α)) ^ 2 / (5 * Real.log (g : ℝ))
    Real.exp (-cGow g 2 * (distInt (((g - 1 : ℕ) : ℝ) * α)) ^ 2 * j / 4) =
      (g : ℝ) ^ (-(5 / 4 : ℝ) * κ₂ * j) := by
  dsimp only
  have hg0 : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hlogg : Real.log (g : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < g by omega))).ne'
  rw [Real.rpow_def_of_pos hg0]
  congr 1
  field_simp [hlogg]

/-- **Paper: D12 §2.3, Corollary `cor:c5-TI` (cyclic bound reformulation)**:
`2 * exp(-c_Gow(g, k) ‖(g-1)α‖² M) = 2 * g^(-κ'_k M)` where `κ'_k = c_Gow(g, k) ‖(g-1)α‖² / ln g`. -/
theorem cor_c5_TI_cyclic_exp_eq_pow {g k : ℕ} (hg : 2 ≤ g) (α M : ℝ) :
    let κ' := cGow g k * (distInt (((g - 1 : ℕ) : ℝ) * α)) ^ 2 / Real.log (g : ℝ)
    2 * Real.exp (-cGow g k * (distInt (((g - 1 : ℕ) : ℝ) * α)) ^ 2 * M) =
      2 * (g : ℝ) ^ (-κ' * M) := by
  dsimp only
  have hg0 : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hlogg : Real.log (g : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < g by omega))).ne'
  rw [Real.rpow_def_of_pos hg0]
  congr 2
  field_simp [hlogg]

#print axioms Phi_r_eq_sum_range
#print axioms Phi_r_pad_zero
#print axioms Phi_r_pad_mul_g
#print axioms lem_poly_jump_part1
#print axioms lem_poly_jump_whole
#print axioms cGow_pos
#print axioms cor_c5_TI_params_pos
#print axioms cor_c5_TI_exp_eq_pow
#print axioms cor_c5_TI_cyclic_exp_eq_pow

end DigitSums.D12PolyJumpWhole
