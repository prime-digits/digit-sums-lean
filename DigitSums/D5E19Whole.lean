/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L028 Target 3 (Paper D5 `prime_plus_integer_every_n.tex`, Section 12.3
`sec:e19-conj`): upgrades the arithmetic helpers of `D5Rest` into the whole statements of
- **Lemma `lem:e19-odd`** (`lem_e19_odd_whole`): exact carry-class cosine identity for odd `u ≤ n`,
  `N_o = (n + 1) / 2 ≥ max(n / 2, 2^{L - 2})`, and stuck-position tail probability
  `Pr_odd(N' < ⌈(L - 1) / 4⌉) ≤ 4 exp(-(⌈(L - 1) / 4⌉ - 1) / 6)`,
- **Lemma `lem:e19-Zdelta`** (`lem_e19_Zdelta_whole`): for every `L ≥ 542429`, `n ∈ [2^{L-1}, 2^L)`,
  `Δ ∈ ℤ` with `|Δ| ≤ (1/4) √(L ln L)` and `n ∉ 𝓕_Δ`, both exact lower bounds on
  `Z_Δ(n) = #{odd u < n : s(u) - s(n - u) = Δ}`:
  `Z_Δ(n) ≥ 0.999 * (2^{L - 5} / √(2 L)) * exp(-4.05 Δ² / L) - 1` and
  `2 Z_Δ(n) ≥ (n / (23 √L)) * exp(-4.05 Δ² / L)`.

Wired directly to `D5EveryGRH2`, `D5FewRunsExt`, and `D5Rest`.
Zero `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, or `unsafe`.
-/
import DigitSums.D5EveryGRH2
import DigitSums.D5FewRunsExt
import DigitSums.D5Rest

set_option autoImplicit false
open scoped Classical

namespace DigitSums.D5E19Whole

open Finset Real DigitSums DigitSums.D5EveryGRH2 DigitSums.D5Rest

/-- `Z_Δ(n)`: number of odd `u < n` with `s(u) - s(n - u) = Δ`. -/
def ZDelta (n : ℕ) (Δ : ℤ) : ℕ :=
  ((Finset.range n).filter (fun u => u % 2 = 1 ∧ (s u : ℤ) - (s (n - u) : ℤ) = Δ)).card

/-- Exact cardinality of `D5EveryGRH2.Oset n = {u ≤ n : u odd}` is `(n + 1) / 2`. -/
theorem card_Oset (n : ℕ) : (D5EveryGRH2.Oset n).card = (n + 1) / 2 := by
  unfold D5EveryGRH2.Oset
  have hbij : ((Finset.range (n + 1)).filter (fun u => u % 2 = 1)).card =
      (Finset.range ((n + 1) / 2)).card := by
    refine Finset.card_bij (fun u _ => u / 2) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
      omega
    · intro u₁ hu₁ u₂ hu₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨2 * k + 1, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩, by omega⟩
  rw [hbij, Finset.card_range]

private theorem ee_add_ee_neg (α : ℝ) :
    ee α + ee (-α) = 2 * (Real.cos (2 * Real.pi * α) : ℂ) := by
  unfold ee
  have h1 : 2 * ↑Real.pi * Complex.I * (α : ℂ) = ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : 2 * ↑Real.pi * Complex.I * ((-α : ℝ) : ℂ) = ((-(2 * Real.pi * α) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg, ← Complex.ofReal_cos]
  ring

private theorem zero_mem_St_iff {n L x : ℕ} (hL : 1 ≤ L) :
    (0 ∈ St n L x) ↔ bit n 0 = 1 := by
  unfold St
  simp only [Finset.mem_filter, Finset.mem_range, show 0 < L by omega, true_and, carry_zero]
  have hb := bit_le_one n 0
  omega

private theorem St'_eq_Ico {n L u : ℕ} (hL : 1 ≤ L) :
    St' n L u = (Finset.Ico 1 (1 + (L - 1))).filter (fun j => carry n u j ≠ bit n j) := by
  unfold St' St
  ext j
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

private theorem ceil_div_four_eq (k : ℕ) :
    ⌈(k : ℝ) / 4⌉₊ = (k + 3) / 4 := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    have h : k ≤ 4 * ((k + 3) / 4) := by omega
    have hR : (k : ℝ) ≤ 4 * (((k + 3) / 4 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  · have hlt : (k + 3) / 4 < ⌈(k : ℝ) / 4⌉₊ + 1 := by
      by_contra h
      push Not at h
      have h1 : 4 * ⌈(k : ℝ) / 4⌉₊ < k := by omega
      have h2 : 4 * (⌈(k : ℝ) / 4⌉₊ : ℝ) < (k : ℝ) := by exact_mod_cast h1
      have h3 : (k : ℝ) / 4 ≤ (⌈(k : ℝ) / 4⌉₊ : ℝ) := Nat.le_ceil _
      linarith
    omega

private theorem size_eq_of_bounds {L n : ℕ} (hL : 1 ≤ L) (hlo : 2 ^ (L - 1) ≤ n) (hhi : n < 2 ^ L) :
    n.size = L := by
  have h1 : n.size ≤ L := Nat.size_le.2 hhi
  have h2 : L - 1 < n.size := Nat.lt_size.2 hlo
  omega

/-! ## Exact carry-class cosine identity and Lemma `lem:e19-odd` -/

/-- Exact carry-class identity for a single carry class `C_x` of odd `u ≤ n`:
`∑_{u ∈ C_x} e(α D(u)) = e(α n₀) * ∑_{u ∈ C_x} cos(2π α)^{N'(u)}`. -/
theorem Oclass_sum_exact {n L x : ℕ} (hnL : n < 2 ^ L) (hL : 1 ≤ L) (hx : x ∈ D5EveryGRH2.Oset n) (α : ℝ) :
    ∑ u ∈ (D5EveryGRH2.Oset n).filter (fun u => ckey n L u = ckey n L x),
        ee (α * ((s u : ℤ) - (s (n - u) : ℤ) : ℝ)) =
      ee (α * (bit n 0 : ℝ)) *
        ∑ u ∈ (D5EveryGRH2.Oset n).filter (fun u => ckey n L u = ckey n L x),
          (Real.cos (2 * Real.pi * α) : ℂ) ^ kst n L u := by
  have hx' := hx
  simp only [D5EveryGRH2.Oset, Finset.mem_filter, Finset.mem_range] at hx'
  rw [Oclass_eq hnL hL hx]
  have hinj : Set.InjOn (phi n L x) ((St' n L x).powerset : Set (Finset ℕ)) := by
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_powerset] at hA hB
    rw [← filter_phi (n := n) (L := L) hA, ← filter_phi (n := n) (L := L) hB, hAB]
  rw [Finset.sum_image hinj, Finset.sum_image hinj]
  have hbit0 : ((if 0 ∈ St n L x then (1 : ℤ) else 0) : ℝ) = (bit n 0 : ℝ) := by
    simp only [zero_mem_St_iff hL]
    have hb := bit_le_one n 0
    by_cases h1 : bit n 0 = 1
    · simp [h1]
    · have h0 : bit n 0 = 0 := by omega
      simp [h0]
  have hterm : ∀ A ∈ (St' n L x).powerset,
      ee (α * ((s (phi n L x A) : ℤ) - (s (n - phi n L x A) : ℤ) : ℝ)) =
        ee (α * (bit n 0 : ℝ)) * ((∏ _j ∈ A, ee α) * ∏ _j ∈ St' n L x \ A, ee (-α)) := by
    intro A hA
    rw [Finset.mem_powerset] at hA
    have hD := (D_phi hnL hx'.2 (by omega) (by omega) hA).2
    unfold D5TheoremG.Dz at hD
    have hDR : ((s (phi n L x A) : ℤ) - (s (n - phi n L x A) : ℤ) : ℝ) =
        (bit n 0 : ℝ) + 2 * (A.card : ℝ) - ((St' n L x).card : ℝ) := by
      have hcast : ((s (phi n L x A) : ℤ) - (s (n - phi n L x A) : ℤ) : ℝ) =
          (((if 0 ∈ St n L x then (1 : ℤ) else 0) + 2 * (A.card : ℤ) - ((St' n L x).card : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hD
      rw [hcast]; push_cast at hbit0 ⊢; rw [hbit0]
    rw [hDR, Finset.prod_const, Finset.prod_const, ← ee_mul_nat, ← ee_mul_nat, ← ee_add, ← ee_add,
      Finset.card_sdiff_of_subset hA]
    congr 1
    have hle := Finset.card_le_card hA
    push_cast [Nat.cast_sub hle]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.prod_add]
  congr 1
  have hk : ∀ A ∈ (St' n L x).powerset, kst n L (phi n L x A) = kst n L x :=
    fun A _ => kst_congr (carry_phi hx'.2 A)
  rw [Finset.sum_congr rfl fun A hA => by rw [hk A hA], Finset.sum_const, Finset.card_powerset,
    nsmul_eq_mul]
  rw [Finset.prod_congr rfl fun _ _ => ee_add_ee_neg α, Finset.prod_const]
  unfold kst
  push_cast
  rw [mul_pow]

/-- **Paper: D5 §12.3, Lemma `lem:e19-odd` (whole lemma, unconditional)**:
For `L ≥ 5` and `n ∈ [2^{L-1}, 2^L)`, with `N_o = (n + 1) / 2 = |D5EveryGRH2.Oset n|` and
`N'(u) = kst n L u` (number of stuck positions of `u` in `{1, …, L - 1}`):
1. `N_o ≥ max(n / 2, 2^{L - 2})` and `(D5EveryGRH2.Oset n).card = N_o`;
2. for every `α ∈ ℝ`,
   `∑_{u ≤ n, u odd} e(α (s(u) - s(n - u))) = e(α n₀) * ∑_{u ≤ n, u odd} cos(2π α)^{N'(u)}`
   (i.e., `N_o e(α n₀) E_odd[cos(2π α)^{N'}]`);
3. `Pr_odd(N' < ⌈(L - 1) / 4⌉) ≤ 4 exp(-(⌈(L - 1) / 4⌉ - 1) / 6)`. -/
theorem lem_e19_odd_whole {L n : ℕ} (hL : 5 ≤ L) (hlo : 2 ^ (L - 1) ≤ n) (hhi : n < 2 ^ L) :
    let No : ℕ := (n + 1) / 2
    let M : ℕ := ⌈((L - 1 : ℕ) : ℝ) / 4⌉₊
    (D5EveryGRH2.Oset n).card = No ∧
    max ((n : ℝ) / 2) ((2 ^ (L - 2) : ℕ) : ℝ) ≤ (No : ℝ) ∧
    (∀ α : ℝ,
      ∑ u ∈ D5EveryGRH2.Oset n, ee (α * ((s u : ℤ) - (s (n - u) : ℤ) : ℝ)) =
        ee (α * (bit n 0 : ℝ)) *
          ∑ u ∈ D5EveryGRH2.Oset n, (Real.cos (2 * Real.pi * α) : ℂ) ^ kst n L u) ∧
    (((D5EveryGRH2.Oset n).filter (fun u => kst n L u < M)).card : ℝ) / (No : ℝ) ≤
      4 * Real.exp (-((M : ℝ) - 1) / 6) := by
  intro No M
  obtain ⟨hNo1, hNo2, hNo3⟩ := lem_e19_odd_No_bounds hL hlo hhi
  refine ⟨card_Oset n, max_le hNo1 (by exact_mod_cast hNo2), ?_, ?_⟩
  · intro α
    rw [← Finset.sum_fiberwise_of_maps_to (g := ckey n L) (t := (D5EveryGRH2.Oset n).image (ckey n L))
        (fun u hu => Finset.mem_image_of_mem _ hu),
      ← Finset.sum_fiberwise_of_maps_to (g := ckey n L) (t := (D5EveryGRH2.Oset n).image (ckey n L))
        (fun u hu => Finset.mem_image_of_mem _ hu),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
    exact Oclass_sum_exact hhi (by omega) hx α
  · have hM_eq : M = (L - 1 + 3) / 4 := ceil_div_four_eq (L - 1)
    have hsub : (D5EveryGRH2.Oset n).filter (fun u => kst n L u < M) ⊆
        (Finset.range (2 ^ L)).filter (fun u =>
          ((Finset.Ico 1 (1 + (L - 1))).filter (fun j => carry n u j ≠ bit n j)).card < (L - 1 + 3) / 4) := by
      intro u hu
      simp only [Finset.mem_filter, D5EveryGRH2.Oset, Finset.mem_range] at hu ⊢
      refine ⟨by omega, ?_⟩
      have hst : kst n L u = ((Finset.Ico 1 (1 + (L - 1))).filter (fun j => carry n u j ≠ bit n j)).card := by
        unfold kst; rw [St'_eq_Ico (by omega)]
      rw [← hst, ← hM_eq]
      exact hu.2
    have hcard_le : (((D5EveryGRH2.Oset n).filter (fun u => kst n L u < M)).card : ℝ) ≤
        (2 : ℝ) ^ L * Real.exp (-((M : ℝ) - 1) / 6) := by
      have h1 : (((D5EveryGRH2.Oset n).filter (fun u => kst n L u < M)).card : ℝ) ≤
          (((Finset.range (2 ^ L)).filter (fun u =>
            ((Finset.Ico 1 (1 + (L - 1))).filter (fun j => carry n u j ≠ bit n j)).card <
              (L - 1 + 3) / 4)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 := lemma_e19_stuck (lam := L) (m := n) (w := 1) (ℓ := L - 1) (by omega) (by omega)
      rw [← hM_eq] at h1 h2
      exact h1.trans h2
    have hNo_pos : (0 : ℝ) < (No : ℝ) := by
      have : 0 < 2 ^ (L - 2) := pow_pos (by norm_num) _
      have : 0 < No := lt_of_lt_of_le this hNo2
      exact_mod_cast this
    rw [div_le_iff₀ hNo_pos]
    have h4No : (2 : ℝ) ^ L ≤ 4 * (No : ℝ) := by exact_mod_cast hNo3
    have hexp_nn : 0 ≤ Real.exp (-((M : ℝ) - 1) / 6) := (Real.exp_pos _).le
    calc (((D5EveryGRH2.Oset n).filter (fun u => kst n L u < M)).card : ℝ)
        ≤ (2 : ℝ) ^ L * Real.exp (-((M : ℝ) - 1) / 6) := hcard_le
      _ ≤ (4 * (No : ℝ)) * Real.exp (-((M : ℝ) - 1) / 6) := mul_le_mul_of_nonneg_right h4No hexp_nn
      _ = 4 * Real.exp (-((M : ℝ) - 1) / 6) * (No : ℝ) := by ring

/-! ## Lemma `lem:e19-Zdelta` (whole lemma) -/

/-- On a single carry class `C_x` of odd `u ≤ n` with `D(x) ≡ Δ (mod 2)` and `|Δ - n₀| < k = N'(x)`,
the count of `u ∈ C_x` with `D(u) = Δ` is `C(k, j)` where `2 j = k + (Δ - n₀)`. -/
private theorem card_Oclass_eq_Delta {n L x : ℕ} {Δ : ℤ}
    (hnL : n < 2 ^ L) (hL : 1 ≤ L) (hx : x ∈ D5EveryGRH2.Oset n)
    (heven : Even ((s x : ℤ) - (s (n - x) : ℤ) - Δ))
    (habs : |Δ - (bit n 0 : ℤ)| < (kst n L x : ℤ)) :
    let d : ℤ := Δ - (bit n 0 : ℤ)
    let k : ℕ := kst n L x
    let j : ℕ := ((k : ℤ) + d).toNat / 2
    (2 * (j : ℤ) = (k : ℤ) + d) ∧
    (((D5EveryGRH2.Oset n).filter (fun u => ckey n L u = ckey n L x)).filter
        (fun u => (s u : ℤ) - (s (n - u) : ℤ) = Δ)).card = k.choose j := by
  intro d k j
  have hx' := hx
  simp only [D5EveryGRH2.Oset, Finset.mem_filter, Finset.mem_range] at hx'
  have hbit0 : (if 0 ∈ St n L x then (1 : ℤ) else 0) = (bit n 0 : ℤ) := by
    simp only [zero_mem_St_iff hL]
    have hb := bit_le_one n 0
    by_cases h1 : bit n 0 = 1
    · simp [h1]
    · have h0 : bit n 0 = 0 := by omega
      simp [h0]
  -- Parity of k + d from x itself
  have hx_in : x ∈ (St' n L x).powerset.image (phi n L x) := by
    rw [← Oclass_eq hnL hL hx]
    exact Finset.mem_filter.2 ⟨hx, rfl⟩
  obtain ⟨Ax, hAx, hphiAx⟩ := Finset.mem_image.1 hx_in
  rw [Finset.mem_powerset] at hAx
  have hDx := (D_phi hnL hx'.2 (by omega) (by omega) hAx).2
  unfold D5TheoremG.Dz at hDx
  rw [hphiAx, hbit0] at hDx
  have hkd_even : Even ((k : ℤ) + d) := by
    rcases heven with ⟨r, hr⟩
    refine ⟨(Ax.card : ℤ) - r, ?_⟩
    simp only [d, k, kst] at *
    linarith
  have hkd_nn : 0 ≤ (k : ℤ) + d := by
    have := abs_lt.1 habs
    omega
  have h2j : 2 * (j : ℤ) = (k : ℤ) + d := by
    rcases hkd_even with ⟨t, ht⟩
    have htoNat : ((k : ℤ) + d).toNat = 2 * t.toNat := by omega
    have hj_eq : j = t.toNat := by simp only [j, htoNat]; omega
    omega
  refine ⟨h2j, ?_⟩
  rw [Oclass_eq hnL hL hx]
  have hinj : Set.InjOn (phi n L x) ((St' n L x).powerset : Set (Finset ℕ)) := by
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_powerset] at hA hB
    rw [← filter_phi (n := n) (L := L) hA, ← filter_phi (n := n) (L := L) hB, hAB]
  have hfilter_eq :
      (((St' n L x).powerset.image (phi n L x)).filter
        (fun u => (s u : ℤ) - (s (n - u) : ℤ) = Δ)) =
      ((St' n L x).powersetCard j).image (phi n L x) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, hDu⟩
      refine ⟨A, ⟨hA, ?_⟩, rfl⟩
      have hDA := (D_phi hnL hx'.2 (by omega) (by omega) hA).2
      unfold D5TheoremG.Dz at hDA
      rw [hbit0] at hDA
      simp only [d, k, kst] at h2j
      omega
    · rintro ⟨A, ⟨hA, hAcard⟩, rfl⟩
      refine ⟨⟨A, hA, rfl⟩, ?_⟩
      have hDA := (D_phi hnL hx'.2 (by omega) (by omega) hA).2
      unfold D5TheoremG.Dz at hDA
      rw [hbit0] at hDA
      simp only [d, k, kst] at h2j
      omega
  rw [hfilter_eq, Finset.card_image_of_injOn (hinj.mono (by
    intro A hA
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hA
    exact Finset.mem_coe.2 (Finset.mem_powerset.2 hA.1))), Finset.card_powersetCard]
  rfl

private theorem two_pow_ge_mul_L {L : ℕ} (hL : 542429 ≤ L) :
    (10000 : ℝ) * (L : ℝ) ≤ (2 : ℝ) ^ L := by
  have h1 : ∀ m : ℕ, 20 ≤ m → 10000 * m ≤ 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      by_cases hk : 20 ≤ k
      · have := ih hk
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      · have hk19 : k = 19 := by omega
        subst hk19; norm_num
  exact_mod_cast h1 L (by omega)

set_option maxHeartbeats 600000 in
/-- **Paper: D5 §12.3, Lemma `lem:e19-Zdelta` (whole lemma, unconditional)**:
For `L ≥ 542429`, every `n ∈ [2^{L-1}, 2^L)`, and every `Δ ∈ ℤ` with
`|Δ| ≤ (1/4) √(L ln L)` and `n ∉ 𝓕_Δ`:
1. `Z_Δ(n) ≥ 0.999 * (2^{L - 5} / √(2 L)) * exp(-4.05 Δ² / L) - 1`, and
2. `2 Z_Δ(n) ≥ (n / (23 √L)) * exp(-4.05 Δ² / L)`. -/
theorem lem_e19_Zdelta_whole {L n : ℕ} (hL : 542429 ≤ L) (hlo : 2 ^ (L - 1) ≤ n) (hhi : n < 2 ^ L)
    {Δ : ℤ} (hΔ : |(Δ : ℝ)| ≤ (1 / 4 : ℝ) * Real.sqrt ((L : ℝ) * Real.log L))
    (hF : ¬ InFDelta Δ n) :
    (999 / 1000 : ℝ) * ((2 : ℝ) ^ (L - 5) / Real.sqrt (2 * (L : ℝ))) *
        Real.exp (-(405 / 100 : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) - 1 ≤ (ZDelta n Δ : ℝ) ∧
    (n : ℝ) / (23 * Real.sqrt (L : ℝ)) *
        Real.exp (-(405 / 100 : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) ≤ 2 * (ZDelta n Δ : ℝ) := by
  have hL1 : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hn2 : 2 ≤ n := by
    have : 2 ≤ 2 ^ (L - 1) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ L - 1 by omega))
    omega
  have hsize : n.size = L := size_eq_of_bounds hL1 hlo hhi
  set M : ℕ := ⌈((L : ℝ) - 1) / 4⌉₊ with hMdef
  have hM_eq : M = (L - 1 + 3) / 4 := by
    have hsub : ((L : ℝ) - 1) = ((L - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hL1]; norm_num
    rw [hMdef, hsub, ceil_div_four_eq]
  obtain ⟨hquad_le, hMgap, hconst⟩ := lem_e19_Zdelta_threshold hL hΔ
  have hM_gt : |(Δ : ℝ)| + 1 < (M : ℝ) := by linarith
  -- 1. Parity count ≥ 2^(L - 4)
  set Peven := (D5EveryGRH2.Oset n).filter (fun u => Even ((s u : ℤ) - (s (n - u) : ℤ) - Δ))
  have hPeven_eq : Peven = (Finset.range (n + 1)).filter
      (fun u => u % 2 = 1 ∧ Even ((s u : ℤ) - (s (n - u) : ℤ) - Δ)) := by
    ext u; simp only [Peven, D5EveryGRH2.Oset, Finset.mem_filter, and_assoc]
  have hPar := lemma_e19_parity hn2 hF
  rw [hsize, ← hPeven_eq] at hPar
  have hPeven_ge : 2 ^ (L - 4) ≤ Peven.card := by
    have hpow : 2 ^ L = 16 * 2 ^ (L - 4) := by
      have : L = (L - 4) + 4 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    omega
  -- 2. Stuck-tail count ≤ 2^(L - 5)
  set Small := (D5EveryGRH2.Oset n).filter (fun u => kst n L u < M)
  have hSmall_le : Small.card ≤ 2 ^ (L - 5) := by
    have hsub : Small ⊆ (Finset.range (2 ^ L)).filter (fun u =>
        ((Finset.Ico 1 (1 + (L - 1))).filter (fun j => carry n u j ≠ bit n j)).card < (L - 1 + 3) / 4) := by
      intro u hu
      simp only [Small, Finset.mem_filter, D5EveryGRH2.Oset, Finset.mem_range] at hu ⊢
      refine ⟨by omega, ?_⟩
      have hst : kst n L u = ((Finset.Ico 1 (1 + (L - 1))).filter (fun j => carry n u j ≠ bit n j)).card := by
        unfold kst; rw [St'_eq_Ico hL1]
      rw [← hst, ← hM_eq]; exact hu.2
    have h1 : (Small.card : ℝ) ≤ (2 : ℝ) ^ L * Real.exp (-(((M : ℝ) - 1) / 6)) := by
      have hle : (Small.card : ℝ) ≤ (((Finset.range (2 ^ L)).filter (fun u =>
          ((Finset.Ico 1 (1 + (L - 1))).filter (fun j => carry n u j ≠ bit n j)).card <
            (L - 1 + 3) / 4)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have hst := lemma_e19_stuck (lam := L) (m := n) (w := 1) (ℓ := L - 1) (by omega) (by omega)
      rw [← hM_eq] at hle hst
      have harg_eq : -((M : ℝ) - 1) / 6 = -(((M : ℝ) - 1) / 6) := by ring
      rw [harg_eq] at hst
      exact hle.trans hst
    have htail : Real.exp (-(((M : ℝ) - 1) / 6)) ≤ 1 / 32 := lem_e19_odd_stuck_tail hL
    have h2 : (Small.card : ℝ) ≤ (2 : ℝ) ^ L * (1 / 32 : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_left htail (by positivity))
    have hpow : (2 : ℝ) ^ L * (1 / 32 : ℝ) = ((2 ^ (L - 5) : ℕ) : ℝ) := by
      have hnat : 2 ^ L = 32 * 2 ^ (L - 5) := by
        have : L = (L - 5) + 5 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      have hR : (2 : ℝ) ^ L = 32 * ((2 ^ (L - 5) : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    rw [hpow] at h2
    exact_mod_cast h2
  -- 3. Good = Peven ∩ {N' ≥ M} has cardinality ≥ 2^(L - 5)
  set Good := Peven.filter (fun u => M ≤ kst n L u)
  have hGood_ge : 2 ^ (L - 5) ≤ Good.card := by
    have hcov : Peven ⊆ Good ∪ Small := by
      intro u hu
      simp only [Finset.mem_union, Good, Small, Peven, Finset.mem_filter] at hu ⊢
      by_cases hM : M ≤ kst n L u
      · left; exact ⟨hu, hM⟩
      · right; exact ⟨hu.1, by omega⟩
    have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le Good Small)
    have hpow : 2 ^ (L - 4) = 2 * 2 ^ (L - 5) := by
      have : L - 4 = (L - 5) + 1 := by omega
      rw [this, pow_succ]; ring
    omega
  -- 4. Per-class binomial lower bound on every carry class of Good
  set p_min : ℝ := (999 / 1000 : ℝ) * (1 / Real.sqrt (2 * (L : ℝ))) *
      Real.exp (-(405 / 100 : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ))
  have hp_class : ∀ x ∈ Good,
      p_min * ((((D5EveryGRH2.Oset n).filter (fun u => ckey n L u = ckey n L x)).card : ℝ)) ≤
        ((((D5EveryGRH2.Oset n).filter (fun u => ckey n L u = ckey n L x)).filter
            (fun u => (s u : ℤ) - (s (n - u) : ℤ) = Δ)).card : ℝ) := by
    intro x hxG
    have hxP : x ∈ Peven := (Finset.mem_filter.1 hxG).1
    have hxM : M ≤ kst n L x := (Finset.mem_filter.1 hxG).2
    have hxO : x ∈ D5EveryGRH2.Oset n := (Finset.mem_filter.1 hxP).1
    have hxEven : Even ((s x : ℤ) - (s (n - x) : ℤ) - Δ) := (Finset.mem_filter.1 hxP).2
    set k : ℕ := kst n L x
    set d : ℤ := Δ - (bit n 0 : ℤ)
    have hk_le : k ≤ L - 1 := by
      unfold k kst; rw [St'_eq_Ico hL1]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hbit0_le : |(bit n 0 : ℝ)| ≤ 1 := by
      have := bit_le_one n 0
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast this
    have hd_absR : |(d : ℝ)| ≤ |(Δ : ℝ)| + 1 := by
      have hd_cast : (d : ℝ) = (Δ : ℝ) - (bit n 0 : ℝ) := by push_cast [d]; rfl
      rw [hd_cast]
      exact (abs_sub _ _).trans (by linarith)
    have hd_lt_kR : |(d : ℝ)| < (k : ℝ) := lt_of_le_of_lt hd_absR (lt_of_lt_of_le hM_gt (by exact_mod_cast hxM))
    have hd_lt_k : |d| < (k : ℤ) := by exact_mod_cast hd_lt_kR
    have hk1 : 1 ≤ k := by
      have : 1 ≤ M := by omega
      omega
    obtain ⟨h2j, hcard_eq⟩ := card_Oclass_eq_Delta hhi hL1 hxO hxEven hd_lt_k
    have hbinom := lemma_e19_binom hk1 hd_lt_k h2j
    -- Compare 1/√(2k+2) ≥ 1/√(2L)
    have hsqrt_le : 1 / Real.sqrt (2 * (L : ℝ)) ≤ 1 / Real.sqrt (2 * (k : ℝ) + 2) := by
      apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity))
      apply Real.sqrt_le_sqrt
      have : (k : ℝ) ≤ (L : ℝ) - 1 := by exact_mod_cast hk_le
      linarith
    -- Compare exp(-d^2 / (k - |d|)) ≥ 0.999 * exp(-4.05 Δ^2 / L)
    have hkm_ge : (L : ℝ) / (402 / 100 : ℝ) ≤ (k : ℝ) - |(d : ℝ)| := by
      have hkM : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hxM
      linarith
    have hkm_pos : (0 : ℝ) < (k : ℝ) - |(d : ℝ)| := by linarith
    have hd2_le : (d : ℝ) ^ 2 ≤ (|(Δ : ℝ)| + 1) ^ 2 := by
      rw [← sq_abs (d : ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) hd_absR 2
    have hexp_arg : -(402 / 100 : ℝ) * (|(Δ : ℝ)| + 1) ^ 2 / (L : ℝ) ≤ -((d : ℝ) ^ 2) / ((k : ℝ) - |(d : ℝ)|) := by
      have h1 : (d : ℝ) ^ 2 / ((k : ℝ) - |(d : ℝ)|) ≤ (|(Δ : ℝ)| + 1) ^ 2 / ((L : ℝ) / (402 / 100 : ℝ)) := by
        exact div_le_div₀ (by positivity) hd2_le (by positivity) hkm_ge
      have h2 : (|(Δ : ℝ)| + 1) ^ 2 / ((L : ℝ) / (402 / 100 : ℝ)) =
          (402 / 100 : ℝ) * (|(Δ : ℝ)| + 1) ^ 2 / (L : ℝ) := by ring
      rw [neg_mul, neg_div, neg_div]; linarith
    have hexp_le : (999 / 1000 : ℝ) * Real.exp (-(405 / 100 : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) ≤
        Real.exp (-((d : ℝ) ^ 2) / ((k : ℝ) - |(d : ℝ)|)) := by
      have hlog999 : Real.exp (Real.log (999 / 1000 : ℝ)) = (999 / 1000 : ℝ) := Real.exp_log (by norm_num)
      rw [← hlog999, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have hdiv : Real.log (999 / 1000 : ℝ) + (-(405 / 100 : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) ≤
          -(402 / 100 : ℝ) * (|(Δ : ℝ)| + 1) ^ 2 / (L : ℝ) := by
        rw [show Real.log (999 / 1000 : ℝ) + (-(405 / 100 : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) =
            ((L : ℝ) * Real.log (999 / 1000 : ℝ) - (405 / 100 : ℝ) * (Δ : ℝ) ^ 2) / (L : ℝ) by
            field_simp [ne_of_gt hLpos]; ring]
        exact div_le_div_of_nonneg_right (by linarith) hLpos.le
      exact hdiv.trans hexp_arg
    have hp_le_ratio : p_min ≤ (k.choose (((k : ℤ) + d).toNat / 2) : ℝ) / (2 : ℝ) ^ k := by
      calc p_min
          = (1 / Real.sqrt (2 * (L : ℝ))) *
              ((999 / 1000 : ℝ) * Real.exp (-(405 / 100 : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ))) := by
            simp only [p_min]; ring
        _ ≤ (1 / Real.sqrt (2 * (k : ℝ) + 2)) * Real.exp (-((d : ℝ) ^ 2) / ((k : ℝ) - |(d : ℝ)|)) :=
            mul_le_mul hsqrt_le hexp_le (by positivity) (by positivity)
        _ ≤ _ := hbinom
    -- Class cardinality is 2^k
    have hC_card : ((D5EveryGRH2.Oset n).filter (fun u => ckey n L u = ckey n L x)).card = 2 ^ k := by
      rw [Oclass_eq hhi hL1 hxO]
      have hinj : Set.InjOn (phi n L x) ((St' n L x).powerset : Set (Finset ℕ)) := by
        intro A hA B hB hAB
        rw [Finset.mem_coe, Finset.mem_powerset] at hA hB
        rw [← filter_phi (n := n) (L := L) hA, ← filter_phi (n := n) (L := L) hB, hAB]
      rw [Finset.card_image_of_injOn hinj, Finset.card_powerset]
      rfl
    rw [hcard_eq, hC_card]
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hmul := (le_div_iff₀ h2k_pos).1 hp_le_ratio
    exact_mod_cast hmul
  -- 5. Good is a union of complete carry classes, so sum over Good.image (ckey n L)
  have hGood_class : ∀ x ∈ Good,
      Good.filter (fun u => ckey n L u = ckey n L x) =
        (D5EveryGRH2.Oset n).filter (fun u => ckey n L u = ckey n L x) := by
    intro x hxG
    have hxP : x ∈ Peven := (Finset.mem_filter.1 hxG).1
    have hxM : M ≤ kst n L x := (Finset.mem_filter.1 hxG).2
    have hxO : x ∈ D5EveryGRH2.Oset n := (Finset.mem_filter.1 hxP).1
    have hxEven : Even ((s x : ℤ) - (s (n - x) : ℤ) - Δ) := (Finset.mem_filter.1 hxP).2
    have hx' := hxO
    simp only [D5EveryGRH2.Oset, Finset.mem_filter, Finset.mem_range] at hx'
    ext u
    simp only [Good, Peven, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨huO, _⟩, _⟩, hck⟩; exact ⟨huO, hck⟩
    · rintro ⟨huO, hck⟩
      have hk_eq : kst n L u = kst n L x := kst_congr ((ckey_eq_iff n L).1 hck)
      have hu_in : u ∈ (St' n L x).powerset.image (phi n L x) := by
        rw [← Oclass_eq hhi hL1 hxO]; exact Finset.mem_filter.2 ⟨huO, hck⟩
      have hx_in : x ∈ (St' n L x).powerset.image (phi n L x) := by
        rw [← Oclass_eq hhi hL1 hxO]; exact Finset.mem_filter.2 ⟨hxO, rfl⟩
      obtain ⟨Au, hAu, rfl⟩ := Finset.mem_image.1 hu_in
      obtain ⟨Ax, hAx, hphiAx⟩ := Finset.mem_image.1 hx_in
      rw [Finset.mem_powerset] at hAu hAx
      have hDu := (D_phi hhi hx'.2 (by omega) (by omega) hAu).2
      have hDx := (D_phi hhi hx'.2 (by omega) (by omega) hAx).2
      unfold D5TheoremG.Dz at hDu hDx
      rw [hphiAx] at hDx
      have huEven : Even ((s (phi n L x Au) : ℤ) - (s (n - phi n L x Au) : ℤ) - Δ) := by
        rcases hxEven with ⟨r, hr⟩
        refine ⟨r + (Au.card : ℤ) - (Ax.card : ℤ), ?_⟩
        linarith
      exact ⟨⟨⟨huO, huEven⟩, by omega⟩, hck⟩
  set Target := (D5EveryGRH2.Oset n).filter (fun u => (s u : ℤ) - (s (n - u) : ℤ) = Δ)
  have hTarget_ge : p_min * (Good.card : ℝ) ≤ (Target.card : ℝ) := by
    have hsum_Good : (Good.card : ℝ) = ∑ b ∈ Good.image (ckey n L),
        ((Good.filter (fun u => ckey n L u = b)).card : ℝ) := by
      have h := Finset.card_eq_sum_card_fiberwise (f := ckey n L) (s := Good) (t := Good.image (ckey n L))
        (fun u hu => Finset.mem_image_of_mem _ hu)
      exact_mod_cast h
    have hsum_Target : ∑ b ∈ Good.image (ckey n L),
        ((Target.filter (fun u => ckey n L u = b)).card : ℝ) ≤ (Target.card : ℝ) := by
      have h1 : ∑ b ∈ Good.image (ckey n L), (Target.filter (fun u => ckey n L u = b)).card ≤
          ∑ b ∈ (Good.image (ckey n L) ∪ Target.image (ckey n L)),
            (Target.filter (fun u => ckey n L u = b)).card :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
      have h2 := Finset.card_eq_sum_card_fiberwise (f := ckey n L) (s := Target)
        (t := Good.image (ckey n L) ∪ Target.image (ckey n L))
        (fun u hu => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
      rw [← h2] at h1
      exact_mod_cast h1
    rw [hsum_Good, Finset.mul_sum]
    refine (Finset.sum_le_sum fun b hb => ?_).trans hsum_Target
    obtain ⟨x, hxG, rfl⟩ := Finset.mem_image.1 hb
    rw [hGood_class x hxG]
    have hcomm : Target.filter (fun u => ckey n L u = ckey n L x) =
        ((D5EveryGRH2.Oset n).filter (fun u => ckey n L u = ckey n L x)).filter
          (fun u => (s u : ℤ) - (s (n - u) : ℤ) = Δ) := by
      ext u; simp only [Target, Finset.mem_filter]; tauto
    rw [hcomm]
    exact hp_class x hxG
  -- 6. Remove u = n to pass from Target (u ≤ n) to ZDelta (u < n)
  have hTarget_le_Z : Target.card ≤ ZDelta n Δ + 1 := by
    have hsub : Target ⊆ insert n ((Finset.range n).filter
        (fun u => u % 2 = 1 ∧ (s u : ℤ) - (s (n - u) : ℤ) = Δ)) := by
      intro u hu
      simp only [Target, D5EveryGRH2.Oset, Finset.mem_filter, Finset.mem_range, Finset.mem_insert] at hu ⊢
      by_cases hun : u = n
      · left; exact hun
      · right; exact ⟨by omega, hu.1.2, hu.2⟩
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    unfold ZDelta; exact hle
  have hTarget_le_ZR : (Target.card : ℝ) ≤ (ZDelta n Δ : ℝ) + 1 := by exact_mod_cast hTarget_le_Z
  have hIneq1 : (999 / 1000 : ℝ) * ((2 : ℝ) ^ (L - 5) / Real.sqrt (2 * (L : ℝ))) *
      Real.exp (-(405 / 100 : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) - 1 ≤ (ZDelta n Δ : ℝ) := by
    have hp_nn : 0 ≤ p_min := by simp only [p_min]; positivity
    have hG_geR : (2 : ℝ) ^ (L - 5) ≤ (Good.card : ℝ) := by exact_mod_cast hGood_ge
    have hprod := (mul_le_mul_of_nonneg_left hG_geR hp_nn).trans hTarget_ge
    have heq : p_min * (2 : ℝ) ^ (L - 5) =
        (999 / 1000 : ℝ) * ((2 : ℝ) ^ (L - 5) / Real.sqrt (2 * (L : ℝ))) *
          Real.exp (-(405 / 100 : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) := by
      simp only [p_min]; ring
    linarith
  -- 7. Deduce Inequality 2 from Inequality 1
  refine ⟨hIneq1, ?_⟩
  set E : ℝ := Real.exp (-(405 / 100 : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ))
  have hE_ge : (L : ℝ) ^ (-(1 / 2 : ℝ)) ≤ E := by
    have hΔ2 : (Δ : ℝ) ^ 2 ≤ (1 / 16 : ℝ) * ((L : ℝ) * Real.log L) := by
      have hsq : |(Δ : ℝ)| ^ 2 ≤ ((1 / 4 : ℝ) * Real.sqrt ((L : ℝ) * Real.log L)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hΔ 2
      have hlog_nn : 0 ≤ (L : ℝ) * Real.log L :=
        mul_nonneg hLpos.le (Real.log_nonneg (by exact_mod_cast hL1))
      rw [sq_abs, mul_pow, Real.sq_sqrt hlog_nn] at hsq
      linarith
    have harg : -(1 / 2 : ℝ) * Real.log L ≤ -(405 / 100 : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ) := by
      have h1 : (405 / 100 : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ) ≤ (405 / 1600 : ℝ) * Real.log L := by
        rw [div_le_iff₀ hLpos]
        nlinarith
      have hlog_nn : 0 ≤ Real.log L :=
        Real.log_nonneg (by exact_mod_cast hL1)
      have hneg : -(405 / 100 : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ) = -((405 / 100 : ℝ) * (Δ : ℝ) ^ 2 / (L : ℝ)) := by ring
      rw [hneg]; linarith
    rw [Real.rpow_def_of_pos hLpos, mul_comm (Real.log L)]
    exact Real.exp_le_exp.2 harg
  have hE_pos : 0 < E := Real.exp_pos _
  have h2pow : 2 * (2 : ℝ) ^ (L - 5) = (2 : ℝ) ^ L / 16 := by
    have hnat : 2 ^ L = 16 * (2 * 2 ^ (L - 5)) := by
      have : L = (L - 5) + 5 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    have hR : (2 : ℝ) ^ L = 16 * (2 * (2 : ℝ) ^ (L - 5)) := by exact_mod_cast hnat
    linarith
  have hsqrt2L : Real.sqrt (2 * (L : ℝ)) = Real.sqrt 2 * Real.sqrt (L : ℝ) :=
    Real.sqrt_mul (by norm_num) (L : ℝ)
  have hgap_const : (1 / 2000 : ℝ) ≤ (999 / 1000 : ℝ) / (16 * Real.sqrt 2) - 1 / 23 := by
    have hsq2 : Real.sqrt 2 < 1415 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have h1 : (999 / 1000 : ℝ) / (16 * (1415 / 1000 : ℝ)) < (999 / 1000 : ℝ) / (16 * Real.sqrt 2) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hterm_big : (2 : ℝ) ≤ (1 / 2000 : ℝ) * ((2 : ℝ) ^ L / Real.sqrt (L : ℝ) * E) := by
    have hLsqrt : Real.sqrt (L : ℝ) * (L : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hLpos]
      norm_num
    have h1 : (2 : ℝ) ^ L / (L : ℝ) ≤ (2 : ℝ) ^ L / Real.sqrt (L : ℝ) * E := by
      have hsq : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hLpos.le
      calc (2 : ℝ) ^ L / (L : ℝ)
          = (2 : ℝ) ^ L / Real.sqrt (L : ℝ) * (L : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [div_mul_eq_mul_div, div_eq_div_iff (ne_of_gt hLpos) (ne_of_gt (Real.sqrt_pos.2 hLpos))]
            calc (2 : ℝ) ^ L * Real.sqrt (L : ℝ)
                = (2 : ℝ) ^ L * Real.sqrt (L : ℝ) * 1 := by ring
              _ = (2 : ℝ) ^ L * Real.sqrt (L : ℝ) * (Real.sqrt (L : ℝ) * (L : ℝ) ^ (-(1 / 2 : ℝ))) := by rw [hLsqrt]
              _ = (2 : ℝ) ^ L * (L : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ)) := by ring
              _ = (2 : ℝ) ^ L * (L : ℝ) ^ (-(1 / 2 : ℝ)) * (L : ℝ) := by rw [hsq]
        _ ≤ (2 : ℝ) ^ L / Real.sqrt (L : ℝ) * E :=
            mul_le_mul_of_nonneg_left hE_ge (by positivity)
    have h2 := two_pow_ge_mul_L hL
    have h3 : (10000 : ℝ) ≤ (2 : ℝ) ^ L / (L : ℝ) := by
      rw [le_div_iff₀ hLpos]; exact h2
    linarith
  have hn_lt : (n : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast hhi
  have hmain : (n : ℝ) / (23 * Real.sqrt (L : ℝ)) * E ≤
      (999 / 1000 : ℝ) / (16 * Real.sqrt 2) * ((2 : ℝ) ^ L / Real.sqrt (L : ℝ) * E) - 2 := by
    have h1 : (n : ℝ) / (23 * Real.sqrt (L : ℝ)) * E ≤
        (1 / 23 : ℝ) * ((2 : ℝ) ^ L / Real.sqrt (L : ℝ) * E) := by
      have heq : (n : ℝ) / (23 * Real.sqrt (L : ℝ)) * E =
          (1 / 23 : ℝ) * ((n : ℝ) / Real.sqrt (L : ℝ) * E) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hn_lt.le (Real.sqrt_nonneg _)) hE_pos.le) (by norm_num)
    have h2 : ((999 / 1000 : ℝ) / (16 * Real.sqrt 2) - 1 / 23) * ((2 : ℝ) ^ L / Real.sqrt (L : ℝ) * E) ≥ 2 := by
      calc (2 : ℝ) ≤ (1 / 2000 : ℝ) * ((2 : ℝ) ^ L / Real.sqrt (L : ℝ) * E) := hterm_big
        _ ≤ ((999 / 1000 : ℝ) / (16 * Real.sqrt 2) - 1 / 23) * ((2 : ℝ) ^ L / Real.sqrt (L : ℝ) * E) :=
          mul_le_mul_of_nonneg_right hgap_const (by positivity)
    linarith
  have h2eq : 2 * ((999 / 1000 : ℝ) * ((2 : ℝ) ^ (L - 5) / Real.sqrt (2 * (L : ℝ))) * E - 1) =
      (999 / 1000 : ℝ) / (16 * Real.sqrt 2) * ((2 : ℝ) ^ L / Real.sqrt (L : ℝ) * E) - 2 := by
    rw [hsqrt2L]
    have hstep : 2 * ((999 / 1000 : ℝ) * ((2 : ℝ) ^ (L - 5) / (Real.sqrt 2 * Real.sqrt (L : ℝ))) * E - 1) =
        (999 / 1000 : ℝ) * ((2 * (2 : ℝ) ^ (L - 5)) / (Real.sqrt 2 * Real.sqrt (L : ℝ))) * E - 2 := by ring
    rw [hstep, h2pow]
    ring
  linarith

end DigitSums.D5E19Whole

#print axioms DigitSums.D5E19Whole.card_Oset
#print axioms DigitSums.D5E19Whole.Oclass_sum_exact
#print axioms DigitSums.D5E19Whole.lem_e19_odd_whole
#print axioms DigitSums.D5E19Whole.lem_e19_Zdelta_whole
