import Mathlib
import DigitSums.D2Gem3aCore
import DigitSums.D2Gem3aTools
import DigitSums.D2Gem3aLargeTools
import DigitSums.D2Gem3aLargeCase1
import DigitSums.D2Gem3aLargeIter

/-!
# Paper D2, Section `sec:gem3a-level` — Proposition `prop:gem3a2-large` (L014 Follow-Up)

Combines Case 1 (`D2Gem3aLargeCase1.gem3a2_case1`) and Case 2 (iterated van der Corput +
Farey exceptional set filtering + finite-scale truncation + binary carry isolation pairing
via `D2Gem3aLargeIter` and `iter_T_bound_four`) to prove **Proposition `prop:gem3a2-large`**
unconditionally for all `0 < θ < 1`, `L ≥ 1`, `1 ≤ κ ≤ ⌊θ L⌋₊ + 1`, `β : ℝ`, and `a : ℕ → ℕ`.

All theorems are proved unconditionally with standard Mathlib axioms only.
-/

namespace DigitSums.D2Gem3aLarge

open scoped BigOperators
open Complex Real Finset
open DigitSums.D2Gem3aCore DigitSums.D2Gem3aTools DigitSums.D2Gem3aLargeTools
open DigitSums.D2Gem3aLargeCase1 DigitSums.D2Gem3aLargeIter

/-! ## Section 1: Small helper lemmas -/

lemma distInt_add_int (x : ℝ) (n : ℤ) : distInt (x + (n : ℝ)) = distInt x := by
  unfold distInt
  have hr : round (x + (n : ℝ)) = round x + n := by
    have h1 := round_add_intCast x n
    exact_mod_cast h1
  rw [hr, Int.cast_add]
  ring_nf

lemma nat_lt_two_pow (n : ℕ) : n < 2 ^ n := Nat.lt_two_pow_self

lemma real_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

/-- For `n ≥ 10`, `n ^ 2 ≤ 2 ^ n`. -/
lemma nat_sq_le_two_pow {n : ℕ} (hn : 10 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := h1
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

/-- If `d` is odd, `1 ≤ lam`, and `d % 2 ^ lam ∉ fareyExceptional lam κQ σ`, then there exists
an odd `K ∈ [1, 2 ^ κQ]` with `distInt (K * d / 2 ^ lam) < 2 ^ σ / 2 ^ κQ`. -/
lemma exists_farey_K {lam κQ σ d : ℕ} (hlam : 1 ≤ lam) (hdodd : Odd d)
    (hnot : d % 2 ^ lam ∉ fareyExceptional lam κQ σ) :
    ∃ K : ℕ, 1 ≤ K ∧ K ≤ 2 ^ κQ ∧ Odd K ∧
      distInt ((K : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam) < (2 : ℝ) ^ σ / (2 : ℝ) ^ κQ := by
  have hmod_lt : d % 2 ^ lam < 2 ^ lam := Nat.mod_lt d (by positivity)
  have hmod_odd : Odd (d % 2 ^ lam) := by
    rcases hdodd with ⟨t, ht⟩
    have h2dvd : 2 ∣ 2 ^ lam := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨u, hu⟩
    have hdm := Nat.div_add_mod d (2 ^ lam)
    refine ⟨(d % 2 ^ lam) / 2, ?_⟩
    have : d % 2 ^ lam % 2 = 1 := by
      have h1 : d % 2 = 1 := by omega
      have h2 : (2 * u * (d / 2 ^ lam) + d % 2 ^ lam) % 2 = 1 := by rw [← hu, hdm]; exact h1
      rw [mul_assoc, Nat.mul_add_mod] at h2; exact h2
    omega
  rw [mem_fareyExceptional] at hnot
  push Not at hnot
  obtain ⟨K, hKmem, hKodd, hKdist⟩ := hnot hmod_lt hmod_odd
  rw [Finset.mem_Icc] at hKmem
  refine ⟨K, hKmem.1, hKmem.2, hKodd, ?_⟩
  have hdm : d = 2 ^ lam * (d / 2 ^ lam) + d % 2 ^ lam := (Nat.div_add_mod d (2 ^ lam)).symm
  have hdiv : (K : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam =
      (K : ℝ) * ((d % 2 ^ lam : ℕ) : ℝ) / (2 : ℝ) ^ lam + ((K * (d / 2 ^ lam) : ℕ) : ℤ) := by
    have h2ne : (2 : ℝ) ^ lam ≠ 0 := by positivity
    conv_lhs => rw [hdm]
    rw [Int.cast_natCast]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [h2ne]
    ring
  rw [hdiv, distInt_add_int]
  exact hKdist

/-! ## Section 2: Case 2 parameter definitions and proof -/

noncomputable def kStar (θ : ℝ) : ℕ := ⌈(1 : ℝ) / ((61 / 100 : ℝ) * (1 - θ))⌉₊ + 1

noncomputable def rParam (θ : ℝ) : ℕ := Nat.clog 2 (kStar θ + 2)

noncomputable def BParam (θ : ℝ) : ℕ := 2 * rParam θ + 2

noncomputable def cLarge (θ : ℝ) : ℝ :=
  min (1 / 256000)
    ((1 / 100 : ℝ) * (1 - θ) /
      ((BParam θ : ℝ) * (2 : ℝ) ^ (kStar θ + 1 + (kStar θ + 1) * BParam θ + 2 * rParam θ)))

noncomputable def L6 (θ : ℝ) : ℕ :=
  ⌈max (2000 : ℝ) (max (100 * (BParam θ : ℝ)) (10 * ((⌈(10 : ℝ) / (1 - θ)⌉₊ : ℕ) : ℝ))) / (1 - θ)⌉₊

lemma cLarge_pos {θ : ℝ} (hθ1 : θ < 1) : 0 < cLarge θ := by
  unfold cLarge
  apply lt_min (by norm_num)
  have hδ : 0 < 1 - θ := by linarith
  have hB : 0 < (BParam θ : ℝ) := by unfold BParam; positivity
  positivity

lemma cLarge_le_case1 (θ : ℝ) : cLarge θ ≤ 1 / 256000 := min_le_left _ _

lemma kStar_add_one_lt_two_pow_rParam (θ : ℝ) : kStar θ + 1 < 2 ^ rParam θ := by
  unfold rParam
  have h := Nat.le_pow_clog (b := 2) (by norm_num) (kStar θ + 2)
  omega

/-- Auxiliary: recursive Farey-filtered sequence `(G_j, K_j)` for Case 2. -/
noncomputable def GSeq (D κQ σ : ℕ) (lam : ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => (Finset.Ico D (2 * D)).filter Odd
  | j + 1 => (GSeq D κQ σ lam j).filter (fun d => d % 2 ^ lam j ∉ fareyExceptional (lam j) κQ σ)

lemma GSeq_subset_succ (D κQ σ : ℕ) (lam : ℕ → ℕ) (j : ℕ) :
    GSeq D κQ σ lam (j + 1) ⊆ GSeq D κQ σ lam j :=
  Finset.filter_subset _ _

lemma GSeq_subset_base (D κQ σ : ℕ) (lam : ℕ → ℕ) (j : ℕ) :
    GSeq D κQ σ lam j ⊆ (Finset.Ico D (2 * D)).filter Odd := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih => exact (GSeq_subset_succ D κQ σ lam j).trans ih

noncomputable def KStep (D κQ σ : ℕ) (lam : ℕ → ℕ) (j d : ℕ) : ℕ :=
  if h : 1 ≤ lam j ∧ Odd d ∧ d % 2 ^ lam j ∉ fareyExceptional (lam j) κQ σ then
    Classical.choose (exists_farey_K h.1 h.2.1 h.2.2)
  else 1

lemma KStep_spec {D κQ σ : ℕ} {lam : ℕ → ℕ} {j d : ℕ}
    (hlam : 1 ≤ lam j) (hd : d ∈ GSeq D κQ σ lam (j + 1)) :
    1 ≤ KStep D κQ σ lam j d ∧ KStep D κQ σ lam j d ≤ 2 ^ κQ ∧
    Odd (KStep D κQ σ lam j d) ∧
    distInt ((KStep D κQ σ lam j d : ℝ) * (d : ℝ) / (2 : ℝ) ^ lam j) <
      (2 : ℝ) ^ σ / (2 : ℝ) ^ κQ := by
  have hd_odd : Odd d := (Finset.mem_filter.mp (GSeq_subset_base D κQ σ lam (j + 1) hd)).2
  have hnot : d % 2 ^ lam j ∉ fareyExceptional (lam j) κQ σ := (Finset.mem_filter.mp hd).2
  have hcond : 1 ≤ lam j ∧ Odd d ∧ d % 2 ^ lam j ∉ fareyExceptional (lam j) κQ σ :=
    ⟨hlam, hd_odd, hnot⟩
  simp only [KStep, dif_pos hcond]
  exact Classical.choose_spec (exists_farey_K hlam hd_odd hnot)

noncomputable def KSeq (D κQ σ : ℕ) (lam : ℕ → ℕ) : (j : ℕ) → ℕ → Fin (j + 1) → ℕ
  | 0 => fun _ _ => 1
  | j + 1 => fun d => Fin.snoc (KSeq D κQ σ lam j d) (KStep D κQ σ lam j d)

lemma KSeq_odd {D κQ σ : ℕ} {lam : ℕ → ℕ} {k : ℕ}
    (hlam : ∀ j < k, 1 ≤ lam j) :
    ∀ j ≤ k, ∀ d ∈ GSeq D κQ σ lam j, ∀ i : Fin (j + 1), Odd (KSeq D κQ σ lam j d i) := by
  intro j
  induction j with
  | zero =>
    intro _ d _ i
    simp only [KSeq]
    exact odd_one
  | succ j ih =>
    intro hjk d hd i
    have hd_prev : d ∈ GSeq D κQ σ lam j := GSeq_subset_succ D κQ σ lam j hd
    simp only [KSeq]
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last]
      exact (KStep_spec (hlam j (by omega)) hd).2.2.1
    · intro i'
      rw [Fin.snoc_castSucc]
      exact ih (by omega) d hd_prev i'

set_option maxHeartbeats 1600000 in
/-- **Case 2 of Proposition `prop:gem3a2-large`**:
If `0 < θ < 1`, `L ≥ L6 θ`, `⌊0.49 L⌋₊ < κ - 1`, and `κ ≤ ⌊θ L⌋₊ + 1`, then
`dyadicBlockAvg L κ β a ≤ 4 * exp(-cLarge θ * distInt(β)² * L) + (4 + 64 * (kStar θ + 1)) * 2^(-cLarge θ * L)`. -/
theorem gem3a2_case2 {θ : ℝ} (_hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L κ : ℕ} (hL : L6 θ ≤ L) (hκ : 1 ≤ κ)
    (hκ_gt : ⌊(49 / 100 : ℝ) * (L : ℝ)⌋₊ < κ - 1)
    (hκ_le : κ ≤ ⌊θ * (L : ℝ)⌋₊ + 1) (β : ℝ) (a : ℕ → ℕ) :
    dyadicBlockAvg L κ β a ≤
      4 * Real.exp (-cLarge θ * (distInt β) ^ 2 * (L : ℝ)) +
      (4 + 64 * ((kStar θ + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-cLarge θ * (L : ℝ)) := by
  set δ : ℝ := 1 - θ
  have hδpos : 0 < δ := by linarith
  have hδle1 : δ < 1 := by linarith
  set kS : ℕ := kStar θ
  set rP : ℕ := rParam θ
  set BP : ℕ := BParam θ
  set cL : ℝ := cLarge θ
  have hκm1_le_θL : ((κ - 1 : ℕ) : ℝ) ≤ θ * (L : ℝ) := by
    have h1 : κ - 1 ≤ ⌊θ * (L : ℝ)⌋₊ := by omega
    exact (by exact_mod_cast h1 : ((κ - 1 : ℕ) : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
  have hκL : κ - 1 ≤ L := by
    have h1 : ((κ - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by nlinarith
    exact_mod_cast h1
  set ν : ℕ := L - (κ - 1)
  have hν_R : (ν : ℝ) = (L : ℝ) - ((κ - 1 : ℕ) : ℝ) := by
    simp only [ν]; exact Nat.cast_sub hκL
  have hν_ge_δL : δ * (L : ℝ) ≤ (ν : ℝ) := by linarith
  have hL_ge_ceil :
      max (2000 : ℝ) (max (100 * (BP : ℝ)) (10 * ((⌈(10 : ℝ) / δ⌉₊ : ℕ) : ℝ))) / δ ≤ (L : ℝ) := by
    have hL_R : (L6 θ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    exact (Nat.le_ceil _).trans hL_R
  have hν_ge_max :
      max (2000 : ℝ) (max (100 * (BP : ℝ)) (10 * ((⌈(10 : ℝ) / δ⌉₊ : ℕ) : ℝ))) ≤ (ν : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hL_ge_ceil hδpos.le
    rw [mul_div_cancel₀ _ hδpos.ne'] at h1
    linarith
  have hν_ge_2000 : 2000 ≤ ν := by
    have : (2000 : ℝ) ≤ (ν : ℝ) := (le_max_left _ _).trans hν_ge_max
    exact_mod_cast this
  have hν_ge_100B : 100 * BP ≤ ν := by
    have : (100 * (BP : ℝ)) ≤ (ν : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hν_ge_max
    exact_mod_cast this
  have h10δ_le_ν : (10 : ℝ) / δ ≤ (ν : ℝ) / 10 := by
    have h1 : 10 * ((⌈(10 : ℝ) / δ⌉₊ : ℕ) : ℝ) ≤ (ν : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hν_ge_max
    have h2 : (10 : ℝ) / δ ≤ ((⌈(10 : ℝ) / δ⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    linarith
  have hκm1_gt_049L : (49 / 100 : ℝ) * (L : ℝ) < ((κ - 1 : ℕ) : ℝ) := by
    have h1 : (⌊(49 / 100 : ℝ) * (L : ℝ)⌋₊ : ℝ) + 1 ≤ ((κ - 1 : ℕ) : ℝ) := by exact_mod_cast hκ_gt
    linarith [Nat.lt_floor_add_one ((49 / 100 : ℝ) * (L : ℝ))]
  have hν_lt_051L : (ν : ℝ) < (51 / 100 : ℝ) * (L : ℝ) := by linarith
  have hκm1_ge_096ν : (96 / 100 : ℝ) * (ν : ℝ) < ((κ - 1 : ℕ) : ℝ) := by linarith
  -- Parameters ρ, τ, σ, κQ, F, Δ, lam
  set ρ : ℕ := ⌊(3 / 100 : ℝ) * (ν : ℝ)⌋₊
  set τ : ℕ := ρ
  set σ : ℕ := ⌊(12 / 100 : ℝ) * (ν : ℝ)⌋₊
  set κQ : ℕ := ⌊(80 / 100 : ℝ) * (ν : ℝ)⌋₊
  set F : ℕ := ⌊(90 / 100 : ℝ) * (ν : ℝ)⌋₊
  have hρ_le : (ρ : ℝ) ≤ (3 / 100 : ℝ) * (ν : ℝ) := Nat.floor_le (by positivity)
  have hρ_gt : (3 / 100 : ℝ) * (ν : ℝ) - 1 < (ρ : ℝ) := by
    change (3 / 100 : ℝ) * (ν : ℝ) - 1 < (⌊(3 / 100 : ℝ) * (ν : ℝ)⌋₊ : ℝ)
    linarith [Nat.lt_floor_add_one ((3 / 100 : ℝ) * (ν : ℝ))]
  have hσ_le : (σ : ℝ) ≤ (12 / 100 : ℝ) * (ν : ℝ) := Nat.floor_le (by positivity)
  have hσ_gt : (12 / 100 : ℝ) * (ν : ℝ) - 1 < (σ : ℝ) := by
    change (12 / 100 : ℝ) * (ν : ℝ) - 1 < (⌊(12 / 100 : ℝ) * (ν : ℝ)⌋₊ : ℝ)
    linarith [Nat.lt_floor_add_one ((12 / 100 : ℝ) * (ν : ℝ))]
  have hκQ_le : (κQ : ℝ) ≤ (80 / 100 : ℝ) * (ν : ℝ) := Nat.floor_le (by positivity)
  have hκQ_gt : (80 / 100 : ℝ) * (ν : ℝ) - 1 < (κQ : ℝ) := by
    change (80 / 100 : ℝ) * (ν : ℝ) - 1 < (⌊(80 / 100 : ℝ) * (ν : ℝ)⌋₊ : ℝ)
    linarith [Nat.lt_floor_add_one ((80 / 100 : ℝ) * (ν : ℝ))]
  have hF_le : (F : ℝ) ≤ (90 / 100 : ℝ) * (ν : ℝ) := Nat.floor_le (by positivity)
  have hF_gt : (90 / 100 : ℝ) * (ν : ℝ) - 1 < (F : ℝ) := by
    change (90 / 100 : ℝ) * (ν : ℝ) - 1 < (⌊(90 / 100 : ℝ) * (ν : ℝ)⌋₊ : ℝ)
    linarith [Nat.lt_floor_add_one ((90 / 100 : ℝ) * (ν : ℝ))]
  have hν_R2000 : (2000 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν_ge_2000
  have hρ_ge_59 : 59 ≤ ρ := by
    have : (59 : ℝ) ≤ (ρ : ℝ) := by linarith
    exact_mod_cast this
  have hσ_ge_239 : 239 ≤ σ := by
    have : (239 : ℝ) ≤ (σ : ℝ) := by linarith
    exact_mod_cast this
  have hκQ_ge : ρ + σ + τ ≤ κQ := by
    have : (ρ : ℝ) + (σ : ℝ) + (τ : ℝ) ≤ (κQ : ℝ) := by linarith
    exact_mod_cast this
  set Δ : ℕ := κQ - ρ - σ - τ
  have hΔ_R : (Δ : ℝ) = (κQ : ℝ) - (ρ : ℝ) - (σ : ℝ) - (τ : ℝ) := by
    have h1 : Δ + ρ + σ + τ = κQ := by omega
    have h2 : (Δ : ℝ) + (ρ : ℝ) + (σ : ℝ) + (τ : ℝ) = (κQ : ℝ) := by exact_mod_cast h1
    linarith
  have hΔ_ge : (61 / 100 : ℝ) * (ν : ℝ) ≤ (Δ : ℝ) := by linarith
  have hΔ_le : (Δ : ℝ) ≤ (63 / 100 : ℝ) * (ν : ℝ) := by linarith
  have hΔ_pos : 0 < Δ := by
    have : (1 : ℝ) ≤ (Δ : ℝ) := by linarith
    have : 1 ≤ Δ := by exact_mod_cast this
    omega
  -- Scales lam j = (κ + ρ + τ) - j * Δ
  set lam0 : ℕ := κ + ρ + τ
  let lam : ℕ → ℕ := fun j => lam0 - j * Δ
  have hlam0_gt_F : F < lam0 := by
    have h1 : (F : ℝ) < (lam0 : ℝ) := by
      have hκ_eq : (κ : ℝ) = ((κ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hκ).symm
      have hlam_eq : (lam0 : ℝ) = (κ : ℝ) + (ρ : ℝ) + (τ : ℝ) := by simp only [lam0]; push_cast; ring
      linarith
    exact_mod_cast h1
  set k : ℕ := (lam0 - F + Δ - 1) / Δ
  have hk_ge_1 : 1 ≤ k := by
    have : Δ ≤ lam0 - F + Δ - 1 := by omega
    exact Nat.div_pos this hΔ_pos
  have hk_mul_ge : lam0 - F ≤ k * Δ := by
    have h1 : k * Δ + (lam0 - F + Δ - 1) % Δ = lam0 - F + Δ - 1 := by
      have h := Nat.div_add_mod (lam0 - F + Δ - 1) Δ; rw [mul_comm] at h; exact h
    have hmod : (lam0 - F + Δ - 1) % Δ < Δ := Nat.mod_lt _ hΔ_pos
    omega
  have hk_prev_lt : (k - 1) * Δ < lam0 - F := by
    have h1 : k * Δ ≤ lam0 - F + Δ - 1 := Nat.div_mul_le_self _ Δ
    have h2 : k * Δ = (k - 1) * Δ + Δ := by
      calc k * Δ = (k - 1 + 1) * Δ := by rw [Nat.sub_add_cancel hk_ge_1]
        _ = (k - 1) * Δ + Δ := by ring
    omega
  have hlam_k_le_F : lam k ≤ F := by simp only [lam]; omega
  have hlam_prev_gt_F : ∀ j < k, F < lam j := by
    intro j hj
    have h1 : j * Δ ≤ (k - 1) * Δ := Nat.mul_le_mul_right Δ (by omega)
    simp only [lam]; omega
  have hlam_k_ge : (26 / 100 : ℝ) * (ν : ℝ) < (lam k : ℝ) := by
    have hprev := hlam_prev_gt_F (k - 1) (by omega)
    have hstep : lam k = lam (k - 1) - Δ := by
      simp only [lam]
      have : k * Δ = (k - 1) * Δ + Δ := by
        calc k * Δ = (k - 1 + 1) * Δ := by rw [Nat.sub_add_cancel hk_ge_1]
          _ = (k - 1) * Δ + Δ := by ring
      omega
    have hle : Δ ≤ lam (k - 1) := by
      have : (Δ : ℝ) < (F : ℝ) := by linarith
      have : Δ < F := by exact_mod_cast this
      omega
    have h1 : (lam k : ℝ) = (lam (k - 1) : ℝ) - (Δ : ℝ) := by rw [hstep]; exact Nat.cast_sub hle
    have h2 : (F : ℝ) < (lam (k - 1) : ℝ) := by exact_mod_cast hprev
    linarith
  have hk_le_kStar : k ≤ kS := by
    have h1 : ((k - 1 : ℕ) : ℝ) * (Δ : ℝ) < (lam0 : ℝ) - (F : ℝ) := by
      have : ((k - 1) * Δ : ℕ) < lam0 - F := hk_prev_lt
      have hsub : ((lam0 - F : ℕ) : ℝ) = (lam0 : ℝ) - (F : ℝ) := Nat.cast_sub hlam0_gt_F.le
      have hmul : (((k - 1) * Δ : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) * (Δ : ℝ) := by push_cast; ring
      rw [← hmul, ← hsub]; exact_mod_cast this
    have hlam0_le_L : (lam0 : ℝ) - (F : ℝ) ≤ (L : ℝ) := by
      have hκ_eq : (κ : ℝ) = ((κ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hκ).symm
      have hlam_eq : (lam0 : ℝ) = (κ : ℝ) + (ρ : ℝ) + (τ : ℝ) := by simp only [lam0]; push_cast; ring
      linarith
    have h2 : ((k - 1 : ℕ) : ℝ) * ((61 / 100 : ℝ) * (δ * (L : ℝ))) ≤ (L : ℝ) := by
      have h3 : (61 / 100 : ℝ) * (δ * (L : ℝ)) ≤ (Δ : ℝ) := by linarith
      have h4 : ((k - 1 : ℕ) : ℝ) * ((61 / 100 : ℝ) * (δ * (L : ℝ))) ≤ ((k - 1 : ℕ) : ℝ) * (Δ : ℝ) :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      linarith
    have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
    have h3 : ((k - 1 : ℕ) : ℝ) ≤ 1 / ((61 / 100 : ℝ) * δ) := by
      rw [le_div_iff₀ (by positivity)]
      have h4 : ((k - 1 : ℕ) : ℝ) * ((61 / 100 : ℝ) * δ) * (L : ℝ) ≤ 1 * (L : ℝ) := by linarith
      exact le_of_mul_le_mul_right h4 hLpos
    have h4 : k - 1 ≤ ⌈(1 : ℝ) / ((61 / 100 : ℝ) * (1 - θ))⌉₊ := by
      exact_mod_cast (h3.trans (Nat.le_ceil _))
    have hkS_eq : kS = ⌈(1 : ℝ) / ((61 / 100 : ℝ) * (1 - θ))⌉₊ + 1 := rfl
    omega
  -- Define D, M, R, Q, T_seq, E_seq
  set D : ℕ := 2 ^ (κ - 1)
  set M : ℕ := 2 ^ ν
  set R : ℕ := 2 ^ ρ
  set Q : ℕ := 2 ^ κQ
  have hDM : (D : ℝ) * (M : ℝ) = (2 : ℝ) ^ L := by
    simp only [D, M, ν, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, Nat.add_sub_cancel' hκL]
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  -- Common bound on layer count B_lay(l) for all lam k ≤ l ≤ lam 0
  have h10L_le : 10 * (L : ℝ) ≤ (2 : ℝ) ^ (2 * (ν / 10)) := by
    have hL_le : 10 * (L : ℝ) ≤ (ν : ℝ) ^ 2 / 10 := by
      have h1 : (L : ℝ) ≤ (ν : ℝ) / δ := by rw [le_div_iff₀ hδpos]; linarith
      have h2 : 10 * (L : ℝ) ≤ ((10 : ℝ) / δ) * (ν : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 10)
        rw [show 10 * ((ν : ℝ) / δ) = ((10 : ℝ) / δ) * (ν : ℝ) by ring] at hmul
        exact hmul
      have h3 : ((10 : ℝ) / δ) * (ν : ℝ) ≤ ((ν : ℝ) / 10) * (ν : ℝ) :=
        mul_le_mul_of_nonneg_right h10δ_le_ν (by positivity)
      linarith
    have hν10_ge : 200 ≤ ν / 10 := by omega
    have hsq : (ν / 10 + 1) ^ 2 ≤ 2 ^ (ν / 10 + 1) := nat_sq_le_two_pow (by omega)
    have hν_le_10 : (ν : ℝ) ≤ 10 * ((ν / 10 + 1 : ℕ) : ℝ) := by
      have : ν ≤ 10 * (ν / 10 + 1) := by omega
      exact_mod_cast this
    have hsq_R : ((ν / 10 + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (ν / 10 + 1) := by exact_mod_cast hsq
    calc 10 * (L : ℝ) ≤ (ν : ℝ) ^ 2 / 10 := hL_le
      _ ≤ (10 * ((ν / 10 + 1 : ℕ) : ℝ)) ^ 2 / 10 := by gcongr
      _ = 10 * ((ν / 10 + 1 : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ 10 * (2 : ℝ) ^ (ν / 10 + 1) := by linarith
      _ ≤ (2 : ℝ) ^ 4 * (2 : ℝ) ^ (ν / 10 + 1) := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (ν / 10 + 1) := by positivity
          linarith
      _ = (2 : ℝ) ^ (ν / 10 + 5) := by rw [← pow_add]; congr 1; omega
      _ ≤ (2 : ℝ) ^ (2 * (ν / 10)) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hBlay_bd : ∀ l : ℕ, lam k ≤ l → l ≤ lam0 →
      5 / (2 : ℝ) ^ τ + 5 * (τ : ℝ) / (2 : ℝ) ^ l + 5 / (2 : ℝ) ^ (κ - 1) +
        10 * (l : ℝ) / (M : ℝ) + 10 * (l : ℝ) * (2 : ℝ) ^ l / (2 : ℝ) ^ L ≤
      10 / (2 : ℝ) ^ τ := by
    intro l hl_ge hl_le
    have hl_ge_R : (26 / 100 : ℝ) * (ν : ℝ) < (l : ℝ) := by
      have : (lam k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_ge
      linarith
    have hl_le_L : (l : ℝ) ≤ (L : ℝ) := by
      have h1 : (lam0 : ℝ) ≤ (L : ℝ) := by
        have hκ_eq : (κ : ℝ) = ((κ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hκ).symm
        have hlam_eq : (lam0 : ℝ) = (κ : ℝ) + (ρ : ℝ) + (τ : ℝ) := by simp only [lam0]; push_cast; ring
        linarith
      have h2 : (l : ℝ) ≤ (lam0 : ℝ) := by exact_mod_cast hl_le
      linarith
    have h_t2 : 5 * (τ : ℝ) / (2 : ℝ) ^ l ≤ 1 / (2 : ℝ) ^ τ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hτ_le_pow : 5 * τ ≤ 2 ^ (l - τ) := by
        have h1 : 5 * τ ≤ l - τ := by
          have : (5 * (τ : ℝ)) ≤ (l : ℝ) - (τ : ℝ) := by linarith
          have hτl : τ ≤ l := by
            have : (τ : ℝ) ≤ (l : ℝ) := by linarith
            exact_mod_cast this
          have hsub : ((l - τ : ℕ) : ℝ) = (l : ℝ) - (τ : ℝ) := Nat.cast_sub hτl
          rw [← hsub] at this; exact_mod_cast this
        exact h1.trans (nat_lt_two_pow _).le
      have hτl : τ ≤ l := by
        have : (τ : ℝ) ≤ (l : ℝ) := by linarith
        exact_mod_cast this
      calc 5 * (τ : ℝ) * (2 : ℝ) ^ τ ≤ (2 : ℝ) ^ (l - τ) * (2 : ℝ) ^ τ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hτ_le_pow) (by positivity)
        _ = (2 : ℝ) ^ l := by rw [← pow_add, Nat.sub_add_cancel hτl]
    have h_t3 : 5 / (2 : ℝ) ^ (κ - 1) ≤ 1 / (2 : ℝ) ^ τ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have h1 : τ + 3 ≤ κ - 1 := by
        have : (τ : ℝ) + 3 ≤ ((κ - 1 : ℕ) : ℝ) := by linarith
        exact_mod_cast this
      calc 5 * (2 : ℝ) ^ τ ≤ (2 : ℝ) ^ 3 * (2 : ℝ) ^ τ := by
            have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ τ := by positivity
            linarith
        _ = (2 : ℝ) ^ (τ + 3) := by rw [← pow_add]; congr 1; omega
        _ ≤ (2 : ℝ) ^ (κ - 1) := pow_le_pow_right₀ (by norm_num) h1
    have h_t4 : 10 * (l : ℝ) / (M : ℝ) ≤ 1 / (2 : ℝ) ^ τ := by
      rw [div_le_div_iff₀ hMpos (by positivity), one_mul]
      have h1 : 2 * (ν / 10) + τ ≤ ν := by
        have : (2 * ((ν / 10 : ℕ) : ℝ)) + (τ : ℝ) ≤ (ν : ℝ) := by
          have : ((ν / 10 : ℕ) : ℝ) ≤ (ν : ℝ) / 10 := by
            have : 10 * (ν / 10) ≤ ν := Nat.mul_div_le ν 10
            have : 10 * ((ν / 10 : ℕ) : ℝ) ≤ (ν : ℝ) := by exact_mod_cast this
            linarith
          linarith
        exact_mod_cast this
      calc 10 * (l : ℝ) * (2 : ℝ) ^ τ ≤ 10 * (L : ℝ) * (2 : ℝ) ^ τ := by gcongr
        _ ≤ (2 : ℝ) ^ (2 * (ν / 10)) * (2 : ℝ) ^ τ :=
            mul_le_mul_of_nonneg_right h10L_le (by positivity)
        _ = (2 : ℝ) ^ (2 * (ν / 10) + τ) := (pow_add 2 _ _).symm
        _ ≤ (M : ℝ) := by
            simp only [M, Nat.cast_pow, Nat.cast_ofNat]
            exact pow_le_pow_right₀ (by norm_num) h1
    have h_t5 : 10 * (l : ℝ) * (2 : ℝ) ^ l / (2 : ℝ) ^ L ≤ 2 / (2 : ℝ) ^ τ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 2 * (ν / 10) + l + τ ≤ L + 1 := by
        have hlam0_R : (lam0 : ℝ) = ((κ - 1 : ℕ) : ℝ) + 1 + (ρ : ℝ) + (τ : ℝ) := by
          have hκ_eq : (κ : ℝ) = ((κ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hκ).symm
          simp only [lam0]; push_cast; linarith
        have hdiv : ((ν / 10 : ℕ) : ℝ) ≤ (ν : ℝ) / 10 := by
          have : 10 * (ν / 10) ≤ ν := Nat.mul_div_le ν 10
          have : 10 * ((ν / 10 : ℕ) : ℝ) ≤ (ν : ℝ) := by exact_mod_cast this
          linarith
        have hl_R : (l : ℝ) ≤ (lam0 : ℝ) := by exact_mod_cast hl_le
        have : (2 * ((ν / 10 : ℕ) : ℝ)) + (l : ℝ) + (τ : ℝ) ≤ (L : ℝ) + 1 := by linarith
        exact_mod_cast this
      calc 10 * (l : ℝ) * (2 : ℝ) ^ l * (2 : ℝ) ^ τ
          ≤ 10 * (L : ℝ) * (2 : ℝ) ^ l * (2 : ℝ) ^ τ := by gcongr
        _ ≤ (2 : ℝ) ^ (2 * (ν / 10)) * (2 : ℝ) ^ l * (2 : ℝ) ^ τ := by gcongr
        _ = (2 : ℝ) ^ (2 * (ν / 10) + l + τ) := by rw [← pow_add, ← pow_add]
        _ ≤ (2 : ℝ) ^ (L + 1) := pow_le_pow_right₀ (by norm_num) h1
        _ = 2 * (2 : ℝ) ^ L := by rw [pow_succ]; ring
    rw [show (10 : ℝ) / (2 : ℝ) ^ τ = 5 / (2 : ℝ) ^ τ + 1 / (2 : ℝ) ^ τ + 1 / (2 : ℝ) ^ τ + 1 / (2 : ℝ) ^ τ + 2 / (2 : ℝ) ^ τ by ring]
    linarith
  -- Farey exceptional density bound for each j < k
  have hexc_bd : ∀ j < k,
      (((GSeq D κQ σ lam j \ GSeq D κQ σ lam (j + 1)).card : ℝ) / (D : ℝ)) ≤ 10 / (2 : ℝ) ^ τ := by
    intro j hj
    have hlamj_gt_κQ : κQ < lam j := by
      have h1 : F < lam j := hlam_prev_gt_F j hj
      have h2 : (κQ : ℝ) < (F : ℝ) := by linarith
      have : κQ < F := by exact_mod_cast h2
      omega
    have hsub_exc : GSeq D κQ σ lam j \ GSeq D κQ σ lam (j + 1) ⊆
        (Finset.Ico D (2 * D)).filter (fun d => d % 2 ^ lam j ∈ fareyExceptional (lam j) κQ σ) := by
      intro d hd
      rw [Finset.mem_sdiff] at hd
      have hd_base := GSeq_subset_base D κQ σ lam j hd.1
      have hd_Ico : d ∈ Finset.Ico D (2 * D) := (Finset.mem_filter.mp hd_base).1
      have hd_exc : d % 2 ^ lam j ∈ fareyExceptional (lam j) κQ σ := by
        by_contra hnot
        exact hd.2 (Finset.mem_filter.mpr ⟨hd.1, hnot⟩)
      exact Finset.mem_filter.mpr ⟨hd_Ico, hd_exc⟩
    have hσ_lt_κQ : σ < κQ := by
      have h : (σ : ℝ) < (κQ : ℝ) := by linarith
      exact_mod_cast h
    have hcard_exc := (Finset.card_le_card hsub_exc).trans
      (farey_exceptional_interval_count (D := D) (lam := lam j) (κQ := κQ) (σ := σ)
        (by omega) hσ_lt_κQ hlamj_gt_κQ)
    have hcard_R : (((GSeq D κQ σ lam j \ GSeq D κQ σ lam (j + 1)).card : ℝ)) ≤
        ((D / 2 ^ lam j : ℕ) + 1 : ℝ) * (4 * (2 : ℝ) ^ (lam j - σ) + (κQ : ℝ) * (2 : ℝ) ^ (κQ - σ)) := by
      exact_mod_cast hcard_exc
    have hκQ_pow : (κQ : ℝ) * (2 : ℝ) ^ (κQ - σ) ≤ (2 : ℝ) ^ (lam j - σ) := by
      have hκQ_le_pow : κQ ≤ 2 ^ (lam j - κQ) := by
        have hdiff : 10 ≤ lam j - κQ := by
          have hF1 : (F : ℝ) < (lam j : ℝ) := by exact_mod_cast hlam_prev_gt_F j hj
          have : (10 : ℝ) ≤ (lam j : ℝ) - (κQ : ℝ) := by linarith
          have hsub : ((lam j - κQ : ℕ) : ℝ) = (lam j : ℝ) - (κQ : ℝ) := Nat.cast_sub hlamj_gt_κQ.le
          rw [← hsub] at this; exact_mod_cast this
        have hκQ_le_sq : κQ ≤ (lam j - κQ) ^ 2 := by
          have hF1 : (F : ℝ) < (lam j : ℝ) := by exact_mod_cast hlam_prev_gt_F j hj
          have hd9 : (9 / 100 : ℝ) * (ν : ℝ) ≤ ((lam j - κQ : ℕ) : ℝ) := by
            rw [Nat.cast_sub hlamj_gt_κQ.le]; linarith
          have : (κQ : ℝ) ≤ ((lam j - κQ : ℕ) : ℝ) ^ 2 := by nlinarith
          exact_mod_cast this
        exact hκQ_le_sq.trans (nat_sq_le_two_pow hdiff)
      have hσ_le_κQ : σ ≤ κQ := hσ_lt_κQ.le
      calc (κQ : ℝ) * (2 : ℝ) ^ (κQ - σ)
          ≤ (2 : ℝ) ^ (lam j - κQ) * (2 : ℝ) ^ (κQ - σ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hκQ_le_pow) (by positivity)
        _ = (2 : ℝ) ^ (lam j - σ) := by rw [← pow_add]; congr 1; omega
    have hfac2 : 4 * (2 : ℝ) ^ (lam j - σ) + (κQ : ℝ) * (2 : ℝ) ^ (κQ - σ) ≤
        5 * (2 : ℝ) ^ (lam j - σ) := by linarith
    have hdiv_le : ((D / 2 ^ lam j : ℕ) : ℝ) ≤ (D : ℝ) / (2 : ℝ) ^ lam j := by
      simpa using (Nat.cast_div_le (α := ℝ) (m := D) (n := 2 ^ lam j))
    have hσ_le_lamj : σ ≤ lam j := by
      have hF1 : (F : ℝ) < (lam j : ℝ) := by exact_mod_cast hlam_prev_gt_F j hj
      have : (σ : ℝ) ≤ (lam j : ℝ) := by linarith
      exact_mod_cast this
    -- Split into lam j ≤ κ - 1 vs lam j > κ - 1
    by_cases hleD : lam j ≤ κ - 1
    · have h1_le : (1 : ℝ) ≤ (D : ℝ) / (2 : ℝ) ^ lam j := by
        rw [one_le_div (by positivity)]
        simp only [D, Nat.cast_pow, Nat.cast_ofNat]
        exact pow_le_pow_right₀ (by norm_num) hleD
      have hfac1 : ((D / 2 ^ lam j : ℕ) + 1 : ℝ) ≤ 2 * ((D : ℝ) / (2 : ℝ) ^ lam j) := by linarith
      rw [div_le_div_iff₀ hDpos (by positivity)]
      calc (((GSeq D κQ σ lam j \ GSeq D κQ σ lam (j + 1)).card : ℝ)) * (2 : ℝ) ^ τ
          ≤ (2 * ((D : ℝ) / (2 : ℝ) ^ lam j) * (5 * (2 : ℝ) ^ (lam j - σ))) * (2 : ℝ) ^ τ := by
            have h := hcard_R.trans (mul_le_mul hfac1 hfac2 (by positivity) (by positivity))
            exact mul_le_mul_of_nonneg_right h (by positivity)
        _ = 10 * (D : ℝ) * ((2 : ℝ) ^ (lam j - σ) * (2 : ℝ) ^ τ / (2 : ℝ) ^ lam j) := by ring
        _ ≤ 10 * (D : ℝ) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one (by positivity), ← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by
              have : (τ : ℝ) ≤ (σ : ℝ) := by linarith
              have : τ ≤ σ := by exact_mod_cast this
              omega)
        _ = 10 * (D : ℝ) := by ring
    · push Not at hleD
      have hdiv0 : D / 2 ^ lam j = 0 := Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hleD)
      have hlamj_le_lam0 : lam j ≤ lam0 := Nat.sub_le _ _
      rw [div_le_div_iff₀ hDpos (by positivity)]
      have hexp_le : lam j - σ + τ ≤ κ - 1 := by
        have hlam0_R : (lam0 : ℝ) = ((κ - 1 : ℕ) : ℝ) + 1 + (ρ : ℝ) + (τ : ℝ) := by
          have hκ_eq : (κ : ℝ) = ((κ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hκ).symm
          simp only [lam0]; push_cast; linarith
        have hlR : (lam j : ℝ) ≤ (lam0 : ℝ) := by exact_mod_cast hlamj_le_lam0
        have hsub : ((lam j - σ : ℕ) : ℝ) = (lam j : ℝ) - (σ : ℝ) := Nat.cast_sub hσ_le_lamj
        have : ((lam j - σ : ℕ) : ℝ) + (τ : ℝ) ≤ ((κ - 1 : ℕ) : ℝ) := by linarith
        exact_mod_cast this
      calc (((GSeq D κQ σ lam j \ GSeq D κQ σ lam (j + 1)).card : ℝ)) * (2 : ℝ) ^ τ
          ≤ ((0 + 1 : ℝ) * (5 * (2 : ℝ) ^ (lam j - σ))) * (2 : ℝ) ^ τ := by
            rw [hdiv0, Nat.cast_zero] at hcard_R
            exact mul_le_mul_of_nonneg_right
              (hcard_R.trans (mul_le_mul_of_nonneg_left hfac2 (by norm_num))) (by positivity)
        _ = 5 * (2 : ℝ) ^ (lam j - σ + τ) := by rw [pow_add]; ring
        _ ≤ 5 * (D : ℝ) := by
            simp only [D, Nat.cast_pow, Nat.cast_ofNat]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hexp_le) (by norm_num)
        _ ≤ 10 * (D : ℝ) := by linarith
  -- Now set up T_seq and E_seq for iter_T_bound_four
  let T_seq : ℕ → ℝ := fun j => T_level L κ R (GSeq D κQ σ lam j) (KSeq D κQ σ lam j) (lam j) β a
  let E_seq : ℕ → ℝ := fun j => (2 : ℝ) ^ (j + 7) / (2 : ℝ) ^ τ
  have hRM : 2 ^ ρ ≤ M := Nat.pow_le_pow_right (by norm_num) (by
    have h : (ρ : ℝ) ≤ (ν : ℝ) := by linarith
    exact_mod_cast h)
  have hRQM : 2 ^ ρ * 2 ^ κQ ≤ M := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by
      have h : (ρ : ℝ) + (κQ : ℝ) ≤ (ν : ℝ) := by linarith
      exact_mod_cast h)
  have hRQ_div_M : (R : ℝ) * (Q : ℝ) / (M : ℝ) ≤ 1 / (2 : ℝ) ^ τ := by
    rw [div_le_div_iff₀ hMpos (by positivity), one_mul]
    simp only [R, Q, M, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by
      have h : (ρ : ℝ) + (κQ : ℝ) + (τ : ℝ) ≤ (ν : ℝ) := by linarith
      exact_mod_cast h)
  have hR_div_M : (R : ℝ) / (M : ℝ) ≤ 1 / (2 : ℝ) ^ τ := by
    have h1 : (R : ℝ) ≤ (R : ℝ) * (Q : ℝ) := le_mul_of_one_le_right (by positivity) (by
      simp only [Q]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ κQ))
    exact (div_le_div_of_nonneg_right h1 hMpos.le).trans hRQ_div_M
  -- Base step: T_{-1}² ≤ 4 T_0 + E_0
  have h0 : (dyadicBlockAvg L κ β a) ^ 2 ≤ 4 * T_seq 0 + E_seq 0 := by
    have hstep0 := step0_vdc_trunc (L := L) (κ := κ) (ρ := ρ) (τ := τ) hκ hκL (by omega) (by omega)
      (by
        have h1 : (τ : ℝ) + 4 < (lam0 : ℝ) := by
          have : (F : ℝ) < (lam0 : ℝ) := by exact_mod_cast hlam0_gt_F
          linarith
        exact_mod_cast h1) hRM β a
    have hbl0 := hBlay_bd lam0 (Nat.sub_le _ _) le_rfl
    have hT0_eq : T_level L κ R (m₀ := 1) ((Finset.Ico D (2 * D)).filter Odd) (fun _ _ => 1) lam0 β a =
        T_seq 0 := by
      simp only [T_seq, GSeq, KSeq, lam, zero_mul, Nat.sub_zero, D, R, lam0]
    dsimp only at hstep0
    rw [hT0_eq] at hstep0
    have hE0 : 8 * (10 / (2 : ℝ) ^ τ) + 1 / (2 : ℝ) ^ τ ≤ E_seq 0 := by
      simp only [E_seq]
      rw [show (2 : ℝ) ^ (0 + 7) / (2 : ℝ) ^ τ = 128 * ((2 : ℝ) ^ τ)⁻¹ by norm_num; ring,
          show 8 * (10 / (2 : ℝ) ^ τ) + 1 / (2 : ℝ) ^ τ = 81 * ((2 : ℝ) ^ τ)⁻¹ by ring]
      have h0 : (0 : ℝ) ≤ ((2 : ℝ) ^ τ)⁻¹ := by positivity
      linarith
    linarith
  -- Inductive step: (T_j)² ≤ 4 T_{j+1} + E_{j+1} for j < k
  have hrec : ∀ j < k, (T_seq j) ^ 2 ≤ 4 * T_seq (j + 1) + E_seq (j + 1) := by
    intro j hj
    have hlam_eq : lam (j + 1) = lam j - Δ := by
      simp only [lam]
      have : (j + 1) * Δ = j * Δ + Δ := by ring
      omega
    have hlam_ge_Δ : Δ ≤ lam j := by
      have h1 : (F : ℝ) < (lam j : ℝ) := by exact_mod_cast hlam_prev_gt_F j hj
      have : (Δ : ℝ) ≤ (lam j : ℝ) := by linarith
      exact_mod_cast this
    have hlam_lt : lam (j + 1) < lam j := by omega
    have hlam_next_ge_k : lam k ≤ lam (j + 1) := by
      simp only [lam]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right Δ (by omega)) lam0
    have hlam_next_gt : τ + 4 < lam (j + 1) := by
      have h1 : (lam k : ℝ) ≤ (lam (j + 1) : ℝ) := by exact_mod_cast hlam_next_ge_k
      have : (τ : ℝ) + 4 < (lam (j + 1) : ℝ) := by linarith
      exact_mod_cast this
    have hlamj_ge1 : 1 ≤ lam j := by omega
    have hstepj := step_succ_vdc_trunc (L := L) (κ := κ) (ρ := ρ) (σ := σ) (τ := τ) (κQ := κQ)
      (m₀ := j + 1) (lam_cur := lam j) (lam_next := lam (j + 1))
      hκ hκL (by omega) (by omega) hκQ_ge hlam_ge_Δ hlam_eq hlam_lt hlam_next_gt hRQM
      (GSeq D κQ σ lam j) (GSeq D κQ σ lam (j + 1))
      (GSeq_subset_base D κQ σ lam j) (GSeq_subset_succ D κQ σ lam j)
      (KSeq D κQ σ lam j) (KStep D κQ σ lam j)
      (fun d hd => (KStep_spec hlamj_ge1 hd).1)
      (fun d hd => (KStep_spec hlamj_ge1 hd).2.1)
      (fun d hd => (KStep_spec hlamj_ge1 hd).2.2.2)
      β a
    dsimp only at hstepj
    have hbl := hBlay_bd (lam (j + 1)) hlam_next_ge_k (Nat.sub_le _ _)
    have hexc := hexc_bd j hj
    have hT_eq : T_level L κ R (GSeq D κQ σ lam (j + 1))
        (fun d => (Fin.snoc (KSeq D κQ σ lam j d) (KStep D κQ σ lam j d) : Fin (j + 1 + 1) → ℕ))
        (lam (j + 1)) β a = T_seq (j + 1) := rfl
    have hT_cur_eq : T_level L κ R (GSeq D κQ σ lam j) (KSeq D κQ σ lam j) (lam j) β a = T_seq j := rfl
    rw [hT_eq, hT_cur_eq] at hstepj
    have hE_le : 3 * (10 / (2 : ℝ) ^ τ) + 1 / (2 : ℝ) ^ τ +
        (2 : ℝ) ^ (j + 1 + 3) * (10 / (2 : ℝ) ^ τ) ≤ E_seq (j + 1) := by
      simp only [E_seq]
      have hpow1 : (2 : ℝ) ^ (j + 1 + 3) = 16 * (2 : ℝ) ^ j := by rw [pow_add]; norm_num; ring
      have hpow2 : (2 : ℝ) ^ (j + 1 + 7) = 256 * (2 : ℝ) ^ j := by rw [pow_add]; norm_num; ring
      rw [hpow1, hpow2]
      have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hinv_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ τ)⁻¹ := by positivity
      have hrew : (3 * (10 / (2 : ℝ) ^ τ) + 1 / (2 : ℝ) ^ τ + 16 * (2 : ℝ) ^ j * (10 / (2 : ℝ) ^ τ)) =
          (31 + 160 * (2 : ℝ) ^ j) * ((2 : ℝ) ^ τ)⁻¹ := by ring
      have hrew2 : 256 * (2 : ℝ) ^ j / (2 : ℝ) ^ τ = (256 * (2 : ℝ) ^ j) * ((2 : ℝ) ^ τ)⁻¹ := by ring
      rw [hrew, hrew2]
      exact mul_le_mul_of_nonneg_right (by linarith) hinv_nn
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1 + 3) := by positivity
    have hbl_mul := mul_le_mul_of_nonneg_left hbl h2pos
    linarith
  -- Apply iter_T_bound_four
  have hiter := iter_T_bound_four (k := k) (T_init := dyadicBlockAvg L κ β a) (T := T_seq) (E := E_seq)
    (dyadicBlockAvg_nonneg L κ β a)
    (fun j _ => T_level_nonneg _ _ _ _ _ _ _ _)
    (fun j _ => by simp only [E_seq]; positivity)
    h0 hrec
  -- Bound terminal term T_seq k
  have hTk_bd : T_seq k ≤
      Real.exp (-((2 : ℝ) ^ (-(((k + 1) * BP + 2 * rP : ℕ) : ℤ))) * (distInt β) ^ 2 * ((ρ / BP : ℕ) : ℝ)) +
      (2 : ℝ) ^ (-(τ : ℤ)) := by
    have hterm := terminal_Tk_bound (L := L) (κ := κ) (ρ := ρ) (r := rP) (m₀ := k + 1) (lam_k := lam k)
      hκ hκL (by omega)
      (lt_of_le_of_lt (Nat.add_le_add_right hk_le_kStar 1) (kStar_add_one_lt_two_pow_rParam θ))
      (by
        have h1 : (BP : ℝ) ≤ (ρ : ℝ) := by
          have : 100 * (BP : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν_ge_100B
          linarith
        exact_mod_cast h1)
      (by
        have : (ρ : ℝ) ≤ (lam k : ℝ) := by linarith
        exact_mod_cast this)
      (GSeq D κQ σ lam k) (GSeq_subset_base D κQ σ lam k)
      (KSeq D κQ σ lam k)
      (KSeq_odd (fun j hj => by
        have h1 : F < lam j := hlam_prev_gt_F j hj
        omega) k le_rfl)
      β a
    dsimp only at hterm
    have h2lamk_div_M : (2 : ℝ) ^ lam k / (M : ℝ) ≤ (2 : ℝ) ^ (-(τ : ℤ)) := by
      rw [zpow_neg, zpow_natCast, div_le_iff₀ hMpos]
      have hle : lam k + τ ≤ ν := by
        have h1 : (lam k : ℝ) ≤ (F : ℝ) := by exact_mod_cast hlam_k_le_F
        have : (lam k : ℝ) + (τ : ℝ) ≤ (ν : ℝ) := by linarith
        exact_mod_cast this
      calc (2 : ℝ) ^ lam k = (2 : ℝ) ^ (lam k + τ) * ((2 : ℝ) ^ τ)⁻¹ := by
            rw [pow_add, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
        _ ≤ (M : ℝ) * ((2 : ℝ) ^ τ)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            simp only [M, Nat.cast_pow, Nat.cast_ofNat]
            exact pow_le_pow_right₀ (by norm_num) hle
        _ = ((2 : ℝ) ^ τ)⁻¹ * (M : ℝ) := by ring
    exact hterm.trans (add_le_add le_rfl h2lamk_div_M)
  -- Split (T_seq k)^{2^{-(k+1)}} using rpow_half_add_le (or (a + b)^p ≤ a^p + b^p for 0 < p ≤ 1)
  have hpow_le_sum : ∀ {x y p : ℝ}, 0 ≤ x → 0 ≤ y → 0 < p → p ≤ 1 →
      (x + y) ^ p ≤ x ^ p + y ^ p := by
    intro x y p hx hy hp0 hp1
    by_cases hx0 : x = 0
    · subst hx0; simp [Real.zero_rpow hp0.ne']
    · by_cases hy0 : y = 0
      · subst hy0; simp [Real.zero_rpow hp0.ne']
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
        have hxy : 0 < x + y := by linarith
        have h1 : x / (x + y) ≤ (x / (x + y)) ^ p := by
          have hle1 : x / (x + y) ≤ 1 := (div_le_one hxy).mpr (by linarith)
          have hpos1 : 0 < x / (x + y) := div_pos hxpos hxy
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos1 hle1 hp1
        have h2 : y / (x + y) ≤ (y / (x + y)) ^ p := by
          have hle1 : y / (x + y) ≤ 1 := (div_le_one hxy).mpr (by linarith)
          have hpos1 : 0 < y / (x + y) := div_pos hypos hxy
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos1 hle1 hp1
        rw [Real.div_rpow hx hxy.le] at h1
        rw [Real.div_rpow hy hxy.le] at h2
        have hsum : 1 ≤ x ^ p / (x + y) ^ p + y ^ p / (x + y) ^ p := by
          have : x / (x + y) + y / (x + y) = 1 := by field_simp [hxy.ne']
          linarith
        rw [← add_div, one_le_div (Real.rpow_pos_of_pos hxy p)] at hsum
        exact hsum
  have hp_pos : ∀ j : ℕ, (0 : ℝ) < (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) := fun _ => by positivity
  have hp_le1 : ∀ j : ℕ, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) ≤ 1 := fun j => by
    rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  -- Compare terminal exponential term with exp(-cL * distInt(β)² * L)
  have hterm_exp :
      (Real.exp (-((2 : ℝ) ^ (-(((k + 1) * BP + 2 * rP : ℕ) : ℤ))) * (distInt β) ^ 2 * ((ρ / BP : ℕ) : ℝ))) ^
        ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ≤
      Real.exp (-cL * (distInt β) ^ 2 * (L : ℝ)) := by
    rw [← Real.exp_mul]
    apply Real.exp_le_exp.mpr
    have hρB_ge : (1 / 100 : ℝ) * (ν : ℝ) / (BP : ℝ) ≤ ((ρ / BP : ℕ) : ℝ) := by
      have hBP_pos : (0 : ℝ) < (BP : ℝ) := by simp only [BP, BParam]; positivity
      have h1 : BP * (ρ / BP) + BP ≥ ρ := by
        have hdm := Nat.div_add_mod ρ BP
        have hBP_pos_nat : 0 < BP := by change 0 < 2 * rP + 2; omega
        have hlt := Nat.mod_lt ρ hBP_pos_nat
        omega
      have h1R : (ρ : ℝ) ≤ (BP : ℝ) * ((ρ / BP : ℕ) : ℝ) + (BP : ℝ) := by exact_mod_cast h1
      have h100B : 100 * (BP : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν_ge_100B
      rw [div_le_iff₀ hBP_pos]
      linarith
    have hcL_le : cL ≤ (1 / 100 : ℝ) * δ /
        ((BP : ℝ) * (2 : ℝ) ^ (kS + 1 + (kS + 1) * BP + 2 * rP)) := min_le_right _ _
    have hexp_mon : (2 : ℝ) ^ (-((kS + 1 + (kS + 1) * BP + 2 * rP : ℕ) : ℤ)) ≤
        (2 : ℝ) ^ (-(((k + 1) * BP + 2 * rP : ℕ) : ℤ)) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      apply zpow_le_zpow_right₀ (by norm_num)
      have h1 : (k + 1) * BP + 2 * rP + (k + 1) ≤ kS + 1 + (kS + 1) * BP + 2 * rP := by
        have hmul : (k + 1) * BP ≤ (kS + 1) * BP := Nat.mul_le_mul_right BP (by omega)
        omega
      omega
    have hmain : cL * (L : ℝ) ≤
        ((2 : ℝ) ^ (-(((k + 1) * BP + 2 * rP : ℕ) : ℤ)) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) *
        ((ρ / BP : ℕ) : ℝ) := by
      have hBP_pos : (0 : ℝ) < (BP : ℝ) := by simp only [BP, BParam]; positivity
      calc cL * (L : ℝ)
          ≤ ((1 / 100 : ℝ) * δ / ((BP : ℝ) * (2 : ℝ) ^ (kS + 1 + (kS + 1) * BP + 2 * rP))) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right hcL_le (by positivity)
        _ = (2 : ℝ) ^ (-((kS + 1 + (kS + 1) * BP + 2 * rP : ℕ) : ℤ)) * ((1 / 100 : ℝ) * (δ * (L : ℝ)) / (BP : ℝ)) := by
            rw [zpow_neg, zpow_natCast]; ring
        _ ≤ (2 : ℝ) ^ (-((kS + 1 + (kS + 1) * BP + 2 * rP : ℕ) : ℤ)) * ((1 / 100 : ℝ) * (ν : ℝ) / (BP : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact div_le_div_of_nonneg_right (by linarith) hBP_pos.le
        _ ≤ ((2 : ℝ) ^ (-(((k + 1) * BP + 2 * rP : ℕ) : ℤ)) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) *
            ((ρ / BP : ℕ) : ℝ) :=
            mul_le_mul hexp_mon hρB_ge (by positivity) (by positivity)
    have hsq := mul_le_mul_of_nonneg_left hmain (sq_nonneg (distInt β))
    linarith
  -- Compare 2^{-τ * 2^{-(j+1)}} ≤ 2^{-cL * L} for all j ≤ k
  have h2_decay : ∀ j ≤ k,
      ((2 : ℝ) ^ (-(τ : ℤ))) ^ ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) ≤ (2 : ℝ) ^ (-cL * (L : ℝ)) := by
    intro j hj
    rw [← Real.rpow_intCast (2 : ℝ) (-(τ : ℤ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Int.cast_neg, Int.cast_natCast]
    have hcL_le : cL ≤ (1 / 100 : ℝ) * δ /
        ((BP : ℝ) * (2 : ℝ) ^ (kS + 1 + (kS + 1) * BP + 2 * rP)) := min_le_right _ _
    have hBP_ge2 : (2 : ℝ) ≤ (BP : ℝ) := by simp only [BP, BParam]; push_cast; linarith
    have hpow_ge : (2 : ℝ) ^ (j + 1) ≤ (BP : ℝ) * (2 : ℝ) ^ (kS + 1 + (kS + 1) * BP + 2 * rP) := by
      calc (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (kS + 1 + (kS + 1) * BP + 2 * rP) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (BP : ℝ) * (2 : ℝ) ^ (kS + 1 + (kS + 1) * BP + 2 * rP) :=
            le_mul_of_one_le_left (by positivity) (by linarith)
    have h1 : cL * (L : ℝ) ≤ (1 / 100 : ℝ) * (ν : ℝ) * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      calc cL * (L : ℝ)
          ≤ ((1 / 100 : ℝ) * δ / ((BP : ℝ) * (2 : ℝ) ^ (kS + 1 + (kS + 1) * BP + 2 * rP))) * (L : ℝ) :=
            mul_le_mul_of_nonneg_right hcL_le (by positivity)
        _ ≤ ((1 / 100 : ℝ) * δ / (2 : ℝ) ^ (j + 1)) * (L : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
        _ = (1 / 100 : ℝ) * (δ * (L : ℝ)) * ((2 : ℝ) ^ (j + 1))⁻¹ := by ring
        _ ≤ (1 / 100 : ℝ) * (ν : ℝ) * ((2 : ℝ) ^ (j + 1))⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    have hτ_ge : (1 / 100 : ℝ) * (ν : ℝ) ≤ (τ : ℝ) := by linarith
    have h2 : (1 / 100 : ℝ) * (ν : ℝ) * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) ≤
        (τ : ℝ) * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) :=
      mul_le_mul_of_nonneg_right hτ_ge (by positivity)
    linarith
  -- Bound each E_seq j ^{2^{-(j+1)}} ≤ 16 * 2^{-cL * L}
  have hEj_bd : ∀ j ∈ Finset.range (k + 1),
      (E_seq j) ^ ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) ≤ 16 * (2 : ℝ) ^ (-cL * (L : ℝ)) := by
    intro j hj
    have hjk : j ≤ k := by rw [Finset.mem_range] at hj; omega
    have hE_eq : E_seq j = (2 : ℝ) ^ (j + 7) * (2 : ℝ) ^ (-(τ : ℤ)) := by
      simp only [E_seq, zpow_neg, zpow_natCast, div_eq_mul_inv]
    rw [hE_eq, Real.mul_rpow (by positivity) (by positivity)]
    have hpref : ((2 : ℝ) ^ (j + 7)) ^ ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) ≤ 16 := by
      rw [← Real.rpow_natCast (2 : ℝ) (j + 7), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      calc (2 : ℝ) ^ (((j + 7 : ℕ) : ℝ) * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)))
          ≤ (2 : ℝ) ^ (4 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            rw [zpow_neg, zpow_natCast, mul_inv_le_iff₀ (by positivity)]
            have hnat : j + 7 ≤ 4 * 2 ^ (j + 1) := by
              have h1 := nat_lt_two_pow (j + 1)
              have h2 : 2 ≤ 2 ^ (j + 1) := by
                calc 2 = 2 ^ 1 := (pow_one 2).symm
                  _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
              omega
            exact_mod_cast hnat
        _ = 16 := by norm_num
    exact mul_le_mul hpref (h2_decay j hjk) (by positivity) (by norm_num)
  -- Final assembly
  have hTk_pow : (T_seq k) ^ ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ≤
      Real.exp (-cL * (distInt β) ^ 2 * (L : ℝ)) + (2 : ℝ) ^ (-cL * (L : ℝ)) := by
    calc (T_seq k) ^ ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))
        ≤ (Real.exp (-((2 : ℝ) ^ (-(((k + 1) * BP + 2 * rP : ℕ) : ℤ))) * (distInt β) ^ 2 * ((ρ / BP : ℕ) : ℝ)) +
            (2 : ℝ) ^ (-(τ : ℤ))) ^ ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) :=
          Real.rpow_le_rpow (T_level_nonneg _ _ _ _ _ _ _ _) hTk_bd (hp_pos k).le
      _ ≤ (Real.exp (-((2 : ℝ) ^ (-(((k + 1) * BP + 2 * rP : ℕ) : ℤ))) * (distInt β) ^ 2 * ((ρ / BP : ℕ) : ℝ))) ^
            ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) +
          ((2 : ℝ) ^ (-(τ : ℤ))) ^ ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) :=
          hpow_le_sum (by positivity) (by positivity) (hp_pos k) (hp_le1 k)
      _ ≤ Real.exp (-cL * (distInt β) ^ 2 * (L : ℝ)) + (2 : ℝ) ^ (-cL * (L : ℝ)) :=
          add_le_add hterm_exp (h2_decay k le_rfl)
  have hsum_E : ∑ j ∈ Finset.range (k + 1), (E_seq j) ^ ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) ≤
      16 * ((kS + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-cL * (L : ℝ)) := by
    calc ∑ j ∈ Finset.range (k + 1), (E_seq j) ^ ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)))
        ≤ ∑ _j ∈ Finset.range (k + 1), (16 * (2 : ℝ) ^ (-cL * (L : ℝ))) :=
          Finset.sum_le_sum hEj_bd
      _ = ((k + 1 : ℕ) : ℝ) * (16 * (2 : ℝ) ^ (-cL * (L : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((kS + 1 : ℕ) : ℝ) * (16 * (2 : ℝ) ^ (-cL * (L : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Nat.add_le_add_right hk_le_kStar 1)
      _ = 16 * ((kS + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-cL * (L : ℝ)) := by ring
  linarith

/-! ## Section 3: Full Proposition `prop:gem3a2-large` -/

/-- Trivial bound `dyadicBlockAvg L κ β a ≤ 1` for all `1 ≤ κ`, `κ - 1 ≤ L`. -/
lemma dyadicBlockAvg_le_one {L κ : ℕ} (hκ : 1 ≤ κ) (hκL : κ - 1 ≤ L) (β : ℝ) (a : ℕ → ℕ) :
    dyadicBlockAvg L κ β a ≤ 1 := by
  set D : ℕ := 2 ^ (κ - 1)
  set M : ℕ := 2 ^ (L - (κ - 1))
  have hDM : (D : ℝ) * (M : ℝ) = (2 : ℝ) ^ L := by
    simp only [D, M, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, Nat.add_sub_cancel' hκL]
  unfold dyadicBlockAvg
  rw [← hDM]
  set S_d := (Finset.Ico D (2 * D)).filter Odd
  have hSd_card : (S_d.card : ℝ) ≤ (D : ℝ) := by
    have h1 : S_d.card ≤ (Finset.Ico D (2 * D)).card := Finset.card_filter_le _ _
    rw [Nat.card_Ico, show 2 * D - D = D by omega] at h1
    exact_mod_cast h1
  have hsum : (∑ d ∈ S_d, ‖∑ m ∈ Finset.range (apLen L d (a d)),
      ee (β * (s (m * d + a d % d) : ℝ))‖) ≤ (D : ℝ) * (M : ℝ) := by
    calc (∑ d ∈ S_d, ‖∑ m ∈ Finset.range (apLen L d (a d)),
            ee (β * (s (m * d + a d % d) : ℝ))‖)
        ≤ ∑ _d ∈ S_d, (M : ℝ) := by
          apply Finset.sum_le_sum; intro d hd
          have hd_ge : D ≤ d := (Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1).1
          have hMd : apLen L d (a d) ≤ M := apLen_le_div hκ hκL hd_ge
          calc ‖∑ m ∈ Finset.range (apLen L d (a d)), ee (β * (s (m * d + a d % d) : ℝ))‖
              ≤ ∑ m ∈ Finset.range (apLen L d (a d)), ‖ee (β * (s (m * d + a d % d) : ℝ))‖ :=
                norm_sum_le _ _
            _ = (apLen L d (a d) : ℝ) := by simp [norm_ee]
            _ ≤ (M : ℝ) := by exact_mod_cast hMd
      _ = (S_d.card : ℝ) * (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_right hSd_card (by positivity)
  have hpos : (0 : ℝ) < (D : ℝ) * (M : ℝ) := by positivity
  calc ((D : ℝ) * (M : ℝ))⁻¹ * ∑ d ∈ S_d, ‖∑ m ∈ Finset.range (apLen L d (a d)),
        ee (β * (s (m * d + a d % d) : ℝ))‖
      ≤ ((D : ℝ) * (M : ℝ))⁻¹ * ((D : ℝ) * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- **Paper D2 Proposition `prop:gem3a2-large` (Full Unconditional Statement)**:
For every `0 < θ < 1`, there exist constants `c > 0` and `C > 0` such that for all
`L ≥ 1`, `1 ≤ κ ≤ ⌊θ L⌋₊ + 1`, `β : ℝ`, and `a : ℕ → ℕ`,
`dyadicBlockAvg L κ β a ≤ C * (exp (-c * distInt(β)² * L) + 2^(-c * L))`. -/
theorem gem3a2_large {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ L κ : ℕ, 1 ≤ L → 1 ≤ κ → κ ≤ ⌊θ * (L : ℝ)⌋₊ + 1 →
        ∀ (β : ℝ) (a : ℕ → ℕ),
          dyadicBlockAvg L κ β a ≤
            C * (Real.exp (-c * (distInt β) ^ 2 * (L : ℝ)) + (2 : ℝ) ^ (-c * (L : ℝ))) := by
  refine ⟨cLarge θ, max (max 7 (4 + 64 * ((kStar θ + 1 : ℕ) : ℝ))) ((2 : ℝ) ^ (cLarge θ * (L6 θ : ℝ))),
    cLarge_pos hθ1, by positivity, ?_⟩
  intro L κ _hL hκ hκ_le β a
  set c := cLarge θ
  set C := max (max 7 (4 + 64 * ((kStar θ + 1 : ℕ) : ℝ))) ((2 : ℝ) ^ (c * (L6 θ : ℝ)))
  have hC_ge7 : 7 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC_ge_k : 4 + 64 * ((kStar θ + 1 : ℕ) : ℝ) ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC_ge_L6 : (2 : ℝ) ^ (c * (L6 θ : ℝ)) ≤ C := le_max_right _ _
  have hκL : κ - 1 ≤ L := by
    have h1 : κ - 1 ≤ ⌊θ * (L : ℝ)⌋₊ := by omega
    have h2 : ((κ - 1 : ℕ) : ℝ) ≤ θ * (L : ℝ) :=
      (by exact_mod_cast h1 : ((κ - 1 : ℕ) : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have h3 : ((κ - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by nlinarith
    exact_mod_cast h3
  by_cases hL_ge : L6 θ ≤ L
  · have hL2000 : 2000 ≤ L := by
      have hδ : 0 < 1 - θ := by linarith
      have h1 : (2000 : ℝ) ≤ (L6 θ : ℝ) := by
        have h2 : (2000 : ℝ) / (1 - θ) ≤ (L6 θ : ℝ) := by
          unfold L6
          exact (div_le_div_of_nonneg_right (le_max_left _ _) hδ.le).trans (Nat.le_ceil _)
        have h3 : (2000 : ℝ) ≤ (2000 : ℝ) / (1 - θ) := by
          rw [le_div_iff₀ hδ]; nlinarith
        linarith
      exact (by exact_mod_cast h1 : 2000 ≤ L6 θ).trans hL_ge
    by_cases hcase1 : κ - 1 ≤ ⌊(49 / 100 : ℝ) * (L : ℝ)⌋₊
    · have h1 := gem3a2_case1 hL2000 hκ hcase1 (cLarge_pos hθ1) (cLarge_le_case1 θ) β a
      have hexp_pos : 0 < Real.exp (-c * (distInt β) ^ 2 * (L : ℝ)) := Real.exp_pos _
      have h2_pos : 0 < (2 : ℝ) ^ (-c * (L : ℝ)) := by positivity
      calc dyadicBlockAvg L κ β a
          ≤ 3 * Real.exp (-c * (distInt β) ^ 2 * (L : ℝ)) + 7 * (2 : ℝ) ^ (-c * (L : ℝ)) := h1
        _ ≤ C * Real.exp (-c * (distInt β) ^ 2 * (L : ℝ)) + C * (2 : ℝ) ^ (-c * (L : ℝ)) := by
            nlinarith
        _ = C * (Real.exp (-c * (distInt β) ^ 2 * (L : ℝ)) + (2 : ℝ) ^ (-c * (L : ℝ))) := by ring
    · push Not at hcase1
      have h2 := gem3a2_case2 hθ0 hθ1 hL_ge hκ hcase1 hκ_le β a
      have hexp_pos : 0 < Real.exp (-c * (distInt β) ^ 2 * (L : ℝ)) := Real.exp_pos _
      have h2_pos : 0 < (2 : ℝ) ^ (-c * (L : ℝ)) := by positivity
      calc dyadicBlockAvg L κ β a
          ≤ 4 * Real.exp (-c * (distInt β) ^ 2 * (L : ℝ)) +
            (4 + 64 * ((kStar θ + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-c * (L : ℝ)) := h2
        _ ≤ C * Real.exp (-c * (distInt β) ^ 2 * (L : ℝ)) + C * (2 : ℝ) ^ (-c * (L : ℝ)) := by
            nlinarith
        _ = C * (Real.exp (-c * (distInt β) ^ 2 * (L : ℝ)) + (2 : ℝ) ^ (-c * (L : ℝ))) := by ring
  · push Not at hL_ge
    have htriv := dyadicBlockAvg_le_one hκ hκL β a
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * (L6 θ : ℝ)) * (2 : ℝ) ^ (-c * (L : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hexp : 0 ≤ c * (L6 θ : ℝ) + -c * (L : ℝ) := by
        have hL_lt : (L : ℝ) ≤ (L6 θ : ℝ) := by exact_mod_cast hL_ge.le
        have hc_pos : 0 < c := cLarge_pos hθ1
        nlinarith
      exact Real.one_le_rpow (by norm_num) hexp
    have hexp_nn : 0 ≤ Real.exp (-c * (distInt β) ^ 2 * (L : ℝ)) := (Real.exp_pos _).le
    have h2_pos : 0 < (2 : ℝ) ^ (-c * (L : ℝ)) := by positivity
    calc dyadicBlockAvg L κ β a
        ≤ 1 := htriv
      _ ≤ (2 : ℝ) ^ (c * (L6 θ : ℝ)) * (2 : ℝ) ^ (-c * (L : ℝ)) := h1
      _ ≤ C * (2 : ℝ) ^ (-c * (L : ℝ)) := mul_le_mul_of_nonneg_right hC_ge_L6 h2_pos.le
      _ ≤ C * (Real.exp (-c * (distInt β) ^ 2 * (L : ℝ)) + (2 : ℝ) ^ (-c * (L : ℝ))) := by
          have : 0 ≤ C := by linarith
          nlinarith

/-! ## Axiom audit -/

#print axioms gem3a2_case2
#print axioms gem3a2_large

end DigitSums.D2Gem3aLarge
