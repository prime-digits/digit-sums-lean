import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.DiophantineMean
import DigitSums.H1.QuarterD3
import DigitSums.H1.TwoLongFactors
import DigitSums.H1.FreeFactor

/-!
# The small-denominator sum of `thm:quarter` via the `D3` estimate

Source: `Paper1-v2.5-final.tex`, proof of `thm:quarter`, the `d ≤ D₀` branch: after the
arithmetic-progression bound, what is left is the sum
`Σ_{q∼Q} Σ_{0<|h|≤8K} Σ_{m | q, m ≤ L₀} min(1, (C/m ‖m q h ξ‖)⁻¹)`, and writing `q = m v`
turns it into blocks of the shape treated by `quarter_d3` (`QuarterD3.lean`).

Rigor: [Formal] (Lean, fully proved). The block decomposition `m ∼ 2^i`, `i ≲ log N`, loses a
factor `log N`, absorbed by halving the exponent.
-/

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

/-- The `d ≤ D₀` sum left after the progression bound: `q ∼ Q`, `h ∈ E_q`, `m | q`, `m ≤ L₀`. -/
def d3Sum (ξ C Q L0 : ℝ) (Eof : ℕ → Finset ℤ) : ℝ :=
  ∑ q ∈ Spec.dyadic Q, ∑ h ∈ Eof q,
    ∑ m ∈ q.divisors.filter (fun m : ℕ => (m : ℝ) ≤ L0),
      sawMin (C / m) ((m : ℝ) * (ξ * (((q : ℤ) * h : ℤ) : ℝ)))

namespace TernaryD3Aux

lemma saw_nonneg (J x : ℝ) (hJ : 0 ≤ J) : 0 ≤ sawMin J x := FreeFactorAux.sawMin_nonneg J x hJ

lemma saw_anti (J J' x : ℝ) (hJ : 0 < J) (hJJ : J ≤ J') : sawMin J' x ≤ sawMin J x := by
  unfold sawMin
  split_ifs with h
  · exact le_rfl
  · have hd : 0 < Spec.dnint x := lt_of_le_of_ne (RecurrenceLinearAux.dnint_nonneg x) (Ne.symm h)
    apply min_le_min le_rfl
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right hJJ hd.le

/-- Symmetric sums over `h ≠ 0`, `|h| ≤ M`: at most twice the sum over `1 ≤ n ≤ M`. -/
lemma sym_sum (E : Finset ℤ) (M : ℕ) (hE : ∀ h ∈ E, h ≠ 0 ∧ h.natAbs ≤ M) (g : ℕ → ℝ)
    (hg : ∀ n, 0 ≤ g n) : ∑ h ∈ E, g h.natAbs ≤ 2 * ∑ n ∈ Finset.Icc 1 M, g n := by
  have hmaps : ∀ h ∈ E, h.natAbs ∈ Finset.Icc 1 M := by
    intro h hh
    obtain ⟨h0, hM⟩ := hE h hh
    simp only [Finset.mem_Icc]
    exact ⟨Int.natAbs_pos.2 h0, hM⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have hc : (E.filter (fun h => h.natAbs = n)).card ≤ 2 := by
    calc (E.filter (fun h => h.natAbs = n)).card ≤ ({(n : ℤ), -(n : ℤ)} : Finset ℤ).card := by
          apply Finset.card_le_card
          intro h hh
          simp only [Finset.mem_filter] at hh
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases Int.natAbs_eq h with h1 | h1
          · left; rw [h1, hh.2]
          · right; rw [h1, hh.2]
      _ ≤ 2 := Finset.card_le_two
  calc ∑ h ∈ E.filter (fun h => h.natAbs = n), g h.natAbs
      = ∑ h ∈ E.filter (fun h => h.natAbs = n), g n := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [(Finset.mem_filter.1 hh).2]
    _ = (E.filter (fun h => h.natAbs = n)).card * g n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * g n := by
        apply mul_le_mul_of_nonneg_right _ (hg n)
        exact_mod_cast hc

lemma dnint_four (y : ℝ) : Spec.dnint (4 * y) ≤ 4 * Spec.dnint y := by
  calc Spec.dnint (4 * y) ≤ |4 * y - ((4 * round y : ℤ) : ℝ)| :=
        RecurrenceLinearAux.dnint_le_abs_sub _ _
    _ = 4 * Spec.dnint y := by
        unfold Spec.dnint
        push_cast
        rw [show 4 * y - 4 * (round y : ℝ) = 4 * (y - round y) by ring, abs_mul]
        norm_num

lemma height_quarter (N ξ σ : ℝ) (hN : 1 ≤ N) (hH : Spec.heightAtLeast N ξ (N ^ σ))
    (h4 : 4 ≤ N ^ (σ / 2)) : Spec.heightAtLeast N (ξ / 4) (N ^ (σ / 2)) := by
  intro j hj
  have h1 := hH j hj
  have h2 := dnint_four ((j : ℝ) * (ξ / 4))
  rw [show 4 * ((j : ℝ) * (ξ / 4)) = (j : ℝ) * ξ by ring] at h2
  have hsq : N ^ σ = N ^ (σ / 2) * N ^ (σ / 2) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  have hp : 0 ≤ N ^ (σ / 2) := by positivity
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hN0 : 0 ≤ N := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hN0]

lemma height_mono (N ξ σ : ℝ) (hN : 1 ≤ N) (hσ : 0 ≤ σ) (hH : Spec.heightAtLeast N ξ (N ^ σ)) :
    Spec.heightAtLeast N ξ (N ^ (σ / 2)) := by
  intro j hj
  refine le_trans ?_ (hH j hj)
  exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

lemma dyadic_pow (i : ℕ) : Spec.dyadic ((2 : ℝ) ^ i) = Finset.Ioc (2 ^ i) (2 ^ (i + 1)) := by
  unfold Spec.dyadic
  rw [show (2 : ℝ) * 2 ^ i = ((2 ^ (i + 1) : ℕ) : ℝ) by push_cast; ring,
    show ((2 : ℝ) ^ i) = ((2 ^ i : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast,
    Nat.floor_natCast]

/-- Every `2 ≤ m ≤ L₀` lies in a block `(2^i, 2^{i+1}]` with `i ≤ log₂ ⌊L₀⌋`. -/
lemma block_of (L0 : ℝ) (m : ℕ) (hm : 2 ≤ m) (hmL : (m : ℝ) ≤ L0) :
    ∃ i ∈ Finset.range (Nat.log 2 ⌊L0⌋₊ + 1), m ∈ Spec.dyadic ((2 : ℝ) ^ i) := by
  have hmf : m ≤ ⌊L0⌋₊ := Nat.le_floor hmL
  refine ⟨Nat.log 2 (m - 1), ?_, ?_⟩
  · simp only [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  · rw [dyadic_pow, Finset.mem_Ioc]
    have h1 := Nat.pow_log_le_self 2 (show m - 1 ≠ 0 by omega)
    have h2 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) (m - 1)
    omega

lemma split_m (L0 : ℝ) (S : Finset ℕ) (hS : ∀ m ∈ S, 1 ≤ m ∧ (m : ℝ) ≤ L0) (F : ℕ → ℝ)
    (hF : ∀ m, 0 ≤ F m) :
    ∑ m ∈ S, F m ≤ F 1 + ∑ i ∈ Finset.range (Nat.log 2 ⌊L0⌋₊ + 1),
      ∑ m ∈ S.filter (fun m => m ∈ Spec.dyadic ((2 : ℝ) ^ i)), F m := by
  set T := Nat.log 2 ⌊L0⌋₊ + 1
  have hpt : ∀ m ∈ S, F m ≤ (if m = 1 then F 1 else 0) +
      ∑ i ∈ Finset.range T, (if m ∈ Spec.dyadic ((2 : ℝ) ^ i) then F m else 0) := by
    intro m hm
    have hnn : 0 ≤ ∑ i ∈ Finset.range T, (if m ∈ Spec.dyadic ((2 : ℝ) ^ i) then F m else 0) :=
      Finset.sum_nonneg (fun i _ => by split_ifs; exacts [hF m, le_rfl])
    by_cases h1 : m = 1
    · subst h1; simp only [if_true]; linarith
    · rw [if_neg h1, zero_add]
      obtain ⟨i, hi, hmi⟩ := block_of L0 m (by have := (hS m hm).1; omega) (hS m hm).2
      have := Finset.single_le_sum (f := fun i =>
        (if m ∈ Spec.dyadic ((2 : ℝ) ^ i) then F m else 0))
        (fun i _ => by split_ifs; exacts [hF m, le_rfl]) hi
      simp only [if_pos hmi] at this
      exact this
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  apply add_le_add
  · rw [Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact hF 1
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_filter]

lemma reindex (Q L : ℝ) (hL : 1 ≤ L) (hQ : 0 < Q) (m : ℕ) (hm : m ∈ Spec.dyadic L) (G : ℕ → ℝ)
    (hG : ∀ q, 0 ≤ G q) :
    ∑ q ∈ (Spec.dyadic Q).filter (fun q => m ∣ q), G q ≤
      ∑ v ∈ Spec.dyadic (Q / 2 / L), G (m * v) + ∑ v ∈ Spec.dyadic (Q / L), G (m * v) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hmL : L < m ∧ (m : ℝ) ≤ 2 * L := by
    unfold Spec.dyadic at hm
    rw [Finset.mem_Ioc] at hm
    exact ⟨(Nat.floor_lt hL0.le).1 hm.1, (Nat.le_floor_iff (by linarith)).1 hm.2⟩
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := by linarith [hmL.1]
    exact_mod_cast this
  have hsub : (Spec.dyadic Q).filter (fun q => m ∣ q) ⊆
      (Finset.Ioc ⌊Q / 2 / L⌋₊ ⌊2 * (Q / L)⌋₊).image (fun v => m * v) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨⟨v, rfl⟩, hq1⟩ := hq.symm
    unfold Spec.dyadic at hq1
    rw [Finset.mem_Ioc] at hq1
    have hq1' : Q < ((m * v : ℕ) : ℝ) := (Nat.floor_lt hQ.le).1 hq1.1
    have hq2' : ((m * v : ℕ) : ℝ) ≤ 2 * Q := (Nat.le_floor_iff (by linarith)).1 hq1.2
    push_cast at hq1' hq2'
    have hv0 : (0 : ℝ) ≤ v := by positivity
    rw [Finset.mem_image]
    refine ⟨v, ?_, rfl⟩
    rw [Finset.mem_Ioc]
    constructor
    · rw [Nat.floor_lt (by positivity), div_div, div_lt_iff₀ (by positivity)]
      nlinarith [hmL.2]
    · rw [Nat.le_floor_iff (by positivity), ← mul_div_assoc, le_div_iff₀ hL0]
      nlinarith [hmL.1]
  have hinj : Set.InjOn (fun v => m * v) ↑(Finset.Ioc ⌊Q / 2 / L⌋₊ ⌊2 * (Q / L)⌋₊) := by
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hm0 hab
  calc ∑ q ∈ (Spec.dyadic Q).filter (fun q => m ∣ q), G q
      ≤ ∑ q ∈ (Finset.Ioc ⌊Q / 2 / L⌋₊ ⌊2 * (Q / L)⌋₊).image (fun v => m * v), G q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hG q)
    _ = ∑ v ∈ Finset.Ioc ⌊Q / 2 / L⌋₊ ⌊2 * (Q / L)⌋₊, G (m * v) := Finset.sum_image hinj
    _ = ∑ v ∈ Spec.dyadic (Q / 2 / L), G (m * v) + ∑ v ∈ Spec.dyadic (Q / L), G (m * v) := by
        have h2 : 2 * (Q / 2 / L) = Q / L := by field_simp
        have hab : ⌊Q / 2 / L⌋₊ ≤ ⌊Q / L⌋₊ := Nat.floor_le_floor (by
          apply div_le_div_of_nonneg_right _ hL0.le; linarith)
        have hbc : ⌊Q / L⌋₊ ≤ ⌊2 * (Q / L)⌋₊ := Nat.floor_le_floor (by
          have : 0 ≤ Q / L := by positivity
          linarith)
        unfold Spec.dyadic
        rw [h2, ← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
          Finset.Ioc_union_Ioc_eq_Ioc hab hbc]

lemma saw_rewrite (C L ξ : ℝ) (hC : 0 < C) (hL : 1 ≤ L) (m v n : ℕ) (hm : m ∈ Spec.dyadic L) :
    sawMin (C / m) ((m : ℝ) * (ξ * ((((m * v : ℕ) : ℤ) * (n : ℤ) : ℤ) : ℝ))) ≤
      sawMin (C / 2 / L) ((m : ℝ) ^ 2 * v * n * ξ) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hmL : L < m ∧ (m : ℝ) ≤ 2 * L := by
    unfold Spec.dyadic at hm
    rw [Finset.mem_Ioc] at hm
    exact ⟨(Nat.floor_lt hL0.le).1 hm.1, (Nat.le_floor_iff (by linarith)).1 hm.2⟩
  have hm0 : (0 : ℝ) < m := by linarith [hmL.1]
  rw [show (m : ℝ) * (ξ * ((((m * v : ℕ) : ℤ) * (n : ℤ) : ℤ) : ℝ)) = (m : ℝ) ^ 2 * v * n * ξ by
    push_cast; ring]
  apply saw_anti _ _ _ (by positivity)
  rw [div_div]
  exact div_le_div_of_nonneg_left hC.le hm0 hmL.2

lemma block (c C0 κ σ' : ℝ)
    (hq3 : ∀ (N ξ L Q K C : ℝ), 2 ≤ N → Spec.heightAtLeast N ξ (N ^ σ') →
      1 ≤ L → L * N ^ κ ≤ Q → L * N ^ κ ≤ C → N ^ κ ≤ K → N ≤ C * K * Q → C * K * Q ≤ 4 * N →
      (∑ m ∈ Spec.dyadic L, ∑ v ∈ Spec.dyadic (Q / L), ∑ h ∈ Finset.Icc 1 ⌊K⌋₊,
          sawMin (C / L) ((m : ℝ) ^ 2 * v * h * ξ)) ≤ C0 * N ^ (-c) * (Q * K))
    (N ξ Q K C L : ℝ) (hN : 2 ≤ N) (hH : Spec.heightAtLeast N ξ (N ^ σ')) (hL : 1 ≤ L)
    (hLQ : L * N ^ κ ≤ Q / 2) (hLC : L * N ^ κ ≤ C / 2) (hK : N ^ κ ≤ 8 * K)
    (hCKQ : C * K * Q = N) :
    ∑ m ∈ Spec.dyadic L, ∑ q ∈ (Spec.dyadic Q).filter (fun q => m ∣ q),
      ∑ n ∈ Finset.Icc 1 ⌊8 * K⌋₊,
        sawMin (C / m) ((m : ℝ) * (ξ * ((((q : ℕ) : ℤ) * (n : ℤ) : ℤ) : ℝ))) ≤
      C0 * N ^ (-c) * (Q / 2 * (8 * K)) + C0 * N ^ (-c) * (Q * (8 * K)) := by
  have hNk : 0 < N ^ κ := by positivity
  have hQ : 0 < Q := by nlinarith
  have hC : 0 < C := by nlinarith
  have hN0 : 0 < N := by linarith
  have h1 := hq3 N ξ L (Q / 2) (8 * K) (C / 2) hN hH hL hLQ hLC hK (by nlinarith) (by nlinarith)
  have h2 := hq3 N ξ L Q (8 * K) (C / 2) hN hH hL (by linarith) hLC hK (by nlinarith)
    (by nlinarith)
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro m hm
  refine (reindex Q L hL hQ m hm _ (fun q => Finset.sum_nonneg (fun n _ =>
    saw_nonneg _ _ (by positivity)))).trans ?_
  apply add_le_add <;>
  · apply Finset.sum_le_sum
    intro v _
    apply Finset.sum_le_sum
    intro n _
    exact saw_rewrite C L ξ hC hL m v n hm

lemma blocks_count (L0 N c : ℝ) (hL0 : 1 ≤ L0) (hLN : L0 ≤ N) (hc : 0 < c) :
    ((Nat.log 2 ⌊L0⌋₊ + 1 : ℕ) : ℝ) + 1 ≤ (2 + 4 / c) * N ^ (c / 2) := by
  have hN1 : 1 ≤ N := le_trans hL0 hLN
  have hf : ⌊L0⌋₊ ≠ 0 := by
    have := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ L0 by simpa using hL0); omega
  have hp : ((2 ^ Nat.log 2 ⌊L0⌋₊ : ℕ) : ℝ) ≤ N := by
    calc ((2 ^ Nat.log 2 ⌊L0⌋₊ : ℕ) : ℝ) ≤ (⌊L0⌋₊ : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 hf
      _ ≤ L0 := Nat.floor_le (by linarith)
      _ ≤ N := hLN
  push_cast at hp
  have hlog : (Nat.log 2 ⌊L0⌋₊ : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hp
  have h2 := Real.log_two_gt_d9
  have hlN : Real.log N ≤ N ^ (c / 2) / (c / 2) := Real.log_le_rpow_div (by linarith) (by positivity)
  have hNc : 1 ≤ N ^ (c / 2) := Real.one_le_rpow hN1 (by positivity)
  have hk : (Nat.log 2 ⌊L0⌋₊ : ℝ) ≤ 2 * Real.log N := by
    have h0 : (0 : ℝ) ≤ Nat.log 2 ⌊L0⌋₊ := by positivity
    nlinarith
  have hdiv : N ^ (c / 2) / (c / 2) = 2 / c * N ^ (c / 2) := by field_simp
  push_cast
  rw [hdiv] at hlN
  have e1 : 2 / c * N ^ (c / 2) * 2 = 4 / c * N ^ (c / 2) := by ring
  have e2 : (2 + 4 / c) * N ^ (c / 2) = 2 * N ^ (c / 2) + 4 / c * N ^ (c / 2) := by ring
  rw [e2]
  linarith

end TernaryD3Aux

open TernaryD3Aux in
/-- The `D3` bound for the small-denominator sum (`d ≤ D₀` branch of `thm:quarter`):
`Σ_{q∼Q} Σ_{h∈E_q} Σ_{m|q, m≤L₀} min(1, (C/m ‖m q h ξ‖)⁻¹) ≪ N^{-c} Q K`, uniformly, where
`CKQ = N`, `E_q ⊆ {0 < |h| ≤ 8K}` and `L₀ N^κ ≤ min(Q, C)/2`. Rigor: [Formal]. -/
theorem d3_bound (σ κ : ℝ) (hσ : 0 < σ) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ K0 : ℝ, ∀ (N ξ Q K C L0 : ℝ) (Eof : ℕ → Finset ℤ), 2 ≤ N →
      Spec.heightAtLeast N ξ (N ^ σ) → 4 ≤ N ^ (σ / 2) → 1 ≤ L0 → L0 ≤ N →
      L0 * N ^ κ ≤ Q / 2 → L0 * N ^ κ ≤ C / 2 → N ^ κ ≤ 8 * K → C * K * Q = N →
      (∀ q h, h ∈ Eof q → h ≠ 0 ∧ h.natAbs ≤ ⌊8 * K⌋₊) →
      d3Sum ξ C Q L0 Eof ≤ K0 * N ^ (-c) * (Q * K) := by
  obtain ⟨c, hc, C0, hq3⟩ := quarter_d3 (σ / 2) κ (by positivity) hκ
  set C1 := max C0 0 with hC1
  refine ⟨c / 2, by positivity, 24 * (2 + 4 / c) * C1, ?_⟩
  intro N ξ Q K C L0 Eof hN hH h4 hL0 hLN hLQ hLC hK hCKQ hE
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hNk : 0 < N ^ κ := by positivity
  have hQ : 0 < Q := by nlinarith
  have hC : 0 < C := by nlinarith
  have hK0 : 0 < K := by linarith
  have hNc : 0 < N ^ (-c) := by positivity
  have hH2 := height_mono N ξ σ hN1 hσ.le hH
  set M := ⌊8 * K⌋₊ with hM
  -- the inner `n`-sums
  set G : ℕ → ℕ → ℝ := fun q m => ∑ n ∈ Finset.Icc 1 M,
    sawMin (C / m) ((m : ℝ) * (ξ * ((((q : ℕ) : ℤ) * (n : ℤ) : ℤ) : ℝ))) with hG
  have hGnn : ∀ q m, 0 ≤ G q m := fun q m =>
    Finset.sum_nonneg (fun n _ => saw_nonneg _ _ (by positivity))
  set S : ℕ → Finset ℕ := fun q => q.divisors.filter (fun m : ℕ => (m : ℝ) ≤ L0) with hS
  -- Step 1: fold `h` and `-h`
  have step1 : d3Sum ξ C Q L0 Eof ≤ 2 * ∑ q ∈ Spec.dyadic Q, ∑ m ∈ S q, G q m := by
    unfold d3Sum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q _
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    have key : ∀ h : ℤ, sawMin (C / m) ((m : ℝ) * (ξ * (((q : ℤ) * h : ℤ) : ℝ))) =
        sawMin (C / m) ((m : ℝ) * (ξ * ((((q : ℕ) : ℤ) * ((h.natAbs : ℕ) : ℤ) : ℤ) : ℝ))) := by
      intro h
      rcases Int.natAbs_eq h with h1 | h1
      · conv_lhs => rw [h1]
      · conv_lhs => rw [h1]
        rw [show (m : ℝ) * (ξ * (((q : ℤ) * (-((h.natAbs : ℕ) : ℤ)) : ℤ) : ℝ)) =
          -((m : ℝ) * (ξ * ((((q : ℕ) : ℤ) * ((h.natAbs : ℕ) : ℤ) : ℤ) : ℝ))) by push_cast; ring,
          TwoLongFactorsAux.sawMin_neg]
    rw [Finset.sum_congr rfl (fun h _ => key h)]
    exact sym_sum (Eof q) M (hE q) (fun n => sawMin (C / m)
      ((m : ℝ) * (ξ * ((((q : ℕ) : ℤ) * (n : ℤ) : ℤ) : ℝ))))
      (fun n => saw_nonneg _ _ (by positivity))
  -- Step 2: split `m` into `m = 1` and dyadic blocks
  set T := Nat.log 2 ⌊L0⌋₊ + 1 with hT
  have step2 : ∑ q ∈ Spec.dyadic Q, ∑ m ∈ S q, G q m ≤
      ∑ q ∈ Spec.dyadic Q, G q 1 + ∑ i ∈ Finset.range T, ∑ m ∈ Spec.dyadic ((2 : ℝ) ^ i),
        ∑ q ∈ (Spec.dyadic Q).filter (fun q => m ∣ q), G q m := by
    have hq : ∀ q ∈ Spec.dyadic Q, ∑ m ∈ S q, G q m ≤ G q 1 + ∑ i ∈ Finset.range T,
        ∑ m ∈ (Spec.dyadic ((2 : ℝ) ^ i)).filter (fun m => m ∣ q), G q m := by
      intro q _
      refine (split_m L0 (S q) ?_ (G q) (hGnn q)).trans ?_
      · intro m hm
        simp only [hS, Finset.mem_filter] at hm
        exact ⟨Nat.pos_of_mem_divisors hm.1, hm.2⟩
      · apply add_le_add le_rfl
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          simp only [hS, Finset.mem_filter] at hm ⊢
          exact ⟨hm.2, Nat.dvd_of_mem_divisors hm.1.1⟩
        · intro m _ _; exact hGnn q m
    refine (Finset.sum_le_sum hq).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  -- Step 3: `m = 1`
  have step3 : ∑ q ∈ Spec.dyadic Q, G q 1 ≤ 8 * C1 * N ^ (-c) * (Q * K) := by
    have hH4 := height_quarter N ξ σ hN1 hH h4
    have h := hq3 N (ξ / 4) 1 Q (8 * K) (C / 2) hN hH4 le_rfl (by nlinarith) (by nlinarith) hK
      (by nlinarith) (by nlinarith)
    have hd1 : Spec.dyadic 1 = {2} := by unfold Spec.dyadic; norm_num
    rw [hd1, Finset.sum_singleton, div_one] at h
    refine le_trans ?_ (h.trans ?_)
    · apply Finset.sum_le_sum
      intro q _
      apply Finset.sum_le_sum
      intro n _
      rw [show ((2 : ℕ) : ℝ) ^ 2 * q * n * (ξ / 4) =
        ((1 : ℕ) : ℝ) * (ξ * ((((q : ℕ) : ℤ) * (n : ℤ) : ℤ) : ℝ)) by push_cast; ring]
      apply saw_anti _ _ _ (by positivity)
      push_cast; linarith
    · have : C0 ≤ C1 := le_max_left _ _
      have hX : 0 ≤ N ^ (-c) * (Q * K) := by positivity
      nlinarith
  -- Step 4: the blocks
  have step4 : ∀ i ∈ Finset.range T, ∑ m ∈ Spec.dyadic ((2 : ℝ) ^ i),
      ∑ q ∈ (Spec.dyadic Q).filter (fun q => m ∣ q), G q m ≤ 12 * C1 * N ^ (-c) * (Q * K) := by
    intro i hi
    have hf : ⌊L0⌋₊ ≠ 0 := by
      have := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ L0 by simpa using hL0); omega
    have hpow : ((2 : ℝ) ^ i) ≤ L0 := by
      have h1 : 2 ^ i ≤ ⌊L0⌋₊ := Nat.pow_le_of_le_log hf (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      calc ((2 : ℝ) ^ i) = ((2 ^ i : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (⌊L0⌋₊ : ℝ) := by exact_mod_cast h1
        _ ≤ L0 := Nat.floor_le (by linarith)
    have hL1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hb := block c C0 κ (σ / 2) hq3 N ξ Q K C ((2 : ℝ) ^ i) hN hH2 hL1
      (le_trans (mul_le_mul_of_nonneg_right hpow hNk.le) hLQ)
      (le_trans (mul_le_mul_of_nonneg_right hpow hNk.le) hLC) hK hCKQ
    refine hb.trans ?_
    have : C0 ≤ C1 := le_max_left _ _
    have hX : 0 ≤ N ^ (-c) * (Q * K) := by positivity
    nlinarith
  -- Step 5: count blocks
  have hcount := blocks_count L0 N c hL0 hLN hc
  have hC1 : 0 ≤ C1 := le_max_right _ _
  have hX : 0 ≤ C1 * N ^ (-c) * (Q * K) := by positivity
  have hsum : ∑ i ∈ Finset.range T, ∑ m ∈ Spec.dyadic ((2 : ℝ) ^ i),
      ∑ q ∈ (Spec.dyadic Q).filter (fun q => m ∣ q), G q m ≤
      (T : ℝ) * (12 * C1 * N ^ (-c) * (Q * K)) := by
    refine (Finset.sum_le_sum step4).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpow : N ^ (c / 2) * N ^ (-c) = N ^ (-(c / 2)) := by
    rw [← Real.rpow_add hN0]; ring_nf
  calc d3Sum ξ C Q L0 Eof ≤ 2 * (8 * C1 * N ^ (-c) * (Q * K) +
        (T : ℝ) * (12 * C1 * N ^ (-c) * (Q * K))) := by
        refine step1.trans ?_
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact step2.trans (add_le_add step3 hsum)
    _ ≤ 24 * ((T : ℝ) + 1) * (C1 * N ^ (-c) * (Q * K)) := by
        have hT0 : (0 : ℝ) ≤ T := by positivity
        nlinarith
    _ ≤ 24 * ((2 + 4 / c) * N ^ (c / 2)) * (C1 * N ^ (-c) * (Q * K)) := by
        apply mul_le_mul_of_nonneg_right _ hX
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact hcount
    _ = 24 * (2 + 4 / c) * C1 * N ^ (-(c / 2)) * (Q * K) := by
        rw [← hpow]; ring

end DigitSums.H1
