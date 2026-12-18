import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem PeriodCount_aux_dn (q u r : ℕ) (hr : 1 ≤ r) :
    Spec.dnint ((q : ℝ) * u / r) = Spec.dnint (((q * u % r : ℕ) : ℝ) / r) := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have h : (q : ℝ) * u / r = ((q * u % r : ℕ) : ℝ) / r + ((q * u / r : ℕ) : ℝ) := by
    have := Nat.div_add_mod (q * u) r
    have h2 : ((r * (q * u / r) + q * u % r : ℕ) : ℝ) = ((q * u : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h2 ⊢
    field_simp
    linarith
  unfold Spec.dnint
  rw [h, round_add_natCast]
  simp only [Int.cast_add, Int.cast_natCast]
  congr 1
  ring

theorem PeriodCount_aux_S (r : ℕ) (hr : 1 ≤ r) (δ : ℝ) (hδ : 0 ≤ δ) :
    (((range r).filter (fun j : ℕ => Spec.dnint ((j : ℝ) / r) ≤ δ)).card : ℝ) ≤ 1 + 2 * r * δ := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  set m := ⌊(r : ℝ) * δ⌋₊ with hm
  have hmle : (m : ℝ) ≤ r * δ := Nat.floor_le (by positivity)
  have hsub : ((range r).filter (fun j : ℕ => Spec.dnint ((j : ℝ) / r) ≤ δ)) ⊆
      range (m + 1) ∪ Ico (r - m) r := by
    intro j hj
    rw [mem_filter, mem_range] at hj
    obtain ⟨hjr, hd⟩ := hj
    unfold Spec.dnint at hd
    have hx0 : 0 ≤ (j : ℝ) / r := by positivity
    have hx1 : (j : ℝ) / r < 1 := by rw [div_lt_one hrpos]; exact_mod_cast hjr
    have hh := abs_sub_round ((j : ℝ) / r)
    have habs := abs_le.1 hh
    set n := round ((j : ℝ) / r) with hn
    have hn0 : 0 ≤ n := by
      have : (-1 : ℝ) < n := by linarith [habs.1]
      have : (-1 : ℤ) < n := by exact_mod_cast this
      omega
    have hn1 : n ≤ 1 := by
      have : (n : ℝ) < 2 := by linarith [habs.2]
      have : n < 2 := by exact_mod_cast this
      omega
    have hd' := abs_le.1 hd
    rw [mem_union, mem_range, mem_Ico]
    have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with h0 | h1
    · left
      rw [h0] at hd'
      have : (j : ℝ) / r ≤ δ := by simpa using hd'.2
      have : (j : ℝ) ≤ r * δ := by rwa [div_le_iff₀ hrpos, mul_comm] at this
      have : j ≤ m := Nat.le_floor this
      omega
    · right
      rw [h1] at hd'
      have : 1 - (j : ℝ) / r ≤ δ := by
        have := hd'.1; push_cast at this; linarith
      have h3 : (r : ℝ) - j ≤ r * δ := by
        have : ((r : ℝ) - j) / r ≤ δ := by
          have : ((r : ℝ) - j) / r = 1 - (j : ℝ) / r := by field_simp
          linarith
        rwa [div_le_iff₀ hrpos, mul_comm] at this
      have h4 : r - j ≤ m := by
        apply Nat.le_floor
        have : ((r - j : ℕ) : ℝ) = (r : ℝ) - j := by
          rw [Nat.cast_sub (by omega)]
        rw [this]; exact h3
      omega
  have hc := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le (range (m + 1)) (Ico (r - m) r)
  rw [card_range, Nat.card_Ico] at hc2
  have h5 : ((range r).filter (fun j : ℕ => Spec.dnint ((j : ℝ) / r) ≤ δ)).card ≤ 2 * m + 1 := by
    omega
  have h6 : (((range r).filter (fun j : ℕ => Spec.dnint ((j : ℝ) / r) ≤ δ)).card : ℝ) ≤ 2 * m + 1 := by
    exact_mod_cast h5
  nlinarith

theorem PeriodCount_aux_fibre (a b u r : ℕ) (hr : 1 ≤ r) (hcop : Nat.Coprime u r) (j : ℕ) :
    (((Ioc a b).filter (fun q : ℕ => q * u % r = j)).card) ≤ (b - a - 1) / r + 1 := by
  have : (((Ioc a b).filter (fun q : ℕ => q * u % r = j)).card) ≤ (range ((b - a - 1) / r + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun q => (q - a - 1) / r)
    · intro q hq
      simp only [coe_filter, mem_Ioc, Set.mem_setOf_eq] at hq
      simp only [coe_range, Set.mem_Iio]
      have : (q - a - 1) / r ≤ (b - a - 1) / r := Nat.div_le_div_right (by omega)
      omega
    · intro q1 h1 q2 h2 he
      simp only [coe_filter, mem_Ioc, Set.mem_setOf_eq] at h1 h2
      have hm : q1 * u ≡ q2 * u [MOD r] := by
        unfold Nat.ModEq; rw [h1.2, h2.2]
      have hq : q1 ≡ q2 [MOD r] := Nat.ModEq.cancel_right_of_coprime (by rwa [Nat.gcd_comm]) hm
      have hq' : q1 % r = q2 % r := hq
      have e1 := Nat.div_add_mod (q1 - a - 1) r
      have e2 := Nat.div_add_mod (q2 - a - 1) r
      have hmod : (q1 - a - 1) % r = (q2 - a - 1) % r := by
        have h3 : (q1 - a - 1) ≡ (q2 - a - 1) [MOD r] := by
          apply Nat.ModEq.add_right_cancel' (a + 1)
          have e3 : q1 - a - 1 + (a + 1) = q1 := by omega
          have e4 : q2 - a - 1 + (a + 1) = q2 := by omega
          rw [e3, e4]; exact hq
        exact h3
      have : q1 - a - 1 = q2 - a - 1 := by
        have he' : (q1 - a - 1) / r = (q2 - a - 1) / r := he
        rw [he', hmod] at e1
        exact e1.symm.trans e2
      omega
  simpa using this

theorem period_count (Q δ : ℝ) (hQ : 1 ≤ Q) (hδ : 0 ≤ δ) (u r : ℕ) (hr : 1 ≤ r)
    (hcop : Nat.Coprime u r) :
    (((Spec.dyadic Q).filter (fun q : ℕ => Spec.dnint ((q : ℝ) * u / r) ≤ δ)).card : ℝ)
      ≤ (1 + Q / r) * (1 + 2 * r * δ) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  set S := (range r).filter (fun j : ℕ => Spec.dnint ((j : ℝ) / r) ≤ δ) with hS
  set a := ⌊Q⌋₊
  set b := ⌊2 * Q⌋₊
  have hmaps : ∀ q ∈ (Spec.dyadic Q).filter (fun q : ℕ => Spec.dnint ((q : ℝ) * u / r) ≤ δ),
      q * u % r ∈ S := by
    intro q hq
    rw [mem_filter] at hq
    rw [hS, mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    rw [← PeriodCount_aux_dn q u r hr]; exact hq.2
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hb : ∀ j ∈ S, (((Spec.dyadic Q).filter (fun q : ℕ => Spec.dnint ((q : ℝ) * u / r) ≤ δ)).filter
      (fun q => q * u % r = j)).card ≤ (b - a - 1) / r + 1 := by
    intro j _
    refine le_trans (Finset.card_le_card ?_) (PeriodCount_aux_fibre a b u r hr hcop j)
    intro q hq
    simp only [mem_filter] at hq ⊢
    exact ⟨hq.1.1, hq.2⟩
  have h1 : ((Spec.dyadic Q).filter (fun q : ℕ => Spec.dnint ((q : ℝ) * u / r) ≤ δ)).card
      ≤ S.card * ((b - a - 1) / r + 1) := by
    rw [hfib]
    calc _ ≤ ∑ j ∈ S, ((b - a - 1) / r + 1) := Finset.sum_le_sum hb
      _ = _ := by simp
  have h2 : (((b - a - 1) / r : ℕ) : ℝ) ≤ Q / r := by
    refine le_trans (Nat.cast_div_le) ?_
    apply div_le_div_of_nonneg_right _ hrpos.le
    have hb2 : (b : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
    have ha2 : Q - 1 < (a : ℝ) := Nat.sub_one_lt_floor Q
    by_cases hh : a + 1 ≤ b
    · have : b - a - 1 = (b - (a + 1)) := by omega
      rw [this, Nat.cast_sub hh]; push_cast; linarith
    · have : b - a - 1 = 0 := by omega
      rw [this]; simp; linarith
  have h3 : ((S.card : ℕ) : ℝ) ≤ 1 + 2 * r * δ := PeriodCount_aux_S r hr δ hδ
  have h4 : (((Spec.dyadic Q).filter (fun q : ℕ => Spec.dnint ((q : ℝ) * u / r) ≤ δ)).card : ℝ)
      ≤ S.card * (((b - a - 1) / r : ℕ) + 1 : ℝ) := by exact_mod_cast h1
  calc _ ≤ S.card * (((b - a - 1) / r : ℕ) + 1 : ℝ) := h4
    _ ≤ (1 + 2 * r * δ) * (1 + Q / r) := by
        apply mul_le_mul h3 (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

end DigitSums.H1
