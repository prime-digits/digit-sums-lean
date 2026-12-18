import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.DenomDifference
import DigitSums.H1.P2Subpower

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace DivisorMassAux

lemma mem_dy (A : ℝ) (hA : 1 ≤ A) (x : ℕ) (hx : x ∈ Spec.dy A) :
    A < (x : ℝ) ∧ (x : ℝ) ≤ 2 * A := by
  unfold Spec.dy at hx
  rw [Finset.mem_filter, Finset.mem_range] at hx
  refine ⟨hx.2, ?_⟩
  have h1 : x ≤ ⌊2 * A⌋₊ := by omega
  have h2 : ((⌊2 * A⌋₊ : ℕ) : ℝ) ≤ 2 * A := Nat.floor_le (by linarith)
  have h3 : (x : ℝ) ≤ ((⌊2 * A⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
  linarith

lemma card_le (A : ℝ) (hA : 1 ≤ A) (r : ℕ) (hr : 1 ≤ r)
    (S : Finset ℕ) (hS : S = (Spec.dy A).filter (fun x : ℕ => r ∣ x)) (k : ℕ)
    (hk : r * k ∈ S) (hmin : ∀ x ∈ S, r * k ≤ x) : S.card ≤ k := by
  have hkA := mem_dy A hA (r * k) (by rw [hS] at hk; exact (Finset.mem_filter.1 hk).1)
  have key : ∀ x ∈ S, ∃ m, x = r * m ∧ k ≤ m ∧ m < 2 * k := by
    intro x hx
    have hx' := hx
    rw [hS, Finset.mem_filter] at hx'
    obtain ⟨m, rfl⟩ := hx'.2
    have hxA := mem_dy A hA (r * m) hx'.1
    have h1 := hmin _ hx
    have hr0 : 0 < r := hr
    refine ⟨m, rfl, Nat.le_of_mul_le_mul_left h1 hr0, ?_⟩
    have h2 : ((r * m : ℕ) : ℝ) < ((r * (2 * k) : ℕ) : ℝ) := by
      push_cast at hxA hkA ⊢
      nlinarith
    have h3 : r * m < r * (2 * k) := by exact_mod_cast h2
    exact Nat.lt_of_mul_lt_mul_left h3
  calc S.card ≤ (Finset.Ico k (2 * k)).card := by
        apply Finset.card_le_card_of_injOn (fun x => x / r)
        · intro x hx
          obtain ⟨m, rfl, h1, h2⟩ := key x hx
          simp only [Finset.mem_coe, Finset.mem_Ico]
          rw [Nat.mul_div_cancel_left _ (by omega)]
          exact ⟨h1, h2⟩
        · intro x hx y hy hxy
          obtain ⟨m, rfl, -, -⟩ := key x hx
          obtain ⟨n, rfl, -, -⟩ := key y hy
          simp only at hxy
          rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)] at hxy
          rw [hxy]
    _ = k := by simp; omega

lemma natdiv_den_dvd (u a : ℕ) : ((u : ℚ) / a).den ∣ a := by
  have := Rat.den_dvd (u : ℤ) (a : ℤ)
  rw [Rat.divInt_eq_div] at this
  push_cast at this
  exact_mod_cast this

lemma den_dvd_lcm (a b u v : ℕ) (T : ℚ) (z : ℤ)
    (h : (v : ℚ) / b - (u : ℚ) / a = T + z) : T.den ∣ Nat.lcm a b := by
  have hT : T = ((v : ℚ) / b - (u : ℚ) / a) - z := by rw [h]; ring
  rw [hT, Rat.sub_intCast_den]
  exact (den_sub_dvd_lcm ((u : ℚ) / a) ((v : ℚ) / b)).trans
    (Nat.lcm_dvd ((natdiv_den_dvd u a).trans (Nat.dvd_lcm_left a b))
      ((natdiv_den_dvd v b).trans (Nat.dvd_lcm_right a b)))

open Classical in
lemma inner_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : ℚ) :
    (∑ uv ∈ ((Finset.range a ×ˢ Finset.range b).filter (fun uv : ℕ × ℕ =>
            Nat.Coprime uv.1 a ∧ Nat.Coprime uv.2 b ∧
            ∃ z : ℤ, (uv.2 : ℚ) / b - (uv.1 : ℚ) / a = T + z)),
          (2 / (a : ℝ)) * (2 / (b : ℝ)))
      ≤ if T.den ∣ Nat.lcm a b then 4 / (Nat.lcm a b : ℝ) else 0 := by
  rw [Finset.sum_const, nsmul_eq_mul]
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  split_ifs with hd
  · have hc : (((Finset.range a ×ˢ Finset.range b).filter (fun uv : ℕ × ℕ =>
            Nat.Coprime uv.1 a ∧ Nat.Coprime uv.2 b ∧
            ∃ z : ℤ, (uv.2 : ℚ) / b - (uv.1 : ℚ) / a = T + z)).card : ℝ) ≤ Nat.gcd a b := by
      have := diff_preimages_le a b ha hb T
      have hsub := Finset.card_le_card (s := ((Finset.range a ×ˢ Finset.range b).filter
          (fun uv : ℕ × ℕ => Nat.Coprime uv.1 a ∧ Nat.Coprime uv.2 b ∧
            ∃ z : ℤ, (uv.2 : ℚ) / b - (uv.1 : ℚ) / a = T + z)))
        (t := ((Finset.range a ×ˢ Finset.range b).filter
          (fun uv => ∃ z : ℤ, (uv.2 : ℚ) / b - (uv.1 : ℚ) / a = T + z))) (by
          intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hx.2.2.2⟩)
      exact_mod_cast hsub.trans this
    have hl : (0 : ℝ) < (Nat.lcm a b : ℝ) := by
      exact_mod_cast Nat.lcm_pos (by omega) (by omega)
    have e : ((Nat.gcd a b : ℕ) : ℝ) * (Nat.lcm a b : ℕ) = a * b := by
      exact_mod_cast Nat.gcd_mul_lcm a b
    calc _ ≤ ((Nat.gcd a b : ℕ) : ℝ) * (2 / (a : ℝ) * (2 / (b : ℝ))) := by gcongr
      _ = 4 / (Nat.lcm a b : ℝ) := by
        rw [eq_div_iff hl.ne']
        field_simp
        linear_combination 4 * e
  · have hz : ((Finset.range a ×ˢ Finset.range b).filter (fun uv : ℕ × ℕ =>
            Nat.Coprime uv.1 a ∧ Nat.Coprime uv.2 b ∧
            ∃ z : ℤ, (uv.2 : ℚ) / b - (uv.1 : ℚ) / a = T + z)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro uv - ⟨-, -, z, hz⟩
      exact hd (den_dvd_lcm a b uv.1 uv.2 T z hz)
    rw [hz]; simp

lemma harm_mult (U d : ℕ) (hd : 1 ≤ d) :
    ∑ L ∈ Finset.Icc 1 U, (if d ∣ L then 4 / (L : ℝ) else 0) ≤ 4 / d * (1 + Real.log U) := by
  have e : ∀ L ∈ Finset.Icc 1 U, (if d ∣ L then 4 / (L : ℝ) else 0) =
      4 / d * (if d ∣ L then 1 / ((L / d : ℕ) : ℝ) else 0) := by
    intro L hL
    have hL1 := (Finset.mem_Icc.1 hL).1
    split_ifs with h
    · obtain ⟨m, rfl⟩ := h
      rw [Nat.mul_div_cancel_left _ (by omega)]
      have hm : m ≠ 0 := by rintro rfl; simp at hL1
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      push_cast
      field_simp
    · simp
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  gcongr
  exact (P2SubpowerAux.sum_div_le (Finset.Icc 1 U) U d hd subset_rfl (fun v => 1 / (v : ℝ))
    (fun v => by positivity)).trans (P2SubpowerAux.harm_le U)

lemma fiber_le (N : ℕ) (h : ℕ → ℝ) (hh : ∀ L, 0 ≤ h L) :
    ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, h (Nat.lcm p.1 p.2) ≤
      ∑ L ∈ Finset.Icc 1 (N * N), ((L.divisors.card : ℝ)) ^ 2 * h L := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
    (t := Finset.Icc 1 (N * N)) (g := fun p : ℕ × ℕ => Nat.lcm p.1 p.2)]
  · apply Finset.sum_le_sum
    intro L hL
    have hL0 : L ≠ 0 := by have := (Finset.mem_Icc.1 hL).1; omega
    calc _ = ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
              (fun p : ℕ × ℕ => Nat.lcm p.1 p.2 = L), h L := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [(Finset.mem_filter.1 hp).2]
      _ = (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
              (fun p : ℕ × ℕ => Nat.lcm p.1 p.2 = L)).card : ℝ) * h L := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          gcongr
          · exact hh L
          · have hsub : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
                (fun p : ℕ × ℕ => Nat.lcm p.1 p.2 = L)) ⊆ L.divisors ×ˢ L.divisors := by
              intro p hp
              rw [Finset.mem_filter] at hp
              rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
              refine ⟨⟨?_, hL0⟩, ⟨?_, hL0⟩⟩
              · rw [← hp.2]; exact Nat.dvd_lcm_left _ _
              · rw [← hp.2]; exact Nat.dvd_lcm_right _ _
            have := Finset.card_le_card hsub
            rw [Finset.card_product] at this
            rw [sq]
            exact_mod_cast this
  · intro p hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    rw [Finset.mem_Icc]
    constructor
    · exact Nat.lcm_pos (by omega) (by omega)
    · exact le_trans (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega))
        (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)))
        (Nat.mul_le_mul hp.1.2 hp.2.2)

end DivisorMassAux

theorem divisor_coeff_bound (A : ℝ) (hA : 1 ≤ A) (v : ℕ → ℂ) (hv : ∀ x, ‖v x‖ ≤ 1) (r : ℕ) (hr : 1 ≤ r) :
    ‖∑ x ∈ (Spec.dy A).filter (fun x : ℕ => r ∣ x), v x / (x : ℂ)‖ ≤ 2 / r := by
  set S := (Spec.dy A).filter (fun x : ℕ => r ∣ x) with hS
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he]; simp; positivity
  set x0 := S.min' hne with hx0
  have hx0S : x0 ∈ S := S.min'_mem hne
  have hmin : ∀ x ∈ S, x0 ≤ x := fun x hx => S.min'_le x hx
  have hx0' := hx0S
  rw [hS, Finset.mem_filter] at hx0'
  obtain ⟨k, hk⟩ := hx0'.2
  have hx0A := DivisorMassAux.mem_dy A hA x0 hx0'.1
  have hx0pos : (0 : ℝ) < x0 := by linarith
  have hcard := DivisorMassAux.card_le A hA r hr S hS k (hk ▸ hx0S) (fun x hx => hk ▸ hmin x hx)
  calc ‖∑ x ∈ S, v x / (x : ℂ)‖ ≤ ∑ x ∈ S, ‖v x / (x : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ S, (1 / (x0 : ℝ)) := by
        apply Finset.sum_le_sum
        intro x hx
        have hxA := DivisorMassAux.mem_dy A hA x (Finset.mem_filter.1 hx).1
        have hxpos : (0 : ℝ) < x := by linarith
        rw [norm_div, Complex.norm_natCast]
        have h1 : (x0 : ℝ) ≤ x := by exact_mod_cast hmin x hx
        calc ‖v x‖ / (x : ℝ) ≤ 1 / (x : ℝ) := div_le_div_of_nonneg_right (hv x) hxpos.le
          _ ≤ 1 / (x0 : ℝ) := one_div_le_one_div_of_le hx0pos h1
    _ = (S.card : ℝ) / x0 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (k : ℝ) / x0 := div_le_div_of_nonneg_right (by exact_mod_cast hcard) hx0pos.le
    _ = 1 / r := by
        have hk' : (x0 : ℝ) = r * k := by exact_mod_cast hk
        have hkpos : (0 : ℝ) < k := by
          rw [hk'] at hx0pos; exact pos_of_mul_pos_right hx0pos hr0.le
        rw [hk']; field_simp
    _ ≤ 2 / r := by gcongr; norm_num

open Classical in
theorem pair_mass_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (A : ℝ), 1 ≤ A → ∀ (T : ℚ),
      (∑ ab ∈ (Finset.Icc 1 ⌊2 * A⌋₊ ×ˢ Finset.Icc 1 ⌊2 * A⌋₊),
        ∑ uv ∈ ((Finset.range ab.1 ×ˢ Finset.range ab.2).filter (fun uv : ℕ × ℕ =>
            Nat.Coprime uv.1 ab.1 ∧ Nat.Coprime uv.2 ab.2 ∧
            ∃ z : ℤ, (uv.2 : ℚ) / ab.2 - (uv.1 : ℚ) / ab.1 = T + z)),
          (2 / (ab.1 : ℝ)) * (2 / (ab.2 : ℝ)))
        ≤ C * A ^ ε / (T.den : ℝ) := by
  set δ := ε / 6 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C, hC, hτ⟩ := P2SubpowerAux.tau_bound δ hδ0
  refine ⟨4 * C ^ 2 * (1 + 1 / δ) * (4 : ℝ) ^ (3 * δ), ?_⟩
  intro A hA T
  set N := ⌊2 * A⌋₊ with hNdef
  set d := T.den with hddef
  have hd : 1 ≤ d := T.den_pos
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hA0 : 0 < A := by linarith
  set M : ℝ := 4 * A ^ 2 with hMdef
  have hN : (N : ℝ) ≤ 2 * A := Nat.floor_le (by linarith)
  have hN1 : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hUM : ((N * N : ℕ) : ℝ) ≤ M := by push_cast; nlinarith
  have hU1 : (1 : ℝ) ≤ ((N * N : ℕ) : ℝ) := by push_cast; nlinarith
  have hM1 : 1 ≤ M := le_trans hU1 hUM
  have hMd : 1 ≤ M ^ δ := Real.one_le_rpow hM1 hδ0.le
  set h : ℕ → ℝ := fun L => if d ∣ L then 4 / (L : ℝ) else 0 with hhdef
  have hh : ∀ L, 0 ≤ h L := by
    intro L; simp only [hhdef]; split_ifs <;> positivity
  have hlog : 1 + Real.log ((N * N : ℕ) : ℝ) ≤ (1 + 1 / δ) * M ^ δ := by
    have h1 : Real.log ((N * N : ℕ) : ℝ) ≤ Real.log M := Real.log_le_log (by linarith) hUM
    have h2 : Real.log M ≤ M ^ δ / δ := Real.log_le_rpow_div (by linarith) hδ0
    have h3 : M ^ δ / δ = 1 / δ * M ^ δ := by ring
    nlinarith
  have hpow : (M ^ δ) ^ 3 = (4 : ℝ) ^ (3 * δ) * A ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), hMdef,
      Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    · congr 1; push_cast; ring
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
      congr 1; push_cast; rw [hδ]; ring
  calc _ ≤ ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, h (Nat.lcm p.1 p.2) := by
        apply Finset.sum_le_sum
        intro ab hab
        have hab' := Finset.mem_product.1 hab
        exact DivisorMassAux.inner_le ab.1 ab.2 (Finset.mem_Icc.1 hab'.1).1
          (Finset.mem_Icc.1 hab'.2).1 T
    _ ≤ ∑ L ∈ Finset.Icc 1 (N * N), ((L.divisors.card : ℝ)) ^ 2 * h L :=
        DivisorMassAux.fiber_le N h hh
    _ ≤ ∑ L ∈ Finset.Icc 1 (N * N), (C * M ^ δ) ^ 2 * h L := by
        apply Finset.sum_le_sum
        intro L hL
        have hL1 := (Finset.mem_Icc.1 hL).1
        have hLU : (L : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hL).2
        have ht : ((L.divisors.card : ℕ) : ℝ) ≤ C * M ^ δ := by
          refine (hτ L hL1).trans ?_
          gcongr
          exact hLU.trans hUM
        have := hh L
        gcongr
    _ = (C * M ^ δ) ^ 2 * ∑ L ∈ Finset.Icc 1 (N * N), h L := by rw [Finset.mul_sum]
    _ ≤ (C * M ^ δ) ^ 2 * (4 / d * (1 + Real.log ((N * N : ℕ) : ℝ))) := by
        gcongr
        exact DivisorMassAux.harm_mult (N * N) d hd
    _ ≤ (C * M ^ δ) ^ 2 * (4 / d * ((1 + 1 / δ) * M ^ δ)) := by gcongr
    _ = 4 * C ^ 2 * (1 + 1 / δ) * (M ^ δ) ^ 3 / d := by ring
    _ = _ := by rw [hpow]; ring

end DigitSums.H1
