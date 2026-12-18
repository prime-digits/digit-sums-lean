import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem den_sub_dvd_lcm (α β : ℚ) : (β - α).den ∣ Nat.lcm α.den β.den := by
  have := Rat.sub_den_dvd_lcm β α
  rwa [Nat.lcm_comm] at this

theorem DenomDifference_aux_rel (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : ℚ)
    (u v u' v' : ℕ) (z z' : ℤ)
    (h : (v : ℚ) / b - (u : ℚ) / a = T + z)
    (h' : (v' : ℚ) / b - (u' : ℚ) / a = T + z') :
    (a : ℤ) * ((v : ℤ) - v') - (b : ℤ) * ((u : ℤ) - u') = (a : ℤ) * b * (z - z') := by
  have ha0 : (a : ℚ) ≠ 0 := by positivity
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  have : (a : ℚ) * ((v : ℚ) - v') - (b : ℚ) * ((u : ℚ) - u') = (a : ℚ) * b * (z - z') := by
    have h2 : ((v : ℚ) / b - (u : ℚ) / a) - ((v' : ℚ) / b - (u' : ℚ) / a) = (z : ℚ) - z' := by
      rw [h, h']; ring
    field_simp at h2
    linarith
  exact_mod_cast this

open Classical in
theorem diff_preimages_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (T : ℚ) :
    ((Finset.range a ×ˢ Finset.range b).filter
        (fun uv => ∃ z : ℤ, (uv.2 : ℚ) / b - (uv.1 : ℚ) / a = T + z)).card ≤ Nat.gcd a b := by
  set S := (((Finset.range a ×ˢ Finset.range b : Finset (ℕ × ℕ))).filter
        (fun uv : ℕ × ℕ => ∃ z : ℤ, (uv.2 : ℚ) / b - (uv.1 : ℚ) / a = T + z)) with hS
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  obtain ⟨⟨u0, v0⟩, h0⟩ := hne
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
  set g := Nat.gcd a b with hgdef
  have hcop : Nat.Coprime a' b' := by
    have := Nat.coprime_div_gcd_div_gcd (m := a) (n := b) hg
    have e1 : a / g = a' := by rw [ha']; exact Nat.mul_div_cancel_left _ hg
    have e2 : b / g = b' := by rw [hb']; exact Nat.mul_div_cancel_left _ hg
    rwa [e1, e2] at this
  have ha'pos : 0 < a' := by
    rcases Nat.eq_zero_or_pos a' with h | h
    · rw [h] at ha'; omega
    · exact h
  -- key: a' ∣ u - u0 for members
  have key : ∀ u v : ℕ, (u, v) ∈ S → (a' : ℤ) ∣ (u : ℤ) - u0 := by
    intro u v hm
    rw [hS, Finset.mem_filter] at hm h0
    obtain ⟨z, hz⟩ := hm.2
    obtain ⟨z0, hz0⟩ := h0.2
    have := DenomDifference_aux_rel a b ha hb T u v u0 v0 z z0 hz hz0
    have hcz : IsCoprime (a' : ℤ) (b' : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have e : (g : ℤ) * (a' * ((v : ℤ) - v0) - b' * ((u : ℤ) - u0)) = (g : ℤ) * (g * a' * b' * (z - z0)) := by
      have ha'' : (a : ℤ) = g * a' := by exact_mod_cast ha'
      have hb'' : (b : ℤ) = g * b' := by exact_mod_cast hb'
      rw [ha'', hb''] at this
      linarith
    have hgz : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
    have e2 := mul_left_cancel₀ hgz e
    have : (a' : ℤ) ∣ b' * ((u : ℤ) - u0) := by
      have : b' * ((u : ℤ) - u0) = a' * ((v : ℤ) - v0) - g * a' * b' * (z - z0) := by linarith
      rw [this]
      exact dvd_sub (dvd_mul_right _ _) ⟨g * b' * (z - z0), by ring⟩
    exact hcz.dvd_of_dvd_mul_left this
  refine (Finset.card_le_card_of_injOn (fun uv => uv.1 / a') (t := Finset.range g) ?_ ?_)
    |>.trans (by simp)
  · intro uv huv
    rw [hS, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at huv
    have h1 := huv.1.1
    rw [Finset.mem_coe, Finset.mem_range, Nat.div_lt_iff_lt_mul ha'pos]
    rw [ha'] at h1
    linarith [mul_comm g a']
  · intro uv huv uv' huv' heq
    rw [Finset.mem_coe] at huv huv'
    have k1 := key uv.1 uv.2 huv
    have k2 := key uv'.1 uv'.2 huv'
    have hdiv : (a' : ℤ) ∣ (uv.1 : ℤ) - uv'.1 := by
      have := dvd_sub k1 k2
      simpa using this
    have hmod : uv.1 ≡ uv'.1 [MOD a'] := by
      have : (uv'.1 : ℤ) ≡ (uv.1 : ℤ) [ZMOD a'] := Int.modEq_iff_dvd.mpr (by simpa using hdiv)
      exact (Int.natCast_modEq_iff.mp this).symm
    have hu : uv.1 = uv'.1 := by
      have e1 := Nat.div_add_mod uv.1 a'
      have e2 := Nat.div_add_mod uv'.1 a'
      have : uv.1 % a' = uv'.1 % a' := hmod
      simp only at heq
      rw [← e1, ← e2, this, heq]
    have hv : uv.2 = uv'.2 := by
      have m1 := huv
      have m2 := huv'
      rw [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at m1 m2
      obtain ⟨z, hz⟩ := m1.2
      obtain ⟨z', hz'⟩ := m2.2
      have := DenomDifference_aux_rel a b ha hb T uv.1 uv.2 uv'.1 uv'.2 z z' hz hz'
      rw [hu] at this
      have h3 : (b : ℤ) ∣ (uv.2 : ℤ) - uv'.2 := by
        have : (a : ℤ) * ((uv.2 : ℤ) - uv'.2) = (a : ℤ) * (b * (z - z')) := by linarith
        have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
        exact ⟨z - z', mul_left_cancel₀ ha0 this⟩
      have : (uv'.2 : ℤ) ≡ (uv.2 : ℤ) [ZMOD b] := Int.modEq_iff_dvd.mpr (by simpa using h3)
      exact ((Int.natCast_modEq_iff.mp this).symm).eq_of_lt_of_lt m1.1.2 m2.1.2
    exact Prod.ext hu hv

end DigitSums.H1
