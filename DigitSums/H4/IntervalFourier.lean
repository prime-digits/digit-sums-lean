import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.GowersDefs
import DigitSums.H4.GeomSum

open Finset

namespace H4

lemma e_eq_pow (m : ℕ) (hm : 1 ≤ m) (d : ℤ) (j : ℕ) :
    Spec.e ((j : ℝ) * (d : ℝ) / m)
      = (Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / m))) ^ j := by
  unfold Spec.e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma omega_eq_one_iff (m : ℕ) (hm : 1 ≤ m) (d : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ) / m)) = 1 ↔ (m : ℤ) ∣ d := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have : ((d : ℂ) / m) = n := by
      have := hn
      rw [mul_comm (n : ℂ)] at this
      exact mul_left_cancel₀ hpi this
    have h2 : (d : ℂ) = n * m := by
      field_simp at this; rw [this]; ring
    have h3 : d = n * m := by exact_mod_cast h2
    exact ⟨n, by rw [h3]; ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    push_cast
    field_simp

theorem indicator_modEq_eq_sum (m : ℕ) (hm : 1 ≤ m) (s r : ℤ) :
    (if s ≡ r [ZMOD m] then (1 : ℂ) else 0)
      = (1 / (m : ℂ)) * ∑ j ∈ Finset.range m, Spec.e ((j : ℝ) * ((s - r : ℤ) : ℝ) / m) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  simp_rw [e_eq_pow m hm]
  set ω := Complex.exp (2 * Real.pi * Complex.I * (((s - r : ℤ) : ℂ) / m)) with hω
  have hdiv : s ≡ r [ZMOD m] ↔ (m : ℤ) ∣ (s - r) := by
    rw [Int.modEq_comm]; exact Int.modEq_iff_dvd
  by_cases h : s ≡ r [ZMOD m]
  · have h1 : ω = 1 := (omega_eq_one_iff m hm _).2 (hdiv.1 h)
    rw [if_pos h, h1]
    simp
    field_simp
  · have h1 : ω ≠ 1 := fun h' => h (hdiv.2 ((omega_eq_one_iff m hm _).1 h'))
    have hpow : ω ^ m = 1 := by
      rw [hω, ← Complex.exp_nat_mul]
      rw [Complex.exp_eq_one_iff]
      exact ⟨(s - r), by push_cast; field_simp⟩
    rw [if_neg h, geom_sum_eq h1, hpow]
    simp

lemma e_add_real (a b : ℝ) : Spec.e (a + b) = Spec.e a * Spec.e b := by
  unfold Spec.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma sum_zmod_eq_range (L : ℕ) [NeZero L] (f : ℕ → ℂ) :
    ∑ ξ : ZMod L, f ξ.val = ∑ j ∈ range L, f j := by
  refine Finset.sum_nbij' (fun ξ => ξ.val) (fun j => (j : ZMod L)) ?_ ?_ ?_ ?_ ?_
  · intro ξ _; simp [ZMod.val_lt]
  · intro j _; simp
  · intro ξ _; simp
  · intro j hj; simp at hj; simp [ZMod.val_cast_of_lt hj]
  · intro ξ _; rfl

lemma inv_sum (L : ℕ) [NeZero L] (y t : ℕ) (hy : y < L) (ht : t < L) :
    ∑ ξ : ZMod L, Spec.e ((ξ.val : ℝ) * (y : ℝ) / L) * Spec.e (-((ξ.val : ℝ) * (t : ℝ) / L))
      = if y = t then (L : ℂ) else 0 := by
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have h1 : ∀ j : ℕ, Spec.e ((j : ℝ) * (y : ℝ) / L) * Spec.e (-((j : ℝ) * (t : ℝ) / L))
      = Spec.e ((j : ℝ) * (((y : ℤ) - (t : ℤ) : ℤ) : ℝ) / L) := by
    intro j
    rw [← e_add_real]
    congr 1
    push_cast
    ring
  rw [sum_zmod_eq_range L (fun j => Spec.e ((j : ℝ) * (y : ℝ) / L) * Spec.e (-((j : ℝ) * (t : ℝ) / L)))]
  simp_rw [h1]
  have h2 := indicator_modEq_eq_sum L hL (y : ℤ) (t : ℤ)
  have h3 : ((y : ℤ) ≡ (t : ℤ) [ZMOD L]) ↔ y = t := by
    unfold Int.ModEq
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hy),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ht)]
    omega
  have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  by_cases hyt : y = t
  · rw [if_pos (h3.2 hyt)] at h2
    rw [if_pos hyt]
    subst hyt
    simp [Spec.e]
  · rw [if_neg (fun h => hyt (h3.1 h))] at h2
    rw [if_neg hyt]
    have : (1 / (L : ℂ)) * ∑ j ∈ range L, Spec.e ((j : ℝ) * (((y : ℤ) - (t : ℤ) : ℤ) : ℝ) / L) = 0 := h2.symm
    rcases mul_eq_zero.mp this with h | h
    · simp at h; exact absurd h (NeZero.ne L)
    · exact h

lemma int_abs_alt (k L : ℕ) (hk : 0 < k) (hkL : k < L) (n : ℤ) :
    (k : ℤ) ≤ |(k : ℤ) + n * L| ∨ ((L : ℤ) - k) ≤ |(k : ℤ) + n * L| := by
  rcases le_or_gt 0 n with h | h
  · left
    have : (0 : ℤ) ≤ n * L := by positivity
    rw [abs_of_nonneg (by omega)]; omega
  · right
    have : n * (L : ℤ) ≤ -L := by nlinarith
    rw [abs_of_nonpos (by omega)]; omega

lemma dist1_alt (k L : ℕ) (hk : 0 < k) (hkL : k < L) :
    (k : ℝ) / L ≤ dist1 (-((k : ℝ) / L)) ∨ ((L : ℝ) - k) / L ≤ dist1 (-((k : ℝ) / L)) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set n := round (-((k : ℝ) / L)) with hn
  have h1 : dist1 (-((k : ℝ) / L)) = |(((k : ℤ) + n * L : ℤ) : ℝ)| / L := by
    unfold dist1
    rw [← hn]
    have : -((k : ℝ) / L) - n = -(((k : ℤ) + n * L : ℤ) : ℝ) / L := by
      push_cast; field_simp; ring
    rw [this, abs_div, abs_neg, abs_of_pos hL]
  rw [h1]
  rcases int_abs_alt k L hk hkL n with h | h
  · left
    apply div_le_div_of_nonneg_right _ hL.le
    rw [← Int.cast_abs]; exact_mod_cast h
  · right
    apply div_le_div_of_nonneg_right _ hL.le
    rw [← Int.cast_abs]; exact_mod_cast (by push_cast at h ⊢; exact_mod_cast h : ((L : ℤ) - k : ℤ) ≤ _)

noncomputable def coef (L A A' : ℕ) (ξ : ZMod L) : ℂ :=
  (1 / (L : ℂ)) * ∑ t ∈ Ico A A', Spec.e (-((ξ.val : ℝ) * (t : ℝ) / L))

lemma norm_coef_le_one (L : ℕ) [NeZero L] (A A' : ℕ) (hA' : A' ≤ L) (ξ : ZMod L) :
    ‖coef L A A' ξ‖ ≤ 1 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  unfold coef
  rw [norm_mul]
  have h1 : ‖∑ t ∈ Ico A A', Spec.e (-((ξ.val : ℝ) * (t : ℝ) / L))‖ ≤ L := by
    calc _ ≤ ∑ t ∈ Ico A A', ‖Spec.e (-((ξ.val : ℝ) * (t : ℝ) / L))‖ := norm_sum_le _ _
      _ = ((Ico A A').card : ℝ) := by simp [norm_e_eq_one]
      _ ≤ L := by
        rw [Nat.card_Ico]; exact_mod_cast (by omega : A' - A ≤ L)
  have : ‖(1 / (L : ℂ))‖ = 1 / (L : ℝ) := by simp
  rw [this]
  calc 1 / (L : ℝ) * _ ≤ 1 / (L : ℝ) * L := by gcongr
    _ = 1 := by field_simp

lemma norm_coef_le (L : ℕ) [NeZero L] (A A' : ℕ) (hA' : A' ≤ L) (ξ : ZMod L) (hξ : ξ ≠ 0) :
    ‖coef L A A' ξ‖ ≤ 1 / (2 * (ξ.val : ℝ)) + 1 / (2 * ((L : ℝ) - ξ.val)) := by
  have hk : 0 < ξ.val := by
    rcases Nat.eq_zero_or_pos ξ.val with h | h
    · exact absurd ((ZMod.val_eq_zero ξ).mp h) hξ
    · exact h
  have hkL : ξ.val < L := ZMod.val_lt ξ
  have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hk' : (0 : ℝ) < ξ.val := by exact_mod_cast hk
  have hkL' : (0 : ℝ) < (L : ℝ) - ξ.val := by
    have : (ξ.val : ℝ) < L := by exact_mod_cast hkL
    linarith
  by_cases hAA : A ≤ A'
  swap
  · have : Ico A A' = ∅ := by ext x; simp; omega
    unfold coef; rw [this]; simp only [Finset.sum_empty, mul_zero, norm_zero]
    have h1 : 0 ≤ 1 / (2 * (ξ.val : ℝ)) := by positivity
    have h2 : 0 ≤ 1 / (2 * ((L : ℝ) - ξ.val)) := by
      apply div_nonneg (by norm_num); linarith
    linarith
  set α : ℝ := -((ξ.val : ℝ) / L) with hα
  have hαz : ∀ z : ℤ, α ≠ z := by
    intro z hz
    have hd := dist1_alt ξ.val L hk hkL
    have : dist1 α = 0 := by
      unfold dist1; rw [hz]; simp
    rw [← hα] at hd
    rw [this] at hd
    rcases hd with h | h
    · have : 0 < (ξ.val : ℝ) / L := by positivity
      linarith
    · have : 0 < ((L : ℝ) - ξ.val) / L := div_pos hkL' hL
      linarith
  have hsum := norm_sum_e_le_inv α hαz A (A' - A)
  have hrew : ∑ t ∈ Ico A (A + (A' - A)), Spec.e (α * (t : ℝ))
      = ∑ t ∈ Ico A A', Spec.e (-((ξ.val : ℝ) * (t : ℝ) / L)) := by
    have : A + (A' - A) = A' := by omega
    rw [this]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    congr 1; rw [hα]; ring
  rw [hrew] at hsum
  have hd : 0 < dist1 α := by
    rcases dist1_alt ξ.val L hk hkL with h | h
    · have : 0 < (ξ.val : ℝ) / L := by positivity
      rw [← hα] at h; linarith
    · have : 0 < ((L : ℝ) - ξ.val) / L := div_pos hkL' hL
      rw [← hα] at h; linarith
  unfold coef
  rw [norm_mul]
  have : ‖(1 / (L : ℂ))‖ = 1 / (L : ℝ) := by simp
  rw [this]
  have hbound : 1 / (2 * dist1 α) ≤ (L : ℝ) * (1 / (2 * (ξ.val : ℝ)) + 1 / (2 * ((L : ℝ) - ξ.val))) := by
    have hpos1 : 0 ≤ 1 / (2 * (ξ.val : ℝ)) := by positivity
    have hpos2 : 0 ≤ 1 / (2 * ((L : ℝ) - ξ.val)) := by
      apply div_nonneg (by norm_num); linarith
    rcases dist1_alt ξ.val L hk hkL with h | h
    · rw [← hα] at h
      have h1 : 1 / (2 * dist1 α) ≤ 1 / (2 * ((ξ.val : ℝ) / L)) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      have h2 : 1 / (2 * ((ξ.val : ℝ) / L)) = (L : ℝ) * (1 / (2 * (ξ.val : ℝ))) := by
        field_simp
      nlinarith
    · rw [← hα] at h
      have h1 : 1 / (2 * dist1 α) ≤ 1 / (2 * (((L : ℝ) - ξ.val) / L)) := by
        apply one_div_le_one_div_of_le (by have := div_pos hkL' hL; linarith)
        linarith
      have h2 : 1 / (2 * (((L : ℝ) - ξ.val) / L)) = (L : ℝ) * (1 / (2 * ((L : ℝ) - ξ.val))) := by
        field_simp
      nlinarith
  calc 1 / (L : ℝ) * _ ≤ 1 / (L : ℝ) * ((L : ℝ) * (1 / (2 * (ξ.val : ℝ)) + 1 / (2 * ((L : ℝ) - ξ.val)))) := by
        gcongr; exact hsum.trans hbound
    _ = _ := by field_simp

lemma norm_coef_le_nat (L : ℕ) [NeZero L] (A A' : ℕ) (hA' : A' ≤ L) (j : ℕ) (h1 : 1 ≤ j)
    (h2 : j < L) :
    ‖coef L A A' (j : ZMod L)‖ ≤ 1 / (2 * (j : ℝ)) + 1 / (2 * ((L : ℝ) - j)) := by
  have hne : (j : ZMod L) ≠ 0 := by
    intro h
    rw [← ZMod.val_eq_zero, ZMod.val_cast_of_lt h2] at h
    omega
  have := norm_coef_le L A A' hA' _ hne
  rwa [ZMod.val_cast_of_lt h2] at this

lemma sum_zmod_eq_range_real (L : ℕ) [NeZero L] (f : ℕ → ℝ) :
    ∑ ξ : ZMod L, f ξ.val = ∑ j ∈ range L, f j := by
  refine Finset.sum_nbij' (fun ξ => ξ.val) (fun j => (j : ZMod L)) ?_ ?_ ?_ ?_ ?_
  · intro ξ _; simp [ZMod.val_lt]
  · intro j _; simp
  · intro ξ _; simp
  · intro j hj; simp at hj; simp [ZMod.val_cast_of_lt hj]
  · intro ξ _; rfl

lemma harm_real (n : ℕ) : ∑ i ∈ range n, (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  have h2 : ((harmonic n : ℚ) : ℝ) = ∑ i ∈ range n, (1 : ℝ) / ((i : ℝ) + 1) := by
    unfold harmonic; push_cast; simp
  rw [← h2]; exact_mod_cast h

theorem interval_fourier (L : ℕ) [NeZero L] (hL : 2 ≤ L) (A A' : ℕ) (hA' : A' ≤ L) :
    ∃ a : ZMod L → ℂ,
      (∀ y : ZMod L, (if A ≤ y.val ∧ y.val < A' then (1 : ℂ) else 0)
          = ∑ ξ : ZMod L, a ξ * Spec.e ((ξ.val : ℝ) * (y.val : ℝ) / L)) ∧
      ∑ ξ, ‖a ξ‖ ≤ 3 + Real.log L := by
  refine ⟨coef L A A', ?_, ?_⟩
  · intro y
    have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
    have hy := ZMod.val_lt y
    have h1 : ∑ ξ : ZMod L, coef L A A' ξ * Spec.e ((ξ.val : ℝ) * (y.val : ℝ) / L)
        = (1 / (L : ℂ)) * ∑ t ∈ Ico A A',
            (if y.val = t then (L : ℂ) else 0) := by
      unfold coef
      have : ∀ ξ : ZMod L, (1 / (L : ℂ)) * (∑ t ∈ Ico A A', Spec.e (-((ξ.val : ℝ) * (t : ℝ) / L)))
          * Spec.e ((ξ.val : ℝ) * (y.val : ℝ) / L)
          = (1 / (L : ℂ)) * ∑ t ∈ Ico A A', (Spec.e ((ξ.val : ℝ) * (y.val : ℝ) / L)
              * Spec.e (-((ξ.val : ℝ) * (t : ℝ) / L))) := by
        intro ξ
        rw [mul_assoc, Finset.sum_mul]
        exact congrArg _ (Finset.sum_congr rfl (fun t _ => mul_comm _ _))
      simp_rw [this]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [Finset.mem_Ico] at ht
      exact inv_sum L y.val t hy (by omega)
    rw [h1]
    have h2 : ∑ t ∈ Ico A A', (if y.val = t then (L : ℂ) else 0)
        = if y.val ∈ Ico A A' then (L : ℂ) else 0 := by
      rw [Finset.sum_ite_eq]
    rw [h2]
    by_cases hm : y.val ∈ Ico A A'
    · rw [if_pos hm, if_pos (Finset.mem_Ico.mp hm)]; field_simp
    · rw [if_neg hm, if_neg (fun h => hm (Finset.mem_Ico.mpr h))]; simp
  · obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
    have hn : 1 ≤ n := by omega
    have hcast : ∀ j : ℕ, j < n + 1 → ((j : ZMod (n + 1))).val = j := fun j hj =>
      ZMod.val_cast_of_lt hj
    have e1 : ∑ ξ : ZMod (n + 1), ‖coef (n + 1) A A' ξ‖
        = ∑ j ∈ range (n + 1), ‖coef (n + 1) A A' (j : ZMod (n + 1))‖ := by
      rw [← sum_zmod_eq_range_real (n + 1) (fun j => ‖coef (n + 1) A A' (j : ZMod (n + 1))‖)]
      refine Finset.sum_congr rfl (fun ξ _ => ?_)
      simp
    rw [e1, Finset.sum_range_succ']
    have hterm : ∀ i ∈ range n, ‖coef (n + 1) A A' ((i + 1 : ℕ) : ZMod (n + 1))‖
        ≤ 1 / (2 * ((i : ℝ) + 1)) + 1 / (2 * ((n : ℝ) - i)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have := norm_coef_le_nat (n + 1) A A' hA' (i + 1) (by omega) (by omega)
      have e2 : ((n + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ) = (n : ℝ) - i := by push_cast; ring
      have e3 : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
      rw [e2, e3] at this
      exact this
    have hsum1 : ∑ i ∈ range n, ‖coef (n + 1) A A' ((i + 1 : ℕ) : ZMod (n + 1))‖
        ≤ ∑ i ∈ range n, (1 / (2 * ((i : ℝ) + 1)) + 1 / (2 * ((n : ℝ) - i))) :=
      Finset.sum_le_sum hterm
    have hrefl : ∑ i ∈ range n, (1 : ℝ) / (2 * ((n : ℝ) - i))
        = ∑ i ∈ range n, (1 : ℝ) / (2 * ((i : ℝ) + 1)) := by
      rw [← Finset.sum_range_reflect (fun i : ℕ => (1 : ℝ) / (2 * ((i : ℝ) + 1))) n]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      have : ((n - 1 - i : ℕ) : ℝ) = (n : ℝ) - 1 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      rw [this]; ring_nf
    have hH := harm_real n
    have hhalf : ∑ i ∈ range n, (1 : ℝ) / (2 * ((i : ℝ) + 1))
        = (1 / 2) * ∑ i ∈ range n, (1 : ℝ) / ((i : ℝ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      field_simp
    have h0 := norm_coef_le_one (n + 1) A A' hA' ((0 : ℕ) : ZMod (n + 1))
    have hlog : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
      apply Real.log_le_log (by exact_mod_cast hn)
      push_cast; linarith
    rw [Finset.sum_add_distrib, hrefl] at hsum1
    linarith

end H4
