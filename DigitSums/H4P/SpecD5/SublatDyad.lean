import DigitSums.H4P.SpecD5.SublatKS

/-! Q13048 (fork B): dyadic majorization `D_S ≤ π² ∑_j 2^{-j} K_{⌊S/2^j⌋}`
(paper `thm:carry-contraction`, paragraph "To pass from `K_S` to `D_S`"). -/

open Finset
open scoped BigOperators

namespace H4P.SpecD5
open H4P.SpecHL

theorem distZ_eq_abs_of_le (z : ℝ) (h : |z| ≤ 1 / 2) : distZ z = |z| := by
  unfold distZ
  rw [abs_le] at h
  rcases lt_or_eq_of_le h.2 with h2 | h2
  · have : round z = 0 := by
      rw [round_eq, Int.floor_eq_zero_iff]; exact ⟨by linarith, by linarith⟩
    rw [this]; simp
  · have : round z = 1 := by
      rw [round_eq, Int.floor_eq_iff]; subst h2; norm_num
    rw [this, h2]; norm_num

theorem distZ_le_half' (x : ℝ) : distZ x ≤ 1 / 2 := abs_sub_round x

theorem DS_le_one' (S : ℕ) (x : ℝ) : DS S x ≤ 1 := by
  unfold DS; split_ifs
  · exact le_refl _
  · exact min_le_left _ _

theorem KS_nonneg' (S : ℕ) (x : ℝ) : 0 ≤ KS S x := by unfold KS; positivity

theorem KS_lower (M : ℕ) (hM : 1 ≤ M) (x : ℝ) (h : distZ x ≤ 1 / (2 * M)) :
    4 / Real.pi ^ 2 ≤ KS M x := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have hsum : ∀ s : ℕ, e ((s : ℝ) * x) = (e x) ^ s := fun s => (e_pow x s).symm
  unfold KS
  by_cases hne : e x = 1
  · have h1 : ∑ s ∈ range M, e ((s : ℝ) * x) = M := by simp [hsum, hne]
    have hc : (1 / (M : ℂ)) * (M : ℂ) = 1 := by
      have : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
      field_simp
    rw [h1, hc, norm_one, one_pow, div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  · set n : ℤ := round x with hn
    set y : ℝ := x - n with hy
    have hxy : x = y + n := by rw [hy]; ring
    have hdy : distZ x = |y| := rfl
    have hy0 : y ≠ 0 := by
      intro h0
      apply hne
      rw [hxy, h0, zero_add, e_int]
    have hex : e x = e y := by rw [hxy, e_add, e_int, mul_one]
    have hyp : 0 < |y| := abs_pos.mpr hy0
    have hyM : |y| ≤ 1 / (2 * M) := by rw [← hdy]; exact h
    have hMy : |(M : ℝ) * y| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hM0]
      calc (M : ℝ) * |y| ≤ M * (1 / (2 * M)) := by gcongr
        _ = 1 / 2 := by field_simp
    -- upper bound on |e x - 1|
    have hB : ‖e x - 1‖ ≤ 2 * Real.pi * |y| := by
      rw [hex]
      have : e y = Complex.exp (Complex.I * ((2 * Real.pi * y : ℝ) : ℂ)) := by
        unfold e; congr 1; push_cast; ring
      rw [this]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hπ]; norm_num
    -- lower bound on |e x ^ M - 1|
    have hdM : distZ ((M : ℝ) * x) = M * |y| := by
      have : (M : ℝ) * x = (M : ℝ) * y + ((M * n : ℤ) : ℝ) := by rw [hxy]; push_cast; ring
      rw [this, distZ_add_int, distZ_eq_abs_of_le _ hMy, abs_mul, abs_of_pos hM0]
    have hA : 4 * ((M : ℝ) * |y|) ≤ ‖e x ^ M - 1‖ := by
      rw [e_pow, ← hdM]; exact norm_e_sub_one _
    have hBpos : 0 < ‖e x - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hgeo : ∑ s ∈ range M, e ((s : ℝ) * x) = (e x ^ M - 1) / (e x - 1) := by
      simp_rw [hsum]; exact geom_sum_eq hne M
    have hnorm : ‖(1 / (M : ℂ)) * ∑ s ∈ range M, e ((s : ℝ) * x)‖
        = (1 / (M : ℝ)) * (‖e x ^ M - 1‖ / ‖e x - 1‖) := by
      rw [hgeo, norm_mul, norm_div, norm_div, norm_one, Complex.norm_natCast]
    have hlow : 2 / Real.pi ≤ ‖(1 / (M : ℂ)) * ∑ s ∈ range M, e ((s : ℝ) * x)‖ := by
      rw [hnorm]
      have h1 : 2 * (M : ℝ) / Real.pi ≤ ‖e x ^ M - 1‖ / ‖e x - 1‖ := by
        rw [le_div_iff₀ hBpos]
        calc 2 * (M : ℝ) / Real.pi * ‖e x - 1‖
            ≤ 2 * (M : ℝ) / Real.pi * (2 * Real.pi * |y|) := by gcongr
          _ = 4 * ((M : ℝ) * |y|) := by field_simp; ring
          _ ≤ _ := hA
      calc 2 / Real.pi = (1 / (M : ℝ)) * (2 * M / Real.pi) := by field_simp
        _ ≤ _ := by gcongr
    calc 4 / Real.pi ^ 2 = (2 / Real.pi) ^ 2 := by field_simp; ring
      _ ≤ _ := by gcongr

theorem DS_le_dyadic (S : ℕ) (hS : 1 ≤ S) (x : ℝ) :
    DS S x ≤ Real.pi ^ 2 * ∑ j ∈ range (Nat.log 2 S + 1), (1 / 2 : ℝ) ^ j * KS (S / 2 ^ j) x := by
  set J := Nat.log 2 S with hJ
  have hS0 : S ≠ 0 := by omega
  have h2J : 2 ^ J ≤ S := Nat.pow_log_le_self 2 hS0
  have hlt : S < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) S
  have hSj1 : ∀ j ≤ J, 1 ≤ S / 2 ^ j := fun j hj =>
    Nat.div_pos ((Nat.pow_le_pow_right (by norm_num) hj).trans h2J) (by positivity)
  have hSJ : S / 2 ^ J = 1 := by
    apply le_antisymm
    · have : S / 2 ^ J < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at hlt; linarith
      omega
    · exact hSj1 J le_rfl
  have hSjle : ∀ j, (((S / 2 ^ j : ℕ) : ℝ)) * 2 ^ j ≤ S := by
    intro j
    exact_mod_cast Nat.div_mul_le_self S (2 ^ j)
  have hP : ∃ j, distZ x ≤ 1 / (2 * ((S / 2 ^ j : ℕ) : ℝ)) :=
    ⟨J, by rw [hSJ]; simpa using distZ_le_half' x⟩
  classical
  set j0 := Nat.find hP with hj0
  have hj0P : distZ x ≤ 1 / (2 * ((S / 2 ^ j0 : ℕ) : ℝ)) := Nat.find_spec hP
  have hj0J : j0 ≤ J := Nat.find_min' hP (by rw [hSJ]; simpa using distZ_le_half' x)
  have hkey : DS S x ≤ 4 * (1 / 2 : ℝ) ^ j0 := by
    rcases Nat.eq_zero_or_pos j0 with h0 | hpos
    · rw [h0]; have := DS_le_one' S x; norm_num; linarith
    · obtain ⟨i, hi⟩ : ∃ i, j0 = i + 1 := ⟨j0 - 1, by omega⟩
      have hnot : ¬ distZ x ≤ 1 / (2 * ((S / 2 ^ i : ℕ) : ℝ)) :=
        Nat.find_min hP (by omega)
      have hiJ : i ≤ J := by omega
      have hSi : (1 : ℝ) ≤ ((S / 2 ^ i : ℕ) : ℝ) := by exact_mod_cast hSj1 i hiJ
      have hd : 1 / (2 * ((S / 2 ^ i : ℕ) : ℝ)) < distZ x := not_le.mp hnot
      have hdpos : 0 < distZ x := lt_trans (by positivity) hd
      have hSr : (1 : ℝ) ≤ S := by exact_mod_cast hS
      have h1 : 1 < 2 * ((S / 2 ^ i : ℕ) : ℝ) * distZ x := by
        rw [div_lt_iff₀ (by positivity)] at hd; linarith
      have h2i : (2 : ℝ) ^ i < 2 * S * distZ x := by
        have := hSjle i
        have h2pos : (0 : ℝ) < 2 ^ i := by positivity
        nlinarith [mul_pos h2pos hdpos]
      have hne : distZ x ≠ 0 := hdpos.ne'
      have hDS : DS S x ≤ 1 / ((S : ℝ) * distZ x) := by
        unfold DS; rw [if_neg hne]; exact min_le_right _ _
      refine hDS.trans ?_
      rw [hi, pow_succ]
      rw [div_le_iff₀ (by positivity)]
      have : (1 / 2 : ℝ) ^ i = 1 / 2 ^ i := by rw [one_div_pow]
      rw [this]
      rw [show 4 * (1 / 2 ^ i * (1 / 2) : ℝ) * ((S : ℝ) * distZ x) = 2 * S * distZ x / 2 ^ i by
        field_simp; ring]
      rw [le_div_iff₀ (by positivity)]
      linarith
  have hKS := KS_lower (S / 2 ^ j0) (hSj1 j0 hj0J) x hj0P
  have hmem : j0 ∈ range (J + 1) := mem_range.mpr (by omega)
  have hterm := Finset.single_le_sum (f := fun j => (1 / 2 : ℝ) ^ j * KS (S / 2 ^ j) x)
    (fun j _ => mul_nonneg (by positivity) (KS_nonneg' _ _)) hmem
  have hπ2 : 0 < Real.pi ^ 2 := by positivity
  calc DS S x ≤ 4 * (1 / 2 : ℝ) ^ j0 := hkey
    _ = Real.pi ^ 2 * ((1 / 2 : ℝ) ^ j0 * (4 / Real.pi ^ 2)) := by field_simp
    _ ≤ Real.pi ^ 2 * ((1 / 2 : ℝ) ^ j0 * KS (S / 2 ^ j0) x) := by gcongr
    _ ≤ _ := by gcongr

end H4P.SpecD5

#print axioms H4P.SpecD5.DS_le_dyadic
