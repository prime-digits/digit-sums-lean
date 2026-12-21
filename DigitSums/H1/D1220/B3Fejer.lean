import DigitSums.H1.D1220.B3SubcaseBCore

/-!
# D1220 / (b3): the Fejér kernel (jump neighbourhoods of `Node_PCFejer`, Step 2) -- PROVED parts

With `S_J(x) = Σ_{k<J} e(kx)` and the Fejér kernel `F_J = |S_J|²/J`:
* `double_sum_diff`: `Σ_{k,k'<J} g(k-k') = Σ_{|h|≤J} (J-|h|) g(h)`;
* `norm_sq_sum_ep`: `|S_J(x)|² = Σ_{|h|≤J} (J-|h|) e(hx)` (so `F_J = Σ_{|h|<J} (1-|h|/J) e(hx) ≥ 0`);
* `fejer_lower`: `1 ≤ (π²/(4J)) F_J(x)` for `‖x‖ ≤ 1/(2J)`, i.e. `(π²/(4J)) F_J` majorizes `1_{‖x‖ ≤ 1/(2J)}`
  and has Fourier coefficients `≤ π²/(4J)` (the majorant `ψ` of l.1912-1916).
-/

namespace D1220.B3

open Finset

theorem sum_Ico_neg (g : ℤ → ℂ) (J : ℕ) :
    ∑ k ∈ range J, g ((k : ℤ) - J) = ∑ h ∈ Finset.Ico (-(J : ℤ)) 0, g h := by
  refine Finset.sum_nbij' (fun k => (k : ℤ) - J) (fun h => (h + J).toNat) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
  · intro h hh; simp only [Finset.mem_Ico] at hh; simp only [Finset.mem_range]; omega
  · intro k hk; simp only [Finset.mem_range] at hk; omega
  · intro h hh; simp only [Finset.mem_Ico] at hh; omega
  · intro k hk; rfl

theorem sum_Icc_pos (g : ℤ → ℂ) (J : ℕ) :
    ∑ k ∈ range (J + 1), g ((J : ℤ) - k) = ∑ h ∈ Finset.Icc (0 : ℤ) J, g h := by
  refine Finset.sum_nbij' (fun k => (J : ℤ) - k) (fun h => (J - h).toNat) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
  · intro h hh; simp only [Finset.mem_Icc] at hh; simp only [Finset.mem_range]; omega
  · intro k hk; simp only [Finset.mem_range] at hk; omega
  · intro h hh; simp only [Finset.mem_Icc] at hh; omega
  · intro k hk; rfl

/-- `Σ_{k,k'<J} g(k - k') = Σ_{|h|≤J} (J - |h|) g(h)`. -/
theorem double_sum_diff (g : ℤ → ℂ) (J : ℕ) :
    ∑ k ∈ range J, ∑ k' ∈ range J, g ((k : ℤ) - k') =
      ∑ h ∈ Finset.Icc (-(J : ℤ)) J, (((J : ℤ) - |h| : ℤ)) • g h := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hL : ∑ k ∈ range (J + 1), ∑ k' ∈ range (J + 1), g ((k : ℤ) - k') =
        ∑ k ∈ range J, ∑ k' ∈ range J, g ((k : ℤ) - k') +
          ∑ h ∈ Finset.Icc (-(J : ℤ)) J, g h := by
      rw [Finset.sum_range_succ]
      simp only [Finset.sum_range_succ _ J, Finset.sum_add_distrib]
      have e1 := sum_Ico_neg g J
      have e2 := sum_Icc_pos g J
      have e3 : ∑ h ∈ Finset.Icc (-(J : ℤ)) J, g h =
          ∑ h ∈ Finset.Ico (-(J : ℤ)) 0, g h + ∑ h ∈ Finset.Icc (0 : ℤ) J, g h := by
        rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc (a := (0 : ℤ))]
        rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
          Finset.Ico_union_Ico_eq_Ico (show -(J : ℤ) ≤ 0 by omega) (show (0 : ℤ) ≤ (J : ℤ) + 1 by omega)]
      rw [e3, ← e1, ← e2, Finset.sum_range_succ (fun k => g ((J : ℤ) - k)) J]
      ring
    have hR : ∑ h ∈ Finset.Icc (-((J + 1 : ℕ) : ℤ)) ((J + 1 : ℕ) : ℤ), ((((J + 1 : ℕ) : ℤ) - |h| : ℤ)) • g h =
        ∑ h ∈ Finset.Icc (-(J : ℤ)) J, (((J : ℤ) - |h| : ℤ)) • g h +
          ∑ h ∈ Finset.Icc (-(J : ℤ)) J, g h := by
      have hsub : Finset.Icc (-(J : ℤ)) J ⊆ Finset.Icc (-((J + 1 : ℕ) : ℤ)) ((J + 1 : ℕ) : ℤ) := by
        intro h hh; simp only [Finset.mem_Icc] at hh ⊢; push_cast; omega
      rw [← Finset.sum_subset hsub (fun h hh hn => by
        simp only [Finset.mem_Icc, not_and, not_le] at hh hn
        have : |h| = (J : ℤ) + 1 := by
          rw [abs_eq_max_neg]; push_cast at hh; omega
        rw [this]; simp), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      push_cast
      rw [show ((J : ℤ) + 1 - |h|) = ((J : ℤ) - |h|) + 1 by ring, add_smul, one_smul]
    rw [hL, hR, ih]


theorem d1_eq_abs (z : ℝ) (h : |z| ≤ 1 / 2) : d1 z = |z| := by
  refine le_antisymm (by simpa using d1_le_abs z 0) ?_
  unfold d1
  by_cases hn : round z = 0
  · rw [hn]; simp
  · have h1 : (1 : ℝ) ≤ |((round z : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |round z| := Int.one_le_abs hn
      exact_mod_cast this
    have h2 : |((round z : ℤ) : ℝ)| ≤ |z - round z| + |z| := by
      calc |((round z : ℤ) : ℝ)| = |z - (z - round z)| := by ring_nf
        _ ≤ |z| + |z - round z| := abs_sub _ _
        _ = _ := add_comm _ _
    linarith

theorem conj_ep (t : ℝ) : (starRingEnd ℂ) (ep t) = ep (-t) := by
  unfold ep
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast; ring

theorem norm_sq_sum_ep (J : ℕ) (x : ℝ) :
    (((‖∑ k ∈ range J, ep (x * k)‖ ^ 2 : ℝ)) : ℂ) =
      ∑ h ∈ Finset.Icc (-(J : ℤ)) J, (((J : ℤ) - |h| : ℤ)) • ep (x * h) := by
  rw [← double_sum_diff (fun h : ℤ => ep (x * h)) J]
  rw [show (((‖∑ k ∈ range J, ep (x * k)‖ ^ 2 : ℝ)) : ℂ) =
      (∑ k ∈ range J, ep (x * k)) * (starRingEnd ℂ) (∑ k ∈ range J, ep (x * k)) by
    rw [Complex.mul_conj]; simp [Complex.normSq_eq_norm_sq]]
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  rw [conj_ep, ← ep_add]
  congr 1; push_cast; ring

/-- `|S_J(x)| ≥ 2J/π` for `‖x‖ ≤ 1/(2J)`. -/
theorem fejer_sum_lower (J : ℕ) (hJ : 1 ≤ J) (x : ℝ) (hx : d1 x ≤ 1 / (2 * J)) :
    2 * J / Real.pi ≤ ‖∑ k ∈ range J, ep (x * k)‖ := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  set y := x - round x with hy
  have hyd : d1 x = |y| := rfl
  have hshift : ∀ k : ℕ, ep (x * k) = ep (y * k) := by
    intro k
    have : x * k = y * k + ((round x * k : ℤ) : ℝ) := by rw [hy]; push_cast; ring
    rw [this, ep_add, ep_int, mul_one]
  simp_rw [hshift]
  have hpi := Real.pi_pos
  by_cases hy0 : y = 0
  · simp [hy0, ep]
    have : (2 : ℝ) / Real.pi ≤ 1 := by rw [div_le_one hpi]; linarith [Real.pi_gt_three]
    calc 2 * (J : ℝ) / Real.pi = (2 / Real.pi) * J := by ring
      _ ≤ 1 * J := mul_le_mul_of_nonneg_right this hJR.le
      _ = J := one_mul _
  · have hy2 : |y| ≤ 1 / 2 := by rw [← hyd]; exact d1_le_half x
    have hne : ep y ≠ 1 := by
      intro h1
      have := four_d1_le_norm_ep_sub_one y
      rw [h1, sub_self, norm_zero, d1_eq_abs y hy2] at this
      have := abs_pos.2 hy0
      linarith
    have hz : ∀ k : ℕ, ep (y * k) = ep y ^ k := by
      intro k
      induction k with
      | zero => simp [ep]
      | succ k ih => rw [Nat.cast_succ, mul_add, mul_one, ep_add, ih, pow_succ]
    simp_rw [hz]
    rw [geom_sum_eq hne, norm_div]
    have hden0 : 0 < ‖ep y - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    -- numerator: `ep y ^ J = ep (J y)`
    have hnum : ‖ep y ^ J - 1‖ ≥ 4 * (J * |y|) := by
      have e : ep y ^ J = ep (J * y) := by
        rw [← hz J] ; congr 1; ring
      rw [e]
      have h4 := four_d1_le_norm_ep_sub_one (J * y)
      have hJy : |(J : ℝ) * y| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hJR]
        have := hx; rw [hyd] at this
        calc (J : ℝ) * |y| ≤ J * (1 / (2 * J)) := mul_le_mul_of_nonneg_left this hJR.le
          _ = 1 / 2 := by field_simp
      have hd : d1 ((J : ℝ) * y) = J * |y| := by
        rw [d1_eq_abs _ hJy, abs_mul, abs_of_pos hJR]
      rw [hd] at h4
      linarith
    have hdenle : ‖ep y - 1‖ ≤ 2 * Real.pi * |y| := by
      unfold ep
      rw [mul_comm]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
    rw [le_div_iff₀ hden0]
    have hy1 : 0 < |y| := abs_pos.2 hy0
    calc 2 * (J : ℝ) / Real.pi * ‖ep y - 1‖ ≤ 2 * (J : ℝ) / Real.pi * (2 * Real.pi * |y|) :=
          mul_le_mul_of_nonneg_left hdenle (by positivity)
      _ = 4 * (J * |y|) := by field_simp; ring
      _ ≤ _ := hnum


/-- **Fejér majorant** (l.1912-1916): for `‖x‖ ≤ 1/(2J)`, `1 ≤ (π²/(4J)) F_J(x)` where
`F_J(x) = |S_J(x)|²/J = Σ_{|h|<J}(1-|h|/J) e(hx) ≥ 0` (`norm_sq_sum_ep`). -/
theorem fejer_lower (J : ℕ) (hJ : 1 ≤ J) (x : ℝ) (hx : d1 x ≤ 1 / (2 * J)) :
    1 ≤ Real.pi ^ 2 / (4 * J) * (‖∑ k ∈ range J, ep (x * k)‖ ^ 2 / J) := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have h := fejer_sum_lower J hJ x hx
  have hpi := Real.pi_pos
  have h2 : (2 * (J : ℝ) / Real.pi) ^ 2 ≤ ‖∑ k ∈ range J, ep (x * k)‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  have e : Real.pi ^ 2 / (4 * J) * ((2 * (J : ℝ) / Real.pi) ^ 2 / J) = 1 := by field_simp; norm_num
  calc (1 : ℝ) = Real.pi ^ 2 / (4 * J) * ((2 * (J : ℝ) / Real.pi) ^ 2 / J) := e.symm
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right h2 hJR.le

end D1220.B3
