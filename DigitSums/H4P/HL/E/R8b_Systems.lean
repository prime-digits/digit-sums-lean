import DigitSums.H4P.HL.E.R8b_Params

/-!
# Node R8 (Duet E, seat R8b): the polynomial-system facts `SystemTZ` and `Strip2TZ`

Paper: `H4-final-v7.3.tex`, `lem:majorant-m4` l.296–317 (the system
`x, x + P_k(m), …, x + P_d(m)` with `P_j(m) = ((Wm + r)^j − r^j)/W`) and l.407 (the two-form
strip system `x + e + q t_i`). These are the open elementary sub-nodes R8.8a-sys
(`E/R8_GoodBound.lean`, `SystemTZ`) and R8.8b-sys (`E/R8_Strip.lean`, `Strip2TZ`) of the
earlier Duet E seat.

STATUS: COMPILED by seat r8 on 2026-12-18 (Lean v4.37.0-rc1, rc=0, no `sorry`; `#print axioms` of
the main results: propext, Classical.choice, Quot.sound; see /home/claude/gatetools/ax-r8.lean).

## Conditions found (FINDING, see the report)

* `SystemTZ d η κ Cc w` needs `Cc/κ ≥ d`: the coefficients of `P_j` are
  `C(j,i+1) W^i r^{j−i−1}`, of size up to `≈ 2^d W^{d−1}` (`r ≤ W`), and `A^{Cc} = W^{Cc/κ}`.
  With `Cc/κ ≥ d` and `W ≥ max 2 (d 2^d)` (i.e. `w → ∞`) it holds. The earlier E seat's
  `goodBound_of_majorantM4` only asks `2 ≤ Cc`; a caller must therefore take
  `Cc ≥ max 2 (d κ)`.
* `Strip2TZ` needs `Cc/κ ≥ B_Pel + 1` (the coefficient `q W^{b'}`, `b' ≤ ⌊B_Pel⌋`, `q ≤ Q ≤ W`).
  `Cc = D_*` suffices under R14's `Admissible κ` (`B_Pel + 1 < D_*/κ`).
-/

open Finset Filter Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R8

namespace H4P.HL.E.R8b

/-! ## Coefficients of `P_j` -/

/-- The coefficients of the one-variable polynomial `P_j`. -/
theorem coeff_PMv (W r j : ℕ) (s : Fin 1 →₀ ℕ) :
    (PMv W r j).coeff s = ∑ i ∈ range j,
      ((j.choose (i + 1) * W ^ i * r ^ (j - (i + 1)) : ℕ) : ℤ) *
        (if Finsupp.single 0 (i + 1) = s then 1 else 0) := by
  unfold PMv
  rw [MvPolynomial.coeff_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]

theorem coeff_PMv_nonneg (W r j : ℕ) (s : Fin 1 →₀ ℕ) : 0 ≤ (PMv W r j).coeff s := by
  rw [coeff_PMv]
  refine sum_nonneg fun i _ => ?_
  split_ifs <;> positivity

theorem coeff_PMv_le (W r j : ℕ) (s : Fin 1 →₀ ℕ) :
    (PMv W r j).coeff s ≤
      ∑ i ∈ range j, ((j.choose (i + 1) * W ^ i * r ^ (j - (i + 1)) : ℕ) : ℤ) := by
  rw [coeff_PMv]
  refine sum_le_sum fun i _ => ?_
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]; positivity

/-- `∑_{i<j} C(j,i+1) W^i r^{j−i−1} ≤ j 2^j W^{j−1}` for `r ≤ W`. -/
theorem sum_cPM_le {W r j : ℕ} (hr : r ≤ W) :
    ∑ i ∈ range j, j.choose (i + 1) * W ^ i * r ^ (j - (i + 1)) ≤ j * (2 ^ j * W ^ (j - 1)) := by
  calc ∑ i ∈ range j, j.choose (i + 1) * W ^ i * r ^ (j - (i + 1))
      ≤ ∑ _i ∈ range j, 2 ^ j * W ^ (j - 1) := by
        refine sum_le_sum fun i hi => ?_
        have hi' := mem_range.mp hi
        have h1 : j.choose (i + 1) ≤ 2 ^ j := Nat.choose_le_two_pow j (i + 1)
        have h2 : r ^ (j - (i + 1)) ≤ W ^ (j - (i + 1)) := Nat.pow_le_pow_left hr _
        have h3 : W ^ i * W ^ (j - (i + 1)) = W ^ (j - 1) := by
          rw [← pow_add]; congr 1; omega
        calc j.choose (i + 1) * W ^ i * r ^ (j - (i + 1))
            ≤ 2 ^ j * W ^ i * W ^ (j - (i + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2
          _ = 2 ^ j * W ^ (j - 1) := by rw [mul_assoc, h3]
    _ = j * (2 ^ j * W ^ (j - 1)) := by rw [sum_const, card_range, smul_eq_mul]

/-- Every coefficient of `P_j` (`j ≤ d`) is in `[0, W^d]` once `W ≥ d 2^d`, `r ≤ W`. -/
theorem abs_coeff_PMv_le {W r j d : ℕ} (hr : r ≤ W) (hW1 : 1 ≤ W) (hd : 1 ≤ d) (hjd : j ≤ d)
    (hWd : d * 2 ^ d ≤ W) (s : Fin 1 →₀ ℕ) :
    |((PMv W r j).coeff s : ℝ)| ≤ (W : ℝ) ^ d := by
  have h0 := coeff_PMv_nonneg W r j s
  have h1 := coeff_PMv_le W r j s
  have h2 := sum_cPM_le (W := W) (r := r) (j := j) hr
  have hN : j * (2 ^ j * W ^ (j - 1)) ≤ W ^ d := by
    have hA : j * (2 ^ j * W ^ (j - 1)) ≤ d * (2 ^ d * W ^ (d - 1)) :=
      Nat.mul_le_mul hjd (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hjd)
        (Nat.pow_le_pow_right hW1 (by omega)))
    have hB : d * (2 ^ d * W ^ (d - 1)) ≤ W * W ^ (d - 1) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hWd
    have hC : W * W ^ (d - 1) = W ^ d := by
      rw [← pow_succ']; congr 1; omega
    exact hA.trans (hB.trans hC.le)
  have h3 : (PMv W r j).coeff s ≤ ((W ^ d : ℕ) : ℤ) := by
    refine h1.trans ?_
    rw [← Nat.cast_sum]
    exact_mod_cast h2.trans hN
  rw [abs_of_nonneg (by exact_mod_cast h0)]
  exact_mod_cast h3

/-- The top coefficient of `P_j` (`j ≥ 1`) is `W^{j−1} > 0`. -/
theorem coeff_PMv_top_pos {W r j : ℕ} (hW : 0 < W) (hj : 1 ≤ j) :
    0 < (PMv W r j).coeff (Finsupp.single 0 j) := by
  rw [coeff_PMv]
  have hj' : j - 1 + 1 = j := by omega
  refine Finset.sum_pos' (fun i _ => by split_ifs <;> positivity)
    ⟨j - 1, mem_range.mpr (by omega), ?_⟩
  rw [if_pos (by rw [hj']), mul_one]
  have : 0 < j.choose (j - 1 + 1) * W ^ (j - 1) * r ^ (j - (j - 1 + 1)) := by
    rw [hj', Nat.choose_self, Nat.sub_self, pow_zero, mul_one, one_mul]
    exact pow_pos hW _
  exact_mod_cast this

/-- Coefficients of `P_j` above degree `j` vanish. -/
theorem coeff_PMv_above {W r j n : ℕ} (h : j < n) :
    (PMv W r j).coeff (Finsupp.single 0 n) = 0 := by
  rw [coeff_PMv]
  refine sum_eq_zero fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [if_neg, mul_zero]
  intro he
  have := Finsupp.single_injective (0 : Fin 1) he
  omega

/-! ## Values of `P_j` on the box -/

/-- For `1 ≤ m ≤ M`: `0 ≤ P_j(m) ≤ W^{d−1} (2M)^d` (`1 ≤ j ≤ d`, `r ≤ W`). -/
theorem eval_PMv_bounds {W r j d M : ℕ} (hr : r ≤ W) (hW1 : 1 ≤ W) (hj : 1 ≤ j) (hjd : j ≤ d)
    (mv : Fin 1 → ℤ) (h1 : 1 ≤ mv 0) (hM : mv 0 ≤ (M : ℤ)) :
    0 ≤ ((MvPolynomial.eval mv (PMv W r j) : ℤ) : ℝ) ∧
      ((MvPolynomial.eval mv (PMv W r j) : ℤ) : ℝ) ≤
        (W : ℝ) ^ (d - 1) * (2 * (M : ℝ)) ^ d := by
  set e : ℝ := ((MvPolynomial.eval mv (PMv W r j) : ℤ) : ℝ) with he
  set x : ℝ := ((mv 0 : ℤ) : ℝ) with hx
  have hE : (W : ℝ) * e = ((W : ℝ) * x + r) ^ j - (r : ℝ) ^ j := by
    rw [he, hx]; exact_mod_cast W_mul_eval_PMv W r j mv
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast h1
  have hxM : x ≤ M := by rw [hx]; exact_mod_cast hM
  have hW1R : (1 : ℝ) ≤ W := by exact_mod_cast hW1
  have hW0R : (0 : ℝ) < W := by linarith
  have hrR : (r : ℝ) ≤ W := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hWx : (0 : ℝ) ≤ W * x := by nlinarith
  have hbase : (r : ℝ) ≤ W * x + r := by linarith
  have hlow : (r : ℝ) ^ j ≤ (W * x + r) ^ j := pow_le_pow_left₀ hr0 hbase j
  have hup1 : (W * x + r : ℝ) ≤ W * (2 * x) := by nlinarith
  have hup : (W * x + r : ℝ) ^ j ≤ (W * (2 * x)) ^ j :=
    pow_le_pow_left₀ (hr0.trans hbase) hup1 j
  have hsplit : ((W : ℝ) * (2 * x)) ^ j = W * ((W : ℝ) ^ (j - 1) * (2 * x) ^ j) := by
    rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj]
  have hWe : (W : ℝ) * e ≤ (W : ℝ) * ((W : ℝ) ^ (j - 1) * (2 * x) ^ j) := by
    rw [hE, ← hsplit]
    have : (0 : ℝ) ≤ (r : ℝ) ^ j := pow_nonneg hr0 j
    linarith
  have hupper : e ≤ (W : ℝ) ^ (j - 1) * (2 * x) ^ j := le_of_mul_le_mul_left hWe hW0R
  have hlowE : 0 ≤ e := by
    have h0 : 0 ≤ (W : ℝ) * e := by rw [hE]; linarith
    by_contra hneg
    push_neg at hneg
    nlinarith
  have h2x : (1 : ℝ) ≤ 2 * x := by linarith
  have hA : (W : ℝ) ^ (j - 1) ≤ (W : ℝ) ^ (d - 1) := pow_le_pow_right₀ hW1R (by omega)
  have hB : (2 * x) ^ j ≤ (2 * x) ^ d := pow_le_pow_right₀ h2x hjd
  have hC : (2 * x) ^ d ≤ (2 * (M : ℝ)) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) d
  refine ⟨hlowE, hupper.trans ?_⟩
  exact mul_le_mul hA (hB.trans hC) (pow_nonneg (by linarith) j) (by positivity)

/-! ## `A^{Cc}` against powers of `W` -/

/-- `W^n ≤ A^{Cc} = W^{Cc/κ}` when `n ≤ Cc/κ`. -/
theorem Apar_pow_ge {κ Cc : ℝ} {w n : ℕ} (_hκ : 0 < κ) (hC : (n : ℝ) ≤ Cc / κ)
    (hW1 : (1 : ℝ) ≤ primorial w) : (primorial w : ℝ) ^ n ≤ Apar κ w ^ Cc := by
  unfold Apar
  rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hW1 hC

theorem Apar_pow_nonneg (κ Cc : ℝ) (w : ℕ) : 0 ≤ Apar κ w ^ Cc := by
  unfold Apar; positivity

theorem Ns_cast (d w H : ℕ) :
    (Ns d w H : ℝ) = (primorial w : ℝ) ^ (d - 1) * (2 * (Hp w H : ℝ)) ^ d := by
  unfold Ns; push_cast; ring

/-! ## `SystemTZ` -/

/-- **R8.8a-sys (`SystemTZ`)** for `Cc/κ ≥ d`, `w → ∞`. PROVED (compiled). -/
theorem systemTZ_of {d : ℕ} (hd : 1 ≤ d) {η κ Cc : ℝ} (hκ : 0 < κ) (hC : (d : ℝ) ≤ Cc / κ)
    {w : ℝ → ℕ} (hw : Tendsto w atTop atTop) : SystemTZ d η κ Cc w := by
  filter_upwards [hw.eventually_ge_atTop (max 2 (d * 2 ^ d))] with X hwX
  intro H b r hv k hk hkd Ntz hNtz
  obtain ⟨-, -, hadm⟩ := hv
  have hWge : max 2 (d * 2 ^ d) ≤ primorial (w X) := hwX.trans le_primorial_self
  have hW2 : 2 ≤ primorial (w X) := (le_max_left _ _).trans hWge
  have hWd : d * 2 ^ d ≤ primorial (w X) := (le_max_right _ _).trans hWge
  have hW1 : 1 ≤ primorial (w X) := by omega
  have hr : r ≤ primorial (w X) :=
    (mem_Icc.mp (mem_product.mp (mem_filter.mp hadm).1).1).2
  have hW1R : (1 : ℝ) ≤ primorial (w X) := by exact_mod_cast hW1
  have hAC := Apar_pow_ge (w := w X) hκ hC hW1R
  have hW2d : (2 : ℝ) ^ d ≤ (primorial (w X) : ℝ) ^ d :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hW2) d
  have hAC0 := Apar_pow_nonneg κ Cc (w X)
  have hslot : ∀ i : Fin (d + 1 - k), k + (i : ℕ) ≤ d := fun i => by
    have := i.isLt; omega
  refine { deg := ?_, coeff := ?_, nonconst := ?_, range := ?_ }
  · intro i
    cases i using Fin.cases with
    | zero => simp [sysP]
    | succ i' =>
      simp only [sysP, Fin.cons_succ]
      exact (totalDegree_PMv_le _ _ _).trans (hslot i')
  · intro i s _hs
    cases i using Fin.cases with
    | zero =>
      simp only [sysP, Fin.cons_zero, MvPolynomial.coeff_zero, Int.cast_zero, abs_zero]
      exact hAC0
    | succ i' =>
      simp only [sysP, Fin.cons_succ]
      exact (abs_coeff_PMv_le hr hW1 hd (hslot i') hWd s).trans hAC
  · intro i i' hii'
    cases i using Fin.cases with
    | zero =>
      cases i' using Fin.cases with
      | zero => exact absurd rfl hii'
      | succ a =>
        refine ⟨Finsupp.single 0 (k + (a : ℕ)), Finsupp.single_ne_zero.mpr (by omega), ?_⟩
        simp only [sysP, Fin.cons_zero, Fin.cons_succ, zero_sub, MvPolynomial.coeff_neg,
          neg_ne_zero]
        exact (coeff_PMv_top_pos (by omega) (by omega)).ne'
    | succ a =>
      cases i' using Fin.cases with
      | zero =>
        refine ⟨Finsupp.single 0 (k + (a : ℕ)), Finsupp.single_ne_zero.mpr (by omega), ?_⟩
        simp only [sysP, Fin.cons_zero, Fin.cons_succ, sub_zero]
        exact (coeff_PMv_top_pos (by omega) (by omega)).ne'
      | succ a' =>
        have haa : (a : ℕ) ≠ a' := fun h => hii' (congrArg Fin.succ (Fin.ext h))
        simp only [sysP, Fin.cons_succ]
        rcases Nat.lt_or_gt_of_ne haa with h | h
        · refine ⟨Finsupp.single 0 (k + (a' : ℕ)), Finsupp.single_ne_zero.mpr (by omega), ?_⟩
          rw [MvPolynomial.coeff_sub, coeff_PMv_above (by omega), zero_sub, neg_ne_zero]
          exact (coeff_PMv_top_pos (by omega) (by omega)).ne'
        · refine ⟨Finsupp.single 0 (k + (a : ℕ)), Finsupp.single_ne_zero.mpr (by omega), ?_⟩
          rw [MvPolynomial.coeff_sub, coeff_PMv_above (j := k + (a' : ℕ)) (by omega), sub_zero]
          exact (coeff_PMv_top_pos (by omega) (by omega)).ne'
  · intro i mv hmv
    have hm := (Fintype.mem_piFinset.mp hmv) 0
    rw [mem_Icc] at hm
    have h1 : 1 ≤ mv 0 := by simpa using hm.1
    have h2 : mv 0 ≤ ((2 * Hp (w X) H : ℕ) : ℤ) := by simpa using hm.2
    have hNtzR : 8 * (Ns d (w X) H : ℝ) ≤ Ntz := by exact_mod_cast hNtz
    have hNs0 : (0 : ℝ) ≤ Ns d (w X) H := Nat.cast_nonneg _
    cases i using Fin.cases with
    | zero =>
      simp only [sysP, Fin.cons_zero, map_zero, Int.cast_zero, abs_zero]
      exact mul_nonneg hAC0 (Nat.cast_nonneg _)
    | succ a =>
      simp only [sysP, Fin.cons_succ]
      obtain ⟨hlo, hhi⟩ := eval_PMv_bounds (M := 2 * Hp (w X) H) hr hW1
        (by omega : 1 ≤ k + (a : ℕ)) (hslot a) mv h1 h2
      rw [abs_of_nonneg hlo]
      calc ((MvPolynomial.eval mv (PMv (primorial (w X)) r (k + (a : ℕ))) : ℤ) : ℝ)
          ≤ (primorial (w X) : ℝ) ^ (d - 1) * (2 * ((2 * Hp (w X) H : ℕ) : ℝ)) ^ d := hhi
        _ = 2 ^ d * (Ns d (w X) H : ℝ) := by
            rw [Ns_cast]; push_cast
            have h4 : (2 : ℝ) ^ (d * 2) = 4 ^ d := by rw [pow_mul']; norm_num
            linear_combination (-((primorial (w X) : ℝ) ^ (d - 1) * (Hp (w X) H : ℝ) ^ d)) * h4
        _ ≤ (primorial (w X) : ℝ) ^ d * Ntz :=
            mul_le_mul hW2d (by linarith) hNs0 (by positivity)
        _ ≤ Apar κ (w X) ^ Cc * Ntz := mul_le_mul_of_nonneg_right hAC (Nat.cast_nonneg _)

/-! ## `Strip2TZ` -/

/-- `L_0 ≤ N_*` (`1 ≤ k ≤ d`, `κ' > 0`). -/
theorem L0_le_Ns {K : KappaData} {κ' : ℝ} (hκ' : 0 < κ') {d k w H : ℕ} (hk : 1 ≤ k)
    (hkd : k ≤ d) : L0 K κ' k w H ≤ Ns d w H := by
  have hW1 : (1 : ℝ) ≤ primorial w := by exact_mod_cast HL2a.primorial_pos w
  have hx : 0 ≤ (2 * (K.Dstar : ℝ) + k) / κ' := div_nonneg (by positivity) hκ'.le
  have hpow : (primorial w : ℝ) ^ (-((2 * (K.Dstar : ℝ) + k) / κ')) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hW1 (by linarith)
  have hreal : (L0 K κ' k w H : ℝ) ≤ (Ns d w H : ℝ) := by
    rw [Ns_cast]
    unfold L0
    refine (Nat.floor_le (by positivity)).trans ?_
    calc (primorial w : ℝ) ^ (-((2 * (K.Dstar : ℝ) + k) / κ')) * (2 * (Hp w H : ℝ)) ^ k
        ≤ 1 * (2 * (Hp w H : ℝ)) ^ k := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ (primorial w : ℝ) ^ (d - 1) * (2 * (Hp w H : ℝ)) ^ d := by
          rw [one_mul]
          rcases Nat.eq_zero_or_pos (Hp w H) with h0 | hpos
          · rw [h0, Nat.cast_zero, mul_zero, zero_pow (by omega), zero_pow (by omega), mul_zero]
          · have h1 : (1 : ℝ) ≤ 2 * (Hp w H : ℝ) := by
              have : (1 : ℝ) ≤ Hp w H := by exact_mod_cast hpos
              linarith
            calc (2 * (Hp w H : ℝ)) ^ k ≤ (2 * (Hp w H : ℝ)) ^ d := pow_le_pow_right₀ h1 hkd
              _ = 1 * (2 * (Hp w H : ℝ)) ^ d := (one_mul _).symm
              _ ≤ (primorial w : ℝ) ^ (d - 1) * (2 * (Hp w H : ℝ)) ^ d :=
                  mul_le_mul_of_nonneg_right (one_le_pow₀ hW1) (by positivity)
  exact_mod_cast hreal

/-- **R8.8b-sys (`Strip2TZ`)** for `Cc/κ ≥ B_Pel + 1`, `w → ∞`. PROVED (compiled). -/
theorem strip2TZ_of {K : KappaData} {κ' : ℝ} (hκ' : 0 < κ') {d k : ℕ} (hk : 1 ≤ k)
    (hkd : k ≤ d) {η κ Cc : ℝ} (hκ : 0 < κ) (hC : K.Bpel + 1 ≤ Cc / κ) {w : ℝ → ℕ}
    (hw : Tendsto w atTop atTop) : Strip2TZ K κ' d k η κ Cc w := by
  intro Q
  filter_upwards [hw.eventually_ge_atTop (max Q 1)] with X hwX
  intro H _b _r _hv q' hq' b' hb' e he Ntz hNtz
  have hWge : max Q 1 ≤ primorial (w X) := hwX.trans le_primorial_self
  have hWQ : Q ≤ primorial (w X) := (le_max_left _ _).trans hWge
  have hW1 : 1 ≤ primorial (w X) := (le_max_right _ _).trans hWge
  obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq'
  obtain ⟨_hb1, hbB⟩ := mem_Icc.mp hb'
  have hW1R : (1 : ℝ) ≤ primorial (w X) := by exact_mod_cast hW1
  have hbR : ((b' + 1 : ℕ) : ℝ) ≤ Cc / κ := by
    have h1 : (b' : ℝ) ≤ K.Bpel := (Nat.cast_le.mpr hbB).trans (Nat.floor_le K.Bpel_nonneg)
    push_cast; linarith
  have hAC := Apar_pow_ge (w := w X) (n := b' + 1) hκ hbR hW1R
  have hqN : q' * primorial (w X) ^ b' ≤ primorial (w X) ^ (b' + 1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ (hqQ.trans hWQ)
  have hqR : ((q' * primorial (w X) ^ b' : ℕ) : ℝ) ≤ Apar κ (w X) ^ Cc := by
    refine le_trans ?_ hAC
    exact_mod_cast hqN
  have hq0 : 0 < q' * primorial (w X) ^ b' := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hL0 := L0_le_Ns (K := K) hκ' (d := d) (w := w X) (H := H) hk hkd
  have hAC0 := Apar_pow_nonneg κ Cc (w X)
  refine { deg := ?_, coeff := ?_, nonconst := ?_, range := ?_ }
  · intro i
    unfold P2
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_C]; omega
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]; omega
  · intro i s hs
    have hcs : (P2 (q' * primorial (w X) ^ b') e i).coeff s =
        if Finsupp.single i 1 = s then ((q' * primorial (w X) ^ b' : ℕ) : ℤ) else 0 := by
      unfold P2
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_of_ne_zero hs, zero_add,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs <;> simp
    rw [hcs]
    split_ifs
    · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact hqR
    · rw [Int.cast_zero, abs_zero]; exact hAC0
  · intro i i' hii'
    have hs1 : Finsupp.single i 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    refine ⟨Finsupp.single i 1, hs1, ?_⟩
    unfold P2
    simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_add,
      MvPolynomial.coeff_C_of_ne_zero hs1, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_same,
      MvPolynomial.coeff_X, Finsupp.single_left_inj one_ne_zero, Ne.symm hii', if_false,
      if_true, zero_add, mul_one, mul_zero, sub_zero]
    exact_mod_cast hq0.ne'
  · intro i tt htt
    have hm := (Fintype.mem_piFinset.mp htt) i
    rw [mem_Icc] at hm
    have h1 : 1 ≤ tt i := by simpa using hm.1
    have h2 : tt i ≤ (L0 K κ' k (w X) H : ℤ) := by simpa using hm.2
    rw [eval_P2]
    have hqL : ((q' * primorial (w X) ^ b' : ℕ) : ℤ) * tt i ≤
        ((q' * primorial (w X) ^ b' * L0 K κ' k (w X) H : ℕ) : ℤ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hqt0 : 0 ≤ ((q' * primorial (w X) ^ b' : ℕ) : ℤ) * tt i :=
      mul_nonneg (by positivity) (by omega)
    have habs : |e + ((q' * primorial (w X) ^ b' : ℕ) : ℤ) * tt i| ≤
        2 * ((q' * primorial (w X) ^ b' * L0 K κ' k (w X) H : ℕ) : ℤ) := by
      have := abs_add_le e (((q' * primorial (w X) ^ b' : ℕ) : ℤ) * tt i)
      rw [abs_of_nonneg hqt0] at this
      linarith
    have hR : |((e + ((q' * primorial (w X) ^ b' : ℕ) : ℤ) * tt i : ℤ) : ℝ)| ≤
        2 * ((q' * primorial (w X) ^ b' * L0 K κ' k (w X) H : ℕ) : ℝ) := by
      rw [← Int.cast_abs]; exact_mod_cast habs
    refine hR.trans ?_
    have hL0R : (L0 K κ' k (w X) H : ℝ) ≤ Ns d (w X) H := by exact_mod_cast hL0
    have hNtzR : 8 * (Ns d (w X) H : ℝ) ≤ Ntz := by exact_mod_cast hNtz
    have hL00 : (0 : ℝ) ≤ L0 K κ' k (w X) H := Nat.cast_nonneg _
    have hsplit : ((q' * primorial (w X) ^ b' * L0 K κ' k (w X) H : ℕ) : ℝ) =
        ((q' * primorial (w X) ^ b' : ℕ) : ℝ) * (L0 K κ' k (w X) H : ℝ) := by push_cast; ring
    rw [hsplit]
    have hprod : ((q' * primorial (w X) ^ b' : ℕ) : ℝ) * (L0 K κ' k (w X) H : ℝ) ≤
        Apar κ (w X) ^ Cc * Ns d (w X) H := mul_le_mul hqR hL0R hL00 hAC0
    have hprod0 : (0 : ℝ) ≤ ((q' * primorial (w X) ^ b' : ℕ) : ℝ) * (L0 K κ' k (w X) H : ℝ) :=
      by positivity
    have hAN := mul_le_mul_of_nonneg_left hNtzR hAC0
    nlinarith

end H4P.HL.E.R8b
