import Mathlib
import DigitSums.H1.P1B1.TermFullTypeICylMain

/-!
# prop:term-full Step 2, Type I with the `log v` weight; the endpoint remainder
(Duet E, thread b1cyl, 20 Dec 2026)

* `remSum_le`: the endpoint remainder of `typeI_step2_cyl` is at most
  `4 (1 + log A)^{C₀} ((1 + log Q)² (b^{j0} + A) + A Q)` (from `sum_T_div_le`, `sum_T_le`,
  `harmonic_sum_le`, `sum_T_div_totient_le`). In the paper `b^{j0} ≤ N^{1-3κ}`,
  `AQ ≤ N^{1/2+2δ₀}`, so this is `O(M_f N^{-κ/2})` against `M_f ≥ N^{1-2κ}`.
* `typeI_step2_log`: the Type I sum of `Λ_I f` on `x = uv ∈ [L_u, R_u)`, weight
  `w_u(x) = log(x/u) = log v` (`u ≤ L_u`, `R_u ≤ b^m`), is at most
  `2 m log b (3 #Z (1 + log AQ)^{C₀+4} exp(-(η log b/4) s) + 4 (1+log A)^{C₀}((1+log Q)²(b^{j0}+A) + AQ))`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullTypeICyl

open Finset
open scoped BigOperators
open DigitSums.H1.EndBlock DigitSums.H1.P1B1.DivisorMoments DigitSums.H1.P1B1.SegBlocks
open DigitSums.H1.P1B1.WindowClip DigitSums.H1.P1B1.TermFullTypeINum

lemma totient_inv_le_one_add_log_sq (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ ≤ (1 + Real.log Q) ^ 2 := by
  have h := sum_T_div_totient_le 1 Q
  refine le_trans (le_of_eq ?_) (by simpa using h)
  refine sum_congr rfl fun q hq => ?_
  rw [T_one_apply (by have := (mem_Icc.1 hq).1; omega)]; simp

lemma harmonic_le_sq (Q : ℕ) : ∑ q ∈ Icc 1 Q, (1 : ℝ) / q ≤ (1 + Real.log Q) ^ 2 := by
  have h := harmonic_sum_le Q
  have h0 := one_add_log_nonneg Q
  have h1 : 1 + Real.log Q ≤ (1 + Real.log Q) ^ 2 := by
    rcases Nat.eq_zero_or_pos Q with rfl | hQ
    · simp
    · have : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
      nlinarith
  linarith

/-- **The endpoint remainder.** -/
theorem remSum_le (P A Q C0 B : ℕ) :
    ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
        (T C0 u : ℝ) * remUQ P u q ≤
      4 * (1 + Real.log A) ^ C0 * ((1 + Real.log Q) ^ 2 * (P + A) + A * Q) := by
  set S1 := (1 + Real.log A) ^ C0
  have hS1 : 0 ≤ S1 := pow_nonneg (one_add_log_nonneg _) _
  have hTu : ∀ u, 0 ≤ (T C0 u : ℝ) := fun _ => Nat.cast_nonneg _
  -- drop the coprimality filters
  have hstep1 : ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
        (T C0 u : ℝ) * remUQ P u q ≤
      ∑ q ∈ Icc 1 Q, ∑ u ∈ Icc 1 A, (T C0 u : ℝ) * remUQ P u q := by
    refine (sum_le_sum fun q _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun u _ _ => mul_nonneg (hTu u) (remUQ_nonneg _ _ _)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun q _ _ => sum_nonneg fun u _ => mul_nonneg (hTu u) (remUQ_nonneg _ _ _)
  -- each `q`
  have hq : ∀ q ∈ Icc 1 Q, ∑ u ∈ Icc 1 A, (T C0 u : ℝ) * remUQ P u q ≤
      S1 * (2 * P) * (1 / (q : ℝ)) + S1 * (2 * P) * ((q.totient : ℝ))⁻¹ +
        4 * (A * S1) + 4 * (A * S1) * ((q.totient : ℝ))⁻¹ := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.1 hq).1
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hφ : 0 < ((q.totient : ℝ))⁻¹ := by
      have : 0 < q.totient := Nat.totient_pos.2 (by omega)
      positivity
    have hsplit : ∀ u ∈ Icc 1 A, (T C0 u : ℝ) * remUQ P u q =
        (T C0 u : ℝ) / u * (2 * P * (1 / (q : ℝ)) + 2 * P * ((q.totient : ℝ))⁻¹) +
          (T C0 u : ℝ) * (4 + 4 * ((q.totient : ℝ))⁻¹) := by
      intro u hu
      have huR : (u : ℝ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by have := (mem_Icc.1 hu).1; omega)
      unfold remUQ
      field_simp
      ring
    rw [sum_congr rfl hsplit, sum_add_distrib, ← sum_mul, ← sum_mul]
    have h1 := sum_T_div_le C0 A
    have h2 := TermFullTypeIStep2.sum_T_le C0 A
    have hX : 0 ≤ 2 * (P : ℝ) * (1 / (q : ℝ)) + 2 * P * ((q.totient : ℝ))⁻¹ := by positivity
    have hY : 0 ≤ (4 : ℝ) + 4 * ((q.totient : ℝ))⁻¹ := by positivity
    have e1 := mul_le_mul_of_nonneg_right h1 hX
    have e2 := mul_le_mul_of_nonneg_right h2 hY
    nlinarith
  refine hstep1.trans ((sum_le_sum hq).trans ?_)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hh := harmonic_le_sq Q
  have hφs := totient_inv_le_one_add_log_sq Q
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have e1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ S1 * (2 * P) by positivity)
  have e2 := mul_le_mul_of_nonneg_left hφs (show 0 ≤ S1 * (2 * P) by positivity)
  have e3 := mul_le_mul_of_nonneg_left hφs (show 0 ≤ 4 * (A * S1) by positivity)
  have e4 : ∑ x ∈ Icc 1 Q, 4 * ((A : ℝ) * S1) * ((x.totient : ℝ))⁻¹ =
      4 * (A * S1) * ∑ x ∈ Icc 1 Q, ((x.totient : ℝ))⁻¹ := by rw [mul_sum]
  rw [e4]
  nlinarith

/-- **Type I with the `log v` weight**, the form `∑_u μ(u) ∑_v log v f(uv) 1[uv ∈ I_u]` of
`Λ_I = μ_{≤U} * log` (here `x = uv`, weight `log(x/u)`). -/
theorem typeI_step2_log (C : TwCyl) {b m : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m)
    (hd : C.Disj) {l : ℕ} (hl : 1 ≤ l) (bs : List Blk) (hbs : C.TCompat b 0 bs)
    (hlen : totLen bs = m) {j0 : ℕ} (hj : j0 ≤ m)
    (A Q C0 B : ℕ) (α : ℕ → ℂ) (hα : ∀ u, ‖α u‖ ≤ (T C0 u : ℝ)) (a_q : ℕ → ℕ)
    (hBb : b ∣ B) (hBr : C.r0 ∣ B)
    (Lf Rf : ℕ → ℕ) (hLu : ∀ u, 1 ≤ u → u ≤ Lf u) (hRm : ∀ u, Rf u ≤ b ^ m)
    {s η : ℝ} (hs : 0 < s) (hη : 0 < η) (K : ℕ)
    (hlow : ∀ u : ℕ, 2 ≤ u → (u : ℝ) < Real.exp (η * s * Real.log b) →
      Real.logb b ((u : ℝ) * (C.r0 : ℝ)) + 2 ≤ (l : ℝ))
    (htop : ((A * Q : ℕ) : ℝ) < Real.exp (η * s * Real.log b) * 2 ^ K)
    (sk mk Jk : ℕ → ℕ) (hJ : ∀ k < K, 1 ≤ Jk k) (hfit : ∀ k < K, sk k + Jk k * mk k ≤ j0)
    (hUm : ∀ k < K, 4 * TermFullDigital.dyU (Real.exp (η * s * Real.log b)) k ^ 2 ≤ (b : ℝ) ^ mk k)
    {CT : ℝ} (hCT : ∀ n : ℕ, 1 ≤ n → (T (C0 + 4) n : ℝ) ≤ CT * Real.sqrt n)
    {Wmax : ℝ} (hW0 : 0 ≤ Wmax)
    (hWin : ∀ k < K, 8 * ((b : ℝ) * (3 + (mk k : ℝ) * Real.log b)) ^
        (1 + startsIn (sk k) (sk k + Jk k * mk k) 0 bs / Jk k) ≤ Wmax)
    (hl2 : (l : ℝ) ≤ 2 * η * s)
    (hfree : s ^ 2 / 2 ≤ (j0 : ℝ) - npres bs - l * nsegs bs)
    (hη2 : η ^ 2 ≤ cb b / (16 * Real.log b))
    (hlarge : ((C0 + 4 : ℕ) : ℝ) * Real.log (1 + η * s * Real.log b) ≤ cb b * s / (10 * η))
    (hWbig : 8 * CT * Wmax ≤ Real.exp (η * s * Real.log b / 4)) :
    ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
        ‖α u‖ * ‖∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ x % q = a_q q % q),
            (if x ∈ Ico (Lf u) (Rf u) then ((Real.log ((x : ℝ) / u) : ℝ) : ℂ) else 0) * C.g b x -
            ((q.totient : ℂ))⁻¹ *
            ∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q),
              (if x ∈ Ico (Lf u) (Rf u) then ((Real.log ((x : ℝ) / u) : ℝ) : ℂ) else 0) * C.g b x‖ ≤
      2 * (m * Real.log b) * (3 * (cardZ b m C.Z C.dv : ℝ) * (1 + Real.log (A * Q : ℕ)) ^ (C0 + 4) *
          Real.exp (-(η * Real.log b / 4 * s)) +
        4 * (1 + Real.log A) ^ C0 * ((1 + Real.log Q) ^ 2 * ((b ^ j0 : ℕ) + A) + A * Q)) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hlogb : 0 ≤ Real.log b := (Real.log_pos hb1).le
  have hWt : 0 ≤ (m : ℝ) * Real.log b := mul_nonneg (Nat.cast_nonneg _) hlogb
  have hpos : ∀ u x : ℕ, 1 ≤ u → Lf u ≤ x → 0 < (x : ℝ) / u := by
    intro u x hu hx
    have : 1 ≤ x := (hLu u hu).trans' hu |>.trans hx
    have : (0 : ℝ) < x := by exact_mod_cast this
    have : (0 : ℝ) < u := by exact_mod_cast hu
    positivity
  have hmono : ∀ u, 1 ≤ u → ∀ x y, Lf u ≤ x → x ≤ y → y < Rf u →
      Real.log ((x : ℝ) / u) ≤ Real.log ((y : ℝ) / u) := by
    intro u hu x y hx hxy _
    apply Real.log_le_log (hpos u x hu hx)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hxy) (Nat.cast_nonneg _)
  have hw0 : ∀ u, 1 ≤ u → Lf u < Rf u → 0 ≤ Real.log ((Lf u : ℝ) / u) := by
    intro u hu _
    apply Real.log_nonneg
    have huR : (0 : ℝ) < u := by exact_mod_cast hu
    rw [le_div_iff₀ huR, one_mul]; exact_mod_cast hLu u hu
  have hwW : ∀ u, 1 ≤ u → ∀ x, Lf u ≤ x → x < Rf u → Real.log ((x : ℝ) / u) ≤ m * Real.log b := by
    intro u hu x hx hxR
    have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
    have hxm : (x : ℝ) < (b : ℝ) ^ m := by exact_mod_cast lt_of_lt_of_le hxR (hRm u)
    have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
    rw [← Real.log_pow]
    apply Real.log_le_log (hpos u x hu hx)
    calc (x : ℝ) / u ≤ x := div_le_self hx0 huR
      _ ≤ (b : ℝ) ^ m := hxm.le
  have h := typeI_step2_cyl C hb hZ hd hl bs hbs hlen hj A Q C0 B α hα a_q hBb hBr Lf Rf
    (fun u x => Real.log ((x : ℝ) / u)) hWt hmono hw0 hwW hs hη K hlow htop sk mk Jk hJ hfit hUm
    hCT hW0 hWin hl2 hfree hη2 hlarge hWbig
  refine h.trans ?_
  have hR := remSum_le (b ^ j0) A Q C0 B
  have h2 : 0 ≤ 2 * ((m : ℝ) * Real.log b) := by positivity
  have := mul_le_mul_of_nonneg_left hR h2
  push_cast at this ⊢
  linarith

end DigitSums.H1.P1B1.TermFullTypeICyl

#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.remSum_le
#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.typeI_step2_log
