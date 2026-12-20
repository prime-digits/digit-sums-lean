import Mathlib
import DigitSums.H1.P1B1.TermFullTypeIEndBlock
import DigitSums.H1.P1B1.HighFullTypeIBox

/-!
# prop:term-full Step 2, Type I, end-block cylinders: any monotone weight, and the second Vaughan
# Type I piece `(μ_{≤U} ⋆ Λ_{≤V}) ⋆ 1` (Duet E, thread b1blk, 20 Dec 2026)

Paper 1 (v4.2, prop:term-full Step 2): after Vaughan's identity `Λ_I` has two Type I pieces,
`∑_u μ_{≤U}(u) ∑_v log v · f(uv)` (done: `typeI_step2_endblock`, weight `log(x/u) = log v`) and
`∑_u (μ_{≤U} ⋆ Λ_{≤V})(u) ∑_v f(uv)` (weight `1`, coefficient `|β_u| ≤ log u`). Here:

* `typeI_step2_endblock_w`: `typeI_step2_cyl` (b1cyl) for an end-block cylinder with the canonical
  block list and windows of `typeI_step2_endblock`, for any nondecreasing weight `0 ≤ w_u ≤ W_t`;
* `typeI_step2_endblock_one`: weight `1`, coefficients `‖α_u‖ ≤ Λ0` on `[1, A]` (rescaled to `T 1 = 1`):
  bound `2 Λ0 (3 #Z (1 + log AQ)^5 e^{-(η log b/4) s} + 4 (1 + log A)((1 + log Q)²(b^{j0} + A) + AQ))`;
* `norm_muLe_mul_lamLe_le`: `|(μ_{≤U} ⋆ Λ_{≤V})(u)| ≤ log u` (from `∑_{e|u} Λ(e) = log u`);
* `typeI_step2_endblock_vaughan2`: the second piece with `β = μ_{≤U} ⋆ Λ_{≤V}`, `Λ0 = log A`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullTypeICyl

open Finset
open scoped BigOperators
open DigitSums.H1.EndBlock DigitSums.H1.P1B1.DivisorMoments DigitSums.H1.P1B1.SegBlocks
open DigitSums.H1.P1B1.WindowClip DigitSums.H1.P1B1.TermFullTypeINum

/-- **Type I Step 2, end-block cylinder, any monotone weight.** -/
theorem typeI_step2_endblock_w (C : TwCyl) {b m c K1 Truns r' : ℕ} (hb : 2 ≤ b)
    (hC : DigitSums.H1.StructDecomp.IsEndBlockCyl b m c K1 Truns r' C)
    {l : ℕ} (hl : 1 ≤ l) {j0 : ℕ}
    (A Q C0 B : ℕ) (α : ℕ → ℂ) (hα : ∀ u, ‖α u‖ ≤ (T C0 u : ℝ)) (a_q : ℕ → ℕ)
    (hBb : b ∣ B) (hBr : C.r0 ∣ B)
    (Lf Rf : ℕ → ℕ) (w : ℕ → ℕ → ℝ) {Wt : ℝ} (hWt : 0 ≤ Wt)
    (hmono : ∀ u, 1 ≤ u → ∀ x y, Lf u ≤ x → x ≤ y → y < Rf u → w u x ≤ w u y)
    (hw0 : ∀ u, 1 ≤ u → Lf u < Rf u → 0 ≤ w u (Lf u))
    (hwW : ∀ u, 1 ≤ u → ∀ x, Lf u ≤ x → x < Rf u → w u x ≤ Wt)
    {s η : ℝ} (hs : 0 < s) (hη : 0 < η) (K : ℕ)
    (hlow : ∀ u : ℕ, 2 ≤ u → (u : ℝ) < Real.exp (η * s * Real.log b) →
      Real.logb b ((u : ℝ) * (C.r0 : ℝ)) + 2 ≤ (l : ℝ))
    (htop : ((A * Q : ℕ) : ℝ) < Real.exp (η * s * Real.log b) * 2 ^ K)
    {CT : ℝ} (hCT : ∀ n : ℕ, 1 ≤ n → (T (C0 + 4) n : ℝ) ≤ CT * Real.sqrt n)
    (hfitM : c + winLen b s η K ≤ j0) (hj0 : j0 ≤ m - c)
    (hl2 : (l : ℝ) ≤ 2 * η * s)
    (hfree : s ^ 2 / 2 ≤ (j0 : ℝ) - (2 * c + K1 : ℕ) - l * (K1 + 2 * Truns + 2 : ℕ))
    (hη2 : η ^ 2 ≤ cb b / (16 * Real.log b))
    (hlarge : ((C0 + 4 : ℕ) : ℝ) * Real.log (1 + η * s * Real.log b) ≤ cb b * s / (10 * η))
    (hbig : 64 * CT * ((b : ℝ) * (3 + (winLen b s η K : ℝ) * Real.log b)) ^ (1 + (2 * K1 + 2 * Truns))
      ≤ Real.exp (η * s * Real.log b / 4)) :
    ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
        ‖α u‖ * ‖∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ x % q = a_q q % q),
            (if x ∈ Ico (Lf u) (Rf u) then (w u x : ℂ) else 0) * C.g b x - ((q.totient : ℂ))⁻¹ *
            ∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q),
              (if x ∈ Ico (Lf u) (Rf u) then (w u x : ℂ) else 0) * C.g b x‖ ≤
      2 * Wt * (3 * (cardZ b m C.Z C.dv : ℝ) * (1 + Real.log (A * Q : ℕ)) ^ (C0 + 4) *
          Real.exp (-(η * Real.log b / 4 * s)) +
        4 * (1 + Real.log A) ^ C0 * ((1 + Real.log Q) ^ 2 * ((b ^ j0 : ℕ) + A) + A * Q)) := by
  have hcol : range c ∪ Ico (m - c) m ⊆ C.Z := hC.collar_sub
  set bs := C.blList b 0 m with hbsdef
  have hbs : C.TCompat b 0 bs := C.blist_tcompat hC.disj 0 m
  have hlen : totLen bs = m := C.totLen_blist b m 0
  have hnp : npres bs ≤ 2 * c + K1 := by
    rw [hbsdef, C.npres_blist_eq b hC.Zsub]; exact endblock_card_Z hC
  have hns : nsegs bs ≤ K1 + 2 * Truns + 2 := by
    have := C.nsegs_blist_endblock b hcol
    rw [← hbsdef] at this
    have h1 := hC.interior
    have h2 := hC.runs
    unfold DigitSums.H1.StructDecomp.collar at h1
    omega
  set M := winLen b s η K with hM
  set P0 := 2 * K1 + 2 * Truns with hP0
  have hwin : startsIn c (c + M) 0 bs ≤ P0 := by
    have := C.startsIn_blist_endblock b hcol (le_refl c) (show c + M ≤ m - c by omega)
    rw [← hbsdef] at this
    have h1 := hC.interior
    have h2 := hC.runs
    unfold DigitSums.H1.StructDecomp.collar at h1
    omega
  have hfree' : s ^ 2 / 2 ≤ (j0 : ℝ) - npres bs - l * nsegs bs := by
    have e1 : (npres bs : ℝ) ≤ (2 * c + K1 : ℕ) := by exact_mod_cast hnp
    have e2 : (l : ℝ) * nsegs bs ≤ l * (K1 + 2 * Truns + 2 : ℕ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hns) (Nat.cast_nonneg _)
    linarith
  -- windows (as in `typeI_step2_window`)
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hlogb : 0 ≤ Real.log b := Real.log_nonneg (by linarith)
  set mk : ℕ → ℕ := fun k => winLen b s η k with hmk
  have hmkM : ∀ k < K, mk k ≤ M := fun k hk => winLen_mono b hb s η hk.le
  set X := (b : ℝ) * (3 + (M : ℝ) * Real.log b) with hX
  have hX1 : 1 ≤ X := by
    have : 0 ≤ (M : ℝ) * Real.log b := mul_nonneg (Nat.cast_nonneg _) hlogb
    rw [hX]; nlinarith
  have hWin : ∀ k < K, 8 * ((b : ℝ) * (3 + (mk k : ℝ) * Real.log b)) ^
      (1 + startsIn c (c + 1 * mk k) 0 bs / 1) ≤ 8 * X ^ (1 + P0) := by
    intro k hk
    have hs1 : startsIn c (c + 1 * mk k) 0 bs ≤ P0 :=
      (startsIn_mono_right c (by have := hmkM k hk; omega) bs 0).trans hwin
    have hbase1 : 1 ≤ (b : ℝ) * (3 + (mk k : ℝ) * Real.log b) := by
      have : 0 ≤ (mk k : ℝ) * Real.log b := mul_nonneg (Nat.cast_nonneg _) hlogb
      nlinarith
    have hbaseX : (b : ℝ) * (3 + (mk k : ℝ) * Real.log b) ≤ X := by
      rw [hX]
      have : (mk k : ℝ) ≤ M := by exact_mod_cast hmkM k hk
      have : (mk k : ℝ) * Real.log b ≤ M * Real.log b := mul_le_mul_of_nonneg_right this hlogb
      nlinarith
    rw [Nat.div_one]
    have e1 := pow_le_pow_right₀ hbase1 (show 1 + startsIn c (c + 1 * mk k) 0 bs ≤ 1 + P0 by omega)
    have e2 := pow_le_pow_left₀ (by linarith) hbaseX (1 + P0)
    linarith
  have h := typeI_step2_cyl C hb hC.Zsub hC.disj hl bs hbs hlen (show j0 ≤ m by omega) A Q C0 B α hα
    a_q hBb hBr Lf Rf w hWt hmono hw0 hwW hs hη K hlow htop (fun _ => c) mk (fun _ => 1)
    (fun _ _ => le_refl _)
    (fun k hk => by simp only [one_mul]; have := hmkM k hk; omega)
    (fun k _ => dyU_window hb s η k) hCT (Wmax := 8 * X ^ (1 + P0)) (by positivity)
    hWin hl2 hfree' hη2 hlarge (by rw [hX]; nlinarith [hbig])
  refine h.trans ?_
  have hR := remSum_le (b ^ j0) A Q C0 B
  have h2 : 0 ≤ 2 * Wt := by positivity
  have := mul_le_mul_of_nonneg_left hR h2
  push_cast at this ⊢
  linarith

/-- **Weight `1`, bounded coefficients.** `‖α_u‖ ≤ Λ0` on `[1, A]`. -/
theorem typeI_step2_endblock_one (C : TwCyl) {b m c K1 Truns r' : ℕ} (hb : 2 ≤ b)
    (hC : DigitSums.H1.StructDecomp.IsEndBlockCyl b m c K1 Truns r' C)
    {l : ℕ} (hl : 1 ≤ l) {j0 : ℕ}
    (A Q B : ℕ) (α : ℕ → ℂ) {Λ0 : ℝ} (hΛ0 : 0 < Λ0) (hα : ∀ u ∈ Icc 1 A, ‖α u‖ ≤ Λ0)
    (a_q : ℕ → ℕ) (hBb : b ∣ B) (hBr : C.r0 ∣ B) (Lf Rf : ℕ → ℕ)
    {s η : ℝ} (hs : 0 < s) (hη : 0 < η) (K : ℕ)
    (hlow : ∀ u : ℕ, 2 ≤ u → (u : ℝ) < Real.exp (η * s * Real.log b) →
      Real.logb b ((u : ℝ) * (C.r0 : ℝ)) + 2 ≤ (l : ℝ))
    (htop : ((A * Q : ℕ) : ℝ) < Real.exp (η * s * Real.log b) * 2 ^ K)
    {CT : ℝ} (hCT : ∀ n : ℕ, 1 ≤ n → (T (1 + 4) n : ℝ) ≤ CT * Real.sqrt n)
    (hfitM : c + winLen b s η K ≤ j0) (hj0 : j0 ≤ m - c)
    (hl2 : (l : ℝ) ≤ 2 * η * s)
    (hfree : s ^ 2 / 2 ≤ (j0 : ℝ) - (2 * c + K1 : ℕ) - l * (K1 + 2 * Truns + 2 : ℕ))
    (hη2 : η ^ 2 ≤ cb b / (16 * Real.log b))
    (hlarge : ((1 + 4 : ℕ) : ℝ) * Real.log (1 + η * s * Real.log b) ≤ cb b * s / (10 * η))
    (hbig : 64 * CT * ((b : ℝ) * (3 + (winLen b s η K : ℝ) * Real.log b)) ^ (1 + (2 * K1 + 2 * Truns))
      ≤ Real.exp (η * s * Real.log b / 4)) :
    ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
        ‖α u‖ * ‖∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ x % q = a_q q % q),
            (if x ∈ Ico (Lf u) (Rf u) then (1 : ℂ) else 0) * C.g b x - ((q.totient : ℂ))⁻¹ *
            ∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q),
              (if x ∈ Ico (Lf u) (Rf u) then (1 : ℂ) else 0) * C.g b x‖ ≤
      2 * Λ0 * (3 * (cardZ b m C.Z C.dv : ℝ) * (1 + Real.log (A * Q : ℕ)) ^ (1 + 4) *
          Real.exp (-(η * Real.log b / 4 * s)) +
        4 * (1 + Real.log A) ^ 1 * ((1 + Real.log Q) ^ 2 * ((b ^ j0 : ℕ) + A) + A * Q)) := by
  set α' : ℕ → ℂ := fun u => if u ∈ Icc 1 A then α u / (Λ0 : ℂ) else 0 with hα'
  have hα'le : ∀ u, ‖α' u‖ ≤ (T 1 u : ℝ) := by
    intro u
    by_cases hu : u ∈ Icc 1 A
    · have hu0 : u ≠ 0 := by have := (mem_Icc.1 hu).1; omega
      simp only [hα', if_pos hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΛ0,
        T_one_apply hu0, Nat.cast_one]
      rw [div_le_one hΛ0]; exact hα u hu
    · simp only [hα', if_neg hu, norm_zero]; exact Nat.cast_nonneg _
  have hscale : ∀ u ∈ Icc 1 A, ‖α u‖ = Λ0 * ‖α' u‖ := by
    intro u hu
    simp only [hα', if_pos hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΛ0]
    field_simp
  have h := typeI_step2_endblock_w C hb hC hl A Q 1 B α' hα'le a_q hBb hBr Lf Rf (fun _ _ => 1)
    zero_le_one (fun _ _ _ _ _ _ _ => le_refl _) (fun _ _ _ => zero_le_one)
    (fun _ _ _ _ _ => le_refl _) hs hη K hlow htop hCT hfitM hj0 hl2 hfree hη2 hlarge hbig
  simp only [Complex.ofReal_one, mul_one] at h
  have hEq : ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
        ‖α u‖ * ‖∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ x % q = a_q q % q),
            (if x ∈ Ico (Lf u) (Rf u) then (1 : ℂ) else 0) * C.g b x - ((q.totient : ℂ))⁻¹ *
            ∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q),
              (if x ∈ Ico (Lf u) (Rf u) then (1 : ℂ) else 0) * C.g b x‖ =
      Λ0 * ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
        ‖α' u‖ * ‖∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ x % q = a_q q % q),
            (if x ∈ Ico (Lf u) (Rf u) then (1 : ℂ) else 0) * C.g b x - ((q.totient : ℂ))⁻¹ *
            ∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q),
              (if x ∈ Ico (Lf u) (Rf u) then (1 : ℂ) else 0) * C.g b x‖ := by
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    rw [hscale u (mem_filter.1 hu).1, mul_assoc]
  rw [hEq]
  have := mul_le_mul_of_nonneg_left h hΛ0.le
  linarith

/-- `|(μ_{≤U} ⋆ Λ_{≤V})(u)| ≤ log u`. -/
theorem norm_muLe_mul_lamLe_le (U V u : ℕ) :
    |(DigitSums.H1.Q11751.HighFullRepaired.muLe U * DigitSums.H1.Q11751.HighFullRepaired.lamLe V) u|
      ≤ Real.log u := by
  rw [ArithmeticFunction.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ x ∈ u.divisorsAntidiagonal,
      |DigitSums.H1.Q11751.HighFullRepaired.muLe U x.1 * DigitSums.H1.Q11751.HighFullRepaired.lamLe V x.2|
        ≤ ArithmeticFunction.vonMangoldt x.2 := by
    intro x _
    rw [abs_mul]
    have h1 : |DigitSums.H1.Q11751.HighFullRepaired.muLe U x.1| ≤ 1 := by
      simp only [DigitSums.H1.Q11751.HighFullRepaired.muLe, ArithmeticFunction.coe_mk]
      split_ifs
      · have := ArithmeticFunction.abs_moebius_le_one (n := x.1)
        exact_mod_cast this
      · simp
    have h2 : |DigitSums.H1.Q11751.HighFullRepaired.lamLe V x.2| ≤ ArithmeticFunction.vonMangoldt x.2 := by
      simp only [DigitSums.H1.Q11751.HighFullRepaired.lamLe, ArithmeticFunction.coe_mk]
      split_ifs
      · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      · simp [ArithmeticFunction.vonMangoldt_nonneg]
    calc _ ≤ 1 * ArithmeticFunction.vonMangoldt x.2 :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine (sum_le_sum hpt).trans (le_of_eq ?_)
  rw [Nat.sum_divisorsAntidiagonal' (f := fun _ e => ArithmeticFunction.vonMangoldt e),
    ArithmeticFunction.vonMangoldt_sum]

/-- **The second Vaughan Type I piece** `∑_u (μ_{≤U} ⋆ Λ_{≤V})(u) ∑_v f(uv)` on an end-block cylinder
(any per-`u` interval `[L_u, R_u)`), with `Λ0 = log A`. -/
theorem typeI_step2_endblock_vaughan2 (C : TwCyl) {b m c K1 Truns r' : ℕ} (hb : 2 ≤ b)
    (hC : DigitSums.H1.StructDecomp.IsEndBlockCyl b m c K1 Truns r' C)
    {l : ℕ} (hl : 1 ≤ l) {j0 : ℕ} (U V : ℕ)
    (A Q B : ℕ) (hA : 2 ≤ A) (a_q : ℕ → ℕ) (hBb : b ∣ B) (hBr : C.r0 ∣ B) (Lf Rf : ℕ → ℕ)
    {s η : ℝ} (hs : 0 < s) (hη : 0 < η) (K : ℕ)
    (hlow : ∀ u : ℕ, 2 ≤ u → (u : ℝ) < Real.exp (η * s * Real.log b) →
      Real.logb b ((u : ℝ) * (C.r0 : ℝ)) + 2 ≤ (l : ℝ))
    (htop : ((A * Q : ℕ) : ℝ) < Real.exp (η * s * Real.log b) * 2 ^ K)
    {CT : ℝ} (hCT : ∀ n : ℕ, 1 ≤ n → (T (1 + 4) n : ℝ) ≤ CT * Real.sqrt n)
    (hfitM : c + winLen b s η K ≤ j0) (hj0 : j0 ≤ m - c)
    (hl2 : (l : ℝ) ≤ 2 * η * s)
    (hfree : s ^ 2 / 2 ≤ (j0 : ℝ) - (2 * c + K1 : ℕ) - l * (K1 + 2 * Truns + 2 : ℕ))
    (hη2 : η ^ 2 ≤ cb b / (16 * Real.log b))
    (hlarge : ((1 + 4 : ℕ) : ℝ) * Real.log (1 + η * s * Real.log b) ≤ cb b * s / (10 * η))
    (hbig : 64 * CT * ((b : ℝ) * (3 + (winLen b s η K : ℝ) * Real.log b)) ^ (1 + (2 * K1 + 2 * Truns))
      ≤ Real.exp (η * s * Real.log b / 4)) :
    ∑ q ∈ (Icc 1 Q).filter (fun q => Nat.Coprime q B),
      ∑ u ∈ (Icc 1 A).filter (fun u => Nat.Coprime u q ∧ Nat.Coprime u B),
        ‖(((DigitSums.H1.Q11751.HighFullRepaired.muLe U *
            DigitSums.H1.Q11751.HighFullRepaired.lamLe V) u : ℝ) : ℂ)‖ *
          ‖∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ x % q = a_q q % q),
            (if x ∈ Ico (Lf u) (Rf u) then (1 : ℂ) else 0) * C.g b x - ((q.totient : ℂ))⁻¹ *
            ∑ x ∈ (range (b ^ m)).filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q),
              (if x ∈ Ico (Lf u) (Rf u) then (1 : ℂ) else 0) * C.g b x‖ ≤
      2 * Real.log A * (3 * (cardZ b m C.Z C.dv : ℝ) * (1 + Real.log (A * Q : ℕ)) ^ (1 + 4) *
          Real.exp (-(η * Real.log b / 4 * s)) +
        4 * (1 + Real.log A) ^ 1 * ((1 + Real.log Q) ^ 2 * ((b ^ j0 : ℕ) + A) + A * Q)) := by
  have hlogA : 0 < Real.log A := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  refine typeI_step2_endblock_one C hb hC hl A Q B _ hlogA ?_ a_q hBb hBr Lf Rf hs hη K hlow htop hCT
    hfitM hj0 hl2 hfree hη2 hlarge hbig
  intro u hu
  obtain ⟨hu1, huA⟩ := mem_Icc.1 hu
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (norm_muLe_mul_lamLe_le U V u).trans ?_
  exact Real.log_le_log (by exact_mod_cast hu1) (by exact_mod_cast huA)

end DigitSums.H1.P1B1.TermFullTypeICyl

#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.typeI_step2_endblock_w
#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.typeI_step2_endblock_one
#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.norm_muLe_mul_lamLe_le
#print axioms DigitSums.H1.P1B1.TermFullTypeICyl.typeI_step2_endblock_vaughan2
