import Mathlib
import DigitSums.H4P.HL.D.Case2_CharExpand
import DigitSums.H4P.HL.D.Case1_CharRed
import DigitSums.H4P.HL.D.Case2_Assembly

/-!
# Case 2 of `lem:grh-L2`: the character expansion of the lift (Duet D), `LiftMeanSquare` from G11

Paper: `final-papers/v7.1/H4-final-v7.1.tex`, l.265–270 (Case 2, near frequencies).

Proved here:
* `gaussSum_one_eq_moebius`: `τ(χ̄₀) = μ(q)` (`ramanujan_one` moved to `ZMod q`). This is the
  identity behind the paper's subtraction of `μ(q) y/φ(q)` in the lift (l.263): it is the
  principal-character term of the expansion.
* `window_char` (pointwise, per window `s ⊆ [1,N]`):
  `|∑_{n∈s} (Λ(n)e(an/q) − μ(q)/φ(q))|² ≤ 4 ∑_{χ mod q} |∑_{n∈s} (Λ(n)χ*(n) − 1_{χ*=1})|²
    + (4φ(q)+2)(ω(q) log N)²`
  (character expansion `char_expansion_e`, exact mean square `∑_χ |τ(χ̄)|² = φ(q)²` with
  Cauchy–Schwarz, removal of `(n,q) > 1`, and `χ ↦ χ*`, all from `C_L1c`);
* `boundary_le`: the boundary windows (`m < ⌊X⌋+h` or `m > ⌊2X⌋`, at most `2h` non-empty ones)
  contribute `≤ 2h · (h(2 log X + 1))²` (the paper's "two boundary strips", l.261);
* `interior_le`: the full windows `(m-h, m] ⊆ (X, 2X]`, reindexed by `k = m-h ∈ [⌊X⌋, ⌊2X⌋)`;
* `liftMeanSquare_of_G11 : G11_ShortMeanSquare → LiftMeanSquare` (main theorem);
* `case2_of_G11 : G11_ShortMeanSquare → C3.Case2` (with `case2_of_lift`).

Exponent check (paper l.270, "`≪ q² X y^{-1} L⁴ ≪ X L^{2B+K+4}/V`"): with `y = h`, the main term
is `(4/h²) · 4 φ(q) · C X h L⁴ ≤ 16 C X L^{B+4}/h` (only one factor `φ(q) ≤ L^B` is lost, not
`q²`, since `∑_χ|τ(χ̄)|² = φ(q)²` is used exactly), the `(n,q) > 1` and `χ ↦ χ*` costs are
`≤ (4/h²)·4X·24 q³ L² ≤ 384 X L^{3B+2}/h`, and `1/h ≤ 64 L^K X^{-δ}` (the hypothesis
`X^δ ≤ 64 h L^K` of `LiftMeanSquare`); `L^{3B+4+K+A} ≪_{A,δ} X^δ` closes it. The boundary
windows give `(4/h²)·2h³·9L² = 72 h L² ≤ 72 X^{1/2} L² ≪ X L^{-A}`. So the stated parameters of
`LiftMeanSquare` suffice; no change to it is needed.
-/

open Finset
open H4P.SpecHL

namespace H4P.HL.D.Case2

/-- **`τ(χ̄₀) = μ(q)`.** The Gauss sum of the principal character mod `q` is Ramanujan's sum
`c_q(1) = μ(q)`. -/
theorem gaussSum_one_eq_moebius (q : ℕ) [NeZero q] :
    gaussSum (1 : DirichletCharacter ℂ q)⁻¹ (ZMod.stdAddChar (N := q)) =
      (ArithmeticFunction.moebius q : ℂ) := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [← ramanujan_one q hq, inv_one, gaussSum]
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  set g : ZMod (k + 1) → ℂ := fun c =>
    (1 : DirichletCharacter ℂ (k + 1)) c * (ZMod.stdAddChar c : ℂ) with hg
  have hsum : ∑ c : ZMod (k + 1), g c = ∑ x ∈ range (k + 1), g (x : ZMod (k + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => g (x : ZMod (k + 1)))]
    apply Fintype.sum_congr; intro c
    congr 1
    exact (ZMod.natCast_zmod_val (n := k + 1) c).symm
  rw [hsum, sum_filter]
  apply sum_congr rfl; intro x _
  simp only [hg]
  by_cases hx : Nat.Coprime x (k + 1)
  · have hu : IsUnit (x : ZMod (k + 1)) := (ZMod.isUnit_iff_coprime x (k + 1)).mpr hx
    rw [if_pos hx, MulChar.one_apply hu, one_mul]
    have := DigitSums.H4P.HL.C.stdAddChar_intCast (k + 1) (x : ℤ)
    simp only [Int.cast_natCast] at this
    exact this
  · have hu : ¬ IsUnit (x : ZMod (k + 1)) := fun h => hx ((ZMod.isUnit_iff_coprime x (k + 1)).mp h)
    rw [if_neg hx, MulChar.map_nonunit _ hu, zero_mul]


/-- The character-twisted window sum `Δ_χ(s) = ∑_{n∈s} (Λ(n) χ(n) − ε)`. -/
noncomputable def Dchi {r : ℕ} (χ : DirichletCharacter ℂ r) (ε : ℂ) (s : Finset ℕ) : ℂ :=
  ∑ n ∈ s, ((vM n : ℂ) * χ n - ε)

/-- **Character decomposition of one window (paper l.265–270, first sentence).** For
`(a, q) = 1` and a finite `s ⊆ [1, N]`,
`|∑_{n∈s} (Λ(n) e(an/q) − μ(q)/φ(q))|² ≤ 4 ∑_{χ mod q} |∑_{n∈s} (Λ(n) χ*(n) − 1_{χ*=1})|²
  + (4φ(q) + 2) (ω(q) log N)²`,
where `χ*` is the primitive character inducing `χ` (so `1_{χ* = 1} = 1_{cond χ = 1}`). -/
theorem window_char (q : ℕ) [NeZero q] (a : ℤ) (ha : Int.gcd a q = 1) (N : ℕ) (hN : 1 ≤ N)
    (s : Finset ℕ) (hs : s ⊆ Icc 1 N) :
    ‖∑ n ∈ s, coef q a n‖ ^ 2 ≤
      4 * ∑ χ : DirichletCharacter ℂ q,
          ‖Dchi χ.primitiveCharacter (if χ.conductor = 1 then 1 else 0) s‖ ^ 2 +
        (4 * q.totient + 2) * ((q.primeFactors.card : ℝ) * Real.log N) ^ 2 := by
  classical
  set E : ℝ := (q.primeFactors.card : ℝ) * Real.log N with hE
  have hE0 : 0 ≤ E := mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hN))
  set τ : DirichletCharacter ℂ q → ℂ := fun χ => gaussSum χ⁻¹ ZMod.stdAddChar with hτ
  set ε : DirichletCharacter ℂ q → ℂ := fun χ => if χ = 1 then 1 else 0 with hε
  set D : DirichletCharacter ℂ q → ℂ := fun χ => Dchi χ (ε χ) s with hD
  set s' := s.filter (fun n => Nat.Coprime n q) with hs'
  have hφ0 : (0 : ℝ) < q.totient :=
    by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hphi := DigitSums.H4P.HL.C.totient_ne_zero_complex q
  have hac : IsCoprime a (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr ha
  have hau : IsUnit (a : ZMod q) :=
    (ZMod.isUnit_intCast_iff_isCoprime a q).mpr hac.symm
  set ψ : ℕ → ℂ := fun n => (vM n : ℂ) * e ((a : ℝ) / (q : ℝ) * n) with hψ
  -- the coprime part, expanded
  have hexp : ∑ n ∈ s', ψ n - (s.card : ℂ) * (kq q : ℂ) =
      ((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q, (τ χ * χ a) * D χ := by
    have h1 : ∑ n ∈ s', ψ n = ((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        (τ χ * χ a) * ∑ n ∈ s, (vM n : ℂ) * χ n := by
      have hpt : ∀ n ∈ s', ψ n = ((q.totient : ℂ))⁻¹ *
          ∑ χ : DirichletCharacter ℂ q, (τ χ * χ a) * ((vM n : ℂ) * χ n) := by
        intro n hn
        have hnc : IsCoprime (n : ℤ) (q : ℤ) :=
          Nat.isCoprime_iff_coprime.mpr (mem_filter.mp hn).2
        have := DigitSums.H4P.HL.C.char_expansion_e q a n hac hnc
        simp only [Int.cast_natCast] at this
        simp only [hψ]
        rw [show (a : ℝ) / (q : ℝ) * n = (a : ℝ) * n / q by ring, this, mul_sum, mul_sum,
          mul_sum]
        apply sum_congr rfl; intro χ _; ring
      rw [sum_congr rfl hpt, ← mul_sum, sum_comm]
      congr 1; apply sum_congr rfl; intro χ _
      rw [mul_sum, hs']
      apply sum_filter_of_ne
      intro n _ hne
      by_contra hcop
      apply hne
      have : χ n = 0 := χ.map_nonunit (by rw [ZMod.isUnit_iff_coprime]; exact hcop)
      rw [this, mul_zero, mul_zero]
    have h2 : (s.card : ℂ) * (kq q : ℂ) = ((q.totient : ℂ))⁻¹ *
        ∑ χ : DirichletCharacter ℂ q, (τ χ * χ a) * ((s.card : ℂ) * ε χ) := by
      rw [sum_eq_single (1 : DirichletCharacter ℂ q)]
      · simp only [hτ, hε, if_pos, gaussSum_one_eq_moebius, MulChar.one_apply hau, kq]
        push_cast
        field_simp
      · intro χ _ hχ
        simp only [hε, if_neg hχ, mul_zero]
      · intro h; exact absurd (mem_univ _) h
    rw [h1, h2, ← mul_sub, ← sum_sub_distrib]
    congr 1; apply sum_congr rfl; intro χ _
    simp only [hD, Dchi, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  -- the full window sum
  have hfull : ∑ n ∈ s, coef q a n =
      (∑ n ∈ s', ψ n - (s.card : ℂ) * (kq q : ℂ)) + (∑ n ∈ s, ψ n - ∑ n ∈ s', ψ n) := by
    simp only [coef, sum_sub_distrib, sum_const, nsmul_eq_mul, hψ]
    ring
  have hψb : ∀ n ∈ s, ‖ψ n‖ ≤ 1 * ArithmeticFunction.vonMangoldt n := by
    intro n _
    simp only [hψ, norm_mul, norm_e, mul_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact le_of_eq (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg)
  have hR := DigitSums.H4P.HL.C.not_coprime_part_le q N (NeZero.ne q) hN s hs ψ 1 zero_le_one hψb
  rw [one_mul, ← hE] at hR
  -- Cauchy–Schwarz over `χ`
  set Mx := ((q.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ q, (τ χ * χ a) * D χ with hMx
  have hχa : ∀ χ : DirichletCharacter ℂ q, ‖χ a‖ = 1 := fun χ => by
    obtain ⟨u, hu⟩ := hau
    have := χ.unit_norm_eq_one u
    rw [hu] at this; exact_mod_cast this
  have hcs : ‖Mx‖ ^ 2 ≤ ∑ χ : DirichletCharacter ℂ q, ‖D χ‖ ^ 2 := by
    have h1 : ‖∑ χ : DirichletCharacter ℂ q, (τ χ * χ a) * D χ‖ ≤
        ∑ χ : DirichletCharacter ℂ q, ‖τ χ‖ * ‖D χ‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply sum_congr rfl; intro χ _
      rw [norm_mul, norm_mul, hχa, mul_one]
    have h2 : ‖∑ χ : DirichletCharacter ℂ q, (τ χ * χ a) * D χ‖ ^ 2 ≤
        (q.totient : ℝ) ^ 2 * ∑ χ : DirichletCharacter ℂ q, ‖D χ‖ ^ 2 := by
      calc _ ≤ (∑ χ : DirichletCharacter ℂ q, ‖τ χ‖ * ‖D χ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (∑ χ : DirichletCharacter ℂ q, ‖τ χ‖ ^ 2) * ∑ χ : DirichletCharacter ℂ q, ‖D χ‖ ^ 2 :=
            sum_mul_sq_le_sq_mul_sq _ _ _
        _ = _ := by rw [DigitSums.H4P.HL.C.sum_norm_sq_gaussSum q]
    rw [hMx, norm_mul, norm_inv, mul_pow]
    have hnormφ : ‖(q.totient : ℂ)‖ = q.totient := by simp
    rw [hnormφ]
    calc ((q.totient : ℝ))⁻¹ ^ 2 * ‖∑ χ : DirichletCharacter ℂ q, (τ χ * χ a) * D χ‖ ^ 2
        ≤ ((q.totient : ℝ))⁻¹ ^ 2 * ((q.totient : ℝ) ^ 2 *
            ∑ χ : DirichletCharacter ℂ q, ‖D χ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by field_simp
  -- `χ ↦ χ*`
  have hprim : ∀ χ : DirichletCharacter ℂ q,
      ‖D χ‖ ≤ ‖Dchi χ.primitiveCharacter (if χ.conductor = 1 then 1 else 0) s‖ + E := by
    intro χ
    have hεc : ε χ = if χ.conductor = 1 then 1 else 0 := by
      simp only [hε, DirichletCharacter.eq_one_iff_conductor_eq_one]
    have hvb : ∀ n ∈ s, ‖(vM n : ℂ)‖ ≤ 1 * ArithmeticFunction.vonMangoldt n := by
      intro n _
      rw [one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact le_of_eq (abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg)
    have hd := DigitSums.H4P.HL.C.primitive_diff_le_log q N hN χ s hs (fun n => (vM n : ℂ)) 1
      zero_le_one hvb
    rw [one_mul, ← hE] at hd
    have heq : D χ = Dchi χ.primitiveCharacter (if χ.conductor = 1 then 1 else 0) s -
        (∑ n ∈ s, (vM n : ℂ) * χ.primitiveCharacter n - ∑ n ∈ s, (vM n : ℂ) * χ n) := by
      simp only [hD, Dchi, hεc, sum_sub_distrib]; ring
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith)
  have hcard : (univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
    rw [card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hM2 : ‖Mx‖ ^ 2 ≤ 2 * ∑ χ : DirichletCharacter ℂ q,
      ‖Dchi χ.primitiveCharacter (if χ.conductor = 1 then 1 else 0) s‖ ^ 2 +
      2 * q.totient * E ^ 2 := by
    refine hcs.trans ?_
    have : ∀ χ : DirichletCharacter ℂ q, ‖D χ‖ ^ 2 ≤
        2 * ‖Dchi χ.primitiveCharacter (if χ.conductor = 1 then 1 else 0) s‖ ^ 2 + 2 * E ^ 2 := by
      intro χ
      have h0 := norm_nonneg (D χ)
      have : ‖D χ‖ ^ 2 ≤
          (‖Dchi χ.primitiveCharacter (if χ.conductor = 1 then 1 else 0) s‖ + E) ^ 2 :=
        pow_le_pow_left₀ h0 (hprim χ) 2
      linarith [Case1.sq_add_le_two
        (x := ‖Dchi χ.primitiveCharacter (if χ.conductor = 1 then 1 else 0) s‖) (y := E)]
    refine (sum_le_sum fun χ _ => this χ).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, sum_const, hcard, nsmul_eq_mul]
    ring
  have hPM : ‖∑ n ∈ s, coef q a n‖ ≤ ‖Mx‖ + E := by
    rw [hfull, hexp]
    exact (norm_add_le _ _).trans (by linarith)
  have hP2 : ‖∑ n ∈ s, coef q a n‖ ^ 2 ≤ (‖Mx‖ + E) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hPM 2
  nlinarith [Case1.sq_add_le_two (x := ‖Mx‖) (y := E)]


/-- `‖c(n)‖ ≤ 2 log X + 1` on `(X, 2X]`. -/
lemma norm_coef_le (X : ℝ) (hX : 2 ≤ X) (q : ℕ) (hq : 1 ≤ q) (a : ℤ) (n : ℕ) (hn : n ∈ win X) :
    ‖coef q a n‖ ≤ 2 * Real.log X + 1 := by
  have hXpos : 0 < X := by linarith
  rw [win, mem_Ioc] at hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn2 : (n : ℝ) ≤ 2 * X :=
    (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (by linarith))
  have hlog : Real.log n ≤ 2 * Real.log X := by
    calc Real.log n ≤ Real.log (2 * X) := Real.log_le_log (by linarith) hn2
      _ = Real.log 2 + Real.log X := Real.log_mul (by norm_num) hXpos.ne'
      _ ≤ 2 * Real.log X := by linarith [Real.log_le_log (by norm_num : (0:ℝ) < 2) hX]
  have hv : vM n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  have hv0 : 0 ≤ vM n := ArithmeticFunction.vonMangoldt_nonneg
  rw [coef]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv0,
    Complex.norm_real, Real.norm_eq_abs]
  linarith [abs_kq_le q hq]

/-- The lift window as a finset: `{n ∈ (X,2X] : m-h < n ≤ m}`. -/
lemma Gw_eq (X : ℝ) (q : ℕ) (a : ℤ) (h m : ℕ) :
    G10.Gw (win X) (coef q a) h m =
      ∑ n ∈ (win X).filter (fun n => n ≤ m ∧ m < n + h), coef q a n := rfl

/-- Trivial bound for one window: `|G_m| ≤ h (2 log X + 1)`. -/
lemma norm_Gw_le (X : ℝ) (hX : 2 ≤ X) (q : ℕ) (hq : 1 ≤ q) (a : ℤ) (h m : ℕ) :
    ‖G10.Gw (win X) (coef q a) h m‖ ≤ h * (2 * Real.log X + 1) := by
  rw [Gw_eq]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun n hn => norm_coef_le X hX q hq a n (mem_filter.mp hn).1).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hL : 0 ≤ 2 * Real.log X + 1 := by
    have := Real.log_nonneg (by linarith : (1:ℝ) ≤ X); linarith
  apply mul_le_mul_of_nonneg_right _ hL
  have hsub : (win X).filter (fun n => n ≤ m ∧ m < n + h) ⊆ Ioc (m - h) m := by
    intro n hn; simp only [mem_filter, win, mem_Ioc] at hn; rw [mem_Ioc]; omega
  have := card_le_card hsub
  rw [Nat.card_Ioc] at this
  exact_mod_cast this.trans (by omega)

/-- **The boundary windows** (the paper's "two boundary strips of width `y`", l.261): the `m`
with `m < ⌊X⌋ + h` or `m > ⌊2X⌋` contribute at most `2h · (h (2 log X + 1))²`. -/
lemma boundary_le (X : ℝ) (hX : 2 ≤ X) (q : ℕ) (hq : 1 ≤ q) (a : ℤ) (h : ℕ) :
    ∑ m ∈ (range (⌊2 * X⌋₊ + 1 + h)).filter
        (fun m => ¬ (⌊X⌋₊ + h ≤ m ∧ m ≤ ⌊2 * X⌋₊)),
        ‖G10.Gw (win X) (coef q a) h m‖ ^ 2 ≤
      (2 * h : ℝ) * (h * (2 * Real.log X + 1)) ^ 2 := by
  classical
  set N := ⌊2 * X⌋₊
  set U := Ioo ⌊X⌋₊ (⌊X⌋₊ + h) ∪ Ioo N (N + h) with hU
  set f : ℕ → ℝ := fun m => ‖G10.Gw (win X) (coef q a) h m‖ ^ 2 with hf
  have hzero : ∀ m ∈ (range (N + 1 + h)).filter (fun m => ¬ (⌊X⌋₊ + h ≤ m ∧ m ≤ N)),
      f m ≠ 0 → m ∈ U := by
    intro m hmF hm
    rw [mem_filter, mem_range] at hmF
    by_contra hmU
    apply hm
    simp only [hf, Gw_eq]
    rw [sum_eq_zero, norm_zero]
    · norm_num
    · intro n hn
      exfalso
      rw [mem_filter, win, mem_Ioc] at hn
      rw [hU, mem_union, mem_Ioo, mem_Ioo] at hmU
      omega
  rw [← sum_filter_of_ne hzero]
  have hcardU : (U.card : ℝ) ≤ 2 * h := by
    have h1 := card_union_le (Ioo ⌊X⌋₊ (⌊X⌋₊ + h)) (Ioo N (N + h))
    rw [Nat.card_Ioo, Nat.card_Ioo] at h1
    have : U.card ≤ 2 * h := h1.trans (by omega)
    exact_mod_cast this
  calc ∑ m ∈ ((range (N + 1 + h)).filter (fun m => ¬ (⌊X⌋₊ + h ≤ m ∧ m ≤ N))).filter
          (fun m => m ∈ U), f m
      ≤ ∑ m ∈ U, f m := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro m hm; exact (mem_filter.mp hm).2
        · intro _ _ _; exact sq_nonneg _
    _ ≤ ∑ _m ∈ U, (h * (2 * Real.log X + 1)) ^ 2 := by
        apply sum_le_sum; intro m _
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_Gw_le X hX q hq a h m) 2
    _ = U.card * (h * (2 * Real.log X + 1)) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * h : ℝ) * (h * (2 * Real.log X + 1)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcardU (sq_nonneg _)


/-- **The interior windows.** For `⌊X⌋ + h ≤ m ≤ ⌊2X⌋` the window `(m-h, m]` lies in `(X, 2X]`;
after `window_char`, reindexing `k = m - h` puts them inside the mean square over
`k ∈ [⌊X⌋, ⌊2X⌋)` of G11. -/
lemma interior_le (X : ℝ) (hX : 2 ≤ X) (q : ℕ) [NeZero q] (a : ℤ) (ha : Int.gcd a q = 1)
    (h : ℕ) (hh : 1 ≤ h) (C : ℝ)
    (hC : ∀ χ : DirichletCharacter ℂ q, ∑ k ∈ Ico ⌊X⌋₊ ⌊2 * X⌋₊,
      ‖Dchi χ.primitiveCharacter (if χ.conductor = 1 then 1 else 0) (Ioc k (k + h))‖ ^ 2 ≤ C) :
    ∑ m ∈ (range (⌊2 * X⌋₊ + 1 + h)).filter (fun m => ⌊X⌋₊ + h ≤ m ∧ m ≤ ⌊2 * X⌋₊),
        ‖G10.Gw (win X) (coef q a) h m‖ ^ 2 ≤
      4 * q.totient * C + ((⌊2 * X⌋₊ + 1 + h : ℕ) : ℝ) *
        ((4 * q.totient + 2) * ((q.primeFactors.card : ℝ) * Real.log (⌊2 * X⌋₊ : ℕ)) ^ 2) := by
  classical
  set N := ⌊2 * X⌋₊ with hNdef
  have hN : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
  set Fm := (range (N + 1 + h)).filter (fun m => ⌊X⌋₊ + h ≤ m ∧ m ≤ N) with hFm
  set Kc : ℝ := (4 * q.totient + 2) * ((q.primeFactors.card : ℝ) * Real.log (N : ℕ)) ^ 2
    with hKc
  set g : DirichletCharacter ℂ q → ℕ → ℝ := fun χ k =>
    ‖Dchi χ.primitiveCharacter (if χ.conductor = 1 then 1 else 0) (Ioc k (k + h))‖ ^ 2 with hg
  have hpt : ∀ m ∈ Fm, ‖G10.Gw (win X) (coef q a) h m‖ ^ 2 ≤
      4 * ∑ χ : DirichletCharacter ℂ q, g χ (m - h) + Kc := by
    intro m hm
    rw [hFm, mem_filter, mem_range] at hm
    have hwin : (win X).filter (fun n => n ≤ m ∧ m < n + h) = Ioc (m - h) ((m - h) + h) := by
      ext n; simp only [mem_filter, win, mem_Ioc]; omega
    rw [Gw_eq, hwin]
    refine window_char q a ha N hN _ ?_
    intro n hn; rw [mem_Ioc] at hn; rw [mem_Icc]; omega
  have hcard : (univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
    rw [card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hre : ∀ χ : DirichletCharacter ℂ q, ∑ m ∈ Fm, g χ (m - h) ≤ C := by
    intro χ
    rw [← sum_image (f := g χ) (g := fun m => m - h)]
    · refine le_trans ?_ (hC χ)
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        rw [mem_image] at hk
        obtain ⟨m, hm, rfl⟩ := hk
        rw [hFm, mem_filter, mem_range] at hm
        rw [mem_Ico]; omega
      · intro _ _ _; exact sq_nonneg _
    · intro x hx y hy hxy
      rw [hFm, coe_filter] at hx hy
      simp only [Set.mem_setOf_eq, mem_range] at hx hy
      simp only at hxy
      omega
  have hFcard : (Fm.card : ℝ) ≤ ((N + 1 + h : ℕ) : ℝ) := by
    have := card_filter_le (range (N + 1 + h)) (fun m => ⌊X⌋₊ + h ≤ m ∧ m ≤ N)
    rw [card_range] at this
    exact_mod_cast this
  have hKc0 : 0 ≤ Kc := by positivity
  calc ∑ m ∈ Fm, ‖G10.Gw (win X) (coef q a) h m‖ ^ 2
      ≤ ∑ m ∈ Fm, (4 * ∑ χ : DirichletCharacter ℂ q, g χ (m - h) + Kc) := sum_le_sum hpt
    _ = 4 * ∑ χ : DirichletCharacter ℂ q, ∑ m ∈ Fm, g χ (m - h) + Fm.card * Kc := by
        rw [sum_add_distrib, ← mul_sum, sum_comm, sum_const, nsmul_eq_mul]
    _ ≤ 4 * ∑ _χ : DirichletCharacter ℂ q, C + ((N + 1 + h : ℕ) : ℝ) * Kc := by
        gcongr with χ
        exact hre χ
    _ = 4 * q.totient * C + ((N + 1 + h : ℕ) : ℝ) * Kc := by
        rw [sum_const, hcard, nsmul_eq_mul]; ring


/-- **Node G11 (input): the `χ`-version of the Selberg / Saffari–Vaughan short-interval mean
square under GRH** (paper v7.1 l.265–268; Selberg 1943 [Sel43], Saffari–Vaughan 1977 [SV77],
who state it for `ζ` under RH; the `χ`-version as derived in the paper from GRH [Alp26], the
truncated explicit formula of Davenport, *Multiplicative Number Theory*, Ch. 17 and 19, and the
local zero count `N(t+1, χ) − N(t, χ) ≪ log(r(|t|+2))`).

Statement (discrete form): for every `B > 0` there is `C` such that for `X ≥ 2` with
`log X ≥ 1`, every primitive Dirichlet character `χ mod r` with `1 ≤ r ≤ (log X)^B`, and every
integer `1 ≤ h ≤ X`,
`∑_{⌊X⌋ ≤ k < ⌊2X⌋} |∑_{k<n≤k+h} (Λ(n) χ(n) − 1_{r=1})|² ≤ C X h (log X)^4`.

This is the paper's `∫_X^{2X} |∑_{u<n≤u+y} Λ(n)χ(n) − 1_{χ=χ₀} y|² du ≪ X y L⁴` for integer
`y = h`: the window sum is constant on `u ∈ [k, k+1)`, so the integral over `u ∈ [⌊X⌋, ⌊2X⌋)`
is the sum above (the range `[⌊X⌋, ⌊2X⌋)` differs from `[X, 2X]` by `O(1)` in `u`, i.e. the same
bound at `X' = X - 1`). For primitive `χ`, `χ = χ₀` means `r = 1`. The paper says the bound
is "valid for `y ≫ L²`"; for `1 ≤ h ≤ L²` it holds trivially (`|window| ≤ h(L+1)` gives
`≪ X h² L² ≤ X h L⁴`), so the hypothesis `1 ≤ h` loses nothing. -/
def G11_ShortMeanSquare : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → 1 ≤ Real.log X →
    ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Real.log X ^ B →
    ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
    ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ X →
      ∑ k ∈ Ico ⌊X⌋₊ ⌊2 * X⌋₊, ‖Dchi χ (if r = 1 then 1 else 0) (Ioc k (k + h))‖ ^ 2 ≤
        C * X * h * Real.log X ^ (4 : ℕ)

open H4P.HL.C3 in
/-- **`LiftMeanSquare` from G11** (paper l.265–270). -/
theorem liftMeanSquare_of_G11 (hG : G11_ShortMeanSquare) : LiftMeanSquare := by
  intro A hA δ hδ
  have hB := expB_pos (by linarith : (0:ℝ) ≤ A)
  have hK := expK_pos (by linarith : (0:ℝ) ≤ A)
  obtain ⟨C, hC⟩ := hG (expB A) hB
  set P0 : ℝ := 3 * expB A + 4 with hP0
  obtain ⟨K1, hK10, hK1⟩ := Case1.log_rpow_le (P0 + expK A + A) δ (by linarith) hδ
  obtain ⟨K2, hK20, hK2⟩ := Case1.log_rpow_le (2 + A) (1 / 2) (by linarith) (by norm_num)
  set Cp := max C 0 with hCp
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  refine ⟨4 * 64 * K1 * (4 * Cp + 96) + 72 * K2, ?_⟩
  intro X hX hL1 q a hq1 hqB ha h hh hXδ hhX
  have : NeZero q := ⟨by omega⟩
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set L := Real.log X with hLdef
  have hLpos : 0 < L := by linarith
  set N := ⌊2 * X⌋₊ with hNdef
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh
  have hh1 : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hsqX : X ^ (1 / 2 : ℝ) ≤ X := by
    have := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hhX' : (h : ℝ) ≤ X := hhX.trans hsqX
  -- G11, applied to `χ*` for each `χ mod q`
  have hG11 : ∀ χ : DirichletCharacter ℂ q, ∑ k ∈ Ico ⌊X⌋₊ ⌊2 * X⌋₊,
      ‖Dchi χ.primitiveCharacter (if χ.conductor = 1 then 1 else 0) (Ioc k (k + h))‖ ^ 2 ≤
        Cp * X * h * L ^ (4 : ℕ) := by
    intro χ
    have hc1 : 1 ≤ χ.conductor := Nat.pos_of_ne_zero (χ.conductor_ne_zero)
    have hcq : (χ.conductor : ℝ) ≤ L ^ expB A :=
      (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) χ.conductor_dvd_level)).trans hqB
    refine (hC X hX hL1 χ.conductor hc1 hcq χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive h hh hhX').trans ?_
    have h0 : 0 ≤ X * h * L ^ (4 : ℕ) := by positivity
    calc C * X * h * L ^ (4 : ℕ) = C * (X * h * L ^ (4 : ℕ)) := by ring
      _ ≤ Cp * (X * h * L ^ (4 : ℕ)) := mul_le_mul_of_nonneg_right (le_max_left C 0) h0
      _ = Cp * X * h * L ^ (4 : ℕ) := by ring
  have hI := interior_le X hX q a ha h hh (Cp * X * h * L ^ (4 : ℕ)) hG11
  have hBd := boundary_le X hX q hq1 a h
  rw [← sum_filter_add_sum_filter_not (range (N + 1 + h))
    (fun m => ⌊X⌋₊ + h ≤ m ∧ m ≤ N)]
  -- elementary bounds
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hφ : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hLB : (q : ℝ) ≤ L ^ expB A := hqB
  have hlog2X : Real.log (2 * X) ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) hXpos.ne']
    have : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hX
    linarith
  have hN1 : (1 : ℝ) ≤ (N : ℕ) := by
    exact_mod_cast (Nat.le_floor (by push_cast; linarith) : 1 ≤ N)
  have hNX : ((N : ℕ) : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  set E : ℝ := (q.primeFactors.card : ℝ) * Real.log (N : ℕ) with hE
  have hE0 : 0 ≤ E := mul_nonneg (by positivity) (Real.log_nonneg hN1)
  have hEb : E ≤ (q : ℝ) * (2 * L) := by
    have hlogN : Real.log (N : ℕ) ≤ 2 * L :=
      (Real.log_le_log (by linarith) hNX).trans hlog2X
    have hω : (q.primeFactors.card : ℝ) ≤ q := by exact_mod_cast Case1.card_primeFactors_le q
    exact mul_le_mul hω hlogN (Real.log_nonneg hN1) (by linarith)
  have hKc : (4 * (q.totient : ℝ) + 2) * E ^ 2 ≤ 24 * ((q : ℝ) ^ 3 * L ^ 2) := by
    have h1 : (4 * (q.totient : ℝ) + 2) * E ^ 2 ≤ (6 * q) * ((q : ℝ) * (2 * L)) ^ 2 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ hE0 hEb 2) (by positivity) (by positivity)
    exact h1.trans (le_of_eq (by ring))
  have hq3 : (q : ℝ) ^ 3 ≤ L ^ (3 * expB A) := by
    calc (q : ℝ) ^ 3 ≤ (L ^ expB A) ^ 3 := pow_le_pow_left₀ (by linarith) hLB 3
      _ = L ^ (3 * expB A) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
  have hL2 : L ^ (2 : ℕ) = L ^ (2 : ℝ) := (Real.rpow_natCast L 2).symm
  have hL4 : L ^ (4 : ℕ) = L ^ (4 : ℝ) := (Real.rpow_natCast L 4).symm
  have hP1 : L ^ expB A * L ^ (4 : ℕ) ≤ L ^ P0 := by
    rw [hL4, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hP2 : L ^ (3 * expB A) * L ^ (2 : ℕ) ≤ L ^ P0 := by
    rw [hL2, ← Real.rpow_add hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hNh : ((N + 1 + h : ℕ) : ℝ) ≤ 4 * X := by push_cast; linarith
  have hLP0 : 0 ≤ L ^ P0 := Real.rpow_nonneg hLpos.le _
  have hLBn : 0 ≤ L ^ expB A := Real.rpow_nonneg hLpos.le _
  -- `∑_m |G_m|² ≤ h (X (4 Cp + 96) L^{P0}) + h³ (18 L²)`
  set Z : ℝ := (4 * Cp + 96) * X * L ^ P0 with hZ
  have hT1 : 4 * (q.totient : ℝ) * (Cp * X * h * L ^ (4 : ℕ)) ≤ 4 * Cp * X * h * L ^ P0 := by
    have : (q.totient : ℝ) * L ^ (4 : ℕ) ≤ L ^ P0 :=
      (mul_le_mul_of_nonneg_right (hφ.trans hLB) (by positivity)).trans hP1
    have h0 : 0 ≤ Cp * X * h := by positivity
    calc 4 * (q.totient : ℝ) * (Cp * X * h * L ^ (4 : ℕ))
        = 4 * (Cp * X * h) * ((q.totient : ℝ) * L ^ (4 : ℕ)) := by ring
      _ ≤ 4 * (Cp * X * h) * L ^ P0 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 4 * Cp * X * h * L ^ P0 := by ring
  have hT2 : ((N + 1 + h : ℕ) : ℝ) * ((4 * (q.totient : ℝ) + 2) * E ^ 2) ≤ 96 * X * h * L ^ P0 := by
    have h1 : (q : ℝ) ^ 3 * L ^ 2 ≤ L ^ P0 :=
      (mul_le_mul_of_nonneg_right hq3 (by positivity)).trans hP2
    have h2 : 0 ≤ (4 * (q.totient : ℝ) + 2) * E ^ 2 := by positivity
    calc ((N + 1 + h : ℕ) : ℝ) * ((4 * (q.totient : ℝ) + 2) * E ^ 2)
        ≤ (4 * X) * (24 * L ^ P0) :=
          mul_le_mul hNh (hKc.trans (by linarith)) h2 (by linarith)
      _ = 96 * X * 1 * L ^ P0 := by ring
      _ ≤ 96 * X * h * L ^ P0 := by
          have : 0 ≤ 96 * X := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh1 this) hLP0
  have hT3 : (2 * h : ℝ) * (h * (2 * L + 1)) ^ 2 ≤ (h : ℝ) ^ 3 * (18 * L ^ 2) := by
    have : (2 * L + 1) ^ 2 ≤ 9 * L ^ 2 := by
      have h5 := mul_nonneg (by linarith : (0:ℝ) ≤ 5 * L + 1) (by linarith : (0:ℝ) ≤ L - 1)
      have : 9 * L ^ 2 - (2 * L + 1) ^ 2 = (5 * L + 1) * (L - 1) := by ring
      linarith
    have h3 : 0 ≤ (h : ℝ) ^ 3 := by positivity
    calc (2 * h : ℝ) * (h * (2 * L + 1)) ^ 2 = 2 * (h : ℝ) ^ 3 * (2 * L + 1) ^ 2 := by ring
      _ ≤ 2 * (h : ℝ) ^ 3 * (9 * L ^ 2) := by gcongr
      _ = (h : ℝ) ^ 3 * (18 * L ^ 2) := by ring
  have hsum : ∑ m ∈ (range (N + 1 + h)).filter (fun m => ⌊X⌋₊ + h ≤ m ∧ m ≤ N),
        ‖G10.Gw (win X) (coef q a) h m‖ ^ 2 +
      ∑ m ∈ (range (N + 1 + h)).filter (fun m => ¬ (⌊X⌋₊ + h ≤ m ∧ m ≤ N)),
        ‖G10.Gw (win X) (coef q a) h m‖ ^ 2 ≤ h * Z + (h : ℝ) ^ 3 * (18 * L ^ 2) := by
    have : h * Z = 4 * Cp * X * h * L ^ P0 + 96 * X * h * L ^ P0 := by rw [hZ]; ring
    rw [this]
    have := hI.trans (add_le_add hT1 hT2)
    linarith
  -- key absorptions
  have hXδ0 : 0 < X ^ δ := Real.rpow_pos_of_pos hXpos δ
  have hka : L ^ P0 ≤ 64 * K1 * h * L ^ (-A) := by
    have hab : L ^ (P0 + expK A) ≤ K1 * X ^ δ * L ^ (-A) := Case1.absorb hLpos (hK1 X hX1)
    have h1 : L ^ P0 * X ^ δ ≤ L ^ P0 * (64 * h * L ^ expK A) :=
      mul_le_mul_of_nonneg_left hXδ hLP0
    have h2 : L ^ P0 * (64 * h * L ^ expK A) = 64 * h * L ^ (P0 + expK A) := by
      rw [Real.rpow_add hLpos P0 (expK A)]; ring
    have h3 : 64 * h * L ^ (P0 + expK A) ≤ 64 * h * (K1 * X ^ δ * L ^ (-A)) :=
      mul_le_mul_of_nonneg_left hab (by positivity)
    have h4 : L ^ P0 * X ^ δ ≤ (64 * K1 * h * L ^ (-A)) * X ^ δ := by
      have := h1.trans (h2 ▸ h3); linarith
    exact le_of_mul_le_mul_right h4 hXδ0
  have hkb : (h : ℝ) * L ^ 2 ≤ K2 * X * L ^ (-A) := by
    have hab : L ^ (2 : ℝ) ≤ K2 * X ^ (1 / 2 : ℝ) * L ^ (-A) := Case1.absorb hLpos (hK2 X hX1)
    have hXX : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
      rw [← Real.rpow_add hXpos]; norm_num
    rw [hL2]
    calc (h : ℝ) * L ^ (2 : ℝ) ≤ X ^ (1 / 2 : ℝ) * (K2 * X ^ (1 / 2 : ℝ) * L ^ (-A)) :=
          mul_le_mul hhX hab (Real.rpow_nonneg hLpos.le _) (Real.rpow_nonneg hXpos.le _)
      _ = K2 * (X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) * L ^ (-A) := by ring
      _ = K2 * X * L ^ (-A) := by rw [hXX]
  -- conclusion
  have hLA : 0 ≤ L ^ (-A) := Real.rpow_nonneg hLpos.le _
  have hfin : 4 / (h : ℝ) ^ 2 * (h * Z + (h : ℝ) ^ 3 * (18 * L ^ 2)) =
      4 * ((4 * Cp + 96) * X) * (L ^ P0 / h) + 72 * (h * L ^ 2) := by
    rw [hZ]; field_simp; ring
  have hdiv : L ^ P0 / h ≤ 64 * K1 * L ^ (-A) := by
    rw [div_le_iff₀ hh0]; linarith
  calc 4 / (h : ℝ) ^ 2 * (∑ m ∈ (range (N + 1 + h)).filter (fun m => ⌊X⌋₊ + h ≤ m ∧ m ≤ N),
        ‖G10.Gw (win X) (coef q a) h m‖ ^ 2 +
      ∑ m ∈ (range (N + 1 + h)).filter (fun m => ¬ (⌊X⌋₊ + h ≤ m ∧ m ≤ N)),
        ‖G10.Gw (win X) (coef q a) h m‖ ^ 2)
      ≤ 4 / (h : ℝ) ^ 2 * (h * Z + (h : ℝ) ^ 3 * (18 * L ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * ((4 * Cp + 96) * X) * (L ^ P0 / h) + 72 * (h * L ^ 2) := hfin
    _ ≤ 4 * ((4 * Cp + 96) * X) * (64 * K1 * L ^ (-A)) + 72 * (K2 * X * L ^ (-A)) := by
        gcongr
    _ = (4 * 64 * K1 * (4 * Cp + 96) + 72 * K2) * X * L ^ (-A) := by ring

/-- **Case 2 of `lem:grh-L2` (v7.1 l.259–270) from G11.** -/
theorem case2_of_G11 (hG : G11_ShortMeanSquare) : C3.Case2 :=
  case2_of_lift (liftMeanSquare_of_G11 hG)

end H4P.HL.D.Case2

#print axioms H4P.HL.D.Case2.gaussSum_one_eq_moebius
#print axioms H4P.HL.D.Case2.window_char
#print axioms H4P.HL.D.Case2.boundary_le
#print axioms H4P.HL.D.Case2.interior_le
#print axioms H4P.HL.D.Case2.liftMeanSquare_of_G11
#print axioms H4P.HL.D.Case2.case2_of_G11
