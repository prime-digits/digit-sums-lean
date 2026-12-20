import DigitSums.H4.IntAll

/-!
# G4 corner family (thread mode): the mode bound of INT (4) for an abstract grouped family

`Ctx.claim_eq4_mode_ct` (H4/IntAll.lean, = H4/IntC_claim_eq4.lean) proves the INT §4 ¶2 mode estimate for the public
grouped phase. Its proof uses the grouped coefficients only through three facts (G3-CORNERS §14.1):
the top coefficient of the chosen monomial, a lower bound and an upper bound for it. This file states
the argument for an arbitrary phase `Φ(x, M) = Σ_{r,i} A r i x^i M^r` (`mode_gen`: a chosen monomial
`M^r x^s` whose coefficient has the two bounds), and for a grouped family
`A r i = Σ_j G r j Q r j i` with `Q r j` of degree `≤ d − r − j` (`mode_grouped`: `j` minimal with
`G r j ≠ 0`, the coefficient is `G r j · top r j`). Both are the public proof with the constants
abstracted. `mode_ct_check` re-derives the public `claim_eq4_mode_ct` from `mode_grouped`.
-/

open Finset Polynomial
open scoped Classical

namespace H4P.HL.UR.DC.IntMC

namespace MG

open H4 H4.Int

noncomputable section

/-- the coefficient of `x^{u₀} M^{u₁} M'^{u₂}` in `Φ(x, M) − Φ'(x, M')` for
`Φ = Σ A r i x^i M^r`, `Φ' = Σ A' r i x^i M^r`. -/
def ccG (A A' : ℕ → ℕ → ℝ) (u : Fin 3 → ℕ) : ℝ :=
  (if u 2 = 0 then A (u 1) (u 0) else 0) - (if u 1 = 0 then A' (u 2) (u 0) else 0)

/-- polynomial form of a phase. -/
def PolyForm (d : ℕ) (Φ : ℤ → ℕ → ℝ) (A : ℕ → ℕ → ℝ) : Prop :=
  ∀ (x : ℤ) (M : ℕ), Φ x M = ∑ r ∈ range (d + 1), ∑ i ∈ range (d + 1),
    A r i * (x : ℝ) ^ i * (M : ℝ) ^ r

set_option maxHeartbeats 1000000 in
theorem pair_poly_gen (d : ℕ) (Φ Φ' : ℤ → ℕ → ℝ) (A A' : ℕ → ℕ → ℝ)
    (hΦ : PolyForm d Φ A) (hΦ' : PolyForm d Φ' A') (x : ℤ) (M M' : ℕ) :
    Φ x M - Φ' x M' =
      ∑ u ∈ Fintype.piFinset (fun _ : Fin 3 => range (d + 1)),
        ccG A A' u * ∏ i, (((![x, (M : ℤ), (M' : ℤ)] i : ℤ)) : ℝ) ^ (u i) := by
  rw [claim_eq4_sum_pi3]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ccG, Int.cast_natCast]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [hΦ x M, hΦ' x M']
  have h0 : (0 : ℕ) ∈ range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  set R := range (d + 1)
  have hA : ∀ i r : ℕ, ∑ u2 ∈ R, (if u2 = 0 then A r i else 0) *
      ((x : ℝ) ^ i * (M : ℝ) ^ r * (M' : ℝ) ^ u2) = A r i * (x : ℝ) ^ i * (M : ℝ) ^ r := by
    intro i r
    rw [Finset.sum_eq_single 0]
    · simp only [if_true, pow_zero, mul_one]; ring
    · intro c _ hc; simp [hc]
    · intro h; exact absurd h0 h
  have hB : ∀ i : ℕ, ∑ u1 ∈ R, ∑ u2 ∈ R, (if u1 = 0 then A' u2 i else 0) *
      ((x : ℝ) ^ i * (M : ℝ) ^ u1 * (M' : ℝ) ^ u2) =
        ∑ r ∈ R, A' r i * (x : ℝ) ^ i * (M' : ℝ) ^ r := by
    intro i
    rw [Finset.sum_eq_single 0]
    · refine Finset.sum_congr rfl fun r _ => ?_
      simp only [if_true, pow_zero, mul_one]; ring
    · intro c _ hc
      exact Finset.sum_eq_zero fun r _ => by simp [hc]
    · intro h; exact absurd h0 h
  have e1 : ∑ x_1 ∈ R, ∑ x_2 ∈ R, ∑ x_3 ∈ R, (if x_3 = 0 then A x_2 x_1 else 0) *
      ((x : ℝ) ^ x_1 * (M : ℝ) ^ x_2 * (M' : ℝ) ^ x_3)
      = ∑ r ∈ R, ∑ i ∈ R, A r i * (x : ℝ) ^ i * (M : ℝ) ^ r := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => hA i r
  have e2 : ∑ x_1 ∈ R, ∑ x_2 ∈ R, ∑ x_3 ∈ R, (if x_2 = 0 then A' x_3 x_1 else 0) *
      ((x : ℝ) ^ x_1 * (M : ℝ) ^ x_2 * (M' : ℝ) ^ x_3)
      = ∑ r ∈ R, ∑ i ∈ R, A' r i * (x : ℝ) ^ i * (M' : ℝ) ^ r := by
    rw [Finset.sum_comm (s := R) (t := R) (f := fun r i => A' r i * (x : ℝ) ^ i * (M' : ℝ) ^ r)]
    exact Finset.sum_congr rfl fun i _ => hB i
  rw [e1, e2]

theorem pair_box_gen (ct : Ctx) (Φ Φ' : ℤ → ℕ → ℝ) (A A' : ℕ → ℕ → ℝ)
    (hΦ : PolyForm ct.d Φ A) (hΦ' : PolyForm ct.d Φ' A') :
    ∑ x ∈ range (4 * ct.Xn), ∑ m ∈ ct.Mset, ∑ m' ∈ ct.Mset,
        Spec.e (Φ x m - Φ' x m') =
      ∑ w ∈ Fintype.piFinset (fun i : Fin 3 =>
          Ico (![0, (⌈ct.Xr ^ mu ct.d⌉₊ : ℤ), (⌈ct.Xr ^ mu ct.d⌉₊ : ℤ)] i)
            (![0, (⌈ct.Xr ^ mu ct.d⌉₊ : ℤ), (⌈ct.Xr ^ mu ct.d⌉₊ : ℤ)] i +
              ((![4 * ct.Xn, ct.Mset.card, ct.Mset.card] i : ℕ) : ℤ))),
        Spec.e (∑ u ∈ Fintype.piFinset (fun _ : Fin 3 => range (ct.d + 1)),
          ccG A A' u * ∏ i, (((w i : ℤ)) : ℝ) ^ (u i)) := by
  set F : (Fin 3 → ℤ) → ℂ := fun w => Spec.e (∑ u ∈ Fintype.piFinset
      (fun _ : Fin 3 => range (ct.d + 1)), ccG A A' u * ∏ i, (((w i : ℤ)) : ℝ) ^ (u i)) with hF
  rw [claim_eq4_sum_pi3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have h1 : ∀ (x : ℕ) (m m' : ℕ), Spec.e (Φ x m - Φ' x m') = F ![(x : ℤ), (m : ℤ), (m' : ℤ)] := by
    intro x m m'
    rw [hF, pair_poly_gen ct.d Φ Φ' A A' hΦ hΦ']
  simp_rw [h1]
  rw [claim_eq4_range_sum (4 * ct.Xn)
    (fun z => ∑ m ∈ ct.Mset, ∑ m' ∈ ct.Mset, F ![z, (m : ℤ), (m' : ℤ)])]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold Ctx.Mset
  rw [claim_eq4_Icc_sum _ _ (fun y => ∑ m' ∈ Icc ⌈ct.Xr ^ mu ct.d⌉₊ ⌊2 * ct.Xr ^ mu ct.d⌋₊,
    F ![z, y, (m' : ℤ)])]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [claim_eq4_Icc_sum _ _ (fun y' => F ![z, y, y'])]

/-- the inverse-box input of the mode bound (INT (3) on the box `(x, M, M')`). -/
def IBOK (d : ℕ) (C0 K : ℝ) : Prop :=
  ∀ (L : Fin 3 → ℕ) (a : Fin 3 → ℤ) (T : ℝ) (c : (Fin 3 → ℕ) → ℝ),
      2 ≤ T → (∀ i, C0 * T ^ K ≤ L i) → (∀ i, |(a i : ℝ)| ≤ 2 * L i) →
      (∏ i, (L i : ℝ)) / T ≤
        ‖∑ x ∈ Fintype.piFinset (fun i => Finset.Ico (a i) (a i + L i)),
            Spec.e (∑ v ∈ Fintype.piFinset (fun _ : Fin 3 => Finset.range (d + 1)),
              c v * ∏ i, ((x i : ℝ)) ^ (v i))‖ →
      ∀ v : Fin 3 → ℕ, (∀ i, v i ≤ d) → v ≠ 0 →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C0 * T ^ K ∧
          dist1 (q * c v) ≤ C0 * T ^ K * ∏ i, ((L i : ℝ) ^ (v i))⁻¹

theorem ibok_exists (d : ℕ) : ∃ C0 K : ℝ, 0 < C0 ∧ 0 < K ∧ IBOK d C0 K := by
  obtain ⟨C0, K, hC0, hK, IB⟩ := inverse_box 3 d 2 (by norm_num)
  exact ⟨C0, K, hC0, hK, IB⟩

set_option maxHeartbeats 8000000 in
/-- **The mode bound for an abstract phase** (the public `claim_eq4_mode_ct` with the coefficient
bounds as hypotheses): if the coefficient of `M^r x^s` (`r ≥ 1`, `r + s ≤ d`) satisfies
`X^{-(s + rμ − κ)} ≤ |A r s| ≤ Bθ X^{-3κ/4}`, the `(x, M, M')` mean of `e(Φ − Φ')` is at most
`X^{-min(κ, μ)/(4K)}`. -/
theorem mode_gen (ct : Ctx) (hbc : 2 ≤ ct.b) (hdc : 3 ≤ ct.d)
    (κ : ℝ) (hκ : 0 < κ) (C0 K : ℝ) (hC0 : 0 < C0) (hK : 0 < K) (IB : IBOK ct.d C0 K)
    (Φ Φ' : ℤ → ℕ → ℝ) (A A' : ℕ → ℕ → ℝ) (hΦ : PolyForm ct.d Φ A) (hΦ' : PolyForm ct.d Φ' A')
    (r s : ℕ) (hr : 1 ≤ r) (hrs : r + s ≤ ct.d) (Bθ : ℝ) (hBθ : 0 ≤ Bθ)
    (hθlow : ct.Xr ^ (-((s : ℝ) + r * mu ct.d - κ)) ≤ |A r s|)
    (hθup : |A r s| ≤ Bθ * ct.Xr ^ (-(3 * κ / 4)))
    (ha : 2 ≤ ct.Xr ^ (min κ (mu ct.d) / 4 / K))
    (hb' : 2 * C0 + 3 ≤ ct.Xr ^ (3 * mu ct.d / 4))
    (hc' : 2 * C0 * Bθ + 1 ≤ ct.Xr ^ (κ / 2))
    (hd' : C0 * 2 ^ ct.d + 1 ≤ ct.Xr ^ (3 * κ / 4)) :
    ‖((range (4 * ct.Xn)).card : ℂ)⁻¹ * ((ct.Mset.card : ℂ) ^ 2)⁻¹ *
        ∑ x ∈ range (4 * ct.Xn), ∑ m ∈ ct.Mset, ∑ m' ∈ ct.Mset,
          Spec.e (Φ x m - Φ' x m')‖
      ≤ ct.Xr ^ (-(min κ (mu ct.d) / 4 / K)) := by
  set d := ct.d with hdd
  have hd3' : 3 ≤ d := hdc
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd3'
  have hμ : 0 < mu d := by unfold mu lam; split_ifs <;> positivity
  have hμ1 : mu d ≤ 1 := by
    unfold mu lam; split_ifs
    · norm_num
    · rw [div_le_one (by positivity)]; nlinarith
  set m4 : ℝ := min κ (mu d) / 4 with hm4
  have hm40 : 0 < m4 := by positivity
  have hm4κ : m4 ≤ κ / 4 := by rw [hm4]; linarith [min_le_left κ (mu d)]
  have hm4μ : m4 ≤ mu d / 4 := by rw [hm4]; linarith [min_le_right κ (mu d)]
  set X := ct.Xr with hXdef
  have hXb : X = (ct.b : ℝ) ^ ct.ν := rfl
  have hX1 : 1 ≤ X := ct.claim_eq4_Xr_ge_one hbc
  have hX0 : 0 < X := by linarith
  set θ := A r s with hθ
  -- the box data
  set y := X ^ mu d with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hX1 hμ.le
  have hyb : 2 * C0 + 3 ≤ X ^ (3 * mu d / 4) := hb'
  have hy34 : X ^ (3 * mu d / 4) ≤ y := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  set L1 := ct.Mset.card with hL1
  have hL1y' : y - 1 ≤ (L1 : ℝ) := by
    rw [hL1]
    unfold Ctx.Mset
    rw [Nat.card_Icc]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ ct.Xr ^ mu ct.d by positivity)
    have hfloor := Nat.lt_floor_add_one (2 * ct.Xr ^ mu ct.d)
    have hle : ⌈ct.Xr ^ mu ct.d⌉₊ ≤ ⌊2 * ct.Xr ^ mu ct.d⌋₊ + 1 := by
      have := ct.claim_eq4_Mset_nonempty hbc
      unfold Ctx.Mset at this
      rw [Finset.nonempty_Icc] at this; omega
    rw [Nat.cast_sub hle]
    push_cast
    have : ct.Xr ^ mu ct.d = y := rfl
    rw [this] at hceil hfloor ⊢
    linarith
  have hy3 : 3 ≤ y := by linarith
  have hL1y : y / 2 ≤ (L1 : ℝ) := by linarith
  set p0 := ⌈y⌉₊ with hp0
  have hp0L : (p0 : ℝ) ≤ 2 * L1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
    linarith
  -- T
  set T := X ^ (m4 / K) with hT
  have hT2 : 2 ≤ T := ha
  have hTK : T ^ K = X ^ m4 := by
    rw [hT, ← Real.rpow_mul hX0.le, div_mul_cancel₀ _ hK.ne']
  have hXm4 : X ^ m4 ≤ X ^ (mu d / 4) := Real.rpow_le_rpow_of_exponent_le hX1 hm4μ
  have hCTy : C0 * T ^ K ≤ y / 2 := by
    rw [hTK]
    have e : y = X ^ (mu d / 4) * X ^ (3 * mu d / 4) := by
      rw [hy, ← Real.rpow_add hX0]; ring_nf
    have hq : 0 ≤ X ^ (mu d / 4) := Real.rpow_nonneg hX0.le _
    nlinarith
  have hyX : y ≤ X := by
    calc y = X ^ mu d := rfl
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hμ1
      _ = X := Real.rpow_one X
  have hXn : X ≤ ((4 * ct.Xn : ℕ) : ℝ) := by
    have : X = (ct.Xn : ℝ) := by rw [hXb]; unfold Ctx.Xn; push_cast; rfl
    rw [this]; push_cast; linarith [(Nat.cast_nonneg ct.Xn : (0:ℝ) ≤ ct.Xn)]
  have hCTL1 : C0 * T ^ K ≤ L1 := by linarith
  have hCTL0 : C0 * T ^ K ≤ ((4 * ct.Xn : ℕ) : ℝ) := by linarith
  have hCTL0' : C0 * T ^ K ≤ 4 * (ct.Xn : ℝ) := by push_cast at hCTL0; linarith
  have hp0L' : |((p0 : ℤ) : ℝ)| ≤ 2 * L1 := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact hp0L
  -- the contradiction
  by_contra hcon
  push_neg at hcon
  set S := ∑ x ∈ range (4 * ct.Xn), ∑ m ∈ ct.Mset, ∑ m' ∈ ct.Mset,
        Spec.e (Φ x m - Φ' x m') with hSdef
  have hL1pos : (0 : ℝ) < L1 := by linarith
  have hXnpos : (0 : ℝ) < ((4 * ct.Xn : ℕ) : ℝ) := by linarith
  have hnormS : ‖((range (4 * ct.Xn)).card : ℂ)⁻¹ * ((L1 : ℂ) ^ 2)⁻¹ * S‖
      = ‖S‖ / (((4 * ct.Xn : ℕ) : ℝ) * (L1 : ℝ) ^ 2) := by
    rw [norm_mul, norm_mul, norm_inv, norm_inv, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast, Finset.card_range]
    field_simp
  rw [hnormS, lt_div_iff₀ (by positivity)] at hcon
  have hS : (∏ i : Fin 3, ((![4 * ct.Xn, L1, L1] i : ℕ) : ℝ)) / T ≤ ‖S‖ := by
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hTi : T⁻¹ = X ^ (-(m4 / K)) := by rw [hT, Real.rpow_neg hX0.le]
    rw [div_eq_mul_inv, hTi]
    nlinarith
  rw [hSdef, pair_box_gen ct Φ Φ' A A' hΦ hΦ'] at hS
  have hv : ∀ i, (![s, r, 0] : Fin 3 → ℕ) i ≤ d := by
    intro i; fin_cases i <;> simp <;> omega
  have hv0 : (![s, r, 0] : Fin 3 → ℕ) ≠ 0 := by
    intro h
    have := congrFun h 1
    simp at this; omega
  obtain ⟨q, hq1, hqb, hqd⟩ := IB ![4 * ct.Xn, L1, L1]
    ![0, (p0 : ℤ), (p0 : ℤ)] T (ccG A A') hT2
    (by intro i; fin_cases i <;> simp <;> linarith)
    (by intro i; fin_cases i <;> simp <;> first | positivity | linarith | exact hp0L')
    hS ![s, r, 0] hv hv0
  have hccv : ccG A A' ![s, r, 0] = θ := by
    unfold ccG
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, if_true]
    rw [if_neg (by omega), sub_zero]
  rw [hccv] at hqd
  rw [Fin.prod_univ_three] at hqd
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, pow_zero, inv_one, mul_one] at hqd
  -- |q θ| ≤ 1/2
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqθ : |(q : ℝ) * θ| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < q)]
    have hqb' : (q : ℝ) ≤ C0 * X ^ (κ / 4) := by
      rw [hTK] at hqb
      exact hqb.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX1 hm4κ) hC0.le)
    have hprod : X ^ (κ / 4) * X ^ (-(3 * κ / 4)) = (X ^ (κ / 2))⁻¹ := by
      rw [← Real.rpow_add hX0, ← Real.rpow_neg hX0.le]; ring_nf
    have hc2 := hc'
    have hxk : 0 < X ^ (κ / 2) := Real.rpow_pos_of_pos hX0 _
    calc (q : ℝ) * |θ| ≤ (C0 * X ^ (κ / 4)) * (Bθ * X ^ (-(3 * κ / 4))) :=
          mul_le_mul hqb' hθup (abs_nonneg _) (by positivity)
      _ = C0 * Bθ * (X ^ (κ / 4) * X ^ (-(3 * κ / 4))) := by ring
      _ = C0 * Bθ / X ^ (κ / 2) := by rw [hprod]; ring
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hxk (by norm_num)]
          nlinarith [mul_nonneg hC0.le hBθ]
  have hqd2 : |(q : ℝ) * θ| ≤
      C0 * T ^ K * ((((4 * ct.Xn : ℕ) : ℝ) ^ s)⁻¹ * ((L1 : ℝ) ^ r)⁻¹) := by
    have h := ib_dist1_eq_abs ((q : ℝ) * θ) hqθ
    rw [← h]
    refine hqd.trans (le_of_eq ?_)
    push_cast
    ring
  have hθq : |θ| ≤ |(q : ℝ) * θ| := by
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < q)]
    nlinarith [abs_nonneg θ]
  have hnum := claim_eq4_numeric X ((4 * ct.Xn : ℕ) : ℝ) (L1 : ℝ) C0 κ (mu d) (T ^ K) s r hX1 hXn
    hL1y hC0.le (by
      have h2r : (2 : ℝ) ^ r ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
      have := hd'
      nlinarith [hC0.le])
    (by rw [hTK]; exact Real.rpow_le_rpow_of_exponent_le hX1 hm4κ)
    (by rw [hTK]; positivity)
  have : X ^ (-((s : ℝ) + r * mu d - κ)) ≤
      C0 * T ^ K * ((((4 * ct.Xn : ℕ) : ℝ) ^ s)⁻¹ * ((L1 : ℝ) ^ r)⁻¹) := by
    calc X ^ (-((s : ℝ) + r * mu d - κ)) ≤ |θ| := hθlow
      _ ≤ |(q : ℝ) * θ| := hθq
      _ ≤ _ := hqd2
  linarith

set_option maxHeartbeats 4000000 in
/-- **The mode bound for a grouped family** (G3-CORNERS §14.1, items 1–3 as hypotheses):
`A r i = Σ_j G r j · Q r j i`, `Q r j` of degree `≤ d − r − j` with top coefficient `top r j`;
for every `(r, j)` with `G r j ≠ 0`: `r ≥ 1`, `r + j ≤ d`, and
`X^{-(d − r − j + rμ − κ)} ≤ |G r j · top r j| ≤ Bθ X^{-3κ/4}`. If some `G r j ≠ 0`, the mode mean
is at most `X^{-min(κ, μ)/(4K)}`. -/
theorem mode_grouped (ct : Ctx) (hbc : 2 ≤ ct.b) (hdc : 3 ≤ ct.d)
    (κ : ℝ) (hκ : 0 < κ) (C0 K : ℝ) (hC0 : 0 < C0) (hK : 0 < K) (IB : IBOK ct.d C0 K)
    (Φ Φ' : ℤ → ℕ → ℝ) (A A' : ℕ → ℕ → ℝ) (hΦ : PolyForm ct.d Φ A) (hΦ' : PolyForm ct.d Φ' A')
    (G : ℕ → ℕ → ℝ) (Q : ℕ → ℕ → ℕ → ℝ) (top : ℕ → ℕ → ℝ)
    (hA : ∀ r i, A r i = ∑ j ∈ range (ct.d + 1), G r j * Q r j i)
    (hQ0 : ∀ r j i, ct.d < i + r + j → Q r j i = 0)
    (hQtop : ∀ r j, r + j ≤ ct.d → Q r j (ct.d - r - j) = top r j)
    (hnz : ∃ r j, G r j ≠ 0) (Bθ : ℝ) (hBθ : 0 ≤ Bθ)
    (hpick : ∀ r j, G r j ≠ 0 → 1 ≤ r ∧ r + j ≤ ct.d ∧
      ct.Xr ^ (-(((ct.d - r - j : ℕ) : ℝ) + r * mu ct.d - κ)) ≤ |G r j * top r j| ∧
      |G r j * top r j| ≤ Bθ * ct.Xr ^ (-(3 * κ / 4)))
    (ha : 2 ≤ ct.Xr ^ (min κ (mu ct.d) / 4 / K))
    (hb' : 2 * C0 + 3 ≤ ct.Xr ^ (3 * mu ct.d / 4))
    (hc' : 2 * C0 * Bθ + 1 ≤ ct.Xr ^ (κ / 2))
    (hd' : C0 * 2 ^ ct.d + 1 ≤ ct.Xr ^ (3 * κ / 4)) :
    ‖((range (4 * ct.Xn)).card : ℂ)⁻¹ * ((ct.Mset.card : ℂ) ^ 2)⁻¹ *
        ∑ x ∈ range (4 * ct.Xn), ∑ m ∈ ct.Mset, ∑ m' ∈ ct.Mset,
          Spec.e (Φ x m - Φ' x m')‖
      ≤ ct.Xr ^ (-(min κ (mu ct.d) / 4 / K)) := by
  obtain ⟨r, j, hrj⟩ := hnz
  have hex : ∃ j, G r j ≠ 0 := ⟨j, hrj⟩
  set j0 := Nat.find hex with hj0def
  have hj0 : G r j0 ≠ 0 := Nat.find_spec hex
  have hmin : ∀ j < j0, G r j = 0 := fun j hj => not_not.mp (Nat.find_min hex hj)
  obtain ⟨hr1, hrj0, hlow, hup⟩ := hpick r j0 hj0
  set s := ct.d - r - j0 with hs
  have htop : A r s = G r j0 * top r j0 := by
    rw [hA, Finset.sum_eq_single j0]
    · rw [hQtop r j0 hrj0]
    · intro j' _ hj'
      rcases lt_or_gt_of_ne hj' with h | h
      · rw [hmin j' h, zero_mul]
      · rw [hQ0 r j' s (by omega), mul_zero]
    · intro h; exfalso; apply h; rw [Finset.mem_range]; omega
  refine mode_gen ct hbc hdc κ hκ C0 K hC0 hK IB Φ Φ' A A' hΦ hΦ' r s hr1 (by omega) Bθ hBθ
    ?_ ?_ ha hb' hc' hd'
  · rw [htop]; exact hlow
  · rw [htop]; exact hup

end

end MG

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MG.pair_poly_gen
#print axioms H4P.HL.UR.DC.IntMC.MG.pair_box_gen
#print axioms H4P.HL.UR.DC.IntMC.MG.ibok_exists
#print axioms H4P.HL.UR.DC.IntMC.MG.mode_gen
#print axioms H4P.HL.UR.DC.IntMC.MG.mode_grouped
