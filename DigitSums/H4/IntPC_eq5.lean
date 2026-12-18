import Mathlib
import DigitSums.H4.IntPairSkeleton
import DigitSums.H4.IntPC_eq4

/-!
# PR pair estimate (5) (Q8010b, claim `claimP_eq5`)

Route (PR l.42 "use the added monomial `M² k_i^d x^{d-3}`", INT (5) l.73–77; adapted from
`IntC_claim_eq5.lean`):
* the joint law is `W/Z` against the uniform law; `Z ≥ 1` (`claimP_eq4_Z_bounds`);
* `W = W₁(k₁) W₁(k₂)` is expanded into truncated pair modes (`IntPC_eq4.lean`), with error
  `2·mass·ε` pointwise;
* each pair mode, plus the added phase `v q_h² (P_{k_i}')_2(x) / b^B`, has a power saving on the box
  `(x, M, k₁, k₂)` (`claimP_eq5_mode`, INT (3)): the coefficient of `M² k_i^d x^{d-3}` is
  `v b^{2a_h-B} C(d-1,2) d lc(P)` plus the weight term `C(d,3) lc(P) g_{2,1}(n_i)` with
  `D ≥ A - 2a_h`, which is negligible;
* `mass ≤ X^{Cρ 10^{-k}}` (`claimP_eq4_count`) is beaten by the saving for `k` large.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntP

open H4.Int

noncomputable section

/-- the added phase of (5) for label `i` at `ξ = (k₁, k₂, x)`. -/
def claimP_eq5_psi (pc : PCtx) (h : ℕ) (i : Bool) (v : ℤ) (ξ : ℕ × ℕ × ℕ) (M : ℕ) : ℝ :=
  v * (pc.base.q h M : ℝ) ^ 2 *
    (((hasseDeriv 2 (derivative (Pk pc.P (kOf ξ.1 ξ.2.1 i)))).eval (ξ.2.2 : ℤ) : ℤ) : ℝ) /
      (pc.b : ℝ) ^ pc.base.B


/-! ## Band facts for the pair bands -/

theorem claimP_eq5_bot_ge (P : ℤ[X]) (pr : Prm) (ν : ℕ) (st : ℝ) (bd : Bands)
    (hB : BandsOKP P pr ν st bd) : ∀ h, h < bd.H → 2 * Aex ν ≤ bd.bot h := by
  obtain ⟨_, hbot, _, hcont, hlen⟩ := hB
  have hDl : 0 ≤ Dl P.natDegree pr := by unfold Dl lam; positivity
  intro h
  induction h with
  | zero => intro _; rw [hbot]
  | succ h ih =>
    intro hh
    rw [← hcont h hh]
    have h1 := (hlen h (by omega)).1
    have : (bd.bot h : ℝ) ≤ bd.top h := by
      have : 0 ≤ Dl P.natDegree pr * ν / 4 := by positivity
      linarith
    have : bd.bot h ≤ bd.top h := by exact_mod_cast this
    exact (ih (by omega)).trans this

theorem claimP_eq5_p_ge (P : ℤ[X]) (pr : Prm) (ν : ℕ) (st : ℝ) (bd : Bands)
    (hB : BandsOKP P pr ν st bd) : ∀ h, h < bd.H → 2 * Aex ν ≤ bd.p h := by
  intro h hh
  have h1 := claimP_eq5_bot_ge P pr ν st bd hB h hh
  obtain ⟨_, _, _, _, hlen⟩ := hB
  obtain ⟨hl1, _, htp, _⟩ := hlen h hh
  have hDl : 0 ≤ Dl P.natDegree pr := by unfold Dl lam; positivity
  have : (bd.bot h : ℝ) ≤ bd.top h := by
    have : 0 ≤ Dl P.natDegree pr * ν / 4 := by positivity
    linarith
  have : bd.bot h ≤ bd.top h := by exact_mod_cast this
  omega

theorem claimP_eq5_a_le (P : ℤ[X]) (pr : Prm) (ν : ℕ) (st : ℝ) (bd : Bands)
    (hE : HaightOK P.natDegree pr.m pr.E) (ha1 : lam P.natDegree ≤ pr.a0)
    (ha2 : pr.a0 ≤ 2 * lam P.natDegree) (hB : BandsOKP P pr ν st bd) :
    ∀ h, h < bd.H → (bd.a h : ℝ) ≤ 3 * lam P.natDegree * ν := by
  intro h hh
  obtain ⟨_, _, _, _, hlen⟩ := hB
  obtain ⟨_, _, _, _, l, _, _, e, he, e', _, _, hae⟩ := hlen h hh
  have hm : 1 ≤ pr.m := hE.1
  have hlt := claim_eq5_digitSet_lt pr.m pr.E pr.k hE.2.1 e he
  have hmk : (0 : ℝ) < (pr.m : ℝ) ^ pr.k := by
    have : (0 : ℝ) < pr.m := by exact_mod_cast hm
    positivity
  have hfrac : (e : ℝ) / (pr.m : ℝ) ^ pr.k ≤ 1 := by
    rw [div_le_one hmk]; exact_mod_cast hlt.le
  have hnn : 0 ≤ (pr.a0 + lam P.natDegree * e / (pr.m : ℝ) ^ pr.k) * ν := by
    have : 0 ≤ lam P.natDegree * e / (pr.m : ℝ) ^ pr.k := by
      unfold lam at *; positivity
    have : 0 ≤ pr.a0 := by have : 0 ≤ lam P.natDegree := by unfold lam; positivity
                           linarith
    positivity
  rw [hae]
  refine (Nat.floor_le hnn).trans ?_
  have hν : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have : lam P.natDegree * e / (pr.m : ℝ) ^ pr.k ≤ lam P.natDegree := by
    rw [mul_div_assoc]
    have : 0 ≤ lam P.natDegree := by unfold lam; positivity
    nlinarith
  nlinarith

/-- the weight slots on the monomial `M² k^d x^{d-3}` (`r = 2`, `j = 1`) have `D ≥ .898ν - 1`. -/
theorem claimP_eq5_D21 (pc : PCtx) (st : ℝ) (hE : HaightOK pc.P.natDegree pc.pr.m pc.pr.E)
    (ha1 : lam pc.P.natDegree ≤ pc.pr.a0) (ha2 : pc.pr.a0 ≤ 2 * lam pc.P.natDegree)
    (hB : BandsOKP pc.P pc.pr pc.ν st pc.bd) (hd : 3 ≤ pc.P.natDegree)
    (τ : pc.activeP) (h2 : τ.1.1 = 2) (h1 : τ.1.2.1 = 1) :
    (898 / 1000 : ℝ) * pc.ν - 1 ≤ (τ.1.2.2 : ℝ) := by
  obtain ⟨hr2, hrj, hh, hhH, is, his, hD⟩ :=
    Ctx.claim_eq4_slot_form pc.base (Finset.mem_filter.mp τ.2).1
  have hsum : ∑ i, (pc.base.bd.a (is i) : ℤ) = 0 := by
    have : τ.1.1 - 2 = 0 := by omega
    rw [Finset.sum_eq_zero]
    intro i _
    exact absurd i.2 (by omega)
  rw [hsum, h1] at hD
  have hbd : pc.base.bd = pc.bd := rfl
  rw [hbd] at hD
  have hpge := claimP_eq5_p_ge pc.P pc.pr pc.ν st pc.bd hB hh hhH
  have hale := claimP_eq5_a_le pc.P pc.pr pc.ν st pc.bd hE ha1 ha2 hB hh hhH
  have hA1 : (0.9 : ℝ) * pc.ν < Aex pc.ν + 1 := Nat.lt_floor_add_one _
  have hlam : lam pc.P.natDegree ≤ 1 / 3000 := by
    unfold lam
    have : (3 : ℝ) ≤ pc.P.natDegree := by exact_mod_cast hd
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hνR : (0 : ℝ) ≤ pc.ν := Nat.cast_nonneg _
  have hA : pc.base.A = Aex pc.ν := rfl
  have hDR : (τ.1.2.2 : ℝ) = (pc.bd.p hh : ℝ) - 2 * (pc.bd.a hh : ℝ) - (Aex pc.ν : ℝ) := by
    rw [hD, hA]; push_cast; ring
  have hp' : (2 : ℝ) * Aex pc.ν ≤ pc.bd.p hh := by exact_mod_cast hpge
  have hl3 : 3 * lam pc.P.natDegree * pc.ν ≤ 1 / 1000 * pc.ν := by nlinarith
  rw [hDR]
  change (pc.bd.a hh : ℝ) ≤ 3 * lam pc.P.natDegree * pc.ν at hale
  linarith

/-! ## Polynomial form of the added phase -/

theorem claimP_eq5_hasse_eval (P : ℤ[X]) (k : ℕ) (x : ℤ) :
    ((((hasseDeriv 2 (derivative (Pk P k))).eval x : ℤ)) : ℝ) = ∑ l ∈ range (P.natDegree + 1),
      ((((l + 2).choose 2 : ℕ) : ℝ) * ((l : ℝ) + 3) * (P.coeff (l + 3) : ℝ)) *
        (k : ℝ) ^ (l + 3) * (x : ℝ) ^ l := by
  have hdeg : (hasseDeriv 2 (derivative (Pk P k))).natDegree < P.natDegree + 1 := by
    have h1 := natDegree_hasseDeriv_le (derivative (Pk P k)) 2
    have h0 := natDegree_derivative_le (Pk P k)
    have h2 : (Pk P k).natDegree ≤ P.natDegree := by
      unfold Pk
      refine natDegree_comp_le.trans ?_
      have h3 : (C (k : ℤ) * X).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
      calc P.natDegree * (C (k : ℤ) * X).natDegree ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ h3
        _ = P.natDegree := mul_one _
    omega
  rw [eval_eq_sum_range' hdeg x]
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hasseDeriv_coeff, coeff_derivative]
  unfold Pk
  rw [comp_C_mul_X_coeff]
  have e : l + 2 + 1 = l + 3 := by omega
  rw [e]
  push_cast
  ring

/-- coefficient of `k_i^{l+3} x^l M²` in the added phase. -/
def claimP_eq5_cf (pc : PCtx) (h : ℕ) (vv : ℤ) (l : ℕ) : ℝ :=
  (vv : ℝ) * (pc.b : ℝ) ^ (2 * pc.bd.a h) / (pc.b : ℝ) ^ pc.base.B *
    ((((l + 2).choose 2 : ℕ) : ℝ) * ((l : ℝ) + 3) * (pc.P.coeff (l + 3) : ℝ))

/-- exponent vector of the added phase (variables `k₁, k₂, x, M, M'`). -/
def claimP_eq5_ep (i : Bool) (l : ℕ) : Fin 5 → ℕ :=
  if i then ![0, l + 3, l, 2, 0] else ![l + 3, 0, l, 2, 0]

def claimP_eq5_ccp (pc : PCtx) (h : ℕ) (i : Bool) (vv : ℤ) (v : Fin 5 → ℕ) : ℝ :=
  ∑ l ∈ range (pc.d + 1), if v = claimP_eq5_ep i l then claimP_eq5_cf pc h vv l else 0

theorem claimP_eq5_psi_poly (pc : PCtx) (hd : 3 ≤ pc.d) (h : ℕ) (i : Bool) (vv : ℤ)
    (k1 k2 x M M' : ℕ) :
    claimP_eq5_psi pc h i vv (k1, k2, x) M =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin 5 => range (3 * pc.d + 1)),
        claimP_eq5_ccp pc h i vv v *
          ∏ j, (((![(k1 : ℤ), (k2 : ℤ), (x : ℤ), (M : ℤ), (M' : ℤ)] j : ℤ)) : ℝ) ^ (v j) := by
  set F : (Fin 5 → ℕ) → ℝ := fun v =>
    ∏ j, (((![(k1 : ℤ), (k2 : ℤ), (x : ℤ), (M : ℤ), (M' : ℤ)] j : ℤ)) : ℝ) ^ (v j) with hF
  have hR : ∑ v ∈ Fintype.piFinset (fun _ : Fin 5 => range (3 * pc.d + 1)),
      claimP_eq5_ccp pc h i vv v * F v =
        ∑ l ∈ range (pc.d + 1), claimP_eq5_cf pc h vv l * F (claimP_eq5_ep i l) := by
    unfold claimP_eq5_ccp
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.mp hl
    have hb : ∀ j, claimP_eq5_ep i l j ≤ 3 * pc.d := by
      intro j; cases i <;> fin_cases j <;> simp [claimP_eq5_ep] <;> omega
    exact claimP_eq4_mono _ _ hb _ _
  rw [hR]
  unfold claimP_eq5_cf claimP_eq5_psi PCtx.base Ctx.q
  simp only
  rw [claimP_eq5_hasse_eval, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  cases i <;>
  · simp only [hF, Fin.prod_univ_five, claimP_eq5_ep, kOf, Bool.false_eq_true, if_false, if_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, pow_zero, Int.cast_natCast]
    push_cast
    ring

theorem claimP_eq5_box5 (pc : PCtx) (hd : 3 ≤ pc.d) (h : ℕ) (i : Bool) (vv : ℤ)
    (n n' : (pc.activeP → ℤ) × (pc.activeP → ℤ)) :
    ∑ ξ ∈ claimP_eq4_Xi pc, ∑ m ∈ pc.base.Mset, ∑ m' ∈ pc.base.Mset,
        Spec.e (claimP_eq4_Phi pc n ξ m - claimP_eq4_Phi pc n' ξ m' + claimP_eq5_psi pc h i vv ξ m) =
      ∑ w ∈ Fintype.piFinset (fun j : Fin 5 =>
          Ico (claimP_eq4_ba pc j) (claimP_eq4_ba pc j + ((claimP_eq4_bL pc j : ℕ) : ℤ))),
        Spec.e (∑ v ∈ Fintype.piFinset (fun _ : Fin 5 => range (3 * pc.d + 1)),
          (claimP_eq4_cc pc n n' v + claimP_eq5_ccp pc h i vv v) *
            ∏ j, (((w j : ℤ)) : ℝ) ^ (v j)) := by
  set F : (Fin 5 → ℤ) → ℂ := fun w => Spec.e (∑ v ∈ Fintype.piFinset
    (fun _ : Fin 5 => range (3 * pc.d + 1)),
      (claimP_eq4_cc pc n n' v + claimP_eq5_ccp pc h i vv v) * ∏ j, (((w j : ℤ)) : ℝ) ^ (v j))
    with hF
  rw [claimP_eq4_sum_pi5]
  simp only [claimP_eq4_ba, claimP_eq4_bL, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]
  have h1 : ∀ (k1 k2 x m m' : ℕ), Spec.e (claimP_eq4_Phi pc n (k1, k2, x) m -
      claimP_eq4_Phi pc n' (k1, k2, x) m' + claimP_eq5_psi pc h i vv (k1, k2, x) m)
      = F ![(k1 : ℤ), (k2 : ℤ), (x : ℤ), (m : ℤ), (m' : ℤ)] := by
    intro k1 k2 x m m'
    rw [hF, claimP_eq4_phase5, claimP_eq5_psi_poly pc hd h i vv k1 k2 x m m', ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  unfold claimP_eq4_Xi
  rw [Finset.sum_product]
  have hkb : pc.kbox = Ico pc.K (pc.K + pc.K) := by unfold PCtx.kbox; rw [two_mul]
  simp_rw [Finset.sum_product]
  simp_rw [h1]
  rw [hkb]
  rw [claimP_eq4_Ico_sum pc.K pc.K (fun z => ∑ b ∈ Ico pc.K (pc.K + pc.K), ∑ c ∈ range pc.xN,
    ∑ m ∈ pc.base.Mset, ∑ m' ∈ pc.base.Mset,
      F ![z, (b : ℤ), (c : ℤ), (m : ℤ), (m' : ℤ)])]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [claimP_eq4_Ico_sum pc.K pc.K (fun y => ∑ c ∈ range pc.xN,
    ∑ m ∈ pc.base.Mset, ∑ m' ∈ pc.base.Mset,
      F ![z, y, (c : ℤ), (m : ℤ), (m' : ℤ)])]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [claim_eq4_range_sum pc.xN (fun c => ∑ m ∈ pc.base.Mset, ∑ m' ∈ pc.base.Mset,
      F ![z, y, c, (m : ℤ), (m' : ℤ)])]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hM : pc.base.Mset = Icc (claimP_eq4_p0 pc) ⌊2 * pc.base.Xr ^ mu pc.base.d⌋₊ := rfl
  rw [hM]
  rw [claim_eq4_Icc_sum _ _ (fun m => ∑ m' ∈ Icc (claimP_eq4_p0 pc) ⌊2 * pc.base.Xr ^ mu pc.base.d⌋₊,
    F ![z, y, c, m, (m' : ℤ)])]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [claim_eq4_Icc_sum _ _ (fun m' => F ![z, y, c, m, m'])]

theorem claimP_eq5_ccp_at (pc : PCtx) (hd : 3 ≤ pc.d) (h : ℕ) (i : Bool) (vv : ℤ) :
    claimP_eq5_ccp pc h i vv (if i then ![0, pc.d, pc.d - 2 - 1, 2, 0]
      else ![pc.d, 0, pc.d - 2 - 1, 2, 0]) = claimP_eq5_cf pc h vv (pc.d - 3) := by
  unfold claimP_eq5_ccp
  rw [Finset.sum_eq_single (pc.d - 3)]
  · rw [if_pos]
    cases i <;> simp [claimP_eq5_ep] <;> omega
  · intro l _ hl
    rw [if_neg]
    intro h'
    have := congrFun h' 2
    cases i <;> simp [claimP_eq5_ep] at this <;> omega
  · intro h'; exfalso; apply h'; rw [Finset.mem_range]; omega


theorem claimP_eq5_Phi_zero (pc : PCtx) (ξ : ℕ × ℕ × ℕ) (M : ℕ) :
    claimP_eq4_Phi pc ((fun _ => 0), (fun _ => 0)) ξ M = 0 := by
  unfold claimP_eq4_Phi; simp

set_option maxHeartbeats 40000000 in
/-- the mode estimate of (5) at one scale (INT `claim_eq5_mode` on the box `(k₁, k₂, x, M, M')`,
the variable `M'` being a dummy). -/
theorem claimP_eq5_mode_pc (pc : PCtx) (hbc : 2 ≤ pc.b) (hdc : 3 ≤ pc.d)
    (hlead : 0 < pc.P.leadingCoeff) (hK1 : 1 ≤ pc.K) (u : ℝ) (hu : 0 < u)
    (hKu : pc.Xr ^ u ≤ pc.K) (C0 Kx : ℝ) (hC0 : 0 < C0) (hKx : 0 < Kx)
    (IB : ∀ (L : Fin 5 → ℕ) (a : Fin 5 → ℤ) (T : ℝ) (c : (Fin 5 → ℕ) → ℝ),
      2 ≤ T → (∀ i, C0 * T ^ Kx ≤ L i) → (∀ i, |(a i : ℝ)| ≤ 2 * L i) →
      (∏ i, (L i : ℝ)) / T ≤
        ‖∑ x ∈ Fintype.piFinset (fun i => Finset.Ico (a i) (a i + L i)),
            Spec.e (∑ v ∈ Fintype.piFinset (fun _ : Fin 5 => Finset.range (3 * pc.d + 1)),
              c v * ∏ i, ((x i : ℝ)) ^ (v i))‖ →
      ∀ v : Fin 5 → ℕ, (∀ i, v i ≤ 3 * pc.d) → v ≠ 0 →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C0 * T ^ Kx ∧
          dist1 (q * c v) ≤ C0 * T ^ Kx * ∏ i, ((L i : ℝ) ^ (v i))⁻¹)
    (hE : HaightOK pc.P.natDegree pc.pr.m pc.pr.E) (ha1 : lam pc.P.natDegree ≤ pc.pr.a0)
    (ha2 : pc.pr.a0 ≤ 2 * lam pc.P.natDegree) (hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd)
    (A : ℕ) (hcardA : pc.activeP.card ≤ A)
    (ha : 2 ≤ pc.Xr ^ (min (min (mu pc.d) u) (1 / 100) / 4 / Kx))
    (hb' : 2 * C0 + 3 ≤ pc.Xr ^ (3 * mu pc.d / 4))
    (he' : C0 ≤ pc.Xr ^ (3 * u / 4))
    (hw1 : 2 * ((A : ℝ) * pc.b * (2 ^ pc.d * (pc.P.leadingCoeff : ℝ))) ≤ pc.Xr ^ (298 / 1000 : ℝ))
    (hw2 : 2 * C0 * ((pc.b : ℝ) * (2 ^ pc.d * pc.d * (pc.P.leadingCoeff : ℝ)) +
      (A : ℝ) * pc.b * (2 ^ pc.d * (pc.P.leadingCoeff : ℝ))) ≤ pc.Xr ^ (355 / 10000 : ℝ))
    (hw3 : 8 * C0 < pc.Xr ^ (4 / 100 : ℝ))
    (n : (pc.activeP → ℤ) × (pc.activeP → ℤ))
    (hn : n ∈ claimP_eq4_S pc ⌊pc.Xr ^ (1 / 10 : ℝ)⌋₊) (h : ℕ) (hh : h < pc.H) (i : Bool)
    (vv : ℤ) (hv0 : vv ≠ 0) (hv : (|vv| : ℝ) ≤ pc.Xr ^ (0.01 : ℝ)) :
    ‖∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
        Spec.e (claimP_eq4_Phi pc n ξ M + claimP_eq5_psi pc h i vv ξ M)‖
      ≤ ((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card *
          pc.Xr ^ (-(min (min (mu pc.d) u) (1 / 100) / 4 / Kx)) := by
  set d := pc.d with hdd
  have hd3' : 3 ≤ d := hdc
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd3'
  have hdP : pc.P.natDegree = d := rfl
  have hlam0 : 0 < lam d := by unfold lam; positivity
  have hlam : lam d ≤ 1 / 3000 := by
    unfold lam; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hμ : 0 < mu d := by unfold mu lam; split_ifs <;> positivity
  have hμ1 : mu d ≤ 1 := by
    unfold mu lam; split_ifs
    · norm_num
    · rw [div_le_one (by positivity)]; nlinarith
  set m4 : ℝ := min (min (mu d) u) (1 / 100) / 4 with hm4
  have hm40 : 0 < m4 := by positivity
  have hm4μ : m4 ≤ mu d / 4 := by
    rw [hm4]; linarith [min_le_left (min (mu d) u) (1 / 100), min_le_left (mu d) u]
  have hm4u : m4 ≤ u / 4 := by
    rw [hm4]; linarith [min_le_left (min (mu d) u) (1 / 100), min_le_right (mu d) u]
  have hm4s : m4 ≤ 1 / 400 := by rw [hm4]; linarith [min_le_right (min (mu d) u) (1 / 100)]
  have hlead' : (0 : ℝ) < (pc.P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  have hlead1 : (1 : ℝ) ≤ (pc.P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  set X := pc.Xr with hXdef
  have hXb : X = (pc.b : ℝ) ^ pc.ν := rfl
  have hX1 : 1 ≤ X := pc.base.claim_eq4_Xr_ge_one hbc
  have hX0 : 0 < X := by linarith
  have hb1 : 1 ≤ pc.b := by omega
  have hbR : (2 : ℝ) ≤ pc.b := by exact_mod_cast hbc
  -- B
  set βB : ℝ := if d = 3 then 1 / 20 else 1 / 2 with hβB
  have hBdef : pc.base.B = Bex d pc.ν := rfl
  have hBle : (pc.base.B : ℝ) ≤ βB * pc.ν := by
    rw [hBdef]; unfold Bex
    by_cases h3 : d = 3
    · rw [if_pos h3, hβB, if_pos h3]
      exact (Nat.floor_le (by positivity)).trans (by norm_num)
    · rw [if_neg h3, hβB, if_neg h3]
      exact (Nat.floor_le (by positivity)).trans (by norm_num)
  have hBge : βB * pc.ν ≤ (pc.base.B : ℝ) + 1 := by
    rw [hBdef]; unfold Bex
    by_cases h3 : d = 3
    · rw [if_pos h3, hβB, if_pos h3]
      have := Nat.lt_floor_add_one ((0.05 : ℝ) * pc.ν)
      norm_num at this ⊢; linarith
    · rw [if_neg h3, hβB, if_neg h3]
      have := Nat.lt_floor_add_one ((0.5 : ℝ) * pc.ν)
      norm_num at this ⊢; linarith
  have hβB1 : βB ≤ 1 / 2 := by rw [hβB]; split_ifs <;> norm_num
  have hβB0 : 1 / 20 ≤ βB := by rw [hβB]; split_ifs <;> norm_num
  have hgap : 4 / 100 + m4 ≤ ((d : ℝ) - 3) + 2 * mu d - βB := by
    by_cases h3 : d = 3
    · have hmu3 : mu d = 0.05 := by unfold mu; rw [if_pos h3]
      rw [hβB, if_pos h3, hmu3, h3]; push_cast; linarith
    · have h4 : (4 : ℝ) ≤ d := by
        have : 4 ≤ d := by omega
        exact_mod_cast this
      rw [hβB, if_neg h3]; linarith
  -- the monomial
  set m : pc.activeP → ℤ := if i then n.2 else n.1 with hmdef
  have hmbox : m ∈ claimP_eq4_box ⌊X ^ (1 / 10 : ℝ)⌋₊ := by
    have := Finset.mem_product.mp hn
    rw [hmdef]; cases i
    · exact this.1
    · exact this.2
  set vs : Fin 5 → ℕ := if i then ![0, d, d - 2 - 1, 2, 0] else ![d, 0, d - 2 - 1, 2, 0] with hvsdef
  set n0 : (pc.activeP → ℤ) × (pc.activeP → ℤ) := ((fun _ => 0), (fun _ => 0)) with hn0
  have hccv : claimP_eq4_cc pc n n0 vs + claimP_eq5_ccp pc h i vv vs =
      claimP_eq4_A pc m (2, 1, d - 2 - 1) + claimP_eq5_cf pc h vv (d - 3) := by
    rw [hvsdef, claimP_eq5_ccp_at pc hdc h i vv, hmdef]
    cases i
    · simp only [Bool.false_eq_true, if_false]
      rw [claimP_eq4_cc_v1 pc n n0 2 1 le_rfl (by omega) hdc]
    · simp only [if_true]
      rw [claimP_eq4_cc_v2 pc n n0 2 1 le_rfl (by omega) hdc]
  have hprodv : (∏ j, ((claimP_eq4_bL pc j : ℝ) ^ (vs j))⁻¹) =
      ((pc.K : ℝ) ^ d)⁻¹ * (((pc.xN : ℝ) ^ (d - 2 - 1))⁻¹ * (((pc.base.Mset.card : ℝ)) ^ 2)⁻¹) := by
    rw [hvsdef, Fin.prod_univ_five]
    cases i <;>
    · simp only [claimP_eq4_bL, Bool.false_eq_true, if_false, if_true, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
        Matrix.head_cons, Matrix.tail_cons, pow_zero, inv_one, one_mul, mul_one]
      ring
  have hvs : ∀ j, vs j ≤ 3 * d := by
    intro j; rw [hvsdef]; cases i <;> fin_cases j <;> simp <;> omega
  have hvs0 : vs ≠ 0 := by
    intro h'; rw [hvsdef] at h'; have := congrFun h' 3
    cases i <;> simp at this
  -- the coefficient
  set θ := claimP_eq4_A pc m (2, 1, d - 2 - 1) + claimP_eq5_cf pc h vv (d - 3) with hθ
  set Cl : ℝ := 2 ^ d * (pc.P.leadingCoeff : ℝ) with hCl
  set Cm : ℝ := 2 ^ d * d * (pc.P.leadingCoeff : ℝ) with hCm
  -- weight part
  have hWt : |claimP_eq4_A pc m (2, 1, d - 2 - 1)| ≤ A * pc.b * Cl * X ^ (-(798 / 1000 : ℝ)) := by
    have hAe : claimP_eq4_A pc m (2, 1, d - 2 - 1) = claimP_eq4_g pc m 2 1 *
        (((d.choose 3 : ℕ) : ℝ) * (pc.P.leadingCoeff : ℝ)) := by
      unfold claimP_eq4_A
      simp only
      have e : d - 2 - 1 + (2 + 1) = d := by omega
      rw [e, Polynomial.leadingCoeff, hdP]
    have hnb : ∀ τ : pc.activeP, |(m τ : ℝ)| ≤ X ^ (1 / 10 : ℝ) := by
      intro τ
      have h' := claimP_eq4_mem_box hmbox τ
      have h'' : |m τ| ≤ (⌊X ^ (1 / 10 : ℝ)⌋₊ : ℤ) := abs_le.mpr ⟨h'.1, h'.2⟩
      have h3 : |(m τ : ℝ)| ≤ (⌊X ^ (1 / 10 : ℝ)⌋₊ : ℝ) := by exact_mod_cast h''
      exact h3.trans (Nat.floor_le (Real.rpow_nonneg hX0.le _))
    have hgup := claimP_eq4_g_upper pc hbc m 2 1 ((898 / 1000 : ℝ) * pc.ν - 1) (X ^ (1 / 10 : ℝ))
      (fun τ h1 h2 => claimP_eq5_D21 pc pc.t hE ha1 ha2 hB hdc τ h1 h2) hnb
    have hbpow : (pc.b : ℝ) ^ (-((898 / 1000 : ℝ) * pc.ν - 1)) = pc.b * X ^ (-(898 / 1000 : ℝ)) := by
      rw [show -((898 / 1000 : ℝ) * pc.ν - 1) = 1 + (pc.ν : ℝ) * (-(898 / 1000 : ℝ)) by ring,
        Real.rpow_add (by linarith), Real.rpow_one, Real.rpow_mul (by linarith), Real.rpow_natCast]
      rfl
    rw [hbpow] at hgup
    have hcardR : (pc.activeP.card : ℝ) ≤ A := by exact_mod_cast hcardA
    have hg2 : |claimP_eq4_g pc m 2 1| ≤ A * pc.b * X ^ (-(798 / 1000 : ℝ)) := by
      refine hgup.trans ?_
      have e : X ^ (1 / 10 : ℝ) * (pc.b * X ^ (-(898 / 1000 : ℝ))) = pc.b * X ^ (-(798 / 1000 : ℝ)) := by
        rw [mul_left_comm, ← Real.rpow_add hX0]; norm_num
      calc (pc.activeP.card : ℝ) * X ^ (1 / 10 : ℝ) * (pc.b * X ^ (-(898 / 1000 : ℝ)))
          = (pc.activeP.card : ℝ) * (pc.b * X ^ (-(798 / 1000 : ℝ))) := by rw [mul_assoc, e]
        _ ≤ A * (pc.b * X ^ (-(798 / 1000 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcardR (by positivity)
        _ = _ := by ring
    have hch : ((d.choose 3 : ℕ) : ℝ) ≤ 2 ^ d := by exact_mod_cast Nat.choose_le_two_pow d 3
    rw [hAe, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((d.choose 3 : ℕ) : ℝ) *
      (pc.P.leadingCoeff : ℝ))]
    calc |claimP_eq4_g pc m 2 1| * (((d.choose 3 : ℕ) : ℝ) * (pc.P.leadingCoeff : ℝ))
        ≤ (A * pc.b * X ^ (-(798 / 1000 : ℝ))) * Cl := by
          apply mul_le_mul hg2 _ (by positivity) (by positivity)
          rw [hCl]; exact mul_le_mul_of_nonneg_right hch hlead'.le
      _ = A * pc.b * Cl * X ^ (-(798 / 1000 : ℝ)) := by ring
  -- main part
  have hcfe : claimP_eq5_cf pc h vv (d - 3) = (vv : ℝ) * (pc.b : ℝ) ^ (2 * pc.bd.a h) /
      (pc.b : ℝ) ^ pc.base.B * ((((d - 1).choose 2 : ℕ) : ℝ) * (d : ℝ) * (pc.P.leadingCoeff : ℝ)) := by
    unfold claimP_eq5_cf
    have e1 : d - 3 + 2 = d - 1 := by omega
    have e2 : d - 3 + 3 = d := by omega
    have e3 : ((d - 3 : ℕ) : ℝ) + 3 = d := by
      rw [Nat.cast_sub hd3']; ring
    rw [e1, e2, e3, Polynomial.leadingCoeff, hdP]
  have hBa : (pc.bd.a h : ℝ) ≤ 3 * lam d * pc.ν :=
    claimP_eq5_a_le pc.P pc.pr pc.ν pc.t pc.bd hE ha1 ha2 hB h hh
  have hb2a1 : (1 : ℝ) ≤ (pc.b : ℝ) ^ (2 * pc.bd.a h) := one_le_pow₀ (by linarith)
  have hb2a2 : (pc.b : ℝ) ^ (2 * pc.bd.a h) ≤ X ^ (2 / 1000 : ℝ) :=
    claim_eq5_powle pc.b pc.ν (2 * pc.bd.a h) hb1 (2 / 1000) (by push_cast; nlinarith)
  have hbB1 : (pc.b : ℝ) ^ pc.base.B ≤ X ^ βB := claim_eq5_powle pc.b pc.ν pc.base.B hb1 βB hBle
  have hbB2 : X ^ βB ≤ pc.b * (pc.b : ℝ) ^ pc.base.B := by
    have := claim_eq5_powge pc.b pc.ν (pc.base.B + 1) hb1 βB (by push_cast; linarith)
    rw [pow_succ] at this
    change X ^ βB ≤ _ at this
    linarith [mul_comm (pc.b : ℝ) ((pc.b : ℝ) ^ pc.base.B)]
  have hbBpos : 0 < (pc.b : ℝ) ^ pc.base.B := by positivity
  have hv1 : (1 : ℝ) ≤ |(vv : ℝ)| := by
    have : (1 : ℤ) ≤ |vv| := Int.one_le_abs hv0
    exact_mod_cast this
  have hCd1 : (1 : ℝ) ≤ (((d - 1).choose 2 : ℕ) : ℝ) * (d : ℝ) * (pc.P.leadingCoeff : ℝ) := by
    have hc : (1 : ℝ) ≤ (((d - 1).choose 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have : (1 : ℝ) ≤ (((d - 1).choose 2 : ℕ) : ℝ) * (d : ℝ) := by nlinarith
    nlinarith
  have hCd2 : (((d - 1).choose 2 : ℕ) : ℝ) * (d : ℝ) * (pc.P.leadingCoeff : ℝ) ≤ Cm := by
    have hc : (((d - 1).choose 2 : ℕ) : ℝ) ≤ 2 ^ d := by
      have := Nat.choose_le_two_pow (d - 1) 2
      have h2 : 2 ^ (d - 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this.trans h2
    rw [hCm]
    have : (0 : ℝ) ≤ d := by positivity
    have := mul_le_mul_of_nonneg_right hc this
    exact mul_le_mul_of_nonneg_right this hlead'.le
  have hXβ : 0 < X ^ βB := Real.rpow_pos_of_pos hX0 _
  have hcf_lo : X ^ (-βB) ≤ |claimP_eq5_cf pc h vv (d - 3)| := by
    rw [hcfe, abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (pc.b : ℝ) ^ (2 * pc.bd.a h)),
      abs_of_pos hbBpos, abs_of_pos (by linarith : (0 : ℝ) < (((d - 1).choose 2 : ℕ) : ℝ) * (d : ℝ) *
        (pc.P.leadingCoeff : ℝ)), Real.rpow_neg hX0.le]
    have h1 : (X ^ βB)⁻¹ ≤ ((pc.b : ℝ) ^ pc.base.B)⁻¹ := inv_anti₀ hbBpos hbB1
    have h2 : ((pc.b : ℝ) ^ pc.base.B)⁻¹ ≤ |(vv : ℝ)| * (pc.b : ℝ) ^ (2 * pc.bd.a h) /
        (pc.b : ℝ) ^ pc.base.B := by
      rw [div_eq_mul_inv]
      have : (1 : ℝ) ≤ |(vv : ℝ)| * (pc.b : ℝ) ^ (2 * pc.bd.a h) := by nlinarith
      have hi : 0 < ((pc.b : ℝ) ^ pc.base.B)⁻¹ := inv_pos.mpr hbBpos
      nlinarith
    have h3 : 0 ≤ |(vv : ℝ)| * (pc.b : ℝ) ^ (2 * pc.bd.a h) / (pc.b : ℝ) ^ pc.base.B := by positivity
    nlinarith
  have hcf_hi : |claimP_eq5_cf pc h vv (d - 3)| ≤ pc.b * Cm * X ^ (-(38 / 1000 : ℝ)) := by
    rw [hcfe, abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (pc.b : ℝ) ^ (2 * pc.bd.a h)),
      abs_of_pos hbBpos, abs_of_pos (by linarith : (0 : ℝ) < (((d - 1).choose 2 : ℕ) : ℝ) * (d : ℝ) *
        (pc.P.leadingCoeff : ℝ))]
    have hinvB : ((pc.b : ℝ) ^ pc.base.B)⁻¹ ≤ pc.b * X ^ (-βB) := by
      rw [Real.rpow_neg hX0.le]
      rw [inv_le_iff_one_le_mul₀ hbBpos]
      have : X ^ βB * (X ^ βB)⁻¹ = 1 := mul_inv_cancel₀ hXβ.ne'
      nlinarith [inv_pos.mpr hXβ]
    have hβ' : X ^ (-βB) ≤ X ^ (-(1 / 20 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    calc |(vv : ℝ)| * (pc.b : ℝ) ^ (2 * pc.bd.a h) / (pc.b : ℝ) ^ pc.base.B *
          ((((d - 1).choose 2 : ℕ) : ℝ) * (d : ℝ) * (pc.P.leadingCoeff : ℝ))
        = |(vv : ℝ)| * (pc.b : ℝ) ^ (2 * pc.bd.a h) * ((pc.b : ℝ) ^ pc.base.B)⁻¹ *
          ((((d - 1).choose 2 : ℕ) : ℝ) * (d : ℝ) * (pc.P.leadingCoeff : ℝ)) := by
          rw [div_eq_mul_inv]
      _ ≤ X ^ (0.01 : ℝ) * X ^ (2 / 1000 : ℝ) * (pc.b * X ^ (-(1 / 20 : ℝ))) * Cm := by
          apply mul_le_mul _ hCd2 (by linarith) (by positivity)
          apply mul_le_mul _ (hinvB.trans (mul_le_mul_of_nonneg_left hβ' (by linarith)))
            (by positivity) (by positivity)
          exact mul_le_mul hv hb2a2 (by positivity) (by positivity)
      _ = pc.b * Cm * (X ^ (0.01 : ℝ) * X ^ (2 / 1000 : ℝ) * X ^ (-(1 / 20 : ℝ))) := by ring
      _ = pc.b * Cm * X ^ (-(38 / 1000 : ℝ)) := by
          rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; norm_num
  have hXm798 : X ^ (-(798 / 1000 : ℝ)) = X ^ (-(1 / 2 : ℝ)) * X ^ (-(298 / 1000 : ℝ)) := by
    rw [← Real.rpow_add hX0]; norm_num
  have hX298 : 0 < X ^ (298 / 1000 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hWt2 : (A : ℝ) * pc.b * Cl * X ^ (-(798 / 1000 : ℝ)) ≤ X ^ (-βB) / 2 := by
    have h1 : X ^ (-(1 / 2 : ℝ)) ≤ X ^ (-βB) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h2 : (A : ℝ) * pc.b * Cl * X ^ (-(298 / 1000 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg hX0.le, ← div_eq_mul_inv, div_le_iff₀ hX298]
      linarith [hw1]
    rw [hXm798]
    have h0 : 0 ≤ X ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hX0.le _
    calc (A : ℝ) * pc.b * Cl * (X ^ (-(1 / 2 : ℝ)) * X ^ (-(298 / 1000 : ℝ)))
        = X ^ (-(1 / 2 : ℝ)) * ((A : ℝ) * pc.b * Cl * X ^ (-(298 / 1000 : ℝ))) := by ring
      _ ≤ X ^ (-βB) * (1 / 2) := mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg hX0.le _)
      _ = X ^ (-βB) / 2 := by ring
  have hθlo : X ^ (-βB) / 2 ≤ |θ| := by
    have := abs_sub_abs_le_abs_add (claimP_eq5_cf pc h vv (d - 3)) (claimP_eq4_A pc m (2, 1, d - 2 - 1))
    have e : claimP_eq5_cf pc h vv (d - 3) + claimP_eq4_A pc m (2, 1, d - 2 - 1) = θ := by
      rw [hθ]; ring
    rw [e] at this
    linarith
  have hθhi : |θ| ≤ (pc.b * Cm + A * pc.b * Cl) * X ^ (-(38 / 1000 : ℝ)) := by
    have h1 : X ^ (-(798 / 1000 : ℝ)) ≤ X ^ (-(38 / 1000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have h2 := abs_add_le (claimP_eq4_A pc m (2, 1, d - 2 - 1)) (claimP_eq5_cf pc h vv (d - 3))
    rw [← hθ] at h2
    have h3 : (A : ℝ) * pc.b * Cl * X ^ (-(798 / 1000 : ℝ)) ≤ A * pc.b * Cl * X ^ (-(38 / 1000 : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  -- the box data
  set y := X ^ mu d with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hX1 hμ.le
  have hyb : 2 * C0 + 3 ≤ X ^ (3 * mu d / 4) := hb'
  have hy34 : X ^ (3 * mu d / 4) ≤ y := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  set L1 := pc.base.Mset.card with hL1
  have hMX : pc.base.Xr = X := rfl
  have hL1y' : y - 1 ≤ (L1 : ℝ) := by
    rw [hL1]
    unfold Ctx.Mset
    rw [Nat.card_Icc]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ pc.base.Xr ^ mu pc.base.d by
      rw [hMX]; positivity)
    have hfloor := Nat.lt_floor_add_one (2 * pc.base.Xr ^ mu pc.base.d)
    have hle : ⌈pc.base.Xr ^ mu pc.base.d⌉₊ ≤ ⌊2 * pc.base.Xr ^ mu pc.base.d⌋₊ + 1 := by
      have := pc.base.claim_eq4_Mset_nonempty hbc
      unfold Ctx.Mset at this
      rw [Finset.nonempty_Icc] at this; omega
    rw [Nat.cast_sub hle]
    push_cast
    have : pc.base.Xr ^ mu pc.base.d = y := rfl
    rw [this] at hceil hfloor ⊢
    linarith
  have hy3 : 3 ≤ y := by linarith
  have hL1y : y / 2 ≤ (L1 : ℝ) := by linarith
  set p0 := claimP_eq4_p0 pc with hp0
  have hp0L : (p0 : ℝ) ≤ 2 * L1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
    have e : (p0 : ℝ) = (⌈y⌉₊ : ℝ) := rfl
    linarith
  set T := X ^ (m4 / Kx) with hT
  have hT2 : 2 ≤ T := ha
  have hTK : T ^ Kx = X ^ m4 := by
    rw [hT, ← Real.rpow_mul hX0.le, div_mul_cancel₀ _ hKx.ne']
  have hXm4 : X ^ m4 ≤ X ^ (mu d / 4) := Real.rpow_le_rpow_of_exponent_le hX1 hm4μ
  have hCTy : C0 * T ^ Kx ≤ y / 2 := by
    rw [hTK]
    have e : y = X ^ (mu d / 4) * X ^ (3 * mu d / 4) := by
      rw [hy, ← Real.rpow_add hX0]; ring_nf
    have hq : 0 ≤ X ^ (mu d / 4) := Real.rpow_nonneg hX0.le _
    nlinarith
  have hyX : y ≤ X := by
    calc y = X ^ mu d := rfl
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hμ1
      _ = X := Real.rpow_one X
  have hXn : X ≤ (pc.xN : ℝ) := by
    have : X = (pc.Xn : ℝ) := by rw [hXb]; unfold PCtx.Xn; push_cast; rfl
    rw [this]; unfold PCtx.xN; push_cast
    have : (0 : ℝ) ≤ pc.Xn := Nat.cast_nonneg _
    nlinarith
  have hCTK : C0 * T ^ Kx ≤ pc.K := by
    rw [hTK]
    have h1 : X ^ m4 ≤ X ^ (u / 4) := Real.rpow_le_rpow_of_exponent_le hX1 hm4u
    have e : X ^ u = X ^ (3 * u / 4) * X ^ (u / 4) := by
      rw [← Real.rpow_add hX0]; ring_nf
    have h2 : 0 ≤ X ^ m4 := Real.rpow_nonneg hX0.le _
    have h3 : C0 * X ^ m4 ≤ X ^ (3 * u / 4) * X ^ (u / 4) :=
      mul_le_mul he' h1 h2 (Real.rpow_nonneg hX0.le _)
    linarith
  have hCTL1 : C0 * T ^ Kx ≤ L1 := by linarith
  have hCTL0 : C0 * T ^ Kx ≤ (pc.xN : ℝ) := by linarith
  -- the contradiction
  by_contra hcon
  push_neg at hcon
  set S := ∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
        Spec.e (claimP_eq4_Phi pc n ξ M + claimP_eq5_psi pc h i vv ξ M) with hSdef
  have hL1pos : (0 : ℝ) < L1 := by linarith
  have hKpos : (0 : ℝ) < pc.K := by exact_mod_cast hK1
  have hxNpos : (0 : ℝ) < pc.xN := by linarith
  have hcardXi : ((claimP_eq4_Xi pc).card : ℝ) = (pc.K : ℝ) * ((pc.K : ℝ) * (pc.xN : ℝ)) := by
    unfold claimP_eq4_Xi
    rw [Finset.card_product, Finset.card_product, claimP_eq4_kbox_card, Finset.card_range]
    push_cast; ring
  have hS5 : ∑ ξ ∈ claimP_eq4_Xi pc, ∑ m ∈ pc.base.Mset, ∑ m' ∈ pc.base.Mset,
      Spec.e (claimP_eq4_Phi pc n ξ m - claimP_eq4_Phi pc n0 ξ m' + claimP_eq5_psi pc h i vv ξ m)
      = (L1 : ℂ) * S := by
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    simp only [hn0, claimP_eq5_Phi_zero, sub_zero]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hS : (∏ j, ((claimP_eq4_bL pc j : ℕ) : ℝ)) / T ≤
      ‖∑ ξ ∈ claimP_eq4_Xi pc, ∑ m ∈ pc.base.Mset, ∑ m' ∈ pc.base.Mset,
        Spec.e (claimP_eq4_Phi pc n ξ m - claimP_eq4_Phi pc n0 ξ m' +
          claimP_eq5_psi pc h i vv ξ m)‖ := by
    rw [hS5, norm_mul, Complex.norm_natCast, Fin.prod_univ_five]
    simp only [claimP_eq4_bL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    have hTi : T⁻¹ = X ^ (-(m4 / Kx)) := by rw [hT, Real.rpow_neg hX0.le]
    rw [div_eq_mul_inv, hTi]
    rw [hcardXi] at hcon
    have := mul_lt_mul_of_pos_left hcon hL1pos
    nlinarith
  rw [claimP_eq5_box5 pc hdc h i vv n n0] at hS
  obtain ⟨q, hq1, hqb, hqd⟩ := IB (claimP_eq4_bL pc) (claimP_eq4_ba pc) T
    (fun v => claimP_eq4_cc pc n n0 v + claimP_eq5_ccp pc h i vv v) hT2
    (by intro j; fin_cases j <;> simp [claimP_eq4_bL] <;> linarith)
    (by
      intro j; fin_cases j <;> simp [claimP_eq4_ba, claimP_eq4_bL] <;> first | linarith | exact hp0L)
    hS vs hvs hvs0
  rw [hccv, hprodv] at hqd
  -- |q θ| ≤ 1/2
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqb' : (q : ℝ) ≤ C0 * X ^ m4 := by rw [hTK] at hqb; exact hqb
  have hX355 : 0 < X ^ (355 / 10000 : ℝ) := Real.rpow_pos_of_pos hX0 _
  have hqθ : |(q : ℝ) * θ| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < q)]
    have hm4' : X ^ m4 ≤ X ^ (25 / 10000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hprod : X ^ (25 / 10000 : ℝ) * X ^ (-(38 / 1000 : ℝ)) = (X ^ (355 / 10000 : ℝ))⁻¹ := by
      rw [← Real.rpow_add hX0, ← Real.rpow_neg hX0.le]; norm_num
    have hK0 : 0 ≤ (pc.b * Cm + A * pc.b * Cl : ℝ) := by positivity
    calc (q : ℝ) * |θ| ≤ (C0 * X ^ (25 / 10000 : ℝ)) * ((pc.b * Cm + A * pc.b * Cl) *
          X ^ (-(38 / 1000 : ℝ))) :=
          mul_le_mul (hqb'.trans (mul_le_mul_of_nonneg_left hm4' hC0.le)) hθhi (abs_nonneg _)
            (by positivity)
      _ = C0 * (pc.b * Cm + A * pc.b * Cl) * (X ^ (25 / 10000 : ℝ) * X ^ (-(38 / 1000 : ℝ))) := by
          ring
      _ = C0 * (pc.b * Cm + A * pc.b * Cl) / X ^ (355 / 10000 : ℝ) := by rw [hprod]; ring
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hX355 (by norm_num)]
          rw [hCm, hCl] at *
          nlinarith [hw2]
  have hqd2 : |(q : ℝ) * θ| ≤ C0 * T ^ Kx * (((pc.K : ℝ) ^ d)⁻¹ *
      (((pc.xN : ℝ) ^ (d - 2 - 1))⁻¹ * ((L1 : ℝ) ^ 2)⁻¹)) := by
    have h' := ib_dist1_eq_abs ((q : ℝ) * θ) hqθ
    rw [← h']
    exact hqd
  have hθq : |θ| ≤ |(q : ℝ) * θ| := by
    rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < q)]
    nlinarith [abs_nonneg θ]
  -- the bound on the right
  have hK' : ((pc.K : ℝ) ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hK1))
  have hs3 : ((d - 2 - 1 : ℕ) : ℝ) = (d : ℝ) - 3 := by
    rw [show d - 2 - 1 = d - 3 by omega, Nat.cast_sub hd3']; norm_num
  have hxs : ((pc.xN : ℝ) ^ (d - 2 - 1))⁻¹ ≤ X ^ (-((d : ℝ) - 3)) := by
    rw [← hs3, Real.rpow_neg hX0.le, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hX0.le hXn _)
  have hL2 : ((L1 : ℝ) ^ 2)⁻¹ ≤ 4 * X ^ (-(2 * mu d)) := by
    have hy2 : y ^ 2 / 4 ≤ (L1 : ℝ) ^ 2 := by nlinarith
    have hyy : y ^ 2 = X ^ (2 * mu d) := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num; ring_nf
    rw [Real.rpow_neg hX0.le, ← hyy]
    have hy0 : 0 < y ^ 2 / 4 := by positivity
    calc ((L1 : ℝ) ^ 2)⁻¹ ≤ (y ^ 2 / 4)⁻¹ := inv_anti₀ hy0 hy2
      _ = 4 * (y ^ 2)⁻¹ := by field_simp
  have hRHS : C0 * T ^ Kx * (((pc.K : ℝ) ^ d)⁻¹ * (((pc.xN : ℝ) ^ (d - 2 - 1))⁻¹ *
      ((L1 : ℝ) ^ 2)⁻¹)) ≤ 4 * C0 * X ^ (m4 - ((d : ℝ) - 3) - 2 * mu d) := by
    rw [hTK]
    have e : X ^ (m4 - ((d : ℝ) - 3) - 2 * mu d) =
        X ^ m4 * X ^ (-((d : ℝ) - 3)) * X ^ (-(2 * mu d)) := by
      rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; ring_nf
    rw [e]
    have h0 : 0 ≤ ((pc.xN : ℝ) ^ (d - 2 - 1))⁻¹ * ((L1 : ℝ) ^ 2)⁻¹ :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
        (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
    have h1 : ((pc.K : ℝ) ^ d)⁻¹ * (((pc.xN : ℝ) ^ (d - 2 - 1))⁻¹ * ((L1 : ℝ) ^ 2)⁻¹)
        ≤ X ^ (-((d : ℝ) - 3)) * (4 * X ^ (-(2 * mu d))) := by
      calc ((pc.K : ℝ) ^ d)⁻¹ * (((pc.xN : ℝ) ^ (d - 2 - 1))⁻¹ * ((L1 : ℝ) ^ 2)⁻¹)
          ≤ 1 * (((pc.xN : ℝ) ^ (d - 2 - 1))⁻¹ * ((L1 : ℝ) ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_right hK' h0
        _ ≤ 1 * (X ^ (-((d : ℝ) - 3)) * (4 * X ^ (-(2 * mu d)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hxs hL2
              (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
              (Real.rpow_nonneg hX0.le _)) zero_le_one
        _ = _ := one_mul _
    have hC4 : 0 ≤ C0 * X ^ m4 := mul_nonneg hC0.le (Real.rpow_nonneg hX0.le _)
    calc C0 * X ^ m4 * (((pc.K : ℝ) ^ d)⁻¹ * (((pc.xN : ℝ) ^ (d - 2 - 1))⁻¹ * ((L1 : ℝ) ^ 2)⁻¹))
        ≤ C0 * X ^ m4 * (X ^ (-((d : ℝ) - 3)) * (4 * X ^ (-(2 * mu d)))) :=
          mul_le_mul_of_nonneg_left h1 hC4
      _ = _ := by ring
  have hfin : 4 * C0 * X ^ (m4 - ((d : ℝ) - 3) - 2 * mu d) < X ^ (-βB) / 2 := by
    have e : X ^ (-βB) = X ^ (m4 - ((d : ℝ) - 3) - 2 * mu d) *
        X ^ (((d : ℝ) - 3) + 2 * mu d - βB - m4) := by
      rw [← Real.rpow_add hX0]; ring_nf
    have h1 : X ^ (4 / 100 : ℝ) ≤ X ^ (((d : ℝ) - 3) + 2 * mu d - βB - m4) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h0 : 0 < X ^ (m4 - ((d : ℝ) - 3) - 2 * mu d) := Real.rpow_pos_of_pos hX0 _
    rw [e]
    nlinarith
  linarith [hθlo, hθq, hqd2, hRHS, hfin]

set_option maxHeartbeats 4000000 in
/-- SUB-LEMMA (PR l.42, INT (5) via (3) = `H4.inverse_box` on the box `(x, M, k₁, k₂)`): every
truncated pair mode, plus the added phase, has a fixed power saving. -/
theorem claimP_eq5_mode (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (u : ℝ) (hu : 0 < u) :
    ∃ τ0 : ℝ, 0 < τ0 ∧ ∀ pp : PPrm, HaightOK P.natDegree pp.m pp.E →
      (∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ pp.a0 s ∧ pp.a0 s ≤ 2 * lam P.natDegree) →
      1 ≤ pp.k → ∀ (bands : ℕ → ℕ → Bands) (ν1 : ℕ),
      (∀ ν, ν1 ≤ ν → ∀ K, Kok b u ν K → BandsOKP P (pp.at b ν K) ν (tv b ν K) (bands ν K)) →
      ∃ νm : ℕ, ∀ ν, νm ≤ ν → ∀ K, Kok b u ν K →
        ∀ n ∈ claimP_eq4_S (claimP_eq4_pc b P pp bands ν K)
            ⌊(claimP_eq4_pc b P pp bands ν K).Xr ^ (1 / 10 : ℝ)⌋₊,
        ∀ h < (claimP_eq4_pc b P pp bands ν K).H, ∀ i : Bool, ∀ v : ℤ, v ≠ 0 →
        (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
        ‖∑ ξ ∈ claimP_eq4_Xi (claimP_eq4_pc b P pp bands ν K),
            ∑ M ∈ (claimP_eq4_pc b P pp bands ν K).base.Mset,
              Spec.e (claimP_eq4_Phi (claimP_eq4_pc b P pp bands ν K) n ξ M +
                claimP_eq5_psi (claimP_eq4_pc b P pp bands ν K) h i v ξ M)‖
          ≤ ((claimP_eq4_Xi (claimP_eq4_pc b P pp bands ν K)).card : ℝ) *
              (claimP_eq4_pc b P pp bands ν K).base.Mset.card * ((b : ℝ) ^ ν) ^ (-τ0) := by
  obtain ⟨C0, Kx, hC0, hKx, IB⟩ := inverse_box 5 (3 * P.natDegree) 2 (by norm_num)
  have hd3 : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
  have hμ : 0 < mu P.natDegree := by unfold mu lam; split_ifs <;> positivity
  set m4 : ℝ := min (min (mu P.natDegree) u) (1 / 100) / 4 with hm4
  have hm40 : 0 < m4 := by positivity
  refine ⟨m4 / Kx, by positivity, ?_⟩
  intro pp hE ha hk bands ν1 hbands
  have hlead' : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  obtain ⟨Cρ, hCρ, Hc⟩ := claimP_eq4_count b hb P hd u hu pp.m pp.E hE pp.a0 ha pp.CP
  obtain ⟨ν2, hcnt⟩ := Hc pp.k hk pp.η1 pp.χ ν1 bands hbands
  have hm1 : 1 ≤ pp.m := hE.1
  have hlam0 : 0 < lam P.natDegree := by unfold lam; positivity
  set Δ0 : ℝ := 2 * lam P.natDegree / (pp.m : ℝ) ^ pp.k with hΔ0def
  have hΔ0 : 0 < Δ0 := by
    have : (1 : ℝ) ≤ (pp.m : ℝ) := by exact_mod_cast hm1
    positivity
  have hΔpc : ∀ ν K, (claimP_eq4_pc b P pp bands ν K).base.Δ = Δ0 := fun ν K => rfl
  set A : ℕ := ⌈Cρ / (20 * Δ0)⌉₊ with hA
  have hcard : ∀ ν, ν2 ≤ ν → ∀ K, Kok b u ν K →
      (claimP_eq4_pc b P pp bands ν K).activeP.card ≤ A := by
    intro ν hν K hK
    have hsum := hcnt ν hν K hK
    set pc := claimP_eq4_pc b P pp bands ν K
    have hlow := Finset.card_nsmul_le_sum pc.activeP
      (fun τ => 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ) (20 * Δ0) (fun τ hτ => by
        have := (pc.base.claim_eq4_mem_slots (Finset.mem_filter.mp hτ).1).1
        have h2 : (2 : ℝ) ≤ τ.1 := by exact_mod_cast this
        have h3 : (0 : ℝ) ≤ τ.2.1 := Nat.cast_nonneg _
        show 20 * Δ0 ≤ 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ
        rw [hΔpc]; nlinarith)
    rw [nsmul_eq_mul] at hlow
    have hp : (1 / 10 : ℝ) ^ pp.k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc : (pc.activeP.card : ℝ) ≤ Cρ / (20 * Δ0) := by
      rw [le_div_iff₀ (by positivity)]
      change (pc.activeP.card : ℝ) * (20 * Δ0) ≤ ∑ τ ∈ pc.activeP, 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ at hlow
      have : ∑ τ ∈ pc.activeP, 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ ≤ Cρ * (1 / 10 : ℝ) ^ pp.k := hsum
      nlinarith
    exact_mod_cast hc.trans (Nat.le_ceil _)
  set Cl : ℝ := 2 ^ P.natDegree * (P.leadingCoeff : ℝ)
  set Cm : ℝ := 2 ^ P.natDegree * P.natDegree * (P.leadingCoeff : ℝ)
  obtain ⟨νa, ha'⟩ := claim_eq4_eventually_large b hb (m4 / Kx) 2 (by positivity)
  obtain ⟨νb, hb'⟩ := claim_eq4_eventually_large b hb (3 * mu P.natDegree / 4) (2 * C0 + 3)
    (by positivity)
  obtain ⟨νe, he'⟩ := claim_eq4_eventually_large b hb (3 * u / 4) C0 (by positivity)
  obtain ⟨νw1, hw1⟩ := claim_eq4_eventually_large b hb (298 / 1000)
    (2 * ((A : ℝ) * b * Cl)) (by norm_num)
  obtain ⟨νw2, hw2⟩ := claim_eq4_eventually_large b hb (355 / 10000)
    (2 * C0 * ((b : ℝ) * Cm + (A : ℝ) * b * Cl)) (by norm_num)
  obtain ⟨νw3, hw3⟩ := claim_eq4_eventually_large b hb (4 / 100) (8 * C0 + 1) (by norm_num)
  refine ⟨max (max (max ν1 ν2) (max νa νb)) (max (max νe νw1) (max (max νw2 νw3) 1)),
    fun ν hν K hK => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνa : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνe : νe ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hν
  have hνw1 : νw1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hν
  have hνw2 : νw2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hν
  have hνw3 : νw3 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hν
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  intro n hn h hh i v hv0 hv
  let pc := claimP_eq4_pc b P pp bands ν K
  have hK1 : 1 ≤ pc.K := Kok_one_le hb hu hK
  have hKu : pc.Xr ^ u ≤ pc.K := hK.1
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone hK1 hK.2
  have hapc := ha (tv b ν K) ht0 ht2
  have hw3' : 8 * C0 < ((b : ℝ) ^ ν) ^ (4 / 100 : ℝ) := by linarith [hw3 ν hνw3]
  exact claimP_eq5_mode_pc pc hb hd hlead hK1 u hu hKu C0 Kx hC0 hKx IB hE hapc.1 hapc.2
    (hbands ν hν1 K hK) A (hcard ν hν2 K hK) (ha' ν hνa) (hb' ν hνb) (he' ν hνe) (hw1 ν hνw1)
    (hw2 ν hνw2) hw3' n hn h hh i v hv0 hv



/-! ## The per-scale reduction to single modes -/

theorem claimP_eq5_Wpair (pc : PCtx) (hb : 2 ≤ pc.b) (hσ : ∀ τ, claimP_eq4_sg pc 1 τ ≤ 1 / 2)
    (N : ℕ) (k1 k2 : ℕ) (x : ℤ) (M : ℕ) :
    ‖((pc.W 1 x M k1 k2 : ℝ) : ℂ) -
        (∑ n ∈ claimP_eq4_box N, (claimP_eq4_c (claimP_eq4_sg pc 1) n : ℂ) *
          Spec.e (∑ τ, (n τ : ℝ) * claimP_eq4_ph pc k1 x M τ)) *
        (∑ n ∈ claimP_eq4_box N, (claimP_eq4_c (claimP_eq4_sg pc 1) n : ℂ) *
          Spec.e (∑ τ, (n τ : ℝ) * claimP_eq4_ph pc k2 x M τ))‖
      ≤ 2 * claimP_eq4_mass (claimP_eq4_sg pc 1) *
        (claimP_eq4_mass (claimP_eq4_sg pc 1) - claimP_eq4_tmass (claimP_eq4_sg pc 1) N) := by
  set σ := claimP_eq4_sg pc 1 with hσdef
  have hσ0 : ∀ τ, 0 < σ τ := claimP_eq4_sg_pos pc hb 1 one_pos
  set mass := claimP_eq4_mass σ
  set tm := claimP_eq4_tmass σ N
  have htm_le : tm ≤ mass := claimP_eq4_tmass_le σ hσ0 hσ N
  have htm0 : 0 ≤ tm := claimP_eq4_tmass_nonneg σ N
  set T1 := ∑ n ∈ claimP_eq4_box N, (claimP_eq4_c σ n : ℂ) *
    Spec.e (∑ τ, (n τ : ℝ) * claimP_eq4_ph pc k1 x M τ)
  set T2 := ∑ n ∈ claimP_eq4_box N, (claimP_eq4_c σ n : ℂ) *
    Spec.e (∑ τ, (n τ : ℝ) * claimP_eq4_ph pc k2 x M τ)
  have hT1 : ‖T1‖ ≤ tm := claimP_eq4_Tnorm σ _ hσ0 hσ N
  have hT2 : ‖T2‖ ≤ tm := claimP_eq4_Tnorm σ _ hσ0 hσ N
  rw [claimP_eq4_W_split, Complex.ofReal_mul]
  set A1 : ℂ := (((∏ τ : pc.activeP, ptent (claimP_eq4_sg pc 1 τ) (claimP_eq4_ph pc k1 x M τ) : ℝ)) : ℂ)
  set A2 : ℂ := (((∏ τ : pc.activeP, ptent (claimP_eq4_sg pc 1 τ) (claimP_eq4_ph pc k2 x M τ) : ℝ)) : ℂ)
  have h1 : ‖A1 - T1‖ ≤ mass - tm := claimP_eq4_trunc σ _ hσ0 hσ N
  have h2 : ‖A2 - T2‖ ≤ mass - tm := claimP_eq4_trunc σ _ hσ0 hσ N
  have hε0 : 0 ≤ mass - tm := by linarith
  have hA2 : ‖A2‖ ≤ mass := by
    have := norm_sub_norm_le A2 T2
    linarith
  have e1 : A1 * A2 - T1 * T2 = (A1 - T1) * A2 + T1 * (A2 - T2) := by ring
  rw [e1]
  calc ‖(A1 - T1) * A2 + T1 * (A2 - T2)‖
      ≤ ‖A1 - T1‖ * ‖A2‖ + ‖T1‖ * ‖A2 - T2‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ (mass - tm) * mass + mass * (mass - tm) :=
        add_le_add (mul_le_mul h1 hA2 (norm_nonneg _) hε0)
          (mul_le_mul (hT1.trans htm_le) h2 (norm_nonneg _) (htm0.trans htm_le))
    _ = 2 * mass * (mass - tm) := by ring

set_option maxHeartbeats 4000000 in
/-- the per-scale bound of (5) from the single-mode bound. -/
theorem claimP_eq5_core (pc : PCtx) (hb : 2 ≤ pc.b) (hσ : ∀ τ, claimP_eq4_sg pc 1 τ ≤ 1 / 2)
    (N : ℕ) (hM : pc.base.Mset.Nonempty) (hX : 0 < pc.xN) (hK : 0 < pc.K) (θ : ℝ) (hθ : 0 ≤ θ)
    (ψ : ℕ × ℕ × ℕ → ℕ → ℝ)
    (hmode : ∀ n ∈ claimP_eq4_S pc N,
      ‖∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
          Spec.e (claimP_eq4_Phi pc n ξ M + ψ ξ M)‖
        ≤ ((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card * θ) :
    ‖∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, ((pc.jw x M k1 k2 : ℝ) : ℂ) * Spec.e (ψ (k1, k2, x) M)‖
      ≤ claimP_eq4_mass (claimP_eq4_sg pc 1) ^ 2 * θ +
        2 * claimP_eq4_mass (claimP_eq4_sg pc 1) *
          (claimP_eq4_mass (claimP_eq4_sg pc 1) - claimP_eq4_tmass (claimP_eq4_sg pc 1) N) := by
  set σ := claimP_eq4_sg pc 1 with hσdef
  have hσ0 : ∀ τ, 0 < σ τ := claimP_eq4_sg_pos pc hb 1 one_pos
  set mass := claimP_eq4_mass σ with hmass
  set tm := claimP_eq4_tmass σ N with htm
  have htm_le : tm ≤ mass := claimP_eq4_tmass_le σ hσ0 hσ N
  have htm0 : 0 ≤ tm := claimP_eq4_tmass_nonneg σ N
  have hm0 : 0 ≤ mass := htm0.trans htm_le
  set ε := mass - tm with hε
  have hε0 : 0 ≤ ε := by rw [hε]; linarith
  set box : Finset (pc.activeP → ℤ) := claimP_eq4_box N with hbox
  set S := claimP_eq4_S pc N with hS
  set a : (pc.activeP → ℤ) × (pc.activeP → ℤ) → ℝ := fun n =>
    claimP_eq4_c σ n.1 * claimP_eq4_c σ n.2 with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => mul_nonneg (claimP_eq4_c_nonneg _ _) (claimP_eq4_c_nonneg _ _)
  set T : ℕ → ℤ → ℕ → ℂ := fun k x M => ∑ n ∈ box, (claimP_eq4_c σ n : ℂ) *
      Spec.e (∑ τ, (n τ : ℝ) * claimP_eq4_ph pc k x M τ) with hT
  have hfac : ∀ ξ : ℕ × ℕ × ℕ, ∀ m : ℕ,
      T ξ.1 ξ.2.2 m * T ξ.2.1 ξ.2.2 m * Spec.e (ψ ξ m)
        = ∑ n ∈ S, (a n : ℂ) * Spec.e (claimP_eq4_Phi pc n ξ m + ψ ξ m) := by
    intro ξ m
    rw [hS, claimP_eq4_S, Finset.sum_product, hT, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n1 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n2 _ => ?_
    simp only [ha, claimP_eq4_Phi, CA.e_add]
    push_cast
    ring
  have hSa : ∑ n ∈ S, a n = tm * tm := by
    rw [hS, claimP_eq4_S, Finset.sum_product, htm, ← claimP_eq4_box_sum, Finset.sum_mul_sum]
  -- reorganize
  have hreorg : ∀ G : ℕ → ℕ → ℕ → ℂ, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      G k1 k2 x = ∑ ξ ∈ claimP_eq4_Xi pc, G ξ.1 ξ.2.1 ξ.2.2 := by
    intro G
    unfold claimP_eq4_Xi
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.sum_product]
  have hcardXi : ((claimP_eq4_Xi pc).card : ℝ) = (pc.xN : ℝ) * (pc.K : ℝ) ^ 2 := by
    unfold claimP_eq4_Xi
    rw [Finset.card_product, Finset.card_product, claimP_eq4_kbox_card, Finset.card_range]
    push_cast; ring
  have hZ := (claimP_eq4_Z_bounds pc hb).2
  have hZ0 : 0 < pc.Z 1 := by linarith
  have hMpos : (0 : ℝ) < pc.base.Mset.card := by exact_mod_cast hM.card_pos
  have hXipos : (0 : ℝ) < ((claimP_eq4_Xi pc).card : ℝ) := by
    rw [hcardXi]; have : (0 : ℝ) < pc.xN := by exact_mod_cast hX
    have : (0 : ℝ) < pc.K := by exact_mod_cast hK
    positivity
  set c : ℝ := (pc.Z 1 * (((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card))⁻¹ with hc
  have hjw : ∀ ξ ∈ claimP_eq4_Xi pc, ∀ M,
      ((pc.jw ξ.2.2 M ξ.1 ξ.2.1 : ℝ) : ℂ) = (c : ℂ) * ((pc.W 1 ξ.2.2 M ξ.1 ξ.2.1 : ℝ) : ℂ) := by
    intro ξ hξ M
    have hx : ξ.2.2 < pc.xN := by
      unfold claimP_eq4_Xi at hξ
      simp only [Finset.mem_product, Finset.mem_range] at hξ
      exact hξ.2.2
    unfold PCtx.jw PCtx.Wext
    rw [if_pos ⟨by positivity, by exact_mod_cast hx⟩, hc, hcardXi]
    push_cast
    field_simp
  rw [hreorg (fun k1 k2 x => ∑ M ∈ pc.base.Mset,
    ((pc.jw x M k1 k2 : ℝ) : ℂ) * Spec.e (ψ (k1, k2, x) M))]
  have hsplit : ∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
      ((pc.jw ξ.2.2 M ξ.1 ξ.2.1 : ℝ) : ℂ) * Spec.e (ψ (ξ.1, ξ.2.1, ξ.2.2) M)
      = (c : ℂ) * (∑ n ∈ S, (a n : ℂ) * ∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
            Spec.e (claimP_eq4_Phi pc n ξ M + ψ ξ M) +
          ∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
            (((pc.W 1 ξ.2.2 M ξ.1 ξ.2.1 : ℝ) : ℂ) - T ξ.1 ξ.2.2 M * T ξ.2.1 ξ.2.2 M) *
              Spec.e (ψ ξ M)) := by
    have e1 : ∀ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
        ((pc.jw ξ.2.2 M ξ.1 ξ.2.1 : ℝ) : ℂ) * Spec.e (ψ (ξ.1, ξ.2.1, ξ.2.2) M)
        = (c : ℂ) * ∑ M ∈ pc.base.Mset, (∑ n ∈ S, (a n : ℂ) *
            Spec.e (claimP_eq4_Phi pc n ξ M + ψ ξ M) +
          (((pc.W 1 ξ.2.2 M ξ.1 ξ.2.1 : ℝ) : ℂ) - T ξ.1 ξ.2.2 M * T ξ.2.1 ξ.2.2 M) *
            Spec.e (ψ ξ M)) := by
      intro ξ hξ
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [hjw ξ hξ M, ← hfac ξ M]
      ring
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.sum_comm]
  rw [hsplit]
  have hB1 : ‖∑ n ∈ S, (a n : ℂ) * ∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
      Spec.e (claimP_eq4_Phi pc n ξ M + ψ ξ M)‖
      ≤ mass ^ 2 * (((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card * θ) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ S, ‖(a n : ℂ) * ∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
          Spec.e (claimP_eq4_Phi pc n ξ M + ψ ξ M)‖
        ≤ ∑ n ∈ S, a n * (((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card * θ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha0 n)]
          exact mul_le_mul_of_nonneg_left (hmode n hn) (ha0 n)
      _ = tm * tm * (((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card * θ) := by
          rw [← Finset.sum_mul, hSa]
      _ ≤ mass ^ 2 * (((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card * θ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [sq]; exact mul_le_mul htm_le htm_le htm0 hm0
  have hB2 : ‖∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
      (((pc.W 1 ξ.2.2 M ξ.1 ξ.2.1 : ℝ) : ℂ) - T ξ.1 ξ.2.2 M * T ξ.2.1 ξ.2.2 M) * Spec.e (ψ ξ M)‖
      ≤ ((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card * (2 * mass * ε) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ ξ ∈ claimP_eq4_Xi pc, ‖∑ M ∈ pc.base.Mset,
          (((pc.W 1 ξ.2.2 M ξ.1 ξ.2.1 : ℝ) : ℂ) - T ξ.1 ξ.2.2 M * T ξ.2.1 ξ.2.2 M) *
            Spec.e (ψ ξ M)‖
        ≤ ∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset, 2 * mass * ε := by
          refine Finset.sum_le_sum fun ξ _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun M _ => ?_)
          rw [norm_mul, CA.norm_e, mul_one]
          exact claimP_eq5_Wpair pc hb hσ N ξ.1 ξ.2.1 (ξ.2.2 : ℤ) M
      _ = ((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card * (2 * mass * ε) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hcX : c * (((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card) = (pc.Z 1)⁻¹ := by
    rw [hc]; field_simp
  have hZinv : (pc.Z 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ
  have hR0 : 0 ≤ mass ^ 2 * θ + 2 * mass * ε := by positivity
  calc ‖(c : ℂ) * (∑ n ∈ S, (a n : ℂ) * ∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
            Spec.e (claimP_eq4_Phi pc n ξ M + ψ ξ M) +
          ∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
            (((pc.W 1 ξ.2.2 M ξ.1 ξ.2.1 : ℝ) : ℂ) - T ξ.1 ξ.2.2 M * T ξ.2.1 ξ.2.2 M) *
              Spec.e (ψ ξ M))‖
      ≤ c * (mass ^ 2 * (((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card * θ) +
          ((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card * (2 * mass * ε)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hB1 hB2)) hc0
    _ = (c * (((claimP_eq4_Xi pc).card : ℝ) * pc.base.Mset.card)) *
          (mass ^ 2 * θ + 2 * mass * ε) := by ring
    _ = (pc.Z 1)⁻¹ * (mass ^ 2 * θ + 2 * mass * ε) := by rw [hcX]
    _ ≤ 1 * (mass ^ 2 * θ + 2 * mass * ε) := mul_le_mul_of_nonneg_right hZinv hR0
    _ = mass ^ 2 * θ + 2 * mass * ε := one_mul _

/-! ## Assembly -/

theorem claimP_eq5_final_arith (Y mass ε θ A N1 ρ τ0 c1 : ℝ) (hY : 1 ≤ Y)
    (hm0 : 0 ≤ mass) (hm : mass ≤ Y ^ ρ) (hε0 : 0 ≤ ε) (hε : ε ≤ A * mass ^ 3 / N1)
    (hA : 0 ≤ A) (hN : Y ^ (1 / 10 : ℝ) ≤ N1) (hθ : θ = Y ^ (-τ0))
    (h1 : 2 * ρ - τ0 ≤ -c1) (h2 : 4 * ρ - 1 / 10 ≤ -c1) :
    mass ^ 2 * θ + 2 * mass * ε ≤ (1 + 2 * A) * Y ^ (-c1) := by
  have hY0 : 0 < Y := by linarith
  have hYz : 0 < Y ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hpow : ∀ (n : ℕ), mass ^ n ≤ Y ^ ((n : ℝ) * ρ) := by
    intro n
    rw [mul_comm, Real.rpow_mul hY0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ hm0 hm n
  have t1 : mass ^ 2 * θ ≤ Y ^ (-c1) := by
    rw [hθ]
    have h2' := hpow 2
    push_cast at h2'
    calc mass ^ 2 * Y ^ (-τ0) ≤ Y ^ (2 * ρ) * Y ^ (-τ0) :=
          mul_le_mul_of_nonneg_right h2' (Real.rpow_nonneg hY0.le _)
      _ = Y ^ (2 * ρ - τ0) := by rw [sub_eq_add_neg, Real.rpow_add hY0]
      _ ≤ Y ^ (-c1) := Real.rpow_le_rpow_of_exponent_le hY h1
  have t2 : mass * ε ≤ A * Y ^ (-c1) := by
    have h1' := hpow 1
    have h3 := hpow 3
    push_cast at h1' h3
    rw [one_mul, pow_one] at h1'
    have hε' : ε ≤ A * Y ^ (3 * ρ) / Y ^ (1 / 10 : ℝ) :=
      hε.trans (div_le_div₀ (mul_nonneg hA (Real.rpow_nonneg hY0.le _))
        (mul_le_mul_of_nonneg_left h3 hA) hYz hN)
    calc mass * ε ≤ Y ^ ρ * (A * Y ^ (3 * ρ) / Y ^ (1 / 10 : ℝ)) :=
          mul_le_mul h1' hε' hε0 (Real.rpow_nonneg hY0.le _)
      _ = A * Y ^ (4 * ρ - 1 / 10) := by
          rw [show 4 * ρ - 1 / 10 = ρ + 3 * ρ - 1 / 10 by ring, Real.rpow_sub hY0,
            Real.rpow_add hY0]; ring
      _ ≤ A * Y ^ (-c1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY h2) hA
  nlinarith [t1, t2]

/-- PR l.42 / INT (5) for the pair. -/
theorem claimP_eq5_holds : claimP_eq5 := by
  intro b hb P hd hlead γ hγ D u hu
  intro m E hE a0 c0 l' ha hc0 CP hCP
  have ha12 : ∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ a0 s ∧ a0 s ≤ 2 * lam P.natDegree :=
    fun s h0 h2 => ⟨(ha s h0 h2).1, (ha s h0 h2).2.1⟩
  obtain ⟨τ0, hτ0, Hmode⟩ := claimP_eq5_mode b hb P hd hlead u hu
  obtain ⟨Cρ, hCρ, Hcount⟩ := claimP_eq4_count b hb P hd u hu m E hE a0 ha12 CP
  set ρ : ℝ := min (τ0 / 4) (1 / 80) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ1 : ρ ≤ τ0 / 4 := min_le_left _ _
  have hρ2 : ρ ≤ 1 / 80 := min_le_right _ _
  obtain ⟨k1, hk1⟩ := exists_pow_lt_of_lt_one (show 0 < ρ / (Cρ + 1) by positivity)
    (show (1 / 10 : ℝ) < 1 by norm_num)
  refine ⟨max k1 1, fun k hk hl => ⟨1, one_pos, fun η1 _ _ => ⟨1, one_pos, fun χ _ _ => ?_⟩⟩⟩
  intro ν1 bands hbands
  have hk1' : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hρk : Cρ * (1 / 10 : ℝ) ^ k ≤ ρ := by
    have h1 : (1 / 10 : ℝ) ^ k ≤ (1 / 10) ^ k1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_left _ _) hk)
    have h2 : (1 / 10 : ℝ) ^ k1 * (Cρ + 1) < ρ := by
      rwa [lt_div_iff₀ (by positivity)] at hk1
    have h3 : (0 : ℝ) ≤ (1 / 10) ^ k := by positivity
    nlinarith
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  obtain ⟨ν2, hcnt⟩ := Hcount k hk1' η1 χ ν1 bands hbands
  obtain ⟨νm, Hm⟩ := Hmode pp hE ha12 hk1' bands ν1 hbands
  have hm1 : 1 ≤ m := hE.1
  have hlam0 : 0 < lam P.natDegree := by
    unfold lam; have : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
    positivity
  set Δ0 : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔ0def
  have hΔ0 : 0 < Δ0 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    positivity
  have hΔpc : ∀ ν K, (claimP_eq4_pc b P pp bands ν K).base.Δ = Δ0 := fun ν K => rfl
  set A : ℕ := ⌈Cρ / (20 * Δ0)⌉₊ with hA
  have hcard : ∀ ν, ν2 ≤ ν → ∀ K, Kok b u ν K →
      (claimP_eq4_pc b P pp bands ν K).activeP.card ≤ A := by
    intro ν hν K hK
    have hsum := hcnt ν hν K hK
    set pc := claimP_eq4_pc b P pp bands ν K
    have hlow := Finset.card_nsmul_le_sum pc.activeP
      (fun τ => 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ) (20 * Δ0) (fun τ hτ => by
        have := (pc.base.claim_eq4_mem_slots (Finset.mem_filter.mp hτ).1).1
        have h2 : (2 : ℝ) ≤ τ.1 := by exact_mod_cast this
        have h3 : (0 : ℝ) ≤ τ.2.1 := Nat.cast_nonneg _
        show 20 * Δ0 ≤ 10 * ((τ.1 : ℝ) + τ.2.1) * pc.base.Δ
        rw [hΔpc]; nlinarith)
    rw [nsmul_eq_mul] at hlow
    have hp : (1 / 10 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc : (pc.activeP.card : ℝ) ≤ Cρ / (20 * Δ0) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast hc.trans (Nat.le_ceil _)
  -- smallness of the tent widths
  set q : ℝ := (b : ℝ) ^ (-(20 * Δ0)) with hq
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by linarith) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb1 (by linarith)
  obtain ⟨ν5, hν5⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hq1
  set c1 : ℝ := min (τ0 / 2) (1 / 20) with hc1
  refine ⟨c1, lt_min (by positivity) (by norm_num), 1 + 2 * (A : ℝ), by positivity,
    max (max νm ν2) ν5, fun ν hν K hK h hh i v hv0 hv => ?_⟩
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν5' : ν5 ≤ ν := le_trans (le_max_right _ _) hν
  set pc := claimP_eq4_pc b P pp bands ν K with hpc
  have hbc : 2 ≤ pc.b := hb
  have hY1 : 1 ≤ pc.Xr := pc.base.claim_eq4_Xr_ge_one hbc
  have hY0 : 0 < pc.Xr := by linarith
  have hσ : ∀ τ : pc.activeP, claimP_eq4_sg pc 1 τ ≤ 1 / 2 := by
    intro τ
    have h2 : (2 : ℝ) ≤ τ.1.1 := by
      exact_mod_cast (pc.base.claim_eq4_mem_slots (Finset.mem_filter.mp τ.2).1).1
    have h3 : (0 : ℝ) ≤ τ.1.2.1 := Nat.cast_nonneg _
    have hle : pc.base.sig τ.1 ≤ pc.Xr ^ (-(20 * Δ0)) := by
      unfold Ctx.sig
      apply Real.rpow_le_rpow_of_exponent_le hY1
      rw [hΔpc]; nlinarith
    have hXq : pc.Xr ^ (-(20 * Δ0)) = q ^ ν := by
      show ((b : ℝ) ^ ν) ^ (-(20 * Δ0)) = _
      rw [hq, ← Real.rpow_natCast ((b : ℝ) ^ _), ← Real.rpow_natCast (b : ℝ) ν,
        ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), mul_comm]
    have hqν : q ^ ν ≤ q ^ ν5 := pow_le_pow_of_le_one hq0 hq1.le hν5'
    show 1 * pc.base.sig τ.1 ≤ 1 / 2
    linarith
  have hσ0 : ∀ τ, 0 < claimP_eq4_sg pc 1 τ := claimP_eq4_sg_pos pc hbc 1 one_pos
  have hM := pc.base.claim_eq4_Mset_nonempty hbc
  have hX : 0 < pc.xN := by
    unfold PCtx.xN PCtx.Xn; have : 0 < b ^ ν := pow_pos (by omega) _
    show 0 < 4 * b * b ^ ν
    positivity
  have hK0 : 0 < pc.K := Kok_one_le hb hu hK
  set N : ℕ := ⌊pc.Xr ^ (1 / 10 : ℝ)⌋₊ with hN
  set θ : ℝ := pc.Xr ^ (-τ0) with hθ
  have hcore := claimP_eq5_core pc hbc hσ N hM hX hK0 θ (Real.rpow_nonneg hY0.le _)
    (claimP_eq5_psi pc h i v) (fun n hn => Hm ν hνm K hK n hn h hh i v hv0 hv)
  refine le_trans (le_of_eq ?_) (hcore.trans ?_)
  · rfl
  have hmass0 : 0 ≤ claimP_eq4_mass (claimP_eq4_sg pc 1) :=
    Finset.prod_nonneg fun τ _ => (inv_pos.mpr (hσ0 τ)).le
  have hmass : claimP_eq4_mass (claimP_eq4_sg pc 1) ≤ pc.Xr ^ ρ := by
    refine (claimP_eq4_mass_le pc hbc 1 le_rfl).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hY1
    exact (hcnt ν hν2 K hK).trans hρk
  have hε0 : 0 ≤ claimP_eq4_mass (claimP_eq4_sg pc 1) - claimP_eq4_tmass (claimP_eq4_sg pc 1) N := by
    linarith [claimP_eq4_tmass_le _ hσ0 hσ N]
  have hε : claimP_eq4_mass (claimP_eq4_sg pc 1) - claimP_eq4_tmass (claimP_eq4_sg pc 1) N
      ≤ (A : ℝ) * claimP_eq4_mass (claimP_eq4_sg pc 1) ^ 3 / ((N : ℝ) + 1) := by
    refine (claimP_eq4_eps_le _ hσ0 hσ N).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Fintype.card_coe]
    exact_mod_cast hcard ν hν2 K hK
  have hNb : pc.Xr ^ (1 / 10 : ℝ) ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  exact claimP_eq5_final_arith pc.Xr _ _ θ A ((N : ℝ) + 1) ρ τ0 c1
    hY1 hmass0 hmass hε0 hε (by positivity) hNb rfl
    (by have := min_le_left (τ0 / 2) (1 / 20); linarith)
    (by have := min_le_right (τ0 / 2) (1 / 20); linarith)

end

end H4.IntP
