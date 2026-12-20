import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_ModeFinal
import DigitSums.H4.IntPC_eq5

/-!
# Duet D3 (20 Dec): `Eq5MCPP`, part 1 — INT (5)'s mode bound for the `S⁺` pair weight

The pair analogue of `IntMCD_Eq5Mode`/`IntMCD_Eq5Coef` (the single-sum gate D2). The phase of a
pair mode plus INT (5)'s added phase for the distinguished label `(k₁, lab0)`,
`ψ = v q_h(M)² (g_{k₁,lab0})^{[2]}(x)/b^B`, `g_{k,ι} = (Q_k(· + ρ_ι))'`, is a polynomial on the
shifted box `(k₁, k₂, y = x + ρ₀, M, M')` of `IntMCPD_ModeBox` (`ψ` depends on `y` only:
`psi_shift`). Its coefficient of `k₁^d y^{d−3} M²` is `G_{2,1}(n₁) C(d,3) a_d + v b^{2a_h} C(d−1,2) d a_d/b^B`
(`ρ₀`-free), and the `S⁺` slots on that monomial (`r = 2`, `j ≤ j' = 1`) have `D ≥ .898ν − 1`
(`D2PP`), so the public argument `claimP_eq5_mode_pc` (INT (3) = `inverse_box` on the 5-box)
reads verbatim with `activeP → activePP`, `claimP_eq4_A/g → PPE.AG/gPP`, box corners `baP`.

PROVED: `PPE.psi_shift`, `PPE.psiPP_poly`, `PPE.PhiP_zero`, `PPE.box5e`, `PPE.D2PP`,
**`PPE.mode5_pc`** (the mode bound at one scale, every mode of the box, zero modes included).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace PPE

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

/-- INT (5)'s added phase for the distinguished pair label `(k₁, lab0)` at `ξ = (k₁, k₂, x)`. -/
def psiPP (h : ℕ) (vv : ℤ) (ξ : ℕ × ℕ × ℕ) (M : ℕ) : ℝ :=
  vv * (pc.base.q h M : ℝ) ^ 2 *
    (((hasseDeriv 2 (derivative (PMC.labC pc ρ ξ.1 (lab0 q)).P)).eval (ξ.2.2 : ℤ) : ℤ) : ℝ) /
      (pc.b : ℝ) ^ pc.base.B

/-- **PROVED**: `(g_{k,ι})^{[2]}(x) = ((P_k)')^{[2]}(x + ρ_ι)`. -/
theorem psi_shift (P : ℤ[X]) (k : ℕ) (c x : ℤ) :
    (hasseDeriv 2 (derivative ((Pk P k).comp (X + Polynomial.C c)))).eval x =
      (hasseDeriv 2 (derivative (Pk P k))).eval (x + c) := by
  rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]
  exact hasse_shift_eval _ 2 c x

/-- **PROVED**: the added phase as a polynomial in `(k₁, k₂, y = x + ρ₀, M, M')` with the public
coefficients `claimP_eq5_ccp … false` (`ρ₀`-free). -/
theorem psiPP_poly (hd : 3 ≤ pc.d) (h : ℕ) (vv : ℤ) (k1 k2 x M M' : ℕ) :
    psiPP pc ρ h vv (k1, k2, x) M =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin 5 => range (3 * pc.d + 1)),
        claimP_eq5_ccp pc h false vv v *
          ∏ j, (((![(k1 : ℤ), (k2 : ℤ), (x : ℤ) + ρ (lab0 q), (M : ℤ), (M' : ℤ)] j : ℤ)) : ℝ) ^
            (v j) := by
  set F : (Fin 5 → ℕ) → ℝ := fun v =>
    ∏ j, (((![(k1 : ℤ), (k2 : ℤ), (x : ℤ) + ρ (lab0 q), (M : ℤ), (M' : ℤ)] j : ℤ)) : ℝ) ^ (v j)
    with hF
  have hR : ∑ v ∈ Fintype.piFinset (fun _ : Fin 5 => range (3 * pc.d + 1)),
      claimP_eq5_ccp pc h false vv v * F v =
        ∑ l ∈ range (pc.d + 1), claimP_eq5_cf pc h vv l * F (claimP_eq5_ep false l) := by
    unfold claimP_eq5_ccp
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.mp hl
    have hb : ∀ j, claimP_eq5_ep false l j ≤ 3 * pc.d := by
      intro j; fin_cases j <;> simp [claimP_eq5_ep] <;> omega
    exact claimP_eq4_mono _ _ hb _ _
  rw [hR]
  have hP : (PMC.labC pc ρ k1 (lab0 q)).P = (Pk pc.P k1).comp (X + Polynomial.C (ρ (lab0 q))) :=
    rfl
  unfold psiPP
  rw [hP, psi_shift, claimP_eq5_hasse_eval]
  unfold claimP_eq5_cf PCtx.base Ctx.q
  simp only
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [hF, Fin.prod_univ_five, claimP_eq5_ep, Bool.false_eq_true, if_false,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, pow_zero, Int.cast_natCast]
  push_cast
  ring

theorem PhiP_zero (ξ : ℕ × ℕ × ℕ) (M : ℕ) :
    PhiP pc ρ ((fun _ => 0), (fun _ => 0)) ξ M = 0 := by
  unfold PhiP; simp

set_option maxHeartbeats 2000000 in
/-- **PROVED**: the `(k₁, k₂, x, M, M')` sum of the pair phase plus the added phase as a sum over
the shifted box `(k₁, k₂, y, M, M')` (port of `claimP_eq5_box5`). -/
theorem box5e (hd : 3 ≤ pc.d) (h : ℕ) (vv : ℤ)
    (n n' : (PMC.activePP pc → ℤ) × (PMC.activePP pc → ℤ)) :
    ∑ ξ ∈ claimP_eq4_Xi pc, ∑ m ∈ pc.base.Mset, ∑ m' ∈ pc.base.Mset,
        Spec.e (PhiP pc ρ n ξ m - PhiP pc ρ n' ξ m' + psiPP pc ρ h vv ξ m) =
      ∑ w ∈ Fintype.piFinset (fun i : Fin 5 =>
          Ico (baP pc ρ i) (baP pc ρ i + ((claimP_eq4_bL pc i : ℕ) : ℤ))),
        Spec.e (∑ v ∈ Fintype.piFinset (fun _ : Fin 5 => range (3 * pc.d + 1)),
          (ccP pc n n' v + claimP_eq5_ccp pc h false vv v) * ∏ i, (((w i : ℤ)) : ℝ) ^ (v i)) := by
  set F : (Fin 5 → ℤ) → ℂ := fun w => Spec.e (∑ v ∈ Fintype.piFinset
    (fun _ : Fin 5 => range (3 * pc.d + 1)),
      (ccP pc n n' v + claimP_eq5_ccp pc h false vv v) * ∏ i, (((w i : ℤ)) : ℝ) ^ (v i)) with hF
  rw [claimP_eq4_sum_pi5]
  simp only [baP, claimP_eq4_bL, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]
  have h1 : ∀ (k1 k2 x m m' : ℕ), Spec.e (PhiP pc ρ n (k1, k2, x) m -
      PhiP pc ρ n' (k1, k2, x) m' + psiPP pc ρ h vv (k1, k2, x) m)
      = F ![(k1 : ℤ), (k2 : ℤ), (x : ℤ) + ρ (lab0 q), (m : ℤ), (m' : ℤ)] := by
    intro k1 k2 x m m'
    rw [hF, phase5, psiPP_poly pc ρ hd h vv k1 k2 x m m', ← Finset.sum_add_distrib]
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
      F ![z, (b : ℤ), (c : ℤ) + ρ (lab0 q), (m : ℤ), (m' : ℤ)])]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [claimP_eq4_Ico_sum pc.K pc.K (fun y => ∑ c ∈ range pc.xN,
    ∑ m ∈ pc.base.Mset, ∑ m' ∈ pc.base.Mset,
      F ![z, y, (c : ℤ) + ρ (lab0 q), (m : ℤ), (m' : ℤ)])]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [range_shift_sum pc.xN (ρ (lab0 q)) (fun c => ∑ m ∈ pc.base.Mset, ∑ m' ∈ pc.base.Mset,
      F ![z, y, c, (m : ℤ), (m' : ℤ)])]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hM : pc.base.Mset = Icc (claimP_eq4_p0 pc) ⌊2 * pc.base.Xr ^ mu pc.base.d⌋₊ := rfl
  rw [hM]
  rw [claim_eq4_Icc_sum _ _ (fun m => ∑ m' ∈ Icc (claimP_eq4_p0 pc) ⌊2 * pc.base.Xr ^ mu pc.base.d⌋₊,
    F ![z, y, c, m, (m' : ℤ)])]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [claim_eq4_Icc_sum _ _ (fun m' => F ![z, y, c, m, m'])]

/-- **PROVED**: the `S⁺` pair slots on the monomial `M² k^d y^{d−3}` (`r = 2`, `j ≤ j' = 1`) have
`D ≥ .898ν − 1` (port of `claimP_eq5_D21`; the INT projection `(2, j, D)` has `j ≤ 1`). -/
theorem D2PP (st : ℝ) (hE : HaightOK pc.P.natDegree pc.pr.m pc.pr.E)
    (ha1 : lam pc.P.natDegree ≤ pc.pr.a0) (ha2 : pc.pr.a0 ≤ 2 * lam pc.P.natDegree)
    (hB : BandsOKP pc.P pc.pr pc.ν st pc.bd) (hd : 3 ≤ pc.P.natDegree)
    (τ : PMC.activePP pc) (h2 : τ.1.1 = 2) (h1 : τ.1.2.2.1 = 1) :
    (898 / 1000 : ℝ) * pc.ν - 1 ≤ (τ.1.2.2.2 : ℝ) := by
  obtain ⟨hsub, -⟩ := activePP_sub pc τ.2
  obtain ⟨-, hjj, -⟩ := MC.mem_slotsP pc.base (Finset.mem_filter.mp τ.2).1
  obtain ⟨hr2, hrj, hh, hhH, is, his, hD⟩ :=
    Ctx.claim_eq4_slot_form pc.base (Finset.mem_filter.mp hsub).1
  have hj1 : τ.1.2.1 ≤ 1 := h1 ▸ hjj
  have hsum : ∑ i, (pc.base.bd.a (is i) : ℤ) = 0 := by
    have : τ.1.1 - 2 = 0 := by omega
    rw [Finset.sum_eq_zero]
    intro i _
    exact absurd i.2 (by omega)
  rw [hsum] at hD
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
  have hDR : (τ.1.2.2.2 : ℝ) = (pc.bd.p hh : ℝ) - 2 * (pc.bd.a hh : ℝ) - 0 -
      (τ.1.2.1 : ℝ) * (Aex pc.ν : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hD
    simp only at this
    rw [this, hA]; push_cast; ring
  have hp' : (2 : ℝ) * Aex pc.ν ≤ pc.bd.p hh := by exact_mod_cast hpge
  have hl3 : 3 * lam pc.P.natDegree * pc.ν ≤ 1 / 1000 * pc.ν := by nlinarith
  have hj1' : (τ.1.2.1 : ℝ) ≤ 1 := by exact_mod_cast hj1
  have h0A : (0 : ℝ) ≤ Aex pc.ν := Nat.cast_nonneg _
  have : (τ.1.2.1 : ℝ) * (Aex pc.ν : ℝ) ≤ Aex pc.ν := by nlinarith
  rw [hDR]
  change (pc.bd.a hh : ℝ) ≤ 3 * lam pc.P.natDegree * pc.ν at hale
  linarith

set_option maxHeartbeats 40000000 in
/-- **PROVED**: the `S⁺` pair mode estimate of (5) at one scale (port of `claimP_eq5_mode_pc`, label `(k₁, lab0)`, shifted box). -/
theorem mode5_pc (hbc : 2 ≤ pc.b) (hdc : 3 ≤ pc.d)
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
    (A : ℕ) (hcardA : (PMC.activePP pc).card ≤ A)
    (hρ : |((ρ (lab0 q) : ℤ) : ℝ)| ≤ 2 * (pc.xN : ℝ))
    (ha : 2 ≤ pc.Xr ^ (min (min (mu pc.d) u) (1 / 100) / 4 / Kx))
    (hb' : 2 * C0 + 3 ≤ pc.Xr ^ (3 * mu pc.d / 4))
    (he' : C0 ≤ pc.Xr ^ (3 * u / 4))
    (hw1 : 2 * ((A : ℝ) * pc.b * (2 ^ pc.d * (pc.P.leadingCoeff : ℝ))) ≤ pc.Xr ^ (298 / 1000 : ℝ))
    (hw2 : 2 * C0 * ((pc.b : ℝ) * (2 ^ pc.d * pc.d * (pc.P.leadingCoeff : ℝ)) +
      (A : ℝ) * pc.b * (2 ^ pc.d * (pc.P.leadingCoeff : ℝ))) ≤ pc.Xr ^ (355 / 10000 : ℝ))
    (hw3 : 8 * C0 < pc.Xr ^ (4 / 100 : ℝ))
    (n : (PMC.activePP pc → ℤ) × (PMC.activePP pc → ℤ))
    (hn : n ∈ SP pc ⌊pc.Xr ^ (1 / 10 : ℝ)⌋₊) (h : ℕ) (hh : h < pc.H)
    (vv : ℤ) (hv0 : vv ≠ 0) (hv : (|vv| : ℝ) ≤ pc.Xr ^ (0.01 : ℝ)) :
    ‖∑ ξ ∈ claimP_eq4_Xi pc, ∑ M ∈ pc.base.Mset,
        Spec.e (PhiP pc ρ n ξ M + psiPP pc ρ h vv ξ M)‖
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
  set m : PMC.activePP pc → ℤ := n.1 with hmdef
  have hmbox : m ∈ claimP_eq4_box ⌊X ^ (1 / 10 : ℝ)⌋₊ := (Finset.mem_product.mp hn).1
  set vs : Fin 5 → ℕ := ![d, 0, d - 2 - 1, 2, 0] with hvsdef
  set n0 : (PMC.activePP pc → ℤ) × (PMC.activePP pc → ℤ) := ((fun _ => 0), (fun _ => 0)) with hn0
  have hccv : ccP pc n n0 vs + claimP_eq5_ccp pc h false vv vs =
      AG pc (gPP pc m) (2, 1, d - 2 - 1) + claimP_eq5_cf pc h vv (d - 3) := by
    have h5 := claimP_eq5_ccp_at pc hdc h false vv
    simp only [Bool.false_eq_true, if_false] at h5
    rw [hvsdef, h5, hmdef, cc_v1 pc n n0 2 1 le_rfl (by omega) hdc]
  have hprodv : (∏ j, ((claimP_eq4_bL pc j : ℝ) ^ (vs j))⁻¹) =
      ((pc.K : ℝ) ^ d)⁻¹ * (((pc.xN : ℝ) ^ (d - 2 - 1))⁻¹ * (((pc.base.Mset.card : ℝ)) ^ 2)⁻¹) := by
    rw [hvsdef, Fin.prod_univ_five]
    simp only [claimP_eq4_bL, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, pow_zero, inv_one, one_mul, mul_one]
    ring
  have hvs : ∀ j, vs j ≤ 3 * d := by
    intro j; rw [hvsdef]; fin_cases j <;> simp <;> omega
  have hvs0 : vs ≠ 0 := by
    intro h'; rw [hvsdef] at h'; have := congrFun h' 3
    simp at this
  -- the coefficient
  set θ := AG pc (gPP pc m) (2, 1, d - 2 - 1) + claimP_eq5_cf pc h vv (d - 3) with hθ
  set Cl : ℝ := 2 ^ d * (pc.P.leadingCoeff : ℝ) with hCl
  set Cm : ℝ := 2 ^ d * d * (pc.P.leadingCoeff : ℝ) with hCm
  -- weight part
  have hWt : |AG pc (gPP pc m) (2, 1, d - 2 - 1)| ≤ A * pc.b * Cl * X ^ (-(798 / 1000 : ℝ)) := by
    have hAe : AG pc (gPP pc m) (2, 1, d - 2 - 1) = gPP pc m 2 1 *
        (((d.choose 3 : ℕ) : ℝ) * (pc.P.leadingCoeff : ℝ)) := by
      unfold AG
      simp only
      have e : d - 2 - 1 + (2 + 1) = d := by omega
      rw [e, Polynomial.leadingCoeff, hdP]
    have hnb : ∀ τ : PMC.activePP pc, |(m τ : ℝ)| ≤ X ^ (1 / 10 : ℝ) := by
      intro τ
      have h' := claimP_eq4_mem_box hmbox τ
      have h'' : |m τ| ≤ (⌊X ^ (1 / 10 : ℝ)⌋₊ : ℤ) := abs_le.mpr ⟨h'.1, h'.2⟩
      have h3 : |(m τ : ℝ)| ≤ (⌊X ^ (1 / 10 : ℝ)⌋₊ : ℝ) := by exact_mod_cast h''
      exact h3.trans (Nat.floor_le (Real.rpow_nonneg hX0.le _))
    have hgup := g_upper pc hbc m 2 1 ((898 / 1000 : ℝ) * pc.ν - 1) (X ^ (1 / 10 : ℝ))
      (fun τ h1 h2 => D2PP pc pc.t hE ha1 ha2 hB hdc τ h1 h2) hnb
    have hbpow : (pc.b : ℝ) ^ (-((898 / 1000 : ℝ) * pc.ν - 1)) = pc.b * X ^ (-(898 / 1000 : ℝ)) := by
      rw [show -((898 / 1000 : ℝ) * pc.ν - 1) = 1 + (pc.ν : ℝ) * (-(898 / 1000 : ℝ)) by ring,
        Real.rpow_add (by linarith), Real.rpow_one, Real.rpow_mul (by linarith), Real.rpow_natCast]
      rfl
    rw [hbpow] at hgup
    have hcardR : ((PMC.activePP pc).card : ℝ) ≤ A := by exact_mod_cast hcardA
    have hg2 : |gPP pc m 2 1| ≤ A * pc.b * X ^ (-(798 / 1000 : ℝ)) := by
      refine hgup.trans ?_
      have e : X ^ (1 / 10 : ℝ) * (pc.b * X ^ (-(898 / 1000 : ℝ))) = pc.b * X ^ (-(798 / 1000 : ℝ)) := by
        rw [mul_left_comm, ← Real.rpow_add hX0]; norm_num
      calc ((PMC.activePP pc).card : ℝ) * X ^ (1 / 10 : ℝ) * (pc.b * X ^ (-(898 / 1000 : ℝ)))
          = ((PMC.activePP pc).card : ℝ) * (pc.b * X ^ (-(798 / 1000 : ℝ))) := by rw [mul_assoc, e]
        _ ≤ A * (pc.b * X ^ (-(798 / 1000 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcardR (by positivity)
        _ = _ := by ring
    have hch : ((d.choose 3 : ℕ) : ℝ) ≤ 2 ^ d := by exact_mod_cast Nat.choose_le_two_pow d 3
    rw [hAe, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((d.choose 3 : ℕ) : ℝ) *
      (pc.P.leadingCoeff : ℝ))]
    calc |gPP pc m 2 1| * (((d.choose 3 : ℕ) : ℝ) * (pc.P.leadingCoeff : ℝ))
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
    have := abs_sub_abs_le_abs_add (claimP_eq5_cf pc h vv (d - 3)) (AG pc (gPP pc m) (2, 1, d - 2 - 1))
    have e : claimP_eq5_cf pc h vv (d - 3) + AG pc (gPP pc m) (2, 1, d - 2 - 1) = θ := by
      rw [hθ]; ring
    rw [e] at this
    linarith
  have hθhi : |θ| ≤ (pc.b * Cm + A * pc.b * Cl) * X ^ (-(38 / 1000 : ℝ)) := by
    have h1 : X ^ (-(798 / 1000 : ℝ)) ≤ X ^ (-(38 / 1000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have h2 := abs_add_le (AG pc (gPP pc m) (2, 1, d - 2 - 1)) (claimP_eq5_cf pc h vv (d - 3))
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
        Spec.e (PhiP pc ρ n ξ M + psiPP pc ρ h vv ξ M) with hSdef
  have hL1pos : (0 : ℝ) < L1 := by linarith
  have hKpos : (0 : ℝ) < pc.K := by exact_mod_cast hK1
  have hxNpos : (0 : ℝ) < pc.xN := by linarith
  have hcardXi : ((claimP_eq4_Xi pc).card : ℝ) = (pc.K : ℝ) * ((pc.K : ℝ) * (pc.xN : ℝ)) := by
    unfold claimP_eq4_Xi
    rw [Finset.card_product, Finset.card_product, claimP_eq4_kbox_card, Finset.card_range]
    push_cast; ring
  have hS5 : ∑ ξ ∈ claimP_eq4_Xi pc, ∑ m ∈ pc.base.Mset, ∑ m' ∈ pc.base.Mset,
      Spec.e (PhiP pc ρ n ξ m - PhiP pc ρ n0 ξ m' + psiPP pc ρ h vv ξ m)
      = (L1 : ℂ) * S := by
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    simp only [hn0, PhiP_zero, sub_zero]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hS : (∏ j, ((claimP_eq4_bL pc j : ℕ) : ℝ)) / T ≤
      ‖∑ ξ ∈ claimP_eq4_Xi pc, ∑ m ∈ pc.base.Mset, ∑ m' ∈ pc.base.Mset,
        Spec.e (PhiP pc ρ n ξ m - PhiP pc ρ n0 ξ m' +
          psiPP pc ρ h vv ξ m)‖ := by
    rw [hS5, norm_mul, Complex.norm_natCast, Fin.prod_univ_five]
    simp only [claimP_eq4_bL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    have hTi : T⁻¹ = X ^ (-(m4 / Kx)) := by rw [hT, Real.rpow_neg hX0.le]
    rw [div_eq_mul_inv, hTi]
    rw [hcardXi] at hcon
    have := mul_lt_mul_of_pos_left hcon hL1pos
    nlinarith
  rw [box5e pc ρ hdc h vv n n0] at hS
  obtain ⟨q, hq1, hqb, hqd⟩ := IB (claimP_eq4_bL pc) (baP pc ρ) T
    (fun v => ccP pc n n0 v + claimP_eq5_ccp pc h false vv v) hT2
    (by intro j; fin_cases j <;> simp [claimP_eq4_bL] <;> linarith)
    (by
      intro j; fin_cases j <;> simp [baP, claimP_eq4_bL] <;>
        first | linarith | exact hp0L | exact hρ | simpa using hρ)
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


end PPE

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.PPE.box5e
#print axioms H4P.HL.UR.DC.IntMCPD.PPE.D2PP
#print axioms H4P.HL.UR.DC.IntMCPD.PPE.mode5_pc
