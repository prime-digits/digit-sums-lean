import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq4Mode

/-!
# App. G, pairs (`d ≥ 3`): the `S⁺` pair phase on the box `(k₁, k₂, y, M, M')` (Duet seat, 20 Dec)

Port of `claimP_eq4_Phi1_poly`, `_phase5`, `_box5`, `_cc_v1/v2` (H4/IntPC_eq4.lean) to the
`S⁺` pair phase `PPE.PhiP`, with the grouped coefficient `PPE.gPP` (per `(r, j')`) in place of
`claimP_eq4_g`. The base offset `ρ₀ = ρ(lab0)` is absorbed by moving the `x`-window:
the variable of the box is `y = x + ρ₀ ∈ [ρ₀, ρ₀ + xN)` (allowed by the inverse box, `|ρ₀| ≤ 2 xN`).
* PROVED `PPE.Phi1_poly`: `Σ_τ n_τ φ⁺_τ(k, x, M) = Σ_{(r, j', n)} A(r, j', n) k^{n+r+j'} y^n M^r`,
  `A = G_{r j'} C(n+r+j', r+j') a_{n+r+j'}`;
* PROVED `PPE.phase5`, `PPE.box5` (box corners `(K, K, ρ₀, p₀, p₀)`), `PPE.cc_v1`, `PPE.cc_v2`.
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

/-- the coefficient of `k^{n+r+j'} y^n M^r` in the phase of one label (grouped coefficient `G`). -/
def AG (G : ℕ → ℕ → ℝ) (t : ℕ × ℕ × ℕ) : ℝ :=
  G t.1 t.2.1 *
    ((((t.2.2 + (t.1 + t.2.1)).choose (t.1 + t.2.1) : ℕ) : ℝ) *
      (pc.P.coeff (t.2.2 + (t.1 + t.2.1)) : ℝ))

/-- **PROVED**: polynomial form of a one-label `S⁺` pair phase in `(k, y = x + ρ₀, M)`. -/
theorem Phi1_poly (n : PMC.activePP pc → ℤ) (k : ℕ) (x : ℤ) (M : ℕ) :
    ∑ τ : PMC.activePP pc, (n τ : ℝ) * ph pc ρ k x M τ =
      ∑ t ∈ claimP_eq4_R3 pc, AG pc (gPP pc n) t *
        ((k : ℝ) ^ (t.2.2 + (t.1 + t.2.1)) * (((x + ρ (lab0 q) : ℤ)) : ℝ) ^ t.2.2 *
          (M : ℝ) ^ t.1) := by
  rw [phase_group, Finset.sum_product]
  unfold claimP_eq4_R3
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [claimP_eq4_hasse_eval, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold AG
  simp only
  ring

/-- the coefficient of `∏ w_i^{v_i}` in `Φ_n(ξ, M) − Φ_{n'}(ξ, M')`, `w = (k₁, k₂, y, M, M')`. -/
def ccP (n n' : (PMC.activePP pc → ℤ) × (PMC.activePP pc → ℤ)) (v : Fin 5 → ℕ) : ℝ :=
  ∑ t ∈ claimP_eq4_R3 pc,
    ((if v = claimP_eq4_e1 t then AG pc (gPP pc n.1) t else 0) +
      (if v = claimP_eq4_e2 t then AG pc (gPP pc n.2) t else 0) -
      (if v = claimP_eq4_e3 t then AG pc (gPP pc n'.1) t else 0) -
      (if v = claimP_eq4_e4 t then AG pc (gPP pc n'.2) t else 0))

set_option maxHeartbeats 2000000 in
/-- **PROVED**: a pair phase difference as a polynomial in `(k₁, k₂, x + ρ₀, M, M')`. -/
theorem phase5 (n n' : (PMC.activePP pc → ℤ) × (PMC.activePP pc → ℤ)) (k1 k2 x M M' : ℕ) :
    PhiP pc ρ n (k1, k2, x) M - PhiP pc ρ n' (k1, k2, x) M' =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin 5 => range (3 * pc.d + 1)),
        ccP pc n n' v *
          ∏ i, (((![(k1 : ℤ), (k2 : ℤ), (x : ℤ) + ρ (lab0 q), (M : ℤ), (M' : ℤ)] i : ℤ)) : ℝ) ^
            (v i) := by
  set F : (Fin 5 → ℕ) → ℝ := fun v =>
    ∏ i, (((![(k1 : ℤ), (k2 : ℤ), (x : ℤ) + ρ (lab0 q), (M : ℤ), (M' : ℤ)] i : ℤ)) : ℝ) ^ (v i)
    with hF
  have hmem : ∀ t ∈ claimP_eq4_R3 pc, t.1 ≤ pc.d ∧ t.2.1 ≤ pc.d ∧ t.2.2 ≤ pc.d := by
    intro t ht
    unfold claimP_eq4_R3 at ht
    simp only [Finset.mem_product, Finset.mem_range] at ht
    omega
  have hRHS : ∑ v ∈ Fintype.piFinset (fun _ : Fin 5 => range (3 * pc.d + 1)),
      ccP pc n n' v * F v = ∑ t ∈ claimP_eq4_R3 pc,
        (AG pc (gPP pc n.1) t * F (claimP_eq4_e1 t) + AG pc (gPP pc n.2) t * F (claimP_eq4_e2 t) -
          AG pc (gPP pc n'.1) t * F (claimP_eq4_e3 t) -
          AG pc (gPP pc n'.2) t * F (claimP_eq4_e4 t)) := by
    unfold ccP
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨h1, h2, h3⟩ := hmem t ht
    simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have b1 : ∀ i, claimP_eq4_e1 t i ≤ 3 * pc.d := by
      intro i; fin_cases i <;> simp [claimP_eq4_e1] <;> omega
    have b2 : ∀ i, claimP_eq4_e2 t i ≤ 3 * pc.d := by
      intro i; fin_cases i <;> simp [claimP_eq4_e2] <;> omega
    have b3 : ∀ i, claimP_eq4_e3 t i ≤ 3 * pc.d := by
      intro i; fin_cases i <;> simp [claimP_eq4_e3] <;> omega
    have b4 : ∀ i, claimP_eq4_e4 t i ≤ 3 * pc.d := by
      intro i; fin_cases i <;> simp [claimP_eq4_e4] <;> omega
    rw [claimP_eq4_mono _ _ b1, claimP_eq4_mono _ _ b2, claimP_eq4_mono _ _ b3,
      claimP_eq4_mono _ _ b4]
  rw [hRHS]
  unfold PhiP
  simp only
  rw [Phi1_poly, Phi1_poly, Phi1_poly, Phi1_poly]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [hF, Fin.prod_univ_five, claimP_eq4_e1, claimP_eq4_e2, claimP_eq4_e3, claimP_eq4_e4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, pow_zero, Int.cast_natCast]
  ring

theorem cc_v1 (n n' : (PMC.activePP pc → ℤ) × (PMC.activePP pc → ℤ)) (r j : ℕ)
    (hr : 2 ≤ r) (hrj : r + j ≤ pc.d) (hd : 3 ≤ pc.d) :
    ccP pc n n' ![pc.d, 0, pc.d - r - j, r, 0] = AG pc (gPP pc n.1) (r, j, pc.d - r - j) := by
  unfold ccP
  have hsum : pc.d - r - j + (r + j) = pc.d := by omega
  rw [Finset.sum_eq_single (r, j, pc.d - r - j)]
  · have h1 : (![pc.d, 0, pc.d - r - j, r, 0] : Fin 5 → ℕ) = claimP_eq4_e1 (r, j, pc.d - r - j) := by
      unfold claimP_eq4_e1; simp only [hsum]
    have h2 : (![pc.d, 0, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e2 (r, j, pc.d - r - j) := by
      intro h; have := congrFun h 0; simp [claimP_eq4_e2] at this; omega
    have h3 : (![pc.d, 0, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e3 (r, j, pc.d - r - j) := by
      intro h; have := congrFun h 3; simp [claimP_eq4_e3] at this; omega
    have h4 : (![pc.d, 0, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e4 (r, j, pc.d - r - j) := by
      intro h; have := congrFun h 0; simp [claimP_eq4_e4] at this; omega
    rw [if_pos h1, if_neg h2, if_neg h3, if_neg h4]; ring
  · rintro ⟨r', j', n0⟩ _ ht
    have h1 : (![pc.d, 0, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e1 (r', j', n0) := by
      intro h
      have a0 := congrFun h 0; have a2 := congrFun h 2; have a3 := congrFun h 3
      simp [claimP_eq4_e1] at a0 a2 a3
      apply ht; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
    have h2 : (![pc.d, 0, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e2 (r', j', n0) := by
      intro h; have := congrFun h 0; simp [claimP_eq4_e2] at this; omega
    have h3 : (![pc.d, 0, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e3 (r', j', n0) := by
      intro h; have := congrFun h 3; simp [claimP_eq4_e3] at this; omega
    have h4 : (![pc.d, 0, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e4 (r', j', n0) := by
      intro h; have := congrFun h 0; simp [claimP_eq4_e4] at this; omega
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]; ring
  · intro h; exfalso; apply h; unfold claimP_eq4_R3
    simp only [Finset.mem_product, Finset.mem_range]; omega

theorem cc_v2 (n n' : (PMC.activePP pc → ℤ) × (PMC.activePP pc → ℤ)) (r j : ℕ)
    (hr : 2 ≤ r) (hrj : r + j ≤ pc.d) (hd : 3 ≤ pc.d) :
    ccP pc n n' ![0, pc.d, pc.d - r - j, r, 0] = AG pc (gPP pc n.2) (r, j, pc.d - r - j) := by
  unfold ccP
  have hsum : pc.d - r - j + (r + j) = pc.d := by omega
  rw [Finset.sum_eq_single (r, j, pc.d - r - j)]
  · have h1 : (![0, pc.d, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e1 (r, j, pc.d - r - j) := by
      intro h; have := congrFun h 1; simp [claimP_eq4_e1] at this; omega
    have h2 : (![0, pc.d, pc.d - r - j, r, 0] : Fin 5 → ℕ) = claimP_eq4_e2 (r, j, pc.d - r - j) := by
      unfold claimP_eq4_e2; simp only [hsum]
    have h3 : (![0, pc.d, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e3 (r, j, pc.d - r - j) := by
      intro h; have := congrFun h 3; simp [claimP_eq4_e3] at this; omega
    have h4 : (![0, pc.d, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e4 (r, j, pc.d - r - j) := by
      intro h; have := congrFun h 3; simp [claimP_eq4_e4] at this; omega
    rw [if_neg h1, if_pos h2, if_neg h3, if_neg h4]; ring
  · rintro ⟨r', j', n0⟩ _ ht
    have h1 : (![0, pc.d, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e1 (r', j', n0) := by
      intro h; have := congrFun h 1; simp [claimP_eq4_e1] at this; omega
    have h2 : (![0, pc.d, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e2 (r', j', n0) := by
      intro h
      have a1 := congrFun h 1; have a2 := congrFun h 2; have a3 := congrFun h 3
      simp [claimP_eq4_e2] at a1 a2 a3
      apply ht; simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> omega
    have h3 : (![0, pc.d, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e3 (r', j', n0) := by
      intro h; have := congrFun h 3; simp [claimP_eq4_e3] at this; omega
    have h4 : (![0, pc.d, pc.d - r - j, r, 0] : Fin 5 → ℕ) ≠ claimP_eq4_e4 (r', j', n0) := by
      intro h; have := congrFun h 3; simp [claimP_eq4_e4] at this; omega
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]; ring
  · intro h; exfalso; apply h; unfold claimP_eq4_R3
    simp only [Finset.mem_product, Finset.mem_range]; omega

/-- summing `f (x + c)` over `x ∈ [0, L)` is summing `f` over `[c, c + L)`. -/
theorem range_shift_sum (L : ℕ) (c : ℤ) (f : ℤ → ℂ) :
    ∑ x ∈ range L, f ((x : ℤ) + c) = ∑ z ∈ Ico c (c + (L : ℤ)), f z := by
  apply Finset.sum_nbij' (fun x : ℕ => (x : ℤ) + c) (fun z : ℤ => (z - c).toNat)
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ico] at hx ⊢
    omega
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ico] at hz ⊢
    omega
  · intro x _; simp
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_Ico] at hz
    omega
  · intro x _; rfl

/-- box corners in `(k₁, k₂, y, M, M')`: the `y`-window starts at `ρ₀`. -/
def baP : Fin 5 → ℤ :=
  ![(pc.K : ℤ), (pc.K : ℤ), ρ (lab0 q), (claimP_eq4_p0 pc : ℤ), (claimP_eq4_p0 pc : ℤ)]

set_option maxHeartbeats 2000000 in
/-- **PROVED**: the `(k₁, k₂, x, M, M')` sum as a sum over the shifted box `(k₁, k₂, y, M, M')`. -/
theorem box5 (n n' : (PMC.activePP pc → ℤ) × (PMC.activePP pc → ℤ)) :
    ∑ ξ ∈ claimP_eq4_Xi pc, ∑ m ∈ pc.base.Mset, ∑ m' ∈ pc.base.Mset,
        Spec.e (PhiP pc ρ n ξ m - PhiP pc ρ n' ξ m') =
      ∑ w ∈ Fintype.piFinset (fun i : Fin 5 =>
          Ico (baP pc ρ i) (baP pc ρ i + ((claimP_eq4_bL pc i : ℕ) : ℤ))),
        Spec.e (∑ v ∈ Fintype.piFinset (fun _ : Fin 5 => range (3 * pc.d + 1)),
          ccP pc n n' v * ∏ i, (((w i : ℤ)) : ℝ) ^ (v i)) := by
  set F : (Fin 5 → ℤ) → ℂ := fun w => Spec.e (∑ v ∈ Fintype.piFinset
    (fun _ : Fin 5 => range (3 * pc.d + 1)),
      ccP pc n n' v * ∏ i, (((w i : ℤ)) : ℝ) ^ (v i)) with hF
  rw [claimP_eq4_sum_pi5]
  simp only [baP, claimP_eq4_bL, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]
  have h1 : ∀ (k1 k2 x m m' : ℕ), Spec.e (PhiP pc ρ n (k1, k2, x) m -
      PhiP pc ρ n' (k1, k2, x) m')
      = F ![(k1 : ℤ), (k2 : ℤ), (x : ℤ) + ρ (lab0 q), (m : ℤ), (m' : ℤ)] := by
    intro k1 k2 x m m'
    rw [hF, phase5]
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

end PPE

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.PPE.Phi1_poly
#print axioms H4P.HL.UR.DC.IntMCPD.PPE.phase5
#print axioms H4P.HL.UR.DC.IntMCPD.PPE.cc_v1
#print axioms H4P.HL.UR.DC.IntMCPD.PPE.cc_v2
#print axioms H4P.HL.UR.DC.IntMCPD.PPE.box5
