import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_BlockDel_wip
import DigitSums.H4.IntPUniformBDensity

/-!
# App. G, pairs (`d ≥ 3`), §8: `BlockDelMCPP` PROVED (reduction to the public abstract pair §8)

The public pair §8 (`H4.IntPU.BCorePU`, proved from `bDeletePU_holds`, `bUniformPU_holds`,
`bDensityPU_holds`, `bJYPU_holds`, `bKboundPU_holds`) is stated for ABSTRACT affine data
`claimP_block_deletion_Smp N'` (quotients `m`, slopes `a` at the `2^{N'}` corners `Fin N' → Bool`,
sign `cpow`) passing the abstract tests `claimP_block_deletion_T9`.  The pair corner family is the
instance `N' = N + (1 + q)`: corner `(ω, j, ι)` carries the data of the family corner
`(ω, (j ⊕ fl ι, ι))` with `fl ι = parity(ε ι + |ι| + ε lab0)`.  This bijection turns the family
signs `cpow ω ∘ conjPow (ε ι) ∘ conj^i` into `cpow` of the abstract corner, up to one global
`conjPow (ε lab0)`, and sends the distinguished corner `(0, (false, lab0))` to the zero corner.

* `tmeanPP_eq`: `tmeanPP = ‖avg_Y FFP‖` (port of `MC.tmeanP_eq`, via `flow_splitP`);
* `FFP_eq`: `FFP = e(Spoly) · GP` (port of `MC.FF_eq`);
* `GP_eq`: `GP = conjPow (ε lab0) F0` of the abstract instance `spP`;
* `T9_of_pass9PP`: `pass9PP` gives the abstract tests of `spP`;
* **`blockDelMCPP_holds`** (`d ≥ 3`, `u > 0`): `BlockDelMCPP b hb d γ D q u`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace PB

/-! ### conjugation bookkeeping -/

theorem conjPow_add (a b : ℕ) (z : ℂ) : conjPow (a + b) z = conjPow a (conjPow b z) := by
  unfold conjPow
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb, Nat.even_add]

theorem conjPow_par {a b : ℕ} (h : (Even a ↔ Even b)) (z : ℂ) : conjPow a z = conjPow b z := by
  unfold conjPow
  by_cases ha : Even a
  · simp [ha, h.1 ha]
  · simp [ha, show ¬Even b from fun hb => ha (h.2 hb)]

theorem conjPow_one (z : ℂ) : conjPow 1 z = (starRingEnd ℂ) z := by
  unfold conjPow; simp

theorem conjPow_zero (z : ℂ) : conjPow 0 z = z := by
  unfold conjPow; simp

theorem conjPow_invol (a : ℕ) (z : ℂ) : conjPow a (conjPow a z) = z := by
  rw [← conjPow_add]; unfold conjPow; simp

/-- number of `true` coordinates. -/
def nT {n : ℕ} (ω : Fin n → Bool) : ℕ := (Finset.univ.filter (fun i => ω i = true)).card

theorem cpow_eq_conjPow {n : ℕ} (ω : Fin n → Bool) (z : ℂ) : H4.cpow ω z = conjPow (nT ω) z := rfl

theorem nT_append {m n : ℕ} (a : Fin m → Bool) (c : Fin n → Bool) :
    nT (Fin.append a c) = nT a + nT c := by
  unfold nT
  simp only [Finset.card_filter]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem cpow_append {m n : ℕ} (a : Fin m → Bool) (c : Fin n → Bool) (z : ℂ) :
    H4.cpow (Fin.append a c) z = H4.cpow a (H4.cpow c z) := by
  rw [cpow_eq_conjPow, cpow_eq_conjPow, cpow_eq_conjPow, nT_append, conjPow_add]

theorem nT_zero {n : ℕ} : nT (fun _ : Fin n => false) = 0 := by
  unfold nT; simp

theorem cpow_conjPow_comm {n : ℕ} (ω : Fin n → Bool) (k : ℕ) (z : ℂ) :
    H4.cpow ω (conjPow k z) = conjPow k (H4.cpow ω z) := by
  rw [cpow_eq_conjPow, cpow_eq_conjPow, ← conjPow_add, ← conjPow_add, Nat.add_comm]

/-! ### `tmeanPP = ‖avg_Y FFP‖` -/

section tmean

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
  (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ)

theorem sb_eq_spec (b : ℕ) (z : ℤ) (hz : 0 ≤ z) : sb b z = H4.Spec.sb b z := by
  unfold sb H4.Spec.sb
  congr 2
  omega

/-- **`tmeanPP = ‖avg_Y FFP‖`** (port of `MC.tmeanP_eq`): the digits below `A` of every label
`(i, ι)` are constant in `y` and drop out. -/
theorem tmeanPP_eq (hb : 2 ≤ pc.b) (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) :
    PMC.tmeanPP pc ρ s γ ε Rp x M k1 k2 u t t' =
      ‖H4.avg pc.base.Y (FFP pc ρ s x M k1 k2 u t t' ε γ Rp)‖ := by
  set K0 : ℂ := ∏ ω : Fin N → Bool, H4.cpow ω (∏ ι : Fin q → Bool, conjPow (ε ι)
      (H4.Spec.e (γ * (H4.Spec.sb pc.b ((lP pc ρ k1 k2 (ω, (false, ι))).eval
          (pc.base.zc s.toSched x M u t t' ω) % (pc.base.Q : ℤ)) : ℝ)) *
       H4.Spec.e ((-γ) * (H4.Spec.sb pc.b ((lP pc ρ k1 k2 (ω, (true, ι))).eval
          (pc.base.zc s.toSched x M u t t' ω) % (pc.base.Q : ℤ)) : ℝ)))) with hK0
  have hK0n : ‖K0‖ = 1 := by
    rw [hK0, norm_prod]
    refine Finset.prod_eq_one fun ω _ => ?_
    rw [H4.GCSAux.norm_cpow, norm_prod]
    exact Finset.prod_eq_one fun ι _ => by
      rw [norm_conjPow, norm_mul, H4.norm_e, H4.norm_e, one_mul]
  have hA0 : (0 : ℤ) < (pc.b : ℤ) ^ (2 * pc.base.A) := by
    have : (0 : ℤ) < pc.b := by exact_mod_cast (show 0 < pc.b by omega)
    positivity
  have hfac : ∀ y : ℕ, ∏ ω : Fin N → Bool,
      H4.cpow ω (PMC.FlowF pc ρ γ ε Rp k1 k2
        (pc.base.zc s.toSched x M u t t' ω + (pc.base.Q : ℤ) * y))
        = K0 * FFP pc ρ s x M k1 k2 u t t' ε γ Rp (y : ℤ) := by
    intro y
    rw [hK0]
    unfold FFP
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ω _ => ?_
    rw [← H4.cpow_mul']
    congr 1
    unfold PMC.FlowF
    have h2 : ∀ ι : Fin q → Bool,
        conjPow (ε ι) (e (γ * (sb pc.b (pc.P.eval ((k1 : ℤ) *
          (pc.base.zc s.toSched x M u t t' ω + (pc.base.Q : ℤ) * y + ρ ι))
            % (pc.b : ℤ) ^ (2 * pc.base.A)) : ℝ)
          - γ * (sb pc.b (pc.P.eval ((k2 : ℤ) *
          (pc.base.zc s.toSched x M u t t' ω + (pc.base.Q : ℤ) * y + ρ ι))
            % (pc.b : ℤ) ^ (2 * pc.base.A)) : ℝ)))
        = conjPow (ε ι)
            (H4.Spec.e (γ * (H4.Spec.sb pc.b ((lP pc ρ k1 k2 (ω, (false, ι))).eval
              (pc.base.zc s.toSched x M u t t' ω) % (pc.base.Q : ℤ)) : ℝ)) *
             H4.Spec.e ((-γ) * (H4.Spec.sb pc.b ((lP pc ρ k1 k2 (ω, (true, ι))).eval
              (pc.base.zc s.toSched x M u t t' ω) % (pc.base.Q : ℤ)) : ℝ))) *
          conjPow (ε ι)
            (H4.Spec.e (γ * (H4.Spec.sb pc.b ((mFP pc ρ s x M k1 k2 u t t' (ω, (false, ι))
              + aFP pc ρ s x M k1 k2 u t t' (ω, (false, ι)) * y) % (pc.base.Q : ℤ)) : ℝ)) *
             H4.Spec.e (-(γ * (H4.Spec.sb pc.b ((mFP pc ρ s x M k1 k2 u t t' (ω, (true, ι))
              + aFP pc ρ s x M k1 k2 u t t' (ω, (true, ι)) * y) % (pc.base.Q : ℤ)) : ℝ)))) := by
      intro ι
      rw [← conjPow_mul]
      congr 1
      have s1 := flow_splitP pc ρ s x M k1 k2 u t t' hb false ι γ ω y
      have s2 := flow_splitP pc ρ s x M k1 k2 u t t' hb true ι (-γ) ω y
      simp only [kOf, Bool.false_eq_true, ite_false, ite_true] at s1 s2
      rw [sb_eq_spec _ _ (Int.emod_nonneg _ hA0.ne'), sb_eq_spec _ _ (Int.emod_nonneg _ hA0.ne'),
        e_eq_spec, sub_eq_add_neg, H4.e_add, ← neg_mul, s1, s2, neg_mul]
      ring_nf
    rw [Finset.prod_congr rfl (fun ι _ => h2 ι), Finset.prod_mul_distrib, e_eq_spec]
    push_cast
    ring
  unfold PMC.tmeanPP H4.avg
  rw [H4.Ico_sum_eq_range, Finset.sum_congr rfl (fun y _ => hfac y)]
  rw [← Finset.mul_sum, mul_left_comm, norm_mul, hK0n, one_mul]

end tmean

/-! ### `FFP = e(Spoly) · GP` and the abstract instance -/

section inst

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
  (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.base.H → ℕ) (t t' : Fin N → ℕ)

/-- the digit factor of a corner (no sign). -/
def EP (γ : ℝ) (c : CorP N q) (y : ℤ) : ℂ :=
  H4.Spec.e (γ * (H4.Spec.sb pc.b ((mFP pc ρ s x M k1 k2 u t t' c
    + aFP pc ρ s x M k1 k2 u t t' c * y) % (pc.base.Q : ℤ)) : ℝ))

/-- the family digit part: dilate 2 conjugated, label `ι` conjugated `ε ι` times, path `cpow`. -/
def GP (ε : (Fin q → Bool) → ℕ) (γ : ℝ) : ℤ → ℂ := fun y =>
  ∏ ω : Fin N → Bool, H4.cpow ω (∏ ι : Fin q → Bool, conjPow (ε ι)
    (EP pc ρ s x M k1 k2 u t t' γ (ω, (false, ι)) y *
      (starRingEnd ℂ) (EP pc ρ s x M k1 k2 u t t' γ (ω, (true, ι)) y)))

theorem FFP_eq (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (y : ℤ) :
    FFP pc ρ s x M k1 k2 u t t' ε γ Rp y =
      H4.Spec.e ((claim_block_deletion_Spoly pc.base s.toSched x M u t t' Rp).eval (y : ℝ)) *
        GP pc ρ s x M k1 k2 u t t' ε γ y := by
  have hA : ∏ ω : Fin N → Bool, H4.cpow ω (H4.Spec.e (Rp.eval
      (((pc.base.zc s.toSched x M u t t' ω + (pc.base.Q : ℤ) * y : ℤ)) : ℝ)))
      = H4.Spec.e ((claim_block_deletion_Spoly pc.base s.toSched x M u t t' Rp).eval (y : ℝ)) := by
    simp_rw [H4.cpow_e, H4.prod_e]
    congr 1
    simp only [claim_block_deletion_Spoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun ω _ => ?_
    push_cast
    ring_nf
  have hB : ∀ ω : Fin N → Bool, ∀ ι : Fin q → Bool,
      H4.Spec.e (-(γ * (H4.Spec.sb pc.b ((mFP pc ρ s x M k1 k2 u t t' (ω, (true, ι))
            + aFP pc ρ s x M k1 k2 u t t' (ω, (true, ι)) * y) % (pc.base.Q : ℤ)) : ℝ)))
        = (starRingEnd ℂ) (H4.Spec.e (γ * (H4.Spec.sb pc.b ((mFP pc ρ s x M k1 k2 u t t'
            (ω, (true, ι)) + aFP pc ρ s x M k1 k2 u t t' (ω, (true, ι)) * y)
              % (pc.base.Q : ℤ)) : ℝ))) := by
    intro ω ι; rw [H4.conj_e]
  unfold FFP GP EP
  simp only [hB]
  rw [← hA, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun ω _ => H4.cpow_mul' _ _ _

/-- the label flip of the encoding. -/
def flP (ε : (Fin q → Bool) → ℕ) (ι : Fin q → Bool) : Bool :=
  decide (¬ Even (ε ι + nT ι + ε (lab0 q)))

/-- the family corner carried by the abstract corner `(ω, j, ι)`. -/
def decP (ε : (Fin q → Bool) → ℕ)
    (p : (Fin N → Bool) × ((Fin 1 → Bool) × (Fin q → Bool))) : CorP N q :=
  (p.1, (xor (p.2.1 0) (flP ε p.2.2), p.2.2))

/-- the abstract corner coordinates `Fin (N + (1 + q))`. -/
def encE (N q : ℕ) :
    (Fin N → Bool) × ((Fin 1 → Bool) × (Fin q → Bool)) ≃ (Fin (N + (1 + q)) → Bool) :=
  (Equiv.prodCongr (Equiv.refl _) (Fin.appendEquiv 1 q)).trans (Fin.appendEquiv N (1 + q))

theorem encE_apply (p : (Fin N → Bool) × ((Fin 1 → Bool) × (Fin q → Bool))) :
    encE N q p = Fin.append p.1 (Fin.append p.2.1 p.2.2) := by
  simp [encE]
  rfl

/-- the abstract instance of the pair family sample. -/
def spP (ε : (Fin q → Bool) → ℕ) : claimP_block_deletion_Smp (N + (1 + q)) :=
  ⟨fun w => mFP pc ρ s x M k1 k2 u t t' (decP ε ((encE N q).symm w)),
   fun w => aFP pc ρ s x M k1 k2 u t t' (decP ε ((encE N q).symm w))⟩

/-- one label: the two abstract corners `j = 0, 1` against the family pair of dilates. -/
theorem pair_key (E : Bool → ℂ) (e0 ei n : ℕ) :
    conjPow 1 (conjPow n (E (xor true (decide (¬ Even (ei + n + e0)))))) *
      conjPow n (E (xor false (decide (¬ Even (ei + n + e0)))))
      = conjPow e0 (conjPow ei (E false * (starRingEnd ℂ) (E true))) := by
  rw [conjPow_mul, conjPow_mul, ← conjPow_one (E true), ← conjPow_add, ← conjPow_add,
    ← conjPow_add, ← conjPow_add]
  by_cases h : Even (ei + n + e0)
  · simp only [h, not_true_eq_false, decide_false, Bool.xor_false]
    rw [mul_comm]
    congr 1
    · exact conjPow_par (by
        rw [Nat.even_add]; constructor <;> intro h' <;>
          simp_all [Nat.even_add] <;> tauto) _
    · exact conjPow_par (by
        simp only [Nat.even_add] at h ⊢; simp only [Nat.even_add_one]; tauto) _
  · simp only [h, not_false_eq_true, decide_true, Bool.xor_true, Bool.not_true, Bool.not_false]
    congr 1
    · exact conjPow_par (by
        simp only [Nat.even_add] at h ⊢; tauto) _
    · exact conjPow_par (by
        simp only [Nat.even_add] at h ⊢; simp only [Nat.even_add_one]; tauto) _

theorem nT_const_true : nT (fun _ : Fin 1 => true) = 1 := by
  unfold nT; simp

theorem nT_const_false : nT (fun _ : Fin 1 => false) = 0 := nT_zero

/-- **the abstract digit part is the family digit part, up to one global conjugation**. -/
theorem F0_eq (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (y : ℤ) :
    claimP_block_deletion_F0 pc.base (spP pc ρ s x M k1 k2 u t t' ε) γ y =
      conjPow (ε (lab0 q)) (GP pc ρ s x M k1 k2 u t t' ε γ y) := by
  have hterm : ∀ p : (Fin N → Bool) × ((Fin 1 → Bool) × (Fin q → Bool)),
      H4.cpow (encE N q p) (H4.Spec.e (γ * (H4.Spec.sb pc.base.b
        ((claimP_block_deletion_m pc.base (spP pc ρ s x M k1 k2 u t t' ε) (encE N q p)
          + claimP_block_deletion_a pc.base (spP pc ρ s x M k1 k2 u t t' ε) (encE N q p) * y)
            % (pc.base.Q : ℤ)) : ℝ)))
      = H4.cpow p.1 (H4.cpow p.2.1 (H4.cpow p.2.2
          (EP pc ρ s x M k1 k2 u t t' γ (decP ε p) y))) := by
    intro p
    have hs : (encE N q).symm (encE N q p) = p := Equiv.symm_apply_apply _ _
    simp only [claimP_block_deletion_m, claimP_block_deletion_a, spP, hs]
    rw [encE_apply, cpow_append, cpow_append]
    rfl
  unfold claimP_block_deletion_F0
  rw [← (encE N q).prod_comp, Finset.prod_congr rfl (fun p _ => hterm p), Fintype.prod_prod_type]
  unfold GP
  rw [MC.conjPow_prod]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [← claim_block_deletion_cpow_prod, ← cpow_conjPow_comm]
  congr 1
  rw [Fintype.prod_prod_type, Finset.prod_comm, MC.conjPow_prod]
  refine Finset.prod_congr rfl fun ι _ => ?_
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.prod_comp, Fintype.prod_bool]
  have hj : ∀ c : Bool, ((Equiv.funUnique (Fin 1) Bool).symm c) = fun _ => c := by
    intro c; funext i; simp
  simp only [hj, decP, cpow_eq_conjPow, nT_const_true, nT_const_false, conjPow_zero]
  exact pair_key (fun i => EP pc ρ s x M k1 k2 u t t' γ (ω, (i, ι)) y) (ε (lab0 q)) (ε ι) (nT ι)

theorem encE_zero : encE N q ((fun _ => false), ((fun _ => false), lab0 q)) = fun _ => false := by
  rw [encE_apply]
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
  · rw [Fin.append_right]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]; rfl

theorem flP_lab0 (ε : (Fin q → Bool) → ℕ) : flP ε (lab0 q) = false := by
  unfold flP
  have : nT (lab0 q) = 0 := nT_zero
  rw [this, Nat.add_zero]
  simp

theorem decP_zero (ε : (Fin q → Bool) → ℕ) :
    decP ε ((encE N q).symm (fun _ => false)) = ((fun _ => false), (false, lab0 q)) := by
  rw [← encE_zero, Equiv.symm_apply_apply]
  simp [decP, flP_lab0]

/-- **`pass9PP` gives the abstract tests of the instance `spP`**. -/
theorem T9_of_pass9PP (ℓ : ℝ) (ε : (Fin q → Bool) → ℕ)
    (hp : PMC.pass9PP pc ρ s ℓ x M k1 k2 u t t') :
    claimP_block_deletion_T9 pc.base ℓ (spP pc ρ s x M k1 k2 u t t' ε) := by
  intro l n hl1 hl2 hn1 hn2 v hv ω'
  set p := (encE N q).symm ω' with hpdef
  have hω' : ω' = encE N q p := by rw [hpdef, Equiv.apply_symm_apply]
  obtain ⟨h1, h2, h3⟩ := hp l n hl1 hl2 hn1 hn2 v hv p.1 (xor (p.2.1 0) (flP ε p.2.2)) p.2.2
  have ha : ∀ w, ((claimP_block_deletion_a pc.base (spP pc ρ s x M k1 k2 u t t' ε) w : ℤ) : ℝ)
      = (((derivative (PMC.labC pc ρ (kOf k1 k2 (decP ε ((encE N q).symm w)).2.1)
          (decP ε ((encE N q).symm w)).2.2).P).eval
            (pc.base.zc s.toSched x M u t t' (decP ε ((encE N q).symm w)).1) : ℤ) : ℝ) := by
    intro w; rfl
  have h0 := decP_zero (N := N) (q := q) ε
  beta_reduce at h1 h2 h3 ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [ha, ← hpdef]; exact h1
  · rw [ha, h0]; exact h2
  · rcases h3 with ⟨⟨hω, hi, hι⟩, he⟩ | h3
    · left
      refine ⟨?_, he⟩
      have hj : p.2.1 0 = false := by
        rw [hι, flP_lab0] at hi; simpa using hi
      have hj' : p.2.1 = fun _ => false := by
        funext i; rw [Subsingleton.elim i 0]; exact hj
      rw [hω', ← encE_zero]
      congr 1
      ext1
      · exact hω
      · ext1
        · exact hj'
        · exact hι
    · right
      rw [ha, ha, h0, ← hpdef]
      exact h3

/-- the twist of the abstract instance: `± Spoly` (sign `(-1)^{ε lab0}`). -/
def RpP (ε : (Fin q → Bool) → ℕ) (Rp : ℝ[X]) : ℝ[X] :=
  Polynomial.C (if Even (ε (lab0 q)) then (1 : ℝ) else -1) *
    claim_block_deletion_Spoly pc.base s.toSched x M u t t' Rp

theorem RpP_deg (ε : (Fin q → Bool) → ℕ) (Rp : ℝ[X]) :
    (RpP pc s x M u t t' ε Rp).natDegree ≤ Rp.natDegree :=
  (Polynomial.natDegree_C_mul_le _ _).trans (claim_block_deletion_Spoly_deg _ _ _ _ _ _ _ _)

/-- **`tmeanPP` is the abstract pair mean of the instance `spP`**. -/
theorem tmeanPP_eq_abs (hb : 2 ≤ pc.b) (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) :
    PMC.tmeanPP pc ρ s γ ε Rp x M k1 k2 u t t' =
      ‖H4.avg pc.base.Y (fun y : ℤ => H4.Spec.e ((RpP pc s x M u t t' ε Rp).eval (y : ℝ)) *
        claimP_block_deletion_F0 pc.base (spP pc ρ s x M k1 k2 u t t' ε) γ y)‖ := by
  rw [tmeanPP_eq pc ρ s x M k1 k2 u t t' hb, ← MC.norm_avg_conjPow (ε (lab0 q))]
  congr 2
  funext y
  rw [FFP_eq, F0_eq, conjPow_mul, MC.conjPow_e]
  congr 2
  unfold RpP
  rw [Polynomial.eval_mul, Polynomial.eval_C]

end inst

end PB

/-! ### `BlockDelMCPP` -/

open PB in
/-- **PROVED** (`d ≥ 3`, `u > 0`): `BlockDelMCPP` (G3 §8 for the pair corner family). The public
pair §8 core `BCorePU` (proved from its five uniform inputs) applied to the abstract instance
`spP` with `N + (1 + q)` corner coordinates; `Kmax` is `BCorePU`'s at `Nmax + (1 + q)`, the
saving is `BCorePU`'s, and the offset exponent `η` is free (`η = 1`: the offsets enter only
through the tests (9), which `pass9PP` supplies). -/
theorem blockDelMCPP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (D q : ℕ) (u : ℝ)
    (hu : 0 < u) : BlockDelMCPP b hb d γ D q u := by
  have hC : BCorePU b hb d γ D u := bCorePU_of b hb d γ D u
    (bDeletePU_holds b hb d hd γ D u hu) (bUniformPU_holds b hb d hd γ D u hu)
    (bDensityPU_holds b hb d hd D u hu) (bJYPU_holds b hb d hd u hu)
    (bKboundPU_holds b hb d hd u hu)
  refine pregimeUP_mono (pregimeUP_of_U hC) ?_
  rintro pp ⟨ℓ0, hℓ0, H⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨Kmax, H2⟩ := H ℓ hℓ hℓ' (Nmax + (1 + q))
  refine ⟨Kmax, fun ρc hρ hρ' => ?_⟩
  obtain ⟨c, hc, H3⟩ := H2 ρc hρ hρ'
  refine ⟨c, hc, 1, one_pos, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC0, ν0, H4⟩ := H3 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨C, hC0, ν0, fun ν hν K hK Rf hRf ρ hF ε N hN s hs k1 hk1 k2 hk2 x hx M hM uu huu
    t ht t' ht' hp => ?_⟩
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  obtain ⟨K', h1, h2, h3⟩ := H4 ν hν K hK (RpP pc s x M uu t t' ε (Rf k1 k2))
    ((RpP_deg pc s x M uu t t' ε (Rf k1 k2)).trans (hRf k1 k2)) (N + (1 + q)) (by omega)
    (spP pc ρ s x M k1 k2 uu t t' ε) (T9_of_pass9PP pc ρ s x M k1 k2 uu t t' ℓ ε hp)
  refine ⟨K', h1, h2, ?_⟩
  rw [tmeanPP_eq_abs pc ρ s x M k1 k2 uu t t' hb ε γ (Rf k1 k2)]
  exact h3

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.PB.tmeanPP_eq
#print axioms H4P.HL.UR.DC.IntMCPD.PB.FFP_eq
#print axioms H4P.HL.UR.DC.IntMCPD.PB.pair_key
#print axioms H4P.HL.UR.DC.IntMCPD.PB.F0_eq
#print axioms H4P.HL.UR.DC.IntMCPD.PB.T9_of_pass9PP
#print axioms H4P.HL.UR.DC.IntMCPD.PB.tmeanPP_eq_abs
#print axioms H4P.HL.UR.DC.IntMCPD.blockDelMCPP_holds
