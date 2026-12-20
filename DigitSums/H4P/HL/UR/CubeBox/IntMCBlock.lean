import DigitSums.H4P.HL.UR.CubeBox.IntMCLow

/-!
# mcL (App. G plan, G3-CORNERS §8): block deletion for the corner family, sample-level objects

The family analogues of INT §8's sample-level objects (`claim_block_deletion_m, _a, _F, _F0,
_phi, _g, _del, _steps, _K, _Tstep, _T, _π, _alpha`), with corners `(path ω, label ι)`:

* slope and quotient at a corner: `aF = P_ι'(z_ω)`, `mF = ⌊P_ι(z_ω)/Q⌋`, `P_ι = P(m · + ρ ι)`
  (the polynomial of `MC.labCtx`), sign `cpow ω ∘ conjPow (ε ι)`;
* `FF` (the `y`-function of `tmeanP`, twist once per path), `F0F` (digit part), `phiF`, `gF`
  (the retained block: corner `(0, lab0)`, block ending at `B`), the steps: one per (corner,
  block) except the retained one, then `D + 2` unrestricted steps.

PROVED here: `tmeanP_eq` (`tmeanP = ‖avg_Y FF‖`, the constant low digits drop out, label by
label through `claim_block_deletion_flow` for `labCtx`), `FF_eq` (`FF = e(Spoly) · F0F`, the
public `Spoly` since the twist sits once per path), `FF_norm`, `KF_ge`, `KF_le`, `TstepF_zero`,
`TstepF_bound`, `πF_nonneg`, `πF_sum`, `cube_conjPow` / `avg_conjPow` (a conjugated block has the
same cube norm).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4.Int H4.IntU
open scoped Classical

namespace MC

/-- corners of the family: (terminal path, label). -/
abbrev Cor (N q : ℕ) := (Fin N → Bool) × (Fin q → Bool)

/-- the distinguished corner `(0, lab0)`. -/
def cor0 (N q : ℕ) : Cor N q := ((fun _ => false), lab0 q)

/-- the sign of a corner: path conjugation, then label conjugation. -/
noncomputable def sgnF {N q : ℕ} (ε : (Fin q → Bool) → ℕ) (c : Cor N q) (z : ℂ) : ℂ :=
  H4.cpow c.1 (conjPow (ε c.2) z)

section sampleF

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (ms : MSched ct.H N q)
  (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ)

/-- `⌊P_ι(z_ω)/Q⌋`. -/
noncomputable def mF (c : Cor N q) : ℤ :=
  (labCtx ct m ρ c.2).P.eval (ct.zc ms.s x M u t t' c.1) / (ct.Q : ℤ)

/-- the slope `a_{ω,ι} = P_ι'(z_ω)`. -/
noncomputable def aF (c : Cor N q) : ℤ :=
  (derivative (labCtx ct m ρ c.2).P).eval (ct.zc ms.s x M u t t' c.1)

/-- the `y`-function of `tmeanP` (affine phases at every corner, twist once per path). -/
noncomputable def FF (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) : ℤ → ℂ := fun y =>
  ∏ ω : Fin N → Bool, H4.cpow ω
    (H4.Spec.e (Rp.eval (((ct.zc ms.s x M u t t' ω + (ct.Q : ℤ) * y : ℤ)) : ℝ)) *
      ∏ ι : Fin q → Bool, conjPow (ε ι)
        (H4.Spec.e (γ * (H4.Spec.sb ct.b ((mF ct m ρ ms x M u t t' (ω, ι)
          + aF ct m ρ ms x M u t t' (ω, ι) * y) % (ct.Q : ℤ)) : ℝ))))

/-- the digit part (no twist), as a product over corners. -/
noncomputable def F0F (ε : (Fin q → Bool) → ℕ) (γ : ℝ) : ℤ → ℂ := fun y =>
  ∏ c : Cor N q, sgnF ε c (H4.Spec.e (γ * (H4.Spec.sb ct.b ((mF ct m ρ ms x M u t t' c
    + aF ct m ρ ms x M u t t' c * y) % (ct.Q : ℤ)) : ℝ)))

/-- the factor of the block `(c, v)`: digits `[prev v, v)` of `(mF c + aF c y) mod Q`, signed. -/
noncomputable def phiF (ε : (Fin q → Bool) → ℕ) (γ ℓ : ℝ) (p : Cor N q × ℕ) : ℤ → ℂ := fun y =>
  sgnF ε p.1 (H4.Spec.e (γ * ((Nat.digits ct.b ((((mF ct m ρ ms x M u t t' p.1
    + aF ct m ρ ms x M u t t' p.1 * y) % (ct.Q : ℤ)).toNat % ct.b ^ p.2)
      / ct.b ^ claim_block_deletion_prev ct ℓ p.2)).sum : ℝ)))

/-- the retained block: corner `(0, lab0)`, block ending at `B`. -/
noncomputable def gF (ε : (Fin q → Bool) → ℕ) (γ ℓ : ℝ) : ℤ → ℂ :=
  phiF ct m ρ ms x M u t t' ε γ ℓ (cor0 N q, ct.B)

/-- the deleted blocks: all `(corner, endpoint)` except the retained one. -/
noncomputable def delF (ℓ : ℝ) : Finset (Cor N q × ℕ) :=
  ((Finset.univ : Finset (Cor N q)) ×ˢ ct.endpts ℓ).filter
    (fun p => ¬ (p.1 = cor0 N q ∧ p.2 = ct.B))

/-- the `y`-steps: one per deleted block, then `D + 2` unrestricted steps. -/
noncomputable def stepsF (ℓ : ℝ) (D : ℕ) : List (Option (Cor N q × ℕ)) :=
  ((delF ct (N := N) (q := q) ℓ).toList.map some) ++ List.replicate (D + 2) none

noncomputable def KF (ℓ : ℝ) (D : ℕ) : ℕ := (stepsF ct (N := N) (q := q) ℓ D).length

/-- the draw set of one step (as INT §8 ¶1, at the corner's slope). -/
noncomputable def TstepF (ℓ ϱ : ℝ) : Option (Cor N q × ℕ) → Finset ℤ
  | none => (Finset.range ct.J).image (fun τ : ℕ => (τ : ℤ))
  | some p =>
    if p.2 = ct.v0 ℓ then
      ((Finset.range ct.J).filter (fun τ => ct.b ^ ct.v0 ℓ ∣ τ)).image (fun τ : ℕ => (τ : ℤ))
    else
      ((Finset.range ct.J).filter (fun τ : ℕ =>
        H4.dist1 ((aF ct m ρ ms x M u t t' p.1 : ℝ) * τ / (ct.b : ℝ) ^ p.2)
          ≤ (ct.L ℓ : ℝ) ^ (-1 - ϱ) / 10)).image (fun τ : ℕ => (τ : ℤ))

noncomputable def TF (ℓ ϱ : ℝ) (D : ℕ) : Fin (KF ct (N := N) (q := q) ℓ D) → Finset ℤ :=
  fun i => TstepF ct m ρ ms x M u t t' ℓ ϱ ((stepsF ct ℓ D).get i)

noncomputable def πF (ℓ ϱ : ℝ) (D : ℕ) : Fin (KF ct (N := N) (q := q) ℓ D) → ℤ → ℝ :=
  fun i τ => if τ ∈ TF ct m ρ ms x M u t t' ℓ ϱ D i then
    ((TF ct m ρ ms x M u t t' ℓ ϱ D i).card : ℝ)⁻¹ else 0

/-- projected directions `α_i = a_{(0, lab0)} h_i / U`. -/
noncomputable def alphaF {K : ℕ} (h : Fin K → ℤ) : Fin K → ℝ :=
  fun i => (aF ct m ρ ms x M u t t' (cor0 N q) : ℝ) * h i / (ct.b : ℝ) ^ ct.B

end sampleF

/-! ### Sample-level lemmas -/

theorem conjPow_mul (k : ℕ) (a c : ℂ) : conjPow k (a * c) = conjPow k a * conjPow k c := by
  unfold conjPow; split_ifs
  · rfl
  · exact map_mul _ _ _

theorem conjPow_prod (k : ℕ) {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    conjPow k (∏ i ∈ S, f i) = ∏ i ∈ S, conjPow k (f i) := by
  unfold conjPow; split_ifs <;> simp [map_prod]

theorem conjPow_e (k : ℕ) (s : ℝ) :
    conjPow k (H4.Spec.e s) = H4.Spec.e ((if Even k then (1 : ℝ) else -1) * s) := by
  unfold conjPow
  split_ifs
  · rw [one_mul]
  · rw [H4.conj_e]; congr 1; ring

theorem norm_spec_e (s : ℝ) : ‖H4.Spec.e s‖ = 1 := H4.norm_e s

theorem sgnF_mul {N q : ℕ} (ε : (Fin q → Bool) → ℕ) (c : Cor N q) (a z : ℂ) :
    sgnF ε c (a * z) = sgnF ε c a * sgnF ε c z := by
  unfold sgnF; rw [conjPow_mul, H4.cpow_mul']

theorem norm_sgnF {N q : ℕ} (ε : (Fin q → Bool) → ℕ) (c : Cor N q) (z : ℂ) :
    ‖sgnF ε c z‖ = ‖z‖ := by
  unfold sgnF; rw [H4.GCSAux.norm_cpow, norm_conjPow]

/-- the label polynomial evaluated: `P_ι(z) = P(m z + ρ ι)`. -/
theorem labCtx_eval (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) (ι : Fin q → Bool) (z : ℤ) :
    (labCtx ct m ρ ι).P.eval z = ct.P.eval ((m : ℤ) * z + ρ ι) := by
  show (ct.P.comp (Polynomial.C (m : ℤ) * Polynomial.X + Polynomial.C (ρ ι))).eval z = _
  rw [eval_comp]; simp

/-- the label factor of `flowFam` is `labCtx`'s `Flow` (twist `0`). -/
theorem flow_lab (ct : Ctx) (hb : 2 ≤ ct.b) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)
    (ι : Fin q → Bool) (γ : ℝ) (z : ℤ) :
    e (γ * (sb ct.b (ct.P.eval ((m : ℤ) * z + ρ ι) % (ct.b : ℤ) ^ (2 * ct.A)) : ℝ)) =
      (labCtx ct m ρ ι).Flow γ 0 z := by
  unfold Ctx.Flow
  rw [labCtx_eval, e_eq_spec]
  have hb0 : (0 : ℤ) < (ct.b : ℤ) ^ (2 * ct.A) := by positivity
  have h0 : 0 ≤ ct.P.eval ((m : ℤ) * z + ρ ι) % (ct.b : ℤ) ^ (2 * ct.A) :=
    Int.emod_nonneg _ hb0.ne'
  have hsb : sb ct.b (ct.P.eval ((m : ℤ) * z + ρ ι) % (ct.b : ℤ) ^ (2 * ct.A)) =
      H4.Spec.sb (labCtx ct m ρ ι).b (ct.P.eval ((m : ℤ) * z + ρ ι) % (ct.b : ℤ) ^ (2 * ct.A)) := by
    unfold sb H4.Spec.sb
    congr 2
    omega
  rw [hsb]
  simp only [eval_zero, add_zero]
  rfl

section lemmasF

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (ms : MSched ct.H N q)
  (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ)

theorem FF_norm (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (y : ℤ) :
    ‖FF ct m ρ ms x M u t t' ε γ Rp y‖ ≤ 1 := by
  unfold FF
  rw [norm_prod]
  refine le_of_eq (Finset.prod_eq_one fun ω _ => ?_)
  rw [H4.GCSAux.norm_cpow, norm_mul, norm_spec_e, one_mul, norm_prod]
  exact Finset.prod_eq_one fun ι _ => by rw [norm_conjPow, norm_spec_e]

/-- `FF = e(Spoly) · F0F` (the public `Spoly`: the twist sits once per path). -/
theorem FF_eq (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) (y : ℤ) :
    FF ct m ρ ms x M u t t' ε γ Rp y =
      H4.Spec.e ((claim_block_deletion_Spoly ct ms.s x M u t t' Rp).eval (y : ℝ)) *
        F0F ct m ρ ms x M u t t' ε γ y := by
  unfold FF F0F
  simp_rw [H4.cpow_mul', Finset.prod_mul_distrib]
  congr 1
  · simp_rw [H4.cpow_e, H4.prod_e]
    congr 1
    simp only [claim_block_deletion_Spoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun ω _ => ?_
    push_cast
    ring_nf
  · rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun ω _ => ?_
    rw [claim_block_deletion_cpow_prod]
    rfl

/-- **`tmeanP = ‖avg_Y FF‖`**: the digits below `A` of every label are constant in `y` and drop
out of the absolute value (`claim_block_deletion_flow` for each `labCtx`). -/
theorem tmeanP_eq (hb : 2 ≤ ct.b) (ε : (Fin q → Bool) → ℕ) (γ : ℝ) (Rp : ℝ[X]) :
    tmeanP ct m ρ ms ε γ Rp x M u t t' = ‖H4.avg ct.Y (FF ct m ρ ms x M u t t' ε γ Rp)‖ := by
  -- the constant
  set K0 : ℂ := ∏ ω : Fin N → Bool, H4.cpow ω (∏ ι : Fin q → Bool, conjPow (ε ι)
      (H4.Spec.e (γ * (H4.Spec.sb ct.b ((labCtx ct m ρ ι).P.eval (ct.zc ms.s x M u t t' ω)
        % (ct.Q : ℤ)) : ℝ)))) with hK0
  have hK0n : ‖K0‖ = 1 := by
    rw [hK0, norm_prod]
    refine Finset.prod_eq_one fun ω _ => ?_
    rw [H4.GCSAux.norm_cpow, norm_prod]
    exact Finset.prod_eq_one fun ι _ => by rw [norm_conjPow, norm_spec_e]
  have hfac : ∀ y : ℕ, ∏ ω : Fin N → Bool,
      H4.cpow ω (flowFam ct m ρ ε γ Rp (ct.zc ms.s x M u t t' ω + (ct.Q : ℤ) * y))
        = K0 * FF ct m ρ ms x M u t t' ε γ Rp (y : ℤ) := by
    intro y
    rw [hK0]
    unfold FF
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ω _ => ?_
    rw [← H4.cpow_mul']
    congr 1
    unfold flowFam
    have h2 : ∀ ι : Fin q → Bool, conjPow (ε ι) (e (γ * (sb ct.b (ct.P.eval ((m : ℤ) *
        (ct.zc ms.s x M u t t' ω + (ct.Q : ℤ) * y) + ρ ι) % (ct.b : ℤ) ^ (2 * ct.A)) : ℝ)))
        = conjPow (ε ι) (H4.Spec.e (γ * (H4.Spec.sb ct.b ((labCtx ct m ρ ι).P.eval
            (ct.zc ms.s x M u t t' ω) % (ct.Q : ℤ)) : ℝ))) *
          conjPow (ε ι) (H4.Spec.e (γ * (H4.Spec.sb ct.b ((mF ct m ρ ms x M u t t' (ω, ι)
            + aF ct m ρ ms x M u t t' (ω, ι) * y) % (ct.Q : ℤ)) : ℝ))) := by
      intro ι
      rw [← conjPow_mul]
      congr 1
      rw [flow_lab ct hb m ρ ι γ]
      refine (claim_block_deletion_flow (labCtx ct m ρ ι) hb γ 0 (ct.zc ms.s x M u t t' ω) y).trans ?_
      simp only [eval_zero, add_zero]
      rfl
    rw [Finset.prod_congr rfl (fun ι _ => h2 ι), Finset.prod_mul_distrib, e_eq_spec]
    push_cast
    ring
  unfold tmeanP H4.avg
  rw [H4.Ico_sum_eq_range, Finset.sum_congr rfl (fun y _ => hfac y)]
  rw [← Finset.mul_sum, mul_left_comm, norm_mul, hK0n, one_mul]

theorem KF_ge (ℓ : ℝ) (D : ℕ) : D + 2 ≤ KF ct (N := N) (q := q) ℓ D := by
  unfold KF stepsF; simp

theorem KF_le (ℓ : ℝ) (D : ℕ) :
    KF ct (N := N) (q := q) ℓ D ≤ 2 ^ N * 2 ^ q * (ct.endpts ℓ).card + D + 2 := by
  unfold KF stepsF delF
  simp only [List.length_append, List.length_map, Finset.length_toList, List.length_replicate]
  have h1 := Finset.card_filter_le ((Finset.univ : Finset (Cor N q)) ×ˢ ct.endpts ℓ)
    (fun p => ¬ (p.1 = cor0 N q ∧ p.2 = ct.B))
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin] at h1
  omega

theorem TstepF_zero (ℓ ϱ : ℝ) (hJ : 1 ≤ ct.J) (st : Option (Cor N q × ℕ)) :
    (0 : ℤ) ∈ TstepF ct m ρ ms x M u t t' ℓ ϱ st := by
  rcases st with _ | ⟨c, v⟩
  · simp only [TstepF, Finset.mem_image, Finset.mem_range]
    exact ⟨0, by omega, rfl⟩
  · simp only [TstepF]
    split_ifs
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact ⟨0, ⟨by omega, dvd_zero _⟩, rfl⟩
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      refine ⟨0, ⟨by omega, ?_⟩, rfl⟩
      simp only [Nat.cast_zero, mul_zero, zero_div]
      have : H4.dist1 0 = 0 := by simp [H4.dist1]
      rw [this]; positivity

theorem TstepF_bound (ℓ ϱ : ℝ) (st : Option (Cor N q × ℕ)) :
    ∀ τ ∈ TstepF ct m ρ ms x M u t t' ℓ ϱ st, |τ| ≤ ct.J := by
  intro τ hτ
  rcases st with _ | ⟨c, v⟩
  · simp only [TstepF, Finset.mem_image, Finset.mem_range] at hτ
    obtain ⟨n, hn, rfl⟩ := hτ; simp; omega
  · simp only [TstepF] at hτ
    split_ifs at hτ
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hτ
      obtain ⟨n, ⟨hn, _⟩, rfl⟩ := hτ; simp; omega
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hτ
      obtain ⟨n, ⟨hn, _⟩, rfl⟩ := hτ; simp; omega

theorem πF_nonneg (ℓ ϱ : ℝ) (D : ℕ) (i) (τ : ℤ) :
    0 ≤ πF ct m ρ ms x M u t t' ℓ ϱ D i τ := by
  unfold πF; split_ifs <;> positivity

theorem πF_sum (ℓ ϱ : ℝ) (D : ℕ) (hJ : 1 ≤ ct.J) (i) :
    ∑ τ ∈ TF ct m ρ ms x M u t t' ℓ ϱ D i, πF ct m ρ ms x M u t t' ℓ ϱ D i τ = 1 := by
  have hne : (0 : ℤ) ∈ TF ct m ρ ms x M u t t' ℓ ϱ D i :=
    TstepF_zero ct m ρ ms x M u t t' ℓ ϱ hJ _
  have hc : ((TF ct m ρ ms x M u t t' ℓ ϱ D i).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨0, hne⟩).ne'
  unfold πF
  rw [Finset.sum_congr rfl (fun τ hτ => if_pos hτ), Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ hc]

end lemmasF

/-- conjugation commutes with one differencing step. -/
theorem dstep_conjPow (k : ℕ) (s : ℤ) (g : ℤ → ℂ) :
    claim_block_deletion_dstep s (fun y => conjPow k (g y))
      = fun y => conjPow k (claim_block_deletion_dstep s g y) := by
  funext y
  unfold claim_block_deletion_dstep
  rw [conjPow_mul]
  congr 1
  unfold conjPow; split_ifs <;> simp

/-- a conjugated function has the conjugated cube. -/
theorem cube_conjPow (k : ℕ) : ∀ (K : ℕ) (h : Fin K → ℤ) (g : ℤ → ℂ),
    claim_block_deletion_cube K h (fun y => conjPow k (g y))
      = fun y => conjPow k (claim_block_deletion_cube K h g y) := by
  intro K
  induction K with
  | zero => intro h g; rfl
  | succ K ih =>
    intro h g
    show claim_block_deletion_cube K (Fin.tail h) (claim_block_deletion_dstep (h 0) _) = _
    rw [dstep_conjPow, ih]
    rfl

theorem norm_avg_conjPow (k : ℕ) (Y : ℕ) (g : ℤ → ℂ) :
    ‖H4.avg Y (fun y => conjPow k (g y))‖ = ‖H4.avg Y g‖ := by
  unfold conjPow
  split_ifs
  · rfl
  · unfold H4.avg
    rw [← map_sum, norm_mul, norm_mul, RCLike.norm_conj]

end MC

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MC.flow_lab
#print axioms H4P.HL.UR.DC.IntMC.MC.FF_norm
#print axioms H4P.HL.UR.DC.IntMC.MC.FF_eq
#print axioms H4P.HL.UR.DC.IntMC.MC.tmeanP_eq
#print axioms H4P.HL.UR.DC.IntMC.MC.KF_ge
#print axioms H4P.HL.UR.DC.IntMC.MC.KF_le
#print axioms H4P.HL.UR.DC.IntMC.MC.TstepF_bound
#print axioms H4P.HL.UR.DC.IntMC.MC.πF_sum
#print axioms H4P.HL.UR.DC.IntMC.MC.cube_conjPow
#print axioms H4P.HL.UR.DC.IntMC.MC.norm_avg_conjPow
