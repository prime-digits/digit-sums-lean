import DigitSums.H4P.HL.UR.CubeBox.IntMCQLow

/-!
# App. G, d = 2, §8: the label-product uniform base and its carry/density step (PROVED)

At d = 2 the `U`-blocks of all path-0 labels are retained (G3-CORNERS §15.4), so the uniform base
of INT §8 ¶3 (`H4.Int.claim_block_deletion_Phi`, the cube of `gU(θ) = e(γ s_b(⌊L {θ}⌋))`) is
replaced by the cube of the **label product**
`gUQ(θ) = Π_ι conj^{ε ι} gU(θ + σ_ι φ / L)` (`σ_ι = ρ_ι − ρ_{lab0}`, `φ` the sample's shift
parameter `MCQ.phiQ`).  This file proves the d = 2 analogues of INT's deterministic steps
(d1) and (d):

* `phiQ_carry` (port of `claim_block_deletion_carry`): `‖PhiQ α‖` is at most the sum over carry
  arrays `κ : vertex → label → Fin (K + 2)` of the absolute base means `baseQ` at the integer
  directions `nvec α` (vertex `v + ω·n + ⌊σ_ι φ⌋ + κ(ω, ι)`; the carry now also absorbs
  `{σ_ι φ}`, hence `K + 2` values instead of `K + 1`);
* `cfgCube_eq_baseQ`: `cfgCube = L^{-K} Σ_n baseQ n` (definitional);
* `phiQ_d` (port of `claim_block_deletion_d`): a density bound for `nvec(α h)` under the draw law
  gives `E ‖PhiQ(α h)‖ ≤ Dn Σ_κ cfgCube(κ)` — the terminal of `BlockDelMCQ`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open H4.Int
open scoped Classical

/-- the label-product uniform base function. -/
noncomputable def gUQ (b : ℕ) (γ : ℝ) (Lx : ℕ) {q : ℕ} (σ : (Fin q → Bool) → ℤ)
    (ε : (Fin q → Bool) → ℕ) (φ : ℝ) : ℝ → ℂ := fun θ =>
  ∏ ι : Fin q → Bool, conjPow (ε ι)
    (claim_block_deletion_gU b γ Lx (θ + (σ ι : ℝ) * φ / ((b ^ Lx : ℕ) : ℝ)))

/-- the `K`-cube of the label product with base replaced by uniform (fine grid, as
`claim_block_deletion_Phi`). -/
noncomputable def PhiQ (b : ℕ) (γ : ℝ) (Lx K : ℕ) {q : ℕ} (σ : (Fin q → Bool) → ℤ)
    (ε : (Fin q → Bool) → ℕ) (φ : ℝ) (α : Fin K → ℝ) : ℂ :=
  ((b ^ Lx : ℕ) : ℂ)⁻¹ * ∑ r ∈ Finset.range (b ^ Lx), (((b ^ Lx : ℕ) : ℂ)⁻¹ *
    ∑ x ∈ Finset.range (b ^ Lx), claim_block_deletion_cube K α (gUQ b γ Lx σ ε φ)
      (((x : ℝ) + (r : ℝ) / (b ^ Lx : ℕ)) / (b ^ Lx : ℕ)))

/-- the absolute base mean of the label-product cube at integer directions `n` and carry array
`κ` (the summand of `cfgCube`). -/
noncomputable def baseQ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K : ℕ) {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (φ : ℝ)
    (n : Fin K → ZMod (b ^ Lx)) (κ : (Fin K → Bool) → (Fin q → Bool) → ℕ) : ℝ :=
  haveI : NeZero (b ^ Lx) := ⟨pow_ne_zero _ (by omega)⟩
  ‖((b ^ Lx : ℕ) : ℂ)⁻¹ * ∑ x : ZMod (b ^ Lx), ∏ ω : Fin K → Bool,
      H4.cpow ω (∏ ι : Fin q → Bool, conjPow (ε ι)
        (H4.Spec.e (γ * ((Nat.digits b (H4.cvert x n ω + ((⌊(σ ι : ℝ) * φ⌋ : ℤ) : ZMod (b ^ Lx))
          + (κ ω ι : ZMod (b ^ Lx))).val).sum : ℝ))))‖

theorem baseQ_nonneg (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K : ℕ) {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (φ : ℝ)
    (n : Fin K → ZMod (b ^ Lx)) (κ : (Fin K → Bool) → (Fin q → Bool) → ℕ) :
    0 ≤ baseQ b hb γ Lx K σ ε φ n κ := by
  unfold baseQ; positivity

/-- `cfgCube = L^{-K} Σ_n baseQ n` (definitional). -/
theorem cfgCube_eq_baseQ (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K : ℕ) {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (φ : ℝ)
    (κ : (Fin K → Bool) → (Fin q → Bool) → ℕ) [NeZero (b ^ Lx)] :
    cfgCube b hb γ Lx K σ ε φ κ = ((b ^ Lx : ℕ) : ℝ)⁻¹ ^ K *
      ∑ n : Fin K → ZMod (b ^ Lx), baseQ b hb γ Lx K σ ε φ n κ := rfl

theorem conjPow_conj (k : ℕ) (z : ℂ) :
    conjPow k ((starRingEnd ℂ) z) = (starRingEnd ℂ) (conjPow k z) := by
  unfold conjPow; split_ifs <;> rfl

/-- **(d1) at d = 2** (PROVED, deterministic): port of `claim_block_deletion_carry` to the label
product; the carry of label `ι` at vertex `S` is `⌊φ_r + fr_S + {σ_ι φ}⌋ ∈ [0, K + 1]`. -/
theorem phiQ_carry (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K : ℕ) {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (φ : ℝ) (α : Fin K → ℝ) :
    ‖PhiQ b γ Lx K σ ε φ α‖ ≤
      ∑ κ : (Fin K → Bool) → (Fin q → Bool) → Fin (K + 2),
        baseQ b hb γ Lx K σ ε φ (claim_block_deletion_nvec b Lx K α)
          (fun ω ι => (κ ω ι : ℕ)) := by
  set L : ℕ := b ^ Lx with hLdef
  have hL : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
  have : NeZero L := ⟨by omega⟩
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  set Sκ := ∑ κ : (Fin K → Bool) → (Fin q → Bool) → Fin (K + 2),
    baseQ b hb γ Lx K σ ε φ (claim_block_deletion_nvec b Lx K α) (fun ω ι => (κ ω ι : ℕ))
  have hinner : ∀ r ∈ Finset.range L, ‖((L : ℂ))⁻¹ * ∑ x ∈ Finset.range L,
      claim_block_deletion_cube K α (gUQ b γ Lx σ ε φ)
        (((x : ℝ) + (r : ℝ) / L) / L)‖ ≤ Sκ := by
    intro r hr
    have hrL : r < L := Finset.mem_range.1 hr
    set φr : ℝ := (r : ℝ) / L with hφr
    have hφ0 : 0 ≤ φr := by positivity
    have hφ1 : φr < 1 := by rw [hφr, div_lt_one hLr]; exact_mod_cast hrL
    set fr : (Fin K → Bool) → ℝ := fun S => ∑ i, if S i then Int.fract ((L : ℝ) * α i) else 0
    set kk : (Fin K → Bool) → ℤ := fun S => ∑ i, if S i then ⌊(L : ℝ) * α i⌋ else 0
    set κS : (Fin K → Bool) → (Fin q → Bool) → ℤ :=
      fun S ι => ⌊φr + (fr S + Int.fract ((σ ι : ℝ) * φ))⌋
    have hfr0 : ∀ S, 0 ≤ fr S := fun S =>
      Finset.sum_nonneg fun i _ => by split_ifs <;> simp [Int.fract_nonneg]
    have hfrK : ∀ S, fr S ≤ K := fun S => by
      calc fr S ≤ ∑ _i : Fin K, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            split_ifs
            · exact (Int.fract_lt_one _).le
            · norm_num
        _ = K := by simp
    have hκ0 : ∀ S ι, 0 ≤ κS S ι := fun S ι =>
      Int.floor_nonneg.2 (by linarith [hfr0 S, Int.fract_nonneg ((σ ι : ℝ) * φ)])
    have hκK : ∀ S ι, κS S ι < K + 2 := fun S ι => by
      show ⌊φr + (fr S + Int.fract ((σ ι : ℝ) * φ))⌋ < K + 2
      rw [Int.floor_lt]; push_cast
      linarith [hfrK S, Int.fract_lt_one ((σ ι : ℝ) * φ)]
    set κf : (Fin K → Bool) → (Fin q → Bool) → Fin (K + 2) := fun S ι => ⟨(κS S ι).toNat, by
      have := hκK S ι; have := hκ0 S ι; omega⟩
    have hkk : ∀ S, ((kk S : ℤ) : ZMod L) =
        ∑ i, if S i then claim_block_deletion_nvec b Lx K α i else 0 := by
      intro S
      simp only [kk, claim_block_deletion_nvec, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · simp [hLdef]
      · simp
    have hval : ∀ (x : ℕ) (S : Fin K → Bool) (ι : Fin q → Bool),
        (H4.cvert (x : ZMod L) (claim_block_deletion_nvec b Lx K α) S
            + ((⌊(σ ι : ℝ) * φ⌋ : ℤ) : ZMod L) + ((κf S ι : ℕ) : ZMod L)).val
          = (((x : ℤ) + (kk S + ⌊(σ ι : ℝ) * φ⌋) + κS S ι) % (L : ℤ)).toNat := by
      intro x S ι
      have hκc : (((κf S ι : ℕ) : ℤ)) = κS S ι := Int.toNat_of_nonneg (hκ0 S ι)
      have hcast : H4.cvert (x : ZMod L) (claim_block_deletion_nvec b Lx K α) S
            + ((⌊(σ ι : ℝ) * φ⌋ : ℤ) : ZMod L) + ((κf S ι : ℕ) : ZMod L)
          = ((((x : ℤ) + (kk S + ⌊(σ ι : ℝ) * φ⌋) + κS S ι) : ℤ) : ZMod L) := by
        unfold H4.cvert
        rw [← hkk S, ← hκc]
        push_cast
        ring
      rw [hcast]
      have := ZMod.val_intCast (n := L) ((x : ℤ) + (kk S + ⌊(σ ι : ℝ) * φ⌋) + κS S ι)
      omega
    have hvert : ∀ (x : ℕ) (S : Fin K → Bool) (ι : Fin q → Bool),
        claim_block_deletion_gU b γ Lx
            (((x : ℝ) + φr) / L + (∑ i, if S i then α i else 0) + (σ ι : ℝ) * φ / L)
          = H4.Spec.e (γ * ((Nat.digits b (H4.cvert (x : ZMod L)
              (claim_block_deletion_nvec b Lx K α) S + ((⌊(σ ι : ℝ) * φ⌋ : ℤ) : ZMod L)
              + ((κf S ι : ℕ) : ZMod L)).val).sum : ℝ)) := by
      intro x S ι
      unfold claim_block_deletion_gU
      have ha : (L : ℝ) * ((∑ i, if S i then α i else 0) + (σ ι : ℝ) * φ / L)
          = ((kk S + ⌊(σ ι : ℝ) * φ⌋ : ℤ) : ℝ) + (fr S + Int.fract ((σ ι : ℝ) * φ)) := by
        have h1 : (L : ℝ) * (∑ i, if S i then α i else 0) = (kk S : ℝ) + fr S := by
          simp only [kk, fr]
          push_cast
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs
          · rw [Int.floor_add_fract]
          · simp
        have h2 : (L : ℝ) * ((σ ι : ℝ) * φ / L) = (σ ι : ℝ) * φ := by
          field_simp
        rw [mul_add, h1, h2]
        push_cast
        have := Int.floor_add_fract ((σ ι : ℝ) * φ)
        linarith
      have hfl := claim_block_deletion_floor_vertex L hL x φr _ (kk S + ⌊(σ ι : ℝ) * φ⌋)
        (fr S + Int.fract ((σ ι : ℝ) * φ)) ha
      have hLb : ((b : ℝ) ^ Lx) = (L : ℝ) := by rw [hLdef]; push_cast; ring
      rw [hLb, add_assoc, hfl, hval]
      rfl
    set Fz : ZMod L → ℂ := fun y => ∏ S : Fin K → Bool, H4.cpow S (∏ ι : Fin q → Bool,
      conjPow (ε ι) (H4.Spec.e (γ * ((Nat.digits b (H4.cvert y
        (claim_block_deletion_nvec b Lx K α) S + ((⌊(σ ι : ℝ) * φ⌋ : ℤ) : ZMod L)
          + ((κf S ι : ℕ) : ZMod L)).val).sum : ℝ))))
    have hP : ∀ x : ℕ, claim_block_deletion_cube K α (gUQ b γ Lx σ ε φ)
        (((x : ℝ) + φr) / L) = if Even K then Fz (x : ZMod L)
          else (starRingEnd ℂ) (Fz (x : ZMod L)) := by
      intro x
      rw [claim_block_deletion_cube_closed]
      unfold gUQ
      simp only [← hLdef]
      simp_rw [hvert, claim_block_deletion_cq_cpow]
      split_ifs
      · rfl
      · rw [map_prod]
    have hsum : ∑ y : ZMod L, Fz y = ∑ x ∈ Finset.range L, Fz (x : ZMod L) := by
      rw [← H4.sum_zmod_eq_range L (fun j => Fz (j : ZMod L))]
      simp
    have hbase : baseQ b hb γ Lx K σ ε φ (claim_block_deletion_nvec b Lx K α)
        (fun S ι => (κf S ι : ℕ)) = ‖((L : ℂ))⁻¹ * ∑ x ∈ Finset.range L, Fz (x : ZMod L)‖ := by
      rw [← hsum]; rfl
    have hle : baseQ b hb γ Lx K σ ε φ (claim_block_deletion_nvec b Lx K α)
        (fun S ι => (κf S ι : ℕ)) ≤ Sκ :=
      Finset.single_le_sum (f := fun κ : (Fin K → Bool) → (Fin q → Bool) → Fin (K + 2) =>
        baseQ b hb γ Lx K σ ε φ (claim_block_deletion_nvec b Lx K α)
          (fun ω ι => (κ ω ι : ℕ))) (fun κ _ => baseQ_nonneg _ _ _ _ _ _ _ _ _ _)
          (Finset.mem_univ κf)
    refine le_trans (le_of_eq ?_) hle
    rw [hbase]
    simp_rw [hP]
    split_ifs
    · rfl
    · simp only [norm_mul, ← map_sum, Complex.norm_conj]
  unfold PhiQ
  rw [← hLdef]
  calc ‖((L : ℂ))⁻¹ * ∑ r ∈ Finset.range L, (((L : ℂ))⁻¹ * ∑ x ∈ Finset.range L,
        claim_block_deletion_cube K α (gUQ b γ Lx σ ε φ) (((x : ℝ) + (r : ℝ) / L) / L))‖
      ≤ ((L : ℝ))⁻¹ * ∑ r ∈ Finset.range L, Sκ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hinner))
          (by positivity)
    _ = Sκ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

/-- **(d) at d = 2** (PROVED, from (d1) and a density bound): the expected label-product uniform
cube is at most the density times the sum over carry arrays of `cfgCube`. -/
theorem phiQ_d (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (Lx K : ℕ) [NeZero (b ^ Lx)] {q : ℕ}
    (σ : (Fin q → Bool) → ℤ) (ε : (Fin q → Bool) → ℕ) (φ : ℝ) (T : Fin K → Finset ℤ)
    (π : Fin K → ℤ → ℝ) (h0 : ∀ i t, 0 ≤ π i t) (α : (Fin K → ℤ) → (Fin K → ℝ)) (Dn : ℝ)
    (hD : ∀ n : Fin K → ZMod (b ^ Lx), claim_block_deletion_E T π
      (fun h => if claim_block_deletion_nvec b Lx K (α h) = n then 1 else 0)
        ≤ Dn * ((b ^ Lx : ℕ) : ℝ)⁻¹ ^ K) :
    claim_block_deletion_E T π (fun h => ‖PhiQ b γ Lx K σ ε φ (α h)‖) ≤
      Dn * ∑ κ : (Fin K → Bool) → (Fin q → Bool) → Fin (K + 2),
        cfgCube b hb γ Lx K σ ε φ (fun ω ι => (κ ω ι : ℕ)) := by
  set base := fun n (κ : (Fin K → Bool) → (Fin q → Bool) → Fin (K + 2)) =>
    baseQ b hb γ Lx K σ ε φ n (fun ω ι => (κ ω ι : ℕ)) with hbase
  have hb0 : ∀ n κ, 0 ≤ base n κ := fun n κ => baseQ_nonneg _ _ _ _ _ _ _ _ _ _
  have h1 := claim_block_deletion_E_mono T π h0
    (fun h => ‖PhiQ b γ Lx K σ ε φ (α h)‖)
    (fun h => ∑ κ : (Fin K → Bool) → (Fin q → Bool) → Fin (K + 2),
      baseQ b hb γ Lx K σ ε φ (claim_block_deletion_nvec b Lx K (α h))
        (fun ω ι => (κ ω ι : ℕ)))
    (fun t _ t' _ => phiQ_carry b hb γ Lx K σ ε φ (α (t - t')))
  refine h1.trans ?_
  have hrw : (fun h => ∑ κ : (Fin K → Bool) → (Fin q → Bool) → Fin (K + 2),
      baseQ b hb γ Lx K σ ε φ (claim_block_deletion_nvec b Lx K (α h))
        (fun ω ι => (κ ω ι : ℕ))) =
      fun h => ∑ κ : (Fin K → Bool) → (Fin q → Bool) → Fin (K + 2),
        ∑ n : Fin K → ZMod (b ^ Lx),
        (if claim_block_deletion_nvec b Lx K (α h) = n then 1 else 0) * base n κ := by
    funext h
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp [hbase]
  rw [hrw, claim_block_deletion_E_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun κ _ => ?_
  rw [claim_block_deletion_E_sum, cfgCube_eq_baseQ, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [claim_block_deletion_E_smul]
  calc _ ≤ Dn * ((b ^ Lx : ℕ) : ℝ)⁻¹ ^ K * base n κ :=
        mul_le_mul_of_nonneg_right (hD n) (hb0 n κ)
    _ = _ := by simp only [hbase]; ring

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.cfgCube_eq_baseQ
#print axioms H4P.HL.UR.DC.IntMCQD2.phiQ_carry
#print axioms H4P.HL.UR.DC.IntMCQD2.phiQ_d
