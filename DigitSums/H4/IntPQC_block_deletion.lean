import Mathlib
import DigitSums.H4.IntPairQuadSkeleton
import DigitSums.H4.IntPC_block_deletion
import DigitSums.H4.IntQC_block_deletion

/-!
# Q8010b: `claimPQ_block_deletion` (PR l.48, INT §8 ¶1–3 for the d = 2 pair)

Merge of `IntPC_block_deletion.lean` (pair, abstract affine data) with the d = 2 changes of `IntQC_block_deletion.lean` (`B = ⌊.03ν⌋`, `C2.v0/endpts`; sample-free C2 objects reused as `IntQ.block_deletion_*`), itself adapted from `IntC_claim_block_deletion.lean` (INT).
The INT sample-level argument depends on the sample only through the affine data
`(⌊P(z_ω)/Q⌋, P'(z_ω))` at the corners and the tests (9).  Here it is restated for abstract
affine data `claimPQ_block_deletion_Smp N` (offsets `m`, slopes `a` on `Fin N → Bool`) and the abstract
tests `claimPQ_block_deletion_T9` (INT pass9 body with these slopes); every INT proof goes through verbatim.
The pair is the instance with `N + 1` corner coordinates: coordinate `0` is the label (`false` =
label 1 = `k₁`, `true` = label 2 = `k₂`, the conjugation of label 2 being the extra coordinate), the
remaining ones the INT corner.  The pair tests (9) are exactly the abstract tests of this instance
(distinguished corner = label 1 at corner 0), and the pair `tmean` is the absolute `y`-mean of the
instance's digit part times the polynomial twist (`claimPQ_block_deletion_tmean`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQ

open H4.Int H4.IntP

noncomputable section

/-- abstract affine data at the `2^N` corners: offsets `m_ω` and slopes `a_ω`. -/
structure claimPQ_block_deletion_Smp (N : ℕ) where
  m : (Fin N → Bool) → ℤ
  a : (Fin N → Bool) → ℤ

/-- `⌊P(z_ω)/Q⌋` (abstract). -/
def claimPQ_block_deletion_m (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ω : Fin N → Bool) : ℤ :=
  sp.m ω
/-- the slope `a_ω` (abstract). -/
def claimPQ_block_deletion_a (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ω : Fin N → Bool) : ℤ :=
  sp.a ω

/-- the digit part. -/
def claimPQ_block_deletion_F0 (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (γ : ℝ) : ℤ → ℂ := fun y =>
  ∏ ω : Fin N → Bool, cpow ω (Spec.e (γ * (Spec.sb ct.b ((claimPQ_block_deletion_m ct sp ω
    + claimPQ_block_deletion_a ct sp ω * y) % (ct.Q : ℤ)) : ℝ)))

/-- the factor of the block `(ω, v)`. -/
def claimPQ_block_deletion_phi (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (γ ℓ : ℝ)
    (p : (Fin N → Bool) × ℕ) : ℤ → ℂ := fun y =>
  cpow p.1 (Spec.e (γ * ((Nat.digits ct.b ((((claimPQ_block_deletion_m ct sp p.1
    + claimPQ_block_deletion_a ct sp p.1 * y) % (ct.Q : ℤ)).toNat % ct.b ^ p.2)
      / ct.b ^ IntQ.block_deletion_prev ct ℓ p.2)).sum : ℝ)))

/-- the retained block: corner zero, the block ending at `B`. -/
def claimPQ_block_deletion_g (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (γ ℓ : ℝ) : ℤ → ℂ :=
  claimPQ_block_deletion_phi ct sp γ ℓ ((fun _ => false), (IntQ.C2.B ct))

/-- the draw set of one step. -/
def claimPQ_block_deletion_Tstep (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ : ℝ) :
    Option ((Fin N → Bool) × ℕ) → Finset ℤ
  | none => (Finset.range ct.J).image (fun τ : ℕ => (τ : ℤ))
  | some p =>
    if p.2 = (IntQ.C2.v0 ct) ℓ then
      ((Finset.range ct.J).filter (fun τ => ct.b ^ (IntQ.C2.v0 ct) ℓ ∣ τ)).image (fun τ : ℕ => (τ : ℤ))
    else
      ((Finset.range ct.J).filter (fun τ : ℕ =>
        dist1 ((claimPQ_block_deletion_a ct sp p.1 : ℝ) * τ / (ct.b : ℝ) ^ p.2)
          ≤ (ct.L ℓ : ℝ) ^ (-1 - ρ) / 10)).image (fun τ : ℕ => (τ : ℤ))

def claimPQ_block_deletion_T (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ : ℝ) (D : ℕ) :
    Fin (IntQ.block_deletion_K ct (N := N) ℓ D) → Finset ℤ :=
  fun i => claimPQ_block_deletion_Tstep ct sp ℓ ρ ((IntQ.block_deletion_steps ct ℓ D).get i)

/-- the draw law of each step: uniform on its draw set. -/
def claimPQ_block_deletion_π (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ : ℝ) (D : ℕ) :
    Fin (IntQ.block_deletion_K ct (N := N) ℓ D) → ℤ → ℝ :=
  fun i τ => if τ ∈ claimPQ_block_deletion_T ct sp ℓ ρ D i then
    ((claimPQ_block_deletion_T ct sp ℓ ρ D i).card : ℝ)⁻¹ else 0

/-- projected directions `α_i = a_0 h_i / U`. -/
def claimPQ_block_deletion_alpha (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) {K : ℕ}
    (h : Fin K → ℤ) : Fin K → ℝ :=
  fun i => (claimPQ_block_deletion_a ct sp (fun _ => false) : ℝ) * h i / (ct.b : ℝ) ^ (IntQ.C2.B ct)

/-- the tests (9) for abstract slopes (INT `pass9` body). -/
def claimPQ_block_deletion_T9 (ct : Ctx) (ℓ : ℝ) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) : Prop :=
  let a : (Fin N → Bool) → ℝ := fun ω => ((claimPQ_block_deletion_a ct sp ω : ℤ) : ℝ)
  let U : ℝ := (ct.b : ℝ) ^ (IntQ.C2.B ct)
  let V0 : ℝ := (ct.b : ℝ) ^ (IntQ.C2.v0 ct) ℓ
  let Lc : ℤ := (ct.L ℓ : ℤ) ^ 100
  let Yq : ℝ := (ct.Y : ℝ) ^ (-(1 / 4 : ℝ))
  ∀ l n : ℤ, 1 ≤ |l| → |l| ≤ Lc → 1 ≤ |n| → |n| ≤ Lc →
    ∀ v ∈ (IntQ.C2.endpts ct) ℓ, ∀ ω : Fin N → Bool,
      Yq ≤ dist1 (n * a ω / (ct.b : ℝ) ^ v) ∧
      Yq ≤ dist1 (l * V0 * a (fun _ => false) / U) ∧
      ((ω = fun _ => false) ∧ (l : ℝ) / U + n / (ct.b : ℝ) ^ v = 0 ∨
        Yq ≤ dist1 (l * a (fun _ => false) / U + n * a ω / (ct.b : ℝ) ^ v))

/-- `ForBandsP` read on the base contexts (INT contexts `⟨b, P, pp.at b ν K, ν, bands ν K⟩`). -/
def claimPQ_block_deletion_FB (b : ℕ) (P : ℤ[X]) (u : ℝ) (pp : PPrm) (Ψ : (ℕ → ℕ → Ctx) → Prop) : Prop :=
  ∀ ν1 : ℕ, ∀ bands : ℕ → ℕ → Bands,
    (∀ ν, ν1 ≤ ν → ∀ K, Kok b u ν K → BandsOKP P (pp.at b ν K) ν (tv b ν K) (bands ν K)) →
    Ψ (fun ν K => ⟨b, P, pp.at b ν K, ν, bands ν K⟩)

/-- `claimPQ_L_growth_holds` with `L` read on the base context. -/
theorem claimPQ_block_deletion_Lgrowth (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (u : ℝ)
    (hu : 0 < u) :
    PRegimeQ b P (fun pp => claimPQ_block_deletion_FB b P u pp (fun cts => ∀ ℓ : ℝ, 0 < ℓ → ∃ θ : ℝ, 0 < θ ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ((b : ℝ) ^ ν) ^ θ ≤ ((cts ν K).L ℓ : ℝ))) :=
  claimPQ_L_growth_holds b hb P hd u hu

theorem claimPQ_block_deletion_Fn (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (γ : ℝ) (Rp : ℝ[X])
    (y : ℤ) : ‖Spec.e (Rp.eval (y : ℝ)) * claimPQ_block_deletion_F0 ct sp γ y‖ ≤ 1 := by
  unfold claimPQ_block_deletion_F0
  rw [norm_mul, H4.norm_e, one_mul, norm_prod,
    Finset.prod_eq_one (fun ω _ => by rw [GCSAux.norm_cpow, H4.norm_e])]

/-- (PROVED) the digit part is the product of the block factors over all `(corner, endpoint)`. -/
theorem claimPQ_block_deletion_F0_eq (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (γ ℓ : ℝ) (y : ℤ) :
    claimPQ_block_deletion_F0 ct sp γ y =
      ∏ p ∈ (Finset.univ : Finset (Fin N → Bool)) ×ˢ (IntQ.C2.endpts ct) ℓ,
        claimPQ_block_deletion_phi ct sp γ ℓ p y := by
  unfold claimPQ_block_deletion_F0 claimPQ_block_deletion_phi
  rw [Finset.prod_product]
  refine Finset.prod_congr rfl fun ω _ => ?_
  rw [← claim_block_deletion_cpow_prod, prod_e, ← Finset.mul_sum]
  congr 3
  have hQ : (0 : ℤ) < ct.Q := by exact_mod_cast pow_pos (by omega : 0 < ct.b) _
  have hzn : ∀ w : ℤ, (w % (ct.Q : ℤ)).toNat < ct.b ^ ct.A := by
    intro w
    have h0 : 0 ≤ w % (ct.Q : ℤ) := Int.emod_nonneg _ hQ.ne'
    have h1 : w % (ct.Q : ℤ) < ct.Q := Int.emod_lt_of_pos _ hQ
    have : ((w % (ct.Q : ℤ)).toNat : ℤ) < (ct.Q : ℤ) := by rw [Int.toNat_of_nonneg h0]; exact h1
    exact_mod_cast this
  symm
  rw [← Nat.cast_sum]
  congr 1
  dsimp only
  unfold IntQ.block_deletion_prev
  rw [claim_block_deletion_blocks ct.b hb, IntQ.block_deletion_endpts_sup, Nat.mod_eq_of_lt (hzn _)]
  rfl

theorem claimPQ_block_deletion_Tstep_zero (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ : ℝ) (hJ : 1 ≤ ct.J)
    (st : Option ((Fin N → Bool) × ℕ)) :
    (0 : ℤ) ∈ claimPQ_block_deletion_Tstep ct sp ℓ ρ st := by
  rcases st with _ | ⟨ω, v⟩
  · simp only [claimPQ_block_deletion_Tstep, Finset.mem_image, Finset.mem_range]
    exact ⟨0, by omega, rfl⟩
  · simp only [claimPQ_block_deletion_Tstep]
    split_ifs
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact ⟨0, ⟨by omega, dvd_zero _⟩, rfl⟩
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      refine ⟨0, ⟨by omega, ?_⟩, rfl⟩
      simp only [Nat.cast_zero, mul_zero, zero_div]
      have : dist1 0 = 0 := by simp [dist1]
      rw [this]; positivity

theorem claimPQ_block_deletion_Tstep_bound (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ : ℝ) (st : Option ((Fin N → Bool) × ℕ)) :
    ∀ τ ∈ claimPQ_block_deletion_Tstep ct sp ℓ ρ st, |τ| ≤ ct.J := by
  intro τ hτ
  rcases st with _ | ⟨ω, v⟩
  · simp only [claimPQ_block_deletion_Tstep, Finset.mem_image, Finset.mem_range] at hτ
    obtain ⟨n, hn, rfl⟩ := hτ; simp; omega
  · simp only [claimPQ_block_deletion_Tstep] at hτ
    split_ifs at hτ
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hτ
      obtain ⟨n, ⟨hn, _⟩, rfl⟩ := hτ; simp; omega
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hτ
      obtain ⟨n, ⟨hn, _⟩, rfl⟩ := hτ; simp; omega

theorem claimPQ_block_deletion_π_nonneg (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ : ℝ) (D : ℕ) (i) (τ : ℤ) :
    0 ≤ claimPQ_block_deletion_π ct sp ℓ ρ D i τ := by
  unfold claimPQ_block_deletion_π; split_ifs <;> positivity

theorem claimPQ_block_deletion_π_sum (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ : ℝ) (D : ℕ) (hJ : 1 ≤ ct.J) (i) :
    ∑ τ ∈ claimPQ_block_deletion_T ct sp ℓ ρ D i,
      claimPQ_block_deletion_π ct sp ℓ ρ D i τ = 1 := by
  have hne : (0 : ℤ) ∈ claimPQ_block_deletion_T ct sp ℓ ρ D i :=
    claimPQ_block_deletion_Tstep_zero ct sp ℓ ρ hJ _
  have hc : ((claimPQ_block_deletion_T ct sp ℓ ρ D i).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨0, hne⟩).ne'
  unfold claimPQ_block_deletion_π
  rw [Finset.sum_congr rfl (fun τ hτ => if_pos hτ), Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ hc]

/-- (PROVED) the restricted step leaves a block factor unchanged off the guard arc. -/
theorem claimPQ_block_deletion_phi_shift (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (γ ℓ : ℝ) (p : (Fin N → Bool) × ℕ)
    (hv : p.2 ≤ ct.A) (z h : ℤ) (η : ℝ)
    (hh : dist1 ((claimPQ_block_deletion_a ct sp p.1 : ℝ) * (h : ℝ) / (ct.b : ℝ) ^ p.2) ≤ η)
    (hz : η * (ct.b : ℝ) ^ p.2 / (ct.b : ℝ) ^ IntQ.block_deletion_prev ct ℓ p.2 <
      dist1 (((claimPQ_block_deletion_m ct sp p.1 + claimPQ_block_deletion_a ct sp p.1 * z
        : ℤ) : ℝ) / (ct.b : ℝ) ^ IntQ.block_deletion_prev ct ℓ p.2)) :
    claimPQ_block_deletion_phi ct sp γ ℓ p (z + h) = claimPQ_block_deletion_phi ct sp γ ℓ p z := by
  unfold claimPQ_block_deletion_phi
  have hQ : ((ct.Q : ℕ) : ℤ) = (ct.b : ℤ) ^ ct.A := by unfold Ctx.Q; push_cast; ring
  rw [hQ]
  have e : claimPQ_block_deletion_m ct sp p.1 + claimPQ_block_deletion_a ct sp p.1 * (z + h)
      = (claimPQ_block_deletion_m ct sp p.1 + claimPQ_block_deletion_a ct sp p.1 * z)
        + claimPQ_block_deletion_a ct sp p.1 * h := by ring
  rw [e, claim_block_deletion_blk_inv ct.b ct.A p.2 _ hb (IntQ.block_deletion_prev_le ct ℓ p.2) hv _ _ η
    (by push_cast; exact hh) hz]

/-- (PROVED) the bottom step (draws multiples of `b^{v0}`) leaves the bottom block invariant. -/
theorem claimPQ_block_deletion_phi_shift0 (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (γ ℓ : ℝ) (p : (Fin N → Bool) × ℕ)
    (hv : p.2 ≤ ct.A) (z h : ℤ) (hdvd : (ct.b : ℤ) ^ p.2 ∣ h) :
    claimPQ_block_deletion_phi ct sp γ ℓ p (z + h) = claimPQ_block_deletion_phi ct sp γ ℓ p z := by
  unfold claimPQ_block_deletion_phi
  have hQ : ((ct.Q : ℕ) : ℤ) = (ct.b : ℤ) ^ ct.A := by unfold Ctx.Q; push_cast; ring
  rw [hQ, claim_block_deletion_mod_mod ct.b ct.A p.2 hb hv, claim_block_deletion_mod_mod ct.b ct.A p.2 hb hv]
  obtain ⟨c, hc⟩ := hdvd
  have e : claimPQ_block_deletion_m ct sp p.1 + claimPQ_block_deletion_a ct sp p.1 * (z + h)
      = (claimPQ_block_deletion_m ct sp p.1 + claimPQ_block_deletion_a ct sp p.1 * z)
        + (ct.b : ℤ) ^ p.2 * (claimPQ_block_deletion_a ct sp p.1 * c) := by rw [hc]; ring
  rw [e, Int.add_mul_emod_self_left]

/-- bookkeeping: for large `ν` the retained endpoint `B` is a block endpoint (`⌈.01 log_b Y⌉ ≤ B ≤ A`,
`ℓ'' ∣ B - v0` by the choice of `v0`). -/
theorem claimPQ_block_deletion_Bmem (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∀ ℓ : ℝ, 0 < ℓ → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
      (IntQ.C2.v0 (cts ν K)) ℓ ≤ (cts ν K).A ∧ (IntQ.C2.B (cts ν K)) ∈ (IntQ.C2.endpts (cts ν K)) ℓ)) := by
  intro m E hE a0 c0 l' ha hc0 CP hCP
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 hη1' => ⟨1, one_pos, fun χ hχ hχ' => ?_⟩⟩⟩
  intro ν1 bands hbands ℓ hℓ
  refine ⟨100, fun ν hν K hK => ?_⟩
  beta_reduce
  set ct : Ctx := ⟨b, P, (⟨m, E, a0, k, CP, η1, χ⟩ : PPrm).at b ν K, ν, bands ν K⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hνr : (100 : ℝ) ≤ ν := by exact_mod_cast hν
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  -- `Y ≤ X`
  have hηH : ct.η ct.H ≤ 1 := by
    show χ ^ (2 * ct.H) * η1 ≤ 1
    have : χ ^ (2 * ct.H) ≤ 1 := pow_le_one₀ hχ.le hχ'.le
    nlinarith
  have hYX : (ct.Y : ℝ) ≤ X := by
    show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X
    have h0 : 0 ≤ ct.η ct.H := by show 0 ≤ χ ^ (2 * ct.H) * η1; positivity
    calc ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H := Nat.floor_le (by positivity)
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hηH
      _ = X := Real.rpow_one X
  have hlog : Real.logb b ct.Y ≤ ν := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · rw [h0]; simp
    · have hYp : (0 : ℝ) < ct.Y := by exact_mod_cast h0
      calc Real.logb b ct.Y ≤ Real.logb b X := Real.logb_le_logb_of_le hb1 hYp hYX
        _ = ν := by rw [hX, Real.logb_pow, Real.logb_self_eq_one hb1, mul_one]
  set c : ℕ := ⌈(0.01 : ℝ) * Real.logb ct.b ct.Y⌉₊ with hc
  have hlog0 : 0 ≤ (0.01 : ℝ) * Real.logb ct.b ct.Y := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · show 0 ≤ (0.01 : ℝ) * Real.logb b ct.Y; rw [h0]; simp
    · have : (1 : ℝ) ≤ ct.Y := by exact_mod_cast h0
      exact mul_nonneg (by norm_num) (Real.logb_nonneg hb1 this)
  have hcr : (c : ℝ) < 0.01 * ν + 1 := by
    have := Nat.ceil_lt_add_one hlog0
    have h2 : (0.01 : ℝ) * Real.logb ct.b ct.Y ≤ 0.01 * ν := by
      show (0.01 : ℝ) * Real.logb b ct.Y ≤ 0.01 * ν; linarith
    rw [hc]; linarith
  -- `c ≤ B ≤ A`
  have hB5 : ⌊(0.03 : ℝ) * ν⌋₊ ≤ (IntQ.C2.B ct) := le_rfl
  have hcB : c ≤ (IntQ.C2.B ct) := by
    have h1 : (0.03 : ℝ) * ν - 1 < ⌊(0.03 : ℝ) * ν⌋₊ := Nat.sub_one_lt_floor _
    have h2 : (c : ℝ) < ⌊(0.03 : ℝ) * ν⌋₊ := by linarith
    have h3 : c < ⌊(0.03 : ℝ) * ν⌋₊ := by exact_mod_cast h2
    omega
  have hBA : (IntQ.C2.B ct) ≤ ct.A := by
    show IntQ.BexQ ν ≤ Aex ν
    unfold IntQ.BexQ Aex
    exact Nat.floor_le_floor (by nlinarith)
  -- the residue
  set L' : ℕ := ct.lexp ℓ with hL'
  set r : ℤ := (((IntQ.C2.B ct) : ℤ) - c) % (L' : ℤ) with hr
  set q : ℤ := (((IntQ.C2.B ct) : ℤ) - c) / (L' : ℤ) with hq
  have hrq : r + L' * q = ((IntQ.C2.B ct) : ℤ) - c := Int.emod_add_mul_ediv _ _
  have hBc : (0 : ℤ) ≤ ((IntQ.C2.B ct) : ℤ) - c := by omega
  have hq0 : 0 ≤ q := Int.ediv_nonneg hBc (by positivity)
  have hr0 : 0 ≤ r := by
    rcases Nat.eq_zero_or_pos L' with h0 | h0
    · rw [hr, h0]; simp; omega
    · exact Int.emod_nonneg _ (by exact_mod_cast h0.ne')
  have hLq : (0 : ℤ) ≤ L' * q := by positivity
  have hv0 : (IntQ.C2.v0 ct) ℓ = c + r.toNat := rfl
  have hrn : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hv0B : (IntQ.C2.v0 ct) ℓ ≤ (IntQ.C2.B ct) := by rw [hv0]; omega
  have hdvd : L' ∣ (IntQ.C2.B ct) - (IntQ.C2.v0 ct) ℓ := by
    have : (((IntQ.C2.B ct) - (IntQ.C2.v0 ct) ℓ : ℕ) : ℤ) = (L' : ℤ) * q := by
      rw [Nat.cast_sub hv0B, hv0]; push_cast; rw [hrn]; linarith
    have h2 : (L' : ℤ) ∣ (((IntQ.C2.B ct) - (IntQ.C2.v0 ct) ℓ : ℕ) : ℤ) := ⟨q, this⟩
    exact_mod_cast h2
  refine ⟨le_trans hv0B hBA, ?_⟩
  unfold IntQ.C2.endpts
  refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hv0B, hdvd⟩)

/-- bookkeeping: the number of block endpoints is bounded (`A ≤ ν`, `ℓ'' ≫ ν`). -/
theorem claimPQ_block_deletion_Kbound (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∀ ℓ : ℝ, 0 < ℓ → ∃ E0 : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K → ((IntQ.C2.endpts (cts ν K)) ℓ).card ≤ E0)) := by
  refine pregimeQ_mono (claimPQ_block_deletion_Lgrowth b hb P hd ue hue) ?_
  intro pr h ν1 bands hbands ℓ hℓ
  obtain ⟨θ, hθ, ν0, H⟩ := h ν1 bands hbands ℓ hℓ
  refine ⟨⌈1 / θ⌉₊ + 2, max ν0 1, fun ν hν K hK => ?_⟩
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hν1 : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hL := H ν hν0 K hK
  beta_reduce at hL ⊢
  set ct : Ctx := ⟨b, P, pr.at b ν K, ν, bands ν K⟩ with hct
  -- `ℓ'' ≥ θ ν`
  have hlex : θ * ν ≤ ct.lexp ℓ := by
    have : ((b : ℝ) ^ ν) ^ θ ≤ (b : ℝ) ^ ((ct.lexp ℓ : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; simpa [Ctx.L] using hL
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at this
    have := (Real.rpow_le_rpow_left_iff hb1).1 this
    linarith
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  have hlex1 : 1 ≤ ct.lexp ℓ := by
    have : (0 : ℝ) < ct.lexp ℓ := lt_of_lt_of_le (by positivity) hlex
    exact_mod_cast this
  have hAν : ct.A ≤ ν := by
    unfold Ctx.A Aex
    apply Nat.floor_le_of_le
    nlinarith
  have hAq : ct.A / ct.lexp ℓ ≤ ⌈1 / θ⌉₊ := by
    apply Nat.div_le_of_le_mul
    have h1 : (ct.A : ℝ) ≤ ct.lexp ℓ * ⌈1 / θ⌉₊ := by
      have hA' : (ct.A : ℝ) ≤ ν := by exact_mod_cast hAν
      have hc : 1 / θ ≤ (⌈1 / θ⌉₊ : ℝ) := Nat.le_ceil _
      have : (ν : ℝ) ≤ ct.lexp ℓ * (1 / θ) := by
        rw [mul_one_div, le_div_iff₀ hθ]; linarith
      calc (ct.A : ℝ) ≤ ν := hA'
        _ ≤ ct.lexp ℓ * (1 / θ) := this
        _ ≤ ct.lexp ℓ * ⌈1 / θ⌉₊ := by gcongr
    exact_mod_cast h1
  unfold IntQ.C2.endpts
  refine (Finset.card_insert_le _ _).trans ?_
  have hcard : ((Finset.range (ct.A + 1)).filter fun v =>
      (IntQ.C2.v0 ct) ℓ ≤ v ∧ (ct.lexp ℓ ∣ v - (IntQ.C2.v0 ct) ℓ)).card ≤ (Finset.range (ct.A / ct.lexp ℓ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun v => (v - (IntQ.C2.v0 ct) ℓ) / ct.lexp ℓ) ?_ ?_
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hv
      simp only [Finset.coe_range, Set.mem_Iio]
      have : (v - (IntQ.C2.v0 ct) ℓ) / ct.lexp ℓ ≤ ct.A / ct.lexp ℓ := Nat.div_le_div_right (by omega)
      omega
    · intro v hv w hw hvw
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hv hw
      have e1 := Nat.div_mul_cancel hv.2.2
      have e2 := Nat.div_mul_cancel hw.2.2
      simp only at hvw
      rw [hvw] at e1
      omega
  rw [Finset.card_range] at hcard
  omega

/-- bookkeeping (PROVED): `L ≥ X^θ`, `Y ≥ X^θ`, `L ≤ Y` (for `ℓ ≤ 1`), `ℓ'' ≥ 1`. -/
theorem claimPQ_block_deletion_LY (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∃ θ : ℝ, 0 < θ ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K → ((b : ℝ) ^ ν) ^ θ ≤ ((cts ν K).L ℓ : ℝ) ∧
        ((b : ℝ) ^ ν) ^ θ ≤ ((cts ν K).Y : ℝ) ∧ ((cts ν K).L ℓ : ℝ) ≤ (cts ν K).Y ∧ 1 ≤ (cts ν K).lexp ℓ)) := by
  refine pregimeQ_mono (claimPQ_block_deletion_Lgrowth b hb P hd ue hue) ?_
  intro pr h ν1 bands hbands ℓ hℓ hℓ1
  obtain ⟨θ1, hθ1, ν2, H1⟩ := h ν1 bands hbands ℓ hℓ
  obtain ⟨θ2, hθ2, ν3, H2⟩ := h ν1 bands hbands 1 one_pos
  refine ⟨min θ1 θ2, lt_min hθ1 hθ2, max (max ν2 ν3) 1, fun ν hν K hK => ?_⟩
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hν3 : ν3 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 < X := one_lt_pow₀ hb1 (by omega)
  have hL1 := H1 ν hν2 K hK
  have hL2 := H2 ν hν3 K hK
  beta_reduce at hL1 hL2 ⊢
  set ct : Ctx := ⟨b, P, pr.at b ν K, ν, bands ν K⟩ with hct
  have hXθ1 : 1 < X ^ θ2 := Real.one_lt_rpow hX1 hθ2
  have hY1 : 1 ≤ ct.Y := by
    by_contra hY
    have hY0 : ct.Y = 0 := by omega
    have : (ct.L 1 : ℝ) = 1 := by simp [Ctx.L, Ctx.lexp, hY0]
    rw [this] at hL2; linarith
  have hYr : (1 : ℝ) ≤ ct.Y := by exact_mod_cast hY1
  have hlog : 0 ≤ Real.logb b ct.Y := Real.logb_nonneg hb1 hYr
  have hLle : ∀ ℓ' : ℝ, 0 ≤ ℓ' → ℓ' ≤ 1 → (ct.L ℓ' : ℝ) ≤ ct.Y := by
    intro ℓ' h0 h1
    unfold Ctx.L Ctx.lexp
    push_cast
    rw [← Real.rpow_natCast]
    calc (b : ℝ) ^ ((⌊ℓ' * Real.logb (ct.b : ℝ) ct.Y⌋₊ : ℕ) : ℝ)
        ≤ (b : ℝ) ^ (Real.logb b ct.Y) := by
          refine Real.rpow_le_rpow_of_exponent_le hb1.le ?_
          refine (Nat.floor_le (by positivity)).trans ?_
          show ℓ' * Real.logb b ct.Y ≤ Real.logb b ct.Y
          nlinarith
      _ = ct.Y := Real.rpow_logb (by linarith) hb1.ne' (by linarith)
  have hθX : ∀ θ, min θ1 θ2 ≤ θ → X ^ min θ1 θ2 ≤ X ^ θ := fun θ h =>
    Real.rpow_le_rpow_of_exponent_le hX1.le h
  refine ⟨(hθX θ1 (min_le_left _ _)).trans hL1, (hθX θ2 (min_le_right _ _)).trans
    (hL2.trans (hLle 1 zero_le_one le_rfl)), hLle ℓ hℓ.le hℓ1, ?_⟩
  by_contra h0
  have h00 : ct.lexp ℓ = 0 := by omega
  have : (ct.L ℓ : ℝ) = 1 := by simp [Ctx.L, h00]
  rw [this] at hL1
  have := Real.one_lt_rpow hX1 hθ1
  linarith

/-- bookkeeping (PROVED): scale facts for large `ν` (`η_H ≤ 1`): `⌈.01 log_b Y⌉ < .01ν + 1`,
`ℓ'' ≤ ℓν`, `.05ν - 1 < B ≤ A`. -/
theorem claimPQ_block_deletion_scales (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∀ ℓ : ℝ, 0 < ℓ → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
      ((⌈(0.01 : ℝ) * Real.logb (cts ν K).b (cts ν K).Y⌉₊ : ℕ) : ℝ) < 0.01 * ν + 1 ∧
      ((cts ν K).lexp ℓ : ℝ) ≤ ℓ * ν ∧ (0.03 : ℝ) * ν - 1 < (IntQ.C2.B (cts ν K)) ∧ (IntQ.C2.B (cts ν K)) ≤ (cts ν K).A)) := by
  intro m E hE a0 c0 l' ha hc0 CP hCP
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 hη1' => ⟨1, one_pos, fun χ hχ hχ' => ?_⟩⟩⟩
  intro ν1 bands hbands ℓ hℓ
  refine ⟨1, fun ν hν K hK => ?_⟩
  beta_reduce
  set ct : Ctx := ⟨b, P, (⟨m, E, a0, k, CP, η1, χ⟩ : PPrm).at b ν K, ν, bands ν K⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hηH : ct.η ct.H ≤ 1 := by
    show χ ^ (2 * ct.H) * η1 ≤ 1
    have : χ ^ (2 * ct.H) ≤ 1 := pow_le_one₀ hχ.le hχ'.le
    nlinarith
  have hYX : (ct.Y : ℝ) ≤ X := by
    show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X
    have h0 : 0 ≤ ct.η ct.H := by show 0 ≤ χ ^ (2 * ct.H) * η1; positivity
    calc ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H := Nat.floor_le (by positivity)
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hηH
      _ = X := Real.rpow_one X
  have hlog : Real.logb b ct.Y ≤ ν := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · rw [h0]; simp
    · have hYp : (0 : ℝ) < ct.Y := by exact_mod_cast h0
      calc Real.logb b ct.Y ≤ Real.logb b X := Real.logb_le_logb_of_le hb1 hYp hYX
        _ = ν := by rw [hX, Real.logb_pow, Real.logb_self_eq_one hb1, mul_one]
  have hlog0 : 0 ≤ Real.logb b ct.Y := by
    rcases Nat.eq_zero_or_pos ct.Y with h0 | h0
    · rw [h0]; simp
    · exact Real.logb_nonneg hb1 (by exact_mod_cast h0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 0.01 * Real.logb ct.b ct.Y by
      show (0 : ℝ) ≤ 0.01 * Real.logb b ct.Y; positivity)
    have h2 : (0.01 : ℝ) * Real.logb ct.b ct.Y ≤ 0.01 * ν := by
      show (0.01 : ℝ) * Real.logb b ct.Y ≤ 0.01 * ν; linarith
    linarith
  · show ((⌊ℓ * Real.logb b ct.Y⌋₊ : ℕ) : ℝ) ≤ ℓ * ν
    exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  · have h1 : (0.03 : ℝ) * ν - 1 < ⌊(0.03 : ℝ) * ν⌋₊ := Nat.sub_one_lt_floor _
    have hB5 : ⌊(0.03 : ℝ) * ν⌋₊ ≤ (IntQ.C2.B ct) := le_rfl
    have : ((⌊(0.03 : ℝ) * ν⌋₊ : ℕ) : ℝ) ≤ (IntQ.C2.B ct) := by exact_mod_cast hB5
    linarith
  · show IntQ.BexQ ν ≤ Aex ν
    unfold IntQ.BexQ Aex
    exact Nat.floor_le_floor (by nlinarith)

/-- (PROVED) the retained block read on the circle: `g(z) = gU((⌊P(z_0)/Q⌋ + a_0 z)/U)`, `U = b^B`,
when its lower edge is `B - ℓ''`. -/
theorem claimPQ_block_deletion_g_eq (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (γ ℓ : ℝ) (hlB : ct.lexp ℓ ≤ (IntQ.C2.B ct))
    (hBA : (IntQ.C2.B ct) ≤ ct.A) (hprevB : IntQ.block_deletion_prev ct ℓ (IntQ.C2.B ct) = (IntQ.C2.B ct) - ct.lexp ℓ) (z : ℤ) :
    claimPQ_block_deletion_g ct sp γ ℓ z =
      claim_block_deletion_gU ct.b γ (ct.lexp ℓ)
        (((claimPQ_block_deletion_m ct sp (fun _ => false) : ℝ)
          + (claimPQ_block_deletion_a ct sp (fun _ => false) : ℝ) * z) / (ct.b : ℝ) ^ (IntQ.C2.B ct)) := by
  unfold claimPQ_block_deletion_g claimPQ_block_deletion_phi claim_block_deletion_gU
  have hcp : ∀ w : ℂ, cpow (fun _ : Fin N => false) w = w := fun w => by unfold cpow; simp
  simp only [hcp]
  set Nz : ℤ := claimPQ_block_deletion_m ct sp (fun _ => false)
    + claimPQ_block_deletion_a ct sp (fun _ => false) * z with hNz
  have hNr : ((claimPQ_block_deletion_m ct sp (fun _ => false) : ℝ)
      + (claimPQ_block_deletion_a ct sp (fun _ => false) : ℝ) * z) = (Nz : ℝ) := by
    rw [hNz]; push_cast; ring
  rw [hNr]
  have hQ : ((ct.Q : ℕ) : ℤ) = (ct.b : ℤ) ^ ct.A := by unfold Ctx.Q; push_cast; ring
  congr 3
  unfold Spec.sb
  congr 2
  rw [hQ, claim_block_deletion_mod_mod ct.b ct.A (IntQ.C2.B ct) hb hBA, hprevB]
  set pv := (IntQ.C2.B ct) - ct.lexp ℓ with hpv
  have hbB : (0 : ℤ) < (ct.b : ℤ) ^ (IntQ.C2.B ct) := by positivity
  have h0 : 0 ≤ Nz % ((ct.b : ℤ) ^ (IntQ.C2.B ct)) := Int.emod_nonneg _ hbB.ne'
  have hw : 0 < ct.b ^ pv := pow_pos (by omega) _
  -- the fractional part
  have hfr : Int.fract ((Nz : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct))
      = ((Nz % ((ct.b ^ (IntQ.C2.B ct) : ℕ) : ℤ) : ℤ) : ℝ) / ((ct.b ^ (IntQ.C2.B ct) : ℕ) : ℝ) := by
    have := Int.fract_div_intCast_eq_div_intCast_mod (k := ℝ) (m := Nz) (n := ct.b ^ (IntQ.C2.B ct))
    push_cast at this ⊢; exact this
  have hsplit : ((ct.b ^ (IntQ.C2.B ct) : ℕ) : ℝ) = (ct.b : ℝ) ^ ct.lexp ℓ * ((ct.b ^ pv : ℕ) : ℝ) := by
    push_cast; rw [← pow_add]; congr 1; omega
  have hval : (ct.b : ℝ) ^ ct.lexp ℓ * Int.fract ((Nz : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct))
      = ((Nz % ((ct.b : ℤ) ^ (IntQ.C2.B ct)) : ℤ) : ℝ) / ((ct.b ^ pv : ℕ) : ℝ) := by
    rw [hfr, hsplit]
    have : (0 : ℝ) < (ct.b : ℝ) ^ ct.lexp ℓ := by positivity
    have : (0 : ℝ) < ((ct.b ^ pv : ℕ) : ℝ) := by exact_mod_cast hw
    push_cast; field_simp
  rw [hval, claim_block_deletion_floor_div _ _ hw]
  have : (((Nz % ((ct.b : ℤ) ^ (IntQ.C2.B ct))).toNat / ct.b ^ pv : ℕ) : ℤ)
      = (((Nz % ((ct.b : ℤ) ^ (IntQ.C2.B ct))) / ((ct.b ^ pv : ℕ) : ℤ)).toNat : ℤ) := by
    rw [Int.natCast_div, Int.toNat_of_nonneg h0,
      Int.toNat_of_nonneg (Int.ediv_nonneg h0 (by positivity))]
  exact_mod_cast this

set_option maxHeartbeats 1000000 in
/-- (c) at one scale, PROVED from `claim_block_deletion_ap_grid`, `claimPQ_block_deletion_g_eq` and the
first test of (9) at `v = B`, corner zero. -/
theorem claimPQ_block_deletion_uniform_ct (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (γ ℓ θ : ℝ) (hθ : 0 < θ) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ≤ 1 / 100)
    (hLX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.L ℓ : ℝ)) (hYX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.Y : ℝ))
    (hlB : ct.lexp ℓ ≤ (IntQ.C2.B ct)) (hBA : (IntQ.C2.B ct) ≤ ct.A)
    (hprevB : IntQ.block_deletion_prev ct ℓ (IntQ.C2.B ct) = (IntQ.C2.B ct) - ct.lexp ℓ) (hBE : (IntQ.C2.B ct) ∈ (IntQ.C2.endpts ct) ℓ)
    (hp : claimPQ_block_deletion_T9 ct ℓ sp) (K : ℕ) (h : Fin K → ℤ) :
    ‖avg ct.Y (claim_block_deletion_cube K h (claimPQ_block_deletion_g ct sp γ ℓ))‖
      ≤ ‖claim_block_deletion_Phi ct.b γ (ct.lexp ℓ) K (claimPQ_block_deletion_alpha ct sp h)‖
        + 2 ^ (K + 1) * 14 * ((ct.b : ℝ) ^ ct.ν) ^ (-(θ / 4)) := by
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hb1' : (1 : ℝ) < ct.b := by exact_mod_cast (by omega : 1 < ct.b)
  set X : ℝ := (ct.b : ℝ) ^ ct.ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hXθ0 : 0 < X ^ θ := by positivity
  set Lr : ℝ := (ct.L ℓ : ℝ) with hLr
  have hLrb : Lr = ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) := rfl
  have hL1 : 1 ≤ Lr := le_trans (Real.one_le_rpow hX1 hθ.le) hLX
  have hL0 : 0 < Lr := by linarith
  set Yr : ℝ := (ct.Y : ℝ) with hYr
  have hY1 : 1 ≤ Yr := le_trans (Real.one_le_rpow hX1 hθ.le) hYX
  have hY0 : 0 < Yr := by linarith
  have hYn : 1 ≤ ct.Y := by
    have : (1 : ℝ) ≤ (ct.Y : ℝ) := hY1
    exact_mod_cast this
  set a0 : ℤ := claimPQ_block_deletion_a ct sp (fun _ => false) with ha0
  set m0 : ℤ := claimPQ_block_deletion_m ct sp (fun _ => false) with hm0
  set U : ℝ := (ct.b : ℝ) ^ (IntQ.C2.B ct) with hU
  have hU0 : 0 < U := by positivity
  set β : ℝ := (a0 : ℝ) / U with hβ
  set θ0 : ℝ := (m0 : ℝ) / U with hθ0
  -- the cube of `g` is the cube of `gU` along the progression
  have hcube : ∀ y : ℤ, claim_block_deletion_cube K h (claimPQ_block_deletion_g ct sp γ ℓ) y =
      claim_block_deletion_cube K (claimPQ_block_deletion_alpha ct sp h)
        (claim_block_deletion_gU ct.b γ (ct.lexp ℓ)) (θ0 + (y : ℝ) * β) := by
    intro y
    rw [claim_block_deletion_cube_closed, claim_block_deletion_cube_closed]
    refine Finset.prod_congr rfl fun S _ => ?_
    congr 1
    rw [claimPQ_block_deletion_g_eq ct hb sp γ ℓ hlB hBA hprevB, ← ha0, ← hm0]
    congr 1
    have hs1 : (((y + ∑ i, if S i then h i else 0 : ℤ)) : ℝ)
        = (y : ℝ) + ∑ i, if S i then (h i : ℝ) else 0 := by
      push_cast; congr 1
    have hs2 : (∑ i, if S i then claimPQ_block_deletion_alpha ct sp h i else 0)
        = (a0 : ℝ) * (∑ i, if S i then (h i : ℝ) else 0) / U := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · simp [claimPQ_block_deletion_alpha, ha0, hU]
      · simp
    rw [hs1, hs2, hθ0, hβ]
    field_simp
    ring
  have havg : avg ct.Y (claim_block_deletion_cube K h (claimPQ_block_deletion_g ct sp γ ℓ)) =
      ((ct.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range ct.Y,
        claim_block_deletion_cube K (claimPQ_block_deletion_alpha ct sp h)
          (claim_block_deletion_gU ct.b γ (ct.lexp ℓ)) (θ0 + (y : ℝ) * β) := by
    unfold avg
    rw [Ico_sum_eq_range]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hcube]; push_cast; rfl
  -- tests (9) at `v = B`, corner zero
  set H : ℕ := ct.L ℓ ^ 100 with hH
  set δ : ℝ := Yr ^ (-(1 / 4 : ℝ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have htest : ∀ k : ℕ, 1 ≤ k → k ≤ H → δ ≤ dist1 ((k : ℝ) * β) := by
    intro k h1 h2
    have hLc : (1 : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ ct.L ℓ from
      Nat.one_le_pow _ _ (by omega)))
    have h9 := hp 1 (k : ℤ) (by norm_num) (by simpa using hLc) (by simp; omega)
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) (IntQ.C2.B ct) hBE (fun _ => false)
    have := h9.1
    rw [Int.cast_natCast] at this
    rw [hβ, ← mul_div_assoc]
    exact this
  have hgrid := claim_block_deletion_ap_grid ct.b hb γ (ct.lexp ℓ) K
    (claimPQ_block_deletion_alpha ct sp h) ct.Y hYn θ0 β H δ hδ0 htest
  rw [havg]
  refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl (hgrid.trans ?_))
  rw [← hLrb]
  -- `L ≤ Y^ℓ`
  have hLYl : Lr ≤ Yr ^ ℓ := by
    have hlog : 0 ≤ Real.logb ct.b Yr := Real.logb_nonneg hb1' hY1
    rw [hLr]; unfold Ctx.L Ctx.lexp; push_cast
    rw [← Real.rpow_natCast]
    calc (ct.b : ℝ) ^ ((⌊ℓ * Real.logb (ct.b : ℝ) ct.Y⌋₊ : ℕ) : ℝ)
        ≤ (ct.b : ℝ) ^ (ℓ * Real.logb ct.b Yr) :=
          Real.rpow_le_rpow_of_exponent_le hb1 (Nat.floor_le (by positivity))
      _ = Yr ^ ℓ := by
          rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
  set q : ℝ := Yr ^ (1 / 4 : ℝ) with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow hY1 (by norm_num)
  have hq0 : 0 < q := by linarith
  have hYq : Yr = q ^ 4 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hδq : δ = q⁻¹ := by rw [hδ, Real.rpow_neg hY0.le]
  have hL2 : Lr ^ 2 ≤ q := by
    calc Lr ^ 2 ≤ (Yr ^ ℓ) ^ 2 := pow_le_pow_left₀ hL0.le hLYl 2
      _ = Yr ^ (2 * ℓ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; ring_nf
      _ ≤ q := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have hlogH : 1 + Real.log H ≤ 5 * q := by
    have hHr : (H : ℝ) = Lr ^ 100 := by rw [hH, hLr]; push_cast; ring
    rw [hHr, Real.log_pow]
    have h1 : Real.log Lr ≤ ℓ * Real.log Yr := by
      have := Real.log_le_log hL0 hLYl
      rwa [Real.log_rpow hY0] at this
    have h2 : Real.log Yr ≤ 4 * q := by
      have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 4 by norm_num)
      rw [hq]; linarith [show Yr ^ (1 / 4 : ℝ) / (1 / 4) = 4 * Yr ^ (1 / 4 : ℝ) by ring]
    have h3 : 0 ≤ Real.log Yr := Real.log_nonneg hY1
    have h4 : ℓ * Real.log Yr ≤ (1 / 100) * Real.log Yr := mul_le_mul_of_nonneg_right hℓ h3
    push_cast
    linarith
  have hD2 : (1 + Real.log H) / (Yr * δ) ≤ 5 / q ^ 2 := by
    rw [hYq, hδq, div_le_div_iff₀ (by positivity) (by positivity)]
    have : q ^ 4 * q⁻¹ = q ^ 3 := by field_simp
    rw [this]
    have := mul_le_mul_of_nonneg_right hlogH (sq_nonneg q)
    nlinarith
  have hD1 : 8 / ((H : ℝ) + 1) ≤ 8 / Lr ^ 3 := by
    have hHr : (H : ℝ) = Lr ^ 100 := by rw [hH, hLr]; push_cast; ring
    rw [hHr]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have : Lr ^ 3 ≤ Lr ^ 100 := pow_le_pow_right₀ hL1 (by norm_num)
    linarith
  have hKpos : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
  have hfac : Lr ^ 2 + 2 ^ K * Lr ≤ 2 ^ (K + 1) * Lr ^ 2 := by
    have e : (2 : ℝ) ^ (K + 1) * Lr ^ 2 = 2 ^ K * Lr ^ 2 + 2 ^ K * Lr ^ 2 := by ring
    have h1 : Lr ^ 2 ≤ 2 ^ K * Lr ^ 2 := le_mul_of_one_le_left (by positivity) hKpos
    have h2 : 2 ^ K * Lr ≤ 2 ^ K * Lr ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  have hinvL : 1 / Lr ≤ X ^ (-(θ / 4)) := by
    calc 1 / Lr ≤ 1 / X ^ θ := one_div_le_one_div_of_le hXθ0 hLX
      _ = X ^ (-θ) := by rw [Real.rpow_neg hX0.le, one_div]
      _ ≤ X ^ (-(θ / 4)) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hinvq : 1 / q ≤ X ^ (-(θ / 4)) := by
    have : (X ^ θ) ^ (1 / 4 : ℝ) ≤ q := Real.rpow_le_rpow hXθ0.le hYX (by norm_num)
    rw [← Real.rpow_mul hX0.le] at this
    calc 1 / q ≤ 1 / X ^ (θ * (1 / 4)) := one_div_le_one_div_of_le (by positivity) this
      _ = X ^ (-(θ / 4)) := by rw [Real.rpow_neg hX0.le, one_div]; ring_nf
  set Dsc := 8 / ((H : ℝ) + 1) + (1 + Real.log H) / (Yr * δ) with hDsc
  have hDsc0 : 0 ≤ Dsc := by
    have : 0 ≤ Real.log H := Real.log_natCast_nonneg H
    positivity
  have hDle : Dsc ≤ 8 / Lr ^ 3 + 5 / q ^ 2 := by rw [hDsc]; linarith
  have hLq : Lr ^ 2 / q ^ 2 ≤ 1 / q := by
    rw [div_le_div_iff₀ (by positivity) hq0]; nlinarith
  calc (Lr ^ 2 + 2 ^ K * Lr) * Dsc + 2 ^ (K + 1) / Lr
      ≤ 2 ^ (K + 1) * Lr ^ 2 * (8 / Lr ^ 3 + 5 / q ^ 2) + 2 ^ (K + 1) / Lr :=
        add_le_add (mul_le_mul hfac hDle hDsc0 (by positivity)) le_rfl
    _ = 2 ^ (K + 1) * (8 * (1 / Lr) + 5 * (Lr ^ 2 / q ^ 2) + 1 / Lr) := by
        field_simp
        try ring
    _ ≤ 2 ^ (K + 1) * (8 * X ^ (-(θ / 4)) + 5 * (1 / q) + X ^ (-(θ / 4))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 2 ^ (K + 1) * (8 * X ^ (-(θ / 4)) + 5 * X ^ (-(θ / 4)) + X ^ (-(θ / 4))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 ^ (K + 1) * 14 * X ^ (-(θ / 4)) := by ring

open scoped Classical in
/-- (PROVED) the guard arc count at one scale, from `erdos_turan_AP` (via
`claim_block_deletion_arc_count`) and the first test of (9) at the preceding endpoint. -/
theorem claimPQ_block_deletion_guard_arc_ct (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ θ : ℝ) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hLX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.L ℓ : ℝ)) (hYX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.Y : ℝ))
    (hLY : (ct.L ℓ : ℝ) ≤ ct.Y) (hl1 : 1 ≤ ct.lexp ℓ) (hv0A : (IntQ.C2.v0 ct) ℓ ≤ ct.A)
    (hp : claimPQ_block_deletion_T9 ct ℓ sp) (p : (Fin N → Bool) × ℕ)
    (hpdel : p ∈ IntQ.block_deletion_del ct (N := N) ℓ) (hpv0 : p.2 ≠ (IntQ.C2.v0 ct) ℓ) (σ : ℤ) :
    ((((Finset.range ct.Y).filter (fun y : ℕ =>
        dist1 (((claimPQ_block_deletion_m ct sp p.1
            + claimPQ_block_deletion_a ct sp p.1 * ((y : ℤ) + σ) : ℤ) : ℝ)
          / (ct.b : ℝ) ^ IntQ.block_deletion_prev ct ℓ p.2)
        ≤ (ct.L ℓ : ℝ) ^ (-1 - ρ) / 5 * (ct.b : ℝ) ^ p.2
          / (ct.b : ℝ) ^ IntQ.block_deletion_prev ct ℓ p.2)).card : ℕ) : ℝ)
      ≤ 410 * ((ct.b : ℝ) ^ ct.ν) ^ (-(min (θ * ρ) (θ / 2))) * ct.Y := by
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hb0 : (0 : ℝ) < ct.b := by linarith
  set X : ℝ := (ct.b : ℝ) ^ ct.ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  set c := min (θ * ρ) (θ / 2) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  set v := p.2 with hv
  set pv := IntQ.block_deletion_prev ct ℓ v with hpv
  have hpE : v ∈ (IntQ.C2.endpts ct) ℓ := (Finset.mem_product.1 (Finset.mem_filter.1 hpdel).1).2
  obtain ⟨hpvE, hvpv⟩ := IntQ.block_deletion_prev_struct ct ℓ hl1 hv0A v hpE hpv0
  have hpvv : pv ≤ v := IntQ.block_deletion_prev_le ct ℓ v
  set Lr : ℝ := (ct.L ℓ : ℝ) with hLr
  have hLrb : Lr = (ct.b : ℝ) ^ ct.lexp ℓ := by rw [hLr]; unfold Ctx.L; push_cast; ring
  have hL1 : 1 ≤ Lr := by rw [hLrb]; exact one_le_pow₀ hb1
  have hL0 : 0 < Lr := by linarith
  set Yr : ℝ := (ct.Y : ℝ) with hYr
  have hXθ0 : 0 < X ^ θ := by positivity
  have hY1 : 1 ≤ Yr := le_trans (Real.one_le_rpow hX1 hθ.le) hYX
  have hY0 : 0 < Yr := by linarith
  -- the threshold
  set thr : ℝ := Lr ^ (-1 - ρ) / 5 * (ct.b : ℝ) ^ v / (ct.b : ℝ) ^ pv with hthr
  have hratio : (ct.b : ℝ) ^ v / (ct.b : ℝ) ^ pv ≤ Lr := by
    rw [div_le_iff₀ (by positivity), hLrb, ← pow_add]
    exact pow_le_pow_right₀ hb1 (by omega)
  have hthr_le : thr ≤ Lr ^ (-ρ) / 5 := by
    have e : Lr ^ (-ρ) = Lr ^ (-1 - ρ) * Lr := by
      rw [show -ρ = (-1 - ρ) + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
    have ht : thr = Lr ^ (-1 - ρ) / 5 * ((ct.b : ℝ) ^ v / (ct.b : ℝ) ^ pv) := by rw [hthr]; ring
    rw [ht, e]
    calc Lr ^ (-1 - ρ) / 5 * ((ct.b : ℝ) ^ v / (ct.b : ℝ) ^ pv) ≤ Lr ^ (-1 - ρ) / 5 * Lr :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = Lr ^ (-1 - ρ) * Lr / 5 := by ring
  have hthr0 : 0 < thr := by positivity
  have hLρ : Lr ^ (-ρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hthr14 : thr ≤ 1 / 4 := by linarith
  -- the progression
  set a : ℤ := claimPQ_block_deletion_a ct sp p.1 with ha
  set m : ℤ := claimPQ_block_deletion_m ct sp p.1 with hm
  set ξ : ℝ := (a : ℝ) / (ct.b : ℝ) ^ pv with hξ
  set β : ℝ := ((m + a * σ : ℤ) : ℝ) / (ct.b : ℝ) ^ pv with hβ
  have hcongr : (Finset.range ct.Y).filter (fun y : ℕ =>
      dist1 (((m + a * ((y : ℤ) + σ) : ℤ) : ℝ) / (ct.b : ℝ) ^ pv) ≤ thr) =
      (Finset.range ct.Y).filter (fun y : ℕ => dist1 ((y : ℝ) * ξ + β) ≤ thr) := by
    refine Finset.filter_congr fun y _ => ?_
    rw [show (((m + a * ((y : ℤ) + σ) : ℤ) : ℝ) / (ct.b : ℝ) ^ pv) = (y : ℝ) * ξ + β by
      rw [hξ, hβ]; push_cast; field_simp; ring]
  -- the tests (9) at the endpoint `pv`
  set H : ℕ := ct.L ℓ ^ 100 with hH
  set δ : ℝ := Yr ^ (-(1 / 4 : ℝ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have htest : ∀ h : ℕ, 1 ≤ h → h ≤ H → δ ≤ dist1 ((h : ℝ) * ξ) := by
    intro h h1 h2
    have hLc : (1 : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ ct.L ℓ from
      Nat.one_le_pow _ _ (by omega)))
    have h9 := hp 1 (h : ℤ) (by norm_num) (by simpa using hLc) (by simp; omega)
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) pv hpvE p.1
    have := h9.1
    rw [Int.cast_natCast] at this
    rw [hξ, ← mul_div_assoc]
    exact this
  have hcount := claim_block_deletion_arc_count ct.Y ξ β thr hthr0 hthr14 H δ hδ0 htest
  rw [hcongr]
  refine hcount.trans ?_
  -- the three error terms
  have hXc : ∀ c' : ℝ, c ≤ c' → X ^ (-c') ≤ X ^ (-c) := fun c' h =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  -- (i) `3 thr Y ≤ X^{-c} Y`
  have hLρX : Lr ^ (-ρ) ≤ X ^ (-c) := by
    calc Lr ^ (-ρ) ≤ (X ^ θ) ^ (-ρ) := Real.rpow_le_rpow_of_nonpos hXθ0 hLX (by linarith)
      _ = X ^ (-(θ * ρ)) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ X ^ (-c) := hXc _ (min_le_left _ _)
  have t1 : 3 * thr * Yr ≤ X ^ (-c) * Yr := by
    have : 3 * thr ≤ X ^ (-c) := by linarith
    exact mul_le_mul_of_nonneg_right this hY0.le
  -- (ii) `8Y/(H+1) ≤ 8 X^{-c} Y`
  have hHr : (H : ℝ) = Lr ^ 100 := by rw [hH, hLr]; push_cast; ring
  have t2 : 8 * Yr / ((H : ℝ) + 1) ≤ 8 * X ^ (-c) * Yr := by
    have hLp : (X ^ θ) ^ (100 : ℕ) ≤ Lr ^ 100 := pow_le_pow_left₀ hXθ0.le hLX 100
    have hX100 : (X ^ θ) ^ (100 : ℕ) = X ^ (100 * θ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; ring_nf
    have hpos : 0 < X ^ (100 * θ) := by positivity
    have h1 : 8 * Yr / ((H : ℝ) + 1) ≤ 8 * Yr / X ^ (100 * θ) := by
      apply div_le_div_of_nonneg_left (by positivity) hpos
      rw [hHr, ← hX100]; linarith
    have h2 : 8 * Yr / X ^ (100 * θ) = 8 * X ^ (-(100 * θ)) * Yr := by
      rw [Real.rpow_neg hX0.le]; field_simp
    have h3 : X ^ (-(100 * θ)) ≤ X ^ (-c) := hXc _ (by
      have := min_le_right (θ * ρ) (θ / 2); linarith)
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) hY0.le)
  -- (iii) `(1 + log H)/δ ≤ 401 X^{-c} Y`
  have hY4 : 1 ≤ Yr ^ (1 / 4 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
  have hlogY : Real.log Yr ≤ 4 * Yr ^ (1 / 4 : ℝ) := by
    have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 4 by norm_num)
    linarith [show Yr ^ (1 / 4 : ℝ) / (1 / 4) = 4 * Yr ^ (1 / 4 : ℝ) by ring]
  have hlogH : Real.log H ≤ 400 * Yr ^ (1 / 4 : ℝ) := by
    rw [hHr, Real.log_pow]
    have h1 := Real.log_le_log hL0 hLY
    push_cast; linarith
  have hinvδ : 1 / δ = Yr ^ (1 / 4 : ℝ) := by
    rw [hδ, Real.rpow_neg hY0.le]; field_simp
  have hhalf : Yr ^ (1 / 4 : ℝ) * Yr ^ (1 / 4 : ℝ) = Yr * Yr ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hY0, show Yr * Yr ^ (-(1 / 2 : ℝ)) = Yr ^ (1 : ℝ) * Yr ^ (-(1 / 2 : ℝ)) by
      rw [Real.rpow_one], ← Real.rpow_add hY0]; norm_num
  have hYhalf : Yr ^ (-(1 / 2 : ℝ)) ≤ X ^ (-c) := by
    calc Yr ^ (-(1 / 2 : ℝ)) ≤ (X ^ θ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hXθ0 hYX (by norm_num)
      _ = X ^ (-(θ / 2)) := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ X ^ (-c) := hXc _ (min_le_right _ _)
  have t3 : (1 + Real.log H) / δ ≤ 401 * X ^ (-c) * Yr := by
    rw [div_eq_mul_one_div, hinvδ]
    have hlH0 : 0 ≤ Real.log H := Real.log_natCast_nonneg H
    calc (1 + Real.log H) * Yr ^ (1 / 4 : ℝ) ≤ (401 * Yr ^ (1 / 4 : ℝ)) * Yr ^ (1 / 4 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ = 401 * (Yr * Yr ^ (-(1 / 2 : ℝ))) := by rw [mul_assoc, hhalf]
      _ ≤ 401 * (Yr * X ^ (-c)) := by gcongr
      _ = 401 * X ^ (-c) * Yr := by ring
  have hXc0 : 0 ≤ X ^ (-c) * Yr := by positivity
  linarith

open scoped Classical in
/-- (a) guard arc count, SORRY (the analytic content of the guard, INT §8 ¶2): for a deleted block
`(ω, v)` other than the bottom one and any vertex offset `σ`, the `y < Y` with `(⌊P(z_ω)/Q⌋ +
a_ω (y + σ)) / b^{v⁻}` within `L^{-1-ρ} b^{v - v⁻}/5` of an integer (`v⁻` the preceding endpoint) have
power-small density. Proof route: `v - v⁻ ≤ ℓ''` (consecutive endpoints), so the arc has length
`≤ 2L^{-ρ}/5`; `erdos_turan_AP` (DigitSums.ErdosTuran) with `H = L^{100}` and the first test of (9)
at the endpoint `v⁻` (`‖n a_ω / b^{v⁻}‖ ≥ Y^{-1/4}`) bounds the count by
`Y (2L^{-ρ}/5 + 8 L^{-100}) + Y^{1/4}(1 + 100 log L)`; `L, Y ≥ X^θ`. -/
theorem claimPQ_block_deletion_guard_arc (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ p ∈ IntQ.block_deletion_del (cts ν K) (N := N) ℓ, p.2 ≠ (IntQ.C2.v0 (cts ν K)) ℓ → ∀ σ : ℤ,
      ((((Finset.range (cts ν K).Y).filter (fun y : ℕ =>
          dist1 (((claimPQ_block_deletion_m (cts ν K) sp p.1
              + claimPQ_block_deletion_a (cts ν K) sp p.1 * ((y : ℤ) + σ) : ℤ) : ℝ)
            / ((cts ν K).b : ℝ) ^ IntQ.block_deletion_prev (cts ν K) ℓ p.2)
          ≤ ((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 5 * ((cts ν K).b : ℝ) ^ p.2
            / ((cts ν K).b : ℝ) ^ IntQ.block_deletion_prev (cts ν K) ℓ p.2)).card : ℕ) : ℝ)
        ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (cts ν K).Y)) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_block_deletion_LY b hb P hd ue hue)
    (claimPQ_block_deletion_Bmem b hb P hd ue hue)) ?_
  rintro pr ⟨hLY, hBm⟩ ν1 bands hbands
  refine ⟨1, one_pos, fun ℓ hℓ hℓ1 Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨θ, hθ, νL, HL⟩ := hLY ν1 bands hbands ℓ hℓ hℓ1.le
  obtain ⟨νB, HB⟩ := hBm ν1 bands hbands ℓ hℓ
  refine ⟨min (θ * ρ) (θ / 2), lt_min (by positivity) (by positivity), 410, by norm_num,
    max νL νB, ?_⟩
  intro ν hν K hK N hN sp hp p hpdel hpv0 σ
  obtain ⟨hLX, hYX, hLY', hl1⟩ := HL ν (le_trans (le_max_left _ _) hν) K hK
  have hv0A := (HB ν (le_trans (le_max_right _ _) hν) K hK).1
  exact claimPQ_block_deletion_guard_arc_ct (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) hb sp ℓ ρ θ hρ hθ
    hLX hYX hLY' hl1 hv0A hp p hpdel hpv0 σ

open scoped Classical in
/-- (a) guard cost, PROVED from `claimPQ_block_deletion_guard_arc` (and `claimPQ_block_deletion_Kbound`):
INT §8 ¶2 "At each other step the two copies agree off a guard of relative width `O(L^{-ρ})` at the
lower edge of that block by (9) at the preceding endpoint ... The bottom block is invariant exactly."
The set of `y < Y` at which some deleted block factor changes under its own step direction, at some
vertex of the corresponding face, has power-small density. -/
theorem claimPQ_block_deletion_guard (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ τ ∈ Fintype.piFinset (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D),
      ((((Finset.range (cts ν K).Y).filter (fun y : ℕ =>
          ∃ p ∈ IntQ.block_deletion_del (cts ν K) (N := N) ℓ,
          ∃ j, (IntQ.block_deletion_steps (cts ν K) (N := N) ℓ D).get j = some p ∧
          ∃ S : Fin (IntQ.block_deletion_K (cts ν K) (N := N) ℓ D) → Bool, S j = false ∧
            claimPQ_block_deletion_phi (cts ν K) sp γ ℓ p
                ((y : ℤ) + (∑ i, if S i then (τ - τ') i else 0) + (τ - τ') j) ≠
              claimPQ_block_deletion_phi (cts ν K) sp γ ℓ p
                ((y : ℤ) + ∑ i, if S i then (τ - τ') i else 0))).card : ℕ) : ℝ)
        ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (cts ν K).Y)) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_block_deletion_guard_arc b hb P hd hlead γ hγ D ue hue)
    (claimPQ_block_deletion_Kbound b hb P hd ue hue)) ?_
  rintro pr ⟨hA, hK⟩ ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HA⟩ := hA ν1 bands hbands
  have HK := hK ν1 bands hbands
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨c, hc, C, hC, ν0, HA'⟩ := HA ℓ hℓ hℓ' Nmax ρ hρ hρ'
  obtain ⟨E0, νK, HK'⟩ := HK ℓ hℓ
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  refine ⟨c, hc, ((2 ^ Nmax * E0 * 2 ^ Kmax : ℕ) : ℝ) * C, by positivity, max ν0 νK, ?_⟩
  intro ν hν K hK N hN sp hp τ hτ τ' hτ'
  have harc := HA' ν (le_trans (le_max_left _ _) hν) K hK N hN sp hp
  have hE0 := HK' ν (le_trans (le_max_right _ _) hν) K hK
  have hbct : 2 ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b := hb
  set η : ℝ := ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) ^ (-1 - ρ) / 5 with hη
  set I := ((IntQ.block_deletion_del (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ).filter (fun p => p.2 ≠ (IntQ.C2.v0 (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) ℓ)) ×ˢ
    (Finset.univ : Finset (Fin (IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) → Bool)) with hI
  set Arc : ((Fin N → Bool) × ℕ) × (Fin (IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) → Bool) → Finset ℕ := fun q =>
    (Finset.range (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y).filter (fun y : ℕ =>
      dist1 (((claimPQ_block_deletion_m (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp q.1.1
          + claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp q.1.1
            * ((y : ℤ) + ∑ i, if q.2 i then (τ - τ') i else 0) : ℤ) : ℝ)
        / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ IntQ.block_deletion_prev (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) ℓ q.1.2)
      ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) ^ (-1 - ρ) / 5 * ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ q.1.2
        / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ IntQ.block_deletion_prev (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) ℓ q.1.2) with hArc
  have hArcC : ∀ q ∈ I, ((Arc q).card : ℝ) ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := by
    intro q hq
    obtain ⟨hq1, -⟩ := Finset.mem_product.1 hq
    obtain ⟨hpdel, hpv0⟩ := Finset.mem_filter.1 hq1
    exact harc q.1 hpdel hpv0 _
  have hcardI : (I.card : ℝ) ≤ ((2 ^ Nmax * E0 * 2 ^ Kmax : ℕ) : ℝ) := by
    have h1 : I.card ≤ (IntQ.block_deletion_del (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ).card * 2 ^ (IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) := by
      rw [hI, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    have h2 : (IntQ.block_deletion_del (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ).card ≤ 2 ^ Nmax * E0 := by
      unfold IntQ.block_deletion_del
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    have h3 : (IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) ≤ Kmax := by
      have := IntQ.block_deletion_K_le (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) N ℓ D
      have h4 : 2 ^ N * ((IntQ.C2.endpts (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) ℓ).card ≤ 2 ^ Nmax * E0 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
      omega
    have h5 : 2 ^ (IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) ≤ 2 ^ Kmax := Nat.pow_le_pow_right (by norm_num) h3
    exact_mod_cast h1.trans (Nat.mul_le_mul h2 h5)
  have hsub : ((Finset.range (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y).filter (fun y : ℕ =>
      ∃ p ∈ IntQ.block_deletion_del (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ,
      ∃ j, (IntQ.block_deletion_steps (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D).get j = some p ∧
      ∃ S : Fin (IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) → Bool, S j = false ∧
        claimPQ_block_deletion_phi (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp γ ℓ p
            ((y : ℤ) + (∑ i, if S i then (τ - τ') i else 0) + (τ - τ') j) ≠
          claimPQ_block_deletion_phi (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp γ ℓ p
            ((y : ℤ) + ∑ i, if S i then (τ - τ') i else 0))) ⊆ I.biUnion Arc := by
    intro y hy
    obtain ⟨hyY, p, hpdel, j, hj, S, hSj, hne⟩ := Finset.mem_filter.1 hy
    have hpE : p.2 ∈ (IntQ.C2.endpts (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) ℓ := (Finset.mem_product.1 (Finset.mem_filter.1 hpdel).1).2
    have hpv : p.2 ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).A := IntQ.block_deletion_endpts_le (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) ℓ _ hpE
    have hτj : τ j ∈ claimPQ_block_deletion_T (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D j := Fintype.mem_piFinset.1 hτ j
    have hτ'j : τ' j ∈ claimPQ_block_deletion_T (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D j := Fintype.mem_piFinset.1 hτ' j
    have hTj : claimPQ_block_deletion_T (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D j =
        claimPQ_block_deletion_Tstep (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ (some p) := by
      unfold claimPQ_block_deletion_T; rw [hj]
    rw [hTj] at hτj hτ'j
    simp only [claimPQ_block_deletion_Tstep] at hτj hτ'j
    by_cases h0 : p.2 = (IntQ.C2.v0 (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) ℓ
    · exfalso
      rw [if_pos h0] at hτj hτ'j
      obtain ⟨n, hn, hnτ⟩ := Finset.mem_image.1 hτj
      obtain ⟨n', hn', hnτ'⟩ := Finset.mem_image.1 hτ'j
      have hd1 := (Finset.mem_filter.1 hn).2
      have hd2 := (Finset.mem_filter.1 hn').2
      apply hne
      refine claimPQ_block_deletion_phi_shift0 (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) hbct sp γ ℓ p hpv _ _ ?_
      change _ ∣ τ j - τ' j
      rw [← hnτ, ← hnτ', h0]
      exact dvd_sub (by exact_mod_cast hd1) (by exact_mod_cast hd2)
    · rw [if_neg h0] at hτj hτ'j
      obtain ⟨n, hn, hnτ⟩ := Finset.mem_image.1 hτj
      obtain ⟨n', hn', hnτ'⟩ := Finset.mem_image.1 hτ'j
      have hd1 := (Finset.mem_filter.1 hn).2
      have hd2 := (Finset.mem_filter.1 hn').2
      refine Finset.mem_biUnion.2 ⟨(p, S), Finset.mem_product.2
        ⟨Finset.mem_filter.2 ⟨hpdel, h0⟩, Finset.mem_univ _⟩, ?_⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Finset.mem_range.1 hyY), ?_⟩
      by_contra hfar
      push_neg at hfar
      apply hne
      refine claimPQ_block_deletion_phi_shift (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) hbct sp γ ℓ p hpv _ _ η ?_ hfar
      change dist1 (_ * (((τ j - τ' j : ℤ)) : ℝ) / _) ≤ _
      have e : (claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp p.1 : ℝ) * (((τ j - τ' j : ℤ)) : ℝ)
          / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ p.2 = (claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp p.1 : ℝ) * (n : ℝ)
            / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ p.2 - (claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp p.1 : ℝ) * (n' : ℝ)
            / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ p.2 := by
        rw [← hnτ, ← hnτ']; push_cast; ring
      rw [e]
      refine (claim_block_deletion_dist1_sub _ _).trans ?_
      rw [hη]; linarith
  have hfin := Finset.card_le_card hsub
  have hbu := Finset.card_biUnion_le (s := I) (t := Arc)
  have hsum : (∑ q ∈ I, ((Arc q).card : ℝ)) ≤ I.card * (C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hArcC
  have hX0 : 0 ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := by positivity
  calc _ ≤ ((I.biUnion Arc).card : ℝ) := by exact_mod_cast hfin
    _ ≤ ∑ q ∈ I, ((Arc q).card : ℝ) := by exact_mod_cast hbu
    _ ≤ I.card * (C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y) := hsum
    _ ≤ ((2 ^ Nmax * E0 * 2 ^ Kmax : ℕ) : ℝ) * (C * ((b : ℝ) ^ ν) ^ (-c) * (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y) :=
        mul_le_mul_of_nonneg_right hcardI hX0
    _ = _ := by ring

open scoped Classical in
/-- (a) PROVED from the guard cost and the algebra (block factorization `claimPQ_block_deletion_F0_eq`,
multiplicativity `claim_block_deletion_cube_prod`, pairing `claim_block_deletion_cube_cancel`):
INT §8 ¶1–2, "Delete every block except the retained one by a separate differencing step in y".
For every pair of draw vectors in the support of the laws, the cube of the digit part `F0` agrees
with the cube of the retained block `g` up to a power. -/
theorem claimPQ_block_deletion_delete (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ τ ∈ Fintype.piFinset (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D),
      ‖avg (cts ν K).Y (claim_block_deletion_cube _ (τ - τ')
          (claimPQ_block_deletion_F0 (cts ν K) sp γ))‖
        ≤ ‖avg (cts ν K).Y (claim_block_deletion_cube _ (τ - τ')
            (claimPQ_block_deletion_g (cts ν K) sp γ ℓ))‖ + C * ((b : ℝ) ^ ν) ^ (-c))) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_block_deletion_guard b hb P hd hlead γ hγ D ue hue)
    (claimPQ_block_deletion_Bmem b hb P hd ue hue)) ?_
  rintro pr ⟨hG, hBm⟩ ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HG⟩ := hG ν1 bands hbands
  have HB := hBm ν1 bands hbands
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨c, hc, C, hC, ν0, HG'⟩ := HG ℓ hℓ hℓ' Nmax ρ hρ hρ'
  obtain ⟨νB, HB'⟩ := HB ℓ hℓ
  refine ⟨c, hc, 2 * C, by positivity, max ν0 νB, ?_⟩
  intro ν hν K hK N hN sp hp τ hτ τ' hτ'
  have hbad := HG' ν (le_trans (le_max_left _ _) hν) K hK N hN sp hp
    τ hτ τ' hτ'
  have hBmem := (HB' ν (le_trans (le_max_right _ _) hν) K hK).2
  have hbct : 2 ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b := hb
  have hφn : ∀ p z, ‖claimPQ_block_deletion_phi (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp γ ℓ p z‖ = 1 :=
    fun p z => by simp only [claimPQ_block_deletion_phi, GCSAux.norm_cpow, H4.norm_e]
  have hsplit := claimPQ_block_deletion_F0_eq (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) hbct sp γ ℓ
  have hF0n : ∀ z, ‖claimPQ_block_deletion_F0 (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp γ z‖ ≤ 1 :=
    fun z => by rw [hsplit, norm_prod]; exact le_of_eq (Finset.prod_eq_one fun p _ => hφn p z)
  have hgn : ∀ z, ‖claimPQ_block_deletion_g (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp γ ℓ z‖ ≤ 1 :=
    fun z => le_of_eq (hφn _ z)
  have key := claim_block_deletion_avg_close _ _ _
    (claim_block_deletion_cube_norm _ (τ - τ') _ hF0n) (claim_block_deletion_cube_norm _ (τ - τ') _ hgn)
    _ ?_ _ hbad (by positivity)
  · linarith
  intro y hyY hy
  have hfilt : ((Finset.univ : Finset (Fin N → Bool)) ×ˢ (IntQ.C2.endpts (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) ℓ).filter
      (fun p => p.1 = (fun _ => false) ∧ p.2 = (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)))
        = {((fun _ => false), (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)))} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, h1, h2⟩; exact Prod.ext h1 h2
    · rintro rfl; exact ⟨hBmem, rfl, rfl⟩
  rw [show claimPQ_block_deletion_F0 (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp γ = fun z => _ from
    funext hsplit, claim_block_deletion_cube_prod, ← Finset.prod_filter_mul_prod_filter_not _
    (fun p => p.1 = (fun _ => false) ∧ p.2 = (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx))), hfilt,
    Finset.prod_singleton]
  have hone : ∀ p ∈ ((Finset.univ : Finset (Fin N → Bool)) ×ˢ (IntQ.C2.endpts (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) ℓ).filter
      (fun p => ¬ (p.1 = (fun _ => false) ∧ p.2 = (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)))),
      claim_block_deletion_cube _ (τ - τ')
        (claimPQ_block_deletion_phi (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp γ ℓ p) y = 1 := by
    intro p hpdel
    have hpdel' : p ∈ IntQ.block_deletion_del (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ := by
      unfold IntQ.block_deletion_del; convert hpdel
    have hmem : some p ∈ IntQ.block_deletion_steps (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D := by
      unfold IntQ.block_deletion_steps
      exact List.mem_append_left _ (List.mem_map.2 ⟨p, Finset.mem_toList.2 hpdel', rfl⟩)
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hmem
    refine claim_block_deletion_cube_cancel _ (τ - τ') _ (hφn p) j y fun S hS => ?_
    by_contra hne
    exact hy (Finset.mem_filter.2 ⟨Finset.mem_range.2 hyY, p, hpdel', j, hj, S, hS, hne⟩)
  rw [Finset.prod_eq_one hone, mul_one]
  rfl

/-- (c) PROVED from `claimPQ_block_deletion_uniform_ct` (hence from `claim_block_deletion_ap_grid`):
INT §8 ¶3 "Replace the scaled base `(P(z_0)/Q + a_0 y)/U` modulo one by uniform at cost
`O(2^{K'} L L^{-12})` by discrepancy and the number of jumps" (discrepancy from (9) at `v = B`,
corner zero, by Erdős–Turán; the cube of `g` is a step function of the base with `≤ 2^{K'} L` jumps). -/
theorem claimPQ_block_deletion_uniform (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ τ ∈ Fintype.piFinset (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D),
      ‖avg (cts ν K).Y (claim_block_deletion_cube _ (τ - τ')
          (claimPQ_block_deletion_g (cts ν K) sp γ ℓ))‖
        ≤ ‖claim_block_deletion_Phi b γ ((cts ν K).lexp ℓ) _
            (claimPQ_block_deletion_alpha (cts ν K) sp (τ - τ'))‖
          + C * ((b : ℝ) ^ ν) ^ (-c))) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_block_deletion_LY b hb P hd ue hue)
    (pregimeQ_and (claimPQ_block_deletion_scales b hb P hd ue hue) (claimPQ_block_deletion_Kbound b hb P hd ue hue))) ?_
  rintro pr ⟨hLY, hSc, hK⟩ ν1 bands hbands
  refine ⟨1 / 100, by norm_num, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨θ, hθ, νL, HL⟩ := hLY ν1 bands hbands ℓ hℓ (by linarith)
  obtain ⟨νS, HS⟩ := hSc ν1 bands hbands ℓ hℓ
  obtain ⟨E0, νK, HK⟩ := hK ν1 bands hbands ℓ hℓ
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  refine ⟨θ / 4, by positivity, 2 ^ (Kmax + 1) * 14, by positivity,
    max (max νL νS) (max νK 200), ?_⟩
  intro ν hν K hK N hN sp hp τ hτ τ' hτ'
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνS : νS ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν200 : 200 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  obtain ⟨hLX, hYX, -, hl1⟩ := HL ν hνL K hK
  obtain ⟨hc, hlν, hB5, hBA⟩ := HS ν hνS K hK
  have hE0 := HK ν hνK K hK
  have hνr : (200 : ℝ) ≤ ν := by exact_mod_cast hν200
  have hcB : ⌈(0.01 : ℝ) * Real.logb (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y⌉₊ + (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ < (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) := by
    have h1 : ((⌈(0.01 : ℝ) * Real.logb (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y⌉₊ + (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ) < (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) := by
      push_cast
      have : ℓ * ν ≤ ν / 100 := by nlinarith
      linarith
    exact_mod_cast h1
  obtain ⟨hlB, hprevB, hBE, -, -⟩ := IntQ.block_deletion_prev_B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) ℓ hl1 hcB hBA
  have hu := claimPQ_block_deletion_uniform_ct (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) hb sp γ ℓ θ hθ hℓ (by linarith) hLX hYX
    hlB hBA hprevB hBE hp _ (τ - τ')
  refine hu.trans (add_le_add le_rfl ?_)
  have hKle : IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D ≤ Kmax := by
    have := IntQ.block_deletion_K_le (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) N ℓ D
    have h4 : 2 ^ N * ((IntQ.C2.endpts (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) ℓ).card ≤ 2 ^ Nmax * E0 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    omega
  have h2 : (2 : ℝ) ^ (IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D + 1) ≤ 2 ^ (Kmax + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (0 : ℝ) ≤ ((b : ℝ) ^ ν) ^ (-(θ / 4)) := by positivity
  calc (2 : ℝ) ^ (IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D + 1) * 14 * (((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).ν) ^ (-(θ / 4))
      ≤ 2 ^ (Kmax + 1) * 14 * ((b : ℝ) ^ ν) ^ (-(θ / 4)) := by
        apply mul_le_mul_of_nonneg_right _ h3
        linarith

/-- (PROVED) the bottom step: draws are the multiples of `V0 = b^{v0}` below `J`; their differences put
mass `≤ (9 + 34b) L^ρ / L` on each residue of `⌊L a_0 (t - t')/U⌋ mod L` (Erdős–Turán with the second
test of (9), `J/V0 ≫ Y^{7/16}`). -/
theorem claimPQ_block_deletion_step_bottom_ct (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ : ℝ) (D : ℕ) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ≤ 1 / 100) (hρ : 0 < ρ) (hY16 : (2 : ℝ) ^ 16 ≤ (ct.Y : ℝ)) (hl1 : 1 ≤ ct.lexp ℓ)
    (hBE : (IntQ.C2.B ct) ∈ (IntQ.C2.endpts ct) ℓ) (hp : claimPQ_block_deletion_T9 ct ℓ sp)
    (i : Fin (IntQ.block_deletion_K ct (N := N) ℓ D)) (p : (Fin N → Bool) × ℕ)
    (hcase : (IntQ.block_deletion_steps ct (N := N) ℓ D).get i = some p) (h0 : p.2 = (IntQ.C2.v0 ct) ℓ)
    (k : ZMod (ct.b ^ ct.lexp ℓ)) :
    ∑ a ∈ claimPQ_block_deletion_T ct sp ℓ ρ D i,
      ∑ a' ∈ claimPQ_block_deletion_T ct sp ℓ ρ D i,
        claimPQ_block_deletion_π ct sp ℓ ρ D i a *
          claimPQ_block_deletion_π ct sp ℓ ρ D i a' *
          (if (((⌊(ct.b : ℝ) ^ ct.lexp ℓ * ((claimPQ_block_deletion_a ct sp
              (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct))⌋ : ℤ) :
                ZMod (ct.b ^ ct.lexp ℓ)) = k) then 1 else 0)
      ≤ (9 + 34 * ct.b) * (ct.L ℓ : ℝ) ^ ρ / (ct.L ℓ : ℝ) := by
  have hb1 : (1 : ℝ) < ct.b := by exact_mod_cast (by omega : 1 < ct.b)
  have hY0 : (0 : ℝ) < ct.Y := lt_of_lt_of_le (by positivity) hY16
  have hY1 : (1 : ℝ) ≤ ct.Y := le_trans (by norm_num) hY16
  have hJ1 : 1 ≤ ct.J := by
    have : 1 ≤ ct.Y := by exact_mod_cast hY1
    exact Nat.sqrt_pos.2 (by omega)
  obtain ⟨V0, hV0⟩ : ∃ V0 : ℕ, V0 = ct.b ^ (IntQ.C2.v0 ct) ℓ := ⟨_, rfl⟩
  have hV01 : 1 ≤ V0 := by rw [hV0]; exact Nat.one_le_pow _ _ (by omega)
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = (ct.J - 1) / V0 + 1 := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := by rw [hS]; exact Nat.le_add_left 1 _
  -- the draw set
  have hfilt : (Finset.range ct.J).filter (fun τ => ct.b ^ (IntQ.C2.v0 ct) ℓ ∣ τ) =
      (Finset.range S).image (fun q => V0 * q) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hτ, q, rfl⟩
      refine ⟨q, ?_, by rw [hV0]⟩
      have : q ≤ (ct.J - 1) / V0 :=
        (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm, hV0]; omega)
      omega
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, by rw [hV0]; exact dvd_mul_right _ _⟩
      have : q ≤ (ct.J - 1) / V0 := by omega
      have h2 := (Nat.le_div_iff_mul_le (by omega)).1 this
      rw [mul_comm] at h2
      show V0 * q < ct.J
      omega
  have hTi : claimPQ_block_deletion_T ct sp ℓ ρ D i =
      (Finset.range S).image (fun q : ℕ => ((V0 * q : ℕ) : ℤ)) := by
    unfold claimPQ_block_deletion_T; rw [hcase]
    simp only [claimPQ_block_deletion_Tstep, if_pos h0]
    rw [hfilt, Finset.image_image]; rfl
  have hinjV : Function.Injective (fun q : ℕ => ((V0 * q : ℕ) : ℤ)) := by
    intro q q' h; simp only [Nat.cast_mul] at h
    have := mul_left_cancel₀ (show ((V0 : ℕ) : ℤ) ≠ 0 by exact_mod_cast (show V0 ≠ 0 by omega)) h
    exact_mod_cast this
  have hcardT : (claimPQ_block_deletion_T ct sp ℓ ρ D i).card = S := by
    rw [hTi, Finset.card_image_of_injective _ hinjV, Finset.card_range]
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (claimPQ_block_deletion_a ct sp (fun _ => false) : ℝ) /
      (ct.b : ℝ) ^ (IntQ.C2.B ct) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hL1 : 1 ≤ ct.L ℓ := Nat.one_le_pow _ _ (by omega)
  -- tests: the second test of (9)
  have htest : ∀ h : ℕ, 1 ≤ h → h ≤ ct.L ℓ ^ 100 → δ ≤ dist1 ((h : ℝ) * (β * V0)) := by
    intro h h1 h2
    have hLc : (1 : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast hL1)
    have h9 := hp (h : ℤ) 1 (by simp; omega) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2)
      (by norm_num) (by simpa using hLc) (IntQ.C2.B ct) hBE (fun _ => false)
    have := h9.2.1
    rw [Int.cast_natCast] at this
    have e : (h : ℝ) * (β * V0) = (h : ℝ) * (ct.b : ℝ) ^ (IntQ.C2.v0 ct) ℓ *
        ((claimPQ_block_deletion_a ct sp (fun _ => false) : ℤ) : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct) := by
      rw [hβ, hV0]; push_cast; ring
    rw [e, hδ]; exact this
  have hfree := claim_block_deletion_step_free (ct.b ^ ct.lexp ℓ) S (ct.L ℓ ^ 100) hL1 hS1 (β * V0) δ hδ0 htest k
  have hinj : Function.Injective (fun τ : ℕ => (τ : ℤ)) := Nat.cast_injective
  have hπ : ∀ q'' ∈ Finset.range S, claimPQ_block_deletion_π ct sp ℓ ρ D i ((V0 * q'' : ℕ) : ℤ)
      = (S : ℝ)⁻¹ := by
    intro q'' hq''
    unfold claimPQ_block_deletion_π
    rw [if_pos (by rw [hTi]; exact Finset.mem_image_of_mem _ hq''), hcardT]
  have hlhs : ∑ a ∈ claimPQ_block_deletion_T ct sp ℓ ρ D i,
      ∑ a' ∈ claimPQ_block_deletion_T ct sp ℓ ρ D i,
        claimPQ_block_deletion_π ct sp ℓ ρ D i a *
          claimPQ_block_deletion_π ct sp ℓ ρ D i a' *
          (if (((⌊(ct.b : ℝ) ^ ct.lexp ℓ * ((claimPQ_block_deletion_a ct sp
              (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct))⌋ : ℤ) :
                ZMod (ct.b ^ ct.lexp ℓ)) = k) then 1 else 0)
      = ∑ q ∈ Finset.range S, ∑ q' ∈ Finset.range S, (S : ℝ)⁻¹ * (S : ℝ)⁻¹ *
          (if (((⌊((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) * ((β * V0) * ((((q : ℕ) : ℤ) - ((q' : ℕ) : ℤ) : ℤ) : ℝ))⌋ : ℤ) :
            ZMod (ct.b ^ ct.lexp ℓ)) = k) then 1 else 0) := by
    rw [hTi]
    simp only [Finset.sum_image (fun a _ b _ h => hinjV h)]
    refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun q' hq' => ?_
    rw [hπ q hq, hπ q' hq']
    congr 4
    rw [hβ]; push_cast; ring
  have hrhs : ∑ a ∈ (Finset.range S).image (fun τ : ℕ => (τ : ℤ)), ∑ a' ∈ (Finset.range S).image (fun τ : ℕ => (τ : ℤ)),
          (((Finset.range S).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ *
            (((Finset.range S).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ *
            (if (((⌊((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) * ((β * V0) * ((a - a' : ℤ) : ℝ))⌋ : ℤ) : ZMod (ct.b ^ ct.lexp ℓ)) = k)
              then 1 else 0)
      = ∑ q ∈ Finset.range S, ∑ q' ∈ Finset.range S, (S : ℝ)⁻¹ * (S : ℝ)⁻¹ *
          (if (((⌊((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) * ((β * V0) * ((((q : ℕ) : ℤ) - ((q' : ℕ) : ℤ) : ℤ) : ℝ))⌋ : ℤ) :
            ZMod (ct.b ^ ct.lexp ℓ)) = k) then 1 else 0) := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    simp only [Finset.sum_image (fun a _ b _ h => hinj h)]
  rw [hlhs, ← hrhs]
  refine hfree.trans ?_
  -- asymptotics
  obtain ⟨Lr, hLrdef⟩ : ∃ Lr : ℝ, Lr = ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [show ((ct.L ℓ : ℕ) : ℝ) = ((ct.b ^ ct.lexp ℓ : ℕ) : ℝ) from rfl, ← hLrdef]
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLrdef]; exact_mod_cast hL1
  have hLr0 : (0 : ℝ) < Lr := by linarith
  have hlog : 0 ≤ Real.logb ct.b ct.Y := Real.logb_nonneg hb1 hY1
  have hLYl : Lr ≤ (ct.Y : ℝ) ^ ℓ := by
    rw [hLrdef]; unfold Ctx.lexp; push_cast
    rw [← Real.rpow_natCast]
    calc (ct.b : ℝ) ^ ((⌊ℓ * Real.logb (ct.b : ℝ) ct.Y⌋₊ : ℕ) : ℝ)
        ≤ (ct.b : ℝ) ^ (ℓ * Real.logb ct.b ct.Y) :=
          Real.rpow_le_rpow_of_exponent_le hb1.le (Nat.floor_le (by positivity))
      _ = (ct.Y : ℝ) ^ ℓ := by
          rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1.ne' hY0]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (ct.Y : ℝ) ^ (1 / 16 : ℝ) := ⟨_, rfl⟩
  have hr2 : 2 ≤ r := by
    have : (2 : ℝ) = ((2 : ℝ) ^ (16 : ℝ)) ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [this, hr]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hY16) (by norm_num)
  have hr0 : 0 < r := by linarith
  have hYr : (ct.Y : ℝ) = r ^ 16 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hδr : δ = (r ^ 4)⁻¹ := by
    rw [hδ, hYr, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    have e : ((16 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -((4 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_neg hr0.le, Real.rpow_natCast]
  have hJr : r ^ 8 / 2 ≤ (ct.J : ℝ) := by
    have hs : Real.sqrt (ct.Y : ℝ) = r ^ 8 := by
      rw [hYr, show r ^ 16 = (r ^ 8) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h1 : r ^ 8 < (ct.J : ℝ) + 1 := by
      have := Real.real_sqrt_lt_nat_sqrt_succ (a := ct.Y)
      rw [hs] at this
      exact_mod_cast this
    have : (2 : ℝ) ≤ r ^ 8 := le_trans hr2 (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  -- `V0 ≤ b r`
  have hV0r : (V0 : ℝ) ≤ ct.b * r := by
    obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈(0.01 : ℝ) * Real.logb ct.b ct.Y⌉₊ := ⟨_, rfl⟩
    have hcr : (c : ℝ) < 0.01 * Real.logb ct.b ct.Y + 1 := by rw [hc]; exact Nat.ceil_lt_add_one (by positivity)
    have hlr : (ct.lexp ℓ : ℝ) ≤ 0.01 * Real.logb ct.b ct.Y := by
      show ((⌊ℓ * Real.logb ct.b ct.Y⌋₊ : ℕ) : ℝ) ≤ 0.01 * Real.logb ct.b ct.Y
      exact (Nat.floor_le (by positivity)).trans (by nlinarith)
    have hres : ((((IntQ.C2.B ct) : ℤ) - c) % (ct.lexp ℓ : ℤ)).toNat < ct.lexp ℓ := by
      have h1 := Int.emod_lt_of_pos (((IntQ.C2.B ct) : ℤ) - c) (show (0 : ℤ) < ct.lexp ℓ by exact_mod_cast hl1)
      have h2 := Int.emod_nonneg (((IntQ.C2.B ct) : ℤ) - c) (show (ct.lexp ℓ : ℤ) ≠ 0 by exact_mod_cast (by omega))
      omega
    have hv0 : ((IntQ.C2.v0 ct) ℓ : ℝ) ≤ 0.02 * Real.logb ct.b ct.Y + 1 := by
      have : (IntQ.C2.v0 ct) ℓ = c + ((((IntQ.C2.B ct) : ℤ) - c) % (ct.lexp ℓ : ℤ)).toNat := by rw [hc]; rfl
      rw [this]; push_cast
      have : (((((IntQ.C2.B ct) : ℤ) - c) % (ct.lexp ℓ : ℤ)).toNat : ℝ) ≤ ct.lexp ℓ := by exact_mod_cast hres.le
      linarith
    have hY02 : (ct.Y : ℝ) ^ (0.02 : ℝ) ≤ r := by
      rw [hr]; exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    have hpow : (ct.b : ℝ) ^ (0.02 * Real.logb ct.b ct.Y + 1) = ct.b * (ct.Y : ℝ) ^ (0.02 : ℝ) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one,
        show (0.02 : ℝ) * Real.logb ct.b ct.Y = Real.logb ct.b ct.Y * 0.02 by ring,
        Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1.ne' hY0, mul_comm]
    calc (V0 : ℝ) = (ct.b : ℝ) ^ (((IntQ.C2.v0 ct) ℓ : ℕ) : ℝ) := by rw [hV0, Real.rpow_natCast]; push_cast; ring
      _ ≤ (ct.b : ℝ) ^ (0.02 * Real.logb ct.b ct.Y + 1) := Real.rpow_le_rpow_of_exponent_le hb1.le hv0
      _ = ct.b * (ct.Y : ℝ) ^ (0.02 : ℝ) := hpow
      _ ≤ ct.b * r := mul_le_mul_of_nonneg_left hY02 (by positivity)
  have hb0 : (0 : ℝ) < ct.b := by linarith
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS1
  have hSr : r ^ 7 / (2 * ct.b) ≤ (S : ℝ) := by
    have hSV : ct.J ≤ S * V0 := by
      have h1 := Nat.lt_div_mul_add (a := ct.J - 1) (show 0 < V0 by omega)
      rw [hS, Nat.add_mul, one_mul]; omega
    have hSVr : (ct.J : ℝ) ≤ S * V0 := by exact_mod_cast hSV
    have h2 : (S : ℝ) * V0 ≤ S * (ct.b * r) := mul_le_mul_of_nonneg_left hV0r hS0.le
    rw [div_le_iff₀ (by positivity)]
    have h3 : r ^ 7 * (2 * ct.b) / (2 * ct.b) = r ^ 7 := by field_simp
    have h4 : r ^ 8 / 2 ≤ S * (ct.b * r) := by linarith
    nlinarith
  have hlogH : 1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ) ≤ 17 * r := by
    rw [show ((ct.L ℓ ^ 100 : ℕ) : ℝ) = Lr ^ 100 by rw [hLrdef]; unfold Ctx.L; push_cast; ring,
      Real.log_pow]
    have h1 : Real.log Lr ≤ ℓ * Real.log ct.Y := by
      have := Real.log_le_log hLr0 hLYl
      rwa [Real.log_rpow hY0] at this
    have h2 : Real.log ct.Y ≤ 16 * r := by
      have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 16 by norm_num)
      rw [hr]; linarith [show (ct.Y : ℝ) ^ (1 / 16 : ℝ) / (1 / 16) = 16 * (ct.Y : ℝ) ^ (1 / 16 : ℝ) by ring]
    have h3 : 0 ≤ Real.log ct.Y := Real.log_nonneg hY1
    have h4 : ℓ * Real.log ct.Y ≤ (1 / 100) * Real.log ct.Y := mul_le_mul_of_nonneg_right hℓ h3
    push_cast
    linarith
  have hLr2 : Lr ≤ r ^ 2 := by
    calc Lr ≤ (ct.Y : ℝ) ^ ℓ := hLYl
      _ ≤ (ct.Y : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      _ = r ^ 2 := by rw [hYr, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
  have hlogpos : 0 ≤ Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have t2 : 8 / (((ct.L ℓ ^ 100 : ℕ) : ℝ) + 1) ≤ 8 / Lr := by
    apply div_le_div_of_nonneg_left (by norm_num) hLr0
    have : Lr ≤ Lr ^ 100 := le_self_pow₀ hLr1 (by norm_num)
    have e : (((ct.L ℓ ^ 100 : ℕ) : ℝ)) = Lr ^ 100 := by rw [hLrdef]; unfold Ctx.L; push_cast; ring
    rw [e]; linarith
  have t3 : (1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ)) / (S * δ) ≤ 34 * ct.b / Lr := by
    rw [hδr, div_le_div_iff₀ (by positivity) hLr0]
    have e : r ^ 3 / (2 * ct.b) ≤ (S : ℝ) * (r ^ 4)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have : r ^ 3 / (2 * ct.b) * r ^ 4 = r ^ 7 / (2 * ct.b) := by ring
      rw [this]; exact hSr
    have h1 : (1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ)) * Lr ≤ 17 * r * r ^ 2 :=
      mul_le_mul hlogH hLr2 hLr0.le (by positivity)
    have h2 : 34 * (ct.b : ℝ) * (r ^ 3 / (2 * ct.b)) = 17 * r * r ^ 2 := by field_simp; ring
    have h3 : 34 * (ct.b : ℝ) * (r ^ 3 / (2 * ct.b)) ≤ 34 * ct.b * ((S : ℝ) * (r ^ 4)⁻¹) :=
      mul_le_mul_of_nonneg_left e (by positivity)
    linarith
  have hρL : (1 : ℝ) ≤ Lr ^ ρ := Real.one_le_rpow hLr1 hρ.le
  calc 1 / Lr + 8 / (((ct.L ℓ ^ 100 : ℕ) : ℝ) + 1) + (1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ)) / (S * δ)
      ≤ 1 / Lr + 8 / Lr + 34 * ct.b / Lr := by linarith
    _ = (9 + 34 * ct.b) / Lr := by ring
    _ ≤ (9 + 34 * ct.b) * Lr ^ ρ / Lr := by
        apply div_le_div_of_nonneg_right _ hLr0.le
        exact le_mul_of_one_le_right (by positivity) hρL

open scoped Classical in
/-- (PROVED) the frequency tests of a restricted step `(ω, v)`, `v ≠ v0`, from the tests (9): every
frequency `(h₁, h₂) ≠ 0` of the Fejér box is a single or mixed test, except (same corner) the line
`h₁ b^B + h₂ b^v = 0`, which has `≤ 2H₁/L + 1` points when `v > B` and only `(0,0)` when `v < B`. -/
theorem claimPQ_block_deletion_restricted_tests_ct (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ : ℝ) (D : ℕ) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1 / 10) (hl1 : 1 ≤ ct.lexp ℓ) (hv0B : (IntQ.C2.v0 ct) ℓ ≤ (IntQ.C2.B ct))
    (hdvdB : ct.lexp ℓ ∣ (IntQ.C2.B ct) - (IntQ.C2.v0 ct) ℓ) (hBA : (IntQ.C2.B ct) + ct.lexp ℓ ≤ ct.A)
    (hp : claimPQ_block_deletion_T9 ct ℓ sp) (i : Fin (IntQ.block_deletion_K ct (N := N) ℓ D))
    (p : (Fin N → Bool) × ℕ) (hcase : (IntQ.block_deletion_steps ct (N := N) ℓ D).get i = some p)
    (hv0 : p.2 ≠ (IntQ.C2.v0 ct) ℓ) :
    ∃ Ex : Finset (ℤ × ℤ), (1 + Ex.card : ℝ) ≤ 7 * (ct.L ℓ : ℝ) ^ ρ ∧
      ∀ h₁ h₂ : ℤ, |h₁| ≤ (⌊1 / (6 * ((ct.L ℓ : ℝ) ^ (-1 - ρ) / 10))⌋₊ : ℤ) →
        |h₂| ≤ (⌊1 / (3 * (1 / (ct.L ℓ : ℝ)))⌋₊ : ℤ) → (h₁, h₂) ≠ (0, 0) → (h₁, h₂) ∉ Ex →
        (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          dist1 (h₁ * ((claimPQ_block_deletion_a ct sp p.1 : ℝ) / (ct.b : ℝ) ^ p.2)
            + h₂ * ((claimPQ_block_deletion_a ct sp (fun _ => false) : ℝ)
              / (ct.b : ℝ) ^ (IntQ.C2.B ct))) := by
  -- the block is deleted, so `v` is an endpoint and `(ω, v) ≠ (0, B)`
  have hmem : some p ∈ IntQ.block_deletion_steps ct (N := N) ℓ D := List.mem_iff_get.2 ⟨i, hcase⟩
  have hpdel : p ∈ IntQ.block_deletion_del ct (N := N) ℓ := by
    unfold IntQ.block_deletion_steps at hmem
    rcases List.mem_append.1 hmem with h | h
    · obtain ⟨q, hq, hqp⟩ := List.mem_map.1 h
      rw [Option.some_inj] at hqp; rw [← hqp]; exact Finset.mem_toList.1 hq
    · exact absurd (List.eq_of_mem_replicate h) (by simp)
  obtain ⟨hpE', hnot⟩ := Finset.mem_filter.1 hpdel
  have hvE : p.2 ∈ (IntQ.C2.endpts ct) ℓ := (Finset.mem_product.1 hpE').2
  have hBE : (IntQ.C2.B ct) ∈ (IntQ.C2.endpts ct) ℓ :=
    Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hv0B, hdvdB⟩)
  -- sizes of the box
  have hL2 : 2 ≤ ct.L ℓ := by
    unfold Ctx.L; calc 2 ≤ ct.b := hb
      _ = ct.b ^ 1 := (pow_one _).symm
      _ ≤ ct.b ^ ct.lexp ℓ := Nat.pow_le_pow_right (by omega) hl1
  set Lr : ℝ := (ct.L ℓ : ℝ) with hLr
  have hL2r : (2 : ℝ) ≤ Lr := by rw [hLr]; exact_mod_cast hL2
  have hL0 : (0 : ℝ) < Lr := by linarith
  have hLρ : (1 : ℝ) ≤ Lr ^ ρ := Real.one_le_rpow (by linarith) hρ0.le
  set H₁ : ℕ := ⌊1 / (6 * (Lr ^ (-1 - ρ) / 10))⌋₊ with hH₁
  set H₂ : ℕ := ⌊1 / (3 * (1 / Lr))⌋₊ with hH₂
  have hH₁r : (H₁ : ℝ) ≤ 5 / 3 * Lr ^ (1 + ρ) := by
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_)
    rw [show -1 - ρ = -(1 + ρ) by ring, Real.rpow_neg hL0.le]; field_simp; ring
  have hH₁L : (H₁ : ℝ) ≤ 5 / 3 * Lr ^ ρ * Lr := by
    rw [show Lr ^ (1 + ρ) = Lr ^ ρ * Lr by rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]] at hH₁r
    linarith
  have hH₂r : (H₂ : ℝ) ≤ Lr / 3 := by
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_); field_simp
  have hpow100 : ∀ z : ℝ, z ≤ 2 * Lr ^ 2 → z ≤ Lr ^ 100 := by
    intro z hz
    have h1 : 2 * Lr ^ 2 ≤ Lr ^ 100 := by
      have : (2 : ℝ) ≤ Lr ^ 98 := le_trans hL2r (le_self_pow₀ (by linarith) (by norm_num))
      calc 2 * Lr ^ 2 ≤ Lr ^ 98 * Lr ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = Lr ^ 100 := by ring
    linarith
  have hρL : Lr ^ ρ ≤ Lr := by
    calc Lr ^ ρ ≤ Lr ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = Lr := Real.rpow_one Lr
  have hH₁100 : (H₁ : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := by
    have : (H₁ : ℝ) ≤ Lr ^ 100 := hpow100 _ (by nlinarith)
    rw [hLr] at this; exact_mod_cast this
  have hH₂100 : (H₂ : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := by
    have : (H₂ : ℝ) ≤ Lr ^ 100 := hpow100 _ (by nlinarith)
    rw [hLr] at this; exact_mod_cast this
  have hLc1 : (1 : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ ct.L ℓ))
  -- the three kinds of tests
  have tsingle1 : ∀ h₁ : ℤ, h₁ ≠ 0 → |h₁| ≤ (H₁ : ℤ) → (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      dist1 (h₁ * ((claimPQ_block_deletion_a ct sp p.1 : ℝ) / (ct.b : ℝ) ^ p.2)) := by
    intro h₁ h0 hh
    have h9 := (hp 1 h₁ (by norm_num) (by simpa using hLc1) (Int.one_le_abs h0) (hh.trans hH₁100)
      p.2 hvE p.1).1
    rw [← mul_div_assoc]; exact h9
  have tsingle2 : ∀ h₂ : ℤ, h₂ ≠ 0 → |h₂| ≤ (H₂ : ℤ) → (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      dist1 (h₂ * ((claimPQ_block_deletion_a ct sp (fun _ => false) : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct))) := by
    intro h₂ h0 hh
    have h9 := (hp 1 h₂ (by norm_num) (by simpa using hLc1) (Int.one_le_abs h0) (hh.trans hH₂100)
      (IntQ.C2.B ct) hBE (fun _ => false)).1
    rw [← mul_div_assoc]; exact h9
  have tmixed : ∀ h₁ h₂ : ℤ, h₁ ≠ 0 → h₂ ≠ 0 → |h₁| ≤ (H₁ : ℤ) → |h₂| ≤ (H₂ : ℤ) →
      ¬ (p.1 = (fun _ => false) ∧ (h₂ : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct) + (h₁ : ℝ) / (ct.b : ℝ) ^ p.2 = 0) →
      (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        dist1 (h₁ * ((claimPQ_block_deletion_a ct sp p.1 : ℝ) / (ct.b : ℝ) ^ p.2)
          + h₂ * ((claimPQ_block_deletion_a ct sp (fun _ => false) : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct))) := by
    intro h₁ h₂ h01 h02 hh1 hh2 hex
    have h9 := (hp h₂ h₁ (Int.one_le_abs h02) (hh2.trans hH₂100) (Int.one_le_abs h01) (hh1.trans hH₁100)
      p.2 hvE p.1).2.2
    rcases h9 with h | h
    · exact absurd h hex
    · have e : (h₁ : ℝ) * ((claimPQ_block_deletion_a ct sp p.1 : ℝ) / (ct.b : ℝ) ^ p.2)
          + h₂ * ((claimPQ_block_deletion_a ct sp (fun _ => false) : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct))
          = h₂ * ((claimPQ_block_deletion_a ct sp (fun _ => false) : ℤ) : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct)
            + h₁ * ((claimPQ_block_deletion_a ct sp p.1 : ℤ) : ℝ) / (ct.b : ℝ) ^ p.2 := by ring
      rw [e]; exact h
  have hbB : (0 : ℝ) < (ct.b : ℝ) ^ (IntQ.C2.B ct) := by positivity
  have hbv : (0 : ℝ) < (ct.b : ℝ) ^ p.2 := by positivity
  by_cases hω : p.1 = (fun _ => false)
  · -- same corner: the exceptional line
    have hvB : p.2 ≠ (IntQ.C2.B ct) := fun h => hnot ⟨hω, h⟩
    refine ⟨((Finset.Icc (-(H₁ : ℤ)) H₁ ×ˢ Finset.Icc (-(H₂ : ℤ)) H₂).filter
      (fun h => h.1 * (ct.b : ℤ) ^ (IntQ.C2.B ct) + h.2 * (ct.b : ℤ) ^ p.2 = 0)), ?_, ?_⟩
    · -- spacing `|v - B| ≥ ℓ''`
      have hsp : (IntQ.C2.B ct) + ct.lexp ℓ ≤ p.2 ∨ p.2 + ct.lexp ℓ ≤ (IntQ.C2.B ct) := by
        unfold IntQ.C2.endpts at hvE
        rcases Finset.mem_insert.1 hvE with h | h
        · left; omega
        · obtain ⟨_, hvv, hdv⟩ := Finset.mem_filter.1 h
          rcases lt_or_gt_of_ne hvB with hlt | hgt
          · right
            have : ct.lexp ℓ ∣ ((IntQ.C2.B ct) - (IntQ.C2.v0 ct) ℓ) - (p.2 - (IntQ.C2.v0 ct) ℓ) := Nat.dvd_sub hdvdB hdv
            rw [show ((IntQ.C2.B ct) - (IntQ.C2.v0 ct) ℓ) - (p.2 - (IntQ.C2.v0 ct) ℓ) = (IntQ.C2.B ct) - p.2 by omega] at this
            have := Nat.le_of_dvd (by omega) this; omega
          · left
            have : ct.lexp ℓ ∣ (p.2 - (IntQ.C2.v0 ct) ℓ) - ((IntQ.C2.B ct) - (IntQ.C2.v0 ct) ℓ) := Nat.dvd_sub hdv hdvdB
            rw [show (p.2 - (IntQ.C2.v0 ct) ℓ) - ((IntQ.C2.B ct) - (IntQ.C2.v0 ct) ℓ) = p.2 - (IntQ.C2.B ct) by omega] at this
            have := Nat.le_of_dvd (by omega) this; omega
      have hbz : (2 : ℤ) ≤ (ct.b : ℤ) := by exact_mod_cast hb
      have hLz : ((ct.L ℓ : ℕ) : ℤ) = (ct.b : ℤ) ^ ct.lexp ℓ := by unfold Ctx.L; push_cast; ring
      rcases hsp with hgt | hlt
      · -- `v > B`: the line is parametrized by `h₂`
        set m := p.2 - (IntQ.C2.B ct) with hm
        have hpm : (ct.b : ℤ) ^ p.2 = (ct.b : ℤ) ^ (IntQ.C2.B ct) * (ct.b : ℤ) ^ m := by
          rw [← pow_add]; congr 1; omega
        have hbm : ((ct.L ℓ : ℕ) : ℤ) ≤ (ct.b : ℤ) ^ m := by
          rw [hLz]; exact pow_le_pow_right₀ (by omega) (by omega)
        set Kq : ℤ := (H₁ : ℤ) / (ct.L ℓ : ℤ) with hKq
        have hcard : ((Finset.Icc (-(H₁ : ℤ)) H₁ ×ˢ Finset.Icc (-(H₂ : ℤ)) H₂).filter
            (fun h => h.1 * (ct.b : ℤ) ^ (IntQ.C2.B ct) + h.2 * (ct.b : ℤ) ^ p.2 = 0)).card ≤
            (Finset.Icc (-Kq) Kq).card := by
          refine Finset.card_le_card_of_injOn (fun h => h.2) ?_ ?_
          · intro h hh
            obtain ⟨hbox, heq⟩ := Finset.mem_filter.1 hh
            obtain ⟨hb1, _⟩ := Finset.mem_product.1 hbox
            rw [Finset.mem_Icc] at hb1
            rw [hpm] at heq
            have hB0 : (ct.b : ℤ) ^ (IntQ.C2.B ct) ≠ 0 := by positivity
            have h1eq : h.1 = -(h.2 * (ct.b : ℤ) ^ m) := by
              have : (ct.b : ℤ) ^ (IntQ.C2.B ct) * (h.1 + h.2 * (ct.b : ℤ) ^ m) = 0 := by linarith
              rcases mul_eq_zero.1 this with h0 | h0
              · exact absurd h0 hB0
              · linarith
            have habs : |h.2| * (ct.L ℓ : ℤ) ≤ H₁ := by
              have : |h.1| ≤ H₁ := abs_le.2 ⟨hb1.1, hb1.2⟩
              rw [h1eq, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (ct.b : ℤ) ^ m)] at this
              exact le_trans (mul_le_mul_of_nonneg_left hbm (abs_nonneg _)) this
            have hLpos : (0 : ℤ) < (ct.L ℓ : ℤ) := by exact_mod_cast (by omega : 0 < ct.L ℓ)
            have : |h.2| ≤ Kq := (Int.le_ediv_iff_mul_le hLpos).2 habs
            show h.2 ∈ (Finset.Icc (-Kq) Kq : Set ℤ)
            rw [Finset.coe_Icc, Set.mem_Icc]; exact abs_le.1 this
          · intro h hh h' hh' heq2
            simp only at heq2
            obtain ⟨_, he⟩ := Finset.mem_filter.1 hh
            obtain ⟨_, he'⟩ := Finset.mem_filter.1 hh'
            rw [heq2] at he
            have hB0 : (ct.b : ℤ) ^ (IntQ.C2.B ct) ≠ 0 := by positivity
            have : h.1 = h'.1 := by
              have := he.trans he'.symm
              have h2 : (h.1 - h'.1) * (ct.b : ℤ) ^ (IntQ.C2.B ct) = 0 := by linarith
              rcases mul_eq_zero.1 h2 with h0 | h0
              · linarith
              · exact absurd h0 hB0
            exact Prod.ext this heq2
        have hKqr : (Kq : ℝ) ≤ 5 / 3 * Lr ^ ρ := by
          have hLpos : (0 : ℤ) < (ct.L ℓ : ℤ) := by exact_mod_cast (by omega : 0 < ct.L ℓ)
          have h1 : Kq * (ct.L ℓ : ℤ) ≤ H₁ := Int.ediv_mul_le _ hLpos.ne'
          have h2 : (Kq : ℝ) * Lr ≤ H₁ := by rw [hLr]; exact_mod_cast h1
          have h3 : (Kq : ℝ) * Lr ≤ 5 / 3 * Lr ^ ρ * Lr := h2.trans hH₁L
          exact le_of_mul_le_mul_right h3 hL0
        have hKq0 : 0 ≤ Kq := Int.ediv_nonneg (by positivity) (by positivity)
        have hIcc : ((Finset.Icc (-Kq) Kq).card : ℝ) = 2 * Kq + 1 := by
          rw [Int.card_Icc]
          have e : ((Kq + 1 - -Kq).toNat : ℤ) = 2 * Kq + 1 := by
            rw [Int.toNat_of_nonneg (by omega)]; ring
          have e' : (((Kq + 1 - -Kq).toNat : ℕ) : ℝ) = (((2 * Kq + 1 : ℤ)) : ℝ) := by
            exact_mod_cast e
          rw [e']; push_cast; ring
        have : ((((Finset.Icc (-(H₁ : ℤ)) H₁ ×ˢ Finset.Icc (-(H₂ : ℤ)) H₂).filter
            (fun h => h.1 * (ct.b : ℤ) ^ (IntQ.C2.B ct) + h.2 * (ct.b : ℤ) ^ p.2 = 0)).card : ℕ) : ℝ)
            ≤ 2 * Kq + 1 := by rw [← hIcc]; exact_mod_cast hcard
        linarith
      · -- `v < B`: only the origin
        set m := (IntQ.C2.B ct) - p.2 with hm
        have hpm : (ct.b : ℤ) ^ (IntQ.C2.B ct) = (ct.b : ℤ) ^ p.2 * (ct.b : ℤ) ^ m := by
          rw [← pow_add]; congr 1; omega
        have hbm : ((ct.L ℓ : ℕ) : ℤ) ≤ (ct.b : ℤ) ^ m := by
          rw [hLz]; exact pow_le_pow_right₀ (by omega) (by omega)
        have hsub : (Finset.Icc (-(H₁ : ℤ)) H₁ ×ˢ Finset.Icc (-(H₂ : ℤ)) H₂).filter
            (fun h => h.1 * (ct.b : ℤ) ^ (IntQ.C2.B ct) + h.2 * (ct.b : ℤ) ^ p.2 = 0) ⊆ {((0 : ℤ), (0 : ℤ))} := by
          intro h hh
          obtain ⟨hbox, heq⟩ := Finset.mem_filter.1 hh
          obtain ⟨_, hb2⟩ := Finset.mem_product.1 hbox
          rw [Finset.mem_Icc] at hb2
          rw [hpm] at heq
          have hv0' : (ct.b : ℤ) ^ p.2 ≠ 0 := by positivity
          have h2eq : h.2 = -(h.1 * (ct.b : ℤ) ^ m) := by
            have : (ct.b : ℤ) ^ p.2 * (h.2 + h.1 * (ct.b : ℤ) ^ m) = 0 := by linarith
            rcases mul_eq_zero.1 this with h0 | h0
            · exact absurd h0 hv0'
            · linarith
          have hH₂L : (H₂ : ℤ) < (ct.L ℓ : ℤ) := by
            have : (H₂ : ℝ) < Lr := by linarith
            rw [hLr] at this; exact_mod_cast this
          have h10 : h.1 = 0 := by
            by_contra h1ne
            have : |h.2| ≤ H₂ := abs_le.2 ⟨hb2.1, hb2.2⟩
            rw [h2eq, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (ct.b : ℤ) ^ m)] at this
            have h1 : 1 ≤ |h.1| := Int.one_le_abs h1ne
            have : (ct.b : ℤ) ^ m ≤ |h.1| * (ct.b : ℤ) ^ m :=
              le_mul_of_one_le_left (by positivity) h1
            omega
          rw [h10, zero_mul, neg_zero] at h2eq
          rw [Finset.mem_singleton]; exact Prod.ext h10 h2eq
        have := Finset.card_le_card hsub
        rw [Finset.card_singleton] at this
        have : ((((Finset.Icc (-(H₁ : ℤ)) H₁ ×ˢ Finset.Icc (-(H₂ : ℤ)) H₂).filter
            (fun h => h.1 * (ct.b : ℤ) ^ (IntQ.C2.B ct) + h.2 * (ct.b : ℤ) ^ p.2 = 0)).card : ℕ) : ℝ) ≤ 1 := by
          exact_mod_cast this
        linarith
    · intro h₁ h₂ hh1 hh2 hne hnot'
      by_cases h01 : h₁ = 0
      · have h02 : h₂ ≠ 0 := fun h => hne (by rw [h01, h])
        rw [h01]; simpa using tsingle2 h₂ h02 hh2
      by_cases h02 : h₂ = 0
      · rw [h02]; simpa using tsingle1 h₁ h01 hh1
      refine tmixed h₁ h₂ h01 h02 hh1 hh2 ?_
      rintro ⟨_, hz⟩
      apply hnot'
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 (abs_le.1 hh1),
        Finset.mem_Icc.2 (abs_le.1 hh2)⟩, ?_⟩
      have : ((h₁ * (ct.b : ℤ) ^ (IntQ.C2.B ct) + h₂ * (ct.b : ℤ) ^ p.2 : ℤ) : ℝ) = 0 := by
        push_cast
        have := congrArg (fun z => z * ((ct.b : ℝ) ^ (IntQ.C2.B ct) * (ct.b : ℝ) ^ p.2)) hz
        simp only [zero_mul] at this
        rw [← this]; field_simp; ring
      exact_mod_cast this
  · -- different corner: no exceptional frequencies
    refine ⟨∅, by simp; linarith, ?_⟩
    intro h₁ h₂ hh1 hh2 hne _
    by_cases h01 : h₁ = 0
    · have h02 : h₂ ≠ 0 := fun h => hne (by rw [h01, h])
      rw [h01]; simpa using tsingle2 h₂ h02 hh2
    by_cases h02 : h₂ = 0
    · rw [h02]; simpa using tsingle1 h₁ h01 hh1
    exact tmixed h₁ h₂ h01 h02 hh1 hh2 (fun h => hω h.1)

/-- (PROVED) endpoint structure for large `ν`: `ℓ'' ≥ 1`, `v0 ≤ B`, `ℓ'' ∣ B - v0`, `B + ℓ'' ≤ A`. -/
theorem claimPQ_block_deletion_restricted_struct (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 / 100 → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K → 1 ≤ (cts ν K).lexp ℓ ∧ (IntQ.C2.v0 (cts ν K)) ℓ ≤ (IntQ.C2.B (cts ν K)) ∧
        (cts ν K).lexp ℓ ∣ (IntQ.C2.B (cts ν K)) - (IntQ.C2.v0 (cts ν K)) ℓ ∧ (IntQ.C2.B (cts ν K)) + (cts ν K).lexp ℓ ≤ (cts ν K).A)) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_block_deletion_LY b hb P hd ue hue)
    (claimPQ_block_deletion_scales b hb P hd ue hue)) ?_
  rintro pr ⟨hLY, hSc⟩ ν1 bands hbands ℓ hℓ hℓs
  obtain ⟨θ, hθ, νL, HL⟩ := hLY ν1 bands hbands ℓ hℓ (by linarith)
  obtain ⟨νS, HS⟩ := hSc ν1 bands hbands ℓ hℓ
  refine ⟨max (max νL νS) 300, fun ν hν K hK => ?_⟩
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνS : νS ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hν200 : 300 ≤ ν := le_trans (le_max_right _ _) hν
  obtain ⟨-, -, -, hl1⟩ := HL ν hνL K hK
  obtain ⟨hc, hlν, hB5, hBA⟩ := HS ν hνS K hK
  have hνr : (300 : ℝ) ≤ ν := by exact_mod_cast hν200
  have hcB : ⌈(0.01 : ℝ) * Real.logb (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y⌉₊ + (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ < (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) := by
    have h1 : ((⌈(0.01 : ℝ) * Real.logb (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y⌉₊ + (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ) < (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) := by
      push_cast
      have : ℓ * ν ≤ ν / 100 := by nlinarith
      linarith
    exact_mod_cast h1
  obtain ⟨-, -, -, hv0B, hdvd⟩ := IntQ.block_deletion_prev_B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) ℓ hl1 hcB hBA
  refine ⟨hl1, hv0B, hdvd, ?_⟩
  -- `B ≤ ν/2`, `A > .9ν - 1`
  have hBh : ((IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) : ℝ) ≤ 0.5 * ν := by
    show ((IntQ.BexQ ν : ℕ) : ℝ) ≤ 0.5 * ν
    unfold IntQ.BexQ
    exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  have hAl : 0.9 * (ν : ℝ) - 1 < (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).A := by
    show 0.9 * (ν : ℝ) - 1 < ((Aex ν : ℕ) : ℝ)
    unfold Aex; exact Nat.sub_one_lt_floor _
  have : (((IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) + (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ) ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).A := by
    push_cast
    have : ℓ * ν ≤ ν / 100 := by nlinarith
    linarith
  exact_mod_cast this

/-- (PROVED) `L ≥ 3` and `Y ≥ 1` for large `ν` (`L, Y ≥ X^θ`). -/
theorem claimPQ_block_deletion_restricted_basic (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K → 3 ≤ (cts ν K).L ℓ ∧ 1 ≤ (cts ν K).Y)) := by
  refine pregimeQ_mono (claimPQ_block_deletion_LY b hb P hd ue hue) ?_
  rintro pr hLY ν1 bands hbands ℓ hℓ hℓ1
  obtain ⟨θ, hθ, νL, HL⟩ := hLY ν1 bands hbands ℓ hℓ hℓ1
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop 3)
  refine ⟨max νL ν4, fun ν hν K hK => ?_⟩
  obtain ⟨hLX, hYX, -, -⟩ := HL ν (le_trans (le_max_left _ _) hν) K hK
  have h3 := H4 ν (le_trans (le_max_right _ _) hν)
  have hL : (3 : ℝ) ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) := le_trans h3 hLX
  have hY : (1 : ℝ) ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) := by linarith [le_trans h3 hYX]
  exact ⟨by exact_mod_cast hL, by exact_mod_cast hY⟩

/-- (PROVED) the error inequality for large `ν` and `ℓ ≤ 1/100`. -/
theorem claimPQ_block_deletion_restricted_err (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 / 100 → ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K → ∀ ρ : ℝ, 8 / ((cts ν K).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν K).L ℓ : ℝ) ^ ρ * (((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J) / ((cts ν K).L ℓ : ℝ))) := by
  refine pregimeQ_mono (claimPQ_block_deletion_LY b hb P hd ue hue) ?_
  rintro pr hLY ν1 bands hbands ℓ hℓ hℓs
  obtain ⟨θ, hθ, νL, HL⟩ := hLY ν1 bands hbands ℓ hℓ (by linarith)
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop ((2 : ℝ) ^ 64))
  refine ⟨max νL ν4, fun ν hν K hK ρ => ?_⟩
  obtain ⟨hLX, hYX, -, -⟩ := HL ν (le_trans (le_max_left _ _) hν) K hK
  have hY : (2 : ℝ) ^ 64 ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) := le_trans (H4 ν (le_trans (le_max_right _ _) hν)) hYX
  have hY1 : (1 : ℝ) ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := le_trans (by norm_num) hY
  have hY0 : (0 : ℝ) < (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := by linarith
  have hL1 : (1 : ℝ) ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega)
  have hb1' : (1 : ℝ) < ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) := hb1
  have hLYl : ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ (1 / 100 : ℝ) := by
    have hlog : 0 ≤ Real.logb (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := Real.logb_nonneg hb1' hY1
    have h1 : ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ ℓ := by
      unfold Ctx.L Ctx.lexp; push_cast
      rw [← Real.rpow_natCast]
      calc ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ ((⌊ℓ * Real.logb ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y⌋₊ : ℕ) : ℝ)
          ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (ℓ * Real.logb (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y) :=
            Real.rpow_le_rpow_of_exponent_le hb1'.le (Nat.floor_le (by positivity))
        _ = ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ ℓ := by
            rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hY1 hℓs)
  exact claim_block_deletion_err_ct (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) ρ ℓ hY hL1 hLYl

/-- (PROVED) the restricted draw set at one scale has `≥ εJ` elements. -/
theorem claimPQ_block_deletion_card_ct (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ : ℝ) (D : ℕ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 10)
    (hY : (2 : ℝ) ^ 160 ≤ (ct.Y : ℝ)) (hL3 : (3 : ℝ) ≤ (ct.L ℓ : ℝ))
    (hLY : (ct.L ℓ : ℝ) ≤ (ct.Y : ℝ) ^ (1 / 100 : ℝ))
    (i : Fin (IntQ.block_deletion_K ct (N := N) ℓ D)) (p : (Fin N → Bool) × ℕ)
    (hcase : (IntQ.block_deletion_steps ct (N := N) ℓ D).get i = some p) (hv0 : p.2 ≠ (IntQ.C2.v0 ct) ℓ)
    (htest : ∀ h : ℕ, 1 ≤ h → h ≤ ct.L ℓ ^ 100 → (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      dist1 ((h : ℝ) * ((claimPQ_block_deletion_a ct sp p.1 : ℝ) / (ct.b : ℝ) ^ p.2))) :
    (ct.L ℓ : ℝ) ^ (-1 - ρ) / 10 * ct.J ≤ (claimPQ_block_deletion_T ct sp ℓ ρ D i).card := by
  set ξ : ℝ := (claimPQ_block_deletion_a ct sp p.1 : ℝ) / (ct.b : ℝ) ^ p.2 with hξ
  set Lr : ℝ := (ct.L ℓ : ℝ) with hLr
  have hL0 : (0 : ℝ) < Lr := by linarith
  set ε : ℝ := Lr ^ (-1 - ρ) / 10 with hε
  have hε0 : 0 < ε := by positivity
  have hεlow : 1 / (10 * Lr ^ 2) ≤ ε := by
    have : Lr ^ (-2 : ℝ) ≤ Lr ^ (-1 - ρ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg hL0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    rw [hε, one_div, mul_inv, mul_comm]; push_cast at this ⊢; linarith
  have hεle : ε ≤ 1 / 30 := by
    have : Lr ^ (-1 - ρ) ≤ Lr ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at this
    have : Lr⁻¹ ≤ 1 / 3 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hL3
    rw [hε]; linarith
  -- the draw set contains the progression points in an arc
  have hTi : claimPQ_block_deletion_T ct sp ℓ ρ D i =
      ((Finset.range ct.J).filter (fun τ : ℕ =>
        dist1 ((claimPQ_block_deletion_a ct sp p.1 : ℝ) * τ / (ct.b : ℝ) ^ p.2)
          ≤ (ct.L ℓ : ℝ) ^ (-1 - ρ) / 10)).image (fun τ : ℕ => (τ : ℤ)) := by
    unfold claimPQ_block_deletion_T; rw [hcase]
    simp only [claimPQ_block_deletion_Tstep, if_neg hv0]
  have hinj : Function.Injective (fun τ : ℕ => (τ : ℤ)) := Nat.cast_injective
  have hδ0 : (0 : ℝ) < (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have : (0 : ℝ) < ct.Y := lt_of_lt_of_le (by positivity) hY
    positivity
  have hlow := claim_block_deletion_ET_lower ct.J ξ 0 (-ε) (2 * ε) (by positivity) (by linarith)
    (ct.L ℓ ^ 100) _ hδ0 htest
  have hrc : (DigitSums.ErdosTuran.rcount (fun t : Fin ct.J => (t : ℝ) * ξ + 0) (-ε) (2 * ε) : ℝ) ≤
      (claimPQ_block_deletion_T ct sp ℓ ρ D i).card := by
    rw [hTi, Finset.card_image_of_injective _ hinj]
    unfold DigitSums.ErdosTuran.rcount
    have : (Finset.univ.filter fun n : Fin ct.J => Int.fract ((n : ℝ) * ξ + 0 - -ε) < 2 * ε).card ≤
        ((Finset.range ct.J).filter (fun τ : ℕ =>
          dist1 ((claimPQ_block_deletion_a ct sp p.1 : ℝ) * τ / (ct.b : ℝ) ^ p.2)
            ≤ (ct.L ℓ : ℝ) ^ (-1 - ρ) / 10)).card := by
      refine Finset.card_le_card_of_injOn (fun n => (n : ℕ)) ?_ (fun a _ b _ h => Fin.ext h)
      intro n hn
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hn
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      refine ⟨n.2, ?_⟩
      set z : ℝ := (n : ℝ) * ξ
      have hz : (claimPQ_block_deletion_a ct sp p.1 : ℝ) * ((n : ℕ) : ℝ) / (ct.b : ℝ) ^ p.2 = z := by
        simp only [z, hξ]; ring
      rw [hz]
      have hf := Int.fract_nonneg (z + 0 - -ε)
      have e : z = (Int.fract (z + 0 - -ε) - ε) + (⌊z + 0 - -ε⌋ : ℝ) := by
        rw [Int.fract]; ring
      unfold dist1
      calc |z - round z| ≤ |z - (⌊z + 0 - -ε⌋ : ℤ)| := round_le _ _
        _ ≤ ε := by
            rw [abs_le]; constructor <;> linarith
    exact_mod_cast this
  -- error terms
  have hY0 : (0 : ℝ) < ct.Y := lt_of_lt_of_le (by positivity) hY
  have hY1 : (1 : ℝ) ≤ ct.Y := le_trans (by norm_num) hY
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (ct.Y : ℝ) ^ (1 / 16 : ℝ) := ⟨_, rfl⟩
  have hr1024 : (1024 : ℝ) ≤ r := by
    have : (1024 : ℝ) = ((2 : ℝ) ^ (160 : ℝ)) ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    rw [this, hr]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hY) (by norm_num)
  have hr0 : 0 < r := by linarith
  have hYr : (ct.Y : ℝ) = r ^ 16 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hδ : (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) = (r ^ 4)⁻¹ := by
    rw [hYr, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    have e : ((16 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -((4 : ℕ) : ℝ) := by norm_num
    rw [e, Real.rpow_neg hr0.le, Real.rpow_natCast]
  have hJ : r ^ 8 / 2 ≤ (ct.J : ℝ) := by
    have hs : Real.sqrt (ct.Y : ℝ) = r ^ 8 := by
      rw [hYr, show r ^ 16 = (r ^ 8) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h1 : r ^ 8 < (ct.J : ℝ) + 1 := by
      have := Real.real_sqrt_lt_nat_sqrt_succ (a := ct.Y)
      rw [hs] at this
      exact_mod_cast this
    have : (2 : ℝ) ≤ r ^ 8 := le_trans (by norm_num) (le_trans hr1024 (le_self_pow₀ (by linarith) (by norm_num)))
    linarith
  have hLrr : Lr ≤ r := hLY.trans (by rw [hr]; exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
  have hlogH : 1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ) ≤ 17 * r := by
    rw [show ((ct.L ℓ ^ 100 : ℕ) : ℝ) = Lr ^ 100 by rw [hLr]; push_cast; ring, Real.log_pow]
    have h1 : Real.log Lr ≤ (1 / 100) * Real.log ct.Y := by
      have := Real.log_le_log hL0 hLY
      rwa [Real.log_rpow hY0] at this
    have h2 : Real.log ct.Y ≤ 16 * r := by
      have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 16 by norm_num)
      rw [hr]; linarith [show (ct.Y : ℝ) ^ (1 / 16 : ℝ) / (1 / 16) = 16 * (ct.Y : ℝ) ^ (1 / 16 : ℝ) by ring]
    push_cast; linarith
  have hJ0 : (0 : ℝ) ≤ ct.J := by positivity
  have t1 : (1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ)) / (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ε * ct.J / 2 := by
    rw [hδ, div_inv_eq_mul]
    have hr2 : Lr ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hL0.le hLrr 2
    have hεr : 1 / (10 * r ^ 2) ≤ ε :=
      le_trans (one_div_le_one_div_of_le (by positivity) (by nlinarith)) hεlow
    have h1 : (1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ)) * r ^ 4 ≤ 17 * r ^ 5 := by
      have := mul_le_mul_of_nonneg_right hlogH (by positivity : (0 : ℝ) ≤ r ^ 4)
      calc _ ≤ 17 * r * r ^ 4 := this
        _ = 17 * r ^ 5 := by ring
    have h2 : 17 * r ^ 5 ≤ 1 / (10 * r ^ 2) * (r ^ 8 / 2) / 2 := by
      rw [show 1 / (10 * r ^ 2) * (r ^ 8 / 2) / 2 = r ^ 6 / 40 by field_simp; ring]
      have : 17 * r ^ 5 * 40 ≤ r ^ 6 := by nlinarith [pow_pos hr0 5]
      linarith
    have h3 : 1 / (10 * r ^ 2) * (r ^ 8 / 2) / 2 ≤ ε * ct.J / 2 := by
      have := mul_le_mul hεr hJ (by positivity) hε0.le
      linarith
    linarith
  have t2 : 8 * (ct.J : ℝ) / (((ct.L ℓ ^ 100 : ℕ) : ℝ) + 1) ≤ ε * ct.J / 2 := by
    have hH : ((ct.L ℓ ^ 100 : ℕ) : ℝ) = Lr ^ 100 := by rw [hLr]; push_cast; ring
    rw [hH]
    have h98 : (160 : ℝ) * Lr ^ 2 ≤ Lr ^ 100 + 1 := by
      have a1 : (3 : ℝ) ^ 5 ≤ Lr ^ 5 := pow_le_pow_left₀ (by norm_num) hL3 5
      have a2 : Lr ^ 5 ≤ Lr ^ 98 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have a3 : Lr ^ 100 = Lr ^ 98 * Lr ^ 2 := by rw [← pow_add]
      have a4 : (160 : ℝ) ≤ Lr ^ 98 := by norm_num at a1; linarith
      rw [a3]
      have := mul_le_mul_of_nonneg_right a4 (by positivity : (0 : ℝ) ≤ Lr ^ 2)
      linarith
    calc 8 * (ct.J : ℝ) / (Lr ^ 100 + 1) ≤ 8 * ct.J / (160 * Lr ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h98
      _ = 1 / (10 * Lr ^ 2) * ct.J / 2 := by field_simp; ring
      _ ≤ ε * ct.J / 2 := by
          have := mul_le_mul_of_nonneg_right hεlow hJ0
          linarith
  have : (ct.J : ℝ) * (2 * ε) - 8 * ct.J / (((ct.L ℓ ^ 100 : ℕ) : ℝ) + 1)
      - (1 + Real.log ((ct.L ℓ ^ 100 : ℕ) : ℝ)) / (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≥ ε * ct.J := by
    linarith
  have := hlow.trans hrc
  rw [hε] at *
  linarith

/-- (d2-card) PROVED (via `claimPQ_block_deletion_card_ct`): for a restricted step the draw set has `≥ εJ` elements (`ε = L^{-1-ρ}/10`;
lower half of `erdos_turan_AP` for `a_ω τ/b^v`, `τ < J`, with the first test of (9) at `v`; errors
absorbed by `J ≥ √Y/2`, `L ≤ Y^ℓ`). -/
theorem claimPQ_block_deletion_restricted_card (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ i : Fin (IntQ.block_deletion_K (cts ν K) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (IntQ.block_deletion_steps (cts ν K) (N := N) ℓ D).get i = some p → p.2 ≠ (IntQ.C2.v0 (cts ν K)) ℓ →
      ((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J ≤ (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D i).card)) := by
  refine pregimeQ_mono (claimPQ_block_deletion_LY b hb P hd ue hue) ?_
  rintro pr hLY ν1 bands hbands
  refine ⟨1 / 100, by norm_num, fun ℓ hℓ hℓs Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨θ, hθ, νL, HL⟩ := hLY ν1 bands hbands ℓ hℓ (by linarith)
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop ((2 : ℝ) ^ 160))
  refine ⟨max νL ν4, fun ν hν K hK N hN sp hp i p hcase hv0 => ?_⟩
  obtain ⟨hLX, hYX, -, -⟩ := HL ν (le_trans (le_max_left _ _) hν) K hK
  have h4 := H4 ν (le_trans (le_max_right _ _) hν)
  have hY : (2 : ℝ) ^ 160 ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) := le_trans h4 hYX
  have hL3 : (3 : ℝ) ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) := le_trans (le_trans (by norm_num) h4) hLX
  have hY1 : (1 : ℝ) ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := le_trans (by norm_num) hY
  have hY0 : (0 : ℝ) < (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := by linarith
  have hb1' : (1 : ℝ) < ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) := hb1
  have hLYl : ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ (1 / 100 : ℝ) := by
    have hlog : 0 ≤ Real.logb (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := Real.logb_nonneg hb1' hY1
    have h1 : ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ ℓ := by
      unfold Ctx.L Ctx.lexp; push_cast
      rw [← Real.rpow_natCast]
      calc ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ ((⌊ℓ * Real.logb ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y⌋₊ : ℕ) : ℝ)
          ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (ℓ * Real.logb (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y) :=
            Real.rpow_le_rpow_of_exponent_le hb1'.le (Nat.floor_le (by positivity))
        _ = ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ ℓ := by
            rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hY1 hℓs.le)
  -- `v` is an endpoint
  have hmem : some p ∈ IntQ.block_deletion_steps (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D := List.mem_iff_get.2 ⟨i, hcase⟩
  have hpdel : p ∈ IntQ.block_deletion_del (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ := by
    unfold IntQ.block_deletion_steps at hmem
    rcases List.mem_append.1 hmem with h | h
    · obtain ⟨q, hq, hqp⟩ := List.mem_map.1 h
      rw [Option.some_inj] at hqp; rw [← hqp]; exact Finset.mem_toList.1 hq
    · exact absurd (List.eq_of_mem_replicate h) (by simp)
  have hvE : p.2 ∈ (IntQ.C2.endpts (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) ℓ := (Finset.mem_product.1 (Finset.mem_filter.1 hpdel).1).2
  have hLc1 : (1 : ℤ) ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℤ) ^ 100 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega))
  refine claimPQ_block_deletion_card_ct (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D hρ hρ' hY hL3 hLYl i p hcase hv0 ?_
  intro h h1 h2
  have h9 := (hp 1 (h : ℤ) (by norm_num) (by simpa using hLc1) (by simp; omega)
    (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) p.2 hvE p.1).1
  rw [Int.cast_natCast] at h9
  rw [← mul_div_assoc]; exact h9

/-- (d2-lower) PROVED from `claimPQ_block_deletion_restricted_card` and
`claimPQ_block_deletion_restricted_err`. -/
theorem claimPQ_block_deletion_restricted_lower (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ i : Fin (IntQ.block_deletion_K (cts ν K) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (IntQ.block_deletion_steps (cts ν K) (N := N) ℓ D).get i = some p → p.2 ≠ (IntQ.C2.v0 (cts ν K)) ℓ →
      ((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J ≤ (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D i).card ∧
      8 / ((cts ν K).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν K).L ℓ : ℝ) ^ ρ * (((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J) / ((cts ν K).L ℓ : ℝ))) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_block_deletion_restricted_card b hb P hd hlead γ hγ D ue hue)
    (claimPQ_block_deletion_restricted_err b hb P hd ue hue)) ?_
  rintro pr ⟨hS, hE⟩ ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HS⟩ := hS ν1 bands hbands
  refine ⟨min ℓ0 (1 / 100), lt_min hℓ0 (by norm_num), fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨ν0, HS'⟩ := HS ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax ρ hρ hρ'
  obtain ⟨ν2, HE⟩ := hE ν1 bands hbands ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  refine ⟨max ν0 ν2, fun ν hν K hK N hN sp hp i p hcase hv0 => ?_⟩
  exact ⟨HS' ν (le_trans (le_max_left _ _) hν) K hK N hN sp hp i p hcase hv0,
    HE ν (le_trans (le_max_right _ _) hν) K hK ρ⟩

/-- (d2-sizes) PROVED from `claimPQ_block_deletion_restricted_lower` and
`claimPQ_block_deletion_restricted_basic`. -/
theorem claimPQ_block_deletion_restricted_sizes (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ i : Fin (IntQ.block_deletion_K (cts ν K) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (IntQ.block_deletion_steps (cts ν K) (N := N) ℓ D).get i = some p → p.2 ≠ (IntQ.C2.v0 (cts ν K)) ℓ →
      3 ≤ (cts ν K).L ℓ ∧ 1 ≤ (cts ν K).Y ∧
      ((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J ≤ (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D i).card ∧
      8 / ((cts ν K).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν K).L ℓ : ℝ) ^ ρ * (((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J) / ((cts ν K).L ℓ : ℝ))) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_block_deletion_restricted_lower b hb P hd hlead γ hγ D ue hue)
    (claimPQ_block_deletion_restricted_basic b hb P hd ue hue)) ?_
  rintro pr ⟨hS, hB⟩ ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HS⟩ := hS ν1 bands hbands
  refine ⟨min ℓ0 1, lt_min hℓ0 one_pos, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨ν0, HS'⟩ := HS ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax ρ hρ hρ'
  obtain ⟨ν2, HB⟩ := hB ν1 bands hbands ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  refine ⟨max ν0 ν2, fun ν hν K hK N hN sp hp i p hcase hv0 => ?_⟩
  obtain ⟨h1, h2⟩ := HS' ν (le_trans (le_max_left _ _) hν) K hK N hN sp hp i p hcase hv0
  obtain ⟨h3, h4⟩ := HB ν (le_trans (le_max_right _ _) hν) K hK
  exact ⟨h3, h4, h1, h2⟩

/-- (d2-inputs) PROVED from `claimPQ_block_deletion_restricted_sizes`,
`claimPQ_block_deletion_restricted_struct` and `claimPQ_block_deletion_restricted_tests_ct`. -/
theorem claimPQ_block_deletion_restricted_inputs (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ i : Fin (IntQ.block_deletion_K (cts ν K) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (IntQ.block_deletion_steps (cts ν K) (N := N) ℓ D).get i = some p → p.2 ≠ (IntQ.C2.v0 (cts ν K)) ℓ →
      3 ≤ (cts ν K).L ℓ ∧ 1 ≤ (cts ν K).Y ∧
      ((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J ≤ (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D i).card ∧
      8 / ((cts ν K).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν K).L ℓ : ℝ) ^ ρ * (((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J) / ((cts ν K).L ℓ : ℝ) ∧
      ∃ Ex : Finset (ℤ × ℤ), (1 + Ex.card : ℝ) ≤ 7 * ((cts ν K).L ℓ : ℝ) ^ ρ ∧
        ∀ h₁ h₂ : ℤ, |h₁| ≤ (⌊1 / (6 * (((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10))⌋₊ : ℤ) →
          |h₂| ≤ (⌊1 / (3 * (1 / ((cts ν K).L ℓ : ℝ)))⌋₊ : ℤ) → (h₁, h₂) ≠ (0, 0) → (h₁, h₂) ∉ Ex →
          ((cts ν K).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
            dist1 (h₁ * ((claimPQ_block_deletion_a (cts ν K) sp p.1 : ℝ) / ((cts ν K).b : ℝ) ^ p.2)
              + h₂ * ((claimPQ_block_deletion_a (cts ν K) sp (fun _ => false) : ℝ)
                / ((cts ν K).b : ℝ) ^ (IntQ.C2.B (cts ν K)))))) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_block_deletion_restricted_sizes b hb P hd hlead γ hγ D ue hue)
    (claimPQ_block_deletion_restricted_struct b hb P hd ue hue)) ?_
  rintro pr ⟨hS, hT⟩ ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HS⟩ := hS ν1 bands hbands
  refine ⟨min ℓ0 (1 / 100), lt_min hℓ0 (by norm_num), fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨ν0, HS'⟩ := HS ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax ρ hρ hρ'
  obtain ⟨ν2, HT⟩ := hT ν1 bands hbands ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  refine ⟨max ν0 ν2, fun ν hν K hK N hN sp hp i p hcase hv0 => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := HS' ν (le_trans (le_max_left _ _) hν) K hK N hN sp hp i p hcase hv0
  obtain ⟨h5, h6, h7, h8⟩ := HT ν (le_trans (le_max_right _ _) hν) K hK
  exact ⟨h1, h2, h3, h4, claimPQ_block_deletion_restricted_tests_ct _ hb sp ℓ ρ D hρ hρ' h5 h6 h7 h8
    hp i p hcase hv0⟩

open scoped Classical in
/-- (d2-restricted count) PROVED from `claim_block_deletion_fejer2` and
`claimPQ_block_deletion_restricted_inputs`: for a restricted step of block `(ω, v)`, `v ≠ v0`, and every
shift `c`, at most a fraction `2017 L^ρ / L` of the restricted draws `a` have `a_0 a / U mod 1` in the
arc `[c, c + 1/L)`. -/
theorem claimPQ_block_deletion_restricted_count (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ i : Fin (IntQ.block_deletion_K (cts ν K) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (IntQ.block_deletion_steps (cts ν K) (N := N) ℓ D).get i = some p → p.2 ≠ (IntQ.C2.v0 (cts ν K)) ℓ →
      ∀ c : ℝ,
      ((((claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D i).filter (fun a : ℤ =>
          Int.fract ((claimPQ_block_deletion_a (cts ν K) sp (fun _ => false) : ℝ) * (a : ℝ)
            / ((cts ν K).b : ℝ) ^ (IntQ.C2.B (cts ν K)) - c) < 1 / ((b ^ (cts ν K).lexp ℓ : ℕ) : ℝ))).card : ℕ) : ℝ)
        ≤ C * ((cts ν K).L ℓ : ℝ) ^ ρ / ((cts ν K).L ℓ : ℝ) *
            (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D i).card)) := by
  refine pregimeQ_mono (claimPQ_block_deletion_restricted_inputs b hb P hd hlead γ hγ D ue hue) ?_
  rintro pr hI ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HI⟩ := hI ν1 bands hbands
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨ν0, HI'⟩ := HI ℓ hℓ hℓ' Nmax ρ hρ hρ'
  refine ⟨2017, by norm_num, ν0, fun ν hν K hK N hN sp hp i p hcase hv0 c => ?_⟩
  obtain ⟨hL3, hY1, hTlow, hasy, Ex, hEx, htest⟩ := HI' ν hν K hK N hN sp hp i p hcase hv0
  set Lr : ℝ := ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) with hLr
  have hL3r : (3 : ℝ) ≤ Lr := by rw [hLr]; exact_mod_cast hL3
  have hL0 : (0 : ℝ) < Lr := by linarith
  set ε : ℝ := Lr ^ (-1 - ρ) / 10 with hε
  have hε0 : 0 < ε := by positivity
  have hLm : Lr ^ (-1 - ρ) ≤ 1 / 3 := by
    have h1 : Lr ^ (-1 - ρ) ≤ Lr ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at h1
    have : Lr⁻¹ ≤ 1 / 3 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hL3r
    linarith
  have hε6 : ε ≤ 1 / 6 := by rw [hε]; linarith
  have hw0 : 0 < 1 / Lr := by positivity
  have hw3 : 1 / Lr ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hL3r
  have hδ : (0 : ℝ) < ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have : (0 : ℝ) < ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) := by exact_mod_cast hY1
    positivity
  have hf := claim_block_deletion_fejer2 (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J
    ((claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp p.1 : ℝ) / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ p.2)
    ((claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ) / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)))
    c ε (1 / Lr) _ hε0 hε6 hw0 hw3 hδ Ex htest
  -- the draw set
  have hTi : claimPQ_block_deletion_T (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i =
      ((Finset.range (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J).filter (fun τ : ℕ =>
        dist1 ((claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp p.1 : ℝ) * τ / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ p.2)
          ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) ^ (-1 - ρ) / 10)).image (fun τ : ℕ => (τ : ℤ)) := by
    unfold claimPQ_block_deletion_T; rw [hcase]
    simp only [claimPQ_block_deletion_Tstep, if_neg hv0]
  have hinj : Function.Injective (fun τ : ℕ => (τ : ℤ)) := Nat.cast_injective
  have hcount : (((claimPQ_block_deletion_T (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i).filter (fun a : ℤ =>
        Int.fract ((claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ) * (a : ℝ)
          / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) - c) < 1 / ((b ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ))).card : ℝ)
      ≤ (((Finset.range (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J).filter (fun a : ℕ =>
        dist1 ((a : ℝ) * ((claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp p.1 : ℝ) / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ p.2)) ≤ ε ∧
        Int.fract ((a : ℝ) * ((claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ)
          / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx))) - c) < 1 / Lr)).card : ℝ) := by
    rw [hTi, Finset.filter_image, Finset.card_image_of_injective _ hinj]
    have : ∀ a ∈ Finset.range (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J, True := fun _ _ => trivial
    exact_mod_cast Finset.card_le_card (fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := ha
      refine ⟨h1, (le_of_eq (by congr 1; push_cast; ring)).trans h2,
        lt_of_eq_of_lt (by congr 1; push_cast; ring) h3⟩)
  refine hcount.trans (hf.trans ?_)
  -- arithmetic
  have hH1 : 1 / (6 * ε) ≤ (⌊1 / (6 * ε)⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hH2 : Lr / 3 ≤ (⌊1 / (3 * (1 / Lr))⌋₊ : ℝ) + 1 := by
    have h1 := (Nat.lt_floor_add_one (1 / (3 * (1 / Lr)))).le
    have e : 1 / (3 * (1 / Lr)) = Lr / 3 := by field_simp
    calc Lr / 3 = 1 / (3 * (1 / Lr)) := e.symm
      _ ≤ _ := h1
  have hprod : 1 / (6 * ε) * (Lr / 3) ≤ ((⌊1 / (6 * ε)⌋₊ : ℝ) + 1) * ((⌊1 / (3 * (1 / Lr))⌋₊ : ℝ) + 1) :=
    mul_le_mul hH1 hH2 (by positivity) (by positivity)
  have hJ0 : (0 : ℝ) ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J := by positivity
  have hEx0 : (0 : ℝ) ≤ 1 + Ex.card := by positivity
  have hmain : 16 * ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J : ℝ) * (1 + Ex.card) /
      (((⌊1 / (6 * ε)⌋₊ : ℝ) + 1) * ((⌊1 / (3 * (1 / Lr))⌋₊ : ℝ) + 1))
      ≤ 2016 * Lr ^ ρ * (ε * (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J) / Lr := by
    calc _ ≤ 16 * ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J : ℝ) * (1 + Ex.card) / (1 / (6 * ε) * (Lr / 3)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hprod
      _ = 288 * (ε * (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J) * (1 + Ex.card) / Lr := by field_simp; ring
      _ ≤ 288 * (ε * (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J) * (7 * Lr ^ ρ) / Lr := by
          apply div_le_div_of_nonneg_right _ hL0.le
          exact mul_le_mul_of_nonneg_left hEx (by positivity)
      _ = 2016 * Lr ^ ρ * (ε * (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J) / Lr := by ring
  have hT : ε * (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J ≤ ((claimPQ_block_deletion_T (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i).card : ℝ) := hTlow
  have hfac : 0 ≤ Lr ^ ρ / Lr := by positivity
  calc _ ≤ 2016 * Lr ^ ρ * (ε * (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J) / Lr + Lr ^ ρ * (ε * (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J) / Lr := add_le_add hmain hasy
    _ = 2017 * (Lr ^ ρ / Lr) * (ε * (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J) := by ring
    _ ≤ 2017 * (Lr ^ ρ / Lr) * ((claimPQ_block_deletion_T (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i).card : ℝ) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ = _ := by ring


/-- (d2-restricted) PROVED from `claimPQ_block_deletion_restricted_count` and
`claim_block_deletion_avg_count`: for a restricted step the difference `t - t'` of two independent
draws puts mass `≤ C L^ρ / L` on each residue of `⌊L a_0 (t - t')/U⌋ mod L`. -/
theorem claimPQ_block_deletion_step_drawn (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ i : Fin (IntQ.block_deletion_K (cts ν K) (N := N) ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (IntQ.block_deletion_steps (cts ν K) (N := N) ℓ D).get i = some p → p.2 ≠ (IntQ.C2.v0 (cts ν K)) ℓ →
      ∀ k : ZMod (b ^ (cts ν K).lexp ℓ),
      ∑ a ∈ claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D i,
        ∑ a' ∈ claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D i,
          claimPQ_block_deletion_π (cts ν K) sp ℓ ρ D i a *
            claimPQ_block_deletion_π (cts ν K) sp ℓ ρ D i a' *
            (if (((⌊(b : ℝ) ^ (cts ν K).lexp ℓ * ((claimPQ_block_deletion_a (cts ν K) sp
                (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((cts ν K).b : ℝ) ^ (IntQ.C2.B (cts ν K)))⌋ : ℤ) :
                  ZMod (b ^ (cts ν K).lexp ℓ)) = k) then 1 else 0)
        ≤ C * ((cts ν K).L ℓ : ℝ) ^ ρ / ((cts ν K).L ℓ : ℝ))) := by
  refine pregimeQ_mono (claimPQ_block_deletion_restricted_count b hb P hd hlead γ hγ D ue hue) ?_
  rintro pr hR ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HR⟩ := hR ν1 bands hbands
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨C, hC, ν0, HR'⟩ := HR ℓ hℓ hℓ' Nmax ρ hρ hρ'
  refine ⟨C, hC, ν0, fun ν hν K hK N hN sp hp i p hcase hv0 k => ?_⟩
  have hcnt := HR' ν hν K hK N hN sp hp i p hcase hv0
  have hL1 : 1 ≤ b ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ := Nat.one_le_pow _ _ (by omega)
  have hLr : (0 : ℝ) < ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) := by exact_mod_cast (show 0 < (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ from hL1)
  refine claim_block_deletion_avg_count _ _ (fun a ha => by
    unfold claimPQ_block_deletion_π; rw [if_pos ha]) _ (fun a a' => by split_ifs <;> norm_num)
    _ (by positivity) ?_
  intro a' _
  rw [Finset.sum_boole]
  refine le_trans (le_of_eq ?_) (hcnt ((claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ)
    * (a' : ℝ) / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) + ((k.val : ℕ) : ℝ) / ((b ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ)))
  congr 2
  apply Finset.filter_congr
  intro a _
  have hres := claim_block_deletion_res_iff (b ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ) hL1
    ((claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx))) k
  have hbL : (b : ℝ) ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ = ((b ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ) := by push_cast; ring
  rw [hbL, hres]
  have e : (claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx))
      - ((k.val : ℕ) : ℝ) / ((b ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ)
      = (claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ) * (a : ℝ) / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx))
        - ((claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ) * (a' : ℝ) / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx))
          + ((k.val : ℕ) : ℝ) / ((b ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ)) := by push_cast; ring
  rw [e]


/-- (d2-step) PROVED from `claimPQ_block_deletion_step_drawn` (restricted steps),
`claimPQ_block_deletion_step_bottom_ct` (bottom steps) and `claim_block_deletion_step_free`
(unrestricted steps; Erdős–Turán with the tests of (9) at `B`). -/
theorem claimPQ_block_deletion_step_density (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ i : Fin (IntQ.block_deletion_K (cts ν K) (N := N) ℓ D), ∀ k : ZMod (b ^ (cts ν K).lexp ℓ),
      ∑ a ∈ claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D i,
        ∑ a' ∈ claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D i,
          claimPQ_block_deletion_π (cts ν K) sp ℓ ρ D i a *
            claimPQ_block_deletion_π (cts ν K) sp ℓ ρ D i a' *
            (if (((⌊(b : ℝ) ^ (cts ν K).lexp ℓ * ((claimPQ_block_deletion_a (cts ν K) sp
                (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((cts ν K).b : ℝ) ^ (IntQ.C2.B (cts ν K)))⌋ : ℤ) :
                  ZMod (b ^ (cts ν K).lexp ℓ)) = k) then 1 else 0)
        ≤ C * ((cts ν K).L ℓ : ℝ) ^ ρ / ((cts ν K).L ℓ : ℝ))) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_block_deletion_step_drawn b hb P hd hlead γ hγ D ue hue)
    (pregimeQ_and (claimPQ_block_deletion_LY b hb P hd ue hue) (claimPQ_block_deletion_Bmem b hb P hd ue hue))) ?_
  rintro pr ⟨hS, hLY, hBm⟩ ν1 bands hbands
  obtain ⟨ℓ1, hℓ1, HS⟩ := hS ν1 bands hbands
  refine ⟨min ℓ1 (1 / 100), lt_min hℓ1 (by norm_num), fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  have hℓ1' : ℓ < ℓ1 := lt_of_lt_of_le hℓ' (min_le_left _ _)
  have hℓs : ℓ ≤ 1 / 100 := (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  obtain ⟨C1, hC1, ν2, HS'⟩ := HS ℓ hℓ hℓ1' Nmax ρ hρ hρ'
  obtain ⟨θ, hθ, νL, HL⟩ := hLY ν1 bands hbands ℓ hℓ (by linarith)
  obtain ⟨νB, HB⟩ := hBm ν1 bands hbands ℓ hℓ
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ θ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hθ).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨ν4, H4⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop ((2 : ℝ) ^ 16))
  refine ⟨max C1 (27 + 34 * (b : ℝ)), by positivity, max (max ν2 νL) (max νB ν4), ?_⟩
  intro ν hν K hK N hN sp hp i k
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν4 : ν4 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hL1 : (1 : ℝ) ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega)
  have hL0 : (0 : ℝ) < ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) := by linarith
  have hρL : (1 : ℝ) ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) ^ ρ := Real.one_le_rpow hL1 hρ.le
  rcases hcase : (IntQ.block_deletion_steps (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D).get i with _ | p
  · -- the unrestricted step
    obtain ⟨hLX, hYX, hLYr, hl1⟩ := HL ν hνL K hK
    have hBE := (HB ν hνB K hK).2
    have hY16 : (16 : ℝ) ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := le_trans (by norm_num) (le_trans (H4 ν hν4) hYX)
    have hY0 : (0 : ℝ) < (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := by linarith
    have hY1 : (1 : ℝ) ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := by linarith
    have hJ1 : 1 ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J := by
      have : 1 ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := by exact_mod_cast hY1
      exact Nat.sqrt_pos.2 (by omega)
    have hTi : claimPQ_block_deletion_T (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i =
        (Finset.range (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ)) := by
      unfold claimPQ_block_deletion_T; rw [hcase]; rfl
    set β : ℝ := (claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ) / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) with hβ
    set δ : ℝ := ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ (-(1 / 4 : ℝ)) with hδ
    have hδ0 : 0 < δ := by positivity
    have htest : ∀ h : ℕ, 1 ≤ h → h ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ ^ 100 → δ ≤ dist1 ((h : ℝ) * β) := by
      intro h h1 h2
      have hLc : (1 : ℤ) ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ from
        Nat.one_le_pow _ _ (show 0 < b by omega)))
      have h9 := hp 1 (h : ℤ) (by norm_num) (by simpa using hLc) (by simp; omega)
        (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) hBE (fun _ => false)
      have := h9.1
      rw [Int.cast_natCast] at this
      rw [hβ, ← mul_div_assoc]
      exact this
    have hfree := claim_block_deletion_step_free (b ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ) (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ ^ 100)
      (Nat.one_le_pow _ _ (show 0 < b by omega)) hJ1 β δ hδ0 htest k
    have hsum_eq : ∑ a ∈ claimPQ_block_deletion_T (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i,
        ∑ a' ∈ claimPQ_block_deletion_T (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i,
          claimPQ_block_deletion_π (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a *
            claimPQ_block_deletion_π (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a' *
            (if (((⌊(b : ℝ) ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ * ((claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp
                (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)))⌋ : ℤ) :
                  ZMod (b ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ)) = k) then 1 else 0)
        = ∑ a ∈ (Finset.range (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ)),
            ∑ a' ∈ (Finset.range (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ)),
            (((Finset.range (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ *
              (((Finset.range (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ *
              (if (((⌊((b ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ) * (β * ((a - a' : ℤ) : ℝ))⌋ : ℤ) :
                ZMod (b ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ)) = k) then 1 else 0) := by
      rw [hTi]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun a' ha' => ?_
      have hπa : claimPQ_block_deletion_π (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a =
          (((Finset.range (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ := by
        unfold claimPQ_block_deletion_π; rw [hTi, if_pos ha]
      have hπa' : claimPQ_block_deletion_π (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a' =
          (((Finset.range (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ := by
        unfold claimPQ_block_deletion_π; rw [hTi, if_pos ha']
      rw [hπa, hπa']
      congr 4
      rw [hβ]; push_cast; ring
    rw [hsum_eq]
    refine hfree.trans ?_
    -- asymptotics
    set Lr : ℝ := ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) with hLr
    have hLrb : ((b ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ : ℕ) : ℝ) = Lr := rfl
    rw [hLrb]
    have hb1' : (1 : ℝ) < ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) := hb1
    have hLYl : Lr ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ ℓ := by
      have hlog : 0 ≤ Real.logb (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := Real.logb_nonneg hb1' hY1
      rw [hLr]; unfold Ctx.L Ctx.lexp; push_cast
      rw [← Real.rpow_natCast]
      calc ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ ((⌊ℓ * Real.logb ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y⌋₊ : ℕ) : ℝ)
          ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (ℓ * Real.logb (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y) :=
            Real.rpow_le_rpow_of_exponent_le hb1'.le (Nat.floor_le (by positivity))
        _ = ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ ℓ := by
            rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1'.ne' hY0]
    set q : ℝ := ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ (1 / 8 : ℝ) with hq
    have hq1 : 1 ≤ q := Real.one_le_rpow hY1 (by norm_num)
    have hq0 : 0 < q := by linarith
    have hYq : ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) = q ^ 8 := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
    have hδq : δ = (q ^ 2)⁻¹ := by
      rw [hδ, hYq, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
      have e8 : ((8 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
      rw [e8, Real.rpow_neg hq0.le, Real.rpow_natCast]
    have hJq : q ^ 4 / 2 ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J : ℝ) := by
      have hs : Real.sqrt ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) = q ^ 4 := by
        rw [hYq, show q ^ 8 = (q ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      have h1 : q ^ 4 < ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J : ℝ) + 1 := by
        have := Real.real_sqrt_lt_nat_sqrt_succ (a := (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y)
        rw [hs] at this
        exact_mod_cast this
      have : (2 : ℝ) ≤ q ^ 4 := by
        have h16 : (16 : ℝ) ≤ q ^ 8 := by rw [← hYq]; exact hY16
        by_contra hlt
        push_neg at hlt
        have hq4 : 0 ≤ q ^ 4 := by positivity
        have : q ^ 8 < 16 := by
          calc q ^ 8 = q ^ 4 * q ^ 4 := by ring
            _ < 2 * 2 := mul_lt_mul'' hlt hlt hq4 hq4
            _ < 16 := by norm_num
        linarith
      linarith
    have hlogH : 1 + Real.log (((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) ≤ 9 * q := by
      push_cast
      rw [Real.log_pow]
      have h1 : Real.log Lr ≤ ℓ * Real.log (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := by
        have := Real.log_le_log hL0 hLYl
        rwa [Real.log_rpow hY0] at this
      have h2 : Real.log (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y ≤ 8 * q := by
        have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 8 by norm_num)
        rw [hq]; linarith [show ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ (1 / 8 : ℝ) / (1 / 8) = 8 * ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ (1 / 8 : ℝ) by ring]
      have h3 : 0 ≤ Real.log (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := Real.log_nonneg hY1
      have h4 : ℓ * Real.log (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y ≤ (1 / 100) * Real.log (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := mul_le_mul_of_nonneg_right hℓs h3
      push_cast
      linarith
    have hLq : Lr ≤ q := by
      calc Lr ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y : ℝ) ^ ℓ := hLYl
        _ ≤ q := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    have hlogpos : 0 ≤ Real.log (((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have t2 : 8 / ((((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) + 1) ≤ 8 / Lr := by
      apply div_le_div_of_nonneg_left (by norm_num) hL0
      have : Lr ≤ Lr ^ 100 := le_self_pow₀ hL1 (by norm_num)
      push_cast; rw [← hLr]; linarith
    have t3 : (1 + Real.log (((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ)) / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J * δ) ≤ 18 / Lr := by
      rw [hδq, div_le_div_iff₀ (by positivity) hL0]
      have hJ0 : (0 : ℝ) < (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J := by exact_mod_cast hJ1
      have e : ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J : ℝ) * (q ^ 2)⁻¹ ≥ q ^ 2 / 2 := by
        rw [ge_iff_le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith
      have : (1 + Real.log (((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ)) * Lr ≤ 9 * q * q := by
        exact mul_le_mul hlogH hLq hL0.le (by positivity)
      nlinarith
    calc 1 / Lr + 8 / ((((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ) + 1) + (1 + Real.log (((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ ^ 100 : ℕ) : ℝ)) / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J * δ)
        ≤ 1 / Lr + 8 / Lr + 18 / Lr := by linarith
      _ = 27 / Lr := by ring
      _ ≤ max C1 (27 + 34 * (b : ℝ)) * Lr ^ ρ / Lr := by
          rw [mul_div_assoc, div_eq_mul_one_div 27 Lr]
          have hb0 : (0 : ℝ) ≤ b := by positivity
          apply mul_le_mul (le_trans (by linarith) (le_max_right _ _)) _ (by positivity) (by positivity)
          rw [div_eq_mul_one_div (Lr ^ ρ) Lr]
          exact le_mul_of_one_le_left (by positivity) hρL
  · by_cases h0 : p.2 = (IntQ.C2.v0 (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) ℓ
    · -- the bottom step
      obtain ⟨hLX, hYX, hLYr, hl1⟩ := HL ν hνL K hK
      have hBE := (HB ν hνB K hK).2
      have hY16 : (2 : ℝ) ^ 16 ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := le_trans (H4 ν hν4) hYX
      refine (claimPQ_block_deletion_step_bottom_ct (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) hb sp ℓ ρ D hℓ hℓs hρ hY16 hl1 hBE hp
        i p hcase h0 k).trans ?_
      rw [mul_div_assoc, mul_div_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (by positivity)
      show (9 + 34 * (b : ℝ)) ≤ 27 + 34 * (b : ℝ)
      linarith
    · -- restricted steps
      refine (HS' ν hν2 K hK N hN sp hp i p hcase h0 k).trans ?_
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- (d2) PROVED from `claimPQ_block_deletion_step_density` (factorization over the independent steps,
`claim_block_deletion_E_prod`) and `claimPQ_block_deletion_Kbound`: INT §8 ¶3 "The integer directions
jointly have density `O_{K'}(L^{K'ρ})` relative to uniform." -/
theorem claimPQ_block_deletion_density (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
    ∀ n : Fin (IntQ.block_deletion_K (cts ν K) (N := N) ℓ D) → ZMod (b ^ (cts ν K).lexp ℓ),
      claim_block_deletion_E (claimPQ_block_deletion_T (cts ν K) sp ℓ ρ D)
          (claimPQ_block_deletion_π (cts ν K) sp ℓ ρ D)
          (fun h => if claim_block_deletion_nvec b ((cts ν K).lexp ℓ) _
              (claimPQ_block_deletion_alpha (cts ν K) sp h) = n then 1 else 0)
        ≤ C * ((cts ν K).L ℓ : ℝ) ^ ((IntQ.block_deletion_K (cts ν K) (N := N) ℓ D : ℝ) * ρ) *
            ((b ^ (cts ν K).lexp ℓ : ℕ) : ℝ)⁻¹ ^ (IntQ.block_deletion_K (cts ν K) (N := N) ℓ D))) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_block_deletion_step_density b hb P hd hlead γ hγ D ue hue)
    (claimPQ_block_deletion_Kbound b hb P hd ue hue)) ?_
  rintro pr ⟨hS, hK⟩ ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HS⟩ := hS ν1 bands hbands
  have HK := hK ν1 bands hbands
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨C0, hC0, ν0, HS'⟩ := HS ℓ hℓ hℓ' Nmax ρ hρ hρ'
  obtain ⟨E0, νK, HK'⟩ := HK ℓ hℓ
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  refine ⟨(max C0 1) ^ Kmax, by positivity, max ν0 νK, ?_⟩
  intro ν hν K hK N hN sp hp n
  have hstep := HS' ν (le_trans (le_max_left _ _) hν) K hK N hN sp hp
  have hE0 := HK' ν (le_trans (le_max_right _ _) hν) K hK
  have hKle : IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D ≤ Kmax := by
    have h4 : 2 ^ N * ((IntQ.C2.endpts (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) ℓ).card ≤ 2 ^ Nmax * E0 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    calc IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D
        ≤ 2 ^ N * ((IntQ.C2.endpts (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) ℓ).card + D + 2 :=
          IntQ.block_deletion_K_le (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) N ℓ D
      _ ≤ 2 ^ Nmax * E0 + D + 2 := by omega
      _ = Kmax := hKmax.symm
  -- the indicator of the direction vector is a product of one-coordinate indicators
  obtain ⟨F, hF⟩ : ∃ F : Fin (IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) → ℤ → ℝ, F = fun i (c : ℤ) =>
      if (((⌊(b : ℝ) ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ * ((claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ)
        * ((c : ℤ) : ℝ) / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)))⌋ : ℤ) : ZMod (b ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ)) = n i) then (1 : ℝ) else 0 :=
    ⟨_, rfl⟩
  have hind : (fun h : Fin (IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) → ℤ =>
      if claim_block_deletion_nvec b ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ) _
          (claimPQ_block_deletion_alpha (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp h) = n then (1 : ℝ) else 0)
      = fun h => ∏ i, F i (h i) := by
    funext h
    rw [hF]
    by_cases heq : claim_block_deletion_nvec b ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ) _
        (claimPQ_block_deletion_alpha (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp h) = n
    · rw [if_pos heq]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      have := congrFun heq i
      simp only [claim_block_deletion_nvec, claimPQ_block_deletion_alpha] at this
      simp only
      rw [if_pos this]
    · rw [if_neg heq]
      symm
      obtain ⟨i, hi⟩ : ∃ i, claim_block_deletion_nvec b ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ) _
          (claimPQ_block_deletion_alpha (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp h) i ≠ n i := by
        by_contra hall; push_neg at hall; exact heq (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [claim_block_deletion_nvec, claimPQ_block_deletion_alpha] at hi
      simp only
      rw [if_neg hi]
  rw [hind, claim_block_deletion_E_prod]
  set Lr : ℝ := ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) with hLr
  have hL1 : (1 : ℝ) ≤ Lr := by
    rw [hLr]; exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega)
  have hL0 : (0 : ℝ) < Lr := by linarith
  have hC1 : (1 : ℝ) ≤ max C0 1 := le_max_right _ _
  have hfac : ∀ i : Fin (IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D), ∑ a ∈ claimPQ_block_deletion_T (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i,
      ∑ a' ∈ claimPQ_block_deletion_T (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i,
        claimPQ_block_deletion_π (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a *
          claimPQ_block_deletion_π (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a' * F i (a - a')
        ≤ max C0 1 * (Lr ^ ρ / Lr) := by
    intro i
    rw [hF]
    refine (hstep i (n i)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hnn : ∀ i : Fin (IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D), 0 ≤ ∑ a ∈ claimPQ_block_deletion_T (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i,
      ∑ a' ∈ claimPQ_block_deletion_T (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i,
        claimPQ_block_deletion_π (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a *
          claimPQ_block_deletion_π (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a' * F i (a - a') := by
    intro i
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ => ?_
    refine mul_nonneg (mul_nonneg (claimPQ_block_deletion_π_nonneg _ _ _ _ _ _ _)
      (claimPQ_block_deletion_π_nonneg _ _ _ _ _ _ _)) ?_
    rw [hF]; simp only; split_ifs <;> norm_num
  have hpowL : (Lr ^ ρ) ^ (IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) = Lr ^ (((IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) : ℝ) * ρ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, mul_comm]
  calc _ ≤ ∏ _i : Fin (IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D), max C0 1 * (Lr ^ ρ / Lr) :=
        Finset.prod_le_prod₀ (fun i _ => hnn i) (fun i _ => hfac i)
    _ = (max C0 1) ^ (IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) * (Lr ^ (((IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) : ℝ) * ρ) * (Lr⁻¹) ^ (IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, div_eq_mul_inv, mul_pow,
          hpowL]
    _ ≤ (max C0 1) ^ Kmax * (Lr ^ (((IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D) : ℝ) * ρ) * (Lr⁻¹) ^ (IntQ.block_deletion_K (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) (N := N) ℓ D)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 hKle) (by positivity)
    _ = _ := by
        rw [hLr]; unfold Ctx.L; push_cast; ring

/-- bookkeeping (PROVED): `J ≥ 1` and `J/Y` is power-small (`Y ≥ X^θ` by `claim_L_growth`). -/
theorem claimPQ_block_deletion_JY (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
        1 ≤ (cts ν K).J ∧ ((cts ν K).J : ℝ) / (cts ν K).Y ≤ C * ((b : ℝ) ^ ν) ^ (-c))) := by
  refine pregimeQ_mono (claimPQ_block_deletion_Lgrowth b hb P hd ue hue) ?_
  intro pr h ν1 bands hbands
  obtain ⟨θ, hθ, ν0, H⟩ := h ν1 bands hbands 1 one_pos
  refine ⟨θ / 2, by positivity, 1, zero_le_one, max ν0 1, fun ν hν K hK => ?_⟩
  have hν0 : ν0 ≤ ν := le_trans (le_max_left _ _) hν
  have hν1 : 1 ≤ ν := le_trans (le_max_right _ _) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 < X := one_lt_pow₀ hb1 (by omega)
  have hXθ : 1 < X ^ θ := Real.one_lt_rpow hX1 hθ
  have hL := H ν hν0 K hK
  beta_reduce at hL ⊢
  set ct : Ctx := ⟨b, P, pr.at b ν K, ν, bands ν K⟩ with hct
  have hY1 : 1 ≤ ct.Y := by
    by_contra hY
    have hY0 : ct.Y = 0 := by omega
    have : (ct.L 1 : ℝ) = 1 := by
      simp [Ctx.L, Ctx.lexp, hY0]
    rw [this] at hL
    linarith
  have hYr : (1 : ℝ) ≤ ct.Y := by exact_mod_cast hY1
  have hLY : (ct.L 1 : ℝ) ≤ ct.Y := by
    have hlog : 0 ≤ Real.logb b ct.Y := Real.logb_nonneg hb1 hYr
    unfold Ctx.L Ctx.lexp
    push_cast
    rw [← Real.rpow_natCast]
    calc (b : ℝ) ^ ((⌊1 * Real.logb (ct.b : ℝ) ct.Y⌋₊ : ℕ) : ℝ)
        ≤ (b : ℝ) ^ (Real.logb b ct.Y) := by
          refine Real.rpow_le_rpow_of_exponent_le hb1.le ?_
          rw [one_mul]; exact Nat.floor_le hlog
      _ = ct.Y := Real.rpow_logb (by linarith) hb1.ne' (by linarith)
  have hYX : X ^ θ ≤ ct.Y := hL.trans hLY
  refine ⟨Nat.sqrt_pos.2 (by omega), ?_⟩
  have hsq : ((ct.J : ℕ) : ℝ) ≤ Real.sqrt ct.Y := Real.nat_sqrt_le_real_sqrt
  have hsY : 0 < Real.sqrt ct.Y := Real.sqrt_pos.2 (by linarith)
  have hXs : X ^ (θ / 2) ≤ Real.sqrt ct.Y := by
    rw [show θ / 2 = θ * (1 / 2) by ring, Real.rpow_mul (by linarith), ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hYX
  have hXs0 : 0 < X ^ (θ / 2) := by positivity
  calc ((ct.J : ℕ) : ℝ) / ct.Y ≤ Real.sqrt ct.Y / ct.Y := by gcongr
    _ = (Real.sqrt ct.Y)⁻¹ := by
        rw [div_eq_iff (by linarith)]
        field_simp
        rw [Real.sq_sqrt (by linarith)]
    _ ≤ (X ^ (θ / 2))⁻¹ := inv_anti₀ hXs0 hXs
    _ = 1 * X ^ (-(θ / 2)) := by rw [Real.rpow_neg (by linarith), one_mul]


/-- `claim_block_deletion` with `tmean` replaced by `tAff`; PROVED from the sub-lemmas. -/
theorem claimPQ_block_deletion_core (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∃ Kmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
        ∀ Rp : ℝ[X], Rp.natDegree ≤ D → ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9 (cts ν K) ℓ sp →
          ∃ K', 1 ≤ K' ∧ K' ≤ Kmax ∧
            ‖avg (cts ν K).Y (fun y : ℤ => Spec.e (Rp.eval (y : ℝ)) * claimPQ_block_deletion_F0 (cts ν K) sp γ y)‖ ^ (2 ^ K')
              ≤ C * ((cts ν K).L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
                  ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
                    cubeCarry b hb γ ((cts ν K).lexp ℓ) K' (fun ω => (κ ω : ℕ))
                + C * ((b : ℝ) ^ ν) ^ (-c))) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_block_deletion_delete b hb P hd hlead γ hγ D ue hue)
    (pregimeQ_and (claimPQ_block_deletion_uniform b hb P hd hlead γ hγ D ue hue)
    (pregimeQ_and (claimPQ_block_deletion_density b hb P hd hlead γ hγ D ue hue)
    (pregimeQ_and (claimPQ_block_deletion_JY b hb P hd ue hue) (claimPQ_block_deletion_Kbound b hb P hd ue hue))))) ?_
  rintro pr ⟨hA, hU, hDn, hJY, hKb⟩ ν1 bands hbands
  obtain ⟨ℓa, hℓa, HA⟩ := hA ν1 bands hbands
  obtain ⟨ℓu, hℓu, HU⟩ := hU ν1 bands hbands
  obtain ⟨ℓd, hℓd, HD⟩ := hDn ν1 bands hbands
  obtain ⟨cJ, hcJ, CJ, hCJ, νJ, HJ⟩ := hJY ν1 bands hbands
  have HK := hKb ν1 bands hbands
  refine ⟨min (min ℓa ℓu) ℓd, lt_min (lt_min hℓa hℓu) hℓd, fun ℓ hℓ hℓ' Nmax => ?_⟩
  have hℓa' : ℓ < ℓa := lt_of_lt_of_le hℓ' (le_trans (min_le_left _ _) (min_le_left _ _))
  have hℓu' : ℓ < ℓu := lt_of_lt_of_le hℓ' (le_trans (min_le_left _ _) (min_le_right _ _))
  have hℓd' : ℓ < ℓd := lt_of_lt_of_le hℓ' (min_le_right _ _)
  obtain ⟨E0, νK, HK'⟩ := HK ℓ hℓ
  refine ⟨2 ^ Nmax * E0 + D + 2, fun ρ hρ hρ' => ?_⟩
  obtain ⟨ca, hca, Ca, hCa, νa, HA'⟩ := HA ℓ hℓ hℓa' Nmax ρ hρ hρ'
  obtain ⟨cu, hcu, Cu, hCu, νu, HU'⟩ := HU ℓ hℓ hℓu' Nmax ρ hρ hρ'
  obtain ⟨Cd, hCd, νd, HD'⟩ := HD ℓ hℓ hℓd' Nmax ρ hρ hρ'
  set Kmax := 2 ^ Nmax * E0 + D + 2 with hKmax
  set c := min cJ (min ca cu) with hc
  have hc0 : 0 < c := lt_min hcJ (lt_min hca hcu)
  refine ⟨c, hc0, Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ)), by positivity,
    max (max νJ νK) (max νa (max νu νd)), ?_⟩
  intro ν hν K hK Rp hRp N hN sp hp
  beta_reduce
  have hνJ : νJ ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνa : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνu : νu ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνd : νd ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set ct : Ctx := ⟨b, P, pr.at b ν K, ν, bands ν K⟩ with hct
  obtain ⟨hJ1, hJY'⟩ := HJ ν hνJ K hK
  have hE0 := HK' ν hνK K hK
  set K' := IntQ.block_deletion_K ct (N := N) ℓ D with hK'
  have hK1 : D + 2 ≤ K' := IntQ.block_deletion_K_ge ct N ℓ D
  have hKle : K' ≤ Kmax := by
    have h1 := IntQ.block_deletion_K_le ct N ℓ D
    have h2 : 2 ^ N * ((IntQ.C2.endpts ct) ℓ).card ≤ 2 ^ Nmax * E0 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    omega
  refine ⟨K', by omega, hKle, ?_⟩
  set T := claimPQ_block_deletion_T ct sp ℓ ρ D with hT
  set π := claimPQ_block_deletion_π ct sp ℓ ρ D with hπ
  have hπ0 : ∀ i τ, 0 ≤ π i τ := claimPQ_block_deletion_π_nonneg ct sp ℓ ρ D
  have hπ1 : ∀ i, ∑ τ ∈ T i, π i τ = 1 := claimPQ_block_deletion_π_sum ct sp ℓ ρ D hJ1
  have hTb : ∀ i, ∀ τ ∈ T i, |τ| ≤ ct.J := fun i =>
    claimPQ_block_deletion_Tstep_bound ct sp ℓ ρ _
  have hJleY : ct.J ≤ ct.Y := Nat.sqrt_le_self _
  have hY1 : 1 ≤ ct.Y := le_trans hJ1 hJleY
  set F0 := claimPQ_block_deletion_F0 ct sp γ with hF0
  set F : ℤ → ℂ := fun y : ℤ => Spec.e (Rp.eval (y : ℝ)) * F0 y with hF
  set g := claimPQ_block_deletion_g ct sp γ ℓ with hg
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  -- (vdC)
  have hvdc := claim_block_deletion_vdc ct.Y hY1 ct.J K' T π hπ0 hπ1 hTb F
    (claimPQ_block_deletion_Fn ct sp γ Rp)
  -- (b) polynomial phase
  have hdeg : Rp.degree < K' := by
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    exact_mod_cast (show Rp.natDegree < K' by omega)
  have hFe : F = fun y : ℤ => Spec.e (Rp.eval (y : ℝ)) * F0 y := rfl
  have hpoly : ∀ h, claim_block_deletion_cube K' h F = claim_block_deletion_cube K' h F0 := by
    intro h; rw [hFe]; exact claim_block_deletion_poly K' h _ hdeg F0
  have h1 : claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h F)‖)
      = claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h F0)‖) := by
    simp only [hpoly]
  -- (a)
  have h2 : claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h F0)‖)
      ≤ claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h g)‖)
        + Ca * X ^ (-ca) := by
    rw [← claim_block_deletion_E_const T π hπ1]
    exact claim_block_deletion_E_mono T π hπ0 _ _ fun τ hτ τ' hτ' =>
      HA' ν hνa K hK N hN sp hp τ hτ τ' hτ'
  -- (c)
  have h3 : claim_block_deletion_E T π (fun h => ‖avg ct.Y (claim_block_deletion_cube K' h g)‖)
      ≤ claim_block_deletion_E T π (fun h => ‖claim_block_deletion_Phi b γ (ct.lexp ℓ) K'
          (claimPQ_block_deletion_alpha ct sp h)‖) + Cu * X ^ (-cu) := by
    rw [← claim_block_deletion_E_const T π hπ1]
    exact claim_block_deletion_E_mono T π hπ0 _ _ fun τ hτ τ' hτ' =>
      HU' ν hνu K hK N hN sp hp τ hτ τ' hτ'
  -- (d)
  have : NeZero (b ^ ct.lexp ℓ) := ⟨pow_ne_zero _ (by omega)⟩
  have h4 := claim_block_deletion_d b hb γ (ct.lexp ℓ) K' T π hπ0
    (claimPQ_block_deletion_alpha ct sp) (Cd * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ))
    (HD' ν hνd K hK N hN sp hp)
  -- errors
  have hr0 : (0 : ℝ) ≤ (ct.J : ℝ) / ct.Y := by positivity
  have hr1 : (ct.J : ℝ) / ct.Y ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hY1)]; exact_mod_cast hJleY
  have herr : 2 ^ K' * (6 * (ct.J : ℝ) / ct.Y + 4 * ((ct.J : ℝ) / ct.Y) ^ 2)
      ≤ 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) := by
    have e1 : 6 * (ct.J : ℝ) / ct.Y + 4 * ((ct.J : ℝ) / ct.Y) ^ 2 ≤ 10 * ((ct.J : ℝ) / ct.Y) := by
      rw [mul_div_assoc]; nlinarith
    have e2 : (2 : ℝ) ^ K' ≤ 2 ^ Kmax := pow_le_pow_right₀ (by norm_num) hKle
    calc _ ≤ (2 : ℝ) ^ Kmax * (10 * ((ct.J : ℝ) / ct.Y)) :=
          mul_le_mul e2 e1 (by positivity) (by positivity)
      _ ≤ 2 ^ Kmax * (10 * (CJ * X ^ (-cJ))) := by gcongr
      _ = _ := by ring
  have hXc : ∀ c' : ℝ, c ≤ c' → X ^ (-c') ≤ X ^ (-c) := fun c' h =>
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXa := hXc ca (le_trans (min_le_right _ _) (min_le_left _ _))
  have hXu := hXc cu (le_trans (min_le_right _ _) (min_le_right _ _))
  have hXJ := hXc cJ (min_le_left _ _)
  have hSig : 0 ≤ (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
      cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun κ _ =>
      claim_block_deletion_cubeCarry_nonneg b hb γ _ _ _)
  have hXp : 0 ≤ X ^ (-c) := by positivity
  have hCa0 : 0 ≤ Ca * X ^ (-ca) := by positivity
  have hCu0 : 0 ≤ Cu * X ^ (-cu) := by positivity
  have k1 : Ca * X ^ (-ca) ≤ Ca * X ^ (-c) := mul_le_mul_of_nonneg_left hXa hCa
  have k2 : Cu * X ^ (-cu) ≤ Cu * X ^ (-c) := mul_le_mul_of_nonneg_left hXu hCu
  have k3 : 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) ≤ 2 ^ Kmax * (10 * CJ) * X ^ (-c) :=
    mul_le_mul_of_nonneg_left hXJ (by positivity)
  have k4 : Cd * ((ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
      cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))) ≤
      (Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ))) * ((ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) *
        ∑ κ : (Fin K' → Bool) → Fin (K' + 1), cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))) :=
    mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ Ca + Cu + 2 ^ Kmax * (10 * CJ) by positivity]) hSig
  have k5 : (Ca + Cu + 2 ^ Kmax * (10 * CJ)) * X ^ (-c) ≤
      (Cd + (Ca + Cu + 2 ^ Kmax * (10 * CJ))) * X ^ (-c) :=
    mul_le_mul_of_nonneg_right (by linarith) hXp
  rw [h1] at hvdc
  calc ‖avg ct.Y F‖ ^ (2 ^ K')
      ≤ Cd * (ct.L ℓ : ℝ) ^ ((K' : ℝ) * ρ) * ∑ κ : (Fin K' → Bool) → Fin (K' + 1),
          cubeCarry b hb γ (ct.lexp ℓ) K' (fun ω => (κ ω : ℕ))
        + Ca * X ^ (-ca) + Cu * X ^ (-cu) + 2 ^ Kmax * (10 * CJ) * X ^ (-cJ) := by linarith
    _ ≤ _ := by nlinarith

/-! ## The pair instance (PR l.48: blocks of both labels; label 1 at corner 0 retained) -/

/-- the schedule of the pair as a schedule of the base context. -/
def claimPQ_block_deletion_sb (pc : PCtx) {N : ℕ} (s : PSched pc.H N) : Sched pc.base.H N := s.toSched

/-- the pair affine data on `Fin (N+1) → Bool`: coordinate `0` = label, the rest = INT corner. -/
def claimPQ_block_deletion_psmp (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (x : ℤ) (M k1 k2 : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) : claimPQ_block_deletion_Smp (N + 1) :=
  ⟨fun ω => (Pk pc.P (kOf k1 k2 (ω 0))).eval (pc.zc s x M u t t' (Fin.tail ω)) / (pc.base.Q : ℤ),
   fun ω => (derivative (Pk pc.P (kOf k1 k2 (ω 0)))).eval (pc.zc s x M u t t' (Fin.tail ω))⟩

theorem claimPQ_block_deletion_cpow_cons {N : ℕ} (c : Bool) (ω : Fin N → Bool) (z : ℂ) :
    cpow (Fin.cons c ω : Fin (N + 1) → Bool) z = cpow ω (if c then (starRingEnd ℂ) z else z) := by
  cases c
  · have hc : (Finset.univ.filter (fun i : Fin (N + 1) => (Fin.cons false ω : Fin (N + 1) → Bool) i = true)).card
        = (Finset.univ.filter (fun i => ω i = true)).card := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]; simp
    unfold cpow; rw [hc]; simp
  · have hc : (Finset.univ.filter (fun i : Fin (N + 1) => (Fin.cons true ω : Fin (N + 1) → Bool) i = true)).card
        = (Finset.univ.filter (fun i => ω i = true)).card + 1 := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]; simp; ring
    unfold cpow; rw [hc]
    by_cases he : Even (Finset.univ.filter (fun i => ω i = true)).card
    · have h2 : ¬ Even ((Finset.univ.filter (fun i => ω i = true)).card + 1) := by
        rw [Nat.even_add_one]; exact not_not.2 he
      rw [if_neg h2, if_pos he]; rfl
    · have h2 : Even ((Finset.univ.filter (fun i => ω i = true)).card + 1) := by
        rw [Nat.even_add_one]; exact he
      rw [if_pos h2, if_neg he]; simp

/-- per-label affine form of the low digits (INT §7 ¶1 for `P(kx)`, from `claim_block_deletion_flow`). -/
theorem claimPQ_block_deletion_lflow (pc : PCtx) (hb : 2 ≤ pc.b) (k : ℕ) (γ : ℝ) (z : ℤ) (y : ℕ) :
    Spec.e (γ * (Spec.sb pc.b ((Pk pc.P k).eval (z + (pc.base.Q : ℤ) * y)
        % (pc.b : ℤ) ^ (2 * pc.base.A)) : ℝ))
      = Spec.e (γ * (Spec.sb pc.b ((Pk pc.P k).eval z % (pc.base.Q : ℤ)) : ℝ)) *
        Spec.e (γ * (Spec.sb pc.b (((Pk pc.P k).eval z / (pc.base.Q : ℤ)
          + (derivative (Pk pc.P k)).eval z * y) % (pc.base.Q : ℤ)) : ℝ)) := by
  have h := claim_block_deletion_flow (pc.lab k) hb γ 0 z y
  simp only [Ctx.Flow, Polynomial.eval_zero, add_zero] at h
  exact h

/-- the polynomial twist (the INT `Spoly` of the base context). -/
theorem claimPQ_block_deletion_twist (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (x : ℤ) (M : ℕ)
    (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (Rp : ℝ[X]) (y : ℕ) :
    Spec.e ((claim_block_deletion_Spoly pc.base (claimPQ_block_deletion_sb pc s) x M u t t' Rp).eval ((y : ℤ) : ℝ)) =
      ∏ ω : Fin N → Bool, cpow ω (Spec.e (Rp.eval (((pc.zc s x M u t t' ω
        + (pc.base.Q : ℤ) * y : ℤ)) : ℝ))) := by
  simp_rw [cpow_e, prod_e]
  congr 1
  simp only [claim_block_deletion_Spoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun ω _ => ?_
  push_cast
  ring_nf
  rfl

/-- the pair `tmean` is the absolute `y`-mean of the pair digit part times the polynomial twist
(the constant digits below `A` of both labels drop out of the absolute value). -/
theorem claimPQ_block_deletion_tmean (pc : PCtx) (hb : 2 ≤ pc.b) {N : ℕ} (s : PSched pc.H N) (γ : ℝ)
    (Rp : ℝ[X]) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    pc.tmean s γ Rp x M k1 k2 u t t' =
      ‖avg pc.base.Y (fun y : ℤ =>
        Spec.e ((claim_block_deletion_Spoly pc.base (claimPQ_block_deletion_sb pc s) x M u t t' Rp).eval (y : ℝ)) *
          claimPQ_block_deletion_F0 pc.base (claimPQ_block_deletion_psmp pc s x M k1 k2 u t t') γ y)‖ := by
  have hbb : pc.base.b = pc.b := rfl
  let c : Bool → (Fin N → Bool) → ℂ := fun i ω =>
    Spec.e (γ * (Spec.sb pc.b ((Pk pc.P (kOf k1 k2 i)).eval (pc.zc s x M u t t' ω) % (pc.base.Q : ℤ)) : ℝ))
  let f : Bool → (Fin N → Bool) → ℕ → ℂ := fun i ω y =>
    Spec.e (γ * (Spec.sb pc.b (((Pk pc.P (kOf k1 k2 i)).eval (pc.zc s x M u t t' ω) / (pc.base.Q : ℤ)
          + (derivative (Pk pc.P (kOf k1 k2 i))).eval (pc.zc s x M u t t' ω) * y) % (pc.base.Q : ℤ)) : ℝ))
  set Cst : ℂ := ∏ ω : Fin N → Bool, cpow ω (c false ω * (starRingEnd ℂ) (c true ω)) with hCst
  have hCn : ‖Cst‖ = 1 := by
    rw [hCst, norm_prod]
    refine Finset.prod_eq_one fun ω _ => ?_
    rw [GCSAux.norm_cpow, norm_mul, Complex.norm_conj, H4.norm_e, H4.norm_e, one_mul]
  have key : ∀ y : ℕ, ∏ ω : Fin N → Bool, cpow ω (pc.Flow γ Rp k1 k2 (pc.zc s x M u t t' ω + (pc.base.Q : ℤ) * y)) =
      Cst * (Spec.e ((claim_block_deletion_Spoly pc.base (claimPQ_block_deletion_sb pc s) x M u t t' Rp).eval ((y : ℤ) : ℝ)) *
          claimPQ_block_deletion_F0 pc.base (claimPQ_block_deletion_psmp pc s x M k1 k2 u t t') γ y) := by
    intro y
    have hF : ∀ ω, pc.Flow γ Rp k1 k2 (pc.zc s x M u t t' ω + (pc.base.Q : ℤ) * y) =
        (c false ω * (starRingEnd ℂ) (c true ω)) *
          ((f false ω y * (starRingEnd ℂ) (f true ω y)) *
            Spec.e (Rp.eval (((pc.zc s x M u t t' ω + (pc.base.Q : ℤ) * y : ℤ)) : ℝ))) := by
      intro ω
      unfold PCtx.Flow
      rw [sub_eq_add_neg, H4.e_add, H4.e_add, ← conj_e]
      rw [claimPQ_block_deletion_lflow pc hb, claimPQ_block_deletion_lflow pc hb, map_mul]
      simp only [c, f, kOf, Bool.false_eq_true, if_false, if_true]
      push_cast
      ring
    rw [claimPQ_block_deletion_twist]
    unfold claimPQ_block_deletion_F0
    rw [claim_block_deletion_prod_cons]
    simp only [hF, cpow_mul', Finset.prod_mul_distrib, claimPQ_block_deletion_cpow_cons,
      if_true, Bool.false_eq_true, if_false, claimPQ_block_deletion_m, claimPQ_block_deletion_a,
      claimPQ_block_deletion_psmp, Fin.cons_zero, Fin.tail_cons, hCst]
    simp only [f, kOf, if_true, Bool.false_eq_true, if_false, hbb]
    push_cast
    ring
  unfold PCtx.tmean avg
  rw [Ico_sum_eq_range]
  simp_rw [key, ← Finset.mul_sum]
  rw [mul_left_comm, norm_mul, hCn, one_mul]

/-- the pair tests (9) are the abstract tests of the pair instance. -/
theorem claimPQ_block_deletion_T9_pair (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (ℓ : ℝ) (x : ℤ)
    (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (hp : Q2.pass9 pc s ℓ x M k1 k2 u t t') :
    claimPQ_block_deletion_T9 pc.base ℓ (claimPQ_block_deletion_psmp pc s x M k1 k2 u t t') := by
  intro l n hl1 hl2 hn1 hn2 v hv ω
  obtain ⟨h1, h2, h3⟩ := hp l n hl1 hl2 hn1 hn2 v hv (ω 0) (Fin.tail ω)
  refine ⟨h1, h2, ?_⟩
  rcases h3 with ⟨⟨hi, hω⟩, he⟩ | h3
  · left
    refine ⟨?_, he⟩
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact hi
    · exact congrFun hω j
  · right; exact h3

theorem claimPQ_block_deletion_holds : claimPQ_block_deletion := by
  intro b hb P hd hlead γ hγ D u hu
  refine pregimeQ_mono (claimPQ_block_deletion_core b hb P hd hlead γ hγ D u hu) ?_
  intro pp h ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, H⟩ := h ν1 bands hbands
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨Kmax, H2⟩ := H ℓ hℓ hℓ' (Nmax + 1)
  refine ⟨Kmax, fun ρ hρ hρ' => ?_⟩
  obtain ⟨c, hc, C, hC, ν0, H3⟩ := H2 ρ hρ hρ'
  refine ⟨c, hc, C, hC, ν0, fun ν hν K hK Rf hRf N hN s hs k1 hk1 k2 hk2 x hx M hM uu huu t ht t' ht'
    hp => ?_⟩
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  have hdeg : (claim_block_deletion_Spoly pc.base (claimPQ_block_deletion_sb pc s) x M uu t t' (Rf k1 k2)).natDegree ≤ D :=
    (claim_block_deletion_Spoly_deg pc.base (claimPQ_block_deletion_sb pc s) x M uu t t' (Rf k1 k2)).trans (hRf k1 k2)
  obtain ⟨K', h1, h2, h3⟩ := H3 ν hν K hK _ hdeg (N + 1) (by omega)
    (claimPQ_block_deletion_psmp pc s x M k1 k2 uu t t')
    (claimPQ_block_deletion_T9_pair pc s ℓ x M k1 k2 uu t t' hp)
  refine ⟨K', h1, h2, ?_⟩
  have e := claimPQ_block_deletion_tmean pc hb s γ (Rf k1 k2) x M k1 k2 uu t t'
  show (pc.tmean s γ (Rf k1 k2) x M k1 k2 uu t t') ^ (2 ^ K') ≤ _
  rw [e]
  exact h3

end

end H4.IntPQ
