import DigitSums.H4P.HL.UR.CubeBox.IntMCQD2_BlockCore

/-!
# App. G, d = 2, §8 (a): `BDeleteMCQ` PROVED (block deletion on the IntQ grid, labels retained)

Port of `IntMC.BlockDel` (`guard_arc_gen`, `bGuardArcMC_holds`, `bGuardMC_holds`,
`bDeleteMC_holds`) to the d = 2 family: the IntQ block grid (`C2.endpts`, `C2.v0`, `C2.B`,
`H4.IntQ.block_deletion_prev`, `_prev_struct`, `_endpts_sup`, `_endpts_le`), the uniform IntQ inputs
(`bLYQUd_holds`, `bBmemQUd_holds`, `bKboundQUd_holds`), the d = 2 tests `MCQ.pass9Q` (only their
first test at each corner is used, which `pass9Q` keeps for every corner), and the d = 2 retained
set: the `U`-blocks of **all** path-0 labels, whose product is `MQ.gQ`.

Consequence: `blockDelMCQ_of_two : BUniformMCQ → BDensityMCQ → BlockDelMCQ`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open H4.Int H4.IntQ
open H4.IntU (withCP ForPU)
open H4.IntQU (RegimeQU regimeQU_and regimeQU_mono bJYQUd_holds bKboundQUd_holds
  bLYQUd_holds bBmemQUd_holds)
open scoped Classical

/-- the guard arc count of `claim_block_deletion_guard_arc_ct` for any progression `m + a y`
whose slope passes the single tests (9) at every endpoint (the proof of the public lemma, which
uses only the first test at the corner of the block). -/
theorem guard_arc_genQ (ct : Ctx) (hb : 2 ≤ ct.b) (ℓ ρ θ : ℝ) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hLX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.L ℓ : ℝ)) (hYX : ((ct.b : ℝ) ^ ct.ν) ^ θ ≤ (ct.Y : ℝ))
    (hLY : (ct.L ℓ : ℝ) ≤ ct.Y) (hl1 : 1 ≤ ct.lexp ℓ) (hv0A : C2.v0 ct ℓ ≤ ct.A)
    (m a : ℤ) (v : ℕ) (hpE : v ∈ C2.endpts ct ℓ) (hpv0 : v ≠ C2.v0 ct ℓ)
    (hsingle : ∀ n : ℤ, 1 ≤ |n| → |n| ≤ (ct.L ℓ : ℤ) ^ 100 → ∀ w ∈ C2.endpts ct ℓ,
      (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤ H4.dist1 ((n : ℝ) * (a : ℝ) / (ct.b : ℝ) ^ w)) (σ : ℤ) :
    ((((Finset.range ct.Y).filter (fun y : ℕ =>
        H4.dist1 (((m + a * ((y : ℤ) + σ) : ℤ) : ℝ) / (ct.b : ℝ) ^ block_deletion_prev ct ℓ v)
        ≤ (ct.L ℓ : ℝ) ^ (-1 - ρ) / 5 * (ct.b : ℝ) ^ v
          / (ct.b : ℝ) ^ block_deletion_prev ct ℓ v)).card : ℕ) : ℝ)
      ≤ 410 * ((ct.b : ℝ) ^ ct.ν) ^ (-(min (θ * ρ) (θ / 2))) * ct.Y := by
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hb0 : (0 : ℝ) < ct.b := by linarith
  set X : ℝ := (ct.b : ℝ) ^ ct.ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  set c := min (θ * ρ) (θ / 2) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  set pv := block_deletion_prev ct ℓ v with hpv
  obtain ⟨hpvE, hvpv⟩ := block_deletion_prev_struct ct ℓ hl1 hv0A v hpE hpv0
  have hpvv : pv ≤ v := block_deletion_prev_le ct ℓ v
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
  set ξ : ℝ := (a : ℝ) / (ct.b : ℝ) ^ pv with hξ
  set β : ℝ := ((m + a * σ : ℤ) : ℝ) / (ct.b : ℝ) ^ pv with hβ
  have hcongr : (Finset.range ct.Y).filter (fun y : ℕ =>
      H4.dist1 (((m + a * ((y : ℤ) + σ) : ℤ) : ℝ) / (ct.b : ℝ) ^ pv) ≤ thr) =
      (Finset.range ct.Y).filter (fun y : ℕ => H4.dist1 ((y : ℝ) * ξ + β) ≤ thr) := by
    refine Finset.filter_congr fun y _ => ?_
    rw [show (((m + a * ((y : ℤ) + σ) : ℤ) : ℝ) / (ct.b : ℝ) ^ pv) = (y : ℝ) * ξ + β by
      rw [hξ, hβ]; push_cast; field_simp; ring]
  -- the tests (9) at the endpoint `pv`
  set H : ℕ := ct.L ℓ ^ 100 with hH
  set δ : ℝ := Yr ^ (-(1 / 4 : ℝ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have htest : ∀ h : ℕ, 1 ≤ h → h ≤ H → δ ≤ H4.dist1 ((h : ℝ) * ξ) := by
    intro h h1 h2
    have hLc : (1 : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ ct.L ℓ from
      Nat.one_le_pow _ _ (by omega)))
    have := hsingle (h : ℤ) (by simp; omega)
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) pv hpvE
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

namespace MQ

theorem sgnF_prodQ {N q : ℕ} (ε : (Fin q → Bool) → ℕ) (c : MC.Cor N q) {ι : Type*}
    (S : Finset ι) (f : ι → ℂ) : MC.sgnF ε c (∏ i ∈ S, f i) = ∏ i ∈ S, MC.sgnF ε c (f i) := by
  unfold MC.sgnF; rw [MC.conjPow_prod, claim_block_deletion_cpow_prod]

section lemmasD

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (ms : MSched ct.H N q)
  (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ)

theorem norm_phiFQ (ε : (Fin q → Bool) → ℕ) (γ ℓ : ℝ) (p : MC.Cor N q × ℕ) (z : ℤ) :
    ‖phiFQ ct m ρ ms x M u t t' ε γ ℓ p z‖ = 1 := by
  unfold phiFQ; rw [MC.norm_sgnF, H4.norm_e]

/-- the digit part is the product of the signed block factors over all `(corner, endpoint)` of
the IntQ grid. -/
theorem F0FQ_eq (hb : 2 ≤ ct.b) (ε : (Fin q → Bool) → ℕ) (γ ℓ : ℝ) (y : ℤ) :
    MC.F0F ct m ρ ms x M u t t' ε γ y =
      ∏ p ∈ (Finset.univ : Finset (MC.Cor N q)) ×ˢ C2.endpts ct ℓ,
        phiFQ ct m ρ ms x M u t t' ε γ ℓ p y := by
  unfold MC.F0F phiFQ
  rw [Finset.prod_product]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← sgnF_prodQ, H4.prod_e, ← Finset.mul_sum]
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
  unfold block_deletion_prev
  rw [claim_block_deletion_blocks ct.b hb, block_deletion_endpts_sup, Nat.mod_eq_of_lt (hzn _)]
  rfl

theorem phiFQ_shift (hb : 2 ≤ ct.b) (ε : (Fin q → Bool) → ℕ) (γ ℓ : ℝ) (p : MC.Cor N q × ℕ)
    (hv : p.2 ≤ ct.A) (z h : ℤ) (η : ℝ)
    (hh : H4.dist1 ((MC.aF ct m ρ ms x M u t t' p.1 : ℝ) * (h : ℝ) / (ct.b : ℝ) ^ p.2) ≤ η)
    (hz : η * (ct.b : ℝ) ^ p.2 / (ct.b : ℝ) ^ block_deletion_prev ct ℓ p.2 <
      H4.dist1 (((MC.mF ct m ρ ms x M u t t' p.1 + MC.aF ct m ρ ms x M u t t' p.1 * z : ℤ) : ℝ)
        / (ct.b : ℝ) ^ block_deletion_prev ct ℓ p.2)) :
    phiFQ ct m ρ ms x M u t t' ε γ ℓ p (z + h) = phiFQ ct m ρ ms x M u t t' ε γ ℓ p z := by
  unfold phiFQ
  have hQ : ((ct.Q : ℕ) : ℤ) = (ct.b : ℤ) ^ ct.A := by unfold Ctx.Q; push_cast; ring
  rw [hQ]
  have e : MC.mF ct m ρ ms x M u t t' p.1 + MC.aF ct m ρ ms x M u t t' p.1 * (z + h)
      = (MC.mF ct m ρ ms x M u t t' p.1 + MC.aF ct m ρ ms x M u t t' p.1 * z)
        + MC.aF ct m ρ ms x M u t t' p.1 * h := by ring
  rw [e, claim_block_deletion_blk_inv ct.b ct.A p.2 _ hb (block_deletion_prev_le ct ℓ p.2)
    hv _ _ η (by push_cast; exact hh) hz]

theorem phiFQ_shift0 (hb : 2 ≤ ct.b) (ε : (Fin q → Bool) → ℕ) (γ ℓ : ℝ) (p : MC.Cor N q × ℕ)
    (hv : p.2 ≤ ct.A) (z h : ℤ) (hdvd : (ct.b : ℤ) ^ p.2 ∣ h) :
    phiFQ ct m ρ ms x M u t t' ε γ ℓ p (z + h) = phiFQ ct m ρ ms x M u t t' ε γ ℓ p z := by
  unfold phiFQ
  have hQ : ((ct.Q : ℕ) : ℤ) = (ct.b : ℤ) ^ ct.A := by unfold Ctx.Q; push_cast; ring
  rw [hQ, claim_block_deletion_mod_mod ct.b ct.A p.2 hb hv,
    claim_block_deletion_mod_mod ct.b ct.A p.2 hb hv]
  obtain ⟨c, hc⟩ := hdvd
  have e : MC.mF ct m ρ ms x M u t t' p.1 + MC.aF ct m ρ ms x M u t t' p.1 * (z + h)
      = (MC.mF ct m ρ ms x M u t t' p.1 + MC.aF ct m ρ ms x M u t t' p.1 * z)
        + (ct.b : ℤ) ^ p.2 * (MC.aF ct m ρ ms x M u t t' p.1 * c) := by rw [hc]; ring
  rw [e, Int.add_mul_emod_self_left]

/-- `pass9Q`'s first test at the corner `c` (take `l = 1`). -/
theorem single_of_pass9Q (hb : 2 ≤ ct.b) {ℓ : ℝ} (hp : MCQ.pass9Q ct m ρ ms ℓ x M u t t')
    (c : MC.Cor N q) :
    ∀ n : ℤ, 1 ≤ |n| → |n| ≤ (ct.L ℓ : ℤ) ^ 100 → ∀ w ∈ C2.endpts ct ℓ,
      (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        H4.dist1 ((n : ℝ) * (MC.aF ct m ρ ms x M u t t' c : ℝ) / (ct.b : ℝ) ^ w) := by
  intro n hn1 hn2 w hw
  unfold MCQ.pass9Q at hp
  dsimp only at hp
  have hL : (1 : ℤ) ≤ (ct.L ℓ : ℤ) ^ 100 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ ct.L ℓ from Nat.one_le_pow _ _ (by omega)))
  exact (hp 1 n (by simp) (by simpa using hL) hn1 hn2 w hw c.1 c.2).1

end lemmasD

end MQ

def BGuardArcMCQ (b : ℕ) (q : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ϱ : ℝ, 0 < ϱ → ϱ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    ForPU b 2 pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q,
    ∀ x : ℤ, ∀ M : ℕ, ∀ u : Fin (cts ν).H → ℕ, ∀ t t' : Fin N → ℕ,
    MCQ.pass9Q (cts ν) m ρ ms ℓ x M u t t' →
    ∀ p ∈ MQ.delQ (cts ν) (N := N) (q := q) ℓ, p.2 ≠ C2.v0 (cts ν) ℓ → ∀ σ : ℤ,
      ((((Finset.range (cts ν).Y).filter (fun y : ℕ =>
          H4.dist1 (((MC.mF (cts ν) m ρ ms x M u t t' p.1
              + MC.aF (cts ν) m ρ ms x M u t t' p.1 * ((y : ℤ) + σ) : ℤ) : ℝ)
            / ((cts ν).b : ℝ) ^ block_deletion_prev (cts ν) ℓ p.2)
          ≤ ((cts ν).L ℓ : ℝ) ^ (-1 - ϱ) / 5 * ((cts ν).b : ℝ) ^ p.2
            / ((cts ν).b : ℝ) ^ block_deletion_prev (cts ν) ℓ p.2)).card : ℕ) : ℝ)
        ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (cts ν).Y))

set_option maxHeartbeats 2000000 in
/-- **PROVED** (`guard_arc_gen` at every corner, the single test from `pass9P`). -/
theorem bGuardArcMCQ_holds (b : ℕ) (hb : 2 ≤ b) (q : ℕ) :
    BGuardArcMCQ b q := by
  refine regimeQU_mono (regimeQU_and (bLYQUd_holds b hb 2 rfl) (bBmemQUd_holds b hb 2 rfl)) ?_
  rintro pr ⟨hLY, hBm⟩
  refine ⟨1, one_pos, fun ℓ hℓ hℓ1 Nmax ϱ hϱ hϱ' => ?_⟩
  obtain ⟨θ, hθ, HL0⟩ := hLY ℓ hℓ hℓ1.le
  refine ⟨min (θ * ϱ) (θ / 2), lt_min (by positivity) (by positivity), ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, HB⟩ := hBm P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  refine ⟨410, by norm_num, max νL νB, ?_⟩
  intro ν hν m ρ N hN ms x M u t t' hp p hpdel hpv0 σ
  obtain ⟨hLX, hYX, hLY', hl1⟩ := HL ν (le_trans (le_max_left _ _) hν)
  have hv0A := (HB ν (le_trans (le_max_right _ _) hν)).1
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hpE : p.2 ∈ C2.endpts ct ℓ := (Finset.mem_product.1 (Finset.mem_filter.1 hpdel).1).2
  exact guard_arc_genQ ct hb ℓ ϱ θ hϱ hθ hLX hYX hLY' hl1 hv0A _ _ p.2 hpE hpv0
    (MQ.single_of_pass9Q ct m ρ ms x M u t t' hb hp p.1) σ

/-- the family guard: the `y` where some deleted block moves under its step have power-small
density. -/
def BGuardMCQ (b : ℕ) (γ : ℝ) (D q : ℕ) : Prop :=
  RegimeQU 2 (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
    ∀ Nmax : ℕ, ∀ ϱ : ℝ, 0 < ϱ → ϱ < 1 / 10 → ∃ c : ℝ, 0 < c ∧
    ForPU b 2 pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
    ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, ∀ ε : (Fin q → Bool) → ℕ, ∀ N ≤ Nmax,
    ∀ ms : MSched (cts ν).H N q,
    ∀ x : ℤ, ∀ M : ℕ, ∀ u : Fin (cts ν).H → ℕ, ∀ t t' : Fin N → ℕ,
    MCQ.pass9Q (cts ν) m ρ ms ℓ x M u t t' →
    ∀ τ ∈ Fintype.piFinset (MQ.TQ (cts ν) m ρ ms x M u t t' ℓ ϱ D),
    ∀ τ' ∈ Fintype.piFinset (MQ.TQ (cts ν) m ρ ms x M u t t' ℓ ϱ D),
      ((((Finset.range (cts ν).Y).filter (fun y : ℕ =>
          ∃ p ∈ MQ.delQ (cts ν) (N := N) (q := q) ℓ,
          ∃ j, (MQ.stepsQ (cts ν) (N := N) (q := q) ℓ D).get j = some p ∧
          ∃ S : Fin (MQ.KQ (cts ν) (N := N) (q := q) ℓ D) → Bool, S j = false ∧
            MQ.phiFQ (cts ν) m ρ ms x M u t t' ε γ ℓ p
                ((y : ℤ) + (∑ i, if S i then (τ - τ') i else 0) + (τ - τ') j) ≠
              MQ.phiFQ (cts ν) m ρ ms x M u t t' ε γ ℓ p
                ((y : ℤ) + ∑ i, if S i then (τ - τ') i else 0))).card : ℕ) : ℝ)
        ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (cts ν).Y))

set_option maxHeartbeats 4000000 in
/-- **PROVED** (port of `bGuardU_holds`, corners `(path, label)`). -/
theorem bGuardMCQ_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) :
    BGuardMCQ b γ D q := by
  refine regimeQU_mono (regimeQU_and (bGuardArcMCQ_holds b hb q) (bKboundQUd_holds b hb 2 rfl)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HA⟩, hK⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ϱ hϱ hϱ' => ?_⟩
  obtain ⟨c, hc, HA0⟩ := HA ℓ hℓ hℓ' Nmax ϱ hϱ hϱ'
  obtain ⟨E0, HK0⟩ := hK ℓ hℓ
  set Kmax := 2 ^ Nmax * 2 ^ q * E0 + D + 2 with hKmax
  refine ⟨c, hc, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HA'⟩ := HA0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νK, HK'⟩ := HK0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨((2 ^ Nmax * 2 ^ q * E0 * 2 ^ Kmax : ℕ) : ℝ) * C, by positivity, max ν0 νK, ?_⟩
  intro ν hν m ρ ε N hN ms x M u t t' hp τ hτ τ' hτ'
  have harc := HA' ν (le_trans (le_max_left _ _) hν) m ρ N hN ms x M u t t' hp
  have hE0 := HK' ν (le_trans (le_max_right _ _) hν)
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hbct : 2 ≤ ct.b := hb
  set η : ℝ := (ct.L ℓ : ℝ) ^ (-1 - ϱ) / 5 with hη
  set I := ((MQ.delQ ct (N := N) (q := q) ℓ).filter (fun p => p.2 ≠ C2.v0 ct ℓ)) ×ˢ
    (Finset.univ : Finset (Fin (MQ.KQ ct (N := N) (q := q) ℓ D) → Bool)) with hI
  set Arc : (MC.Cor N q × ℕ) × (Fin (MQ.KQ ct (N := N) (q := q) ℓ D) → Bool) → Finset ℕ :=
    fun r => (Finset.range ct.Y).filter (fun y : ℕ =>
      H4.dist1 (((MC.mF ct m ρ ms x M u t t' r.1.1
          + MC.aF ct m ρ ms x M u t t' r.1.1
            * ((y : ℤ) + ∑ i, if r.2 i then (τ - τ') i else 0) : ℤ) : ℝ)
        / (ct.b : ℝ) ^ block_deletion_prev ct ℓ r.1.2)
      ≤ (ct.L ℓ : ℝ) ^ (-1 - ϱ) / 5 * (ct.b : ℝ) ^ r.1.2
        / (ct.b : ℝ) ^ block_deletion_prev ct ℓ r.1.2) with hArc
  have hArcC : ∀ r ∈ I, ((Arc r).card : ℝ) ≤ C * ((b : ℝ) ^ ν) ^ (-c) * ct.Y := by
    intro r hr
    obtain ⟨hr1, -⟩ := Finset.mem_product.1 hr
    obtain ⟨hpdel, hpv0⟩ := Finset.mem_filter.1 hr1
    exact harc r.1 hpdel hpv0 _
  have hdelc : (MQ.delQ ct (N := N) (q := q) ℓ).card ≤ 2 ^ Nmax * 2 ^ q * E0 := by
    unfold MQ.delQ
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) le_rfl) hE0
  have hcardI : (I.card : ℝ) ≤ ((2 ^ Nmax * 2 ^ q * E0 * 2 ^ Kmax : ℕ) : ℝ) := by
    have h1 : I.card ≤ (MQ.delQ ct (N := N) (q := q) ℓ).card *
        2 ^ (MQ.KQ ct (N := N) (q := q) ℓ D) := by
      rw [hI, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    have h3 : MQ.KQ ct (N := N) (q := q) ℓ D ≤ Kmax := by
      have := MQ.KQ_le ct (N := N) (q := q) ℓ D
      have h4 : 2 ^ N * 2 ^ q * (C2.endpts ct ℓ).card ≤ 2 ^ Nmax * 2 ^ q * E0 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) le_rfl) hE0
      omega
    have h5 : 2 ^ (MQ.KQ ct (N := N) (q := q) ℓ D) ≤ 2 ^ Kmax :=
      Nat.pow_le_pow_right (by norm_num) h3
    exact_mod_cast h1.trans (Nat.mul_le_mul hdelc h5)
  have hsub : ((Finset.range ct.Y).filter (fun y : ℕ =>
      ∃ p ∈ MQ.delQ ct (N := N) (q := q) ℓ,
      ∃ j, (MQ.stepsQ ct (N := N) (q := q) ℓ D).get j = some p ∧
      ∃ S : Fin (MQ.KQ ct (N := N) (q := q) ℓ D) → Bool, S j = false ∧
        MQ.phiFQ ct m ρ ms x M u t t' ε γ ℓ p
            ((y : ℤ) + (∑ i, if S i then (τ - τ') i else 0) + (τ - τ') j) ≠
          MQ.phiFQ ct m ρ ms x M u t t' ε γ ℓ p
            ((y : ℤ) + ∑ i, if S i then (τ - τ') i else 0))) ⊆ I.biUnion Arc := by
    intro y hy
    obtain ⟨hyY, p, hpdel, j, hj, S, hSj, hne⟩ := Finset.mem_filter.1 hy
    have hpE : p.2 ∈ C2.endpts ct ℓ := (Finset.mem_product.1 (Finset.mem_filter.1 hpdel).1).2
    have hpv : p.2 ≤ ct.A := block_deletion_endpts_le ct ℓ _ hpE
    have hτj : τ j ∈ MQ.TQ ct m ρ ms x M u t t' ℓ ϱ D j := Fintype.mem_piFinset.1 hτ j
    have hτ'j : τ' j ∈ MQ.TQ ct m ρ ms x M u t t' ℓ ϱ D j := Fintype.mem_piFinset.1 hτ' j
    have hTj : MQ.TQ ct m ρ ms x M u t t' ℓ ϱ D j =
        MQ.TstepQ ct m ρ ms x M u t t' ℓ ϱ (some p) := by
      unfold MQ.TQ; rw [hj]
    rw [hTj] at hτj hτ'j
    simp only [MQ.TstepQ] at hτj hτ'j
    by_cases h0 : p.2 = C2.v0 ct ℓ
    · exfalso
      rw [if_pos h0] at hτj hτ'j
      obtain ⟨n, hn, hnτ⟩ := Finset.mem_image.1 hτj
      obtain ⟨n', hn', hnτ'⟩ := Finset.mem_image.1 hτ'j
      have hd1 := (Finset.mem_filter.1 hn).2
      have hd2 := (Finset.mem_filter.1 hn').2
      apply hne
      refine MQ.phiFQ_shift0 ct m ρ ms x M u t t' hbct ε γ ℓ p hpv _ _ ?_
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
      refine MQ.phiFQ_shift ct m ρ ms x M u t t' hbct ε γ ℓ p hpv _ _ η ?_ hfar
      change H4.dist1 (_ * (((τ j - τ' j : ℤ)) : ℝ) / _) ≤ _
      have e : (MC.aF ct m ρ ms x M u t t' p.1 : ℝ) * (((τ j - τ' j : ℤ)) : ℝ)
          / (ct.b : ℝ) ^ p.2 = (MC.aF ct m ρ ms x M u t t' p.1 : ℝ) * (n : ℝ)
            / (ct.b : ℝ) ^ p.2 - (MC.aF ct m ρ ms x M u t t' p.1 : ℝ) * (n' : ℝ)
            / (ct.b : ℝ) ^ p.2 := by
        rw [← hnτ, ← hnτ']; push_cast; ring
      rw [e]
      refine (claim_block_deletion_dist1_sub _ _).trans ?_
      rw [hη]; linarith
  have hfin := Finset.card_le_card hsub
  have hbu := Finset.card_biUnion_le (s := I) (t := Arc)
  have hsum : (∑ r ∈ I, ((Arc r).card : ℝ)) ≤ I.card * (C * ((b : ℝ) ^ ν) ^ (-c) * ct.Y) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hArcC
  have hX0 : 0 ≤ C * ((b : ℝ) ^ ν) ^ (-c) * ct.Y := by positivity
  calc _ ≤ ((I.biUnion Arc).card : ℝ) := by exact_mod_cast hfin
    _ ≤ ∑ r ∈ I, ((Arc r).card : ℝ) := by exact_mod_cast hbu
    _ ≤ I.card * (C * ((b : ℝ) ^ ν) ^ (-c) * ct.Y) := hsum
    _ ≤ ((2 ^ Nmax * 2 ^ q * E0 * 2 ^ Kmax : ℕ) : ℝ) * (C * ((b : ℝ) ^ ν) ^ (-c) * ct.Y) :=
        mul_le_mul_of_nonneg_right hcardI hX0
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
/-- **`BDeleteMC` PROVED** (port of `bDeleteU_holds`: block factorization `MQ.F0FQ_eq`,
`claim_block_deletion_cube_prod`, pairing `claim_block_deletion_cube_cancel`, guard
`bGuardMC_holds`; `η` arbitrary). -/
theorem bDeleteMCQ_holds (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ) :
    BDeleteMCQ b γ D q := by
  refine regimeQU_mono (regimeQU_and (bGuardMCQ_holds b hb γ D q) (bBmemQUd_holds b hb 2 rfl)) ?_
  rintro pr ⟨⟨ℓ0, hℓ0, HG⟩, hBm⟩
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ϱ hϱ hϱ' => ?_⟩
  obtain ⟨c, hc, HG0⟩ := HG ℓ hℓ hℓ' Nmax ϱ hϱ hϱ'
  refine ⟨c, hc, 1, one_pos, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, ν0, HG'⟩ := HG0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νB, HB'⟩ := hBm P hPd hlead CP hCP ν1 bands hbands ℓ hℓ
  refine ⟨2 * C, by positivity, max ν0 νB, ?_⟩
  intro ν hν m ρ _ ε N hN ms hs x hx M hM u hu t ht t' ht' hp τ hτ τ' hτ'
  have hbad := HG' ν (le_trans (le_max_left _ _) hν) m ρ ε N hN ms x M u t t' hp τ hτ τ' hτ'
  have hBmem := (HB' ν (le_trans (le_max_right _ _) hν)).2
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hbct : 2 ≤ ct.b := hb
  have hφn : ∀ p z, ‖MQ.phiFQ ct m ρ ms x M u t t' ε γ ℓ p z‖ = 1 :=
    fun p z => MQ.norm_phiFQ ct m ρ ms x M u t t' ε γ ℓ p z
  have hsplit := MQ.F0FQ_eq ct m ρ ms x M u t t' hbct ε γ ℓ
  have hF0n : ∀ z, ‖MC.F0F ct m ρ ms x M u t t' ε γ z‖ ≤ 1 :=
    fun z => by rw [hsplit, norm_prod]; exact le_of_eq (Finset.prod_eq_one fun p _ => hφn p z)
  have hgn : ∀ z, ‖MQ.gQ ct m ρ ms x M u t t' ε γ ℓ z‖ ≤ 1 := fun z => by
    unfold MQ.gQ; rw [norm_prod]
    exact le_of_eq (Finset.prod_eq_one fun ι _ => hφn _ z)
  have key := claim_block_deletion_avg_close _ _ _
    (claim_block_deletion_cube_norm _ (τ - τ') _ hF0n)
    (claim_block_deletion_cube_norm _ (τ - τ') _ hgn) _ ?_ _ hbad (by positivity)
  · linarith
  intro y hyY hy
  have hfilt : ((Finset.univ : Finset (MC.Cor N q)) ×ˢ C2.endpts ct ℓ).filter
      (fun p => p.1.1 = (fun _ => false) ∧ p.2 = C2.B ct) =
      (Finset.univ : Finset (Fin q → Bool)).image
        (fun ι => (((fun _ => false), ι), C2.B ct)) := by
    ext ⟨⟨ω, ι⟩, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨ι, ⟨h1.symm, rfl⟩, h2.symm⟩
    · rintro ⟨ι', ⟨h1, rfl⟩, h2⟩; subst h1; subst h2; exact ⟨hBmem, rfl, rfl⟩
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin q → Bool)), ∀ a' ∈ (Finset.univ : Finset (Fin q → Bool)),
      ((((fun _ => false) : Fin N → Bool), a), C2.B ct) =
        ((((fun _ => false) : Fin N → Bool), a'), C2.B ct) → a = a' := by
    intro a _ a' _ h
    simpa using congrArg (fun p : MC.Cor N q × ℕ => p.1.2) h
  rw [show MC.F0F ct m ρ ms x M u t t' ε γ = fun z => _ from funext hsplit,
    claim_block_deletion_cube_prod, ← Finset.prod_filter_mul_prod_filter_not _
    (fun p => p.1.1 = (fun _ => false) ∧ p.2 = C2.B ct), hfilt, Finset.prod_image hinj]
  have hone : ∀ p ∈ ((Finset.univ : Finset (MC.Cor N q)) ×ˢ C2.endpts ct ℓ).filter
      (fun p => ¬ (p.1.1 = (fun _ => false) ∧ p.2 = C2.B ct)),
      claim_block_deletion_cube _ (τ - τ') (MQ.phiFQ ct m ρ ms x M u t t' ε γ ℓ p) y = 1 := by
    intro p hpdel
    have hpdel' : p ∈ MQ.delQ ct (N := N) (q := q) ℓ := by
      unfold MQ.delQ; convert hpdel
    have hmem : some p ∈ MQ.stepsQ ct (N := N) (q := q) ℓ D := by
      unfold MQ.stepsQ
      exact List.mem_append_left _ (List.mem_map.2 ⟨p, Finset.mem_toList.2 hpdel', rfl⟩)
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 hmem
    refine claim_block_deletion_cube_cancel _ (τ - τ') _ (hφn p) j y fun S hS => ?_
    by_contra hne
    exact hy (Finset.mem_filter.2 ⟨Finset.mem_range.2 hyY, p, hpdel', j, hj, S, hS, hne⟩)
  rw [Finset.prod_eq_one hone, mul_one]
  unfold MQ.gQ
  rw [claim_block_deletion_cube_prod]

/-- **PROVED**: `BlockDelMCQ` from the two remaining d = 2 §8 family nodes. -/
theorem blockDelMCQ_of_two (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (D q : ℕ)
    (hUni : BUniformMCQ b γ D q) (hDen : BDensityMCQ b D q) : BlockDelMCQ b hb γ D q :=
  blockDelMCQ_of_parts b hb γ D q (bDeleteMCQ_holds b hb γ D q) hUni hDen

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.guard_arc_genQ
#print axioms H4P.HL.UR.DC.IntMCQD2.MQ.F0FQ_eq
#print axioms H4P.HL.UR.DC.IntMCQD2.bGuardArcMCQ_holds
#print axioms H4P.HL.UR.DC.IntMCQD2.bGuardMCQ_holds
#print axioms H4P.HL.UR.DC.IntMCQD2.bDeleteMCQ_holds
#print axioms H4P.HL.UR.DC.IntMCQD2.blockDelMCQ_of_two
