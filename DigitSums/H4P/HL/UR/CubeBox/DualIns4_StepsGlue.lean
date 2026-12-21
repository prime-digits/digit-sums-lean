import DigitSums.H4P.HL.UR.CubeBox.DualIns4_T9Glue
import DigitSums.H4.IntPQC_block_deletion

/-!
# Q13078 step A (part 1): glued step list and the glued draw-set cardinality

`delG`: deleted blocks = all `(corner, endpoint)` except the RETAINED glued ones `(ω, B)` with
`a ω = a 0` (for the `(N+r)`-cube these are the `2^r` corners `(0, ω')`).  `stepsG`, `KG`, `TG`
are `IntQ.block_deletion_steps/K` and `claimPQ_block_deletion_T` over `delG`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQ

open H4.Int H4.IntP

noncomputable section

def claimPQ_block_deletion_delG (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ : ℝ) :
    Finset ((Fin N → Bool) × ℕ) :=
  ((Finset.univ : Finset (Fin N → Bool)) ×ˢ (IntQ.C2.endpts ct) ℓ).filter
    (fun p => ¬ (claimPQ_block_deletion_a ct sp p.1 = claimPQ_block_deletion_a ct sp (fun _ => false)
      ∧ p.2 = (IntQ.C2.B ct)))

def claimPQ_block_deletion_stepsG (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ : ℝ)
    (D : ℕ) : List (Option ((Fin N → Bool) × ℕ)) :=
  ((claimPQ_block_deletion_delG ct sp ℓ).toList.map some) ++ List.replicate (D + 2) none

def claimPQ_block_deletion_KG (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ : ℝ)
    (D : ℕ) : ℕ := (claimPQ_block_deletion_stepsG ct sp ℓ D).length

def claimPQ_block_deletion_TG (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ : ℝ)
    (D : ℕ) : Fin (claimPQ_block_deletion_KG ct sp ℓ D) → Finset ℤ :=
  fun i => claimPQ_block_deletion_Tstep ct sp ℓ ρ ((claimPQ_block_deletion_stepsG ct sp ℓ D).get i)

def claimPQ_block_deletion_πG (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ : ℝ)
    (D : ℕ) : Fin (claimPQ_block_deletion_KG ct sp ℓ D) → ℤ → ℝ :=
  fun i τ => if τ ∈ claimPQ_block_deletion_TG ct sp ℓ ρ D i then
    ((claimPQ_block_deletion_TG ct sp ℓ ρ D i).card : ℝ)⁻¹ else 0

/-- every glued-list step is an endpoint block that is not a retained glued block. -/
theorem claimPQ_block_deletion_stepsG_mem (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N)
    (ℓ : ℝ) (D : ℕ) (i : Fin (claimPQ_block_deletion_KG ct sp ℓ D)) (p : (Fin N → Bool) × ℕ)
    (hcase : (claimPQ_block_deletion_stepsG ct sp ℓ D).get i = some p) :
    p.2 ∈ (IntQ.C2.endpts ct) ℓ ∧
      ¬ (claimPQ_block_deletion_a ct sp p.1 = claimPQ_block_deletion_a ct sp (fun _ => false)
        ∧ p.2 = (IntQ.C2.B ct)) := by
  have hmem : some p ∈ claimPQ_block_deletion_stepsG ct sp ℓ D := List.mem_iff_get.2 ⟨i, hcase⟩
  unfold claimPQ_block_deletion_stepsG at hmem
  rcases List.mem_append.1 hmem with h | h
  · obtain ⟨q, hq, hqp⟩ := List.mem_map.1 h
    rw [Option.some_inj] at hqp; rw [← hqp]
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_toList.1 hq)
    exact ⟨(Finset.mem_product.1 h1).2, h2⟩
  · exact absurd (List.eq_of_mem_replicate h) (by simp)

theorem claimPQ_block_deletion_KG_le (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ : ℝ)
    (D : ℕ) : claimPQ_block_deletion_KG ct sp ℓ D ≤ 2 ^ N * ((IntQ.C2.endpts ct) ℓ).card + D + 2 := by
  unfold claimPQ_block_deletion_KG claimPQ_block_deletion_stepsG claimPQ_block_deletion_delG
  simp only [List.length_append, List.length_map, Finset.length_toList, List.length_replicate]
  have h1 := Finset.card_filter_le ((Finset.univ : Finset (Fin N → Bool)) ×ˢ (IntQ.C2.endpts ct) ℓ)
    (fun p => ¬ (claimPQ_block_deletion_a ct sp p.1 = claimPQ_block_deletion_a ct sp (fun _ => false)
      ∧ p.2 = (IntQ.C2.B ct)))
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at h1
  omega

theorem claimPQ_block_deletion_πG_nonneg (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N)
    (ℓ ρ : ℝ) (D : ℕ) (i) (τ : ℤ) : 0 ≤ claimPQ_block_deletion_πG ct sp ℓ ρ D i τ := by
  unfold claimPQ_block_deletion_πG; split_ifs <;> positivity

theorem claimPQ_block_deletion_πG_sum (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N)
    (ℓ ρ : ℝ) (D : ℕ) (hJ : 1 ≤ ct.J) (i) :
    ∑ τ ∈ claimPQ_block_deletion_TG ct sp ℓ ρ D i,
      claimPQ_block_deletion_πG ct sp ℓ ρ D i τ = 1 := by
  have hne : (0 : ℤ) ∈ claimPQ_block_deletion_TG ct sp ℓ ρ D i :=
    claimPQ_block_deletion_Tstep_zero ct sp ℓ ρ hJ _
  have hc : ((claimPQ_block_deletion_TG ct sp ℓ ρ D i).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨0, hne⟩).ne'
  unfold claimPQ_block_deletion_πG
  rw [Finset.sum_congr rfl (fun τ hτ => if_pos hτ), Finset.sum_const, nsmul_eq_mul,
    mul_inv_cancel₀ hc]

/-- (PROVED) the restricted draw set at one scale has `≥ εJ` elements. -/
theorem claimPQ_block_deletion_card_glue (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ : ℝ) (D : ℕ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 10)
    (hY : (2 : ℝ) ^ 160 ≤ (ct.Y : ℝ)) (hL3 : (3 : ℝ) ≤ (ct.L ℓ : ℝ))
    (hLY : (ct.L ℓ : ℝ) ≤ (ct.Y : ℝ) ^ (1 / 100 : ℝ))
    (i : Fin (claimPQ_block_deletion_KG ct sp ℓ D)) (p : (Fin N → Bool) × ℕ)
    (hcase : (claimPQ_block_deletion_stepsG ct sp ℓ D).get i = some p) (hv0 : p.2 ≠ (IntQ.C2.v0 ct) ℓ)
    (htest : ∀ h : ℕ, 1 ≤ h → h ≤ ct.L ℓ ^ 100 → (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      dist1 ((h : ℝ) * ((claimPQ_block_deletion_a ct sp p.1 : ℝ) / (ct.b : ℝ) ^ p.2))) :
    (ct.L ℓ : ℝ) ^ (-1 - ρ) / 10 * ct.J ≤ (claimPQ_block_deletion_TG ct sp ℓ ρ D i).card := by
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
  have hTi : claimPQ_block_deletion_TG ct sp ℓ ρ D i =
      ((Finset.range ct.J).filter (fun τ : ℕ =>
        dist1 ((claimPQ_block_deletion_a ct sp p.1 : ℝ) * τ / (ct.b : ℝ) ^ p.2)
          ≤ (ct.L ℓ : ℝ) ^ (-1 - ρ) / 10)).image (fun τ : ℕ => (τ : ℤ)) := by
    unfold claimPQ_block_deletion_TG; rw [hcase]
    simp only [claimPQ_block_deletion_Tstep, if_neg hv0]
  have hinj : Function.Injective (fun τ : ℕ => (τ : ℤ)) := Nat.cast_injective
  have hδ0 : (0 : ℝ) < (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have : (0 : ℝ) < ct.Y := lt_of_lt_of_le (by positivity) hY
    positivity
  have hlow := claim_block_deletion_ET_lower ct.J ξ 0 (-ε) (2 * ε) (by positivity) (by linarith)
    (ct.L ℓ ^ 100) _ hδ0 htest
  have hrc : (DigitSums.ErdosTuran.rcount (fun t : Fin ct.J => (t : ℝ) * ξ + 0) (-ε) (2 * ε) : ℝ) ≤
      (claimPQ_block_deletion_TG ct sp ℓ ρ D i).card := by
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

theorem claimPQ_block_deletion_step_bottom_G (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ ρ : ℝ) (D : ℕ) (hℓ0 : 0 < ℓ)
    (hℓ : ℓ ≤ 1 / 100) (hρ : 0 < ρ) (hY16 : (2 : ℝ) ^ 16 ≤ (ct.Y : ℝ)) (hl1 : 1 ≤ ct.lexp ℓ)
    (hBE : (IntQ.C2.B ct) ∈ (IntQ.C2.endpts ct) ℓ) (hp : claimPQ_block_deletion_T9glue ct ℓ sp)
    (i : Fin (claimPQ_block_deletion_KG ct sp ℓ D)) (p : (Fin N → Bool) × ℕ)
    (hcase : (claimPQ_block_deletion_stepsG ct sp ℓ D).get i = some p) (h0 : p.2 = (IntQ.C2.v0 ct) ℓ)
    (k : ZMod (ct.b ^ ct.lexp ℓ)) :
    ∑ a ∈ claimPQ_block_deletion_TG ct sp ℓ ρ D i,
      ∑ a' ∈ claimPQ_block_deletion_TG ct sp ℓ ρ D i,
        claimPQ_block_deletion_πG ct sp ℓ ρ D i a *
          claimPQ_block_deletion_πG ct sp ℓ ρ D i a' *
          (if (((⌊(ct.b : ℝ) ^ ct.lexp ℓ * ((claimPQ_block_deletion_a ct sp
              (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / (ct.b : ℝ) ^ (IntQ.C2.B ct))⌋ : ℤ) :
                ZMod (ct.b ^ ct.lexp ℓ)) = k) then 1 else 0)
      ≤ (9 + 34 * ct.b) * (ct.L ℓ : ℝ) ^ ρ / (ct.L ℓ : ℝ) := by
  have hT : claimPQ_block_deletion_TG ct sp ℓ ρ D i = claimPQ_block_deletion_Tstep ct sp ℓ ρ (some p) := by
    unfold claimPQ_block_deletion_TG; rw [hcase]
  have hπ : ∀ τ, claimPQ_block_deletion_πG ct sp ℓ ρ D i τ = claimPQ_block_deletion_πs ct sp ℓ ρ (some p) τ := by
    intro τ; unfold claimPQ_block_deletion_πG claimPQ_block_deletion_πs; rw [hT]
  simp_rw [hT, hπ]
  exact claimPQ_block_deletion_step_bottom_glue ct hb sp ℓ ρ hℓ0 hℓ hρ hY16 hl1 hBE hp p h0 k


/-- (d2-card) PROVED (via `claimPQ_block_deletion_card_glue`): for a restricted step the draw set has `≥ εJ` elements (`ε = L^{-1-ρ}/10`;
lower half of `erdos_turan_AP` for `a_ω τ/b^v`, `τ < J`, with the first test of (9) at `v`; errors
absorbed by `J ≥ √Y/2`, `L ≤ Y^ℓ`). -/
theorem claimPQ_block_deletion_restricted_card_G (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9glue (cts ν K) ℓ sp →
    ∀ i : Fin (claimPQ_block_deletion_KG (cts ν K) sp ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claimPQ_block_deletion_stepsG (cts ν K) sp ℓ D).get i = some p → p.2 ≠ (IntQ.C2.v0 (cts ν K)) ℓ →
      ((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J ≤ (claimPQ_block_deletion_TG (cts ν K) sp ℓ ρ D i).card)) := by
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
  have hvE : p.2 ∈ (IntQ.C2.endpts (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) ℓ :=
    (claimPQ_block_deletion_stepsG_mem _ sp ℓ D i p hcase).1
  have hLc1 : (1 : ℤ) ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℤ) ^ 100 :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (show 0 < b by omega))
  refine claimPQ_block_deletion_card_glue (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D hρ hρ' hY hL3 hLYl i p hcase hv0 ?_
  intro h h1 h2
  have h9 := (hp 1 (h : ℤ) (by norm_num) (by simpa using hLc1) (by simp; omega)
    (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2) p.2 hvE p.1).1
  rw [Int.cast_natCast] at h9
  rw [← mul_div_assoc]; exact h9

/-- (d2-lower) PROVED from `claimPQ_block_deletion_restricted_card_G` and
`claimPQ_block_deletion_restricted_err`. -/
theorem claimPQ_block_deletion_restricted_lower_G (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9glue (cts ν K) ℓ sp →
    ∀ i : Fin (claimPQ_block_deletion_KG (cts ν K) sp ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claimPQ_block_deletion_stepsG (cts ν K) sp ℓ D).get i = some p → p.2 ≠ (IntQ.C2.v0 (cts ν K)) ℓ →
      ((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J ≤ (claimPQ_block_deletion_TG (cts ν K) sp ℓ ρ D i).card ∧
      8 / ((cts ν K).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν K).L ℓ : ℝ) ^ ρ * (((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J) / ((cts ν K).L ℓ : ℝ))) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_block_deletion_restricted_card_G b hb P hd hlead γ hγ D ue hue)
    (claimPQ_block_deletion_restricted_err b hb P hd ue hue)) ?_
  rintro pr ⟨hS, hE⟩ ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HS⟩ := hS ν1 bands hbands
  refine ⟨min ℓ0 (1 / 100), lt_min hℓ0 (by norm_num), fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨ν0, HS'⟩ := HS ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax ρ hρ hρ'
  obtain ⟨ν2, HE⟩ := hE ν1 bands hbands ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  refine ⟨max ν0 ν2, fun ν hν K hK N hN sp hp i p hcase hv0 => ?_⟩
  exact ⟨HS' ν (le_trans (le_max_left _ _) hν) K hK N hN sp hp i p hcase hv0,
    HE ν (le_trans (le_max_right _ _) hν) K hK ρ⟩

/-- (d2-sizes) PROVED from `claimPQ_block_deletion_restricted_lower_G` and
`claimPQ_block_deletion_restricted_basic`. -/
theorem claimPQ_block_deletion_restricted_sizes_G (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9glue (cts ν K) ℓ sp →
    ∀ i : Fin (claimPQ_block_deletion_KG (cts ν K) sp ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claimPQ_block_deletion_stepsG (cts ν K) sp ℓ D).get i = some p → p.2 ≠ (IntQ.C2.v0 (cts ν K)) ℓ →
      3 ≤ (cts ν K).L ℓ ∧ 1 ≤ (cts ν K).Y ∧
      ((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J ≤ (claimPQ_block_deletion_TG (cts ν K) sp ℓ ρ D i).card ∧
      8 / ((cts ν K).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν K).L ℓ : ℝ) ^ ρ * (((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J) / ((cts ν K).L ℓ : ℝ))) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_block_deletion_restricted_lower_G b hb P hd hlead γ hγ D ue hue)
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

/-- (d2-inputs) PROVED from `claimPQ_block_deletion_restricted_sizes_G`,
`claimPQ_block_deletion_restricted_struct` and `claimPQ_block_deletion_restricted_tests_glue`. -/
theorem claimPQ_block_deletion_restricted_inputs_G (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9glue (cts ν K) ℓ sp →
    ∀ i : Fin (claimPQ_block_deletion_KG (cts ν K) sp ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claimPQ_block_deletion_stepsG (cts ν K) sp ℓ D).get i = some p → p.2 ≠ (IntQ.C2.v0 (cts ν K)) ℓ →
      3 ≤ (cts ν K).L ℓ ∧ 1 ≤ (cts ν K).Y ∧
      ((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J ≤ (claimPQ_block_deletion_TG (cts ν K) sp ℓ ρ D i).card ∧
      8 / ((cts ν K).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        ((cts ν K).L ℓ : ℝ) ^ ρ * (((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10 * (cts ν K).J) / ((cts ν K).L ℓ : ℝ) ∧
      ∃ Ex : Finset (ℤ × ℤ), (1 + Ex.card : ℝ) ≤ 7 * ((cts ν K).L ℓ : ℝ) ^ ρ ∧
        ∀ h₁ h₂ : ℤ, |h₁| ≤ (⌊1 / (6 * (((cts ν K).L ℓ : ℝ) ^ (-1 - ρ) / 10))⌋₊ : ℤ) →
          |h₂| ≤ (⌊1 / (3 * (1 / ((cts ν K).L ℓ : ℝ)))⌋₊ : ℤ) → (h₁, h₂) ≠ (0, 0) → (h₁, h₂) ∉ Ex →
          ((cts ν K).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
            dist1 (h₁ * ((claimPQ_block_deletion_a (cts ν K) sp p.1 : ℝ) / ((cts ν K).b : ℝ) ^ p.2)
              + h₂ * ((claimPQ_block_deletion_a (cts ν K) sp (fun _ => false) : ℝ)
                / ((cts ν K).b : ℝ) ^ (IntQ.C2.B (cts ν K)))))) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_block_deletion_restricted_sizes_G b hb P hd hlead γ hγ D ue hue)
    (claimPQ_block_deletion_restricted_struct b hb P hd ue hue)) ?_
  rintro pr ⟨hS, hT⟩ ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HS⟩ := hS ν1 bands hbands
  refine ⟨min ℓ0 (1 / 100), lt_min hℓ0 (by norm_num), fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨ν0, HS'⟩ := HS ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_left _ _)) Nmax ρ hρ hρ'
  obtain ⟨ν2, HT⟩ := hT ν1 bands hbands ℓ hℓ (lt_of_lt_of_le hℓ' (min_le_right _ _)).le
  refine ⟨max ν0 ν2, fun ν hν K hK N hN sp hp i p hcase hv0 => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := HS' ν (le_trans (le_max_left _ _) hν) K hK N hN sp hp i p hcase hv0
  obtain ⟨h5, h6, h7, h8⟩ := HT ν (le_trans (le_max_right _ _) hν) K hK
  exact ⟨h1, h2, h3, h4, claimPQ_block_deletion_restricted_tests_glue _ hb sp ℓ ρ hρ hρ' h5 h6 h7 h8
    hp p (claimPQ_block_deletion_stepsG_mem _ sp ℓ D i p hcase).1
    (claimPQ_block_deletion_stepsG_mem _ sp ℓ D i p hcase).2 hv0⟩

open scoped Classical in
/-- (d2-restricted count) PROVED from `claim_block_deletion_fejer2` and
`claimPQ_block_deletion_restricted_inputs_G`: for a restricted step of block `(ω, v)`, `v ≠ v0`, and every
shift `c`, at most a fraction `2017 L^ρ / L` of the restricted draws `a` have `a_0 a / U mod 1` in the
arc `[c, c + 1/L)`. -/
theorem claimPQ_block_deletion_restricted_count_G (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9glue (cts ν K) ℓ sp →
    ∀ i : Fin (claimPQ_block_deletion_KG (cts ν K) sp ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claimPQ_block_deletion_stepsG (cts ν K) sp ℓ D).get i = some p → p.2 ≠ (IntQ.C2.v0 (cts ν K)) ℓ →
      ∀ c : ℝ,
      ((((claimPQ_block_deletion_TG (cts ν K) sp ℓ ρ D i).filter (fun a : ℤ =>
          Int.fract ((claimPQ_block_deletion_a (cts ν K) sp (fun _ => false) : ℝ) * (a : ℝ)
            / ((cts ν K).b : ℝ) ^ (IntQ.C2.B (cts ν K)) - c) < 1 / ((b ^ (cts ν K).lexp ℓ : ℕ) : ℝ))).card : ℕ) : ℝ)
        ≤ C * ((cts ν K).L ℓ : ℝ) ^ ρ / ((cts ν K).L ℓ : ℝ) *
            (claimPQ_block_deletion_TG (cts ν K) sp ℓ ρ D i).card)) := by
  refine pregimeQ_mono (claimPQ_block_deletion_restricted_inputs_G b hb P hd hlead γ hγ D ue hue) ?_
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
  have hTi : claimPQ_block_deletion_TG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i =
      ((Finset.range (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J).filter (fun τ : ℕ =>
        dist1 ((claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp p.1 : ℝ) * τ / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ p.2)
          ≤ ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) ^ (-1 - ρ) / 10)).image (fun τ : ℕ => (τ : ℤ)) := by
    unfold claimPQ_block_deletion_TG; rw [hcase]
    simp only [claimPQ_block_deletion_Tstep, if_neg hv0]
  have hinj : Function.Injective (fun τ : ℕ => (τ : ℤ)) := Nat.cast_injective
  have hcount : (((claimPQ_block_deletion_TG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i).filter (fun a : ℤ =>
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
  have hT : ε * (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J ≤ ((claimPQ_block_deletion_TG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i).card : ℝ) := hTlow
  have hfac : 0 ≤ Lr ^ ρ / Lr := by positivity
  calc _ ≤ 2016 * Lr ^ ρ * (ε * (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J) / Lr + Lr ^ ρ * (ε * (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J) / Lr := add_le_add hmain hasy
    _ = 2017 * (Lr ^ ρ / Lr) * (ε * (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J) := by ring
    _ ≤ 2017 * (Lr ^ ρ / Lr) * ((claimPQ_block_deletion_TG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i).card : ℝ) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ = _ := by ring


/-- (d2-restricted) PROVED from `claimPQ_block_deletion_restricted_count_G` and
`claim_block_deletion_avg_count`: for a restricted step the difference `t - t'` of two independent
draws puts mass `≤ C L^ρ / L` on each residue of `⌊L a_0 (t - t')/U⌋ mod L`. -/
theorem claimPQ_block_deletion_step_drawn_G (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9glue (cts ν K) ℓ sp →
    ∀ i : Fin (claimPQ_block_deletion_KG (cts ν K) sp ℓ D), ∀ p : (Fin N → Bool) × ℕ,
      (claimPQ_block_deletion_stepsG (cts ν K) sp ℓ D).get i = some p → p.2 ≠ (IntQ.C2.v0 (cts ν K)) ℓ →
      ∀ k : ZMod (b ^ (cts ν K).lexp ℓ),
      ∑ a ∈ claimPQ_block_deletion_TG (cts ν K) sp ℓ ρ D i,
        ∑ a' ∈ claimPQ_block_deletion_TG (cts ν K) sp ℓ ρ D i,
          claimPQ_block_deletion_πG (cts ν K) sp ℓ ρ D i a *
            claimPQ_block_deletion_πG (cts ν K) sp ℓ ρ D i a' *
            (if (((⌊(b : ℝ) ^ (cts ν K).lexp ℓ * ((claimPQ_block_deletion_a (cts ν K) sp
                (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((cts ν K).b : ℝ) ^ (IntQ.C2.B (cts ν K)))⌋ : ℤ) :
                  ZMod (b ^ (cts ν K).lexp ℓ)) = k) then 1 else 0)
        ≤ C * ((cts ν K).L ℓ : ℝ) ^ ρ / ((cts ν K).L ℓ : ℝ))) := by
  refine pregimeQ_mono (claimPQ_block_deletion_restricted_count_G b hb P hd hlead γ hγ D ue hue) ?_
  rintro pr hR ν1 bands hbands
  obtain ⟨ℓ0, hℓ0, HR⟩ := hR ν1 bands hbands
  refine ⟨ℓ0, hℓ0, fun ℓ hℓ hℓ' Nmax ρ hρ hρ' => ?_⟩
  obtain ⟨C, hC, ν0, HR'⟩ := HR ℓ hℓ hℓ' Nmax ρ hρ hρ'
  refine ⟨C, hC, ν0, fun ν hν K hK N hN sp hp i p hcase hv0 k => ?_⟩
  have hcnt := HR' ν hν K hK N hN sp hp i p hcase hv0
  have hL1 : 1 ≤ b ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ := Nat.one_le_pow _ _ (by omega)
  have hLr : (0 : ℝ) < ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ : ℝ) := by exact_mod_cast (show 0 < (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).L ℓ from hL1)
  refine claim_block_deletion_avg_count _ _ (fun a ha => by
    unfold claimPQ_block_deletion_πG; rw [if_pos ha]) _ (fun a a' => by split_ifs <;> norm_num)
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


/-- (d2-step) PROVED from `claimPQ_block_deletion_step_drawn_G` (restricted steps),
`claimPQ_block_deletion_step_bottom_G` (bottom steps) and `claim_block_deletion_step_free`
(unrestricted steps; Erdős–Turán with the tests of (9) at `B`). -/
theorem claimPQ_block_deletion_step_density_G (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9glue (cts ν K) ℓ sp →
    ∀ i : Fin (claimPQ_block_deletion_KG (cts ν K) sp ℓ D), ∀ k : ZMod (b ^ (cts ν K).lexp ℓ),
      ∑ a ∈ claimPQ_block_deletion_TG (cts ν K) sp ℓ ρ D i,
        ∑ a' ∈ claimPQ_block_deletion_TG (cts ν K) sp ℓ ρ D i,
          claimPQ_block_deletion_πG (cts ν K) sp ℓ ρ D i a *
            claimPQ_block_deletion_πG (cts ν K) sp ℓ ρ D i a' *
            (if (((⌊(b : ℝ) ^ (cts ν K).lexp ℓ * ((claimPQ_block_deletion_a (cts ν K) sp
                (fun _ => false) : ℝ) * ((a - a' : ℤ) : ℝ) / ((cts ν K).b : ℝ) ^ (IntQ.C2.B (cts ν K)))⌋ : ℤ) :
                  ZMod (b ^ (cts ν K).lexp ℓ)) = k) then 1 else 0)
        ≤ C * ((cts ν K).L ℓ : ℝ) ^ ρ / ((cts ν K).L ℓ : ℝ))) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_block_deletion_step_drawn_G b hb P hd hlead γ hγ D ue hue)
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
  rcases hcase : (claimPQ_block_deletion_stepsG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D).get i with _ | p
  · -- the unrestricted step
    obtain ⟨hLX, hYX, hLYr, hl1⟩ := HL ν hνL K hK
    have hBE := (HB ν hνB K hK).2
    have hY16 : (16 : ℝ) ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := le_trans (by norm_num) (le_trans (H4 ν hν4) hYX)
    have hY0 : (0 : ℝ) < (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := by linarith
    have hY1 : (1 : ℝ) ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := by linarith
    have hJ1 : 1 ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J := by
      have : 1 ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y := by exact_mod_cast hY1
      exact Nat.sqrt_pos.2 (by omega)
    have hTi : claimPQ_block_deletion_TG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i =
        (Finset.range (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ)) := by
      unfold claimPQ_block_deletion_TG; rw [hcase]; rfl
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
    have hsum_eq : ∑ a ∈ claimPQ_block_deletion_TG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i,
        ∑ a' ∈ claimPQ_block_deletion_TG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i,
          claimPQ_block_deletion_πG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a *
            claimPQ_block_deletion_πG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a' *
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
      have hπa : claimPQ_block_deletion_πG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a =
          (((Finset.range (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ := by
        unfold claimPQ_block_deletion_πG; rw [hTi, if_pos ha]
      have hπa' : claimPQ_block_deletion_πG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a' =
          (((Finset.range (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).J).image (fun τ : ℕ => (τ : ℤ))).card : ℝ)⁻¹ := by
        unfold claimPQ_block_deletion_πG; rw [hTi, if_pos ha']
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
      refine (claimPQ_block_deletion_step_bottom_G (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) hb sp ℓ ρ D hℓ hℓs hρ hY16 hl1 hBE hp
        i p hcase h0 k).trans ?_
      rw [mul_div_assoc, mul_div_assoc]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (by positivity)
      show (9 + 34 * (b : ℝ)) ≤ 27 + 34 * (b : ℝ)
      linarith
    · -- restricted steps
      refine (HS' ν hν2 K hK N hN sp hp i p hcase h0 k).trans ?_
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- (d2) PROVED from `claimPQ_block_deletion_step_density_G` (factorization over the independent steps,
`claim_block_deletion_E_prod`) and `claimPQ_block_deletion_Kbound`: INT §8 ¶3 "The integer directions
jointly have density `O_{K'}(L^{K'ρ})` relative to uniform." -/
theorem claimPQ_block_deletion_density_G (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9glue (cts ν K) ℓ sp →
    ∀ n : Fin (claimPQ_block_deletion_KG (cts ν K) sp ℓ D) → ZMod (b ^ (cts ν K).lexp ℓ),
      claim_block_deletion_E (claimPQ_block_deletion_TG (cts ν K) sp ℓ ρ D)
          (claimPQ_block_deletion_πG (cts ν K) sp ℓ ρ D)
          (fun h => if claim_block_deletion_nvec b ((cts ν K).lexp ℓ) _
              (claimPQ_block_deletion_alpha (cts ν K) sp h) = n then 1 else 0)
        ≤ C * ((cts ν K).L ℓ : ℝ) ^ ((claimPQ_block_deletion_KG (cts ν K) sp ℓ D : ℝ) * ρ) *
            ((b ^ (cts ν K).lexp ℓ : ℕ) : ℝ)⁻¹ ^ (claimPQ_block_deletion_KG (cts ν K) sp ℓ D))) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_block_deletion_step_density_G b hb P hd hlead γ hγ D ue hue)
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
  have hKle : claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D ≤ Kmax := by
    have h4 : 2 ^ N * ((IntQ.C2.endpts (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) ℓ).card ≤ 2 ^ Nmax * E0 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    calc claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D
        ≤ 2 ^ N * ((IntQ.C2.endpts (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) ℓ).card + D + 2 :=
          claimPQ_block_deletion_KG_le (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D
      _ ≤ 2 ^ Nmax * E0 + D + 2 := by omega
      _ = Kmax := hKmax.symm
  -- the indicator of the direction vector is a product of one-coordinate indicators
  obtain ⟨F, hF⟩ : ∃ F : Fin (claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D) → ℤ → ℝ, F = fun i (c : ℤ) =>
      if (((⌊(b : ℝ) ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ * ((claimPQ_block_deletion_a (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp (fun _ => false) : ℝ)
        * ((c : ℤ) : ℝ) / ((⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).b : ℝ) ^ (IntQ.C2.B (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)))⌋ : ℤ) : ZMod (b ^ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).lexp ℓ)) = n i) then (1 : ℝ) else 0 :=
    ⟨_, rfl⟩
  have hind : (fun h : Fin (claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D) → ℤ =>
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
  have hfac : ∀ i : Fin (claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D), ∑ a ∈ claimPQ_block_deletion_TG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i,
      ∑ a' ∈ claimPQ_block_deletion_TG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i,
        claimPQ_block_deletion_πG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a *
          claimPQ_block_deletion_πG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a' * F i (a - a')
        ≤ max C0 1 * (Lr ^ ρ / Lr) := by
    intro i
    rw [hF]
    refine (hstep i (n i)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hnn : ∀ i : Fin (claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D), 0 ≤ ∑ a ∈ claimPQ_block_deletion_TG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i,
      ∑ a' ∈ claimPQ_block_deletion_TG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i,
        claimPQ_block_deletion_πG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a *
          claimPQ_block_deletion_πG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D i a' * F i (a - a') := by
    intro i
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun a' _ => ?_
    refine mul_nonneg (mul_nonneg (claimPQ_block_deletion_πG_nonneg _ _ _ _ _ _ _)
      (claimPQ_block_deletion_πG_nonneg _ _ _ _ _ _ _)) ?_
    rw [hF]; simp only; split_ifs <;> norm_num
  have hpowL : (Lr ^ ρ) ^ (claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D) = Lr ^ (((claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D) : ℝ) * ρ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, mul_comm]
  calc _ ≤ ∏ _i : Fin (claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D), max C0 1 * (Lr ^ ρ / Lr) :=
        Finset.prod_le_prod₀ (fun i _ => hnn i) (fun i _ => hfac i)
    _ = (max C0 1) ^ (claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D) * (Lr ^ (((claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D) : ℝ) * ρ) * (Lr⁻¹) ^ (claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, div_eq_mul_inv, mul_pow,
          hpowL]
    _ ≤ (max C0 1) ^ Kmax * (Lr ^ (((claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D) : ℝ) * ρ) * (Lr⁻¹) ^ (claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 hKle) (by positivity)
    _ = _ := by
        rw [hLr]; unfold Ctx.L; push_cast; ring

theorem claimPQ_block_deletion_KG_ge (ct : Ctx) {N : ℕ} (sp : claimPQ_block_deletion_Smp N) (ℓ : ℝ)
    (D : ℕ) : D + 2 ≤ claimPQ_block_deletion_KG ct sp ℓ D := by
  unfold claimPQ_block_deletion_KG claimPQ_block_deletion_stepsG
  simp


open scoped Classical in
/-- (a) guard arc count, SORRY (the analytic content of the guard, INT §8 ¶2): for a deleted block
`(ω, v)` other than the bottom one and any vertex offset `σ`, the `y < Y` with `(⌊P(z_ω)/Q⌋ +
a_ω (y + σ)) / b^{v⁻}` within `L^{-1-ρ} b^{v - v⁻}/5` of an integer (`v⁻` the preceding endpoint) have
power-small density. Proof route: `v - v⁻ ≤ ℓ''` (consecutive endpoints), so the arc has length
`≤ 2L^{-ρ}/5`; `erdos_turan_AP` (DigitSums.ErdosTuran) with `H = L^{100}` and the first test of (9)
at the endpoint `v⁻` (`‖n a_ω / b^{v⁻}‖ ≥ Y^{-1/4}`) bounds the count by
`Y (2L^{-ρ}/5 + 8 L^{-100}) + Y^{1/4}(1 + 100 log L)`; `L, Y ≥ X^θ`. -/
theorem claimPQ_block_deletion_guard_arc_G (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9glue (cts ν K) ℓ sp →
    ∀ p ∈ claimPQ_block_deletion_delG (cts ν K) sp ℓ, p.2 ≠ (IntQ.C2.v0 (cts ν K)) ℓ → ∀ σ : ℤ,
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
  exact claimPQ_block_deletion_guard_arc_glue (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) hb sp ℓ ρ θ hρ hθ
    hLX hYX hLY' hl1 hv0A hp p (Finset.mem_product.1 (Finset.mem_filter.1 hpdel).1).2 hpv0 σ

open scoped Classical in
/-- (a) guard cost, PROVED from `claimPQ_block_deletion_guard_arc_G` (and `claimPQ_block_deletion_Kbound`):
INT §8 ¶2 "At each other step the two copies agree off a guard of relative width `O(L^{-ρ})` at the
lower edge of that block by (9) at the preceding endpoint ... The bottom block is invariant exactly."
The set of `y < Y` at which some deleted block factor changes under its own step direction, at some
vertex of the corresponding face, has power-small density. -/
theorem claimPQ_block_deletion_guard_G (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) (ue : ℝ) (hue : 0 < ue) :
    PRegimeQ b P (fun pr => claimPQ_block_deletion_FB b P ue pr (fun cts => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 →
      ∀ Nmax : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 10 →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b ue ν K →
    ∀ N ≤ Nmax, ∀ sp : claimPQ_block_deletion_Smp N, claimPQ_block_deletion_T9glue (cts ν K) ℓ sp →
    ∀ τ ∈ Fintype.piFinset (claimPQ_block_deletion_TG (cts ν K) sp ℓ ρ D),
    ∀ τ' ∈ Fintype.piFinset (claimPQ_block_deletion_TG (cts ν K) sp ℓ ρ D),
      ((((Finset.range (cts ν K).Y).filter (fun y : ℕ =>
          ∃ p ∈ claimPQ_block_deletion_delG (cts ν K) sp ℓ,
          ∃ j, (claimPQ_block_deletion_stepsG (cts ν K) sp ℓ D).get j = some p ∧
          ∃ S : Fin (claimPQ_block_deletion_KG (cts ν K) sp ℓ D) → Bool, S j = false ∧
            claimPQ_block_deletion_phi (cts ν K) sp γ ℓ p
                ((y : ℤ) + (∑ i, if S i then (τ - τ') i else 0) + (τ - τ') j) ≠
              claimPQ_block_deletion_phi (cts ν K) sp γ ℓ p
                ((y : ℤ) + ∑ i, if S i then (τ - τ') i else 0))).card : ℕ) : ℝ)
        ≤ C * ((b : ℝ) ^ ν) ^ (-c) * (cts ν K).Y)) := by
  refine pregimeQ_mono (pregimeQ_and (claimPQ_block_deletion_guard_arc_G b hb P hd hlead γ hγ D ue hue)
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
  set I := ((claimPQ_block_deletion_delG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ).filter (fun p => p.2 ≠ (IntQ.C2.v0 (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) ℓ)) ×ˢ
    (Finset.univ : Finset (Fin (claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D) → Bool)) with hI
  set Arc : ((Fin N → Bool) × ℕ) × (Fin (claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D) → Bool) → Finset ℕ := fun q =>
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
    have h1 : I.card ≤ (claimPQ_block_deletion_delG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ).card * 2 ^ (claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D) := by
      rw [hI, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    have h2 : (claimPQ_block_deletion_delG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ).card ≤ 2 ^ Nmax * E0 := by
      unfold claimPQ_block_deletion_delG
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
    have h3 : (claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D) ≤ Kmax := by
      have := claimPQ_block_deletion_KG_le (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D
      have h4 : 2 ^ N * ((IntQ.C2.endpts (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) ℓ).card ≤ 2 ^ Nmax * E0 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hN) hE0
      omega
    have h5 : 2 ^ (claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D) ≤ 2 ^ Kmax := Nat.pow_le_pow_right (by norm_num) h3
    exact_mod_cast h1.trans (Nat.mul_le_mul h2 h5)
  have hsub : ((Finset.range (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).Y).filter (fun y : ℕ =>
      ∃ p ∈ claimPQ_block_deletion_delG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ,
      ∃ j, (claimPQ_block_deletion_stepsG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D).get j = some p ∧
      ∃ S : Fin (claimPQ_block_deletion_KG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ D) → Bool, S j = false ∧
        claimPQ_block_deletion_phi (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp γ ℓ p
            ((y : ℤ) + (∑ i, if S i then (τ - τ') i else 0) + (τ - τ') j) ≠
          claimPQ_block_deletion_phi (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp γ ℓ p
            ((y : ℤ) + ∑ i, if S i then (τ - τ') i else 0))) ⊆ I.biUnion Arc := by
    intro y hy
    obtain ⟨hyY, p, hpdel, j, hj, S, hSj, hne⟩ := Finset.mem_filter.1 hy
    have hpE : p.2 ∈ (IntQ.C2.endpts (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx)) ℓ := (Finset.mem_product.1 (Finset.mem_filter.1 hpdel).1).2
    have hpv : p.2 ≤ (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx).A := IntQ.block_deletion_endpts_le (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) ℓ _ hpE
    have hτj : τ j ∈ claimPQ_block_deletion_TG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D j := Fintype.mem_piFinset.1 hτ j
    have hτ'j : τ' j ∈ claimPQ_block_deletion_TG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D j := Fintype.mem_piFinset.1 hτ' j
    have hTj : claimPQ_block_deletion_TG (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ D j =
        claimPQ_block_deletion_Tstep (⟨b, P, pr.at b ν K, ν, bands ν K⟩ : Ctx) sp ℓ ρ (some p) := by
      unfold claimPQ_block_deletion_TG; rw [hj]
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
end

end H4.IntPQ

#print axioms H4.IntPQ.claimPQ_block_deletion_card_glue
#print axioms H4.IntPQ.claimPQ_block_deletion_stepsG_mem
#print axioms H4.IntPQ.claimPQ_block_deletion_restricted_card_G
#print axioms H4.IntPQ.claimPQ_block_deletion_restricted_lower_G
#print axioms H4.IntPQ.claimPQ_block_deletion_restricted_sizes_G
#print axioms H4.IntPQ.claimPQ_block_deletion_restricted_inputs_G
#print axioms H4.IntPQ.claimPQ_block_deletion_restricted_count_G
#print axioms H4.IntPQ.claimPQ_block_deletion_step_drawn_G
#print axioms H4.IntPQ.claimPQ_block_deletion_step_density_G
#print axioms H4.IntPQ.claimPQ_block_deletion_density_G
#print axioms H4.IntPQ.claimPQ_block_deletion_guard_arc_G
#print axioms H4.IntPQ.claimPQ_block_deletion_guard_G
#print axioms H4.IntPQ.claimPQ_block_deletion_step_bottom_G
#print axioms H4.IntPQ.claimPQ_block_deletion_KG_le
#print axioms H4.IntPQ.claimPQ_block_deletion_πG_sum
#print axioms H4.IntPQ.claimPQ_block_deletion_guard_arc_G
#print axioms H4.IntPQ.claimPQ_block_deletion_guard_G
