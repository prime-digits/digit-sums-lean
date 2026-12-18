import DigitSums.H4L.PQMH_Defs

/-! # Q10117 / mixed_harm, step 5b: size estimates (tent widths, normalizer constant, word tops). -/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4L.PQMH

open H4 H4.Int H4.IntP H4.IntPQ

noncomputable section

/-! ### helpers -/

theorem est_bot_ge (P : ℤ[X]) (pr : Prm) (ν : ℕ) (st : ℝ) (bd : Bands)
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

theorem est_top_le (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands)
    (sv : ℝ) (hB : BandsOKP P pr ν sv bd) :
    ∀ h, h < bd.H → bd.top h ≤ topP P.natDegree ν sv pr.CP := by
  obtain ⟨hH1, _, htop, hcont, hlen⟩ := hB
  have hDl : 0 ≤ Dl P.natDegree pr := by unfold Dl lam; positivity
  have step : ∀ h, h + 1 < bd.H → bd.top h ≤ bd.top (h + 1) := by
    intro h hh
    rw [hcont h hh]
    have h1 := (hlen (h + 1) hh).1
    have : (bd.bot (h + 1) : ℝ) ≤ bd.top (h + 1) := by
      have : 0 ≤ Dl P.natDegree pr * ν / 4 := by positivity
      linarith
    exact_mod_cast this
  have key : ∀ n h, h + n = bd.H - 1 → bd.top h ≤ bd.top (bd.H - 1) := by
    intro n
    induction n with
    | zero => intro h hh; rw [← hh]; simp
    | succ n ih =>
      intro h hh
      exact (step h (by omega)).trans (ih (h + 1) (by omega))
  intro h hh
  rw [← htop]
  exact key (bd.H - 1 - h) h (by omega)

theorem est_R_ge (ct : Ctx) (hX : 1 ≤ ct.Xr) (h : ℕ) (he : 0 ≤ ct.η h) : 1 ≤ (ct.R h : ℝ) := by
  unfold Ctx.R
  have h1 : 1 ≤ ct.Xr ^ ct.η h := Real.one_le_rpow hX he
  have h2 : 1 ≤ ⌊ct.Xr ^ ct.η h⌋₊ := Nat.le_floor (by simpa using h1)
  exact_mod_cast h2

theorem est_R_le (ct : Ctx) (hX : 0 ≤ ct.Xr) (h : ℕ) : (ct.R h : ℝ) ≤ ct.Xr ^ ct.η h := by
  unfold Ctx.R; exact Nat.floor_le (Real.rpow_nonneg hX _)

theorem est_eta_le (ct : Ctx) (hη : 0 ≤ ct.pr.η1) (hχ0 : 0 ≤ ct.pr.χ) (hχ1 : ct.pr.χ ≤ 1)
    {h k : ℕ} (hk : h < k) : ct.η k ≤ ct.pr.χ ^ 2 * ct.η h := by
  unfold Ctx.η
  rw [← mul_assoc, ← pow_add]
  apply mul_le_mul_of_nonneg_right _ hη
  exact pow_le_pow_of_le_one hχ0 hχ1 (by omega)

theorem est_dco_ctx (ct : Ctx) (hd : ct.d = 2) (hb : 2 ≤ ct.b) (hη : 0 < ct.pr.η1)
    (hχ : 0 < ct.pr.χ) (hχ1 : ct.pr.χ ≤ 1) (hh : Fin ct.H) (hw : 1 ≤ 4 * ct.wd hh)
    (α : (Fin ct.H → ℕ) × ℕ) (hα : α ∈ ct.monos hh) :
    0 < ct.dco hh α ∧ ct.dco hh α ≤ 1 / 2 ∧
      (ct.dco hh α)⁻¹ ≤ ct.Xr ^ (((ct.H : ℝ) + 5) * ct.pr.χ * ct.η hh) := by
  have hbR : (2:ℝ) ≤ ct.b := by exact_mod_cast hb
  have hX : 1 ≤ ct.Xr := one_le_pow₀ (by linarith)
  have hX0 : 0 < ct.Xr := by linarith
  have hetan : ∀ h : ℕ, 0 ≤ ct.η h := fun h => by unfold Ctx.η; positivity
  have hR : ∀ h : ℕ, 1 ≤ (ct.R h : ℝ) := fun h => est_R_ge ct hX h (hetan h)
  have hY : 1 ≤ (ct.Y : ℝ) := hR _
  simp only [Ctx.monos, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hα
  obtain ⟨⟨h1, h2⟩, -⟩ := hα
  rw [hd] at h1 h2
  have hB : 0 < (ct.b:ℝ) ^ (-(4 * ct.wd hh)) := Real.rpow_pos_of_pos (by linarith) _
  have hP : 0 < ∏ h : Fin ct.H, ((ct.R (h : ℕ) : ℝ) ^ α.1 h)⁻¹ :=
    Finset.prod_pos fun h _ => by have := hR h; positivity
  have hYp : 0 < ((ct.Y:ℝ) ^ α.2)⁻¹ := by positivity
  have hP1 : ∏ h : Fin ct.H, ((ct.R (h : ℕ) : ℝ) ^ α.1 h)⁻¹ ≤ 1 :=
    Finset.prod_le_one₀ (fun h _ => by have := hR h; positivity)
      (fun h _ => inv_le_one_of_one_le₀ (one_le_pow₀ (hR h)))
  have hY1 : ((ct.Y:ℝ) ^ α.2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hY)
  have hB1 : (ct.b:ℝ) ^ (-(4 * ct.wd hh)) ≤ 1/2 := by
    calc (ct.b:ℝ) ^ (-(4 * ct.wd hh)) ≤ (ct.b:ℝ) ^ (-1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = (ct.b:ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1/2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hbR
  refine ⟨?_, ?_, ?_⟩
  · unfold Ctx.dco; exact mul_pos (mul_pos hB hP) hYp
  · unfold Ctx.dco
    calc (ct.b:ℝ) ^ (-(4 * ct.wd hh)) * (∏ h : Fin ct.H, ((ct.R (h : ℕ) : ℝ) ^ α.1 h)⁻¹) * ((ct.Y:ℝ) ^ α.2)⁻¹
        ≤ (ct.b:ℝ) ^ (-(4 * ct.wd hh)) * (∏ h : Fin ct.H, ((ct.R (h : ℕ) : ℝ) ^ α.1 h)⁻¹) :=
          mul_le_of_le_one_right (mul_pos hB hP).le hY1
      _ ≤ (ct.b:ℝ) ^ (-(4 * ct.wd hh)) := mul_le_of_le_one_right hB.le hP1
      _ ≤ 1/2 := hB1
  · set c := ct.pr.χ ^ 2 * ct.η hh with hc
    have hc0 : 0 ≤ c := by have := hetan hh; positivity
    have hbX : (ct.b:ℝ) ^ (4 * ct.wd hh) = ct.Xr ^ (4 * ct.pr.χ * ct.η hh) := by
      rw [Ctx.Xr, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1; unfold Ctx.wd; ring
    have hRb : ∀ h : Fin ct.H, (ct.R h : ℝ) ^ α.1 h ≤ ct.Xr ^ c := by
      intro h
      have := h1 h
      by_cases hlt : hh < h
      · simp only [hlt, ite_true, Finset.mem_range] at this
        interval_cases hv : α.1 h
        · simp only [pow_zero]; exact Real.one_le_rpow hX hc0
        · rw [pow_one]
          refine (est_R_le ct hX0.le h).trans (Real.rpow_le_rpow_of_exponent_le hX ?_)
          exact est_eta_le ct hη.le hχ.le hχ1 (show (hh : ℕ) < h from hlt)
      · simp only [hlt, ite_false, Finset.mem_singleton] at this
        rw [this, pow_zero]; exact Real.one_le_rpow hX hc0
    have hProd : ∏ h : Fin ct.H, (ct.R (h : ℕ) : ℝ) ^ α.1 h ≤ ct.Xr ^ ((ct.H : ℝ) * c) := by
      calc ∏ h : Fin ct.H, (ct.R (h : ℕ) : ℝ) ^ α.1 h ≤ ∏ _h : Fin ct.H, ct.Xr ^ c :=
            Finset.prod_le_prod₀ (fun h _ => by have := hR h; positivity) (fun h _ => hRb h)
        _ = ct.Xr ^ ((ct.H : ℝ) * c) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
            ← Real.rpow_mul hX0.le, mul_comm]
    have hYb : (ct.Y : ℝ) ^ α.2 ≤ ct.Xr ^ c := by
      have := h2
      rw [Finset.mem_range] at this
      interval_cases hv : α.2
      · simp only [pow_zero]; exact Real.one_le_rpow hX hc0
      · rw [pow_one]
        refine (est_R_le ct hX0.le _).trans (Real.rpow_le_rpow_of_exponent_le hX ?_)
        exact est_eta_le ct hη.le hχ.le hχ1 hh.isLt
    have hinv : (ct.dco hh α)⁻¹ =
        (ct.b:ℝ) ^ (4 * ct.wd hh) * (∏ h : Fin ct.H, (ct.R (h : ℕ) : ℝ) ^ α.1 h) * (ct.Y : ℝ) ^ α.2 := by
      unfold Ctx.dco
      rw [mul_inv, mul_inv, Finset.prod_inv_distrib, inv_inv, inv_inv,
        Real.rpow_neg (by linarith), inv_inv]
    rw [hinv, hbX]
    have hXc : 0 ≤ ct.Xr ^ (4 * ct.pr.χ * ct.η hh) := Real.rpow_nonneg hX0.le _
    calc ct.Xr ^ (4 * ct.pr.χ * ct.η hh) * (∏ h : Fin ct.H, (ct.R (h : ℕ) : ℝ) ^ α.1 h) * (ct.Y : ℝ) ^ α.2
        ≤ ct.Xr ^ (4 * ct.pr.χ * ct.η hh) * ct.Xr ^ ((ct.H : ℝ) * c) * ct.Xr ^ c := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hProd hXc) hYb (by positivity)
          exact mul_nonneg hXc (Real.rpow_nonneg hX0.le _)
      _ = ct.Xr ^ (4 * ct.pr.χ * ct.η hh + (ct.H : ℝ) * c + c) := by
          rw [Real.rpow_add hX0, Real.rpow_add hX0]
      _ ≤ ct.Xr ^ (((ct.H : ℝ) + 5) * ct.pr.χ * ct.η hh) := by
          apply Real.rpow_le_rpow_of_exponent_le hX
          have he := hetan hh
          have hχ2 : ct.pr.χ ^ 2 ≤ ct.pr.χ := by nlinarith
          have hcc : c ≤ ct.pr.χ * ct.η hh := mul_le_mul_of_nonneg_right hχ2 he
          have hH0 : (0:ℝ) ≤ ct.H := Nat.cast_nonneg _
          nlinarith

/-- at `d = 2` the monomials of a band are at most `2^{H+1}`. -/
theorem card_mon_le (pc : PCtx) (hd : pc.P.natDegree = 2) (hh : Fin pc.base.H) :
    Fintype.card (Mon pc hh) ≤ 2 ^ (pc.H + 1) := by
  classical
  have hd' : pc.base.d = 2 := hd
  refine (Fintype.card_coe _).trans_le ?_
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Fintype.card_piFinset, Finset.card_range, hd', pow_succ]
  apply Nat.mul_le_mul_right
  calc ∏ h, (if hh < h then Finset.range 2 else {0}).card
      ≤ ∏ _h : Fin pc.base.H, 2 :=
        Finset.prod_le_prod (fun h _ => by split_ifs <;> simp)
    _ = 2 ^ pc.H := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl

/-- tent widths: `0 < δ_α ≤ 1/2` and `δ_α⁻¹ ≤ X^{(H+5) χ η_h}`. -/
theorem dco_bounds (pc : PCtx) (hd : pc.P.natDegree = 2) (hb : 2 ≤ pc.b) (hη : 0 < pc.pr.η1)
    (hχ : 0 < pc.pr.χ) (hχ1 : pc.pr.χ ≤ 1) (hh : Fin pc.base.H) (hw : 1 ≤ 4 * pc.base.wd hh)
    (α : (Fin pc.base.H → ℕ) × ℕ) (hα : α ∈ pc.base.monos hh) :
    0 < pc.base.dco hh α ∧ pc.base.dco hh α ≤ 1 / 2 ∧
      (pc.base.dco hh α)⁻¹ ≤ pc.base.Xr ^ (((pc.H : ℝ) + 5) * pc.pr.χ * pc.base.η hh) := by
  exact est_dco_ctx pc.base hd hb hη hχ hχ1 hh hw α hα

/-- the normalizer constant. -/
theorem Cn_le (pc : PCtx) (hh : Fin pc.base.H) (σ : ℝ) (hσ : 0 ≤ σ) (hX : 1 ≤ pc.base.Xr)
    (hdc : ∀ α ∈ pc.base.monos hh, 0 < pc.base.dco hh α ∧ pc.base.dco hh α ≤ 1 / 2 ∧
      (pc.base.dco hh α)⁻¹ ≤ pc.base.Xr ^ σ) :
    Cn pc hh ≤ 10 ^ (Fintype.card (Mon pc hh) + 1) *
      pc.base.Xr ^ ((Fintype.card (Mon pc hh) : ℝ) * σ) := by
  unfold Cn
  set K := Fintype.card (Mon pc hh)
  have hX0 : 0 ≤ pc.base.Xr := by linarith
  have hXs : 0 ≤ pc.base.Xr ^ σ := Real.rpow_nonneg hX0 _
  have hbd : ∀ α : Mon pc hh, (⌈4 / pc.base.dco hh α.1⌉₊ : ℝ) ≤ 5 * pc.base.Xr ^ σ := by
    intro α
    obtain ⟨h0, h1, h2⟩ := hdc α.1 α.2
    have hi : 1 ≤ (pc.base.dco hh α.1)⁻¹ := one_le_inv₀ h0 |>.mpr (by linarith)
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 4 / pc.base.dco hh α.1 by positivity)
    have he : 4 / pc.base.dco hh α.1 = 4 * (pc.base.dco hh α.1)⁻¹ := div_eq_mul_inv _ _
    rw [he] at hc ⊢
    linarith
  have hprod : ∏ α : Mon pc hh, (⌈4 / pc.base.dco hh α.1⌉₊ : ℝ) ≤
      5 ^ K * pc.base.Xr ^ ((K : ℝ) * σ) := by
    calc ∏ α : Mon pc hh, (⌈4 / pc.base.dco hh α.1⌉₊ : ℝ)
        ≤ ∏ _α : Mon pc hh, 5 * pc.base.Xr ^ σ :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun α _ => hbd α)
      _ = 5 ^ K * pc.base.Xr ^ ((K : ℝ) * σ) := by
          rw [Finset.prod_const, Finset.card_univ, mul_pow, mul_comm (K : ℝ) σ,
            Real.rpow_mul hX0, Real.rpow_natCast]
  have hXK : 0 ≤ pc.base.Xr ^ ((K : ℝ) * σ) := Real.rpow_nonneg hX0 _
  calc (2:ℝ) ^ (K + 1) * ∏ α : Mon pc hh, (⌈4 / pc.base.dco hh α.1⌉₊ : ℝ)
      ≤ 2 ^ (K + 1) * (5 ^ K * pc.base.Xr ^ ((K : ℝ) * σ)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (2 ^ (K + 1) * 5 ^ K) * pc.base.Xr ^ ((K : ℝ) * σ) := by ring
    _ ≤ 10 ^ (K + 1) * pc.base.Xr ^ ((K : ℝ) * σ) := by
        apply mul_le_mul_of_nonneg_right _ hXK
        have : (2:ℝ) ^ (K + 1) * 5 ^ K ≤ 2 ^ (K + 1) * 5 ^ (K + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
        rw [← mul_pow] at this; norm_num at this ⊢; exact this

/-- word tops lie in `[2A, top]`. -/
theorem hi_range (pc : PCtx) (hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd) {N : ℕ}
    (s : PSched pc.H N) (hs : pc.SchedOKP s) (i : Fin N) :
    2 * pc.base.A ≤ s.hi i ∧ s.hi i ≤ pc.top := by
  obtain ⟨hlo, hlohi, hhi, -⟩ := hs i
  have hbH : (s.band i : ℕ) < pc.bd.H := (s.band i).isLt
  refine ⟨?_, ?_⟩
  · have := est_bot_ge pc.P pc.pr pc.ν pc.t pc.bd hB _ hbH
    show 2 * Aex pc.ν ≤ s.hi i
    have : pc.base.bd.bot (s.band i) ≤ s.lo i := hlo
    simp only [PCtx.base] at this
    omega
  · have := est_top_le pc.P pc.pr pc.ν pc.bd pc.t hB _ hbH
    exact hhi.trans this

end

end H4L.PQMH
