import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_StabLab
import DigitSums.H4P.HL.UR.CubeBox.IntMCStabMain

/-!
# App. G, pairs (`d ≥ 3`): INT §5 stability for the `S⁺` pair weight at one scale `(ν, K)`

Port of the public `claimP_stability_one` and `claimP_stability_main` (threshold shifted by
`dt·ν`) to the pair weight `PMC.WPP`: product over `activePP ×ˢ Bool` (slot, dilate), each label
`labC k lab0` (polynomial `Q_k(x + ρ₀)`) moved by `stPP_chain`; separation `stPP_sep` (`SepOK⁺`);
label bound `labC_hK` (`K_l` with `c = 6b`, using `|ρ₀| ≤ X`); slot count `(d+1)³(H+1)^d`.
All PROVED, standard axioms.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

lemma stPP_activePP_card (pc : PCtx) (Hn : ℕ) (hH : pc.base.H ≤ Hn) :
    (PMC.activePP pc).card ≤ (pc.d + 1) ^ 3 * (Hn + 1) ^ pc.d := by
  unfold PMC.activePP
  refine (Finset.card_filter_le _ _).trans ?_
  unfold MC.slotsP
  refine Finset.card_image_le.trans ?_
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_range]
  have := stP_slots_card pc.base Hn hH
  calc _ ≤ (pc.base.d + 1) ^ 2 * (Hn + 1) ^ pc.base.d * (pc.base.d + 1) :=
        Nat.mul_le_mul_right _ this
    _ = _ := by show _ = (pc.base.d + 1) ^ 3 * (Hn + 1) ^ pc.base.d; ring

lemma stPP_W_prod (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (w : ℝ) (x : ℤ) (M k1 k2 : ℕ) :
    PMC.WPP pc ρ w x M k1 k2 = ∏ p ∈ PMC.activePP pc ×ˢ (Finset.univ : Finset Bool),
      ptent (w * MC.sigP pc.base p.1) (PMC.phiPP pc ρ (kOf k1 k2 p.2) p.1 x M) := by
  unfold PMC.WPP
  rw [Finset.prod_product]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [Fintype.prod_bool]
  simp only [kOf, ite_true, Bool.false_eq_true, ite_false]
  ring

lemma stPP_W_nonneg (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (hb : 2 ≤ pc.b) (w : ℝ)
    (hw : 0 < w) (x : ℤ) (M k1 k2 : ℕ) : 0 ≤ PMC.WPP pc ρ w x M k1 k2 := by
  rw [stPP_W_prod]
  exact Finset.prod_nonneg fun p _ =>
    claim_stability_ptent_nonneg _ _ (mul_pos hw (stP_sig_pos pc.base hb p.1))

set_option maxHeartbeats 1000000 in
/-- one-sided comparison at fixed `(M, k₁, k₂)` from a point of the support (port of
`claimP_stability_one`). -/
lemma stPP_one (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (hb : 2 ≤ pc.b) (hd : 3 ≤ pc.d)
    (c0 : ℝ) (hΔ : 0 < pc.base.Δ) (hΔc : 20 * pc.d * pc.base.Δ ≤ c0)
    (hsep : ∀ τ ∈ MC.slotsP pc.base,
      ((pc.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu pc.d + pc.d * pc.t) * pc.ν ≤ τ.2.2.2 →
      ((pc.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu pc.d + pc.d * pc.t + c0) * pc.ν ≤ τ.2.2.2)
    (Kl : ℝ) (hKl : 0 ≤ Kl) (R : ℝ) (k1 k2 : ℕ) (hk1 : k1 ≠ 0) (hk2 : k2 ≠ 0)
    (hK : ∀ k, (k = k1 ∨ k = k2) → ∀ z : ℤ, |(z : ℝ)| ≤ R →
      ∀ n ≤ (PMC.labC pc ρ k (lab0 q)).d,
      |(((hasseDeriv n (PMC.labC pc ρ k (lab0 q)).P).eval z : ℤ) : ℝ)|
        ≤ Kl * (PMC.labC pc ρ k (lab0 q)).Xr ^ (((PMC.labC pc ρ k (lab0 q)).d : ℝ) - n + pc.d * pc.t))
    (M : ℕ) (hM : M ∈ pc.base.Mset) (L : List ℤ) (hL : ∀ s ∈ L, claim_stability_Shift pc.base M s)
    (y : ℤ) (hy : |(y : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ R)
    (hsmall : L.length * (pc.d * (2 ^ (2 * pc.d) * (2 + 2 ^ pc.d * Kl)) * pc.Xr ^ (-(9 * pc.base.Δ))) ≤ 1)
    (hW : PMC.WPP pc ρ 1 y M k1 k2 ≠ 0) :
    |PMC.WPP pc ρ 1 (y + L.sum) M k1 k2 - PMC.WPP pc ρ 1 y M k1 k2|
      ≤ 8 ^ ((PMC.activePP pc).card * 2) * ((((PMC.activePP pc).card * 2 : ℕ) : ℝ) *
        (L.length * (pc.d * (2 ^ (2 * pc.d) * (2 + 2 ^ pc.d * Kl)) * pc.Xr ^ (-(9 * pc.base.Δ)))))
      * PMC.WPP pc ρ 4 y M k1 k2 := by
  set ε := L.length * (pc.d * (2 ^ (2 * pc.d) * (2 + 2 ^ pc.d * Kl)) * pc.Xr ^ (-(9 * pc.base.Δ)))
    with hε
  have hX1 : 1 ≤ pc.Xr := claim_stability_Xr_ge pc.base hb
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  set s := PMC.activePP pc ×ˢ (Finset.univ : Finset Bool) with hs
  have hscard : s.card = (PMC.activePP pc).card * 2 := by
    rw [hs, Finset.card_product, Finset.card_univ, Fintype.card_bool]
  have hmove : ∀ p ∈ s, dist1 (PMC.phiPP pc ρ (kOf k1 k2 p.2) p.1 (y + L.sum) M
      - PMC.phiPP pc ρ (kOf k1 k2 p.2) p.1 y M) ≤ ε * MC.sigP pc.base p.1 := by
    rintro ⟨τ, i⟩ hp
    have hτ : τ ∈ PMC.activePP pc := (Finset.mem_product.mp hp).1
    simp only
    set k := kOf k1 k2 i with hkdef
    have hk0 : k ≠ 0 := by rw [hkdef]; unfold kOf; split_ifs <;> assumption
    obtain ⟨hld, hls, hlsP, hlg, hlM, hlΔ, hlX⟩ := labC_congr pc ρ k hk0 (lab0 q)
    set ct := PMC.labC pc ρ k (lab0 q) with hct
    have hact : ∀ τ, τ ∈ PMC.activePP pc ↔ τ ∈ MC.slotsP ct ∧ 0 < τ.2.2.2 ∧
        (τ.2.2.2 : ℝ) < ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + pc.d * pc.t) * ct.ν := by
      intro τ; rw [hld, hlsP]; unfold PMC.activePP; rw [Finset.mem_filter]; rfl
    have hsep' : ∀ τ ∈ MC.slotsP ct,
        ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + pc.d * pc.t) * ct.ν ≤ τ.2.2.2 →
        ((ct.d : ℝ) - τ.1 - τ.2.2.1 + τ.1 * mu ct.d + pc.d * pc.t + c0) * ct.ν ≤ τ.2.2.2 := by
      rw [hld, hlsP]; exact hsep
    have hK' := hK k (by rw [hkdef]; unfold kOf; split_ifs <;> simp)
    have hM' := claim_stability_hM ct hb M (by rw [hlM]; exact hM)
    have hL' : ∀ s ∈ L, claim_stability_Shift ct M s := by
      intro s hs'; have := hL s hs'; unfold claim_stability_Shift at this ⊢; rw [hlΔ]; exact this
    have hgood : ∀ τ ∈ PMC.activePP pc, dist1 (ct.phi (τ.1, τ.2.2.1, τ.2.2.2) y M)
        ≤ 1 * MC.sigP ct τ := by
      intro τ' hτ'
      rw [stPP_W_prod] at hW
      have := (Finset.prod_ne_zero_iff.mp hW) (τ', i)
        (Finset.mem_product.mpr ⟨hτ', Finset.mem_univ _⟩)
      rw [hlg]
      exact claim_stability_ptent_pos _ _ (by rw [one_mul]; exact stP_sig_pos pc.base hb τ') this
    have hch := stPP_chain ct (PMC.activePP pc) (pc.d * pc.t) hb (by rw [hld]; exact hd) c0
      (by rw [hlΔ]; exact hΔ) (by rw [hld, hlΔ]; exact hΔc) hact hsep' Kl hKl R hK' M hM' L hL' y 1
      zero_le_one hy hgood (by rw [hld, hlΔ]; change 1 + ε ≤ 2; linarith) τ hτ
    rw [hld, hlΔ, hlg] at hch
    exact hch
  have key := claimP_stability_cmp s (fun p => MC.sigP pc.base p.1)
    (fun p => PMC.phiPP pc ρ (kOf k1 k2 p.2) p.1 y M)
    (fun p => PMC.phiPP pc ρ (kOf k1 k2 p.2) p.1 (y + L.sum) M)
    (fun p => stP_sig_pos pc.base hb p.1) ε hε0 hsmall hmove
  rw [stPP_W_prod, stPP_W_prod, stPP_W_prod]
  rw [hscard] at key
  exact key

/-! ## one scale `(ν, K)` -/

set_option maxHeartbeats 4000000 in
lemma stPP_main (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (hb : 2 ≤ pc.b) (hd : 3 ≤ pc.d)
    (hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd) (ht0 : 0 ≤ pc.t) (hK1 : 1 ≤ pc.K)
    (hKX : (pc.K : ℝ) = pc.Xr ^ pc.t)
    (c0 : ℝ) (l' : ℕ) (hS : SepOKPPlus pc.d pc.pr.m pc.pr.E pc.pr.a0 c0 l' pc.t) (hk : l' ≤ pc.pr.k)
    (ha1 : lam pc.d ≤ pc.pr.a0) (ha2 : pc.pr.a0 ≤ 2 * lam pc.d) (hEm : ∀ x ∈ pc.pr.E, x < pc.pr.m)
    (hρ : |((ρ (lab0 q) : ℤ) : ℝ)| ≤ pc.Xr)
    (hm1 : 1 ≤ pc.pr.m) (hΔ : 0 < pc.base.Δ) (hΔle : pc.base.Δ ≤ 2 * lam pc.d)
    (hΔc : 20 * pc.d * pc.base.Δ ≤ c0)
    (Hn : ℕ) (hHn : pc.H ≤ Hn) (hν1 : 1 ≤ pc.ν) (hνc : ((pc.d : ℝ) + 1) < c0 * pc.ν)
    (hsmall : ((Hn : ℝ) + 1) * (pc.d * (2 ^ (2 * pc.d) * (2 + 2 ^ pc.d *
      claimP_stability_Kl pc.P (6 * pc.b))) * pc.Xr ^ (-(9 * pc.base.Δ))) ≤ 1)
    (hSX : 2 * ((Hn : ℝ) + 1) * pc.Xr ^ (0.95 : ℝ) ≤ pc.Xr)
    (B : ℝ) (h4 : ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ *
        ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
          (((pc.base.Mset.card : ℝ))⁻¹ * ∑ M ∈ pc.base.Mset, PMC.WPP pc ρ 4 x M k1 k2 - PMC.ZPP pc 4) ^ 2 ≤ B)
    (hZ4 : PMC.ZPP pc 4 ≤ PMC.ZPP pc 1) (hZ1 : 1 ≤ PMC.ZPP pc 1)
    (Bm : ℝ) (hmass : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
        |∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ x M k1 k2 - ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹| ≤ Bm)
    (uu : Fin pc.H → ℕ → ℕ → ℕ → ℤ) (y : ℕ → ℕ → ℕ → ℤ)
    (hu : ∀ h M k1 k2, (|uu h M k1 k2| : ℝ) ≤ pc.Xr ^ (pc.base.Δ / 10))
    (hy : ∀ M k1 k2, (|y M k1 k2| : ℝ) ≤ pc.Xr ^ (pc.base.Δ / 10)) :
    ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ∑ x ∈ Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ pc.base.Mset,
        |PMC.WextPP pc ρ 1 (x + ∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2
            + (pc.base.Q : ℤ) * y M k1 k2) M k1 k2
          - PMC.WextPP pc ρ 1 x M k1 k2| / PMC.ZPP pc 1 / ((pc.xN : ℝ) * pc.base.Mset.card * (pc.K : ℝ) ^ 2)
      ≤ 2 * (8 ^ ((pc.d + 1) ^ 3 * (Hn + 1) ^ pc.d * 2) *
          ((((pc.d + 1) ^ 3 * (Hn + 1) ^ pc.d * 2 : ℕ) : ℝ) * (((Hn : ℝ) + 1) *
            (pc.d * (2 ^ (2 * pc.d) * (2 + 2 ^ pc.d * claimP_stability_Kl pc.P (6 * pc.b)))
              * pc.Xr ^ (-(9 * pc.base.Δ)))))) * (1 + Real.sqrt B)
        + 2 * ((2 * (2 * ((Hn : ℝ) + 1) * pc.Xr ^ (0.95 : ℝ)) + 2) / (4 * pc.Xr) + Bm) := by
  set X := pc.Xr with hXdef
  have hX1 : 1 ≤ X := claim_stability_Xr_ge pc.base hb
  have hX0 : 0 < X := by linarith
  have hXn : (pc.Xn : ℝ) = X := by rw [hXdef]; unfold PCtx.Xn PCtx.Xr; push_cast; rfl
  have hbr : (2 : ℝ) ≤ pc.b := by exact_mod_cast hb
  have hxN : (pc.xN : ℝ) = 4 * pc.b * X := by unfold PCtx.xN; push_cast; rw [hXn]
  have hxNpos : (0 : ℝ) < pc.xN := by rw [hxN]; positivity
  set Kl := claimP_stability_Kl pc.P (6 * pc.b) with hKldef
  have hKl0 : 0 ≤ Kl := claimP_stability_Kl_nonneg _ _ (by positivity)
  set e := pc.d * (2 ^ (2 * pc.d) * (2 + 2 ^ pc.d * Kl)) * X ^ (-(9 * pc.base.Δ)) with he
  have he0 : 0 ≤ e := by rw [he]; positivity
  set Nc : ℕ := (pc.d + 1) ^ 3 * (Hn + 1) ^ pc.d with hNc
  set Kε := 8 ^ (Nc * 2) * (((Nc * 2 : ℕ) : ℝ) * (((Hn : ℝ) + 1) * e)) with hKε
  have hKε0 : 0 ≤ Kε :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) he0))
  set Smax := 2 * ((Hn : ℝ) + 1) * X ^ (0.95 : ℝ) with hSmax
  have hSmax0 : 0 ≤ Smax := by positivity
  have hsep := stPP_sep pc.base hd pc.t hB c0 l' hS hk ha1 hm1 hν1 hνc
  have hcard : (PMC.activePP pc).card ≤ Nc := stPP_activePP_card pc Hn hHn
  set R : ℝ := 5 * (pc.b : ℝ) * X with hR
  have hkmem : ∀ k ∈ pc.kbox, pc.K ≤ k ∧ k < 2 * pc.K := fun k hk => by
    unfold PCtx.kbox at hk; exact Finset.mem_Ico.mp hk
  have hKlab : ∀ k ∈ pc.kbox, ∀ z : ℤ, |(z : ℝ)| ≤ R → ∀ n ≤ (PMC.labC pc ρ k (lab0 q)).d,
      |(((hasseDeriv n (PMC.labC pc ρ k (lab0 q)).P).eval z : ℤ) : ℝ)|
        ≤ Kl * (PMC.labC pc ρ k (lab0 q)).Xr ^ (((PMC.labC pc ρ k (lab0 q)).d : ℝ) - n + pc.d * pc.t) := by
    intro k hk z hz n hn
    obtain ⟨hk1', hk2'⟩ := hkmem k hk
    have hkr : (k : ℝ) ≤ 2 * X ^ pc.t := by
      rw [← hKX]; exact_mod_cast (by omega : k ≤ 2 * pc.K)
    exact labC_hK pc ρ k (by omega) hb ht0 hkr hρ z (by rw [hR] at hz; exact hz) n hn
  -- per (k₁, k₂, M)
  have hperM : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∀ M ∈ pc.base.Mset,
      ∑ x ∈ Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn),
        |PMC.WextPP pc ρ 1 (x + ∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2
            + (pc.base.Q : ℤ) * y M k1 k2) M k1 k2 - PMC.WextPP pc ρ 1 x M k1 k2|
      ≤ 2 * ∑ z ∈ Finset.Ico (0 : ℤ) pc.xN, (Kε * PMC.WPP pc ρ 4 z M k1 k2 +
          (if (z : ℝ) < Smax ∨ (pc.xN : ℝ) - Smax ≤ z then PMC.WPP pc ρ 1 z M k1 k2 else 0)) := by
    intro k1 hk1 k2 hk2 M hM
    have hk1' : k1 ≠ 0 := by have := hkmem k1 hk1; omega
    have hk2' : k2 ≠ 0 := by have := hkmem k2 hk2; omega
    obtain ⟨L, hL, hLs, hLl, hLa⟩ := claimP_stability_list pc.base hb hd pc.t hB hEm hm1 ha1 ha2 hΔle
      hΔ.le M hM (fun h => uu h M k1 k2) (y M k1 k2) (fun h => hu h M k1 k2) (hy M k1 k2)
    have hHr : (pc.H : ℝ) ≤ Hn := by exact_mod_cast hHn
    have hLa' : (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ Smax := by
      refine hLa.trans ?_
      rw [hSmax]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX0.le _)
      change 2 * ((pc.H : ℝ) + 1) ≤ 2 * ((Hn : ℝ) + 1)
      linarith
    have habsL : ∀ L0 : List ℤ, |((L0.sum : ℤ) : ℝ)| ≤ (L0.map (fun s : ℤ => |(s : ℝ)|)).sum := by
      intro L0; induction L0 with
      | nil => simp
      | cons a t ih =>
        simp only [List.sum_cons, List.map_cons]; rw [Int.cast_add]
        exact (abs_add_le _ _).trans (by linarith)
    have hSabs : |((L.sum : ℤ) : ℝ)| ≤ Smax := (habsL L).trans hLa'
    have eL : ∀ x : ℤ, x + ∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2 + (pc.base.Q : ℤ) * y M k1 k2
        = x + L.sum := fun x => by rw [hLs, add_assoc]; rfl
    simp only [eL]
    unfold PMC.WextPP
    have hsm : (L.length : ℝ) * e ≤ 1 := by
      rw [hLl]; push_cast
      have : ((pc.base.H : ℝ) + 1) * e ≤ ((Hn : ℝ) + 1) * e :=
        mul_le_mul_of_nonneg_right (by change (pc.H : ℝ) + 1 ≤ (Hn : ℝ) + 1; linarith) he0
      linarith
    have hKε' : 8 ^ ((PMC.activePP pc).card * 2) * ((((PMC.activePP pc).card * 2 : ℕ) : ℝ) * (L.length * e)) ≤ Kε := by
      rw [hKε]
      have hc1 : (((PMC.activePP pc).card * 2 : ℕ) : ℝ) ≤ ((Nc * 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have hc2 : (8 : ℝ) ^ ((PMC.activePP pc).card * 2) ≤ 8 ^ (Nc * 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hc3 : (L.length : ℝ) * e ≤ ((Hn : ℝ) + 1) * e := by
        rw [hLl]; push_cast
        exact mul_le_mul_of_nonneg_right (by change (pc.H : ℝ) + 1 ≤ (Hn : ℝ) + 1; linarith) he0
      exact mul_le_mul hc2 (mul_le_mul hc1 hc3 (by positivity) (by positivity)) (by positivity) (by positivity)
    have hKab : ∀ k, (k = k1 ∨ k = k2) → ∀ z : ℤ, |(z : ℝ)| ≤ R →
        ∀ n ≤ (PMC.labC pc ρ k (lab0 q)).d,
        |(((hasseDeriv n (PMC.labC pc ρ k (lab0 q)).P).eval z : ℤ) : ℝ)|
          ≤ Kl * (PMC.labC pc ρ k (lab0 q)).Xr ^ (((PMC.labC pc ρ k (lab0 q)).d : ℝ) - n + pc.d * pc.t) := by
      rintro k (rfl | rfl) <;> [exact hKlab k hk1; exact hKlab k hk2]
    refine claimP_stability_perM (fun z => PMC.WPP pc ρ 1 z M k1 k2) (fun z => PMC.WPP pc ρ 4 z M k1 k2)
      (fun z => stPP_W_nonneg pc ρ hb 1 one_pos z M k1 k2)
      (fun z => stPP_W_nonneg pc ρ hb 4 (by norm_num) z M k1 k2) pc.xN _ L.sum Smax Kε hKε0
      hSabs ?_
    intro x hx0 hx4 hy0 hy4
    have hxr : |(x : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ R := by
      rw [abs_of_nonneg (by exact_mod_cast hx0)]
      have : (x : ℝ) < pc.xN := by exact_mod_cast hx4
      rw [hxN] at this
      have : Smax ≤ X := hSX
      rw [hR]; nlinarith
    have hyr : |((x + L.sum : ℤ) : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ R := by
      rw [abs_of_nonneg (by exact_mod_cast hy0)]
      have : ((x + L.sum : ℤ) : ℝ) < pc.xN := by exact_mod_cast hy4
      rw [hxN] at this
      have : Smax ≤ X := hSX
      rw [hR]; nlinarith
    have h4x := stPP_W_nonneg pc ρ hb 4 (by norm_num) x M k1 k2
    have h4y := stPP_W_nonneg pc ρ hb 4 (by norm_num) (x + L.sum) M k1 k2
    have hpos : 0 ≤ 8 ^ ((PMC.activePP pc).card * 2) * ((((PMC.activePP pc).card * 2 : ℕ) : ℝ) * (L.length * e)) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg (by positivity) he0))
    by_cases hW : PMC.WPP pc ρ 1 x M k1 k2 ≠ 0
    · have := stPP_one pc ρ hb hd c0 hΔ hΔc hsep Kl hKl0 R k1 k2 hk1' hk2' hKab M hM L hL x
        hxr hsm hW
      rw [← he] at this
      calc _ ≤ _ := this
        _ ≤ Kε * PMC.WPP pc ρ 4 x M k1 k2 := mul_le_mul_of_nonneg_right hKε' h4x
        _ ≤ _ := by nlinarith
    push_neg at hW
    by_cases hW' : PMC.WPP pc ρ 1 (x + L.sum) M k1 k2 ≠ 0
    · set L' := L.map (fun s => -s) with hL'
      have hL'S : ∀ s ∈ L', claim_stability_Shift pc.base M s := by
        intro s hs
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        exact claim_stability_Shift_neg pc.base M t (hL t ht)
      have hneg : ∀ L0 : List ℤ, (L0.map (fun s => -s)).sum = -L0.sum := by
        intro L0; induction L0 with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      have hsum : L'.sum = -L.sum := by rw [hL']; exact hneg L
      have habs : (L'.map (fun s : ℤ => |(s : ℝ)|)).sum = (L.map (fun s : ℤ => |(s : ℝ)|)).sum := by
        rw [hL', List.map_map]; congr 1; apply List.map_congr_left; intro a _; simp
      have hlen : L'.length = L.length := by rw [hL', List.length_map]
      have := stPP_one pc ρ hb hd c0 hΔ hΔc hsep Kl hKl0 R k1 k2 hk1' hk2' hKab M hM L' hL'S
        (x + L.sum) (by rw [habs]; exact hyr) (by rw [hlen]; exact hsm) hW'
      rw [hsum, hlen, ← he, add_neg_cancel_right] at this
      rw [abs_sub_comm]
      calc _ ≤ _ := this
        _ ≤ Kε * PMC.WPP pc ρ 4 (x + L.sum) M k1 k2 := mul_le_mul_of_nonneg_right hKε' h4y
        _ ≤ _ := by nlinarith
    push_neg at hW'
    rw [hW, hW', sub_self, abs_zero]
    positivity
  -- assemble
  set Z := PMC.ZPP pc 1 with hZdef
  have hZ0 : 0 < Z := by linarith
  set c := (pc.base.Mset.card : ℝ) with hc
  set DD := (pc.xN : ℝ) * c * (pc.K : ℝ) ^ 2 with hDD
  have hD0 : 0 ≤ DD := by positivity
  set st : ℕ → ℕ → ℕ → ℕ → ℝ := fun n M k1 k2 =>
    if (n : ℝ) < Smax ∨ (pc.xN : ℝ) - Smax ≤ n then PMC.WPP pc ρ 1 (n : ℤ) M k1 k2 else 0 with hst
  have step1 : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox,
      ∑ x ∈ Finset.Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ pc.base.Mset,
        |PMC.WextPP pc ρ 1 (x + ∑ h : Fin pc.H, pc.base.q h M * uu h M k1 k2
            + (pc.base.Q : ℤ) * y M k1 k2) M k1 k2
          - PMC.WextPP pc ρ 1 x M k1 k2| / Z / DD
      ≤ ∑ n ∈ Finset.range pc.xN, (2 * Kε * ∑ M ∈ pc.base.Mset, PMC.WPP pc ρ 4 (n : ℤ) M k1 k2 / Z / DD
          + 2 * ∑ M ∈ pc.base.Mset, st n M k1 k2 / Z / DD) := by
    intro k1 hk1 k2 hk2
    rw [Finset.sum_comm]
    calc _ ≤ ∑ M ∈ pc.base.Mset, (2 * ∑ z ∈ Finset.Ico (0 : ℤ) pc.xN, (Kε * PMC.WPP pc ρ 4 z M k1 k2 +
          (if (z : ℝ) < Smax ∨ (pc.xN : ℝ) - Smax ≤ z then PMC.WPP pc ρ 1 z M k1 k2 else 0))) / Z / DD := by
          refine Finset.sum_le_sum fun M hM => ?_
          rw [← Finset.sum_div, ← Finset.sum_div]
          exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hperM k1 hk1 k2 hk2 M hM) hZ0.le) hD0
      _ = _ := by
          symm
          calc ∑ n ∈ Finset.range pc.xN, (2 * Kε * ∑ M ∈ pc.base.Mset, PMC.WPP pc ρ 4 (n : ℤ) M k1 k2 / Z / DD
                + 2 * ∑ M ∈ pc.base.Mset, st n M k1 k2 / Z / DD)
              = ∑ n ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
                  (2 * (Kε * PMC.WPP pc ρ 4 (n : ℤ) M k1 k2 + st n M k1 k2)) / Z / DD := by
                refine Finset.sum_congr rfl fun n _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun M _ => ?_
                ring
            _ = ∑ M ∈ pc.base.Mset, ∑ n ∈ Finset.range pc.xN,
                  (2 * (Kε * PMC.WPP pc ρ 4 (n : ℤ) M k1 k2 + st n M k1 k2)) / Z / DD := Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun M _ => ?_
                rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum,
                  claim_stability_Ico_range (fun z => Kε * PMC.WPP pc ρ 4 z M k1 k2 +
                    (if (z : ℝ) < Smax ∨ (pc.xN : ℝ) - Smax ≤ z then PMC.WPP pc ρ 1 z M k1 k2 else 0)) pc.xN]
                simp only [hst, Int.cast_natCast]
  have hkc : pc.kbox.card = pc.K := by
    show (Finset.Ico pc.K (2 * pc.K)).card = pc.K
    simp; omega
  set sset : Finset (ℕ × ℕ × ℕ) := pc.kbox ×ˢ (pc.kbox ×ˢ Finset.range pc.xN) with hsset
  have hscard : ((sset.card : ℕ) : ℝ) = (pc.xN : ℝ) * (pc.K : ℝ) ^ 2 := by
    rw [hsset, Finset.card_product, Finset.card_product, hkc, Finset.card_range]; push_cast; ring
  have hsumeq : ∀ (g : ℕ → ℕ → ℕ → ℝ),
      ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, g k1 k2 x
        = ∑ p ∈ sset, g p.1 p.2.1 p.2.2 := by
    intro g
    rw [hsset, Finset.sum_product]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.sum_product]
  set f : ℕ × ℕ × ℕ → ℝ := fun p => c⁻¹ * ∑ M ∈ pc.base.Mset, PMC.WPP pc ρ 4 (p.2.2 : ℤ) M p.1 p.2.1 with hf
  have hA : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ n ∈ Finset.range pc.xN,
      ∑ M ∈ pc.base.Mset, PMC.WPP pc ρ 4 (n : ℤ) M k1 k2 / Z / DD ≤ 1 + Real.sqrt B := by
    have e1 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ n ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, PMC.WPP pc ρ 4 (n : ℤ) M k1 k2 / Z / DD
        = Z⁻¹ * (((sset.card : ℕ) : ℝ)⁻¹ * ∑ p ∈ sset, f p) := by
      rw [hsumeq (fun k1 k2 n => ∑ M ∈ pc.base.Mset, PMC.WPP pc ρ 4 (n : ℤ) M k1 k2 / Z / DD),
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hscard, hf, ← Finset.sum_div, ← Finset.sum_div, hDD]
      ring
    rw [e1]
    apply claimP_stability_partA sset f (PMC.ZPP pc 4) Z hZ1 hZ4 B
    rw [hscard, ← hsumeq (fun k1 k2 n => (f (k1, k2, n) - PMC.ZPP pc 4) ^ 2)]
    exact h4
  have hBst : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ n ∈ Finset.range pc.xN,
      ∑ M ∈ pc.base.Mset, st n M k1 k2 / Z / DD ≤ (2 * Smax + 2) / (4 * X) + Bm := by
    have hNK : (0 : ℝ) < (pc.xN : ℝ) * (pc.K : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ pc.K := by exact_mod_cast hK1
      positivity
    have e1 : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox, ∀ n ∈ Finset.range pc.xN,
        ∑ M ∈ pc.base.Mset, st n M k1 k2 / Z / DD
          ≤ (if (n : ℝ) < Smax ∨ (pc.xN : ℝ) - Smax ≤ n then ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ else 0)
            + |∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ n M k1 k2 - ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹| := by
      intro k1 _ k2 _ n hn
      have hn' : (0 : ℤ) ≤ n ∧ (n : ℤ) < (pc.xN : ℤ) :=
        ⟨by positivity, by exact_mod_cast Finset.mem_range.mp hn⟩
      have hjw : ∀ M, PMC.jwPP pc ρ n M k1 k2 = PMC.WPP pc ρ 1 n M k1 k2 / Z / DD := by
        intro M; unfold PMC.jwPP PMC.WextPP; rw [if_pos hn']
      by_cases hs : (n : ℝ) < Smax ∨ (pc.xN : ℝ) - Smax ≤ n
      · rw [if_pos hs]
        have : ∑ M ∈ pc.base.Mset, st n M k1 k2 / Z / DD = ∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ n M k1 k2 := by
          refine Finset.sum_congr rfl fun M _ => ?_
          rw [hjw M]; simp only [hst]; rw [if_pos hs]
        rw [this]
        have := le_abs_self (∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ n M k1 k2 - ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹)
        linarith
      · rw [if_neg hs]
        have : ∑ M ∈ pc.base.Mset, st n M k1 k2 / Z / DD = 0 := by
          refine Finset.sum_eq_zero fun M _ => ?_
          simp only [hst]; rw [if_neg hs]; simp
        rw [this]; simp
    have hcs := claim_stability_strip_card pc.xN Smax hSmax0
    set cs := (((range pc.xN).filter (fun z : ℕ => (z : ℝ) < Smax ∨ (pc.xN : ℝ) - Smax ≤ z)).card : ℝ)
      with hcsdef
    have hstrip : ∑ n ∈ Finset.range pc.xN,
        (if (n : ℝ) < Smax ∨ (pc.xN : ℝ) - Smax ≤ n then ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ else 0)
          = cs * ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ n ∈ Finset.range pc.xN,
          ((if (n : ℝ) < Smax ∨ (pc.xN : ℝ) - Smax ≤ n then ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ else 0)
            + |∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ n M k1 k2 - ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹|) :=
          Finset.sum_le_sum fun k1 hk1 => Finset.sum_le_sum fun k2 hk2 =>
            Finset.sum_le_sum fun n hn => e1 k1 hk1 k2 hk2 n hn
      _ = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, cs * ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹
          + ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ n ∈ Finset.range pc.xN,
            |∑ M ∈ pc.base.Mset, PMC.jwPP pc ρ n M k1 k2 - ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹| := by
          simp only [Finset.sum_add_distrib, hstrip]
      _ ≤ (2 * Smax + 2) / (4 * X) + Bm := by
          rw [Finset.sum_const, Finset.sum_const, hkc, nsmul_eq_mul, nsmul_eq_mul]
          have hK0 : (0 : ℝ) < pc.K := by exact_mod_cast hK1
          have e2 : (pc.K : ℝ) * ((pc.K : ℝ) * (cs * ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹)) = cs / pc.xN := by
            field_simp
          rw [e2]
          have h4X : 4 * X ≤ (pc.xN : ℝ) := by rw [hxN]; nlinarith
          have : cs / pc.xN ≤ (2 * Smax + 2) / (4 * X) := by
            rw [div_le_div_iff₀ hxNpos (by positivity)]
            have : 0 ≤ cs := by positivity
            nlinarith
          linarith
  calc _ ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ n ∈ Finset.range pc.xN,
        (2 * Kε * ∑ M ∈ pc.base.Mset, PMC.WPP pc ρ 4 (n : ℤ) M k1 k2 / Z / DD
          + 2 * ∑ M ∈ pc.base.Mset, st n M k1 k2 / Z / DD) :=
        Finset.sum_le_sum fun k1 hk1 => Finset.sum_le_sum fun k2 hk2 => step1 k1 hk1 k2 hk2
    _ = 2 * Kε * ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ n ∈ Finset.range pc.xN,
          ∑ M ∈ pc.base.Mset, PMC.WPP pc ρ 4 (n : ℤ) M k1 k2 / Z / DD
        + 2 * ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ n ∈ Finset.range pc.xN,
          ∑ M ∈ pc.base.Mset, st n M k1 k2 / Z / DD := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * Kε * (1 + Real.sqrt B) + 2 * ((2 * Smax + 2) / (4 * X) + Bm) := by
        have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * Kε)
        linarith
    _ = _ := by rw [hKε, hSmax]


end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.stPP_activePP_card
#print axioms H4P.HL.UR.DC.IntMCPD.stPP_one
#print axioms H4P.HL.UR.DC.IntMCPD.stPP_main
