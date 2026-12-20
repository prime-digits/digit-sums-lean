import Mathlib
import DigitSums.H4.IntPUniformEq9Path1

/-!
# G2 pairs, eq9 (thread peq9): widths and the tent-weighted Weyl bound

Ports of `claimP_eq9_widths` (`χ0 = min 1 (τ/(8(K_max+1)(4+d)))`, `K_max = d^{H_max}d`, before `P`)
and `claimP_eq9_tweyl` (saving `τθ_Y/4`, `τ = 1/(400(K_w+1))`, `K_w` from
`claimP_eq9_weylstepU d`).  Also `eq9PU_of_F5`: `Eq9PU` from the last per-test bound (`T3path`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPU

open H4.Int H4.IntP

noncomputable section

/-- **PROVED** (conditional on the mixed test at `ω ≠ 0`): `Eq9PU` from the uniform `T3path`
bound; the other four per-test bounds are proved (`eq9_bndF1PU` … `eq9_bndF4PU`). -/
theorem eq9PU_of_F5 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u)
    (h5 : Eq9BndPU b d u claimP_eq9_F5) : Eq9PU b d u :=
  eq9PU_of_bnds b hb d u (eq9_bndF1PU b hb d hd0 u hu) (eq9_bndF2PU b hb d hd0 u hu)
    (eq9_bndF3PU b hb d hd0 u hu) (eq9_bndF4PU b hb d hd0 u hu) h5

set_option maxHeartbeats 1000000 in
/-- `claimP_eq9_widths`, uniform form (the `χ0` condition before `P`). -/
theorem eq9_widthsPU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd3 : 3 ≤ d) (u : ℝ)
    (hu : 0 < u) (τ : ℝ) (hτ : 0 < τ) :
    PRegimeU d (fun pp => ForPPU b d u pp (fun P pcs => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ K, Kok b u ν K → ∀ (kk : ℕ) (hh : Fin (pcs ν K).base.H),
        (∀ α ∈ ((pcs ν K).lab kk).monos hh, 0 < ((pcs ν K).lab kk).dco hh α ∧
          ((pcs ν K).lab kk).dco hh α ≤ 1 / 2) ∧
        (2 : ℝ) ^ ((((pcs ν K).lab kk).monos hh).card + 1) *
          ∏ α ∈ ((pcs ν K).lab kk).monos hh, (⌈4 / ((pcs ν K).lab kk).dco hh α⌉₊ : ℝ) ≤
            ((pcs ν K).base.G hh : ℝ) ^ τ)) := by
  intro m E hE a0 c0 l' ha hc0
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  refine ⟨0, fun k _ _ => ?_⟩
  set Δ0 : ℝ := 2 * lam d / (m : ℝ) ^ k with hΔ0
  have hΔ : 0 < Δ0 := by rw [hΔ0]; unfold lam; positivity
  set Hmax : ℕ := ⌈4 * (3 * (d : ℝ) + 2) / Δ0⌉₊ with hHmax
  set Kmax : ℕ := d ^ Hmax * d with hKmax
  refine ⟨1, one_pos, fun η1 hη1 _ => ?_⟩
  set χ0 : ℝ := min 1 (τ / (8 * ((Kmax : ℝ) + 1) * (4 + d))) with hχ0def
  refine ⟨χ0, lt_min one_pos (by positivity), fun χ hχ hχ0 => ?_⟩
  intro P hPd hlead CP hCP
  subst hPd
  have hd : 3 ≤ P.natDegree := hd3
  set d := P.natDegree with hdd
  show ForBandsP b P u ⟨m, E, a0, k, CP, η1, χ⟩ _
  intro ν1 bands hbands
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  have hχ1 : χ ≤ 1 := hχ0.le.trans (min_le_left _ _)
  have hχτ : χ ≤ τ / (8 * ((Kmax : ℝ) + 1) * (4 + d)) := hχ0.le.trans (min_le_right _ _)
  have hDl : ∀ ν K, Dl P.natDegree (pp.at b ν K) = Δ0 := fun ν K => rfl
  have hHb : ∀ ν, ν1 ≤ ν → CP + 1 ≤ ν → ∀ K, Kok b u ν K → (bands ν K).H ≤ Hmax := by
    intro ν hν hCPν K hK
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν K hK
    rw [hDl] at hlen
    have tele : ∀ n, n < (bands ν K).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν K).top h : ℝ) - (bands ν K).bot h) = (bands ν K).top n - (bands ν K).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν K).H - 1) (by omega)
    rw [show (bands ν K).H - 1 + 1 = (bands ν K).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν K).H,
        Δ0 * ν / 4 ≤ ((bands ν K).top h : ℝ) - (bands ν K).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast (by omega : 1 ≤ ν)
    have hCPr : (CP : ℝ) + 1 ≤ ν := by exact_mod_cast hCPν
    obtain ⟨ht0, ht2⟩ := tv_bounds hb (by omega) (Kok_one_le hb hu hK) hK.2
    have hceil : ((⌈(P.natDegree : ℝ) * (1 + tv b ν K) * ν⌉₊ : ℕ) : ℝ)
        ≤ (P.natDegree : ℝ) * (1 + tv b ν K) * ν + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have htv : (P.natDegree : ℝ) * (1 + tv b ν K) * ν ≤ 3 * (P.natDegree : ℝ) * ν := by
      have : (1 + tv b ν K) ≤ 3 := by linarith
      have h0 : (0 : ℝ) ≤ P.natDegree * ν := by positivity
      nlinarith
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    unfold topP at hcn
    push_cast at hcn hA hceil
    have hCPe : (((pp.at b ν K).CP : ℕ) : ℝ) = CP := rfl
    rw [hCPe] at hcn
    have key : ((bands ν K).H : ℝ) * (Δ0 * ν) ≤ 4 * ((3 * (P.natDegree : ℝ) + 2) * ν) := by
      nlinarith
    have hle : ((bands ν K).H : ℝ) ≤ 4 * (3 * (P.natDegree : ℝ) + 2) / Δ0 := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  set ηs : ℝ := χ ^ (2 * Hmax) * η1 with hηs
  have hηs0 : 0 < ηs := by positivity
  set cχ : ℝ := 4 * χ + d * χ ^ 2 with hcχ
  have hcχ0 : 0 ≤ cχ := by positivity
  have hcK : cχ * Kmax ≤ τ / 8 := by
    have h1 : cχ ≤ χ * (4 + d) := by
      have : χ ^ 2 ≤ χ := by nlinarith
      rw [hcχ]; nlinarith
    have hK0 : (0 : ℝ) ≤ Kmax := Nat.cast_nonneg _
    have h2 : χ * (4 + d) * ((Kmax : ℝ) + 1) ≤ τ / 8 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ((Kmax : ℝ) + 1) * (4 + d))] at hχτ
      nlinarith
    nlinarith
  obtain ⟨n1, H1⟩ := claim_eq9_tend b hb (ηs / 4) (by positivity) 2
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (4 * χ * ηs) (by positivity) 2
  obtain ⟨n3, H3⟩ := claim_eq9_tend b hb (ηs * τ / 8) (by positivity) (16 ^ (Kmax + 1))
  refine ⟨max (max ν1 (max (CP + 1) 1)) (max n1 (max n2 n3)), fun ν hν K hK kk hh => ?_⟩
  beta_reduce at hh ⊢
  have hν1' : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP + 1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hn1 : n1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hn2 : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hn3 : n3 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  set ct : Ctx := (⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ : PCtx).lab kk with hct
  have hctd : ct.d ≤ d := by
    show (Pk P kk).natDegree ≤ P.natDegree
    unfold Pk
    refine (Polynomial.natDegree_comp_le).trans ?_
    have : (Polynomial.C (kk : ℤ) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      simp
    calc P.natDegree * (Polynomial.C (kk : ℤ) * Polynomial.X).natDegree ≤ P.natDegree * 1 :=
          Nat.mul_le_mul_left _ this
      _ = P.natDegree := mul_one _
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : (1 : ℝ) ≤ X := one_le_pow₀ hb1.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hXr : ct.Xr = X := rfl
  have hH : ct.H ≤ Hmax := hHb ν hν1' hνCP K hK
  have hhH : (hh : ℕ) < ct.H := hh.2
  set η := ct.η hh with hηdef
  have hηeq : η = χ ^ (2 * (hh : ℕ)) * η1 := rfl
  have hηs_le : ηs ≤ η := by
    rw [hηeq, hηs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hχ.le hχ1 (by omega)) hη1.le
  have hη0 : 0 < η := lt_of_lt_of_le hηs0 hηs_le
  have hrp : ∀ e1 e2 : ℝ, e1 ≤ e2 → X ^ e1 ≤ X ^ e2 := fun e1 e2 he =>
    Real.rpow_le_rpow_of_exponent_le hX1 he
  -- later exponents
  have hlater : ∀ h : ℕ, (hh : ℕ) < h → ct.η h ≤ χ ^ 2 * η := by
    intro h hlt
    show χ ^ (2 * h) * η1 ≤ χ ^ 2 * (χ ^ (2 * (hh : ℕ)) * η1)
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hχ.le hχ1 (by omega)) hη1.le
  have hRge : ∀ h : ℕ, (1 : ℝ) ≤ ct.R h := by
    intro h
    show (1 : ℝ) ≤ ((⌊X ^ ct.η h⌋₊ : ℕ) : ℝ)
    exact_mod_cast Nat.le_floor (by push_cast; exact Real.one_le_rpow hX1 (by
      show 0 ≤ χ ^ (2 * h) * η1; positivity))
  have hRle : ∀ h : ℕ, (hh : ℕ) < h → (ct.R h : ℝ) ≤ X ^ (χ ^ 2 * η) := by
    intro h hlt
    have : (ct.R h : ℝ) ≤ X ^ ct.η h := by
      show ((⌊X ^ ct.η h⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η h
      exact Nat.floor_le (by positivity)
    exact this.trans (hrp _ _ (hlater h hlt))
  -- card of monomials
  have hcard : (ct.monos hh).card ≤ Kmax := by
    unfold Ctx.monos
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_range, Fintype.card_piFinset]
    have : ∏ h : Fin ct.H, (if hh < h then Finset.range ct.d else ({0} : Finset ℕ)).card ≤ d ^ Hmax := by
      calc ∏ h : Fin ct.H, (if hh < h then Finset.range ct.d else ({0} : Finset ℕ)).card
          ≤ ∏ _h : Fin ct.H, d := Finset.prod_le_prod' fun h _ => by
            split_ifs
            · simp only [Finset.card_range]; exact hctd
            · simp; omega
        _ = d ^ ct.H := by simp
        _ ≤ d ^ Hmax := Nat.pow_le_pow_right (by omega) hH
    exact Nat.mul_le_mul this hctd
  -- widths
  have hdco : ∀ α ∈ ct.monos hh, X ^ (-(cχ * η)) ≤ ct.dco hh α ∧ ct.dco hh α ≤ 1 / 2 := by
    intro α hα
    unfold Ctx.monos at hα
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hα
    obtain ⟨⟨hα1, hα2⟩, hαs⟩ := hα
    have hαz : ∀ h : Fin ct.H, α.1 h ≠ 0 → hh < h := by
      intro h hne
      have h1 := hα1 h
      by_contra hlt
      split_ifs at h1 with hc
      · exact hlt hc
      · exact hne (Finset.mem_singleton.1 h1)
    have e1 : (ct.b : ℝ) ^ (-(4 * ct.wd hh)) = X ^ (-(4 * χ * η)) := by
      show (b : ℝ) ^ (-(4 * (χ * η * ν))) = ((b : ℝ) ^ ν) ^ (-(4 * χ * η))
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]; ring_nf
    have hprodR : ∏ h : Fin ct.H, ((ct.R h : ℝ) ^ (α.1 h)) ≤
        X ^ (χ ^ 2 * η * (∑ h : Fin ct.H, (α.1 h : ℝ))) := by
      rw [Finset.mul_sum, Real.rpow_sum_of_pos hX0]
      refine Finset.prod_le_prod₀ (fun h _ => by have := hRge h; positivity) fun h _ => ?_
      rw [Real.rpow_mul hX0.le, Real.rpow_natCast]
      by_cases h0 : α.1 h = 0
      · rw [h0]; simp
      · exact pow_le_pow_left₀ (by linarith [hRge h]) (hRle h (by exact_mod_cast hαz h h0)) _
    have hprod1 : 1 ≤ ∏ h : Fin ct.H, ((ct.R h : ℝ) ^ (α.1 h)) := by
      calc (1 : ℝ) = ∏ _h : Fin ct.H, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun h _ => one_le_pow₀ (hRge h)
    have hHgt : (hh : ℕ) < ct.H := hhH
    have hY : (ct.Y : ℝ) = ct.R ct.H := rfl
    have hYle : (ct.Y : ℝ) ^ α.2 ≤ X ^ (χ ^ 2 * η * (α.2 : ℝ)) := by
      rw [hY, Real.rpow_mul hX0.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by linarith [hRge ct.H]) (hRle ct.H hHgt) _
    have hY1 : 1 ≤ (ct.Y : ℝ) ^ α.2 := by rw [hY]; exact one_le_pow₀ (hRge _)
    have hdcoeq : ct.dco hh α = X ^ (-(4 * χ * η)) * (∏ h : Fin ct.H, ((ct.R h : ℝ) ^ (α.1 h)))⁻¹ *
        ((ct.Y : ℝ) ^ α.2)⁻¹ := by
      unfold Ctx.dco
      rw [e1, Finset.prod_inv_distrib]
    have hsumα : (∑ h : Fin ct.H, (α.1 h : ℝ)) + (α.2 : ℝ) ≤ d := by
      have : (∑ h : Fin ct.H, α.1 h) + α.2 ≤ d := by
        have := hαs; omega
      exact_mod_cast this
    have hsα0 : 0 ≤ ∑ h : Fin ct.H, (α.1 h : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hp1 : 0 < ∏ h : Fin ct.H, ((ct.R h : ℝ) ^ (α.1 h)) := by linarith
    have hp2 : 0 < (ct.Y : ℝ) ^ α.2 := by linarith
    constructor
    · rw [hdcoeq]
      have i1 : X ^ (-(χ ^ 2 * η * (∑ h : Fin ct.H, (α.1 h : ℝ)))) ≤
          (∏ h : Fin ct.H, ((ct.R h : ℝ) ^ (α.1 h)))⁻¹ := by
        rw [Real.rpow_neg hX0.le]; exact inv_anti₀ hp1 hprodR
      have i2 : X ^ (-(χ ^ 2 * η * (α.2 : ℝ))) ≤ ((ct.Y : ℝ) ^ α.2)⁻¹ := by
        rw [Real.rpow_neg hX0.le]; exact inv_anti₀ hp2 hYle
      calc X ^ (-(cχ * η)) ≤ X ^ (-(4 * χ * η) + -(χ ^ 2 * η * (∑ h : Fin ct.H, (α.1 h : ℝ))) +
            -(χ ^ 2 * η * (α.2 : ℝ))) := by
            refine hrp _ _ ?_
            rw [hcχ]
            have : χ ^ 2 * η * ((∑ h : Fin ct.H, (α.1 h : ℝ)) + α.2) ≤ χ ^ 2 * η * d :=
              mul_le_mul_of_nonneg_left hsumα (by positivity)
            nlinarith
        _ = X ^ (-(4 * χ * η)) * X ^ (-(χ ^ 2 * η * (∑ h : Fin ct.H, (α.1 h : ℝ)))) *
              X ^ (-(χ ^ 2 * η * (α.2 : ℝ))) := by
            rw [Real.rpow_add hX0, Real.rpow_add hX0]
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left i1 (by positivity)) i2 (by positivity)
            (mul_nonneg (by positivity) (inv_nonneg.2 hp1.le))
    · rw [hdcoeq]
      have i1 : (∏ h : Fin ct.H, ((ct.R h : ℝ) ^ (α.1 h)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hprod1
      have i2 : ((ct.Y : ℝ) ^ α.2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hY1
      have i3 : X ^ (-(4 * χ * η)) ≤ 1 / 2 := by
        have h2 := H2 ν hn2
        have : X ^ (-(4 * χ * η)) ≤ X ^ (-(4 * χ * ηs)) := hrp _ _ (by
          have := mul_le_mul_of_nonneg_left hηs_le (by positivity : (0 : ℝ) ≤ 4 * χ); linarith)
        have h2' : X ^ (-(4 * χ * ηs)) ≤ 1 / 2 := by
          rw [Real.rpow_neg hX0.le, one_div]; exact inv_anti₀ (by norm_num) h2
        exact this.trans h2'
      have h0 : 0 ≤ X ^ (-(4 * χ * η)) := by positivity
      calc X ^ (-(4 * χ * η)) * (∏ h : Fin ct.H, ((ct.R h : ℝ) ^ (α.1 h)))⁻¹ * ((ct.Y : ℝ) ^ α.2)⁻¹
          ≤ X ^ (-(4 * χ * η)) * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left i1 h0) i2 (inv_nonneg.2 hp2.le) (by positivity)
        _ ≤ 1 / 2 := by linarith
  -- assemble
  refine ⟨fun α hα => ⟨lt_of_lt_of_le (by positivity) (hdco α hα).1, (hdco α hα).2⟩, ?_⟩
  set K := (ct.monos hh).card with hK
  have hceil : ∀ α ∈ ct.monos hh, (⌈4 / ct.dco hh α⌉₊ : ℝ) ≤ 8 * X ^ (cχ * η) := by
    intro α hα
    obtain ⟨hl, hu⟩ := hdco α hα
    have hpos : 0 < ct.dco hh α := lt_of_lt_of_le (by positivity) hl
    have hge : (2 : ℝ)⁻¹ ≤ 4 / ct.dco hh α := by
      rw [le_div_iff₀ hpos]; linarith
    refine (Nat.ceil_le_two_mul hge).trans ?_
    have : 4 / ct.dco hh α ≤ 4 * X ^ (cχ * η) := by
      rw [div_le_iff₀ hpos]
      have e : X ^ (cχ * η) * X ^ (-(cχ * η)) = 1 := by rw [← Real.rpow_add hX0]; simp
      have hX' : 0 ≤ X ^ (cχ * η) := by positivity
      calc (4 : ℝ) = 4 * (X ^ (cχ * η) * X ^ (-(cχ * η))) := by rw [e]; ring
        _ ≤ 4 * (X ^ (cχ * η) * ct.dco hh α) := by gcongr
        _ = 4 * X ^ (cχ * η) * ct.dco hh α := by ring
    linarith
  have hB1 : (1 : ℝ) ≤ 8 * X ^ (cχ * η) := by
    have := Real.one_le_rpow hX1 (by positivity : 0 ≤ cχ * η); linarith
  have hprodC : ∏ α ∈ ct.monos hh, (⌈4 / ct.dco hh α⌉₊ : ℝ) ≤ (8 * X ^ (cχ * η)) ^ Kmax := by
    calc ∏ α ∈ ct.monos hh, (⌈4 / ct.dco hh α⌉₊ : ℝ) ≤ ∏ _α ∈ ct.monos hh, 8 * X ^ (cχ * η) :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hceil
      _ = (8 * X ^ (cχ * η)) ^ K := by simp [hK]
      _ ≤ _ := pow_le_pow_right₀ hB1 hcard
  have h2K : (2 : ℝ) ^ (K + 1) ≤ 2 ^ (Kmax + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hXK : (X ^ (cχ * η)) ^ Kmax ≤ X ^ (η * τ / 8) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    refine hrp _ _ ?_
    have := mul_le_mul_of_nonneg_left hcK hη0.le
    nlinarith
  have h16 : (16 : ℝ) ^ (Kmax + 1) ≤ X ^ (η * τ / 8) := by
    refine (H3 ν hn3).trans (hrp _ _ ?_)
    have := mul_le_mul_of_nonneg_right hηs_le hτ.le
    linarith
  have hG : X ^ (η / 4) ≤ (ct.G hh : ℝ) := by
    have h1 := H1 ν hn1
    have h1' : 2 ≤ X ^ (η / 4) := h1.trans (hrp _ _ (by linarith))
    have e2 : X ^ (η / 2 / 1) - 1 < (ct.G hh : ℝ) := by
      show X ^ (η / 2 / 1) - 1 < ((⌊X ^ (ct.η hh / 2)⌋₊ : ℕ) : ℝ)
      rw [div_one]; exact Nat.sub_one_lt_floor _
    have e3 : X ^ (η / 2 / 1) = X ^ (η / 4) * X ^ (η / 4) := by
      rw [← Real.rpow_add hX0]; ring_nf
    nlinarith
  have hGτ : X ^ (η * τ / 4) ≤ (ct.G hh : ℝ) ^ τ := by
    calc X ^ (η * τ / 4) = (X ^ (η / 4)) ^ τ := by rw [← Real.rpow_mul hX0.le]; ring_nf
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hG hτ.le
  calc (2 : ℝ) ^ (K + 1) * ∏ α ∈ ct.monos hh, (⌈4 / ct.dco hh α⌉₊ : ℝ)
      ≤ 2 ^ (Kmax + 1) * (8 * X ^ (cχ * η)) ^ Kmax := by gcongr
    _ = 2 * 16 ^ Kmax * (X ^ (cχ * η)) ^ Kmax := by
        rw [mul_pow, pow_succ, show (16 : ℝ) = 2 * 8 by norm_num, mul_pow]; ring
    _ ≤ 16 ^ (Kmax + 1) * (X ^ (cχ * η)) ^ Kmax := by
        rw [pow_succ]
        have h1 : (0 : ℝ) ≤ 16 ^ Kmax * (X ^ (cχ * η)) ^ Kmax := by positivity
        nlinarith
    _ ≤ 16 ^ (Kmax + 1) * X ^ (η * τ / 8) := mul_le_mul_of_nonneg_left hXK (by positivity)
    _ ≤ X ^ (η * τ / 8) * X ^ (η * τ / 8) := by gcongr
    _ = X ^ (η * τ / 4) := by rw [← Real.rpow_add hX0]; ring_nf
    _ ≤ _ := hGτ

set_option maxHeartbeats 1000000 in
/-- `claimP_eq9_tweyl`, uniform form: the saving `τθ_Y/4` before `P`. -/
theorem eq9_tweylPU (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd0 : 3 ≤ d) (u : ℝ) (hu : 0 < u) :
    PRegimeU d (fun pp => ∃ θ : ℝ, 0 < θ ∧ ForPPU b d u pp (fun P pcs => ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ K, Kok b u ν K → ∀ (hh : Fin (pcs ν K).base.H) (M p : ℕ)
        (c z k : ℤ) (k1 k2 : ℕ) (lb : Bool), k1 ∈ (pcs ν K).kbox → k2 ∈ (pcs ν K).kbox →
        ¬ claimP_eq9_exc (pcs ν K) hh M (kOf k1 k2 false) z k →
        claimP_eq9_tsG (pcs ν K).base (((pcs ν K).lab (kOf k1 k2 lb)).dlaw hh M p c) hh M z
          ((k : ℝ) / ((pcs ν K).b : ℝ) ^ (pcs ν K).base.B) (Pk (pcs ν K).P (kOf k1 k2 false))
          ≤ C * (pcs ν K).Xr ^ (-θ))) := by
  obtain ⟨Cw, Kw, hCw, hKw, HW⟩ := claimP_eq9_weylstepU d hd0
  set τ : ℝ := 1 / (400 * (Kw + 1)) with hτdef
  have hτ : 0 < τ := by positivity
  have hτK : 2 * τ * Kw ≤ 1 / 100 := by
    rw [hτdef, show 2 * (1 / (400 * (Kw + 1))) * Kw = Kw / (200 * (Kw + 1)) by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine pregimeU_mono (pregimeU_and (eq9_basic2PU d)
    (pregimeU_and (eq9_widthsPU b hb d hd0 u hu τ hτ) (lGrowthPU_holds b hb d hd0 u hu))) ?_
  rintro pp ⟨⟨hη, hη', hχ, hχ1⟩, hwid, hLg⟩
  obtain ⟨θY, hθY, HY'⟩ := hLg 1 one_pos
  -- G large
  obtain ⟨n1, H1⟩ := claim_eq9_tend b hb (θY / 4) (by positivity) (max 2 ((Cw + 1) ^ (25 : ℕ)))
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb (θY / 4) (by positivity) (2 ^ (1 / (2 * τ)) + 2)
  obtain ⟨n3, H3⟩ := claim_eq9_tend b hb (θY / 4) (by positivity) 2
  refine ⟨τ * (θY / 4), by positivity, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νw, HWd⟩ := hwid P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY' P hPd hlead CP hCP ν1 bands hbands
  subst hPd
  have hd : 3 ≤ P.natDegree := hd0
  refine ⟨1, by norm_num, max (max νw νY) (max (max n1 n2) (max n3 1)),
    fun ν hν K hK => ?_⟩
  beta_reduce
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  intro hh M p c z k k1 k2 lb hk1 hk2 hexc
  have hνw : νw ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hn1 : n1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hν
  have hn2 : n2 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hν
  have hn3 : n3 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) hν
  set lab : Ctx := pc.lab (kOf k1 k2 lb) with hlab
  set P1 : ℤ[X] := Pk P (kOf k1 k2 false) with hP1
  have hk1pos : 1 ≤ kOf k1 k2 false := by
    have h1 : K ≤ k1 := (Finset.mem_Ico.1 hk1).1
    have := Kok_one_le hb hu hK
    show 1 ≤ k1; omega
  have hP1d : P1.natDegree = P.natDegree := by
    rw [hP1, Pk, Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ (by
      have : (1 : ℤ) ≤ (kOf k1 k2 false : ℤ) := by exact_mod_cast hk1pos
      omega), mul_one]
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  -- lower bound for G
  have hY : X ^ θY ≤ (pc.base.Y : ℝ) := by
    have h1 : X ^ θY ≤ (pc.base.L 1 : ℝ) := HY ν hνY K hK
    have h2 := claim_eq9_L_le_Y pc.base hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (pc.base.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (pc.base.L 1 : ℝ) ≤ max 1 (pc.base.Y : ℝ) := h2
    linarith
  have hθη : θY ≤ pc.base.η hh := by
    have hηH : pc.base.η pc.base.H ≤ pc.base.η hh := by
      unfold Ctx.η
      have : pc.base.pr.χ ^ (2 * pc.base.H) ≤ pc.base.pr.χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by
          have h2 : (hh : ℕ) < pc.bd.H := hh.2
          show 2 * (hh : ℕ) ≤ 2 * pc.bd.H; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (pc.base.Y : ℝ) ≤ X ^ pc.base.η pc.base.H := by
      show ((⌊X ^ pc.base.η pc.base.H⌋₊ : ℕ) : ℝ) ≤ X ^ pc.base.η pc.base.H
      exact Nat.floor_le (by positivity)
    have : X ^ θY ≤ X ^ pc.base.η pc.base.H := hY.trans hYle
    have := (Real.rpow_le_rpow_left_iff hX1').1 this
    linarith
  set Gn := pc.base.G hh with hGn
  have hGX : X ^ (θY / 4) ≤ (Gn : ℝ) := by
    have e1 : X ^ (θY / 2) ≤ X ^ (pc.base.η hh / 2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have e2 : X ^ (pc.base.η hh / 2) - 1 < (Gn : ℝ) := Nat.sub_one_lt_floor _
    have e3 : X ^ (θY / 2) = X ^ (θY / 4) * X ^ (θY / 4) := by rw [← Real.rpow_add hX0]; ring_nf
    have e4 := H3 ν hn3
    nlinarith
  have hG2 : 2 ≤ (Gn : ℝ) := le_trans (le_trans (le_max_left _ _) (H1 ν hn1)) hGX
  have hGpos : (0 : ℝ) < Gn := by linarith
  have hG1n : 1 ≤ Gn := by exact_mod_cast (by linarith : (1 : ℝ) ≤ Gn)
  have hGC : (Cw + 1) ^ (25 : ℕ) ≤ (Gn : ℝ) := le_trans (le_trans (le_max_right _ _) (H1 ν hn1)) hGX
  have hCw04 : Cw ≤ (Gn : ℝ) ^ (0.04 : ℝ) := by
    have : (Cw + 1) ≤ (Gn : ℝ) ^ (0.04 : ℝ) := by
      calc Cw + 1 = ((Cw + 1) ^ (25 : ℕ)) ^ (0.04 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hGC (by norm_num)
    linarith
  set T : ℝ := (Gn : ℝ) ^ (2 * τ) with hT
  have hT2 : 2 ≤ T := by
    have h := H2 ν hn2
    have hGb : 2 ^ (1 / (2 * τ)) ≤ (Gn : ℝ) := by linarith
    calc (2 : ℝ) = (2 ^ (1 / (2 * τ))) ^ (2 * τ) := by
          rw [← Real.rpow_mul (by norm_num)]; field_simp; norm_num
      _ ≤ T := Real.rpow_le_rpow (by positivity) hGb (by positivity)
  have hTK : T ^ Kw ≤ (Gn : ℝ) ^ (0.01 : ℝ) := by
    rw [hT, ← Real.rpow_mul hGpos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hCT : Cw * T ^ Kw ≤ (Gn : ℝ) ^ (0.05 : ℝ) := by
    calc Cw * T ^ Kw ≤ (Gn : ℝ) ^ (0.04 : ℝ) * (Gn : ℝ) ^ (0.01 : ℝ) :=
          mul_le_mul hCw04 hTK (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hGpos]; norm_num
  have hG05 : (Gn : ℝ) ^ (0.05 : ℝ) ≤ Gn := by
    calc (Gn : ℝ) ^ (0.05 : ℝ) ≤ (Gn : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = Gn := Real.rpow_one _
  -- the Weyl step for every linear twist
  set κ : ℝ := (k : ℝ) / (b : ℝ) ^ pc.base.B with hκ
  set q : ℤ := pc.base.q hh M with hq
  have hweyl : ∀ θ : ℝ, ‖∑ t ∈ Finset.range Gn,
      Spec.e (κ * (((derivative P1).eval (z - q * t) : ℤ) : ℝ) + θ * t)‖ ≤ Gn / T := by
    intro θ
    refine (HW P1 hP1d Gn T κ z q hT2 ((hCT.trans hG05)) ?_ θ).le
    intro v hv1 hvC
    unfold claimP_eq9_exc at hexc
    push_neg at hexc
    have h1 := hexc v hv1 (hvC.trans hCT)
    have e : (v : ℝ) * k * (pc.base.q hh M : ℝ) ^ 2 *
        (((hasseDeriv 2 (derivative (Pk pc.P (kOf k1 k2 false)))).eval z : ℤ) : ℝ) /
          (pc.b : ℝ) ^ pc.base.B =
        v * (κ * (q : ℝ) ^ 2 * (((hasseDeriv 2 (derivative P1)).eval z : ℤ) : ℝ)) := by
      rw [hκ, hq]; ring
    rw [e] at h1
    refine lt_of_le_of_lt ?_ h1
    rw [div_le_iff₀ (by positivity), ← Real.rpow_natCast, ← Real.rpow_add hGpos]
    calc Cw * T ^ Kw ≤ (Gn : ℝ) ^ (0.05 : ℝ) := hCT
      _ ≤ (Gn : ℝ) ^ ((-(1.9 : ℝ)) + ((2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  -- sizes
  obtain ⟨hδ, hPw⟩ := HWd ν hνw K hK (kOf k1 k2 lb) hh
  set S := lab.monos hh with hS
  set w : ℕ → ℝ := fun t => ∏ α ∈ S, max 0 (1 - dist1 (lab.fco hh M p c α * t) / lab.dco hh α)
    with hw
  have hnorm := claim_eq9_normalizer S Gn hG1n (fun α => lab.fco hh M p c α) (fun α => lab.dco hh α)
    (fun α hα => ⟨(hδ α hα).1, by linarith [(hδ α hα).2]⟩)
  have htent := claim_eq9_tentsum' S Gn (fun α => lab.fco hh M p c α) (fun α => lab.dco hh α) hδ
    (fun t => κ * (((derivative P1).eval (z - q * t) : ℤ) : ℝ)) (Gn / T) hweyl
  set Z : ℝ := ∑ t ∈ Finset.range Gn, w t with hZ
  set W : ℝ := (2 : ℝ) ^ (S.card + 1) * ∏ α ∈ S, (⌈4 / lab.dco hh α⌉₊ : ℝ) with hW
  have hW0 : 0 < W := by
    rw [hW]
    refine mul_pos (by positivity) (Finset.prod_pos fun α hα => ?_)
    have := (hδ α hα).1
    exact_mod_cast Nat.ceil_pos.2 (by positivity)
  have hZpos : 0 < Z := by
    have : (Gn : ℝ) ≤ W * Z := hnorm
    by_contra h0; push_neg at h0; nlinarith
  have heq : claimP_eq9_tsG pc.base (lab.dlaw hh M p c) hh M z κ P1 =
      Z⁻¹ * ‖∑ t ∈ Finset.range Gn, ((w t : ℝ) : ℂ) *
        Spec.e (κ * (((derivative P1).eval (z - q * t) : ℤ) : ℝ))‖ := by
    unfold claimP_eq9_tsG
    rw [← abs_of_pos (inv_pos.2 hZpos), ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hGl : lab.G hh = Gn := rfl
    simp only [Ctx.dlaw, Ctx.dwt, hw, hZ, hq, hGl, ← hS]
    push_cast
    ring
  change claimP_eq9_tsG pc.base (lab.dlaw hh M p c) hh M z κ P1 ≤ 1 * X ^ (-(τ * (θY / 4)))
  rw [heq, one_mul]
  have hfin : Z⁻¹ * ‖∑ t ∈ Finset.range Gn, ((w t : ℝ) : ℂ) *
      Spec.e (κ * (((derivative P1).eval (z - q * t) : ℤ) : ℝ))‖ ≤ (Gn : ℝ) ^ (-τ) := by
    calc _ ≤ Z⁻¹ * (Gn / T) := mul_le_mul_of_nonneg_left htent (by positivity)
      _ ≤ (W / Gn) * (Gn / T) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [inv_le_iff_one_le_mul₀ hZpos, div_mul_eq_mul_div, le_div_iff₀ hGpos]
          linarith [hnorm]
      _ = W / T := by field_simp
      _ ≤ (Gn : ℝ) ^ τ / T := by gcongr
      _ = (Gn : ℝ) ^ (-τ) := by
          rw [hT, div_eq_iff (by positivity), ← Real.rpow_add hGpos]; ring_nf
  refine hfin.trans ?_
  calc (Gn : ℝ) ^ (-τ) ≤ (X ^ (θY / 4)) ^ (-τ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hGX (by linarith)
    _ = X ^ (-(τ * (θY / 4))) := by rw [← Real.rpow_mul hX0.le]; ring_nf


end

end H4.IntPU

#print axioms H4.IntPU.eq9PU_of_F5
#print axioms H4.IntPU.eq9_widthsPU
#print axioms H4.IntPU.eq9_tweylPU
