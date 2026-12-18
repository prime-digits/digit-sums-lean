import DigitSums.H4P.HL.E.H0d_Children

/-!
# Node H0d.2 (Duet E seat): R15 (the contradiction of `sec:bottom-up`) over a general range

Paper: v7.3 (`notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex`), proof of Theorems 1.1/1.2, the
contradiction argument (v7.1 l.531–558, the same text in v7.3 Section 3).

D's `R15.vbuSmall_k_of_nodes` proves, for one step `k`, `max_{(b,r) adm} Ṽ^bu_k = o(1)`
uniformly in `X^η ≤ H ≤ X^{1/d}`, from the child statements in that range. Its proof is
pointwise in `(X, H, b, r)` once `X` is large: the range enters only through `R15.Valid` (to feed
the children) and through `inst_facts` (which needs `X^η ≤ H ≤ X^{1/d}`). So the same proof works
over any range `Rg` with `Rg X H ⇒ X^η ≤ H ≤ X^{1/d}` for large `X`; this file is that proof,
copied from D with three changes: `Valid ↦ ValidG`, the extra filter `hRg`, and `ParsevalSum`
taken directly as a child (D derives it from `ParsevalSharp` + `BoundaryStrip`, and D's R13 file
derives it from `PairCorrMS`; here `H0d_Children.parsevalSumG_of_pairCorrG`).

Main result: `vbuSmallG_k_of_nodes`. Taking `Rg = NatRg d` gives step `k` at the natural scale
`H = ⌊X^{1/d}⌋` only, which is what item (2) of `thm:main-grh` needs for `k = 1`.
-/

open Finset Filter Topology Real
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3
open H4P.HL.D.R15

namespace H4P.HL.E.H0d

/-- The child statements of node R15 at one `k`, over the range `Rg`. -/
structure NodeHypsG (K : KappaData) (κ : ℝ) (d k : ℕ) (Rg : ℝ → ℕ → Prop) (w : ℝ → ℕ) :
    Prop where
  /-- Selberg's upper sieve (l.534). -/
  second : SecondMomentG d k Rg w
  /-- R9, applied with R8's admissibility (l.538–543). -/
  transfer : TransferT1G K κ d k Rg w
  /-- R10, Peluse [Pel20, Thm 3.3] (l.545). -/
  peluse : PeluseStepG K d k Rg w
  /-- R13 with the boundary strip and `z = u + n` (l.552–558), for `b' ≤ ⌊B_Pel⌋₊`. -/
  parsum : ParsevalSumBG K κ d k Rg w

set_option maxHeartbeats 1600000 in
/-- **Node R15 (l.531–558), for one `k`, over a range `Rg`** (D's `vbuSmall_k_of_nodes` with
`X^η ≤ H ≤ X^{1/d}` replaced by `Rg X H`, assuming `Rg X H ⇒ X^η ≤ H ≤ X^{1/d}` for large `X`):
`max_{(b,r) adm} Ṽ^bu_k(X;b,r,w(X)) → 0` uniformly in `H` with `Rg X H`. -/
theorem vbuSmallG_k_of_nodes (K : KappaData) (κ : ℝ) (hκ : K.Admissible κ) (d k : ℕ)
    (hd : 2 ≤ d) (hk : 1 ≤ k) (hkd : k ≤ d) (η : ℝ) (hη : 0 < η) (Rg : ℝ → ℕ → Prop)
    (hRg : ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, Rg X H → X ^ η ≤ (H : ℝ) ∧ (H : ℝ) ≤ X ^ (1 / (d : ℝ)))
    (w : ℝ → ℕ) (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X)
    (hN : NodeHypsG K κ d k Rg w) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, Rg X H →
        C3.R5BU.VmaxAllBU d k (w X) X H ≤ ε := by
  classical
  intro ε hε
  obtain ⟨C, hSMev⟩ := hN.second
  obtain ⟨Cs, hCs, hTall⟩ := hN.transfer
  set C' : ℝ := max C 0 with hC'def
  have hC' : 0 ≤ C' := le_max_right _ _
  set K0 : ℝ := 3 * (2 ^ d + 2) with hK0def
  have hK0 : 0 < K0 := by positivity
  set δ : ℝ := min 1 (ε / (12 * K0)) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδle : δ ≤ 1 := min_le_left _ _
  set δ1 : ℝ := min 1 ((Cs ^ (d + 1))⁻¹ * δ / 2) with hδ1def
  have hδ1 : 0 < δ1 := lt_min one_pos (by positivity)
  obtain ⟨Q, c, c0, hc, hc0, hPev⟩ := hN.peluse δ1 hδ1 (min_le_left _ _)
  set σ : ℝ := Cs * c0 / (4 * Real.sqrt 2) with hσdef
  have hσ : 0 < σ := by positivity
  set εT : ℝ := min 1 (σ ^ 2) with hεTdef
  have hεT : 0 < εT := lt_min one_pos (by positivity)
  have hTev := hTall δ hδ hδle εT hεT (min_le_left _ _)
  set Bn : ℕ := ⌊K.Bpel⌋₊ with hBndef
  set εP : ℝ := σ ^ 2 * (ε / 12) ^ 2 / ((Q * Bn + 1) * (C' + 1)) with hεPdef
  have hεP : 0 < εP := by positivity
  have hParev := hN.parsum Q εP hεP
  set e : ℝ := (2 * K.Dstar + k) / κ with hedef
  have he : 0 ≤ e := div_nonneg (by positivity) hκ.pos.le
  -- thresholds for `W(X)` and `w(X)`
  have hcδ : 0 < c * δ1 ^ K.Cpel := mul_pos hc (Real.rpow_pos_of_pos hδ1 _)
  set Wthr : ℝ := max (Q : ℝ) (max 1 (4 / (c * δ1 ^ K.Cpel * c0))) with hWthr
  set T1 : ℝ := 9 * (2 ^ d + 2) * (C' + 1) / (ε / 12) ^ 2 with hT1def
  have hT1 : 0 < T1 := by positivity
  have hWtend : Tendsto (fun X => (primorial (w X) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun X => ?_) (tendsto_natCast_atTop_atTop.comp hw)
    show (w X : ℝ) ≤ _
    exact_mod_cast (le_primorial_self (n := w X))
  have hwR : Tendsto (fun X => (w X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hw
  filter_upwards [hSMev, hTev, hPev, hParev, hWlog, ev_logs η hη e,
    hWtend.eventually_ge_atTop Wthr, hwR.eventually_ge_atTop (max 1 (T1 ^ 2)), hRg]
    with X hSMX hTX hPX hParX hWX hlogs hWb hwb hRgX
  obtain ⟨hlog, h2, h3⟩ := hlogs
  intro H hRH
  obtain ⟨hH1, hH2⟩ := hRgX H hRH
  unfold C3.R5BU.VmaxAllBU
  split_ifs with hne
  swap; · exact hε.le
  refine sup'_le _ _ fun p hp => ?_
  obtain ⟨r, b⟩ := p
  have hval : ValidG d Rg w X H b r := ⟨hRH, hp⟩
  obtain ⟨hX0, hXp1, hWXp, hHp3, hWe2, hNsX, hNs1⟩ :=
    inst_facts d (by omega) X η e he (w X) H hlog h2 h3 hWX hH1 hH2
  have hrr : r ∈ Icc 1 (primorial (w X)) := by
    unfold C3.R5BU.admPairsBU at hp
    exact (mem_product.1 (mem_filter.1 hp).1).1
  have hV := Vbu_le_fubini d k (w X) X hX0 H b r (mem_Icc.1 hrr).1 (mem_Icc.1 hrr).2 hd hk hkd hHp3
  -- notation
  set W : ℝ := ((primorial (w X) : ℕ) : ℝ) with hWdef
  have hW1 : 1 ≤ W := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hWb)
  have hW0 : 0 < W := by linarith
  set X' := Xp (w X) X with hX'def
  have hX'0 : 0 < X' := by linarith
  set Y := yWin X' with hYdef
  set E := H4P.HL.D.R15.Ew (w X) X with hEdef
  set U := uWin X' (Ns d (w X) H) with hUdef
  set Φ := Phi d k (w X) X H b r with hΦdef
  have hEY : E ⊆ Y := Ew_subset_yWin (w X) X hX'0.le
  -- second moment
  have hSM : ∑ y ∈ Y, ∑ u ∈ U, Φ y u ^ 2 ≤ C' * X' ^ 2 :=
    (hSMX H b r hval).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  -- cards
  have hYc := card_yWin_le X' hXp1
  have hUc : ((#U : ℕ) : ℝ) ≤ (2 ^ d + 2) * X' := by
    have := card_uWin_le X' (Ns d (w X) H) hX'0.le
    nlinarith
  have hYU : ((#Y : ℕ) : ℝ) * #U ≤ K0 * X' ^ 2 := by
    rw [hK0def]
    calc ((#Y : ℕ) : ℝ) * #U ≤ (3 * X') * ((2 ^ d + 2) * X') :=
          mul_le_mul hYc hUc (Nat.cast_nonneg _) (by positivity)
      _ = 3 * (2 ^ d + 2) * X' ^ 2 := by ring
  have hw1 : (1 : ℝ) ≤ w X := le_trans (le_max_left _ _) hwb
  have hsqw : Real.sqrt (w X) ≤ X' := by
    have h1 : Real.sqrt (w X) ≤ w X := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h2 : (w X : ℝ) ≤ W := by rw [hWdef]; exact_mod_cast (le_primorial_self (n := w X))
    linarith
  have hsqw0 : 0 < Real.sqrt (w X) := Real.sqrt_pos.2 (by linarith)
  have hEc : ((#E : ℕ) : ℝ) ≤ 9 * X' / Real.sqrt (w X) := card_EwCont_le_mul _ _ hw1 hsqw
  set e1 : ℝ := 9 * (2 ^ d + 2) / Real.sqrt (w X) with he1def
  have he1 : 0 ≤ e1 := by positivity
  have hEU : ((#E : ℕ) : ℝ) * #U ≤ e1 * X' ^ 2 := by
    calc ((#E : ℕ) : ℝ) * #U ≤ (9 * X' / Real.sqrt (w X)) * ((2 ^ d + 2) * X') :=
          mul_le_mul hEc hUc (Nat.cast_nonneg _) (by positivity)
      _ = e1 * X' ^ 2 := by rw [he1def]; ring
  -- `L_0` facts
  set Lz := L0 K κ k (w X) H with hLzdef
  set Hk : ℝ := (2 * (Hp (w X) H : ℝ)) ^ k with hHkdef
  have h2Hp1 : (1 : ℝ) ≤ 2 * (Hp (w X) H : ℝ) := by
    have : (3 : ℝ) ≤ Hp (w X) H := by exact_mod_cast hHp3
    linarith
  have hHk0 : 0 < Hk := by positivity
  have hHk1 : 2 * (Hp (w X) H : ℝ) ≤ Hk := by
    rw [hHkdef]
    calc 2 * (Hp (w X) H : ℝ) = (2 * (Hp (w X) H : ℝ)) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ h2Hp1 hk
  have hWneg : W ^ (-e) = (W ^ e)⁻¹ := Real.rpow_neg hW0.le e
  have hLzle : (Lz : ℝ) ≤ W ^ (-e) * Hk := Nat.floor_le (by positivity)
  have hLz1 : 1 ≤ Lz := by
    apply Nat.le_floor
    rw [hWneg, Nat.cast_one, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hW0 e), one_mul]
    linarith
  have hHkNs : Hk ≤ Ns d (w X) H := by
    unfold Ns; push_cast
    calc Hk ≤ (2 * (Hp (w X) H : ℝ)) ^ d := pow_le_pow_right₀ h2Hp1 hkd
      _ = 1 * (2 * (Hp (w X) H : ℝ)) ^ d := (one_mul _).symm
      _ ≤ W ^ (d - 1) * (2 * (Hp (w X) H : ℝ)) ^ d :=
          mul_le_mul_of_nonneg_right (one_le_pow₀ hW1) (by positivity)
  -- the covering of the bad set
  have hcov : ∀ p ∈ ((Y \ E) ×ˢ U).filter (fun p => δ ≤ |Φ p.1 p.2|),
      ∃ q ∈ Icc 1 Q, ∃ b' ∈ Icc 1 Bn, σ ^ 2 ≤
        U1sq (Ns d (w X) H) (q * primorial (w X) ^ b') Lz (FkU d k (w X) X H b r p.1 p.2) := by
    rintro ⟨y, u⟩ hp
    obtain ⟨hp1, hδΦ⟩ := mem_filter.1 hp
    obtain ⟨hy, hu⟩ := mem_product.1 hp1
    obtain ⟨G, hGb, hGlow, hGcl⟩ := hTX H b r hval y hy u hu hδΦ
    have hG1 : δ1 ≤ |pelG d k (w X) H r G| := (min_le_right _ _).trans hGlow
    obtain ⟨q', hq', b', hb', N', hN'1, hN'lb, hpel⟩ := hPX H b r hval G hGb hG1
    refine ⟨q', hq', b', hb', ?_⟩
    set q : ℕ := q' * primorial (w X) ^ b' with hqdef
    have hq'1 := (mem_Icc.1 hq').1
    have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (HL2a.primorial_pos _).ne'))
    have hqR : (q : ℝ) ≤ qMax K κ (w X) := by
      unfold qMax; rw [hqdef]; push_cast
      refine hκ.q_le_A_pow hW1 (le_trans (le_max_left _ _) hWb)
        (by exact_mod_cast (mem_Icc.1 hq').2) ?_
      exact (Nat.cast_le.2 (mem_Icc.1 hb').2).trans (Nat.floor_le K.Bpel_nonneg)
    -- `q L_0 ≤ N_*`
    have hqmax_eq : qMax K κ (w X) = W ^ ((K.Dstar : ℝ) / κ) := by
      unfold qMax; rw [← Real.rpow_mul hW0.le]; congr 1; ring
    have hqL : q * Lz ≤ Ns d (w X) H := by
      have hD : (K.Dstar : ℝ) / κ ≤ e := by
        rw [hedef]; apply div_le_div_of_nonneg_right _ hκ.pos.le
        have : (0 : ℝ) ≤ K.Dstar := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        linarith
      have hR : (q : ℝ) * Lz ≤ Ns d (w X) H := by
        calc (q : ℝ) * Lz ≤ W ^ ((K.Dstar : ℝ) / κ) * (W ^ (-e) * Hk) := by
              rw [← hqmax_eq]
              exact mul_le_mul hqR hLzle (Nat.cast_nonneg _)
                (le_trans (by positivity) hqR)
          _ = W ^ ((K.Dstar : ℝ) / κ - e) * Hk := by
              rw [← mul_assoc, ← Real.rpow_add hW0]; ring_nf
          _ ≤ 1 * Hk := by
              refine mul_le_mul_of_nonneg_right ?_ hHk0.le
              exact Real.rpow_le_one_of_one_le_of_nonpos hW1 (by linarith)
          _ ≤ Ns d (w X) H := by rw [one_mul]; exact hHkNs
      exact_mod_cast hR
    -- R11
    have hR11 := peluse_to_U1 (Ns d (w X) H) q Lz N' hNs1 hLz1 hN'1 hqL (G k) (hGb.1 k)
      (hGb.2 k) (Icc (1 - ((q' * primorial (w X) ^ b' * N' : ℕ) : ℤ)) (Ns d (w X) H))
    have hpel' := hpel.trans hR11
    -- `L_0 / N' ≤ c₀/4`
    have hratio := hκ.L0_div_N'_le (W := W) (c := c) (δ := δ1) (Hk := Hk) (L0 := (Lz : ℝ))
      (N' := (N' : ℝ)) (k := (k : ℝ)) hW1 (Nat.cast_nonneg _) hc hδ1 hHk0 (Nat.cast_nonneg _)
      hLzle hN'lb
    have hW2 : W ^ (-2 : ℝ) / (c * δ1 ^ K.Cpel) ≤ c0 / 4 := by
      have hWt : 4 / (c * δ1 ^ K.Cpel * c0) ≤ W :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hWb)
      have hWm2 : W ^ (-2 : ℝ) ≤ W⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num)
      rw [div_le_iff₀ hcδ]
      calc W ^ (-2 : ℝ) ≤ W⁻¹ := hWm2
        _ ≤ (4 / (c * δ1 ^ K.Cpel * c0))⁻¹ := inv_anti₀ (by positivity) hWt
        _ = c0 / 4 * (c * δ1 ^ K.Cpel) := by field_simp
    have hN'0 : (0 : ℝ) < N' := by exact_mod_cast hN'1
    have hLN : 2 * (Lz : ℝ) / N' ≤ c0 / 2 := by
      have := hratio.trans hW2
      rw [mul_div_assoc]; linarith
    have hsqG : c0 / (2 * Real.sqrt 2) ≤ Real.sqrt (U1sq (Ns d (w X) H) q Lz (G k)) := by
      have hs2 : 0 < Real.sqrt 2 := by positivity
      rw [div_le_iff₀ (by positivity)]
      have h := hpel'
      calc c0 ≤ 2 * (Real.sqrt 2 * Real.sqrt (U1sq (Ns d (w X) H) q Lz (G k))) := by linarith
        _ = _ := by ring
    -- triangle inequality with R9's closeness
    have hcl := hGcl q hq1 hqR
    have htri := sqrt_U1sq_smul_le (Ns d (w X) H) q Lz Cs (FkU d k (w X) X H b r y u) (G k)
    rw [U1sq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCs.le] at htri
    have hsqT : Real.sqrt (U1sq (Ns d (w X) H) q Lz
        (fun n => FkU d k (w X) X H b r y u n - Cs * G k n)) ≤ σ := by
      rw [Real.sqrt_le_left hσ.le]
      exact hcl.trans (min_le_right _ _)
    have hkey : σ ≤ Real.sqrt (U1sq (Ns d (w X) H) q Lz (FkU d k (w X) X H b r y u)) := by
      have h2σ : Cs * (c0 / (2 * Real.sqrt 2)) = 2 * σ := by
        rw [hσdef]; field_simp; ring
      have := mul_le_mul_of_nonneg_left hsqG hCs.le
      linarith
    exact (Real.le_sqrt hσ.le (U1sq_nonneg _ _ _ _)).1 hkey
  -- the union bound
  have hbad := card_bad_le ((Y \ E) ×ˢ U) (((Y \ E) ×ˢ U).filter (fun p => δ ≤ |Φ p.1 p.2|))
    (filter_subset _ _) Q Bn
    (fun p q b' => U1sq (Ns d (w X) H) (q * primorial (w X) ^ b') Lz
      (FkU d k (w X) X H b r p.1 p.2))
    (fun _ _ _ _ => U1sq_nonneg _ _ _ _) (σ ^ 2) (εP * X' ^ 2) (by positivity) hcov
    (fun q hq b' hb' => by
      rw [sum_product' (f := fun y u => U1sq (Ns d (w X) H) (q * primorial (w X) ^ b') Lz
        (FkU d k (w X) X H b r y u))]
      exact hParX H b r hval q hq b' hb')
  set e2 : ℝ := Q * Bn * εP / σ ^ 2 with he2def
  have hbad' : ((((Y \ E) ×ˢ U).filter fun p => δ ≤ |Φ p.1 p.2|).card : ℝ) ≤ e2 * X' ^ 2 := by
    rw [he2def, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hsplit := split_bound Y E U hEY Φ X' C' K0 e1 e2 δ hX'0 hδ.le he1 (by positivity) hSM
    hYU hEU hbad'
  -- assemble
  have hRHS : RHS d k (w X) X H b r = (1 / X' ^ 2) * ∑ y ∈ Y, ∑ u ∈ U, Φ y u := by
    unfold RHS; rw [← mul_sum, ← mul_assoc]; congr 1; ring
  have hA : Real.sqrt (e1 * C') ≤ ε / 12 := by
    rw [Real.sqrt_le_left (by positivity)]
    have hT1w : T1 ≤ Real.sqrt (w X) := by
      rw [Real.le_sqrt hT1.le (by positivity)]; exact le_trans (le_max_right _ _) hwb
    rw [he1def, div_mul_eq_mul_div, div_le_iff₀ hsqw0]
    calc 9 * (2 ^ d + 2) * C' ≤ 9 * (2 ^ d + 2) * (C' + 1) := by
          have : (0 : ℝ) < 9 * (2 ^ d + 2) := by positivity
          nlinarith
      _ = (ε / 12) ^ 2 * T1 := by rw [hT1def]; field_simp
      _ ≤ (ε / 12) ^ 2 * Real.sqrt (w X) := mul_le_mul_of_nonneg_left hT1w (by positivity)
  have hB : δ * K0 ≤ ε / 12 := by
    have : δ ≤ ε / (12 * K0) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hC : Real.sqrt (e2 * C') ≤ ε / 12 := by
    rw [Real.sqrt_le_left (by positivity), he2def, hεPdef]
    have hQB : (0 : ℝ) ≤ Q * Bn := by positivity
    rw [show (Q : ℝ) * Bn * (σ ^ 2 * (ε / 12) ^ 2 / ((Q * Bn + 1) * (C' + 1))) / σ ^ 2 * C' =
        (ε / 12) ^ 2 * ((Q * Bn) / (Q * Bn + 1)) * (C' / (C' + 1)) by field_simp]
    have h1 : (Q : ℝ) * Bn / (Q * Bn + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have h2 : C' / (C' + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc (ε / 12) ^ 2 * ((Q * Bn) / (Q * Bn + 1)) * (C' / (C' + 1))
        ≤ (ε / 12) ^ 2 * 1 * 1 := by gcongr
      _ = (ε / 12) ^ 2 := by ring
  show C3.R5BU.Vbu d k (w X) X H b r ≤ ε
  calc C3.R5BU.Vbu d k (w X) X H b r ≤ 4 * RHS d k (w X) X H b r := hV
    _ = 4 * ((1 / X' ^ 2) * ∑ y ∈ Y, ∑ u ∈ U, Φ y u) := by rw [hRHS]
    _ ≤ 4 * (Real.sqrt (e1 * C') + δ * K0 + Real.sqrt (e2 * C')) := by linarith
    _ ≤ ε := by linarith

end H4P.HL.E.H0d
