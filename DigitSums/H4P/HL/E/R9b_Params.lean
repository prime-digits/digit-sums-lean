import DigitSums.H4P.HL.E.R9_Defs

/-!
# Node R9 (Duet E seat r9): the elementary parameter facts for Steps 5–6 of `lem:transfer-T1`

Paper: H4 v7.3 (`duetE-work/T2/h4v73.tex`), `lem:transfer-T1` l.332–334 (`L_0`, `q ≤ A^{D_*}`),
Step 3 l.343 (`L_3 = ⌊A_3^{-2D_*} M^k⌋`), Steps 5–6 l.347–349; `lem:majorant-m4` l.300 (box
sides and intervals of length `≥ (H_*')^{1/2}`).

`r9Params` : under R15's hypotheses on `w` (`w → ∞`, `W ≤ log X`), for every `ε > 0`, for all
large `X`, uniformly in the data: `R ≥ 1`; `(H_*')^{1/2} ≤ L_0`, `(H_*')^{1/2} ≤ L_3`,
`L_3 ≤ L_0` (`C_box ≥ 1`), `(H_*')^{1/2} ≤ N_*`; and for every `q ≤ A^{D_*}`:
`q L_0 ≤ ε N_*` and `q L_0 ≤ N_*`. The key estimate is `q L_0 ≤ W^{-(D_*+k)/κ} N_*`.
-/

open Finset Filter Real Topology
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8

namespace H4P.HL.E.R9

/-- `T^{1/2} ≤ ⌊W^{-e} T^k⌋` if `W ≥ 2`, `e ≥ 0`, `k ≥ 1`, `W^{2e+2} ≤ T`. -/
theorem sqrt_le_floor_r9 {W T e : ℝ} {k : ℕ} (hW : 2 ≤ W) (he : 0 ≤ e) (hk : 1 ≤ k)
    (hT : W ^ (2 * e + 2) ≤ T) :
    T ^ (1 / 2 : ℝ) ≤ (⌊W ^ (-e) * T ^ k⌋₊ : ℝ) := by
  have hW0 : 0 < W := by linarith
  have hWe1 : 1 ≤ W ^ (e + 1) := Real.one_le_rpow (by linarith) (by linarith)
  have hsq : W ^ (2 * e + 2) = W ^ (e + 1) * W ^ (e + 1) := by
    rw [← Real.rpow_add hW0]; congr 1; ring
  have hT1 : 1 ≤ T := by nlinarith
  have hT0 : 0 < T := by linarith
  set s : ℝ := T ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hT0.le _
  have hss : s * s = T := by rw [hs, ← Real.rpow_add hT0, add_halves, Real.rpow_one]
  have hWs : W ^ (e + 1) ≤ s := by nlinarith
  have hTk : T ≤ T ^ k := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ k := pow_le_pow_right₀ hT1 hk
  have hWneg : 0 ≤ W ^ (-e) := Real.rpow_nonneg hW0.le _
  have hcomb : W ^ (-e) * W ^ (e + 1) = W := by
    rw [← Real.rpow_add hW0]; norm_num
  have hA : 2 * s ≤ W ^ (-e) * T ^ k := by
    calc 2 * s ≤ W * s := mul_le_mul_of_nonneg_right hW hs0
      _ = W ^ (-e) * (W ^ (e + 1) * s) := by rw [← mul_assoc, hcomb]
      _ ≤ W ^ (-e) * (s * s) := by
          apply mul_le_mul_of_nonneg_left _ hWneg
          exact mul_le_mul_of_nonneg_right hWs hs0
      _ = W ^ (-e) * T := by rw [hss]
      _ ≤ W ^ (-e) * T ^ k := mul_le_mul_of_nonneg_left hTk hWneg
  have hs1 : 1 ≤ s := Real.one_le_rpow hT1 (by norm_num)
  have hfl := Nat.lt_floor_add_one (W ^ (-e) * T ^ k)
  linarith

/-- `(2H')^k ≤ N_*` for `k ≤ d`. -/
theorem twoHp_pow_le_Ns (d k w H : ℕ) (hkd : k ≤ d) (hHp : 1 ≤ Hp w H) :
    (2 * (Hp w H : ℝ)) ^ k ≤ (Ns d w H : ℝ) := by
  have h1 : (2 * Hp w H) ^ k ≤ (2 * Hp w H) ^ d := Nat.pow_le_pow_right (by omega) hkd
  have h2 : (2 * Hp w H) ^ d ≤ primorial w ^ (d - 1) * (2 * Hp w H) ^ d :=
    Nat.le_mul_of_pos_left _ (pow_pos (HL2a.primorial_pos _) _)
  have h3 : (2 * Hp w H) ^ k ≤ Ns d w H := by unfold Ns; exact h1.trans h2
  have h4 : (((2 * Hp w H) ^ k : ℕ) : ℝ) ≤ (Ns d w H : ℝ) := by exact_mod_cast h3
  push_cast at h4; exact h4

/-- **The parameter facts of Steps 5–6** (see the module docstring). -/
theorem r9Params (K : KappaData) (κ : ℝ) (hκ : 0 < κ) (Cbox : ℕ) (hCbox : 1 ≤ Cbox) (d k : ℕ)
    (hk : 1 ≤ k) (hkd : k ≤ d) (η : ℝ) (hη : 0 < η) (w : ℝ → ℕ)
    (hw : Tendsto w atTop atTop)
    (hWlog : ∀ᶠ X : ℝ in atTop, (primorial (w X) : ℝ) ≤ Real.log X) (ε : ℝ) (hε : 0 < ε) :
    EvU d η w fun X H _b _r =>
      1 ≤ Rpar κ (w X) H ∧ 1 ≤ L0 K κ k (w X) H ∧ 1 ≤ L3 K κ Cbox k (w X) H ∧
      (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ (L0 K κ k (w X) H : ℝ) ∧
      (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ (L3 K κ Cbox k (w X) H : ℝ) ∧
      L3 K κ Cbox k (w X) H ≤ L0 K κ k (w X) H ∧
      (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) ≤ (Ns d (w X) H : ℝ) ∧
      1 ≤ Ns d (w X) H ∧
      ∀ q : ℕ, (q : ℝ) ≤ qMax K κ (w X) →
        ((q * L0 K κ k (w X) H : ℕ) : ℝ) ≤ ε * Ns d (w X) H ∧
        q * L0 K κ k (w X) H ≤ Ns d (w X) H := by
  have hd : 1 ≤ d := le_trans hk hkd
  have hD0 : (0 : ℝ) ≤ K.Dstar := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hC1 : (1 : ℝ) ≤ Cbox := by exact_mod_cast hCbox
  set a0 : ℝ := (2 * K.Dstar + k) / κ with ha0
  set a3 : ℝ := (2 * Cbox * K.Dstar + k) / κ with ha3
  set c : ℝ := (K.Dstar + k) / κ with hc
  have ha0n : 0 ≤ a0 := div_nonneg (by positivity) hκ.le
  have ha03 : a0 ≤ a3 := by
    rw [ha0, ha3]
    refine div_le_div_of_nonneg_right ?_ hκ.le
    nlinarith
  have hc0 : 0 < c := by
    rw [hc]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact div_pos (by linarith) hκ
  set e : ℝ := 2 * a3 + 2 with he
  have he0 : 0 ≤ e := by rw [he]; linarith
  have hWtend : Tendsto (fun X => (primorial (w X) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun X => ?_) (tendsto_natCast_atTop_atTop.comp hw)
    show (w X : ℝ) ≤ _
    exact_mod_cast (le_primorial_self (n := w X))
  have hδ : Tendsto (fun X => (primorial (w X) : ℝ) ^ (-c)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hc0).comp hWtend
  have hm : 0 < min ε 1 := lt_min hε one_pos
  filter_upwards [hWlog, ev_logs η hη e, hWtend.eventually_ge_atTop 2,
    (tendsto_order.1 hδ).2 _ hm] with X hWX hlogs hW2 hδX
  intro H b r hv
  obtain ⟨hlog, h2, h3⟩ := hlogs
  rcases hv with ⟨hH1, hH2, -⟩
  obtain ⟨-, -, -, hHp3, hWe, -, hNs1⟩ :=
    inst_facts d hd X η e he0 (w X) H hlog h2 h3 hWX hH1 hH2
  set W : ℝ := (primorial (w X) : ℝ) with hWdef
  set T : ℝ := 2 * (Hp (w X) H : ℝ) with hT
  have hW0 : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hT3 : (6 : ℝ) ≤ T := by
    have : (3 : ℝ) ≤ Hp (w X) H := by exact_mod_cast hHp3
    rw [hT]; linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hHp1 : 1 ≤ Hp (w X) H := by omega
  have hTkN := twoHp_pow_le_Ns d k (w X) H hkd hHp1
  have hTk1 : T ≤ T ^ k := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ k := pow_le_pow_right₀ hT1 hk
  have hsT : T ^ (1 / 2 : ℝ) ≤ T := by
    calc T ^ (1 / 2 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
      _ = T := Real.rpow_one T
  have hL0def : L0 K κ k (w X) H = ⌊W ^ (-a0) * T ^ k⌋₊ := rfl
  have hL3def : L3 K κ Cbox k (w X) H = ⌊W ^ (-a3) * T ^ k⌋₊ := rfl
  have hWa0 : W ^ (2 * a0 + 2) ≤ T := by
    refine le_trans ?_ hWe
    exact Real.rpow_le_rpow_of_exponent_le hW1 (by rw [he]; linarith)
  have hWa3 : W ^ (2 * a3 + 2) ≤ T := by rw [← he]; exact hWe
  have hR1 : 1 ≤ Rpar κ (w X) H := by
    unfold Rpar; exact Real.one_le_rpow hT1 hκ.le
  have hL30 : L3 K κ Cbox k (w X) H ≤ L0 K κ k (w X) H := by
    rw [hL0def, hL3def]
    apply Nat.floor_le_floor
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
  have hLA : (L0 K κ k (w X) H : ℝ) ≤ W ^ (-a0) * T ^ k := by
    rw [hL0def]; exact Nat.floor_le (by positivity)
  have hqL : ∀ q : ℕ, (q : ℝ) ≤ qMax K κ (w X) →
      ((q * L0 K κ k (w X) H : ℕ) : ℝ) ≤ min ε 1 * Ns d (w X) H := by
    intro q hq
    have hqM : qMax K κ (w X) = W ^ ((K.Dstar : ℝ) / κ) := by
      unfold qMax
      rw [← Real.rpow_mul hW0.le]
      congr 1; ring
    have hcomb : W ^ ((K.Dstar : ℝ) / κ) * W ^ (-a0) = W ^ (-c) := by
      rw [← Real.rpow_add hW0]
      congr 1
      rw [ha0, hc]
      field_simp
      ring
    have hδle : W ^ (-c) ≤ min ε 1 := hδX.le
    push_cast
    calc (q : ℝ) * (L0 K κ k (w X) H : ℝ)
        ≤ W ^ ((K.Dstar : ℝ) / κ) * (W ^ (-a0) * T ^ k) :=
          mul_le_mul (hq.trans (le_of_eq hqM)) hLA (Nat.cast_nonneg _) (by positivity)
      _ = W ^ (-c) * T ^ k := by rw [← mul_assoc, hcomb]
      _ ≤ min ε 1 * Ns d (w X) H :=
          mul_le_mul hδle hTkN (by positivity) hm.le
  have hs1 : (1 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
  have hsL0 : T ^ (1 / 2 : ℝ) ≤ (L0 K κ k (w X) H : ℝ) := by
    rw [hL0def]; exact sqrt_le_floor_r9 hW2 ha0n hk hWa0
  have hsL3 : T ^ (1 / 2 : ℝ) ≤ (L3 K κ Cbox k (w X) H : ℝ) := by
    rw [hL3def]; exact sqrt_le_floor_r9 hW2 (ha0n.trans ha03) hk hWa3
  have hL01 : (1 : ℝ) ≤ (L0 K κ k (w X) H : ℝ) := hs1.trans hsL0
  have hL31 : (1 : ℝ) ≤ (L3 K κ Cbox k (w X) H : ℝ) := hs1.trans hsL3
  refine ⟨hR1, by exact_mod_cast hL01, by exact_mod_cast hL31, hsL0, hsL3, hL30, ?_, hNs1,
    fun q hq => ⟨?_, ?_⟩⟩
  · exact hsT.trans (hTk1.trans hTkN)
  · exact (hqL q hq).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  · have h := (hqL q hq).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
    rw [one_mul] at h
    exact_mod_cast h

end H4P.HL.E.R9
