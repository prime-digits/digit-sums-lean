import DigitSums.H4P.HL.E.T1P34Size

/-!
# T1P34 (closing one point): the parameters and `|E_{[N_*]} (μ - 1) ∏ c_l| ≤ η'`

The accuracy parameters (`epsA`, `tPar`, `epsF`), the exponents (`eQ`, `gPar`) and the forms
constant (`CcPar`) are explicit functions of `(K_t, K', η', m, D', s_0, d, C_box)`; `point_final`
closes one point of `Prop34Node` from `MajorantM4` at that point, the size facts and the uniform
[TZ18, Thm 2.6] provider.
-/

open Finset Filter Real MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R9

namespace H4P.HL.E.T1Dens

open H4P.HL.E.R9f.CFZBox
open T1Core (aOf SOf hBox Mbox ntz PolyFamOK)

noncomputable def epsA (Kp : ℕ) (ηp : ℝ) : ℝ := ηp / (192 * 2 ^ (Kp + 1))
noncomputable def C1K (Kt : ℕ) : ℝ := 1 + 2 * Kt * (3 * Kt + 1) + Kt * Kt * (6 * Kt + 1)
noncomputable def tPar (Kt Kp : ℕ) (ηp : ℝ) : ℝ :=
  min (epsA Kp ηp ^ 2 / C1K Kt) (ηp / (64 * (Kt : ℝ) ^ (Kp + 1) * (3 * (Kp + 1) * Kt + 1)))
noncomputable def epsF (m D' Kt Kp : ℕ) (ηp : ℝ) : ℝ :=
  min 1 ((tPar Kt Kp ηp / 6) ^ (2 ^ (m + (D' + D'))))
noncomputable def eQ (c1 : ℝ) (m Kt Kp : ℕ) : ℝ := c1 * m * ((Kp + 3) * Kt : ℕ)
noncomputable def gPar (c1 : ℝ) (m d : ℕ) : ℝ := 2 * c1 * m + 4 * m + 2 * d
def c0N (m D' d s0 : ℕ) : ℕ := (m + (D' + D')) * (1 + (d - 1 + 1) ^ (s0 + s0))
noncomputable def CcPar (c1 Cbox : ℝ) (m D' d s0 Kt Kp : ℕ) : ℝ :=
  eQ c1 m Kt Kp + |Cbox| + c0N m D' d s0 + ((s0 + s0 + 2 * (m + (D' + D')) + 1 : ℕ) : ℝ)
noncomputable def CstPar (m : ℕ) (t : ℝ) : ℝ := (8 * m / t + 4) ^ 2 + 2

theorem epsA_pos {Kp : ℕ} {ηp : ℝ} (h : 0 < ηp) : 0 < epsA Kp ηp := by unfold epsA; positivity
theorem C1K_pos (Kt : ℕ) : 0 < C1K Kt := by unfold C1K; positivity
theorem tPar_pos {Kt Kp : ℕ} {ηp : ℝ} (h : 0 < ηp) (hKt : 1 ≤ Kt) : 0 < tPar Kt Kp ηp := by
  unfold tPar
  have := epsA_pos (Kp := Kp) h
  have := C1K_pos Kt
  have : (0 : ℝ) < Kt := by exact_mod_cast hKt
  refine lt_min (by positivity) (by positivity)
theorem epsF_pos {m D' Kt Kp : ℕ} {ηp : ℝ} (h : 0 < ηp) (hKt : 1 ≤ Kt) :
    0 < epsF m D' Kt Kp ηp := by
  unfold epsF; have := tPar_pos (Kt := Kt) (Kp := Kp) h hKt
  exact lt_min one_pos (by positivity)

/-- `β ≤ t` for `ε ≤ min 1 ((t/6)^{2^{m+2D'}})`. -/
theorem betaB_le_t {m D' : ℕ} {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (h : ε ≤ min 1 ((t / 6) ^ (2 ^ (m + (D' + D'))))) : betaB m D' ε ≤ t := by
  have hε1 : ε ≤ 1 := h.trans (min_le_left _ _)
  have hεt : ε ≤ (t / 6) ^ (2 ^ (m + (D' + D'))) := h.trans (min_le_right _ _)
  set n := m + (D' + D')
  have hroot : ε ^ ((2 ^ n : ℕ) : ℝ)⁻¹ ≤ t / 6 := by
    calc ε ^ ((2 ^ n : ℕ) : ℝ)⁻¹ ≤ ((t / 6) ^ (2 ^ n)) ^ ((2 ^ n : ℕ) : ℝ)⁻¹ :=
          Real.rpow_le_rpow hε hεt (by positivity)
      _ = t / 6 := Real.pow_rpow_inv_natCast (by positivity) (by positivity)
  have term : ∀ D : ℕ, D ≤ n → (2 ^ (2 ^ D) * ε) ^ ((2 ^ D : ℕ) : ℝ)⁻¹ ≤ 2 * (t / 6) := by
    intro D hD
    rw [Real.mul_rpow (by positivity) hε]
    have h2 : ((2 : ℝ) ^ (2 ^ D)) ^ ((2 ^ D : ℕ) : ℝ)⁻¹ = 2 := by
      rw [show ((2 : ℝ) ^ (2 ^ D)) = (2 : ℝ) ^ ((2 ^ D : ℕ)) by rfl]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by positivity)
    rw [h2]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hroot) (by norm_num)
    refine Real.rpow_le_rpow_of_exponent_ge' hε hε1 (by positivity) ?_
    refine inv_anti₀ (by positivity) ?_
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hD
  unfold betaB
  have h1 := term m (by omega)
  have h2 := term (m + D') (by omega)
  have h3 := term (m + (D' + D')) le_rfl
  linarith

theorem d12_le {Kt : ℕ} {δ β t : ℝ} (hδ0 : 0 ≤ δ) (hβ0 : 0 ≤ β) (hδ : δ ≤ t) (hβ : β ≤ t) :
    d12 Kt δ β ≤ C1K Kt * t := by
  unfold d12 C1K
  have hK : (0 : ℝ) ≤ Kt := by positivity
  push_cast
  have h1 : (Kt : ℝ) * δ * 3 + β ≤ (3 * Kt + 1) * t := by nlinarith
  have h2 : (2 * (Kt : ℝ)) * δ * 3 + β ≤ (6 * Kt + 1) * t := by nlinarith
  have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Kt)
  have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ Kt * Kt)
  nlinarith

theorem sum_two_pow_le (K : ℕ) : ∑ l : Fin K, (2 : ℝ) ^ l.val ≤ 2 ^ K := by
  rw [Fin.sum_univ_eq_sum_range (fun l => (2 : ℝ) ^ l)]
  have := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) K
  rw [this]; norm_num

/-- **The numeric close.** -/
theorem final_numeric {Kt Kp k' m D' : ℕ} {ηp δ β : ℝ} (hηp : 0 < ηp) (hKt : 1 ≤ Kt)
    (hk' : k' ≤ Kp) (hδ0 : 0 ≤ δ) (hβ0 : 0 ≤ β) (hδ : δ ≤ tPar Kt Kp ηp)
    (hβ : β ≤ tPar Kt Kp ηp) :
    16 * ((Kt : ℝ) ^ (k' + 1) * (((k' + 1) * Kt : ℕ) * δ * 3 + β) +
      (∑ l : Fin (k' + 1), (2 : ℝ) ^ l.val) * Real.sqrt 3 *
        Real.sqrt (d12 Kt δ β + 2 * epsA Kp ηp ^ 2)) ≤ 3 * ηp / 4 := by
  set t := tPar Kt Kp ηp
  set εa := epsA Kp ηp
  have hεa : 0 < εa := epsA_pos hηp
  have ht0 : 0 < t := tPar_pos hηp hKt
  have hC1 := C1K_pos Kt
  have hKt1 : (1 : ℝ) ≤ Kt := by exact_mod_cast hKt
  -- second part
  have hd12 : d12 Kt δ β ≤ εa ^ 2 := by
    refine (d12_le hδ0 hβ0 hδ hβ).trans ?_
    have : t ≤ εa ^ 2 / C1K Kt := min_le_left _ _
    rw [le_div_iff₀ hC1] at this; linarith
  have hsq : Real.sqrt (d12 Kt δ β + 2 * εa ^ 2) ≤ Real.sqrt 3 * εa := by
    rw [show Real.sqrt 3 * εa = Real.sqrt (3 * εa ^ 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hεa.le]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h33 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hS := sum_two_pow_le (k' + 1)
  have hS' : (2 : ℝ) ^ (k' + 1) ≤ 2 ^ (Kp + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsec : (∑ l : Fin (k' + 1), (2 : ℝ) ^ l.val) * Real.sqrt 3 *
      Real.sqrt (d12 Kt δ β + 2 * εa ^ 2) ≤ 3 * 2 ^ (Kp + 1) * εa := by
    have h0 : 0 ≤ ∑ l : Fin (k' + 1), (2 : ℝ) ^ l.val := by positivity
    calc (∑ l : Fin (k' + 1), (2 : ℝ) ^ l.val) * Real.sqrt 3 *
          Real.sqrt (d12 Kt δ β + 2 * εa ^ 2)
        ≤ (∑ l : Fin (k' + 1), (2 : ℝ) ^ l.val) * Real.sqrt 3 * (Real.sqrt 3 * εa) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (∑ l : Fin (k' + 1), (2 : ℝ) ^ l.val) * (Real.sqrt 3 * Real.sqrt 3) * εa := by ring
      _ ≤ 2 ^ (Kp + 1) * 3 * εa := by
          rw [h33]; exact mul_le_mul_of_nonneg_right (by linarith) hεa.le
      _ = 3 * 2 ^ (Kp + 1) * εa := by ring
  have hεa' : 3 * 2 ^ (Kp + 1) * εa = ηp / 64 := by
    simp only [εa, epsA]; field_simp; ring
  -- first part
  have hfirst : (Kt : ℝ) ^ (k' + 1) * (((k' + 1) * Kt : ℕ) * δ * 3 + β) ≤ ηp / 64 := by
    have hKpow : (Kt : ℝ) ^ (k' + 1) ≤ (Kt : ℝ) ^ (Kp + 1) := pow_le_pow_right₀ hKt1 (by omega)
    have hc : (((k' + 1) * Kt : ℕ) : ℝ) ≤ (Kp + 1) * Kt := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k' + 1 ≤ Kp + 1))
        (by positivity)
    have hin : (((k' + 1) * Kt : ℕ) : ℝ) * δ * 3 + β ≤ (3 * (Kp + 1) * Kt + 1) * t := by
      have := mul_le_mul hc hδ hδ0 (by positivity)
      nlinarith
    have ht2 : t ≤ ηp / (64 * (Kt : ℝ) ^ (Kp + 1) * (3 * (Kp + 1) * Kt + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at ht2
    calc (Kt : ℝ) ^ (k' + 1) * (((k' + 1) * Kt : ℕ) * δ * 3 + β)
        ≤ (Kt : ℝ) ^ (Kp + 1) * ((3 * (Kp + 1) * Kt + 1) * t) :=
          mul_le_mul hKpow hin (by positivity) (by positivity)
      _ ≤ ηp / 64 := by nlinarith
  nlinarith

theorem EN_congr {N : ℕ} {f g : ℤ → ℝ} (h : ∀ n ∈ Icc (1 : ℤ) N, f n = g n) : EN N f = EN N g := by
  unfold EN; rw [sum_congr rfl h]

theorem two_le_two_eQ_g {c1 : ℝ} (hc1 : 1 ≤ c1) {m d Kt Kp : ℕ} (hd : 1 ≤ d) :
    2 ≤ 2 * (eQ c1 m Kt Kp + gPar c1 m d) := by
  unfold eQ gPar
  have hc0 : (0 : ℝ) ≤ c1 := by linarith
  have h1 : (0 : ℝ) ≤ c1 * m * ((Kp + 3) * Kt : ℕ) := by positivity
  have h2 : (0 : ℝ) ≤ 2 * c1 * m + 4 * m := by positivity
  have h3 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

set_option maxHeartbeats 4000000 in
/-- **Closing one point of `Prop34Node`.** -/
theorem point_final {χ : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ) (K : KappaData) {d : ℕ} (hd : 2 ≤ d)
    {s0 D' : ℕ} {Cbox c1 : ℝ} (hc1 : 1 ≤ c1) (hCc1 : Cbox ≤ c1) {Lmax : ℝ}
    (hLmax : ((2 ^ (K.Dstar + (D' + D')) : ℕ) : ℝ) ≤ Lmax)
    {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {Kp Kt : ℕ} (hKt : 1 ≤ Kt) {ηp : ℝ} (hηp : 0 < ηp)
    {v H b r j : ℕ} {y u : ℤ} (hj : j ≤ d)
    (hSF : SizeFacts κ d v H)
    (hY : Apar κ v ^ (2 * (eQ c1 K.Dstar Kt Kp + gPar c1 K.Dstar d)) *
      CstPar K.Dstar (tPar Kt Kp ηp) ≤ 2 * (Hp v H : ℝ))
    (hA : 24 / ηp ≤ Apar κ v)
    (hMPt : MPt d Lmax (CcPar c1 Cbox K.Dstar D' d s0 Kt Kp) χ v (Rpar κ v H) b r y u
      (ntz (Ns d v H)) ((2 * (Hp v H : ℝ)) ^ (1 / 2 : ℝ))
      (Apar κ v ^ CcPar c1 Cbox K.Dstar D' d s0 Kt Kp) (epsF K.Dstar D' Kt Kp ηp))
    (P : Fin D' → MvPolynomial (Fin s0) ℤ) (hP : PolyFamOK k d (Apar κ v ^ Cbox) P)
    (hTZ : ∀ g : (Fin D' → Bool) → ZMod (ntz (Ns d v H)) → ℝ,
      (∀ ω, ω ≠ (fun _ => false) → ∀ y, |g ω y| ≤ 1) →
      ∃ A : Approx (ntz (Ns d v H)) K.Dstar, TZOut (ntz (Ns d v H)) K.Dstar Kt
        ((Apar κ v ^ c1) ^ K.Dstar)
        ⌊(Apar κ v ^ c1) ^ (-(2 * (K.Dstar : ℝ))) * ((Mbox κ v H : ℕ) : ℝ) ^ k⌋₊
        (T1Core.Densify.AD (hBox s0 (Mbox κ v H)) (aOf P) (SOf D' (Mbox κ v H)) g)
        (epsA Kp ηp) A)
    {k' : ℕ} (hk' : k' ≤ Kp) (c : Fin k' → ℤ → ℝ)
    (hc : ∀ l, (∃ (q : ℕ) (s : ℤ → ℝ), 1 ≤ q ∧ (q : ℝ) ≤ qMax K κ v ∧ (∀ x, |s x| ≤ 1) ∧
        c l = u1Dual (Ns d v H) q (L3 K κ 2 k v H) s) ∨
      c l ∈ T1Core.boxDualFam (ntz (Ns d v H)) P (Mbox κ v H)) :
    |EN (Ns d v H) (fun n => (mu χ κ v H b r j y u n - 1) * ∏ l, c l n)| ≤ ηp := by
  classical
  obtain ⟨hA2, hN1, hR1, hHrM, hHr1, hMd⟩ := hSF
  set m := K.Dstar with hmdef
  have hm : 1 ≤ m := by have := K.two_le_Dstar; omega
  set A := Apar κ v with hAdef
  set W : ℝ := (primorial v : ℝ) with hWdef
  have hW1 : 1 ≤ W := by have := HL2a.primorial_pos v; simp only [W]; exact_mod_cast this
  have hAW : A = W ^ (1 / κ) := rfl
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  set Y : ℝ := 2 * (Hp v H : ℝ) with hYdef
  set Hr : ℝ := Y ^ (1 / 2 : ℝ) with hHrdef
  set N := Ns d v H with hNdef
  set Nt := ntz N with hNtdef
  have : NeZero Nt := T1Core.ntz_neZero N
  obtain ⟨hNt8, hNt16⟩ := T1Core.eight_lt_ntz N hN1
  set M := Mbox κ v H with hMdef
  set AT : ℝ := A ^ c1 with hATdef
  have hAAT : A ≤ AT := by
    calc A = A ^ (1 : ℝ) := (Real.rpow_one A).symm
      _ ≤ A ^ c1 := Real.rpow_le_rpow_of_exponent_le hA1 hc1
  have hAT1 : 1 ≤ AT := hA1.trans hAAT
  set t := tPar Kt Kp ηp with htdef
  have ht0 : 0 < t := tPar_pos hηp hKt
  set εf := epsF m D' Kt Kp ηp with hεfdef
  have hεf0 : 0 < εf := epsF_pos hηp hKt
  have hεf1 : εf ≤ 1 := min_le_left _ _
  set Cc := CcPar c1 Cbox m D' d s0 Kt Kp with hCcdef
  set e : ℕ := (Kp + 3) * Kt
  set eq := eQ c1 m Kt Kp with heqdef
  set g := gPar c1 m d with hgdef
  have heq0 : 0 ≤ eq := by
    simp only [eq, eQ]; have : (0 : ℝ) ≤ c1 := by linarith
    positivity
  have hg0 : 0 ≤ g := by
    simp only [g, gPar]; have : (0 : ℝ) ≤ c1 := by linarith
    positivity
  have hCst2 : 2 ≤ CstPar m t := by unfold CstPar; nlinarith [sq_nonneg (8 * (m : ℝ) / t + 4)]
  -- `Y` large
  have hAE1 : 1 ≤ A ^ (2 * (eq + g)) := Real.one_le_rpow hA1 (by positivity)
  have hY2 : 2 ≤ Y := by nlinarith
  have hY1 : 1 ≤ Y := by linarith
  have hY2A : 2 * A ^ 2 ≤ Y := by
    have h2 : A ^ 2 ≤ A ^ (2 * (eq + g)) := by
      rw [show A ^ 2 = A ^ ((2 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
      exact Real.rpow_le_rpow_of_exponent_le hA1 (by
        have := two_le_two_eQ_g hc1 (m := m) (Kt := Kt) (Kp := Kp) (by omega : 1 ≤ d)
        push_cast; linarith)
    nlinarith
  have hHrs : Hr = Real.sqrt Y := by rw [hHrdef, Real.sqrt_eq_rpow]
  -- lengths
  set Ltz : ℕ := ⌊AT ^ (-(2 * (m : ℝ))) * ((M : ℕ) : ℝ) ^ k⌋₊ with hLtzdef
  set L3v : ℕ := L3 K κ 2 k v H with hL3def
  set Lmin : ℕ := min Ltz L3v with hLmindef
  have hLtz_ge : A ^ (-g) * Y - 1 ≤ (Ltz : ℝ) := Ltz_ge hA2 hY1 hY2A hc1 m k d hk hkd
  have hL3b := L3_bounds hW1 hκ (by rw [← hAW]; exact hA2) hY1 hc1 m k d hk hkd
  rw [← hAW] at hL3b
  have hL3_ge : A ^ (-g) * Y - 1 ≤ (L3v : ℝ) := hL3b.1
  have hL3_le : (L3v : ℝ) ≤ Y ^ d / A := hL3b.2
  have hLmin_ge : A ^ (-g) * Y - 1 ≤ (Lmin : ℝ) := by
    simp only [Lmin, Nat.cast_min]; exact le_min hLtz_ge hL3_ge
  -- `q_m`, `Q_b`
  set qm : ℕ := ⌊AT ^ m⌋₊ with hqmdef
  have hqm1 : 1 ≤ qm := Nat.le_floor (by push_cast; exact one_le_pow₀ hAT1)
  set Qb : ℝ := ((qm ^ e : ℕ) : ℝ) with hQbdef
  have hqmA : (qm : ℝ) ≤ A ^ (c1 * m) := by
    refine (Nat.floor_le (by positivity)).trans ?_
    rw [Real.rpow_mul hA0.le, Real.rpow_natCast]
  have hQbA : Qb ≤ A ^ eq := by
    show ((qm ^ e : ℕ) : ℝ) ≤ A ^ (c1 * m * ((e : ℕ) : ℝ))
    rw [Nat.cast_pow]
    calc (qm : ℝ) ^ e ≤ (A ^ (c1 * m)) ^ e := pow_le_pow_left₀ (by positivity) hqmA e
      _ = A ^ (c1 * m * ((e : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
  have hQb1 : 1 ≤ Qb := by
    simp only [Qb]; exact_mod_cast Nat.one_le_pow _ _ hqm1
  -- `T`
  set T : ℕ := ⌈Hr⌉₊ with hTdef
  have hT_ge : Hr ≤ T := Nat.le_ceil Hr
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ T := hHr1.trans hT_ge
    exact_mod_cast this
  have hTM : T ≤ M := Nat.ceil_le.2 hHrM
  have hT2 : (T : ℝ) ≤ 2 * Real.sqrt Y := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Hr)
    rw [← hHrs]; linarith
  -- the clearing error
  obtain ⟨hLs, hL1, hδ⟩ := clearing_small hA2 hY1 heq0 hg0 ht0 m hY (by linarith) hQbA
    (by positivity) hT2 hLmin_ge
  have hLmin1 : 1 ≤ Lmin := by exact_mod_cast hL1
  have hLminHr : Hr ≤ Lmin := by rw [hHrs]; have := Real.sqrt_nonneg Y; linarith
  -- `N`
  have hNY : Y ^ d ≤ (N : ℝ) := by
    rw [hNdef, R8b.Ns_cast]
    have : (1 : ℝ) ≤ W ^ (d - 1) := one_le_pow₀ hW1
    have : 0 ≤ Y ^ d := by positivity
    nlinarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hLminL3 : (Lmin : ℝ) ≤ L3v := by exact_mod_cast min_le_right _ _
  have hLminN : Lmin ≤ N := by
    have : (Lmin : ℝ) ≤ N := by
      refine hLminL3.trans (hL3_le.trans ?_)
      rw [div_le_iff₀ hA0]; nlinarith
    exact_mod_cast this
  have hstripN : 6 * (Lmin : ℝ) / N ≤ ηp / 4 := by
    rw [div_le_iff₀ hN0]
    have h1 : (Lmin : ℝ) * A ≤ N := by
      have := mul_le_mul_of_nonneg_right (hLminL3.trans hL3_le) hA0.le
      rw [div_mul_cancel₀ _ hA0.ne'] at this; linarith
    have h2 : 24 ≤ ηp * A := by rw [div_le_iff₀ hηp] at hA; linarith
    have : (0 : ℝ) ≤ Lmin := by positivity
    nlinarith
  -- `M`
  have hM1 : 1 ≤ M := by have : (1 : ℝ) ≤ M := hHr1.trans hHrM; exact_mod_cast this
  have hMN : M ≤ N := by
    have : (M : ℝ) ≤ N := by
      have : (M : ℝ) ≤ (M : ℝ) ^ d := le_self_pow₀ (by exact_mod_cast hM1) (by omega)
      linarith
    exact_mod_cast this
  have hMNt' : (M : ℝ) ≤ Nt := by exact_mod_cast (by omega : M ≤ Nt)
  have hHrNt : Hr ≤ Nt := by linarith
  -- the forms constant
  have hCc : eq + |Cbox| + c0N m D' d s0 + ((s0 + s0 + 2 * (m + (D' + D')) + 1 : ℕ) : ℝ) = Cc :=
    rfl
  have hc0 : (m + (D' + D') : ℕ) ≤ c0N m D' d s0 := by
    unfold c0N; exact Nat.le_mul_of_pos_right _ (by omega)
  have hc0r : ((m + (D' + D') : ℕ) : ℝ) ≤ c0N m D' d s0 := by exact_mod_cast hc0
  have hAC1 : (c0N m D' d s0 : ℝ) * A ^ eq ≤ A ^ Cc :=
    const_mul_le_rpow hA2 _ (by
      rw [← hCc]; have := abs_nonneg Cbox
      have : (0 : ℝ) ≤ ((s0 + s0 + 2 * (m + (D' + D')) + 1 : ℕ) : ℝ) := by positivity
      linarith)
  have hAC2 : (c0N m D' d s0 : ℝ) * A ^ Cbox ≤ A ^ Cc :=
    const_mul_le_rpow hA2 _ (by
      rw [← hCc]; have := le_abs_self Cbox; have : (0 : ℝ) ≤ ((s0 + s0 + 2 * (m + (D' + D')) + 1 : ℕ) : ℝ) := by positivity
      linarith)
  have hAC3 : (c0N m D' d s0 : ℝ) * A ^ (eq + |Cbox|) ≤ A ^ Cc :=
    const_mul_le_rpow hA2 _ (by
      rw [← hCc]; have : (0 : ℝ) ≤ ((s0 + s0 + 2 * (m + (D' + D')) + 1 : ℕ) : ℝ) := by positivity
      linarith)
  have hACnn : 0 ≤ A ^ Cc := by positivity
  set B0 := A ^ Cbox
  have hB0 : 0 ≤ B0 := by positivity
  obtain ⟨hPne, hPdeg, hPcoef⟩ := hP
  -- `E μ ≤ 2`
  have hEν : avg univ (fun z => mT χ v (Rpar κ v H) (bJ b r j) y u Nt z) ≤ 2 := by
    have hσ : ((Fintype.card Empty : ℕ) : ℝ) + 1 ≤ Cc := by
      rw [← hCc]; simp
      have : (0 : ℝ) ≤ ((s0 + s0 + 2 * (m + (D' + D')) : ℕ) : ℝ) := by positivity
      have := abs_nonneg Cbox
      push_cast at this ⊢; linarith
    have h1 := genForms' hMPt hj hεf0.le (σ := Empty) (ι := Unit) (fun _ => 0) Empty.elim
      Empty.elim univ (by simpa using hσ) (by
        have : (1 : ℝ) ≤ ((2 ^ (m + (D' + D')) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        simpa using this.trans hLmax) (fun a => a.elim)
      (fun a => a.elim) hHrNt (fun _ _ => by simp) (fun _ _ s => by simpa using hACnn)
      (fun i _ i' _ hii => absurd (Subsingleton.elim i i') hii)
      (fun _ _ _ _ => by simp; positivity) univ subset_rfl
    simp only [map_zero, Int.cast_zero, add_zero, univ_unique, prod_singleton] at h1
    rw [avg_congr (fun x _ => avg_const (boxS_nonempty _ _ (fun a => a.elim)) _)] at h1
    have := (abs_le.1 h1).2
    linarith
  -- the point hypotheses
  have hPt : PtHyp d Lmax Cc χ v (Rpar κ v H) b r j y u Nt Hr (A ^ Cc) εf m s0 D' P T M Qb B0 :=
    { hM := hMPt
      hj := hj
      hε := hεf0.le
      hd := by omega
      hm := hm
      hσC := by
        rw [← hCc]; have := abs_nonneg Cbox
        have : (0 : ℝ) ≤ c0N m D' d s0 := by positivity
        push_cast; linarith
      hL := hLmax
      hT := ⟨hT_ge, by omega⟩
      hT1 := hT1
      hMr := hHrM
      hM2 := by omega
      hM1 := hM1
      hNt := hHrNt
      hne := hPne
      hdeg := fun i => (hPdeg i).2
      hB0 := hB0
      hcoef := hPcoef
      hQb1 := hQb1
      hQB := le_trans (mul_le_mul hc0r hQbA (by positivity) (by positivity)) hAC1
      hPB := le_trans (mul_le_mul_of_nonneg_right hc0r hB0) hAC2
      hrange := by
        have hmaxTM : max (T : ℝ) M = M := max_eq_right (by exact_mod_cast hTM)
        rw [hmaxTM]
        set E2 := (((d - 1 + 1) ^ (s0 + s0) : ℕ) : ℝ) * B0 * (M : ℝ) ^ (d - 1)
        have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
        have hMpow : (M : ℝ) ^ (d - 1) * M = (M : ℝ) ^ d := by
          rw [← pow_succ]; congr 1; omega
        have hMle : (M : ℝ) ≤ (M : ℝ) ^ d := le_self_pow₀ hM1r (by omega)
        have hA1C : 1 ≤ A ^ |Cbox| := Real.one_le_rpow hA1 (abs_nonneg _)
        have hB0le : B0 ≤ A ^ (eq + |Cbox|) := by
          refine Real.rpow_le_rpow_of_exponent_le hA1 ?_
          have := le_abs_self Cbox; linarith
        have hQle : Qb ≤ A ^ (eq + |Cbox|) := by
          refine hQbA.trans (Real.rpow_le_rpow_of_exponent_le hA1 ?_)
          have := abs_nonneg Cbox; linarith
        have hdpow : (0 : ℝ) ≤ (((d - 1 + 1) ^ (s0 + s0) : ℕ) : ℝ) := by positivity
        have hmax : max Qb E2 * M ≤
            (1 + (((d - 1 + 1) ^ (s0 + s0) : ℕ) : ℝ)) * A ^ (eq + |Cbox|) * (M : ℝ) ^ d := by
          have h1 : Qb * M ≤ A ^ (eq + |Cbox|) * (M : ℝ) ^ d :=
            mul_le_mul hQle hMle (by positivity) (by positivity)
          have h2 : E2 * M ≤ (((d - 1 + 1) ^ (s0 + s0) : ℕ) : ℝ) * A ^ (eq + |Cbox|) *
              (M : ℝ) ^ d := by
            simp only [E2]
            rw [mul_assoc, hMpow]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB0le hdpow) ?_
            positivity
          have hE2 : 0 ≤ E2 := by positivity
          have hAp : 0 ≤ A ^ (eq + |Cbox|) * (M : ℝ) ^ d := by positivity
          rcases le_total Qb E2 with h | h
          · rw [max_eq_right h]; nlinarith
          · rw [max_eq_left h]; nlinarith
        have hMN' : (M : ℝ) ^ d ≤ Nt := hMd.trans (by exact_mod_cast (by omega : N ≤ Nt))
        calc ((m + (D' + D') : ℕ) : ℝ) * (max Qb E2 * M)
            ≤ ((m + (D' + D') : ℕ) : ℝ) * ((1 + (((d - 1 + 1) ^ (s0 + s0) : ℕ) : ℝ)) *
                A ^ (eq + |Cbox|) * (M : ℝ) ^ d) := mul_le_mul_of_nonneg_left hmax (by positivity)
          _ = (c0N m D' d s0 : ℝ) * A ^ (eq + |Cbox|) * (M : ℝ) ^ d := by
              unfold c0N; push_cast; ring
          _ ≤ A ^ Cc * Nt := mul_le_mul hAC3 hMN' (by positivity) hACnn
      hνpos := fun z => by
        have := muP_ge χ v (Rpar κ v H) hR1 (bJ b r j) y (u + wrapN Nt ((z.val : ℕ) : ℤ))
        unfold mT; linarith
      hEν := hEν }
  -- apply `point_main`
  have hqU : ∀ q : ℕ, (q : ℝ) ≤ qMax K κ v → q ≤ qm := by
    intro q hq
    refine Nat.le_floor (hq.trans ?_)
    show ((primorial v : ℝ) ^ (1 / κ)) ^ ((m : ℕ) : ℝ) ≤ AT ^ m
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ hA0.le hAAT m
  have hqR : ∀ q : ℕ, (q : ℝ) ≤ AT ^ m → q ≤ qm := fun q hq => Nat.le_floor hq
  have hQb' : ((qm ^ ((k' + 1 + 2) * Kt) : ℕ) : ℝ) ≤ Qb := by
    simp only [Qb]
    exact_mod_cast Nat.pow_le_pow_right hqm1 (Nat.mul_le_mul_right _ (by omega))
  have key := point_main hPt hεf1 N hN1 hNt8 hNt16 hLmin1 hLminN hLminHr (min_le_right _ _)
    (min_le_left _ _) hqm1 hKt (epsA_pos hηp).le hqU hqR hQb' hTZ c hc
  have hEN : EN N (fun n => (mu χ κ v H b r j y u n - 1) * ∏ l, c l n) =
      EN N (fun n => (mT χ v (Rpar κ v H) (bJ b r j) y u Nt (n : ZMod Nt) - 1) * ∏ l, c l n) := by
    refine EN_congr fun n hn => ?_
    rw [mT_cast]
    rw [mem_Icc] at hn
    have hNNt : (N : ℤ) < Nt := by exact_mod_cast (by omega : N < Nt)
    rw [T1Core.wrapN_of_mem hn.1 (by omega)]
    rfl
  rw [hEN]
  refine key.trans ?_
  have hβ : betaB m D' εf ≤ t := betaB_le_t hεf0.le ht0.le le_rfl
  have hfin := final_numeric (m := m) (D' := D') hηp hKt hk' (by positivity)
    (betaB_nonneg m D' hεf0.le) hδ hβ
  unfold BdGen
  linarith

end H4P.HL.E.T1Dens
