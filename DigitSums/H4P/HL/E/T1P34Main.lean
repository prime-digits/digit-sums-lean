import DigitSums.H4P.HL.E.T1P34Final

/-!
# T1P34 (main): `T1Core.Prop34Node` from [TZ18, Thm 2.6]

`prop34Node_of_TZ : R9f.TZ18_Thm2_6T → T1Core.Prop34Node`.

Quantifiers: `D_thr` comes from [TZ18, Thm 2.6] (`tzU'`, uniform in `k ∈ [1, d]`; `D' = 0` is
trivial: the box duals are `≡ 1`). The thresholds `M_t(k, n, v)` of [TZ18, Thm 2.6] at accuracy
`1/(n+1)` and `A_TZ = A(v)^{max(C_box,1)}` may depend on everything; they are absorbed by the
diagonal growth bound `w_0(X) = max{V ≤ ⌊X⌋ : M_t(k, n, v) ≤ log X ∀ k ≤ d, n, v ≤ V}`, so that
`M ≥ (H_*')^{1/2} ≥ log X ≥ M_t(k, n, w(X))` once `w ≤ w_0` and `w_0(X) ≥ n`.
-/

open Finset Filter Real MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R9

namespace H4P.HL.E.T1Dens

open H4P.HL.E.R9f.CFZBox
open T1Core (aOf SOf hBox Mbox ntz PolyFamOK)

/-- The conclusion of the uniform [TZ18, Thm 2.6] beyond the threshold `M_t`. -/
def TZQ (d s0 D' m k Kt : ℕ) (ε AT B Mt : ℝ) : Prop :=
  ∀ P : Fin D' → MvPolynomial (Fin s0) ℤ, PolyFamOK k d B P →
    ∀ M : ℕ, Mt ≤ M → ∀ (Nt : ℕ) [NeZero Nt], (M : ℝ) ^ d ≤ Nt →
    ∀ g : (Fin D' → Bool) → ZMod Nt → ℝ, (∀ ω, ω ≠ (fun _ => false) → ∀ y, |g ω y| ≤ 1) →
    ∃ A : Approx Nt m, TZOut Nt m Kt (AT ^ m) ⌊AT ^ (-(2 * (m : ℝ))) * (M : ℝ) ^ k⌋₊
      (T1Core.Densify.AD (hBox s0 M) (aOf P) (SOf D' M) g) ε A

theorem boxDualGen_fin0 {N : ℕ} (a : Fin 0 → ℤ) (S : Fin 0 → Finset ℤ)
    (F : (Fin 0 → Bool) → ZMod N → ℝ) (x : ZMod N) : boxDualGen a S F x = 1 := by
  unfold boxDualGen diffAvg
  have he : (univ : Finset (Fin 0 → Bool)).erase (fun _ => false) = ∅ := by
    refine eq_empty_of_forall_notMem fun ω hω => (mem_erase.1 hω).1 ?_
    funext i; exact i.elim0
  simp only [he, prod_empty]
  exact avg_const (Fintype.piFinset_nonempty.2 fun i => i.elim0) 1

/-- **[TZ18, Thm 2.6], uniform form, any `D'`.** -/
theorem tzU' (hTZ : R9f.TZ18_Thm2_6T) (d s0 D' : ℕ) (hd : 1 ≤ d) :
    ∃ Dthr : ℕ, ∀ m : ℕ, Dthr ≤ m → ∀ k : ℕ, 1 ≤ k → k ≤ d → ∀ ε : ℝ, 0 < ε →
    ∃ Kt : ℕ, 1 ≤ Kt ∧ ∃ Athr : ℝ, ∀ AT : ℝ, Athr ≤ AT → ∀ B : ℝ, B ≤ AT →
    ∃ Mt : ℝ, TZQ d s0 D' m k Kt ε AT B Mt := by
  rcases Nat.eq_zero_or_pos D' with hD | hD
  · subst hD
    refine ⟨0, fun m _ k _ _ ε hε => ⟨1, le_rfl, 0, fun AT _ B _ => ⟨1, ?_⟩⟩⟩
    intro P _ M hM Nt _ _ g _
    have hM1 : 1 ≤ M := by exact_mod_cast hM
    have hAD : ∀ x, T1Core.Densify.AD (hBox s0 M) (aOf P) (SOf 0 M) g x = 1 := by
      intro x
      unfold T1Core.Densify.AD
      simp only [boxDualGen_fin0]
      exact avg_const (hBox_nonempty s0 M hM1) 1
    let A : Approx Nt m := ⟨1, fun _ => 1, fun _ => 0, fun _ j => j.elim0⟩
    have hev : ∀ x, A.ev x = 1 := by
      intro x; simp [A, Approx.ev]
    refine ⟨A, le_rfl, fun _ => by simp [A], fun _ => by simp [A], fun i j => j.elim0,
      fun x => by rw [hev]; norm_num, ?_⟩
    have e : (fun x => T1Core.Densify.AD (hBox s0 M) (aOf P) (SOf 0 M) g x - A.ev x) =
        fun x => (fun _ : ZMod Nt => (1 : ℝ)) x - (fun _ : ZMod Nt => (1 : ℝ)) x := by
      funext x; rw [hAD, hev]
    rw [e, L2_self_sub]; exact hε.le
  · exact tzU hTZ d s0 D' hd hD

theorem Apar_ge_one (κ : ℝ) (hκ : 0 < κ) (v : ℕ) : 1 ≤ Apar κ v := by
  unfold Apar
  exact Real.one_le_rpow (by exact_mod_cast HL2a.primorial_pos v) (by positivity)

theorem triple_le {d V : ℕ} (f : ℕ → ℕ → ℕ → ℝ) {k n v : ℕ} (hk : k ≤ d) (hn : n ≤ V)
    (hv : v ≤ V) :
    f k n v ≤ ∑ k ∈ range (d + 1), ∑ n ∈ range (V + 1), ∑ v ∈ range (V + 1), |f k n v| := by
  refine (le_abs_self _).trans ?_
  have h1 : |f k n v| ≤ ∑ v ∈ range (V + 1), |f k n v| :=
    single_le_sum (f := fun v => |f k n v|) (fun _ _ => abs_nonneg _) (mem_range.2 (by omega))
  have h2 : ∑ v ∈ range (V + 1), |f k n v| ≤ ∑ n ∈ range (V + 1), ∑ v ∈ range (V + 1), |f k n v| :=
    single_le_sum (f := fun n => ∑ v ∈ range (V + 1), |f k n v|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_range.2 (by omega))
  have h3 : ∑ n ∈ range (V + 1), ∑ v ∈ range (V + 1), |f k n v| ≤
      ∑ k ∈ range (d + 1), ∑ n ∈ range (V + 1), ∑ v ∈ range (V + 1), |f k n v| :=
    single_le_sum (f := fun k => ∑ n ∈ range (V + 1), ∑ v ∈ range (V + 1), |f k n v|)
      (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (mem_range.2 (by omega))
  linarith

set_option maxHeartbeats 4000000 in
/-- **`Prop34Node` ([TZ18, Prop. 3.4] for the pair-product majorant, mixed with the `U¹` duals),
from [TZ18, Thm 2.6].** -/
theorem prop34Node_of_TZ (hTZ : R9f.TZ18_Thm2_6T) : T1Core.Prop34Node := by
  classical
  intro χ hχ d hd η hη s0 D' Cbox
  obtain ⟨Dthr, hDthr⟩ := tzU' hTZ d s0 D' (by omega)
  refine ⟨Dthr, 0, fun K κ hDK hD'K _ hadm => ?_⟩
  set m := K.Dstar with hmdef
  set c1 : ℝ := max Cbox 1
  have hc1 : 1 ≤ c1 := le_max_right _ _
  have hCc1 : Cbox ≤ c1 := le_max_left _ _
  have hκ : 0 < κ := hadm.pos
  have hκ1 : κ ≤ 1 := hadm.le_Lmax.trans (inv_le_one_of_one_le₀ (by
    have := K.Lmax_pos; have : (3 : ℝ) ≤ K.Lmax := by exact_mod_cast K.Lmax_ge.2.2.2.2
    linarith))
  -- the [TZ18, Thm 2.6] data
  have hdata : ∀ k n : ℕ, ∃ Kt : ℕ, 1 ≤ Kt ∧ ∃ Athr : ℝ, 1 ≤ k → k ≤ d →
      ∀ AT : ℝ, Athr ≤ AT → ∀ B : ℝ, B ≤ AT →
      ∃ Mt : ℝ, TZQ d s0 D' m k Kt (1 / ((n : ℝ) + 1)) AT B Mt := by
    intro k n
    by_cases hk : 1 ≤ k ∧ k ≤ d
    · obtain ⟨Kt, hKt, Athr, hA⟩ := hDthr m hDK k hk.1 hk.2 (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨Kt, hKt, Athr, fun _ _ => hA⟩
    · exact ⟨1, le_rfl, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  choose Kt hKt1 Athr hAthr using hdata
  have hmt : ∀ k n v : ℕ, ∃ Mt : ℝ, 1 ≤ k → k ≤ d → Athr k n ≤ Apar κ v ^ c1 →
      TZQ d s0 D' m k (Kt k n) (1 / ((n : ℝ) + 1)) (Apar κ v ^ c1) (Apar κ v ^ Cbox) Mt := by
    intro k n v
    by_cases hc : 1 ≤ k ∧ k ≤ d ∧ Athr k n ≤ Apar κ v ^ c1
    · obtain ⟨Mt, hMt⟩ := hAthr k n hc.1 hc.2.1 _ hc.2.2 (Apar κ v ^ Cbox)
        (Real.rpow_le_rpow_of_exponent_le (Apar_ge_one κ hκ v) hCc1)
      exact ⟨Mt, fun _ _ _ => hMt⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩
  choose Mt hMt using hmt
  -- the diagonal growth bound
  set Pw : ℝ → ℕ → Prop := fun X V => ∀ k ≤ d, ∀ n ≤ V, ∀ v ≤ V, Mt k n v ≤ Real.log X
  set w0 : ℝ → ℕ := fun X => Nat.findGreatest (Pw X) ⌊X⌋₊
  have hw0 : Tendsto w0 atTop atTop := by
    refine tendsto_atTop.2 fun V => ?_
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop
      (∑ k ∈ range (d + 1), ∑ n ∈ range (V + 1), ∑ v ∈ range (V + 1), |Mt k n v|),
      tendsto_nat_floor_atTop.eventually_ge_atTop V] with X h1 h2
    exact Nat.le_findGreatest h2 fun k hk n hn v hv => (triple_le Mt hk hn hv).trans h1
  refine ⟨w0, hw0, ?_⟩
  intro w hW hww0 k hk hkd Kp ηp hηp
  -- accuracy parameters
  set εa := epsA Kp ηp
  have hεa : 0 < εa := epsA_pos hηp
  set n : ℕ := ⌈1 / εa⌉₊
  have hn : 1 / ((n : ℝ) + 1) ≤ εa := by
    rw [div_le_iff₀ (by positivity)]
    have := Nat.le_ceil (1 / εa)
    rw [div_le_iff₀ hεa] at this
    nlinarith
  set Kt' := Kt k n
  have hKt' : 1 ≤ Kt' := hKt1 k n
  set t := tPar Kt' Kp ηp
  have ht0 : 0 < t := tPar_pos hηp hKt'
  set εf := epsF m D' Kt' Kp ηp
  have hεf0 : 0 < εf := epsF_pos hηp hKt'
  set Cc := CcPar c1 Cbox m D' d s0 Kt' Kp
  have hCc0 : 0 ≤ Cc := by
    simp only [Cc, CcPar, eQ]
    have : (0 : ℝ) ≤ c1 := by linarith
    positivity
  set E := 2 * (eQ c1 m Kt' Kp + gPar c1 m d)
  have hE0 : 0 ≤ E := by
    simp only [E, eQ, gPar]; have : (0 : ℝ) ≤ c1 := by linarith
    positivity
  have hM4 := R8c.majorantM4 (d := d) (by omega) hη hadm.pos hadm.le_Lmax hCc0 hχ hW.1 hW.2.1
    hW.2.2 εf hεf0
  have hSz := sizeFacts_ev κ hadm.pos hκ1 d (by omega) η hη w hW.1 hW.2.1
  have hYe := ev_Y_ge d (by omega) η hη w hW.2.1 (E / κ + 1) (by positivity)
  have hY2 := ev_Y_ge d (by omega) η hη w hW.2.1 2 (by norm_num)
  unfold EvU at hM4 hSz hYe hY2 ⊢
  filter_upwards [hM4, hSz, hYe, hY2, hW.2.1, hww0,
    hw0.eventually_ge_atTop (n + 1),
    Real.tendsto_log_atTop.eventually_ge_atTop (max (CstPar m t) 1),
    ev_Apar_ge κ hκ hκ1 w hW.1 (max (24 / ηp) (Athr k n))] with
    X hMX hSX hYX hY2X hWX hwX hw0X hlogX hAX
  intro H b r hv y hy u hu j hj P hP k' hk' c hc
  obtain ⟨hA2, hN1, hR1, hHrM, hHr1, hMd⟩ := hSX H b r hv
  set A := Apar κ (w X)
  set N := Ns d (w X) H
  set Nt := ntz N
  have : NeZero Nt := T1Core.ntz_neZero N
  obtain ⟨hNt8, hNt16⟩ := T1Core.eight_lt_ntz N hN1
  have hjd : j ≤ d := by simp only [Jk, mem_insert, mem_Icc] at hj; omega
  have hlog1 : 1 ≤ Real.log X := (le_max_right _ _).trans hlogX
  have hA1 : 1 ≤ A := by linarith
  have hAAT : A ≤ A ^ c1 := by
    calc A = A ^ (1 : ℝ) := (Real.rpow_one A).symm
      _ ≤ A ^ c1 := Real.rpow_le_rpow_of_exponent_le hA1 hc1
  -- `Y` large
  have hYbig : A ^ E * CstPar m t ≤ 2 * (Hp (w X) H : ℝ) := by
    have h1 : A ^ E ≤ Real.log X ^ (E / κ) := by
      calc A ^ E ≤ (Real.log X ^ (1 / κ)) ^ E :=
            Real.rpow_le_rpow (by positivity) (Apar_le_log hκ hWX) hE0
        _ = Real.log X ^ (E / κ) := by
            rw [← Real.rpow_mul (by linarith)]; congr 1; field_simp
    have h2 : CstPar m t ≤ Real.log X := (le_max_left _ _).trans hlogX
    have h3 : Real.log X ^ (E / κ) * Real.log X = Real.log X ^ (E / κ + 1) :=
      (Real.rpow_add_one (by linarith) _).symm
    calc A ^ E * CstPar m t ≤ Real.log X ^ (E / κ) * Real.log X :=
          mul_le_mul h1 h2 (by unfold CstPar; positivity) (by positivity)
      _ = Real.log X ^ (E / κ + 1) := h3
      _ ≤ _ := hYX H b r hv
  -- `M ≥ log X ≥ M_t`
  have hlogM : Real.log X ≤ (Mbox κ (w X) H : ℝ) := by
    refine le_trans ?_ hHrM
    have h := hY2X H b r hv
    calc Real.log X = (Real.log X ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h (by norm_num)
  have hPw : Pw X (w0 X) := Nat.findGreatest_of_ne_zero rfl (by omega)
  have hMtle : Mt k n (w X) ≤ Real.log X := hPw k hkd n (by omega) (w X) hwX
  have hQ := hMt k n (w X) hk hkd (((le_max_right _ _).trans hAX).trans hAAT)
  have hTZpt : ∀ g : (Fin D' → Bool) → ZMod Nt → ℝ,
      (∀ ω, ω ≠ (fun _ => false) → ∀ y, |g ω y| ≤ 1) →
      ∃ AA : Approx Nt m, TZOut Nt m Kt' ((A ^ c1) ^ m)
        ⌊(A ^ c1) ^ (-(2 * (m : ℝ))) * ((Mbox κ (w X) H : ℕ) : ℝ) ^ k⌋₊
        (T1Core.Densify.AD (hBox s0 (Mbox κ (w X) H)) (aOf P) (SOf D' (Mbox κ (w X) H)) g)
        εa AA := by
    intro g hg
    obtain ⟨AA, h1, h2, h3, h4, h5, h6⟩ := hQ P hP (Mbox κ (w X) H) (hMtle.trans hlogM) Nt
      (hMd.trans (by exact_mod_cast (by omega : N ≤ Nt))) g hg
    exact ⟨AA, h1, h2, h3, h4, h5, h6.trans hn⟩
  have hLmax : ((2 ^ (K.Dstar + (D' + D')) : ℕ) : ℝ) ≤ (K.Lmax : ℝ) := by
    have h1 := K.Lmax_ge.1
    have h2 : 2 ^ (K.Dstar + (D' + D')) ≤ 2 ^ (K.Dstar + 2 * K.Dbox) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h2.trans h1
  exact point_final hκ K hd hc1 hCc1 hLmax hk hkd hKt' hηp hjd ⟨hA2, hN1, hR1, hHrM, hHr1, hMd⟩
    hYbig ((le_max_left _ _).trans hAX)
    (hMX H b r hv y hy u hu Nt (T1Core.ntz_prime N) (by omega) (by omega))
    P hP hTZpt hk' c (fun l => hc l)

end H4P.HL.E.T1Dens

#print axioms H4P.HL.E.T1Dens.prop34Node_of_TZ

namespace H4P.HL.E.T1Dens

/-- **`thm:main-grh` from literature inputs, the GVN node and [TZ18, Thm 2.6]** (the `Prop34Node`
input of `mainGRH_of_GVN_Prop34` is now proved from `R9f.TZ18_Thm2_6T`). -/
theorem mainGRH_of_GVN_TZ (hHR : H4P.HL.E.Sel.HR_Thm5_7)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hPel : H4P.HL.D.Inputs.PeluseThm33)
    (hRvM : H4P.HL.D.Case1.Inputs.RvM_LocalCount) (hMV : H4P.HL.D.Inputs.MV07.theorem_12_12)
    (hG : T1Core.GVNNode) (hTZ : R9f.TZ18_Thm2_6T) :
    (H4P.HL.C2.Stmt.MainGRH ∧ H4P.HL.C2.Stmt.MainGRH_natural ∧ H4P.HL.C2.Stmt.MainGRH_ae ∧
      H4P.HL.C2.Stmt.SmallDegree ∧ H4P.HL.C2.Stmt.SmallDegree_natural) ∧
      H4P.HL.C2.Stmt.MidDegree :=
  mainGRH_of_GVN_Prop34 hHR hSW hPel hRvM hMV hG (prop34Node_of_TZ hTZ)

end H4P.HL.E.T1Dens

#print axioms H4P.HL.E.T1Dens.mainGRH_of_GVN_TZ
