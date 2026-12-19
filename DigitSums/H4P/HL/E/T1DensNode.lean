import DigitSums.H4P.HL.E.T1DensFour

/-!
# `DensInNode`, PROVED

The four forms-condition instances of `T1Core.DensInNode` are instances of the proved
`R8c.majorantM4` (`lem:majorant-m4`, case (b)), via
* `genForms'` (MajorantM4 at a point ⇒ every sub-product of a Tao–Ziegler system averages to `1+O(ε)`),
* `avg_boxPow_doubled` (doubled box ↦ `2^{2D'}` forms `x + Q_ω`),
* `avg_AD_pow_four` (fourth moment of the averaged dual ↦ `4(2^{D'}-1)` forms `x + Q_{c,ω}`),
* `avg2_prod_add_one` / `avg2_prod_sub_one` (expansion of `∏ (μ ± 1)`).
The fourth item uses `‖·‖^{2^{2D'}}_{□} ≥ 0` (`boxPow_nonneg`, `D' ≥ 1`; for `D' = 0` the box
power does not depend on `h`), so no Cauchy–Schwarz step is needed.
-/

open Finset Filter MvPolynomial
open H4P.SpecHL H4P.HL2a H4P.HL H4P.HL.C3 H4P.HL.D.R15 H4P.HL.D.R8 H4P.HL.E.R9
open H4P.HL.E.R9f.CFZBox

namespace H4P.HL.E.T1Dens

open T1Core (aOf SOf hBox Mbox ntz muT PolyFamOK)

theorem const_mul_le_rpow {A : ℝ} (hA : 2 ≤ A) {Cbox Cc : ℝ} (c0 : ℕ) (h : Cbox + c0 ≤ Cc) :
    (c0 : ℝ) * A ^ Cbox ≤ A ^ Cc := by
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  have h1 : (c0 : ℝ) ≤ 2 ^ c0 := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h2 : (2 : ℝ) ^ c0 ≤ A ^ c0 := pow_le_pow_left₀ (by norm_num) hA c0
  calc (c0 : ℝ) * A ^ Cbox ≤ A ^ c0 * A ^ Cbox :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
    _ = A ^ (Cbox + c0) := by rw [Real.rpow_add hA0, Real.rpow_natCast]; ring
    _ ≤ A ^ Cc := Real.rpow_le_rpow_of_exponent_le hA1 h

theorem hBox_nonempty (s0 M : ℕ) (hM : 1 ≤ M) : (hBox s0 M).Nonempty :=
  ⟨fun _ => 1, by simp [hBox, Fintype.mem_piFinset]; omega⟩

theorem avg_abs_eq_abs_avg {α : Type*} {S : Finset α} (hS : S.Nonempty) (F : α → ℝ)
    (h : (∀ a ∈ S, 0 ≤ F a) ∨ (∀ a ∈ S, ∀ a' ∈ S, F a = F a')) :
    avg S (fun a => |F a|) = |avg S F| := by
  rcases h with h | h
  · rw [avg_congr (fun a ha => abs_of_nonneg (h a ha)), abs_of_nonneg (avg_nonneg h)]
  · obtain ⟨a0, ha0⟩ := hS
    rw [avg_congr (fun a ha => by rw [h a ha a0 ha0]), avg_congr (fun a ha => h a ha a0 ha0),
      avg_const ⟨a0, ha0⟩, avg_const ⟨a0, ha0⟩]

set_option maxHeartbeats 1000000 in
/-- **`DensInNode`, PROVED** (from `R8c.majorantM4`; no literature input). -/
theorem densInNode_proved : T1Core.DensInNode := by
  intro χ hχ d hd η hη s0 D' Cbox K κ hD'K hadm
  refine ⟨fun X => ⌊X⌋₊, tendsto_nat_floor_atTop, ?_⟩
  intro w hW _hw0 k hk hkd δ hδ
  -- constants
  set n2 : ℕ := 2 ^ (D' + D') with hn2
  set n3 : ℕ := 4 * (2 ^ D' - 1) with hn3
  set ε : ℝ := min δ 1 / (2 ^ n2 * 2 ^ n3) with hεdef
  have hε : 0 < ε := by positivity
  have hεn2 : (2 : ℝ) ^ n2 * ε ≤ min δ 1 := by
    rw [hεdef, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ 2 ^ n3 := one_le_pow₀ (by norm_num)
    have hm : 0 ≤ min δ 1 := le_min hδ.le zero_le_one
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ n2 * min δ 1)
    linarith
  have hεn3 : (2 : ℝ) ^ n3 * ε ≤ 1 := by
    rw [hεdef, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h1 : (1 : ℝ) ≤ 2 ^ n2 := one_le_pow₀ (by norm_num)
    have hm : min δ 1 ≤ 1 := min_le_right _ _
    have hm0 : 0 ≤ min δ 1 := le_min hδ.le zero_le_one
    have h3 : (0 : ℝ) < 2 ^ n3 := by positivity
    have := mul_le_mul_of_nonneg_left h1 h3.le
    have := mul_le_mul_of_nonneg_left hm h3.le
    nlinarith
  set c0 : ℕ := 4 * D' * d ^ (s0 + s0) + 1 with hc0
  set Cc : ℝ := |Cbox| + c0 + (4 * s0 + 8 * D' + 1 : ℕ) with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  have hCcC : Cbox + c0 ≤ Cc := by
    have := le_abs_self Cbox; have : (0 : ℝ) ≤ (4 * s0 + 8 * D' + 1 : ℕ) := by positivity
    rw [hCc]; linarith
  have hCcvar : ((4 * s0 + 8 * D' + 1 : ℕ) : ℝ) ≤ Cc := by
    have := abs_nonneg Cbox; have : (0 : ℝ) ≤ c0 := by positivity
    rw [hCc]; linarith
  have hκ1 : κ ≤ 1 := hadm.le_Lmax.trans (inv_le_one_of_one_le₀ (by
    have := K.Lmax_pos; have : (3 : ℝ) ≤ K.Lmax := by exact_mod_cast K.Lmax_ge.2.2.2.2
    linarith))
  -- `L_max` facts
  have hLn2 : (n2 : ℝ) ≤ K.Lmax := by
    have h1 := K.Lmax_ge.1
    have h2 : 2 ^ (D' + D') ≤ 2 ^ (K.Dstar + 2 * K.Dbox) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h2.trans h1
  have hLn3 : (n3 : ℝ) ≤ K.Lmax := by
    have h1 := K.Lmax_ge.2.2.1
    have h2 : 2 ^ D' ≤ 2 ^ K.Dbox := Nat.pow_le_pow_right (by norm_num) hD'K
    have : n3 ≤ 4 * (2 ^ K.Dbox - 1) := by rw [hn3]; omega
    exact_mod_cast this.trans h1
  have hL1 : (1 : ℝ) ≤ K.Lmax := by
    have : (3 : ℝ) ≤ K.Lmax := by exact_mod_cast K.Lmax_ge.2.2.2.2
    linarith
  -- MajorantM4 and the size facts
  have hM4 := R8c.majorantM4 (d := d) (by omega) hη hadm.pos hadm.le_Lmax hCc0 hχ hW.1 hW.2.1
    hW.2.2 ε hε
  have hSz := sizeFacts_ev κ hadm.pos hκ1 d (by omega) η hη w hW.1 hW.2.1
  unfold EvU at hM4 hSz ⊢
  filter_upwards [hM4, hSz] with X hMX hSX
  intro H b r hv y hy u hu j hj P hP
  obtain ⟨hA2, hN1, hR1, hHrM, hHr1, hMd⟩ := hSX H b r hv
  dsimp only
  set N := Ns d (w X) H with hN
  set Nt := ntz N with hNt
  set Mb := Mbox κ (w X) H with hMb
  set Hr : ℝ := (2 * (Hp (w X) H : ℝ)) ^ (1 / 2 : ℝ) with hHr
  set A := Apar κ (w X) with hA
  set AB : ℝ := A ^ Cbox with hAB
  set AC : ℝ := A ^ Cc with hAC
  have hAB0 : 0 ≤ AB := Real.rpow_nonneg (by linarith) _
  have hcAC : (c0 : ℝ) * AB ≤ AC := const_mul_le_rpow hA2 c0 hCcC
  have hAC0 : 0 ≤ AC := le_trans (by positivity) hcAC
  have hNt8 := T1Core.eight_lt_ntz N hN1
  have hMb1 : 1 ≤ Mb := by exact_mod_cast (hHr1.trans hHrM)
  have hMbN : (Mb : ℝ) ≤ N := by
    have : (Mb : ℝ) ≤ (Mb : ℝ) ^ d :=
      le_self_pow₀ (by exact_mod_cast hMb1) (by omega)
    exact this.trans hMd
  have hNNt : (N : ℝ) ≤ Nt := by exact_mod_cast (T1Core.lt_ntz N).le
  have hMbNt : 2 * Mb + 1 ≤ Nt := by
    have : Mb ≤ N := by exact_mod_cast hMbN
    omega
  have hHrNt : Hr ≤ Nt := by
    have : (Mb : ℝ) ≤ Nt := by exact_mod_cast (show Mb ≤ Nt by omega)
    linarith
  have hjd : j ≤ d := by
    simp only [Jk, mem_insert, mem_Icc] at hj; omega
  have hMPt : MPt d (K.Lmax : ℝ) Cc χ (w X) (Rpar κ (w X) H) b r y u Nt Hr AC ε :=
    hMX H b r hv y hy u hu Nt (T1Core.ntz_prime N) (by omega) (by omega)
  obtain ⟨hPne, hPdeg, hPcoef⟩ := hP
  have hPdeg' : ∀ i, (P i).totalDegree ≤ d - 1 := fun i => (hPdeg i).2
  have hm : muT χ κ (w X) H b r j y u Nt = mT χ (w X) (Rpar κ (w X) H) (bJ b r j) y u Nt := rfl
  have hdd : d - 1 + 1 = d := by omega
  -- the doubled-box system satisfies the hypotheses of `genForms'`
  have hQ2 := fun (T : Finset (Fin (D' + D') → Bool)) (hT : T ⊆ univ) =>
    genForms' hMPt hjd hε.le (Q2 P) (t2 s0 D' Mb) (M2 s0 D' Mb) univ
      (by
        have : Fintype.card (σ2 s0 D') = s0 + s0 + (D' + D') * 2 := by simp
        rw [this]
        have h' : ((s0 + s0 + (D' + D') * 2 : ℕ) : ℝ) + 1 ≤ ((4 * s0 + 8 * D' + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith
        linarith)
      (by simpa [hn2] using hLn2)
      (by
        rintro (a | a)
        · exact ⟨hHrM, by simp only [M2, Sum.elim_inl]; omega⟩
        · refine ⟨?_, by simp only [M2, Sum.elim_inr]; omega⟩
          simp only [M2, Sum.elim_inr]; push_cast; linarith)
      (by rintro (a | a) <;> simp only [M2, Sum.elim_inl, Sum.elim_inr] <;> omega)
      hHrNt
      (fun ω _ => Q2_deg (by omega) P hPdeg' ω)
      (fun ω _ s => (Q2_coeff P hAB0 hPcoef ω s).trans (by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ hAB0) hcAC
        rw [hc0]; push_cast
        have : (1 : ℝ) ≤ (d : ℝ) ^ (s0 + s0) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
        nlinarith))
      (fun ω _ ω' _ hne => Q2_nonconst P hPne ω ω' hne)
      (fun ω _ mv hmv => (Q2_range (by omega) P hPdeg' hAB0 hPcoef hMb1 ω mv hmv).trans (by
        rw [hdd]
        have hMd' : (Mb : ℝ) ^ d ≤ Nt := hMd.trans hNNt
        have hc : ((D' + D' : ℕ) : ℝ) * (((d ^ (s0 + s0) : ℕ) : ℝ) * AB) ≤ AC := by
          refine le_trans ?_ hcAC
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hAB0
          rw [hc0]; push_cast
          have := mul_nonneg (Nat.cast_nonneg D' : (0 : ℝ) ≤ D')
            (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ (s0 + s0))
          nlinarith
        exact mul_le_mul hc hMd' (by positivity) hAC0))
      T hT
  -- the fourth-moment system
  have hQ3 := fun (T : Finset (Fin 4 × (Fin D' → Bool))) (hT : T ⊆ T03 D') =>
    genForms' hMPt hjd hε.le (Q3 P) (t3 s0 D' Mb) (M3 s0 D' Mb) (T03 D')
      (by
        have : Fintype.card (σ3 s0 D') = 4 * (s0 + D' * 2) := by simp
        rw [this]
        have h' : ((4 * (s0 + D' * 2) : ℕ) : ℝ) + 1 ≤ ((4 * s0 + 8 * D' + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith
        linarith)
      (by
        have : #(T03 D') = n3 := by
          rw [T03, card_product, card_univ, Fintype.card_fin, T1Core.Densify.card_erase_cube]
        rw [this]; exact hLn3)
      (by
        rintro ⟨c, a | a⟩
        · exact ⟨hHrM, by simp only [M3, Sum.elim_inl]; omega⟩
        · refine ⟨?_, by simp only [M3, Sum.elim_inr]; omega⟩
          simp only [M3, Sum.elim_inr]; push_cast; linarith)
      (by rintro ⟨c, a | a⟩ <;> simp only [M3, Sum.elim_inl, Sum.elim_inr] <;> omega)
      hHrNt
      (fun cω _ => Q3_deg (by omega) P hPdeg' cω)
      (fun cω _ s => (Q3_coeff P hAB0 hPcoef cω s).trans (by
        refine le_trans ?_ hcAC
        rw [show (D' : ℝ) * (AB + AB) = (2 * D' : ℝ) * AB by ring]
        refine mul_le_mul_of_nonneg_right ?_ hAB0
        rw [hc0]; push_cast
        have : (1 : ℝ) ≤ (d : ℝ) ^ (s0 + s0) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
        nlinarith))
      (fun cω h1 cω' _ hne => Q3_nonconst P hPne cω h1 cω' hne)
      (fun cω _ mv hmv => (Q3_range (by omega) P hPdeg' hAB0 hPcoef hMb1 cω mv hmv).trans (by
        rw [hdd]
        have hMd' : (Mb : ℝ) ^ d ≤ Nt := hMd.trans hNNt
        have hds : ((d ^ s0 : ℕ) : ℝ) ≤ ((d ^ (s0 + s0) : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
        have hc : (D' : ℝ) * (((d ^ s0 : ℕ) : ℝ) * AB) * 2 ≤ AC := by
          refine le_trans ?_ hcAC
          rw [show (D' : ℝ) * (((d ^ s0 : ℕ) : ℝ) * AB) * 2 =
            (2 * D' * ((d ^ s0 : ℕ) : ℝ)) * AB by ring]
          refine mul_le_mul_of_nonneg_right ?_ hAB0
          rw [hc0]; push_cast at hds ⊢
          have h1 := mul_le_mul_of_nonneg_left hds (Nat.cast_nonneg D' : (0 : ℝ) ≤ D')
          have h2 := mul_nonneg (Nat.cast_nonneg D' : (0 : ℝ) ≤ D')
            (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ (s0 + s0))
          nlinarith
        calc (D' : ℝ) * (((d ^ s0 : ℕ) : ℝ) * AB) * (2 * (Mb : ℝ) ^ d)
            = (D' : ℝ) * (((d ^ s0 : ℕ) : ℝ) * AB) * 2 * (Mb : ℝ) ^ d := by ring
          _ ≤ AC * Nt := mul_le_mul hc hMd' (by positivity) hAC0))
      T hT
  rw [hm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `E μ ≤ 2`
    have h1 := genForms' hMPt hjd hε.le (σ := Empty) (ι := Unit) (fun _ => 0) Empty.elim
      Empty.elim univ (by
        simp
        have : (1 : ℝ) ≤ ((4 * s0 + 8 * D' + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ 4 * s0 + 8 * D' + 1)
        linarith) (by simpa using hL1) (fun a => a.elim)
      (fun a => a.elim) hHrNt (fun _ _ => by simp) (fun _ _ s => by simpa using hAC0)
      (fun i _ i' _ h => absurd (Subsingleton.elim i i') h)
      (fun _ _ _ _ => by simp; positivity) univ subset_rfl
    simp only [map_zero, Int.cast_zero, add_zero, univ_unique, prod_singleton] at h1
    rw [avg_congr (fun x _ => avg_const (boxS_nonempty _ _ (fun a => a.elim)) _)] at h1
    have := (abs_le.1 h1).2
    have : ε ≤ 1 := by
      have : (1 : ℝ) ≤ 2 ^ n3 := one_le_pow₀ (by norm_num)
      nlinarith
    linarith
  · -- the doubled box of `μ + 1`
    rw [avg_boxPow_doubled P Mb Nt]
    have h2 := avg2_prod_add_one univ (boxS (t2 s0 D' Mb) (M2 s0 D' Mb))
      (fun x mv ω => mT χ (w X) (Rpar κ (w X) H) (bJ b r j) y u Nt
        (x + ((eval mv (Q2 P ω) : ℤ) : ZMod Nt))) univ hQ2
    have hc : #(univ : Finset (Fin (D' + D') → Bool)) = n2 := by simp [hn2]
    rw [hc] at h2
    have := (abs_le.1 h2).2
    have : (2 : ℝ) ^ n2 * ε ≤ 1 := hεn2.trans (min_le_right _ _)
    linarith
  · -- the fourth moment of the averaged dual of `μ + 1`
    rw [avg_AD_pow_four P Mb Nt (fun z => mT χ (w X) (Rpar κ (w X) H) (bJ b r j) y u Nt z + 1)]
    have h3 := avg2_prod_add_one univ (boxS (t3 s0 D' Mb) (M3 s0 D' Mb))
      (fun x mv cω => mT χ (w X) (Rpar κ (w X) H) (bJ b r j) y u Nt
        (x + ((eval mv (Q3 P cω) : ℤ) : ZMod Nt))) (T03 D') hQ3
    have hc : #(T03 D') = n3 := by
      rw [T03, card_product, card_univ, Fintype.card_fin, T1Core.Densify.card_erase_cube]
    rw [hc] at h3
    have := (abs_le.1 h3).2
    linarith
  · -- the doubled box of `μ - 1`
    rw [avg_abs_eq_abs_avg ((hBox_nonempty s0 Mb hMb1).product (hBox_nonempty s0 Mb hMb1)) _ (by
      rcases Nat.eq_zero_or_pos D' with h0 | h0
      · right
        intro hh _ hh' _
        congr 1
        funext i; exact absurd i.2 (by omega)
      · left
        intro hh _
        exact boxPow_nonneg (by omega) _ _ _)]
    rw [avg_boxPow_doubled P Mb Nt]
    have h4 := avg2_prod_sub_one univ (boxS (t2 s0 D' Mb) (M2 s0 D' Mb))
      (fun x mv ω => mT χ (w X) (Rpar κ (w X) H) (bJ b r j) y u Nt
        (x + ((eval mv (Q2 P ω) : ℤ) : ZMod Nt))) univ univ_nonempty hQ2
    have hc : #(univ : Finset (Fin (D' + D') → Bool)) = n2 := by simp [hn2]
    rw [hc] at h4
    exact h4.trans (hεn2.trans (min_le_left _ _))

/-- `ModelResidualD` (the core of `lem:transfer-T1`) from the two remaining Tao–Ziegler nodes. -/
theorem modelResidualD_of_GVN_Prop34 (hG : T1Core.GVNNode) (hP : T1Core.Prop34Node) :
    R9f.ModelResidualD :=
  T1Core.modelResidualD_of_nodes hG densInNode_proved hP

/-- **`thm:main-grh` from literature inputs and the two remaining Tao–Ziegler nodes.** -/
theorem mainGRH_of_GVN_Prop34 (hHR : H4P.HL.E.Sel.HR_Thm5_7)
    (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (hPel : H4P.HL.D.Inputs.PeluseThm33)
    (hRvM : H4P.HL.D.Case1.Inputs.RvM_LocalCount) (hMV : H4P.HL.D.Inputs.MV07.theorem_12_12)
    (hG : T1Core.GVNNode) (h34 : T1Core.Prop34Node) :
    (H4P.HL.C2.Stmt.MainGRH ∧ H4P.HL.C2.Stmt.MainGRH_natural ∧ H4P.HL.C2.Stmt.MainGRH_ae ∧
      H4P.HL.C2.Stmt.SmallDegree ∧ H4P.HL.C2.Stmt.SmallDegree_natural) ∧
      H4P.HL.C2.Stmt.MidDegree :=
  T1Core.mainGRH_of_TZnodes hHR hSW hPel hRvM hMV hG densInNode_proved h34

end H4P.HL.E.T1Dens

#print axioms H4P.HL.E.T1Dens.densInNode_proved
#print axioms H4P.HL.E.T1Dens.modelResidualD_of_GVN_Prop34
#print axioms H4P.HL.E.T1Dens.mainGRH_of_GVN_Prop34
