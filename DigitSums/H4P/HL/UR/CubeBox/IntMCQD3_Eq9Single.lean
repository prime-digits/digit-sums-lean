import DigitSums.H4P.HL.UR.CubeBox.IntMCQD3_Eq9Easy
import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9SingleB

/-!
# App. G, d = 2 (MCQD3): the first test on the paths `ω ≠ 0` (`F1pQ`) PROVED

Port of `IntMCEq9Single` (`MC.smassP_anti`, `MC.undoP`) and `IntMCEq9SingleB` (`eq9F1pMC_of`) to the
d = 2 family law: the path shifts are undone with each step's label draw law (`MCQ9.undoQ`), the base
term is (B) at d = 2 for `f = n g_ι` (degree 1, leading coefficient `n · 2a₂m²`), the mass term is
the IntQ mass (`massQUd_holds`), and `G_h/R_h ≤ 2X^{-θ_Y/2}` is unchanged.

* `MCQ9.smassQ_anti`, `MCQ9.undoQ`; **`eq9F1pMCQd_holds`** (PROVED, no input);
* **`eq9MCQ_of_F4 : Eq9BndMCQ … MCQ9.F4Q → Eq9MCQ b q`**: only the mixed test on the paths
  `ω ≠ 0` (family form of `eq9_mixed_path`) is left open in §7.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open H4.Int H4.IntQ
open H4.IntU (withCP ForPU)
open H4.IntQU (RegimeQU regimeQU_and regimeQU_mono massQUd_holds lGrowthQU_holds)
open scoped Classical

namespace MCQ9

open MC (labCtx)

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

theorem smassQ_anti {N : ℕ} (ms : MSched ct.H N q)
    (Q Q' : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ x M u t t', Q x M u t t' → Q' x M u t t') :
    smassQ ct m ρ ms Q' ≤ smassQ ct m ρ ms Q := by
  unfold smassQ
  refine sum_le_sum fun x _ => sum_le_sum fun M _ => sum_le_sum fun u _ =>
    sum_le_sum fun t _ => sum_le_sum fun t' _ => ?_
  by_cases hq : Q x M u t t'
  · rw [if_pos (h _ _ _ _ _ hq), if_pos hq]
  · rw [if_neg hq]
    split_ifs
    · exact MCQ.lawWQ_nonneg ct m ρ ms _ _ _ _ _
    · exact le_rfl

set_option maxHeartbeats 2000000 in
/-- **PROVED** (port of `claim_eq9_undo`). -/
theorem undoQ {N : ℕ} (ms : MSched ct.H N q) (hs : ct.SchedOK ms.s)
    (ω : Fin N → Bool) (E : ℤ → Prop) :
    smassQ ct m ρ ms (fun x M u t t' => E (ct.zc ms.s x M u t t' ω)) ≤
      bmassQ ct E +
      (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M) *
        ∑ i : Fin N, (ct.G (ms.s.band i) : ℝ) / ct.R (ms.s.band i) := by
  classical
  unfold smassQ bmassQ
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun M _ => ?_
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := ⟨_, rfl⟩
  rw [← hw]
  obtain ⟨F, hF⟩ : ∃ F : Fin N → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → ℝ, F = fun i u t t' =>
    (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i) (ct.cornerPos ms.s x M u t t' i)
        (t i) *
      (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
        (ct.cornerPos ms.s x M u t t' i) (t' i) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin N → ℕ → ℕ → ℤ, D = fun (i : Fin N) (a b : ℕ) => if ω i then (a : ℤ) - (b : ℤ) else 0 :=
    ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Fin ct.H → ℤ) → ℝ, ψ = fun v =>
    if E ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * v h) then 0 else 1 := ⟨_, rfl⟩
  obtain ⟨Gs, hGs⟩ : ∃ Gs : Fin N → ℕ, Gs = fun i => ct.G (ms.s.band i) := ⟨_, rfl⟩
  have hdl0 : ∀ (ι : Fin q → Bool) (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ),
      0 ≤ (labCtx ct m ρ ι).dlaw hb M p c t :=
    fun ι hb M p c t => Ctx.dlaw_nonneg (labCtx ct m ρ ι) hb M p c t
  have hdw0 : ∀ (ι : Fin q → Bool) (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ),
      0 ≤ (labCtx ct m ρ ι).dwt hb M p c t :=
    fun ι hb M p c t => Finset.prod_nonneg fun _ _ => le_max_left _ _
  have hdl1 : ∀ (ι : Fin q → Bool) (hb : Fin ct.H) (M p : ℕ) (c : ℤ),
      ∑ t ∈ Finset.range (ct.G hb), (labCtx ct m ρ ι).dlaw hb M p c t ≤ 1 := by
    intro ι hb M p c
    unfold Ctx.dlaw
    rw [← Finset.sum_div]
    exact div_le_one_of_le₀ le_rfl (Finset.sum_nonneg fun _ _ => hdw0 _ _ _ _ _ _)
  have habs := claim_eq9_undo_abs ms.s.band (fun h : Fin ct.H => ct.R h) Gs F
    (fun i u t t' => by rw [hF]; exact mul_nonneg (hdl0 _ _ _ _ _ _) (hdl0 _ _ _ _ _ _))
    (by
      intro j u h a t t' hjh
      have hc : ct.cornerPos ms.s x M (Function.update u h a) t t' j = ct.cornerPos ms.s x M u t t' j := by
        unfold Ctx.cornerPos
        congr 2
        refine Finset.sum_congr rfl fun h' _ => ?_
        by_cases hlt : h' < ms.s.band j
        · have : h' ≠ h := fun e => by subst e; exact absurd hjh (not_le.2 hlt)
          simp [hlt, Function.update_of_ne this]
        · simp [hlt]
      simp only [hF, hc])
    (by
      intro i u t t' t2 t2' h
      have hc : ct.cornerPos ms.s x M u t t' i = ct.cornerPos ms.s x M u t2 t2' i := by
        unfold Ctx.cornerPos
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : ms.s.corner i j = true
        · have hlt := (hs i).2.2.2.2 j hj
          have := h j (Or.inl (by exact_mod_cast hlt))
          simp [hj, this.1, this.2]
        · simp [hj]
      simp only [hF]
      rw [hc, (h i (Or.inr rfl)).1, (h i (Or.inr rfl)).2])
    (by
      intro i u t t'
      have hc : ∀ a b, ct.cornerPos ms.s x M u (Function.update t i a) (Function.update t' i b) i
          = ct.cornerPos ms.s x M u t t' i := by
        intro a b
        unfold Ctx.cornerPos
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji
          have : ms.s.corner j j = false := by
            by_contra hh
            have := (hs j).2.2.2.2 j (by simpa using hh)
            exact lt_irrefl _ this
          simp [this]
        · simp [Function.update_of_ne hji]
      simp only [hF, hc, Function.update_self, hGs]
      rw [← Finset.sum_mul_sum]
      exact mul_le_one₀ (hdl1 _ _ _ _ _) (Finset.sum_nonneg fun _ _ => hdl0 _ _ _ _ _ _)
        (hdl1 _ _ _ _ _))
    D
    (by
      intro i a b ha hb
      simp only [hD]
      split_ifs
      · push_cast
        rw [abs_le]
        have : (a : ℝ) < Gs i := by exact_mod_cast ha
        have : (b : ℝ) < Gs i := by exact_mod_cast hb
        constructor <;> nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
      · simp)
    ψ (fun v => by simp only [hψ]; split_ifs <;> norm_num)
    (fun v => by simp only [hψ]; split_ifs <;> norm_num) Finset.univ
  have hbox : claim_eq9_box Gs Finset.univ = ct.tbox ms.s := by
    unfold claim_eq9_box Ctx.tbox
    simp [hGs]
  rw [hbox] at habs
  have hzc : ∀ u t t', ct.zc ms.s x M u t t' ω = (x : ℤ) + ∑ h : Fin ct.H, ct.q h M *
      ((u h : ℤ) + ∑ i ∈ Finset.univ, if ms.s.band i = h then D i (t i) (t' i) else 0) := by
    intro u t t'
    have key : (∑ i : Fin N, if ω i then ct.q (ms.s.band i) M * ((t i : ℤ) - t' i) else 0) =
        ∑ h : Fin ct.H, ct.q h M *
          ∑ i ∈ Finset.univ, (if ms.s.band i = h then D i (t i) (t' i) else 0) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true, hD]
      split_ifs <;> simp
    unfold Ctx.zc
    rw [key]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  have hjw0 : 0 ≤ C2.jw ct x M := C2.jw_nonneg ct _ _
  have e1 : ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s,
      (if E (ct.zc ms.s x M u t t' ω) then 0 else MCQ.lawWQ ct m ρ ms x M u t t') =
      C2.jw ct x M * ∑ u ∈ Fintype.piFinset (fun h : Fin ct.H => Finset.range (ct.R h)), w *
        ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, (∏ j ∈ Finset.univ, F j u t t') *
          ψ (fun h => (u h : ℤ) + ∑ i ∈ Finset.univ, if ms.s.band i = h then D i (t i) (t' i) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [hzc]
    simp only [hψ, MCQ.lawWQ, hF, hw]
    split_ifs <;> ring
  have e2 : ∑ u ∈ ct.ubox, (if E ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0
      else C2.jw ct x M * w) =
      C2.jw ct x M * ∑ u ∈ Fintype.piFinset (fun h : Fin ct.H => Finset.range (ct.R h)), w * ψ (fun h => (u h : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hψ]
    split_ifs <;> ring
  rw [e1, e2, ← mul_add]
  rw [← hw, hGs] at habs
  exact mul_le_mul_of_nonneg_left habs hjw0

end MCQ9

set_option maxHeartbeats 4000000 in
/-- **PROVED** (d = 2, no input): the first test on the paths `ω ≠ 0` (port of `eq9F1pMC_of`). -/
theorem eq9F1pMCQd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (q : ℕ) :
    Eq9BndMCQ (fun _ => True) b d q MCQ9.F1pQ := by
  have hb2 : RegimeQU d (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
    intro m E hE a0 c0 l' ha1 ha2 hc0 hs
    exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
      ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩
  unfold Eq9BndMCQ
  refine regimeQU_mono (regimeQU_and hb2 (regimeQU_and (eq9PolyBaseMCQd_holds b hb d hd q)
    (regimeQU_and (massQUd_holds b hb d hd) (lGrowthQU_holds b hb d (by omega))))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, hB', hM', hLg⟩ hg
  obtain ⟨θb, hθb, ηB, hηB, hbase⟩ := hB'
  obtain ⟨cm, hcm, hms⟩ := hM'
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  obtain ⟨n2, H2⟩ := claim_eq9_tend b hb θY hθY 2
  refine ⟨min θb (θY / 2), lt_min hθb (by positivity), 1 / 100000, by norm_num,
    fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ', hθ', HL0⟩ := hLg ℓ hℓ
  refine ⟨ηB, hηB, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cb, hCb, νb, HB⟩ := hbase P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cm, hCm, νm, Hm⟩ := hms P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  set K1 : ℝ := |(P.leadingCoeff : ℝ)| * (b : ℝ) ^ d * (d : ℝ) with hK1
  obtain ⟨νK, HK⟩ := claim_eq9_tend b hb (θY / 1000) (by positivity) K1
  refine ⟨Cb + (1 + Cm) * (Nmax * 2), by positivity,
    max (max (max νb νm) (max νY νL)) (max (max n2 νK) 100),
    fun ν hν m ρ hF N hN ms hs l n hl1 hl2 hn1 hn2 v hv ω ι => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνm : νm ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hn2' : n2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hν
  have hν100 : 100 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1' : (1 : ℝ) < X := one_lt_pow₀ hb1 (by omega)
  have hX1 : (1 : ℝ) ≤ X := hX1'.le
  have hX0 : (0 : ℝ) < X := by linarith
  have hlexp : 1 ≤ ct.lexp ℓ := by
    by_contra h0
    have h0' : ct.lexp ℓ = 0 := by omega
    have hL := HL ν hνL
    have hL1 : (ct.L ℓ : ℝ) = 1 := by
      show ((b ^ ct.lexp ℓ : ℕ) : ℝ) = 1
      rw [h0']; simp
    have := Real.one_lt_rpow hX1' hθ'
    rw [hL1] at hL
    linarith
  obtain ⟨hv0B, hBA, -, h4⟩ := H4.IntQ.eq9_num ct hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100
  obtain ⟨hv0v, hvA⟩ := H4.IntQ.eq9_mem_endpts ct ℓ (hv0B.trans hBA) v hv
  have hpow : ∀ e, min θb (θY / 2) ≤ e → X ^ (-e) ≤ X ^ (-min θb (θY / 2)) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hRHS0 : 0 ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2)) := by positivity
  by_cases hω : ω = fun _ => false
  · exact (MCQ9.smassQ_true ct m ρ ms _ fun _ _ _ _ _ => Or.inl hω).le.trans hRHS0
  set E : ℤ → Prop := fun z => (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
    H4.dist1 (n * (((MC.labG ct m ρ ι).eval z : ℤ) : ℝ) / (b : ℝ) ^ v) with hE
  have h1 := MCQ9.smassQ_anti ct m ρ ms (fun x M u t t' => E (ct.zc ms.s x M u t t' ω))
    (fun x M u t t' => (ω = fun _ => false) ∨ MC.T1P ct m ρ ms x M u t t' n v ω ι)
    (fun x M u t t' h => Or.inr h)
  have h2 := MCQ9.undoQ ct m ρ ms hs ω E
  -- Y ≥ X^θY
  have hY : X ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HY ν hνY
    have h2 := claim_eq9_L_le_Y ct hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow hX1' hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have hY0 : (0 : ℝ) < ct.Y := lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 _) hY
  have hY001 : X ^ (θY / 1000) ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hX0.le θY) hY (by norm_num : (0 : ℝ) ≤ 0.001)
    rw [← Real.rpow_mul hX0.le] at h
    convert h using 2; ring
  -- base term
  have hb1' : 1 ≤ b := by omega
  have hFb : FamOK b ν ηB m ρ := hF
  obtain ⟨hm1, hmb, -, -⟩ := hF
  have hPd' : ct.P.natDegree = d := hPd
  have hlc : ct.P.leadingCoeff = P.leadingCoeff := rfl
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  obtain ⟨hgc, hgd, hgl⟩ := MC.labG_top ct m ρ hm1 (by rw [hPd']; omega)
    (by rw [hlc]; exact hlead.ne') ι
  obtain ⟨e1, e2⟩ := MC.C_mul_lead n hn0 (MC.labG ct m ρ ι)
  have hTop : |(((ct.P.leadingCoeff * (m : ℤ) ^ ct.P.natDegree * (ct.P.natDegree : ℤ)) : ℤ) : ℝ)|
      ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := by
    rw [hPd', hlc]
    push_cast
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ d),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ))]
    have hmb' : (m : ℝ) ≤ b := by exact_mod_cast hmb.le
    have hpm : (m : ℝ) ^ d ≤ (b : ℝ) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hmb' d
    have : |(P.leadingCoeff : ℝ)| * (m : ℝ) ^ d * (d : ℝ) ≤ K1 := by
      rw [hK1]; gcongr
    linarith [HK ν hνK]
  have hAw : (b : ℝ) ^ ct.A ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le hb1.le ?_
    have : (ct.A : ℝ) ≤ 0.9 * ct.ν := by
      unfold Ctx.A Aex; exact Nat.floor_le (by positivity)
    have hνe : (ct.ν : ℝ) = ν := rfl
    linarith
  have hEe : E = fun z => (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      H4.dist1 ((((Polynomial.C n * MC.labG ct m ρ ι).eval z : ℤ) : ℝ) / (b : ℝ) ^ v) := by
    funext z
    rw [hE, eval_mul, eval_C]; push_cast; rfl
  have h3 : bmassQ ct E ≤ Cb * X ^ (-θb) := by
    rw [hEe]
    refine HB ν hνb m ρ hFb _ v (by rw [e1, hgd, hPd']; omega) (by rw [e1, hgd, hPd'])
      ((pow_le_pow_right₀ hb1.le hvA).trans hAw) ?_
    refine MC.lead_num _ hY0 _ (n : ℝ) _ ?_ ?_
    · rw [e2, hgl]
      rw [Int.cast_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left hTop (abs_nonneg _)
    · have := (h4 n hn2).trans (pow_le_pow_right₀ hb1.le hv0v)
      have h' : (|n| : ℝ) = |(n : ℝ)| := by push_cast; rfl
      rw [h'] at this
      have : (0 : ℝ) ≤ |(n : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) := by positivity
      show |(n : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) ≤ (b : ℝ) ^ v
      linarith
  -- mass
  have hjw0 : ∀ (x : ℤ) M, 0 ≤ C2.jw ct x M := fun x M => C2.jw_nonneg ct x M
  have h5 : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M ≤ 1 + Cm := by
    have hm1 := (Hm ν hνm).1
    have hsub : ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M ≤
        ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
        Finset.sum_nonneg fun M _ => hjw0 _ _
      intro x hx
      simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢
      omega
    have hXc : X ^ (-cm) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
    have := le_abs_self (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M - 1)
    have : Cm * X ^ (-cm) ≤ Cm := mul_le_of_le_one_right hCm hXc
    have hm1' : |∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M - 1|
        ≤ Cm * X ^ (-cm) := hm1
    linarith
  -- G/R
  have hX2 : 2 ≤ X ^ θY := H2 ν hn2'
  have h6 : ∀ hh : Fin ct.H, (ct.G hh : ℝ) / ct.R hh ≤ 2 * X ^ (-(θY / 2)) := by
    intro hh
    have hηH : ct.η ct.H ≤ ct.η hh := by
      unfold Ctx.η
      have : ct.pr.χ ^ (2 * ct.H) ≤ ct.pr.χ ^ (2 * (hh : ℕ)) :=
        pow_le_pow_of_le_one hχ.le hχ1 (by have := hh.2; omega)
      exact mul_le_mul_of_nonneg_right this hη.le
    have hYle : (ct.Y : ℝ) ≤ X ^ ct.η ct.H := by
      show ((⌊X ^ ct.η ct.H⌋₊ : ℕ) : ℝ) ≤ X ^ ct.η ct.H
      exact Nat.floor_le (by positivity)
    have hθη : θY ≤ ct.η hh := by
      have : X ^ θY ≤ X ^ ct.η ct.H := hY.trans hYle
      have := (Real.rpow_le_rpow_left_iff hX1').1 this
      linarith
    set η := ct.η hh with hηdef
    have hXη2 : 2 ≤ X ^ η := hX2.trans (Real.rpow_le_rpow_of_exponent_le hX1 hθη)
    have hG : (ct.G hh : ℝ) ≤ X ^ (η / 2) := by
      show ((⌊X ^ (η / 2)⌋₊ : ℕ) : ℝ) ≤ X ^ (η / 2)
      exact Nat.floor_le (by positivity)
    have hR : X ^ η / 2 ≤ (ct.R hh : ℝ) := by
      show X ^ η / 2 ≤ ((⌊X ^ η⌋₊ : ℕ) : ℝ)
      have := Nat.sub_one_lt_floor (X ^ η)
      linarith
    have hRpos : (0 : ℝ) < ct.R hh := by linarith
    have hsq : X ^ (η / 2) * X ^ (η / 2) = X ^ η := by rw [← Real.rpow_add hX0]; ring_nf
    have hneg : X ^ (-(η / 2)) * X ^ (η / 2) = 1 := by rw [← Real.rpow_add hX0]; simp
    have hp : 0 < X ^ (η / 2) := by positivity
    have hmono : X ^ (-(η / 2)) ≤ X ^ (-(θY / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [div_le_iff₀ hRpos]
    calc (ct.G hh : ℝ) ≤ X ^ (η / 2) := hG
      _ = 2 * X ^ (-(η / 2)) * (X ^ η / 2) := by
          rw [← hsq]; field_simp; nlinarith [hneg]
      _ ≤ 2 * X ^ (-(θY / 2)) * (ct.R hh : ℝ) := by gcongr
  have h7 : ∑ i : Fin N, (ct.G (ms.s.band i) : ℝ) / ct.R (ms.s.band i) ≤
      Nmax * 2 * X ^ (-(θY / 2)) := by
    calc ∑ i : Fin N, (ct.G (ms.s.band i) : ℝ) / ct.R (ms.s.band i)
        ≤ ∑ _i : Fin N, 2 * X ^ (-(θY / 2)) := Finset.sum_le_sum fun i _ => h6 _
      _ = N * (2 * X ^ (-(θY / 2))) := by simp
      _ ≤ Nmax * (2 * X ^ (-(θY / 2))) := by
          gcongr
      _ = _ := by ring
  have hS0 : 0 ≤ ∑ i : Fin N, (ct.G (ms.s.band i) : ℝ) / ct.R (ms.s.band i) :=
    Finset.sum_nonneg fun i _ => by positivity
  have a1 := mul_le_mul_of_nonneg_left (hpow θb (min_le_left _ _)) hCb
  have a2 := hpow (θY / 2) (min_le_right _ _)
  have h8 : (∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M) *
      ∑ i : Fin N, (ct.G (ms.s.band i) : ℝ) / ct.R (ms.s.band i) ≤
      (1 + Cm) * (Nmax * 2) * X ^ (-min θb (θY / 2)) := by
    calc _ ≤ (1 + Cm) * (Nmax * 2 * X ^ (-(θY / 2))) := mul_le_mul h5 h7 hS0 (by positivity)
      _ = (1 + Cm) * (Nmax * 2) * X ^ (-(θY / 2)) := by ring
      _ ≤ _ := by gcongr
  show MCQ9.F1pQ ct m ρ ℓ N ms l n v ω ι ≤ _
  refine le_trans h1 (le_trans h2 ?_)
  refine le_trans (add_le_add h3 h8) ?_
  change _ ≤ (Cb + (1 + Cm) * (Nmax * 2)) * X ^ (-min θb (θY / 2))
  nlinarith


/-- **`Eq9MCQ` from the mixed path test alone** (PROVED). -/
theorem eq9MCQ_of_F4 (b : ℕ) (hb : 2 ≤ b) (q : ℕ)
    (h4 : Eq9BndMCQ (fun _ => True) b 2 q MCQ9.F4Q) : Eq9MCQ b q :=
  eq9MCQ_of_paths b hb q (eq9F1pMCQd_holds b hb 2 rfl q) h4

/-- **App. G, d = 2 single sums** (PROVED, conditional on the §7 mixed path test `F4Q` and the
terminal `TermAvgQ`). -/
theorem mcSingle_deg2_of_F4_term (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) (q : ℕ)
    (h4 : Eq9BndMCQ (fun _ => True) b 2 q MCQ9.F4Q) (hta : TermAvgQ b hb γ q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c₁ η₁ :=
  mcSingle_deg2_of_eq9_term b hb γ hγ q (eq9MCQ_of_F4 b hb q h4) hta

end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.MCQ9.undoQ
#print axioms H4P.HL.UR.DC.IntMCQD2.eq9F1pMCQd_holds
#print axioms H4P.HL.UR.DC.IntMCQD2.eq9MCQ_of_F4
#print axioms H4P.HL.UR.DC.IntMCQD2.mcSingle_deg2_of_F4_term
