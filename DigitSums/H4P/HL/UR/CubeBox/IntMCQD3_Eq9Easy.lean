import DigitSums.H4P.HL.UR.CubeBox.IntMCQD3_Eq9Asm
import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9EasyCt
import DigitSums.H4P.HL.UR.CubeBox.IntMCEq9Base
import DigitSums.H4.IntQUniformF

/-!
# App. G, d = 2 (MCQD3): the same-path tests of `Eq9MCQ` from the base estimate (PROVED)

Port of `IntMCEq9Base` (`eq9PolyBaseMC_of`), `IntMCEq9Easy`, `IntMCEq9EasyCt` and `IntMCEq9Parts`
to the d = 2 family:

* `bmassQ` (the `(x, M, u)` part of the law, i.e. the IntQ law `C2.jw` × uniform `u`; no label
  dependence) and **`eq9PolyBaseMCQd_holds`** ((B) at d = 2: the law mass of
  `‖f(z_0)/b^w‖ < Y^{-1/4}` for a degree-1 integer polynomial `f` with
  `|lead f| Y^{0.007} ≤ b^w ≤ X^{0.9}` is power-small), from `H4.IntQU.eq9_transferQUd` and
  `IntMC.eq9_countG` (used with `d = 3`, which covers degree `1`);
* `MCQ9.drawQ_le`, `MCQ9.toBaseQ`, `MCQ9.smassQ_true`, `MCQ9.F1zQ`, `MCQ9.F1pQ`, `MCQ9.F1Q_le`;
* **`MCQ9.easyQ_ct`**: `F1zQ`, `F2Q`, `F3Q`, `F5Q` at one scale from (B). The d = 2 change is
  `F5Q`: on the identity line `l/U + n/V = 0` the test is excluded (`MCQ.pass9Q`), and off it the
  polynomial `k₁ g_{lab0} + k₂ g_ι` has degree 1 and leading coefficient `(k₁ + k₂) 2a₂m² ≠ 0`
  (the constant `g_ι - g_{lab0} = 2a₂m(ρ_ι - ρ_{lab0})` does not enter);
* **`eq9EasyMCQ_of_base`**, **`eq9MCQ_of_paths : F1pQ-bound → F4Q-bound → Eq9MCQ b q`**.

Left OPEN for `Eq9MCQ`: the per-test bounds `Eq9BndMCQ … MCQ9.F1pQ` (first test on paths `ω ≠ 0`,
family form of `eq9_single_path`) and `Eq9BndMCQ … MCQ9.F4Q` (mixed test on paths `ω ≠ 0`, family
form of `eq9_mixed_path`).
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCQD2

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCQ
open H4.Int H4.IntQ
open H4.IntU (withCP ForPU)
open H4.IntQU (RegimeQU regimeQU_and regimeQU_mono eq9_transferQUd lGrowthQU_holds)
open scoped Classical

/-- the `(x, M, u)`-part of the d = 2 family law of the base points `z_0 = x + Σ_h q_h u_h` where
the event `F` fails. -/
noncomputable def bmassQ (ct : Ctx) (F : ℤ → Prop) : ℝ :=
  ∑ x ∈ Finset.Ico ct.Xn (2 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ u ∈ ct.ubox,
    if F ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) then 0
    else C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹

/-- **(B)** at d = 2 (savings before `P`; `η` arbitrary). -/
def Eq9PolyBaseMCQd (b d q : ℕ) : Prop :=
  RegimeQU d (fun pr => ∃ θ : ℝ, 0 < θ ∧ ∃ η : ℝ, 0 < η ∧ ForPU b d pr (fun _ cts =>
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ,
      FamOK b ν η m ρ → ∀ (f : ℤ[X]) (w : ℕ), 1 ≤ f.natDegree → f.natDegree ≤ d - 1 →
        (b : ℝ) ^ w ≤ ((b : ℝ) ^ ν) ^ (0.9 : ℝ) →
        |(f.leadingCoeff : ℝ)| * ((cts ν).Y : ℝ) ^ (0.007 : ℝ) ≤ (b : ℝ) ^ w →
        bmassQ (cts ν) (fun z => ((cts ν).Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          H4.dist1 (((f.eval z : ℤ) : ℝ) / (b : ℝ) ^ w)) ≤ C * ((b : ℝ) ^ ν) ^ (-θ)))

set_option maxHeartbeats 2000000 in
/-- **PROVED**: (B) at d = 2 (no input). -/
theorem eq9PolyBaseMCQd_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (q : ℕ) :
    Eq9PolyBaseMCQd b d q := by
  refine regimeQU_mono (regimeQU_and (eq9_transferQUd b hb d hd)
    (lGrowthQU_holds b hb d (by omega))) ?_
  rintro pr ⟨⟨c, hc, htr⟩, hLg⟩
  obtain ⟨θY, hθY, HL0⟩ := hLg 1 one_pos
  obtain ⟨θ, hθ, νk, Hk⟩ := eq9_countG b hb 3 le_rfl θY hθY
  refine ⟨min θ c, lt_min hθ hc, 1, one_pos, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, νt, Ht⟩ := htr P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  refine ⟨16 + C, by positivity, max (max νt νL) (max νk 1),
    fun ν hν m ρ _hF f w hf1 hfd hbw hkw => ?_⟩
  have hνt : νt ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνk : νk ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν1 : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, withCP pr CP, ν, bands ν⟩ with hct
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hX1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ hb1.le
  have hY : ((b : ℝ) ^ ν) ^ θY ≤ (ct.Y : ℝ) := by
    have h1 := HL ν hνL
    have h2 := claim_eq9_L_le_Y ct hb
    have h3 : 1 < ((b : ℝ) ^ ν) ^ θY := Real.one_lt_rpow (one_lt_pow₀ hb1 (by omega)) hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (ct.Y : ℝ) < ((b : ℝ) ^ ν) ^ θY := max_lt h3 hlt
    have : (ct.L 1 : ℝ) ≤ max 1 (ct.Y : ℝ) := h2
    linarith
  have h1 := Ht ν hνt (fun z => (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
    H4.dist1 (((f.eval z : ℤ) : ℝ) / (b : ℝ) ^ w))
  have h2 := Hk ν hνk (ct.Y : ℝ) hY f w hf1 (by omega) hbw hkw
  have hpow : ∀ e, min θ c ≤ e → ((b : ℝ) ^ ν) ^ (-e) ≤ ((b : ℝ) ^ ν) ^ (-min θ c) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have a1 := mul_le_mul_of_nonneg_left (hpow θ (min_le_left _ _)) (by norm_num : (0 : ℝ) ≤ 16)
  have a2 := mul_le_mul_of_nonneg_left (hpow c (min_le_right _ _)) hC
  have h1' : bmassQ ct (fun z => (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      H4.dist1 (((f.eval z : ℤ) : ℝ) / (b : ℝ) ^ w)) ≤
      (((Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ¬ ((ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        H4.dist1 (((f.eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))).card : ℝ) /
          ((4 * ct.Xn : ℕ) : ℝ) + C * ((b : ℝ) ^ ν) ^ (-c) := h1
  have h2' : (((Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ¬ ((ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        H4.dist1 (((f.eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ w)))).card : ℝ) /
          ((4 * ct.Xn : ℕ) : ℝ) ≤ 16 * ((b : ℝ) ^ ν) ^ (-θ) := h2
  show bmassQ ct _ ≤ (16 + C) * ((b : ℝ) ^ ν) ^ (-min θ c)
  nlinarith

namespace MCQ9

open MC (labCtx aP T1P labG labG_top labG_high natDeg_lead_of aP_zero lead_num C_mul_lead)

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

theorem drawQ_le {N : ℕ} (ms : MSched ct.H N q) (hs : ct.SchedOK ms.s) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) :
    ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, MCQ.lawWQ ct m ρ ms x M u t t'
      ≤ C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ := by
  have hdraw :
      ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, ∏ i,
        ((labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t i) *
          (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t' i)) ≤ 1 := by
    have hdw0 : ∀ (ι : Fin q → Bool) (hb : Fin ct.H) (M p : ℕ) (c : ℤ) (t : ℕ),
        0 ≤ (labCtx ct m ρ ι).dwt hb M p c t := fun ι hb M p c t =>
      Finset.prod_nonneg fun _ _ => le_max_left _ _
    have hdl1 : ∀ (ι : Fin q → Bool) (hb : Fin ct.H) (M p : ℕ) (c : ℤ),
        ∑ t ∈ Finset.range (ct.G hb), (labCtx ct m ρ ι).dlaw hb M p c t ≤ 1 := by
      intro ι hb M p c
      unfold Ctx.dlaw
      rw [← Finset.sum_div]
      exact div_le_one_of_le₀ le_rfl (Finset.sum_nonneg fun _ _ => hdw0 _ _ _ _ _ _)
    refine claim_law_mass_abs (fun i => Finset.range (ct.G (ms.s.band i)))
      (fun i => (ms.s.band i : ℕ))
      (fun i t t' => (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u t t' i) (t i) *
        (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
          (ct.cornerPos ms.s x M u t t' i) (t' i))
      (fun i t t' => mul_nonneg (Ctx.dlaw_nonneg _ _ _ _ _ _) (Ctx.dlaw_nonneg _ _ _ _ _ _)) ?_ ?_
    · intro i t t' t2 t2' h
      have hc : ct.cornerPos ms.s x M u t t' i = ct.cornerPos ms.s x M u t2 t2' i := by
        unfold Ctx.cornerPos
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : ms.s.corner i j = true
        · have hlt := (hs i).2.2.2.2 j hj
          have := h j (Or.inl (by exact_mod_cast hlt))
          simp [hj, this.1, this.2]
        · simp [hj]
      rw [hc, (h i (Or.inr rfl)).1, (h i (Or.inr rfl)).2]
    · intro i t t'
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
      simp only [hc, Function.update_self]
      rw [← Finset.sum_mul_sum]
      exact mul_le_one₀ (hdl1 _ _ _ _ _) (Finset.sum_nonneg fun _ _ => Ctx.dlaw_nonneg _ _ _ _ _ _)
        (hdl1 _ _ _ _ _)
  have hA0 : 0 ≤ C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹ :=
    mul_nonneg (C2.jw_nonneg ct _ _) (Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
  calc ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, MCQ.lawWQ ct m ρ ms x M u t t'
      = (C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
        ∑ t ∈ ct.tbox ms.s, ∑ t' ∈ ct.tbox ms.s, ∏ i,
          ((labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t i) *
          (labCtx ct m ρ (ms.lab i)).dlaw (ms.s.band i) M (ms.s.hi i)
            (ct.cornerPos ms.s x M u t t' i) (t' i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        rfl
    _ ≤ (C2.jw ct x M * ∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * 1 :=
        mul_le_mul_of_nonneg_left hdraw hA0
    _ = _ := mul_one _

/-- a test implied by an arc test at the base point has failing mass at most the base mass. -/
theorem toBaseQ {N : ℕ} (ms : MSched ct.H N q) (hs : ct.SchedOK ms.s)
    (Q : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop) (B : ℤ → Prop)
    (h : ∀ x M u t t', B ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) → Q x M u t t') :
    smassQ ct m ρ ms Q ≤ bmassQ ct B := by
  unfold smassQ bmassQ
  refine sum_le_sum fun x _ => sum_le_sum fun M _ => sum_le_sum fun u _ => ?_
  by_cases hB : B ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ))
  · rw [if_pos hB]
    refine le_of_eq (Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun t' _ => ?_)
    rw [if_pos (h x M u t t' hB)]
  · rw [if_neg hB]
    refine le_trans (sum_le_sum fun t _ => sum_le_sum fun t' _ => ?_) (drawQ_le ct m ρ ms hs x M u)
    split_ifs
    · exact MCQ.lawWQ_nonneg ct m ρ ms _ _ _ _ _
    · exact le_rfl

theorem smassQ_true {N : ℕ} (ms : MSched ct.H N q)
    (Q : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ x M u t t', Q x M u t t') : smassQ ct m ρ ms Q = 0 := by
  unfold smassQ
  simp [h]

/-- the first test on the path `0` (any label). -/
noncomputable def F1zQ {q : ℕ} : FTy q := fun ct m ρ _ℓ _N ms _l n v ω ι =>
  smassQ ct m ρ ms (fun x M u t t' => (ω ≠ fun _ => false) ∨ T1P ct m ρ ms x M u t t' n v ω ι)

/-- the first test on the paths `ω ≠ 0` (OPEN: needs the family form of `claim_eq9_undo`). -/
noncomputable def F1pQ {q : ℕ} : FTy q := fun ct m ρ _ℓ _N ms _l n v ω ι =>
  smassQ ct m ρ ms (fun x M u t t' => (ω = fun _ => false) ∨ T1P ct m ρ ms x M u t t' n v ω ι)

theorem F1Q_le {q : ℕ} (ct : Ctx) (m : ℕ) (ρ : (Fin q → Bool) → ℤ) (ℓ : ℝ) (N : ℕ)
    (ms : MSched ct.H N q) (l n : ℤ) (v : ℕ) (ω : Fin N → Bool) (ι : Fin q → Bool) :
    F1Q ct m ρ ℓ N ms l n v ω ι ≤
      max (F1zQ ct m ρ ℓ N ms l n v ω ι) (F1pQ ct m ρ ℓ N ms l n v ω ι) := by
  by_cases hω : ω = fun _ => false
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    unfold F1Q F1zQ smassQ
    simp [hω]
  · refine le_trans (le_of_eq ?_) (le_max_right _ _)
    unfold F1Q F1pQ smassQ
    simp [hω]

set_option maxHeartbeats 4000000 in
/-- **PROVED**: the four same-path tests at one scale from (B). -/
theorem easyQ_ct (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ) (hb : 2 ≤ ct.b)
    (hη' : ct.pr.η1 ≤ 1 / 1000) (hη : 0 < ct.pr.η1) (hχ : 0 < ct.pr.χ) (hχ1 : ct.pr.χ ≤ 1)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1 / 100000) (hlexp : 1 ≤ ct.lexp ℓ) (hν : 100 ≤ ct.ν)
    (hd2 : ct.P.natDegree = 2) (hP0 : ct.P.leadingCoeff ≠ 0) (hm : 1 ≤ m)
    (hρ : Function.Injective ρ) (hY0 : (0 : ℝ) < ct.Y)
    (hTop : |(((ct.P.leadingCoeff * (m : ℤ) ^ ct.P.natDegree * (ct.P.natDegree : ℤ)) : ℤ) : ℝ)|
      ≤ (ct.Y : ℝ) ^ (0.001 : ℝ))
    {N : ℕ} (ms : MSched ct.H N q) (hs : ct.SchedOK ms.s) (l n : ℤ) (hl1 : 1 ≤ |l|)
    (hl2 : |l| ≤ (ct.L ℓ : ℤ) ^ 100) (hn1 : 1 ≤ |n|) (hn2 : |n| ≤ (ct.L ℓ : ℤ) ^ 100)
    (v : ℕ) (hv : v ∈ C2.endpts ct ℓ) (ω : Fin N → Bool) (ι : Fin q → Bool) (E : ℝ) (hE0 : 0 ≤ E)
    (hbase : ∀ (f : ℤ[X]) (w : ℕ), 1 ≤ f.natDegree → f.natDegree ≤ ct.P.natDegree - 1 →
      (ct.b : ℝ) ^ w ≤ ((ct.b : ℝ) ^ ct.ν) ^ (0.9 : ℝ) →
      |(f.leadingCoeff : ℝ)| * (ct.Y : ℝ) ^ (0.007 : ℝ) ≤ (ct.b : ℝ) ^ w →
      bmassQ ct (fun z => (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        H4.dist1 (((f.eval z : ℤ) : ℝ) / (ct.b : ℝ) ^ w)) ≤ E) :
    F1zQ ct m ρ ℓ N ms l n v ω ι ≤ E ∧ F2Q ct m ρ ℓ N ms l n v ω ι ≤ E ∧
      F3Q ct m ρ ℓ N ms l n v ω ι ≤ E ∧ F5Q ct m ρ ℓ N ms l n v ω ι ≤ E := by
  obtain ⟨hv0B, hBA, h3, h4⟩ := H4.IntQ.eq9_num ct hb hη' hη hχ hχ1 ℓ hℓ hℓ' hlexp hν
  obtain ⟨hv0v, hvA⟩ := H4.IntQ.eq9_mem_endpts ct ℓ (hv0B.trans hBA) v hv
  have hb0 : (0 : ℝ) < ct.b := by exact_mod_cast (by omega : 0 < ct.b)
  have hβ : (ct.b : ℝ) ≠ 0 := hb0.ne'
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl1
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn1
  have hYp : (0 : ℝ) ≤ (ct.Y : ℝ) ^ (0.008 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hY1 : (0 : ℝ) ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set d := ct.P.natDegree with hd
  set A0 : ℤ := ct.P.leadingCoeff * (m : ℤ) ^ d * (d : ℤ) with hA0
  -- `b^A ≤ X^{0.9}`
  have hAw : (ct.b : ℝ) ^ ct.A ≤ ((ct.b : ℝ) ^ ct.ν) ^ (0.9 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    refine Real.rpow_le_rpow_of_exponent_le hb1 ?_
    have : (ct.A : ℝ) ≤ 0.9 * ct.ν := by
      unfold Ctx.A Aex; exact Nat.floor_le (by positivity)
    linarith
  -- applying (B)
  have AB : ∀ (Q : ℤ → ℕ → (Fin ct.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop) (f : ℤ[X])
      (w : ℕ) (k : ℝ), 1 ≤ f.natDegree → f.natDegree ≤ d - 1 → w ≤ ct.A →
      |(f.leadingCoeff : ℝ)| ≤ |k| * (ct.Y : ℝ) ^ (0.001 : ℝ) →
      |k| * (ct.Y : ℝ) ^ (0.008 : ℝ) ≤ (ct.b : ℝ) ^ w →
      (∀ x M u t t', (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        H4.dist1 (((f.eval ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) : ℤ) : ℝ) /
          (ct.b : ℝ) ^ w) → Q x M u t t') →
      smassQ ct m ρ ms Q ≤ E := by
    intro Q f w k hf1 hf2 hw hL hk hQ
    refine (toBaseQ ct m ρ ms hs Q _ hQ).trans (hbase f w hf1 hf2 ?_ ?_)
    · exact (pow_le_pow_right₀ hb1 hw).trans hAw
    · exact lead_num _ hY0 _ k _ hL hk
  -- the label polynomials
  have hTop' := fun ι => labG_top ct m ρ hm (by omega) hP0 ι
  have hgd : ∀ ι, (labG ct m ρ ι).natDegree = d - 1 := fun ι => (hTop' ι).2.1
  have hgl : ∀ ι, (labG ct m ρ ι).leadingCoeff = A0 := fun ι => (hTop' ι).2.2
  have hCg : ∀ (k : ℤ), k ≠ 0 → ∀ ι, (Polynomial.C k * labG ct m ρ ι).natDegree = d - 1 ∧
      |((Polynomial.C k * labG ct m ρ ι).leadingCoeff : ℝ)| ≤
        |(k : ℝ)| * (ct.Y : ℝ) ^ (0.001 : ℝ) := by
    intro k hk ι
    obtain ⟨e1, e2⟩ := C_mul_lead k hk (labG ct m ρ ι)
    refine ⟨e1.trans (hgd ι), ?_⟩
    rw [e2, hgl ι]; push_cast
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hTop (abs_nonneg _)
  -- single test bound
  have hsingle : ∀ k : ℤ, |k| ≤ (ct.L ℓ : ℤ) ^ 100 → ∀ w, (C2.v0 ct ℓ) ≤ w →
      2 * ((|k| : ℝ) * (ct.Y : ℝ) ^ (0.008 : ℝ)) ≤ (ct.b : ℝ) ^ w := fun k hk w hw =>
    (h4 k hk).trans (pow_le_pow_right₀ hb1 hw)
  -- the mixed-test numerics (as in `claim_eq9_easy_ct`)
  set w := max (C2.B ct) v with hw
  have e1 : (ct.b : ℝ) ^ w = (ct.b : ℝ) ^ (C2.B ct) * (ct.b : ℝ) ^ (w - (C2.B ct)) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_max_left _ _)]
  have e2 : (ct.b : ℝ) ^ w = (ct.b : ℝ) ^ v * (ct.b : ℝ) ^ (w - v) := by
    rw [← pow_add, Nat.add_sub_cancel' (le_max_right _ _)]
  set k1 : ℤ := l * (ct.b : ℤ) ^ (w - (C2.B ct)) with hk1
  set k2 : ℤ := n * (ct.b : ℤ) ^ (w - v) with hk2
  have hid : ∀ a a' : ℝ, ((k1 : ℝ) * a + (k2 : ℝ) * a') / (ct.b : ℝ) ^ w =
      l * a / (ct.b : ℝ) ^ (C2.B ct) + n * a' / (ct.b : ℝ) ^ v := by
    intro a a'
    have t1 : (l : ℝ) * (ct.b : ℝ) ^ (w - (C2.B ct)) * a / (ct.b : ℝ) ^ w
        = l * a / (ct.b : ℝ) ^ (C2.B ct) := by rw [e1]; field_simp
    have t2 : (n : ℝ) * (ct.b : ℝ) ^ (w - v) * a' / (ct.b : ℝ) ^ w
        = n * a' / (ct.b : ℝ) ^ v := by rw [e2]; field_simp
    rw [hk1, hk2]; push_cast
    rw [← t1, ← t2]; ring
  have hp1 : (0 : ℝ) < (ct.b : ℝ) ^ (w - (C2.B ct)) := by positivity
  have hp2 : (0 : ℝ) < (ct.b : ℝ) ^ (w - v) := by positivity
  have hk1a : |(k1 : ℝ)| = |(l : ℝ)| * (ct.b : ℝ) ^ (w - (C2.B ct)) := by
    rw [hk1]; push_cast; rw [abs_mul, abs_of_pos hp1]
  have hk2a : |(k2 : ℝ)| = |(n : ℝ)| * (ct.b : ℝ) ^ (w - v) := by
    rw [hk2]; push_cast; rw [abs_mul, abs_of_pos hp2]
  have a1 : |(k1 : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) ≤ (ct.b : ℝ) ^ w / 2 := by
    have hlB := hsingle l hl2 (C2.B ct) hv0B
    have : (|l| : ℝ) = |(l : ℝ)| := by push_cast; rfl
    rw [hk1a, e1]; rw [this] at hlB; nlinarith
  have a2 : |(k2 : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) ≤ (ct.b : ℝ) ^ w / 2 := by
    have hnv := hsingle n hn2 v hv0v
    have : (|n| : ℝ) = |(n : ℝ)| := by push_cast; rfl
    rw [hk2a, e2]; rw [this] at hnv; nlinarith
  have hwA : w ≤ ct.A := max_le hBA hvA
  have hk1ne : k1 ≠ 0 := by
    rw [hk1]; exact mul_ne_zero hl0 (pow_ne_zero _ (by exact_mod_cast (by omega : ct.b ≠ 0)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- F1z: the first test on the path `0`
    by_cases hω : ω = fun _ => false
    · obtain ⟨hd1, hl⟩ := hCg n hn0 ι
      refine AB _ (Polynomial.C n * labG ct m ρ ι) v (n : ℝ) (by omega) (by omega) hvA hl ?_ ?_
      · have := hsingle n hn2 v hv0v
        have h' : (|n| : ℝ) = |(n : ℝ)| := by push_cast; rfl
        rw [h'] at this
        have : (0 : ℝ) ≤ |(n : ℝ)| * (ct.Y : ℝ) ^ (0.008 : ℝ) := by positivity
        linarith
      · intro x M u t t' h
        refine Or.inr ?_
        unfold T1P
        rw [hω, aP_zero]
        convert h using 2
        simp only [eval_mul, eval_C]; push_cast; ring
    · exact (smassQ_true ct m ρ ms _ fun _ _ _ _ _ => Or.inl hω).le.trans hE0
  · -- F2
    have hsplit : (ct.b : ℝ) ^ (C2.B ct) = (ct.b : ℝ) ^ (C2.v0 ct ℓ) * (ct.b : ℝ) ^ ((C2.B ct) - (C2.v0 ct ℓ)) := by
      rw [← pow_add, Nat.add_sub_cancel' hv0B]
    obtain ⟨hd1, hl⟩ := hCg l hl0 (lab0 q)
    refine AB _ (Polynomial.C l * labG ct m ρ (lab0 q)) ((C2.B ct) - (C2.v0 ct ℓ)) (l : ℝ) (by omega)
      (by omega) (le_trans (Nat.sub_le _ _) hBA) hl ?_ ?_
    · have h := h3 l hl2
      have h' : (|l| : ℝ) = |(l : ℝ)| := by push_cast; rfl
      rw [hsplit, h'] at h
      have hp : (0 : ℝ) < (ct.b : ℝ) ^ (C2.v0 ct ℓ) := by positivity
      nlinarith
    · intro x M u t t' h
      unfold T2Q
      rw [aP_zero]
      convert h using 2
      simp only [eval_mul, eval_C]; push_cast
      rw [hsplit]; field_simp
  · -- F3: the mixed test at `(0, lab0)`
    by_cases hc : (ω = fun _ => false) ∧ ι = lab0 q
    · obtain ⟨hω, hι⟩ := hc
      by_cases hz : (l : ℝ) / (ct.b : ℝ) ^ (C2.B ct) + n / (ct.b : ℝ) ^ v = 0
      · exact (smassQ_true ct m ρ ms _ fun _ _ _ _ _ => Or.inr (Or.inl ⟨hω, hz⟩)).le.trans
          hE0
      · have hk0 : k1 + k2 ≠ 0 := by
          intro h0
          apply hz
          have := hid 1 1
          have h0' : (k1 : ℝ) * 1 + (k2 : ℝ) * 1 = 0 := by
            have : ((k1 + k2 : ℤ) : ℝ) = 0 := by rw [h0]; simp
            push_cast at this; linarith
          rw [h0', zero_div] at this
          simp only [mul_one] at this
          linarith
        obtain ⟨hd1, hl⟩ := hCg (k1 + k2) hk0 (lab0 q)
        refine AB _ (Polynomial.C (k1 + k2) * labG ct m ρ (lab0 q)) w ((k1 + k2 : ℤ) : ℝ)
          (by omega) (by omega) hwA hl ?_ ?_
        · have : |((k1 + k2 : ℤ) : ℝ)| ≤ |(k1 : ℝ)| + |(k2 : ℝ)| := by
            push_cast; exact abs_add_le _ _
          nlinarith
        · intro x M u t t' h
          refine Or.inr (Or.inr ?_)
          rw [aP_zero, hω, aP_zero, hι, ← hid]
          convert h using 2
          simp only [eval_mul, eval_C]; push_cast; ring
    · exact (smassQ_true ct m ρ ms _ fun _ _ _ _ _ => Or.inl hc).le.trans hE0
  · -- F5: the NEW mixed test at `(0, ι ≠ lab0)`
    by_cases hc : (ω = fun _ => false) ∧ ι ≠ lab0 q
    · obtain ⟨hω, hι⟩ := hc
      set g0 := labG ct m ρ (lab0 q) with hg0
      set gι := labG ct m ρ ι with hgι
      set f : ℤ[X] := Polynomial.C k1 * g0 + Polynomial.C k2 * gι with hf
      have hQ : ∀ x M u t t', (ct.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤
          H4.dist1 (((f.eval ((x : ℤ) + ∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) : ℤ) : ℝ) /
            (ct.b : ℝ) ^ w) →
          (ω ≠ fun _ => false) ∨ ι = lab0 q ∨ T3Q ct m ρ ms x M u t t' l n v ω ι := by
        intro x M u t t' h
        refine Or.inr (Or.inr (Or.inr ?_))
        rw [aP_zero, hω, aP_zero, ← hid]
        convert h using 2
        rw [hf]; simp only [eval_add, eval_mul, eval_C]; push_cast; ring
      by_cases hz : (l : ℝ) / (ct.b : ℝ) ^ (C2.B ct) + n / (ct.b : ℝ) ^ v = 0
      · -- d = 2: the identity line is excluded at `(0, ι)` for every label
        exact (smassQ_true ct m ρ ms _ fun _ _ _ _ _ => Or.inr (Or.inr (Or.inl ⟨hω, hz⟩))).le.trans
          hE0
      have hk0 : k1 + k2 ≠ 0 := by
        intro h0
        apply hz
        have := hid 1 1
        have h0' : (k1 : ℝ) * 1 + (k2 : ℝ) * 1 = 0 := by
          have : ((k1 + k2 : ℤ) : ℝ) = 0 := by rw [h0]; simp
          push_cast at this; linarith
        rw [h0', zero_div] at this
        simp only [mul_one] at this
        linarith
      have hc0 : f.coeff (d - 1) = (k1 + k2) * A0 := by
        rw [hf, coeff_add, coeff_C_mul, coeff_C_mul, (hTop' (lab0 q)).1, (hTop' ι).1, hA0]
        ring
      have hne : (k1 + k2) * A0 ≠ 0 := by
        refine mul_ne_zero hk0 ?_
        rw [← hgl ι]
        intro h0
        rw [leadingCoeff_eq_zero] at h0
        have := hgd ι
        rw [h0, natDegree_zero] at this
        omega
      obtain ⟨hfd, hfl⟩ := natDeg_lead_of f (d - 1) _ hc0 hne (fun j hj => by
        rw [hf, coeff_add, coeff_C_mul, coeff_C_mul, labG_high ct m ρ _ j (by omega),
          labG_high ct m ρ _ j (by omega)]; ring)
      refine AB _ f w ((k1 : ℝ) + k2) (by omega) (by omega) hwA ?_ ?_ hQ
      · rw [hfl]; push_cast
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hTop (abs_nonneg _)
      · have : |(k1 : ℝ) + k2| ≤ |(k1 : ℝ)| + |(k2 : ℝ)| := abs_add_le _ _
        nlinarith
    · refine (smassQ_true ct m ρ ms _ fun _ _ _ _ _ => ?_).le.trans hE0
      by_cases hω : ω = fun _ => false
      · exact Or.inr (Or.inl (by by_contra h; exact hc ⟨hω, h⟩))
      · exact Or.inl hω

end MCQ9

set_option maxHeartbeats 4000000 in
/-- **PROVED** (d = 2): the three distinguished tests and the same-path test at `(0, ι ≠ lab0)`
from (B). -/
theorem eq9EasyMCQd_of_base (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (q : ℕ)
    (hB : Eq9PolyBaseMCQd b d q) :
    Eq9BndMCQ (fun _ => True) b d q (fun ct m ρ ℓ N ms l n v ω ι =>
      max (max (max (MCQ9.F1zQ ct m ρ ℓ N ms l n v ω ι) (MCQ9.F2Q ct m ρ ℓ N ms l n v ω ι))
        (MCQ9.F3Q ct m ρ ℓ N ms l n v ω ι)) (MCQ9.F5Q ct m ρ ℓ N ms l n v ω ι)) := by
  have hb2 : RegimeQU d (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ 1 / 1000 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
    intro m E hE a0 c0 l' ha1 ha2 hc0 hs
    exact ⟨0, fun k _ _ => ⟨1 / 1000, by norm_num, fun η1 h1 h2 =>
      ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le⟩⟩⟩⟩
  unfold Eq9BndMCQ
  refine regimeQU_mono (regimeQU_and hb2 (regimeQU_and hB (lGrowthQU_holds b hb d (by omega)))) ?_
  rintro pr ⟨⟨hη, hη', hχ, hχ1⟩, hB', hLg⟩ hg
  obtain ⟨θ, hθ, ηB, hηB, hbase⟩ := hB'
  obtain ⟨θY, hθY, HY0⟩ := hLg 1 one_pos
  refine ⟨θ, hθ, 1 / 100000, by norm_num, fun ℓ hℓ hℓ' Nmax => ?_⟩
  obtain ⟨θ', hθ', HL0⟩ := hLg ℓ hℓ
  refine ⟨min ηB (θY / 2000), lt_min hηB (by positivity), ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨C, hC, νb, HB⟩ := hbase P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL0 P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νY, HY⟩ := HY0 P hPd hlead CP hCP ν1 bands hbands
  set K1 : ℝ := |(P.leadingCoeff : ℝ)| * (d : ℝ) * (b : ℝ) ^ d * (d : ℝ) with hK1
  obtain ⟨νK, HK⟩ := claim_eq9_tend b hb (θY / 2000) (by positivity) (2 * K1)
  refine ⟨C, hC, max (max (max νb νL) (max νY νK)) 100,
    fun ν hν m ρ hF N hN ms hs l n hl1 hl2 hn1 hn2 v hv ω ι => ?_⟩
  have hνb : νb ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hν
  have hνY : νY ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hνK : νK ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hν
  have hν100 : 100 ≤ ν := le_trans (le_max_right _ _) hν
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
  -- `X^{θ_Y/1000} ≤ Y^{0.001}`
  have hY001 : X ^ (θY / 1000) ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hX0.le θY) hY (by norm_num : (0 : ℝ) ≤ 0.001)
    rw [← Real.rpow_mul hX0.le] at h
    convert h using 2; ring
  set Xη : ℝ := X ^ (θY / 2000) with hXη
  have hXη0 : 0 ≤ Xη := Real.rpow_nonneg hX0.le _
  have hXη1 : 1 ≤ Xη := Real.one_le_rpow hX1 (by positivity)
  have hXηsq : Xη * Xη = X ^ (θY / 1000) := by
    rw [hXη, ← Real.rpow_add hX0]; ring_nf
  have hK : 2 * K1 ≤ Xη := HK ν hνK
  have hK0 : 0 ≤ K1 := by positivity
  have hKY : K1 * (2 * Xη) ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := by
    have : K1 * (2 * Xη) = (2 * K1) * Xη := by ring
    rw [this]
    calc (2 * K1) * Xη ≤ Xη * Xη := mul_le_mul_of_nonneg_right hK hXη0
      _ = X ^ (θY / 1000) := hXηsq
      _ ≤ _ := hY001
  have hb1' : 1 ≤ b := by omega
  have hFb : FamOK b ν ηB m ρ := famOK_mono hb1' (min_le_left _ _) hF
  obtain ⟨hm1, hmb, hinj, hρb⟩ := famOK_mono hb1' (min_le_right _ _) hF
  have hPd' : ct.P.natDegree = d := hPd
  have hlc : ct.P.leadingCoeff = P.leadingCoeff := rfl
  have hmb' : (m : ℝ) ≤ b := by exact_mod_cast hmb.le
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hρ' : ∀ ω, |(ρ ω : ℝ)| ≤ Xη := by
    intro ω
    have := hρb ω
    push_cast at this
    exact this
  have hTop : |(((ct.P.leadingCoeff * (m : ℤ) ^ ct.P.natDegree * (ct.P.natDegree : ℤ)) : ℤ) : ℝ)|
      ≤ (ct.Y : ℝ) ^ (0.001 : ℝ) := by
    rw [hPd', hlc]
    push_cast
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ d),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ))]
    have hpm : (m : ℝ) ^ d ≤ (b : ℝ) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hmb' d
    have : |(P.leadingCoeff : ℝ)| * (m : ℝ) ^ d * (d : ℝ) ≤ K1 * (2 * Xη) := by
      rw [hK1]
      calc |(P.leadingCoeff : ℝ)| * (m : ℝ) ^ d * (d : ℝ)
          ≤ |(P.leadingCoeff : ℝ)| * (b : ℝ) ^ d * (d : ℝ) := by gcongr
        _ = (|(P.leadingCoeff : ℝ)| * 1 * (b : ℝ) ^ d * (d : ℝ)) * 1 := by ring
        _ ≤ (|(P.leadingCoeff : ℝ)| * (d : ℝ) * (b : ℝ) ^ d * (d : ℝ)) * (2 * Xη) := by
          gcongr
          linarith
    linarith
  have hE0 : 0 ≤ C * ct.Xr ^ (-θ) := by
    have : (0 : ℝ) ≤ ct.Xr := by show (0 : ℝ) ≤ (b : ℝ) ^ ν; positivity
    positivity
  obtain ⟨e1, e2, e3, e5⟩ := MCQ9.easyQ_ct ct m ρ hb hη' hη hχ hχ1 ℓ hℓ hℓ'.le hlexp hν100
    (by rw [hPd']; exact hd) (by rw [hlc]; exact hlead.ne') hm1 hinj hY0 hTop ms hs
    l n hl1 hl2 hn1 hn2 v hv ω ι _ hE0
    (fun f w h1 h2 h3 h4 => HB ν hνb m ρ hFb f w h1 (by rw [hPd'] at h2; exact h2) h3 h4)
  exact max_le (max_le (max_le e1 e2) e3) e5

/-- **PROVED** (d = 2): `Eq9` from (B) and the two path tests. -/
theorem eq9MCQd_of_paths (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : d = 2) (q : ℕ)
    (h1p : Eq9BndMCQ (fun _ => True) b d q MCQ9.F1pQ)
    (h4 : Eq9BndMCQ (fun _ => True) b d q MCQ9.F4Q) :
    RegimeQU d (fun pr => ∃ ℓ0 : ℝ, 0 < ℓ0 ∧ ∀ ℓ : ℝ, 0 < ℓ → ℓ < ℓ0 → ∀ Nmax : ℕ,
      ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧
      ForPU b d pr (fun _ cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ m : ℕ, ∀ ρ : (Fin q → Bool) → ℤ, FamOK b ν η m ρ →
        ∀ N ≤ Nmax, ∀ ms : MSched (cts ν).H N q, (cts ν).SchedOK ms.s →
          MCQ.failMassQ (cts ν) m ρ ms ℓ ≤ C * ((b : ℝ) ^ ν) ^ (-c))) := by
  have hE := eq9EasyMCQd_of_base b hb d hd q (eq9PolyBaseMCQd_holds b hb d hd q)
  have hz : Eq9BndMCQ (fun _ => True) b d q MCQ9.F1zQ := eq9_bnd_monoMCQ _ b d q _ _
    (fun _ _ _ _ _ _ _ _ _ _ _ =>
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hE
  have h1 : Eq9BndMCQ (fun _ => True) b d q MCQ9.F1Q := eq9_bnd_monoMCQ _ b d q _ _ MCQ9.F1Q_le
    (eq9_bnd_maxMCQ _ b hb d q _ _ hz h1p)
  have h2 : Eq9BndMCQ (fun _ => True) b d q MCQ9.F2Q := eq9_bnd_monoMCQ _ b d q _ _
    (fun _ _ _ _ _ _ _ _ _ _ _ =>
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hE
  have h3 : Eq9BndMCQ (fun _ => True) b d q MCQ9.F3Q := eq9_bnd_monoMCQ _ b d q _ _
    (fun _ _ _ _ _ _ _ _ _ _ _ => (le_max_right _ _).trans (le_max_left _ _)) hE
  have h5 : Eq9BndMCQ (fun _ => True) b d q MCQ9.F5Q := eq9_bnd_monoMCQ _ b d q _ _
    (fun _ _ _ _ _ _ _ _ _ _ _ => le_max_right _ _) hE
  exact eq9MCQd_of_bnds b hb d q h1 h2 h3 h4 h5

/-- **`Eq9MCQ` from the two path tests** (PROVED; the same-path tests are discharged by (B)). -/
theorem eq9MCQ_of_paths (b : ℕ) (hb : 2 ≤ b) (q : ℕ)
    (h1p : Eq9BndMCQ (fun _ => True) b 2 q MCQ9.F1pQ)
    (h4 : Eq9BndMCQ (fun _ => True) b 2 q MCQ9.F4Q) : Eq9MCQ b q :=
  eq9MCQd_of_paths b hb 2 rfl q h1p h4

/-- **App. G, d = 2 single sums** (PROVED, conditional on the two §7 path tests and `TermAvgQ`). -/
theorem mcSingle_deg2_of_paths_term (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : GammaOK b γ) (q : ℕ)
    (h1p : Eq9BndMCQ (fun _ => True) b 2 q MCQ9.F1pQ)
    (h4 : Eq9BndMCQ (fun _ => True) b 2 q MCQ9.F4Q) (hta : TermAvgQ b hb γ q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧
      ∀ P : ℤ[X], P.natDegree = 2 → 0 < P.leadingCoeff → MCSingle b P γ q u₀ c₁ η₁ :=
  mcSingle_deg2_of_eq9_term b hb γ hγ q (eq9MCQ_of_paths b hb q h1p h4) hta


end H4P.HL.UR.DC.IntMCQD2

#print axioms H4P.HL.UR.DC.IntMCQD2.eq9PolyBaseMCQd_holds
#print axioms H4P.HL.UR.DC.IntMCQD2.MCQ9.toBaseQ
#print axioms H4P.HL.UR.DC.IntMCQD2.MCQ9.easyQ_ct
#print axioms H4P.HL.UR.DC.IntMCQD2.eq9EasyMCQd_of_base
#print axioms H4P.HL.UR.DC.IntMCQD2.eq9MCQ_of_paths
#print axioms H4P.HL.UR.DC.IntMCQD2.mcSingle_deg2_of_paths_term
