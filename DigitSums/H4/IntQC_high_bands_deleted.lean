import Mathlib
import DigitSums.H4.IntQuadSkeleton

/-!
# `claimQ_high_bands_deleted` (INT §6 at `d = 2`, PR l.48)

Adapted from `IntC_claim_high_bands_deleted.lean` (`H4.Int.claim_high_bands_deleted_*`): every
degree-independent lemma is reused by name from `H4.Int`; the lemmas that mention the `d = 2`
objects `C2.jw/Z/Mset/model/term/W/Wext/lawW` or the regime are copied here with prefix
`high_bands_deleted_`.  Open skeleton claims used: `claimQ_eq4`, `claimQ_mass`,
`claimQ_cauchy_step`, `claimQ_guard` (bundled as `high_bands_deleted_Hyps`).
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntQ

open H4.Int

noncomputable section

/-- the open skeleton claims used by this file. -/
def high_bands_deleted_Hyps : Prop :=
  claimQ_eq4 ∧ claimQ_mass ∧ claimQ_cauchy_step ∧ claimQ_guard

/-! ## Definitions of the stage quantity -/

/-- the law after `k` steps: `(x, M)` from `W/Z`, `u` uniform, draws of steps `i < k` from (8),
draws of steps `i ≥ k` frozen at `0`. -/
def high_bands_deleted_lawK (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (k : ℕ) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  (C2.jw ct) x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
    ∏ i : Fin N, (if (i : ℕ) < k then
        ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t i) *
          ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t' i)
      else if t i = 0 ∧ t' i = 0 then 1 else 0)

/-- the stage quantity: law-average of the absolute inner mean (`x ∈ [X, 2X)`). -/
def high_bands_deleted_Phi (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (k kd hc : ℕ) (γ : ℝ)
    (Rp : ℝ[X]) : ℝ :=
  ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
    ∑ t' ∈ ct.tbox s, high_bands_deleted_lawK ct s k x M u t t' *
      ‖H4.Int.claim_high_bands_deleted_inner ct s k kd hc γ Rp x M u t t'‖

/-! ## The iteration (PROVED) -/

/-! ## Elementary facts (PROVED) -/

theorem high_bands_deleted_jw_nonneg (ct : Ctx) (hZ : 0 ≤ (C2.Z ct) 1) (x : ℤ) (M : ℕ) :
    0 ≤ (C2.jw ct) x M := by
  unfold C2.jw C2.Wext C2.W
  apply div_nonneg (div_nonneg _ hZ) (by positivity)
  split_ifs
  · apply Finset.prod_nonneg; intro τ _
    unfold ptent
    refine mul_nonneg (inv_nonneg.2 (mul_nonneg zero_le_one ?_)) (le_max_left _ _)
    unfold Ctx.sig Ctx.Xr; exact Real.rpow_nonneg (by positivity) _
  · exact le_rfl

theorem high_bands_deleted_lawK_nonneg (ct : Ctx) (hZ : 0 ≤ (C2.Z ct) 1) {N : ℕ}
    (s : Sched ct.H N) (k : ℕ) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    0 ≤ high_bands_deleted_lawK ct s k x M u t t' := by
  unfold high_bands_deleted_lawK
  refine mul_nonneg (mul_nonneg (high_bands_deleted_jw_nonneg ct hZ x M)
    (Finset.prod_nonneg fun h _ => inv_nonneg.2 (Nat.cast_nonneg _))) ?_
  apply Finset.prod_nonneg; intro i _
  split_ifs
  · exact mul_nonneg (H4.Int.claim_high_bands_deleted_dlaw_nonneg _ _ _ _ _ _)
      (H4.Int.claim_high_bands_deleted_dlaw_nonneg _ _ _ _ _ _)
  · exact zero_le_one
  · exact le_rfl

theorem high_bands_deleted_Phi_nonneg (ct : Ctx) (hZ : 0 ≤ (C2.Z ct) 1) {N : ℕ}
    (s : Sched ct.H N) (k kd hc : ℕ) (γ : ℝ) (Rp : ℝ[X]) :
    0 ≤ high_bands_deleted_Phi ct s k kd hc γ Rp := by
  unfold high_bands_deleted_Phi
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
      mul_nonneg (high_bands_deleted_lawK_nonneg ct hZ s k x M u t t') (norm_nonneg _)

/-! ## The INT schedule: steps band by band, every word × every formal corner -/

/-! ### Words of one band -/

/-! ## Named sub-lemmas (the analytic content of INT §6) -/


/-- elementary facts at large scale: `Z ≥ 0`, `R_h, G_h, Y ≥ 1`, and `0 ≤ model ≤ 2`
(the latter from `claim_mass`: the `(x, M)`-mass is `1 + O(X^{-c})`). -/
theorem high_bands_deleted_basics (hQ : high_bands_deleted_Hyps) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      0 ≤ (C2.Z (cts ν)) 1 ∧ (∀ h, 1 ≤ (cts ν).R h) ∧ (∀ h, 1 ≤ (cts ν).G h) ∧ 1 ≤ (cts ν).Y ∧
      (∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (C2.Mset (cts ν)), (C2.jw (cts ν)) x M ≤ 2) ∧
      ∀ (a a' : ℕ) (Rp : ℝ[X]), 0 ≤ (C2.model (cts ν)) γ Rp a a' ∧ (C2.model (cts ν)) γ Rp a a' ≤ 2)) := by
  have H := regimeQ_and (hQ.1 b hb P hd hlead) (hQ.2.1 b hb P hd hlead)
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨k0, hk⟩ := H m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H2⟩ := hk k hk1 hk2
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H2 η1 h1 h2
  refine ⟨χ0, hχ0, fun χ h3 h4 => ?_⟩
  obtain ⟨heq4, hmass⟩ := G χ h3 h4
  intro ν1 bands hbands
  obtain ⟨c1, hc1, C1, hC1, ν2, h4'⟩ := heq4 ν1 bands hbands
  obtain ⟨c, hc, C, hC, ν3, h5⟩ := hmass ν1 bands hbands
  obtain ⟨ν4, h6⟩ := H4.Int.claim_high_bands_deleted_small b hb C c hc
  refine ⟨max ν2 (max ν3 ν4), fun ν hν => ?_⟩
  have hν2 : ν2 ≤ ν := le_trans (le_max_left _ _) hν
  have hν3 : ν3 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν4 : ν4 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, ⟨m, E, a0, k, CP, η1, χ⟩, ν, bands ν⟩ with hct
  have hb1 : 1 ≤ ct.b := by simp only [hct]; omega
  have hη : 0 ≤ ct.pr.η1 := by simp only [hct]; linarith
  have hZ : 0 ≤ (C2.Z ct) 1 := by linarith [(h4' ν hν2).2.2]
  have hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), (C2.jw ct) x M ≤ 2 := by
    have hm := (h5 ν hν3).1
    have hsm := h6 ν hν4
    have := (abs_le.1 hm).2
    simp only [hct] at this ⊢
    linarith
  refine ⟨hZ, H4.Int.claim_high_bands_deleted_R_one_le ct hb1 hη,
    H4.Int.claim_high_bands_deleted_G_one_le' ct hb1 hη, H4.Int.claim_high_bands_deleted_R_one_le ct hb1 hη _,
    hjw, fun a a' Rp => ?_⟩
  have hterm : ∀ x ∈ Finset.range (4 * ct.Xn), ∀ M ∈ (C2.Mset ct),
      0 ≤ (C2.jw ct) x M * (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then 1 else 0) *
        ‖((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
          ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, ct.F γ Rp (ct.pos x M u y)‖ ∧
      (C2.jw ct) x M * (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then 1 else 0) *
        ‖((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
          ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, ct.F γ Rp (ct.pos x M u y)‖ ≤ (C2.jw ct) x M := by
    intro x _ M _
    have hj := high_bands_deleted_jw_nonneg ct hZ x M
    have hn := H4.Int.claim_high_bands_deleted_avg_le_one ct (fun u y => ct.F γ Rp (ct.pos x M u y))
      (fun u y => by unfold Ctx.F; rw [H4.norm_e])
    have hi0 : (0 : ℝ) ≤ (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then 1 else 0) := by split_ifs <;> norm_num
    have hi1 : (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    refine ⟨by positivity, ?_⟩
    calc _ ≤ (C2.jw ct) x M * 1 * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hi1 hj) hn (norm_nonneg _) (by positivity)
      _ = (C2.jw ct) x M := by ring
  constructor
  · unfold C2.model
    exact Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun M hM => (hterm x hx M hM).1
  · have hle : (C2.model ct) γ Rp a a' ≤
        ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), (C2.jw ct) x M := by
      unfold C2.model
      exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun M hM => (hterm x hx M hM).2
    exact hle.trans hjw

/-- §6 ¶2 (start): the model average is at most the stage-`0` quantity with every coordinate
inner (for `x` retained inside `I ⊆ [X, 2X)`, the inner means coincide; `u, t` sums normalize). -/
theorem high_bands_deleted_start (ct : Ctx) (hb : 1 ≤ ct.b) (hZ : 0 ≤ (C2.Z ct) 1)
    (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (s : Sched ct.H N) (γ : ℝ) (Rp : ℝ[X]) (a a' : ℕ)
    (ha : ct.Xn ≤ a) (ha' : a' ≤ 2 * ct.Xn) :
    (C2.model ct) γ Rp a a' ≤ high_bands_deleted_Phi ct s 0 0 0 γ Rp := by
  set I : ℤ → ℕ → ℂ := fun x M => ((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
    ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, ct.F γ Rp (ct.pos x M u y) with hI
  set g : ℤ → ℝ := fun x => ∑ M ∈ (C2.Mset ct), (C2.jw ct) x M * ‖I x M‖ with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun M _ =>
    mul_nonneg (high_bands_deleted_jw_nonneg ct hZ x M) (norm_nonneg _)
  -- the stage-0 quantity
  have hin : ∀ x M u t t', H4.Int.claim_high_bands_deleted_inner ct s 0 0 0 γ Rp x M u t t' = I x M := by
    intro x M u t t'
    have hω : (Finset.univ.filter fun ω : Fin N → Bool => ∀ i : Fin N, 0 ≤ (i : ℕ) → ω i = false)
        = {fun _ => false} := by
      ext ω; simp [funext_iff]
    have hu : ct.ubox.filter (fun u' => ∀ h : Fin ct.H, (h : ℕ) < 0 → u' h = u h) = ct.ubox := by
      apply Finset.filter_true_of_mem; intro u' _ h hh; exact absurd hh (Nat.not_lt_zero _)
    have hdel : ∀ ω, H4.Int.claim_high_bands_deleted_dels ct s 0 ω = ∅ := by
      intro ω; unfold H4.Int.claim_high_bands_deleted_dels; simp
    have hcp : ∀ z : ℂ, cpow (fun _ : Fin N => false) z = z := by
      intro z; unfold cpow; simp
    have hprod : (∏ h : Fin ct.H, (if 0 ≤ (h : ℕ) then (ct.R h : ℂ) else 1))
        = ∏ h : Fin ct.H, (ct.R h : ℂ) :=
      Finset.prod_congr rfl fun h _ => if_pos (Nat.zero_le _)
    have he0 : Spec.e 0 = 1 := by simp [Spec.e]
    unfold H4.Int.claim_high_bands_deleted_inner
    rw [hω, hu, hprod, hI]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u' _ =>
      Finset.sum_congr rfl fun y _ => ?_)
    rw [Finset.prod_singleton, hcp]
    unfold H4.Int.claim_high_bands_deleted_Fd
    rw [hdel, Finset.sum_empty, mul_zero, neg_zero, he0, mul_one]
    refine congrArg (ct.F γ Rp) ?_
    unfold Ctx.zc Ctx.pos
    simp
  have hlaw : ∀ x M u (t t' : Fin N → ℕ), high_bands_deleted_lawK ct s 0 x M u t t' =
      (C2.jw ct) x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * (if t = 0 ∧ t' = 0 then 1 else 0) := by
    intro x M u t t'
    unfold high_bands_deleted_lawK
    simp only [Nat.not_lt_zero, if_false]
    rw [Fintype.prod_boole]
    congr 2
    simp [funext_iff, forall_and]
  have h0t : (0 : Fin N → ℕ) ∈ ct.tbox s := by
    unfold Ctx.tbox; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  have hRne : (∏ h : Fin ct.H, (ct.R h : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun h _ => by have := hR h; positivity
  have hPhi : high_bands_deleted_Phi ct s 0 0 0 γ Rp
      = ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), g x := by
    unfold high_bands_deleted_Phi
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hg]
    refine Finset.sum_congr rfl fun M _ => ?_
    simp only [hin, hlaw]
    have hts : ∀ c : ℝ, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
        c * (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) = c := by
      intro c
      rw [Finset.sum_eq_single (0 : Fin N → ℕ)]
      · rw [Finset.sum_eq_single (0 : Fin N → ℕ)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd h0t h
      · intro b _ hb
        exact Finset.sum_eq_zero fun t' _ => by simp [hb]
      · intro h; exact absurd h0t h
    have hts' : ∀ u : Fin ct.H → ℕ, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
        (C2.jw ct) x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) *
          ‖I x M‖ = (C2.jw ct) x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ‖I x M‖ := by
      intro u
      have := hts ((C2.jw ct) x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ‖I x M‖)
      rw [← this]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
      ring
    rw [Finset.sum_congr rfl fun u _ => hts' u, Finset.sum_const, nsmul_eq_mul,
      H4.Int.claim_high_bands_deleted_card_ubox, Finset.prod_inv_distrib]
    field_simp
  rw [hPhi]
  -- the model side
  have hXr : ct.Xr = (ct.Xn : ℝ) := by unfold Ctx.Xr Ctx.Xn; push_cast; rfl
  have hX95 : 0 < ct.Xr ^ (0.95 : ℝ) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (H4.Int.claim_high_bands_deleted_Xr_one_le ct hb)) _
  set S := (Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ct.Xn ≤ x ∧ x < 2 * ct.Xn) with hS
  have h1 : (C2.model ct) γ Rp a a' ≤ ∑ x ∈ S, g x := by
    unfold C2.model
    rw [hS, Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hc hx
    · simp only [hg, hI]
      refine Finset.sum_le_sum fun M _ => ?_
      rw [mul_one]
    · exfalso; apply hx
      obtain ⟨hc1, hc2⟩ := hc
      have ha1 : (ct.Xn : ℝ) ≤ a := by exact_mod_cast ha
      have ha2 : (a' : ℝ) ≤ 2 * ct.Xn := by exact_mod_cast ha'
      constructor
      · have : (ct.Xn : ℝ) ≤ x := by linarith
        exact_mod_cast this
      · have : (x : ℝ) < 2 * ct.Xn := by linarith
        exact_mod_cast this
    · simp only [mul_zero, zero_mul, Finset.sum_const_zero]; exact hg0 _
    · simp
  have h2 : ∑ x ∈ S, g x = ∑ z ∈ S.image (fun x : ℕ => (x : ℤ)), g z :=
    (Finset.sum_image fun x _ y _ hxy => by exact_mod_cast hxy).symm
  have h3 : S.image (fun x : ℕ => (x : ℤ)) ⊆ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn) := by
    intro z hz
    simp only [Finset.mem_image, hS, Finset.mem_filter, Finset.mem_range] at hz
    obtain ⟨x, ⟨_, hx1, hx2⟩, rfl⟩ := hz
    simp only [Finset.mem_Ico]; constructor <;> omega
  rw [h2] at h1
  exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg h3 fun z _ _ => hg0 z)

/-- the stage law reads only coordinates below `hc` when every step taken lies in a band `≤ hc`. -/
theorem high_bands_deleted_lawK_agree (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (k hc : ℕ)
    (hband : ∀ i : Fin N, (i : ℕ) < k → (s.band i : ℕ) ≤ hc) (x : ℤ) (M : ℕ)
    (u v : Fin ct.H → ℕ) (huv : ∀ h : Fin ct.H, (h : ℕ) < hc → v h = u h) (t t' : Fin N → ℕ) :
    high_bands_deleted_lawK ct s k x M v t t' = high_bands_deleted_lawK ct s k x M u t t' := by
  unfold high_bands_deleted_lawK
  refine congrArg (HMul.hMul _) (Finset.prod_congr rfl fun i _ => ?_)
  split_ifs with hi
  · have hsum : (∑ h : Fin ct.H, (if h < s.band i then ct.q h M * (v h : ℤ) else 0))
        = ∑ h : Fin ct.H, (if h < s.band i then ct.q h M * (u h : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun h _ => ?_
      split_ifs with hh
      · rw [huv h (lt_of_lt_of_le (Fin.lt_def.1 hh) (hband i hi))]
      · rfl
    have hc : ct.cornerPos s x M v t t' i = ct.cornerPos s x M u t t' i := by
      unfold Ctx.cornerPos
      rw [hsum]
    rw [hc]
  all_goals rfl

/-- moving coordinates `u_h`, `hc ≤ h < hc'`, from inner to outer (triangle inequality), when the
laws of the steps taken so far only read outer coordinates. -/
theorem high_bands_deleted_mono (ct : Ctx) (hZ : 0 ≤ (C2.Z ct) 1) (hR : ∀ h, 1 ≤ ct.R h)
    (hY : 1 ≤ ct.Y) {N : ℕ} (s : Sched ct.H N) (k kd hc hc' : ℕ) (γ : ℝ) (Rp : ℝ[X])
    (hle : hc ≤ hc') (hband : ∀ i : Fin N, (i : ℕ) < k → (s.band i : ℕ) ≤ hc) :
    high_bands_deleted_Phi ct s k kd hc γ Rp ≤ high_bands_deleted_Phi ct s k kd hc' γ Rp := by
  unfold high_bands_deleted_Phi
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := ct.ubox)]
  conv_rhs => rw [Finset.sum_comm, Finset.sum_comm (s := ct.ubox)]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t' _ => ?_
  set L := fun u => high_bands_deleted_lawK ct s k x M u t t' with hL
  set I' := fun v => ‖H4.Int.claim_high_bands_deleted_inner ct s k kd hc' γ Rp x M v t t'‖ with hI'
  have hP := H4.Int.claim_high_bands_deleted_Pc_pos ct hR hc
  have hstep : ∀ u ∈ ct.ubox, L u * ‖H4.Int.claim_high_bands_deleted_inner ct s k kd hc γ Rp x M u t t'‖
      ≤ ∑ v ∈ H4.Int.claim_high_bands_deleted_T ct hc u, (H4.Int.claim_high_bands_deleted_Pc ct hc)⁻¹ * (L v * I' v) := by
    intro u hu
    rw [H4.Int.claim_high_bands_deleted_inner_avg ct hR hY s k kd hc hc' γ Rp hle x M u hu t t',
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hP.le]
    have hL0 : 0 ≤ L u := high_bands_deleted_lawK_nonneg ct hZ s k x M u t t'
    calc L u * ((H4.Int.claim_high_bands_deleted_Pc ct hc)⁻¹ *
          ‖∑ v ∈ H4.Int.claim_high_bands_deleted_T ct hc u,
            H4.Int.claim_high_bands_deleted_inner ct s k kd hc' γ Rp x M v t t'‖)
        ≤ L u * ((H4.Int.claim_high_bands_deleted_Pc ct hc)⁻¹ * ∑ v ∈ H4.Int.claim_high_bands_deleted_T ct hc u, I' v) := by
          apply mul_le_mul_of_nonneg_left _ hL0
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hP.le)
      _ = ∑ v ∈ H4.Int.claim_high_bands_deleted_T ct hc u, (H4.Int.claim_high_bands_deleted_Pc ct hc)⁻¹ * (L v * I' v) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hv' := ((H4.Int.claim_high_bands_deleted_T_mem ct hc u v).1 hv).2
          rw [hL]; simp only
          rw [high_bands_deleted_lawK_agree ct s k hc hband x M u v hv' t t']
          ring
  refine (Finset.sum_le_sum hstep).trans (le_of_eq ?_)
  have hswap : ∑ u ∈ ct.ubox, ∑ v ∈ H4.Int.claim_high_bands_deleted_T ct hc u,
        (H4.Int.claim_high_bands_deleted_Pc ct hc)⁻¹ * (L v * I' v)
      = ∑ v ∈ ct.ubox, ∑ u ∈ H4.Int.claim_high_bands_deleted_T ct hc v,
        (H4.Int.claim_high_bands_deleted_Pc ct hc)⁻¹ * (L v * I' v) := by
    refine Finset.sum_comm' fun u v => ?_
    simp only [H4.Int.claim_high_bands_deleted_T_mem]
    constructor
    · rintro ⟨hu, hv, hvu⟩; exact ⟨⟨hu, fun h hh => (hvu h hh).symm⟩, hv⟩
    · rintro ⟨⟨hu, huv⟩, hv⟩; exact ⟨hu, hv, fun h hh => (huv h hh).symm⟩
  rw [hswap]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_const, nsmul_eq_mul, H4.Int.claim_high_bands_deleted_T_card ct hc v hv]
  field_simp
  rfl

/-! ### Draw reindexing: the stage law `k + 1` from the stage law `k` -/

theorem high_bands_deleted_lawK_zero (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (k : Fin N)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (h : ¬(t k = 0 ∧ t' k = 0)) :
    high_bands_deleted_lawK ct s k x M u t t' = 0 := by
  unfold high_bands_deleted_lawK
  rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [if_neg (lt_irrefl _), if_neg h]), mul_zero]

theorem high_bands_deleted_lawK_succ (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (hOK : ct.SchedOK s) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ht : t k = 0) (ht' : t' k = 0)
    (a b : ℕ) :
    high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u (Function.update t k a)
        (Function.update t' k b) =
      high_bands_deleted_lawK ct s k x M u t t' *
        H4.Int.claim_high_bands_deleted_D ct s k x M u t t' a * H4.Int.claim_high_bands_deleted_D ct s k x M u t t' b := by
  unfold high_bands_deleted_lawK H4.Int.claim_high_bands_deleted_D
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  rw [if_pos (Nat.lt_succ_self _), if_neg (lt_irrefl _), if_pos ⟨ht, ht'⟩,
    Function.update_self, Function.update_self,
    H4.Int.claim_high_bands_deleted_cornerPos_update ct s k k
      (H4.Int.claim_high_bands_deleted_corner_ne ct s hOK hsort k k le_rfl) x M u t t' a b]
  have hrest : ∏ i ∈ Finset.univ.erase k, (if (i : ℕ) < (k : ℕ) + 1 then
        ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u (Function.update t k a)
          (Function.update t' k b) i) (Function.update t k a i) *
        ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u (Function.update t k a)
          (Function.update t' k b) i) (Function.update t' k b i)
      else if Function.update t k a i = 0 ∧ Function.update t' k b i = 0 then 1 else 0)
      = ∏ i ∈ Finset.univ.erase k, (if (i : ℕ) < (k : ℕ) then
        ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t i) *
        ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t' i)
      else if t i = 0 ∧ t' i = 0 then 1 else 0) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ k := Finset.ne_of_mem_erase hi
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
    by_cases hlt : (i : ℕ) < k
    · rw [if_pos (by omega), if_pos hlt,
        H4.Int.claim_high_bands_deleted_cornerPos_update ct s i k
          (H4.Int.claim_high_bands_deleted_corner_ne ct s hOK hsort i k (Fin.le_def.2 hlt.le)) x M u t t' a b]
    · have : ¬ ((i : ℕ) < (k : ℕ) + 1) := by
        have : (i : ℕ) ≠ k := fun h => hne (Fin.ext h)
        omega
      rw [if_neg this, if_neg hlt]
  rw [hrest]
  ring

theorem high_bands_deleted_reindex (ct : Ctx) (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ}
    (s : Sched ct.H N)
    (hOK : ct.SchedOK s) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (F : (Fin N → ℕ) → (Fin N → ℕ) → ℝ) :
    ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
        high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' * F t t' =
      ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, high_bands_deleted_lawK ct s k x M u t t' *
        ∑ a ∈ Finset.range (ct.G (s.band k)), ∑ b ∈ Finset.range (ct.G (s.band k)),
          H4.Int.claim_high_bands_deleted_D ct s k x M u t t' a * H4.Int.claim_high_bands_deleted_D ct s k x M u t t' b *
            F (Function.update t k a) (Function.update t' k b) := by
  set S : Fin N → Finset ℕ := fun i => Finset.range (ct.G (s.band i)) with hS
  have htb : ct.tbox s = Fintype.piFinset S := rfl
  set S0 := Function.update S k {0} with hS0
  have hmem0 : ∀ t ∈ Fintype.piFinset S0, t k = 0 := by
    intro t ht
    have := (Fintype.mem_piFinset.1 ht) k
    simpa [hS0] using this
  have h0S : (0 : ℕ) ∈ S k := by
    simp only [hS, Finset.mem_range]; exact hG _
  have hSk : S k = Finset.range (ct.G (s.band k)) := rfl
  rw [htb, ← hSk]
  have hLHS : ∑ t ∈ Fintype.piFinset S, ∑ t' ∈ Fintype.piFinset S,
        high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' * F t t'
      = ∑ t0 ∈ Fintype.piFinset S0, ∑ a ∈ S k, ∑ t0' ∈ Fintype.piFinset S0, ∑ b ∈ S k,
            high_bands_deleted_lawK ct s k x M u t0 t0' *
              H4.Int.claim_high_bands_deleted_D ct s k x M u t0 t0' a *
                H4.Int.claim_high_bands_deleted_D ct s k x M u t0 t0' b *
                  F (Function.update t0 k a) (Function.update t0' k b) := by
    rw [H4.Int.claim_high_bands_deleted_decomp S k]
    refine Finset.sum_congr rfl fun t0 ht0 => Finset.sum_congr rfl fun a _ => ?_
    rw [H4.Int.claim_high_bands_deleted_decomp S k]
    refine Finset.sum_congr rfl fun t0' ht0' => Finset.sum_congr rfl fun b _ => ?_
    rw [high_bands_deleted_lawK_succ ct s hOK hsort k x M u t0 t0' (hmem0 t0 ht0)
      (hmem0 t0' ht0') a b]
  have hRHS : ∑ t ∈ Fintype.piFinset S, ∑ t' ∈ Fintype.piFinset S,
        high_bands_deleted_lawK ct s k x M u t t' * ∑ a ∈ S k, ∑ b ∈ S k,
          H4.Int.claim_high_bands_deleted_D ct s k x M u t t' a * H4.Int.claim_high_bands_deleted_D ct s k x M u t t' b *
            F (Function.update t k a) (Function.update t' k b)
      = ∑ t0 ∈ Fintype.piFinset S0, ∑ t0' ∈ Fintype.piFinset S0,
          high_bands_deleted_lawK ct s k x M u t0 t0' * ∑ a ∈ S k, ∑ b ∈ S k,
            H4.Int.claim_high_bands_deleted_D ct s k x M u t0 t0' a *
              H4.Int.claim_high_bands_deleted_D ct s k x M u t0 t0' b *
                F (Function.update t0 k a) (Function.update t0' k b) := by
    rw [H4.Int.claim_high_bands_deleted_decomp S k]
    refine Finset.sum_congr rfl fun t0 ht0 => ?_
    have ht0k := hmem0 t0 ht0
    rw [Finset.sum_eq_single (0 : ℕ)]
    · rw [Function.update_eq_self_iff.2 ht0k.symm, H4.Int.claim_high_bands_deleted_decomp S k]
      refine Finset.sum_congr rfl fun t0' ht0' => ?_
      have ht0k' := hmem0 t0' ht0'
      rw [Finset.sum_eq_single (0 : ℕ)]
      · rw [Function.update_eq_self_iff.2 ht0k'.symm]
      · intro b' _ hb'
        rw [high_bands_deleted_lawK_zero ct s k x M u _ _ (by simp [Function.update_self, hb']),
          zero_mul]
      · intro h; exact absurd h0S h
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun t' _ => ?_
      rw [high_bands_deleted_lawK_zero ct s k x M u _ _ (by simp [Function.update_self, ha']),
        zero_mul]
    · intro h; exact absurd h0S h
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun t0 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t0' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-! ### The stage-law mass -/

theorem high_bands_deleted_lawK0 (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    high_bands_deleted_lawK ct s 0 x M u t t' =
      (C2.jw ct) x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * (if t = 0 ∧ t' = 0 then 1 else 0) := by
  unfold high_bands_deleted_lawK
  simp only [Nat.not_lt_zero, if_false]
  rw [Fintype.prod_boole]
  congr 2
  simp [funext_iff, forall_and]

theorem high_bands_deleted_mass0 (ct : Ctx) (hR : ∀ h, 1 ≤ ct.R h) (hG : ∀ h, 1 ≤ ct.G h)
    {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) :
    ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      high_bands_deleted_lawK ct s 0 x M u t t' = (C2.jw ct) x M := by
  have h0t : (0 : Fin N → ℕ) ∈ ct.tbox s := by
    unfold Ctx.tbox; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  have hRne : (∏ h : Fin ct.H, (ct.R h : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun h _ => by have := hR h; positivity
  simp only [high_bands_deleted_lawK0]
  have hts : ∀ c : ℝ, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      c * (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) = c := by
    intro c
    rw [Finset.sum_eq_single (0 : Fin N → ℕ)]
    · rw [Finset.sum_eq_single (0 : Fin N → ℕ)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd h0t h
    · intro b _ hb
      exact Finset.sum_eq_zero fun t' _ => by simp [hb]
    · intro h; exact absurd h0t h
  rw [Finset.sum_congr rfl fun u _ => hts _, Finset.sum_const, nsmul_eq_mul,
    H4.Int.claim_high_bands_deleted_card_ubox, Finset.prod_inv_distrib]
  field_simp

theorem high_bands_deleted_mass_stage (ct : Ctx) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (s : Sched ct.H N) (hOK : ct.SchedOK s)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (x : ℤ) (M : ℕ) :
    ∀ k ≤ N, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      high_bands_deleted_lawK ct s k x M u t t' = (C2.jw ct) x M := by
  intro k
  induction k with
  | zero => intro _; exact high_bands_deleted_mass0 ct hR hG s x M
  | succ k ih =>
    intro hk
    rw [← ih (by omega)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          high_bands_deleted_lawK ct s (k + 1) x M u t t' * 1 =
        ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, high_bands_deleted_lawK ct s k x M u t t' *
          ∑ a ∈ Finset.range (ct.G (s.band ⟨k, by omega⟩)),
            ∑ b ∈ Finset.range (ct.G (s.band ⟨k, by omega⟩)),
              H4.Int.claim_high_bands_deleted_D ct s ⟨k, by omega⟩ x M u t t' a *
                H4.Int.claim_high_bands_deleted_D ct s ⟨k, by omega⟩ x M u t t' b * 1 :=
      high_bands_deleted_reindex ct hG s hOK hsort ⟨k, by omega⟩ x M u (fun _ _ => 1)
    simp only [mul_one] at e
    rw [e]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    rw [← Finset.sum_mul_sum]
    unfold H4.Int.claim_high_bands_deleted_D
    rw [H4.Int.claim_high_bands_deleted_dlaw_sum ct hG, mul_one, mul_one]

/-! ### The Cauchy step -/

/-! ### Identification of the doubled product -/

/-- `G_h / R_h = O(X^{-η_h/2})` uniformly in the (boundedly many) bands (`χ < 1`, `H` bounded by
`BandsOK`). -/
theorem high_bands_deleted_ratio (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ h < (cts ν).H,
        ((cts ν).G h : ℝ) / (cts ν).R h ≤ C * ((b : ℝ) ^ ν) ^ (-c))) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ hχ _ => ?_⟩⟩⟩
  intro ν1 bands hbands
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hΔ : 0 < Dl P.natDegree pr := by
    unfold Dl lam; simp only [hpr]; positivity
  set Hmax : ℕ := ⌈4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr⌉₊ with hHmax
  have hHb : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax := by
    intro ν hν hCPν hν1
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν
    have tele : ∀ n, n < (bands ν).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν).top h : ℝ) - (bands ν).bot h) = (bands ν).top n - (bands ν).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν).H - 1) (by omega)
    rw [show (bands ν).H - 1 + 1 = (bands ν).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν).H,
        Dl P.natDegree pr * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
    have hCPr : (CP : ℝ) ≤ ν := by exact_mod_cast hCPν
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    push_cast at hcn hA
    have key : ((bands ν).H : ℝ) * (Dl P.natDegree pr * ν) ≤ 4 * (((P.natDegree : ℝ) + 1) * ν) := by
      nlinarith
    have hle : ((bands ν).H : ℝ) ≤ 4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  set χm : ℝ := min 1 χ with hχm
  have hχm0 : 0 < χm := lt_min one_pos hχ
  have hχm1 : χm ≤ 1 := min_le_left _ _
  set ηs : ℝ := χm ^ (2 * Hmax) * η1 with hηs
  have hηs : 0 < ηs := by positivity
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ ηs) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hηs).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨νa, hνa⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop 2)
  refine ⟨2, by norm_num, ηs / 2, by positivity, max (max ν1 (max CP 1)) νa, fun ν hν h hh => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνa' : νa ≤ ν := le_trans (le_max_right _ _) hν
  have hH := hHb ν hν1 hνCP hνone
  have hhH : h < (bands ν).H := hh
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set ηh : ℝ := χ ^ (2 * h) * η1 with hηh
  have hηle : ηs ≤ ηh := by
    apply mul_le_mul_of_nonneg_right _ hη1.le
    calc χm ^ (2 * Hmax) ≤ χm ^ (2 * h) := pow_le_of_le_one' hχm0.le hχm1 (by omega)
      _ ≤ χ ^ (2 * h) := pow_le_pow_left₀ hχm0.le (min_le_right _ _) _
  have hηh0 : 0 < ηh := lt_of_lt_of_le hηs hηle
  have h2 : 2 ≤ X ^ ηh := (hνa ν hνa').trans (Real.rpow_le_rpow_of_exponent_le hX1 hηle)
  have eG : ((⟨b, P, pr, ν, bands ν⟩ : Ctx).G h : ℝ) = (⌊X ^ (ηh / 2)⌋₊ : ℝ) := rfl
  have eR : ((⟨b, P, pr, ν, bands ν⟩ : Ctx).R h : ℝ) = (⌊X ^ ηh⌋₊ : ℝ) := rfl
  show ((⟨b, P, pr, ν, bands ν⟩ : Ctx).G h : ℝ) / (⟨b, P, pr, ν, bands ν⟩ : Ctx).R h ≤ 2 * X ^ (-(ηs / 2))
  rw [eG, eR]
  have hGle : (⌊X ^ (ηh / 2)⌋₊ : ℝ) ≤ X ^ (ηh / 2) := Nat.floor_le (by positivity)
  have hRge : X ^ ηh / 2 ≤ (⌊X ^ ηh⌋₊ : ℝ) := by
    have := Nat.sub_one_lt_floor (X ^ ηh); linarith
  have hsq : X ^ ηh = X ^ (ηh / 2) * X ^ (ηh / 2) := by
    rw [← Real.rpow_add hX0]; congr 1; ring
  have hh0 : 0 < X ^ (ηh / 2) := Real.rpow_pos_of_pos hX0 _
  have hRpos : 0 < (⌊X ^ ηh⌋₊ : ℝ) := by linarith
  have hneg : X ^ (-(ηh / 2)) = (X ^ (ηh / 2))⁻¹ := Real.rpow_neg hX0.le _
  have hmono : X ^ (-(ηh / 2)) ≤ X ^ (-(ηs / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  rw [div_le_iff₀ hRpos]
  have h1 : X ^ (ηh / 2) ≤ 2 * X ^ (-(ηh / 2)) * (X ^ ηh / 2) := by
    rw [hneg, hsq]; field_simp; rfl
  calc (⌊X ^ (ηh / 2)⌋₊ : ℝ) ≤ X ^ (ηh / 2) := hGle
    _ ≤ 2 * X ^ (-(ηh / 2)) * (X ^ ηh / 2) := h1
    _ ≤ 2 * X ^ (-(ηs / 2)) * (⌊X ^ ηh⌋₊ : ℝ) := by
        apply mul_le_mul (by linarith) hRge (by positivity) (by positivity)

/-- the Cauchy step summed over the draws at fixed `x, M, u`. -/
theorem high_bands_deleted_cauchy_sum (ct : Ctx) (hZ : 0 ≤ (C2.Z ct) 1) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y) {N : ℕ} (s : Sched ct.H N) (hOK : ct.SchedOK s)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N) (γ : ℝ) (Rp : ℝ[X])
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (hu : u ∈ ct.ubox) :
    ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, high_bands_deleted_lawK ct s k x M u t t' *
        ‖H4.Int.claim_high_bands_deleted_inner ct s k k (s.band k) γ Rp x M u t t'‖ ^ 2
      ≤ ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
          ‖H4.Int.claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t'‖
        + (∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, high_bands_deleted_lawK ct s k x M u t t') *
          (16 * (ct.G (s.band k) : ℝ) / ct.R (s.band k)) := by
  rw [high_bands_deleted_reindex ct hG s hOK hsort k x M u
    (fun t t' => ‖H4.Int.claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t'‖),
    Finset.sum_mul]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (H4.Int.claim_high_bands_deleted_cauchy_point ct hR hG hY s hOK hsort k γ Rp x M u hu t t')
    (high_bands_deleted_lawK_nonneg ct hZ s k x M u t t')

/-- the stage-law mass is at most two. -/
theorem high_bands_deleted_mass_le (ct : Ctx) (hZ : 0 ≤ (C2.Z ct) 1) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h)
    (hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), (C2.jw ct) x M ≤ 2) {N : ℕ}
    (s : Sched ct.H N) (hOK : ct.SchedOK s) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j)
    (k : ℕ) (hk : k ≤ N) :
    ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, high_bands_deleted_lawK ct s k x M u t t' ≤ 2 := by
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ =>
    high_bands_deleted_mass_stage ct hR hG s hOK hsort x M k hk]
  rw [show (2 * (ct.Xn : ℤ)) = ((2 * ct.Xn : ℕ) : ℤ) by push_cast; ring,
    H4.Int.claim_high_bands_deleted_Ico_cast]
  refine le_trans ?_ hjw
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
    Finset.sum_nonneg fun M _ => high_bands_deleted_jw_nonneg ct hZ _ M
  intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega

/-- the Cauchy step for the whole stage quantity at one scale. -/
theorem high_bands_deleted_cauchy_ct (ct : Ctx) (hZ : 0 ≤ (C2.Z ct) 1) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y)
    (hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), (C2.jw ct) x M ≤ 2) {N : ℕ}
    (s : Sched ct.H N) (hOK : ct.SchedOK s) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j)
    (k : Fin N) (γ : ℝ) (Rp : ℝ[X]) :
    high_bands_deleted_Phi ct s k k (s.band k) γ Rp ^ 2 ≤
      2 * (high_bands_deleted_Phi ct s ((k : ℕ) + 1) k (s.band k) γ Rp +
        2 * (16 * (ct.G (s.band k) : ℝ) / ct.R (s.band k))) := by
  set E : ℝ := 16 * (ct.G (s.band k) : ℝ) / ct.R (s.band k) with hE
  have hE0 : 0 ≤ E := by positivity
  set W := ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, high_bands_deleted_lawK ct s k x M u t t' with hW
  have hW2 : W ≤ 2 := high_bands_deleted_mass_le ct hZ hR hG hjw s hOK hsort k k.2.le
  set Q := ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, high_bands_deleted_lawK ct s k x M u t t' *
        ‖H4.Int.claim_high_bands_deleted_inner ct s k k (s.band k) γ Rp x M u t t'‖ ^ 2 with hQdef
  have hQ0 : 0 ≤ Q :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
        mul_nonneg (high_bands_deleted_lawK_nonneg ct hZ s k x M u t t') (sq_nonneg _)
  have hQ : Q ≤ high_bands_deleted_Phi ct s ((k : ℕ) + 1) k (s.band k) γ Rp + W * E := by
    have h1 : Q ≤ ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox,
        (∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
            ‖H4.Int.claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t'‖
        + (∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, high_bands_deleted_lawK ct s k x M u t t') * E) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u hu =>
        high_bands_deleted_cauchy_sum ct hZ hR hG hY s hOK hsort k γ Rp x M u hu
    refine h1.trans (le_of_eq ?_)
    rw [hW]
    unfold high_bands_deleted_Phi
    simp only [Finset.sum_add_distrib, Finset.sum_mul]
  have hCS : high_bands_deleted_Phi ct s k k (s.band k) γ Rp ^ 2 ≤ W * Q := by
    unfold high_bands_deleted_Phi
    rw [hW, hQdef, H4.Int.claim_high_bands_deleted_flat, H4.Int.claim_high_bands_deleted_flat,
      H4.Int.claim_high_bands_deleted_flat]
    exact H4.Int.claim_high_bands_deleted_wcs _ _ _ fun p _ =>
      high_bands_deleted_lawK_nonneg ct hZ s k _ _ _ _ _
  have hW0 : 0 ≤ W :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
        high_bands_deleted_lawK_nonneg ct hZ s k x M u t t'
  have hP1 := high_bands_deleted_Phi_nonneg ct hZ s ((k : ℕ) + 1) k (s.band k) γ Rp
  calc _ ≤ W * Q := hCS
    _ ≤ 2 * (high_bands_deleted_Phi ct s ((k : ℕ) + 1) k (s.band k) γ Rp + W * E) :=
        mul_le_mul hW2 hQ hQ0 (by norm_num)
    _ ≤ 2 * (high_bands_deleted_Phi ct s ((k : ℕ) + 1) k (s.band k) γ Rp + 2 * E) := by
        nlinarith [mul_le_mul_of_nonneg_right hW2 hE0]

/-- §6 ¶5, first half, summed: `Φ_k² ≤ C·Phi s (k+1) k (hc s k) + C X^{-c}` (weighted
Cauchy–Schwarz against the stage law of mass `≤ 2`, `cauchy_point`, draw reindexing). -/
theorem high_bands_deleted_cauchy (hQ : high_bands_deleted_Hyps) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∀ Nmax : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s → H4.Int.claim_high_bands_deleted_INT (cts ν) s → ∀ k < N,
          high_bands_deleted_Phi (cts ν) s k k (H4.Int.claim_high_bands_deleted_hc (cts ν) s k) γ Rp ^ 2
            ≤ C * high_bands_deleted_Phi (cts ν) s (k + 1) k
                (H4.Int.claim_high_bands_deleted_hc (cts ν) s k) γ Rp + C * ((b : ℝ) ^ ν) ^ (-c))) := by
  have H := regimeQ_and (high_bands_deleted_basics hQ b hb P hd hlead γ)
    (high_bands_deleted_ratio b hb P hd hlead)
  refine regimeQ_mono H ?_
  intro pr ⟨hBa, hRa⟩ ν1 bands hbands Nmax
  obtain ⟨νB, hBν⟩ := hBa ν1 bands hbands
  obtain ⟨Cr, hCr, cr, hcr, νR, hRν⟩ := hRa ν1 bands hbands
  refine ⟨2 + 64 * Cr, by linarith, cr, hcr, max νB νR, fun ν hν Rp N hN s hsOK hsINT k hk => ?_⟩
  obtain ⟨hZ, hR, hG, hY, hjw, _⟩ := hBν ν (le_trans (le_max_left _ _) hν)
  have hrat := hRν ν (le_trans (le_max_right _ _) hν) (s.band ⟨k, hk⟩) (s.band ⟨k, hk⟩).2
  have hstep := high_bands_deleted_cauchy_ct _ hZ hR hG hY hjw s hsOK hsINT.1 ⟨k, hk⟩ γ Rp
  have hhc : H4.Int.claim_high_bands_deleted_hc (⟨b, P, pr, ν, bands ν⟩ : Ctx) s k
      = (s.band ⟨k, hk⟩ : ℕ) := by
    unfold H4.Int.claim_high_bands_deleted_hc; rw [dif_pos hk]
  simp only [] at hstep hrat ⊢
  rw [hhc]
  have hXc : 0 ≤ ((b : ℝ) ^ ν) ^ (-cr) := Real.rpow_nonneg (by positivity) _
  have hP1 := high_bands_deleted_Phi_nonneg (⟨b, P, pr, ν, bands ν⟩ : Ctx) hZ s (k + 1) k
    (s.band ⟨k, hk⟩) γ Rp
  have hE : 16 * ((⟨b, P, pr, ν, bands ν⟩ : Ctx).G (s.band ⟨k, hk⟩) : ℝ) /
      (⟨b, P, pr, ν, bands ν⟩ : Ctx).R (s.band ⟨k, hk⟩) ≤ 16 * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrat (by norm_num)
  refine hstep.trans ?_
  nlinarith [mul_nonneg hCr hP1, mul_nonneg hCr hXc]

/-! ### Cancellation of the word of step `k` between paired copies -/

/-! ### The word of step `k` agrees at unmarked acting pairs (`claim_cauchy_step`) -/

/-- `claim_cauchy_step` applied to an acting unmarked pair of a stage-`(k+1)` sample. -/
theorem high_bands_deleted_word_agree (ct : Ctx) (hb2 : 2 ≤ ct.b) (hR : ∀ h, 1 ≤ ct.R h)
    (hY : 1 ≤ ct.Y) {N : ℕ} (s : Sched ct.H N) (hOK : ct.SchedOK s)
    (hINT : H4.Int.claim_high_bands_deleted_INT ct s) (k : Fin N) (c4 : ℝ) (x : ℤ) (M : ℕ)
    (hM : M ∈ (C2.Mset ct)) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ht : t ∈ ct.tbox s)
    (ht' : t' ∈ ct.tbox s)
    (hL : high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' ≠ 0)
    (hsmall : ∀ i : Fin ct.H, (ct.R i : ℝ) + N * ct.G i ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20))
    (hCS : ∀ x : ℤ, 0 ≤ x → x < 4 * (ct.Xn : ℤ) → ∀ M ∈ (C2.Mset ct), (C2.W ct) 1 x M ≠ 0 →
      ∀ (hh : Fin ct.H) (lo hi : ℕ), ct.bd.bot hh ≤ lo → hi ≤ ct.bd.top hh →
        ct.wd hh ≤ (hi : ℝ) - lo → (hi : ℝ) - lo ≤ 3 * ct.wd hh →
      ∀ (v : Fin ct.H → ℤ), (∀ i, (|v i| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20)) →
      ∀ (uh : ℤ), (|uh| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20) →
      ∀ (ul : Fin ct.H → ℕ), (∀ i, ul i < ct.R i) → ∀ y < ct.Y,
      ∀ Δt : ℤ, |Δt| < ct.G hh →
        (∀ α ∈ ct.monos hh, dist1 (ct.fco hh M hi
          (x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0)) α * Δt) ≤ 2 * ct.dco hh α) →
        ((ct.b : ℝ) ^ ct.ν) ^ (-c4) < dist1 (((ct.P.eval
          (x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0) + ct.q hh M * uh
            + ∑ i : Fin ct.H, (if hh < i then ct.q i M * (ul i : ℤ) else 0) + (ct.Q : ℤ) * y) : ℤ) : ℝ)
            / (ct.b : ℝ) ^ lo) →
        H4.word ct.b lo hi (ct.P.eval ((x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0)
            + ct.q hh M * uh + ∑ i : Fin ct.H, (if hh < i then ct.q i M * (ul i : ℤ) else 0)
            + (ct.Q : ℤ) * y) + ct.q hh M * Δt)) =
          H4.word ct.b lo hi (ct.P.eval (x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0)
            + ct.q hh M * uh + ∑ i : Fin ct.H, (if hh < i then ct.q i M * (ul i : ℤ) else 0)
            + (ct.Q : ℤ) * y))) :
    ∀ u' ∈ H4.Int.claim_high_bands_deleted_T ct (s.band k) u, ∀ y < ct.Y,
      ∀ ω ∈ H4.Int.claim_high_bands_deleted_Om (N := N) (k : ℕ), H4.Int.claim_high_bands_deleted_acts ct s k ω →
        ct.Xr ^ (-c4) < dist1 (((ct.P.eval (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y) : ℤ) : ℝ) /
          (ct.b : ℝ) ^ (s.lo k)) →
        H4.word ct.b (s.lo k) (s.hi k)
            (ct.P.eval (ct.zc s x M u' t t' (Function.update ω k true) + (ct.Q : ℤ) * y)) =
          H4.word ct.b (s.lo k) (s.hi k) (ct.P.eval (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y)) := by
  intro u' hu' y hy ω hω hact hunm
  have hωk : ω k = false := by
    simp only [H4.Int.claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    exact hω k le_rfl
  have hωb : ∀ j, ω j = true → s.band j ≤ s.band k := by
    intro j hj
    have hjk : (j : ℕ) < k := by
      by_contra hc
      simp only [H4.Int.claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rw [hω j (not_lt.1 hc)] at hj; exact Bool.false_ne_true hj
    exact hINT.1 j k (Fin.le_def.2 hjk.le)
  obtain ⟨hu'b, hu'u⟩ := (H4.Int.claim_high_bands_deleted_T_mem ct _ u u').1 hu'
  -- facts from the sample weight
  unfold high_bands_deleted_lawK at hL
  have hjw : (C2.jw ct) x M ≠ 0 := fun h => hL (by rw [h]; simp)
  have hprod := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hL) k (Finset.mem_univ k)
  rw [if_pos (Nat.lt_succ_self _)] at hprod
  have hd1 := left_ne_zero_of_mul hprod
  have hd2 := right_ne_zero_of_mul hprod
  have hWx : (0 ≤ x ∧ x < 4 * (ct.Xn : ℤ)) ∧ (C2.W ct) 1 x M ≠ 0 := by
    unfold C2.jw C2.Wext at hjw
    by_cases hc : 0 ≤ x ∧ x < 4 * (ct.Xn : ℤ)
    · rw [if_pos hc] at hjw
      exact ⟨hc, fun h => hjw (by rw [h]; simp)⟩
    · rw [if_neg hc] at hjw; simp at hjw
  have tk := H4.Int.claim_high_bands_deleted_tent_of_dlaw ct hb2 hR hY _ _ _ _ _ hd1
  have tk' := H4.Int.claim_high_bands_deleted_tent_of_dlaw ct hb2 hR hY _ _ _ _ _ hd2
  -- the data of `claim_cauchy_step`
  set hh : Fin ct.H := s.band k with hhh
  set v : Fin ct.H → ℤ := fun i => (u' i : ℤ) + H4.Int.claim_high_bands_deleted_Dsh ct s ω t t' i with hv
  set Δt : ℤ := (t k : ℤ) - t' k with hΔt
  have htk : t k < ct.G hh := Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht) k)
  have htk' : t' k < ct.G hh := Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht') k)
  have hD : ∀ i, (|H4.Int.claim_high_bands_deleted_Dsh ct s ω t t' i| : ℝ) ≤ N * ct.G i := by
    intro i
    unfold H4.Int.claim_high_bands_deleted_Dsh
    push_cast
    calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j => s.band j = i),
          |(if ω j then ((t j : ℝ) - t' j) else 0)| := by
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j => s.band j = i), (ct.G i : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hbj : s.band j = i := (Finset.mem_filter.1 hj).2
          have h1 := Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht) j)
          have h2 := Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht') j)
          rw [hbj] at h1 h2
          split_ifs
          · rw [abs_le]; constructor
            · have : (t' j : ℝ) < ct.G i := by exact_mod_cast h2
              linarith [Nat.cast_nonneg (α := ℝ) (t j)]
            · have : (t j : ℝ) < ct.G i := by exact_mod_cast h1
              linarith [Nat.cast_nonneg (α := ℝ) (t' j)]
          · simp
      _ ≤ N * ct.G i := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          have := Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun j => s.band j = i)
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
  have hvb : ∀ i, (|v i| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20) := by
    intro i
    have hui : (u' i : ℝ) < ct.R i := by
      exact_mod_cast Finset.mem_range.1 ((Fintype.mem_piFinset.1 hu'b) i)
    calc (|v i| : ℝ) = |(u' i : ℝ) + H4.Int.claim_high_bands_deleted_Dsh ct s ω t t' i| := by
          simp only [hv]; push_cast; rfl
      _ ≤ |(u' i : ℝ)| + |(H4.Int.claim_high_bands_deleted_Dsh ct s ω t t' i : ℝ)| := abs_add_le _ _
      _ ≤ ct.R i + N * ct.G i := by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith [hD i]
      _ ≤ _ := hsmall i
  have hΔ : |Δt| < (ct.G hh : ℤ) := by rw [hΔt, abs_lt]; constructor <;> omega
  have htent : ∀ α ∈ ct.monos hh, dist1 (ct.fco hh M (s.hi k)
      (x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0)) α * Δt) ≤ 2 * ct.dco hh α := by
    intro α hα
    rw [H4.Int.claim_high_bands_deleted_corner_eq ct s hOK k x M u u' (fun i hi => hu'u i hi) t t' ω hact]
    have e : ct.fco hh M (s.hi k) (ct.cornerPos s x M u t t' k) α * (Δt : ℝ) =
        ct.fco hh M (s.hi k) (ct.cornerPos s x M u t t' k) α * (t k : ℝ) -
          ct.fco hh M (s.hi k) (ct.cornerPos s x M u t t' k) α * (t' k : ℝ) := by
      rw [hΔt]; push_cast; ring
    rw [e]
    have := H4.Int.claim_high_bands_deleted_dist1_sub
      (ct.fco hh M (s.hi k) (ct.cornerPos s x M u t t' k) α * (t k : ℝ))
      (ct.fco hh M (s.hi k) (ct.cornerPos s x M u t t' k) α * (t' k : ℝ))
    linarith [tk α hα, tk' α hα]
  have hreg := H4.Int.claim_high_bands_deleted_regroup ct s x M u' t t' ω hh hωb
  have hn : ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y =
      x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0) + ct.q hh M * v hh
        + ∑ i : Fin ct.H, (if hh < i then ct.q i M * (u' i : ℤ) else 0) + (ct.Q : ℤ) * y := by
    rw [hreg]
  have hn' : ct.zc s x M u' t t' (Function.update ω k true) + (ct.Q : ℤ) * y =
      (x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0) + ct.q hh M * v hh
        + ∑ i : Fin ct.H, (if hh < i then ct.q i M * (u' i : ℤ) else 0) + (ct.Q : ℤ) * y)
        + ct.q hh M * Δt := by
    rw [H4.Int.claim_high_bands_deleted_zc_flip ct s x M u' k t t' ω hωk, ← hn]; ring
  have hunm' := hunm
  rw [hn] at hunm'
  rw [hn', hn]
  exact hCS x hWx.1.1 hWx.1.2 M hM hWx.2 hh (s.lo k) (s.hi k) (hOK k).1 (hOK k).2.2.1
    (hOK k).2.2.2.1 (hINT.2.1 k) v hvb (v hh) (hvb hh) u'
    (fun i => Finset.mem_range.1 ((Fintype.mem_piFinset.1 hu'b) i)) y hy Δt hΔ htent hunm'

/-- the small-parameter facts used below: `0 < η₁ ≤ Δ/80`, `0 < χ ≤ 1` (INT §6 ¶1: `η₁ ≪ Δ`,
`χ` small). -/
theorem high_bands_deleted_params (b : ℕ) (P : ℤ[X]) (hd : P.natDegree = 2) :
    RegimeQ b P (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ Dl P.natDegree pr / 80 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  have hm : (0 : ℝ) < m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  refine ⟨0, fun k _ _ => ⟨2 * lam P.natDegree / (m : ℝ) ^ k / 80, by unfold lam; positivity,
    fun η1 h1 h2 => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, ?_, h3, h4.le⟩⟩⟩⟩
  show η1 ≤ 2 * lam P.natDegree / (m : ℝ) ^ k / 80
  exact h2.le

/-- §6 ¶5, second half, at a fixed sample of the stage-`(k+1)` law: for a pair of copies
`(ω, ω + e_k)` acted on by step `k` whose base copy is unmarked at `lo_k`, the word `[lo_k, hi_k)`
of `P` is the same at both copies (`claim_cauchy_step`: the draw difference meets the doubled tent
conditions (8) at the corner of step `k`, the current coordinate and the corner coordinates are
`O(X^{Δ/20})`, later coordinates are unshifted), so deleting it from both does not change the
product (opposite conjugations); every other point costs at most `2`. -/
theorem high_bands_deleted_cancel_point (hQ : high_bands_deleted_Hyps) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X])
    (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff) (γ : ℝ) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 →
      c4 < c40 → ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ N ≤ Nmax,
        ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s → H4.Int.claim_high_bands_deleted_INT (cts ν) s →
        ∀ k : Fin N, ∀ (x : ℤ) (M : ℕ), M ∈ (C2.Mset (cts ν)) → ∀ (u : Fin (cts ν).H → ℕ),
        u ∈ (cts ν).ubox → ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s,
        high_bands_deleted_lawK (cts ν) s ((k : ℕ) + 1) x M u t t' ≠ 0 →
          ‖H4.Int.claim_high_bands_deleted_inner (cts ν) s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t'‖ ≤
            ‖H4.Int.claim_high_bands_deleted_inner (cts ν) s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ Rp
                x M u t t'‖ + 2 * H4.Int.claim_high_bands_deleted_mfrac (cts ν) s k c4 x M u t t')) := by
  have H := regimeQ_and (hQ.2.2.1 b hb P hd hlead)
    (regimeQ_and (high_bands_deleted_params b P hd)
      (high_bands_deleted_basics hQ b hb P hd hlead γ))
  refine regimeQ_mono H ?_
  intro pr ⟨hCSr, ⟨hη0, hηΔ, hχ0, hχ1⟩, hBa⟩ ν1 bands hbands
  obtain ⟨c40, hc40, hcs⟩ := hCSr ν1 bands hbands
  refine ⟨c40, hc40, fun c4 hc4 hc4' Nmax => ?_⟩
  obtain ⟨ν2, hcsν⟩ := hcs c4 hc4 hc4'
  obtain ⟨νB, hBν⟩ := hBa ν1 bands hbands
  set Δ : ℝ := Dl P.natDegree pr with hΔdef
  have hΔ : 0 < Δ := by linarith
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht1 : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ (3 * Δ / 80)) Filter.atTop
      Filter.atTop := (tendsto_rpow_atTop (by positivity)).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨νa, hνa⟩ := Filter.eventually_atTop.1 (ht1.eventually_ge_atTop (1 + (Nmax : ℝ)))
  refine ⟨max ν2 (max νB νa), fun ν hν Rp N hN s hsOK hsINT k x M hM u hu t ht t' ht' hL => ?_⟩
  have hν2 : ν2 ≤ ν := le_trans (le_max_left _ _) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  obtain ⟨hZ, hR, hG, hY, _, _⟩ := hBν ν hνB
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXrn : 0 ≤ ct.Xr := hX0.le
  have hηh : ∀ h : ℕ, ct.η h ≤ pr.η1 := by
    intro h
    show pr.χ ^ (2 * h) * pr.η1 ≤ pr.η1
    have : pr.χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ0.le hχ1
    nlinarith
  have hηh0 : ∀ h : ℕ, 0 ≤ ct.η h := fun h => by
    show 0 ≤ pr.χ ^ (2 * h) * pr.η1
    positivity
  have hRle : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ (Δ / 80) := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 ((hηh h).trans hηΔ)
  have hGle : ∀ h : ℕ, (ct.G h : ℝ) ≤ X ^ (Δ / 80) := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hηh h, hηh0 h])
  have hsmall : ∀ i : Fin ct.H, (ct.R i : ℝ) + N * ct.G i ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20) := by
    intro i
    have hNr : (N : ℝ) ≤ Nmax := by exact_mod_cast hN
    have h1 := hνa ν hνa'
    have hsplit : X ^ (Δ / 20) = X ^ (Δ / 80) * X ^ (3 * Δ / 80) := by
      rw [← Real.rpow_add hX0]; congr 1; ring
    have h80 : 0 ≤ X ^ (Δ / 80) := by positivity
    show (ct.R i : ℝ) + N * ct.G i ≤ X ^ (Δ / 20)
    rw [hsplit]
    calc (ct.R i : ℝ) + N * ct.G i ≤ X ^ (Δ / 80) + Nmax * X ^ (Δ / 80) := by
          have := hGle i
          have := hRle i
          nlinarith [Nat.cast_nonneg (α := ℝ) (ct.G i), Nat.cast_nonneg (α := ℝ) N]
      _ = X ^ (Δ / 80) * (1 + Nmax) := by ring
      _ ≤ X ^ (Δ / 80) * X ^ (3 * Δ / 80) := mul_le_mul_of_nonneg_left h1 h80
  have hb2 : 2 ≤ ct.b := hb
  have hW := high_bands_deleted_word_agree ct hb2 hR hY s hsOK hsINT k c4 x M hM u t t' ht ht'
    hL hsmall (hcsν ν hν2)
  exact H4.Int.claim_high_bands_deleted_inner_diff ct hR hY s hsINT.1 k γ Rp c4 x M u t t' hW


/-- the band count is bounded (bands have length `≥ Δν/4` and tile `[2A, dν + C_P)`). -/
theorem high_bands_deleted_Hbound (P : ℤ[X]) (hd : P.natDegree = 2) (pr : Prm)
    (hm : 1 ≤ pr.m) (ν1 : ℕ) (bands : ℕ → Bands)
    (hbands : ∀ ν, ν1 ≤ ν → BandsOK P pr ν (bands ν)) :
    ∃ Hmax : ℕ, ∀ ν, ν1 ≤ ν → pr.CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax := by
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  have hm1 : (1 : ℝ) ≤ pr.m := by exact_mod_cast hm
  have hΔ : 0 < Dl P.natDegree pr := by unfold Dl lam; positivity
  refine ⟨⌈4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr⌉₊, fun ν hν hCPν hν1 => ?_⟩
  obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν
  have tele : ∀ n, n < (bands ν).H → ∑ h ∈ Finset.range (n + 1),
      (((bands ν).top h : ℝ) - (bands ν).bot h) = (bands ν).top n - (bands ν).bot 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
      ring
  have hsum := tele ((bands ν).H - 1) (by omega)
  rw [show (bands ν).H - 1 + 1 = (bands ν).H by omega, htop, hbot] at hsum
  have hlow : ∀ h ∈ Finset.range (bands ν).H,
      Dl P.natDegree pr * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
    fun h hh => (hlen h (Finset.mem_range.1 hh)).1
  have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
  rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  have hCPr : (pr.CP : ℝ) ≤ ν := by exact_mod_cast hCPν
  have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
  push_cast at hcn hA
  have key : ((bands ν).H : ℝ) * (Dl P.natDegree pr * ν) ≤
      4 * (((P.natDegree : ℝ) + 1) * ν) := by nlinarith
  have hle : ((bands ν).H : ℝ) ≤ 4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr := by
    rw [le_div_iff₀ hΔ]
    have hν0 : (0 : ℝ) < ν := by linarith
    nlinarith
  exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))

/-- the stage-`j` marked mass of copy `ω`. -/
def high_bands_deleted_Qw (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (ω : Fin N → Bool)
    (j l : ℕ) (c4 : ℝ) : ℝ :=
  ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
    ∑ t' ∈ ct.tbox s, high_bands_deleted_lawK ct s j x M u t t' *
      H4.Int.claim_high_bands_deleted_Aw ct s ω j l c4 x M u t t'

theorem high_bands_deleted_gb_union (ct : Ctx) (hZ : 0 ≤ (C2.Z ct) 1) (hR : ∀ h, 1 ≤ ct.R h)
    (hY : 1 ≤ ct.Y) {N : ℕ} (s : Sched ct.H N) (hINT : H4.Int.claim_high_bands_deleted_INT ct s)
    (k : Fin N) (c4 : ℝ) :
    ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
      ∑ t' ∈ ct.tbox s, high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        H4.Int.claim_high_bands_deleted_mfrac ct s k c4 x M u t t'
    ≤ ∑ ω ∈ H4.Int.claim_high_bands_deleted_Om (N := N) (k : ℕ),
        high_bands_deleted_Qw ct s ω ((k : ℕ) + 1) (s.lo k) c4 := by
  have hsort := hINT.1
  have hwc : ∀ ω ∈ H4.Int.claim_high_bands_deleted_Om (N := N) (k : ℕ),
      H4.Int.claim_high_bands_deleted_wcut ω ((k : ℕ) + 1) = ω := by
    intro ω hω
    simp only [H4.Int.claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    funext i
    unfold H4.Int.claim_high_bands_deleted_wcut
    by_cases hi : (i : ℕ) < (k : ℕ) + 1
    · simp [hi]
    · simp [hi, hω i (by omega)]
  set g : (Fin N → Bool) → ℤ → ℕ → (Fin N → ℕ) → (Fin N → ℕ) → (Fin ct.H → ℕ) → ℝ :=
    fun ω x M t t' u' => ∑ y ∈ Finset.range ct.Y,
      H4.Int.claim_high_bands_deleted_mk ct (s.lo k) c4 (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y) with hg
  have hP := H4.Int.claim_high_bands_deleted_Pc_pos ct hR (s.band k)
  have hYr : (0 : ℝ) < ct.Y := by exact_mod_cast hY
  -- pointwise union bound
  have hpt : ∀ x M u t t', H4.Int.claim_high_bands_deleted_mfrac ct s k c4 x M u t t' ≤
      ∑ ω ∈ H4.Int.claim_high_bands_deleted_Om (N := N) (k : ℕ),
        (H4.Int.claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          ∑ u' ∈ H4.Int.claim_high_bands_deleted_T ct (s.band k) u, g ω x M t t' u' := by
    intro x M u t t'
    unfold H4.Int.claim_high_bands_deleted_mfrac
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (mul_pos hP hYr).le)
    set S := H4.Int.claim_high_bands_deleted_T ct (s.band k) u ×ˢ Finset.range ct.Y with hS
    have hsub : S.filter (fun p => ∃ ω ∈ H4.Int.claim_high_bands_deleted_Om (N := N) (k : ℕ),
        H4.Int.claim_high_bands_deleted_acts ct s k ω ∧
          dist1 (((ct.P.eval (ct.zc s x M p.1 t t' ω + (ct.Q : ℤ) * p.2) : ℤ) : ℝ) /
            (ct.b : ℝ) ^ (s.lo k)) ≤ ct.Xr ^ (-c4)) ⊆
        (H4.Int.claim_high_bands_deleted_Om (N := N) (k : ℕ)).biUnion (fun ω => S.filter (fun p =>
          dist1 (((ct.P.eval (ct.zc s x M p.1 t t' ω + (ct.Q : ℤ) * p.2) : ℤ) : ℝ) /
            (ct.b : ℝ) ^ (s.lo k)) ≤ ct.Xr ^ (-c4))) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_biUnion] at hp ⊢
      obtain ⟨hpS, ω, hω, _, hm⟩ := hp
      exact ⟨ω, hω, hpS, hm⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
    have h2 : ∀ ω, ((S.filter (fun p =>
          dist1 (((ct.P.eval (ct.zc s x M p.1 t t' ω + (ct.Q : ℤ) * p.2) : ℤ) : ℝ) /
            (ct.b : ℝ) ^ (s.lo k)) ≤ ct.Xr ^ (-c4))).card : ℝ) =
        ∑ u' ∈ H4.Int.claim_high_bands_deleted_T ct (s.band k) u, g ω x M t t' u' := by
      intro ω
      rw [hg, hS]
      simp only []
      rw [← Finset.sum_product' (f := fun (u' : Fin ct.H → ℕ) (y : ℕ) =>
        H4.Int.claim_high_bands_deleted_mk ct (s.lo k) c4 (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y))]
      unfold H4.Int.claim_high_bands_deleted_mk
      rw [Finset.sum_boole]
      rfl
    calc _ ≤ ((∑ ω ∈ H4.Int.claim_high_bands_deleted_Om (N := N) (k : ℕ), (S.filter (fun p =>
          dist1 (((ct.P.eval (ct.zc s x M p.1 t t' ω + (ct.Q : ℤ) * p.2) : ℤ) : ℝ) /
            (ct.b : ℝ) ^ (s.lo k)) ≤ ct.Xr ^ (-c4))).card : ℕ) : ℝ) := by exact_mod_cast h1
      _ = _ := by push_cast; exact Finset.sum_congr rfl fun ω _ => h2 ω
  -- multiply by the law and sum
  have hL0 : ∀ x M u t t', 0 ≤ high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' :=
    fun x M u t t' => high_bands_deleted_lawK_nonneg ct hZ s _ x M u t t'
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
    Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ =>
      mul_le_mul_of_nonneg_left (hpt x M u t t') (hL0 x M u t t')).trans (le_of_eq ?_)
  have hdist : ∀ x M u t t', high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
      ∑ ω ∈ H4.Int.claim_high_bands_deleted_Om (N := N) (k : ℕ),
        (H4.Int.claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          ∑ u' ∈ H4.Int.claim_high_bands_deleted_T ct (s.band k) u, g ω x M t t' u' =
      ∑ ω ∈ H4.Int.claim_high_bands_deleted_Om (N := N) (k : ℕ),
        high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        ((H4.Int.claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          ∑ u' ∈ H4.Int.claim_high_bands_deleted_T ct (s.band k) u, g ω x M t t' u') :=
    fun x M u t t' => Finset.mul_sum _ _ _
  simp only [hdist]
  rw [H4.Int.claim_high_bands_deleted_sum6]
  refine Finset.sum_congr rfl fun ω hω => ?_
  unfold high_bands_deleted_Qw H4.Int.claim_high_bands_deleted_Aw
  rw [hwc ω hω]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := ct.ubox)]
  conv_rhs => rw [Finset.sum_comm, Finset.sum_comm (s := ct.ubox)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  -- the swap `u ↔ u'`
  have hband : ∀ i : Fin N, (i : ℕ) < (k : ℕ) + 1 → (s.band i : ℕ) ≤ (s.band k : ℕ) := by
    intro i hi
    exact hsort i k (Fin.le_def.2 (by omega))
  have e1 : ∀ u ∈ ct.ubox, high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
      ((H4.Int.claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
        ∑ u' ∈ H4.Int.claim_high_bands_deleted_T ct (s.band k) u, g ω x M t t' u') =
      ∑ u' ∈ H4.Int.claim_high_bands_deleted_T ct (s.band k) u,
        (H4.Int.claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          (high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u' t t' * g ω x M t t' u') := by
    intro u hu
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' hu' => ?_
    have hagree := ((H4.Int.claim_high_bands_deleted_T_mem ct _ u u').1 hu').2
    rw [high_bands_deleted_lawK_agree ct s ((k : ℕ) + 1) (s.band k) hband x M u u' hagree t t']
    ring
  rw [Finset.sum_congr rfl e1]
  have hswap : ∑ u ∈ ct.ubox, ∑ u' ∈ H4.Int.claim_high_bands_deleted_T ct (s.band k) u,
        (H4.Int.claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          (high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u' t t' * g ω x M t t' u')
      = ∑ u' ∈ ct.ubox, ∑ u ∈ H4.Int.claim_high_bands_deleted_T ct (s.band k) u',
        (H4.Int.claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          (high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u' t t' * g ω x M t t' u') := by
    refine Finset.sum_comm' fun u u' => ?_
    simp only [H4.Int.claim_high_bands_deleted_T_mem]
    constructor
    · rintro ⟨hu, hu', hvu⟩; exact ⟨⟨hu, fun h hh => (hvu h hh).symm⟩, hu'⟩
    · rintro ⟨⟨hu, huv⟩, hu'⟩; exact ⟨hu, hu', fun h hh => (huv h hh).symm⟩
  rw [hswap]
  refine Finset.sum_congr rfl fun u' hu' => ?_
  rw [Finset.sum_const, nsmul_eq_mul, H4.Int.claim_high_bands_deleted_T_card ct _ u' hu']
  rw [hg]
  field_simp


theorem high_bands_deleted_gb_step (ct : Ctx) (hZ : 0 ≤ (C2.Z ct) 1) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y)
    (hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), (C2.jw ct) x M ≤ 2) {N : ℕ}
    (s : Sched ct.H N) (hOK : ct.SchedOK s) (hINT : H4.Int.claim_high_bands_deleted_INT ct s)
    (ω : Fin N → Bool) (j : Fin N) (l : ℕ) (c4 : ℝ) :
    high_bands_deleted_Qw ct s ω ((j : ℕ) + 1) l c4 ≤
      high_bands_deleted_Qw ct s ω j l c4 + 4 * ((ct.G (s.band j) : ℝ) / ct.R (s.band j)) := by
  set bb : Fin ct.H := s.band j with hbb
  have hsort := hINT.1
  have hband : ∀ i : Fin N, (i : ℕ) < (j : ℕ) → (s.band i : ℕ) ≤ (bb : ℕ) := by
    intro i hi; exact hsort i j (Fin.le_def.2 hi.le)
  set F : ℤ → ℕ → (Fin N → ℕ) → (Fin N → ℕ) → (Fin ct.H → ℕ) → ℤ → ℝ :=
    fun x M t t' u n => (ct.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range ct.Y, H4.Int.claim_high_bands_deleted_mk ct l c4
      (ct.zc s x M u t t' (H4.Int.claim_high_bands_deleted_wcut ω j) + ct.q bb M * n + (ct.Q : ℤ) * y)
    with hF
  have hmk0 : ∀ n, 0 ≤ H4.Int.claim_high_bands_deleted_mk ct l c4 n := by
    intro n; unfold H4.Int.claim_high_bands_deleted_mk; split_ifs <;> norm_num
  have hmk1 : ∀ n, H4.Int.claim_high_bands_deleted_mk ct l c4 n ≤ 1 := by
    intro n; unfold H4.Int.claim_high_bands_deleted_mk; split_ifs <;> norm_num
  have hYr : (0 : ℝ) < ct.Y := by exact_mod_cast hY
  have hF0 : ∀ x M t t' u n, 0 ≤ F x M t t' u n := fun x M t t' u n =>
    mul_nonneg (inv_nonneg.2 hYr.le) (Finset.sum_nonneg fun y _ => hmk0 _)
  have hF1 : ∀ x M t t' u n, F x M t t' u n ≤ 1 := by
    intro x M t t' u n
    simp only [hF]
    rw [inv_mul_le_iff₀ hYr]
    calc _ ≤ ∑ y ∈ Finset.range ct.Y, (1 : ℝ) := Finset.sum_le_sum fun y _ => hmk1 _
      _ = ct.Y * 1 := by simp
  have hFb : ∀ x M t t' w (v : ℕ) n, w bb = 0 →
      F x M t t' (Function.update w bb v) n = F x M t t' w (n + v) := by
    intro x M t t' w v n hw
    simp only [hF]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [H4.Int.claim_high_bands_deleted_zc_coord ct s x M w bb hw v t t']
    congr 1; push_cast; ring
  have hAj : ∀ x M u t t', H4.Int.claim_high_bands_deleted_Aw ct s ω j l c4 x M u t t' = F x M t t' u 0 := by
    intro x M u t t'
    simp only [hF, H4.Int.claim_high_bands_deleted_Aw, mul_zero, add_zero]
  have hAj1 : ∀ x M u t t' (a b : ℕ), H4.Int.claim_high_bands_deleted_Aw ct s ω ((j : ℕ) + 1) l c4 x M u
      (Function.update t j a) (Function.update t' j b) =
      if ω j then F x M t t' u ((a : ℤ) - b) else F x M t t' u 0 := by
    intro x M u t t' a b
    unfold H4.Int.claim_high_bands_deleted_Aw
    rw [H4.Int.claim_high_bands_deleted_zc_cut]
    split_ifs with hω
    · rfl
    · simp only [hF, mul_zero, add_zero]
  have hDsum : ∀ x M u t t', ∑ a ∈ Finset.range (ct.G bb),
      H4.Int.claim_high_bands_deleted_D ct s j x M u t t' a = 1 := fun x M u t t' =>
    H4.Int.claim_high_bands_deleted_dlaw_sum ct hG _ _ _ _
  have hD0 : ∀ x M u t t' a, 0 ≤ H4.Int.claim_high_bands_deleted_D ct s j x M u t t' a :=
    fun x M u t t' a => H4.Int.claim_high_bands_deleted_dlaw_nonneg _ _ _ _ _ _
  -- per `(x, M)`
  have hxM : ∀ x M, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      high_bands_deleted_lawK ct s ((j : ℕ) + 1) x M u t t' *
        H4.Int.claim_high_bands_deleted_Aw ct s ω ((j : ℕ) + 1) l c4 x M u t t' ≤
      ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
        high_bands_deleted_lawK ct s j x M u t t' *
          H4.Int.claim_high_bands_deleted_Aw ct s ω j l c4 x M u t t' +
      2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
        high_bands_deleted_lawK ct s j x M u t t' := by
    intro x M
    have hre : ∀ u, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
        high_bands_deleted_lawK ct s ((j : ℕ) + 1) x M u t t' *
          H4.Int.claim_high_bands_deleted_Aw ct s ω ((j : ℕ) + 1) l c4 x M u t t' =
        ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, high_bands_deleted_lawK ct s j x M u t t' *
          ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            H4.Int.claim_high_bands_deleted_D ct s j x M u t t' a *
              H4.Int.claim_high_bands_deleted_D ct s j x M u t t' b *
                (if ω j then F x M t t' u ((a : ℤ) - b) else F x M t t' u 0) := by
      intro u
      rw [high_bands_deleted_reindex ct hG s hOK hsort j x M u]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hAj1]
    rw [Finset.sum_congr rfl fun u _ => hre u]
    have hGR0 : (0 : ℝ) ≤ 2 * ((ct.G bb : ℝ) / ct.R bb) := by positivity
    by_cases hω : ω j = true
    · simp only [hω, if_true]
      -- move `u` inside
      rw [H4.Int.claim_high_bands_deleted_sum3]
      have hL0 : ∀ u t t', 0 ≤ high_bands_deleted_lawK ct s j x M u t t' :=
        fun u t t' => high_bands_deleted_lawK_nonneg ct hZ s j x M u t t'
      have key : ∀ t ∈ ct.tbox s, ∀ t' ∈ ct.tbox s, ∑ u ∈ ct.ubox,
          high_bands_deleted_lawK ct s j x M u t t' *
            ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              H4.Int.claim_high_bands_deleted_D ct s j x M u t t' a *
                H4.Int.claim_high_bands_deleted_D ct s j x M u t t' b * F x M t t' u ((a : ℤ) - b)
          ≤ ∑ u ∈ ct.ubox, high_bands_deleted_lawK ct s j x M u t t' * F x M t t' u 0 +
            2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, high_bands_deleted_lawK ct s j x M u t t' := by
        intro t _ t' _
        set c : ℕ → ℕ → (Fin ct.H → ℕ) → ℝ := fun a b u =>
          high_bands_deleted_lawK ct s j x M u t t' *
            (H4.Int.claim_high_bands_deleted_D ct s j x M u t t' a * H4.Int.claim_high_bands_deleted_D ct s j x M u t t' b)
          with hc
        have hcb : ∀ a b u v, (∀ i, i ≠ bb → u i = v i) → c a b u = c a b v := by
          intro a b u v huv
          have hagree : ∀ h : Fin ct.H, (h : ℕ) < (bb : ℕ) → v h = u h :=
            fun h hh => (huv h (fun e => by rw [e] at hh; exact lt_irrefl _ hh)).symm
          simp only [hc, H4.Int.claim_high_bands_deleted_D]
          rw [high_bands_deleted_lawK_agree ct s j bb hband x M u v hagree t t',
            H4.Int.claim_high_bands_deleted_cornerPos_agree ct s j x M u v
              (fun h hh => hagree h (Fin.lt_def.1 hh)) t t']
        have hc0 : ∀ a b u, 0 ≤ c a b u := fun a b u =>
          mul_nonneg (hL0 u t t') (mul_nonneg (hD0 x M u t t' a) (hD0 x M u t t' b))
        have hab : ∀ a ∈ Finset.range (ct.G bb), ∀ b ∈ Finset.range (ct.G bb),
            ∑ u ∈ ct.ubox, c a b u * F x M t t' u ((a : ℤ) - b) ≤
              ∑ u ∈ ct.ubox, c a b u * F x M t t' u 0 +
                2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, c a b u := by
          intro a ha b hb
          have h := H4.Int.claim_high_bands_deleted_absorb ct bb (hR bb) (c a b) (hc0 a b) (hcb a b)
            (F x M t t') (hF0 x M t t') (hF1 x M t t') (hFb x M t t') ((a : ℤ) - b)
          have hab' : |((((a : ℤ) - b) : ℤ) : ℝ)| ≤ ct.G bb := by
            have h1 := Finset.mem_range.1 ha
            have h2 := Finset.mem_range.1 hb
            push_cast
            rw [abs_le]; constructor
            · have : (a : ℝ) ≥ 0 := Nat.cast_nonneg _
              have : (b : ℝ) < ct.G bb := by exact_mod_cast h2
              linarith
            · have : (b : ℝ) ≥ 0 := Nat.cast_nonneg _
              have : (a : ℝ) < ct.G bb := by exact_mod_cast h1
              linarith
          have hcs : 0 ≤ ∑ u ∈ ct.ubox, c a b u := Finset.sum_nonneg fun u _ => hc0 a b u
          have hRr : (0 : ℝ) < ct.R bb := by exact_mod_cast hR bb
          have : 2 * |((((a : ℤ) - b) : ℤ) : ℝ)| / ct.R bb * ∑ u ∈ ct.ubox, c a b u ≤
              2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, c a b u := by
            apply mul_le_mul_of_nonneg_right _ hcs
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hab' hRr.le) (by norm_num)
          linarith
        have e1 : ∑ u ∈ ct.ubox, high_bands_deleted_lawK ct s j x M u t t' *
            ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              H4.Int.claim_high_bands_deleted_D ct s j x M u t t' a *
                H4.Int.claim_high_bands_deleted_D ct s j x M u t t' b * F x M t t' u ((a : ℤ) - b) =
            ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              ∑ u ∈ ct.ubox, c a b u * F x M t t' u ((a : ℤ) - b) := by
          simp only [Finset.mul_sum]
          rw [H4.Int.claim_high_bands_deleted_sum3]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun u _ => ?_
          simp only [hc]; ring
        have hDD : ∀ u, ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            H4.Int.claim_high_bands_deleted_D ct s j x M u t t' a *
              H4.Int.claim_high_bands_deleted_D ct s j x M u t t' b = 1 := by
          intro u
          rw [← Finset.sum_mul_sum, hDsum]; norm_num
        have e2 : ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            ∑ u ∈ ct.ubox, c a b u * F x M t t' u 0 =
            ∑ u ∈ ct.ubox, high_bands_deleted_lawK ct s j x M u t t' * F x M t t' u 0 := by
          rw [← H4.Int.claim_high_bands_deleted_sum3]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [hc]
          have := hDD u
          calc _ = high_bands_deleted_lawK ct s j x M u t t' * F x M t t' u 0 *
                ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
                  H4.Int.claim_high_bands_deleted_D ct s j x M u t t' a *
                    H4.Int.claim_high_bands_deleted_D ct s j x M u t t' b := by
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                ring
            _ = _ := by rw [this, mul_one]
        have e3 : ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            ∑ u ∈ ct.ubox, c a b u = ∑ u ∈ ct.ubox, high_bands_deleted_lawK ct s j x M u t t' := by
          rw [← H4.Int.claim_high_bands_deleted_sum3]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [hc]
          simp only [← Finset.mul_sum, ← Finset.sum_mul, hDsum, mul_one]
        rw [e1]
        calc _ ≤ ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              (∑ u ∈ ct.ubox, c a b u * F x M t t' u 0 +
                2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, c a b u) :=
              Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hab a ha b hb
          _ = _ := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
              rw [e2, e3]
      calc _ ≤ ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
            (∑ u ∈ ct.ubox, high_bands_deleted_lawK ct s j x M u t t' * F x M t t' u 0 +
              2 * ((ct.G bb : ℝ) / ct.R bb) *
                ∑ u ∈ ct.ubox, high_bands_deleted_lawK ct s j x M u t t') :=
            Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun t' ht' => key t ht t' ht'
        _ = _ := by
            have s1 := H4.Int.claim_high_bands_deleted_sum3 ct.ubox (ct.tbox s) (ct.tbox s)
              (fun u t t' => high_bands_deleted_lawK ct s j x M u t t' * F x M t t' u 0)
            have s2 := H4.Int.claim_high_bands_deleted_sum3 ct.ubox (ct.tbox s) (ct.tbox s)
              (fun u t t' => high_bands_deleted_lawK ct s j x M u t t')
            simp only [hAj]
            rw [s1, s2]
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
    · have hωf : ω j = false := by simpa using hω
      simp only [hωf, Bool.false_eq_true, if_false]
      have hsame : ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          high_bands_deleted_lawK ct s j x M u t t' *
            ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              H4.Int.claim_high_bands_deleted_D ct s j x M u t t' a *
                H4.Int.claim_high_bands_deleted_D ct s j x M u t t' b * F x M t t' u 0 =
          ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
            high_bands_deleted_lawK ct s j x M u t t' *
              H4.Int.claim_high_bands_deleted_Aw ct s ω j l c4 x M u t t' := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun t' _ => ?_
        rw [hAj]
        congr 1
        have hDD : ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            H4.Int.claim_high_bands_deleted_D ct s j x M u t t' a *
              H4.Int.claim_high_bands_deleted_D ct s j x M u t t' b = 1 := by
          rw [← Finset.sum_mul_sum, hDsum]; norm_num
        simp only [← Finset.sum_mul]
        rw [hDD, one_mul]
      rw [hsame]
      have : 0 ≤ ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          high_bands_deleted_lawK ct s j x M u t t' :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
          high_bands_deleted_lawK_nonneg ct hZ s j x M u t t'
      nlinarith
  -- sum over `(x, M)`
  have hmass := high_bands_deleted_mass_le ct hZ hR hG hjw s hOK hsort j j.2.le
  unfold high_bands_deleted_Qw
  calc _ ≤ ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct),
        (∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          high_bands_deleted_lawK ct s j x M u t t' *
            H4.Int.claim_high_bands_deleted_Aw ct s ω j l c4 x M u t t' +
        2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          high_bands_deleted_lawK ct s j x M u t t') :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hxM x M
    _ = (∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct),
          ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
            high_bands_deleted_lawK ct s j x M u t t' *
              H4.Int.claim_high_bands_deleted_Aw ct s ω j l c4 x M u t t') +
        2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn),
          ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
            high_bands_deleted_lawK ct s j x M u t t' := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by
        have hGR0 : (0 : ℝ) ≤ 2 * ((ct.G bb : ℝ) / ct.R bb) := by positivity
        have := mul_le_mul_of_nonneg_left hmass hGR0
        linarith


/-- the stage-`0` marked mass is the model-law marked mass (restricted to `x ∈ [X, 2X)`). -/
theorem high_bands_deleted_lawK0_sum (ct : Ctx) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (c : (Fin ct.H → ℕ) → ℝ) :
    ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      high_bands_deleted_lawK ct s 0 x M u t t' * c u =
        (C2.jw ct) x M * ((∏ h : Fin ct.H, (ct.R h : ℝ))⁻¹ * ∑ u ∈ ct.ubox, c u) := by
  have h0t : (0 : Fin N → ℕ) ∈ ct.tbox s := by
    unfold Ctx.tbox; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  simp only [high_bands_deleted_lawK0]
  have hts : ∀ c' : ℝ, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      c' * (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) = c' := by
    intro c'
    rw [Finset.sum_eq_single (0 : Fin N → ℕ)]
    · rw [Finset.sum_eq_single (0 : Fin N → ℕ)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd h0t h
    · intro b _ hb
      exact Finset.sum_eq_zero fun t' _ => by simp [hb]
    · intro h; exact absurd h0t h
  have e : ∀ u, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      (C2.jw ct) x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) * c u
      = (C2.jw ct) x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * c u := by
    intro u
    rw [← hts ((C2.jw ct) x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * c u)]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    ring
  rw [Finset.sum_congr rfl fun u _ => e u, ← Finset.mul_sum, Finset.prod_inv_distrib]
  ring

theorem high_bands_deleted_gb_zero (ct : Ctx) (hZ : 0 ≤ (C2.Z ct) 1) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (s : Sched ct.H N) (ω : Fin N → Bool) (l : ℕ) (c4 : ℝ) :
    high_bands_deleted_Qw ct s ω 0 l c4 ≤
      ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), (C2.jw ct) x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l)
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) := by
  unfold high_bands_deleted_Qw
  have hcut : H4.Int.claim_high_bands_deleted_wcut ω 0 = fun _ => false := by
    funext i; unfold H4.Int.claim_high_bands_deleted_wcut; simp
  have hA : ∀ x M u t t', H4.Int.claim_high_bands_deleted_Aw ct s ω 0 l c4 x M u t t' =
      (ct.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range ct.Y, H4.Int.claim_high_bands_deleted_mk ct l c4 (ct.pos x M u y) := by
    intro x M u t t'
    unfold H4.Int.claim_high_bands_deleted_Aw
    rw [hcut]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold Ctx.zc Ctx.pos
    simp
  simp only [hA]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ =>
    high_bands_deleted_lawK0_sum ct hR hG s x M _]
  rw [show (2 * (ct.Xn : ℤ)) = ((2 * ct.Xn : ℕ) : ℤ) by push_cast; ring,
    H4.Int.claim_high_bands_deleted_Ico_cast]
  have hcard : ∀ (x : ℤ) (M : ℕ), (∏ h : Fin ct.H, (ct.R h : ℝ))⁻¹ * ∑ u ∈ ct.ubox,
      (ct.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range ct.Y, H4.Int.claim_high_bands_deleted_mk ct l c4 (ct.pos x M u y) =
      (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l)
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) := by
    intro x M
    rw [← Finset.mul_sum]
    have : ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, H4.Int.claim_high_bands_deleted_mk ct l c4 (ct.pos x M u y)
        = (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l)
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) := by
      rw [← Finset.sum_product' (f := fun u y => H4.Int.claim_high_bands_deleted_mk ct l c4 (ct.pos x M u y))]
      unfold H4.Int.claim_high_bands_deleted_mk
      rw [Finset.sum_boole]
    rw [this]
    field_simp
  simp only [hcard]
  have hden : 0 ≤ (∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y :=
    mul_nonneg (Finset.prod_nonneg fun h _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  simp only [mul_div_assoc]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
  · intro x _ _
    exact Finset.sum_nonneg fun M _ => mul_nonneg
      (high_bands_deleted_jw_nonneg ct hZ _ _) (div_nonneg (Nat.cast_nonneg _) hden)


/-- §6 ¶6 ("integrate the last coordinate first, then work backwards"): the marked mass in the
stage-`(k+1)` law is at most `2^N` (copies `ω`) times the marked mass of the model law (`x, M`
from `W/Z`, `u, y` uniform, no draws) at the lower edge `lo_k`, plus `O(N ∑_h G_h/R_h)`.
For each copy, the draw shifts are absorbed from the last step backwards into the uniform
coordinate of their band (cost `≤ 2 G_h/R_h` per shift against the stage mass `≤ 2`); the laws of
the remaining steps do not read that coordinate, and the absorbed draws then integrate out. -/
theorem high_bands_deleted_guard_backward (ct : Ctx) (hZ : 0 ≤ (C2.Z ct) 1)
    (hR : ∀ h, 1 ≤ ct.R h) (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y)
    (hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), (C2.jw ct) x M ≤ 2) {N : ℕ}
    (s : Sched ct.H N) (hOK : ct.SchedOK s) (hINT : H4.Int.claim_high_bands_deleted_INT ct s)
    (k : Fin N) (c4 : ℝ) :
    ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ (C2.Mset ct), ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
      ∑ t' ∈ ct.tbox s, high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        H4.Int.claim_high_bands_deleted_mfrac ct s k c4 x M u t t'
    ≤ 2 ^ N * (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), (C2.jw ct) x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ (s.lo k))
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y)
        + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) := by
  have hstepw : ∀ ω, ∀ j ≤ N, high_bands_deleted_Qw ct s ω j (s.lo k) c4 ≤
      high_bands_deleted_Qw ct s ω 0 (s.lo k) c4 + 4 * j * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by
    intro ω j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := high_bands_deleted_gb_step ct hZ hR hG hY hjw s hOK hINT ω ⟨j, hj⟩ (s.lo k) c4
      have h2 := ih (by omega)
      have h3 : (ct.G (s.band ⟨j, hj⟩) : ℝ) / ct.R (s.band ⟨j, hj⟩) ≤
          ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h :=
        Finset.single_le_sum (f := fun h : Fin ct.H => (ct.G h : ℝ) / ct.R h)
          (fun h _ => by positivity) (Finset.mem_univ _)
      push_cast
      simp only [] at h1
      linarith
  have hsum0 : 0 ≤ ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by positivity
  set Gd := ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), (C2.jw ct) x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ (s.lo k))
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) with hGd
  have hone : ∀ ω, high_bands_deleted_Qw ct s ω ((k : ℕ) + 1) (s.lo k) c4 ≤
      Gd + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by
    intro ω
    have h1 := hstepw ω ((k : ℕ) + 1) (by omega)
    have h2 := high_bands_deleted_gb_zero ct hZ hR hG s ω (s.lo k) c4
    have hk : ((k : ℕ) + 1 : ℝ) ≤ N := by exact_mod_cast k.2
    push_cast at h1
    nlinarith
  refine (high_bands_deleted_gb_union ct hZ hR hY s hINT k c4).trans ?_
  calc _ ≤ ∑ ω ∈ H4.Int.claim_high_bands_deleted_Om (N := N) (k : ℕ),
        (Gd + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) := Finset.sum_le_sum fun ω _ => hone ω
    _ = (H4.Int.claim_high_bands_deleted_Om (N := N) (k : ℕ)).card *
        (Gd + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ N * (Gd + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) := by
        apply mul_le_mul_of_nonneg_right _ ?_
        · have := Finset.card_le_univ (H4.Int.claim_high_bands_deleted_Om (N := N) (k : ℕ))
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
          exact_mod_cast this
        · have hGd0 : 0 ≤ Gd := by
            rw [hGd]
            exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ =>
              div_nonneg (mul_nonneg (high_bands_deleted_jw_nonneg ct hZ _ _)
                (Nat.cast_nonneg _)) (by positivity)
          positivity


theorem high_bands_deleted_mfacts (b : ℕ) (P : ℤ[X]) :
    RegimeQ b P (fun pr => 1 ≤ pr.m ∧ lam P.natDegree ≤ pr.a0 ∧ pr.a0 ≤ 2 * lam P.natDegree) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  exact ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 _ _ => ⟨1, one_pos, fun χ _ _ => ⟨hE.1, ha1, ha2⟩⟩⟩⟩

/-- §6 ¶3 and ¶6 (guards at every path): the marked mass in the stage law is power-small, for every
sufficiently small `c4` (`guard_backward`, `claim_guard` at the lower edge `lo_k ≥ 1.79ν`,
`ratio`). -/
theorem high_bands_deleted_guard_stage (hQ : high_bands_deleted_Hyps) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X])
    (hd : P.natDegree = 2) (hlead : 0 < P.leadingCoeff) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 →
      c4 < c40 → ∀ Nmax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
        H4.Int.claim_high_bands_deleted_INT (cts ν) s → ∀ k : Fin N,
          ∑ x ∈ Finset.Ico ((cts ν).Xn : ℤ) (2 * (cts ν).Xn), ∑ M ∈ (C2.Mset (cts ν)),
            ∑ u ∈ (cts ν).ubox, ∑ t ∈ (cts ν).tbox s, ∑ t' ∈ (cts ν).tbox s,
              high_bands_deleted_lawK (cts ν) s ((k : ℕ) + 1) x M u t t' *
                H4.Int.claim_high_bands_deleted_mfrac (cts ν) s k c4 x M u t t'
            ≤ C * ((b : ℝ) ^ ν) ^ (-c))) := by
  have H := regimeQ_and (hQ.2.2.2 b hb P hd hlead)
    (regimeQ_and (high_bands_deleted_ratio b hb P hd hlead)
      (regimeQ_and (high_bands_deleted_params b P hd)
        (regimeQ_and (high_bands_deleted_basics hQ b hb P hd hlead 0)
          (high_bands_deleted_mfacts b P))))
  refine regimeQ_mono H ?_
  intro pr ⟨hGd, hRa, ⟨hη0, hηΔ, hχ0, hχ1⟩, hBa, hm1, _, _⟩ ν1 bands hbands
  obtain ⟨c40, hc40, hgd⟩ := hGd ν1 bands hbands
  refine ⟨c40, hc40, fun c4 hc4 hc4' Nmax => ?_⟩
  obtain ⟨c, hc, C, hC, ν2, hg⟩ := hgd c4 hc4 hc4'
  obtain ⟨Cr, hCr, cr, hcr, ν3, hr⟩ := hRa ν1 bands hbands
  obtain ⟨νB, hB⟩ := hBa ν1 bands hbands
  obtain ⟨Hmax, hHmax⟩ := high_bands_deleted_Hbound P hd pr hm1 ν1 bands hbands
  refine ⟨2 ^ Nmax * (C + 8 * Nmax * (Hmax * Cr)), by positivity, min c cr, lt_min hc hcr,
    max (max ν1 (max pr.CP 200)) (max ν2 (max ν3 νB)), fun ν hν N hN s hOK hINT k => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : pr.CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hν200 : 200 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hν2 : ν2 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν3 : ν3 ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνB : νB ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  obtain ⟨hZ, hR, hG, hY, hjw, _⟩ := hB ν hνB
  have hH := hHmax ν hν1 hνCP (by omega)
  have hBOK := hbands ν hν1
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hback := high_bands_deleted_guard_backward ct hZ hR hG hY hjw s hOK hINT k c4
  -- the guard at `lo_k`
  have hlo1 : (1.79 : ℝ) * ν ≤ s.lo k := by
    have h1 := (hOK k).1
    have h2 := H4.Int.claim_high_bands_deleted_bot_ge P pr ν (bands ν) hBOK (s.band k) (s.band k).2
    have h3 : (0.9 : ℝ) * ν - 1 ≤ (Aex ν : ℝ) := by
      unfold Aex; have := Nat.sub_one_lt_floor ((0.9 : ℝ) * ν); linarith
    have h4 : ((2 * Aex ν : ℕ) : ℝ) ≤ s.lo k := by exact_mod_cast h2.trans h1
    push_cast at h4
    have h5 : (200 : ℝ) ≤ ν := by exact_mod_cast hν200
    linarith
  have hlo2 : (s.lo k : ℝ) + ct.wd (ct.H - 1) ≤ P.natDegree * ν + pr.CP := by
    have h1 := (hOK k).2.2.2.1
    have h2 := (hOK k).2.2.1
    have h3 := H4.Int.claim_high_bands_deleted_top_le P pr ν (bands ν) hBOK (s.band k) (s.band k).2
    have hwd : ct.wd (ct.H - 1) ≤ ct.wd (s.band k) := by
      show pr.χ * (pr.χ ^ (2 * (ct.H - 1)) * pr.η1) * ν ≤ pr.χ * (pr.χ ^ (2 * (s.band k : ℕ)) * pr.η1) * ν
      have hk' : (s.band k : ℕ) ≤ ct.H - 1 := Nat.le_sub_one_of_lt (s.band k).2
      have : pr.χ ^ (2 * (ct.H - 1)) ≤ pr.χ ^ (2 * (s.band k : ℕ)) :=
        pow_le_of_le_one' hχ0.le hχ1 (Nat.mul_le_mul_left 2 hk')
      have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
      have : pr.χ * (pr.χ ^ (2 * (ct.H - 1)) * pr.η1) ≤ pr.χ * (pr.χ ^ (2 * (s.band k : ℕ)) * pr.η1) := by
        apply mul_le_mul_of_nonneg_left _ hχ0.le
        exact mul_le_mul_of_nonneg_right this hη0.le
      exact mul_le_mul_of_nonneg_right this hν0
    have h4 : (s.hi k : ℝ) ≤ P.natDegree * ν + pr.CP := by exact_mod_cast h2.trans h3
    linarith
  have hgk := hg ν hν2 (s.lo k) hlo1 hlo2
  -- the ratios
  have hrat : ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h ≤ Hmax * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by
    calc _ ≤ ∑ h : Fin ct.H, Cr * ((b : ℝ) ^ ν) ^ (-cr) :=
          Finset.sum_le_sum fun h _ => hr ν hν3 h h.2
      _ = ct.H * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by simp
      _ ≤ Hmax * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hH
  have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hXc : ((b : ℝ) ^ ν) ^ (-c) ≤ ((b : ℝ) ^ ν) ^ (-min c cr) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_left _ _)
  have hXcr : ((b : ℝ) ^ ν) ^ (-cr) ≤ ((b : ℝ) ^ ν) ^ (-min c cr) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_right _ _)
  have hX0 : 0 ≤ ((b : ℝ) ^ ν) ^ (-min c cr) := Real.rpow_nonneg (by positivity) _
  have hNr : (N : ℝ) ≤ Nmax := by exact_mod_cast hN
  have h2N : (2 : ℝ) ^ N ≤ 2 ^ Nmax := pow_le_pow_right₀ (by norm_num) hN
  refine hback.trans ?_
  have hin : (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), (C2.jw ct) x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ (s.lo k))
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y)
        + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) ≤
      (C + 8 * Nmax * (Hmax * Cr)) * ((b : ℝ) ^ ν) ^ (-min c cr) := by
    have e1 := mul_le_mul_of_nonneg_left hXc hC
    have e2 : 8 * (N : ℝ) * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h ≤
        8 * Nmax * (Hmax * Cr) * ((b : ℝ) ^ ν) ^ (-min c cr) := by
      have hs0 : 0 ≤ ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by positivity
      calc 8 * (N : ℝ) * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h
          ≤ 8 * Nmax * (Hmax * (Cr * ((b : ℝ) ^ ν) ^ (-cr))) :=
            mul_le_mul (by linarith) hrat hs0 (by positivity)
        _ ≤ 8 * Nmax * (Hmax * (Cr * ((b : ℝ) ^ ν) ^ (-min c cr))) := by
            gcongr
        _ = _ := by ring
    have : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ (C2.Mset ct), (C2.jw ct) x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ (s.lo k))
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) ≤ C * ((b : ℝ) ^ ν) ^ (-c) := hgk
    nlinarith
  have hin0 : 0 ≤ (C + 8 * Nmax * (Hmax * Cr)) * ((b : ℝ) ^ ν) ^ (-min c cr) := by positivity
  calc _ ≤ (2 : ℝ) ^ N * ((C + 8 * Nmax * (Hmax * Cr)) * ((b : ℝ) ^ ν) ^ (-min c cr)) :=
        mul_le_mul_of_nonneg_left hin (by positivity)
    _ ≤ (2 : ℝ) ^ Nmax * ((C + 8 * Nmax * (Hmax * Cr)) * ((b : ℝ) ^ ν) ^ (-min c cr)) :=
        mul_le_mul_of_nonneg_right h2N hin0
    _ = _ := by ring

/-- §6 ¶3 and ¶5, second half: the word of step `k` cancels between the paired copies acting at
its corner (`cancel_point`), except at marked points, whose mass in the stage law is power-small
(`guard_stage`). -/
theorem high_bands_deleted_cancel (hQ : high_bands_deleted_Hyps) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∀ Nmax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s → H4.Int.claim_high_bands_deleted_INT (cts ν) s → ∀ k < N,
          high_bands_deleted_Phi (cts ν) s (k + 1) k (H4.Int.claim_high_bands_deleted_hc (cts ν) s k) γ Rp
            ≤ high_bands_deleted_Phi (cts ν) s (k + 1) (k + 1)
                (H4.Int.claim_high_bands_deleted_hc (cts ν) s k) γ Rp + C * ((b : ℝ) ^ ν) ^ (-c))) := by
  have H := regimeQ_and (high_bands_deleted_cancel_point hQ b hb P hd hlead γ)
    (regimeQ_and (high_bands_deleted_guard_stage hQ b hb P hd hlead)
      (high_bands_deleted_basics hQ b hb P hd hlead γ))
  refine regimeQ_mono H ?_
  intro pr ⟨hCP, hGS, hBa⟩ ν1 bands hbands Nmax
  obtain ⟨c40, hc40, hcp⟩ := hCP ν1 bands hbands
  obtain ⟨c40', hc40', hgs⟩ := hGS ν1 bands hbands
  set c4 : ℝ := min c40 c40' / 2 with hc4
  have hc4p : 0 < c4 := by positivity
  have hc4a : c4 < c40 := by
    have := min_le_left c40 c40'; rw [hc4]; linarith
  have hc4b : c4 < c40' := by
    have := min_le_right c40 c40'; rw [hc4]; linarith
  obtain ⟨ν2, hp⟩ := hcp c4 hc4p hc4a Nmax
  obtain ⟨C, hC, c, hc, ν3, hg⟩ := hgs c4 hc4p hc4b Nmax
  obtain ⟨νB, hBν⟩ := hBa ν1 bands hbands
  refine ⟨2 * C, by positivity, c, hc, max ν2 (max ν3 νB),
    fun ν hν Rp N hN s hsOK hsINT k hk => ?_⟩
  have hν2 : ν2 ≤ ν := le_trans (le_max_left _ _) hν
  have hν3 : ν3 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  obtain ⟨hZ, _, _, _, _, _⟩ := hBν ν hνB
  have hpt := hp ν hν2 Rp N hN s hsOK hsINT ⟨k, hk⟩
  have hgm := hg ν hν3 N hN s hsOK hsINT ⟨k, hk⟩
  have hhc : H4.Int.claim_high_bands_deleted_hc (⟨b, P, pr, ν, bands ν⟩ : Ctx) s k
      = (s.band ⟨k, hk⟩ : ℕ) := by
    unfold H4.Int.claim_high_bands_deleted_hc; rw [dif_pos hk]
  simp only [] at hpt hgm hZ ⊢
  rw [hhc]
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  set kk : Fin N := ⟨k, hk⟩ with hkk
  unfold high_bands_deleted_Phi
  have hstep : ∀ x M u t t', M ∈ (C2.Mset ct) → u ∈ ct.ubox → t ∈ ct.tbox s → t' ∈ ct.tbox s →
      high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        ‖H4.Int.claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band kk) γ Rp x M u t t'‖ ≤
      high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        ‖H4.Int.claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band kk) γ Rp x M u t t'‖ +
      2 * (high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        H4.Int.claim_high_bands_deleted_mfrac ct s kk c4 x M u t t') := by
    intro x M u t t' hM hu ht ht'
    have hL0 := high_bands_deleted_lawK_nonneg ct hZ s ((k : ℕ) + 1) x M u t t'
    by_cases hL : high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' = 0
    · rw [hL]; simp
    · have := mul_le_mul_of_nonneg_left (hpt x M hM u hu t ht t' ht' hL) hL0
      linarith
  have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn)) =>
    Finset.sum_le_sum fun M (hM : M ∈ (C2.Mset ct)) => Finset.sum_le_sum fun u (hu : u ∈ ct.ubox) =>
      Finset.sum_le_sum fun t (ht : t ∈ ct.tbox s) => Finset.sum_le_sum fun t' (ht' : t' ∈ ct.tbox s) =>
        hstep x M u t t' hM hu ht ht'
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have := mul_le_mul_of_nonneg_left hgm (by norm_num : (0 : ℝ) ≤ 2)
  linarith

/-! ### §6 end: only the low digits remain -/

/-- the copies of every sample lie where `0 ≤ P < b^{dν + C_P}` (`x ∈ [X, 2X)`, all shifts are
`O(X^{.91})`; `C_P` from `CPOK`, positivity of `P` for large arguments). -/
theorem high_bands_deleted_range (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, ∀ x ∈ Finset.Ico ((cts ν).Xn : ℤ) (2 * (cts ν).Xn),
      ∀ M ∈ (C2.Mset (cts ν)), ∀ u ∈ (cts ν).ubox, ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s,
      ∀ ω : Fin N → Bool, ∀ y < (cts ν).Y,
        0 ≤ P.eval ((cts ν).zc s x M u t t' ω + ((cts ν).Q : ℤ) * y) ∧
        P.eval ((cts ν).zc s x M u t t' ω + ((cts ν).Q : ℤ) * y)
          < (b : ℤ) ^ (P.natDegree * ν + pr.CP))) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨0, fun k _ _ => ⟨1 / 100, by norm_num, fun η1 hη1 hη1' =>
    ⟨1, one_pos, fun χ hχ hχ1 => ?_⟩⟩⟩
  intro ν1 bands hbands Nmax
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  set d := P.natDegree with hdd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hΔ : 0 < Dl d pr := by
    unfold Dl lam; simp only [hpr]; positivity
  set Hmax : ℕ := ⌈4 * ((d : ℝ) + 1) / Dl d pr⌉₊ with hHmax
  have hHb : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax := by
    intro ν hν hCPν hν1
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν
    have tele : ∀ n, n < (bands ν).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν).top h : ℝ) - (bands ν).bot h) = (bands ν).top n - (bands ν).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν).H - 1) (by omega)
    rw [show (bands ν).H - 1 + 1 = (bands ν).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν).H,
        Dl d pr * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
    have hCPr : (CP : ℝ) ≤ ν := by exact_mod_cast hCPν
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    push_cast at hcn hA
    have key : ((bands ν).H : ℝ) * (Dl d pr * ν) ≤ 4 * (((d : ℝ) + 1) * ν) := by
      nlinarith
    have hle : ((bands ν).H : ℝ) ≤ 4 * ((d : ℝ) + 1) / Dl d pr := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  -- exponents
  have hlam : lam d ≤ 1 / 2000 := by
    unfold lam
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ d := by have h2 : d = 2 := hd; rw [h2]; norm_num
    nlinarith
  have hlam0 : 0 ≤ lam d := by unfold lam; positivity
  have hmu : muQ ≤ 1 / 20 := by unfold muQ; norm_num
  have hmu0 : 0 ≤ muQ := by unfold muQ; norm_num
  set e1 : ℝ := 3 * lam d + muQ with he1
  have he1le : e1 + η1 ≤ 0.91 := by rw [he1]; linarith
  have he2le : (0.9 : ℝ) + η1 ≤ 0.91 := by linarith
  set K : ℝ := 2 * (Hmax : ℝ) + 2 * Nmax + 1 with hK
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht1 : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ (0.09 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨νa, hνa⟩ := Filter.eventually_atTop.1 (ht1.eventually_ge_atTop (2 * K))
  obtain ⟨r0, hr0⟩ := H4.Int.claim_high_bands_deleted_P_nonneg P (by omega) hlead
  have ht2 : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν)) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hb1
  obtain ⟨νr, hνr⟩ := Filter.eventually_atTop.1 (ht2.eventually_ge_atTop (2 * |r0|))
  refine ⟨max (max ν1 (max CP 1)) (max νa νr), fun ν hν N hN s x hx M hM u hu t ht t' ht' ω y hy => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνr' : νr ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hH := hHb ν hν1 hνCP hνone
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXr : ct.Xr = X := rfl
  have hBOK := hbands ν hν1
  -- the pieces
  have hq : ∀ h : Fin ct.H, (ct.q h M : ℝ) ≤ 2 * X ^ e1 := by
    intro h
    have ha := H4.Int.claim_high_bands_deleted_a_le P pr ν (bands ν) hE ha1 ha2 hBOK h h.2
    have hbp : (b : ℝ) ^ ((bands ν).a h) ≤ X ^ (3 * lam d) :=
      H4.Int.claim_high_bands_deleted_rpow_nat b (by omega) _ ν _ ha
    have hMle : (M : ℝ) ≤ 2 * X ^ muQ := by
      have := (Finset.mem_Icc.1 hM).2
      have h2 : (0 : ℝ) ≤ 2 * X ^ muQ := by positivity
      exact (Nat.cast_le.2 this).trans (Nat.floor_le h2)
    show (((b : ℤ) ^ ((bands ν).a h) * (M : ℤ) : ℤ) : ℝ) ≤ 2 * X ^ e1
    push_cast
    rw [he1, Real.rpow_add hX0]
    calc (b : ℝ) ^ ((bands ν).a h) * M ≤ X ^ (3 * lam d) * (2 * X ^ muQ) :=
          mul_le_mul hbp hMle (by positivity) (by positivity)
      _ = 2 * (X ^ (3 * lam d) * X ^ muQ) := by ring
  have hηh : ∀ h : ℕ, ct.η h ≤ η1 := by
    intro h
    show χ ^ (2 * h) * η1 ≤ η1
    have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1.le
    nlinarith
  have hηh0 : ∀ h : ℕ, 0 ≤ ct.η h := fun h => by
    show 0 ≤ χ ^ (2 * h) * η1
    positivity
  have hXrn : 0 ≤ ct.Xr := by rw [hXr]; exact hX0.le
  have hR : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (hηh h)
  have hG : ∀ h : ℕ, (ct.G h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hηh h, hηh0 h])
  have hQ : (ct.Q : ℝ) ≤ X ^ (0.9 : ℝ) := by
    show ((b ^ Aex ν : ℕ) : ℝ) ≤ X ^ (0.9 : ℝ)
    push_cast
    apply H4.Int.claim_high_bands_deleted_rpow_nat b (by omega)
    exact Nat.floor_le (by positivity)
  have hE1 : X ^ (e1 + η1) ≤ X ^ (0.91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 he1le
  have hE2 : X ^ ((0.9 : ℝ) + η1) ≤ X ^ (0.91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 he2le
  -- the displacement
  have hS1 : |((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ)| ≤ Hmax * (2 * X ^ (0.91 : ℝ)) := by
    push_cast
    calc _ ≤ ∑ h : Fin ct.H, |(ct.q h M : ℝ) * (u h : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h : Fin ct.H, 2 * X ^ (0.91 : ℝ) := by
          refine Finset.sum_le_sum fun h _ => ?_
          have hu' : (u h : ℝ) ≤ X ^ η1 := by
            have := (Fintype.mem_piFinset.1 hu) h
            exact (Nat.cast_le.2 (Finset.mem_range.1 this).le).trans (hR h)
          have hq0 : (0 : ℝ) ≤ ct.q h M := by
            show (0 : ℝ) ≤ (((b : ℤ) ^ ((bands ν).a h) * (M : ℤ) : ℤ) : ℝ)
            push_cast; positivity
          rw [abs_of_nonneg (mul_nonneg hq0 (Nat.cast_nonneg _))]
          calc (ct.q h M : ℝ) * u h ≤ 2 * X ^ e1 * X ^ η1 :=
                mul_le_mul (hq h) hu' (Nat.cast_nonneg _) (by positivity)
            _ = 2 * X ^ (e1 + η1) := by rw [mul_assoc, ← Real.rpow_add hX0]
            _ ≤ 2 * X ^ (0.91 : ℝ) := by linarith
      _ = ct.H * (2 * X ^ (0.91 : ℝ)) := by simp
      _ ≤ Hmax * (2 * X ^ (0.91 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hH
  have hS2 : |((∑ i : Fin N, (if ω i then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ)|
      ≤ Nmax * (2 * X ^ (0.91 : ℝ)) := by
    push_cast
    calc _ ≤ ∑ i : Fin N, |(if ω i then (ct.q (s.band i) M : ℝ) * ((t i : ℝ) - t' i) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, 2 * X ^ (0.91 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · have hti : (t i : ℝ) ≤ X ^ η1 :=
              (Nat.cast_le.2 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht) i)).le).trans (hG _)
            have hti' : (t' i : ℝ) ≤ X ^ η1 :=
              (Nat.cast_le.2 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht') i)).le).trans (hG _)
            have hd' : |(t i : ℝ) - t' i| ≤ X ^ η1 := by
              rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (t i),
                Nat.cast_nonneg (α := ℝ) (t' i)]
            have hq0 : (0 : ℝ) ≤ ct.q (s.band i) M := by
              show (0 : ℝ) ≤ (((b : ℤ) ^ ((bands ν).a (s.band i)) * (M : ℤ) : ℤ) : ℝ)
              push_cast; positivity
            rw [abs_mul, abs_of_nonneg hq0]
            calc (ct.q (s.band i) M : ℝ) * |(t i : ℝ) - t' i| ≤ 2 * X ^ e1 * X ^ η1 :=
                  mul_le_mul (hq _) hd' (abs_nonneg _) (by positivity)
              _ = 2 * X ^ (e1 + η1) := by rw [mul_assoc, ← Real.rpow_add hX0]
              _ ≤ 2 * X ^ (0.91 : ℝ) := by linarith
          · simp; positivity
      _ = N * (2 * X ^ (0.91 : ℝ)) := by simp
      _ ≤ Nmax * (2 * X ^ (0.91 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hN
  have hS3 : |(((ct.Q : ℤ) * (y : ℤ) : ℤ) : ℝ)| ≤ X ^ (0.91 : ℝ) := by
    push_cast
    rw [abs_of_nonneg (by positivity)]
    have hy' : (y : ℝ) ≤ X ^ η1 := (Nat.cast_le.2 hy.le).trans (hR _)
    calc (ct.Q : ℝ) * y ≤ X ^ (0.9 : ℝ) * X ^ η1 :=
          mul_le_mul hQ hy' (Nat.cast_nonneg _) (by positivity)
      _ = X ^ ((0.9 : ℝ) + η1) := by rw [Real.rpow_add hX0]
      _ ≤ _ := hE2
  -- the position
  set n : ℤ := ct.zc s x M u t t' ω + (ct.Q : ℤ) * y with hn
  have hnx : |(n : ℝ) - x| ≤ K * X ^ (0.91 : ℝ) := by
    have e : (n : ℝ) - x = ((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ) +
        ((∑ i : Fin N, (if ω i then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ) +
        (((ct.Q : ℤ) * (y : ℤ) : ℤ) : ℝ) := by
      rw [hn]; unfold Ctx.zc; push_cast; ring
    rw [e]
    calc _ ≤ |((∑ h : Fin ct.H, ct.q h M * (u h : ℤ) : ℤ) : ℝ)| +
          |((∑ i : Fin N, (if ω i then ct.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ)| +
          |(((ct.Q : ℤ) * (y : ℤ) : ℤ) : ℝ)| := abs_add_three _ _ _
      _ ≤ Hmax * (2 * X ^ (0.91 : ℝ)) + Nmax * (2 * X ^ (0.91 : ℝ)) + X ^ (0.91 : ℝ) := by
          linarith
      _ = K * X ^ (0.91 : ℝ) := by rw [hK]; ring
  have hsmall : K * X ^ (0.91 : ℝ) ≤ X / 2 := by
    have h1 := hνa ν hνa'
    have hsplit : X = X ^ (0.91 : ℝ) * X ^ (0.09 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have h91 : 0 ≤ X ^ (0.91 : ℝ) := by positivity
    have : K * X ^ (0.91 : ℝ) * 2 ≤ X ^ (0.91 : ℝ) * X ^ (0.09 : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 h91]
    rw [← hsplit] at this
    linarith
  have hxr : (ct.Xn : ℝ) = X := by show ((b ^ ν : ℕ) : ℝ) = X; push_cast; rfl
  have hx1 : X ≤ (x : ℝ) := by
    have := (Finset.mem_Ico.1 hx).1
    rw [← hxr]; exact_mod_cast this
  have hx2 : (x : ℝ) < 2 * X := by
    have := (Finset.mem_Ico.1 hx).2
    rw [← hxr]; exact_mod_cast this
  have hn1 : X / 2 ≤ (n : ℝ) := by
    have := (abs_le.1 hnx).1; linarith
  have hn2 : (n : ℝ) ≤ 4 * X := by
    have := (abs_le.1 hnx).2; linarith
  constructor
  · apply hr0 n
    have := hνr ν hνr'
    have : r0 ≤ |r0| := le_abs_self _
    linarith
  · have hn0 : 0 ≤ n := by
      have : (0 : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hn4 : n ≤ 4 * (b : ℤ) ^ ν := by
      have : (n : ℝ) ≤ 4 * ((b : ℤ) ^ ν : ℤ) := by push_cast; rw [← hX]; exact hn2
      exact_mod_cast this
    have := hCP ν n hn0 hn4
    exact lt_of_le_of_lt (le_abs_self _) this

/-- §6 end: after all steps of an INT schedule the deleted words of every copy tile `[2A, dν+C_P)`,
so each copy's phase is the low part `Flow`, and the stage quantity with all coordinates outer is
`term`. -/
theorem high_bands_deleted_finish (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ Rp : ℝ[X], ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s → H4.Int.claim_high_bands_deleted_INT (cts ν) s →
          high_bands_deleted_Phi (cts ν) s N N (cts ν).H γ Rp ≤ (C2.term (cts ν)) s γ Rp)) := by
  refine regimeQ_mono (high_bands_deleted_range b hb P hd hlead) ?_
  intro pr hr ν1 bands hbands Nmax
  obtain ⟨ν0, h0⟩ := hr ν1 bands hbands Nmax
  refine ⟨ν0, fun ν hν Rp N hN s _ hsINT => ?_⟩
  apply le_of_eq
  beta_reduce
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hbct : 2 ≤ ct.b := hb
  unfold high_bands_deleted_Phi C2.term
  rw [show (2 * (ct.Xn : ℤ)) = ((2 * ct.Xn : ℕ) : ℤ) by push_cast; ring,
    H4.Int.claim_high_bands_deleted_Ico_cast]
  apply Finset.sum_congr rfl; intro x hx'
  have hx : (x : ℤ) ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn) := by
    rw [Finset.mem_Ico] at hx' ⊢
    exact ⟨by exact_mod_cast hx'.1, by push_cast at hx'; exact_mod_cast hx'.2⟩
  apply Finset.sum_congr rfl; intro M hM
  apply Finset.sum_congr rfl; intro u hu
  apply Finset.sum_congr rfl; intro t ht
  apply Finset.sum_congr rfl; intro t' ht'
  have hlaw : high_bands_deleted_lawK ct s N x M u t t' = (C2.lawW ct) s x M u t t' := by
    unfold high_bands_deleted_lawK C2.lawW
    exact congrArg (HMul.hMul _) (Finset.prod_congr rfl fun i _ => if_pos i.2)
  have hT : H4.Int.claim_high_bands_deleted_T ct ct.H u = {u} := by
    rw [H4.Int.claim_high_bands_deleted_T_eq ct ct.H u hu]
    rw [show (fun h : Fin ct.H => if (h : ℕ) < ct.H then ({u h} : Finset ℕ) else Finset.range (ct.R h))
        = fun h => {u h} from funext fun h => if_pos h.2]
    exact Fintype.piFinset_singleton u
  have hPc : H4.Int.claim_high_bands_deleted_Pc ct ct.H = 1 := by
    unfold H4.Int.claim_high_bands_deleted_Pc
    exact Finset.prod_eq_one fun h _ => if_neg (by have := h.2; omega)
  have hω : (Finset.univ.filter fun ω : Fin N → Bool => ∀ i : Fin N, N ≤ (i : ℕ) → ω i = false)
      = Finset.univ := Finset.filter_true_of_mem fun ω _ i hi => absurd i.2 (by omega)
  have hinner : H4.Int.claim_high_bands_deleted_inner ct s N N ct.H γ Rp x M u t t' =
      ((ct.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range ct.Y,
        ∏ ω : Fin N → Bool, cpow ω (ct.Flow γ Rp (ct.zc s x M u t t' ω + (ct.Q : ℤ) * y)) := by
    rw [H4.Int.claim_high_bands_deleted_inner_eq, hT, Finset.sum_singleton, hPc, one_mul]
    unfold H4.Int.claim_high_bands_deleted_S
    rw [hω]
    push_cast
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun y hy => Finset.prod_congr rfl fun ω _ => ?_)
    have hr := h0 ν hν N hN s x hx M hM u hu t ht t' ht' ω y (Finset.mem_range.1 hy)
    rw [H4.Int.claim_high_bands_deleted_Fd_eq_Flow ct hbct s ω γ Rp _ (hsINT.2.2 ω).1 (hsINT.2.2 ω).2
      hr.1 hr.2]
  rw [hlaw, hinner]
  rfl

/-- §6 ¶4: INT's schedule exists at every large scale, with a step count bounded independently of
`ν` (bounded band count, `≤ 3Δ/(χη_h)` words per band, `2^{#earlier steps}` corners). -/
theorem high_bands_deleted_sched (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∃ N ≤ Nmax, ∃ s : Sched (cts ν).H N, (cts ν).SchedOK s ∧
        H4.Int.claim_high_bands_deleted_INT (cts ν) s)) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  have hm : (0 : ℝ) < m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  refine ⟨0, fun k _ _ => ⟨2 * lam P.natDegree / (m : ℝ) ^ k / 80, by unfold lam; positivity,
    fun η1 hη1 hη1' => ⟨1, one_pos, fun χ hχ hχ1 => ?_⟩⟩⟩
  intro ν1 bands hbands
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  set Δ : ℝ := Dl P.natDegree pr with hΔdef
  have hΔe : Δ = 2 * lam P.natDegree / (m : ℝ) ^ k := rfl
  have hΔ : 0 < Δ := by rw [hΔe]; unfold lam; positivity
  have hηΔ : η1 ≤ Δ / 80 := by rw [hΔe]; exact hη1'.le
  obtain ⟨Hmax, hHmax⟩ := high_bands_deleted_Hbound P hd pr hE.1 ν1 bands hbands
  set cs : ℝ := χ ^ (2 * Hmax + 1) * η1 with hcs
  have hcs0 : 0 < cs := by positivity
  set Kn : ℕ := ⌈3 * Δ / cs⌉₊ with hKn
  refine ⟨H4.Int.claim_high_bands_deleted_Bk Kn Hmax,
    max (max ν1 (max CP 1)) (max ⌈2 / cs⌉₊ (⌈80 / (19 * Δ)⌉₊ + 1)), fun ν hν => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνc : ⌈2 / cs⌉₊ ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνd : ⌈80 / (19 * Δ)⌉₊ + 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  have hH := hHmax ν hν1 hνCP hνone
  have hBOK := hbands ν hν1
  obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hBOK
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hνr : (0 : ℝ) < ν := by exact_mod_cast (by omega : 0 < ν)
  -- word widths
  have hwd_lo : ∀ h : Fin ct.H, cs * ν ≤ ct.wd h := by
    intro h
    show χ ^ (2 * Hmax + 1) * η1 * ν ≤ χ * (χ ^ (2 * (h : ℕ)) * η1) * ν
    have hh : (h : ℕ) ≤ Hmax := by have := h.2; have : ct.H = (bands ν).H := rfl; omega
    have : χ ^ (2 * Hmax + 1) ≤ χ * χ ^ (2 * (h : ℕ)) := by
      rw [pow_succ, mul_comm]
      apply mul_le_mul_of_nonneg_left _ hχ.le
      exact pow_le_of_le_one' hχ.le hχ1.le (by omega)
    have := mul_le_mul_of_nonneg_right this hη1.le
    nlinarith
  have hwd_hi : ∀ h : Fin ct.H, ct.wd h ≤ Δ / 80 * ν := by
    intro h
    show χ * (χ ^ (2 * (h : ℕ)) * η1) * ν ≤ Δ / 80 * ν
    have h1 : χ ^ (2 * (h : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1.le
    have h2 : χ * (χ ^ (2 * (h : ℕ)) * η1) ≤ η1 := by
      have : χ ^ (2 * (h : ℕ)) * η1 ≤ η1 := by nlinarith
      nlinarith
    nlinarith
  have hwd2 : ∀ h : Fin ct.H, 2 ≤ ct.wd h := by
    intro h
    have := hwd_lo h
    have h2 : 2 / cs ≤ ν := (Nat.le_ceil _).trans (by exact_mod_cast hνc)
    have : 2 ≤ cs * ν := by rw [div_le_iff₀ hcs0] at h2; linarith
    linarith
  set ω0 : Fin ct.H → ℕ := fun h => ⌈ct.wd h⌉₊ with hω0
  have hω0lo : ∀ h : Fin ct.H, ct.wd h ≤ ω0 h := fun h => Nat.le_ceil _
  have hω0hi : ∀ h : Fin ct.H, (ω0 h : ℝ) < ct.wd h + 1 := fun h =>
    Nat.ceil_lt_add_one (by linarith [hwd2 h])
  have hω01 : ∀ h : Fin ct.H, 1 ≤ ω0 h := fun h => by
    have := hω0lo h; have := hwd2 h
    exact_mod_cast (show (1 : ℝ) ≤ ω0 h by linarith)
  have hlenlo : ∀ h : Fin ct.H, Δ * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
    fun h => (hlen h h.2).1
  have hfit : ∀ h : Fin ct.H, (bands ν).bot h + ω0 h ≤ (bands ν).top h := by
    intro h
    have h1 := hω0hi h
    have h2 := hwd_hi h
    have h3 := hlenlo h
    have h4 : 80 / (19 * Δ) < ν := by
      have := Nat.le_ceil (80 / (19 * Δ))
      have : ((⌈80 / (19 * Δ)⌉₊ : ℕ) : ℝ) + 1 ≤ ν := by exact_mod_cast hνd
      linarith
    have h5 : 80 < 19 * Δ * ν := by
      rw [div_lt_iff₀ (by positivity)] at h4; linarith
    have : ((bands ν).bot h : ℝ) + ω0 h ≤ (bands ν).top h := by nlinarith
    exact_mod_cast this
  set nW : Fin ct.H → ℕ := fun h => ((bands ν).top h - (bands ν).bot h) / ω0 h with hnW
  have hWd := fun h : Fin ct.H => H4.Int.claim_high_bands_deleted_words ((bands ν).bot h) ((bands ν).top h)
    (ω0 h) (hω01 h) (hfit h)
  have hnWK : ∀ h, nW h ≤ Kn := by
    intro h
    have h1 : nW h * ω0 h ≤ (bands ν).top h - (bands ν).bot h := Nat.div_mul_le_self _ _
    have h2 := (hlen h h.2).2.1
    have h3 : ((bands ν).top h - (bands ν).bot h : ℕ) = ((bands ν).top h : ℝ) - (bands ν).bot h := by
      have := hfit h; push_cast [Nat.cast_sub (by omega : (bands ν).bot h ≤ (bands ν).top h)]; ring
    have h4 : (nW h : ℝ) * ω0 h ≤ 3 * Δ * ν := by
      have : ((nW h * ω0 h : ℕ) : ℝ) ≤ ((((bands ν).top h - (bands ν).bot h : ℕ)) : ℝ) := by
        exact_mod_cast h1
      push_cast at this; rw [h3] at this; linarith
    have h5 : cs * ν ≤ ω0 h := (hwd_lo h).trans (hω0lo h)
    have h6 : (nW h : ℝ) * (cs * ν) ≤ 3 * Δ * ν :=
      le_trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)) h4
    have h7 : (nW h : ℝ) ≤ 3 * Δ / cs := by
      rw [le_div_iff₀ hcs0]; nlinarith
    exact_mod_cast h7.trans (Nat.le_ceil _)
  set st := H4.Int.claim_high_bands_deleted_stg nW ct.H with hst
  obtain ⟨J1, J2, J3, J4, J5⟩ := H4.Int.claim_high_bands_deleted_Inv_stg nW ct.H le_rfl
  have hN : st.S ≤ H4.Int.claim_high_bands_deleted_Bk Kn Hmax :=
    (H4.Int.claim_high_bands_deleted_stg_S nW Kn hnWK ct.H).trans (H4.Int.claim_high_bands_deleted_Bk_mono Kn hH)
  set sch : Sched ct.H st.S := ⟨st.band,
    fun i => H4.Int.claim_high_bands_deleted_wlo ((bands ν).bot (st.band i)) (ω0 (st.band i)) (st.word i),
    fun i => H4.Int.claim_high_bands_deleted_whi ((bands ν).bot (st.band i)) ((bands ν).top (st.band i))
      (ω0 (st.band i)) (st.word i), st.corner⟩ with hsch
  have hwp : ∀ i : Fin st.S, (bands ν).bot (st.band i) ≤ sch.lo i ∧ sch.lo i + ω0 (st.band i) ≤ sch.hi i ∧
      sch.hi i < sch.lo i + 2 * ω0 (st.band i) ∧ sch.hi i ≤ (bands ν).top (st.band i) :=
    fun i => (hWd (st.band i)).2.1 (st.word i) (J4 i)
  refine ⟨st.S, hN, sch, ?_, ?_⟩
  · intro i
    obtain ⟨w1, w2, w3, w4⟩ := hwp i
    refine ⟨w1, by have := hω01 (st.band i); omega, w4, ?_, fun j hj => J3 i j hj⟩
    have : ((sch.lo i + ω0 (st.band i) : ℕ) : ℝ) ≤ sch.hi i := by exact_mod_cast w2
    push_cast at this
    have := hω0lo (st.band i)
    show ct.wd (st.band i) ≤ (sch.hi i : ℝ) - sch.lo i
    linarith
  · refine ⟨J2, ?_, ?_⟩
    · intro i
      obtain ⟨w1, w2, w3, w4⟩ := hwp i
      have h1 : (sch.hi i : ℝ) < sch.lo i + 2 * ω0 (st.band i) := by exact_mod_cast w3
      have h2 := hω0hi (st.band i)
      have h3 := hwd2 (st.band i)
      show (sch.hi i : ℝ) - sch.lo i ≤ 3 * ct.wd (st.band i)
      linarith
    · intro ω
      have hmemd : ∀ w, w ∈ H4.Int.claim_high_bands_deleted_dels ct sch st.S ω ↔
          ∃ i : Fin st.S, H4.Int.claim_high_bands_deleted_actsS st i ω ∧ (sch.lo i, sch.hi i) = w := by
        intro w
        unfold H4.Int.claim_high_bands_deleted_dels
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, ⟨_, ha⟩, rfl⟩; exact ⟨i, ha, rfl⟩
        · rintro ⟨i, ha, rfl⟩; exact ⟨i, ⟨i.2, ha⟩, rfl⟩
      constructor
      · intro w hw
        obtain ⟨i, _, rfl⟩ := (hmemd w).1 hw
        obtain ⟨w1, w2, w3, w4⟩ := hwp i
        have hb := H4.Int.claim_high_bands_deleted_bot_ge P pr ν (bands ν) ⟨hH1, hbot, htop, hcont, hlen⟩
          (st.band i) (st.band i).2
        have ht := H4.Int.claim_high_bands_deleted_top_le P pr ν (bands ν) ⟨hH1, hbot, htop, hcont, hlen⟩
          (st.band i) (st.band i).2
        have := hω01 (st.band i)
        exact ⟨by show 2 * Aex ν ≤ _; omega, by omega, by show _ ≤ P.natDegree * ν + pr.CP; omega⟩
      · intro mm hm1 hm2
        obtain ⟨hb, ⟨hbH, hb1, hb2⟩, hbu⟩ := H4.Int.claim_high_bands_deleted_bands_tile P pr ν (bands ν)
          ⟨hH1, hbot, htop, hcont, hlen⟩ mm hm1 hm2
        set hbF : Fin ct.H := ⟨hb, hbH⟩ with hhbF
        obtain ⟨wi, ⟨hwi, hwi1, hwi2⟩, hwiu⟩ := (hWd hbF).2.2 mm hb1 hb2
        obtain ⟨i, hact, hbi, hwdi⟩ := J5 ω hbF (by have := hbF.2; exact this) wi hwi
        refine ⟨(sch.lo i, sch.hi i), ⟨(hmemd _).2 ⟨i, hact, rfl⟩, ?_, ?_⟩, ?_⟩
        · show H4.Int.claim_high_bands_deleted_wlo _ _ (st.word i) ≤ mm
          rw [hbi, hwdi]; exact hwi1
        · show mm < H4.Int.claim_high_bands_deleted_whi _ _ _ (st.word i)
          rw [hbi, hwdi]; exact hwi2
        · rintro w' ⟨hw', hw'1, hw'2⟩
          obtain ⟨i', _, rfl⟩ := (hmemd w').1 hw'
          obtain ⟨v1, v2, v3, v4⟩ := hwp i'
          have hband' : (st.band i' : ℕ) = hb := hbu (st.band i') ⟨(st.band i').2,
            le_trans v1 hw'1, lt_of_lt_of_le hw'2 v4⟩
          have hbF' : st.band i' = hbF := Fin.ext hband'
          have hword' : st.word i' = wi := by
            refine hwiu (st.word i') ⟨?_, ?_, ?_⟩
            · have := J4 i'; rw [hbF'] at this; exact this
            · have : sch.lo i' ≤ mm := hw'1
              simp only [hsch] at this; rw [hbF'] at this; exact this
            · have : mm < sch.hi i' := hw'2
              simp only [hsch] at this; rw [hbF'] at this; exact this
          show (sch.lo i', sch.hi i') = (sch.lo i, sch.hi i)
          simp only [hsch]
          rw [hbF', hword', hbi, hwdi]

/-! ## Assembly -/

theorem high_bands_deleted_proof (hQ : high_bands_deleted_Hyps) (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : P.natDegree = 2)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    RegimeQ b P (fun pr => ForBands b P pr (fun cts => ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ,
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν → ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
          ∃ N ≤ Nmax, ∃ s : Sched (cts ν).H N, (cts ν).SchedOK s ∧
            ((C2.model (cts ν)) γ Rp a a') ^ p
              ≤ C * (C2.term (cts ν)) s γ Rp + C * ((b : ℝ) ^ ν) ^ (-c))) := by
  have H := regimeQ_and (high_bands_deleted_sched b hb P hd hlead)
    (regimeQ_and (high_bands_deleted_basics hQ b hb P hd hlead γ)
    (regimeQ_and (high_bands_deleted_cauchy hQ b hb P hd hlead γ)
    (regimeQ_and (high_bands_deleted_cancel hQ b hb P hd hlead γ)
      (high_bands_deleted_finish b hb P hd hlead γ))))
  refine regimeQ_mono H ?_
  intro pr ⟨hS, hBa, hCa, hCn, hF⟩ ν1 bands hbands
  set cts : ℕ → Ctx := fun ν => ⟨b, P, pr, ν, bands ν⟩ with hcts
  obtain ⟨Nmax, νS, hSν⟩ := hS ν1 bands hbands
  obtain ⟨νB, hBν⟩ := hBa ν1 bands hbands
  obtain ⟨C3, hC3, c3, hc3, ν3, h3⟩ := hCa ν1 bands hbands Nmax
  obtain ⟨C4, hC4, c4, hc4, ν4, h4⟩ := hCn ν1 bands hbands Nmax
  obtain ⟨νF, hFν⟩ := hF ν1 bands hbands Nmax
  set Cs : ℝ := C3 * (1 + C4) with hCs
  have hCs1 : 1 ≤ Cs := by nlinarith
  set c : ℝ := min c3 c4 with hc
  have hc0 : 0 < c := lt_min hc3 hc4
  set GG : ℝ := H4.Int.claim_high_bands_deleted_G Cs Nmax with hGG
  have hGG1 : 1 ≤ GG := H4.Int.claim_high_bands_deleted_G_one_le Cs hCs1 Nmax
  refine ⟨2 ^ Nmax, Nat.one_le_two_pow, Nmax, c, hc0, 2 ^ (2 ^ Nmax) * GG, by positivity,
    max νS (max νB (max ν3 (max ν4 νF))), ?_⟩
  intro ν hν a a' ha ha' Rp _hRp
  have hνS : νS ≤ ν := le_trans (le_max_left _ _) hν
  have hνB : νB ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν3 : ν3 ≤ ν := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hν4 : ν4 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hν
  have hνF : νF ≤ ν := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hν
  obtain ⟨N, hN, s, hsOK, hsINT⟩ := hSν ν hνS
  obtain ⟨hZ, hR, hG, hY, _, hmod⟩ := hBν ν hνB
  refine ⟨N, hN, s, hsOK, ?_⟩
  -- the scale
  have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  set E : ℝ := ((b : ℝ) ^ ν) ^ (-c) with hE
  have hE0 : 0 ≤ E := Real.rpow_nonneg (by positivity) _
  have hE1 : E ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb1 (by linarith)
  have hE3 : ((b : ℝ) ^ ν) ^ (-c3) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_left _ _)
  have hE4 : ((b : ℝ) ^ ν) ^ (-c4) ≤ E :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by simp only [neg_le_neg_iff]; exact min_le_right _ _)
  -- the stage sequence
  set Φ : ℕ → ℝ := fun k => high_bands_deleted_Phi (cts ν) s k k
    (H4.Int.claim_high_bands_deleted_hc (cts ν) s k) γ Rp with hΦ
  have hΦ0 : ∀ k, 0 ≤ Φ k := fun k => high_bands_deleted_Phi_nonneg _ hZ s _ _ _ γ Rp
  have hstep : ∀ k < N, Φ k ^ 2 ≤ Cs * (Φ (k + 1) + E) := by
    intro k hk
    have e3 := h3 ν hν3 Rp N hN s hsOK hsINT k hk
    have e4 := h4 ν hν4 Rp N hN s hsOK hsINT k hk
    have hmono : high_bands_deleted_Phi (cts ν) s (k + 1) (k + 1)
        (H4.Int.claim_high_bands_deleted_hc (cts ν) s k) γ Rp ≤ Φ (k + 1) := by
      apply high_bands_deleted_mono (cts ν) hZ hR hY s _ _ _ _ γ Rp
      · unfold H4.Int.claim_high_bands_deleted_hc
        rw [dif_pos hk]
        by_cases hk1 : k + 1 < N
        · rw [dif_pos hk1]
          exact hsINT.1 _ _ (Fin.mk_le_mk.2 (by omega))
        · rw [dif_neg hk1]; exact le_of_lt (s.band ⟨k, hk⟩).2
      · intro i hi
        unfold H4.Int.claim_high_bands_deleted_hc
        rw [dif_pos hk]
        exact hsINT.1 _ _ (Fin.mk_le_mk.2 (by omega))
    have hC4E : C4 * ((b : ℝ) ^ ν) ^ (-c4) ≤ C4 * E := mul_le_mul_of_nonneg_left hE4 hC4
    have hC3E : C3 * ((b : ℝ) ^ ν) ^ (-c3) ≤ C3 * E :=
      mul_le_mul_of_nonneg_left hE3 (by linarith)
    have hΦk1 := hΦ0 (k + 1)
    calc Φ k ^ 2 ≤ C3 * high_bands_deleted_Phi (cts ν) s (k + 1) k
            (H4.Int.claim_high_bands_deleted_hc (cts ν) s k) γ Rp + C3 * ((b : ℝ) ^ ν) ^ (-c3) := e3
      _ ≤ C3 * (Φ (k + 1) + C4 * E) + C3 * E := by
          have := mul_le_mul_of_nonneg_left (e4.trans (add_le_add hmono le_rfl))
            (by linarith : (0 : ℝ) ≤ C3)
          nlinarith
      _ ≤ Cs * (Φ (k + 1) + E) := by
          rw [hCs]; nlinarith [mul_nonneg hC4 hΦk1, mul_nonneg (by linarith : (0:ℝ) ≤ C3) hΦk1]
  have hit := H4.Int.claim_high_bands_deleted_iter Φ Cs E hCs1 hE0 hE1 hΦ0 N hstep N 0 (by omega)
  -- start and finish
  have hstart : (C2.model (cts ν)) γ Rp a a' ≤ Φ 0 := by
    refine (high_bands_deleted_start (cts ν) (show 1 ≤ b by omega) hZ hR hG s γ Rp a a' ha ha').trans ?_
    exact high_bands_deleted_mono (cts ν) hZ hR hY s 0 0 0 _ γ Rp (Nat.zero_le _)
      (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hfin : Φ N ≤ (C2.term (cts ν)) s γ Rp := by
    have := hFν ν hνF Rp N hN s hsOK hsINT
    simp only [hΦ, H4.Int.claim_high_bands_deleted_hc, lt_irrefl, dif_neg, not_false_eq_true]
    exact this
  have hlift := H4.Int.claim_high_bands_deleted_lift _ _ (hmod a a' Rp).1 (hmod a a' Rp).2 hstart N Nmax hN
  have hGN : H4.Int.claim_high_bands_deleted_G Cs N ≤ GG := H4.Int.claim_high_bands_deleted_G_mono Cs hCs1 hN
  simp only [zero_add] at hit
  have hterm0 : 0 ≤ (C2.term (cts ν)) s γ Rp := (hΦ0 N).trans hfin
  calc (C2.model (cts ν)) γ Rp a a' ^ 2 ^ Nmax ≤ 2 ^ (2 ^ Nmax) * Φ 0 ^ (2 ^ N) := hlift
    _ ≤ 2 ^ (2 ^ Nmax) * (H4.Int.claim_high_bands_deleted_G Cs N * (Φ N + E)) :=
        mul_le_mul_of_nonneg_left hit (by positivity)
    _ ≤ 2 ^ (2 ^ Nmax) * (GG * ((C2.term (cts ν)) s γ Rp + E)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hGN (add_le_add hfin le_rfl) (add_nonneg (hΦ0 N) hE0) (by linarith)
    _ = 2 ^ (2 ^ Nmax) * GG * (C2.term (cts ν)) s γ Rp + 2 ^ (2 ^ Nmax) * GG * E := by ring

theorem claimQ_high_bands_deleted_of (heq4 : claimQ_eq4) (hmass : claimQ_mass)
    (hcs : claimQ_cauchy_step) (hguard : claimQ_guard) : claimQ_high_bands_deleted := by
  intro b hb P hd hlead γ hγ D
  exact high_bands_deleted_proof ⟨heq4, hmass, hcs, hguard⟩ b hb P hd hlead γ hγ D

end

end H4.IntQ
