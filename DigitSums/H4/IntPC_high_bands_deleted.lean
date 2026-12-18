import Mathlib
import DigitSums.H4.IntPairSkeleton

/-!
# `claimP_high_bands_deleted` (PR l.38–48, INT §6 for the pair, `d ≥ 3`)

Adapted from `IntC_claim_high_bands_deleted.lean` (`H4.Int.claim_high_bands_deleted_*`).
At a fixed pair `(k₁, k₂)` the INT §6 argument runs verbatim on the structure
`claimP_high_bands_deleted_Q` (an INT `Ctx` = the label-independent base context, plus the two
label polynomials `Pl i = P(k_i ·)`, the `(x, M)` weight `wt = jw(·,·,k₁,k₂)`, the upper edge
`tp = ⌈d(1+t)ν⌉ + C_P` and the step labels `lb`).  Steps carry a label: the draw law of a step is
the law (8) of its label (`lc`), the deleted word is a word of its label polynomial, and the phase
is `e(γ s_b(P(k₁n)) - γ s_b(P(k₂n)) + R(n))` with the deleted words subtracted with sign `±`.
Degree-independent INT lemmas are called by name from `H4.Int`; the lemmas mentioning the changed
objects are copied with prefix `claimP_high_bands_deleted_`.  The Cauchy step is taken at fixed
`(k₁, k₂)` (inside the absolute value) and then combined over the pair by Cauchy–Schwarz with the
total pair mass `≤ 2` (Jensen over the pair law).

Result: `claimP_high_bands_deleted_holds (h_mass : claimP_mass) (h_guard : claimP_guard)
(h_cauchy_step : claimP_cauchy_step) : claimP_high_bands_deleted`, fully proved;
`#print axioms` gives `propext, Classical.choice, Quot.sound`.  The pair schedule takes every
word of every band twice (once per label) at every formal corner of earlier bands (INT's
`claim_high_bands_deleted_stg` with doubled word counts); stability, eq4/eq5/eq6 and sampling are
not needed (as in INT, the translations of §6 are inside the uniform coordinates).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace H4.IntP

open H4.Int

noncomputable section

/-- an INT context plus the pair data at a fixed pair `(k₁, k₂)`. -/
structure claimP_high_bands_deleted_Q extends Ctx where
  Pl : Bool → ℤ[X]
  wt : ℤ → ℕ → ℝ
  tp : ℕ
  lb : ℕ → Bool

local notation "QQ" => claimP_high_bands_deleted_Q

instance claimP_high_bands_deleted_coe : Coe claimP_high_bands_deleted_Q Ctx :=
  ⟨claimP_high_bands_deleted_Q.toCtx⟩

namespace claimP_high_bands_deleted_Q

variable (ct : claimP_high_bands_deleted_Q)

/-- the INT context of label `i` (its draw law (8)). -/
def lc (i : Bool) : Ctx := ⟨ct.b, ct.Pl i, ct.pr, ct.ν, ct.bd⟩

/-- the pair phase. -/
def Fq (γ : ℝ) (Rp : ℝ[X]) (n : ℤ) : ℂ :=
  Spec.e (γ * (Spec.sb ct.b ((ct.Pl false).eval n) : ℝ)
    - γ * (Spec.sb ct.b ((ct.Pl true).eval n) : ℝ) + Rp.eval (n : ℝ))

/-- its low part. -/
def Flq (γ : ℝ) (Rp : ℝ[X]) (n : ℤ) : ℂ :=
  Spec.e (γ * (Spec.sb ct.b ((ct.Pl false).eval n % (ct.b : ℤ) ^ (2 * ct.A)) : ℝ)
    - γ * (Spec.sb ct.b ((ct.Pl true).eval n % (ct.b : ℤ) ^ (2 * ct.A)) : ℝ) + Rp.eval (n : ℝ))

end claimP_high_bands_deleted_Q

/-- sign of a label in the phase. -/
def claimP_high_bands_deleted_sg (i : Bool) : ℝ := if i then -1 else 1

/-- the words deleted from copy `ω` by the first `kd` steps (with their labels). -/
def claimP_high_bands_deleted_dels (ct : QQ) {N : ℕ} (s : Sched ct.H N) (kd : ℕ)
    (ω : Fin N → Bool) : Finset (Bool × ℕ × ℕ) :=
  (Finset.univ.filter fun i : Fin N => (i : ℕ) < kd ∧
      claim_high_bands_deleted_acts (ct : Ctx) s i ω).image
    fun i : Fin N => (ct.lb (i : ℕ), s.lo i, s.hi i)

/-- the phase of copy `ω` after the deletions of the first `kd` steps. -/
def claimP_high_bands_deleted_Fd (ct : QQ) {N : ℕ} (s : Sched ct.H N) (kd : ℕ)
    (ω : Fin N → Bool) (γ : ℝ) (Rp : ℝ[X]) (n : ℤ) : ℂ :=
  ct.Fq γ Rp n * Spec.e (-(γ * ∑ w ∈ claimP_high_bands_deleted_dels ct s kd ω,
    claimP_high_bands_deleted_sg w.1 * (Spec.sb ct.b (H4.word ct.b w.2.1 w.2.2 ((ct.Pl w.1).eval n)) : ℝ)))

/-- the law after `k` steps (draws of step `i` from the law (8) of its label). -/
def claimP_high_bands_deleted_lawK (ct : QQ) {N : ℕ} (s : Sched ct.H N) (k : ℕ) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  ct.wt x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
    ∏ i : Fin N, (if (i : ℕ) < k then
        (ct.lc (ct.lb i)).dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t i) *
          (ct.lc (ct.lb i)).dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t' i)
      else if t i = 0 ∧ t' i = 0 then 1 else 0)

/-- the pair schedule: sorted bands, word widths `≤ 3w_h`, and for every copy and every label the
words of that label acting on the copy tile `[2A, tp)`. -/
def claimP_high_bands_deleted_INT (ct : QQ) {N : ℕ} (s : Sched ct.H N) : Prop :=
  (∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) ∧
  (∀ i : Fin N, (s.hi i : ℝ) - s.lo i ≤ 3 * ct.wd (s.band i)) ∧
  ∀ ω : Fin N → Bool,
    (∀ w ∈ claimP_high_bands_deleted_dels ct s N ω,
      2 * ct.A ≤ w.2.1 ∧ w.2.1 < w.2.2 ∧ w.2.2 ≤ ct.tp) ∧
    ∀ i : Bool, ∀ m : ℕ, 2 * ct.A ≤ m → m < ct.tp →
      ∃! w : Bool × ℕ × ℕ, w ∈ claimP_high_bands_deleted_dels ct s N ω ∧ w.1 = i ∧
        w.2.1 ≤ m ∧ m < w.2.2

/-- the inner rectangular mean over `u_h` (`h ≥ hc`) and `y` of the product over the `2^k` copies. -/
def claimP_high_bands_deleted_inner (ct : QQ) {N : ℕ} (s : Sched ct.H N) (k kd hc : ℕ) (γ : ℝ)
    (Rp : ℝ[X]) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℂ :=
  ((∏ h : Fin ct.H, (if hc ≤ (h : ℕ) then (ct.R h : ℂ) else 1)) * (ct.Y : ℂ))⁻¹ *
    ∑ u' ∈ ct.ubox.filter (fun u' => ∀ h : Fin ct.H, (h : ℕ) < hc → u' h = u h),
      ∑ y ∈ Finset.range ct.Y,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin N → Bool => ∀ i : Fin N, k ≤ (i : ℕ) → ω i = false),
          cpow ω (claimP_high_bands_deleted_Fd ct s kd ω γ Rp (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y))

/-- the stage quantity: law-average of the absolute inner mean (`x ∈ [X, 2X)`). -/
def claimP_high_bands_deleted_Phi (ct : QQ) {N : ℕ} (s : Sched ct.H N) (k kd hc : ℕ) (γ : ℝ)
    (Rp : ℝ[X]) : ℝ :=
  ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.b * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
    ∑ t' ∈ ct.tbox s, claimP_high_bands_deleted_lawK ct s k x M u t t' *
      ‖claimP_high_bands_deleted_inner ct s k kd hc γ Rp x M u t t'‖

/-- the current band before step `k` (`H` after the last step). -/
def claimP_high_bands_deleted_hc (ct : QQ) {N : ℕ} (s : Sched ct.H N) (k : ℕ) : ℕ :=
  if h : k < N then (s.band ⟨k, h⟩ : ℕ) else ct.H

theorem claimP_high_bands_deleted_lawK_nonneg (ct : QQ) (hZ : ∀ x M, 0 ≤ ct.wt x M) {N : ℕ}
    (s : Sched ct.H N) (k : ℕ) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    0 ≤ claimP_high_bands_deleted_lawK ct s k x M u t t' := by
  unfold claimP_high_bands_deleted_lawK
  refine mul_nonneg (mul_nonneg (hZ x M)
    (Finset.prod_nonneg fun h _ => inv_nonneg.2 (Nat.cast_nonneg _))) ?_
  apply Finset.prod_nonneg; intro i _
  split_ifs
  · exact mul_nonneg (claim_high_bands_deleted_dlaw_nonneg _ _ _ _ _ _)
      (claim_high_bands_deleted_dlaw_nonneg _ _ _ _ _ _)
  · exact zero_le_one
  · exact le_rfl

theorem claimP_high_bands_deleted_Phi_nonneg (ct : QQ) (hZ : ∀ x M, 0 ≤ ct.wt x M) {N : ℕ}
    (s : Sched ct.H N) (k kd hc : ℕ) (γ : ℝ) (Rp : ℝ[X]) :
    0 ≤ claimP_high_bands_deleted_Phi ct s k kd hc γ Rp := by
  unfold claimP_high_bands_deleted_Phi
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
      mul_nonneg (claimP_high_bands_deleted_lawK_nonneg ct hZ s k x M u t t') (norm_nonneg _)

/-- the pair model at a fixed pair (`wt` = joint weight of the pair). -/
def claimP_high_bands_deleted_model (ct : QQ) (γ : ℝ) (Rp : ℝ[X]) (a a' : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (4 * ct.b * ct.Xn), ∑ M ∈ ct.Mset,
    ct.wt x M * (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a' then 1 else 0) *
      ‖((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
        ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, ct.Fq γ Rp (ct.pos x M u y)‖

/-- §6 ¶2 (start): the model average is at most the stage-`0` quantity with every coordinate
inner (for `x` retained inside `I ⊆ [X, 2X)`, the inner means coincide; `u, t` sums normalize). -/
theorem claimP_high_bands_deleted_start (ct : QQ) (hb : 1 ≤ ct.b) (hZ : ∀ x M, 0 ≤ ct.wt x M)
    (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (s : Sched ct.H N) (γ : ℝ) (Rp : ℝ[X]) (a a' : ℕ)
    (ha : ct.Xn ≤ a) (ha' : a' ≤ 2 * ct.b * ct.Xn) :
    claimP_high_bands_deleted_model ct γ Rp a a' ≤ claimP_high_bands_deleted_Phi ct s 0 0 0 γ Rp := by
  set I : ℤ → ℕ → ℂ := fun x M => ((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
    ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, ct.Fq γ Rp (ct.pos x M u y) with hI
  set g : ℤ → ℝ := fun x => ∑ M ∈ ct.Mset, ct.wt x M * ‖I x M‖ with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun M _ =>
    mul_nonneg (hZ x M) (norm_nonneg _)
  -- the stage-0 quantity
  have hin : ∀ x M u t t', claimP_high_bands_deleted_inner ct s 0 0 0 γ Rp x M u t t' = I x M := by
    intro x M u t t'
    have hω : (Finset.univ.filter fun ω : Fin N → Bool => ∀ i : Fin N, 0 ≤ (i : ℕ) → ω i = false)
        = {fun _ => false} := by
      ext ω; simp [funext_iff]
    have hu : ct.ubox.filter (fun u' => ∀ h : Fin ct.H, (h : ℕ) < 0 → u' h = u h) = ct.ubox := by
      apply Finset.filter_true_of_mem; intro u' _ h hh; exact absurd hh (Nat.not_lt_zero _)
    have hdel : ∀ ω, claimP_high_bands_deleted_dels ct s 0 ω = ∅ := by
      intro ω; unfold claimP_high_bands_deleted_dels; simp
    have hcp : ∀ z : ℂ, cpow (fun _ : Fin N => false) z = z := by
      intro z; unfold cpow; simp
    have hprod : (∏ h : Fin ct.H, (if 0 ≤ (h : ℕ) then (ct.R h : ℂ) else 1))
        = ∏ h : Fin ct.H, (ct.R h : ℂ) :=
      Finset.prod_congr rfl fun h _ => if_pos (Nat.zero_le _)
    have he0 : Spec.e 0 = 1 := by simp [Spec.e]
    unfold claimP_high_bands_deleted_inner
    rw [hω, hu, hprod, hI]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u' _ =>
      Finset.sum_congr rfl fun y _ => ?_)
    rw [Finset.prod_singleton, hcp]
    unfold claimP_high_bands_deleted_Fd
    rw [hdel, Finset.sum_empty, mul_zero, neg_zero, he0, mul_one]
    refine congrArg (ct.Fq γ Rp) ?_
    unfold Ctx.zc Ctx.pos
    simp
  have hlaw : ∀ x M u (t t' : Fin N → ℕ), claimP_high_bands_deleted_lawK ct s 0 x M u t t' =
      ct.wt x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * (if t = 0 ∧ t' = 0 then 1 else 0) := by
    intro x M u t t'
    unfold claimP_high_bands_deleted_lawK
    simp only [Nat.not_lt_zero, if_false]
    rw [Fintype.prod_boole]
    congr 2
    simp [funext_iff, forall_and]
  have h0t : (0 : Fin N → ℕ) ∈ ct.tbox s := by
    unfold Ctx.tbox; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  have hRne : (∏ h : Fin ct.H, (ct.R h : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun h _ => by have := hR h; positivity
  have hPhi : claimP_high_bands_deleted_Phi ct s 0 0 0 γ Rp
      = ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.b * ct.Xn), g x := by
    unfold claimP_high_bands_deleted_Phi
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
        ct.wt x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) *
          ‖I x M‖ = ct.wt x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ‖I x M‖ := by
      intro u
      have := hts (ct.wt x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ‖I x M‖)
      rw [← this]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
      ring
    rw [Finset.sum_congr rfl fun u _ => hts' u, Finset.sum_const, nsmul_eq_mul,
      claim_high_bands_deleted_card_ubox, Finset.prod_inv_distrib]
    field_simp
  rw [hPhi]
  -- the model side
  have hXr : ct.Xr = (ct.Xn : ℝ) := by unfold Ctx.Xr Ctx.Xn; push_cast; rfl
  have hX95 : 0 < ct.Xr ^ (0.95 : ℝ) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (claim_high_bands_deleted_Xr_one_le ct hb)) _
  set S := (Finset.range (4 * ct.b * ct.Xn)).filter (fun x : ℕ => ct.Xn ≤ x ∧ x < 2 * ct.b * ct.Xn) with hS
  have h1 : claimP_high_bands_deleted_model ct γ Rp a a' ≤ ∑ x ∈ S, g x := by
    unfold claimP_high_bands_deleted_model
    rw [hS, Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs with hc hx
    · simp only [hg, hI]
      refine Finset.sum_le_sum fun M _ => ?_
      rw [mul_one]
    · exfalso; apply hx
      obtain ⟨hc1, hc2⟩ := hc
      have ha1 : (ct.Xn : ℝ) ≤ a := by exact_mod_cast ha
      have ha2 : (a' : ℝ) ≤ 2 * ct.b * ct.Xn := by exact_mod_cast ha'
      constructor
      · have : (ct.Xn : ℝ) ≤ x := by linarith
        exact_mod_cast this
      · have : (x : ℝ) < 2 * ct.b * ct.Xn := by linarith
        exact_mod_cast this
    · simp only [mul_zero, zero_mul, Finset.sum_const_zero]; exact hg0 _
    · simp
  have h2 : ∑ x ∈ S, g x = ∑ z ∈ S.image (fun x : ℕ => (x : ℤ)), g z :=
    (Finset.sum_image fun x _ y _ hxy => by exact_mod_cast hxy).symm
  have h3 : S.image (fun x : ℕ => (x : ℤ)) ⊆ Finset.Ico (ct.Xn : ℤ) (2 * ct.b * ct.Xn) := by
    intro z hz
    simp only [Finset.mem_image, hS, Finset.mem_filter, Finset.mem_range] at hz
    obtain ⟨x, ⟨_, hx1, hx2⟩, rfl⟩ := hz
    simp only [Finset.mem_Ico]; constructor
    · exact_mod_cast hx1
    · exact_mod_cast hx2
  rw [h2] at h1
  exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg h3 fun z _ _ => hg0 z)

/-- the copy sum at a full coordinate vector. -/
def claimP_high_bands_deleted_S (ct : QQ) {N : ℕ} (s : Sched ct.H N) (k kd : ℕ) (γ : ℝ)
    (Rp : ℝ[X]) (x : ℤ) (M : ℕ) (t t' : Fin N → ℕ) (u' : Fin ct.H → ℕ) : ℂ :=
  ∑ y ∈ Finset.range ct.Y,
    ∏ ω ∈ Finset.univ.filter (fun ω : Fin N → Bool => ∀ i : Fin N, k ≤ (i : ℕ) → ω i = false),
      cpow ω (claimP_high_bands_deleted_Fd ct s kd ω γ Rp (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y))

theorem claimP_high_bands_deleted_inner_eq (ct : QQ) {N : ℕ} (s : Sched ct.H N)
    (k kd hc : ℕ) (γ : ℝ) (Rp : ℝ[X]) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    claimP_high_bands_deleted_inner ct s k kd hc γ Rp x M u t t' =
      (((claim_high_bands_deleted_Pc ct hc * ct.Y : ℝ) : ℂ))⁻¹ *
        ∑ u' ∈ claim_high_bands_deleted_T ct hc u, claimP_high_bands_deleted_S ct s k kd γ Rp x M t t' u' := by
  unfold claimP_high_bands_deleted_inner claim_high_bands_deleted_Pc claim_high_bands_deleted_T
    claimP_high_bands_deleted_S
  congr 2
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun h _ => ?_
  split_ifs <;> simp

/-- the inner mean at `hc` is the average over `T_hc(u)` of the inner means at `hc' ≥ hc`. -/
theorem claimP_high_bands_deleted_inner_avg (ct : QQ) (hR : ∀ h, 1 ≤ ct.R h) (hY : 1 ≤ ct.Y)
    {N : ℕ} (s : Sched ct.H N) (k kd hc hc' : ℕ) (γ : ℝ) (Rp : ℝ[X]) (hle : hc ≤ hc')
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (hu : u ∈ ct.ubox) (t t' : Fin N → ℕ) :
    claimP_high_bands_deleted_inner ct s k kd hc γ Rp x M u t t' =
      ((claim_high_bands_deleted_Pc ct hc : ℝ) : ℂ)⁻¹ *
        ∑ v ∈ claim_high_bands_deleted_T ct hc u,
          claimP_high_bands_deleted_inner ct s k kd hc' γ Rp x M v t t' := by
  set Sf := claimP_high_bands_deleted_S ct s k kd γ Rp x M t t' with hSf
  simp only [claimP_high_bands_deleted_inner_eq]
  rw [← Finset.mul_sum]
  have hswap : ∑ v ∈ claim_high_bands_deleted_T ct hc u, ∑ u' ∈ claim_high_bands_deleted_T ct hc' v, Sf u'
      = ∑ u' ∈ claim_high_bands_deleted_T ct hc u, ∑ v ∈ claim_high_bands_deleted_T ct hc' u', Sf u' := by
    refine Finset.sum_comm' fun v u' => ?_
    simp only [claim_high_bands_deleted_T_mem]
    constructor
    · rintro ⟨⟨hv, hvu⟩, hu', hu'v⟩
      refine ⟨⟨hv, fun h hh => (hu'v h hh).symm⟩, hu', fun h hh => ?_⟩
      rw [hu'v h (by omega), hvu h hh]
    · rintro ⟨⟨hv, hvu'⟩, hu', hu'u⟩
      refine ⟨⟨hv, fun h hh => ?_⟩, hu', fun h hh => (hvu' h hh).symm⟩
      rw [hvu' h (by omega), hu'u h hh]
  rw [hswap]
  have hcnt : ∀ u' ∈ claim_high_bands_deleted_T ct hc u,
      ∑ v ∈ claim_high_bands_deleted_T ct hc' u', Sf u'
        = ((claim_high_bands_deleted_Pc ct hc' : ℝ) : ℂ) * Sf u' := by
    intro u' hu'
    rw [Finset.sum_const, nsmul_eq_mul]
    have hu'b : u' ∈ ct.ubox := ((claim_high_bands_deleted_T_mem ct hc u u').1 hu').1
    rw [← claim_high_bands_deleted_T_card ct hc' u' hu'b]
    push_cast; rfl
  rw [Finset.sum_congr rfl hcnt, ← Finset.mul_sum]
  have hP := claim_high_bands_deleted_Pc_pos ct hR hc
  have hP' := claim_high_bands_deleted_Pc_pos ct hR hc'
  have hYp : (0 : ℝ) < ct.Y := by exact_mod_cast hY
  push_cast
  have h1 : ((claim_high_bands_deleted_Pc ct hc : ℂ)) ≠ 0 := by exact_mod_cast hP.ne'
  have h2 : ((claim_high_bands_deleted_Pc ct hc' : ℂ)) ≠ 0 := by exact_mod_cast hP'.ne'
  have h3 : ((ct.Y : ℂ)) ≠ 0 := by exact_mod_cast hYp.ne'
  field_simp
  rfl

/-- the stage law reads only coordinates below `hc` when every step taken lies in a band `≤ hc`. -/
theorem claimP_high_bands_deleted_lawK_agree (ct : QQ) {N : ℕ} (s : Sched ct.H N) (k hc : ℕ)
    (hband : ∀ i : Fin N, (i : ℕ) < k → (s.band i : ℕ) ≤ hc) (x : ℤ) (M : ℕ)
    (u v : Fin ct.H → ℕ) (huv : ∀ h : Fin ct.H, (h : ℕ) < hc → v h = u h) (t t' : Fin N → ℕ) :
    claimP_high_bands_deleted_lawK ct s k x M v t t' = claimP_high_bands_deleted_lawK ct s k x M u t t' := by
  unfold claimP_high_bands_deleted_lawK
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
theorem claimP_high_bands_deleted_mono (ct : QQ) (hZ : ∀ x M, 0 ≤ ct.wt x M) (hR : ∀ h, 1 ≤ ct.R h)
    (hY : 1 ≤ ct.Y) {N : ℕ} (s : Sched ct.H N) (k kd hc hc' : ℕ) (γ : ℝ) (Rp : ℝ[X])
    (hle : hc ≤ hc') (hband : ∀ i : Fin N, (i : ℕ) < k → (s.band i : ℕ) ≤ hc) :
    claimP_high_bands_deleted_Phi ct s k kd hc γ Rp ≤ claimP_high_bands_deleted_Phi ct s k kd hc' γ Rp := by
  unfold claimP_high_bands_deleted_Phi
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := ct.ubox)]
  conv_rhs => rw [Finset.sum_comm, Finset.sum_comm (s := ct.ubox)]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t' _ => ?_
  set L := fun u => claimP_high_bands_deleted_lawK ct s k x M u t t' with hL
  set I' := fun v => ‖claimP_high_bands_deleted_inner ct s k kd hc' γ Rp x M v t t'‖ with hI'
  have hP := claim_high_bands_deleted_Pc_pos ct hR hc
  have hstep : ∀ u ∈ ct.ubox, L u * ‖claimP_high_bands_deleted_inner ct s k kd hc γ Rp x M u t t'‖
      ≤ ∑ v ∈ claim_high_bands_deleted_T ct hc u, (claim_high_bands_deleted_Pc ct hc)⁻¹ * (L v * I' v) := by
    intro u hu
    rw [claimP_high_bands_deleted_inner_avg ct hR hY s k kd hc hc' γ Rp hle x M u hu t t',
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hP.le]
    have hL0 : 0 ≤ L u := claimP_high_bands_deleted_lawK_nonneg ct hZ s k x M u t t'
    calc L u * ((claim_high_bands_deleted_Pc ct hc)⁻¹ *
          ‖∑ v ∈ claim_high_bands_deleted_T ct hc u,
            claimP_high_bands_deleted_inner ct s k kd hc' γ Rp x M v t t'‖)
        ≤ L u * ((claim_high_bands_deleted_Pc ct hc)⁻¹ * ∑ v ∈ claim_high_bands_deleted_T ct hc u, I' v) := by
          apply mul_le_mul_of_nonneg_left _ hL0
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hP.le)
      _ = ∑ v ∈ claim_high_bands_deleted_T ct hc u, (claim_high_bands_deleted_Pc ct hc)⁻¹ * (L v * I' v) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hv' := ((claim_high_bands_deleted_T_mem ct hc u v).1 hv).2
          rw [hL]; simp only
          rw [claimP_high_bands_deleted_lawK_agree ct s k hc hband x M u v hv' t t']
          ring
  refine (Finset.sum_le_sum hstep).trans (le_of_eq ?_)
  have hswap : ∑ u ∈ ct.ubox, ∑ v ∈ claim_high_bands_deleted_T ct hc u,
        (claim_high_bands_deleted_Pc ct hc)⁻¹ * (L v * I' v)
      = ∑ v ∈ ct.ubox, ∑ u ∈ claim_high_bands_deleted_T ct hc v,
        (claim_high_bands_deleted_Pc ct hc)⁻¹ * (L v * I' v) := by
    refine Finset.sum_comm' fun u v => ?_
    simp only [claim_high_bands_deleted_T_mem]
    constructor
    · rintro ⟨hu, hv, hvu⟩; exact ⟨⟨hu, fun h hh => (hvu h hh).symm⟩, hv⟩
    · rintro ⟨⟨hu, huv⟩, hv⟩; exact ⟨hu, hv, fun h hh => (huv h hh).symm⟩
  rw [hswap]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_const, nsmul_eq_mul, claim_high_bands_deleted_T_card ct hc v hv]
  field_simp
  rfl

theorem claimP_high_bands_deleted_dlaw_sum (ct : QQ) (hG : ∀ h, 1 ≤ ct.G h) (i : Bool)
    (hb : Fin ct.H) (M p : ℕ) (c : ℤ) :
    ∑ a ∈ Finset.range (ct.G hb), (ct.lc i).dlaw hb M p c a = 1 :=
  claim_high_bands_deleted_dlaw_sum (ct.lc i) hG hb M p c

/-- the draw law of step `k` at the outer point. -/
def claimP_high_bands_deleted_D (ct : QQ) {N : ℕ} (s : Sched ct.H N) (k : Fin N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (a : ℕ) : ℝ :=
  (ct.lc (ct.lb k)).dlaw (s.band k) M (s.hi k) (ct.cornerPos s x M u t t' k) a

theorem claimP_high_bands_deleted_lawK_zero (ct : QQ) {N : ℕ} (s : Sched ct.H N) (k : Fin N)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (h : ¬(t k = 0 ∧ t' k = 0)) :
    claimP_high_bands_deleted_lawK ct s k x M u t t' = 0 := by
  unfold claimP_high_bands_deleted_lawK
  rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [if_neg (lt_irrefl _), if_neg h]), mul_zero]

theorem claimP_high_bands_deleted_lawK_succ (ct : QQ) {N : ℕ} (s : Sched ct.H N)
    (hOK : ct.SchedOK s) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ht : t k = 0) (ht' : t' k = 0)
    (a b : ℕ) :
    claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u (Function.update t k a)
        (Function.update t' k b) =
      claimP_high_bands_deleted_lawK ct s k x M u t t' *
        claimP_high_bands_deleted_D ct s k x M u t t' a * claimP_high_bands_deleted_D ct s k x M u t t' b := by
  unfold claimP_high_bands_deleted_lawK claimP_high_bands_deleted_D
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  rw [if_pos (Nat.lt_succ_self _), if_neg (lt_irrefl _), if_pos ⟨ht, ht'⟩,
    Function.update_self, Function.update_self,
    claim_high_bands_deleted_cornerPos_update ct s k k
      (claim_high_bands_deleted_corner_ne ct s hOK hsort k k le_rfl) x M u t t' a b]
  have hrest : ∏ i ∈ Finset.univ.erase k, (if (i : ℕ) < (k : ℕ) + 1 then
        (ct.lc (ct.lb i)).dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u (Function.update t k a)
          (Function.update t' k b) i) (Function.update t k a i) *
        (ct.lc (ct.lb i)).dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u (Function.update t k a)
          (Function.update t' k b) i) (Function.update t' k b i)
      else if Function.update t k a i = 0 ∧ Function.update t' k b i = 0 then 1 else 0)
      = ∏ i ∈ Finset.univ.erase k, (if (i : ℕ) < (k : ℕ) then
        (ct.lc (ct.lb i)).dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t i) *
        (ct.lc (ct.lb i)).dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t' i)
      else if t i = 0 ∧ t' i = 0 then 1 else 0) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ k := Finset.ne_of_mem_erase hi
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
    by_cases hlt : (i : ℕ) < k
    · rw [if_pos (by omega), if_pos hlt,
        claim_high_bands_deleted_cornerPos_update ct s i k
          (claim_high_bands_deleted_corner_ne ct s hOK hsort i k (Fin.le_def.2 hlt.le)) x M u t t' a b]
    · have : ¬ ((i : ℕ) < (k : ℕ) + 1) := by
        have : (i : ℕ) ≠ k := fun h => hne (Fin.ext h)
        omega
      rw [if_neg this, if_neg hlt]
  rw [hrest]
  ring

theorem claimP_high_bands_deleted_reindex (ct : QQ) (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ}
    (s : Sched ct.H N)
    (hOK : ct.SchedOK s) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (F : (Fin N → ℕ) → (Fin N → ℕ) → ℝ) :
    ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
        claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' * F t t' =
      ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claimP_high_bands_deleted_lawK ct s k x M u t t' *
        ∑ a ∈ Finset.range (ct.G (s.band k)), ∑ b ∈ Finset.range (ct.G (s.band k)),
          claimP_high_bands_deleted_D ct s k x M u t t' a * claimP_high_bands_deleted_D ct s k x M u t t' b *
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
        claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' * F t t'
      = ∑ t0 ∈ Fintype.piFinset S0, ∑ a ∈ S k, ∑ t0' ∈ Fintype.piFinset S0, ∑ b ∈ S k,
            claimP_high_bands_deleted_lawK ct s k x M u t0 t0' *
              claimP_high_bands_deleted_D ct s k x M u t0 t0' a *
                claimP_high_bands_deleted_D ct s k x M u t0 t0' b *
                  F (Function.update t0 k a) (Function.update t0' k b) := by
    rw [claim_high_bands_deleted_decomp S k]
    refine Finset.sum_congr rfl fun t0 ht0 => Finset.sum_congr rfl fun a _ => ?_
    rw [claim_high_bands_deleted_decomp S k]
    refine Finset.sum_congr rfl fun t0' ht0' => Finset.sum_congr rfl fun b _ => ?_
    rw [claimP_high_bands_deleted_lawK_succ ct s hOK hsort k x M u t0 t0' (hmem0 t0 ht0)
      (hmem0 t0' ht0') a b]
  have hRHS : ∑ t ∈ Fintype.piFinset S, ∑ t' ∈ Fintype.piFinset S,
        claimP_high_bands_deleted_lawK ct s k x M u t t' * ∑ a ∈ S k, ∑ b ∈ S k,
          claimP_high_bands_deleted_D ct s k x M u t t' a * claimP_high_bands_deleted_D ct s k x M u t t' b *
            F (Function.update t k a) (Function.update t' k b)
      = ∑ t0 ∈ Fintype.piFinset S0, ∑ t0' ∈ Fintype.piFinset S0,
          claimP_high_bands_deleted_lawK ct s k x M u t0 t0' * ∑ a ∈ S k, ∑ b ∈ S k,
            claimP_high_bands_deleted_D ct s k x M u t0 t0' a *
              claimP_high_bands_deleted_D ct s k x M u t0 t0' b *
                F (Function.update t0 k a) (Function.update t0' k b) := by
    rw [claim_high_bands_deleted_decomp S k]
    refine Finset.sum_congr rfl fun t0 ht0 => ?_
    have ht0k := hmem0 t0 ht0
    rw [Finset.sum_eq_single (0 : ℕ)]
    · rw [Function.update_eq_self_iff.2 ht0k.symm, claim_high_bands_deleted_decomp S k]
      refine Finset.sum_congr rfl fun t0' ht0' => ?_
      have ht0k' := hmem0 t0' ht0'
      rw [Finset.sum_eq_single (0 : ℕ)]
      · rw [Function.update_eq_self_iff.2 ht0k'.symm]
      · intro b' _ hb'
        rw [claimP_high_bands_deleted_lawK_zero ct s k x M u _ _ (by simp [Function.update_self, hb']),
          zero_mul]
      · intro h; exact absurd h0S h
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun t' _ => ?_
      rw [claimP_high_bands_deleted_lawK_zero ct s k x M u _ _ (by simp [Function.update_self, ha']),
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

theorem claimP_high_bands_deleted_lawK0 (ct : QQ) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    claimP_high_bands_deleted_lawK ct s 0 x M u t t' =
      ct.wt x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * (if t = 0 ∧ t' = 0 then 1 else 0) := by
  unfold claimP_high_bands_deleted_lawK
  simp only [Nat.not_lt_zero, if_false]
  rw [Fintype.prod_boole]
  congr 2
  simp [funext_iff, forall_and]

theorem claimP_high_bands_deleted_mass0 (ct : QQ) (hR : ∀ h, 1 ≤ ct.R h) (hG : ∀ h, 1 ≤ ct.G h)
    {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) :
    ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      claimP_high_bands_deleted_lawK ct s 0 x M u t t' = ct.wt x M := by
  have h0t : (0 : Fin N → ℕ) ∈ ct.tbox s := by
    unfold Ctx.tbox; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  have hRne : (∏ h : Fin ct.H, (ct.R h : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun h _ => by have := hR h; positivity
  simp only [claimP_high_bands_deleted_lawK0]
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
    claim_high_bands_deleted_card_ubox, Finset.prod_inv_distrib]
  field_simp

theorem claimP_high_bands_deleted_mass_stage (ct : QQ) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (s : Sched ct.H N) (hOK : ct.SchedOK s)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (x : ℤ) (M : ℕ) :
    ∀ k ≤ N, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      claimP_high_bands_deleted_lawK ct s k x M u t t' = ct.wt x M := by
  intro k
  induction k with
  | zero => intro _; exact claimP_high_bands_deleted_mass0 ct hR hG s x M
  | succ k ih =>
    intro hk
    rw [← ih (by omega)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          claimP_high_bands_deleted_lawK ct s (k + 1) x M u t t' * 1 =
        ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claimP_high_bands_deleted_lawK ct s k x M u t t' *
          ∑ a ∈ Finset.range (ct.G (s.band ⟨k, by omega⟩)),
            ∑ b ∈ Finset.range (ct.G (s.band ⟨k, by omega⟩)),
              claimP_high_bands_deleted_D ct s ⟨k, by omega⟩ x M u t t' a *
                claimP_high_bands_deleted_D ct s ⟨k, by omega⟩ x M u t t' b * 1 :=
      claimP_high_bands_deleted_reindex ct hG s hOK hsort ⟨k, by omega⟩ x M u (fun _ _ => 1)
    simp only [mul_one] at e
    rw [e]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    rw [← Finset.sum_mul_sum]
    unfold claimP_high_bands_deleted_D
    rw [claimP_high_bands_deleted_dlaw_sum ct hG _, mul_one, mul_one]

theorem claimP_high_bands_deleted_dels_update (ct : QQ) {N : ℕ} (s : Sched ct.H N)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N) (ω : Fin N → Bool) :
    claimP_high_bands_deleted_dels ct s k (Function.update ω k true) =
      claimP_high_bands_deleted_dels ct s k ω := by
  unfold claimP_high_bands_deleted_dels
  apply congrArg (Finset.image _)
  refine Finset.filter_congr fun i _ => ?_
  unfold claim_high_bands_deleted_acts
  constructor
  · rintro ⟨hi, ha⟩
    refine ⟨hi, fun j hj => ?_⟩
    have hjk : j ≠ k := by
      rintro rfl
      exact absurd hj (not_lt.2 (hsort i j (Fin.le_def.2 hi.le)))
    rw [ha j hj, Function.update_of_ne hjk]
  · rintro ⟨hi, ha⟩
    refine ⟨hi, fun j hj => ?_⟩
    have hjk : j ≠ k := by
      rintro rfl
      exact absurd hj (not_lt.2 (hsort i j (Fin.le_def.2 hi.le)))
    rw [ha j hj, Function.update_of_ne hjk]

/-- §6 ¶5, one differencing step at a fixed outer point (fixed `x, M`, outer coordinates and
earlier draws): average translates of the current coordinate `u_h` (`h = band k`) by the draw of
step `k` (boundary cost `≤ 2G_h/R_h`), Cauchy–Schwarz over the current rectangle, the later
coordinates and `y` jointly, and translate one draw back (again `≤ 2G_h/R_h`).  The doubled
product is the stage-`(k+1)` product (copies `ω` with `ω_k` free, shifted by
`q_h (t_k - t'_k)`), up to a global conjugation; the deletions of the first `k` steps do not read
`ω_k` (sorted schedule).  Elementary; the multi-coordinate version of `H4.cauchy_translate`. -/
theorem claimP_high_bands_deleted_cauchy_point (ct : QQ) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y) {N : ℕ} (s : Sched ct.H N) (hOK : ct.SchedOK s)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N) (γ : ℝ) (Rp : ℝ[X])
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (hu : u ∈ ct.ubox) (t t' : Fin N → ℕ) :
    ‖claimP_high_bands_deleted_inner ct s k k (s.band k) γ Rp x M u t t'‖ ^ 2 ≤
      ∑ a ∈ Finset.range (ct.G (s.band k)), ∑ b ∈ Finset.range (ct.G (s.band k)),
        claimP_high_bands_deleted_D ct s k x M u t t' a * claimP_high_bands_deleted_D ct s k x M u t t' b *
          ‖claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u
            (Function.update t k a) (Function.update t' k b)‖
      + 16 * (ct.G (s.band k) : ℝ) / ct.R (s.band k) := by
  set h : Fin ct.H := s.band k with hh
  set hc : ℕ := (h : ℕ) with hhc
  set Su : Fin ct.H → Finset ℕ :=
    fun h' => if (h' : ℕ) < hc then {u h'} else Finset.range (ct.R h') with hSu
  have hT : claim_high_bands_deleted_T ct hc u = Fintype.piFinset Su :=
    claim_high_bands_deleted_T_eq ct hc u hu
  have hSuh : Su h = Finset.range (ct.R h) := by simp only [hSu]; exact if_neg (lt_irrefl _)
  set W0 := Fintype.piFinset (Function.update Su h {0}) with hW0
  have hw0 : ∀ w ∈ W0, w h = 0 := by
    intro w hw
    have := (Fintype.mem_piFinset.1 hw) h
    simpa using this
  set Gz : ℤ → (Fin ct.H → ℕ) → ℕ → ℂ := fun c w y =>
    ∏ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
      cpow ω (claimP_high_bands_deleted_Fd ct s k ω γ Rp (ct.zc s x M w t t' ω + c + (ct.Q : ℤ) * y))
    with hGz
  set f : (Fin ct.H → ℕ) × ℕ → ℤ → ℂ := fun p v => Gz (ct.q h M * v) p.1 p.2 with hf
  have hFd1 : ∀ (kd : ℕ) ω n, ‖claimP_high_bands_deleted_Fd ct s kd ω γ Rp n‖ = 1 := by
    intro kd ω n
    unfold claimP_high_bands_deleted_Fd claimP_high_bands_deleted_Q.Fq
    rw [norm_mul, H4.norm_e, H4.norm_e, one_mul]
  have hf1 : ∀ p v, ‖f p v‖ ≤ 1 := by
    intro p v
    simp only [hf, hGz]
    rw [norm_prod]
    refine le_of_eq (Finset.prod_eq_one fun ω _ => ?_)
    rw [GCSAux.norm_cpow, hFd1]
  have hFdu : ∀ ω n, claimP_high_bands_deleted_Fd ct s k (Function.update ω k true) γ Rp n =
      claimP_high_bands_deleted_Fd ct s k ω γ Rp n := by
    intro ω n
    unfold claimP_high_bands_deleted_Fd
    rw [claimP_high_bands_deleted_dels_update ct s hsort k ω]
  -- normalization
  have hcard : ((((W0 ×ˢ Finset.range ct.Y).card * ct.R h : ℕ) : ℝ)) =
      claim_high_bands_deleted_Pc ct hc * ct.Y := by
    rw [Finset.card_product, Finset.card_range, hW0, Fintype.card_piFinset]
    unfold claim_high_bands_deleted_Pc
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h)]
    rw [Function.update_self, if_pos (le_refl hc)]
    have e : ∏ h' ∈ Finset.univ.erase h, (Function.update Su h {0} h').card =
        ∏ h' ∈ Finset.univ.erase h, (if hc ≤ (h' : ℕ) then ct.R h' else 1) := by
      refine Finset.prod_congr rfl fun h' hh' => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hh')]
      simp only [hSu]
      by_cases hlt : (h' : ℕ) < hc
      · rw [if_pos hlt, if_neg (by omega), Finset.card_singleton]
      · rw [if_neg hlt, if_pos (by omega), Finset.card_range]
    rw [e]
    push_cast
    simp only [Finset.card_singleton, Nat.cast_one, one_mul]
    ring
  have hnorm : ((claim_high_bands_deleted_Pc ct hc * ct.Y : ℝ) : ℂ)⁻¹ =
      ((((W0 ×ˢ Finset.range ct.Y).card * ct.R h : ℕ) : ℂ))⁻¹ := by
    rw [← hcard]; push_cast; rfl
  -- the stage-k inner mean
  have hk_inner : claimP_high_bands_deleted_inner ct s k k hc γ Rp x M u t t' =
      ((((W0 ×ˢ Finset.range ct.Y).card * ct.R h : ℕ) : ℂ))⁻¹ *
        ∑ p ∈ W0 ×ˢ Finset.range ct.Y, ∑ v ∈ Finset.range (ct.R h), f p v := by
    rw [claimP_high_bands_deleted_inner_eq, hnorm, hT]
    refine congrArg (HMul.hMul _) ?_
    rw [claim_high_bands_deleted_decomp Su h, Finset.sum_product]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hSuh, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold claimP_high_bands_deleted_S
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hf, hGz]
    refine Finset.prod_congr rfl fun ω _ => ?_
    rw [claim_high_bands_deleted_zc_coord ct s x M w h (hw0 w hw) v t t' ω]
  -- the stage-(k+1) inner means
  have hk1_inner : ∀ a b : ℕ, claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) k hc γ Rp x M u
      (Function.update t k a) (Function.update t' k b) =
      ((((W0 ×ˢ Finset.range ct.Y).card * ct.R h : ℕ) : ℂ))⁻¹ *
        ∑ p ∈ W0 ×ˢ Finset.range ct.Y, ∑ v ∈ Finset.range (ct.R h),
          f p v * (starRingEnd ℂ) (f p ((v : ℤ) + a - b)) := by
    intro a b
    rw [claimP_high_bands_deleted_inner_eq, hnorm, hT]
    refine congrArg (HMul.hMul _) ?_
    rw [claim_high_bands_deleted_decomp Su h, Finset.sum_product]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hSuh, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold claimP_high_bands_deleted_S
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsplit := claim_high_bands_deleted_prod_split k (fun ω =>
      cpow ω (claimP_high_bands_deleted_Fd ct s k ω γ Rp
        (ct.zc s x M (Function.update w h v) (Function.update t k a) (Function.update t' k b) ω +
          (ct.Q : ℤ) * y)))
    simp only [claim_high_bands_deleted_Om] at hsplit
    rw [hsplit]
    simp only [hf, hGz]
    rw [map_prod]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun ω hω => ?_
      have hωk : ω k = false := by
        simp only [claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        exact hω k le_rfl
      rw [(claim_high_bands_deleted_zc_step ct s x M _ k t t' a b ω hωk).1,
        claim_high_bands_deleted_zc_coord ct s x M w h (hw0 w hw) v t t' ω]
    · refine Finset.prod_congr rfl fun ω hω => ?_
      have hωk : ω k = false := by
        simp only [claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        exact hω k le_rfl
      rw [(claim_high_bands_deleted_zc_step ct s x M _ k t t' a b ω hωk).2,
        claim_high_bands_deleted_zc_coord ct s x M w h (hw0 w hw) v t t' ω,
        claim_high_bands_deleted_cpow_update k ω hωk, hFdu]
      have harg : ct.zc s x M w t t' ω + ct.q h M * (v : ℤ) + ct.q (s.band k) M * ((a : ℤ) - b) +
          (ct.Q : ℤ) * y = ct.zc s x M w t t' ω + ct.q h M * ((v : ℤ) + a - b) + (ct.Q : ℤ) * y := by
        rw [hh]; ring
      rw [harg]
  -- apply the abstract step
  have hπ0 : ∀ a, 0 ≤ claimP_high_bands_deleted_D ct s k x M u t t' a := fun a =>
    claim_high_bands_deleted_dlaw_nonneg _ _ _ _ _ _
  have hπ1 : ∑ a ∈ Finset.range (ct.G h), claimP_high_bands_deleted_D ct s k x M u t t' a = 1 :=
    claimP_high_bands_deleted_dlaw_sum ct hG _ _ _ _ _
  have hAB := claim_high_bands_deleted_AB (W0 ×ˢ Finset.range ct.Y) (ct.R h) (ct.G h) (hR h)
    (claimP_high_bands_deleted_D ct s k x M u t t') hπ0 hπ1 f hf1
  rw [hk_inner]
  simp only [hk1_inner]
  exact hAB

/-- the Cauchy step summed over the draws at fixed `x, M, u`. -/
theorem claimP_high_bands_deleted_cauchy_sum (ct : QQ) (hZ : ∀ x M, 0 ≤ ct.wt x M) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y) {N : ℕ} (s : Sched ct.H N) (hOK : ct.SchedOK s)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N) (γ : ℝ) (Rp : ℝ[X])
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (hu : u ∈ ct.ubox) :
    ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claimP_high_bands_deleted_lawK ct s k x M u t t' *
        ‖claimP_high_bands_deleted_inner ct s k k (s.band k) γ Rp x M u t t'‖ ^ 2
      ≤ ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
          ‖claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t'‖
        + (∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claimP_high_bands_deleted_lawK ct s k x M u t t') *
          (16 * (ct.G (s.band k) : ℝ) / ct.R (s.band k)) := by
  rw [claimP_high_bands_deleted_reindex ct hG s hOK hsort k x M u
    (fun t t' => ‖claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t'‖),
    Finset.sum_mul]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (claimP_high_bands_deleted_cauchy_point ct hR hG hY s hOK hsort k γ Rp x M u hu t t')
    (claimP_high_bands_deleted_lawK_nonneg ct hZ s k x M u t t')

/-- the `(x, M)`-mass of the weight. -/
def claimP_high_bands_deleted_mass (ct : QQ) : ℝ :=
  ∑ x ∈ Finset.range (4 * ct.b * ct.Xn), ∑ M ∈ ct.Mset, ct.wt x M

/-- the stage-law mass. -/
def claimP_high_bands_deleted_Wm (ct : QQ) {N : ℕ} (s : Sched ct.H N) (k : ℕ) : ℝ :=
  ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.b * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claimP_high_bands_deleted_lawK ct s k x M u t t'

/-- the stage-law mass is at most the weight mass. -/
theorem claimP_high_bands_deleted_mass_le (ct : QQ) (hZ : ∀ x M, 0 ≤ ct.wt x M) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ}
    (s : Sched ct.H N) (hOK : ct.SchedOK s) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j)
    (k : ℕ) (hk : k ≤ N) :
    ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.b * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claimP_high_bands_deleted_lawK ct s k x M u t t' ≤
        claimP_high_bands_deleted_mass ct := by
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ =>
    claimP_high_bands_deleted_mass_stage ct hR hG s hOK hsort x M k hk]
  rw [show (2 * (ct.b : ℤ) * (ct.Xn : ℤ)) = ((2 * ct.b * ct.Xn : ℕ) : ℤ) by push_cast; ring,
    claim_high_bands_deleted_Ico_cast]
  unfold claimP_high_bands_deleted_mass
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
    Finset.sum_nonneg fun M _ => hZ _ M
  intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]
  have : 2 * ct.b * ct.Xn ≤ 4 * ct.b * ct.Xn := by
    apply Nat.mul_le_mul_right; omega
  omega

/-- the Cauchy step for the whole stage quantity at one scale. -/
theorem claimP_high_bands_deleted_cauchy_ct (ct : QQ) (hZ : ∀ x M, 0 ≤ ct.wt x M) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y) {N : ℕ}
    (s : Sched ct.H N) (hOK : ct.SchedOK s) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j)
    (k : Fin N) (γ : ℝ) (Rp : ℝ[X]) :
    claimP_high_bands_deleted_Phi ct s k k (s.band k) γ Rp ^ 2 ≤
      claimP_high_bands_deleted_Wm ct s k *
        (claimP_high_bands_deleted_Phi ct s ((k : ℕ) + 1) k (s.band k) γ Rp +
        claimP_high_bands_deleted_Wm ct s k * (16 * (ct.G (s.band k) : ℝ) / ct.R (s.band k))) := by
  set E : ℝ := 16 * (ct.G (s.band k) : ℝ) / ct.R (s.band k) with hE
  have hE0 : 0 ≤ E := by positivity
  set W := ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.b * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claimP_high_bands_deleted_lawK ct s k x M u t t' with hW
  set Q := ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.b * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claimP_high_bands_deleted_lawK ct s k x M u t t' *
        ‖claimP_high_bands_deleted_inner ct s k k (s.band k) γ Rp x M u t t'‖ ^ 2 with hQdef
  have hQ0 : 0 ≤ Q :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
        mul_nonneg (claimP_high_bands_deleted_lawK_nonneg ct hZ s k x M u t t') (sq_nonneg _)
  have hQ : Q ≤ claimP_high_bands_deleted_Phi ct s ((k : ℕ) + 1) k (s.band k) γ Rp + W * E := by
    have h1 : Q ≤ ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.b * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
        (∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
            ‖claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t'‖
        + (∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claimP_high_bands_deleted_lawK ct s k x M u t t') * E) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u hu =>
        claimP_high_bands_deleted_cauchy_sum ct hZ hR hG hY s hOK hsort k γ Rp x M u hu
    refine h1.trans (le_of_eq ?_)
    rw [hW]
    unfold claimP_high_bands_deleted_Phi
    simp only [Finset.sum_add_distrib, Finset.sum_mul]
  have hCS : claimP_high_bands_deleted_Phi ct s k k (s.band k) γ Rp ^ 2 ≤ W * Q := by
    unfold claimP_high_bands_deleted_Phi
    rw [hW, hQdef, claim_high_bands_deleted_flat, claim_high_bands_deleted_flat,
      claim_high_bands_deleted_flat]
    exact claim_high_bands_deleted_wcs _ _ _ fun p _ =>
      claimP_high_bands_deleted_lawK_nonneg ct hZ s k _ _ _ _ _
  have hW0 : 0 ≤ W :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
        claimP_high_bands_deleted_lawK_nonneg ct hZ s k x M u t t'
  have hP1 := claimP_high_bands_deleted_Phi_nonneg ct hZ s ((k : ℕ) + 1) k (s.band k) γ Rp
  have hWm : claimP_high_bands_deleted_Wm ct s k = W := rfl
  rw [hWm]
  calc _ ≤ W * Q := hCS
    _ ≤ W * (claimP_high_bands_deleted_Phi ct s ((k : ℕ) + 1) k (s.band k) γ Rp + W * E) :=
        mul_le_mul_of_nonneg_left hQ hW0

/-- the fraction of inner points `(u', y)` at which some copy acted on by step `k` is marked by
the guard at the lower edge of its word, `‖P(n)/b^{lo_k}‖ ≤ X^{-c4}` (INT §6 ¶3). -/
def claimP_high_bands_deleted_mfrac (ct : QQ) {N : ℕ} (s : Sched ct.H N) (k : Fin N) (c4 : ℝ)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  (claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
    (((claim_high_bands_deleted_T ct (s.band k) u ×ˢ Finset.range ct.Y).filter fun p =>
      ∃ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ), claim_high_bands_deleted_acts ct s k ω ∧
        dist1 ((((ct.Pl (ct.lb k)).eval (ct.zc s x M p.1 t t' ω + (ct.Q : ℤ) * p.2) : ℤ) : ℝ) /
          (ct.b : ℝ) ^ (s.lo k)) ≤ ct.Xr ^ (-c4)).card : ℝ)

theorem claimP_high_bands_deleted_dels_update' (ct : QQ) {N : ℕ} (s : Sched ct.H N)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N) (kd : ℕ)
    (hkd : kd ≤ (k : ℕ) + 1) (ω : Fin N → Bool) (β : Bool) :
    claimP_high_bands_deleted_dels ct s kd (Function.update ω k β) =
      claimP_high_bands_deleted_dels ct s kd ω := by
  unfold claimP_high_bands_deleted_dels
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  constructor
  · rintro ⟨hi, ha⟩
    exact ⟨hi, (claim_high_bands_deleted_acts_update ct s hsort i k
      (Fin.le_def.2 (by omega)) ω β).1 ha⟩
  · rintro ⟨hi, ha⟩
    exact ⟨hi, (claim_high_bands_deleted_acts_update ct s hsort i k
      (Fin.le_def.2 (by omega)) ω β).2 ha⟩

theorem claimP_high_bands_deleted_dels_succ (ct : QQ) {N : ℕ} (s : Sched ct.H N) (k : Fin N)
    (ω : Fin N → Bool) :
    claimP_high_bands_deleted_dels ct s ((k : ℕ) + 1) ω =
      if claim_high_bands_deleted_acts ct s k ω then
        insert (ct.lb (k : ℕ), s.lo k, s.hi k) (claimP_high_bands_deleted_dels ct s k ω)
      else claimP_high_bands_deleted_dels ct s k ω := by
  unfold claimP_high_bands_deleted_dels
  split_ifs with hact
  · ext w
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, ⟨hi, ha⟩, rfl⟩
      by_cases hik : i = k
      · left; rw [hik]
      · right; exact ⟨i, ⟨by have : (i : ℕ) ≠ k := fun e => hik (Fin.ext e); omega, ha⟩, rfl⟩
    · rintro (rfl | ⟨i, ⟨hi, ha⟩, rfl⟩)
      · exact ⟨k, ⟨by omega, hact⟩, rfl⟩
      · exact ⟨i, ⟨by omega, ha⟩, rfl⟩
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, ha⟩
      refine ⟨?_, ha⟩
      have hik : i ≠ k := by rintro rfl; exact hact ha
      have : (i : ℕ) ≠ k := fun e => hik (Fin.ext e)
      omega
    · rintro ⟨hi, ha⟩; exact ⟨by omega, ha⟩

/-- the pair `(ω, ω + e_k)` gives the same product before and after deleting the word of step
`k`, provided that word agrees at the two copies whenever step `k` acts on `ω`. -/
theorem claimP_high_bands_deleted_pair_eq (ct : QQ) {N : ℕ} (s : Sched ct.H N)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N) (γ : ℝ) (Rp : ℝ[X])
    (ω : Fin N → Bool) (hω : ω k = false) (n n' : ℤ)
    (hword : claim_high_bands_deleted_acts ct s k ω →
      H4.word ct.b (s.lo k) (s.hi k) ((ct.Pl (ct.lb k)).eval n') = H4.word ct.b (s.lo k) (s.hi k) ((ct.Pl (ct.lb k)).eval n)) :
    cpow ω (claimP_high_bands_deleted_Fd ct s k ω γ Rp n) *
        cpow (Function.update ω k true)
          (claimP_high_bands_deleted_Fd ct s k (Function.update ω k true) γ Rp n') =
      cpow ω (claimP_high_bands_deleted_Fd ct s ((k : ℕ) + 1) ω γ Rp n) *
        cpow (Function.update ω k true)
          (claimP_high_bands_deleted_Fd ct s ((k : ℕ) + 1) (Function.update ω k true) γ Rp n') := by
  have hFu : ∀ kd, kd ≤ (k : ℕ) + 1 → ∀ m,
      claimP_high_bands_deleted_Fd ct s kd (Function.update ω k true) γ Rp m =
        claimP_high_bands_deleted_Fd ct s kd ω γ Rp m := by
    intro kd hkd m
    unfold claimP_high_bands_deleted_Fd
    rw [claimP_high_bands_deleted_dels_update' ct s hsort k kd hkd ω true]
  rw [hFu k (by omega), hFu ((k : ℕ) + 1) le_rfl, claim_high_bands_deleted_cpow_update k ω hω,
    claim_high_bands_deleted_cpow_update k ω hω]
  by_cases hact : claim_high_bands_deleted_acts ct s k ω
  · by_cases hmem : (ct.lb (k : ℕ), s.lo k, s.hi k) ∈ claimP_high_bands_deleted_dels ct s k ω
    · have : claimP_high_bands_deleted_dels ct s ((k : ℕ) + 1) ω = claimP_high_bands_deleted_dels ct s k ω := by
        rw [claimP_high_bands_deleted_dels_succ, if_pos hact, Finset.insert_eq_of_mem hmem]
      unfold claimP_high_bands_deleted_Fd
      rw [this]
    · have hsplit : ∀ m, claimP_high_bands_deleted_Fd ct s ((k : ℕ) + 1) ω γ Rp m =
          claimP_high_bands_deleted_Fd ct s k ω γ Rp m *
            Spec.e (-(γ * (claimP_high_bands_deleted_sg (ct.lb k) *
              (Spec.sb ct.b (H4.word ct.b (s.lo k) (s.hi k) ((ct.Pl (ct.lb k)).eval m)) : ℝ)))) := by
        intro m
        unfold claimP_high_bands_deleted_Fd
        rw [claimP_high_bands_deleted_dels_succ, if_pos hact, Finset.sum_insert hmem, mul_assoc,
          claim_high_bands_deleted_e_add]
        congr 2; ring
      rw [hsplit, hsplit, hword hact, claim_high_bands_deleted_cpow_mul,
        claim_high_bands_deleted_cpow_mul, map_mul]
      set c := cpow ω (Spec.e (-(γ * (claimP_high_bands_deleted_sg (ct.lb k) *
        (Spec.sb ct.b (H4.word ct.b (s.lo k) (s.hi k) ((ct.Pl (ct.lb k)).eval n)) : ℝ)))))
      have hc : c * (starRingEnd ℂ) c = 1 := by
        rw [Complex.mul_conj', GCSAux.norm_cpow, H4.norm_e]; simp
      linear_combination (cpow ω (claimP_high_bands_deleted_Fd ct s k ω γ Rp n) *
        (starRingEnd ℂ) (cpow ω (claimP_high_bands_deleted_Fd ct s k ω γ Rp n'))) * hc.symm
  · have : claimP_high_bands_deleted_dels ct s ((k : ℕ) + 1) ω = claimP_high_bands_deleted_dels ct s k ω := by
      rw [claimP_high_bands_deleted_dels_succ, if_neg hact]
    unfold claimP_high_bands_deleted_Fd
    rw [this]

/-- if the word of step `k` agrees at every unmarked acting pair, the stage-`(k+1)` inner means
before and after deleting it differ by at most twice the marked fraction. -/
theorem claimP_high_bands_deleted_inner_diff (ct : QQ) (hR : ∀ h, 1 ≤ ct.R h) (hY : 1 ≤ ct.Y)
    {N : ℕ} (s : Sched ct.H N) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N)
    (γ : ℝ) (Rp : ℝ[X]) (c4 : ℝ) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ)
    (hW : ∀ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, ∀ y < ct.Y,
      ∀ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ), claim_high_bands_deleted_acts ct s k ω →
        ct.Xr ^ (-c4) < dist1 ((((ct.Pl (ct.lb k)).eval (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y) : ℤ) : ℝ) /
          (ct.b : ℝ) ^ (s.lo k)) →
        H4.word ct.b (s.lo k) (s.hi k)
            ((ct.Pl (ct.lb k)).eval (ct.zc s x M u' t t' (Function.update ω k true) + (ct.Q : ℤ) * y)) =
          H4.word ct.b (s.lo k) (s.hi k) ((ct.Pl (ct.lb k)).eval (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y))) :
    ‖claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t'‖ ≤
      ‖claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ Rp x M u t t'‖ +
        2 * claimP_high_bands_deleted_mfrac ct s k c4 x M u t t' := by
  set mk : (Fin ct.H → ℕ) × ℕ → Prop := fun p =>
    ∃ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ), claim_high_bands_deleted_acts ct s k ω ∧
      dist1 ((((ct.Pl (ct.lb k)).eval (ct.zc s x M p.1 t t' ω + (ct.Q : ℤ) * p.2) : ℤ) : ℝ) /
        (ct.b : ℝ) ^ (s.lo k)) ≤ ct.Xr ^ (-c4) with hmk
  set Pi : ℕ → (Fin ct.H → ℕ) → ℕ → ℂ := fun kd u' y =>
    ∏ ω ∈ claim_high_bands_deleted_Om (N := N) ((k : ℕ) + 1),
      cpow ω (claimP_high_bands_deleted_Fd ct s kd ω γ Rp (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y))
    with hPi
  have hFd1 : ∀ (kd : ℕ) ω n, ‖claimP_high_bands_deleted_Fd ct s kd ω γ Rp n‖ = 1 := by
    intro kd ω n
    unfold claimP_high_bands_deleted_Fd claimP_high_bands_deleted_Q.Fq
    rw [norm_mul, H4.norm_e, H4.norm_e, one_mul]
  have hPi1 : ∀ kd u' y, ‖Pi kd u' y‖ = 1 := fun kd u' y =>
    claim_high_bands_deleted_prod_unit _ _ fun ω => hFd1 _ _ _
  -- pointwise
  have hpt : ∀ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, ∀ y ∈ Finset.range ct.Y,
      ‖Pi k u' y - Pi ((k : ℕ) + 1) u' y‖ ≤ 2 * (if mk (u', y) then 1 else 0) := by
    intro u' hu' y hy
    by_cases hm : mk (u', y)
    · rw [if_pos hm, mul_one]
      calc _ ≤ ‖Pi k u' y‖ + ‖Pi ((k : ℕ) + 1) u' y‖ := norm_sub_le _ _
        _ = 2 := by rw [hPi1, hPi1]; norm_num
    · rw [if_neg hm, mul_zero, norm_le_zero_iff, sub_eq_zero]
      simp only [hPi]
      rw [claim_high_bands_deleted_prod_split, claim_high_bands_deleted_prod_split,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ω hω => ?_
      have hωk : ω k = false := by
        simp only [claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        exact hω k le_rfl
      refine claimP_high_bands_deleted_pair_eq ct s hsort k γ Rp ω hωk _ _ fun hact => ?_
      refine hW u' hu' y (Finset.mem_range.1 hy) ω hω hact ?_
      by_contra hle
      exact hm ⟨ω, hω, hact, not_lt.1 hle⟩
  -- summing
  have hP := claim_high_bands_deleted_Pc_pos ct hR (s.band k)
  have hYr : (0 : ℝ) < ct.Y := by exact_mod_cast hY
  have hD : 0 < claim_high_bands_deleted_Pc ct (s.band k) * ct.Y := mul_pos hP hYr
  have hdiff : claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t' -
      claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ Rp x M u t t' =
      ((claim_high_bands_deleted_Pc ct (s.band k) * ct.Y : ℝ) : ℂ)⁻¹ *
        ∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, ∑ y ∈ Finset.range ct.Y,
          (Pi k u' y - Pi ((k : ℕ) + 1) u' y) := by
    rw [claimP_high_bands_deleted_inner_eq, claimP_high_bands_deleted_inner_eq, ← mul_sub,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u' _ => ?_
    unfold claimP_high_bands_deleted_S
    rw [← Finset.sum_sub_distrib]
    rfl
  have hnorm : ‖claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t' -
      claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ Rp x M u t t'‖
      ≤ 2 * claimP_high_bands_deleted_mfrac ct s k c4 x M u t t' := by
    rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hD.le]
    unfold claimP_high_bands_deleted_mfrac
    have hsum : ‖∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, ∑ y ∈ Finset.range ct.Y,
        (Pi k u' y - Pi ((k : ℕ) + 1) u' y)‖ ≤
        2 * (((claim_high_bands_deleted_T ct (s.band k) u ×ˢ Finset.range ct.Y).filter mk).card : ℝ) := by
      calc _ ≤ ∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, ∑ y ∈ Finset.range ct.Y,
            ‖Pi k u' y - Pi ((k : ℕ) + 1) u' y‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun u' _ => norm_sum_le _ _)
        _ ≤ ∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, ∑ y ∈ Finset.range ct.Y,
            2 * (if mk (u', y) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun u' hu' => Finset.sum_le_sum fun y hy => hpt u' hu' y hy
        _ = 2 * (((claim_high_bands_deleted_T ct (s.band k) u ×ˢ Finset.range ct.Y).filter mk).card : ℝ) := by
            simp only [← Finset.mul_sum]
            rw [← Finset.sum_product' (f := fun u' y => if mk (u', y) then (1 : ℝ) else 0)]
            rw [Finset.sum_boole]
    calc (claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ * _ ≤
        (claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          (2 * (((claim_high_bands_deleted_T ct (s.band k) u ×ˢ Finset.range ct.Y).filter mk).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hD.le)
      _ = _ := by ring
  have := norm_sub_norm_le
    (claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t')
    (claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ Rp x M u t t')
  linarith

/-! ### The word of step `k` agrees at unmarked acting pairs (`claim_cauchy_step`) -/

/-- the conclusion of `claimP_cauchy_step` at one context, for every label. -/
def claimP_high_bands_deleted_CSP (ct : QQ) (c4 : ℝ) : Prop :=
  ∀ x : ℤ, ∀ M ∈ ct.Mset, ct.wt x M ≠ 0 → ∀ ii : Bool,
  ∀ (hh : Fin ct.H) (lo hi : ℕ), ct.bd.bot hh ≤ lo → hi ≤ ct.bd.top hh →
    ct.wd hh ≤ (hi : ℝ) - lo → (hi : ℝ) - lo ≤ 3 * ct.wd hh →
  ∀ (v : Fin ct.H → ℤ), (∀ i, (|v i| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20)) →
  ∀ (uh : ℤ), (|uh| : ℝ) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20) →
  ∀ (ul : Fin ct.H → ℕ), (∀ i, ul i < ct.R i) → ∀ y < ct.Y,
  ∀ Δt : ℤ, |Δt| < ct.G hh →
    (∀ α ∈ (ct.lc ii).monos hh, dist1 ((ct.lc ii).fco hh M hi
      (x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0)) α * Δt) ≤ 2 * (ct.lc ii).dco hh α) →
    ((ct.b : ℝ) ^ ct.ν) ^ (-c4) < dist1 ((((ct.Pl ii).eval
      (x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0) + ct.q hh M * uh
        + ∑ i : Fin ct.H, (if hh < i then ct.q i M * (ul i : ℤ) else 0) + (ct.Q : ℤ) * y) : ℤ) : ℝ)
        / (ct.b : ℝ) ^ lo) →
    H4.word ct.b lo hi ((ct.Pl ii).eval ((x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0)
        + ct.q hh M * uh + ∑ i : Fin ct.H, (if hh < i then ct.q i M * (ul i : ℤ) else 0)
        + (ct.Q : ℤ) * y) + ct.q hh M * Δt)) =
      H4.word ct.b lo hi ((ct.Pl ii).eval (x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0)
        + ct.q hh M * uh + ∑ i : Fin ct.H, (if hh < i then ct.q i M * (ul i : ℤ) else 0)
        + (ct.Q : ℤ) * y))

/-- `claim_cauchy_step` applied to an acting unmarked pair of a stage-`(k+1)` sample. -/
theorem claimP_high_bands_deleted_word_agree (ct : QQ) (hb2 : 2 ≤ ct.b) (hR : ∀ h, 1 ≤ ct.R h)
    (hY : 1 ≤ ct.Y) {N : ℕ} (s : Sched ct.H N) (hOK : ct.SchedOK s)
    (hINT : claimP_high_bands_deleted_INT ct s) (k : Fin N) (c4 : ℝ) (x : ℤ) (M : ℕ)
    (hM : M ∈ ct.Mset) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ht : t ∈ ct.tbox s)
    (ht' : t' ∈ ct.tbox s)
    (hL : claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' ≠ 0)
    (hsmall : ∀ i : Fin ct.H, (ct.R i : ℝ) + N * ct.G i ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20))
    (hCS : claimP_high_bands_deleted_CSP ct c4) :
    ∀ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, ∀ y < ct.Y,
      ∀ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ), claim_high_bands_deleted_acts ct s k ω →
        ct.Xr ^ (-c4) < dist1 ((((ct.Pl (ct.lb k)).eval (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y) : ℤ) : ℝ) /
          (ct.b : ℝ) ^ (s.lo k)) →
        H4.word ct.b (s.lo k) (s.hi k)
            ((ct.Pl (ct.lb k)).eval (ct.zc s x M u' t t' (Function.update ω k true) + (ct.Q : ℤ) * y)) =
          H4.word ct.b (s.lo k) (s.hi k) ((ct.Pl (ct.lb k)).eval (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y)) := by
  intro u' hu' y hy ω hω hact hunm
  have hωk : ω k = false := by
    simp only [claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    exact hω k le_rfl
  have hωb : ∀ j, ω j = true → s.band j ≤ s.band k := by
    intro j hj
    have hjk : (j : ℕ) < k := by
      by_contra hc
      simp only [claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rw [hω j (not_lt.1 hc)] at hj; exact Bool.false_ne_true hj
    exact hINT.1 j k (Fin.le_def.2 hjk.le)
  obtain ⟨hu'b, hu'u⟩ := (claim_high_bands_deleted_T_mem ct _ u u').1 hu'
  -- facts from the sample weight
  unfold claimP_high_bands_deleted_lawK at hL
  have hjw : ct.wt x M ≠ 0 := fun h => hL (by rw [h]; simp)
  have hprod := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hL) k (Finset.mem_univ k)
  rw [if_pos (Nat.lt_succ_self _)] at hprod
  have hd1 := left_ne_zero_of_mul hprod
  have hd2 := right_ne_zero_of_mul hprod
  have tk := claim_high_bands_deleted_tent_of_dlaw (ct.lc (ct.lb k)) hb2 hR hY _ _ _ _ _ hd1
  have tk' := claim_high_bands_deleted_tent_of_dlaw (ct.lc (ct.lb k)) hb2 hR hY _ _ _ _ _ hd2
  -- the data of `claim_cauchy_step`
  set hh : Fin ct.H := s.band k with hhh
  set v : Fin ct.H → ℤ := fun i => (u' i : ℤ) + claim_high_bands_deleted_Dsh ct s ω t t' i with hv
  set Δt : ℤ := (t k : ℤ) - t' k with hΔt
  have htk : t k < ct.G hh := Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht) k)
  have htk' : t' k < ct.G hh := Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht') k)
  have hD : ∀ i, (|claim_high_bands_deleted_Dsh ct s ω t t' i| : ℝ) ≤ N * ct.G i := by
    intro i
    unfold claim_high_bands_deleted_Dsh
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
    calc (|v i| : ℝ) = |(u' i : ℝ) + claim_high_bands_deleted_Dsh ct s ω t t' i| := by
          simp only [hv]; push_cast; rfl
      _ ≤ |(u' i : ℝ)| + |(claim_high_bands_deleted_Dsh ct s ω t t' i : ℝ)| := abs_add_le _ _
      _ ≤ ct.R i + N * ct.G i := by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith [hD i]
      _ ≤ _ := hsmall i
  have hΔ : |Δt| < (ct.G hh : ℤ) := by rw [hΔt, abs_lt]; constructor <;> omega
  have htent : ∀ α ∈ (ct.lc (ct.lb k)).monos hh, dist1 ((ct.lc (ct.lb k)).fco hh M (s.hi k)
      (x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0)) α * Δt) ≤ 2 * (ct.lc (ct.lb k)).dco hh α := by
    intro α hα
    rw [claim_high_bands_deleted_corner_eq ct s hOK k x M u u' (fun i hi => hu'u i hi) t t' ω hact]
    have e : (ct.lc (ct.lb k)).fco hh M (s.hi k) (ct.cornerPos s x M u t t' k) α * (Δt : ℝ) =
        (ct.lc (ct.lb k)).fco hh M (s.hi k) (ct.cornerPos s x M u t t' k) α * (t k : ℝ) -
          (ct.lc (ct.lb k)).fco hh M (s.hi k) (ct.cornerPos s x M u t t' k) α * (t' k : ℝ) := by
      rw [hΔt]; push_cast; ring
    rw [e]
    have := claim_high_bands_deleted_dist1_sub
      ((ct.lc (ct.lb k)).fco hh M (s.hi k) (ct.cornerPos s x M u t t' k) α * (t k : ℝ))
      ((ct.lc (ct.lb k)).fco hh M (s.hi k) (ct.cornerPos s x M u t t' k) α * (t' k : ℝ))
    linarith [tk α hα, tk' α hα]
  have hreg := claim_high_bands_deleted_regroup ct s x M u' t t' ω hh hωb
  have hn : ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y =
      x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0) + ct.q hh M * v hh
        + ∑ i : Fin ct.H, (if hh < i then ct.q i M * (u' i : ℤ) else 0) + (ct.Q : ℤ) * y := by
    rw [hreg]
  have hn' : ct.zc s x M u' t t' (Function.update ω k true) + (ct.Q : ℤ) * y =
      (x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0) + ct.q hh M * v hh
        + ∑ i : Fin ct.H, (if hh < i then ct.q i M * (u' i : ℤ) else 0) + (ct.Q : ℤ) * y)
        + ct.q hh M * Δt := by
    rw [claim_high_bands_deleted_zc_flip ct s x M u' k t t' ω hωk, ← hn]; ring
  have hunm' := hunm
  rw [hn] at hunm'
  rw [hn', hn]
  exact hCS x M hM hjw (ct.lb k) hh (s.lo k) (s.hi k) (hOK k).1 (hOK k).2.2.1
    (hOK k).2.2.2.1 (hINT.2.1 k) v hvb (v hh) (hvb hh) u'
    (fun i => Finset.mem_range.1 ((Fintype.mem_piFinset.1 hu'b) i)) y hy Δt hΔ htent hunm'

/-- indicator of the guard mark at the lower edge `l`. -/
def claimP_high_bands_deleted_mk (ct : QQ) (ii : Bool) (l : ℕ) (c4 : ℝ) (n : ℤ) : ℝ :=
  if dist1 ((((ct.Pl ii).eval n : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4) then 1 else 0

/-- the marked `y`-fraction of copy `ω` with the shifts of the steps `< j` only. -/
def claimP_high_bands_deleted_Aw (ct : QQ) {N : ℕ} (s : Sched ct.H N) (ii : Bool) (ω : Fin N → Bool)
    (j l : ℕ) (c4 : ℝ) (x : ℤ) (M : ℕ) (u' : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  (ct.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range ct.Y, claimP_high_bands_deleted_mk ct ii l c4
    (ct.zc s x M u' t t' (claim_high_bands_deleted_wcut ω j) + (ct.Q : ℤ) * y)

/-- the stage-`j` marked mass of copy `ω`. -/
def claimP_high_bands_deleted_Qw (ct : QQ) {N : ℕ} (s : Sched ct.H N) (ii : Bool) (ω : Fin N → Bool)
    (j l : ℕ) (c4 : ℝ) : ℝ :=
  ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.b * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
    ∑ t' ∈ ct.tbox s, claimP_high_bands_deleted_lawK ct s j x M u t t' *
      claimP_high_bands_deleted_Aw ct s ii ω j l c4 x M u t t'

theorem claimP_high_bands_deleted_gb_union (ct : QQ) (hZ : ∀ x M, 0 ≤ ct.wt x M) (hR : ∀ h, 1 ≤ ct.R h)
    (hY : 1 ≤ ct.Y) {N : ℕ} (s : Sched ct.H N) (hINT : claimP_high_bands_deleted_INT ct s)
    (k : Fin N) (c4 : ℝ) :
    ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.b * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
      ∑ t' ∈ ct.tbox s, claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        claimP_high_bands_deleted_mfrac ct s k c4 x M u t t'
    ≤ ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        claimP_high_bands_deleted_Qw ct s (ct.lb k) ω ((k : ℕ) + 1) (s.lo k) c4 := by
  have hsort := hINT.1
  have hwc : ∀ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
      claim_high_bands_deleted_wcut ω ((k : ℕ) + 1) = ω := by
    intro ω hω
    simp only [claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    funext i
    unfold claim_high_bands_deleted_wcut
    by_cases hi : (i : ℕ) < (k : ℕ) + 1
    · simp [hi]
    · simp [hi, hω i (by omega)]
  set g : (Fin N → Bool) → ℤ → ℕ → (Fin N → ℕ) → (Fin N → ℕ) → (Fin ct.H → ℕ) → ℝ :=
    fun ω x M t t' u' => ∑ y ∈ Finset.range ct.Y,
      claimP_high_bands_deleted_mk ct (ct.lb k) (s.lo k) c4 (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y) with hg
  have hP := claim_high_bands_deleted_Pc_pos ct hR (s.band k)
  have hYr : (0 : ℝ) < ct.Y := by exact_mod_cast hY
  -- pointwise union bound
  have hpt : ∀ x M u t t', claimP_high_bands_deleted_mfrac ct s k c4 x M u t t' ≤
      ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        (claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          ∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, g ω x M t t' u' := by
    intro x M u t t'
    unfold claimP_high_bands_deleted_mfrac
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (mul_pos hP hYr).le)
    set S := claim_high_bands_deleted_T ct (s.band k) u ×ˢ Finset.range ct.Y with hS
    have hsub : S.filter (fun p => ∃ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        claim_high_bands_deleted_acts ct s k ω ∧
          dist1 ((((ct.Pl (ct.lb k)).eval (ct.zc s x M p.1 t t' ω + (ct.Q : ℤ) * p.2) : ℤ) : ℝ) /
            (ct.b : ℝ) ^ (s.lo k)) ≤ ct.Xr ^ (-c4)) ⊆
        (claim_high_bands_deleted_Om (N := N) (k : ℕ)).biUnion (fun ω => S.filter (fun p =>
          dist1 ((((ct.Pl (ct.lb k)).eval (ct.zc s x M p.1 t t' ω + (ct.Q : ℤ) * p.2) : ℤ) : ℝ) /
            (ct.b : ℝ) ^ (s.lo k)) ≤ ct.Xr ^ (-c4))) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_biUnion] at hp ⊢
      obtain ⟨hpS, ω, hω, _, hm⟩ := hp
      exact ⟨ω, hω, hpS, hm⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
    have h2 : ∀ ω, ((S.filter (fun p =>
          dist1 ((((ct.Pl (ct.lb k)).eval (ct.zc s x M p.1 t t' ω + (ct.Q : ℤ) * p.2) : ℤ) : ℝ) /
            (ct.b : ℝ) ^ (s.lo k)) ≤ ct.Xr ^ (-c4))).card : ℝ) =
        ∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, g ω x M t t' u' := by
      intro ω
      rw [hg, hS]
      simp only []
      rw [← Finset.sum_product' (f := fun (u' : Fin ct.H → ℕ) (y : ℕ) =>
        claimP_high_bands_deleted_mk ct (ct.lb k) (s.lo k) c4 (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y))]
      unfold claimP_high_bands_deleted_mk
      rw [Finset.sum_boole]
      rfl
    calc _ ≤ ((∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ), (S.filter (fun p =>
          dist1 ((((ct.Pl (ct.lb k)).eval (ct.zc s x M p.1 t t' ω + (ct.Q : ℤ) * p.2) : ℤ) : ℝ) /
            (ct.b : ℝ) ^ (s.lo k)) ≤ ct.Xr ^ (-c4))).card : ℕ) : ℝ) := by exact_mod_cast h1
      _ = _ := by push_cast; exact Finset.sum_congr rfl fun ω _ => h2 ω
  -- multiply by the law and sum
  have hL0 : ∀ x M u t t', 0 ≤ claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' :=
    fun x M u t t' => claimP_high_bands_deleted_lawK_nonneg ct hZ s _ x M u t t'
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
    Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ =>
      mul_le_mul_of_nonneg_left (hpt x M u t t') (hL0 x M u t t')).trans (le_of_eq ?_)
  have hdist : ∀ x M u t t', claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
      ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        (claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          ∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, g ω x M t t' u' =
      ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        ((claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          ∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, g ω x M t t' u') :=
    fun x M u t t' => Finset.mul_sum _ _ _
  simp only [hdist]
  rw [claim_high_bands_deleted_sum6]
  refine Finset.sum_congr rfl fun ω hω => ?_
  unfold claimP_high_bands_deleted_Qw claimP_high_bands_deleted_Aw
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
  have e1 : ∀ u ∈ ct.ubox, claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
      ((claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
        ∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, g ω x M t t' u') =
      ∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u,
        (claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          (claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u' t t' * g ω x M t t' u') := by
    intro u hu
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' hu' => ?_
    have hagree := ((claim_high_bands_deleted_T_mem ct _ u u').1 hu').2
    rw [claimP_high_bands_deleted_lawK_agree ct s ((k : ℕ) + 1) (s.band k) hband x M u u' hagree t t']
    ring
  rw [Finset.sum_congr rfl e1]
  have hswap : ∑ u ∈ ct.ubox, ∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u,
        (claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          (claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u' t t' * g ω x M t t' u')
      = ∑ u' ∈ ct.ubox, ∑ u ∈ claim_high_bands_deleted_T ct (s.band k) u',
        (claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          (claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u' t t' * g ω x M t t' u') := by
    refine Finset.sum_comm' fun u u' => ?_
    simp only [claim_high_bands_deleted_T_mem]
    constructor
    · rintro ⟨hu, hu', hvu⟩; exact ⟨⟨hu, fun h hh => (hvu h hh).symm⟩, hu'⟩
    · rintro ⟨⟨hu, huv⟩, hu'⟩; exact ⟨hu, hu', fun h hh => (huv h hh).symm⟩
  rw [hswap]
  refine Finset.sum_congr rfl fun u' hu' => ?_
  rw [Finset.sum_const, nsmul_eq_mul, claim_high_bands_deleted_T_card ct _ u' hu']
  rw [hg]
  field_simp

theorem claimP_high_bands_deleted_gb_step (ct : QQ) (hZ : ∀ x M, 0 ≤ ct.wt x M) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y)
    {N : ℕ}
    (s : Sched ct.H N) (ii : Bool) (hOK : ct.SchedOK s) (hINT : claimP_high_bands_deleted_INT ct s)
    (ω : Fin N → Bool) (j : Fin N) (l : ℕ) (c4 : ℝ) :
    claimP_high_bands_deleted_Qw ct s ii ω ((j : ℕ) + 1) l c4 ≤
      claimP_high_bands_deleted_Qw ct s ii ω j l c4 + 2 * claimP_high_bands_deleted_mass ct * ((ct.G (s.band j) : ℝ) / ct.R (s.band j)) := by
  set bb : Fin ct.H := s.band j with hbb
  have hsort := hINT.1
  have hband : ∀ i : Fin N, (i : ℕ) < (j : ℕ) → (s.band i : ℕ) ≤ (bb : ℕ) := by
    intro i hi; exact hsort i j (Fin.le_def.2 hi.le)
  set F : ℤ → ℕ → (Fin N → ℕ) → (Fin N → ℕ) → (Fin ct.H → ℕ) → ℤ → ℝ :=
    fun x M t t' u n => (ct.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range ct.Y, claimP_high_bands_deleted_mk ct ii l c4
      (ct.zc s x M u t t' (claim_high_bands_deleted_wcut ω j) + ct.q bb M * n + (ct.Q : ℤ) * y)
    with hF
  have hmk0 : ∀ n, 0 ≤ claimP_high_bands_deleted_mk ct ii l c4 n := by
    intro n; unfold claimP_high_bands_deleted_mk; split_ifs <;> norm_num
  have hmk1 : ∀ n, claimP_high_bands_deleted_mk ct ii l c4 n ≤ 1 := by
    intro n; unfold claimP_high_bands_deleted_mk; split_ifs <;> norm_num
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
    rw [claim_high_bands_deleted_zc_coord ct s x M w bb hw v t t']
    congr 1; push_cast; ring
  have hAj : ∀ x M u t t', claimP_high_bands_deleted_Aw ct s ii ω j l c4 x M u t t' = F x M t t' u 0 := by
    intro x M u t t'
    simp only [hF, claimP_high_bands_deleted_Aw, mul_zero, add_zero]
  have hAj1 : ∀ x M u t t' (a b : ℕ), claimP_high_bands_deleted_Aw ct s ii ω ((j : ℕ) + 1) l c4 x M u
      (Function.update t j a) (Function.update t' j b) =
      if ω j then F x M t t' u ((a : ℤ) - b) else F x M t t' u 0 := by
    intro x M u t t' a b
    unfold claimP_high_bands_deleted_Aw
    rw [claim_high_bands_deleted_zc_cut]
    split_ifs with hω
    · rfl
    · simp only [hF, mul_zero, add_zero]
  have hDsum : ∀ x M u t t', ∑ a ∈ Finset.range (ct.G bb),
      claimP_high_bands_deleted_D ct s j x M u t t' a = 1 := fun x M u t t' =>
    claimP_high_bands_deleted_dlaw_sum ct hG _ _ _ _ _
  have hD0 : ∀ x M u t t' a, 0 ≤ claimP_high_bands_deleted_D ct s j x M u t t' a :=
    fun x M u t t' a => claim_high_bands_deleted_dlaw_nonneg _ _ _ _ _ _
  -- per `(x, M)`
  have hxM : ∀ x M, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      claimP_high_bands_deleted_lawK ct s ((j : ℕ) + 1) x M u t t' *
        claimP_high_bands_deleted_Aw ct s ii ω ((j : ℕ) + 1) l c4 x M u t t' ≤
      ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
        claimP_high_bands_deleted_lawK ct s j x M u t t' *
          claimP_high_bands_deleted_Aw ct s ii ω j l c4 x M u t t' +
      2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
        claimP_high_bands_deleted_lawK ct s j x M u t t' := by
    intro x M
    have hre : ∀ u, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
        claimP_high_bands_deleted_lawK ct s ((j : ℕ) + 1) x M u t t' *
          claimP_high_bands_deleted_Aw ct s ii ω ((j : ℕ) + 1) l c4 x M u t t' =
        ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claimP_high_bands_deleted_lawK ct s j x M u t t' *
          ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            claimP_high_bands_deleted_D ct s j x M u t t' a *
              claimP_high_bands_deleted_D ct s j x M u t t' b *
                (if ω j then F x M t t' u ((a : ℤ) - b) else F x M t t' u 0) := by
      intro u
      rw [claimP_high_bands_deleted_reindex ct hG s hOK hsort j x M u]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hAj1]
    rw [Finset.sum_congr rfl fun u _ => hre u]
    have hGR0 : (0 : ℝ) ≤ 2 * ((ct.G bb : ℝ) / ct.R bb) := by positivity
    by_cases hω : ω j = true
    · simp only [hω, if_true]
      -- move `u` inside
      rw [claim_high_bands_deleted_sum3]
      have hL0 : ∀ u t t', 0 ≤ claimP_high_bands_deleted_lawK ct s j x M u t t' :=
        fun u t t' => claimP_high_bands_deleted_lawK_nonneg ct hZ s j x M u t t'
      have key : ∀ t ∈ ct.tbox s, ∀ t' ∈ ct.tbox s, ∑ u ∈ ct.ubox,
          claimP_high_bands_deleted_lawK ct s j x M u t t' *
            ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              claimP_high_bands_deleted_D ct s j x M u t t' a *
                claimP_high_bands_deleted_D ct s j x M u t t' b * F x M t t' u ((a : ℤ) - b)
          ≤ ∑ u ∈ ct.ubox, claimP_high_bands_deleted_lawK ct s j x M u t t' * F x M t t' u 0 +
            2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, claimP_high_bands_deleted_lawK ct s j x M u t t' := by
        intro t _ t' _
        set c : ℕ → ℕ → (Fin ct.H → ℕ) → ℝ := fun a b u =>
          claimP_high_bands_deleted_lawK ct s j x M u t t' *
            (claimP_high_bands_deleted_D ct s j x M u t t' a * claimP_high_bands_deleted_D ct s j x M u t t' b)
          with hc
        have hcb : ∀ a b u v, (∀ i, i ≠ bb → u i = v i) → c a b u = c a b v := by
          intro a b u v huv
          have hagree : ∀ h : Fin ct.H, (h : ℕ) < (bb : ℕ) → v h = u h :=
            fun h hh => (huv h (fun e => by rw [e] at hh; exact lt_irrefl _ hh)).symm
          simp only [hc, claimP_high_bands_deleted_D]
          rw [claimP_high_bands_deleted_lawK_agree ct s j bb hband x M u v hagree t t',
            claim_high_bands_deleted_cornerPos_agree ct s j x M u v
              (fun h hh => hagree h (Fin.lt_def.1 hh)) t t']
        have hc0 : ∀ a b u, 0 ≤ c a b u := fun a b u =>
          mul_nonneg (hL0 u t t') (mul_nonneg (hD0 x M u t t' a) (hD0 x M u t t' b))
        have hab : ∀ a ∈ Finset.range (ct.G bb), ∀ b ∈ Finset.range (ct.G bb),
            ∑ u ∈ ct.ubox, c a b u * F x M t t' u ((a : ℤ) - b) ≤
              ∑ u ∈ ct.ubox, c a b u * F x M t t' u 0 +
                2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, c a b u := by
          intro a ha b hb
          have h := claim_high_bands_deleted_absorb ct bb (hR bb) (c a b) (hc0 a b) (hcb a b)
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
        have e1 : ∑ u ∈ ct.ubox, claimP_high_bands_deleted_lawK ct s j x M u t t' *
            ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              claimP_high_bands_deleted_D ct s j x M u t t' a *
                claimP_high_bands_deleted_D ct s j x M u t t' b * F x M t t' u ((a : ℤ) - b) =
            ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              ∑ u ∈ ct.ubox, c a b u * F x M t t' u ((a : ℤ) - b) := by
          simp only [Finset.mul_sum]
          rw [claim_high_bands_deleted_sum3]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun u _ => ?_
          simp only [hc]; ring
        have hDD : ∀ u, ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            claimP_high_bands_deleted_D ct s j x M u t t' a *
              claimP_high_bands_deleted_D ct s j x M u t t' b = 1 := by
          intro u
          rw [← Finset.sum_mul_sum, hDsum]; norm_num
        have e2 : ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            ∑ u ∈ ct.ubox, c a b u * F x M t t' u 0 =
            ∑ u ∈ ct.ubox, claimP_high_bands_deleted_lawK ct s j x M u t t' * F x M t t' u 0 := by
          rw [← claim_high_bands_deleted_sum3]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [hc]
          have := hDD u
          calc _ = claimP_high_bands_deleted_lawK ct s j x M u t t' * F x M t t' u 0 *
                ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
                  claimP_high_bands_deleted_D ct s j x M u t t' a *
                    claimP_high_bands_deleted_D ct s j x M u t t' b := by
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                ring
            _ = _ := by rw [this, mul_one]
        have e3 : ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            ∑ u ∈ ct.ubox, c a b u = ∑ u ∈ ct.ubox, claimP_high_bands_deleted_lawK ct s j x M u t t' := by
          rw [← claim_high_bands_deleted_sum3]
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
            (∑ u ∈ ct.ubox, claimP_high_bands_deleted_lawK ct s j x M u t t' * F x M t t' u 0 +
              2 * ((ct.G bb : ℝ) / ct.R bb) *
                ∑ u ∈ ct.ubox, claimP_high_bands_deleted_lawK ct s j x M u t t') :=
            Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun t' ht' => key t ht t' ht'
        _ = _ := by
            have s1 := claim_high_bands_deleted_sum3 ct.ubox (ct.tbox s) (ct.tbox s)
              (fun u t t' => claimP_high_bands_deleted_lawK ct s j x M u t t' * F x M t t' u 0)
            have s2 := claim_high_bands_deleted_sum3 ct.ubox (ct.tbox s) (ct.tbox s)
              (fun u t t' => claimP_high_bands_deleted_lawK ct s j x M u t t')
            simp only [hAj]
            rw [s1, s2]
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
    · have hωf : ω j = false := by simpa using hω
      simp only [hωf, Bool.false_eq_true, if_false]
      have hsame : ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          claimP_high_bands_deleted_lawK ct s j x M u t t' *
            ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              claimP_high_bands_deleted_D ct s j x M u t t' a *
                claimP_high_bands_deleted_D ct s j x M u t t' b * F x M t t' u 0 =
          ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
            claimP_high_bands_deleted_lawK ct s j x M u t t' *
              claimP_high_bands_deleted_Aw ct s ii ω j l c4 x M u t t' := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun t' _ => ?_
        rw [hAj]
        congr 1
        have hDD : ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            claimP_high_bands_deleted_D ct s j x M u t t' a *
              claimP_high_bands_deleted_D ct s j x M u t t' b = 1 := by
          rw [← Finset.sum_mul_sum, hDsum]; norm_num
        simp only [← Finset.sum_mul]
        rw [hDD, one_mul]
      rw [hsame]
      have : 0 ≤ ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          claimP_high_bands_deleted_lawK ct s j x M u t t' :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
          claimP_high_bands_deleted_lawK_nonneg ct hZ s j x M u t t'
      nlinarith
  -- sum over `(x, M)`
  have hmass := claimP_high_bands_deleted_mass_le ct hZ hR hG s hOK hsort j j.2.le
  unfold claimP_high_bands_deleted_Qw
  calc _ ≤ ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.b * ct.Xn), ∑ M ∈ ct.Mset,
        (∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          claimP_high_bands_deleted_lawK ct s j x M u t t' *
            claimP_high_bands_deleted_Aw ct s ii ω j l c4 x M u t t' +
        2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          claimP_high_bands_deleted_lawK ct s j x M u t t') :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hxM x M
    _ = (∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.b * ct.Xn), ∑ M ∈ ct.Mset,
          ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
            claimP_high_bands_deleted_lawK ct s j x M u t t' *
              claimP_high_bands_deleted_Aw ct s ii ω j l c4 x M u t t') +
        2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.b * ct.Xn),
          ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
            claimP_high_bands_deleted_lawK ct s j x M u t t' := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by
        have hGR0 : (0 : ℝ) ≤ 2 * ((ct.G bb : ℝ) / ct.R bb) := by positivity
        have := mul_le_mul_of_nonneg_left hmass hGR0
        linarith

/-- the stage-`0` marked mass is the model-law marked mass (restricted to `x ∈ [X, 2X)`). -/
theorem claimP_high_bands_deleted_lawK0_sum (ct : QQ) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (c : (Fin ct.H → ℕ) → ℝ) :
    ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      claimP_high_bands_deleted_lawK ct s 0 x M u t t' * c u =
        ct.wt x M * ((∏ h : Fin ct.H, (ct.R h : ℝ))⁻¹ * ∑ u ∈ ct.ubox, c u) := by
  have h0t : (0 : Fin N → ℕ) ∈ ct.tbox s := by
    unfold Ctx.tbox; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  simp only [claimP_high_bands_deleted_lawK0]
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
      ct.wt x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) * c u
      = ct.wt x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * c u := by
    intro u
    rw [← hts (ct.wt x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * c u)]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    ring
  rw [Finset.sum_congr rfl fun u _ => e u, ← Finset.mul_sum, Finset.prod_inv_distrib]
  ring

theorem claimP_high_bands_deleted_gb_zero (ct : QQ) (hZ : ∀ x M, 0 ≤ ct.wt x M) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (s : Sched ct.H N) (ii : Bool) (ω : Fin N → Bool) (l : ℕ) (c4 : ℝ) :
    claimP_high_bands_deleted_Qw ct s ii ω 0 l c4 ≤
      ∑ x ∈ Finset.range (4 * ct.b * ct.Xn), ∑ M ∈ ct.Mset, ct.wt x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 ((((ct.Pl ii).eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l)
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) := by
  unfold claimP_high_bands_deleted_Qw
  have hcut : claim_high_bands_deleted_wcut ω 0 = fun _ => false := by
    funext i; unfold claim_high_bands_deleted_wcut; simp
  have hA : ∀ x M u t t', claimP_high_bands_deleted_Aw ct s ii ω 0 l c4 x M u t t' =
      (ct.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range ct.Y, claimP_high_bands_deleted_mk ct ii l c4 (ct.pos x M u y) := by
    intro x M u t t'
    unfold claimP_high_bands_deleted_Aw
    rw [hcut]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold Ctx.zc Ctx.pos
    simp
  simp only [hA]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ =>
    claimP_high_bands_deleted_lawK0_sum ct hR hG s x M _]
  rw [show (2 * (ct.b : ℤ) * (ct.Xn : ℤ)) = ((2 * ct.b * ct.Xn : ℕ) : ℤ) by push_cast; ring,
    claim_high_bands_deleted_Ico_cast]
  have hcard : ∀ (x : ℤ) (M : ℕ), (∏ h : Fin ct.H, (ct.R h : ℝ))⁻¹ * ∑ u ∈ ct.ubox,
      (ct.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range ct.Y, claimP_high_bands_deleted_mk ct ii l c4 (ct.pos x M u y) =
      (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 ((((ct.Pl ii).eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l)
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) := by
    intro x M
    rw [← Finset.mul_sum]
    have : ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, claimP_high_bands_deleted_mk ct ii l c4 (ct.pos x M u y)
        = (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 ((((ct.Pl ii).eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l)
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) := by
      rw [← Finset.sum_product' (f := fun u y => claimP_high_bands_deleted_mk ct ii l c4 (ct.pos x M u y))]
      unfold claimP_high_bands_deleted_mk
      rw [Finset.sum_boole]
    rw [this]
    field_simp
  simp only [hcard]
  have hden : 0 ≤ (∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y :=
    mul_nonneg (Finset.prod_nonneg fun h _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
  simp only [mul_div_assoc]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]
    have : 2 * ct.b * ct.Xn ≤ 4 * ct.b * ct.Xn := by
      apply Nat.mul_le_mul_right; omega
    omega
  · intro x _ _
    exact Finset.sum_nonneg fun M _ => mul_nonneg
      (hZ _ _) (div_nonneg (Nat.cast_nonneg _) hden)

/-- the model-law marked mass of label `ii` at the lower edge `l`. -/
def claimP_high_bands_deleted_Gd (ct : QQ) (ii : Bool) (l : ℕ) (c4 : ℝ) : ℝ :=
  ∑ x ∈ Finset.range (4 * ct.b * ct.Xn), ∑ M ∈ ct.Mset, ct.wt x M *
    (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
      dist1 ((((ct.Pl ii).eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l)
        ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
      ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y)

/-- §6 ¶6 ("integrate the last coordinate first, then work backwards"): the marked mass in the
stage-`(k+1)` law is at most `2^N` (copies `ω`) times the marked mass of the model law (`x, M`
from `W/Z`, `u, y` uniform, no draws) at the lower edge `lo_k`, plus `O(N ∑_h G_h/R_h)`.
For each copy, the draw shifts are absorbed from the last step backwards into the uniform
coordinate of their band (cost `≤ 2 G_h/R_h` per shift against the stage mass `≤ 2`); the laws of
the remaining steps do not read that coordinate, and the absorbed draws then integrate out. -/
theorem claimP_high_bands_deleted_guard_backward (ct : QQ) (hZ : ∀ x M, 0 ≤ ct.wt x M)
    (hR : ∀ h, 1 ≤ ct.R h) (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y)
    {N : ℕ}
    (s : Sched ct.H N) (hOK : ct.SchedOK s) (hINT : claimP_high_bands_deleted_INT ct s)
    (k : Fin N) (c4 : ℝ) :
    ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.b * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
      ∑ t' ∈ ct.tbox s, claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        claimP_high_bands_deleted_mfrac ct s k c4 x M u t t'
    ≤ 2 ^ N * (claimP_high_bands_deleted_Gd ct (ct.lb k) (s.lo k) c4
        + 2 * claimP_high_bands_deleted_mass ct * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) := by
  unfold claimP_high_bands_deleted_Gd
  have hm0 : 0 ≤ claimP_high_bands_deleted_mass ct := by
    unfold claimP_high_bands_deleted_mass
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => hZ _ _
  have hstepw : ∀ ω, ∀ j ≤ N, claimP_high_bands_deleted_Qw ct s (ct.lb k) ω j (s.lo k) c4 ≤
      claimP_high_bands_deleted_Qw ct s (ct.lb k) ω 0 (s.lo k) c4 + 2 * claimP_high_bands_deleted_mass ct * j * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by
    intro ω j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := claimP_high_bands_deleted_gb_step ct hZ hR hG hY s (ct.lb k) hOK hINT ω ⟨j, hj⟩ (s.lo k) c4
      have h2 := ih (by omega)
      have h3 : (ct.G (s.band ⟨j, hj⟩) : ℝ) / ct.R (s.band ⟨j, hj⟩) ≤
          ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h :=
        Finset.single_le_sum (f := fun h : Fin ct.H => (ct.G h : ℝ) / ct.R h)
          (fun h _ => by positivity) (Finset.mem_univ _)
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * claimP_high_bands_deleted_mass ct)
      push_cast
      simp only [] at h1
      linarith
  have hsum0 : 0 ≤ ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by positivity
  set Gd := ∑ x ∈ Finset.range (4 * ct.b * ct.Xn), ∑ M ∈ ct.Mset, ct.wt x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 ((((ct.Pl (ct.lb k)).eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ (s.lo k))
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) with hGd
  have hone : ∀ ω, claimP_high_bands_deleted_Qw ct s (ct.lb k) ω ((k : ℕ) + 1) (s.lo k) c4 ≤
      Gd + 2 * claimP_high_bands_deleted_mass ct * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by
    intro ω
    have h1 := hstepw ω ((k : ℕ) + 1) (by omega)
    have h2 := claimP_high_bands_deleted_gb_zero ct hZ hR hG s (ct.lb k) ω (s.lo k) c4
    have hk : ((k : ℕ) + 1 : ℝ) ≤ N := by exact_mod_cast k.2
    have h5 := mul_le_mul_of_nonneg_left hk (by positivity :
      (0 : ℝ) ≤ 2 * claimP_high_bands_deleted_mass ct * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h)
    push_cast at h1
    nlinarith
  refine (claimP_high_bands_deleted_gb_union ct hZ hR hY s hINT k c4).trans ?_
  calc _ ≤ ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        (Gd + 2 * claimP_high_bands_deleted_mass ct * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) := Finset.sum_le_sum fun ω _ => hone ω
    _ = (claim_high_bands_deleted_Om (N := N) (k : ℕ)).card *
        (Gd + 2 * claimP_high_bands_deleted_mass ct * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ N * (Gd + 2 * claimP_high_bands_deleted_mass ct * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) := by
        apply mul_le_mul_of_nonneg_right _ ?_
        · have := Finset.card_le_univ (claim_high_bands_deleted_Om (N := N) (k : ℕ))
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
          exact_mod_cast this
        · have hGd0 : 0 ≤ Gd := by
            rw [hGd]
            exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ =>
              div_nonneg (mul_nonneg (hZ _ _)
                (Nat.cast_nonneg _)) (by positivity)
          positivity

theorem claimP_high_bands_deleted_sum_lab (D : Finset (Bool × ℕ × ℕ)) (i : Bool) (f : ℕ × ℕ → ℝ) :
    ∑ w ∈ D.filter (fun w => w.1 = i), f w.2 =
      ∑ v ∈ (D.filter (fun w => w.1 = i)).image (fun w => w.2), f v := by
  rw [Finset.sum_image]
  intro x hx y hy hxy
  have hx' := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
  have hy' := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
  exact Prod.ext (hx'.2.trans hy'.2.symm) hxy

/-- after all deletions the phase of a copy is the low part (both labels). -/
theorem claimP_high_bands_deleted_Fd_eq_Flow (ct : QQ) (hb : 2 ≤ ct.b) {N : ℕ} (s : Sched ct.H N)
    (ω : Fin N → Bool) (γ : ℝ) (Rp : ℝ[X]) (n : ℤ)
    (hW1 : ∀ w ∈ claimP_high_bands_deleted_dels ct s N ω,
      2 * ct.A ≤ w.2.1 ∧ w.2.1 < w.2.2 ∧ w.2.2 ≤ ct.tp)
    (hW2 : ∀ i : Bool, ∀ m : ℕ, 2 * ct.A ≤ m → m < ct.tp →
      ∃! w : Bool × ℕ × ℕ, w ∈ claimP_high_bands_deleted_dels ct s N ω ∧ w.1 = i ∧
        w.2.1 ≤ m ∧ m < w.2.2)
    (h0 : ∀ i, 0 ≤ (ct.Pl i).eval n) (h1 : ∀ i, (ct.Pl i).eval n < (ct.b : ℤ) ^ ct.tp) :
    claimP_high_bands_deleted_Fd ct s N ω γ Rp n = ct.Flq γ Rp n := by
  set D := claimP_high_bands_deleted_dels ct s N ω with hD
  have hsplit : ∀ i : Bool, (Spec.sb ct.b ((ct.Pl i).eval n) : ℝ) =
      Spec.sb ct.b ((ct.Pl i).eval n % (ct.b : ℤ) ^ (2 * ct.A)) +
        ∑ w ∈ D.filter (fun w => w.1 = i),
          (Spec.sb ct.b (H4.word ct.b w.2.1 w.2.2 ((ct.Pl i).eval n)) : ℝ) := by
    intro i
    rw [claimP_high_bands_deleted_sum_lab D i
      (fun v => (Spec.sb ct.b (H4.word ct.b v.1 v.2 ((ct.Pl i).eval n)) : ℝ))]
    refine claim_high_bands_deleted_sb_tile ct.b hb _ (h0 i) (2 * ct.A) ct.tp (h1 i) _ ?_ ?_
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
      exact hW1 w (Finset.mem_filter.1 hw).1
    · intro m hm1 hm2
      obtain ⟨w, ⟨hw, hwi, hw1, hw2⟩, hu⟩ := hW2 i m hm1 hm2
      refine ⟨w.2, ⟨Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hw, hwi⟩, rfl⟩, hw1, hw2⟩, ?_⟩
      rintro v ⟨hv, hv1, hv2⟩
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hv
      have := hu w' ⟨(Finset.mem_filter.1 hw').1, (Finset.mem_filter.1 hw').2, hv1, hv2⟩
      rw [this]
  have hS : ∑ w ∈ D, claimP_high_bands_deleted_sg w.1 *
        (Spec.sb ct.b (H4.word ct.b w.2.1 w.2.2 ((ct.Pl w.1).eval n)) : ℝ) =
      ∑ w ∈ D.filter (fun w => w.1 = false),
          (Spec.sb ct.b (H4.word ct.b w.2.1 w.2.2 ((ct.Pl false).eval n)) : ℝ) -
        ∑ w ∈ D.filter (fun w => w.1 = true),
          (Spec.sb ct.b (H4.word ct.b w.2.1 w.2.2 ((ct.Pl true).eval n)) : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not D (fun w => w.1 = false)]
    have e2 : D.filter (fun w => ¬ w.1 = false) = D.filter (fun w => w.1 = true) :=
      Finset.filter_congr fun w _ => by simp
    rw [e2, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [(Finset.mem_filter.1 hw).2]; simp [claimP_high_bands_deleted_sg]
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [(Finset.mem_filter.1 hw).2]; simp [claimP_high_bands_deleted_sg]
  unfold claimP_high_bands_deleted_Fd claimP_high_bands_deleted_Q.Fq claimP_high_bands_deleted_Q.Flq
  rw [← hD, claim_high_bands_deleted_e_add, hS, hsplit false, hsplit true]
  congr 1; ring

theorem claimP_high_bands_deleted_bands_tile (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands)
    (sv : ℝ) (hB : BandsOKP P pr ν sv bd) : ∀ m, 2 * Aex ν ≤ m → m < topP P.natDegree ν sv pr.CP →
      ∃! h, h < bd.H ∧ bd.bot h ≤ m ∧ m < bd.top h := by
  obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hB
  have hDl : 0 ≤ Dl P.natDegree pr := by unfold Dl lam; positivity
  have hbt : ∀ h, h < bd.H → bd.bot h ≤ bd.top h := by
    intro h hh
    have h1 := (hlen h hh).1
    have : (bd.bot h : ℝ) ≤ bd.top h := by
      have : 0 ≤ Dl P.natDegree pr * ν / 4 := by positivity
      linarith
    exact_mod_cast this
  have hmono : ∀ d h1, h1 + 1 + d < bd.H → bd.top h1 ≤ bd.bot (h1 + 1 + d) := by
    intro d
    induction d with
    | zero => intro h1 hh; rw [add_zero, ← hcont h1 (by omega)]
    | succ d ih =>
      intro h1 hh
      have := ih h1 (by omega)
      have h2 := hbt (h1 + 1 + d) (by omega)
      rw [show h1 + 1 + (d + 1) = (h1 + 1 + d) + 1 by ring, ← hcont (h1 + 1 + d) (by omega)]
      omega
  have hlt : ∀ h1 h2, h1 < h2 → h2 < bd.H → bd.top h1 ≤ bd.bot h2 := by
    intro h1 h2 h12 h2H
    have := hmono (h2 - h1 - 1) h1 (by omega)
    rwa [show h1 + 1 + (h2 - h1 - 1) = h2 by omega] at this
  intro m hm1 hm2
  set hg := Nat.findGreatest (fun h => bd.bot h ≤ m) (bd.H - 1) with hhg
  have hP0 : bd.bot 0 ≤ m := by rw [hbot]; exact hm1
  have hspec : bd.bot hg ≤ m := Nat.findGreatest_spec (P := fun h => bd.bot h ≤ m) (Nat.zero_le _) hP0
  have hgle : hg ≤ bd.H - 1 := Nat.findGreatest_le _
  have htopg : m < bd.top hg := by
    by_cases hlast : hg = bd.H - 1
    · rw [hlast, htop]; exact hm2
    · have hnext : ¬ bd.bot (hg + 1) ≤ m :=
        Nat.findGreatest_is_greatest (P := fun h => bd.bot h ≤ m) (Nat.lt_succ_self hg) (by omega)
      rw [hcont hg (by omega)]; omega
  refine ⟨hg, ⟨by omega, hspec, htopg⟩, ?_⟩
  · rintro h ⟨hh, hb1, hb2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · have := hlt h hg h' (by omega); omega
    · have := hlt hg h h' hh; omega

/-! ## Named sub-lemmas (the analytic content of INT §6) -/

/-- the band count is bounded (bands have length `≥ Δν/4` and tile `[2A, ⌈d(1+t)ν⌉ + C_P)`). -/
theorem claimP_high_bands_deleted_Hbound (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (pr : Prm)
    (hm : 1 ≤ pr.m) (ν : ℕ) (sv : ℝ) (hs0 : 0 ≤ sv) (hs2 : sv ≤ 2) (bd : Bands)
    (hB : BandsOKP P pr ν sv bd) (hCPν : pr.CP ≤ ν) (hν1 : 1 ≤ ν) :
    bd.H ≤ ⌈4 * (3 * (P.natDegree : ℝ) + 3) / Dl P.natDegree pr⌉₊ := by
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  have hm1 : (1 : ℝ) ≤ pr.m := by exact_mod_cast hm
  have hΔ : 0 < Dl P.natDegree pr := by unfold Dl lam; positivity
  obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hB
  have tele : ∀ n, n < bd.H → ∑ h ∈ Finset.range (n + 1),
      ((bd.top h : ℝ) - bd.bot h) = bd.top n - bd.bot 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
      ring
  have hsum := tele (bd.H - 1) (by omega)
  rw [show bd.H - 1 + 1 = bd.H by omega, htop, hbot] at hsum
  have hlow : ∀ h ∈ Finset.range bd.H,
      Dl P.natDegree pr * ν / 4 ≤ (bd.top h : ℝ) - bd.bot h :=
    fun h hh => (hlen h (Finset.mem_range.1 hh)).1
  have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
  rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  have hCPr : (pr.CP : ℝ) ≤ ν := by exact_mod_cast hCPν
  have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
  have htp : ((topP P.natDegree ν sv pr.CP : ℕ) : ℝ) ≤ (3 * (P.natDegree : ℝ) + 3) * ν := by
    unfold topP
    push_cast
    have h1 : (⌈(P.natDegree : ℝ) * (1 + sv) * ν⌉₊ : ℝ) < (P.natDegree : ℝ) * (1 + sv) * ν + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (P.natDegree : ℝ) * (1 + sv) * ν ≤ (P.natDegree : ℝ) * 3 * ν := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hd0.le; linarith
    nlinarith
  push_cast at hcn hA
  have key : (bd.H : ℝ) * (Dl P.natDegree pr * ν) ≤ 4 * ((3 * (P.natDegree : ℝ) + 3) * ν) := by
    nlinarith
  have hle : (bd.H : ℝ) ≤ 4 * (3 * (P.natDegree : ℝ) + 3) / Dl P.natDegree pr := by
    rw [le_div_iff₀ hΔ]
    have hν0 : (0 : ℝ) < ν := by linarith
    nlinarith
  exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))

theorem claimP_high_bands_deleted_bot_ge (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands)
    (sv : ℝ) (hB : BandsOKP P pr ν sv bd) : ∀ h, h < bd.H → 2 * Aex ν ≤ bd.bot h := by
  obtain ⟨_, hbot, _, hcont, hlen⟩ := hB
  have hDl : 0 ≤ Dl P.natDegree pr := by unfold Dl lam; positivity
  intro h
  induction h with
  | zero => intro _; rw [hbot]
  | succ h ih =>
    intro hh
    rw [← hcont h hh]
    have h1 := (hlen h (by omega)).1
    have : (bd.bot h : ℝ) ≤ bd.top h := by
      have : 0 ≤ Dl P.natDegree pr * ν / 4 := by positivity
      linarith
    have : bd.bot h ≤ bd.top h := by exact_mod_cast this
    exact (ih (by omega)).trans this

theorem claimP_high_bands_deleted_top_le (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands)
    (sv : ℝ) (hB : BandsOKP P pr ν sv bd) : ∀ h, h < bd.H → bd.top h ≤ topP P.natDegree ν sv pr.CP := by
  obtain ⟨hH1, _, htop, hcont, hlen⟩ := hB
  have hDl : 0 ≤ Dl P.natDegree pr := by unfold Dl lam; positivity
  have step : ∀ h, h + 1 < bd.H → bd.top h ≤ bd.top (h + 1) := by
    intro h hh
    rw [hcont h hh]
    have h1 := (hlen (h + 1) hh).1
    have : (bd.bot (h + 1) : ℝ) ≤ bd.top (h + 1) := by
      have : 0 ≤ Dl P.natDegree pr * ν / 4 := by positivity
      linarith
    exact_mod_cast this
  have key : ∀ n h, h + n = bd.H - 1 → bd.top h ≤ bd.top (bd.H - 1) := by
    intro n
    induction n with
    | zero => intro h hh; rw [← hh]; simp
    | succ n ih =>
      intro h hh
      exact (step h (by omega)).trans (ih (h + 1) (by omega))
  intro h hh
  rw [← htop]
  exact key (bd.H - 1 - h) h (by omega)

theorem claimP_high_bands_deleted_a_le (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands)
    (hE : HaightOK P.natDegree pr.m pr.E) (ha1 : lam P.natDegree ≤ pr.a0)
    (ha2 : pr.a0 ≤ 2 * lam P.natDegree) (sv : ℝ) (hB : BandsOKP P pr ν sv bd) :
    ∀ h, h < bd.H → (bd.a h : ℝ) ≤ 3 * lam P.natDegree * ν := by
  intro h hh
  obtain ⟨_, _, _, _, hlen⟩ := hB
  obtain ⟨_, _, _, _, l, _, _, e, he, e', _, _, hae⟩ := hlen h hh
  have hm : 1 ≤ pr.m := hE.1
  have hlt : e < pr.m ^ pr.k := by
    unfold digitSet at he
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 he
    rw [Fintype.mem_piFinset] at hc
    exact claim_high_bands_deleted_digit_lt pr.m pr.k c (fun i => hE.2.1 (c i) (hc i))
  have hmk : (0 : ℝ) < (pr.m : ℝ) ^ pr.k := by
    have : (0 : ℝ) < pr.m := by exact_mod_cast hm
    positivity
  have hnn : 0 ≤ (pr.a0 + lam P.natDegree * e / (pr.m : ℝ) ^ pr.k) * ν := by
    have : 0 ≤ lam P.natDegree * e / (pr.m : ℝ) ^ pr.k := by
      unfold lam at *; positivity
    have : 0 ≤ pr.a0 := by have : 0 ≤ lam P.natDegree := by unfold lam; positivity
                           linarith
    positivity
  rw [hae]
  refine (Nat.floor_le hnn).trans ?_
  have hν : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have hfrac : (e : ℝ) / (pr.m : ℝ) ^ pr.k ≤ 1 := by
    rw [div_le_one hmk]; exact_mod_cast hlt.le
  have : lam P.natDegree * e / (pr.m : ℝ) ^ pr.k ≤ lam P.natDegree := by
    rw [mul_div_assoc]
    have : 0 ≤ lam P.natDegree := by unfold lam; positivity
    nlinarith
  nlinarith


/-! ## Stage inequalities at one context -/

/-- §6 ¶5 second half at a sample (`word_agree` + `inner_diff`). -/
theorem claimP_high_bands_deleted_cancel_point (ct : QQ) (hb2 : 2 ≤ ct.b) (hR : ∀ h, 1 ≤ ct.R h)
    (hY : 1 ≤ ct.Y) {N : ℕ} (s : Sched ct.H N) (hOK : ct.SchedOK s)
    (hINT : claimP_high_bands_deleted_INT ct s) (k : Fin N) (c4 : ℝ) (γ : ℝ) (Rp : ℝ[X])
    (hsmall : ∀ i : Fin ct.H, (ct.R i : ℝ) + N * ct.G i ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20))
    (hCS : claimP_high_bands_deleted_CSP ct c4) (x : ℤ) (M : ℕ) (hM : M ∈ ct.Mset)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ht : t ∈ ct.tbox s) (ht' : t' ∈ ct.tbox s)
    (hL : claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' ≠ 0) :
    ‖claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t'‖ ≤
      ‖claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ Rp x M u t t'‖ +
        2 * claimP_high_bands_deleted_mfrac ct s k c4 x M u t t' :=
  claimP_high_bands_deleted_inner_diff ct hR hY s hINT.1 k γ Rp c4 x M u t t'
    (claimP_high_bands_deleted_word_agree ct hb2 hR hY s hOK hINT k c4 x M hM u t t' ht ht' hL
      hsmall hCS)

/-- the cancellation summed over the stage law. -/
theorem claimP_high_bands_deleted_cancel_ct (ct : QQ) (hZ : ∀ x M, 0 ≤ ct.wt x M) {N : ℕ}
    (s : Sched ct.H N) (k : Fin N) (c4 : ℝ) (γ : ℝ) (Rp : ℝ[X])
    (hpt : ∀ x : ℤ, ∀ M ∈ ct.Mset, ∀ u ∈ ct.ubox, ∀ t ∈ ct.tbox s, ∀ t' ∈ ct.tbox s,
      claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' ≠ 0 →
      ‖claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t'‖ ≤
        ‖claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ Rp x M u t t'‖ +
          2 * claimP_high_bands_deleted_mfrac ct s k c4 x M u t t') :
    claimP_high_bands_deleted_Phi ct s ((k : ℕ) + 1) k (s.band k) γ Rp ≤
      claimP_high_bands_deleted_Phi ct s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ Rp +
        2 * ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.b * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
          ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
            claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
              claimP_high_bands_deleted_mfrac ct s k c4 x M u t t' := by
  unfold claimP_high_bands_deleted_Phi
  have hstep : ∀ x M u t t', M ∈ ct.Mset → u ∈ ct.ubox → t ∈ ct.tbox s → t' ∈ ct.tbox s →
      claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        ‖claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t'‖ ≤
      claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        ‖claimP_high_bands_deleted_inner ct s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ Rp x M u t t'‖ +
      2 * (claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        claimP_high_bands_deleted_mfrac ct s k c4 x M u t t') := by
    intro x M u t t' hM hu ht ht'
    have hL0 := claimP_high_bands_deleted_lawK_nonneg ct hZ s ((k : ℕ) + 1) x M u t t'
    by_cases hL : claimP_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' = 0
    · rw [hL]; simp
    · have := mul_le_mul_of_nonneg_left (hpt x M hM u hu t ht t' ht' hL) hL0
      linarith
  have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.b * ct.Xn)) =>
    Finset.sum_le_sum fun M (hM : M ∈ ct.Mset) => Finset.sum_le_sum fun u (hu : u ∈ ct.ubox) =>
      Finset.sum_le_sum fun t (ht : t ∈ ct.tbox s) => Finset.sum_le_sum fun t' (ht' : t' ∈ ct.tbox s) =>
        hstep x M u t t' hM hu ht ht'
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  linarith

/-- §6 end at one context: after all steps only the low digits of both labels remain. -/
theorem claimP_high_bands_deleted_finish_ct (ct : QQ) (hbct : 2 ≤ ct.b) {N : ℕ}
    (s : Sched ct.H N) (hsINT : claimP_high_bands_deleted_INT ct s) (γ : ℝ) (Rp : ℝ[X])
    (hr : ∀ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.b * ct.Xn), ∀ M ∈ ct.Mset, ∀ u ∈ ct.ubox,
      ∀ t ∈ ct.tbox s, ∀ t' ∈ ct.tbox s, ∀ ω : Fin N → Bool, ∀ y < ct.Y, ∀ i : Bool,
        0 ≤ (ct.Pl i).eval (ct.zc s x M u t t' ω + (ct.Q : ℤ) * y) ∧
        (ct.Pl i).eval (ct.zc s x M u t t' ω + (ct.Q : ℤ) * y) < (ct.b : ℤ) ^ ct.tp) :
    claimP_high_bands_deleted_Phi ct s N N ct.H γ Rp =
      ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.b * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
        ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claimP_high_bands_deleted_lawK ct s N x M u t t' *
          ‖((ct.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range ct.Y,
            ∏ ω : Fin N → Bool, cpow ω (ct.Flq γ Rp (ct.zc s x M u t t' ω + (ct.Q : ℤ) * y))‖ := by
  unfold claimP_high_bands_deleted_Phi
  apply Finset.sum_congr rfl; intro x hx
  apply Finset.sum_congr rfl; intro M hM
  apply Finset.sum_congr rfl; intro u hu
  apply Finset.sum_congr rfl; intro t ht
  apply Finset.sum_congr rfl; intro t' ht'
  have hT : claim_high_bands_deleted_T ct ct.H u = {u} := by
    rw [claim_high_bands_deleted_T_eq ct ct.H u hu]
    rw [show (fun h : Fin ct.H => if (h : ℕ) < ct.H then ({u h} : Finset ℕ) else Finset.range (ct.R h))
        = fun h => {u h} from funext fun h => if_pos h.2]
    exact Fintype.piFinset_singleton u
  have hPc : claim_high_bands_deleted_Pc ct ct.H = 1 := by
    unfold claim_high_bands_deleted_Pc
    exact Finset.prod_eq_one fun h _ => if_neg (by have := h.2; omega)
  have hω : (Finset.univ.filter fun ω : Fin N → Bool => ∀ i : Fin N, N ≤ (i : ℕ) → ω i = false)
      = Finset.univ := Finset.filter_true_of_mem fun ω _ i hi => absurd i.2 (by omega)
  have hinner : claimP_high_bands_deleted_inner ct s N N ct.H γ Rp x M u t t' =
      ((ct.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range ct.Y,
        ∏ ω : Fin N → Bool, cpow ω (ct.Flq γ Rp (ct.zc s x M u t t' ω + (ct.Q : ℤ) * y)) := by
    rw [claimP_high_bands_deleted_inner_eq, hT, Finset.sum_singleton, hPc, one_mul]
    unfold claimP_high_bands_deleted_S
    rw [hω]
    push_cast
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun y hy => Finset.prod_congr rfl fun ω _ => ?_)
    have hr' := fun i => hr x hx M hM u hu t ht t' ht' ω y (Finset.mem_range.1 hy) i
    rw [claimP_high_bands_deleted_Fd_eq_Flow ct hbct s ω γ Rp _ (hsINT.2.2 ω).1 (hsINT.2.2 ω).2
      (fun i => (hr' i).1) (fun i => (hr' i).2)]
  rw [hinner]

/-- `G_h / R_h ≤ 2 X^{-η_*/2}` with `η_* = min(1,χ)^{2 Hmax} η₁`. -/
theorem claimP_high_bands_deleted_ratio_ct (ct : Ctx) (hb : 2 ≤ ct.b) (Hmax : ℕ)
    (hH : ct.H ≤ Hmax) (hη1 : 0 < ct.pr.η1) (hχ : 0 < ct.pr.χ)
    (hX2 : 2 ≤ ((ct.b : ℝ) ^ ct.ν) ^ ((min 1 ct.pr.χ) ^ (2 * Hmax) * ct.pr.η1))
    (h : ℕ) (hh : h < ct.H) :
    (ct.G h : ℝ) / ct.R h ≤
      2 * ((ct.b : ℝ) ^ ct.ν) ^ (-((min 1 ct.pr.χ) ^ (2 * Hmax) * ct.pr.η1 / 2)) := by
  set χ := ct.pr.χ
  set η1 := ct.pr.η1
  set χm : ℝ := min 1 χ with hχm
  have hχm0 : 0 < χm := lt_min one_pos hχ
  have hχm1 : χm ≤ 1 := min_le_left _ _
  set ηs : ℝ := χm ^ (2 * Hmax) * η1 with hηs
  have hb1 : (1 : ℝ) < ct.b := by exact_mod_cast (by omega : 1 < ct.b)
  set X : ℝ := (ct.b : ℝ) ^ ct.ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set ηh : ℝ := χ ^ (2 * h) * η1 with hηh
  have hηle : ηs ≤ ηh := by
    apply mul_le_mul_of_nonneg_right _ hη1.le
    calc χm ^ (2 * Hmax) ≤ χm ^ (2 * h) := pow_le_of_le_one' hχm0.le hχm1 (by omega)
      _ ≤ χ ^ (2 * h) := pow_le_pow_left₀ hχm0.le (min_le_right _ _) _
  have h2 : 2 ≤ X ^ ηh := hX2.trans (Real.rpow_le_rpow_of_exponent_le hX1 hηle)
  have eG : (ct.G h : ℝ) = (⌊X ^ (ηh / 2)⌋₊ : ℝ) := rfl
  have eR : (ct.R h : ℝ) = (⌊X ^ ηh⌋₊ : ℝ) := rfl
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

/-- Cauchy–Schwarz over the pair. -/
theorem claimP_high_bands_deleted_pairCS {ι : Type*} (S : Finset ι) (A W B : ι → ℝ)
    (hA : ∀ i ∈ S, 0 ≤ A i) (hW : ∀ i, 0 ≤ W i) (hB : ∀ i, 0 ≤ B i)
    (h : ∀ i ∈ S, A i ^ 2 ≤ W i * B i) :
    (∑ i ∈ S, A i) ^ 2 ≤ (∑ i ∈ S, W i) * ∑ i ∈ S, B i := by
  have h1 : ∀ i ∈ S, A i ≤ Real.sqrt (W i) * Real.sqrt (B i) := by
    intro i hi
    rw [← Real.sqrt_mul (hW i)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (h i hi))
  have h2 := Real.sum_sqrt_mul_sqrt_le S hW hB
  have h3 : ∑ i ∈ S, A i ≤ Real.sqrt (∑ i ∈ S, W i) * Real.sqrt (∑ i ∈ S, B i) :=
    (Finset.sum_le_sum h1).trans h2
  have h0 : 0 ≤ ∑ i ∈ S, A i := Finset.sum_nonneg hA
  calc (∑ i ∈ S, A i) ^ 2 ≤ (Real.sqrt (∑ i ∈ S, W i) * Real.sqrt (∑ i ∈ S, B i)) ^ 2 :=
        pow_le_pow_left₀ h0 h3 2
    _ = (∑ i ∈ S, W i) * ∑ i ∈ S, B i := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => hW i),
          Real.sq_sqrt (Finset.sum_nonneg fun i _ => hB i)]


/-! ## The pair contexts -/

/-- the labels of a pair schedule as a function of the step number. -/
def claimP_high_bands_deleted_lbOf {H N : ℕ} (s : PSched H N) : ℕ → Bool :=
  fun n => if h : n < N then s.lab ⟨n, h⟩ else false

/-- the context of the pair `(k₁, k₂)` at the scale `pc`. -/
abbrev claimP_high_bands_deleted_mkQ (pc : PCtx) (k1 k2 : ℕ) (lb : ℕ → Bool) : QQ :=
  { toCtx := pc.base, Pl := fun i => Pk pc.P (kOf k1 k2 i), wt := fun x M => pc.jw x M k1 k2,
    tp := pc.top, lb := lb }

theorem claimP_high_bands_deleted_lbOf_eq {H N : ℕ} (s : PSched H N) (i : Fin N) :
    claimP_high_bands_deleted_lbOf s (i : ℕ) = s.lab i := by
  unfold claimP_high_bands_deleted_lbOf; rw [dif_pos i.2]

/-! ## The pair schedule (PR l.48: one step per label, word and inherited corner) -/

theorem claimP_high_bands_deleted_sched (pc : PCtx) (Hmax : ℕ) (hH : pc.H ≤ Hmax)
    (hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd)
    (hη1 : 0 < pc.pr.η1) (hηΔ : pc.pr.η1 ≤ Dl pc.P.natDegree pc.pr / 80) (hχ : 0 < pc.pr.χ)
    (hχ1 : pc.pr.χ ≤ 1) (hΔ : 0 < Dl pc.P.natDegree pc.pr)
    (hνc : 2 / (pc.pr.χ ^ (2 * Hmax + 1) * pc.pr.η1) ≤ pc.ν)
    (hνd : 80 / (19 * Dl pc.P.natDegree pc.pr) < pc.ν) :
    ∃ N ≤ claim_high_bands_deleted_Bk
        (2 * ⌈3 * Dl pc.P.natDegree pc.pr / (pc.pr.χ ^ (2 * Hmax + 1) * pc.pr.η1)⌉₊) Hmax,
      ∃ s : PSched pc.H N, pc.SchedOKP s ∧
        ∀ k1 k2, claimP_high_bands_deleted_INT
          (claimP_high_bands_deleted_mkQ pc k1 k2 (claimP_high_bands_deleted_lbOf s)) s.toSched := by
  set χ := pc.pr.χ with hχdef
  set η1 := pc.pr.η1 with hη1def
  set Δ : ℝ := Dl pc.P.natDegree pc.pr with hΔdef
  set ν := pc.ν with hνdef
  set bd := pc.bd with hbd
  set cs : ℝ := χ ^ (2 * Hmax + 1) * η1 with hcs
  have hcs0 : 0 < cs := by positivity
  set Kn : ℕ := ⌈3 * Δ / cs⌉₊ with hKn
  obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hB
  have hνr : (0 : ℝ) < ν := lt_of_le_of_lt (by positivity) hνd
  set ct : Ctx := pc.base with hct
  have hwd_lo : ∀ h : Fin ct.H, cs * ν ≤ ct.wd h := by
    intro h
    show χ ^ (2 * Hmax + 1) * η1 * ν ≤ χ * (χ ^ (2 * (h : ℕ)) * η1) * ν
    have hh : (h : ℕ) ≤ Hmax := by have := h.2; have : ct.H = pc.H := rfl; omega
    have : χ ^ (2 * Hmax + 1) ≤ χ * χ ^ (2 * (h : ℕ)) := by
      rw [pow_succ, mul_comm]
      apply mul_le_mul_of_nonneg_left _ hχ.le
      exact pow_le_of_le_one' hχ.le hχ1 (by omega)
    have := mul_le_mul_of_nonneg_right this hη1.le
    nlinarith
  have hwd_hi : ∀ h : Fin ct.H, ct.wd h ≤ Δ / 80 * ν := by
    intro h
    show χ * (χ ^ (2 * (h : ℕ)) * η1) * ν ≤ Δ / 80 * ν
    have h1 : χ ^ (2 * (h : ℕ)) ≤ 1 := pow_le_one₀ hχ.le hχ1
    have h2 : χ * (χ ^ (2 * (h : ℕ)) * η1) ≤ η1 := by
      have : χ ^ (2 * (h : ℕ)) * η1 ≤ η1 := by nlinarith
      nlinarith
    nlinarith
  have hwd2 : ∀ h : Fin ct.H, 2 ≤ ct.wd h := by
    intro h
    have := hwd_lo h
    have : 2 ≤ cs * ν := by rw [div_le_iff₀ hcs0] at hνc; linarith
    linarith
  set ω0 : Fin ct.H → ℕ := fun h => ⌈ct.wd h⌉₊ with hω0
  have hω0lo : ∀ h : Fin ct.H, ct.wd h ≤ ω0 h := fun h => Nat.le_ceil _
  have hω0hi : ∀ h : Fin ct.H, (ω0 h : ℝ) < ct.wd h + 1 := fun h =>
    Nat.ceil_lt_add_one (by linarith [hwd2 h])
  have hω01 : ∀ h : Fin ct.H, 1 ≤ ω0 h := fun h => by
    have := hω0lo h; have := hwd2 h
    exact_mod_cast (show (1 : ℝ) ≤ ω0 h by linarith)
  have hlenlo : ∀ h : Fin ct.H, Δ * ν / 4 ≤ (bd.top h : ℝ) - bd.bot h :=
    fun h => (hlen h h.2).1
  have hfit : ∀ h : Fin ct.H, bd.bot h + ω0 h ≤ bd.top h := by
    intro h
    have h1 := hω0hi h
    have h2 := hwd_hi h
    have h3 := hlenlo h
    have h5 : 80 < 19 * Δ * ν := by
      rw [div_lt_iff₀ (by positivity)] at hνd; linarith
    have : (bd.bot h : ℝ) + ω0 h ≤ bd.top h := by nlinarith
    exact_mod_cast this
  set nW : Fin ct.H → ℕ := fun h => (bd.top h - bd.bot h) / ω0 h with hnW
  have hWd := fun h : Fin ct.H => claim_high_bands_deleted_words (bd.bot h) (bd.top h)
    (ω0 h) (hω01 h) (hfit h)
  have hnWK : ∀ h, nW h ≤ Kn := by
    intro h
    have h1 : nW h * ω0 h ≤ bd.top h - bd.bot h := Nat.div_mul_le_self _ _
    have h2 := (hlen h h.2).2.1
    have h3 : ((bd.top h - bd.bot h : ℕ) : ℝ) = (bd.top h : ℝ) - bd.bot h := by
      have := hfit h; push_cast [Nat.cast_sub (by omega : bd.bot h ≤ bd.top h)]; ring
    have h4 : (nW h : ℝ) * ω0 h ≤ 3 * Δ * ν := by
      have : ((nW h * ω0 h : ℕ) : ℝ) ≤ (((bd.top h - bd.bot h : ℕ)) : ℝ) := by
        exact_mod_cast h1
      push_cast at this; rw [h3] at this; linarith
    have h5 : cs * ν ≤ ω0 h := (hwd_lo h).trans (hω0lo h)
    have h6 : (nW h : ℝ) * (cs * ν) ≤ 3 * Δ * ν :=
      le_trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)) h4
    have h7 : (nW h : ℝ) ≤ 3 * Δ / cs := by
      rw [le_div_iff₀ hcs0]; nlinarith
    exact_mod_cast h7.trans (Nat.le_ceil _)
  set nW2 : Fin ct.H → ℕ := fun h => 2 * nW h with hnW2
  set st := claim_high_bands_deleted_stg nW2 ct.H with hst
  obtain ⟨J1, J2, J3, J4, J5⟩ := claim_high_bands_deleted_Inv_stg nW2 ct.H le_rfl
  have hN : st.S ≤ claim_high_bands_deleted_Bk (2 * Kn) Hmax :=
    (claim_high_bands_deleted_stg_S nW2 (2 * Kn) (fun h => by simp only [hnW2]; have := hnWK h; omega)
      ct.H).trans (claim_high_bands_deleted_Bk_mono _ hH)
  set sch : PSched pc.H st.S := ⟨⟨st.band,
    fun i => claim_high_bands_deleted_wlo (bd.bot (st.band i)) (ω0 (st.band i)) (st.word i / 2),
    fun i => claim_high_bands_deleted_whi (bd.bot (st.band i)) (bd.top (st.band i))
      (ω0 (st.band i)) (st.word i / 2), st.corner⟩, fun i => decide (st.word i % 2 = 1)⟩ with hsch
  have hw2 : ∀ i : Fin st.S, st.word i / 2 < nW (st.band i) := by
    intro i
    have h' : st.word i < 2 * nW (st.band i) := J4 i
    omega
  have hwp : ∀ i : Fin st.S, bd.bot (st.band i) ≤ sch.lo i ∧ sch.lo i + ω0 (st.band i) ≤ sch.hi i ∧
      sch.hi i < sch.lo i + 2 * ω0 (st.band i) ∧ sch.hi i ≤ bd.top (st.band i) :=
    fun i => (hWd (st.band i)).2.1 (st.word i / 2) (hw2 i)
  refine ⟨st.S, hN, sch, ?_, fun k1 k2 => ?_⟩
  · intro i
    obtain ⟨w1, w2, w3, w4⟩ := hwp i
    refine ⟨w1, by have := hω01 (st.band i); omega, w4, ?_, fun j hj => J3 i j hj⟩
    have : ((sch.lo i + ω0 (st.band i) : ℕ) : ℝ) ≤ sch.hi i := by exact_mod_cast w2
    push_cast at this
    have := hω0lo (st.band i)
    show ct.wd (st.band i) ≤ (sch.hi i : ℝ) - sch.lo i
    linarith
  · set Q := claimP_high_bands_deleted_mkQ pc k1 k2 (claimP_high_bands_deleted_lbOf sch) with hQ
    refine ⟨J2, ?_, ?_⟩
    · intro i
      obtain ⟨w1, w2, w3, w4⟩ := hwp i
      have h1 : (sch.hi i : ℝ) < sch.lo i + 2 * ω0 (st.band i) := by exact_mod_cast w3
      have h2 := hω0hi (st.band i)
      have h3 := hwd2 (st.band i)
      show (sch.hi i : ℝ) - sch.lo i ≤ 3 * ct.wd (st.band i)
      linarith
    · intro ω
      have hmemd : ∀ w, w ∈ claimP_high_bands_deleted_dels Q sch.toSched st.S ω ↔
          ∃ i : Fin st.S, claim_high_bands_deleted_actsS st i ω ∧
            (decide (st.word i % 2 = 1), sch.lo i, sch.hi i) = w := by
        intro w
        unfold claimP_high_bands_deleted_dels
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, ⟨_, ha⟩, rfl⟩
          exact ⟨i, ha, (congrArg (fun b => (b, sch.lo i, sch.hi i))
            (claimP_high_bands_deleted_lbOf_eq sch i)).symm⟩
        · rintro ⟨i, ha, rfl⟩
          exact ⟨i, ⟨i.2, ha⟩, congrArg (fun b => (b, sch.lo i, sch.hi i))
            (claimP_high_bands_deleted_lbOf_eq sch i)⟩
      have hbt := claimP_high_bands_deleted_bot_ge pc.P pc.pr ν bd pc.t
        ⟨hH1, hbot, htop, hcont, hlen⟩
      have htl := claimP_high_bands_deleted_top_le pc.P pc.pr ν bd pc.t
        ⟨hH1, hbot, htop, hcont, hlen⟩
      constructor
      · intro w hw
        obtain ⟨i, _, rfl⟩ := (hmemd w).1 hw
        obtain ⟨w1, w2, w3, w4⟩ := hwp i
        have hb := hbt (st.band i) (st.band i).2
        have ht := htl (st.band i) (st.band i).2
        have := hω01 (st.band i)
        refine ⟨?_, ?_, ?_⟩
        · show 2 * Aex ν ≤ sch.lo i; omega
        · show sch.lo i < sch.hi i; omega
        · show sch.hi i ≤ topP pc.P.natDegree ν pc.t pc.pr.CP; omega
      · intro ii mm hm1 hm2
        obtain ⟨hb, ⟨hbH, hb1, hb2⟩, hbu⟩ := claimP_high_bands_deleted_bands_tile pc.P pc.pr ν bd pc.t
          ⟨hH1, hbot, htop, hcont, hlen⟩ mm hm1 hm2
        set hbF : Fin ct.H := ⟨hb, hbH⟩ with hhbF
        obtain ⟨wi, ⟨hwi, hwi1, hwi2⟩, hwiu⟩ := (hWd hbF).2.2 mm hb1 hb2
        set w' : ℕ := 2 * wi + (if ii then 1 else 0) with hw'
        have hwi' : wi < nW hbF := hwi
        have hw'lt : w' < nW2 hbF := by
          show 2 * wi + (if ii then 1 else 0) < 2 * nW hbF
          split_ifs <;> omega
        obtain ⟨i, hact, hbi, hwdi⟩ := J5 ω hbF hbF.2 w' hw'lt
        have hdiv : st.word i / 2 = wi := by rw [hwdi, hw']; split_ifs <;> omega
        have hlab : decide (st.word i % 2 = 1) = ii := by
          rw [hwdi, hw']; cases ii <;> simp <;> omega
        refine ⟨(decide (st.word i % 2 = 1), sch.lo i, sch.hi i),
          ⟨(hmemd _).2 ⟨i, hact, rfl⟩, hlab, ?_, ?_⟩, ?_⟩
        · show claim_high_bands_deleted_wlo _ _ (st.word i / 2) ≤ mm
          rw [hbi, hdiv]; exact hwi1
        · show mm < claim_high_bands_deleted_whi _ _ _ (st.word i / 2)
          rw [hbi, hdiv]; exact hwi2
        · rintro w'' ⟨hw'', hw''l, hw''1, hw''2⟩
          obtain ⟨i', _, rfl⟩ := (hmemd w'').1 hw''
          obtain ⟨v1, v2, v3, v4⟩ := hwp i'
          have hband' : (st.band i' : ℕ) = hb := hbu (st.band i') ⟨(st.band i').2,
            le_trans v1 hw''1, lt_of_lt_of_le hw''2 v4⟩
          have hbF' : st.band i' = hbF := Fin.ext hband'
          have hword' : st.word i' / 2 = wi := by
            refine hwiu (st.word i' / 2) ⟨?_, ?_, ?_⟩
            · have := hw2 i'; rw [hbF'] at this; exact this
            · have : sch.lo i' ≤ mm := hw''1
              simp only [hsch] at this; rw [hbF'] at this; exact this
            · have : mm < sch.hi i' := hw''2
              simp only [hsch] at this; rw [hbF'] at this; exact this
          have hl' : decide (st.word i' % 2 = 1) = ii := hw''l
          show (decide (st.word i' % 2 = 1), sch.lo i', sch.hi i') =
            (decide (st.word i % 2 = 1), sch.lo i, sch.hi i)
          rw [hl', hlab]
          simp only [hsch]
          rw [hbF', hword', hbi, hdiv]


set_option maxHeartbeats 1000000 in
/-- the copies of every sample lie where `0 ≤ P(k_i n) < b^{⌈d(1+t)ν⌉ + C_P}` (`x ∈ [X, 2bX)`, all
shifts `O(X^{.91})`, `k_i < 2K = 2X^t`; `C_P` from `CPOKP`). -/
theorem claimP_high_bands_deleted_range (pc : PCtx) (hb : 2 ≤ pc.b)
    (Hmax Nmax : ℕ) (hH : pc.H ≤ Hmax) (hE : HaightOK pc.P.natDegree pc.pr.m pc.pr.E)
    (ha1 : lam pc.P.natDegree ≤ pc.pr.a0) (ha2 : pc.pr.a0 ≤ 2 * lam pc.P.natDegree)
    (hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd)
    (hη1 : 0 < pc.pr.η1) (hη1' : pc.pr.η1 ≤ 1 / 100) (hχ : 0 < pc.pr.χ) (hχ1 : pc.pr.χ ≤ 1)
    (hd : 3 ≤ pc.P.natDegree)
    (hCP : CPOKP pc.b pc.P pc.pr.CP) (r0 : ℝ) (hr0 : ∀ n : ℤ, r0 ≤ n → 0 ≤ pc.P.eval n)
    (hνa : 2 * (2 * (Hmax : ℝ) + 2 * Nmax + 1) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (0.09 : ℝ))
    (hνr : 2 * |r0| ≤ (pc.b : ℝ) ^ pc.ν) (hK1 : 1 ≤ pc.K) (hKX : pc.K ≤ pc.b ^ (pc.ν + 1))
    (hν1 : 1 ≤ pc.ν) {N : ℕ} (hN : N ≤ Nmax) (s : Sched pc.base.H N) (k1 k2 : ℕ)
    (hk1 : k1 ∈ pc.kbox) (hk2 : k2 ∈ pc.kbox) :
    ∀ x ∈ Finset.Ico (pc.Xn : ℤ) (2 * pc.b * pc.Xn), ∀ M ∈ pc.base.Mset, ∀ u ∈ pc.base.ubox,
      ∀ t ∈ pc.base.tbox s, ∀ t' ∈ pc.base.tbox s, ∀ ω : Fin N → Bool, ∀ y < pc.base.Y,
      ∀ i : Bool,
        0 ≤ (Pk pc.P (kOf k1 k2 i)).eval (pc.base.zc s x M u t t' ω + (pc.base.Q : ℤ) * y) ∧
        (Pk pc.P (kOf k1 k2 i)).eval (pc.base.zc s x M u t t' ω + (pc.base.Q : ℤ) * y)
          < (pc.b : ℤ) ^ pc.top := by
  set b := pc.b with hbdef
  set ν := pc.ν with hνdef
  set d := pc.P.natDegree with hdd
  set η1 := pc.pr.η1 with hη1def
  set χ := pc.pr.χ with hχdef
  intro x hx M hM u hu t ht t' ht' ω y hy i
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  -- exponents
  have hlam : lam d ≤ 1 / 3000 := by
    unfold lam
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hlam0 : 0 ≤ lam d := by unfold lam; positivity
  have hmu : mu d ≤ 1 / 20 := by
    unfold mu; split_ifs
    · norm_num
    · linarith
  have hmu0 : 0 ≤ mu d := by unfold mu; split_ifs <;> [norm_num; exact hlam0]
  set e1 : ℝ := 3 * lam d + mu d with he1
  have he1le : e1 + η1 ≤ 0.91 := by rw [he1]; linarith
  have he2le : (0.9 : ℝ) + η1 ≤ 0.91 := by linarith
  set K : ℝ := 2 * (Hmax : ℝ) + 2 * Nmax + 1 with hK
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXr : pc.base.Xr = X := rfl
  have hq : ∀ h : Fin pc.base.H, (pc.base.q h M : ℝ) ≤ 2 * X ^ e1 := by
    intro h
    have ha := claimP_high_bands_deleted_a_le pc.P pc.pr ν pc.bd hE ha1 ha2 pc.t hB h h.2
    have hbp : (b : ℝ) ^ (pc.bd.a h) ≤ X ^ (3 * lam d) :=
      claim_high_bands_deleted_rpow_nat b (by omega) _ ν _ ha
    have hMle : (M : ℝ) ≤ 2 * X ^ (mu d) := by
      have := (Finset.mem_Icc.1 hM).2
      have h2 : (0 : ℝ) ≤ 2 * X ^ (mu d) := by positivity
      exact (Nat.cast_le.2 this).trans (Nat.floor_le h2)
    show (((b : ℤ) ^ (pc.bd.a h) * (M : ℤ) : ℤ) : ℝ) ≤ 2 * X ^ e1
    push_cast
    rw [he1, Real.rpow_add hX0]
    calc (b : ℝ) ^ (pc.bd.a h) * M ≤ X ^ (3 * lam d) * (2 * X ^ (mu d)) :=
          mul_le_mul hbp hMle (by positivity) (by positivity)
      _ = 2 * (X ^ (3 * lam d) * X ^ (mu d)) := by ring
  have hηh : ∀ h : ℕ, pc.base.η h ≤ η1 := by
    intro h
    show χ ^ (2 * h) * η1 ≤ η1
    have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
    nlinarith
  have hηh0 : ∀ h : ℕ, 0 ≤ pc.base.η h := fun h => by
    show 0 ≤ χ ^ (2 * h) * η1
    positivity
  have hXrn : 0 ≤ pc.base.Xr := by rw [hXr]; exact hX0.le
  have hR : ∀ h : ℕ, (pc.base.R h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (hηh h)
  have hG : ∀ h : ℕ, (pc.base.G h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hηh h, hηh0 h])
  have hQ : (pc.base.Q : ℝ) ≤ X ^ (0.9 : ℝ) := by
    show ((b ^ Aex ν : ℕ) : ℝ) ≤ X ^ (0.9 : ℝ)
    push_cast
    apply claim_high_bands_deleted_rpow_nat b (by omega)
    exact Nat.floor_le (by positivity)
  have hE1 : X ^ (e1 + η1) ≤ X ^ (0.91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 he1le
  have hE2 : X ^ ((0.9 : ℝ) + η1) ≤ X ^ (0.91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 he2le
  have hS1 : |((∑ h : Fin pc.base.H, pc.base.q h M * (u h : ℤ) : ℤ) : ℝ)| ≤ Hmax * (2 * X ^ (0.91 : ℝ)) := by
    push_cast
    calc _ ≤ ∑ h : Fin pc.base.H, |(pc.base.q h M : ℝ) * (u h : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h : Fin pc.base.H, 2 * X ^ (0.91 : ℝ) := by
          refine Finset.sum_le_sum fun h _ => ?_
          have hu' : (u h : ℝ) ≤ X ^ η1 := by
            have := (Fintype.mem_piFinset.1 hu) h
            exact (Nat.cast_le.2 (Finset.mem_range.1 this).le).trans (hR h)
          have hq0 : (0 : ℝ) ≤ pc.base.q h M := by
            show (0 : ℝ) ≤ (((b : ℤ) ^ (pc.bd.a h) * (M : ℤ) : ℤ) : ℝ)
            push_cast; positivity
          rw [abs_of_nonneg (mul_nonneg hq0 (Nat.cast_nonneg _))]
          calc (pc.base.q h M : ℝ) * u h ≤ 2 * X ^ e1 * X ^ η1 :=
                mul_le_mul (hq h) hu' (Nat.cast_nonneg _) (by positivity)
            _ = 2 * X ^ (e1 + η1) := by rw [mul_assoc, ← Real.rpow_add hX0]
            _ ≤ 2 * X ^ (0.91 : ℝ) := by linarith
      _ = pc.base.H * (2 * X ^ (0.91 : ℝ)) := by simp
      _ ≤ Hmax * (2 * X ^ (0.91 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hH
  have hS2 : |((∑ i : Fin N, (if ω i then pc.base.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ)|
      ≤ Nmax * (2 * X ^ (0.91 : ℝ)) := by
    push_cast
    calc _ ≤ ∑ i : Fin N, |(if ω i then (pc.base.q (s.band i) M : ℝ) * ((t i : ℝ) - t' i) else 0)| :=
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
            have hq0 : (0 : ℝ) ≤ pc.base.q (s.band i) M := by
              show (0 : ℝ) ≤ (((b : ℤ) ^ (pc.bd.a (s.band i)) * (M : ℤ) : ℤ) : ℝ)
              push_cast; positivity
            rw [abs_mul, abs_of_nonneg hq0]
            calc (pc.base.q (s.band i) M : ℝ) * |(t i : ℝ) - t' i| ≤ 2 * X ^ e1 * X ^ η1 :=
                  mul_le_mul (hq _) hd' (abs_nonneg _) (by positivity)
              _ = 2 * X ^ (e1 + η1) := by rw [mul_assoc, ← Real.rpow_add hX0]
              _ ≤ 2 * X ^ (0.91 : ℝ) := by linarith
          · simp; positivity
      _ = N * (2 * X ^ (0.91 : ℝ)) := by simp
      _ ≤ Nmax * (2 * X ^ (0.91 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hN
  have hS3 : |(((pc.base.Q : ℤ) * (y : ℤ) : ℤ) : ℝ)| ≤ X ^ (0.91 : ℝ) := by
    push_cast
    rw [abs_of_nonneg (by positivity)]
    have hy' : (y : ℝ) ≤ X ^ η1 := (Nat.cast_le.2 hy.le).trans (hR _)
    calc (pc.base.Q : ℝ) * y ≤ X ^ (0.9 : ℝ) * X ^ η1 :=
          mul_le_mul hQ hy' (Nat.cast_nonneg _) (by positivity)
      _ = X ^ ((0.9 : ℝ) + η1) := by rw [Real.rpow_add hX0]
      _ ≤ _ := hE2
  set n : ℤ := pc.base.zc s x M u t t' ω + (pc.base.Q : ℤ) * y with hn
  have hnx : |(n : ℝ) - x| ≤ K * X ^ (0.91 : ℝ) := by
    have e : (n : ℝ) - x = ((∑ h : Fin pc.base.H, pc.base.q h M * (u h : ℤ) : ℤ) : ℝ) +
        ((∑ i : Fin N, (if ω i then pc.base.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ) +
        (((pc.base.Q : ℤ) * (y : ℤ) : ℤ) : ℝ) := by
      rw [hn]; unfold Ctx.zc; push_cast; ring
    rw [e]
    calc _ ≤ |((∑ h : Fin pc.base.H, pc.base.q h M * (u h : ℤ) : ℤ) : ℝ)| +
          |((∑ i : Fin N, (if ω i then pc.base.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ)| +
          |(((pc.base.Q : ℤ) * (y : ℤ) : ℤ) : ℝ)| := abs_add_three _ _ _
      _ ≤ Hmax * (2 * X ^ (0.91 : ℝ)) + Nmax * (2 * X ^ (0.91 : ℝ)) + X ^ (0.91 : ℝ) := by
          linarith
      _ = K * X ^ (0.91 : ℝ) := by rw [hK]; ring
  have hsmall : K * X ^ (0.91 : ℝ) ≤ X / 2 := by
    have hsplit : X = X ^ (0.91 : ℝ) * X ^ (0.09 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have h91 : 0 ≤ X ^ (0.91 : ℝ) := by positivity
    have : K * X ^ (0.91 : ℝ) * 2 ≤ X ^ (0.91 : ℝ) * X ^ (0.09 : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hνa h91]
    rw [← hsplit] at this
    linarith
  have hxr : (pc.Xn : ℝ) = X := by show ((b ^ ν : ℕ) : ℝ) = X; push_cast; rfl
  have hx1 : X ≤ (x : ℝ) := by
    have := (Finset.mem_Ico.1 hx).1
    rw [← hxr]; exact_mod_cast this
  have hx2 : (x : ℝ) < 2 * b * X := by
    have := (Finset.mem_Ico.1 hx).2
    rw [← hxr]; exact_mod_cast this
  have hn1 : X / 2 ≤ (n : ℝ) := by
    have := (abs_le.1 hnx).1; linarith
  have hbr : (1 : ℝ) ≤ b := hb1.le
  have hn2 : (n : ℝ) ≤ 3 * b * X := by
    have := (abs_le.1 hnx).2; nlinarith
  -- the label
  set kk : ℕ := kOf k1 k2 i with hkk
  have hkb : kk ∈ pc.kbox := by
    simp only [hkk, kOf]; split_ifs
    · exact hk2
    · exact hk1
  obtain ⟨hkK1, hkK2⟩ := Finset.mem_Ico.1 hkb
  have hevk : (Pk pc.P kk).eval n = pc.P.eval ((kk : ℤ) * n) := by
    unfold Pk; rw [Polynomial.eval_comp]; simp
  have hkr : (1 : ℝ) ≤ kk := by exact_mod_cast (show 1 ≤ kk by omega)
  have hn0r : (0 : ℝ) ≤ n := by linarith
  have hkn1 : (n : ℝ) ≤ ((kk : ℤ) * n : ℤ) := by
    push_cast; nlinarith
  have hpos : 0 ≤ pc.P.eval ((kk : ℤ) * n) := by
    apply hr0
    have : r0 ≤ |r0| := le_abs_self _
    linarith
  rw [hevk]
  refine ⟨hpos, ?_⟩
  -- the upper edge
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hν1 hK1 hKX
  have hXt : X ^ (tv b ν pc.K) = pc.K := by
    unfold tv
    have hXne : X ≠ 1 := by
      have : (b : ℝ) ^ 1 ≤ X := pow_le_pow_right₀ hb1.le hν1
      intro h; rw [h, pow_one] at this; linarith
    exact Real.rpow_logb hX0 hXne (by exact_mod_cast (show 0 < pc.K by omega))
  have hkn0 : 0 ≤ (kk : ℤ) * n := by
    have : (0 : ℝ) ≤ ((kk : ℤ) * n : ℤ) := by linarith
    exact_mod_cast this
  have hkn2 : (((kk : ℤ) * n : ℤ) : ℝ) ≤ 16 * (b : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 + tv b ν pc.K) := by
    rw [Real.rpow_add hX0, Real.rpow_one, hXt]
    have hk2' : (kk : ℝ) ≤ 2 * pc.K := by exact_mod_cast hkK2.le
    have hK0 : (0 : ℝ) ≤ pc.K := Nat.cast_nonneg _
    push_cast
    calc (kk : ℝ) * n ≤ (2 * pc.K) * (3 * b * X) := mul_le_mul hk2' hn2 hn0r (by positivity)
      _ = 6 * b * (X * pc.K) := by ring
      _ ≤ 16 * (b : ℝ) ^ 2 * (X * pc.K) := by
          have h1 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
          have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hX0.le hK0)
          have h3 : (0 : ℝ) ≤ (b : ℝ) ^ 2 * (X * pc.K) := by positivity
          nlinarith
  have := hCP ν (tv b ν pc.K) ht0 _ hkn0 hkn2
  exact lt_of_le_of_lt (le_abs_self _) this


/-- `0 ≤ model ≤ mass` at one pair. -/
theorem claimP_high_bands_deleted_model_le (ct : QQ) (hZ : ∀ x M, 0 ≤ ct.wt x M) (γ : ℝ)
    (Rp : ℝ[X]) (a a' : ℕ) :
    0 ≤ claimP_high_bands_deleted_model ct γ Rp a a' ∧
      claimP_high_bands_deleted_model ct γ Rp a a' ≤ claimP_high_bands_deleted_mass ct := by
  have hterm : ∀ x ∈ Finset.range (4 * ct.b * ct.Xn), ∀ M ∈ ct.Mset,
      0 ≤ ct.wt x M * (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then 1 else 0) *
        ‖((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
          ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, ct.Fq γ Rp (ct.pos x M u y)‖ ∧
      ct.wt x M * (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then 1 else 0) *
        ‖((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
          ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, ct.Fq γ Rp (ct.pos x M u y)‖ ≤ ct.wt x M := by
    intro x _ M _
    have hj := hZ x M
    have hn := claim_high_bands_deleted_avg_le_one ct (fun u y => ct.Fq γ Rp (ct.pos x M u y))
      (fun u y => by unfold claimP_high_bands_deleted_Q.Fq; rw [H4.norm_e])
    have hi0 : (0 : ℝ) ≤ (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then 1 else 0) := by split_ifs <;> norm_num
    have hi1 : (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    refine ⟨by positivity, ?_⟩
    calc _ ≤ ct.wt x M * 1 * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hi1 hj) hn (norm_nonneg _) (by positivity)
      _ = ct.wt x M := by ring
  constructor
  · unfold claimP_high_bands_deleted_model
    exact Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun M hM => (hterm x hx M hM).1
  · unfold claimP_high_bands_deleted_model claimP_high_bands_deleted_mass
    exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun M hM => (hterm x hx M hM).2

local notation "QP[" pc "," k1 "," k2 "," s "]" =>
  claimP_high_bands_deleted_mkQ pc k1 k2 (claimP_high_bands_deleted_lbOf s)

theorem claimP_high_bands_deleted_model_eq (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (γ : ℝ)
    (Rf : ℕ → ℕ → ℝ[X]) (a a' : ℕ → ℕ → ℕ) :
    pc.model γ Rf a a' = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      claimP_high_bands_deleted_model (QP[pc, k1, k2, s]) γ (Rf k1 k2) (a k1 k2) (a' k1 k2) := by
  unfold PCtx.model
  refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
  unfold claimP_high_bands_deleted_model
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
  rfl

theorem claimP_high_bands_deleted_lawK_N (pc : PCtx) (k1 k2 : ℕ) {N : ℕ} (s : PSched pc.H N)
    (x : ℤ) (M : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    claimP_high_bands_deleted_lawK (QP[pc, k1, k2, s]) s.toSched N x M u t t' =
      pc.lawW s x M k1 k2 u t t' := by
  unfold claimP_high_bands_deleted_lawK PCtx.lawW
  refine congrArg (HMul.hMul _) (Finset.prod_congr rfl fun i _ => ?_)
  rw [if_pos i.2]
  have e : claimP_high_bands_deleted_lbOf s (i : ℕ) = s.lab i := claimP_high_bands_deleted_lbOf_eq s i
  show (Ctx.dlaw ⟨pc.b, Pk pc.P (kOf k1 k2 (claimP_high_bands_deleted_lbOf s (i : ℕ))), pc.pr, pc.ν, pc.bd⟩
      (s.band i) M (s.hi i) (pc.base.cornerPos s.toSched x M u t t' i) (t i)) *
      (Ctx.dlaw ⟨pc.b, Pk pc.P (kOf k1 k2 (claimP_high_bands_deleted_lbOf s (i : ℕ))), pc.pr, pc.ν, pc.bd⟩
      (s.band i) M (s.hi i) (pc.base.cornerPos s.toSched x M u t t' i) (t' i)) = _
  rw [e]
  rfl

theorem claimP_high_bands_deleted_term_eq (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (γ : ℝ)
    (Rf : ℕ → ℕ → ℝ[X]) :
    pc.term s γ Rf = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ∑ x ∈ Finset.Ico (pc.Xn : ℤ) (2 * pc.b * pc.Xn), ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox,
        ∑ t ∈ pc.base.tbox s.toSched, ∑ t' ∈ pc.base.tbox s.toSched,
          claimP_high_bands_deleted_lawK (QP[pc, k1, k2, s]) s.toSched N x M u t t' *
          ‖((pc.base.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range pc.base.Y,
            ∏ ω : Fin N → Bool, cpow ω ((QP[pc, k1, k2, s]).Flq γ (Rf k1 k2)
              (pc.base.zc s.toSched x M u t t' ω + (pc.base.Q : ℤ) * y))‖ := by
  unfold PCtx.term
  refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
  rw [show (2 * (pc.b : ℤ) * (pc.Xn : ℤ)) = ((2 * pc.b * pc.Xn : ℕ) : ℤ) by push_cast; ring,
    claim_high_bands_deleted_Ico_cast]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  exact congrArg₂ (· * ·) (claimP_high_bands_deleted_lawK_N pc k1 k2 s x M u t t').symm rfl


/-- the stage quantity of the pair at step `k` (summed over the pair). -/
def claimP_high_bands_deleted_Phit (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (γ : ℝ)
    (Rf : ℕ → ℕ → ℝ[X]) (k kd hc : ℕ) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
    claimP_high_bands_deleted_Phi (QP[pc, k1, k2, s]) s.toSched k kd hc γ (Rf k1 k2)

/-- the band before step `k`, `H` after the last step. -/
def claimP_high_bands_deleted_hcf (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (k : ℕ) : ℕ :=
  if h : k < N then (s.band ⟨k, h⟩ : ℕ) else pc.H

set_option maxHeartbeats 2000000 in
/-- one scale `(ν, K)`: from the stage inequalities, the iterated Cauchy inequality. -/
theorem claimP_high_bands_deleted_scale (pc : PCtx) (hb : 2 ≤ pc.b) {N : ℕ} (s : PSched pc.H N)
    (hOK : pc.SchedOKP s)
    (hINT : ∀ k1 k2, claimP_high_bands_deleted_INT (QP[pc, k1, k2, s]) s.toSched)
    (hR : ∀ h, 1 ≤ pc.base.R h) (hG : ∀ h, 1 ≤ pc.base.G h) (hY : 1 ≤ pc.base.Y)
    (hmass : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
      pc.jw x M k1 k2 ≤ 2)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ∀ h : Fin pc.base.H, (pc.base.G h : ℝ) / pc.base.R h ≤ ε)
    (Hmax : ℕ) (hH : pc.H ≤ Hmax) (c4 g : ℝ) (hg0 : 0 ≤ g)
    (hguard : ∀ k : Fin N, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 *
        (((pc.base.ubox ×ˢ Finset.range pc.base.Y).filter (fun uy =>
          dist1 ((((Pk pc.P (kOf k1 k2 (s.lab k))).eval (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
            (pc.b : ℝ) ^ (s.lo k)) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (-c4))).card : ℝ) /
          ((∏ h : Fin pc.base.H, (pc.base.R h : ℝ)) * pc.base.Y) ≤ g)
    (hsmall : ∀ i : Fin pc.base.H, (pc.base.R i : ℝ) + N * pc.base.G i ≤
      ((pc.b : ℝ) ^ pc.ν) ^ (pc.base.Δ / 20))
    (hCS : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox,
      claimP_high_bands_deleted_CSP (QP[pc, k1, k2, s]) c4)
    (hrange : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox,
      ∀ x ∈ Finset.Ico (pc.Xn : ℤ) (2 * pc.b * pc.Xn), ∀ M ∈ pc.base.Mset, ∀ u ∈ pc.base.ubox,
      ∀ t ∈ pc.base.tbox s.toSched, ∀ t' ∈ pc.base.tbox s.toSched, ∀ ω : Fin N → Bool,
      ∀ y < pc.base.Y, ∀ i : Bool,
        0 ≤ (Pk pc.P (kOf k1 k2 i)).eval (pc.base.zc s.toSched x M u t t' ω + (pc.base.Q : ℤ) * y) ∧
        (Pk pc.P (kOf k1 k2 i)).eval (pc.base.zc s.toSched x M u t t' ω + (pc.base.Q : ℤ) * y)
          < (pc.b : ℤ) ^ pc.top)
    (γ : ℝ) (Rf : ℕ → ℕ → ℝ[X]) (a a' : ℕ → ℕ → ℕ)
    (ha : ∀ k1 k2, pc.Xn ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * pc.b * pc.Xn)
    (E : ℝ) (hE : 2 * (2 : ℝ) ^ N * (g + 4 * N * (Hmax * ε)) + 32 * ε ≤ E) (hE1 : E ≤ 1) :
    pc.model γ Rf a a' ^ (2 ^ N) ≤ claim_high_bands_deleted_G 2 N * (pc.term s γ Rf + E) ∧
      0 ≤ pc.model γ Rf a a' ∧ pc.model γ Rf a a' ≤ 2 ∧ 0 ≤ pc.term s γ Rf := by
  have hZ : ∀ k1 k2, ∀ x M, 0 ≤ (QP[pc, k1, k2, s]).wt x M := fun k1 k2 x M => pc.jw_nonneg x M k1 k2
  have hb1 : 1 ≤ pc.b := by omega
  set Φ : ℕ → ℝ := fun k => claimP_high_bands_deleted_Phit pc s γ Rf k k
    (claimP_high_bands_deleted_hcf pc s k) with hΦ
  have hΦ0 : ∀ k, 0 ≤ Φ k := fun k => Finset.sum_nonneg fun k1 _ => Finset.sum_nonneg fun k2 _ =>
    claimP_high_bands_deleted_Phi_nonneg _ (hZ k1 k2) _ _ _ _ _ _
  have hE0 : 0 ≤ E := by
    have : 0 ≤ 2 * (2 : ℝ) ^ N * (g + 4 * N * (Hmax * ε)) + 32 * ε := by positivity
    linarith
  -- the mass
  have hmassp : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      claimP_high_bands_deleted_mass (QP[pc, k1, k2, s]) ≤ 2 := hmass
  have hmass0 : ∀ k1 k2, 0 ≤ claimP_high_bands_deleted_mass (QP[pc, k1, k2, s]) := by
    intro k1 k2
    unfold claimP_high_bands_deleted_mass
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => hZ k1 k2 _ _
  have hGR : ∑ h : Fin pc.base.H, (pc.base.G h : ℝ) / pc.base.R h ≤ Hmax * ε := by
    calc _ ≤ ∑ h : Fin pc.base.H, ε := Finset.sum_le_sum fun h _ => hε h
      _ = pc.base.H * ε := by simp
      _ ≤ Hmax * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hH) hε0
  have hGR0 : 0 ≤ ∑ h : Fin pc.base.H, (pc.base.G h : ℝ) / pc.base.R h := by positivity
  -- the step
  have hstep : ∀ k < N, Φ k ^ 2 ≤ 2 * (Φ (k + 1) + E) := by
    intro k hk
    set kk : Fin N := ⟨k, hk⟩ with hkk
    have hsort := (hINT 0 0).1
    have hhck : claimP_high_bands_deleted_hcf pc s k = (s.band kk : ℕ) := by
      unfold claimP_high_bands_deleted_hcf; rw [dif_pos hk]
    set e : ℝ := 16 * (pc.base.G (s.band kk) : ℝ) / pc.base.R (s.band kk) with he
    have he0 : 0 ≤ e := by positivity
    have heε : e ≤ 16 * ε := by
      have := hε (s.band kk)
      rw [he, mul_div_assoc]; linarith
    -- Cauchy at each pair
    set A : ℕ × ℕ → ℝ := fun p => claimP_high_bands_deleted_Phi (QP[pc, p.1, p.2, s]) s.toSched k k
      (s.band kk) γ (Rf p.1 p.2) with hA
    set W : ℕ × ℕ → ℝ := fun p => claimP_high_bands_deleted_Wm (QP[pc, p.1, p.2, s]) s.toSched k
      with hW
    set P1 : ℕ × ℕ → ℝ := fun p => claimP_high_bands_deleted_Phi (QP[pc, p.1, p.2, s]) s.toSched
      (k + 1) k (s.band kk) γ (Rf p.1 p.2) with hP1
    have hW0 : ∀ p, 0 ≤ W p := fun p =>
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun u _ =>
        Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
          claimP_high_bands_deleted_lawK_nonneg _ (hZ p.1 p.2) _ _ _ _ _ _ _
    have hP10 : ∀ p, 0 ≤ P1 p := fun p => claimP_high_bands_deleted_Phi_nonneg _ (hZ p.1 p.2) _ _ _ _ _ _
    have hcs : ∀ p ∈ pc.kbox ×ˢ pc.kbox, A p ^ 2 ≤ W p * (P1 p + W p * e) := fun p _ =>
      claimP_high_bands_deleted_cauchy_ct (QP[pc, p.1, p.2, s]) (hZ p.1 p.2) hR hG hY s.toSched hOK
        hsort kk γ (Rf p.1 p.2)
    have hCS2 := claimP_high_bands_deleted_pairCS (pc.kbox ×ˢ pc.kbox) A W
      (fun p => P1 p + W p * e)
      (fun p _ => claimP_high_bands_deleted_Phi_nonneg _ (hZ p.1 p.2) _ _ _ _ _ _) hW0
      (fun p => add_nonneg (hP10 p) (mul_nonneg (hW0 p) he0)) hcs
    have hWm : ∀ p, W p ≤ claimP_high_bands_deleted_mass (QP[pc, p.1, p.2, s]) := fun p =>
      claimP_high_bands_deleted_mass_le _ (hZ p.1 p.2) hR hG s.toSched hOK hsort k hk.le
    have hSW : ∑ p ∈ pc.kbox ×ˢ pc.kbox, W p ≤ 2 := by
      refine (Finset.sum_le_sum fun p _ => hWm p).trans ?_
      rw [Finset.sum_product (f := fun p => claimP_high_bands_deleted_mass (QP[pc, p.1, p.2, s]))]
      exact hmassp
    have hSW0 : 0 ≤ ∑ p ∈ pc.kbox ×ˢ pc.kbox, W p := Finset.sum_nonneg fun p _ => hW0 p
    -- cancellation and guard at each pair
    set Gm : ℕ × ℕ → ℝ := fun p => ∑ x ∈ Finset.Ico (pc.Xn : ℤ) (2 * pc.b * pc.Xn),
      ∑ M ∈ pc.base.Mset, ∑ u ∈ pc.base.ubox, ∑ t ∈ pc.base.tbox s.toSched,
        ∑ t' ∈ pc.base.tbox s.toSched,
          claimP_high_bands_deleted_lawK (QP[pc, p.1, p.2, s]) s.toSched (k + 1) x M u t t' *
            claimP_high_bands_deleted_mfrac (QP[pc, p.1, p.2, s]) s.toSched kk c4 x M u t t' with hGm
    set P2 : ℕ × ℕ → ℝ := fun p => claimP_high_bands_deleted_Phi (QP[pc, p.1, p.2, s]) s.toSched
      (k + 1) (k + 1) (s.band kk) γ (Rf p.1 p.2) with hP2
    have hcan : ∀ p ∈ pc.kbox ×ˢ pc.kbox, P1 p ≤ P2 p + 2 * Gm p := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
      exact claimP_high_bands_deleted_cancel_ct (QP[pc, p.1, p.2, s]) (hZ p.1 p.2) s.toSched kk c4 γ
        (Rf p.1 p.2) fun x M hM u _ t ht t' ht' hL =>
          claimP_high_bands_deleted_cancel_point (QP[pc, p.1, p.2, s]) hb hR hY s.toSched hOK
            (hINT p.1 p.2) kk c4 γ (Rf p.1 p.2) hsmall (hCS p.1 hp1 p.2 hp2) x M hM u t t' ht ht' hL
    have hgb : ∀ p, Gm p ≤ 2 ^ N * (claimP_high_bands_deleted_Gd (QP[pc, p.1, p.2, s])
          ((QP[pc, p.1, p.2, s]).lb (kk : ℕ)) (s.lo kk) c4
          + 2 * claimP_high_bands_deleted_mass (QP[pc, p.1, p.2, s]) * N *
            ∑ h : Fin (QP[pc, p.1, p.2, s]).H, ((QP[pc, p.1, p.2, s]).G h : ℝ) /
              (QP[pc, p.1, p.2, s]).R h) := fun p =>
      claimP_high_bands_deleted_guard_backward (QP[pc, p.1, p.2, s]) (hZ p.1 p.2) hR hG hY
        s.toSched hOK (hINT p.1 p.2) kk c4
    have hGdeq : ∑ p ∈ pc.kbox ×ˢ pc.kbox, claimP_high_bands_deleted_Gd (QP[pc, p.1, p.2, s])
        ((QP[pc, p.1, p.2, s]).lb (kk : ℕ)) (s.lo kk) c4 ≤ g := by
      have e : ∀ p : ℕ × ℕ, claimP_high_bands_deleted_Gd (QP[pc, p.1, p.2, s])
          ((QP[pc, p.1, p.2, s]).lb (kk : ℕ)) (s.lo kk) c4 =
          ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset, pc.jw x M p.1 p.2 *
            (((pc.base.ubox ×ˢ Finset.range pc.base.Y).filter (fun uy =>
              dist1 ((((Pk pc.P (kOf p.1 p.2 (s.lab kk))).eval (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
                (pc.b : ℝ) ^ (s.lo kk)) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (-c4))).card : ℝ) /
              ((∏ h : Fin pc.base.H, (pc.base.R h : ℝ)) * pc.base.Y) := by
        intro p
        have e1 : (QP[pc, p.1, p.2, s]).lb (kk : ℕ) = s.lab kk := claimP_high_bands_deleted_lbOf_eq s kk
        rw [e1]
        unfold claimP_high_bands_deleted_Gd
        rfl
      rw [Finset.sum_congr rfl fun p _ => e p]
      rw [Finset.sum_product (f := fun p : ℕ × ℕ => ∑ x ∈ Finset.range pc.xN, ∑ M ∈ pc.base.Mset,
          pc.jw x M p.1 p.2 *
            (((pc.base.ubox ×ˢ Finset.range pc.base.Y).filter (fun uy =>
              dist1 ((((Pk pc.P (kOf p.1 p.2 (s.lab kk))).eval (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
                (pc.b : ℝ) ^ (s.lo kk)) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (-c4))).card : ℝ) /
              ((∏ h : Fin pc.base.H, (pc.base.R h : ℝ)) * pc.base.Y))]
      exact hguard kk
    have h2 : ∑ p ∈ pc.kbox ×ˢ pc.kbox, 2 * claimP_high_bands_deleted_mass (QP[pc, p.1, p.2, s]) *
        (N : ℝ) * ∑ h : Fin (QP[pc, p.1, p.2, s]).H, ((QP[pc, p.1, p.2, s]).G h : ℝ) /
              (QP[pc, p.1, p.2, s]).R h ≤ 4 * N * (Hmax * ε) := by
      have eGR : ∀ p : ℕ × ℕ, ∑ h : Fin (QP[pc, p.1, p.2, s]).H, ((QP[pc, p.1, p.2, s]).G h : ℝ) /
          (QP[pc, p.1, p.2, s]).R h = ∑ h : Fin pc.base.H, (pc.base.G h : ℝ) / pc.base.R h :=
        fun p => rfl
      simp only [eGR]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      have hm : ∑ p ∈ pc.kbox ×ˢ pc.kbox, claimP_high_bands_deleted_mass (QP[pc, p.1, p.2, s]) ≤ 2 := by
        rw [Finset.sum_product (f := fun p : ℕ × ℕ => claimP_high_bands_deleted_mass (QP[pc, p.1, p.2, s]))]
        exact hmassp
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      calc 2 * (∑ p ∈ pc.kbox ×ˢ pc.kbox, claimP_high_bands_deleted_mass (QP[pc, p.1, p.2, s])) * N *
            ∑ h : Fin pc.base.H, (pc.base.G h : ℝ) / pc.base.R h
          ≤ 2 * 2 * N * (Hmax * ε) := by
            apply mul_le_mul _ hGR hGR0 (by positivity)
            apply mul_le_mul_of_nonneg_right _ hN0
            linarith
        _ = 4 * N * (Hmax * ε) := by ring
    have hSG : ∑ p ∈ pc.kbox ×ˢ pc.kbox, Gm p ≤ 2 ^ N * (g + 4 * N * (Hmax * ε)) := by
      refine (Finset.sum_le_sum fun p _ => hgb p).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hGdeq h2) (by positivity)
    have hmono : ∀ p : ℕ × ℕ, P2 p ≤ claimP_high_bands_deleted_Phi (QP[pc, p.1, p.2, s]) s.toSched
        (k + 1) (k + 1) (claimP_high_bands_deleted_hcf pc s (k + 1)) γ (Rf p.1 p.2) := by
      intro p
      apply claimP_high_bands_deleted_mono _ (hZ p.1 p.2) hR hY s.toSched _ _ _ _ γ (Rf p.1 p.2)
      · unfold claimP_high_bands_deleted_hcf
        by_cases hk1 : k + 1 < N
        · rw [dif_pos hk1]
          exact hsort _ _ (Fin.mk_le_mk.2 (by omega))
        · rw [dif_neg hk1]; exact le_of_lt (s.band kk).2
      · intro i hi
        exact hsort _ _ (Fin.mk_le_mk.2 (by omega))
    -- assemble
    have hΦk : Φ k = ∑ p ∈ pc.kbox ×ˢ pc.kbox, A p := by
      simp only [hΦ, claimP_high_bands_deleted_Phit, hhck, hA]
      rw [Finset.sum_product (f := fun p => claimP_high_bands_deleted_Phi (QP[pc, p.1, p.2, s])
        s.toSched k k (s.band kk) γ (Rf p.1 p.2))]
    have hΦk1 : Φ (k + 1) = ∑ p ∈ pc.kbox ×ˢ pc.kbox,
        claimP_high_bands_deleted_Phi (QP[pc, p.1, p.2, s]) s.toSched
        (k + 1) (k + 1) (claimP_high_bands_deleted_hcf pc s (k + 1)) γ (Rf p.1 p.2) := by
      simp only [hΦ, claimP_high_bands_deleted_Phit]
      rw [Finset.sum_product (f := fun p => claimP_high_bands_deleted_Phi (QP[pc, p.1, p.2, s])
        s.toSched (k + 1) (k + 1) (claimP_high_bands_deleted_hcf pc s (k + 1)) γ (Rf p.1 p.2))]
    have hB1 : ∑ p ∈ pc.kbox ×ˢ pc.kbox, (P1 p + W p * e) ≤
        Φ (k + 1) + 2 * (2 ^ N * (g + 4 * N * (Hmax * ε))) + 2 * e := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hΦk1]
      have h1 : ∑ p ∈ pc.kbox ×ˢ pc.kbox, P1 p ≤ ∑ p ∈ pc.kbox ×ˢ pc.kbox, (P2 p + 2 * Gm p) :=
        Finset.sum_le_sum hcan
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      have h2 : ∑ p ∈ pc.kbox ×ˢ pc.kbox, P2 p ≤ ∑ p ∈ pc.kbox ×ˢ pc.kbox,
          claimP_high_bands_deleted_Phi (QP[pc, p.1, p.2, s]) s.toSched
          (k + 1) (k + 1) (claimP_high_bands_deleted_hcf pc s (k + 1)) γ (Rf p.1 p.2) :=
        Finset.sum_le_sum fun p _ => hmono p
      have h3 := mul_le_mul_of_nonneg_right hSW he0
      linarith
    rw [hΦk]
    have hB0 : 0 ≤ ∑ p ∈ pc.kbox ×ˢ pc.kbox, (P1 p + W p * e) :=
      Finset.sum_nonneg fun p _ => add_nonneg (hP10 p) (mul_nonneg (hW0 p) he0)
    calc (∑ p ∈ pc.kbox ×ˢ pc.kbox, A p) ^ 2
        ≤ (∑ p ∈ pc.kbox ×ˢ pc.kbox, W p) * ∑ p ∈ pc.kbox ×ˢ pc.kbox, (P1 p + W p * e) := hCS2
      _ ≤ 2 * (Φ (k + 1) + 2 * (2 ^ N * (g + 4 * N * (Hmax * ε))) + 2 * e) :=
          mul_le_mul hSW hB1 hB0 (by norm_num)
      _ ≤ 2 * (Φ (k + 1) + E) := by
          have : 2 * (2 ^ N * (g + 4 * N * (Hmax * ε))) + 2 * e ≤ E := by nlinarith
          linarith
  have hit := claim_high_bands_deleted_iter Φ 2 E (by norm_num) hE0 hE1 hΦ0 N hstep N 0 (by omega)
  simp only [zero_add] at hit
  -- start
  have hmodel : pc.model γ Rf a a' ≤ Φ 0 := by
    rw [claimP_high_bands_deleted_model_eq pc s]
    simp only [hΦ, claimP_high_bands_deleted_Phit]
    refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
    refine (claimP_high_bands_deleted_start (QP[pc, k1, k2, s]) hb1 (hZ k1 k2) hR hG s.toSched γ
      (Rf k1 k2) (a k1 k2) (a' k1 k2) (ha k1 k2).1 (ha k1 k2).2).trans ?_
    exact claimP_high_bands_deleted_mono _ (hZ k1 k2) hR hY s.toSched 0 0 0 _ γ (Rf k1 k2)
      (Nat.zero_le _) (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hmodel02 : 0 ≤ pc.model γ Rf a a' ∧ pc.model γ Rf a a' ≤ 2 := by
    rw [claimP_high_bands_deleted_model_eq pc s]
    constructor
    · exact Finset.sum_nonneg fun k1 _ => Finset.sum_nonneg fun k2 _ =>
        (claimP_high_bands_deleted_model_le _ (hZ k1 k2) γ (Rf k1 k2) _ _).1
    · refine le_trans ?_ hmassp
      exact Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
        (claimP_high_bands_deleted_model_le _ (hZ k1 k2) γ (Rf k1 k2) _ _).2
  -- finish
  have hfin : Φ N = pc.term s γ Rf := by
    rw [claimP_high_bands_deleted_term_eq pc s]
    simp only [hΦ, claimP_high_bands_deleted_Phit]
    have hN : claimP_high_bands_deleted_hcf pc s N = pc.H := by
      unfold claimP_high_bands_deleted_hcf; rw [dif_neg (lt_irrefl _)]
    rw [hN]
    refine Finset.sum_congr rfl fun k1 hk1 => Finset.sum_congr rfl fun k2 hk2 => ?_
    exact claimP_high_bands_deleted_finish_ct (QP[pc, k1, k2, s]) hb s.toSched (hINT k1 k2) γ
      (Rf k1 k2) (hrange k1 hk1 k2 hk2)
  refine ⟨?_, hmodel02.1, hmodel02.2, hfin ▸ hΦ0 N⟩
  calc pc.model γ Rf a a' ^ (2 ^ N) ≤ Φ 0 ^ (2 ^ N) := pow_le_pow_left₀ hmodel02.1 hmodel _
    _ ≤ claim_high_bands_deleted_G 2 N * (Φ N + E) := hit
    _ = _ := by rw [hfin]


/-! ## The order of choices and the assembly -/

theorem claimP_high_bands_deleted_tend (b : ℕ) (hb : 2 ≤ b) (r : ℝ) (hr : 0 < r) (B : ℝ) :
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → B ≤ ((b : ℝ) ^ ν) ^ r := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ r) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hr).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop B)

/-- the small-parameter facts: `0 < η₁ ≤ Δ/80`, `0 < χ ≤ 1`, and the first-stage data. -/
theorem claimP_high_bands_deleted_params (b : ℕ) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) :
    PRegime b P (fun pp => 0 < pp.η1 ∧ pp.η1 ≤ 2 * lam P.natDegree / (pp.m : ℝ) ^ pp.k / 80 ∧
      0 < pp.χ ∧ pp.χ ≤ 1 ∧ HaightOK P.natDegree pp.m pp.E ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ pp.a0 s ∧ pp.a0 s ≤ 2 * lam P.natDegree) ∧
      CPOKP b P pp.CP) := by
  intro m E hE a0 c0 l' ha hc0 CP hCP
  have hm : (0 : ℝ) < m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  refine ⟨0, fun k _ _ => ⟨2 * lam P.natDegree / (m : ℝ) ^ k / 80, by unfold lam; positivity,
    fun η1 h1 h2 => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le, hE,
      fun s h0 h2' => ⟨(ha s h0 h2').1, (ha s h0 h2').2.1⟩, hCP⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
/-- **`claimP_high_bands_deleted`** from `claimP_mass`, `claimP_guard`, `claimP_cauchy_step`. -/
theorem claimP_high_bands_deleted_holds (h_mass : claimP_mass) (h_guard : claimP_guard)
    (h_cauchy_step : claimP_cauchy_step) : claimP_high_bands_deleted := by
  intro b hb P hd hlead γ hγ D u hu
  have H := pregime_and (h_mass b hb P hd hlead γ hγ D u hu)
    (pregime_and (h_guard b hb P hd hlead γ hγ D u hu)
      (pregime_and (h_cauchy_step b hb P hd hlead γ hγ D u hu)
        (claimP_high_bands_deleted_params b P hd)))
  refine pregime_mono H ?_
  intro pp ⟨hMs, hGd, hCSr, hη1, hηΔ, hχ, hχ1, hE, ha, hCPok⟩ ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, hmass⟩ := hMs ν1 bands hbands
  obtain ⟨c40, hc40, hgd⟩ := hGd ν1 bands hbands
  obtain ⟨c40', hc40', hcs⟩ := hCSr ν1 bands hbands
  set c4 : ℝ := min c40 c40' / 2 with hc4
  have hc4p : 0 < c4 := by positivity
  have hc4a : c4 < c40 := by have := min_le_left c40 c40'; rw [hc4]; linarith
  have hc4b : c4 < c40' := by have := min_le_right c40 c40'; rw [hc4]; linarith
  obtain ⟨cg, hcg, Cg, hCg, νg, hg⟩ := hgd c4 hc4p hc4a
  obtain ⟨νc, hcsν⟩ := hcs c4 hc4p hc4b
  set d := P.natDegree with hdd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hm1 : (1 : ℝ) ≤ pp.m := by exact_mod_cast hE.1
  set Δ : ℝ := 2 * lam d / (pp.m : ℝ) ^ pp.k with hΔdef
  have hΔ : 0 < Δ := by rw [hΔdef]; unfold lam; positivity
  have hΔle : Δ ≤ 1 / 1500 := by
    have hmk : (1 : ℝ) ≤ (pp.m : ℝ) ^ pp.k := one_le_pow₀ hm1
    have hl : lam d ≤ 1 / 3000 := by
      unfold lam
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    have hl0 : 0 ≤ lam d := by unfold lam; positivity
    rw [hΔdef, div_le_iff₀ (by positivity)]
    nlinarith
  have hη1' : pp.η1 ≤ 1 / 100 := by
    have : pp.η1 ≤ Δ / 80 := hηΔ
    linarith
  set Hmax : ℕ := ⌈4 * (3 * (d : ℝ) + 3) / Δ⌉₊ with hHmax
  set cs : ℝ := pp.χ ^ (2 * Hmax + 1) * pp.η1 with hcs
  have hcs0 : 0 < cs := by positivity
  set Kn : ℕ := ⌈3 * Δ / cs⌉₊ with hKn
  set Nmax : ℕ := claim_high_bands_deleted_Bk (2 * Kn) Hmax with hNmax
  set ηs : ℝ := (min 1 pp.χ) ^ (2 * Hmax) * pp.η1 with hηs
  have hηs0 : 0 < ηs := by
    have : 0 < min 1 pp.χ := lt_min one_pos hχ
    positivity
  obtain ⟨r0, hr0⟩ := claim_high_bands_deleted_P_nonneg P (by omega) hlead
  set c : ℝ := min cg (ηs / 2) with hc
  have hc0 : 0 < c := lt_min hcg (by positivity)
  set C' : ℝ := 2 * 2 ^ Nmax * (Cg + 8 * Nmax * Hmax) + 64 with hC'
  have hC'0 : 0 ≤ C' := by positivity
  set GG : ℝ := claim_high_bands_deleted_G 2 Nmax with hGG
  have hGG1 : 1 ≤ GG := claim_high_bands_deleted_G_one_le 2 (by norm_num) Nmax
  -- eventual conditions
  obtain ⟨νa, hνa⟩ := claimP_high_bands_deleted_tend b hb ηs hηs0 2
  obtain ⟨νs, hνs⟩ := claimP_high_bands_deleted_tend b hb (3 * Δ / 80) (by positivity)
    (1 + (Nmax : ℝ))
  obtain ⟨νr1, hνr1⟩ := claimP_high_bands_deleted_tend b hb 0.09 (by norm_num)
    (2 * (2 * (Hmax : ℝ) + 2 * Nmax + 1))
  obtain ⟨νr2, hνr2⟩ := claimP_high_bands_deleted_tend b hb 1 one_pos (2 * |r0|)
  obtain ⟨νs1, hνs1⟩ := claim_high_bands_deleted_small b hb Cm cm hcm
  obtain ⟨νs2, hνs2⟩ := claim_high_bands_deleted_small b hb C' c hc0
  set ν0 : ℕ := ν1 + νm + νg + νc + pp.CP + 200 + ⌈2 / cs⌉₊ + (⌈80 / (19 * Δ)⌉₊ + 1) + νa + νs +
    νr1 + νr2 + νs1 + νs2 with hν0
  refine ⟨2 ^ Nmax, Nat.one_le_two_pow, Nmax, c, hc0, 2 ^ (2 ^ Nmax) * GG * (1 + C'),
    by positivity, ν0, ?_⟩
  intro ν hν K hK aa aa' haa Rf hRf
  have hν1 : ν1 ≤ ν := by omega
  have hνm : νm ≤ ν := by omega
  have hνg : νg ≤ ν := by omega
  have hνc : νc ≤ ν := by omega
  have hνCP : pp.CP ≤ ν := by omega
  have hν200 : 200 ≤ ν := by omega
  have hνone : 1 ≤ ν := by omega
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  show ∃ N ≤ Nmax, ∃ s : PSched pc.H N, pc.SchedOKP s ∧
    pc.model γ Rf aa aa' ^ (2 ^ Nmax) ≤ 2 ^ (2 ^ Nmax) * GG * (1 + C') * pc.term s γ Rf +
      2 ^ (2 ^ Nmax) * GG * (1 + C') * X ^ (-c)
  have hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd := hbands ν hν1 K hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone (Kok_one_le hb hu hK) hK.2
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hH : pc.H ≤ Hmax :=
    claimP_high_bands_deleted_Hbound P hd (pp.at b ν K) hE.1 ν (tv b ν K) ht0 ht2 (bands ν K) hB
      hνCP hνone
  have hνcs : 2 / (pc.pr.χ ^ (2 * Hmax + 1) * pc.pr.η1) ≤ pc.ν := by
    have := Nat.le_ceil (2 / cs)
    have h2 : ((⌈2 / cs⌉₊ : ℕ) : ℝ) ≤ ν := by exact_mod_cast (show ⌈2 / cs⌉₊ ≤ ν by omega)
    show 2 / cs ≤ (ν : ℝ)
    linarith
  have hνd : 80 / (19 * Dl pc.P.natDegree pc.pr) < pc.ν := by
    have := Nat.le_ceil (80 / (19 * Δ))
    have h2 : ((⌈80 / (19 * Δ)⌉₊ : ℕ) : ℝ) + 1 ≤ ν := by
      exact_mod_cast (show ⌈80 / (19 * Δ)⌉₊ + 1 ≤ ν by omega)
    show 80 / (19 * Δ) < (ν : ℝ)
    linarith
  obtain ⟨N, hN, s, hOK, hINT⟩ := claimP_high_bands_deleted_sched pc Hmax hH hB hη1 hηΔ hχ hχ1 hΔ
    hνcs hνd
  refine ⟨N, hN, s, hOK, ?_⟩
  -- basic facts
  have hbη : 0 ≤ pc.base.pr.η1 := hη1.le
  have hR : ∀ h, 1 ≤ pc.base.R h :=
    claim_high_bands_deleted_R_one_le pc.base (by show 1 ≤ b; omega) hbη
  have hG : ∀ h, 1 ≤ pc.base.G h :=
    claim_high_bands_deleted_G_one_le' pc.base (by show 1 ≤ b; omega) hbη
  have hY : 1 ≤ pc.base.Y := hR _
  have hmass2 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 ≤ 2 := by
    have h1 := (hmass ν hνm K hK).1
    have h2 := hνs1 ν (by omega)
    have := (abs_le.1 h1).2
    linarith
  -- ratio
  set ε : ℝ := 2 * X ^ (-(ηs / 2)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεr : ∀ h : Fin pc.base.H, (pc.base.G h : ℝ) / pc.base.R h ≤ ε := fun h =>
    claimP_high_bands_deleted_ratio_ct pc.base hb Hmax hH hη1 hχ (hνa ν (by omega)) h h.2
  -- guard
  set g : ℝ := Cg * X ^ (-cg) with hgdef
  have hg0 : 0 ≤ g := by positivity
  have hwdm : ∀ h : Fin pc.base.H, pc.base.wd (pc.H - 1) ≤ pc.base.wd h := by
    intro h
    show pp.χ * (pp.χ ^ (2 * (pc.H - 1)) * pp.η1) * ν ≤ pp.χ * (pp.χ ^ (2 * (h : ℕ)) * pp.η1) * ν
    have hk' : (h : ℕ) ≤ pc.H - 1 := Nat.le_sub_one_of_lt h.2
    have : pp.χ ^ (2 * (pc.H - 1)) ≤ pp.χ ^ (2 * (h : ℕ)) :=
      pow_le_of_le_one' hχ.le hχ1 (Nat.mul_le_mul_left 2 hk')
    have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
    have : pp.χ * (pp.χ ^ (2 * (pc.H - 1)) * pp.η1) ≤ pp.χ * (pp.χ ^ (2 * (h : ℕ)) * pp.η1) := by
      apply mul_le_mul_of_nonneg_left _ hχ.le
      exact mul_le_mul_of_nonneg_right this hη1.le
    exact mul_le_mul_of_nonneg_right this hν0
  have hguard : ∀ k : Fin N, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      ∑ M ∈ pc.base.Mset, pc.jw x M k1 k2 *
        (((pc.base.ubox ×ˢ Finset.range pc.base.Y).filter (fun uy =>
          dist1 ((((Pk pc.P (kOf k1 k2 (s.lab k))).eval (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
            (pc.b : ℝ) ^ (s.lo k)) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (-c4))).card : ℝ) /
          ((∏ h : Fin pc.base.H, (pc.base.R h : ℝ)) * pc.base.Y) ≤ g := by
    intro k
    have hOKk := hOK k
    have hlo1 : (1.79 : ℝ) * ν ≤ s.lo k := by
      have h1 := hOKk.1
      have h2 := claimP_high_bands_deleted_bot_ge P (pp.at b ν K) ν (bands ν K) (tv b ν K) hB
        (s.band k) (s.band k).2
      have h3 : (0.9 : ℝ) * ν - 1 ≤ (Aex ν : ℝ) := by
        unfold Aex; have := Nat.sub_one_lt_floor ((0.9 : ℝ) * ν); linarith
      have h4 : ((2 * Aex ν : ℕ) : ℝ) ≤ s.lo k := by exact_mod_cast h2.trans h1
      push_cast at h4
      have h5 : (200 : ℝ) ≤ ν := by exact_mod_cast hν200
      linarith
    have hlo2 : (s.lo k : ℝ) + pc.base.wd (pc.H - 1) ≤ pc.top := by
      have h1 := hOKk.2.2.2.1
      have h2 := hOKk.2.2.1
      have h3 := claimP_high_bands_deleted_top_le P (pp.at b ν K) ν (bands ν K) (tv b ν K) hB
        (s.band k) (s.band k).2
      have h4 : (s.hi k : ℝ) ≤ pc.top := by exact_mod_cast h2.trans h3
      have h5 := hwdm (s.band k)
      linarith
    exact hg ν hνg K hK (s.lab k) (s.lo k) hlo1 hlo2
  -- hsmall
  have hsmall : ∀ i : Fin pc.base.H, (pc.base.R i : ℝ) + N * pc.base.G i ≤
      ((pc.b : ℝ) ^ pc.ν) ^ (pc.base.Δ / 20) := by
    have hηh : ∀ h : ℕ, pc.base.η h ≤ pp.η1 := by
      intro h
      show pp.χ ^ (2 * h) * pp.η1 ≤ pp.η1
      have : pp.χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
      nlinarith
    have hηh0 : ∀ h : ℕ, 0 ≤ pc.base.η h := fun h => by
      show 0 ≤ pp.χ ^ (2 * h) * pp.η1
      positivity
    have hXrn : 0 ≤ pc.base.Xr := hX0.le
    have hRle : ∀ h : ℕ, (pc.base.R h : ℝ) ≤ X ^ (Δ / 80) := by
      intro h
      refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le hX1 ((hηh h).trans hηΔ)
    have hGle : ∀ h : ℕ, (pc.base.G h : ℝ) ≤ X ^ (Δ / 80) := by
      intro h
      refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by
        have := hηh h; have := hηh0 h; have : pp.η1 ≤ Δ / 80 := hηΔ; linarith)
    intro i
    have hNr : (N : ℝ) ≤ Nmax := by exact_mod_cast hN
    have h1 := hνs ν (by omega)
    have hsplit : X ^ (Δ / 20) = X ^ (Δ / 80) * X ^ (3 * Δ / 80) := by
      rw [← Real.rpow_add hX0]; congr 1; ring
    have h80 : 0 ≤ X ^ (Δ / 80) := by positivity
    show (pc.base.R i : ℝ) + N * pc.base.G i ≤ X ^ (Δ / 20)
    rw [hsplit]
    calc (pc.base.R i : ℝ) + N * pc.base.G i ≤ X ^ (Δ / 80) + Nmax * X ^ (Δ / 80) := by
          have := hGle i
          have := hRle i
          nlinarith [Nat.cast_nonneg (α := ℝ) (pc.base.G i), Nat.cast_nonneg (α := ℝ) N]
      _ = X ^ (Δ / 80) * (1 + Nmax) := by ring
      _ ≤ X ^ (Δ / 80) * X ^ (3 * Δ / 80) := mul_le_mul_of_nonneg_left h1 h80
  -- cauchy step
  have hCSq : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox,
      claimP_high_bands_deleted_CSP (QP[pc, k1, k2, s]) c4 := by
    intro k1 hk1 k2 hk2 x M hM hwt ii hh lo hi hlo hhi hw1 hw2 v hv uh huh ul hul y hy Δt hΔt htent hunm
    have hjw : pc.jw x M k1 k2 ≠ 0 := hwt
    have hWx : (0 ≤ x ∧ x < (pc.xN : ℤ)) ∧ pc.W 1 x M k1 k2 ≠ 0 := by
      unfold PCtx.jw PCtx.Wext at hjw
      by_cases hc : 0 ≤ x ∧ x < (pc.xN : ℤ)
      · rw [if_pos hc] at hjw
        exact ⟨hc, fun h => hjw (by rw [h]; simp)⟩
      · rw [if_neg hc] at hjw; simp at hjw
    exact hcsν ν hνc K hK x hWx.1.1 hWx.1.2 M hM k1 hk1 k2 hk2 hWx.2 ii hh lo hi hlo hhi hw1 hw2
      v hv uh huh ul hul y hy Δt hΔt htent hunm
  -- range
  have hrange := fun k1 hk1 k2 hk2 => claimP_high_bands_deleted_range pc hb Hmax Nmax hH hE
    (ha (tv b ν K) ht0 ht2).1 (ha (tv b ν K) ht0 ht2).2 hB hη1 hη1' hχ hχ1 hd hCPok r0 hr0
    (hνr1 ν (by omega)) (by have := hνr2 ν (by omega); rwa [Real.rpow_one] at this) hK1 hK.2
    hνone hN s.toSched k1 k2 hk1 hk2
  -- windows
  have hwin : ∀ k1 k2, pc.Xn ≤ aa k1 k2 ∧ aa' k1 k2 ≤ 2 * pc.b * pc.Xn := by
    intro k1 k2
    obtain ⟨h1, h2⟩ := haa k1 k2
    refine ⟨h1, ?_⟩
    have : 2 * b ^ (ν + 1) = 2 * b * b ^ ν := by ring
    show aa' k1 k2 ≤ 2 * b * b ^ ν
    omega
  -- the error
  have hXc : X ^ (-cg) ≤ X ^ (-c) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by simp only [neg_le_neg_iff]; exact min_le_left _ _)
  have hXη : X ^ (-(ηs / 2)) ≤ X ^ (-c) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by simp only [neg_le_neg_iff]; exact min_le_right _ _)
  have hXc0 : 0 ≤ X ^ (-c) := by positivity
  have hEbd : 2 * (2 : ℝ) ^ N * (g + 4 * N * (Hmax * ε)) + 32 * ε ≤ C' * X ^ (-c) := by
    have hNr : (N : ℝ) ≤ Nmax := by exact_mod_cast hN
    have h2N : (2 : ℝ) ^ N ≤ 2 ^ Nmax := pow_le_pow_right₀ (by norm_num) hN
    have hg' : g ≤ Cg * X ^ (-c) := mul_le_mul_of_nonneg_left hXc hCg
    have hε' : ε ≤ 2 * X ^ (-c) := by rw [hε]; linarith
    have hH0 : (0 : ℝ) ≤ Hmax := Nat.cast_nonneg _
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have e1 : 4 * (N : ℝ) * (Hmax * ε) ≤ 8 * Nmax * Hmax * X ^ (-c) := by
      have := mul_le_mul_of_nonneg_left hε' (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hN0) hH0)
      have h3 : 4 * (N : ℝ) * Hmax * (2 * X ^ (-c)) ≤ 4 * Nmax * Hmax * (2 * X ^ (-c)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hH0
        linarith
      nlinarith
    have e2 : g + 4 * N * (Hmax * ε) ≤ (Cg + 8 * Nmax * Hmax) * X ^ (-c) := by nlinarith
    have e3 : 2 * (2 : ℝ) ^ N * (g + 4 * N * (Hmax * ε)) ≤ 2 * 2 ^ Nmax * ((Cg + 8 * Nmax * Hmax) * X ^ (-c)) := by
      apply mul_le_mul (by linarith) e2 (by positivity) (by positivity)
    rw [hC']
    nlinarith
  have hE1 : C' * X ^ (-c) ≤ 1 := hνs2 ν (by omega)
  obtain ⟨hmain, hm0, hm2, ht0'⟩ := claimP_high_bands_deleted_scale pc hb s hOK hINT hR hG hY hmass2
    ε hε0 hεr Hmax hH c4 g hg0 hguard hsmall hCSq hrange γ Rf aa aa' hwin (C' * X ^ (-c)) hEbd hE1
  have hlift := claim_high_bands_deleted_lift _ _ hm0 hm2 le_rfl N Nmax hN
  have hGN : claim_high_bands_deleted_G 2 N ≤ GG := claim_high_bands_deleted_G_mono 2 (by norm_num) hN
  have hE0' : 0 ≤ C' * X ^ (-c) := by positivity
  calc pc.model γ Rf aa aa' ^ (2 ^ Nmax) ≤ 2 ^ (2 ^ Nmax) * pc.model γ Rf aa aa' ^ (2 ^ N) := hlift
    _ ≤ 2 ^ (2 ^ Nmax) * (claim_high_bands_deleted_G 2 N * (pc.term s γ Rf + C' * X ^ (-c))) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ ≤ 2 ^ (2 ^ Nmax) * (GG * (pc.term s γ Rf + C' * X ^ (-c))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hGN (by positivity)
    _ ≤ _ := by
        have h1 : 0 ≤ (2 : ℝ) ^ (2 ^ Nmax) * GG := by positivity
        have h2 : pc.term s γ Rf ≤ (1 + C') * pc.term s γ Rf := by nlinarith
        have h3 : C' * X ^ (-c) ≤ (1 + C') * X ^ (-c) := by nlinarith
        have := mul_le_mul_of_nonneg_left (add_le_add h2 h3) h1
        nlinarith

example : type_of% @claimP_high_bands_deleted_holds =
    (claimP_mass → claimP_guard → claimP_cauchy_step → claimP_high_bands_deleted) := rfl


end

end H4.IntP
