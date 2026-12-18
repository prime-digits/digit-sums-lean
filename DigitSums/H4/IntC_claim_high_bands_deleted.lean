import Mathlib
import DigitSums.H4.IntSkeleton
import DigitSums.H4.CauchyTranslate
import DigitSums.H4.GuardedWord

/-!
# `claim_high_bands_deleted` (INT §6) from named sub-lemmas

The §6 induction over differencing steps is organised through the stage quantity
`claim_high_bands_deleted_Phi ct s k kd hc γ Rp`:

* `k`  — number of steps already taken (copies `ω` with `ω i = false` for `i ≥ k`, draws of steps
  `i ≥ k` frozen at `0`, draws of steps `i < k` from the laws (8));
* `kd` — the words deleted so far: copy `ω` has lost the word `[lo i, hi i)` of every step `i < kd`
  whose formal corner equals the earlier-band part of `ω` (`claim_high_bands_deleted_acts`);
* `hc` — coordinates `u_h`, `h ≥ hc`, and `y` are inner (absolute inner rectangular mean),
  coordinates `u_h`, `h < hc`, are outer.

With `hc s k` the band of step `k` (`H` after the last step) and `Φ_k = Phi s k k (hc s k)`:

* `start`   : `model ≤ Phi s 0 0 0`                                  (§6 ¶2)
* `mono`    : moving coordinates outward only increases `Phi`         (triangle inequality)
* `cauchy`  : `Φ_k² ≤ C·Phi s (k+1) k (hc s k) + C X^{-c}`          (§6 ¶5: translate, Cauchy, translate back)
* `cancel`  : `Phi s (k+1) k hc ≤ Phi s (k+1) (k+1) hc + C X^{-c}`   (§6 ¶3, ¶5: guards + `claim_cauchy_step`)
* `finish`  : `Phi s N N H ≤ term s`                                  (§6 end: only low digits remain)
* `iter`    : `Φ_0^{2^N} ≤ G_N (Φ_N + E)`                             (pure induction)
* `sched`   : an INT schedule (sorted by band, every word × every earlier formal corner) exists.

All sub-lemmas are proved in this file (no `sorry`).  Earlier skeleton claims used (sorried in
`IntSkeleton.lean`, being proved by other workers): `claim_eq4` (`Z ≥ 1`), `claim_mass`
(`(x, M)`-mass `≤ 2`), `claim_cauchy_step` (in `cancel_point`), `claim_guard` (in `guard_stage`).
`#print axioms claim_high_bands_deleted_proof`: `propext, sorryAx, Classical.choice, Quot.sound`
(`sorryAx` only through those four skeleton claims).
-/

open Finset Polynomial
open scoped Classical

namespace H4.Int

noncomputable section

/-! ## Definitions of the stage quantity -/

/-- step `i` acts on copy `ω`: the earlier-band part of `ω` is the formal corner of `i`. -/
def claim_high_bands_deleted_acts (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (i : Fin N)
    (ω : Fin N → Bool) : Prop :=
  ∀ j : Fin N, s.band j < s.band i → s.corner i j = ω j

/-- the words deleted from copy `ω` by the first `kd` steps. -/
def claim_high_bands_deleted_dels (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (kd : ℕ)
    (ω : Fin N → Bool) : Finset (ℕ × ℕ) :=
  (Finset.univ.filter fun i : Fin N => (i : ℕ) < kd ∧ claim_high_bands_deleted_acts ct s i ω).image
    fun i => (s.lo i, s.hi i)

/-- the phase of copy `ω` after the deletions of the first `kd` steps:
`F(n) e(-γ ∑_{deleted words} s_b(word))`. -/
def claim_high_bands_deleted_Fd (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (kd : ℕ)
    (ω : Fin N → Bool) (γ : ℝ) (Rp : ℝ[X]) (n : ℤ) : ℂ :=
  ct.F γ Rp n * Spec.e (-(γ * ∑ w ∈ claim_high_bands_deleted_dels ct s kd ω,
    (Spec.sb ct.b (H4.word ct.b w.1 w.2 (ct.P.eval n)) : ℝ)))

/-- the law after `k` steps: `(x, M)` from `W/Z`, `u` uniform, draws of steps `i < k` from (8),
draws of steps `i ≥ k` frozen at `0`. -/
def claim_high_bands_deleted_lawK (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (k : ℕ) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  ct.jw x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) *
    ∏ i : Fin N, (if (i : ℕ) < k then
        ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t i) *
          ct.dlaw (s.band i) M (s.hi i) (ct.cornerPos s x M u t t' i) (t' i)
      else if t i = 0 ∧ t' i = 0 then 1 else 0)

/-- the inner rectangular mean over `u_h` (`h ≥ hc`) and `y` of the product over the `2^k` copies. -/
def claim_high_bands_deleted_inner (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (k kd hc : ℕ) (γ : ℝ)
    (Rp : ℝ[X]) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℂ :=
  ((∏ h : Fin ct.H, (if hc ≤ (h : ℕ) then (ct.R h : ℂ) else 1)) * (ct.Y : ℂ))⁻¹ *
    ∑ u' ∈ ct.ubox.filter (fun u' => ∀ h : Fin ct.H, (h : ℕ) < hc → u' h = u h),
      ∑ y ∈ Finset.range ct.Y,
        ∏ ω ∈ Finset.univ.filter (fun ω : Fin N → Bool => ∀ i : Fin N, k ≤ (i : ℕ) → ω i = false),
          cpow ω (claim_high_bands_deleted_Fd ct s kd ω γ Rp (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y))

/-- the stage quantity: law-average of the absolute inner mean (`x ∈ [X, 2X)`). -/
def claim_high_bands_deleted_Phi (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (k kd hc : ℕ) (γ : ℝ)
    (Rp : ℝ[X]) : ℝ :=
  ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
    ∑ t' ∈ ct.tbox s, claim_high_bands_deleted_lawK ct s k x M u t t' *
      ‖claim_high_bands_deleted_inner ct s k kd hc γ Rp x M u t t'‖

/-- the current band before step `k` (`H` after the last step). -/
def claim_high_bands_deleted_hc (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (k : ℕ) : ℕ :=
  if h : k < N then (s.band ⟨k, h⟩ : ℕ) else ct.H

/-- INT's schedule (§6 ¶4): steps in increasing band order, word widths at most `3 w_h`, and for
every copy `ω` the words of the steps acting on `ω` tile `[2A, dν + C_P)` (every word × every
formal corner of strictly earlier bands). -/
def claim_high_bands_deleted_INT (ct : Ctx) {N : ℕ} (s : Sched ct.H N) : Prop :=
  (∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) ∧
  (∀ i : Fin N, (s.hi i : ℝ) - s.lo i ≤ 3 * ct.wd (s.band i)) ∧
  ∀ ω : Fin N → Bool,
    (∀ w ∈ claim_high_bands_deleted_dels ct s N ω,
      2 * ct.A ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ ct.d * ct.ν + ct.pr.CP) ∧
    ∀ m : ℕ, 2 * ct.A ≤ m → m < ct.d * ct.ν + ct.pr.CP →
      ∃! w : ℕ × ℕ, w ∈ claim_high_bands_deleted_dels ct s N ω ∧ w.1 ≤ m ∧ m < w.2

/-! ## The iteration (PROVED) -/

/-- constants of the iteration: `G 0 = 1`, `G (m+1) = 4 C G(m)²`. -/
def claim_high_bands_deleted_G (C : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => 4 * C * claim_high_bands_deleted_G C m ^ 2

theorem claim_high_bands_deleted_G_one_le (C : ℝ) (hC : 1 ≤ C) (m : ℕ) :
    1 ≤ claim_high_bands_deleted_G C m := by
  induction m with
  | zero => simp [claim_high_bands_deleted_G]
  | succ m ih =>
    simp only [claim_high_bands_deleted_G]
    nlinarith

theorem claim_high_bands_deleted_G_mono (C : ℝ) (hC : 1 ≤ C) {m n : ℕ} (h : m ≤ n) :
    claim_high_bands_deleted_G C m ≤ claim_high_bands_deleted_G C n := by
  induction n with
  | zero => rw [Nat.le_zero.1 h]
  | succ n ih =>
    rcases Nat.of_le_succ h with h' | h'
    · refine (ih h').trans ?_
      have h1 := claim_high_bands_deleted_G_one_le C hC n
      simp only [claim_high_bands_deleted_G]
      nlinarith
    · rw [h']

/-- the iterated Cauchy inequality: from `Φ_k² ≤ C (Φ_{k+1} + E)` for `k < N`. -/
theorem claim_high_bands_deleted_iter (Φ : ℕ → ℝ) (C E : ℝ) (hC : 1 ≤ C) (hE0 : 0 ≤ E)
    (hE1 : E ≤ 1) (h0 : ∀ k, 0 ≤ Φ k) (N : ℕ)
    (hstep : ∀ k < N, Φ k ^ 2 ≤ C * (Φ (k + 1) + E)) :
    ∀ m j, j + m ≤ N → Φ j ^ (2 ^ m) ≤ claim_high_bands_deleted_G C m * (Φ (j + m) + E) := by
  intro m
  induction m with
  | zero =>
    intro j _
    simp only [pow_zero, pow_one, claim_high_bands_deleted_G, one_mul, add_zero]
    linarith
  | succ m ih =>
    intro j hj
    have h1 := ih j (by omega)
    have hG := claim_high_bands_deleted_G_one_le C hC m
    have hst := hstep (j + m) (by omega)
    have hp : 0 ≤ Φ j ^ (2 ^ m) := pow_nonneg (h0 j) _
    have hΦ := h0 (j + m)
    have hΦ' := h0 (j + m + 1)
    calc Φ j ^ (2 ^ (m + 1)) = (Φ j ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (claim_high_bands_deleted_G C m * (Φ (j + m) + E)) ^ 2 :=
          pow_le_pow_left₀ hp h1 2
      _ = claim_high_bands_deleted_G C m ^ 2 * (Φ (j + m) + E) ^ 2 := by ring
      _ ≤ claim_high_bands_deleted_G C m ^ 2 * (2 * (C * (Φ (j + m + 1) + E)) + 2 * E) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have q1 : (Φ (j + m) + E) ^ 2 ≤ 2 * Φ (j + m) ^ 2 + 2 * E ^ 2 := by
            nlinarith [sq_nonneg (Φ (j + m) - E)]
          have q2 : E ^ 2 ≤ E := by nlinarith
          linarith
      _ ≤ claim_high_bands_deleted_G C (m + 1) * (Φ (j + (m + 1)) + E) := by
          simp only [claim_high_bands_deleted_G]
          rw [show j + (m + 1) = j + m + 1 by omega]
          have hG2 : 0 ≤ claim_high_bands_deleted_G C m ^ 2 := by positivity
          nlinarith [mul_nonneg hG2 hE0, mul_nonneg hG2 hΦ', mul_nonneg (mul_nonneg hG2 hE0) (by linarith : (0:ℝ) ≤ C - 1)]

/-- lifting the exponent to a fixed `2^Nmax` using `0 ≤ a ≤ 2`. -/
theorem claim_high_bands_deleted_lift (a b : ℝ) (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hab : a ≤ b)
    (N Nmax : ℕ) (hN : N ≤ Nmax) :
    a ^ (2 ^ Nmax) ≤ 2 ^ (2 ^ Nmax) * b ^ (2 ^ N) := by
  have hle : 2 ^ N ≤ 2 ^ Nmax := Nat.pow_le_pow_right (by norm_num) hN
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
  rw [hr, pow_add, pow_add]
  have h1 : a ^ (2 ^ N) ≤ b ^ (2 ^ N) := pow_le_pow_left₀ ha0 hab _
  have h2 : a ^ r ≤ 2 ^ r := pow_le_pow_left₀ ha0 ha2 _
  have h3 : (1 : ℝ) ≤ 2 ^ (2 ^ N) := one_le_pow₀ (by norm_num)
  have h4 : 0 ≤ a ^ (2 ^ N) := pow_nonneg ha0 _
  have h5 : 0 ≤ b ^ (2 ^ N) := le_trans h4 h1
  calc a ^ (2 ^ N) * a ^ r ≤ b ^ (2 ^ N) * 2 ^ r :=
        mul_le_mul h1 h2 (pow_nonneg ha0 _) h5
    _ ≤ 2 ^ (2 ^ N) * 2 ^ r * b ^ (2 ^ N) := by
        have q : 0 ≤ b ^ (2 ^ N) * 2 ^ r := mul_nonneg h5 (pow_nonneg (by norm_num) r)
        nlinarith [mul_nonneg (sub_nonneg.2 h3) q]

/-! ## Elementary facts (PROVED) -/

theorem claim_high_bands_deleted_jw_nonneg (ct : Ctx) (hZ : 0 ≤ ct.Z 1) (x : ℤ) (M : ℕ) :
    0 ≤ ct.jw x M := by
  unfold Ctx.jw Ctx.Wext Ctx.W
  apply div_nonneg (div_nonneg _ hZ) (by positivity)
  split_ifs
  · apply Finset.prod_nonneg; intro τ _
    unfold ptent
    refine mul_nonneg (inv_nonneg.2 (mul_nonneg zero_le_one ?_)) (le_max_left _ _)
    unfold Ctx.sig Ctx.Xr; exact Real.rpow_nonneg (by positivity) _
  · exact le_rfl

theorem claim_high_bands_deleted_dlaw_nonneg (ct : Ctx) (hb : Fin ct.H) (M p : ℕ) (c : ℤ)
    (t : ℕ) : 0 ≤ ct.dlaw hb M p c t := by
  unfold Ctx.dlaw Ctx.dwt
  apply div_nonneg
  · exact Finset.prod_nonneg fun α _ => le_max_left _ _
  · exact Finset.sum_nonneg fun t _ => Finset.prod_nonneg fun α _ => le_max_left _ _

theorem claim_high_bands_deleted_lawK_nonneg (ct : Ctx) (hZ : 0 ≤ ct.Z 1) {N : ℕ}
    (s : Sched ct.H N) (k : ℕ) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    0 ≤ claim_high_bands_deleted_lawK ct s k x M u t t' := by
  unfold claim_high_bands_deleted_lawK
  refine mul_nonneg (mul_nonneg (claim_high_bands_deleted_jw_nonneg ct hZ x M)
    (Finset.prod_nonneg fun h _ => inv_nonneg.2 (Nat.cast_nonneg _))) ?_
  apply Finset.prod_nonneg; intro i _
  split_ifs
  · exact mul_nonneg (claim_high_bands_deleted_dlaw_nonneg _ _ _ _ _ _)
      (claim_high_bands_deleted_dlaw_nonneg _ _ _ _ _ _)
  · exact zero_le_one
  · exact le_rfl

theorem claim_high_bands_deleted_Phi_nonneg (ct : Ctx) (hZ : 0 ≤ ct.Z 1) {N : ℕ}
    (s : Sched ct.H N) (k kd hc : ℕ) (γ : ℝ) (Rp : ℝ[X]) :
    0 ≤ claim_high_bands_deleted_Phi ct s k kd hc γ Rp := by
  unfold claim_high_bands_deleted_Phi
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
      mul_nonneg (claim_high_bands_deleted_lawK_nonneg ct hZ s k x M u t t') (norm_nonneg _)

theorem claim_high_bands_deleted_Xr_one_le (ct : Ctx) (hb : 1 ≤ ct.b) : 1 ≤ ct.Xr := by
  unfold Ctx.Xr; exact one_le_pow₀ (by exact_mod_cast hb)

theorem claim_high_bands_deleted_eta_nonneg (ct : Ctx) (hη : 0 ≤ ct.pr.η1) (h : ℕ) :
    0 ≤ ct.η h := by
  unfold Ctx.η; rw [pow_mul]; positivity

theorem claim_high_bands_deleted_R_one_le (ct : Ctx) (hb : 1 ≤ ct.b) (hη : 0 ≤ ct.pr.η1)
    (h : ℕ) : 1 ≤ ct.R h := by
  unfold Ctx.R; rw [Nat.one_le_floor_iff]
  exact Real.one_le_rpow (claim_high_bands_deleted_Xr_one_le ct hb)
    (claim_high_bands_deleted_eta_nonneg ct hη h)

theorem claim_high_bands_deleted_G_one_le' (ct : Ctx) (hb : 1 ≤ ct.b) (hη : 0 ≤ ct.pr.η1)
    (h : ℕ) : 1 ≤ ct.G h := by
  unfold Ctx.G; rw [Nat.one_le_floor_iff]
  exact Real.one_le_rpow (claim_high_bands_deleted_Xr_one_le ct hb)
    (by have := claim_high_bands_deleted_eta_nonneg ct hη h; linarith)

theorem claim_high_bands_deleted_card_ubox (ct : Ctx) :
    (ct.ubox.card : ℝ) = ∏ h : Fin ct.H, (ct.R h : ℝ) := by
  unfold Ctx.ubox; rw [Fintype.card_piFinset]; push_cast; simp

/-- a normalized sum of unit-bounded terms over `ubox × [0, Y)` has norm at most one. -/
theorem claim_high_bands_deleted_avg_le_one (ct : Ctx) (f : (Fin ct.H → ℕ) → ℕ → ℂ)
    (hf : ∀ u y, ‖f u y‖ ≤ 1) :
    ‖((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ * ∑ u ∈ ct.ubox, ∑ y ∈ range ct.Y, f u y‖ ≤ 1 := by
  set D : ℝ := (∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y with hD
  have hD0 : 0 ≤ D := by positivity
  have hcast : ((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y) = ((D : ℝ) : ℂ) := by
    rw [hD]; push_cast; rfl
  rw [hcast, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hD0]
  have hS : ‖∑ u ∈ ct.ubox, ∑ y ∈ range ct.Y, f u y‖ ≤ D := by
    calc ‖∑ u ∈ ct.ubox, ∑ y ∈ range ct.Y, f u y‖ ≤ ∑ u ∈ ct.ubox, ∑ y ∈ range ct.Y, (1 : ℝ) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => hf u y))
      _ = D := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          rw [hD, ← claim_high_bands_deleted_card_ubox]
  rcases hD0.lt_or_eq with hpos | hzero
  · calc D⁻¹ * ‖∑ u ∈ ct.ubox, ∑ y ∈ range ct.Y, f u y‖ ≤ D⁻¹ * D :=
          mul_le_mul_of_nonneg_left hS (inv_nonneg.2 hD0)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · rw [← hzero]; simp

theorem claim_high_bands_deleted_small (b : ℕ) (hb : 2 ≤ b) (C c : ℝ) (hc : 0 < c) :
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → C * ((b : ℝ) ^ ν) ^ (-c) ≤ 1 := by
  have h1 : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ (-c)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hc).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < b)))
  have h2 := h1.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / (|C| + 1) by positivity))
  obtain ⟨ν0, hν0⟩ := Filter.eventually_atTop.1 h2
  refine ⟨ν0, fun ν hν => ?_⟩
  have h3 := hν0 ν hν
  have h4 : 0 ≤ ((b : ℝ) ^ ν) ^ (-c) := Real.rpow_nonneg (by positivity) _
  have h5 : |C| * ((b : ℝ) ^ ν) ^ (-c) ≤ |C| * (1 / (|C| + 1)) :=
    mul_le_mul_of_nonneg_left h3.le (abs_nonneg _)
  have h6 : |C| * (1 / (|C| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  calc C * ((b : ℝ) ^ ν) ^ (-c) ≤ |C| * ((b : ℝ) ^ ν) ^ (-c) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h4
    _ ≤ 1 := h5.trans h6

/-! ## The INT schedule: steps band by band, every word × every formal corner -/

/-- a partial schedule: steps with a band, a word index (within the band) and a corner. -/
structure claim_high_bands_deleted_Stg (H : ℕ) where
  S : ℕ
  band : Fin S → Fin H
  word : Fin S → ℕ
  corner : Fin S → Fin S → Bool

noncomputable def claim_high_bands_deleted_E (n S : ℕ) : Fin (n * 2 ^ S) ≃ Fin n × (Fin S → Bool) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, Fintype.card_fun] :
    Fintype.card (Fin n × (Fin S → Bool)) = n * 2 ^ S)).symm

/-- append the steps of band `h`: one per word `< n` and per formal corner of the earlier steps. -/
noncomputable def claim_high_bands_deleted_ext {H : ℕ} (st : claim_high_bands_deleted_Stg H)
    (h : Fin H) (n : ℕ) : claim_high_bands_deleted_Stg H where
  S := st.S + n * 2 ^ st.S
  band i := if hi : (i : ℕ) < st.S then st.band ⟨i, hi⟩ else h
  word i := if hi : (i : ℕ) < st.S then st.word ⟨i, hi⟩ else
    ((claim_high_bands_deleted_E n st.S) ⟨i - st.S, by have := i.2; omega⟩).1
  corner i j := if hi : (i : ℕ) < st.S then
      (if hj : (j : ℕ) < st.S then st.corner ⟨i, hi⟩ ⟨j, hj⟩ else false)
    else (if hj : (j : ℕ) < st.S then
      ((claim_high_bands_deleted_E n st.S) ⟨i - st.S, by have := i.2; omega⟩).2 ⟨j, hj⟩ else false)

/-- the schedule after the bands `< h`. -/
noncomputable def claim_high_bands_deleted_stg {H : ℕ} (nW : Fin H → ℕ) :
    ℕ → claim_high_bands_deleted_Stg H
  | 0 => ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | h + 1 => if hh : h < H then claim_high_bands_deleted_ext (claim_high_bands_deleted_stg nW h)
      ⟨h, hh⟩ (nW ⟨h, hh⟩) else claim_high_bands_deleted_stg nW h

def claim_high_bands_deleted_actsS {H : ℕ} (st : claim_high_bands_deleted_Stg H) (i : Fin st.S)
    (ω : Fin st.S → Bool) : Prop :=
  ∀ j : Fin st.S, st.band j < st.band i → st.corner i j = ω j

/-- invariants of the partial schedule after the bands `< h`. -/
def claim_high_bands_deleted_Inv {H : ℕ} (nW : Fin H → ℕ) (h : ℕ)
    (st : claim_high_bands_deleted_Stg H) : Prop :=
  (∀ i, (st.band i : ℕ) < h) ∧ (∀ i j, i ≤ j → st.band i ≤ st.band j) ∧
  (∀ i j, st.corner i j = true → st.band j < st.band i) ∧ (∀ i, st.word i < nW (st.band i)) ∧
  ∀ ω : Fin st.S → Bool, ∀ hb : Fin H, (hb : ℕ) < h → ∀ w < nW hb,
    ∃ i, claim_high_bands_deleted_actsS st i ω ∧ st.band i = hb ∧ st.word i = w

section extlemmas
variable {H : ℕ} (st : claim_high_bands_deleted_Stg H) (h : Fin H) (n : ℕ)

theorem claim_high_bands_deleted_ext_S : (claim_high_bands_deleted_ext st h n).S = st.S + n * 2 ^ st.S :=
  rfl

theorem claim_high_bands_deleted_ext_band_old (i : Fin (claim_high_bands_deleted_ext st h n).S)
    (hi : (i : ℕ) < st.S) : (claim_high_bands_deleted_ext st h n).band i = st.band ⟨i, hi⟩ := by
  simp [claim_high_bands_deleted_ext, hi]

theorem claim_high_bands_deleted_ext_band_new (i : Fin (claim_high_bands_deleted_ext st h n).S)
    (hi : ¬ (i : ℕ) < st.S) : (claim_high_bands_deleted_ext st h n).band i = h := by
  simp [claim_high_bands_deleted_ext, hi]

theorem claim_high_bands_deleted_ext_word_old (i : Fin (claim_high_bands_deleted_ext st h n).S)
    (hi : (i : ℕ) < st.S) : (claim_high_bands_deleted_ext st h n).word i = st.word ⟨i, hi⟩ := by
  simp [claim_high_bands_deleted_ext, hi]

theorem claim_high_bands_deleted_ext_word_new (i : Fin (claim_high_bands_deleted_ext st h n).S)
    (hi : ¬ (i : ℕ) < st.S) : (claim_high_bands_deleted_ext st h n).word i =
      ((claim_high_bands_deleted_E n st.S) ⟨i - st.S,
        by have h2 : (i : ℕ) < st.S + n * 2 ^ st.S := i.2; omega⟩).1 := by
  simp [claim_high_bands_deleted_ext, hi]

theorem claim_high_bands_deleted_ext_corner_oo (i j : Fin (claim_high_bands_deleted_ext st h n).S)
    (hi : (i : ℕ) < st.S) (hj : (j : ℕ) < st.S) :
    (claim_high_bands_deleted_ext st h n).corner i j = st.corner ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [claim_high_bands_deleted_ext, hi, hj]

theorem claim_high_bands_deleted_ext_corner_xn (i j : Fin (claim_high_bands_deleted_ext st h n).S)
    (hj : ¬ (j : ℕ) < st.S) : (claim_high_bands_deleted_ext st h n).corner i j = false := by
  by_cases hi : (i : ℕ) < st.S <;> simp [claim_high_bands_deleted_ext, hi, hj]

theorem claim_high_bands_deleted_ext_corner_no (i j : Fin (claim_high_bands_deleted_ext st h n).S)
    (hi : ¬ (i : ℕ) < st.S) (hj : (j : ℕ) < st.S) :
    (claim_high_bands_deleted_ext st h n).corner i j =
      ((claim_high_bands_deleted_E n st.S) ⟨i - st.S,
        by have h2 : (i : ℕ) < st.S + n * 2 ^ st.S := i.2; omega⟩).2 ⟨j, hj⟩ := by
  simp [claim_high_bands_deleted_ext, hi, hj]

end extlemmas

theorem claim_high_bands_deleted_Inv_ext {H : ℕ} (nW : Fin H → ℕ) (h : Fin H)
    (st : claim_high_bands_deleted_Stg H) (hI : claim_high_bands_deleted_Inv nW h st) :
    claim_high_bands_deleted_Inv nW ((h : ℕ) + 1) (claim_high_bands_deleted_ext st h (nW h)) := by
  obtain ⟨J1, J2, J3, J4, J5⟩ := hI
  have hS' := claim_high_bands_deleted_ext_S st h (nW h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : (i : ℕ) < st.S
    · rw [claim_high_bands_deleted_ext_band_old st h _ i hi]; have := J1 ⟨i, hi⟩; omega
    · rw [claim_high_bands_deleted_ext_band_new st h _ i hi]; omega
  · intro i j hij
    by_cases hi : (i : ℕ) < st.S
    · by_cases hj : (j : ℕ) < st.S
      · rw [claim_high_bands_deleted_ext_band_old st h _ i hi,
          claim_high_bands_deleted_ext_band_old st h _ j hj]
        exact J2 _ _ (Fin.le_def.2 (Fin.le_def.1 hij))
      · rw [claim_high_bands_deleted_ext_band_old st h _ i hi,
          claim_high_bands_deleted_ext_band_new st h _ j hj]
        exact Fin.le_def.2 (J1 _).le
    · have hj : ¬ (j : ℕ) < st.S := by have := Fin.le_def.1 hij; omega
      rw [claim_high_bands_deleted_ext_band_new st h _ i hi,
        claim_high_bands_deleted_ext_band_new st h _ j hj]
  · intro i j hc
    by_cases hj : (j : ℕ) < st.S
    · by_cases hi : (i : ℕ) < st.S
      · rw [claim_high_bands_deleted_ext_corner_oo st h _ i j hi hj] at hc
        rw [claim_high_bands_deleted_ext_band_old st h _ i hi,
          claim_high_bands_deleted_ext_band_old st h _ j hj]
        exact J3 _ _ hc
      · rw [claim_high_bands_deleted_ext_band_new st h _ i hi,
          claim_high_bands_deleted_ext_band_old st h _ j hj]
        exact Fin.lt_def.2 (J1 _)
    · rw [claim_high_bands_deleted_ext_corner_xn st h _ i j hj] at hc
      exact absurd hc Bool.false_ne_true
  · intro i
    by_cases hi : (i : ℕ) < st.S
    · rw [claim_high_bands_deleted_ext_band_old st h _ i hi,
        claim_high_bands_deleted_ext_word_old st h _ i hi]
      exact J4 _
    · rw [claim_high_bands_deleted_ext_band_new st h _ i hi,
        claim_high_bands_deleted_ext_word_new st h _ i hi]
      exact Fin.isLt _
  · intro ω hb hhb w hw
    set ω0 : Fin st.S → Bool := fun j => ω ⟨j, by rw [hS']; omega⟩ with hω0
    by_cases hlt : (hb : ℕ) < h
    · obtain ⟨i, hact, hbi, hwi⟩ := J5 ω0 hb hlt w hw
      set i' : Fin (claim_high_bands_deleted_ext st h (nW h)).S := ⟨i, by rw [hS']; omega⟩ with hi'
      have hi'S : (i' : ℕ) < st.S := i.2
      have hii : (⟨i', hi'S⟩ : Fin st.S) = i := rfl
      refine ⟨i', ?_, ?_, ?_⟩
      · intro j hj
        by_cases hjS : (j : ℕ) < st.S
        · rw [claim_high_bands_deleted_ext_band_old st h _ i' hi'S,
            claim_high_bands_deleted_ext_band_old st h _ j hjS, hii] at hj
          rw [claim_high_bands_deleted_ext_corner_oo st h _ i' j hi'S hjS, hii]
          exact hact ⟨j, hjS⟩ hj
        · exfalso
          rw [claim_high_bands_deleted_ext_band_old st h _ i' hi'S,
            claim_high_bands_deleted_ext_band_new st h _ j hjS, hii] at hj
          have := J1 i
          exact absurd (Fin.lt_def.1 hj) (by omega)
      · rw [claim_high_bands_deleted_ext_band_old st h _ i' hi'S, hii]; exact hbi
      · rw [claim_high_bands_deleted_ext_word_old st h _ i' hi'S, hii]; exact hwi
    · have hbh : hb = h := Fin.ext (by omega)
      subst hbh
      set q := (claim_high_bands_deleted_E (nW hb) st.S).symm (⟨w, hw⟩, ω0) with hq
      have hqlt : (q : ℕ) < nW hb * 2 ^ st.S := q.2
      set i' : Fin (claim_high_bands_deleted_ext st hb (nW hb)).S :=
        ⟨st.S + q, by rw [hS']; omega⟩ with hi'
      have hni : ¬ (i' : ℕ) < st.S := by simp [hi']
      have hqq : (⟨(i' : ℕ) - st.S,
          by have h2 : (i' : ℕ) < st.S + nW hb * 2 ^ st.S := i'.2; omega⟩ :
          Fin (nW hb * 2 ^ st.S)) = q := by ext; simp [hi']
      refine ⟨i', ?_, ?_, ?_⟩
      · intro j hj
        by_cases hjS : (j : ℕ) < st.S
        · rw [claim_high_bands_deleted_ext_corner_no st hb _ i' j hni hjS]
          rw [hqq, hq, Equiv.apply_symm_apply]
        · exfalso
          rw [claim_high_bands_deleted_ext_band_new st hb _ i' hni,
            claim_high_bands_deleted_ext_band_new st hb _ j hjS] at hj
          exact lt_irrefl _ hj
      · exact claim_high_bands_deleted_ext_band_new st hb _ i' hni
      · rw [claim_high_bands_deleted_ext_word_new st hb _ i' hni, hqq, hq, Equiv.apply_symm_apply]

theorem claim_high_bands_deleted_Inv_stg {H : ℕ} (nW : Fin H → ℕ) :
    ∀ h ≤ H, claim_high_bands_deleted_Inv nW h (claim_high_bands_deleted_stg nW h) := by
  intro h
  induction h with
  | zero =>
    intro _
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    intro ω hb hhb; omega
  | succ h ih =>
    intro hh
    have hlt : h < H := by omega
    have e : claim_high_bands_deleted_stg nW (h + 1) =
        claim_high_bands_deleted_ext (claim_high_bands_deleted_stg nW h) ⟨h, hlt⟩ (nW ⟨h, hlt⟩) := by
      show (if hh : h < H then _ else _) = _
      rw [dif_pos hlt]
    rw [e]
    exact claim_high_bands_deleted_Inv_ext nW ⟨h, hlt⟩ _ (ih (by omega))

/-! ### Words of one band -/

def claim_high_bands_deleted_wlo (bot ω0 w : ℕ) : ℕ := bot + w * ω0

def claim_high_bands_deleted_whi (bot top ω0 w : ℕ) : ℕ :=
  if w + 1 = (top - bot) / ω0 then top else bot + (w + 1) * ω0

theorem claim_high_bands_deleted_words (bot top ω0 : ℕ) (h1 : 1 ≤ ω0) (h2 : bot + ω0 ≤ top) :
    1 ≤ (top - bot) / ω0 ∧
    (∀ w < (top - bot) / ω0, bot ≤ claim_high_bands_deleted_wlo bot ω0 w ∧
      claim_high_bands_deleted_wlo bot ω0 w + ω0 ≤ claim_high_bands_deleted_whi bot top ω0 w ∧
      claim_high_bands_deleted_whi bot top ω0 w < claim_high_bands_deleted_wlo bot ω0 w + 2 * ω0 ∧
      claim_high_bands_deleted_whi bot top ω0 w ≤ top) ∧
    (∀ m, bot ≤ m → m < top → ∃! w, w < (top - bot) / ω0 ∧
      claim_high_bands_deleted_wlo bot ω0 w ≤ m ∧ m < claim_high_bands_deleted_whi bot top ω0 w) := by
  set L := top - bot with hL
  set n := L / ω0 with hn
  have hdm := Nat.div_add_mod L ω0
  have hmod := Nat.mod_lt L (by omega : 0 < ω0)
  have hn1 : 1 ≤ n := by
    rw [hn]; exact (Nat.one_le_div_iff (by omega)).2 (by omega)
  -- `n * ω0 ≤ L < (n + 1) * ω0`
  have hnL : n * ω0 ≤ L := by rw [hn]; exact Nat.div_mul_le_self L ω0
  have hLn : L < (n + 1) * ω0 := by
    rw [hn, add_mul, one_mul]
    have := Nat.lt_div_mul_add (a := L) (b := ω0) (by omega)
    linarith
  have hwhi : ∀ w, w + 1 < n → claim_high_bands_deleted_whi bot top ω0 w = bot + (w + 1) * ω0 := by
    intro w hw; unfold claim_high_bands_deleted_whi
    have : ¬ (w + 1 = (top - bot) / ω0) := by rw [← hL, ← hn]; omega
    rw [if_neg this]
  have hwhi' : ∀ w, w + 1 = n → claim_high_bands_deleted_whi bot top ω0 w = top := by
    intro w hw; unfold claim_high_bands_deleted_whi
    have : w + 1 = (top - bot) / ω0 := by rw [← hL, ← hn]; exact hw
    rw [if_pos this]
  refine ⟨hn1, ?_, ?_⟩
  · intro w hw
    unfold claim_high_bands_deleted_wlo
    by_cases hlast : w + 1 = n
    · rw [hwhi' w hlast]
      have e : w * ω0 + ω0 = n * ω0 := by rw [← hlast]; ring
      refine ⟨by omega, by omega, ?_, le_rfl⟩
      have : L < w * ω0 + 2 * ω0 := by
        have : (n + 1) * ω0 = w * ω0 + 2 * ω0 := by rw [← hlast]; ring
        omega
      omega
    · have hw' : w + 1 < n := by omega
      rw [hwhi w hw']
      have : (w + 1) * ω0 ≤ n * ω0 := Nat.mul_le_mul_right _ (by omega : w + 1 ≤ n)
      have e2 : (w + 1) * ω0 = w * ω0 + ω0 := by ring
      refine ⟨by omega, by omega, by omega, by omega⟩
  · intro m hm1 hm2
    set q := (m - bot) / ω0 with hq
    have hqd := Nat.div_add_mod (m - bot) ω0
    have hqm := Nat.mod_lt (m - bot) (by omega : 0 < ω0)
    have hqle : q * ω0 ≤ m - bot := by rw [hq]; exact Nat.div_mul_le_self _ _
    have hqlt : m - bot < (q + 1) * ω0 := by
      rw [hq, add_mul, one_mul]
      have := Nat.lt_div_mul_add (a := m - bot) (b := ω0) (by omega)
      linarith
    have hqn : q ≤ n := by
      rw [hq, hn]; exact Nat.div_le_div_right (by omega)
    set w0 := min q (n - 1) with hw0
    have hcontains : ∀ w, w < n → claim_high_bands_deleted_wlo bot ω0 w ≤ m →
        m < claim_high_bands_deleted_whi bot top ω0 w → w = w0 := by
      intro w hw hlo hhi
      unfold claim_high_bands_deleted_wlo at hlo
      by_cases hlast : w + 1 = n
      · -- then `q ≥ n - 1`
        have : (n - 1) * ω0 ≤ m - bot := by
          have : n - 1 = w := by omega
          rw [this]; omega
        have hq' : n - 1 ≤ q := by
          by_contra hc
          have : q + 1 ≤ n - 1 := by omega
          have := Nat.mul_le_mul_right ω0 this
          omega
        rw [hw0]; omega
      · have hw' : w + 1 < n := by omega
        rw [hwhi w hw'] at hhi
        have hqw : q = w := by
          have h1 : w * ω0 ≤ m - bot := by omega
          have h2 : m - bot < (w + 1) * ω0 := by omega
          have : q ≤ w := by
            by_contra hc
            have : w + 1 ≤ q := by omega
            have := Nat.mul_le_mul_right ω0 this
            omega
          have : w ≤ q := by
            by_contra hc
            have : q + 1 ≤ w := by omega
            have := Nat.mul_le_mul_right ω0 this
            omega
          omega
        rw [hw0]; omega
    refine ⟨w0, ⟨by omega, ?_, ?_⟩, fun w ⟨hw, hlo, hhi⟩ => hcontains w hw hlo hhi⟩
    · unfold claim_high_bands_deleted_wlo
      have : w0 * ω0 ≤ q * ω0 := Nat.mul_le_mul_right _ (min_le_left _ _)
      omega
    · by_cases hlast : w0 + 1 = n
      · rw [hwhi' w0 hlast]; exact hm2
      · have hw' : w0 + 1 < n := by omega
        rw [hwhi w0 hw']
        have hw0q : w0 = q := by
          rw [hw0]; apply min_eq_left; omega
        rw [hw0q]; omega

theorem claim_high_bands_deleted_bands_tile (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands)
    (hB : BandsOK P pr ν bd) : ∀ m, 2 * Aex ν ≤ m → m < P.natDegree * ν + pr.CP →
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


/-- elementary facts at large scale: `Z ≥ 0`, `R_h, G_h, Y ≥ 1`, and `0 ≤ model ≤ 2`
(the latter from `claim_mass`: the `(x, M)`-mass is `1 + O(X^{-c})`). -/
theorem claim_high_bands_deleted_basics (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      0 ≤ (cts ν).Z 1 ∧ (∀ h, 1 ≤ (cts ν).R h) ∧ (∀ h, 1 ≤ (cts ν).G h) ∧ 1 ≤ (cts ν).Y ∧
      (∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, (cts ν).jw x M ≤ 2) ∧
      ∀ (a a' : ℕ) (Rp : ℝ[X]), 0 ≤ (cts ν).model γ Rp a a' ∧ (cts ν).model γ Rp a a' ≤ 2)) := by
  have H := regime_and (claim_eq4 b hb P hd hlead) (claim_mass b hb P hd hlead)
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
  obtain ⟨ν4, h6⟩ := claim_high_bands_deleted_small b hb C c hc
  refine ⟨max ν2 (max ν3 ν4), fun ν hν => ?_⟩
  have hν2 : ν2 ≤ ν := le_trans (le_max_left _ _) hν
  have hν3 : ν3 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν4 : ν4 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, ⟨m, E, a0, k, CP, η1, χ⟩, ν, bands ν⟩ with hct
  have hb1 : 1 ≤ ct.b := by simp only [hct]; omega
  have hη : 0 ≤ ct.pr.η1 := by simp only [hct]; linarith
  have hZ : 0 ≤ ct.Z 1 := by linarith [(h4' ν hν2).2.2]
  have hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M ≤ 2 := by
    have hm := (h5 ν hν3).1
    have hsm := h6 ν hν4
    have := (abs_le.1 hm).2
    simp only [hct] at this ⊢
    linarith
  refine ⟨hZ, claim_high_bands_deleted_R_one_le ct hb1 hη,
    claim_high_bands_deleted_G_one_le' ct hb1 hη, claim_high_bands_deleted_R_one_le ct hb1 hη _,
    hjw, fun a a' Rp => ?_⟩
  have hterm : ∀ x ∈ Finset.range (4 * ct.Xn), ∀ M ∈ ct.Mset,
      0 ≤ ct.jw x M * (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then 1 else 0) *
        ‖((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
          ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, ct.F γ Rp (ct.pos x M u y)‖ ∧
      ct.jw x M * (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then 1 else 0) *
        ‖((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
          ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, ct.F γ Rp (ct.pos x M u y)‖ ≤ ct.jw x M := by
    intro x _ M _
    have hj := claim_high_bands_deleted_jw_nonneg ct hZ x M
    have hn := claim_high_bands_deleted_avg_le_one ct (fun u y => ct.F γ Rp (ct.pos x M u y))
      (fun u y => by unfold Ctx.F; rw [H4.norm_e])
    have hi0 : (0 : ℝ) ≤ (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then 1 else 0) := by split_ifs <;> norm_num
    have hi1 : (if (a : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ x ∧ (x : ℝ) + ct.Xr ^ (0.95 : ℝ) ≤ a'
          then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    refine ⟨by positivity, ?_⟩
    calc _ ≤ ct.jw x M * 1 * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hi1 hj) hn (norm_nonneg _) (by positivity)
      _ = ct.jw x M := by ring
  constructor
  · unfold Ctx.model
    exact Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun M hM => (hterm x hx M hM).1
  · have hle : ct.model γ Rp a a' ≤
        ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M := by
      unfold Ctx.model
      exact Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun M hM => (hterm x hx M hM).2
    exact hle.trans hjw

/-- §6 ¶2 (start): the model average is at most the stage-`0` quantity with every coordinate
inner (for `x` retained inside `I ⊆ [X, 2X)`, the inner means coincide; `u, t` sums normalize). -/
theorem claim_high_bands_deleted_start (ct : Ctx) (hb : 1 ≤ ct.b) (hZ : 0 ≤ ct.Z 1)
    (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (s : Sched ct.H N) (γ : ℝ) (Rp : ℝ[X]) (a a' : ℕ)
    (ha : ct.Xn ≤ a) (ha' : a' ≤ 2 * ct.Xn) :
    ct.model γ Rp a a' ≤ claim_high_bands_deleted_Phi ct s 0 0 0 γ Rp := by
  set I : ℤ → ℕ → ℂ := fun x M => ((∏ h : Fin ct.H, (ct.R h : ℂ)) * ct.Y)⁻¹ *
    ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, ct.F γ Rp (ct.pos x M u y) with hI
  set g : ℤ → ℝ := fun x => ∑ M ∈ ct.Mset, ct.jw x M * ‖I x M‖ with hg
  have hg0 : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun M _ =>
    mul_nonneg (claim_high_bands_deleted_jw_nonneg ct hZ x M) (norm_nonneg _)
  -- the stage-0 quantity
  have hin : ∀ x M u t t', claim_high_bands_deleted_inner ct s 0 0 0 γ Rp x M u t t' = I x M := by
    intro x M u t t'
    have hω : (Finset.univ.filter fun ω : Fin N → Bool => ∀ i : Fin N, 0 ≤ (i : ℕ) → ω i = false)
        = {fun _ => false} := by
      ext ω; simp [funext_iff]
    have hu : ct.ubox.filter (fun u' => ∀ h : Fin ct.H, (h : ℕ) < 0 → u' h = u h) = ct.ubox := by
      apply Finset.filter_true_of_mem; intro u' _ h hh; exact absurd hh (Nat.not_lt_zero _)
    have hdel : ∀ ω, claim_high_bands_deleted_dels ct s 0 ω = ∅ := by
      intro ω; unfold claim_high_bands_deleted_dels; simp
    have hcp : ∀ z : ℂ, cpow (fun _ : Fin N => false) z = z := by
      intro z; unfold cpow; simp
    have hprod : (∏ h : Fin ct.H, (if 0 ≤ (h : ℕ) then (ct.R h : ℂ) else 1))
        = ∏ h : Fin ct.H, (ct.R h : ℂ) :=
      Finset.prod_congr rfl fun h _ => if_pos (Nat.zero_le _)
    have he0 : Spec.e 0 = 1 := by simp [Spec.e]
    unfold claim_high_bands_deleted_inner
    rw [hω, hu, hprod, hI]
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u' _ =>
      Finset.sum_congr rfl fun y _ => ?_)
    rw [Finset.prod_singleton, hcp]
    unfold claim_high_bands_deleted_Fd
    rw [hdel, Finset.sum_empty, mul_zero, neg_zero, he0, mul_one]
    refine congrArg (ct.F γ Rp) ?_
    unfold Ctx.zc Ctx.pos
    simp
  have hlaw : ∀ x M u (t t' : Fin N → ℕ), claim_high_bands_deleted_lawK ct s 0 x M u t t' =
      ct.jw x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * (if t = 0 ∧ t' = 0 then 1 else 0) := by
    intro x M u t t'
    unfold claim_high_bands_deleted_lawK
    simp only [Nat.not_lt_zero, if_false]
    rw [Fintype.prod_boole]
    congr 2
    simp [funext_iff, forall_and]
  have h0t : (0 : Fin N → ℕ) ∈ ct.tbox s := by
    unfold Ctx.tbox; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  have hRne : (∏ h : Fin ct.H, (ct.R h : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun h _ => by have := hR h; positivity
  have hPhi : claim_high_bands_deleted_Phi ct s 0 0 0 γ Rp
      = ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), g x := by
    unfold claim_high_bands_deleted_Phi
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
        ct.jw x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) *
          ‖I x M‖ = ct.jw x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ‖I x M‖ := by
      intro u
      have := hts (ct.jw x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * ‖I x M‖)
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
  set S := (Finset.range (4 * ct.Xn)).filter (fun x : ℕ => ct.Xn ≤ x ∧ x < 2 * ct.Xn) with hS
  have h1 : ct.model γ Rp a a' ≤ ∑ x ∈ S, g x := by
    unfold Ctx.model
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

/-- coordinates agreeing with `u` below `hc`. -/
def claim_high_bands_deleted_T (ct : Ctx) (hc : ℕ) (u : Fin ct.H → ℕ) : Finset (Fin ct.H → ℕ) :=
  ct.ubox.filter (fun u' => ∀ h : Fin ct.H, (h : ℕ) < hc → u' h = u h)

/-- the copy sum at a full coordinate vector. -/
def claim_high_bands_deleted_S (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (k kd : ℕ) (γ : ℝ)
    (Rp : ℝ[X]) (x : ℤ) (M : ℕ) (t t' : Fin N → ℕ) (u' : Fin ct.H → ℕ) : ℂ :=
  ∑ y ∈ Finset.range ct.Y,
    ∏ ω ∈ Finset.univ.filter (fun ω : Fin N → Bool => ∀ i : Fin N, k ≤ (i : ℕ) → ω i = false),
      cpow ω (claim_high_bands_deleted_Fd ct s kd ω γ Rp (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y))

/-- the normalizing product `∏_{h ≥ hc} R_h`. -/
def claim_high_bands_deleted_Pc (ct : Ctx) (hc : ℕ) : ℝ :=
  ∏ h : Fin ct.H, (if hc ≤ (h : ℕ) then (ct.R h : ℝ) else 1)

theorem claim_high_bands_deleted_inner_eq (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (k kd hc : ℕ) (γ : ℝ) (Rp : ℝ[X]) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    claim_high_bands_deleted_inner ct s k kd hc γ Rp x M u t t' =
      (((claim_high_bands_deleted_Pc ct hc * ct.Y : ℝ) : ℂ))⁻¹ *
        ∑ u' ∈ claim_high_bands_deleted_T ct hc u, claim_high_bands_deleted_S ct s k kd γ Rp x M t t' u' := by
  unfold claim_high_bands_deleted_inner claim_high_bands_deleted_Pc claim_high_bands_deleted_T
    claim_high_bands_deleted_S
  congr 2
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun h _ => ?_
  split_ifs <;> simp

theorem claim_high_bands_deleted_Pc_pos (ct : Ctx) (hR : ∀ h, 1 ≤ ct.R h) (hc : ℕ) :
    0 < claim_high_bands_deleted_Pc ct hc := by
  unfold claim_high_bands_deleted_Pc
  refine Finset.prod_pos fun h _ => ?_
  split_ifs
  · have := hR h; positivity
  · exact one_pos

theorem claim_high_bands_deleted_T_eq (ct : Ctx) (hc : ℕ) (u : Fin ct.H → ℕ) (hu : u ∈ ct.ubox) :
    claim_high_bands_deleted_T ct hc u =
      Fintype.piFinset (fun h : Fin ct.H => if (h : ℕ) < hc then {u h} else Finset.range (ct.R h)) := by
  unfold claim_high_bands_deleted_T
  ext u'
  simp only [Finset.mem_filter, Ctx.ubox, Fintype.mem_piFinset] at hu ⊢
  constructor
  · rintro ⟨h1, h2⟩ h
    split_ifs with hh
    · simp [h2 h hh]
    · exact h1 h
  · intro h1
    refine ⟨fun h => ?_, fun h hh => ?_⟩
    · have := h1 h
      split_ifs at this with hh
      · rw [Finset.mem_singleton] at this; rw [this]; exact hu h
      · exact this
    · have := h1 h
      rw [if_pos hh, Finset.mem_singleton] at this
      exact this

theorem claim_high_bands_deleted_T_card (ct : Ctx) (hc : ℕ) (u : Fin ct.H → ℕ) (hu : u ∈ ct.ubox) :
    ((claim_high_bands_deleted_T ct hc u).card : ℝ) = claim_high_bands_deleted_Pc ct hc := by
  rw [claim_high_bands_deleted_T_eq ct hc u hu, Fintype.card_piFinset, Nat.cast_prod]
  unfold claim_high_bands_deleted_Pc
  refine Finset.prod_congr rfl fun h _ => ?_
  by_cases hh : (h : ℕ) < hc
  · rw [if_pos hh, if_neg (by omega)]; simp
  · rw [if_neg hh, if_pos (by omega)]; simp

theorem claim_high_bands_deleted_T_mem (ct : Ctx) (hc : ℕ) (u v : Fin ct.H → ℕ) :
    v ∈ claim_high_bands_deleted_T ct hc u ↔
      v ∈ ct.ubox ∧ ∀ h : Fin ct.H, (h : ℕ) < hc → v h = u h := by
  unfold claim_high_bands_deleted_T; rw [Finset.mem_filter]

/-- the inner mean at `hc` is the average over `T_hc(u)` of the inner means at `hc' ≥ hc`. -/
theorem claim_high_bands_deleted_inner_avg (ct : Ctx) (hR : ∀ h, 1 ≤ ct.R h) (hY : 1 ≤ ct.Y)
    {N : ℕ} (s : Sched ct.H N) (k kd hc hc' : ℕ) (γ : ℝ) (Rp : ℝ[X]) (hle : hc ≤ hc')
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (hu : u ∈ ct.ubox) (t t' : Fin N → ℕ) :
    claim_high_bands_deleted_inner ct s k kd hc γ Rp x M u t t' =
      ((claim_high_bands_deleted_Pc ct hc : ℝ) : ℂ)⁻¹ *
        ∑ v ∈ claim_high_bands_deleted_T ct hc u,
          claim_high_bands_deleted_inner ct s k kd hc' γ Rp x M v t t' := by
  set Sf := claim_high_bands_deleted_S ct s k kd γ Rp x M t t' with hSf
  simp only [claim_high_bands_deleted_inner_eq]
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
theorem claim_high_bands_deleted_lawK_agree (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (k hc : ℕ)
    (hband : ∀ i : Fin N, (i : ℕ) < k → (s.band i : ℕ) ≤ hc) (x : ℤ) (M : ℕ)
    (u v : Fin ct.H → ℕ) (huv : ∀ h : Fin ct.H, (h : ℕ) < hc → v h = u h) (t t' : Fin N → ℕ) :
    claim_high_bands_deleted_lawK ct s k x M v t t' = claim_high_bands_deleted_lawK ct s k x M u t t' := by
  unfold claim_high_bands_deleted_lawK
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
theorem claim_high_bands_deleted_mono (ct : Ctx) (hZ : 0 ≤ ct.Z 1) (hR : ∀ h, 1 ≤ ct.R h)
    (hY : 1 ≤ ct.Y) {N : ℕ} (s : Sched ct.H N) (k kd hc hc' : ℕ) (γ : ℝ) (Rp : ℝ[X])
    (hle : hc ≤ hc') (hband : ∀ i : Fin N, (i : ℕ) < k → (s.band i : ℕ) ≤ hc) :
    claim_high_bands_deleted_Phi ct s k kd hc γ Rp ≤ claim_high_bands_deleted_Phi ct s k kd hc' γ Rp := by
  unfold claim_high_bands_deleted_Phi
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := ct.ubox)]
  conv_rhs => rw [Finset.sum_comm, Finset.sum_comm (s := ct.ubox)]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t' _ => ?_
  set L := fun u => claim_high_bands_deleted_lawK ct s k x M u t t' with hL
  set I' := fun v => ‖claim_high_bands_deleted_inner ct s k kd hc' γ Rp x M v t t'‖ with hI'
  have hP := claim_high_bands_deleted_Pc_pos ct hR hc
  have hstep : ∀ u ∈ ct.ubox, L u * ‖claim_high_bands_deleted_inner ct s k kd hc γ Rp x M u t t'‖
      ≤ ∑ v ∈ claim_high_bands_deleted_T ct hc u, (claim_high_bands_deleted_Pc ct hc)⁻¹ * (L v * I' v) := by
    intro u hu
    rw [claim_high_bands_deleted_inner_avg ct hR hY s k kd hc hc' γ Rp hle x M u hu t t',
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hP.le]
    have hL0 : 0 ≤ L u := claim_high_bands_deleted_lawK_nonneg ct hZ s k x M u t t'
    calc L u * ((claim_high_bands_deleted_Pc ct hc)⁻¹ *
          ‖∑ v ∈ claim_high_bands_deleted_T ct hc u,
            claim_high_bands_deleted_inner ct s k kd hc' γ Rp x M v t t'‖)
        ≤ L u * ((claim_high_bands_deleted_Pc ct hc)⁻¹ * ∑ v ∈ claim_high_bands_deleted_T ct hc u, I' v) := by
          apply mul_le_mul_of_nonneg_left _ hL0
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hP.le)
      _ = ∑ v ∈ claim_high_bands_deleted_T ct hc u, (claim_high_bands_deleted_Pc ct hc)⁻¹ * (L v * I' v) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hv' := ((claim_high_bands_deleted_T_mem ct hc u v).1 hv).2
          rw [hL]; simp only
          rw [claim_high_bands_deleted_lawK_agree ct s k hc hband x M u v hv' t t']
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

/-! ### Draw reindexing: the stage law `k + 1` from the stage law `k` -/

theorem claim_high_bands_deleted_decomp {N : ℕ} {Mo : Type*} [AddCommMonoid Mo]
    (S : Fin N → Finset ℕ) (i : Fin N) (g : (Fin N → ℕ) → Mo) :
    ∑ t ∈ Fintype.piFinset S, g t =
      ∑ t ∈ Fintype.piFinset (Function.update S i {0}), ∑ a ∈ S i, g (Function.update t i a) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun x _ => Function.update x.1 i x.2)
    (fun t _ => ⟨Function.update t i 0, t i⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t, a⟩ h
    simp only [Finset.mem_sigma, Fintype.mem_piFinset] at h ⊢
    intro k
    by_cases hk : k = i
    · subst hk; simpa using h.2
    · have := h.1 k
      simpa [Function.update_of_ne hk, hk] using this
  · intro t h
    simp only [Finset.mem_sigma, Fintype.mem_piFinset] at h ⊢
    refine ⟨fun k => ?_, by simpa using h i⟩
    by_cases hk : k = i
    · subst hk; simp
    · simpa [Function.update_of_ne hk, hk] using h k
  · rintro ⟨t, a⟩ h
    simp only [Finset.mem_sigma, Fintype.mem_piFinset] at h
    have ht := h.1 i
    simp only [Function.update_self, Finset.mem_singleton] at ht
    simp [ht]
  · intro t h
    simp
  · intro x h
    rfl

/-- the draw law of step `k` at the outer point. -/
def claim_high_bands_deleted_D (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (k : Fin N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (a : ℕ) : ℝ :=
  ct.dlaw (s.band k) M (s.hi k) (ct.cornerPos s x M u t t' k) a

/-- steps up to `k` in a sorted valid schedule never use step `k` in their corner. -/
theorem claim_high_bands_deleted_corner_ne (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (hOK : ct.SchedOK s) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (i k : Fin N)
    (hik : i ≤ k) (j : Fin N) (hj : s.corner i j = true) : j ≠ k := by
  rintro rfl
  have h1 := (hOK i).2.2.2.2 j hj
  have h2 := hsort i j hik
  exact absurd h1 (not_lt.2 h2)

theorem claim_high_bands_deleted_cornerPos_update (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (i k : Fin N) (hik : ∀ j, s.corner i j = true → j ≠ k) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ)
    (t t' : Fin N → ℕ) (a b : ℕ) :
    ct.cornerPos s x M u (Function.update t k a) (Function.update t' k b) i =
      ct.cornerPos s x M u t t' i := by
  have hB : (∑ j : Fin N, if s.corner i j then ct.q (s.band j) M *
        (((Function.update t k a j : ℕ) : ℤ) - ((Function.update t' k b j : ℕ) : ℤ)) else 0)
      = ∑ j : Fin N, if s.corner i j then ct.q (s.band j) M * ((t j : ℤ) - t' j) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [Function.update_of_ne (hik j hj), Function.update_of_ne (hik j hj)]
    · rfl
  unfold Ctx.cornerPos
  rw [hB]

theorem claim_high_bands_deleted_lawK_zero (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (k : Fin N)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (h : ¬(t k = 0 ∧ t' k = 0)) :
    claim_high_bands_deleted_lawK ct s k x M u t t' = 0 := by
  unfold claim_high_bands_deleted_lawK
  rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [if_neg (lt_irrefl _), if_neg h]), mul_zero]

theorem claim_high_bands_deleted_lawK_succ (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (hOK : ct.SchedOK s) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ht : t k = 0) (ht' : t' k = 0)
    (a b : ℕ) :
    claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u (Function.update t k a)
        (Function.update t' k b) =
      claim_high_bands_deleted_lawK ct s k x M u t t' *
        claim_high_bands_deleted_D ct s k x M u t t' a * claim_high_bands_deleted_D ct s k x M u t t' b := by
  unfold claim_high_bands_deleted_lawK claim_high_bands_deleted_D
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  rw [if_pos (Nat.lt_succ_self _), if_neg (lt_irrefl _), if_pos ⟨ht, ht'⟩,
    Function.update_self, Function.update_self,
    claim_high_bands_deleted_cornerPos_update ct s k k
      (claim_high_bands_deleted_corner_ne ct s hOK hsort k k le_rfl) x M u t t' a b]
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
        claim_high_bands_deleted_cornerPos_update ct s i k
          (claim_high_bands_deleted_corner_ne ct s hOK hsort i k (Fin.le_def.2 hlt.le)) x M u t t' a b]
    · have : ¬ ((i : ℕ) < (k : ℕ) + 1) := by
        have : (i : ℕ) ≠ k := fun h => hne (Fin.ext h)
        omega
      rw [if_neg this, if_neg hlt]
  rw [hrest]
  ring

theorem claim_high_bands_deleted_reindex (ct : Ctx) (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ}
    (s : Sched ct.H N)
    (hOK : ct.SchedOK s) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (F : (Fin N → ℕ) → (Fin N → ℕ) → ℝ) :
    ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
        claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' * F t t' =
      ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claim_high_bands_deleted_lawK ct s k x M u t t' *
        ∑ a ∈ Finset.range (ct.G (s.band k)), ∑ b ∈ Finset.range (ct.G (s.band k)),
          claim_high_bands_deleted_D ct s k x M u t t' a * claim_high_bands_deleted_D ct s k x M u t t' b *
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
        claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' * F t t'
      = ∑ t0 ∈ Fintype.piFinset S0, ∑ a ∈ S k, ∑ t0' ∈ Fintype.piFinset S0, ∑ b ∈ S k,
            claim_high_bands_deleted_lawK ct s k x M u t0 t0' *
              claim_high_bands_deleted_D ct s k x M u t0 t0' a *
                claim_high_bands_deleted_D ct s k x M u t0 t0' b *
                  F (Function.update t0 k a) (Function.update t0' k b) := by
    rw [claim_high_bands_deleted_decomp S k]
    refine Finset.sum_congr rfl fun t0 ht0 => Finset.sum_congr rfl fun a _ => ?_
    rw [claim_high_bands_deleted_decomp S k]
    refine Finset.sum_congr rfl fun t0' ht0' => Finset.sum_congr rfl fun b _ => ?_
    rw [claim_high_bands_deleted_lawK_succ ct s hOK hsort k x M u t0 t0' (hmem0 t0 ht0)
      (hmem0 t0' ht0') a b]
  have hRHS : ∑ t ∈ Fintype.piFinset S, ∑ t' ∈ Fintype.piFinset S,
        claim_high_bands_deleted_lawK ct s k x M u t t' * ∑ a ∈ S k, ∑ b ∈ S k,
          claim_high_bands_deleted_D ct s k x M u t t' a * claim_high_bands_deleted_D ct s k x M u t t' b *
            F (Function.update t k a) (Function.update t' k b)
      = ∑ t0 ∈ Fintype.piFinset S0, ∑ t0' ∈ Fintype.piFinset S0,
          claim_high_bands_deleted_lawK ct s k x M u t0 t0' * ∑ a ∈ S k, ∑ b ∈ S k,
            claim_high_bands_deleted_D ct s k x M u t0 t0' a *
              claim_high_bands_deleted_D ct s k x M u t0 t0' b *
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
        rw [claim_high_bands_deleted_lawK_zero ct s k x M u _ _ (by simp [Function.update_self, hb']),
          zero_mul]
      · intro h; exact absurd h0S h
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun t' _ => ?_
      rw [claim_high_bands_deleted_lawK_zero ct s k x M u _ _ (by simp [Function.update_self, ha']),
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

theorem claim_high_bands_deleted_Ico_cast (a c : ℕ) (f : ℤ → ℝ) :
    ∑ x ∈ Finset.Ico (a : ℤ) (c : ℤ), f x = ∑ x ∈ Finset.Ico a c, f (x : ℤ) := by
  have hI : Finset.Ico (a : ℤ) (c : ℤ) = (Finset.Ico a c).image (fun x : ℕ => (x : ℤ)) := by
    ext z
    simp only [Finset.mem_Ico, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; constructor <;> omega
  rw [hI, Finset.sum_image fun x _ y _ h => by exact_mod_cast h]



theorem claim_high_bands_deleted_dwt_zero (ct : Ctx) (hb : Fin ct.H) (M p : ℕ) (c : ℤ) :
    ct.dwt hb M p c 0 = 1 := by
  unfold Ctx.dwt
  refine Finset.prod_eq_one fun α _ => ?_
  simp [H4.dist1]

theorem claim_high_bands_deleted_dlaw_sum (ct : Ctx) (hG : ∀ h, 1 ≤ ct.G h) (hb : Fin ct.H)
    (M p : ℕ) (c : ℤ) : ∑ a ∈ Finset.range (ct.G hb), ct.dlaw hb M p c a = 1 := by
  unfold Ctx.dlaw
  rw [← Finset.sum_div]
  have h0 : (0 : ℕ) ∈ Finset.range (ct.G hb) := by
    rw [Finset.mem_range]; exact hG _
  have hpos : 0 < ∑ t'' ∈ Finset.range (ct.G hb), ct.dwt hb M p c t'' := by
    calc (0 : ℝ) < 1 := one_pos
      _ = ct.dwt hb M p c 0 := (claim_high_bands_deleted_dwt_zero ct hb M p c).symm
      _ ≤ _ := Finset.single_le_sum (f := fun t => ct.dwt hb M p c t)
          (fun t _ => Finset.prod_nonneg fun α _ => le_max_left _ _) h0
  exact div_self hpos.ne'

theorem claim_high_bands_deleted_lawK0 (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) :
    claim_high_bands_deleted_lawK ct s 0 x M u t t' =
      ct.jw x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * (if t = 0 ∧ t' = 0 then 1 else 0) := by
  unfold claim_high_bands_deleted_lawK
  simp only [Nat.not_lt_zero, if_false]
  rw [Fintype.prod_boole]
  congr 2
  simp [funext_iff, forall_and]

theorem claim_high_bands_deleted_mass0 (ct : Ctx) (hR : ∀ h, 1 ≤ ct.R h) (hG : ∀ h, 1 ≤ ct.G h)
    {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ) :
    ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      claim_high_bands_deleted_lawK ct s 0 x M u t t' = ct.jw x M := by
  have h0t : (0 : Fin N → ℕ) ∈ ct.tbox s := by
    unfold Ctx.tbox; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  have hRne : (∏ h : Fin ct.H, (ct.R h : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun h _ => by have := hR h; positivity
  simp only [claim_high_bands_deleted_lawK0]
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

theorem claim_high_bands_deleted_mass_stage (ct : Ctx) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (s : Sched ct.H N) (hOK : ct.SchedOK s)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (x : ℤ) (M : ℕ) :
    ∀ k ≤ N, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      claim_high_bands_deleted_lawK ct s k x M u t t' = ct.jw x M := by
  intro k
  induction k with
  | zero => intro _; exact claim_high_bands_deleted_mass0 ct hR hG s x M
  | succ k ih =>
    intro hk
    rw [← ih (by omega)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          claim_high_bands_deleted_lawK ct s (k + 1) x M u t t' * 1 =
        ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claim_high_bands_deleted_lawK ct s k x M u t t' *
          ∑ a ∈ Finset.range (ct.G (s.band ⟨k, by omega⟩)),
            ∑ b ∈ Finset.range (ct.G (s.band ⟨k, by omega⟩)),
              claim_high_bands_deleted_D ct s ⟨k, by omega⟩ x M u t t' a *
                claim_high_bands_deleted_D ct s ⟨k, by omega⟩ x M u t t' b * 1 :=
      claim_high_bands_deleted_reindex ct hG s hOK hsort ⟨k, by omega⟩ x M u (fun _ _ => 1)
    simp only [mul_one] at e
    rw [e]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    rw [← Finset.sum_mul_sum]
    unfold claim_high_bands_deleted_D
    rw [claim_high_bands_deleted_dlaw_sum ct hG, mul_one, mul_one]

/-! ### The Cauchy step -/

theorem claim_high_bands_deleted_wcs {ι : Type*} (S : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i * a i) ^ 2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, w i * a i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * a i)
  have e1 : ∀ i ∈ S, Real.sqrt (w i) * (Real.sqrt (w i) * a i) = w i * a i := by
    intro i hi; rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have e2 : ∀ i ∈ S, Real.sqrt (w i) ^ 2 = w i := fun i hi => Real.sq_sqrt (hw i hi)
  have e3 : ∀ i ∈ S, (Real.sqrt (w i) * a i) ^ 2 = w i * a i ^ 2 := by
    intro i hi; rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
  exact h

theorem claim_high_bands_deleted_flat {α β γ' δ : Type*} (A : Finset α) (B : Finset β)
    (C : Finset γ') (D : Finset δ) (f : α → β → γ' → δ → δ → ℝ) :
    ∑ x ∈ A, ∑ M ∈ B, ∑ u ∈ C, ∑ t ∈ D, ∑ t' ∈ D, f x M u t t' =
      ∑ p ∈ A ×ˢ (B ×ˢ (C ×ˢ (D ×ˢ D))), f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  simp only [Finset.sum_product]

theorem claim_high_bands_deleted_sum4 {α β γ' δ M : Type*} [AddCommMonoid M] (A : Finset α)
    (B : Finset β) (C : Finset γ') (D : Finset δ) (X : α → β → γ' → δ → M) :
    ∑ w ∈ A, ∑ v ∈ B, ∑ a ∈ C, ∑ b ∈ D, X w v a b = ∑ a ∈ C, ∑ b ∈ D, ∑ w ∈ A, ∑ v ∈ B, X w v a b := by
  calc _ = ∑ w ∈ A, ∑ a ∈ C, ∑ v ∈ B, ∑ b ∈ D, X w v a b :=
        Finset.sum_congr rfl fun w _ => Finset.sum_comm
    _ = ∑ w ∈ A, ∑ a ∈ C, ∑ b ∈ D, ∑ v ∈ B, X w v a b :=
        Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a ∈ C, ∑ w ∈ A, ∑ b ∈ D, ∑ v ∈ B, X w v a b := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- translating a unit-bounded sequence by `n` changes its sum over `[0, R)` by at most `2n`. -/
theorem claim_high_bands_deleted_shiftR (R : ℕ) (g : ℤ → ℂ) (hg : ∀ u, ‖g u‖ ≤ 1) (n : ℕ) :
    ‖∑ v ∈ Finset.range R, g ((v : ℤ) + n) - ∑ v ∈ Finset.range R, g (v : ℤ)‖ ≤ 2 * n := by
  have h := H4.shift_chain R g 1 hg 0 n
  rw [H4.Ico_sum_eq_range R (fun u => g (u + (0 + (n : ℤ)))),
    H4.Ico_sum_eq_range R (fun u => g (u + 0))] at h
  simpa using h

/-- the abstract Cauchy step: translations of one coordinate `v ∈ [0, R)` by draws of a law `π` on
`[0, G)`, a passive finite index set `W` (later coordinates and `y`), Cauchy over `W × [0, R)`,
and translation back. -/
theorem claim_high_bands_deleted_AB {ι : Type*} (W : Finset ι) (R G : ℕ) (hR : 1 ≤ R)
    (π : ℕ → ℝ) (hπ0 : ∀ a, 0 ≤ π a) (hπ1 : ∑ a ∈ Finset.range G, π a = 1)
    (f : ι → ℤ → ℂ) (hf : ∀ w v, ‖f w v‖ ≤ 1) :
    ‖(((W.card * R : ℕ) : ℂ))⁻¹ * ∑ w ∈ W, ∑ v ∈ Finset.range R, f w v‖ ^ 2 ≤
      ∑ a ∈ Finset.range G, ∑ b ∈ Finset.range G, π a * π b *
        ‖(((W.card * R : ℕ) : ℂ))⁻¹ * ∑ w ∈ W, ∑ v ∈ Finset.range R,
          f w v * (starRingEnd ℂ) (f w ((v : ℤ) + a - b))‖ + 16 * (G : ℝ) / R := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hGR : (0 : ℝ) ≤ 16 * (G : ℝ) / R := by positivity
  have hJ0 : 0 ≤ ∑ a ∈ Finset.range G, ∑ b ∈ Finset.range G, π a * π b *
        ‖(((W.card * R : ℕ) : ℂ))⁻¹ * ∑ w ∈ W, ∑ v ∈ Finset.range R,
          f w v * (starRingEnd ℂ) (f w ((v : ℤ) + a - b))‖ :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (hπ0 a) (hπ0 b)) (norm_nonneg _)
  rcases Nat.eq_zero_or_pos W.card with hW | hW
  · have hWe : W = ∅ := Finset.card_eq_zero.1 hW
    have hL : (∑ w ∈ W, ∑ v ∈ Finset.range R, f w v) = 0 := by rw [hWe]; simp
    rw [hL, mul_zero, norm_zero]; nlinarith
  set n : ℕ := W.card * R with hn
  have hn0 : (0 : ℝ) < n := by rw [hn]; push_cast; positivity
  have hnR : (n : ℝ) = W.card * R := by rw [hn]; push_cast; ring
  set ninv : ℂ := ((n : ℂ))⁻¹ with hninvdef
  have hninv : ‖ninv‖ = (n : ℝ)⁻¹ := by simp [ninv]
  -- uniform bound for normalized double sums
  have hbound : ∀ g : ι → ℕ → ℂ, (∀ w v, ‖g w v‖ ≤ 1) →
      ‖ninv * ∑ w ∈ W, ∑ v ∈ Finset.range R, g w v‖ ≤ 1 := by
    intro g hg
    rw [norm_mul, hninv]
    have : ‖∑ w ∈ W, ∑ v ∈ Finset.range R, g w v‖ ≤ n := by
      calc _ ≤ ∑ w ∈ W, ∑ v ∈ Finset.range R, (1 : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => hg w v))
        _ = n := by simp [hnR]
    calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := inv_mul_cancel₀ hn0.ne'
  set I : ℂ := ninv * ∑ w ∈ W, ∑ v ∈ Finset.range R, f w v with hI
  set Ia : ℕ → ℂ := fun a => ninv * ∑ w ∈ W, ∑ v ∈ Finset.range R, f w ((v : ℤ) + a) with hIa
  have hI1 : ‖I‖ ≤ 1 := hbound (fun w v => f w v) fun w v => hf w v
  -- step 1: averaging translates
  have hIa_close : ∀ a ∈ Finset.range G, ‖Ia a - I‖ ≤ 2 * G / R := by
    intro a ha
    have haG : (a : ℝ) ≤ G := by exact_mod_cast (Finset.mem_range.1 ha).le
    have h1 : ‖∑ w ∈ W, (∑ v ∈ Finset.range R, f w ((v : ℤ) + a) - ∑ v ∈ Finset.range R, f w v)‖
        ≤ W.card * (2 * a) := by
      calc _ ≤ ∑ w ∈ W, (2 * a : ℝ) := (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun w _ => claim_high_bands_deleted_shiftR R (f w) (hf w) a)
        _ = W.card * (2 * a) := by simp
    have h2 : Ia a - I = ninv * ∑ w ∈ W,
        (∑ v ∈ Finset.range R, f w ((v : ℤ) + a) - ∑ v ∈ Finset.range R, f w v) := by
      simp only [hIa, hI, Finset.sum_sub_distrib, mul_sub]
    rw [h2, norm_mul, hninv]
    calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * (W.card * (2 * a)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * a / R := by rw [hnR]; field_simp
      _ ≤ 2 * G / R := by gcongr
  have hπC : ∑ a ∈ Finset.range G, ((π a : ℝ) : ℂ) = 1 := by exact_mod_cast hπ1
  set J0 : ℂ := ∑ a ∈ Finset.range G, ((π a : ℝ) : ℂ) * Ia a with hJ0def
  have hJ0I : ‖I - J0‖ ≤ 2 * G / R := by
    have : I - J0 = ∑ a ∈ Finset.range G, ((π a : ℝ) : ℂ) * (I - Ia a) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπC, one_mul, hJ0def]
    rw [this]
    calc _ ≤ ∑ a ∈ Finset.range G, ‖((π a : ℝ) : ℂ) * (I - Ia a)‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ Finset.range G, π a * (2 * G / R) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hπ0 a), norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (hIa_close a ha) (hπ0 a)
      _ = 2 * G / R := by rw [← Finset.sum_mul, hπ1, one_mul]
  -- step 2: Cauchy over `W × [0, R)`
  set z : ι → ℕ → ℂ := fun w v => ∑ a ∈ Finset.range G, ((π a : ℝ) : ℂ) * f w ((v : ℤ) + a) with hz
  have hJ0z : J0 = ninv * ∑ w ∈ W, ∑ v ∈ Finset.range R, z w v := by
    simp only [hJ0def, hIa, hz, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have hz1 : ∀ w v, ‖z w v‖ ≤ 1 := by
    intro w v
    calc ‖z w v‖ ≤ ∑ a ∈ Finset.range G, ‖((π a : ℝ) : ℂ) * f w ((v : ℤ) + a)‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ Finset.range G, π a := Finset.sum_le_sum fun a _ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hπ0 a)]
          exact mul_le_of_le_one_right (hπ0 a) (hf _ _)
      _ = 1 := hπ1
  have hJ01 : ‖J0‖ ≤ 1 := by rw [hJ0z]; exact hbound z hz1
  have hCS : ‖J0‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ w ∈ W, ∑ v ∈ Finset.range R, ‖z w v‖ ^ 2 := by
    rw [hJ0z, norm_mul, hninv, mul_pow]
    have h1 : ‖∑ w ∈ W, ∑ v ∈ Finset.range R, z w v‖ ≤
        ∑ w ∈ W, ∑ v ∈ Finset.range R, ‖z w v‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => norm_sum_le _ _)
    have h2 := sq_sum_le_card_mul_sum_sq (s := W ×ˢ Finset.range R) (f := fun p => ‖z p.1 p.2‖)
    simp only [Finset.card_product, Finset.card_range, Finset.sum_product] at h2
    have h3 : ‖∑ w ∈ W, ∑ v ∈ Finset.range R, z w v‖ ^ 2 ≤
        n * ∑ w ∈ W, ∑ v ∈ Finset.range R, ‖z w v‖ ^ 2 := by
      calc _ ≤ (∑ w ∈ W, ∑ v ∈ Finset.range R, ‖z w v‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ _ := by rw [hn]; exact_mod_cast h2
    have h4 : 0 ≤ ∑ w ∈ W, ∑ v ∈ Finset.range R, ‖z w v‖ ^ 2 :=
      Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun v _ => sq_nonneg _
    calc (n : ℝ)⁻¹ ^ 2 * ‖∑ w ∈ W, ∑ v ∈ Finset.range R, z w v‖ ^ 2
        ≤ (n : ℝ)⁻¹ ^ 2 * (n * ∑ w ∈ W, ∑ v ∈ Finset.range R, ‖z w v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (n : ℝ)⁻¹ * ∑ w ∈ W, ∑ v ∈ Finset.range R, ‖z w v‖ ^ 2 := by
          field_simp
  -- step 3: expand the square and translate back
  have hsq : ∀ w v, ((‖z w v‖ ^ 2 : ℝ) : ℂ) = ∑ a ∈ Finset.range G, ∑ b ∈ Finset.range G,
      ((π a * π b : ℝ) : ℂ) * (f w ((v : ℤ) + a) * (starRingEnd ℂ) (f w ((v : ℤ) + b))) := by
    intro w v
    rw [Complex.ofReal_pow, ← Complex.mul_conj', hz]
    simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    push_cast; ring
  have hexp : (n : ℝ)⁻¹ * ∑ w ∈ W, ∑ v ∈ Finset.range R, ‖z w v‖ ^ 2 ≤
      ∑ a ∈ Finset.range G, ∑ b ∈ Finset.range G, π a * π b *
        ‖ninv * ∑ w ∈ W, ∑ v ∈ Finset.range R,
          f w ((v : ℤ) + a) * (starRingEnd ℂ) (f w ((v : ℤ) + b))‖ := by
    have e : (((n : ℝ)⁻¹ * ∑ w ∈ W, ∑ v ∈ Finset.range R, ‖z w v‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ Finset.range G, ∑ b ∈ Finset.range G, ((π a * π b : ℝ) : ℂ) *
          (ninv * ∑ w ∈ W, ∑ v ∈ Finset.range R,
            f w ((v : ℤ) + a) * (starRingEnd ℂ) (f w ((v : ℤ) + b))) := by
      push_cast
      simp only [← Complex.ofReal_pow, hsq]
      rw [← hninvdef]
      simp only [Finset.mul_sum]
      rw [claim_high_bands_deleted_sum4]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
      push_cast; ring
    have hnn : 0 ≤ (n : ℝ)⁻¹ * ∑ w ∈ W, ∑ v ∈ Finset.range R, ‖z w v‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun v _ => sq_nonneg _)
    calc _ = ‖(((n : ℝ)⁻¹ * ∑ w ∈ W, ∑ v ∈ Finset.range R, ‖z w v‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = _ := by rw [e]
      _ ≤ _ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun b _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
              (mul_nonneg (hπ0 a) (hπ0 b))]))
  have hback : ∀ a ∈ Finset.range G, ∀ b ∈ Finset.range G,
      ‖ninv * ∑ w ∈ W, ∑ v ∈ Finset.range R, f w ((v : ℤ) + a) * (starRingEnd ℂ) (f w ((v : ℤ) + b))‖
        ≤ ‖ninv * ∑ w ∈ W, ∑ v ∈ Finset.range R,
            f w v * (starRingEnd ℂ) (f w ((v : ℤ) + a - b))‖ + 2 * G / R := by
    intro a _ b hb
    have hbG : (b : ℝ) ≤ G := by exact_mod_cast (Finset.mem_range.1 hb).le
    set gw : ι → ℤ → ℂ := fun w u => f w (u + a - b) * (starRingEnd ℂ) (f w u) with hgw
    have hgw1 : ∀ w u, ‖gw w u‖ ≤ 1 := by
      intro w u; rw [hgw]; simp only [norm_mul, Complex.norm_conj]
      exact mul_le_one₀ (hf _ _) (norm_nonneg _) (hf _ _)
    have hshift : ∀ w, ∑ v ∈ Finset.range R, f w ((v : ℤ) + a) * (starRingEnd ℂ) (f w ((v : ℤ) + b))
        = ∑ v ∈ Finset.range R, gw w ((v : ℤ) + b) := by
      intro w; refine Finset.sum_congr rfl fun v _ => ?_
      rw [hgw]; simp only
      congr 2; ring
    have hconj : ‖ninv * ∑ w ∈ W, ∑ v ∈ Finset.range R, gw w (v : ℤ)‖ =
        ‖ninv * ∑ w ∈ W, ∑ v ∈ Finset.range R, f w v * (starRingEnd ℂ) (f w ((v : ℤ) + a - b))‖ := by
      rw [norm_mul, norm_mul, ← Complex.norm_conj (∑ w ∈ W, ∑ v ∈ Finset.range R, gw w (v : ℤ))]
      congr 2
      simp only [map_sum, map_mul, Complex.conj_conj, hgw]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
      ring
    have hdiff : ‖ninv * ∑ w ∈ W, ∑ v ∈ Finset.range R, gw w ((v : ℤ) + b) -
        ninv * ∑ w ∈ W, ∑ v ∈ Finset.range R, gw w (v : ℤ)‖ ≤ 2 * G / R := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, hninv]
      have h1 : ‖∑ w ∈ W, (∑ v ∈ Finset.range R, gw w ((v : ℤ) + b) -
          ∑ v ∈ Finset.range R, gw w (v : ℤ))‖ ≤ W.card * (2 * b) := by
        calc _ ≤ ∑ w ∈ W, (2 * b : ℝ) := (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun w _ => claim_high_bands_deleted_shiftR R (gw w) (hgw1 w) b)
          _ = W.card * (2 * b) := by simp
      calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * (W.card * (2 * b)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * b / R := by rw [hnR]; field_simp
        _ ≤ 2 * G / R := by gcongr
    simp only [hshift]
    rw [← hconj]
    have := norm_sub_norm_le (ninv * ∑ w ∈ W, ∑ v ∈ Finset.range R, gw w ((v : ℤ) + b))
      (ninv * ∑ w ∈ W, ∑ v ∈ Finset.range R, gw w (v : ℤ))
    linarith
  have hJ0b : ‖J0‖ ^ 2 ≤ ∑ a ∈ Finset.range G, ∑ b ∈ Finset.range G, π a * π b *
        ‖(((W.card * R : ℕ) : ℂ))⁻¹ * ∑ w ∈ W, ∑ v ∈ Finset.range R,
          f w v * (starRingEnd ℂ) (f w ((v : ℤ) + a - b))‖ + 2 * G / R := by
    refine hCS.trans (hexp.trans ?_)
    calc _ ≤ ∑ a ∈ Finset.range G, ∑ b ∈ Finset.range G, π a * π b *
          (‖ninv * ∑ w ∈ W, ∑ v ∈ Finset.range R,
            f w v * (starRingEnd ℂ) (f w ((v : ℤ) + a - b))‖ + 2 * G / R) :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
            mul_le_mul_of_nonneg_left (hback a ha b hb) (mul_nonneg (hπ0 a) (hπ0 b))
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hπ1,
            one_mul, mul_one]
          rfl
  -- combine
  have hIJ : ‖I‖ ≤ ‖J0‖ + 2 * G / R := by
    have := norm_le_norm_add_norm_sub' I J0
    have h2 : ‖I - J0‖ = ‖J0 - I‖ := norm_sub_rev _ _
    linarith [norm_sub_norm_le I J0]
  have hGR0 : 0 ≤ 2 * (G : ℝ) / R := by positivity
  have hfin : ‖I‖ ^ 2 ≤ ‖J0‖ ^ 2 + 4 * G / R := by
    have hIn := norm_nonneg I
    have hJn := norm_nonneg J0
    have e4 : 4 * (G : ℝ) / R = 2 * (2 * G / R) := by ring
    rw [e4]
    nlinarith [mul_le_mul_of_nonneg_left hIJ hIn]
  have e16 : 16 * (G : ℝ) / R = 4 * G / R + 2 * G / R + 10 * G / R := by ring
  have h10 : 0 ≤ 10 * (G : ℝ) / R := by positivity
  rw [e16]
  linarith

/-! ### Identification of the doubled product -/

/-- copies alive after `j` steps. -/
def claim_high_bands_deleted_Om {N : ℕ} (j : ℕ) : Finset (Fin N → Bool) :=
  Finset.univ.filter (fun ω : Fin N → Bool => ∀ i : Fin N, j ≤ (i : ℕ) → ω i = false)

theorem claim_high_bands_deleted_zc_coord (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (w : Fin ct.H → ℕ) (h : Fin ct.H) (hw : w h = 0) (v : ℕ) (t t' : Fin N → ℕ) (ω : Fin N → Bool) :
    ct.zc s x M (Function.update w h v) t t' ω = ct.zc s x M w t t' ω + ct.q h M * v := by
  unfold Ctx.zc
  have e1 := (Finset.add_sum_erase Finset.univ
    (fun h' : Fin ct.H => ct.q h' M * ((Function.update w h v h' : ℕ) : ℤ)) (Finset.mem_univ h)).symm
  have e2 := (Finset.add_sum_erase Finset.univ
    (fun h' : Fin ct.H => ct.q h' M * ((w h' : ℕ) : ℤ)) (Finset.mem_univ h)).symm
  have e3 : ∑ h' ∈ Finset.univ.erase h, ct.q h' M * ((Function.update w h v h' : ℕ) : ℤ)
      = ∑ h' ∈ Finset.univ.erase h, ct.q h' M * ((w h' : ℕ) : ℤ) :=
    Finset.sum_congr rfl fun h' hh' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hh')]
  rw [e1, e2, e3, Function.update_self, hw]
  push_cast; ring

theorem claim_high_bands_deleted_zc_step (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u' : Fin ct.H → ℕ) (k : Fin N) (t t' : Fin N → ℕ) (a b : ℕ) (ω : Fin N → Bool)
    (hω : ω k = false) :
    ct.zc s x M u' (Function.update t k a) (Function.update t' k b) ω = ct.zc s x M u' t t' ω ∧
    ct.zc s x M u' (Function.update t k a) (Function.update t' k b) (Function.update ω k true) =
      ct.zc s x M u' t t' ω + ct.q (s.band k) M * ((a : ℤ) - b) := by
  unfold Ctx.zc
  constructor
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = k
    · subst hi; simp [hω]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
  · have e1 := (Finset.add_sum_erase Finset.univ (fun i : Fin N =>
      if Function.update ω k true i then ct.q (s.band i) M *
        (((Function.update t k a i : ℕ) : ℤ) - ((Function.update t' k b i : ℕ) : ℤ)) else 0)
      (Finset.mem_univ k)).symm
    have e2 := (Finset.add_sum_erase Finset.univ (fun i : Fin N =>
      if ω i then ct.q (s.band i) M * (((t i : ℕ) : ℤ) - ((t' i : ℕ) : ℤ)) else 0)
      (Finset.mem_univ k)).symm
    have e3 : ∑ i ∈ Finset.univ.erase k, (if Function.update ω k true i then ct.q (s.band i) M *
        (((Function.update t k a i : ℕ) : ℤ) - ((Function.update t' k b i : ℕ) : ℤ)) else 0)
        = ∑ i ∈ Finset.univ.erase k,
          (if ω i then ct.q (s.band i) M * (((t i : ℕ) : ℤ) - ((t' i : ℕ) : ℤ)) else 0) :=
      Finset.sum_congr rfl fun i hi => by
        have hne := Finset.ne_of_mem_erase hi
        rw [Function.update_of_ne hne, Function.update_of_ne hne, Function.update_of_ne hne]
    rw [e1, e2, e3]
    simp only [Function.update_self, hω, if_true]
    simp only [Bool.false_eq_true, if_false]
    ring

theorem claim_high_bands_deleted_dels_update (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N) (ω : Fin N → Bool) :
    claim_high_bands_deleted_dels ct s k (Function.update ω k true) =
      claim_high_bands_deleted_dels ct s k ω := by
  unfold claim_high_bands_deleted_dels
  congr 1
  refine Finset.filter_congr fun i _ => ?_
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

theorem claim_high_bands_deleted_cpow_update {N : ℕ} (k : Fin N) (ω : Fin N → Bool)
    (hω : ω k = false) (z : ℂ) :
    cpow (Function.update ω k true) z = (starRingEnd ℂ) (cpow ω z) := by
  have hf : Finset.univ.filter (fun i => Function.update ω k true i = true) =
      insert k (Finset.univ.filter (fun i => ω i = true)) := by
    ext i
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi]
  have hk : k ∉ Finset.univ.filter (fun i => ω i = true) := by simp [hω]
  unfold cpow
  rw [hf, Finset.card_insert_of_notMem hk]
  by_cases he : Even (Finset.univ.filter (fun i => ω i = true)).card
  · rw [if_neg (by rw [Nat.even_add_one]; exact not_not.2 he), if_pos he]
  · rw [if_pos (by rw [Nat.even_add_one]; exact he), if_neg he, Complex.conj_conj]

theorem claim_high_bands_deleted_prod_split {N : ℕ} (k : Fin N) (F : (Fin N → Bool) → ℂ) :
    ∏ ω ∈ claim_high_bands_deleted_Om ((k : ℕ) + 1), F ω =
      (∏ ω ∈ claim_high_bands_deleted_Om (k : ℕ), F ω) *
        ∏ ω ∈ claim_high_bands_deleted_Om (k : ℕ), F (Function.update ω k true) := by
  have hU : claim_high_bands_deleted_Om (N := N) ((k : ℕ) + 1) =
      claim_high_bands_deleted_Om (k : ℕ) ∪
        (claim_high_bands_deleted_Om (k : ℕ)).image (fun ω => Function.update ω k true) := by
    ext ω
    simp only [claim_high_bands_deleted_Om, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      by_cases hk : ω k = true
      · right
        refine ⟨Function.update ω k false, fun i hi => ?_, ?_⟩
        · by_cases hik : i = k
          · subst hik; simp
          · rw [Function.update_of_ne hik]
            exact h i (by have : (i : ℕ) ≠ k := fun e => hik (Fin.ext e); omega)
        · rw [Function.update_idem, Function.update_eq_self_iff]; exact hk.symm
      · left
        intro i hi
        by_cases hik : i = k
        · subst hik; simpa using hk
        · exact h i (by have : (i : ℕ) ≠ k := fun e => hik (Fin.ext e); omega)
    · rintro (h | ⟨ω0, h0, rfl⟩)
      · intro i hi; exact h i (by omega)
      · intro i hi
        have hik : i ≠ k := fun e => by rw [e] at hi; omega
        rw [Function.update_of_ne hik]; exact h0 i (by omega)
  have hD : Disjoint (claim_high_bands_deleted_Om (N := N) (k : ℕ))
      ((claim_high_bands_deleted_Om (k : ℕ)).image (fun ω => Function.update ω k true)) := by
    rw [Finset.disjoint_left]
    intro ω h1 h2
    simp only [claim_high_bands_deleted_Om, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image] at h1 h2
    obtain ⟨ω0, _, rfl⟩ := h2
    have := h1 k le_rfl
    simp at this
  have hI : Set.InjOn (fun ω : Fin N → Bool => Function.update ω k true)
      ((claim_high_bands_deleted_Om (N := N) (k : ℕ) : Finset (Fin N → Bool)) :
        Set (Fin N → Bool)) := by
    intro ω1 h1 ω2 h2 he
    simp only [claim_high_bands_deleted_Om, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at h1 h2
    funext i
    by_cases hik : i = k
    · subst hik; rw [h1 i le_rfl, h2 i le_rfl]
    · have := congrFun he i
      simp only [Function.update_of_ne hik] at this
      exact this
  rw [hU, Finset.prod_union hD, Finset.prod_image hI]

/-- §6 ¶5, one differencing step at a fixed outer point (fixed `x, M`, outer coordinates and
earlier draws): average translates of the current coordinate `u_h` (`h = band k`) by the draw of
step `k` (boundary cost `≤ 2G_h/R_h`), Cauchy–Schwarz over the current rectangle, the later
coordinates and `y` jointly, and translate one draw back (again `≤ 2G_h/R_h`).  The doubled
product is the stage-`(k+1)` product (copies `ω` with `ω_k` free, shifted by
`q_h (t_k - t'_k)`), up to a global conjugation; the deletions of the first `k` steps do not read
`ω_k` (sorted schedule).  Elementary; the multi-coordinate version of `H4.cauchy_translate`. -/
theorem claim_high_bands_deleted_cauchy_point (ct : Ctx) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y) {N : ℕ} (s : Sched ct.H N) (hOK : ct.SchedOK s)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N) (γ : ℝ) (Rp : ℝ[X])
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (hu : u ∈ ct.ubox) (t t' : Fin N → ℕ) :
    ‖claim_high_bands_deleted_inner ct s k k (s.band k) γ Rp x M u t t'‖ ^ 2 ≤
      ∑ a ∈ Finset.range (ct.G (s.band k)), ∑ b ∈ Finset.range (ct.G (s.band k)),
        claim_high_bands_deleted_D ct s k x M u t t' a * claim_high_bands_deleted_D ct s k x M u t t' b *
          ‖claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u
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
      cpow ω (claim_high_bands_deleted_Fd ct s k ω γ Rp (ct.zc s x M w t t' ω + c + (ct.Q : ℤ) * y))
    with hGz
  set f : (Fin ct.H → ℕ) × ℕ → ℤ → ℂ := fun p v => Gz (ct.q h M * v) p.1 p.2 with hf
  have hFd1 : ∀ (kd : ℕ) ω n, ‖claim_high_bands_deleted_Fd ct s kd ω γ Rp n‖ = 1 := by
    intro kd ω n
    unfold claim_high_bands_deleted_Fd Ctx.F
    rw [norm_mul, H4.norm_e, H4.norm_e, one_mul]
  have hf1 : ∀ p v, ‖f p v‖ ≤ 1 := by
    intro p v
    simp only [hf, hGz]
    rw [norm_prod]
    refine le_of_eq (Finset.prod_eq_one fun ω _ => ?_)
    rw [GCSAux.norm_cpow, hFd1]
  have hFdu : ∀ ω n, claim_high_bands_deleted_Fd ct s k (Function.update ω k true) γ Rp n =
      claim_high_bands_deleted_Fd ct s k ω γ Rp n := by
    intro ω n
    unfold claim_high_bands_deleted_Fd
    rw [claim_high_bands_deleted_dels_update ct s hsort k ω]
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
  have hk_inner : claim_high_bands_deleted_inner ct s k k hc γ Rp x M u t t' =
      ((((W0 ×ˢ Finset.range ct.Y).card * ct.R h : ℕ) : ℂ))⁻¹ *
        ∑ p ∈ W0 ×ˢ Finset.range ct.Y, ∑ v ∈ Finset.range (ct.R h), f p v := by
    rw [claim_high_bands_deleted_inner_eq, hnorm, hT]
    refine congrArg (HMul.hMul _) ?_
    rw [claim_high_bands_deleted_decomp Su h, Finset.sum_product]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hSuh, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold claim_high_bands_deleted_S
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hf, hGz]
    refine Finset.prod_congr rfl fun ω _ => ?_
    rw [claim_high_bands_deleted_zc_coord ct s x M w h (hw0 w hw) v t t' ω]
  -- the stage-(k+1) inner means
  have hk1_inner : ∀ a b : ℕ, claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) k hc γ Rp x M u
      (Function.update t k a) (Function.update t' k b) =
      ((((W0 ×ˢ Finset.range ct.Y).card * ct.R h : ℕ) : ℂ))⁻¹ *
        ∑ p ∈ W0 ×ˢ Finset.range ct.Y, ∑ v ∈ Finset.range (ct.R h),
          f p v * (starRingEnd ℂ) (f p ((v : ℤ) + a - b)) := by
    intro a b
    rw [claim_high_bands_deleted_inner_eq, hnorm, hT]
    refine congrArg (HMul.hMul _) ?_
    rw [claim_high_bands_deleted_decomp Su h, Finset.sum_product]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [hSuh, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold claim_high_bands_deleted_S
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsplit := claim_high_bands_deleted_prod_split k (fun ω =>
      cpow ω (claim_high_bands_deleted_Fd ct s k ω γ Rp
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
  have hπ0 : ∀ a, 0 ≤ claim_high_bands_deleted_D ct s k x M u t t' a := fun a =>
    claim_high_bands_deleted_dlaw_nonneg _ _ _ _ _ _
  have hπ1 : ∑ a ∈ Finset.range (ct.G h), claim_high_bands_deleted_D ct s k x M u t t' a = 1 :=
    claim_high_bands_deleted_dlaw_sum ct hG _ _ _ _
  have hAB := claim_high_bands_deleted_AB (W0 ×ˢ Finset.range ct.Y) (ct.R h) (ct.G h) (hR h)
    (claim_high_bands_deleted_D ct s k x M u t t') hπ0 hπ1 f hf1
  rw [hk_inner]
  simp only [hk1_inner]
  exact hAB

/-- `G_h / R_h = O(X^{-η_h/2})` uniformly in the (boundedly many) bands (`χ < 1`, `H` bounded by
`BandsOK`). -/
theorem claim_high_bands_deleted_ratio (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧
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
theorem claim_high_bands_deleted_cauchy_sum (ct : Ctx) (hZ : 0 ≤ ct.Z 1) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y) {N : ℕ} (s : Sched ct.H N) (hOK : ct.SchedOK s)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N) (γ : ℝ) (Rp : ℝ[X])
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (hu : u ∈ ct.ubox) :
    ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claim_high_bands_deleted_lawK ct s k x M u t t' *
        ‖claim_high_bands_deleted_inner ct s k k (s.band k) γ Rp x M u t t'‖ ^ 2
      ≤ ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
          ‖claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t'‖
        + (∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claim_high_bands_deleted_lawK ct s k x M u t t') *
          (16 * (ct.G (s.band k) : ℝ) / ct.R (s.band k)) := by
  rw [claim_high_bands_deleted_reindex ct hG s hOK hsort k x M u
    (fun t t' => ‖claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t'‖),
    Finset.sum_mul]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (claim_high_bands_deleted_cauchy_point ct hR hG hY s hOK hsort k γ Rp x M u hu t t')
    (claim_high_bands_deleted_lawK_nonneg ct hZ s k x M u t t')

/-- the stage-law mass is at most two. -/
theorem claim_high_bands_deleted_mass_le (ct : Ctx) (hZ : 0 ≤ ct.Z 1) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h)
    (hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M ≤ 2) {N : ℕ}
    (s : Sched ct.H N) (hOK : ct.SchedOK s) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j)
    (k : ℕ) (hk : k ≤ N) :
    ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claim_high_bands_deleted_lawK ct s k x M u t t' ≤ 2 := by
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ =>
    claim_high_bands_deleted_mass_stage ct hR hG s hOK hsort x M k hk]
  rw [show (2 * (ct.Xn : ℤ)) = ((2 * ct.Xn : ℕ) : ℤ) by push_cast; ring,
    claim_high_bands_deleted_Ico_cast]
  refine le_trans ?_ hjw
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
    Finset.sum_nonneg fun M _ => claim_high_bands_deleted_jw_nonneg ct hZ _ M
  intro x hx; rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega

/-- the Cauchy step for the whole stage quantity at one scale. -/
theorem claim_high_bands_deleted_cauchy_ct (ct : Ctx) (hZ : 0 ≤ ct.Z 1) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y)
    (hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M ≤ 2) {N : ℕ}
    (s : Sched ct.H N) (hOK : ct.SchedOK s) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j)
    (k : Fin N) (γ : ℝ) (Rp : ℝ[X]) :
    claim_high_bands_deleted_Phi ct s k k (s.band k) γ Rp ^ 2 ≤
      2 * (claim_high_bands_deleted_Phi ct s ((k : ℕ) + 1) k (s.band k) γ Rp +
        2 * (16 * (ct.G (s.band k) : ℝ) / ct.R (s.band k))) := by
  set E : ℝ := 16 * (ct.G (s.band k) : ℝ) / ct.R (s.band k) with hE
  have hE0 : 0 ≤ E := by positivity
  set W := ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claim_high_bands_deleted_lawK ct s k x M u t t' with hW
  have hW2 : W ≤ 2 := claim_high_bands_deleted_mass_le ct hZ hR hG hjw s hOK hsort k k.2.le
  set Q := ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
      ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claim_high_bands_deleted_lawK ct s k x M u t t' *
        ‖claim_high_bands_deleted_inner ct s k k (s.band k) γ Rp x M u t t'‖ ^ 2 with hQdef
  have hQ0 : 0 ≤ Q :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
        mul_nonneg (claim_high_bands_deleted_lawK_nonneg ct hZ s k x M u t t') (sq_nonneg _)
  have hQ : Q ≤ claim_high_bands_deleted_Phi ct s ((k : ℕ) + 1) k (s.band k) γ Rp + W * E := by
    have h1 : Q ≤ ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox,
        (∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
            ‖claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t'‖
        + (∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claim_high_bands_deleted_lawK ct s k x M u t t') * E) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u hu =>
        claim_high_bands_deleted_cauchy_sum ct hZ hR hG hY s hOK hsort k γ Rp x M u hu
    refine h1.trans (le_of_eq ?_)
    rw [hW]
    unfold claim_high_bands_deleted_Phi
    simp only [Finset.sum_add_distrib, Finset.sum_mul]
  have hCS : claim_high_bands_deleted_Phi ct s k k (s.band k) γ Rp ^ 2 ≤ W * Q := by
    unfold claim_high_bands_deleted_Phi
    rw [hW, hQdef, claim_high_bands_deleted_flat, claim_high_bands_deleted_flat,
      claim_high_bands_deleted_flat]
    exact claim_high_bands_deleted_wcs _ _ _ fun p _ =>
      claim_high_bands_deleted_lawK_nonneg ct hZ s k _ _ _ _ _
  have hW0 : 0 ≤ W :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun u _ =>
      Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
        claim_high_bands_deleted_lawK_nonneg ct hZ s k x M u t t'
  have hP1 := claim_high_bands_deleted_Phi_nonneg ct hZ s ((k : ℕ) + 1) k (s.band k) γ Rp
  calc _ ≤ W * Q := hCS
    _ ≤ 2 * (claim_high_bands_deleted_Phi ct s ((k : ℕ) + 1) k (s.band k) γ Rp + W * E) :=
        mul_le_mul hW2 hQ hQ0 (by norm_num)
    _ ≤ 2 * (claim_high_bands_deleted_Phi ct s ((k : ℕ) + 1) k (s.band k) γ Rp + 2 * E) := by
        nlinarith [mul_le_mul_of_nonneg_right hW2 hE0]

/-- §6 ¶5, first half, summed: `Φ_k² ≤ C·Phi s (k+1) k (hc s k) + C X^{-c}` (weighted
Cauchy–Schwarz against the stage law of mass `≤ 2`, `cauchy_point`, draw reindexing). -/
theorem claim_high_bands_deleted_cauchy (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∀ Nmax : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s → claim_high_bands_deleted_INT (cts ν) s → ∀ k < N,
          claim_high_bands_deleted_Phi (cts ν) s k k (claim_high_bands_deleted_hc (cts ν) s k) γ Rp ^ 2
            ≤ C * claim_high_bands_deleted_Phi (cts ν) s (k + 1) k
                (claim_high_bands_deleted_hc (cts ν) s k) γ Rp + C * ((b : ℝ) ^ ν) ^ (-c))) := by
  have H := regime_and (claim_high_bands_deleted_basics b hb P hd hlead γ)
    (claim_high_bands_deleted_ratio b hb P hd hlead)
  refine regime_mono b P H ?_
  intro pr ⟨hBa, hRa⟩ ν1 bands hbands Nmax
  obtain ⟨νB, hBν⟩ := hBa ν1 bands hbands
  obtain ⟨Cr, hCr, cr, hcr, νR, hRν⟩ := hRa ν1 bands hbands
  refine ⟨2 + 64 * Cr, by linarith, cr, hcr, max νB νR, fun ν hν Rp N hN s hsOK hsINT k hk => ?_⟩
  obtain ⟨hZ, hR, hG, hY, hjw, _⟩ := hBν ν (le_trans (le_max_left _ _) hν)
  have hrat := hRν ν (le_trans (le_max_right _ _) hν) (s.band ⟨k, hk⟩) (s.band ⟨k, hk⟩).2
  have hstep := claim_high_bands_deleted_cauchy_ct _ hZ hR hG hY hjw s hsOK hsINT.1 ⟨k, hk⟩ γ Rp
  have hhc : claim_high_bands_deleted_hc (⟨b, P, pr, ν, bands ν⟩ : Ctx) s k
      = (s.band ⟨k, hk⟩ : ℕ) := by
    unfold claim_high_bands_deleted_hc; rw [dif_pos hk]
  simp only [] at hstep hrat ⊢
  rw [hhc]
  have hXc : 0 ≤ ((b : ℝ) ^ ν) ^ (-cr) := Real.rpow_nonneg (by positivity) _
  have hP1 := claim_high_bands_deleted_Phi_nonneg (⟨b, P, pr, ν, bands ν⟩ : Ctx) hZ s (k + 1) k
    (s.band ⟨k, hk⟩) γ Rp
  have hE : 16 * ((⟨b, P, pr, ν, bands ν⟩ : Ctx).G (s.band ⟨k, hk⟩) : ℝ) /
      (⟨b, P, pr, ν, bands ν⟩ : Ctx).R (s.band ⟨k, hk⟩) ≤ 16 * (Cr * ((b : ℝ) ^ ν) ^ (-cr)) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hrat (by norm_num)
  refine hstep.trans ?_
  nlinarith [mul_nonneg hCr hP1, mul_nonneg hCr hXc]

/-- the fraction of inner points `(u', y)` at which some copy acted on by step `k` is marked by
the guard at the lower edge of its word, `‖P(n)/b^{lo_k}‖ ≤ X^{-c4}` (INT §6 ¶3). -/
def claim_high_bands_deleted_mfrac (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (k : Fin N) (c4 : ℝ)
    (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  (claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
    (((claim_high_bands_deleted_T ct (s.band k) u ×ˢ Finset.range ct.Y).filter fun p =>
      ∃ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ), claim_high_bands_deleted_acts ct s k ω ∧
        dist1 (((ct.P.eval (ct.zc s x M p.1 t t' ω + (ct.Q : ℤ) * p.2) : ℤ) : ℝ) /
          (ct.b : ℝ) ^ (s.lo k)) ≤ ct.Xr ^ (-c4)).card : ℝ)

/-! ### Cancellation of the word of step `k` between paired copies -/

theorem claim_high_bands_deleted_e_add (a c : ℝ) : Spec.e a * Spec.e c = Spec.e (a + c) := by
  unfold Spec.e; rw [← Complex.exp_add]; congr 1; push_cast; ring


theorem claim_high_bands_deleted_acts_update (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (i k : Fin N) (hik : i ≤ k)
    (ω : Fin N → Bool) (β : Bool) :
    claim_high_bands_deleted_acts ct s i (Function.update ω k β) ↔
      claim_high_bands_deleted_acts ct s i ω := by
  unfold claim_high_bands_deleted_acts
  have hne : ∀ j, s.band j < s.band i → j ≠ k := by
    rintro j hj rfl
    exact absurd hj (not_lt.2 (hsort i j hik))
  constructor
  · intro h j hj; rw [h j hj, Function.update_of_ne (hne j hj)]
  · intro h j hj; rw [h j hj, Function.update_of_ne (hne j hj)]

theorem claim_high_bands_deleted_dels_update' (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N) (kd : ℕ)
    (hkd : kd ≤ (k : ℕ) + 1) (ω : Fin N → Bool) (β : Bool) :
    claim_high_bands_deleted_dels ct s kd (Function.update ω k β) =
      claim_high_bands_deleted_dels ct s kd ω := by
  unfold claim_high_bands_deleted_dels
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  constructor
  · rintro ⟨hi, ha⟩
    exact ⟨hi, (claim_high_bands_deleted_acts_update ct s hsort i k
      (Fin.le_def.2 (by omega)) ω β).1 ha⟩
  · rintro ⟨hi, ha⟩
    exact ⟨hi, (claim_high_bands_deleted_acts_update ct s hsort i k
      (Fin.le_def.2 (by omega)) ω β).2 ha⟩

theorem claim_high_bands_deleted_dels_succ (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (k : Fin N)
    (ω : Fin N → Bool) :
    claim_high_bands_deleted_dels ct s ((k : ℕ) + 1) ω =
      if claim_high_bands_deleted_acts ct s k ω then
        insert (s.lo k, s.hi k) (claim_high_bands_deleted_dels ct s k ω)
      else claim_high_bands_deleted_dels ct s k ω := by
  unfold claim_high_bands_deleted_dels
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

theorem claim_high_bands_deleted_cpow_mul {N : ℕ} (ω : Fin N → Bool) (z w : ℂ) :
    cpow ω (z * w) = cpow ω z * cpow ω w := by
  unfold cpow; split_ifs <;> simp [map_mul]

/-- the pair `(ω, ω + e_k)` gives the same product before and after deleting the word of step
`k`, provided that word agrees at the two copies whenever step `k` acts on `ω`. -/
theorem claim_high_bands_deleted_pair_eq (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N) (γ : ℝ) (Rp : ℝ[X])
    (ω : Fin N → Bool) (hω : ω k = false) (n n' : ℤ)
    (hword : claim_high_bands_deleted_acts ct s k ω →
      H4.word ct.b (s.lo k) (s.hi k) (ct.P.eval n') = H4.word ct.b (s.lo k) (s.hi k) (ct.P.eval n)) :
    cpow ω (claim_high_bands_deleted_Fd ct s k ω γ Rp n) *
        cpow (Function.update ω k true)
          (claim_high_bands_deleted_Fd ct s k (Function.update ω k true) γ Rp n') =
      cpow ω (claim_high_bands_deleted_Fd ct s ((k : ℕ) + 1) ω γ Rp n) *
        cpow (Function.update ω k true)
          (claim_high_bands_deleted_Fd ct s ((k : ℕ) + 1) (Function.update ω k true) γ Rp n') := by
  have hFu : ∀ kd, kd ≤ (k : ℕ) + 1 → ∀ m,
      claim_high_bands_deleted_Fd ct s kd (Function.update ω k true) γ Rp m =
        claim_high_bands_deleted_Fd ct s kd ω γ Rp m := by
    intro kd hkd m
    unfold claim_high_bands_deleted_Fd
    rw [claim_high_bands_deleted_dels_update' ct s hsort k kd hkd ω true]
  rw [hFu k (by omega), hFu ((k : ℕ) + 1) le_rfl, claim_high_bands_deleted_cpow_update k ω hω,
    claim_high_bands_deleted_cpow_update k ω hω]
  by_cases hact : claim_high_bands_deleted_acts ct s k ω
  · by_cases hmem : (s.lo k, s.hi k) ∈ claim_high_bands_deleted_dels ct s k ω
    · have : claim_high_bands_deleted_dels ct s ((k : ℕ) + 1) ω = claim_high_bands_deleted_dels ct s k ω := by
        rw [claim_high_bands_deleted_dels_succ, if_pos hact, Finset.insert_eq_of_mem hmem]
      unfold claim_high_bands_deleted_Fd
      rw [this]
    · have hsplit : ∀ m, claim_high_bands_deleted_Fd ct s ((k : ℕ) + 1) ω γ Rp m =
          claim_high_bands_deleted_Fd ct s k ω γ Rp m *
            Spec.e (-(γ * (Spec.sb ct.b (H4.word ct.b (s.lo k) (s.hi k) (ct.P.eval m)) : ℝ))) := by
        intro m
        unfold claim_high_bands_deleted_Fd
        rw [claim_high_bands_deleted_dels_succ, if_pos hact, Finset.sum_insert hmem, mul_assoc,
          claim_high_bands_deleted_e_add]
        congr 2; ring
      rw [hsplit, hsplit, hword hact, claim_high_bands_deleted_cpow_mul,
        claim_high_bands_deleted_cpow_mul, map_mul]
      set c := cpow ω (Spec.e (-(γ * (Spec.sb ct.b (H4.word ct.b (s.lo k) (s.hi k)
        (ct.P.eval n)) : ℝ))))
      have hc : c * (starRingEnd ℂ) c = 1 := by
        rw [Complex.mul_conj', GCSAux.norm_cpow, H4.norm_e]; simp
      linear_combination (cpow ω (claim_high_bands_deleted_Fd ct s k ω γ Rp n) *
        (starRingEnd ℂ) (cpow ω (claim_high_bands_deleted_Fd ct s k ω γ Rp n'))) * hc.symm
  · have : claim_high_bands_deleted_dels ct s ((k : ℕ) + 1) ω = claim_high_bands_deleted_dels ct s k ω := by
      rw [claim_high_bands_deleted_dels_succ, if_neg hact]
    unfold claim_high_bands_deleted_Fd
    rw [this]

theorem claim_high_bands_deleted_zc_flip (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u' : Fin ct.H → ℕ) (k : Fin N) (t t' : Fin N → ℕ) (ω : Fin N → Bool) (hω : ω k = false) :
    ct.zc s x M u' t t' (Function.update ω k true) =
      ct.zc s x M u' t t' ω + ct.q (s.band k) M * ((t k : ℤ) - t' k) := by
  have h := (claim_high_bands_deleted_zc_step ct s x M u' k t t' (t k) (t' k) ω hω).2
  rwa [Function.update_eq_self, Function.update_eq_self] at h

theorem claim_high_bands_deleted_prod_unit {N : ℕ} (S : Finset (Fin N → Bool))
    (F : (Fin N → Bool) → ℂ) (hF : ∀ ω, ‖F ω‖ = 1) : ‖∏ ω ∈ S, cpow ω (F ω)‖ = 1 := by
  rw [norm_prod]
  exact Finset.prod_eq_one fun ω _ => by rw [GCSAux.norm_cpow, hF]

/-- if the word of step `k` agrees at every unmarked acting pair, the stage-`(k+1)` inner means
before and after deleting it differ by at most twice the marked fraction. -/
theorem claim_high_bands_deleted_inner_diff (ct : Ctx) (hR : ∀ h, 1 ≤ ct.R h) (hY : 1 ≤ ct.Y)
    {N : ℕ} (s : Sched ct.H N) (hsort : ∀ i j : Fin N, i ≤ j → s.band i ≤ s.band j) (k : Fin N)
    (γ : ℝ) (Rp : ℝ[X]) (c4 : ℝ) (x : ℤ) (M : ℕ) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ)
    (hW : ∀ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, ∀ y < ct.Y,
      ∀ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ), claim_high_bands_deleted_acts ct s k ω →
        ct.Xr ^ (-c4) < dist1 (((ct.P.eval (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y) : ℤ) : ℝ) /
          (ct.b : ℝ) ^ (s.lo k)) →
        H4.word ct.b (s.lo k) (s.hi k)
            (ct.P.eval (ct.zc s x M u' t t' (Function.update ω k true) + (ct.Q : ℤ) * y)) =
          H4.word ct.b (s.lo k) (s.hi k) (ct.P.eval (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y))) :
    ‖claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t'‖ ≤
      ‖claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ Rp x M u t t'‖ +
        2 * claim_high_bands_deleted_mfrac ct s k c4 x M u t t' := by
  set mk : (Fin ct.H → ℕ) × ℕ → Prop := fun p =>
    ∃ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ), claim_high_bands_deleted_acts ct s k ω ∧
      dist1 (((ct.P.eval (ct.zc s x M p.1 t t' ω + (ct.Q : ℤ) * p.2) : ℤ) : ℝ) /
        (ct.b : ℝ) ^ (s.lo k)) ≤ ct.Xr ^ (-c4) with hmk
  set Pi : ℕ → (Fin ct.H → ℕ) → ℕ → ℂ := fun kd u' y =>
    ∏ ω ∈ claim_high_bands_deleted_Om (N := N) ((k : ℕ) + 1),
      cpow ω (claim_high_bands_deleted_Fd ct s kd ω γ Rp (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y))
    with hPi
  have hFd1 : ∀ (kd : ℕ) ω n, ‖claim_high_bands_deleted_Fd ct s kd ω γ Rp n‖ = 1 := by
    intro kd ω n
    unfold claim_high_bands_deleted_Fd Ctx.F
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
      refine claim_high_bands_deleted_pair_eq ct s hsort k γ Rp ω hωk _ _ fun hact => ?_
      refine hW u' hu' y (Finset.mem_range.1 hy) ω hω hact ?_
      by_contra hle
      exact hm ⟨ω, hω, hact, not_lt.1 hle⟩
  -- summing
  have hP := claim_high_bands_deleted_Pc_pos ct hR (s.band k)
  have hYr : (0 : ℝ) < ct.Y := by exact_mod_cast hY
  have hD : 0 < claim_high_bands_deleted_Pc ct (s.band k) * ct.Y := mul_pos hP hYr
  have hdiff : claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t' -
      claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ Rp x M u t t' =
      ((claim_high_bands_deleted_Pc ct (s.band k) * ct.Y : ℝ) : ℂ)⁻¹ *
        ∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, ∑ y ∈ Finset.range ct.Y,
          (Pi k u' y - Pi ((k : ℕ) + 1) u' y) := by
    rw [claim_high_bands_deleted_inner_eq, claim_high_bands_deleted_inner_eq, ← mul_sub,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u' _ => ?_
    unfold claim_high_bands_deleted_S
    rw [← Finset.sum_sub_distrib]
    rfl
  have hnorm : ‖claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t' -
      claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ Rp x M u t t'‖
      ≤ 2 * claim_high_bands_deleted_mfrac ct s k c4 x M u t t' := by
    rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hD.le]
    unfold claim_high_bands_deleted_mfrac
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
    (claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t')
    (claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ Rp x M u t t')
  linarith

/-! ### The word of step `k` agrees at unmarked acting pairs (`claim_cauchy_step`) -/

/-- the shifts of copy `ω` grouped by band. -/
def claim_high_bands_deleted_Dsh (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (ω : Fin N → Bool)
    (t t' : Fin N → ℕ) (i : Fin ct.H) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j => s.band j = i), if ω j then ((t j : ℤ) - t' j) else 0

theorem claim_high_bands_deleted_fiber (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (M : ℕ)
    (ω : Fin N → Bool) (t t' : Fin N → ℕ) (sel : Fin ct.H → Prop) [DecidablePred sel] :
    ∑ j : Fin N, (if ω j ∧ sel (s.band j) then ct.q (s.band j) M * ((t j : ℤ) - t' j) else 0) =
      ∑ i : Fin ct.H, (if sel i then ct.q i M * claim_high_bands_deleted_Dsh ct s ω t t' i else 0) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := s.band)
    (fun j _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold claim_high_bands_deleted_Dsh
  split_ifs with hi
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hbj : s.band j = i := (Finset.mem_filter.1 hj).2
    rw [hbj]
    by_cases hw : ω j = true
    · simp [hw, hi]
    · simp [hw]
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hbj : s.band j = i := (Finset.mem_filter.1 hj).2
    rw [hbj]; simp [hi]

theorem claim_high_bands_deleted_split3 {H : ℕ} (hh : Fin H) (F : Fin H → ℤ) :
    ∑ i, F i = ∑ i, (if i < hh then F i else 0) + F hh + ∑ i, (if hh < i then F i else 0) := by
  have e : ∀ i, F i = (if i < hh then F i else 0) + (if i = hh then F i else 0) +
      (if hh < i then F i else 0) := by
    intro i
    rcases lt_trichotomy i hh with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.2 h.le]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq']
  simp

theorem claim_high_bands_deleted_regroup (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u' : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ω : Fin N → Bool) (hh : Fin ct.H)
    (hω : ∀ j, ω j = true → s.band j ≤ hh) :
    ct.zc s x M u' t t' ω =
      (x + ∑ i, (if i < hh then ct.q i M * ((u' i : ℤ) + claim_high_bands_deleted_Dsh ct s ω t t' i)
          else 0)) +
        ct.q hh M * ((u' hh : ℤ) + claim_high_bands_deleted_Dsh ct s ω t t' hh) +
        ∑ i, (if hh < i then ct.q i M * (u' i : ℤ) else 0) := by
  have hD0 : ∀ i, hh < i → claim_high_bands_deleted_Dsh ct s ω t t' i = 0 := by
    intro i hi
    unfold claim_high_bands_deleted_Dsh
    refine Finset.sum_eq_zero fun j hj => ?_
    have hbj : s.band j = i := (Finset.mem_filter.1 hj).2
    have : ω j ≠ true := fun hw => absurd (hω j hw) (by rw [hbj]; exact not_le.2 hi)
    simp [this]
  have hsh : ∑ j : Fin N, (if ω j then ct.q (s.band j) M * ((t j : ℤ) - t' j) else 0) =
      ∑ i : Fin ct.H, ct.q i M * claim_high_bands_deleted_Dsh ct s ω t t' i := by
    have := claim_high_bands_deleted_fiber ct s M ω t t' (fun _ => True)
    simpa using this
  unfold Ctx.zc
  rw [hsh, add_assoc, ← Finset.sum_add_distrib]
  rw [claim_high_bands_deleted_split3 hh]
  have e3 : ∑ i, (if hh < i then ct.q i M * (u' i : ℤ) + ct.q i M *
      claim_high_bands_deleted_Dsh ct s ω t t' i else 0) =
      ∑ i, (if hh < i then ct.q i M * (u' i : ℤ) else 0) :=
    Finset.sum_congr rfl fun i _ => by split_ifs with h; rw [hD0 i h, mul_zero, add_zero]; rfl
  rw [e3]
  have e1 : ∑ i, (if i < hh then ct.q i M * (u' i : ℤ) + ct.q i M *
      claim_high_bands_deleted_Dsh ct s ω t t' i else 0) =
      ∑ i, (if i < hh then ct.q i M * ((u' i : ℤ) + claim_high_bands_deleted_Dsh ct s ω t t' i)
        else 0) :=
    Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [e1]
  ring

theorem claim_high_bands_deleted_corner_eq (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (hOK : ct.SchedOK s) (k : Fin N) (x : ℤ) (M : ℕ) (u u' : Fin ct.H → ℕ)
    (hu' : ∀ i : Fin ct.H, (i : ℕ) < (s.band k : ℕ) → u' i = u i) (t t' : Fin N → ℕ)
    (ω : Fin N → Bool) (hact : claim_high_bands_deleted_acts ct s k ω) :
    x + ∑ i, (if i < s.band k then ct.q i M * ((u' i : ℤ) + claim_high_bands_deleted_Dsh ct s ω t t' i)
        else 0) = ct.cornerPos s x M u t t' k := by
  unfold Ctx.cornerPos
  have h1 : ∑ i, (if i < s.band k then ct.q i M * ((u' i : ℤ) +
        claim_high_bands_deleted_Dsh ct s ω t t' i) else 0) =
      ∑ i, (if i < s.band k then ct.q i M * (u i : ℤ) else 0) +
        ∑ i, (if i < s.band k then ct.q i M * claim_high_bands_deleted_Dsh ct s ω t t' i else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [hu' i (Fin.lt_def.1 h)]; ring
    · simp
  have h2 : ∑ i, (if i < s.band k then ct.q i M * claim_high_bands_deleted_Dsh ct s ω t t' i else 0)
      = ∑ j : Fin N, (if s.corner k j then ct.q (s.band j) M * ((t j : ℤ) - t' j) else 0) := by
    rw [← claim_high_bands_deleted_fiber ct s M ω t t' (fun i => i < s.band k)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hb : s.band j < s.band k
    · have := hact j hb
      by_cases hc : s.corner k j = true
      · rw [this] at hc; simp [hc, hb, this]
      · have hc' : ω j ≠ true := by rw [← this]; exact hc
        simp [hc', hb, hc]
    · have hc : s.corner k j ≠ true := fun hc => hb ((hOK k).2.2.2.2 j hc)
      simp [hb, hc]
  rw [h1, h2]; ring

theorem claim_high_bands_deleted_dist1_sub (a c : ℝ) : dist1 (a - c) ≤ dist1 a + dist1 c := by
  unfold dist1
  calc |a - c - round (a - c)| ≤ |a - c - (((round a - round c : ℤ)) : ℝ)| := round_le _ _
    _ = |(a - round a) - (c - round c)| := by congr 1; push_cast; ring
    _ ≤ _ := abs_sub _ _

theorem claim_high_bands_deleted_tent_of_dlaw (ct : Ctx) (hb2 : 2 ≤ ct.b) (hR : ∀ h, 1 ≤ ct.R h)
    (hY : 1 ≤ ct.Y) (hh : Fin ct.H) (M p : ℕ) (c : ℤ) (a : ℕ) (h : ct.dlaw hh M p c a ≠ 0) :
    ∀ α ∈ ct.monos hh, dist1 (ct.fco hh M p c α * a) < ct.dco hh α := by
  intro α hα
  unfold Ctx.dlaw at h
  have hd : ct.dwt hh M p c a ≠ 0 := (div_ne_zero_iff.1 h).1
  unfold Ctx.dwt at hd
  have hf := Finset.prod_ne_zero_iff.1 hd α hα
  have hpos : 0 < ct.dco hh α := by
    unfold Ctx.dco
    have hb0 : (0 : ℝ) < ct.b := by exact_mod_cast (by omega : 0 < ct.b)
    refine mul_pos (mul_pos (Real.rpow_pos_of_pos hb0 _) (Finset.prod_pos fun i _ => ?_)) ?_
    · have h0 : (0 : ℝ) < ct.R i := by exact_mod_cast (hR i)
      positivity
    · have : (0 : ℝ) < ct.Y := by exact_mod_cast hY
      positivity
  have hlt : 0 < 1 - dist1 (ct.fco hh M p c α * a) / ct.dco hh α := by
    by_contra hle
    exact hf (max_eq_left (not_lt.1 hle))
  have : dist1 (ct.fco hh M p c α * a) / ct.dco hh α < 1 := by linarith
  rwa [div_lt_one hpos] at this

/-- `claim_cauchy_step` applied to an acting unmarked pair of a stage-`(k+1)` sample. -/
theorem claim_high_bands_deleted_word_agree (ct : Ctx) (hb2 : 2 ≤ ct.b) (hR : ∀ h, 1 ≤ ct.R h)
    (hY : 1 ≤ ct.Y) {N : ℕ} (s : Sched ct.H N) (hOK : ct.SchedOK s)
    (hINT : claim_high_bands_deleted_INT ct s) (k : Fin N) (c4 : ℝ) (x : ℤ) (M : ℕ)
    (hM : M ∈ ct.Mset) (u : Fin ct.H → ℕ) (t t' : Fin N → ℕ) (ht : t ∈ ct.tbox s)
    (ht' : t' ∈ ct.tbox s)
    (hL : claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' ≠ 0)
    (hsmall : ∀ i : Fin ct.H, (ct.R i : ℝ) + N * ct.G i ≤ ((ct.b : ℝ) ^ ct.ν) ^ (ct.Δ / 20))
    (hCS : ∀ x : ℤ, 0 ≤ x → x < 4 * (ct.Xn : ℤ) → ∀ M ∈ ct.Mset, ct.W 1 x M ≠ 0 →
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
    ∀ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, ∀ y < ct.Y,
      ∀ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ), claim_high_bands_deleted_acts ct s k ω →
        ct.Xr ^ (-c4) < dist1 (((ct.P.eval (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y) : ℤ) : ℝ) /
          (ct.b : ℝ) ^ (s.lo k)) →
        H4.word ct.b (s.lo k) (s.hi k)
            (ct.P.eval (ct.zc s x M u' t t' (Function.update ω k true) + (ct.Q : ℤ) * y)) =
          H4.word ct.b (s.lo k) (s.hi k) (ct.P.eval (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y)) := by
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
  unfold claim_high_bands_deleted_lawK at hL
  have hjw : ct.jw x M ≠ 0 := fun h => hL (by rw [h]; simp)
  have hprod := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hL) k (Finset.mem_univ k)
  rw [if_pos (Nat.lt_succ_self _)] at hprod
  have hd1 := left_ne_zero_of_mul hprod
  have hd2 := right_ne_zero_of_mul hprod
  have hWx : (0 ≤ x ∧ x < 4 * (ct.Xn : ℤ)) ∧ ct.W 1 x M ≠ 0 := by
    unfold Ctx.jw Ctx.Wext at hjw
    by_cases hc : 0 ≤ x ∧ x < 4 * (ct.Xn : ℤ)
    · rw [if_pos hc] at hjw
      exact ⟨hc, fun h => hjw (by rw [h]; simp)⟩
    · rw [if_neg hc] at hjw; simp at hjw
  have tk := claim_high_bands_deleted_tent_of_dlaw ct hb2 hR hY _ _ _ _ _ hd1
  have tk' := claim_high_bands_deleted_tent_of_dlaw ct hb2 hR hY _ _ _ _ _ hd2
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
  have htent : ∀ α ∈ ct.monos hh, dist1 (ct.fco hh M (s.hi k)
      (x + ∑ i : Fin ct.H, (if i < hh then ct.q i M * v i else 0)) α * Δt) ≤ 2 * ct.dco hh α := by
    intro α hα
    rw [claim_high_bands_deleted_corner_eq ct s hOK k x M u u' (fun i hi => hu'u i hi) t t' ω hact]
    have e : ct.fco hh M (s.hi k) (ct.cornerPos s x M u t t' k) α * (Δt : ℝ) =
        ct.fco hh M (s.hi k) (ct.cornerPos s x M u t t' k) α * (t k : ℝ) -
          ct.fco hh M (s.hi k) (ct.cornerPos s x M u t t' k) α * (t' k : ℝ) := by
      rw [hΔt]; push_cast; ring
    rw [e]
    have := claim_high_bands_deleted_dist1_sub
      (ct.fco hh M (s.hi k) (ct.cornerPos s x M u t t' k) α * (t k : ℝ))
      (ct.fco hh M (s.hi k) (ct.cornerPos s x M u t t' k) α * (t' k : ℝ))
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
  exact hCS x hWx.1.1 hWx.1.2 M hM hWx.2 hh (s.lo k) (s.hi k) (hOK k).1 (hOK k).2.2.1
    (hOK k).2.2.2.1 (hINT.2.1 k) v hvb (v hh) (hvb hh) u'
    (fun i => Finset.mem_range.1 ((Fintype.mem_piFinset.1 hu'b) i)) y hy Δt hΔ htent hunm'

/-- the small-parameter facts used below: `0 < η₁ ≤ Δ/80`, `0 < χ ≤ 1` (INT §6 ¶1: `η₁ ≪ Δ`,
`χ` small). -/
theorem claim_high_bands_deleted_params (b : ℕ) (P : ℤ[X]) (hd : 3 ≤ P.natDegree) :
    Regime b P (fun pr => 0 < pr.η1 ∧ pr.η1 ≤ Dl P.natDegree pr / 80 ∧ 0 < pr.χ ∧ pr.χ ≤ 1) := by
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
theorem claim_high_bands_deleted_cancel_point (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X])
    (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) (γ : ℝ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 →
      c4 < c40 → ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ N ≤ Nmax,
        ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s → claim_high_bands_deleted_INT (cts ν) s →
        ∀ k : Fin N, ∀ (x : ℤ) (M : ℕ), M ∈ (cts ν).Mset → ∀ (u : Fin (cts ν).H → ℕ),
        u ∈ (cts ν).ubox → ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s,
        claim_high_bands_deleted_lawK (cts ν) s ((k : ℕ) + 1) x M u t t' ≠ 0 →
          ‖claim_high_bands_deleted_inner (cts ν) s ((k : ℕ) + 1) k (s.band k) γ Rp x M u t t'‖ ≤
            ‖claim_high_bands_deleted_inner (cts ν) s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band k) γ Rp
                x M u t t'‖ + 2 * claim_high_bands_deleted_mfrac (cts ν) s k c4 x M u t t')) := by
  have H := regime_and (claim_cauchy_step b hb P hd hlead)
    (regime_and (claim_high_bands_deleted_params b P hd)
      (claim_high_bands_deleted_basics b hb P hd hlead γ))
  refine regime_mono b P H ?_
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
  have hW := claim_high_bands_deleted_word_agree ct hb2 hR hY s hsOK hsINT k c4 x M hM u t t' ht ht'
    hL hsmall (hcsν ν hν2)
  exact claim_high_bands_deleted_inner_diff ct hR hY s hsINT.1 k γ Rp c4 x M u t t' hW


/-- the band count is bounded (bands have length `≥ Δν/4` and tile `[2A, dν + C_P)`). -/
theorem claim_high_bands_deleted_Hbound (P : ℤ[X]) (hd : 3 ≤ P.natDegree) (pr : Prm)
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

theorem claim_high_bands_deleted_bot_ge (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands)
    (hB : BandsOK P pr ν bd) : ∀ h, h < bd.H → 2 * Aex ν ≤ bd.bot h := by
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

theorem claim_high_bands_deleted_top_le (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands)
    (hB : BandsOK P pr ν bd) : ∀ h, h < bd.H → bd.top h ≤ P.natDegree * ν + pr.CP := by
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

/-- copy `ω` restricted to the steps `< j`. -/
def claim_high_bands_deleted_wcut {N : ℕ} (ω : Fin N → Bool) (j : ℕ) : Fin N → Bool :=
  fun i => ω i && decide ((i : ℕ) < j)

/-- indicator of the guard mark at the lower edge `l`. -/
def claim_high_bands_deleted_mk (ct : Ctx) (l : ℕ) (c4 : ℝ) (n : ℤ) : ℝ :=
  if dist1 (((ct.P.eval n : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4) then 1 else 0

/-- the marked `y`-fraction of copy `ω` with the shifts of the steps `< j` only. -/
def claim_high_bands_deleted_Aw (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (ω : Fin N → Bool)
    (j l : ℕ) (c4 : ℝ) (x : ℤ) (M : ℕ) (u' : Fin ct.H → ℕ) (t t' : Fin N → ℕ) : ℝ :=
  (ct.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range ct.Y, claim_high_bands_deleted_mk ct l c4
    (ct.zc s x M u' t t' (claim_high_bands_deleted_wcut ω j) + (ct.Q : ℤ) * y)

/-- the stage-`j` marked mass of copy `ω`. -/
def claim_high_bands_deleted_Qw (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (ω : Fin N → Bool)
    (j l : ℕ) (c4 : ℝ) : ℝ :=
  ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
    ∑ t' ∈ ct.tbox s, claim_high_bands_deleted_lawK ct s j x M u t t' *
      claim_high_bands_deleted_Aw ct s ω j l c4 x M u t t'

/-- union over copies and the swap `u ↔ u'` (as in `mono`). -/
theorem claim_high_bands_deleted_sum6 {α β γ' δ ε : Type*} (A : Finset α) (B : Finset β)
    (C : Finset γ') (D : Finset δ) (E : Finset ε) (f : α → β → γ' → δ → δ → ε → ℝ) :
    ∑ x ∈ A, ∑ M ∈ B, ∑ u ∈ C, ∑ t ∈ D, ∑ t' ∈ D, ∑ ω ∈ E, f x M u t t' ω =
      ∑ ω ∈ E, ∑ x ∈ A, ∑ M ∈ B, ∑ u ∈ C, ∑ t ∈ D, ∑ t' ∈ D, f x M u t t' ω := by
  calc _ = ∑ x ∈ A, ∑ M ∈ B, ∑ u ∈ C, ∑ t ∈ D, ∑ ω ∈ E, ∑ t' ∈ D, f x M u t t' ω :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl
          fun u _ => Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ x ∈ A, ∑ M ∈ B, ∑ u ∈ C, ∑ ω ∈ E, ∑ t ∈ D, ∑ t' ∈ D, f x M u t t' ω :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl
          fun u _ => Finset.sum_comm
    _ = ∑ x ∈ A, ∑ M ∈ B, ∑ ω ∈ E, ∑ u ∈ C, ∑ t ∈ D, ∑ t' ∈ D, f x M u t t' ω :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => Finset.sum_comm
    _ = ∑ x ∈ A, ∑ ω ∈ E, ∑ M ∈ B, ∑ u ∈ C, ∑ t ∈ D, ∑ t' ∈ D, f x M u t t' ω :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem claim_high_bands_deleted_gb_union (ct : Ctx) (hZ : 0 ≤ ct.Z 1) (hR : ∀ h, 1 ≤ ct.R h)
    (hY : 1 ≤ ct.Y) {N : ℕ} (s : Sched ct.H N) (hINT : claim_high_bands_deleted_INT ct s)
    (k : Fin N) (c4 : ℝ) :
    ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
      ∑ t' ∈ ct.tbox s, claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        claim_high_bands_deleted_mfrac ct s k c4 x M u t t'
    ≤ ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        claim_high_bands_deleted_Qw ct s ω ((k : ℕ) + 1) (s.lo k) c4 := by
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
      claim_high_bands_deleted_mk ct (s.lo k) c4 (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y) with hg
  have hP := claim_high_bands_deleted_Pc_pos ct hR (s.band k)
  have hYr : (0 : ℝ) < ct.Y := by exact_mod_cast hY
  -- pointwise union bound
  have hpt : ∀ x M u t t', claim_high_bands_deleted_mfrac ct s k c4 x M u t t' ≤
      ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        (claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          ∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, g ω x M t t' u' := by
    intro x M u t t'
    unfold claim_high_bands_deleted_mfrac
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (mul_pos hP hYr).le)
    set S := claim_high_bands_deleted_T ct (s.band k) u ×ˢ Finset.range ct.Y with hS
    have hsub : S.filter (fun p => ∃ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        claim_high_bands_deleted_acts ct s k ω ∧
          dist1 (((ct.P.eval (ct.zc s x M p.1 t t' ω + (ct.Q : ℤ) * p.2) : ℤ) : ℝ) /
            (ct.b : ℝ) ^ (s.lo k)) ≤ ct.Xr ^ (-c4)) ⊆
        (claim_high_bands_deleted_Om (N := N) (k : ℕ)).biUnion (fun ω => S.filter (fun p =>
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
        ∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, g ω x M t t' u' := by
      intro ω
      rw [hg, hS]
      simp only []
      rw [← Finset.sum_product' (f := fun (u' : Fin ct.H → ℕ) (y : ℕ) =>
        claim_high_bands_deleted_mk ct (s.lo k) c4 (ct.zc s x M u' t t' ω + (ct.Q : ℤ) * y))]
      unfold claim_high_bands_deleted_mk
      rw [Finset.sum_boole]
      rfl
    calc _ ≤ ((∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ), (S.filter (fun p =>
          dist1 (((ct.P.eval (ct.zc s x M p.1 t t' ω + (ct.Q : ℤ) * p.2) : ℤ) : ℝ) /
            (ct.b : ℝ) ^ (s.lo k)) ≤ ct.Xr ^ (-c4))).card : ℕ) : ℝ) := by exact_mod_cast h1
      _ = _ := by push_cast; exact Finset.sum_congr rfl fun ω _ => h2 ω
  -- multiply by the law and sum
  have hL0 : ∀ x M u t t', 0 ≤ claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' :=
    fun x M u t t' => claim_high_bands_deleted_lawK_nonneg ct hZ s _ x M u t t'
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun u _ =>
    Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun t' _ =>
      mul_le_mul_of_nonneg_left (hpt x M u t t') (hL0 x M u t t')).trans (le_of_eq ?_)
  have hdist : ∀ x M u t t', claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
      ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        (claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          ∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, g ω x M t t' u' =
      ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        ((claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          ∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, g ω x M t t' u') :=
    fun x M u t t' => Finset.mul_sum _ _ _
  simp only [hdist]
  rw [claim_high_bands_deleted_sum6]
  refine Finset.sum_congr rfl fun ω hω => ?_
  unfold claim_high_bands_deleted_Qw claim_high_bands_deleted_Aw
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
  have e1 : ∀ u ∈ ct.ubox, claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
      ((claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
        ∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u, g ω x M t t' u') =
      ∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u,
        (claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          (claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u' t t' * g ω x M t t' u') := by
    intro u hu
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u' hu' => ?_
    have hagree := ((claim_high_bands_deleted_T_mem ct _ u u').1 hu').2
    rw [claim_high_bands_deleted_lawK_agree ct s ((k : ℕ) + 1) (s.band k) hband x M u u' hagree t t']
    ring
  rw [Finset.sum_congr rfl e1]
  have hswap : ∑ u ∈ ct.ubox, ∑ u' ∈ claim_high_bands_deleted_T ct (s.band k) u,
        (claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          (claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u' t t' * g ω x M t t' u')
      = ∑ u' ∈ ct.ubox, ∑ u ∈ claim_high_bands_deleted_T ct (s.band k) u',
        (claim_high_bands_deleted_Pc ct (s.band k) * ct.Y)⁻¹ *
          (claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u' t t' * g ω x M t t' u') := by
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


theorem claim_high_bands_deleted_zc_cut (ct : Ctx) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (u : Fin ct.H → ℕ) (ω : Fin N → Bool) (j : Fin N) (t t' : Fin N → ℕ) (a b : ℕ) :
    ct.zc s x M u (Function.update t j a) (Function.update t' j b)
        (claim_high_bands_deleted_wcut ω ((j : ℕ) + 1)) =
      ct.zc s x M u t t' (claim_high_bands_deleted_wcut ω j) +
        (if ω j then ct.q (s.band j) M * ((a : ℤ) - b) else 0) := by
  unfold Ctx.zc
  have e1 := (Finset.add_sum_erase Finset.univ (fun i : Fin N =>
      if claim_high_bands_deleted_wcut ω ((j : ℕ) + 1) i then ct.q (s.band i) M *
        (((Function.update t j a i : ℕ) : ℤ) - ((Function.update t' j b i : ℕ) : ℤ)) else 0)
      (Finset.mem_univ j)).symm
  have e2 := (Finset.add_sum_erase Finset.univ (fun i : Fin N =>
      if claim_high_bands_deleted_wcut ω j i then ct.q (s.band i) M *
        (((t i : ℕ) : ℤ) - ((t' i : ℕ) : ℤ)) else 0)
      (Finset.mem_univ j)).symm
  have e3 : ∑ i ∈ Finset.univ.erase j, (if claim_high_bands_deleted_wcut ω ((j : ℕ) + 1) i then
        ct.q (s.band i) M * (((Function.update t j a i : ℕ) : ℤ) -
          ((Function.update t' j b i : ℕ) : ℤ)) else 0)
      = ∑ i ∈ Finset.univ.erase j, (if claim_high_bands_deleted_wcut ω j i then ct.q (s.band i) M *
        (((t i : ℕ) : ℤ) - ((t' i : ℕ) : ℤ)) else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne := Finset.ne_of_mem_erase hi
    have hne' : (i : ℕ) ≠ j := fun e => hne (Fin.ext e)
    have hw : claim_high_bands_deleted_wcut ω ((j : ℕ) + 1) i = claim_high_bands_deleted_wcut ω j i := by
      unfold claim_high_bands_deleted_wcut
      have : ((i : ℕ) < (j : ℕ) + 1) ↔ ((i : ℕ) < j) := by omega
      simp only [this]
    rw [hw, Function.update_of_ne hne, Function.update_of_ne hne]
  rw [e1, e2, e3]
  have hwj : claim_high_bands_deleted_wcut ω ((j : ℕ) + 1) j = ω j := by
    unfold claim_high_bands_deleted_wcut; simp
  have hwj' : claim_high_bands_deleted_wcut ω j j = false := by
    unfold claim_high_bands_deleted_wcut; simp
  rw [hwj, hwj', Function.update_self, Function.update_self]
  simp only [Bool.false_eq_true, if_false, zero_add]
  ring

/-- a `[0,1]`-valued sequence: translating by `Δ` changes its sum over `[0, R)` by `≤ 2|Δ|`. -/
theorem claim_high_bands_deleted_shift_real (R : ℕ) (g : ℤ → ℝ) (hg0 : ∀ n, 0 ≤ g n)
    (hg1 : ∀ n, g n ≤ 1) (Δ : ℤ) :
    ∑ v ∈ Finset.range R, g ((v : ℤ) + Δ) ≤ ∑ v ∈ Finset.range R, g (v : ℤ) + 2 * |(Δ : ℝ)| := by
  have hnorm : ∀ f : ℤ → ℝ, (∀ n, 0 ≤ f n) → (∀ n, f n ≤ 1) → ∀ n, ‖((f n : ℝ) : ℂ)‖ ≤ 1 := by
    intro f h0 h1 n; rw [Complex.norm_real, Real.norm_of_nonneg (h0 n)]; exact h1 n
  rcases le_or_gt 0 Δ with hΔ | hΔ
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hΔ
    have h := claim_high_bands_deleted_shiftR R (fun z => ((g z : ℝ) : ℂ)) (hnorm g hg0 hg1) n
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h
    have := (abs_le.1 h).2
    push_cast at this ⊢
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    linarith
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, Δ = -(n : ℤ) := ⟨(-Δ).toNat, by omega⟩
    set g' : ℤ → ℝ := fun z => g (z + Δ) with hg'
    have h := claim_high_bands_deleted_shiftR R (fun z => ((g' z : ℝ) : ℂ))
      (hnorm g' (fun z => hg0 _) (fun z => hg1 _)) n
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h
    have := (abs_le.1 h).1
    have e : ∀ v : ℕ, g' ((v : ℤ) + n) = g (v : ℤ) := by
      intro v; simp only [hg', hn]; congr 1; ring
    simp only [e] at this
    have habs : |(Δ : ℝ)| = n := by rw [hn]; push_cast; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [habs]
    simp only [hg'] at this
    linarith

/-- absorbing a shift `Δ` of the position into the uniform coordinate `b`, against weights that
do not read that coordinate. -/
theorem claim_high_bands_deleted_absorb (ct : Ctx) (bb : Fin ct.H) (hRb : 1 ≤ ct.R bb)
    (c : (Fin ct.H → ℕ) → ℝ)
    (hc0 : ∀ u, 0 ≤ c u) (hcb : ∀ u v, (∀ i, i ≠ bb → u i = v i) → c u = c v)
    (F : (Fin ct.H → ℕ) → ℤ → ℝ) (hF0 : ∀ u n, 0 ≤ F u n) (hF1 : ∀ u n, F u n ≤ 1)
    (hFb : ∀ w (v : ℕ) n, w bb = 0 → F (Function.update w bb v) n = F w (n + v)) (Δ : ℤ) :
    ∑ u ∈ ct.ubox, c u * F u Δ ≤ ∑ u ∈ ct.ubox, c u * F u 0 +
      2 * |(Δ : ℝ)| / ct.R bb * ∑ u ∈ ct.ubox, c u := by
  set S : Fin ct.H → Finset ℕ := fun h => Finset.range (ct.R h) with hS
  have hub : ct.ubox = Fintype.piFinset S := rfl
  set W0 := Fintype.piFinset (Function.update S bb {0}) with hW0
  have hw0 : ∀ w ∈ W0, w bb = 0 := by
    intro w hw; have := (Fintype.mem_piFinset.1 hw) bb; simpa using this
  have hcw : ∀ w (v : ℕ), c (Function.update w bb v) = c w := by
    intro w v; apply hcb; intro i hi; rw [Function.update_of_ne hi]
  rw [hub, claim_high_bands_deleted_decomp S bb, claim_high_bands_deleted_decomp S bb,
    claim_high_bands_deleted_decomp S bb]
  have hSb : S bb = Finset.range (ct.R bb) := rfl
  rw [hSb]
  have h1 : ∀ w ∈ W0, ∑ v ∈ Finset.range (ct.R bb), c (Function.update w bb v) *
      F (Function.update w bb v) Δ ≤ ∑ v ∈ Finset.range (ct.R bb), c (Function.update w bb v) *
      F (Function.update w bb v) 0 + 2 * |(Δ : ℝ)| * c w := by
    intro w hw
    simp only [hcw, hFb w _ _ (hw0 w hw), ← Finset.mul_sum]
    have := claim_high_bands_deleted_shift_real (ct.R bb) (F w) (hF0 w) (hF1 w) Δ
    have e1 : ∑ v ∈ Finset.range (ct.R bb), F w (Δ + (v : ℤ)) =
        ∑ v ∈ Finset.range (ct.R bb), F w ((v : ℤ) + Δ) :=
      Finset.sum_congr rfl fun v _ => by rw [add_comm]
    have e2 : ∑ v ∈ Finset.range (ct.R bb), F w (0 + (v : ℤ)) =
        ∑ v ∈ Finset.range (ct.R bb), F w (v : ℤ) :=
      Finset.sum_congr rfl fun v _ => by rw [zero_add]
    rw [e1, e2]
    nlinarith [hc0 w]
  have h2 : ∀ w ∈ W0, ∑ v ∈ Finset.range (ct.R bb), c (Function.update w bb v) = ct.R bb * c w := by
    intro w _
    simp only [hcw, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc _ ≤ ∑ w ∈ W0, (∑ v ∈ Finset.range (ct.R bb), c (Function.update w bb v) *
        F (Function.update w bb v) 0 + 2 * |(Δ : ℝ)| * c w) := Finset.sum_le_sum h1
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_congr rfl h2]
        congr 1
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        have h : (0 : ℝ) < ct.R bb := by exact_mod_cast hRb
        field_simp

/-- one backward absorption step: the shift of step `j` moves into the uniform coordinate of its
band (cost `≤ 2G/R` against the stage mass `≤ 2`). -/
theorem claim_high_bands_deleted_sum3 {α β γ' : Type*} (A : Finset α) (B : Finset β)
    (C : Finset γ') (f : α → β → γ' → ℝ) :
    ∑ u ∈ A, ∑ t ∈ B, ∑ t' ∈ C, f u t t' = ∑ t ∈ B, ∑ t' ∈ C, ∑ u ∈ A, f u t t' := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_comm

theorem claim_high_bands_deleted_cornerPos_agree (ct : Ctx) {N : ℕ} (s : Sched ct.H N)
    (j : Fin N) (x : ℤ) (M : ℕ) (u v : Fin ct.H → ℕ)
    (huv : ∀ h : Fin ct.H, h < s.band j → v h = u h) (t t' : Fin N → ℕ) :
    ct.cornerPos s x M v t t' j = ct.cornerPos s x M u t t' j := by
  have hsum : (∑ h : Fin ct.H, (if h < s.band j then ct.q h M * (v h : ℤ) else 0))
      = ∑ h : Fin ct.H, (if h < s.band j then ct.q h M * (u h : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun h _ => ?_
    split_ifs with hh
    · rw [huv h hh]
    · rfl
  unfold Ctx.cornerPos
  rw [hsum]

theorem claim_high_bands_deleted_gb_step (ct : Ctx) (hZ : 0 ≤ ct.Z 1) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y)
    (hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M ≤ 2) {N : ℕ}
    (s : Sched ct.H N) (hOK : ct.SchedOK s) (hINT : claim_high_bands_deleted_INT ct s)
    (ω : Fin N → Bool) (j : Fin N) (l : ℕ) (c4 : ℝ) :
    claim_high_bands_deleted_Qw ct s ω ((j : ℕ) + 1) l c4 ≤
      claim_high_bands_deleted_Qw ct s ω j l c4 + 4 * ((ct.G (s.band j) : ℝ) / ct.R (s.band j)) := by
  set bb : Fin ct.H := s.band j with hbb
  have hsort := hINT.1
  have hband : ∀ i : Fin N, (i : ℕ) < (j : ℕ) → (s.band i : ℕ) ≤ (bb : ℕ) := by
    intro i hi; exact hsort i j (Fin.le_def.2 hi.le)
  set F : ℤ → ℕ → (Fin N → ℕ) → (Fin N → ℕ) → (Fin ct.H → ℕ) → ℤ → ℝ :=
    fun x M t t' u n => (ct.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range ct.Y, claim_high_bands_deleted_mk ct l c4
      (ct.zc s x M u t t' (claim_high_bands_deleted_wcut ω j) + ct.q bb M * n + (ct.Q : ℤ) * y)
    with hF
  have hmk0 : ∀ n, 0 ≤ claim_high_bands_deleted_mk ct l c4 n := by
    intro n; unfold claim_high_bands_deleted_mk; split_ifs <;> norm_num
  have hmk1 : ∀ n, claim_high_bands_deleted_mk ct l c4 n ≤ 1 := by
    intro n; unfold claim_high_bands_deleted_mk; split_ifs <;> norm_num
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
  have hAj : ∀ x M u t t', claim_high_bands_deleted_Aw ct s ω j l c4 x M u t t' = F x M t t' u 0 := by
    intro x M u t t'
    simp only [hF, claim_high_bands_deleted_Aw, mul_zero, add_zero]
  have hAj1 : ∀ x M u t t' (a b : ℕ), claim_high_bands_deleted_Aw ct s ω ((j : ℕ) + 1) l c4 x M u
      (Function.update t j a) (Function.update t' j b) =
      if ω j then F x M t t' u ((a : ℤ) - b) else F x M t t' u 0 := by
    intro x M u t t' a b
    unfold claim_high_bands_deleted_Aw
    rw [claim_high_bands_deleted_zc_cut]
    split_ifs with hω
    · rfl
    · simp only [hF, mul_zero, add_zero]
  have hDsum : ∀ x M u t t', ∑ a ∈ Finset.range (ct.G bb),
      claim_high_bands_deleted_D ct s j x M u t t' a = 1 := fun x M u t t' =>
    claim_high_bands_deleted_dlaw_sum ct hG _ _ _ _
  have hD0 : ∀ x M u t t' a, 0 ≤ claim_high_bands_deleted_D ct s j x M u t t' a :=
    fun x M u t t' a => claim_high_bands_deleted_dlaw_nonneg _ _ _ _ _ _
  -- per `(x, M)`
  have hxM : ∀ x M, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      claim_high_bands_deleted_lawK ct s ((j : ℕ) + 1) x M u t t' *
        claim_high_bands_deleted_Aw ct s ω ((j : ℕ) + 1) l c4 x M u t t' ≤
      ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
        claim_high_bands_deleted_lawK ct s j x M u t t' *
          claim_high_bands_deleted_Aw ct s ω j l c4 x M u t t' +
      2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
        claim_high_bands_deleted_lawK ct s j x M u t t' := by
    intro x M
    have hre : ∀ u, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
        claim_high_bands_deleted_lawK ct s ((j : ℕ) + 1) x M u t t' *
          claim_high_bands_deleted_Aw ct s ω ((j : ℕ) + 1) l c4 x M u t t' =
        ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s, claim_high_bands_deleted_lawK ct s j x M u t t' *
          ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            claim_high_bands_deleted_D ct s j x M u t t' a *
              claim_high_bands_deleted_D ct s j x M u t t' b *
                (if ω j then F x M t t' u ((a : ℤ) - b) else F x M t t' u 0) := by
      intro u
      rw [claim_high_bands_deleted_reindex ct hG s hOK hsort j x M u]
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
      have hL0 : ∀ u t t', 0 ≤ claim_high_bands_deleted_lawK ct s j x M u t t' :=
        fun u t t' => claim_high_bands_deleted_lawK_nonneg ct hZ s j x M u t t'
      have key : ∀ t ∈ ct.tbox s, ∀ t' ∈ ct.tbox s, ∑ u ∈ ct.ubox,
          claim_high_bands_deleted_lawK ct s j x M u t t' *
            ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              claim_high_bands_deleted_D ct s j x M u t t' a *
                claim_high_bands_deleted_D ct s j x M u t t' b * F x M t t' u ((a : ℤ) - b)
          ≤ ∑ u ∈ ct.ubox, claim_high_bands_deleted_lawK ct s j x M u t t' * F x M t t' u 0 +
            2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, claim_high_bands_deleted_lawK ct s j x M u t t' := by
        intro t _ t' _
        set c : ℕ → ℕ → (Fin ct.H → ℕ) → ℝ := fun a b u =>
          claim_high_bands_deleted_lawK ct s j x M u t t' *
            (claim_high_bands_deleted_D ct s j x M u t t' a * claim_high_bands_deleted_D ct s j x M u t t' b)
          with hc
        have hcb : ∀ a b u v, (∀ i, i ≠ bb → u i = v i) → c a b u = c a b v := by
          intro a b u v huv
          have hagree : ∀ h : Fin ct.H, (h : ℕ) < (bb : ℕ) → v h = u h :=
            fun h hh => (huv h (fun e => by rw [e] at hh; exact lt_irrefl _ hh)).symm
          simp only [hc, claim_high_bands_deleted_D]
          rw [claim_high_bands_deleted_lawK_agree ct s j bb hband x M u v hagree t t',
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
        have e1 : ∑ u ∈ ct.ubox, claim_high_bands_deleted_lawK ct s j x M u t t' *
            ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              claim_high_bands_deleted_D ct s j x M u t t' a *
                claim_high_bands_deleted_D ct s j x M u t t' b * F x M t t' u ((a : ℤ) - b) =
            ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              ∑ u ∈ ct.ubox, c a b u * F x M t t' u ((a : ℤ) - b) := by
          simp only [Finset.mul_sum]
          rw [claim_high_bands_deleted_sum3]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun u _ => ?_
          simp only [hc]; ring
        have hDD : ∀ u, ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            claim_high_bands_deleted_D ct s j x M u t t' a *
              claim_high_bands_deleted_D ct s j x M u t t' b = 1 := by
          intro u
          rw [← Finset.sum_mul_sum, hDsum]; norm_num
        have e2 : ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            ∑ u ∈ ct.ubox, c a b u * F x M t t' u 0 =
            ∑ u ∈ ct.ubox, claim_high_bands_deleted_lawK ct s j x M u t t' * F x M t t' u 0 := by
          rw [← claim_high_bands_deleted_sum3]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [hc]
          have := hDD u
          calc _ = claim_high_bands_deleted_lawK ct s j x M u t t' * F x M t t' u 0 *
                ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
                  claim_high_bands_deleted_D ct s j x M u t t' a *
                    claim_high_bands_deleted_D ct s j x M u t t' b := by
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                ring
            _ = _ := by rw [this, mul_one]
        have e3 : ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            ∑ u ∈ ct.ubox, c a b u = ∑ u ∈ ct.ubox, claim_high_bands_deleted_lawK ct s j x M u t t' := by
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
            (∑ u ∈ ct.ubox, claim_high_bands_deleted_lawK ct s j x M u t t' * F x M t t' u 0 +
              2 * ((ct.G bb : ℝ) / ct.R bb) *
                ∑ u ∈ ct.ubox, claim_high_bands_deleted_lawK ct s j x M u t t') :=
            Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun t' ht' => key t ht t' ht'
        _ = _ := by
            have s1 := claim_high_bands_deleted_sum3 ct.ubox (ct.tbox s) (ct.tbox s)
              (fun u t t' => claim_high_bands_deleted_lawK ct s j x M u t t' * F x M t t' u 0)
            have s2 := claim_high_bands_deleted_sum3 ct.ubox (ct.tbox s) (ct.tbox s)
              (fun u t t' => claim_high_bands_deleted_lawK ct s j x M u t t')
            simp only [hAj]
            rw [s1, s2]
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
    · have hωf : ω j = false := by simpa using hω
      simp only [hωf, Bool.false_eq_true, if_false]
      have hsame : ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          claim_high_bands_deleted_lawK ct s j x M u t t' *
            ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
              claim_high_bands_deleted_D ct s j x M u t t' a *
                claim_high_bands_deleted_D ct s j x M u t t' b * F x M t t' u 0 =
          ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
            claim_high_bands_deleted_lawK ct s j x M u t t' *
              claim_high_bands_deleted_Aw ct s ω j l c4 x M u t t' := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ =>
          Finset.sum_congr rfl fun t' _ => ?_
        rw [hAj]
        congr 1
        have hDD : ∑ a ∈ Finset.range (ct.G bb), ∑ b ∈ Finset.range (ct.G bb),
            claim_high_bands_deleted_D ct s j x M u t t' a *
              claim_high_bands_deleted_D ct s j x M u t t' b = 1 := by
          rw [← Finset.sum_mul_sum, hDsum]; norm_num
        simp only [← Finset.sum_mul]
        rw [hDD, one_mul]
      rw [hsame]
      have : 0 ≤ ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          claim_high_bands_deleted_lawK ct s j x M u t t' :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
          claim_high_bands_deleted_lawK_nonneg ct hZ s j x M u t t'
      nlinarith
  -- sum over `(x, M)`
  have hmass := claim_high_bands_deleted_mass_le ct hZ hR hG hjw s hOK hsort j j.2.le
  unfold claim_high_bands_deleted_Qw
  calc _ ≤ ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset,
        (∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          claim_high_bands_deleted_lawK ct s j x M u t t' *
            claim_high_bands_deleted_Aw ct s ω j l c4 x M u t t' +
        2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
          claim_high_bands_deleted_lawK ct s j x M u t t') :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun M _ => hxM x M
    _ = (∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset,
          ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
            claim_high_bands_deleted_lawK ct s j x M u t t' *
              claim_high_bands_deleted_Aw ct s ω j l c4 x M u t t') +
        2 * ((ct.G bb : ℝ) / ct.R bb) * ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn),
          ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
            claim_high_bands_deleted_lawK ct s j x M u t t' := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by
        have hGR0 : (0 : ℝ) ≤ 2 * ((ct.G bb : ℝ) / ct.R bb) := by positivity
        have := mul_le_mul_of_nonneg_left hmass hGR0
        linarith


/-- the stage-`0` marked mass is the model-law marked mass (restricted to `x ∈ [X, 2X)`). -/
theorem claim_high_bands_deleted_lawK0_sum (ct : Ctx) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (s : Sched ct.H N) (x : ℤ) (M : ℕ)
    (c : (Fin ct.H → ℕ) → ℝ) :
    ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s, ∑ t' ∈ ct.tbox s,
      claim_high_bands_deleted_lawK ct s 0 x M u t t' * c u =
        ct.jw x M * ((∏ h : Fin ct.H, (ct.R h : ℝ))⁻¹ * ∑ u ∈ ct.ubox, c u) := by
  have h0t : (0 : Fin N → ℕ) ∈ ct.tbox s := by
    unfold Ctx.tbox; rw [Fintype.mem_piFinset]; intro i
    simp only [Pi.zero_apply, Finset.mem_range]; exact hG _
  simp only [claim_high_bands_deleted_lawK0]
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
      ct.jw x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * (if t = 0 ∧ t' = 0 then (1 : ℝ) else 0) * c u
      = ct.jw x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * c u := by
    intro u
    rw [← hts (ct.jw x M * (∏ h : Fin ct.H, ((ct.R h : ℝ))⁻¹) * c u)]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    ring
  rw [Finset.sum_congr rfl fun u _ => e u, ← Finset.mul_sum, Finset.prod_inv_distrib]
  ring

theorem claim_high_bands_deleted_gb_zero (ct : Ctx) (hZ : 0 ≤ ct.Z 1) (hR : ∀ h, 1 ≤ ct.R h)
    (hG : ∀ h, 1 ≤ ct.G h) {N : ℕ} (s : Sched ct.H N) (ω : Fin N → Bool) (l : ℕ) (c4 : ℝ) :
    claim_high_bands_deleted_Qw ct s ω 0 l c4 ≤
      ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l)
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) := by
  unfold claim_high_bands_deleted_Qw
  have hcut : claim_high_bands_deleted_wcut ω 0 = fun _ => false := by
    funext i; unfold claim_high_bands_deleted_wcut; simp
  have hA : ∀ x M u t t', claim_high_bands_deleted_Aw ct s ω 0 l c4 x M u t t' =
      (ct.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range ct.Y, claim_high_bands_deleted_mk ct l c4 (ct.pos x M u y) := by
    intro x M u t t'
    unfold claim_high_bands_deleted_Aw
    rw [hcut]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold Ctx.zc Ctx.pos
    simp
  simp only [hA]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ =>
    claim_high_bands_deleted_lawK0_sum ct hR hG s x M _]
  rw [show (2 * (ct.Xn : ℤ)) = ((2 * ct.Xn : ℕ) : ℤ) by push_cast; ring,
    claim_high_bands_deleted_Ico_cast]
  have hcard : ∀ (x : ℤ) (M : ℕ), (∏ h : Fin ct.H, (ct.R h : ℝ))⁻¹ * ∑ u ∈ ct.ubox,
      (ct.Y : ℝ)⁻¹ * ∑ y ∈ Finset.range ct.Y, claim_high_bands_deleted_mk ct l c4 (ct.pos x M u y) =
      (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l)
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) := by
    intro x M
    rw [← Finset.mul_sum]
    have : ∑ u ∈ ct.ubox, ∑ y ∈ Finset.range ct.Y, claim_high_bands_deleted_mk ct l c4 (ct.pos x M u y)
        = (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l)
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) := by
      rw [← Finset.sum_product' (f := fun u y => claim_high_bands_deleted_mk ct l c4 (ct.pos x M u y))]
      unfold claim_high_bands_deleted_mk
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
      (claim_high_bands_deleted_jw_nonneg ct hZ _ _) (div_nonneg (Nat.cast_nonneg _) hden)


/-- §6 ¶6 ("integrate the last coordinate first, then work backwards"): the marked mass in the
stage-`(k+1)` law is at most `2^N` (copies `ω`) times the marked mass of the model law (`x, M`
from `W/Z`, `u, y` uniform, no draws) at the lower edge `lo_k`, plus `O(N ∑_h G_h/R_h)`.
For each copy, the draw shifts are absorbed from the last step backwards into the uniform
coordinate of their band (cost `≤ 2 G_h/R_h` per shift against the stage mass `≤ 2`); the laws of
the remaining steps do not read that coordinate, and the absorbed draws then integrate out. -/
theorem claim_high_bands_deleted_guard_backward (ct : Ctx) (hZ : 0 ≤ ct.Z 1)
    (hR : ∀ h, 1 ≤ ct.R h) (hG : ∀ h, 1 ≤ ct.G h) (hY : 1 ≤ ct.Y)
    (hjw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M ≤ 2) {N : ℕ}
    (s : Sched ct.H N) (hOK : ct.SchedOK s) (hINT : claim_high_bands_deleted_INT ct s)
    (k : Fin N) (c4 : ℝ) :
    ∑ x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn), ∑ M ∈ ct.Mset, ∑ u ∈ ct.ubox, ∑ t ∈ ct.tbox s,
      ∑ t' ∈ ct.tbox s, claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        claim_high_bands_deleted_mfrac ct s k c4 x M u t t'
    ≤ 2 ^ N * (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ (s.lo k))
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y)
        + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) := by
  have hstepw : ∀ ω, ∀ j ≤ N, claim_high_bands_deleted_Qw ct s ω j (s.lo k) c4 ≤
      claim_high_bands_deleted_Qw ct s ω 0 (s.lo k) c4 + 4 * j * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by
    intro ω j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := claim_high_bands_deleted_gb_step ct hZ hR hG hY hjw s hOK hINT ω ⟨j, hj⟩ (s.lo k) c4
      have h2 := ih (by omega)
      have h3 : (ct.G (s.band ⟨j, hj⟩) : ℝ) / ct.R (s.band ⟨j, hj⟩) ≤
          ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h :=
        Finset.single_le_sum (f := fun h : Fin ct.H => (ct.G h : ℝ) / ct.R h)
          (fun h _ => by positivity) (Finset.mem_univ _)
      push_cast
      simp only [] at h1
      linarith
  have hsum0 : 0 ≤ ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by positivity
  set Gd := ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M *
          (((ct.ubox ×ˢ Finset.range ct.Y).filter (fun uy =>
            dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ (s.lo k))
              ≤ ((ct.b : ℝ) ^ ct.ν) ^ (-c4))).card : ℝ) /
            ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) with hGd
  have hone : ∀ ω, claim_high_bands_deleted_Qw ct s ω ((k : ℕ) + 1) (s.lo k) c4 ≤
      Gd + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h := by
    intro ω
    have h1 := hstepw ω ((k : ℕ) + 1) (by omega)
    have h2 := claim_high_bands_deleted_gb_zero ct hZ hR hG s ω (s.lo k) c4
    have hk : ((k : ℕ) + 1 : ℝ) ≤ N := by exact_mod_cast k.2
    push_cast at h1
    nlinarith
  refine (claim_high_bands_deleted_gb_union ct hZ hR hY s hINT k c4).trans ?_
  calc _ ≤ ∑ ω ∈ claim_high_bands_deleted_Om (N := N) (k : ℕ),
        (Gd + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) := Finset.sum_le_sum fun ω _ => hone ω
    _ = (claim_high_bands_deleted_Om (N := N) (k : ℕ)).card *
        (Gd + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ N * (Gd + 8 * N * ∑ h : Fin ct.H, (ct.G h : ℝ) / ct.R h) := by
        apply mul_le_mul_of_nonneg_right _ ?_
        · have := Finset.card_le_univ (claim_high_bands_deleted_Om (N := N) (k : ℕ))
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
          exact_mod_cast this
        · have hGd0 : 0 ≤ Gd := by
            rw [hGd]
            exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ =>
              div_nonneg (mul_nonneg (claim_high_bands_deleted_jw_nonneg ct hZ _ _)
                (Nat.cast_nonneg _)) (by positivity)
          positivity


theorem claim_high_bands_deleted_mfacts (b : ℕ) (P : ℤ[X]) :
    Regime b P (fun pr => 1 ≤ pr.m ∧ lam P.natDegree ≤ pr.a0 ∧ pr.a0 ≤ 2 * lam P.natDegree) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  exact ⟨0, fun k _ _ => ⟨1, one_pos, fun η1 _ _ => ⟨1, one_pos, fun χ _ _ => ⟨hE.1, ha1, ha2⟩⟩⟩⟩

/-- §6 ¶3 and ¶6 (guards at every path): the marked mass in the stage law is power-small, for every
sufficiently small `c4` (`guard_backward`, `claim_guard` at the lower edge `lo_k ≥ 1.79ν`,
`ratio`). -/
theorem claim_high_bands_deleted_guard_stage (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X])
    (hd : 3 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 →
      c4 < c40 → ∀ Nmax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, (cts ν).SchedOK s →
        claim_high_bands_deleted_INT (cts ν) s → ∀ k : Fin N,
          ∑ x ∈ Finset.Ico ((cts ν).Xn : ℤ) (2 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
            ∑ u ∈ (cts ν).ubox, ∑ t ∈ (cts ν).tbox s, ∑ t' ∈ (cts ν).tbox s,
              claim_high_bands_deleted_lawK (cts ν) s ((k : ℕ) + 1) x M u t t' *
                claim_high_bands_deleted_mfrac (cts ν) s k c4 x M u t t'
            ≤ C * ((b : ℝ) ^ ν) ^ (-c))) := by
  have H := regime_and (claim_guard b hb P hd hlead)
    (regime_and (claim_high_bands_deleted_ratio b hb P hd hlead)
      (regime_and (claim_high_bands_deleted_params b P hd)
        (regime_and (claim_high_bands_deleted_basics b hb P hd hlead 0)
          (claim_high_bands_deleted_mfacts b P))))
  refine regime_mono b P H ?_
  intro pr ⟨hGd, hRa, ⟨hη0, hηΔ, hχ0, hχ1⟩, hBa, hm1, _, _⟩ ν1 bands hbands
  obtain ⟨c40, hc40, hgd⟩ := hGd ν1 bands hbands
  refine ⟨c40, hc40, fun c4 hc4 hc4' Nmax => ?_⟩
  obtain ⟨c, hc, C, hC, ν2, hg⟩ := hgd c4 hc4 hc4'
  obtain ⟨Cr, hCr, cr, hcr, ν3, hr⟩ := hRa ν1 bands hbands
  obtain ⟨νB, hB⟩ := hBa ν1 bands hbands
  obtain ⟨Hmax, hHmax⟩ := claim_high_bands_deleted_Hbound P hd pr hm1 ν1 bands hbands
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
  have hback := claim_high_bands_deleted_guard_backward ct hZ hR hG hY hjw s hOK hINT k c4
  -- the guard at `lo_k`
  have hlo1 : (1.79 : ℝ) * ν ≤ s.lo k := by
    have h1 := (hOK k).1
    have h2 := claim_high_bands_deleted_bot_ge P pr ν (bands ν) hBOK (s.band k) (s.band k).2
    have h3 : (0.9 : ℝ) * ν - 1 ≤ (Aex ν : ℝ) := by
      unfold Aex; have := Nat.sub_one_lt_floor ((0.9 : ℝ) * ν); linarith
    have h4 : ((2 * Aex ν : ℕ) : ℝ) ≤ s.lo k := by exact_mod_cast h2.trans h1
    push_cast at h4
    have h5 : (200 : ℝ) ≤ ν := by exact_mod_cast hν200
    linarith
  have hlo2 : (s.lo k : ℝ) + ct.wd (ct.H - 1) ≤ P.natDegree * ν + pr.CP := by
    have h1 := (hOK k).2.2.2.1
    have h2 := (hOK k).2.2.1
    have h3 := claim_high_bands_deleted_top_le P pr ν (bands ν) hBOK (s.band k) (s.band k).2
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
  have hin : (∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M *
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
    have : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M *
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
theorem claim_high_bands_deleted_cancel (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∀ Nmax : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ c : ℝ, 0 < c ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ Rp : ℝ[X], ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s → claim_high_bands_deleted_INT (cts ν) s → ∀ k < N,
          claim_high_bands_deleted_Phi (cts ν) s (k + 1) k (claim_high_bands_deleted_hc (cts ν) s k) γ Rp
            ≤ claim_high_bands_deleted_Phi (cts ν) s (k + 1) (k + 1)
                (claim_high_bands_deleted_hc (cts ν) s k) γ Rp + C * ((b : ℝ) ^ ν) ^ (-c))) := by
  have H := regime_and (claim_high_bands_deleted_cancel_point b hb P hd hlead γ)
    (regime_and (claim_high_bands_deleted_guard_stage b hb P hd hlead)
      (claim_high_bands_deleted_basics b hb P hd hlead γ))
  refine regime_mono b P H ?_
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
  have hhc : claim_high_bands_deleted_hc (⟨b, P, pr, ν, bands ν⟩ : Ctx) s k
      = (s.band ⟨k, hk⟩ : ℕ) := by
    unfold claim_high_bands_deleted_hc; rw [dif_pos hk]
  simp only [] at hpt hgm hZ ⊢
  rw [hhc]
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  set kk : Fin N := ⟨k, hk⟩ with hkk
  unfold claim_high_bands_deleted_Phi
  have hstep : ∀ x M u t t', M ∈ ct.Mset → u ∈ ct.ubox → t ∈ ct.tbox s → t' ∈ ct.tbox s →
      claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        ‖claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) k (s.band kk) γ Rp x M u t t'‖ ≤
      claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        ‖claim_high_bands_deleted_inner ct s ((k : ℕ) + 1) ((k : ℕ) + 1) (s.band kk) γ Rp x M u t t'‖ +
      2 * (claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' *
        claim_high_bands_deleted_mfrac ct s kk c4 x M u t t') := by
    intro x M u t t' hM hu ht ht'
    have hL0 := claim_high_bands_deleted_lawK_nonneg ct hZ s ((k : ℕ) + 1) x M u t t'
    by_cases hL : claim_high_bands_deleted_lawK ct s ((k : ℕ) + 1) x M u t t' = 0
    · rw [hL]; simp
    · have := mul_le_mul_of_nonneg_left (hpt x M hM u hu t ht t' ht' hL) hL0
      linarith
  have h1 := Finset.sum_le_sum fun x (_ : x ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn)) =>
    Finset.sum_le_sum fun M (hM : M ∈ ct.Mset) => Finset.sum_le_sum fun u (hu : u ∈ ct.ubox) =>
      Finset.sum_le_sum fun t (ht : t ∈ ct.tbox s) => Finset.sum_le_sum fun t' (ht' : t' ∈ ct.tbox s) =>
        hstep x M u t t' hM hu ht ht'
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have := mul_le_mul_of_nonneg_left hgm (by norm_num : (0 : ℝ) ≤ 2)
  linarith

/-! ### §6 end: only the low digits remain -/

theorem claim_high_bands_deleted_split (b : ℕ) (hb : 2 ≤ b) (k m : ℕ) :
    (Nat.digits b m).sum = (Nat.digits b (m % b ^ k)).sum + (Nat.digits b (m / b ^ k)).sum := by
  have step : ∀ n : ℕ, (Nat.digits b n).sum = n % b + (Nat.digits b (n / b)).sum := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.digits_def' (by omega) hn, List.sum_cons]
  have single : ∀ n : ℕ, n < b → (Nat.digits b n).sum = n := by
    intro n hn
    rw [step n, Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn]; simp
  induction k generalizing m with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have hbk : 0 < b ^ k := pow_pos (by omega) k
    rw [ih m]
    have h1 := ih (m % b ^ (k + 1))
    have e1 : m % b ^ (k + 1) % b ^ k = m % b ^ k :=
      Nat.mod_mod_of_dvd m (pow_dvd_pow b (Nat.le_succ k))
    have e2 : m % b ^ (k + 1) / b ^ k = m / b ^ k % b := by
      rw [pow_succ]; exact Nat.mod_mul_right_div_self m (b ^ k) b
    rw [e1, e2, single _ (Nat.mod_lt _ (by omega))] at h1
    rw [h1, step (m / b ^ k), Nat.div_div_eq_div_mul, ← pow_succ]
    ring

theorem claim_high_bands_deleted_wordsum (b : ℕ) (hb : 2 ≤ b) (m l p : ℕ) (hlp : l ≤ p) :
    ((Nat.digits b (m / b ^ l % b ^ (p - l))).sum : ℝ)
      = (Nat.digits b (m % b ^ p)).sum - (Nat.digits b (m % b ^ l)).sum := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hlp
  have h := claim_high_bands_deleted_split b hb l (m % b ^ (l + r))
  have e1 : m % b ^ (l + r) % b ^ l = m % b ^ l := Nat.mod_mod_of_dvd m (pow_dvd_pow b hlp)
  have e2 : m % b ^ (l + r) / b ^ l = m / b ^ l % b ^ r := by
    rw [pow_add]; exact Nat.mod_mul_right_div_self m (b ^ l) (b ^ r)
  rw [e1, e2] at h
  rw [Nat.add_sub_cancel_left, h]
  push_cast; ring

theorem claim_high_bands_deleted_tile (b : ℕ) (hb : 2 ≤ b) (m L T : ℕ) (hm : m < b ^ T)
    (W : Finset (ℕ × ℕ)) (hW1 : ∀ w ∈ W, L ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ T)
    (hW2 : ∀ j, L ≤ j → j < T → ∃! w, w ∈ W ∧ w.1 ≤ j ∧ j < w.2) :
    ((Nat.digits b m).sum : ℝ) = (Nat.digits b (m % b ^ L)).sum +
      ∑ w ∈ W, ((Nat.digits b (m / b ^ w.1 % b ^ (w.2 - w.1))).sum : ℝ) := by
  set f : ℕ → ℝ := fun j => ((Nat.digits b (m % b ^ (j + 1))).sum : ℝ) - (Nat.digits b (m % b ^ j)).sum
    with hf
  have tele : ∀ l p, l ≤ p → ∑ j ∈ Finset.Ico l p, f j
      = ((Nat.digits b (m % b ^ p)).sum : ℝ) - (Nat.digits b (m % b ^ l)).sum := by
    intro l p hlp
    have key : ∀ n, ∑ k ∈ Finset.range n, f k
        = ((Nat.digits b (m % b ^ n)).sum : ℝ) - (Nat.digits b (m % b ^ 0)).sum :=
      fun n => Finset.sum_range_sub (fun j => ((Nat.digits b (m % b ^ j)).sum : ℝ)) n
    rw [Finset.sum_Ico_eq_sub _ hlp, key, key]
    ring
  have hw : ∀ w ∈ W, ((Nat.digits b (m / b ^ w.1 % b ^ (w.2 - w.1))).sum : ℝ)
      = ∑ j ∈ Finset.Ico w.1 w.2, f j := by
    intro w hwW
    rw [claim_high_bands_deleted_wordsum b hb m w.1 w.2 (hW1 w hwW).2.1.le,
      tele _ _ (hW1 w hwW).2.1.le]
  rw [Finset.sum_congr rfl hw]
  have hmT : m % b ^ T = m := Nat.mod_eq_of_lt hm
  by_cases hLT : L ≤ T
  · have hdisj : (W : Set (ℕ × ℕ)).PairwiseDisjoint (fun w => Finset.Ico w.1 w.2) := by
      intro w hwW w' hw'W hne
      refine Finset.disjoint_left.2 fun j hj hj' => hne ?_
      rw [Finset.mem_Ico] at hj hj'
      have h1 := hW1 w hwW
      obtain ⟨w0, _, hu⟩ := hW2 j (by omega) (by omega)
      rw [hu w ⟨hwW, hj.1, hj.2⟩, hu w' ⟨hw'W, hj'.1, hj'.2⟩]
    have hU : W.biUnion (fun w => Finset.Ico w.1 w.2) = Finset.Ico L T := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_Ico]
      constructor
      · rintro ⟨w, hwW, hj1, hj2⟩
        have := hW1 w hwW; omega
      · rintro ⟨hj1, hj2⟩
        obtain ⟨w, ⟨hwW, h1, h2⟩, _⟩ := hW2 j hj1 hj2
        exact ⟨w, hwW, h1, h2⟩
    rw [← Finset.sum_biUnion hdisj, hU, tele _ _ hLT, hmT]
    ring
  · have hWe : W = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro w hwW; have := hW1 w hwW; omega
    have hmL : m % b ^ L = m :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hWe, Finset.sum_empty, hmL, add_zero]

theorem claim_high_bands_deleted_sb_tile (b : ℕ) (hb : 2 ≤ b) (A : ℤ) (h0 : 0 ≤ A) (L T : ℕ)
    (hA : A < (b : ℤ) ^ T) (W : Finset (ℕ × ℕ)) (hW1 : ∀ w ∈ W, L ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ T)
    (hW2 : ∀ j, L ≤ j → j < T → ∃! w, w ∈ W ∧ w.1 ≤ j ∧ j < w.2) :
    (Spec.sb b A : ℝ) = Spec.sb b (A % (b : ℤ) ^ L) +
      ∑ w ∈ W, (Spec.sb b (H4.word b w.1 w.2 A) : ℝ) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hm : m < b ^ T := by exact_mod_cast hA
  have e1 : (m : ℤ) % (b : ℤ) ^ L = ((m % b ^ L : ℕ) : ℤ) := by push_cast; rfl
  have e2 : ∀ w : ℕ × ℕ, H4.word b w.1 w.2 (m : ℤ) = ((m / b ^ w.1 % b ^ (w.2 - w.1) : ℕ) : ℤ) := by
    intro w; unfold H4.word; push_cast; rfl
  unfold Spec.sb
  simp only [e1, e2, Int.toNat_natCast]
  exact claim_high_bands_deleted_tile b hb m L T hm W hW1 hW2

/-- after all deletions the phase of a copy is the low part. -/
theorem claim_high_bands_deleted_Fd_eq_Flow (ct : Ctx) (hb : 2 ≤ ct.b) {N : ℕ} (s : Sched ct.H N)
    (ω : Fin N → Bool) (γ : ℝ) (Rp : ℝ[X]) (n : ℤ)
    (hW1 : ∀ w ∈ claim_high_bands_deleted_dels ct s N ω,
      2 * ct.A ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ ct.d * ct.ν + ct.pr.CP)
    (hW2 : ∀ m : ℕ, 2 * ct.A ≤ m → m < ct.d * ct.ν + ct.pr.CP →
      ∃! w : ℕ × ℕ, w ∈ claim_high_bands_deleted_dels ct s N ω ∧ w.1 ≤ m ∧ m < w.2)
    (h0 : 0 ≤ ct.P.eval n) (h1 : ct.P.eval n < (ct.b : ℤ) ^ (ct.d * ct.ν + ct.pr.CP)) :
    claim_high_bands_deleted_Fd ct s N ω γ Rp n = ct.Flow γ Rp n := by
  unfold claim_high_bands_deleted_Fd Ctx.F Ctx.Flow
  rw [claim_high_bands_deleted_e_add, claim_high_bands_deleted_sb_tile ct.b hb _ h0 (2 * ct.A) _ h1
    _ hW1 hW2]
  congr 1; ring

theorem claim_high_bands_deleted_digit_lt (m : ℕ) : ∀ (k : ℕ) (c : Fin k → ℕ), (∀ i, c i < m) →
    ∑ i : Fin k, c i * m ^ (i : ℕ) < m ^ k := by
  intro k
  induction k with
  | zero => intro c _; simp
  | succ k ih =>
    intro c hc
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => c (Fin.castSucc i)) (fun i => hc _)
    simp only [Fin.coe_castSucc, Fin.val_last] at h1 ⊢
    have h2 := hc (Fin.last k)
    have h3 : (c (Fin.last k) + 1) * m ^ k ≤ m * m ^ k := Nat.mul_le_mul_right _ h2
    rw [pow_succ]
    nlinarith

theorem claim_high_bands_deleted_a_le (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands)
    (hE : HaightOK P.natDegree pr.m pr.E) (ha1 : lam P.natDegree ≤ pr.a0)
    (ha2 : pr.a0 ≤ 2 * lam P.natDegree) (hB : BandsOK P pr ν bd) :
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

theorem claim_high_bands_deleted_P_nonneg (P : ℤ[X]) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) : ∃ r : ℝ, ∀ n : ℤ, r ≤ n → 0 ≤ P.eval n := by
  set Q := P.map (Int.castRingHom ℝ) with hQ
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have hdeg : 0 < Q.degree := by
    rw [hQ, Polynomial.degree_map_eq_of_injective hinj]
    exact Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)
  have hlc : 0 ≤ Q.leadingCoeff := by
    rw [hQ, Polynomial.leadingCoeff_map_of_injective hinj]
    simp only [eq_intCast]; exact_mod_cast hlead.le
  have ht := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc
  obtain ⟨r, hr⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop 0)
  refine ⟨r, fun n hn => ?_⟩
  have := hr n hn
  rw [hQ, Polynomial.eval_intCast_map] at this
  simp only [eq_intCast] at this
  exact_mod_cast this

theorem claim_high_bands_deleted_rpow_nat (b : ℕ) (hb : 1 ≤ b) (a ν : ℕ) (θ : ℝ)
    (ha : (a : ℝ) ≤ θ * ν) : ((b : ℝ) ^ a) ≤ ((b : ℝ) ^ ν) ^ θ := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)

/-- the copies of every sample lie where `0 ≤ P < b^{dν + C_P}` (`x ∈ [X, 2X)`, all shifts are
`O(X^{.91})`; `C_P` from `CPOK`, positivity of `P` for large arguments). -/
theorem claim_high_bands_deleted_range (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N, ∀ x ∈ Finset.Ico ((cts ν).Xn : ℤ) (2 * (cts ν).Xn),
      ∀ M ∈ (cts ν).Mset, ∀ u ∈ (cts ν).ubox, ∀ t ∈ (cts ν).tbox s, ∀ t' ∈ (cts ν).tbox s,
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
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht1 : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ (0.09 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  obtain ⟨νa, hνa⟩ := Filter.eventually_atTop.1 (ht1.eventually_ge_atTop (2 * K))
  obtain ⟨r0, hr0⟩ := claim_high_bands_deleted_P_nonneg P (by omega) hlead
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
    have ha := claim_high_bands_deleted_a_le P pr ν (bands ν) hE ha1 ha2 hBOK h h.2
    have hbp : (b : ℝ) ^ ((bands ν).a h) ≤ X ^ (3 * lam d) :=
      claim_high_bands_deleted_rpow_nat b (by omega) _ ν _ ha
    have hMle : (M : ℝ) ≤ 2 * X ^ (mu d) := by
      have := (Finset.mem_Icc.1 hM).2
      have h2 : (0 : ℝ) ≤ 2 * X ^ (mu d) := by positivity
      exact (Nat.cast_le.2 this).trans (Nat.floor_le h2)
    show (((b : ℤ) ^ ((bands ν).a h) * (M : ℤ) : ℤ) : ℝ) ≤ 2 * X ^ e1
    push_cast
    rw [he1, Real.rpow_add hX0]
    calc (b : ℝ) ^ ((bands ν).a h) * M ≤ X ^ (3 * lam d) * (2 * X ^ (mu d)) :=
          mul_le_mul hbp hMle (by positivity) (by positivity)
      _ = 2 * (X ^ (3 * lam d) * X ^ (mu d)) := by ring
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
    apply claim_high_bands_deleted_rpow_nat b (by omega)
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
theorem claim_high_bands_deleted_finish (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∀ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ Rp : ℝ[X], ∀ N ≤ Nmax, ∀ s : Sched (cts ν).H N,
        (cts ν).SchedOK s → claim_high_bands_deleted_INT (cts ν) s →
          claim_high_bands_deleted_Phi (cts ν) s N N (cts ν).H γ Rp ≤ (cts ν).term s γ Rp)) := by
  refine regime_mono b P (claim_high_bands_deleted_range b hb P hd hlead) ?_
  intro pr hr ν1 bands hbands Nmax
  obtain ⟨ν0, h0⟩ := hr ν1 bands hbands Nmax
  refine ⟨ν0, fun ν hν Rp N hN s _ hsINT => ?_⟩
  apply le_of_eq
  beta_reduce
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hbct : 2 ≤ ct.b := hb
  unfold claim_high_bands_deleted_Phi Ctx.term
  rw [show (2 * (ct.Xn : ℤ)) = ((2 * ct.Xn : ℕ) : ℤ) by push_cast; ring,
    claim_high_bands_deleted_Ico_cast]
  apply Finset.sum_congr rfl; intro x hx'
  have hx : (x : ℤ) ∈ Finset.Ico (ct.Xn : ℤ) (2 * ct.Xn) := by
    rw [Finset.mem_Ico] at hx' ⊢
    exact ⟨by exact_mod_cast hx'.1, by push_cast at hx'; exact_mod_cast hx'.2⟩
  apply Finset.sum_congr rfl; intro M hM
  apply Finset.sum_congr rfl; intro u hu
  apply Finset.sum_congr rfl; intro t ht
  apply Finset.sum_congr rfl; intro t' ht'
  have hlaw : claim_high_bands_deleted_lawK ct s N x M u t t' = ct.lawW s x M u t t' := by
    unfold claim_high_bands_deleted_lawK Ctx.lawW
    exact congrArg (HMul.hMul _) (Finset.prod_congr rfl fun i _ => if_pos i.2)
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
  have hinner : claim_high_bands_deleted_inner ct s N N ct.H γ Rp x M u t t' =
      ((ct.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range ct.Y,
        ∏ ω : Fin N → Bool, cpow ω (ct.Flow γ Rp (ct.zc s x M u t t' ω + (ct.Q : ℤ) * y)) := by
    rw [claim_high_bands_deleted_inner_eq, hT, Finset.sum_singleton, hPc, one_mul]
    unfold claim_high_bands_deleted_S
    rw [hω]
    push_cast
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun y hy => Finset.prod_congr rfl fun ω _ => ?_)
    have hr := h0 ν hν N hN s x hx M hM u hu t ht t' ht' ω y (Finset.mem_range.1 hy)
    rw [claim_high_bands_deleted_Fd_eq_Flow ct hbct s ω γ Rp _ (hsINT.2.2 ω).1 (hsINT.2.2 ω).2
      hr.1 hr.2]
  rw [hlaw, hinner]
  rfl

/-- size bound of the band-by-band schedule. -/
def claim_high_bands_deleted_Bk (K : ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => claim_high_bands_deleted_Bk K h + K * 2 ^ claim_high_bands_deleted_Bk K h

theorem claim_high_bands_deleted_Bk_mono (K : ℕ) {h h' : ℕ} (hh : h ≤ h') :
    claim_high_bands_deleted_Bk K h ≤ claim_high_bands_deleted_Bk K h' := by
  induction h' with
  | zero => rw [Nat.le_zero.1 hh]
  | succ h' ih =>
    rcases Nat.of_le_succ hh with h1 | h1
    · exact (ih h1).trans (by simp only [claim_high_bands_deleted_Bk]; omega)
    · rw [h1]

theorem claim_high_bands_deleted_stg_S {H : ℕ} (nW : Fin H → ℕ) (K : ℕ) (hK : ∀ h, nW h ≤ K) :
    ∀ h, (claim_high_bands_deleted_stg nW h).S ≤ claim_high_bands_deleted_Bk K h := by
  intro h
  induction h with
  | zero => simp [claim_high_bands_deleted_stg, claim_high_bands_deleted_Bk]
  | succ h ih =>
    by_cases hh : h < H
    · have e : claim_high_bands_deleted_stg nW (h + 1) =
          claim_high_bands_deleted_ext (claim_high_bands_deleted_stg nW h) ⟨h, hh⟩ (nW ⟨h, hh⟩) := by
        show (if hh : h < H then _ else _) = _
        rw [dif_pos hh]
      rw [e, claim_high_bands_deleted_ext_S]
      simp only [claim_high_bands_deleted_Bk]
      have h1 : nW ⟨h, hh⟩ * 2 ^ (claim_high_bands_deleted_stg nW h).S ≤
          K * 2 ^ claim_high_bands_deleted_Bk K h :=
        Nat.mul_le_mul (hK _) (Nat.pow_le_pow_right (by norm_num) ih)
      omega
    · have e : claim_high_bands_deleted_stg nW (h + 1) = claim_high_bands_deleted_stg nW h := by
        show (if hh : h < H then _ else _) = _
        rw [dif_neg hh]
      rw [e]
      exact ih.trans (by simp only [claim_high_bands_deleted_Bk]; omega)

/-- §6 ¶4: INT's schedule exists at every large scale, with a step count bounded independently of
`ν` (bounded band count, `≤ 3Δ/(χη_h)` words per band, `2^{#earlier steps}` corners). -/
theorem claim_high_bands_deleted_sched (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ Nmax : ℕ, ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∃ N ≤ Nmax, ∃ s : Sched (cts ν).H N, (cts ν).SchedOK s ∧
        claim_high_bands_deleted_INT (cts ν) s)) := by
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
  obtain ⟨Hmax, hHmax⟩ := claim_high_bands_deleted_Hbound P hd pr hE.1 ν1 bands hbands
  set cs : ℝ := χ ^ (2 * Hmax + 1) * η1 with hcs
  have hcs0 : 0 < cs := by positivity
  set Kn : ℕ := ⌈3 * Δ / cs⌉₊ with hKn
  refine ⟨claim_high_bands_deleted_Bk Kn Hmax,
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
  have hWd := fun h : Fin ct.H => claim_high_bands_deleted_words ((bands ν).bot h) ((bands ν).top h)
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
  set st := claim_high_bands_deleted_stg nW ct.H with hst
  obtain ⟨J1, J2, J3, J4, J5⟩ := claim_high_bands_deleted_Inv_stg nW ct.H le_rfl
  have hN : st.S ≤ claim_high_bands_deleted_Bk Kn Hmax :=
    (claim_high_bands_deleted_stg_S nW Kn hnWK ct.H).trans (claim_high_bands_deleted_Bk_mono Kn hH)
  set sch : Sched ct.H st.S := ⟨st.band,
    fun i => claim_high_bands_deleted_wlo ((bands ν).bot (st.band i)) (ω0 (st.band i)) (st.word i),
    fun i => claim_high_bands_deleted_whi ((bands ν).bot (st.band i)) ((bands ν).top (st.band i))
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
      have hmemd : ∀ w, w ∈ claim_high_bands_deleted_dels ct sch st.S ω ↔
          ∃ i : Fin st.S, claim_high_bands_deleted_actsS st i ω ∧ (sch.lo i, sch.hi i) = w := by
        intro w
        unfold claim_high_bands_deleted_dels
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, ⟨_, ha⟩, rfl⟩; exact ⟨i, ha, rfl⟩
        · rintro ⟨i, ha, rfl⟩; exact ⟨i, ⟨i.2, ha⟩, rfl⟩
      constructor
      · intro w hw
        obtain ⟨i, _, rfl⟩ := (hmemd w).1 hw
        obtain ⟨w1, w2, w3, w4⟩ := hwp i
        have hb := claim_high_bands_deleted_bot_ge P pr ν (bands ν) ⟨hH1, hbot, htop, hcont, hlen⟩
          (st.band i) (st.band i).2
        have ht := claim_high_bands_deleted_top_le P pr ν (bands ν) ⟨hH1, hbot, htop, hcont, hlen⟩
          (st.band i) (st.band i).2
        have := hω01 (st.band i)
        exact ⟨by show 2 * Aex ν ≤ _; omega, by omega, by show _ ≤ P.natDegree * ν + pr.CP; omega⟩
      · intro mm hm1 hm2
        obtain ⟨hb, ⟨hbH, hb1, hb2⟩, hbu⟩ := claim_high_bands_deleted_bands_tile P pr ν (bands ν)
          ⟨hH1, hbot, htop, hcont, hlen⟩ mm hm1 hm2
        set hbF : Fin ct.H := ⟨hb, hbH⟩ with hhbF
        obtain ⟨wi, ⟨hwi, hwi1, hwi2⟩, hwiu⟩ := (hWd hbF).2.2 mm hb1 hb2
        obtain ⟨i, hact, hbi, hwdi⟩ := J5 ω hbF (by have := hbF.2; exact this) wi hwi
        refine ⟨(sch.lo i, sch.hi i), ⟨(hmemd _).2 ⟨i, hact, rfl⟩, ?_, ?_⟩, ?_⟩
        · show claim_high_bands_deleted_wlo _ _ (st.word i) ≤ mm
          rw [hbi, hwdi]; exact hwi1
        · show mm < claim_high_bands_deleted_whi _ _ _ (st.word i)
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

theorem claim_high_bands_deleted_proof (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ p : ℕ, 1 ≤ p ∧ ∃ Nmax : ℕ,
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν → ∀ Rp : ℝ[X], Rp.natDegree ≤ D →
          ∃ N ≤ Nmax, ∃ s : Sched (cts ν).H N, (cts ν).SchedOK s ∧
            ((cts ν).model γ Rp a a') ^ p
              ≤ C * (cts ν).term s γ Rp + C * ((b : ℝ) ^ ν) ^ (-c))) := by
  have H := regime_and (claim_high_bands_deleted_sched b hb P hd hlead)
    (regime_and (claim_high_bands_deleted_basics b hb P hd hlead γ)
    (regime_and (claim_high_bands_deleted_cauchy b hb P hd hlead γ)
    (regime_and (claim_high_bands_deleted_cancel b hb P hd hlead γ)
      (claim_high_bands_deleted_finish b hb P hd hlead γ))))
  refine regime_mono b P H ?_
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
  set GG : ℝ := claim_high_bands_deleted_G Cs Nmax with hGG
  have hGG1 : 1 ≤ GG := claim_high_bands_deleted_G_one_le Cs hCs1 Nmax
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
  set Φ : ℕ → ℝ := fun k => claim_high_bands_deleted_Phi (cts ν) s k k
    (claim_high_bands_deleted_hc (cts ν) s k) γ Rp with hΦ
  have hΦ0 : ∀ k, 0 ≤ Φ k := fun k => claim_high_bands_deleted_Phi_nonneg _ hZ s _ _ _ γ Rp
  have hstep : ∀ k < N, Φ k ^ 2 ≤ Cs * (Φ (k + 1) + E) := by
    intro k hk
    have e3 := h3 ν hν3 Rp N hN s hsOK hsINT k hk
    have e4 := h4 ν hν4 Rp N hN s hsOK hsINT k hk
    have hmono : claim_high_bands_deleted_Phi (cts ν) s (k + 1) (k + 1)
        (claim_high_bands_deleted_hc (cts ν) s k) γ Rp ≤ Φ (k + 1) := by
      apply claim_high_bands_deleted_mono (cts ν) hZ hR hY s _ _ _ _ γ Rp
      · unfold claim_high_bands_deleted_hc
        rw [dif_pos hk]
        by_cases hk1 : k + 1 < N
        · rw [dif_pos hk1]
          exact hsINT.1 _ _ (Fin.mk_le_mk.2 (by omega))
        · rw [dif_neg hk1]; exact le_of_lt (s.band ⟨k, hk⟩).2
      · intro i hi
        unfold claim_high_bands_deleted_hc
        rw [dif_pos hk]
        exact hsINT.1 _ _ (Fin.mk_le_mk.2 (by omega))
    have hC4E : C4 * ((b : ℝ) ^ ν) ^ (-c4) ≤ C4 * E := mul_le_mul_of_nonneg_left hE4 hC4
    have hC3E : C3 * ((b : ℝ) ^ ν) ^ (-c3) ≤ C3 * E :=
      mul_le_mul_of_nonneg_left hE3 (by linarith)
    have hΦk1 := hΦ0 (k + 1)
    calc Φ k ^ 2 ≤ C3 * claim_high_bands_deleted_Phi (cts ν) s (k + 1) k
            (claim_high_bands_deleted_hc (cts ν) s k) γ Rp + C3 * ((b : ℝ) ^ ν) ^ (-c3) := e3
      _ ≤ C3 * (Φ (k + 1) + C4 * E) + C3 * E := by
          have := mul_le_mul_of_nonneg_left (e4.trans (add_le_add hmono le_rfl))
            (by linarith : (0 : ℝ) ≤ C3)
          nlinarith
      _ ≤ Cs * (Φ (k + 1) + E) := by
          rw [hCs]; nlinarith [mul_nonneg hC4 hΦk1, mul_nonneg (by linarith : (0:ℝ) ≤ C3) hΦk1]
  have hit := claim_high_bands_deleted_iter Φ Cs E hCs1 hE0 hE1 hΦ0 N hstep N 0 (by omega)
  -- start and finish
  have hstart : (cts ν).model γ Rp a a' ≤ Φ 0 := by
    refine (claim_high_bands_deleted_start (cts ν) (show 1 ≤ b by omega) hZ hR hG s γ Rp a a' ha ha').trans ?_
    exact claim_high_bands_deleted_mono (cts ν) hZ hR hY s 0 0 0 _ γ Rp (Nat.zero_le _)
      (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hfin : Φ N ≤ (cts ν).term s γ Rp := by
    have := hFν ν hνF Rp N hN s hsOK hsINT
    simp only [hΦ, claim_high_bands_deleted_hc, lt_irrefl, dif_neg, not_false_eq_true]
    exact this
  have hlift := claim_high_bands_deleted_lift _ _ (hmod a a' Rp).1 (hmod a a' Rp).2 hstart N Nmax hN
  have hGN : claim_high_bands_deleted_G Cs N ≤ GG := claim_high_bands_deleted_G_mono Cs hCs1 hN
  simp only [zero_add] at hit
  have hterm0 : 0 ≤ (cts ν).term s γ Rp := (hΦ0 N).trans hfin
  calc (cts ν).model γ Rp a a' ^ 2 ^ Nmax ≤ 2 ^ (2 ^ Nmax) * Φ 0 ^ (2 ^ N) := hlift
    _ ≤ 2 ^ (2 ^ Nmax) * (claim_high_bands_deleted_G Cs N * (Φ N + E)) :=
        mul_le_mul_of_nonneg_left hit (by positivity)
    _ ≤ 2 ^ (2 ^ Nmax) * (GG * ((cts ν).term s γ Rp + E)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hGN (add_le_add hfin le_rfl) (add_nonneg (hΦ0 N) hE0) (by linarith)
    _ = 2 ^ (2 ^ Nmax) * GG * (cts ν).term s γ Rp + 2 ^ (2 ^ Nmax) * GG * E := by ring

example : type_of% @claim_high_bands_deleted_proof = type_of% @claim_high_bands_deleted := rfl

end

end H4.Int
