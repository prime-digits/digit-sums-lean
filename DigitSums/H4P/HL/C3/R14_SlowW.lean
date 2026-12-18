import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# R14: the choice of `w(X)` and of `κ(d)` (paper v7.1, sec:bottom-up, l.410–560)

Paper: `notes/duet/out/lean-h4c/final-papers/v7.1/H4-final-v7.1.tex`.

The paper lets `w = w(X) → ∞ slowly with W = ∏_{p ≤ w(X)} p ≤ (log log X)^{1/100}`
(l.410, l.415, l.448, l.505) and fixes `κ = κ(d)` once (l.532).  This file collects every
property of `w(X)`, `W`, `κ(d)`, `L_max(d)` and of the constants `Q_0, B_0, C_1` of
lem:parseval-sharp (l.415) that sec:bottom-up uses, and proves them.

* Part A: the diagonal argument (l.505, l.536, App. l.1696/1702/1705) in a master form
  (`exists_wDiag`, `eventually_of_le_wDiag`), the real-valued forms
  (`diag_limsup`, `diag_tendsto`) and the `ε(X) → 0 slowly` form (`exists_eps_slow`, l.536).
* Part B: the predicate `SlowW` (`w → ∞`, `∏_{p ≤ w} p ≤ (log log X)^{1/100}`) and all its
  consequences used in sec:bottom-up.
* Part C: existence (`exists_slowW_diag`); the paper's explicit `w_TZ` (l.505, `wTZ_spec`);
  the paper's example `w(X) = min(⌊(1/200) log log log X⌋, w_TZ(X))` (`slowW_example`).
* Part D: `L_max(d)`, `κ(d)` (l.532) and the inequalities among them; the constants
  `Q_0, B_0, C_1` and the window `H^k W^{-C_1} ≤ q L_0 ≤ H^k` (l.550, l.556).
-/

open Filter Topology Real

namespace H4P.HL.C3

/-! ## Part A. Diagonalisation -/

section Diagonal

open Classical

/-- The diagonal condition at level `v`: every condition `P n v'` with `n ≤ v' ≤ v` holds at
`X`.  (This is the condition defining `w_TZ(X)` at l.505: "for all integers `v' ≤ v` and all
`n ≤ v'`".) -/
def DiagOK (P : ℕ → ℕ → ℝ → Prop) (X : ℝ) (v : ℕ) : Prop :=
  ∀ v' ≤ v, ∀ n ≤ v', P n v' X

/-- The diagonal choice: the largest `v ≤ B(X)` satisfying `DiagOK`. -/
noncomputable def wDiag (P : ℕ → ℕ → ℝ → Prop) (B : ℝ → ℕ) (X : ℝ) : ℕ :=
  Nat.findGreatest (DiagOK P X) (B X)

variable {P : ℕ → ℕ → ℝ → Prop} {B : ℝ → ℕ}

lemma wDiag_le (X : ℝ) : wDiag P B X ≤ B X := Nat.findGreatest_le _

lemma eventually_diagOK (hP : ∀ n v, ∀ᶠ X in atTop, P n v X) (V : ℕ) :
    ∀ᶠ X in atTop, DiagOK P X V := by
  have h : ∀ᶠ X in atTop, ∀ v' ∈ Finset.range (V + 1), ∀ n ∈ Finset.range (v' + 1), P n v' X := by
    rw [Filter.eventually_all_finset]
    intro v' _
    rw [Filter.eventually_all_finset]
    intro n _
    exact hP n v'
  filter_upwards [h] with X hX v' hv' n hn
  exact hX v' (Finset.mem_range.2 (Nat.lt_succ_of_le hv')) n
    (Finset.mem_range.2 (Nat.lt_succ_of_le hn))

lemma tendsto_wDiag (hP : ∀ n v, ∀ᶠ X in atTop, P n v X) (hB : Tendsto B atTop atTop) :
    Tendsto (wDiag P B) atTop atTop := by
  rw [tendsto_atTop]
  intro V
  filter_upwards [eventually_diagOK hP V, hB.eventually_ge_atTop V] with X hX hBX
  exact Nat.le_findGreatest hBX hX

lemma eventually_diagOK_wDiag (hP : ∀ n v, ∀ᶠ X in atTop, P n v X) :
    ∀ᶠ X in atTop, DiagOK P X (wDiag P B X) := by
  filter_upwards [eventually_diagOK hP 0] with X hX
  exact Nat.findGreatest_spec (Nat.zero_le _) hX

/-- **Master diagonal lemma** (l.505 "standard diagonal argument").  If every condition
`P n v` (accuracy index `n`, level `v`) holds for all large `X`, then every `w'(X) → ∞` with
`w'(X) ≤ wDiag(X)` (in particular `wDiag` itself) satisfies, for each fixed `n`, `P n (w'(X)) X`
for all large `X`.  The point (l.505 "we require `w(X) ≤ w_TZ(X)`") is that any slower choice
still works. -/
theorem eventually_of_le_wDiag (hP : ∀ n v, ∀ᶠ X in atTop, P n v X) {w' : ℝ → ℕ}
    (hw' : ∀ᶠ X in atTop, w' X ≤ wDiag P B X) (hw't : Tendsto w' atTop atTop) (n : ℕ) :
    ∀ᶠ X in atTop, P n (w' X) X := by
  filter_upwards [eventually_diagOK_wDiag (B := B) hP, hw', hw't.eventually_ge_atTop n]
    with X hX hle hn
  exact hX (w' X) hle n hn

/-- Existence form of the master diagonal lemma, below an arbitrary bound `B(X) → ∞`. -/
theorem exists_wDiag (hP : ∀ n v, ∀ᶠ X in atTop, P n v X) (hB : Tendsto B atTop atTop) :
    ∃ w : ℝ → ℕ, (∀ X, w X ≤ B X) ∧ Tendsto w atTop atTop ∧
      ∀ w' : ℝ → ℕ, (∀ᶠ X in atTop, w' X ≤ w X) → Tendsto w' atTop atTop →
        ∀ n, ∀ᶠ X in atTop, P n (w' X) X :=
  ⟨wDiag P B, wDiag_le, tendsto_wDiag hP hB,
    fun _ hw' hw't n => eventually_of_le_wDiag hP hw' hw't n⟩

/-- **Diagonalisation, limsup form** (task item (2)).  If for each fixed `w`,
`limsup_{X→∞} F(w, X) ≤ g(w)` (stated as: for every `ε > 0`, eventually `F w X ≤ g w + ε`)
with `g(w) → 0`, then there is `w(X) → ∞`, `w(X) ≤ B(X)` for any prescribed `B(X) → ∞`, such
that `limsup F(w'(X), X) ≤ 0` along every `w'(X) → ∞` with `w' ≤ w`. -/
theorem diag_limsup {F : ℕ → ℝ → ℝ} {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hF : ∀ w, ∀ ε > 0, ∀ᶠ X in atTop, F w X ≤ g w + ε) (hB : Tendsto B atTop atTop) :
    ∃ w : ℝ → ℕ, (∀ X, w X ≤ B X) ∧ Tendsto w atTop atTop ∧
      ∀ w' : ℝ → ℕ, (∀ᶠ X in atTop, w' X ≤ w X) → Tendsto w' atTop atTop →
        ∀ ε > 0, ∀ᶠ X in atTop, F (w' X) X ≤ ε := by
  obtain ⟨w, hwB, hwt, hw⟩ := exists_wDiag
    (P := fun n v X => F v X ≤ g v + 1 / ((n : ℝ) + 1))
    (fun n v => hF v _ (by positivity)) hB
  refine ⟨w, hwB, hwt, fun w' hw' hw't ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  have hg' : ∀ᶠ X in atTop, g (w' X) < ε / 2 :=
    (hg.comp hw't).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hw w' hw' hw't n, hg'] with X h1 h2
  linarith

/-- **Diagonalisation, `o(1)` form** (task item (2)): `F(w, X) → 0` for each fixed `w` gives
`F(w'(X), X) → 0` along every `w' ≤ w`, `w' → ∞`. -/
theorem diag_tendsto {F : ℕ → ℝ → ℝ} (hF : ∀ w, Tendsto (F w) atTop (𝓝 0))
    (hB : Tendsto B atTop atTop) :
    ∃ w : ℝ → ℕ, (∀ X, w X ≤ B X) ∧ Tendsto w atTop atTop ∧
      ∀ w' : ℝ → ℕ, (∀ᶠ X in atTop, w' X ≤ w X) → Tendsto w' atTop atTop →
        Tendsto (fun X => F (w' X) X) atTop (𝓝 0) := by
  have hF' : ∀ w, ∀ ε > 0, ∀ᶠ X in atTop, |F w X| ≤ (fun _ => (0 : ℝ)) w + ε := by
    intro w ε hε
    filter_upwards [Metric.tendsto_nhds.1 (hF w) ε hε] with X hX
    rw [Real.dist_eq, sub_zero] at hX
    simp only [zero_add]
    exact hX.le
  obtain ⟨w, hwB, hwt, hw⟩ := diag_limsup (F := fun v X => |F v X|) tendsto_const_nhds hF' hB
  refine ⟨w, hwB, hwt, fun w' hw' hw't => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hw w' hw' hw't (ε / 2) (half_pos hε)] with X hX
  rw [Real.dist_eq, sub_zero]
  linarith

/-- **`ε = ε(X) → 0` sufficiently slowly** (l.536: "with `ε = ε(X) → 0` sufficiently slowly
(possible because the threshold `X_0` of Lemma transfer-T1 does not depend on
`(y, u, b, r, H)`)").  If for every `ε > 0` the property `Q ε X` holds for all `X ≥ X_0(ε)`,
then some `ε(X) > 0` with `ε(X) → 0` has `Q (ε X) X` for all large `X`. -/
theorem exists_eps_slow {Q : ℝ → ℝ → Prop} (hQ : ∀ ε > 0, ∃ X0, ∀ X ≥ X0, Q ε X) :
    ∃ ε : ℝ → ℝ, (∀ X, 0 < ε X) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ X in atTop, Q (ε X) X := by
  have hP : ∀ n v : ℕ, ∀ᶠ X in atTop, Q (1 / ((v : ℝ) + 1)) X := by
    intro n v
    obtain ⟨X0, hX0⟩ := hQ (1 / ((v : ℝ) + 1)) (by positivity)
    exact eventually_atTop.2 ⟨X0, hX0⟩
  obtain ⟨w, -, hwt, hw⟩ := exists_wDiag (P := fun _ v X => Q (1 / ((v : ℝ) + 1)) X) hP
    (tendsto_nat_floor_atTop (α := ℝ))
  refine ⟨fun X => 1 / ((w X : ℝ) + 1), fun X => by positivity, ?_,
    hw w (Eventually.of_forall fun _ => le_rfl) hwt 0⟩
  exact (tendsto_one_div_add_atTop_nhds_zero_nat).comp hwt

end Diagonal

/-! ## Part B. The predicate `SlowW` and its consequences -/

/-- The paper's standing hypothesis on `w(X)` (l.410, l.415, l.448, l.505):
`w = w(X) → ∞` with `W = ∏_{p ≤ w(X)} p ≤ (log log X)^{1/100}` (for all large `X`).
`W` is Mathlib's `primorial (w X)`. -/
structure SlowW (w : ℝ → ℕ) : Prop where
  tendsto : Tendsto w atTop atTop
  W_le : ∀ᶠ X in atTop, (primorial (w X) : ℝ) ≤ (log (log X)) ^ (1 / 100 : ℝ)

/-- `W = ∏_{p ≤ w} p` is `primorial w`: the definition, verbatim. -/
lemma primorial_eq_prod (n : ℕ) :
    primorial n = ∏ p ∈ Finset.filter Nat.Prime (Finset.range (n + 1)), p := rfl

/-- Every prime `p ≤ w` divides `W`. -/
lemma prime_dvd_W {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) : p ∣ primorial n :=
  hp.dvd_primorial_iff.2 hpn

/-- l.439: "`q_0 > 1` with `(q_0, W) = 1` (hence `q_0 > w(X)`)"; also l.371 ("then `q_0 > w`"). -/
lemma lt_of_coprime_W {q n : ℕ} (hq : 1 < q) (hc : Nat.Coprime q (primorial n)) : n < q := by
  have hp : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hpq : q.minFac ∣ q := Nat.minFac_dvd q
  have hle : q.minFac ≤ q := Nat.minFac_le (by omega)
  by_contra h
  push Not at h
  have hpW : q.minFac ∣ primorial n := prime_dvd_W hp (hle.trans h)
  have h1 : q.minFac ∣ Nat.gcd q (primorial n) := Nat.dvd_gcd hpq hpW
  rw [hc.gcd_eq_one] at h1
  exact hp.one_lt.ne' (Nat.dvd_one.1 h1)

/-- `w ≤ W`. -/
lemma le_W (n : ℕ) : n ≤ primorial n := le_primorial_self

/-- `W ≤ 4^w` (used for `A^C = exp(O(w(X)))`, l.479). -/
lemma W_le_four_pow (n : ℕ) : (primorial n : ℝ) ≤ 4 ^ n := by
  exact_mod_cast primorial_le_four_pow n

lemma one_le_W (n : ℕ) : (1 : ℝ) ≤ primorial n := by
  exact_mod_cast primorial_pos n

/-- The key analytic fact behind `W^C = X^{o(1)}`: `(log log X)^a ≤ (log X)^ε` eventually. -/
lemma loglog_rpow_isLittleO (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun X : ℝ => (log (log X)) ^ a) =o[atTop] fun X => (log X) ^ ε :=
  (isLittleO_log_rpow_rpow_atTop a hε).comp_tendsto tendsto_log_atTop

lemma eventually_loglog_rpow_le (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in atTop, (log (log X)) ^ a ≤ (log X) ^ ε := by
  filter_upwards [(loglog_rpow_isLittleO a hε).bound one_pos,
    tendsto_log_atTop.eventually_ge_atTop 0] with X hX hlog
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg hlog ε)] at hX
  exact (le_abs_self _).trans hX

lemma eventually_one_le_log : ∀ᶠ X in atTop, (1 : ℝ) ≤ log X :=
  tendsto_log_atTop.eventually_ge_atTop 1

lemma eventually_loglog_nonneg : ∀ᶠ X in atTop, (0 : ℝ) ≤ log (log X) := by
  filter_upwards [eventually_one_le_log] with X hX
  exact Real.log_nonneg hX

namespace SlowW

variable {w : ℝ → ℕ} (h : SlowW w)
include h

/-- `w(X) ≥ c` eventually; in particular `w(X) ≥ d + 2` (sec:telescoping l.285, needed
whenever the fixed-`w` lemmas are quoted). -/
lemma eventually_ge (c : ℕ) : ∀ᶠ X in atTop, c ≤ w X := h.tendsto.eventually_ge_atTop c

/-- `W(X) → ∞`. -/
lemma tendsto_W : Tendsto (fun X => primorial (w X)) atTop atTop :=
  tendsto_atTop_mono (fun X => le_W (w X)) h.tendsto

lemma tendsto_W_real : Tendsto (fun X => (primorial (w X) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp h.tendsto_W

/-- `W(X) ≥ c` eventually, for any fixed `c` (e.g. `W ≥ Q_Pel` at l.550, `W ≥ 2`). -/
lemma eventually_W_ge (c : ℝ) : ∀ᶠ X in atTop, c ≤ (primorial (w X) : ℝ) :=
  h.tendsto_W_real.eventually_ge_atTop c

/-- `W^{-1} = o(1)` (l.550 `L_0/N' ≪ W^{-1} = o(1)`, l.552 boundary strip `O(W^{-1}) = o(1)`). -/
lemma tendsto_W_inv : Tendsto (fun X => ((primorial (w X) : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp h.tendsto_W_real

/-- `w(X)^{-a} = o(1)` for `a > 0` (`|E_w^cont| ≪ w^{-1/2} X' = o(X')`, l.476/534). -/
lemma tendsto_w_rpow_neg {a : ℝ} (ha : 0 < a) :
    Tendsto (fun X => ((w X : ℕ) : ℝ) ^ (-a)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp (tendsto_natCast_atTop_atTop.comp h.tendsto)

/-- `Q_0 / w(X)^2 = o(1)` (lem:parseval-sharp, l.419/443; l.556). -/
lemma tendsto_const_div_w_sq (Q : ℝ) :
    Tendsto (fun X => Q / ((w X : ℕ) : ℝ) ^ 2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp h.tendsto))

/-- `W^C ≤ (log log X)^{C/100}` eventually. -/
lemma W_rpow_le_loglog {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ X in atTop, (primorial (w X) : ℝ) ^ C ≤ (log (log X)) ^ (C / 100) := by
  filter_upwards [h.W_le, eventually_loglog_nonneg] with X hW hll
  calc (primorial (w X) : ℝ) ^ C ≤ ((log (log X)) ^ (1 / 100 : ℝ)) ^ C :=
        Real.rpow_le_rpow (by positivity) hW hC
    _ = (log (log X)) ^ (C / 100) := by
        rw [← Real.rpow_mul hll]; ring_nf

/-- **`W^C ≤ L^ε`** eventually, for every fixed `C ≥ 0`, `ε > 0` (`L = log X`).  Used at
l.439 (`q_0 W ≤ L^{2b_0} (log log X)^{1/100} ≤ L^{2b_0+1}`). -/
lemma W_rpow_le_log_rpow {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ X in atTop, (primorial (w X) : ℝ) ^ C ≤ (log X) ^ ε := by
  filter_upwards [h.W_rpow_le_loglog hC, eventually_loglog_rpow_le (C / 100) hε] with X h1 h2
  exact h1.trans h2

/-- `W ≤ log X` eventually (l.439). -/
lemma W_le_log : ∀ᶠ X in atTop, (primorial (w X) : ℝ) ≤ log X := by
  filter_upwards [h.W_rpow_le_log_rpow zero_le_one one_pos] with X hX
  simpa only [Real.rpow_one] using hX

/-- **`W^C L^{-ε} → 0`** for fixed `C ≥ 0`, `ε > 0`: this is the l.436–437 step
"`O(L^{-9} (log log X)^{O_d(1)}) = o(1)`" (with `W^{C_1 + 1} ≤ (log log X)^{O(1)}`). -/
lemma tendsto_W_rpow_div_log_rpow {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    Tendsto (fun X => (primorial (w X) : ℝ) ^ C / (log X) ^ ε) atTop (𝓝 0) := by
  have hup := (loglog_rpow_isLittleO (C / 100) hε).tendsto_div_nhds_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_one_le_log] with X hX
    have : (0 : ℝ) ≤ log X := by linarith
    positivity
  · filter_upwards [h.W_rpow_le_loglog hC, eventually_one_le_log] with X h1 hX
    exact div_le_div_of_nonneg_right h1 (Real.rpow_nonneg (by linarith) ε)

/-- **`W^C = X^{o(1)}`**: `W^C ≤ X^ε` eventually for every fixed `C ≥ 0`, `ε > 0`.  Used for
`A^{O(1)} = W^{O(1/κ)} ≤ (H_*')^{1/2}` (l.489), `M = A^{-1} H_*' ≥ X^{η/3}` (l.505),
`N_* ≫ (W/δ)^{O_d(1)}` (l.545), `L_0 ≥ X^{η/2}` (l.552). -/
lemma W_rpow_le_X_rpow {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ X in atTop, (primorial (w X) : ℝ) ^ C ≤ X ^ ε := by
  filter_upwards [h.W_rpow_le_log_rpow hC one_pos, (isLittleO_log_rpow_atTop hε).bound one_pos,
    eventually_ge_atTop 0] with X h1 h2 hX
  rw [Real.rpow_one] at h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg hX ε)] at h2
  exact h1.trans ((le_abs_self _).trans h2)

end SlowW

/-! ## Part C. Existence -/

section Existence

open Classical

/-- The largest `v ≤ ⌊log X⌋` with `∏_{p ≤ v} p ≤ (log log X)^{1/100}`. -/
noncomputable def wCap (X : ℝ) : ℕ :=
  Nat.findGreatest (fun v => (primorial v : ℝ) ≤ (log (log X)) ^ (1 / 100 : ℝ)) ⌊log X⌋₊

lemma tendsto_loglog_rpow : Tendsto (fun X : ℝ => (log (log X)) ^ (1 / 100 : ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp (tendsto_log_atTop.comp tendsto_log_atTop)

lemma tendsto_wCap : Tendsto wCap atTop atTop := by
  rw [tendsto_atTop]
  intro V
  filter_upwards [tendsto_loglog_rpow.eventually_ge_atTop (primorial V : ℝ),
    (tendsto_nat_floor_atTop.comp tendsto_log_atTop).eventually_ge_atTop V] with X h1 h2
  exact Nat.le_findGreatest h2 h1

lemma wCap_spec : ∀ᶠ X in atTop, (primorial (wCap X) : ℝ) ≤ (log (log X)) ^ (1 / 100 : ℝ) := by
  filter_upwards [tendsto_loglog_rpow.eventually_ge_atTop 1] with X hX
  refine Nat.findGreatest_spec
    (P := fun v => (primorial v : ℝ) ≤ (log (log X)) ^ (1 / 100 : ℝ)) (m := 0) (Nat.zero_le _) ?_
  simpa using hX

/-- Any `w → ∞` below `wCap` is admissible. -/
lemma slowW_of_le_wCap {w : ℝ → ℕ} (hw : ∀ᶠ X in atTop, w X ≤ wCap X)
    (ht : Tendsto w atTop atTop) : SlowW w := by
  refine ⟨ht, ?_⟩
  filter_upwards [hw, wCap_spec] with X h1 h2
  exact le_trans (by exact_mod_cast primorial_mono h1) h2

/-- **Existence of `w(X)`** (task item (1) together with (2)).  For any countable family of
"sufficiently slowly" requirements `P n v X` (each eventually true in `X` for fixed `n`, `v`)
and any bound `B(X) → ∞`, there is `w : ℝ → ℕ` with
`w → ∞`, `∏_{p≤w(X)} p ≤ (log log X)^{1/100}`, `w ≤ B`, and `P n (w X) X` eventually for each
`n`; moreover every slower `w' → ∞` (`w' ≤ w`) has the same properties.  Countably many
families (e.g. indexed by `(n, η, C)`) are combined by encoding the index in `n`. -/
theorem exists_slowW_diag (P : ℕ → ℕ → ℝ → Prop) (hP : ∀ n v, ∀ᶠ X in atTop, P n v X)
    {B : ℝ → ℕ} (hB : Tendsto B atTop atTop) :
    ∃ w : ℝ → ℕ, SlowW w ∧ (∀ X, w X ≤ B X) ∧ (∀ n, ∀ᶠ X in atTop, P n (w X) X) ∧
      ∀ w' : ℝ → ℕ, (∀ᶠ X in atTop, w' X ≤ w X) → Tendsto w' atTop atTop →
        SlowW w' ∧ ∀ n, ∀ᶠ X in atTop, P n (w' X) X := by
  set B' : ℝ → ℕ := fun X => min (B X) (wCap X)
  have hB' : Tendsto B' atTop atTop := by
    rw [tendsto_atTop]
    intro V
    filter_upwards [hB.eventually_ge_atTop V, tendsto_wCap.eventually_ge_atTop V] with X h1 h2
    exact le_min h1 h2
  obtain ⟨w, hwB, hwt, hw⟩ := exists_wDiag hP hB'
  have hcap : ∀ X, w X ≤ wCap X := fun X => (hwB X).trans (min_le_right _ _)
  refine ⟨w, slowW_of_le_wCap (Eventually.of_forall hcap) hwt,
    fun X => (hwB X).trans (min_le_left _ _),
    fun n => hw w (Eventually.of_forall fun _ => le_rfl) hwt n, fun w' hw' hw't => ?_⟩
  refine ⟨slowW_of_le_wCap ?_ hw't, hw w' hw' hw't⟩
  filter_upwards [hw'] with X hX
  exact hX.trans (hcap X)

/-- The condition of l.505 for `w_TZ`: if `A_3(v) ≥ A_thr(n)` then
`M_thr(n, A_3(v)) ≤ X^{η/3}`. -/
def PTZ (η : ℝ) (A3 : ℕ → ℝ) (Athr : ℕ → ℝ) (Mthr : ℕ → ℝ → ℝ) (n v : ℕ) (X : ℝ) : Prop :=
  Athr n ≤ A3 v → Mthr n (A3 v) ≤ X ^ (η / 3)

/-- **The paper's `w_TZ(X)`** (l.505): "the largest integer `v ≤ log X` such that
`M_thr(n, A_3(v')) ≤ X^{η/3}` for all integers `v' ≤ v` and all `n ≤ v'` with
`A_3(v') ≥ A_thr(n)`" (`0` if there is none).  Here `A_3(v)` is the value of
`A_3 = A^{C_box(d)} = W^{C_box(d)/κ}` at `w = v`, and `A_thr`, `M_thr` are the largeness
thresholds of [TZ18, Thms 2.5, 2.6] (arbitrary functions here). -/
noncomputable def wTZ (η : ℝ) (A3 Athr : ℕ → ℝ) (Mthr : ℕ → ℝ → ℝ) (X : ℝ) : ℕ :=
  wDiag (PTZ η A3 Athr Mthr) (fun X => ⌊log X⌋₊) X

/-- `wTZ` is literally the l.505 definition (with `v ≤ log X` read as `v ≤ ⌊log X⌋`). -/
lemma wTZ_eq (η : ℝ) (A3 Athr : ℕ → ℝ) (Mthr : ℕ → ℝ → ℝ) (X : ℝ) :
    wTZ η A3 Athr Mthr X = by
      classical
      exact Nat.findGreatest (fun v => ∀ v' ≤ v, ∀ n ≤ v', Athr n ≤ A3 v' →
        Mthr n (A3 v') ≤ X ^ (η / 3)) ⌊log X⌋₊ := by
  unfold wTZ wDiag DiagOK PTZ
  congr

lemma PTZ_eventually {η : ℝ} (hη : 0 < η) (A3 Athr : ℕ → ℝ) (Mthr : ℕ → ℝ → ℝ) (n v : ℕ) :
    ∀ᶠ X in atTop, PTZ η A3 Athr Mthr n v X := by
  filter_upwards [(tendsto_rpow_atTop (by positivity : 0 < η / 3)).eventually_ge_atTop
    (Mthr n (A3 v))] with X hX _
  exact hX

/-- l.505: `w_TZ(X) → ∞`. -/
lemma tendsto_wTZ {η : ℝ} (hη : 0 < η) (A3 Athr : ℕ → ℝ) (Mthr : ℕ → ℝ → ℝ) :
    Tendsto (wTZ η A3 Athr Mthr) atTop atTop :=
  tendsto_wDiag (PTZ_eventually hη A3 Athr Mthr) (tendsto_nat_floor_atTop.comp tendsto_log_atTop)

/-- l.505: "Then for each fixed `n` and all large `X` we have `A_3 ≥ A_thr(n)` and
`M_thr(n, A_3) ≤ X^{η/3}`", for every `w(X) → ∞` with `w(X) ≤ w_TZ(X)`, provided
`A_3(v) → ∞` (true: `A_3(v) = (∏_{p≤v} p)^{C_box/κ}`, see `tendsto_A3`). -/
theorem wTZ_spec {η : ℝ} (hη : 0 < η) {A3 Athr : ℕ → ℝ} {Mthr : ℕ → ℝ → ℝ}
    (hA3 : Tendsto A3 atTop atTop) {w : ℝ → ℕ}
    (hw : ∀ᶠ X in atTop, w X ≤ wTZ η A3 Athr Mthr X) (hwt : Tendsto w atTop atTop) (n : ℕ) :
    ∀ᶠ X in atTop, Athr n ≤ A3 (w X) ∧ Mthr n (A3 (w X)) ≤ X ^ (η / 3) := by
  filter_upwards [eventually_of_le_wDiag (PTZ_eventually hη A3 Athr Mthr) hw hwt n,
    (hA3.comp hwt).eventually_ge_atTop (Athr n)] with X h1 h2
  exact ⟨h2, h1 h2⟩

/-- `A_3(v) = W(v)^{c}` (`c = C_box(d)/κ > 0`) tends to `∞` with `v`. -/
lemma tendsto_A3 {c : ℝ} (hc : 0 < c) :
    Tendsto (fun v : ℕ => (primorial v : ℝ) ^ c) atTop atTop :=
  (tendsto_rpow_atTop hc).comp (tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun v => le_W v) tendsto_id))

/-- l.505 example bound: `∏_{p ≤ ⌊(1/200) log log log X⌋} p ≤ (log log X)^{1/100}` for large
`X` (via `W ≤ 4^w` and `log 4 ≤ 2`). -/
lemma example_cap_spec :
    ∀ᶠ X in atTop, (primorial ⌊(1 / 200 : ℝ) * log (log (log X))⌋₊ : ℝ) ≤
      (log (log X)) ^ (1 / 100 : ℝ) := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1] with X hX
  have hX : 1 ≤ log (log X) := hX
  set y := log (log X) with hy
  have hy0 : 0 < y := by linarith
  have hl0 : 0 ≤ log y := Real.log_nonneg hX
  set t := (1 / 200 : ℝ) * log y with ht
  have ht0 : 0 ≤ t := by positivity
  have hlog4 : log 4 ≤ 2 := by
    have h2 : log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  calc (primorial ⌊t⌋₊ : ℝ) ≤ 4 ^ ⌊t⌋₊ := W_le_four_pow _
    _ = (4 : ℝ) ^ ((⌊t⌋₊ : ℕ) : ℝ) := (Real.rpow_natCast 4 _).symm
    _ ≤ (4 : ℝ) ^ t := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le ht0)
    _ = exp (log 4 * t) := Real.rpow_def_of_pos (by norm_num) t
    _ ≤ exp (log y * (1 / 100)) := by
        apply Real.exp_le_exp.2
        rw [ht]
        nlinarith
    _ = y ^ (1 / 100 : ℝ) := (Real.rpow_def_of_pos hy0 _).symm

/-- **The paper's example** (l.505): `w(X) = min(⌊(1/200) log log log X⌋, w_TZ(X))` satisfies
`SlowW` and the `w_TZ` requirement, whenever `w_TZ → ∞` (`tendsto_wTZ`). -/
theorem slowW_example {wtz : ℝ → ℕ} (hwtz : Tendsto wtz atTop atTop) :
    SlowW (fun X => min ⌊(1 / 200 : ℝ) * log (log (log X))⌋₊ (wtz X)) := by
  constructor
  · have h1 : Tendsto (fun X : ℝ => ⌊(1 / 200 : ℝ) * log (log (log X))⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop (by norm_num)
        (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)))
    rw [tendsto_atTop]
    intro V
    filter_upwards [h1.eventually_ge_atTop V, hwtz.eventually_ge_atTop V] with X a b
    exact le_min a b
  · filter_upwards [example_cap_spec] with X hX
    exact le_trans (by exact_mod_cast primorial_mono (min_le_left _ _)) hX

end Existence

/-! ## Part D. `L_max(d)`, `κ(d)` and the constants `Q_0, B_0, C_1` -/

section Kappa

/-- The (ineffective) data from which `κ(d)` is fixed at l.532: `D_*(d) ≥ 2`, `D_box(d)`,
`L_PET(d)`, the Peluse exponents `B_Pel(d), C_Pel(d)` of [Pel20, Thm 3.3], and a positive
upper bound `κ_TZ` encoding "the hierarchy of [TZ18, Section 3]" (not made explicit in the
paper). -/
structure KappaData where
  Dstar : ℕ
  Dbox : ℕ
  LPET : ℕ
  Bpel : ℝ
  Cpel : ℝ
  kTZ : ℝ
  two_le_Dstar : 2 ≤ Dstar
  Bpel_nonneg : 0 ≤ Bpel
  Cpel_nonneg : 0 ≤ Cpel
  kTZ_pos : 0 < kTZ

namespace KappaData

variable (K : KappaData)

/-- `L_max(d)` (l.532): any value `≥ max(2^{D_* + 2D_box}, 2^{2D_*}, 4(2^{D_box} − 1), L_PET, 3)`
works; we take the max itself. -/
def Lmax : ℕ :=
  max (2 ^ (K.Dstar + 2 * K.Dbox)) (max (2 ^ (2 * K.Dstar)) (max (4 * (2 ^ K.Dbox - 1))
    (max K.LPET 3)))

lemma Lmax_ge :
    2 ^ (K.Dstar + 2 * K.Dbox) ≤ K.Lmax ∧ 2 ^ (2 * K.Dstar) ≤ K.Lmax ∧
      4 * (2 ^ K.Dbox - 1) ≤ K.Lmax ∧ K.LPET ≤ K.Lmax ∧ 3 ≤ K.Lmax := by
  unfold Lmax; omega

lemma Lmax_pos : (0 : ℝ) < K.Lmax := by
  have := K.Lmax_ge.2.2.2.2; exact_mod_cast (by omega : 0 < K.Lmax)

/-- The requirements on `κ` at l.532: `0 < κ ≤ κ_TZ`, `κ ≤ (32 L_max)^{-1}`,
`D_*/κ > B_Pel + 1`, `2 D_*/κ > C_Pel + 2`. -/
structure Admissible (κ : ℝ) : Prop where
  pos : 0 < κ
  le_TZ : κ ≤ K.kTZ
  le_Lmax : κ ≤ (32 * (K.Lmax : ℝ))⁻¹
  Dstar_div : K.Bpel + 1 < K.Dstar / κ
  two_Dstar_div : K.Cpel + 2 < 2 * K.Dstar / κ

/-- An explicit admissible `κ(d)`. -/
noncomputable def kappa : ℝ :=
  min (32 * (K.Lmax : ℝ))⁻¹ (min K.kTZ (min (K.Dstar / (K.Bpel + 2))
    (2 * K.Dstar / (K.Cpel + 3))))

lemma kappa_admissible : K.Admissible K.kappa := by
  have hL := K.Lmax_pos
  have hD : (2 : ℝ) ≤ K.Dstar := by exact_mod_cast K.two_le_Dstar
  have hB := K.Bpel_nonneg
  have hC := K.Cpel_nonneg
  have hT := K.kTZ_pos
  have hpos : 0 < K.kappa := by
    unfold kappa
    refine lt_min (by positivity) (lt_min hT (lt_min (by positivity) (by positivity)))
  have h3 : K.kappa ≤ K.Dstar / (K.Bpel + 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : K.kappa ≤ 2 * K.Dstar / (K.Cpel + 3) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨hpos, (min_le_right _ _).trans (min_le_left _ _), min_le_left _ _, ?_, ?_⟩
  · rw [le_div_iff₀ (by linarith)] at h3
    rw [lt_div_iff₀ hpos]; nlinarith
  · rw [le_div_iff₀ (by linarith)] at h4
    rw [lt_div_iff₀ hpos]; nlinarith

variable {K}

/-- l.532 parenthetical: `(2 D_* + k)/κ > C_Pel + 2` for every `k ≥ 0`. -/
lemma Admissible.two_Dstar_add_div {κ : ℝ} (h : K.Admissible κ) (k : ℝ) (hk : 0 ≤ k) :
    K.Cpel + 2 < (2 * K.Dstar + k) / κ := by
  have := h.two_Dstar_div
  calc K.Cpel + 2 < 2 * K.Dstar / κ := this
    _ ≤ (2 * K.Dstar + k) / κ := div_le_div_of_nonneg_right (by linarith) h.pos.le

/-- lem:majorant-m4 sieve remainder (l.469): `κ ≤ (32 L_max)^{-1}` gives `8 κ L ≤ 1/4 < 3/8`
for every `L ≤ L_max`. -/
lemma Admissible.eight_kappa_L {κ : ℝ} (h : K.Admissible κ) {L : ℝ}
    (hL : L ≤ K.Lmax) : 8 * κ * L ≤ 1 / 4 ∧ 8 * κ * L < 3 / 8 := by
  have hLm := K.Lmax_pos
  have h1 : κ * (32 * K.Lmax) ≤ 1 := by
    have := h.le_Lmax
    rw [le_inv_comm₀ h.pos (by positivity)] at this
    rw [← le_div_iff₀' h.pos] at *
    calc 32 * (K.Lmax : ℝ) ≤ κ⁻¹ := this
      _ = 1 / κ := (one_div κ).symm
  have : 8 * κ * L ≤ 1 / 4 := by nlinarith [h.pos]
  exact ⟨this, by linarith⟩

/-- l.550: `q = q' W^b ≤ Q_Pel W^{B_Pel} ≤ W^{D_*/κ} = A^{D_*}` once `W ≥ max(1, Q_Pel)`. -/
lemma Admissible.q_le_A_pow {κ : ℝ} (h : K.Admissible κ) {W Q q' : ℝ} {b : ℕ}
    (hW : 1 ≤ W) (hWQ : Q ≤ W) (hq' : q' ≤ Q) (hb : (b : ℝ) ≤ K.Bpel) :
    q' * W ^ b ≤ (W ^ (1 / κ)) ^ (K.Dstar : ℝ) := by
  have hW0 : 0 ≤ W := by linarith
  rw [← Real.rpow_mul hW0, ← Real.rpow_natCast W b]
  calc q' * W ^ (b : ℝ) ≤ W * W ^ (b : ℝ) :=
        mul_le_mul_of_nonneg_right (hq'.trans hWQ) (Real.rpow_nonneg hW0 _)
    _ = W ^ ((b : ℝ) + 1) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one]; ring
    _ ≤ W ^ (1 / κ * K.Dstar) := by
        apply Real.rpow_le_rpow_of_exponent_le hW
        have := h.Dstar_div
        rw [one_div_mul_eq_div]; linarith

/-- l.550: `L_0 / N' ≪ W^{-1}`: with `L_0 ≤ A^{-2D_*-k} (H_*')^k = W^{-(2D_*+k)/κ} (H_*')^k`
and `N' ≥ c (H_*')^k (δ/W)^{C_Pel}` one gets `L_0/N' ≤ W^{-2} / (c δ^{C_Pel})`. -/
lemma Admissible.L0_div_N'_le {κ : ℝ} (h : K.Admissible κ) {W c δ Hk L0 N' k : ℝ}
    (hW : 1 ≤ W) (hk : 0 ≤ k) (hc : 0 < c) (hδ : 0 < δ) (hHk : 0 < Hk) (hL0' : 0 ≤ L0)
    (hL0 : L0 ≤ W ^ (-((2 * K.Dstar + k) / κ)) * Hk) (hN' : c * Hk * (δ / W) ^ K.Cpel ≤ N') :
    L0 / N' ≤ W ^ (-2 : ℝ) / (c * δ ^ K.Cpel) := by
  have hW0 : 0 < W := by linarith
  set e := (2 * K.Dstar + k) / κ
  have he := h.two_Dstar_add_div k hk
  have hpos : 0 < c * Hk * (δ / W) ^ K.Cpel := by positivity
  have hdiv : (δ / W) ^ K.Cpel = δ ^ K.Cpel * W ^ (-K.Cpel) := by
    rw [Real.div_rpow hδ.le hW0.le, Real.rpow_neg hW0.le, div_eq_mul_inv]
  calc L0 / N' ≤ L0 / (c * Hk * (δ / W) ^ K.Cpel) :=
        div_le_div_of_nonneg_left hL0' hpos hN'
    _ ≤ (W ^ (-e) * Hk) / (c * Hk * (δ / W) ^ K.Cpel) :=
        div_le_div_of_nonneg_right hL0 hpos.le
    _ = W ^ (-e + K.Cpel) / (c * δ ^ K.Cpel) := by
        rw [hdiv, Real.rpow_add hW0, Real.rpow_neg hW0.le K.Cpel]
        have : W ^ K.Cpel ≠ 0 := (Real.rpow_pos_of_pos hW0 _).ne'
        have : δ ^ K.Cpel ≠ 0 := (Real.rpow_pos_of_pos hδ _).ne'
        field_simp
    _ ≤ W ^ (-2 : ℝ) / (c * δ ^ K.Cpel) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hW (by linarith)

/-- The exponent `C_1` of lem:parseval-sharp (l.415) at the application l.556:
`C_1 = (2 D_* + d)/κ + d` (uniform in `1 ≤ k ≤ d`).  With `Q_0 = Q_Pel(δ, d, η)`,
`B_0 = B_Pel(d)` these are the "fixed constants `Q_0, B_0, C_1` independent of `X` and `W`". -/
noncomputable def C1 (K : KappaData) (κ : ℝ) (d : ℕ) : ℝ := (2 * K.Dstar + d) / κ + d

private lemma two_floor_ge {t : ℝ} (ht : 1 ≤ t) : t ≤ 2 * (⌊t⌋₊ : ℝ) := by
  have h0 : 1 ≤ ⌊t⌋₊ := Nat.floor_pos.2 ht
  have h1 : (1 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast h0
  have h2 : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  linarith

/-- **The window of l.556**: `H^k W^{-C_1} ≤ q L_0 ≤ H^k`, for `q = q' W^b`
(`1 ≤ q' ≤ Q_Pel`, `1 ≤ b ≤ B_Pel`), `H_*' = 2⌊H/W⌋`,
`L_0 = ⌊A^{-2D_*-k} (H_*')^k⌋ = ⌊W^{-(2D_*+k)/κ} (H_*')^k⌋`, as soon as `W ≥ max(2, 2^k Q_Pel)`,
`H ≥ W` and `L_0 ≥ 1` (all true for large `X`), with `C_1 = C1 K κ d` for every `k ≤ d`. -/
theorem Admissible.qL0_window {κ : ℝ} (h : K.Admissible κ) {W H Q q' : ℝ} {b k d : ℕ}
    (hW2 : 2 ≤ W) (hWQ : 2 ^ k * Q ≤ W) (hHW : W ≤ H) (hq'1 : 1 ≤ q') (hq' : q' ≤ Q)
    (hb1 : 1 ≤ b) (hb : (b : ℝ) ≤ K.Bpel) (hkd : k ≤ d)
    (hy : 1 ≤ W ^ (-((2 * K.Dstar + k) / κ)) * (2 * (⌊H / W⌋₊ : ℝ)) ^ k) :
    H ^ k * W ^ (-(C1 K κ d)) ≤
        q' * W ^ b * (⌊W ^ (-((2 * K.Dstar + k) / κ)) * (2 * (⌊H / W⌋₊ : ℝ)) ^ k⌋₊ : ℝ) ∧
      q' * W ^ b * (⌊W ^ (-((2 * K.Dstar + k) / κ)) * (2 * (⌊H / W⌋₊ : ℝ)) ^ k⌋₊ : ℝ) ≤
        H ^ k := by
  have hW0 : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hH0 : 0 < H := by linarith
  set e := (2 * K.Dstar + k) / κ with he_def
  set y := W ^ (-e) * (2 * (⌊H / W⌋₊ : ℝ)) ^ k with hy_def
  set L0 := (⌊y⌋₊ : ℝ) with hL0_def
  have hDB := h.Dstar_div
  have hBn := K.Bpel_nonneg
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- `e ≥ 2 D_*/κ > 2 B_Pel + 2`
  have he : 2 * K.Bpel + 2 < e := by
    have : 2 * (K.Dstar / κ) ≤ e := by
      rw [he_def, mul_div_assoc', div_le_div_iff_of_pos_right h.pos]; linarith
    linarith
  have hfl : (⌊H / W⌋₊ : ℝ) ≤ H / W := Nat.floor_le (by positivity)
  have htW : 1 ≤ H / W := by rw [le_div_iff₀ hW0]; linarith
  have hfl2 : H / W ≤ 2 * (⌊H / W⌋₊ : ℝ) := two_floor_ge htW
  have hWb : W ^ b = W ^ (b : ℝ) := (Real.rpow_natCast W b).symm
  constructor
  · -- lower bound: q L_0 ≥ W * (y / 2) ≥ y ≥ W^{-e} (H/W)^k = W^{-(e+k)} H^k ≥ W^{-C_1} H^k
    have hL0y : y ≤ 2 * L0 := two_floor_ge hy
    have hq : W ≤ q' * W ^ b := by
      calc W = 1 * W ^ (1 : ℕ) := by ring
        _ ≤ q' * W ^ b := mul_le_mul hq'1 (pow_le_pow_right₀ hW1 hb1) (by positivity)
              (by linarith)
    have hL0nn : 0 ≤ L0 := Nat.cast_nonneg _
    have h1 : y ≤ q' * W ^ b * L0 := by nlinarith
    have h2 : W ^ (-e) * (H / W) ^ k ≤ y :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hfl2 k)
        (Real.rpow_nonneg hW0.le _)
    have h3 : W ^ (-e) * (H / W) ^ k = H ^ k * W ^ (-(e + k)) := by
      rw [div_pow, neg_add, Real.rpow_add hW0, Real.rpow_neg hW0.le (k : ℝ),
        Real.rpow_natCast]
      field_simp
    have h4 : W ^ (-(C1 K κ d)) ≤ W ^ (-(e + k)) := by
      apply Real.rpow_le_rpow_of_exponent_le hW1
      have hdk : (k : ℝ) ≤ d := by exact_mod_cast hkd
      have : e ≤ (2 * K.Dstar + d) / κ :=
        div_le_div_of_nonneg_right (by linarith) h.pos.le
      unfold C1; linarith
    calc H ^ k * W ^ (-(C1 K κ d)) ≤ H ^ k * W ^ (-(e + k)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ q' * W ^ b * L0 := by rw [← h3]; exact h2.trans h1
  · -- upper bound: q L_0 ≤ Q W^B · W^{-e} 2^k (H/W)^k ≤ (2^k Q) W^{B - e - k} H^k ≤ H^k
    have hL0y : L0 ≤ y := Nat.floor_le (by linarith)
    have hy' : y ≤ W ^ (-e) * (2 * (H / W)) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k)
        (Real.rpow_nonneg hW0.le _)
    have hqb : q' * W ^ b ≤ Q * W ^ K.Bpel := by
      rw [hWb]
      exact mul_le_mul hq' (Real.rpow_le_rpow_of_exponent_le hW1 hb) (by positivity)
        (by linarith)
    have hQ0 : 0 ≤ Q := by linarith
    have hexp : W * (W ^ K.Bpel * W ^ (-e)) ≤ 1 := by
      rw [← Real.rpow_add hW0, ← Real.rpow_one_add' hW0.le (by linarith)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hW1 (by linarith)
    have hkey : 2 ^ k * Q * (W ^ K.Bpel * W ^ (-e)) ≤ 1 := by
      have hpos : 0 ≤ W ^ K.Bpel * W ^ (-e) := by positivity
      calc 2 ^ k * Q * (W ^ K.Bpel * W ^ (-e)) ≤ W * (W ^ K.Bpel * W ^ (-e)) :=
            mul_le_mul_of_nonneg_right hWQ hpos
        _ ≤ 1 := hexp
    have hWk : (2 * (H / W)) ^ k ≤ 2 ^ k * H ^ k := by
      rw [mul_pow, div_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_self (by positivity) (one_le_pow₀ hW1)
    calc q' * W ^ b * L0 ≤ Q * W ^ K.Bpel * (W ^ (-e) * (2 * (H / W)) ^ k) :=
          mul_le_mul hqb (hL0y.trans hy') (Nat.cast_nonneg _) (by positivity)
      _ ≤ Q * W ^ K.Bpel * (W ^ (-e) * (2 ^ k * H ^ k)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hWk (by positivity)
      _ = (2 ^ k * Q * (W ^ K.Bpel * W ^ (-e))) * H ^ k := by ring
      _ ≤ 1 * H ^ k := mul_le_mul_of_nonneg_right hkey (by positivity)
      _ = H ^ k := one_mul _

end KappaData

end Kappa

end H4P.HL.C3
