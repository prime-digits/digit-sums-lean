import Mathlib
import DigitSums.D8Assembly

/-!
# D8 Row 3: Corollary `pv-cor:wg115-B2` from Theorem `pv-thm:wg115-B` (work package D8-B2)

Paper: `papers-staging/D8-central-without-note/central_without_the_note.tex`, Subsection
`pv-sec-wg115` ("The window up to `L - (ln L)^6`"), Theorem `pv-thm:wg115-B`, Corollary
`pv-cor:wg115-B2`, Remark `pv-rem:wg115-B2-sup`.

* Part 0 (truth check of `D8Coverage.CorB2`). `CorB2 T₂` is antitone in the free function `T₂`
  (`corB2_mono`) and is vacuously true for `T₂ L = L + 1` (`corB2_trivial`), since no window
  holds more than `L` transitions. So `CorB2 T₂` alone says nothing; its content is
  `CorB2 T₂` for some `T₂(L) = O((ln L)^4)`, which is how `D8Assembly.conjC_every_large_n'` uses
  it (hypothesis `hT₂`). That form is not vacuous (a window of length `≈ L/3` can carry far more
  than `C (ln L)^4` transitions), and it is what the paper's Corollary claims.
* Part 1. The first conclusion of Theorem `pv-thm:wg115-B` as a named hypothesis `ThmBsup A`,
  with every parameter (`K`, `C_T`, `Δ`, `τ`, `M₀`, `ρ_max`, `m₀`, `T_need`) as printed.
* Part 2. Transition counts are additive over consecutive windows (`Tp_add`), and a pigeonhole
  "first heavy band" lemma (`scan`).
* Part 3. `corB2_of_thmB : ThmBsup 1 → CorB2 T2B2` with the explicit
  `T2B2 L = (⌊log₂ L⌋ + 1) · 2^90 (ln L)^3 ≤ 3 · 2^90 (ln L)^4` (`T2B2_le`): the proof of the
  Corollary (the level argument in its parenthesis), with dyadic levels
  `E = ⌈(ln L)^6⌉ · 2^k` in place of the paper's `E_{k+1} = max(⌈(ln L)^6⌉, ⌊E_k/ln L⌋)`.
* Part 4. Theorem 6.31 (b) with Row 3 discharged down to `ThmBsup 1`
  (`conjC_every_large_n_B2`).
-/

set_option autoImplicit false

namespace DigitSums.D8RowB2

open Finset DigitSums.D8Coverage

/-! ## Part 0: truth check of `CorB2` -/

theorem Tp_le (n L : ℕ) (a b : ℝ) : Tp n L a b ≤ L := by
  unfold Tp
  exact (card_filter_le _ _).trans (by simp)

/-- `CorB2` is antitone in `T₂`: a larger threshold is a weaker statement. -/
theorem corB2_mono {T₂ T₂' : ℕ → ℝ} (hle : ∀ L, T₂ L ≤ T₂' L) (h : CorB2 T₂) : CorB2 T₂' := by
  obtain ⟨L₀, h⟩ := h
  exact ⟨L₀, fun L hL n hn h1 h2 => h L hL n hn h1 ((hle L).trans h2)⟩

/-- **`CorB2` with a free `T₂` is vacuous**: for `T₂ L = L + 1` its hypothesis never holds.
Hence `CorB2` carries content only together with a growth bound on `T₂`, as in
`D8Assembly.conjC_every_large_n'` (`T₂ L ≤ C_IV (ln L)^4`). -/
theorem corB2_trivial : CorB2 (fun L => (L : ℝ) + 1) := by
  refine ⟨0, fun L _ n _ _ h2 => ?_⟩
  have : (Tp n L (c2L3 L) ((L : ℝ) - cLog6 L) : ℝ) ≤ L := by exact_mod_cast Tp_le _ _ _ _
  exfalso; simp only at h2; linarith

/-! ## Part 1: Theorem `pv-thm:wg115-B` (first conclusion) as a named hypothesis -/

/-- `K = 2^17 (A + 10)^{1/2}` (Proposition `pv-prop:wg115-RB`). -/
noncomputable def Kc (A : ℝ) : ℝ := 2 ^ 17 * Real.sqrt (A + 10)

/-- `C_T = 8 π² e² K²` (Proposition `pv-prop:wg115-RB`). -/
noncomputable def CT (A : ℝ) : ℝ := 8 * Real.pi ^ 2 * Real.exp 1 ^ 2 * Kc A ^ 2

/-- `η = K (ln L / L)^{1/2}`. -/
noncomputable def etaB (A : ℝ) (L : ℕ) : ℝ := Kc A * Real.sqrt (Real.log L / L)

/-- `Δ = (3 C_T (ln L)² + (A + 1) ln L) / ln 2`. -/
noncomputable def Delta (A : ℝ) (L : ℕ) : ℝ :=
  (3 * CT A * Real.log L ^ 2 + (A + 1) * Real.log L) / Real.log 2

/-- Input V's constants `C_V = 8`, `c₁ = 2^{-29}`, `c₂ = 1/8`. -/
def CV : ℝ := 8
noncomputable def c1 : ℝ := 1 / 2 ^ 29
noncomputable def c2 : ℝ := 1 / 8

/-- `Δ + C_V log₂ L + 2`. -/
noncomputable def Yb (A : ℝ) (L : ℕ) : ℝ := Delta A L + CV * Real.logb 2 L + 2

/-- `τ = ⌈(Δ + C_V log₂ L + 2)/c₂⌉`. -/
noncomputable def tauB (A : ℝ) (L : ℕ) : ℕ := ⌈Yb A L / c2⌉₊

/-- `M₀ = ⌈(Δ + C_V log₂ L + 2) ln 2 / c₁⌉ + 16`. -/
noncomputable def M0B (A : ℝ) (L : ℕ) : ℕ := ⌈Yb A L * Real.log 2 / c1⌉₊ + 16

/-- `ρ_max = ⌊E/40⌋`, `E = L - σ_b`. -/
def rhoMax (L σb : ℕ) : ℕ := (L - σb) / 40

/-- `m₀ = max(14, ⌈(σ_b - σ_a)/ρ_max⌉)`. -/
noncomputable def m0B (L σa σb : ℕ) : ℕ :=
  max 14 ⌈((σb : ℝ) - σa) / (rhoMax L σb : ℝ)⌉₊

/-- `T_need = (m₀ + 14 ⌈log_{10/3} L⌉) M₀ + 20 τ + 30`. -/
noncomputable def TneedB (A : ℝ) (L σa σb : ℕ) : ℕ :=
  (m0B L σa σb + 14 * ⌈Real.logb (10 / 3) L⌉₊) * M0B A L + 20 * tauB A L + 30

/-- **Paper: D8 Subsection 6.2, Theorem `pv-thm:wg115-B`, first conclusion** (label
`pv-thm:wg115-B`; provisional, "rests on Proposition `pviv-prop:inputV` and Theorems N, Z").
"Let `A ≥ 1`, `Δ = (3C_T(ln L)²+(A+1) ln L)/ln 2`, `τ = ⌈(Δ+C_V log₂L+2)/c₂⌉` and
`M₀ = ⌈(Δ+C_V log₂L+2) ln 2/c₁⌉+16`. Let `σ_a < σ_b`, `E = L-σ_b`, `ρ_max = ⌊E/40⌋`,
`m₀ = max(14,⌈(σ_b-σ_a)/ρ_max⌉)` and `T_need = (m₀+14⌈log_{10/3}L⌉)M₀+20τ+30`. Suppose
`⌈2L/3⌉ ≤ σ_a`, `ρ_max ≥ 2τ+2`, `T(n;[σ_a,σ_b)) ≥ T_need`, `E ≥ 80τ+120` and
`E ≥ 16(T(n;[⌈L/2⌉,σ_a))+T_need+2) log₂(4L)+8Δ+8(C_V+4) log₂(4L)`. Then for `L ≥ L_B(A)`,
`sup_{|δ|≤η} |S_n(1/2+δ)| ≤ 4nL^{-A-1}`" (with `K = 2^17(A+10)^{1/2}`, `η = K(ln L/L)^{1/2}`,
`C_T = 8π²e²K²` from Proposition `pv-prop:wg115-RB`, and `C_V = 8`, `c₁ = 2^{-29}`, `c₂ = 1/8`
from Input V). `T` is the Subsection 6.1 count (`Tp`), `n ∈ [2^{L-1}, 2^L)`.
Only the first conclusion is stated; the second ("`n = p + m` with `s(p) = s(m)`") is not used
for Row 3. The paper's proof of this first conclusion uses Input V and Proposition
`pv-prop:wg115-RB`; Theorems N and Z enter only the second conclusion. -/
def ThmBsup (A : ℝ) : Prop :=
  ∃ LB : ℕ, ∀ L ≥ LB, ∀ n : ℕ, InRange n L → ∀ σa σb : ℕ,
    c2L3 L ≤ σa → σa < σb → 2 * tauB A L + 2 ≤ rhoMax L σb →
    (TneedB A L σa σb : ℝ) ≤ (Tp n L σa σb : ℝ) →
    80 * tauB A L + 120 ≤ L - σb →
    16 * ((Tp n L (cL2 L) σa : ℝ) + TneedB A L σa σb + 2) * Real.logb 2 (4 * L)
        + 8 * Delta A L + 8 * (CV + 4) * Real.logb 2 (4 * L) ≤ ((L - σb : ℕ) : ℝ) →
    ∀ δ : ℝ, |δ| ≤ etaB A L → ‖D8Coverage.Sn n (1 / 2 + δ)‖ ≤ 4 * n * (L : ℝ) ^ (-A - 1)

/-! ## Part 2: additivity of transition counts and the first heavy band -/

theorem Tp_add (n L : ℕ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Tp n L a c = Tp n L a b + Tp n L b c := by
  unfold Tp
  simp only [card_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h1 : (p : ℝ) < b
  · by_cases h2 : a ≤ (p : ℝ)
    · simp [h1, h2, not_le.2 h1, lt_of_lt_of_le h1 hbc]
    · simp [h2, not_le.2 h1]
  · have h1' : b ≤ (p : ℝ) := not_lt.1 h1
    simp [h1, h1', le_trans hab h1']

theorem Tp_eq_zero (n L : ℕ) {a b : ℝ} (h : b ≤ a) : Tp n L a b = 0 := by
  unfold Tp
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro p - ⟨h1, h2, -⟩
  linarith

/-- Counts over consecutive cut points add up. -/
theorem Tp_sum (n L : ℕ) (b : ℕ → ℕ) (hb : ∀ i, b i ≤ b (i + 1)) (J : ℕ) :
    Tp n L (b 0) (b J) = ∑ i ∈ range J, Tp n L (b i) (b (i + 1)) := by
  induction J with
  | zero => simp [Tp_eq_zero]
  | succ J ih =>
    have hmono : ∀ j, b 0 ≤ b j := by
      intro j; induction j with
      | zero => exact le_rfl
      | succ j ihj => exact ihj.trans (hb j)
    rw [sum_range_succ, ← ih]
    exact Tp_add n L (by exact_mod_cast hmono J) (by exact_mod_cast hb J)

/-- **The first heavy band.** If `J ≥ 1` bands carry at least `J T` in total, some band `i`
carries at least `T` and the bands below it carry at most `i T` together. -/
theorem scan (g : ℕ → ℝ) (T : ℝ) (J : ℕ) (hJ : 1 ≤ J)
    (hsum : (J : ℝ) * T ≤ ∑ i ∈ range J, g i) :
    ∃ i < J, T ≤ g i ∧ ∑ j ∈ range i, g j ≤ i * T := by
  have hex : ∃ i, i < J ∧ T ≤ g i := by
    by_contra h
    push Not at h
    have : ∑ i ∈ range J, g i < ∑ _i ∈ range J, T :=
      sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) (fun i hi => h i (mem_range.1 hi))
    simp at this; linarith
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  have : ∑ j ∈ range (Nat.find hex), g j ≤ ∑ _j ∈ range (Nat.find hex), T := by
    apply sum_le_sum
    intro j hj
    have hj' := mem_range.1 hj
    have hn := Nat.find_min hex hj'
    have hjJ : j < J := lt_trans hj' (Nat.find_spec hex).1
    push Not at hn
    exact (hn hjJ).le
  simpa using this

/-! ## Part 3: Corollary `pv-cor:wg115-B2` from Theorem `pv-thm:wg115-B` -/

theorem log_two_bounds : 0.69 < Real.log 2 ∧ Real.log 2 < 1 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> linarith

theorem one_le_log_ten_thirds : 1 ≤ Real.log (10 / 3) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem Kc_one_sq : Kc 1 ^ 2 = 2 ^ 34 * 11 := by
  unfold Kc
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem CT_one_le : CT 1 ≤ 2 ^ 47 := by
  unfold CT
  rw [Kc_one_sq]
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have h1 : Real.pi ^ 2 ≤ 3.15 ^ 2 := pow_le_pow_left₀ hp0.le hp.le 2
  have h2 : Real.exp 1 ^ 2 ≤ 2.72 ^ 2 := pow_le_pow_left₀ he0.le (by linarith) 2
  have h3 : Real.pi ^ 2 * Real.exp 1 ^ 2 ≤ 3.15 ^ 2 * 2.72 ^ 2 :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  nlinarith

theorem CT_one_nonneg : 0 ≤ CT 1 := by unfold CT; positivity

/-- All parameters of Theorem B at `A = 1`, bounded by powers of `x = ln L`. -/
theorem params_bound (L : ℕ) (hx : 1 ≤ Real.log L) :
    Delta 1 L ≤ 2 ^ 51 * Real.log L ^ 2 ∧ 0 ≤ Delta 1 L ∧
    (tauB 1 L : ℝ) ≤ 2 ^ 56 * Real.log L ^ 2 ∧
    (M0B 1 L : ℝ) ≤ 2 ^ 82 * Real.log L ^ 2 ∧
    (⌈Real.logb (10 / 3) L⌉₊ : ℝ) ≤ 2 * Real.log L ∧
    Real.logb 2 (4 * L) ≤ 4 * Real.log L ∧ 0 ≤ Real.logb 2 (4 * L) := by
  set x := Real.log L with hxd
  obtain ⟨hl2a, hl2b⟩ := log_two_bounds
  have hl2 : 0 < Real.log 2 := by linarith
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hC := CT_one_le
  have hC0 := CT_one_nonneg
  have hLpos : (0 : ℝ) < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp [hxd] at hx; linarith
    · exact_mod_cast h
  -- Δ
  have hD : Delta 1 L ≤ 2 ^ 51 * x ^ 2 := by
    unfold Delta
    rw [div_le_iff₀ hl2]
    have h1 : CT 1 * x ^ 2 ≤ 2 ^ 47 * x ^ 2 := mul_le_mul_of_nonneg_right hC (by positivity)
    have h2 : 2 ^ 51 * x ^ 2 * 0.69 ≤ 2 ^ 51 * x ^ 2 * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl2a.le (by positivity)
    nlinarith
  have hD0 : 0 ≤ Delta 1 L := by unfold Delta; apply div_nonneg _ hl2.le; nlinarith
  -- log₂ L
  have hlb : Real.logb 2 L ≤ 2 * x := by
    unfold Real.logb
    rw [div_le_iff₀ hl2]; nlinarith
  have hlb0 : 0 ≤ Real.logb 2 L := by unfold Real.logb; exact div_nonneg (by linarith) hl2.le
  have hY : Yb 1 L ≤ 2 ^ 52 * x ^ 2 := by unfold Yb CV; nlinarith
  have hY0 : 0 ≤ Yb 1 L := by unfold Yb CV; positivity
  refine ⟨hD, hD0, ?_, ?_, ?_, ?_, ?_⟩
  · unfold tauB c2
    have := Nat.ceil_lt_add_one (R := ℝ) (show 0 ≤ Yb 1 L / (1 / 8) by positivity)
    have hx1 : 1 ≤ x ^ 2 := by nlinarith
    rw [div_div_eq_mul_div, div_one] at this ⊢
    nlinarith
  · unfold M0B c1
    have := Nat.ceil_lt_add_one (R := ℝ)
      (show 0 ≤ Yb 1 L * Real.log 2 / (1 / 2 ^ 29) by positivity)
    rw [div_div_eq_mul_div, div_one] at this ⊢
    push_cast
    have hx1 : 1 ≤ x ^ 2 := by nlinarith
    have h1 : Yb 1 L * Real.log 2 ≤ Yb 1 L := by nlinarith
    nlinarith
  · have hl3 := one_le_log_ten_thirds
    have h0 : 0 ≤ Real.logb (10 / 3) L := by unfold Real.logb; exact div_nonneg (by linarith) (by linarith)
    have := Nat.ceil_lt_add_one (R := ℝ) h0
    have h1 : Real.logb (10 / 3) L ≤ x := by
      unfold Real.logb; rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hl3 (show 0 ≤ x by linarith)]
    linarith
  · have h4 : Real.log (4 * L) = 2 * Real.log 2 + x := by
      rw [Real.log_mul (by norm_num) hLpos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    unfold Real.logb
    rw [h4, div_le_iff₀ hl2]; nlinarith
  · unfold Real.logb
    apply div_nonneg _ hl2.le
    have hL1 : (1 : ℝ) ≤ L := by
      have : 0 < L := by exact_mod_cast hLpos
      exact_mod_cast this
    exact Real.log_nonneg (by linarith)

/-- `L` is large: `ln L ≥ 2^100`, `(ln L)^6 ≤ L/6`, `L ≥ 12`. -/
theorem large_L : ∃ L₁ : ℕ, ∀ L ≥ L₁,
    (2 : ℝ) ^ 100 ≤ Real.log L ∧ Real.log L ^ 6 ≤ (L : ℝ) / 6 ∧ (12 : ℝ) ≤ L := by
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 6 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have e1 := h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 6 by norm_num))
  have e2 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    ((2 : ℝ) ^ 100)
  have e3 := Filter.eventually_ge_atTop (12 : ℕ)
  obtain ⟨L₁, h⟩ := Filter.eventually_atTop.1 ((e1.and e2).and e3)
  refine ⟨L₁, fun L hL => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h L hL
  simp only [Function.comp, one_mul, add_zero] at h1 h2
  have h3' : (12 : ℝ) ≤ L := by exact_mod_cast h3
  refine ⟨h2, ?_, h3'⟩
  rw [div_lt_iff₀ (by linarith)] at h1
  linarith

/-- The threshold of Row 3 used here: `T₂(L) = (⌊log₂ L⌋ + 1) · 2^90 (ln L)^3`. -/
noncomputable def T2B2 (L : ℕ) : ℝ := ((Nat.log 2 L + 1 : ℕ) : ℝ) * (2 ^ 90 * Real.log L ^ 3)

theorem natLog_le (L : ℕ) (hx : 1 ≤ Real.log L) : ((Nat.log 2 L : ℕ) : ℝ) ≤ 2 * Real.log L := by
  obtain ⟨hl2a, -⟩ := log_two_bounds
  have hL : L ≠ 0 := by rintro rfl; simp at hx; linarith
  have hp : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 hL
  have hp' : ((2 : ℝ) ^ Nat.log 2 L) ≤ L := by exact_mod_cast hp
  have := Real.log_le_log (by positivity) hp'
  rw [Real.log_pow] at this
  nlinarith

/-- `T₂(L) ≤ 3 · 2^90 (ln L)^4` once `ln L ≥ 1` (that is, `L ≥ 3`). -/
theorem T2B2_le (L : ℕ) (hx : 1 ≤ Real.log L) : T2B2 L ≤ 3 * 2 ^ 90 * Real.log L ^ 4 := by
  unfold T2B2
  have h := natLog_le L hx
  push_cast
  have h3 : 0 ≤ 2 ^ 90 * Real.log L ^ 3 := by positivity
  have : ((Nat.log 2 L : ℝ) + 1) * (2 ^ 90 * Real.log L ^ 3) ≤
      (3 * Real.log L) * (2 ^ 90 * Real.log L ^ 3) :=
    mul_le_mul_of_nonneg_right (by linarith) h3
  nlinarith

/-- `L^{-1-1} = 1/L²`, so Theorem B's bound at `A = 1` is `NearHalf`'s `4 n / L²`. -/
theorem rpow_neg_two (L : ℕ) (n : ℕ) : 4 * (n : ℝ) * (L : ℝ) ^ (-(1 : ℝ) - 1) = 4 * n / (L : ℝ) ^ 2 := by
  rw [show (-(1 : ℝ) - 1) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
    Real.rpow_natCast, div_eq_mul_inv]

theorem etaB_one (L : ℕ) : etaB 1 L = 2 ^ 17 * Real.sqrt 11 * Real.sqrt (Real.log L / L) := by
  unfold etaB Kc; norm_num

/-- Theorem B's conclusion at `A = 1` is `NearHalf` with `K = 2^17 √11`, `C = 4`. -/
theorem nearHalf_of_bound {n L : ℕ}
    (h : ∀ δ : ℝ, |δ| ≤ etaB 1 L → ‖D8Coverage.Sn n (1 / 2 + δ)‖ ≤ 4 * n * (L : ℝ) ^ (-(1 : ℝ) - 1)) :
    NearHalf n L (2 ^ 17 * Real.sqrt 11) 4 := by
  unfold NearHalf
  intro β hβ
  have h' := h β (by rw [etaB_one]; exact hβ)
  rw [rpow_neg_two] at h'
  exact h'

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **Paper: D8 Subsection 6.2, Corollary `pv-cor:wg115-B2` with Remark `pv-rem:wg115-B2-sup`,
`A = 1`** (labels `pv-cor:wg115-B2`, `pv-rem:wg115-B2-sup`). From the first conclusion of
Theorem `pv-thm:wg115-B` at `A = 1` (`ThmBsup 1`, a hypothesis), Row 3's input `CorB2` holds
with the explicit `T₂ = T2B2 = O((ln L)^4)` (`T2B2_le`): every `n ∈ [2^{L-1}, 2^L)` with
`T(n; [⌈L/2⌉, ⌈2L/3⌉)) ≤ (ln L)^3` and `T(n; [⌈2L/3⌉, L - ⌈(ln L)^6⌉)) ≥ T₂(L)` (6.1 count) has
`|S_n(1/2+β)| ≤ 4 n L^{-2}` for `|β| ≤ 2^17 √11 (ln L/L)^{1/2}`.
Covered: the level argument of the Corollary (dyadic levels `E = ⌈(ln L)^6⌉ 2^k`, the first band
with `2^90 (ln L)^3` transitions, and the check of all six hypotheses of Theorem B at that band
for large `L`). Not covered: Theorem B itself (Input V, Proposition `pv-prop:wg115-RB`). -/
theorem corB2_of_thmB (hB : ThmBsup 1) : CorB2 T2B2 := by
  obtain ⟨LB, hB⟩ := hB
  obtain ⟨L1, hL1⟩ := large_L
  refine ⟨max LB L1, fun L hL n hn h3 h4 => ?_⟩
  have hLB : LB ≤ L := le_of_max_le_left hL
  obtain ⟨hx, hx6, hL12⟩ := hL1 L (le_of_max_le_right hL)
  have hx1 : 1 ≤ Real.log L := le_trans (by norm_num) hx
  obtain ⟨hD, hD0, htau, hM0, hlog103, hlb4, hlb40⟩ := params_bound L hx1
  have hJx := natLog_le L hx1
  set x := Real.log L with hxdef
  have hx0 : 0 ≤ x := by linarith
  -- powers of x
  have p2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have p3 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
  have p4 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
  have p5 : x ^ 4 ≤ x ^ 5 := pow_le_pow_right₀ hx1 (by norm_num)
  have p12 : x ≤ x ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hx0 hx1
  have p6 : 2 ^ 100 * x ^ 5 ≤ x ^ 6 := by
    have : x ^ 6 = x * x ^ 5 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hx (by positivity)
  clear hx
  -- the cut points
  set c6 := cLog6 L with hc6def
  have hc6a : x ^ 6 ≤ c6 := Nat.le_ceil _
  have hc6b : (c6 : ℝ) < x ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
  set c23 := c2L3 L with hc23def
  have hc23 : (c23 : ℝ) < 2 * L / 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hfit : c23 + c6 ≤ L := by
    have : (c23 : ℝ) + c6 ≤ L := by linarith
    exact_mod_cast this
  have hc6pos : 1 ≤ c6 := by
    have : (1 : ℝ) ≤ c6 := le_trans (one_le_pow₀ hx1) hc6a
    exact_mod_cast this
  set J := Nat.log 2 L + 1 with hJ
  set b : ℕ → ℕ := fun i => max c23 (L - c6 * 2 ^ (J - i)) with hbdef
  have hb0 : b 0 = c23 := by
    have h1 : L < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) L
    have h2 : L ≤ c6 * 2 ^ J := le_trans h1.le (Nat.le_mul_of_pos_left _ hc6pos)
    simp only [hbdef, Nat.sub_zero]
    rw [Nat.sub_eq_zero_of_le h2]; simp
  have hbJ : b J = L - c6 := by
    simp only [hbdef, Nat.sub_self, pow_zero, mul_one]; exact max_eq_right (by omega)
  have hbm : ∀ i, b i ≤ b (i + 1) := by
    intro i; simp only [hbdef]
    apply max_le_max le_rfl
    apply Nat.sub_le_sub_left
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsum := Tp_sum n L b hbm J
  set T1 : ℝ := 2 ^ 90 * x ^ 3 with hT1
  have h4' : (J : ℝ) * T1 ≤ ∑ i ∈ range J, (Tp n L (b i) (b (i + 1)) : ℝ) := by
    have e1 : ((L : ℝ) - (cLog6 L : ℝ)) = ((b J : ℕ) : ℝ) := by
      rw [hbJ, Nat.cast_sub (by omega)]
    have e2 : ((c2L3 L : ℕ) : ℝ) = ((b 0 : ℕ) : ℝ) := by rw [hb0]
    rw [e1, e2, hsum] at h4
    push_cast at h4
    exact h4
  obtain ⟨i, hiJ, hheavy, hlow⟩ := scan (fun i => (Tp n L (b i) (b (i + 1)) : ℝ)) T1 J (by omega) h4'
  have hT1pos : 0 < T1 := by positivity
  have hlt : b i < b (i + 1) := by
    by_contra hc
    push Not at hc
    have := Tp_eq_zero n L (a := (b i : ℝ)) (b := (b (i + 1) : ℝ)) (by exact_mod_cast hc)
    rw [this] at hheavy; simp at hheavy; linarith
  set e := c6 * 2 ^ (J - (i + 1)) with he
  have hσa0 : c23 ≤ b i := le_max_left _ _
  have hσb : b (i + 1) = L - e ∧ c23 < L - e := by
    have hb1 : b (i + 1) = max c23 (L - e) := rfl
    rcases max_cases c23 (L - e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hb1, h1] at hlt; omega
    · rw [hb1, h1]; exact ⟨rfl, h2⟩
  have h2e : c6 * 2 ^ (J - i) = 2 * e := by
    rw [he, show J - i = J - (i + 1) + 1 by omega, pow_succ]; ring
  have hσa : L - 2 * e ≤ b i := by
    have : L - c6 * 2 ^ (J - i) ≤ b i := le_max_right _ _
    rwa [h2e] at this
  have he1 : c6 ≤ e := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hE : L - b (i + 1) = e := by omega
  have hdiff : b (i + 1) - b i ≤ e := by omega
  have heR : x ^ 6 ≤ (e : ℝ) := le_trans hc6a (by exact_mod_cast he1)
  -- τ and ρ_max
  have hτ80 : 80 * tauB 1 L + 120 ≤ e := by
    have : (80 * tauB 1 L + 120 : ℕ) ≤ (e : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have hρ : 2 * tauB 1 L + 2 ≤ rhoMax L (b (i + 1)) := by
    unfold rhoMax; rw [hE]; apply (Nat.le_div_iff_mul_le (by norm_num)).2; omega
  -- m₀ ≤ 41
  have he1600 : 1600 ≤ e := by
    have : (1600 : ℝ) ≤ e := by nlinarith
    exact_mod_cast this
  have hm0 : m0B L (b i) (b (i + 1)) ≤ 41 := by
    unfold m0B
    apply max_le (by norm_num)
    apply Nat.ceil_le.2
    have hρ1 : 40 ≤ rhoMax L (b (i + 1)) := by unfold rhoMax; rw [hE]; omega
    have hρpos : (0 : ℝ) < (rhoMax L (b (i + 1)) : ℝ) := by
      have : (0 : ℝ) < 40 := by norm_num
      exact lt_of_lt_of_le this (by exact_mod_cast hρ1)
    rw [div_le_iff₀ hρpos, ← Nat.cast_sub hlt.le]
    have : b (i + 1) - b i ≤ 41 * rhoMax L (b (i + 1)) := by unfold rhoMax; rw [hE]; omega
    exact_mod_cast this
  -- T_need ≤ 2^89 x^3
  have hTn : (TneedB 1 L (b i) (b (i + 1)) : ℝ) ≤ 2 ^ 89 * x ^ 3 := by
    unfold TneedB
    push_cast
    have hm0' : (m0B L (b i) (b (i + 1)) : ℝ) ≤ 41 := by exact_mod_cast hm0
    have hA : (m0B L (b i) (b (i + 1)) : ℝ) + 14 * (⌈Real.logb (10 / 3) L⌉₊ : ℝ) ≤ 69 * x := by
      linarith
    have hB' : ((m0B L (b i) (b (i + 1)) : ℝ) + 14 * (⌈Real.logb (10 / 3) L⌉₊ : ℝ)) *
        (M0B 1 L : ℝ) ≤ (69 * x) * (2 ^ 82 * x ^ 2) :=
      mul_le_mul hA hM0 (by positivity) (by positivity)
    have : (69 * x) * (2 ^ 82 * x ^ 2) = 69 * 2 ^ 82 * x ^ 3 := by ring
    nlinarith
  have hTneed : (TneedB 1 L (b i) (b (i + 1)) : ℝ) ≤ (Tp n L (b i) (b (i + 1)) : ℝ) := by
    nlinarith
  -- the count below σ_a
  have hcl : ((cL2 L : ℕ) : ℝ) ≤ ((c2L3 L : ℕ) : ℝ) := by
    exact_mod_cast Nat.ceil_mono (by
      have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
      linarith)
  have hlowsum : (Tp n L (c2L3 L) (b i) : ℝ) ≤ i * T1 := by
    have := Tp_sum n L b hbm i
    rw [hb0] at this
    rw [this]; push_cast; exact hlow
  have hbelow : (Tp n L (cL2 L) (b i) : ℝ) ≤ 2 ^ 92 * x ^ 4 := by
    rw [Tp_add n L hcl (by exact_mod_cast hσa0)]
    push_cast
    have hi : (i : ℝ) ≤ 3 * x := by
      have : (i : ℝ) + 1 ≤ J := by exact_mod_cast hiJ
      push_cast [hJ] at this; linarith
    have : (i : ℝ) * T1 ≤ (3 * x) * T1 := mul_le_mul_of_nonneg_right hi hT1pos.le
    have : (3 * x) * T1 = 3 * 2 ^ 90 * x ^ 4 := by rw [hT1]; ring
    nlinarith
  -- the condition on E
  have hEc : 16 * ((Tp n L (cL2 L) (b i) : ℝ) + TneedB 1 L (b i) (b (i + 1)) + 2) *
        Real.logb 2 (4 * L) + 8 * Delta 1 L + 8 * (CV + 4) * Real.logb 2 (4 * L)
        ≤ ((L - b (i + 1) : ℕ) : ℝ) := by
    rw [hE]
    unfold CV
    have hP : (Tp n L (cL2 L) (b i) : ℝ) + TneedB 1 L (b i) (b (i + 1)) + 2 ≤ 2 ^ 93 * x ^ 4 := by
      nlinarith
    have hP0 : 0 ≤ (Tp n L (cL2 L) (b i) : ℝ) + TneedB 1 L (b i) (b (i + 1)) + 2 := by positivity
    have h1 : ((Tp n L (cL2 L) (b i) : ℝ) + TneedB 1 L (b i) (b (i + 1)) + 2) *
        Real.logb 2 (4 * L) ≤ (2 ^ 93 * x ^ 4) * (4 * x) :=
      mul_le_mul hP hlb4 hlb40 (by positivity)
    have : (2 ^ 93 * x ^ 4) * (4 * x) = 2 ^ 95 * x ^ 5 := by ring
    nlinarith
  have hτ' : 80 * tauB 1 L + 120 ≤ L - b (i + 1) := by rw [hE]; exact hτ80
  exact nearHalf_of_bound (hB L hLB n hn (b i) (b (i + 1)) hσa0 hlt hρ hTneed hτ' hEc)

/-! ## Part 4: Theorem 6.31 (b) with Row 3 reduced to Theorem B -/

/-- **Paper: D8 Section 6.4, Theorem `pvcc-thm:conjC-all-n` (b)**, as
`D8Assembly.conjC_every_large_n'` with Row 3's hypothesis `CorB2` replaced by the first
conclusion of Theorem `pv-thm:wg115-B` at `A = 1` (`ThmBsup 1`) and `C_IV = 3 · 2^90`.
Remaining hypotheses: `ThmRpoly`, `WSNearHalf 1`, `ThmBsup 1`, `MidBand`, `Residual`, `CorZ`. -/
theorem conjC_every_large_n_B2 (κ C₄ : ℝ)
    (h1 : D8Coverage.ThmRpoly κ) (hW : D8Assembly.WSNearHalf 1) (hB : ThmBsup 1)
    (h4 : MidBand (3 * 2 ^ 90 + 1) C₄) (h5 : Residual κ (3 * 2 ^ 90 + 1) C₄)
    (hZ : D8Interfaces.CorZ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → NonExc n → ConjCBound n L := by
  refine D8Assembly.conjC_every_large_n' κ (3 * 2 ^ 90) C₄ T2B2 ⟨3, fun L hL => ?_⟩ h1 hW
    (corB2_of_thmB hB) h4 h5 hZ
  apply T2B2_le
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have : (3 : ℝ) ≤ L := by exact_mod_cast hL
  linarith

#print axioms corB2_mono
#print axioms corB2_trivial
#print axioms Tp_add
#print axioms scan
#print axioms T2B2_le
#print axioms corB2_of_thmB
#print axioms conjC_every_large_n_B2

end DigitSums.D8RowB2
