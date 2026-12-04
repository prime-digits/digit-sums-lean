import Mathlib

/-!
# D11: parameter bookkeeping and exponent inequalities (work package W1a)

Paper: `papers/D11-level-half/level_half.tex` ("Well-Factorable Digital Bombieri–Vinogradov at
Level 1/2 − ε and All-N Digital Chen's Theorem").

Every parameter of §1.1 (eq:params_split – eq:params_E) is a power `X^{e}` or `g^{n}`.  We record
it by its exponent: a real number `e` (in units of `log X`) or an integer `n` (in units of
`log g`, with `ℓ := δ L = δ log_g X`, so that `g^{c ℓ} = X^{c δ}`).  All statements below are
statements about these exponents, linear in `δ`; they are proved by `linarith`, `nlinarith`,
`norm_num` or by elementary floor/ceiling facts.

Conventions for exponents (all in units of `log X`):
* `m = log_X M`, `k = log_X K`, `a₁ = log_X D₁'`, `a₂ = log_X D₂'`, `b = log_X g₀` (`0 ≤ b ≤ 0.0005δ`),
  `t = log_X D̃₂`, `Ae = log_X A`, `μ = log_X M₁'`, `n = log_X D₁^{new}`;
* constant factors (`2`, `16`, `g`, `log X`) are not tracked: the paper's claims are of the form
  `≪ X^{cδ}` and constants are absorbed.  Where the paper's claim is an exact power and only holds
  up to a constant, we say so.

Lines quoted (e.g. "l.95") are line numbers of `level_half.tex` (29 Nov 2026 version).

What is covered: every exponent comparison used in §§1–6 and §7.5 that we found (list in the
report `notes/round4-2026-11-25/lean-ledger/reports/W1a.md`).  What is *not* covered: the
analytic inequalities themselves (Erdős–Turán, van der Corput, Koksma–Hlawka, Gowers–Cauchy–
Schwarz, the linear sieve functions, the Polymath `M_k` computation); where their output is a
number used downstream, the number enters as an explicit hypothesis.

Claims that FAIL as stated are recorded as theorems whose statement is the negation (names
contain `_fails`); all of them are minor (the downstream argument survives), see the report.
-/

namespace DigitSums
namespace D11Params

noncomputable section

/-! ## §1.1: global parameters -/

/-- Paper: D11 §1.1, l.88: `ε ∈ (0, 10^{-3})`, `δ := ε/36 ∈ (0, 2.78·10^{-5})`. -/
theorem delta_range {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 1000) :
    0 < ε / 36 ∧ ε / 36 < 2.78e-5 ∧ ε / 36 < 1 / 36000 := by
  refine ⟨by positivity, by linarith, by linarith⟩

/-- Exponent of the level `D = X^{1/2 - 36δ}` (eq:params_split, l.90). -/
def eD (δ : ℝ) : ℝ := 1 / 2 - 36 * δ

/-- Exponent of `D₂ := M X^{-1/2 + 26δ}` (§3, l.135). -/
def eD2 (δ m : ℝ) : ℝ := m - 1 / 2 + 26 * δ

/-- Exponent of `D₁ := D / D₂`. -/
def eD1 (δ m : ℝ) : ℝ := eD δ - eD2 δ m

/-- An admissible dyadic Type II box `(M, K)` of Theorem `thm:bilinear_typeII` (l.43), after the
symmetry `M ≥ K` of §3: `X^{1-δ/100} ≤ MK ≤ X`, `K ≥ X^{94δ}`, with `δ < 1/36000`. -/
def Box (δ m k : ℝ) : Prop :=
  0 < δ ∧ δ < 1 / 36000 ∧ 1 - δ / 100 ≤ m + k ∧ m + k ≤ 1 ∧ k ≤ m ∧ 94 * δ ≤ k

/-- Paper: D11 §1.1 eq:params_split (l.90) and §3 (l.135): `D₁ D₂ = D = X^{1/2 - ε}` with
`ε = 36δ`. -/
theorem split_product (δ m : ℝ) : eD1 δ m + eD2 δ m = eD δ ∧ eD δ = 1 / 2 - 36 * δ := by
  unfold eD1; exact ⟨by ring, rfl⟩

/-- Paper: D11 eq:params_split (l.90): when `MK = X`, `D₁ = K X^{-62δ}` and
`D₂ = D/D₁ = M X^{-1/2 + 26δ}`. -/
theorem split_exact (δ m k : ℝ) (h : m + k = 1) :
    eD1 δ m = k - 62 * δ ∧ eD δ - (k - 62 * δ) = eD2 δ m := by
  unfold eD1 eD2 eD; constructor <;> linarith

/-- Paper: D11 §3, l.135: `D₁ ∈ [K X^{-62δ}, K X^{-61.99δ}]` for every admissible box, and
`D₁ D₂² = D D₂ = M X^{-10δ}` (l.137), whence the progression length `T = ⌊M/q⌋ ≥ X^{10δ}`
(up to the constant from `q < 8 D₁' D₂'²`). -/
theorem split_D1_range {δ m k : ℝ} (h : Box δ m k) :
    k - 62 * δ ≤ eD1 δ m ∧ eD1 δ m ≤ k - 61.99 * δ ∧ eD1 δ m + 2 * eD2 δ m = m - 10 * δ ∧
      m - (eD1 δ m + 2 * eD2 δ m) = 10 * δ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  unfold eD1 eD2 eD
  refine ⟨by linarith, by linarith, by ring, by ring⟩

/-- Paper: D11 §3, l.135: `D₂ ≥ X^{26δ} > 1` — true only up to `X^{-δ/200}`: what holds for every
admissible box is `D₂ ≥ X^{25.995δ}`, together with `D₁ ≥ X^{32δ}`, `K ≤ X^{1/2}`,
`M ≥ X^{1/2 - δ/200}`. -/
theorem split_positive {δ m k : ℝ} (h : Box δ m k) :
    25.995 * δ ≤ eD2 δ m ∧ 32 * δ ≤ eD1 δ m ∧ k ≤ 1 / 2 ∧ 1 / 2 - δ / 200 ≤ m := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  unfold eD1 eD2 eD
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Minor slip (FAILS as stated).** Paper: D11 §3, l.133: "By `m ↔ k` symmetry, assume
`M ≥ X^{1/2} ≥ K`", and l.135 "`D₂ ≥ X^{26δ}`".  When `MK < X` (allowed: `MK ≥ X^{1-δ/100}`) both
`M, K` can be below `X^{1/2}`, and then `D₂ < X^{26δ}`.  Harmless: `split_positive` gives what is
used. -/
theorem M_ge_sqrtX_fails :
    ∃ δ m k : ℝ, Box δ m k ∧ m < 1 / 2 ∧ eD2 δ m < 26 * δ := by
  refine ⟨1 / 100000, 1 / 2 - 1 / 100000 / 200, 1 / 2 - 1 / 100000 / 200, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num⟩
  · norm_num
  · unfold eD2; norm_num

/-! ## §2: deduction of Theorem `thm:wf_bv` (Type I / Type II bookkeeping) -/

/-- Paper: D11 §2, l.121: Type I moduli `q = e m d ≤ g X^{1/2 + 152δ}` (`m ≤ UV = X^{188δ}`,
`d ≤ D`), so level `1/2 + 153δ` suffices once `g ≤ X^{δ}` (`lg = log_X g`). -/
theorem typeI_level (δ lg : ℝ) (hlg : lg ≤ δ) :
    188 * δ + eD δ = 1 / 2 + 152 * δ ∧ lg + 188 * δ + eD δ ≤ 1 / 2 + 153 * δ := by
  unfold eD; constructor <;> linarith

/-- Paper: D11 §2, l.121: for `(g,b) = (2,2)`, `1/2 + 153δ < 0.5043 < 0.5924` (Fouvry–Mauduit's
level). -/
theorem typeI_FM {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 36000) :
    1 / 2 + 153 * δ < 0.5043 ∧ (0.5043 : ℝ) < 0.5924 := by
  constructor <;> [linarith; norm_num]

/-- Paper: D11 §2, l.126: boxes with `MK < X^{1-δ/100}` are trivial since `DK ≤ X^{1-36δ}`
(`K ≤ X^{1/2}`), and `1 - 36δ ≤ 1 - δ/100`. -/
theorem trivial_boxes {δ k : ℝ} (h0 : 0 ≤ δ) (hk : k ≤ 1 / 2) :
    eD δ + k ≤ 1 - 36 * δ ∧ 1 - 36 * δ ≤ 1 - δ / 100 := by
  unfold eD; constructor <;> linarith

/-- Paper: D11 §2, l.127 (extension clause): `max(D₁, D₂) ≥ D^{1/2} = X^{1/4 - 18δ} > P` for
`P ≤ X^{1/4 - 20δ}`.  (The convolution `1_{p₁ ∼ P} * lam` has support up to `2 P · D_i/P`, so the
level of `lam` should be `D/(2P)` rather than `D/P`; §6 does use `D/(2P)`, l.478.) -/
theorem extension_clause {δ m : ℝ} (h0 : 0 < δ) :
    1 / 4 - 18 * δ ≤ max (eD1 δ m) (eD2 δ m) ∧ 1 / 4 - 20 * δ < 1 / 4 - 18 * δ := by
  have hs := (split_product δ m).1
  unfold eD at hs
  refine ⟨?_, by linarith⟩
  rcases le_total (eD1 δ m) (eD2 δ m) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-! ## §3: Lemma `lem:diag_g0` and the four quadrants -/

/-- Paper: D11 Lemma `lem:diag_g0`(1), l.161: the diagonal is
`≪ X² D₁'/K · log X + X (D₁'D₂')² ≤ X^{2 - 61.99δ} log X + X^{2 - 72δ}`.  Exponents (with
`MK ≤ X`). -/
theorem diag_terms {δ m k a₁ a₂ : ℝ} (h : Box δ m k) (ha₁ : a₁ ≤ eD1 δ m)
    (h12 : a₁ + a₂ ≤ eD δ) :
    2 * (m + k) + a₁ - k ≤ 2 - 61.99 * δ ∧ (m + k) + 2 * (a₁ + a₂) ≤ 2 - 72 * δ := by
  have hr := split_D1_range h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  unfold eD at h12
  constructor <;> linarith [hr.2.1]

/-- Paper: D11 Lemma `lem:diag_g0`(2), l.174: the second off-diagonal term
`M K² D₁' D₂'² ≤ X^{2 - 10δ}` (uses `D₁ D₂² = M X^{-10δ}`). -/
theorem offdiag_term {δ m k a₁ a₂ : ℝ} (h : Box δ m k) (ha₁ : a₁ ≤ eD1 δ m)
    (ha₂ : a₂ ≤ eD2 δ m) : m + 2 * k + a₁ + 2 * a₂ ≤ 2 - 10 * δ := by
  have hr := split_D1_range h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  linarith [hr.2.2.1]

/-- Telescoping tail bound `∑_{N < n ≤ M} 1/n² ≤ 1/N - 1/M` (for `N ≤ M`). -/
theorem tail_inv_sq_aux (N : ℕ) (hN : 1 ≤ N) :
    ∀ j : ℕ, ∑ n ∈ Finset.Ioc N (N + j), (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / N - 1 / (N + j : ℕ)
  | 0 => by simp
  | j + 1 => by
    rw [show N + (j + 1) = (N + j) + 1 by ring, Finset.sum_Ioc_succ_top (by omega)]
    have ih := tail_inv_sq_aux N hN j
    have hpos : (1 : ℝ) ≤ ((N + j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + j)
    set x : ℝ := ((N + j : ℕ) : ℝ)
    have hx1 : (((N + j + 1 : ℕ)) : ℝ) = x + 1 := by simp [x]
    rw [hx1]
    have key : 1 / (x + 1) ^ 2 ≤ 1 / x - 1 / (x + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

/-- Paper: D11 Lemma `lem:diag_g0`(2), l.174: `∑_{g₀ > G₀} (2X²/g₀² + 2X^{2-10δ}/g₀³) ≤ 4X²/G₀`;
here the normalised finite form `∑_{G₀ < n ≤ M} 4/n² ≤ 4/G₀`. -/
theorem large_g0_tail (G₀ M : ℕ) (hG : 1 ≤ G₀) :
    ∑ n ∈ Finset.Ioc G₀ M, (4 : ℝ) / (n : ℝ) ^ 2 ≤ 4 / G₀ := by
  rcases le_or_gt M G₀ with hM | hM
  · rw [Finset.Ioc_eq_empty (by omega)]; simp; positivity
  · obtain ⟨j, rfl⟩ : ∃ j, M = G₀ + j := ⟨M - G₀, by omega⟩
    have h := tail_inv_sq_aux G₀ hG j
    have h4 : ∑ n ∈ Finset.Ioc G₀ (G₀ + j), (4 : ℝ) / (n : ℝ) ^ 2 =
        4 * ∑ n ∈ Finset.Ioc G₀ (G₀ + j), (1 : ℝ) / (n : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; congr 1; ext n; ring
    rw [h4]
    have : (0 : ℝ) ≤ 1 / ((G₀ + j : ℕ) : ℝ) := by positivity
    have e : (4 : ℝ) / G₀ = 4 * (1 / G₀) := by ring
    rw [e]; linarith

/-- Paper: D11 §3.2, l.184–189: the four quadrants are exhaustive (`a₁ = log_X D₁'`,
`a₂ = log_X D₂'`): A: `a₁ ≥ 11δ, a₂ ≥ 24δ`; B: (`a₂ < 24δ`, `a₁+a₂ ≥ 24δ`) or (`a₁ < 11δ`,
`24δ ≤ a₁+a₂ < 50δ`); C: `a₁ < 11δ`, `a₁+a₂ ≥ 50δ`; D: `a₁ + a₂ < 24δ`. -/
theorem quadrants_exhaustive (δ a₁ a₂ : ℝ) :
    (11 * δ ≤ a₁ ∧ 24 * δ ≤ a₂) ∨
    ((a₂ < 24 * δ ∧ 24 * δ ≤ a₁ + a₂) ∨ (a₁ < 11 * δ ∧ 24 * δ ≤ a₁ + a₂ ∧ a₁ + a₂ < 50 * δ)) ∨
    (a₁ < 11 * δ ∧ 50 * δ ≤ a₁ + a₂) ∨ (a₁ + a₂ < 24 * δ) := by
  by_cases hA : 11 * δ ≤ a₁ ∧ 24 * δ ≤ a₂
  · exact Or.inl hA
  by_cases hD : a₁ + a₂ < 24 * δ
  · exact Or.inr (Or.inr (Or.inr hD))
  push Not at hD
  by_cases h2 : a₂ < 24 * δ
  · exact Or.inr (Or.inl (Or.inl ⟨h2, hD⟩))
  push Not at h2
  have h1 : a₁ < 11 * δ := by
    by_contra h; push Not at h; exact hA ⟨h, h2⟩
  by_cases h5 : a₁ + a₂ < 50 * δ
  · exact Or.inr (Or.inl (Or.inr ⟨h1, hD, h5⟩))
  · push Not at h5; exact Or.inr (Or.inr (Or.inl ⟨h1, h5⟩))

/-- Paper: D11 Quadrant A, l.186: `D̃₂ ≥ X^{23.9995δ}` and `L_ℓ' = K/(D₁'g₀) ≥ X^{61.9895δ}` for
every admissible box, `≥ X^{61.9995δ}` (the paper's figure) when `MK = X` (l.137 allows the
loss `X^{0.01δ}`). -/
theorem quadA_consequences {δ m k a₁ a₂ b : ℝ} (h : Box δ m k) (ha₂ : 24 * δ ≤ a₂)
    (ha₁ : a₁ ≤ eD1 δ m) (hb : b ≤ 0.0005 * δ) :
    23.9995 * δ ≤ a₂ - b ∧ 61.9895 * δ ≤ k - a₁ - b ∧
      (m + k = 1 → 61.9995 * δ ≤ k - a₁ - b) := by
  have hr := split_D1_range h
  refine ⟨by linarith, by linarith [hr.2.1], fun hmk => ?_⟩
  have := (split_exact δ m k hmk).1
  linarith

/-- Paper: D11 Quadrant B, l.187: `D₁^{new} = D₁'D₂' ∈ [X^{24δ}, K X^{-38δ}]` (we get
`K X^{-37.99δ}` for general boxes), `T^{new} ≥ X^{37.99δ}`, `L^{new} ≥ X^{37.99δ}`, and the
diagonal `X² D₁^{new}/K ≤ X^{2 - 37.99δ}`. -/
theorem quadB_consequences {δ m k a₁ a₂ : ℝ} (h : Box δ m k) (ha₁ : a₁ ≤ eD1 δ m)
    (hB : (a₂ < 24 * δ ∧ 24 * δ ≤ a₁ + a₂) ∨ (a₁ < 11 * δ ∧ 24 * δ ≤ a₁ + a₂ ∧ a₁ + a₂ < 50 * δ)) :
    24 * δ ≤ a₁ + a₂ ∧ a₁ + a₂ ≤ k - 37.99 * δ ∧ 37.99 * δ ≤ m - (a₁ + a₂) ∧
      37.99 * δ ≤ k - (a₁ + a₂) ∧ 2 * (m + k) + (a₁ + a₂) - k ≤ 2 - 37.99 * δ ∧
      (m + k = 1 → a₁ + a₂ ≤ k - 38 * δ ∨ a₁ + a₂ < 50 * δ) := by
  have hr := split_D1_range h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have hup : a₁ + a₂ ≤ k - 37.99 * δ := by
    rcases hB with ⟨hb1, _⟩ | ⟨_, _, hb3⟩ <;> linarith [hr.2.1]
  have hlo : 24 * δ ≤ a₁ + a₂ := by rcases hB with ⟨_, hb⟩ | ⟨_, hb, _⟩ <;> exact hb
  refine ⟨hlo, hup, by linarith, by linarith, by linarith, fun hmk => ?_⟩
  have := (split_exact δ m k hmk).1
  rcases hB with ⟨hb1, _⟩ | ⟨_, _, hb3⟩
  · left; linarith
  · right; exact hb3

/-- Paper: D11 Quadrant C, l.188: `D₂' > X^{39δ}`, `D̃₂ ≥ X^{38.9995δ}`, `L_ℓ' ≥ X^{82.9995δ}`. -/
theorem quadC_consequences {δ k a₁ a₂ b : ℝ} (hk : 94 * δ ≤ k) (h1 : a₁ < 11 * δ)
    (h50 : 50 * δ ≤ a₁ + a₂) (hb : b ≤ 0.0005 * δ) :
    39 * δ < a₂ ∧ 38.9995 * δ < a₂ - b ∧ 82.9995 * δ < k - a₁ - b := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Paper: D11 Quadrant D, l.189: `T^{new} ≥ X^{70δ}`, `L^{new} = K/d > X^{70δ}`. -/
theorem quadD_consequences {δ m k a₁ a₂ : ℝ} (h : Box δ m k) (hD : a₁ + a₂ < 24 * δ) :
    70 * δ ≤ m - (a₁ + a₂) ∧ 70 * δ < k - (a₁ + a₂) := by
  have hp := split_positive h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  constructor <;> linarith [hp.2.2.2]

/-- Paper: D11 §3.3, l.196: `A = h'₀ m' g₀² ≤ g^{3W} G₀² ≤ X^{3.001δ}` (`w = log_X g^W ≤ δ`,
`b = log_X g₀ ≤ 0.0005δ`). -/
theorem A_bound {δ w b : ℝ} (hw : w ≤ δ) (hb : b ≤ 0.0005 * δ) : 3 * w + 2 * b ≤ 3.001 * δ := by
  linarith

/-! ### Lemma `lem:quadA` (l.205–242) -/

/-- Paper: D11 Lemma `lem:quadA`(R1), l.208: `M₁' ≤ X^{59δ}/2` gives `1/M₁' ≥ 2Δ_A > Δ_A`
(`Y = X^{59δ}`, `Δ_A = 1/Y`). -/
theorem quadA_R1 {M₁ Y : ℝ} (hM : 0 < M₁) (hY : 0 < Y) (h : M₁ ≤ Y / 2) :
    2 * (1 / Y) ≤ 1 / M₁ ∧ 1 / Y < 1 / M₁ := by
  have h1 : 2 * (1 / Y) ≤ 1 / M₁ := by
    rw [show 2 * (1 / Y) = 1 / (Y / 2) by field_simp]
    exact one_div_le_one_div_of_le hM h
  refine ⟨h1, ?_⟩
  have : 0 < 1 / Y := by positivity
  linarith

/-- Paper: D11 Lemma `lem:quadA`(R2), l.209, l.226: in Quadrant A, for
`X^{18.001δ} ≤ M₁' ≤ D₁'D̃₂² X^{-10δ}`, each of the four Weyl terms is `≤ X^{-10δ}`
(`1/D₁' ≤ X^{-11δ}`, `D̃₂^{-2} ≤ X^{-47.999δ}`, `H_ℰ A/M₁' ≤ X^{-10δ}`,
`M₁'/(D₁'D̃₂²) ≤ X^{-10δ}`), and the range is non-empty. -/
theorem quadA_R2 {δ a₁ t Ae μ : ℝ} (h0 : 0 < δ) (ha₁ : 11 * δ ≤ a₁) (ht : 23.9995 * δ ≤ t)
    (hA : Ae ≤ 3.001 * δ) (hμ₁ : 18.001 * δ ≤ μ) (hμ₂ : μ ≤ a₁ + 2 * t - 10 * δ) :
    -a₁ ≤ -11 * δ ∧ -2 * t ≤ -47.999 * δ ∧ 5 * δ + Ae - μ ≤ -10 * δ ∧
      μ - a₁ - 2 * t ≤ -10 * δ ∧ -11 * δ ≤ -10 * δ ∧ -47.999 * δ ≤ -10 * δ := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem quadA_R2_nonempty {δ a₁ t : ℝ} (h0 : 0 < δ) (ha₁ : 11 * δ ≤ a₁)
    (ht : 23.9995 * δ ≤ t) : 18.001 * δ < a₁ + 2 * t - 10 * δ := by linarith

/-- Paper: D11 Lemma `lem:quadA`(R3), l.210, l.228–235: for
`D₁'D̃₂X^{13.001δ} ≤ M₁' ≤ D₁'²D̃₂²X^{-5δ}`: the step `θ₁ ≪ D₁'D̃₂H_ℰA/M₁' ≤ X^{-5δ}` and every
term is `≤ X^{-5δ}`; the range is non-empty. -/
theorem quadA_R3 {δ a₁ t Ae μ : ℝ} (h0 : 0 < δ) (ha₁ : 11 * δ ≤ a₁) (ht : 23.9995 * δ ≤ t)
    (hA : Ae ≤ 3.001 * δ) (hμ₁ : a₁ + t + 13.001 * δ ≤ μ) (hμ₂ : μ ≤ 2 * a₁ + 2 * t - 5 * δ) :
    a₁ + t + 5 * δ + Ae - μ ≤ -5 * δ ∧ -a₁ ≤ -5 * δ ∧ -t ≤ -5 * δ ∧
      μ - 2 * a₁ - 2 * t ≤ -5 * δ := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem quadA_R3_nonempty {δ a₁ t : ℝ} (h0 : 0 < δ) (ha₁ : 11 * δ ≤ a₁)
    (ht : 23.9995 * δ ≤ t) : a₁ + t + 13.001 * δ < 2 * a₁ + 2 * t - 5 * δ := by linarith

/-- Paper: D11 Lemma `lem:quadA`(R4), l.211, l.238: for
`D₁'²D̃₂²X^{-5δ} ≤ M₁' ≤ g^{3W}D₁'²D̃₂²`: `Δ_A M₁' ≤ X^{-56δ}D₁'²D̃₂²` (so `n = 0` is impossible)
and the bad fraction `X^{0.01δ}(Δ_A + A D₁'²/M₁') ≤ X^{-39.98δ}` (we get `X^{-39.988δ}`). -/
theorem quadA_R4 {δ a₁ t Ae μ w : ℝ} (h0 : 0 < δ) (ht : 23.9995 * δ ≤ t)
    (hA : Ae ≤ 3.001 * δ) (hw : w ≤ δ) (hμ₁ : 2 * a₁ + 2 * t - 5 * δ ≤ μ)
    (hμ₂ : μ ≤ 3 * w + 2 * a₁ + 2 * t) :
    -59 * δ + μ ≤ 2 * a₁ + 2 * t - 56 * δ ∧ 0.01 * δ + -59 * δ ≤ -39.98 * δ ∧
      0.01 * δ + (Ae + 2 * a₁ - μ) ≤ -39.988 * δ ∧ -39.988 * δ ≤ -39.98 * δ := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Paper: D11 Lemma `lem:quadA`, overlaps (l.241): (R2)'s upper end over (R3)'s lower end is
`D̃₂X^{-23.001δ} ≥ X^{0.998δ}`; (R2)'s lower end `X^{18.001δ}` lies inside (R1) (`< X^{59δ}/2`
for large `X`); (R4) starts where (R3) ends.  Hence the four ranges cover
`[1, g^{3W}D₁'²D̃₂²]`. -/
theorem quadA_overlaps {δ a₁ t : ℝ} (h0 : 0 < δ) (ht : 23.9995 * δ ≤ t) :
    0.998 * δ ≤ (a₁ + 2 * t - 10 * δ) - (a₁ + t + 13.001 * δ) ∧ 18.001 * δ < 59 * δ := by
  constructor <;> linarith

/-- Coverage of `[0, top]` (exponents) by the four ranges of Lemma `lem:quadA`, as a statement:
every `μ ∈ [0, 3w + 2a₁ + 2t]` lies in one of (R1) `μ ≤ 59δ - c` (any slack `0 ≤ c ≤ 40δ`, for
the factor `1/2`), (R2), (R3), (R4). -/
theorem quadA_cover {δ a₁ t μ c : ℝ} (h0 : 0 < δ) (ha₁ : 11 * δ ≤ a₁) (ht : 23.9995 * δ ≤ t)
    (hc : c ≤ 40 * δ) (hμ : 0 ≤ μ) :
    μ ≤ 59 * δ - c ∨ (18.001 * δ ≤ μ ∧ μ ≤ a₁ + 2 * t - 10 * δ) ∨
      (a₁ + t + 13.001 * δ ≤ μ ∧ μ ≤ 2 * a₁ + 2 * t - 5 * δ) ∨ 2 * a₁ + 2 * t - 5 * δ ≤ μ := by
  by_cases h1 : μ ≤ 59 * δ - c
  · exact Or.inl h1
  by_cases h2 : μ ≤ a₁ + 2 * t - 10 * δ
  · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
  by_cases h3 : μ ≤ 2 * a₁ + 2 * t - 5 * δ
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith, h3⟩))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))

/-! ### Lemma `lem:quadB` (l.244–256) -/

/-- Paper: D11 Lemma `lem:quadB`(R2), l.248, l.255: terms `(D^{new})^{-1}`, `H_ℰA/M₁'`,
`M₁'/(D^{new})²` are `≤ X^{-10δ}`. -/
theorem quadB_R2 {δ n Ae μ : ℝ} (h0 : 0 < δ) (hn : 24 * δ ≤ n) (hA : Ae ≤ 3.001 * δ)
    (hμ₁ : 18.001 * δ ≤ μ) (hμ₂ : μ ≤ 2 * n - 10 * δ) :
    -n ≤ -10 * δ ∧ 5 * δ + Ae - μ ≤ -10 * δ ∧ μ - 2 * n ≤ -10 * δ := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Paper: D11 Lemma `lem:quadB`(R3) proof, l.255: `Δ_B M₁' ≤ X^{-33δ}(D^{new})²` and the bad
fraction `Δ_B + A D^{new}/M₁' ≤ X^{-36δ} + X^{13.001δ}/D^{new} ≪ X^{-10.99δ}`. -/
theorem quadB_R3 {δ n Ae μ w : ℝ} (h0 : 0 < δ) (hn : 24 * δ ≤ n) (hA : Ae ≤ 3.001 * δ)
    (hw : w ≤ δ) (hμ₁ : 2 * n - 10 * δ ≤ μ) (hμ₂ : μ ≤ 3 * w + 2 * n) :
    -36 * δ + μ ≤ 2 * n - 33 * δ ∧ Ae + n - μ ≤ -10.999 * δ ∧ -36 * δ ≤ -10.99 * δ ∧
      -10.999 * δ ≤ -10.99 * δ := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Minor slip (FAILS as stated).** Paper: D11 Lemma `lem:quadB`(R3), l.249 states the bad
fraction is `≪_g X^{-11δ}`, but the proof (l.255) gives only `≪ X^{-10.99δ}`: at the corner
`D^{new} = X^{24δ}`, `M₁' = (D^{new})²X^{-10δ}`, `A = X^{3.001δ}` the term `A D^{new}/M₁'` equals
`X^{-10.999δ}`, which is not `≪ X^{-11δ}`.  Harmless: every use needs only `X^{-5δ}`. -/
theorem quadB_R3_stated_exponent_fails {δ : ℝ} (h0 : 0 < δ) :
    ∃ n Ae μ : ℝ, 24 * δ ≤ n ∧ Ae ≤ 3.001 * δ ∧ 2 * n - 10 * δ ≤ μ ∧ μ ≤ 3 * δ + 2 * n ∧
      -11 * δ < Ae + n - μ := by
  refine ⟨24 * δ, 3.001 * δ, 38 * δ, le_rfl, le_rfl, by linarith, by linarith, by linarith⟩

/-- Paper: D11 Lemma `lem:quadB`, overlaps (l.251, l.255): `(D^{new})²X^{-10δ} ≥ X^{38δ} >
X^{36δ}/2 ≫ X^{18.001δ}`, and the (R1)/(R2) overlap is `≥ 1.99δ` (indeed `17.999δ`). -/
theorem quadB_overlaps {δ n : ℝ} (h0 : 0 < δ) (hn : 24 * δ ≤ n) :
    38 * δ ≤ 2 * n - 10 * δ ∧ 36 * δ < 38 * δ ∧ 1.99 * δ ≤ 36 * δ - 18.001 * δ := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ### Lemma `lem:quadC` (l.258–276) -/

/-- Paper: D11 Lemma `lem:quadC`(R2), l.262, l.269–275: with `M₁'' ≥ M₁'/(gH_ℰ)` and
`gX^{10δ} ≤ M₁' ≤ D̃₂²X^{-5δ}`: `1/M₁'' ≤ X^{-5δ}`, `1/D̃₂ ≤ X^{-5δ}`, `M₁''/D̃₂² ≤ X^{-5δ}`
(`lg = log_X g`). -/
theorem quadC_R2 {δ t μ μ' lg : ℝ} (h0 : 0 < δ) (ht : 38.9995 * δ ≤ t)
    (hμ₁ : lg + 10 * δ ≤ μ) (hμ₂ : μ ≤ 2 * t - 5 * δ) (h'₁ : μ - lg - 5 * δ ≤ μ') (h'₂ : μ' ≤ μ) :
    -μ' ≤ -5 * δ ∧ -t ≤ -5 * δ ∧ μ' - 2 * t ≤ -5 * δ := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Paper: D11 Lemma `lem:quadC`(R3), l.276: `X^{0.01δ}(X^{-59δ} + X^{30.001δ}/D̃₂²) ≪ X^{-47δ}`
(we get `X^{-47.988δ}`), and `n = 0` is impossible. -/
theorem quadC_R3 {δ a₁ t Ae μ w : ℝ} (h0 : 0 < δ) (ha₁ : a₁ < 11 * δ) (ht : 38.9995 * δ ≤ t)
    (hA : Ae ≤ 3.001 * δ) (hw : w ≤ δ) (hμ₁ : 2 * t - 5 * δ ≤ μ)
    (hμ₂ : μ ≤ 3 * w + 2 * a₁ + 2 * t) :
    Ae + 2 * a₁ - μ ≤ 30.001 * δ - 2 * t ∧ 0.01 * δ + (Ae + 2 * a₁ - μ) ≤ -47.988 * δ ∧
      0.01 * δ - 59 * δ ≤ -47 * δ ∧ -59 * δ + μ ≤ 2 * a₁ + 2 * t - 56 * δ := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Paper: D11 Lemma `lem:quadC`, overlaps, l.265, l.276: `D̃₂²X^{-5δ} ≥ X^{72.999δ} >
X^{59δ}/2`, and the (R1)/(R2) overlap is `≥ 13.99δ` (with `g ≤ X^{δ}`). -/
theorem quadC_overlaps {δ t lg : ℝ} (h0 : 0 < δ) (ht : 38.9995 * δ ≤ t) (hlg : lg ≤ δ) :
    72.999 * δ ≤ 2 * t - 5 * δ ∧ 59 * δ < 72.999 * δ ∧ 13.99 * δ ≤ 59 * δ - (lg + 10 * δ) := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ### Proposition `prop:k2_universal` (l.279–301) -/

/-- Paper: D11 eq:E_all, l.281: `L^{ω(g)} X^{3.00δ} · X^{-5δ}(log X)³ ≪ X^{-1.99δ}` (the
`L^{ω(g)}(log X)³` factor is `≤ X^{c}` for every `c > 0`; here `c ≤ 0.009δ`). -/
theorem E_all_exponent {δ c : ℝ} (h0 : 0 < δ) (hc : c ≤ 0.009 * δ) :
    3 * δ - 5 * δ + c ≤ -1.99 * δ := by linarith

/-- Paper: D11 Prop `prop:k2_universal`, first bullet, l.297 and l.137: the Erdős–Turán margin
`L_ℓ Δ ≥ X^{1.99δ} ≫ g^W log X` in Quadrants A (`Δ_A = X^{-59δ}`), B (`Δ_B = X^{-36δ}`) and C,
for every admissible box (`w = log_X g^W ≤ δ`, `log X ≤ X^{10^{-4}δ}`). -/
theorem k2_ET_margins {δ m k a₁ a₂ b w : ℝ} (h : Box δ m k) (ha₁ : a₁ ≤ eD1 δ m)
    (hb : b ≤ 0.0005 * δ) (hw : w ≤ δ) :
    (24 * δ ≤ a₂ → w + 0.0001 * δ < k - a₁ - b - 59 * δ) ∧
    (((a₂ < 24 * δ ∧ 24 * δ ≤ a₁ + a₂) ∨ (a₁ < 11 * δ ∧ 24 * δ ≤ a₁ + a₂ ∧ a₁ + a₂ < 50 * δ)) →
      w + 0.0001 * δ < k - (a₁ + a₂) - 36 * δ) ∧
    (a₁ < 11 * δ → w + 0.0001 * δ < k - a₁ - b - 59 * δ) := by
  have h0 := h.1
  refine ⟨fun ha₂ => ?_, fun hB => ?_, fun h1 => ?_⟩
  · have := (quadA_consequences h ha₂ ha₁ hb).2.1; linarith
  · have := (quadB_consequences h ha₁ hB).2.2.2.1; linarith
  · have := h.2.2.2.2.2; linarith

/-- Paper: D11 Prop `prop:k2_universal`, third bullet (Quadrant D), l.299:
`M₁ < 2m'd²X^{10δ} ≤ 2X^{60.04δ}` (`m' ≤ g^{2W+2ρ} ≤ X^{2.04δ}`, `d < X^{24δ}`), the number of
full periods `L_ℓ/M₁ ≥ X^{9.96δ}/2`, and `M₁ ≪ L_ℓ γ₀` (`L_ℓγ₀ ≥ X^{69δ}`). -/
theorem k2_quadD {δ μ' d L : ℝ} (h0 : 0 < δ) (hm' : μ' ≤ 2.04 * δ) (hd : d < 24 * δ)
    (hL : 70 * δ < L) :
    μ' + 2 * d + 10 * δ < 60.04 * δ ∧ 9.96 * δ < L - 60.04 * δ ∧ 60.04 * δ < L - δ := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Paper: D11 Prop `prop:k2_universal`, second bullet, l.298: the step
`θ₂ = m'qd₁g₀/M₁ < m' g^{-3W} ≤ g^{-W+2ρ} < 1/4` (exponents in units of `log g`;
`W ≥ ℓ - 1`, `ρ ≤ 0.02ℓ`). -/
theorem k2_step {ℓ W ρ : ℝ} (hW : ℓ - 1 ≤ W) (hρ : ρ ≤ 0.02 * ℓ) (hℓ : 4 ≤ ℓ) :
    (2 * W + 2 * ρ) - 3 * W = -W + 2 * ρ ∧ -W + 2 * ρ ≤ -2 := by
  constructor <;> [ring; linarith]

/-! ## §4: windows, Propositions `prop:coupled_j3` and `prop:coupled_j2` -/

/-- Paper: D11 §4, l.305: `b₂ = B_top - ρ - ρ₁ = ⌈log_g(QK)⌉ + ⌊0.25ρ⌋`, i.e.
`⌊1.25ρ⌋ - ρ = ⌊0.25ρ⌋` for integer `ρ`. -/
theorem b2_identity (ρ : ℤ) : ⌊(1.25 : ℝ) * ρ⌋ - ρ = ⌊(0.25 : ℝ) * ρ⌋ := by
  have : (1.25 : ℝ) * ρ = (0.25 : ℝ) * ρ + (ρ : ℤ) := by ring
  rw [this, Int.floor_add_intCast]; ring

/-- Paper: D11 §4, l.305: stopping once `b_s ≤ 9W` needs at most `⌈2/δ⌉` steps of size
`⌊0.50δL⌋`, so `s ≤ ⌈2/δ⌉ + 2`.  Real form: if `b₂ ≤ L + 0.005δL + 1`, the step is
`≥ 0.5δL - 1 ≥ 0`, `9W ≥ 9δL - 9`, and `8.995 δL ≥ 10 + 2/δ` (large `X`), then for every real
`n ≥ 2/δ` (e.g. `n = ⌈2/δ⌉`), `b₂ - n · step ≤ 9W`. -/
theorem windows_count {δ L B σ W n : ℝ} (h0 : 0 < δ) (hB : B ≤ L + 0.005 * δ * L + 1)
    (hσ : 0.5 * δ * L - 1 ≤ σ) (hσ0 : 0 ≤ 0.5 * δ * L - 1) (hW : 9 * δ * L - 9 ≤ 9 * W)
    (hL : 10 + 2 / δ ≤ 8.995 * δ * L) (hn : 2 / δ ≤ n) : B - n * σ ≤ 9 * W := by
  have h2 : 2 / δ * δ = 2 := by field_simp
  have hnσ : 2 / δ * (0.5 * δ * L - 1) ≤ n * σ := by
    apply mul_le_mul hn hσ hσ0 (by linarith [div_pos (by norm_num : (0:ℝ) < 2) h0])
  have e : 2 / δ * (0.5 * δ * L - 1) = L - 2 / δ := by
    have : 2 / δ * (0.5 * δ * L - 1) = (2 / δ * δ) * (0.5 * L) - 2 / δ := by ring
    rw [this, h2]; ring
  linarith

/-- Paper: D11 Prop `prop:coupled_j3` proof, l.328: `B_top - b_j ≥ 0.52δL - O(1)` for `j ≥ 3`
(`B_top - b₃ = ρ + ρ₁ + ⌊0.5δL⌋`), which exceeds `log_g S₁ ≤ 0.005δL`. -/
theorem j3_gap_lower {ℓ ρ ρ₁ F : ℝ} (hρ : 0.02 * ℓ - 1 ≤ ρ) (hF : 0.5 * ℓ - 1 ≤ F)
    (hρ₁ : 0 ≤ ρ₁) (hℓ : 400 ≤ ℓ) : 0.52 * ℓ - 2 ≤ ρ + ρ₁ + F ∧ 0.005 * ℓ < ρ + ρ₁ + F := by
  constructor <;> linarith

/-- Toumi's explicit exponent (eq. before eq:gowers_1d, l.97):
`η₀(k) = 1 / (log q · (K + (k+1)b) · q^{(k+1)(K + b(k+1))})`. -/
noncomputable def eta0 (q b k K : ℕ) : ℝ :=
  1 / (Real.log q * ((K : ℝ) + (k + 1) * b) * (q : ℝ) ^ ((k + 1) * (K + b * (k + 1))))

/-- `η_Gow := η₀(s+2)/2^{s+2}` (eq:gowers_1d, l.104). -/
noncomputable def etaGow (q b s K : ℕ) : ℝ := eta0 q b (s + 2) K / 2 ^ (s + 2)

theorem eta0_pos {q b k K : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) : 0 < eta0 q b k K := by
  unfold eta0
  have hq' : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlog : 0 < Real.log q := Real.log_pos hq'
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hK : (0 : ℝ) < (K : ℝ) + (k + 1) * b := by positivity
  positivity

/-- `η₀(k) < 1/5` for `q, b ≥ 2`, `k ≥ 3` (so `η_Gow < 1/20`): uses `log 2 > 0.69`. -/
theorem eta0_lt {q b k K : ℕ} (hq : 2 ≤ q) (hb : 2 ≤ b) (hk : 3 ≤ k) : eta0 q b k K < 1 / 5 := by
  unfold eta0
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog : 0.69 < Real.log q :=
    lt_of_lt_of_le (by have := Real.log_two_gt_d9; linarith) (Real.log_le_log (by norm_num) hq')
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hK : (8 : ℝ) ≤ (K : ℝ) + (k + 1) * b := by
    have : (0 : ℝ) ≤ K := by positivity
    nlinarith
  have hpow : (1 : ℝ) ≤ (q : ℝ) ^ ((k + 1) * (K + b * (k + 1))) :=
    one_le_pow₀ (by linarith)
  have hden : 5 < Real.log q * ((K : ℝ) + (k + 1) * b) * (q : ℝ) ^ ((k + 1) * (K + b * (k + 1))) := by
    have h1 : 5.52 < Real.log q * ((K : ℝ) + (k + 1) * b) := by nlinarith
    nlinarith
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem etaGow_lt {q b s K : ℕ} (hq : 2 ≤ q) (hb : 2 ≤ b) (hs : 1 ≤ s) :
    0 < etaGow q b s K ∧ etaGow q b s K < 1 / 20 := by
  unfold etaGow
  have h0 := eta0_pos (k := s + 2) (K := K) hq (by omega : 1 ≤ b)
  have h1 := eta0_lt (k := s + 2) (K := K) hq hb (by omega)
  have h4 : (4 : ℝ) ≤ 2 ^ (s + 2) := by
    have : (2:ℝ) ^ 2 ≤ 2 ^ (s + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this ⊢; linarith
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- Paper: D11 Prop `prop:coupled_j3` proof, l.328: `B_top - b₃ = ρ + ρ₁ + ⌊0.5δL⌋ ≤ 0.5205δL`
always (`ρ ≤ 0.02δL`, `ρ₁ ≤ 0.0005δL`). -/
theorem j3_gap_upper {ℓ ρ ρ₁ F : ℝ} (hρ : ρ ≤ 0.02 * ℓ) (hF : F ≤ 0.5 * ℓ)
    (hρ₁ : ρ₁ ≤ 0.0005 * ℓ) : ρ + ρ₁ + F ≤ 0.5205 * ℓ := by linarith

/-- **Minor slip (FAILS as stated).** Paper: D11 Prop `prop:coupled_j3` proof, l.328:
"`b_j ≤ b₃ = B_top − ρ − ρ₁ − ⌊0.50δL⌋ ≤ B_top − 0.5205δL`", hence "the (C1) and (C3) digit
windows are strictly separated by at least `0.3205δL` digits" (also in the abstract, l.34).
Since `η_Gow < 1/20` (`etaGow_lt`), `ρ₁ = min(⌊0.0005δL⌋, ⌊η_Gowρ/4⌋) ≤ η_Gow ρ/4 ≤ 0.00025δL`,
so in fact `B_top − b₃ < 0.5205δL` and the separation
`(B_top − b₃) − ⌊0.20δL⌋ ≤ 0.32025δL + 1 < 0.3205δL` (for `δL > 4000`).  What is true is
separation `≥ 0.32δL − 2 > 0`, which is all the argument uses (the windows are disjoint). -/
theorem j3_separation_fails {ℓ ρ ρ₁ F F₂ η : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 0.02 * ℓ)
    (hF : F ≤ 0.5 * ℓ) (hF₂ : 0.2 * ℓ - 1 ≤ F₂) (hη0 : 0 ≤ η) (hη : η < 1 / 20)
    (hρ₁ : ρ₁ ≤ η * ρ / 4) (hℓ : 4000 < ℓ) :
    ρ + ρ₁ + F < 0.5205 * ℓ ∧ ρ + ρ₁ + F - F₂ < 0.3205 * ℓ := by
  have h1 : η * ρ ≤ 1 / 20 * (0.02 * ℓ) := by nlinarith
  constructor <;> linarith

/-- Paper: D11 Prop `prop:coupled_j3`, what is true: separation `≥ 0.32δL − 2 > 0`. -/
theorem j3_separation_true {ℓ ρ ρ₁ F F₂ : ℝ} (hρ : 0.02 * ℓ - 1 ≤ ρ) (hF : 0.5 * ℓ - 1 ≤ F)
    (hF₂ : F₂ ≤ 0.2 * ℓ) (hρ₁ : 0 ≤ ρ₁) (hℓ : 10 ≤ ℓ) :
    0.32 * ℓ - 2 ≤ ρ + ρ₁ + F - F₂ ∧ 0 < ρ + ρ₁ + F - F₂ := by
  constructor <;> linarith

/-- Paper: D11 Prop `prop:coupled_j3`, l.333–339: the `g`-exponents cancel `g^{2W}` against
`g^{-2W}` and leave `g^{7.50ρ + ρ₁}`; with `G₀ = X^{0.0005δ}`, multiplicity `X^{0.0005δ}`,
`g^{7.5ρ} ≤ X^{0.15δ}`, `g^{ρ₁} ≤ X^{0.0005δ}`, `R^{-1/2} = X^{-0.20δ}` the total is
`X^{-0.0485δ} ≤ X^{-0.0475δ}` (paper's figure), so the `j`-bad fraction is `O(X^{-0.04δ})`. -/
theorem j3_exponents (W ρ ρ₁ : ℝ) {δ : ℝ} (h0 : 0 < δ) :
    (2 * W + 2 * ρ) + (-W + 2 * ρ) + (-W + 2.25 * ρ) + (1.25 * ρ + ρ₁) = 7.5 * ρ + ρ₁ ∧
      (0.0005 + 0.0005 + 7.5 * 0.02 + 0.0005 - 0.20) * δ = -0.0485 * δ ∧
      -0.0485 * δ ≤ -0.0475 * δ ∧ -0.0475 * δ ≤ -0.04 * δ := by
  refine ⟨by ring, by ring, by linarith, by linarith⟩

/-- Paper: D11 Prop `prop:coupled_j2`, l.357: the interval length
`K g^{-3W}/(8S₁) ≥ X^{90δ}` (`S₁ ≤ X^{0.005δ}`, `K ≥ X^{94δ}`), and `n = 0` is impossible since
`g^{b₂ - W} < QK ≤ q K S` (`W > 1 + 0.25ρ`, units of `log g`). -/
theorem j2_interval {δ k w ℓ W ρ : ℝ} (h0 : 0 < δ) (hk : 94 * δ ≤ k) (hw : w ≤ δ)
    (hW : ℓ - 1 ≤ W) (hρ : ρ ≤ 0.02 * ℓ) (hℓ : 3 ≤ ℓ) :
    90 * δ < k - 3 * w - 0.005 * δ ∧ 1 + 0.25 * ρ < W := by
  constructor <;> linarith

/-- Paper: D11 Prop `prop:coupled_j2`, l.368–372: the second term `g^{-2W + 0.5ρ} log X` is
`≤ X^{-1.9δ}` (units of `log g`: `W ≥ δL − 1`, `ρ ≤ 0.02δL`, `log_g log X ≤ 10^{-4}δL`). -/
theorem j2_second_term {ℓ W ρ lam : ℝ} (hW : ℓ - 1 ≤ W) (hρ : ρ ≤ 0.02 * ℓ)
    (hlam : lam ≤ 0.0001 * ℓ) (hℓ : 23 ≤ ℓ) : -2 * W + 0.5 * ρ + lam ≤ -1.9 * ℓ := by linarith

/-- **Edge case (FAILS for astronomically large `g`).** Paper: D11 §5.3, l.455: the `2`-bad
fraction `L^{2ω(g)} 2^{-ρ₁}` "enters `|S|²` un-rooted and is therefore far smaller than the
rooted term `g^{-ρ₁/2^{s+2}}`, since `s ≥ 72,000`".  In `|S|` the `2`-bad term saves
`2^{-ρ₁/2} = X^{-(ρ₁/L)·log 2/(2 log g)}`, the good tuples save `X^{-(ρ₁/L)/2^{s+3}}`
(`c = ρ₁/L`, `l2 = log 2`, `lg = log g`).  The claim holds iff `log g ≤ 2^{s+2} log 2`, i.e.
`g ≤ 2^{2^{s+2}}`; for larger `g` (e.g. `g = 2·p` with a prime `p > 2^{2^{s+2}}`, where `p = 2`
is the prime with `p^{e_p t} = 2^t`) the stated `η_II` of eq:explicit_eta is not reached.  The
theorem says "for every base `g ≥ 2`"; the fix is to take `η_II` also `≤ (ρ₁/L) log 2/(2 log g)`. -/
theorem twobad_vs_etaII_holds (s : ℕ) {l2 lg c : ℝ} (hl2 : 0 < l2) (hlg : 0 < lg) (hc : 0 ≤ c)
    (h : lg ≤ 2 ^ (s + 2) * l2) : c / 2 ^ (s + 3) ≤ l2 / (2 * lg) * c := by
  have hp : (2 : ℝ) ^ (s + 3) = 2 * 2 ^ (s + 2) := by ring
  have hP : (0 : ℝ) < 2 ^ (s + 2) := by positivity
  have h1 : 1 / 2 ^ (s + 3) ≤ l2 / (2 * lg) := by
    rw [hp, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  calc c / 2 ^ (s + 3) = 1 / 2 ^ (s + 3) * c := by ring
    _ ≤ l2 / (2 * lg) * c := mul_le_mul_of_nonneg_right h1 hc

theorem twobad_vs_etaII_fails (s : ℕ) {l2 lg c : ℝ} (hl2 : 0 < l2) (hc : 0 < c)
    (h : 2 ^ (s + 2) * l2 < lg) : l2 / (2 * lg) * c < c / 2 ^ (s + 3) := by
  have hp : (2 : ℝ) ^ (s + 3) = 2 * 2 ^ (s + 2) := by ring
  have hP : (0 : ℝ) < 2 ^ (s + 2) := by positivity
  have hlg : 0 < lg := by nlinarith
  have h1 : l2 / (2 * lg) < 1 / 2 ^ (s + 3) := by
    rw [hp, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  calc l2 / (2 * lg) * c < 1 / 2 ^ (s + 3) * c := mul_lt_mul_of_pos_right h1 hc
    _ = c / 2 ^ (s + 3) := by ring

/-- Concrete instance of the failure: `g = 2^{2^{s+2}+1}` (so `log g = (2^{s+2}+1) log 2`). -/
theorem twobad_vs_etaII_witness (s : ℕ) {c : ℝ} (hc : 0 < c) :
    Real.log 2 / (2 * ((2 ^ (s + 2) + 1) * Real.log 2)) * c < c / 2 ^ (s + 3) :=
  twobad_vs_etaII_fails s (Real.log_pos (by norm_num)) hc (by
    have := Real.log_pos (show (1:ℝ) < 2 by norm_num); nlinarith)

/-! ## §5: Weyl differencing, carries, torus equidistribution, Gowers closure -/

/-- Paper: D11 §5, l.383: `R K₀ ≤ X^{9.40δ} ≪ T` and `R K_j ≤ X^{2.40δ} ≪ T` with
`T ≥ X^{10δ}`: van der Corput boundary error `X^{-0.60δ}`. -/
theorem vdC_exponents {δ r w kj : ℝ} (h0 : 0 < δ) (hr : r ≤ 0.4 * δ) (hw : w ≤ δ)
    (hkj : kj ≤ 2 * w) :
    r + 9 * w ≤ 9.4 * δ ∧ r + kj ≤ 2.4 * δ ∧ 9.4 * δ - 10 * δ = -0.6 * δ := by
  refine ⟨by linarith, by linarith, by ring⟩

/-- Paper: D11 §5.1(2), l.395: the `0.10δL` buffer: `R g^{b_j - W} ≤ g^{b_j' - ⌊0.10δL⌋}` with
`b_j' = b_j - ⌊0.50δL⌋`, i.e. `⌊0.4x⌋ + ⌊0.5x⌋ + ⌊0.1x⌋ ≤ ⌊x⌋` (`x = δL`). -/
theorem buffer_floor (x : ℝ) : ⌊0.4 * x⌋ + ⌊0.5 * x⌋ + ⌊0.1 * x⌋ ≤ ⌊x⌋ := by
  have h1 := Int.le_floor_add (0.4 * x) (0.5 * x)
  have h2 := Int.le_floor_add (0.4 * x + 0.5 * x) (0.1 * x)
  have : 0.4 * x + 0.5 * x + 0.1 * x = x := by ring
  rw [this] at h2; omega

/-- Paper: D11 eq:bad_freq, l.315 (and Lemma `lem:j0_equi`): `R^{-1/2} = g^{-⌊0.20δL⌋}` is not an
identity (`R = g^{⌊0.40δL⌋}`): in general `⌊0.2x⌋ ≤ ⌊0.4x⌋/2`, i.e. `R^{-1/2} ≤ g^{-⌊0.2δL⌋}`,
which is the safe direction for every use (the bad sets are defined with the larger threshold). -/
theorem Rhalf_le (x : ℝ) : 2 * ⌊0.2 * x⌋ ≤ ⌊0.4 * x⌋ := by
  have h := Int.le_floor_add (0.2 * x) (0.2 * x)
  have : 0.2 * x + 0.2 * x = 0.4 * x := by ring
  rw [this] at h; omega

/-- Witness that `R^{-1/2} = g^{-⌊0.20δL⌋}` fails as an identity: `δL = 8.75`. -/
theorem Rhalf_identity_fails : ((⌊(0.4 : ℝ) * 8.75⌋ : ℤ) : ℝ) / 2 ≠ ⌊(0.2 : ℝ) * 8.75⌋ := by
  have h1 : ⌊(0.4 : ℝ) * 8.75⌋ = 3 := by rw [Int.floor_eq_iff]; norm_num
  have h2 : ⌊(0.2 : ℝ) * 8.75⌋ = 1 := by rw [Int.floor_eq_iff]; norm_num
  rw [h1, h2]; norm_num

/-- Paper: D11 §5.1(1), l.394: the top-boundary count: total arc length
`Tθ_i ≥ X^{10δ - 0.025δ - 0.0005δ}/4 ≥ X^{9.97δ}/4`, and
`(Tθ + 1)(e/θ + 1) ≤ 4 T e` for `e = g^{-ρ₁}` whenever `θ ≤ e`, `Tθ ≥ 1`, `Te ≥ 1`. -/
theorem top_boundary_count {T θ e : ℝ} (hT : 0 < T) (hθ : 0 < θ) (he : 0 < e) (hθe : θ ≤ e)
    (hTθ : 1 ≤ T * θ) (hTe : 1 ≤ T * e) : (T * θ + 1) * (e / θ + 1) ≤ 4 * (T * e) := by
  have e1 : (T * θ + 1) * (e / θ + 1) = T * e + T * θ + e / θ + 1 := by
    field_simp; ring
  have e2 : e / θ ≤ T * e := by
    rw [div_le_iff₀ hθ]; nlinarith
  have e3 : T * θ ≤ T * e := by nlinarith
  rw [e1]; linarith

theorem top_boundary_arc {δ : ℝ} (h0 : 0 < δ) :
    (10 - 0.025 - 0.0005) * δ = 9.9745 * δ ∧ 9.97 * δ ≤ 9.9745 * δ := by
  constructor <;> [ring; linarith]

/-- Paper: D11 §5.1(2), l.395: carry-bad exponents: `X^{-9.80δ + 0.0005δ}` per `(h, j, i)`,
summed over `h ≤ H_co = X^{0.2δ}`: `X^{-9.5995δ} = O(X^{-9.59δ})`; outside the carry-bad set
`T‖hξ/g^{b_j'}‖ ≥ X^{10δ - 9.8δ} = X^{0.20δ}`. -/
theorem carry_bad_exponents {δ : ℝ} (h0 : 0 < δ) :
    -9.8 * δ + 0.0005 * δ + 0.2 * δ ≤ -9.59 * δ ∧ 10 * δ - 9.8 * δ = 0.2 * δ := by
  constructor <;> [linarith; ring]

/-- **Minor slip (FAILS as stated).** Paper: D11 §5.1(2), l.395: "since
`g^{b_j'} ≤ g^{b₂ − 0.50δL} ≤ QK X^{−0.5δ}`".  With `b₂' = ⌈log_g QK⌉ + ⌊0.25ρ⌋ − ⌊0.5δL⌋`
(`y = log_g QK`, `ℓ = δL`) one has `b₂' > y − 0.5ℓ` as soon as `ℓ > 250`, i.e.
`g^{b₂'} > QK X^{−0.5δ}`: the term `⌊0.25ρ⌋ ≈ 0.005δL` was dropped.  What is true is
`g^{b_j'} ≤ g² QK X^{−0.495δ}`, so the range of `U` covers `≥ X^{0.495δ}/g²` (not `X^{0.5δ}`)
full periods; harmless. -/
theorem carry_period_fails {ℓ y ρ C F₁ F₂ : ℝ} (hC : y ≤ C) (hρ : 0.02 * ℓ - 1 ≤ ρ)
    (hF₁ : 0.25 * ρ - 1 ≤ F₁) (hF₂ : F₂ ≤ 0.5 * ℓ) (hℓ : 250 < ℓ) :
    y - 0.5 * ℓ < C + F₁ - F₂ := by linarith

theorem carry_period_true {ℓ y ρ C F₁ F₂ : ℝ} (hC : C ≤ y + 1) (hρ : ρ ≤ 0.02 * ℓ)
    (hF₁ : F₁ ≤ 0.25 * ρ) (hF₂ : 0.5 * ℓ - 1 ≤ F₂) : C + F₁ - F₂ ≤ y - 0.495 * ℓ + 2 := by
  linarith

/-- Paper: D11 Lemma `lem:torus_2d`, l.414 and l.418: the `≤ 2^{s+1}g^{ρ+ρ₁}` jump lines
(`ρ₁ ≤ 0.025ρ`) of width `2g^{-1.5ρ}` have measure `O_s(g^{-0.475ρ})`, and the Fejér sum
`3g^{2ρ} = 3X^{0.04δ}` times `X^{-0.5δ}` is `≤ X^{-0.45δ}` (`ρ = 0.02δL` in units of `log g`). -/
theorem torus_measure {ρ ρ₁ : ℝ} (hρ₁ : ρ₁ ≤ 0.025 * ρ) :
    ρ + ρ₁ - 1.5 * ρ ≤ -0.475 * ρ := by linarith

theorem torus_exponents {δ : ℝ} (h0 : 0 < δ) :
    2 * 0.02 * δ = 0.04 * δ ∧ 0.04 * δ - 0.5 * δ ≤ -0.45 * δ ∧ -10 * δ + 9.5 * δ = -0.5 * δ := by
  refine ⟨by ring, by linarith, by ring⟩

/-- Paper: D11 Lemma `lem:torus_2d`, case `h₁ + h₂ ≠ 0`, l.422: `|θ₁| ≪ K^{-1}g^{0.75ρ} ≤
X^{-93.9δ}`; bad fraction `g^{2ρ+ρ₁}Δ_eq + g^{0.75ρ}/K ≪ X^{-9.45δ}` per pair, `O(X^{-9.3δ})`
over `9g^{4ρ}` pairs.  Case `h₁ + h₂ = 0`, l.423: with `L_ℓ ≥ X^{37.99δ}` (all quadrants, all
boxes), `|θ_step| ≪ X^{-37.9δ}`, bad fraction `≪ X^{-9.45δ}` per `h₁`, `O(X^{-9.4δ})` in all. -/
theorem torus_cases {δ k L : ℝ} (h0 : 0 < δ) (hk : 94 * δ ≤ k) (hL : 37.99 * δ ≤ L) :
    -k + 0.015 * δ ≤ -93.9 * δ ∧ 0.04 * δ + 0.0005 * δ - 9.5 * δ ≤ -9.45 * δ ∧
      0.015 * δ - k ≤ -9.45 * δ ∧ -9.4595 * δ + 0.08 * δ ≤ -9.3 * δ ∧
      -L + 0.015 * δ ≤ -37.9 * δ ∧ 0.015 * δ - L ≤ -9.45 * δ ∧
      -9.4595 * δ + 0.04 * δ ≤ -9.4 * δ ∧ -9.3 * δ ≤ -9 * δ := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

/-- Paper: D11 Lemma `lem:j0_equi`, l.434: the range of `U` contains `≥ g^{9W − 1.25ρ − ρ₁ − 1}
≥ X^{8.9δ}` full periods (units of `log g`, `ℓ = δL ≥ 135`); and the bad fraction
`X^{−0.20δ + 0.0005δ + 0.04δ} = X^{−0.1595δ} = O(X^{−0.159δ})`. -/
theorem j0_exponents {ℓ W ρ ρ₁ δ : ℝ} (h0 : 0 < δ) (hW : ℓ - 1 ≤ W) (hρ : ρ ≤ 0.02 * ℓ)
    (hρ₁ : ρ₁ ≤ 0.0005 * ℓ) (hℓ : 135 ≤ ℓ) :
    8.9 * ℓ ≤ 9 * W - 1.25 * ρ - ρ₁ - 1 ∧ -0.20 * δ + 0.0005 * δ + 0.04 * δ ≤ -0.159 * δ := by
  constructor <;> linarith

/-- **Minor slip (FAILS as stated).** Paper: D11 Lemma `lem:j0_equi` proof, l.434: "the range of
`U` contains at least `g^{9W − ρ₁ − 1}` full periods".  For `h` prime to `g`,
`P_h = g^{B_top − 9W}` and `QK < g^{B_top − ⌊1.25ρ⌋ − ρ₁}`, so the number of periods
`15QK/P_h < 15 g^{9W − ⌊1.25ρ⌋ − ρ₁}`, which is `< g^{9W − ρ₁ − 1}` once `⌊1.25ρ⌋ ≥ 6`
(`c = log_g 15 ≤ 4`).  The `−1.25ρ` was dropped; the final bound `X^{8.9δ}` still holds
(`j0_exponents`). -/
theorem j0_periods_fails {W ρ₁ F c E : ℝ} (hc : c ≤ 4) (hF : 6 ≤ F)
    (hE : E < 9 * W - F - ρ₁ + c) : E < 9 * W - ρ₁ - 1 := by linarith

/-- Paper: D11 §5.3, l.445: Koksma–Hlawka error
`s 2^{s+2} g^{ρ+ρ₁} · g^{−2ρ} ≪_s g^{−0.95ρ}` (discrepancy `≪ H_cut^{−1} = g^{−2ρ}`),
using `ρ₁ ≤ 0.025ρ`. -/
theorem KH_exponent {ρ ρ₁ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ₁ ≤ 0.025 * ρ) :
    ρ + ρ₁ - 2 * ρ ≤ -0.975 * ρ ∧ -0.975 * ρ ≤ -0.95 * ρ := by
  constructor <;> linarith

/-- `ρ₁ ≤ η_Gow ρ/4 < 0.025ρ` (eq:rho1_def, l.111, with `η_Gow < 1/20`). -/
theorem rho1_small {ρ ρ₁ η : ℝ} (hρ : 0 ≤ ρ) (hη0 : 0 ≤ η) (hη : η < 1 / 20)
    (hρ₁ : ρ₁ ≤ η * ρ / 4) : ρ₁ ≤ 0.0125 * ρ ∧ ρ₁ ≤ 0.025 * ρ := by
  have : η * ρ ≤ 1 / 20 * ρ := by nlinarith
  constructor <;> linarith

/-- Paper: D11 §5.3, l.449–452: `g^{2ρ₁ − 2^{s+2}η_Gow(ρ+ρ₁)} ≤ g^{−14ρ₁}`.  Since
`2^{s+2}η_Gow = η₀(s+2)`, this is `16ρ₁ ≤ η₀(ρ + ρ₁)`, which follows from
`ρ₁ ≤ η_Gow ρ/4 = η₀ρ/(4·2^{s+2})` and `2^{s+2} ≥ 4` (`P = 2^{s+2}`). -/
theorem gowers_closure {ρ ρ₁ η₀ P : ℝ} (hρ : 0 ≤ ρ) (hρ₁0 : 0 ≤ ρ₁) (hη : 0 < η₀) (hP : 4 ≤ P)
    (hρ₁ : ρ₁ ≤ η₀ / P * ρ / 4) : 2 * ρ₁ - P * (η₀ / P) * (ρ + ρ₁) ≤ -14 * ρ₁ := by
  have hP0 : 0 < P := by linarith
  have e : P * (η₀ / P) = η₀ := by field_simp
  rw [e]
  have h1 : ρ₁ * (4 * P) ≤ η₀ * ρ := by
    have := mul_le_mul_of_nonneg_right hρ₁ (show (0:ℝ) ≤ 4 * P by linarith)
    have e2 : η₀ / P * ρ / 4 * (4 * P) = η₀ * ρ := by field_simp
    linarith
  nlinarith

/-- Paper: D11 §5.3, l.445–447 and l.414: the error terms `g^{−0.95ρ}log X`, `g^{−0.25ρ}`
(Riemann sum), `X^{−0.45δ}`, `X^{−0.58δ}`, `X^{−0.60δ}` and `g^{−0.475ρ}` are all dominated by
the top-carry term `g^{−ρ₁}` (units of `log g`, `log_g log X ≤ 10^{-4}δL`, `ℓ = δL ≥ 60`). -/
theorem error_dominance {ℓ ρ ρ₁ lam : ℝ} (hρ : 0.02 * ℓ - 1 ≤ ρ) (hρ' : ρ ≤ 0.02 * ℓ)
    (hρ₁ : ρ₁ ≤ 0.025 * ρ) (hlam : lam ≤ 0.0001 * ℓ) (hℓ : 60 ≤ ℓ) :
    lam - 0.95 * ρ ≤ -0.475 * ρ ∧ -0.475 * ρ ≤ -ρ₁ ∧ -0.25 * ρ ≤ -ρ₁ ∧ -0.45 * ℓ ≤ -ρ₁ ∧
      -0.58 * ℓ ≤ -ρ₁ ∧ -0.6 * ℓ ≤ -ρ₁ := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### eq:explicit_eta -/

/-- `η_II(g, b, ε) := 2^{−(s+3)} min(0.0005δ, η_Gow · 0.02δ/4)` (eq:explicit_eta, l.456). -/
def etaII (δ η : ℝ) (s : ℕ) : ℝ := 1 / 2 ^ (s + 3) * min (0.0005 * δ) (1 / 4 * η * 0.02 * δ)

/-- Paper: D11 eq:explicit_eta, l.456: `η_II > 0`; moreover, since `η_Gow < 1/20 < 1/10`
(`etaGow_lt`), the minimum is always the second entry: `η_II = 0.005 η_Gow δ / 2^{s+3}`
(the `0.0005δ` branch is never active). -/
theorem etaII_pos_and_branch {δ η : ℝ} (s : ℕ) (h0 : 0 < δ) (hη0 : 0 < η) (hη : η < 1 / 10) :
    0 < etaII δ η s ∧ etaII δ η s = 0.005 * η * δ / 2 ^ (s + 3) := by
  unfold etaII
  have hm : min (0.0005 * δ) (1 / 4 * η * 0.02 * δ) = 1 / 4 * η * 0.02 * δ := by
    apply min_eq_right; nlinarith
  rw [hm]
  refine ⟨by positivity, by ring⟩

/-- Paper: D11 eq:rho1_def (l.111) and eq:explicit_eta: the saving `g^{−ρ₁/2^{s+3}}` in `|S|`
equals `X^{−(ρ₁/L)/2^{s+3}}`, and `ρ₁ ≥ min(0.0005, 0.005η)·δL − 1 − η/4` (floors), so
`ρ₁/L → min(0.0005δ, 0.005ηδ) = 2^{s+3}η_II`: every fixed `η < η_II` is reached for large `X`. -/
theorem rho1_lower {ℓ ρ F₁ F₂ η : ℝ} (hη : 0 ≤ η) (hρ : 0.02 * ℓ - 1 ≤ ρ)
    (hF₁ : 0.0005 * ℓ - 1 ≤ F₁) (hF₂ : η * ρ / 4 - 1 ≤ F₂) :
    min (0.0005 * ℓ) (0.005 * η * ℓ) - 1 - η / 4 ≤ min F₁ F₂ := by
  have h2 : 0.005 * η * ℓ - 1 - η / 4 ≤ F₂ := by nlinarith
  rcases le_total F₁ F₂ with h | h
  · rw [min_eq_left h]; linarith [min_le_left (0.0005 * ℓ) (0.005 * η * ℓ)]
  · rw [min_eq_right h]; linarith [min_le_right (0.0005 * ℓ) (0.005 * η * ℓ)]

/-- Paper: D11 §5.3, l.455: every bad-set density entering `|S|²` with exponent `−cδ`,
`c ≥ 0.0005` (large `g₀`: 0.0005; `ℰ_all`: 1.99; `j`-bad: 0.04; carry-bad: 9.59; torus: 9;
`j = 0`: 0.159; diagonal: 37.99) costs at most `X^{−cδ/2} ≤ X^{−η_II}` in `|S|`. -/
theorem bad_sets_vs_etaII {δ η c : ℝ} (s : ℕ) (h0 : 0 < δ) (hc : 0.0005 ≤ c) :
    etaII δ η s ≤ c * δ / 2 := by
  unfold etaII
  have hm : min (0.0005 * δ) (1 / 4 * η * 0.02 * δ) ≤ 0.0005 * δ := min_le_left _ _
  have h8 : (8 : ℝ) ≤ 2 ^ (s + 3) := by
    have : (2:ℝ) ^ 3 ≤ 2 ^ (s + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this ⊢; linarith
  have hpos : (0 : ℝ) < 2 ^ (s + 3) := by positivity
  rcases le_or_gt (min (0.0005 * δ) (1 / 4 * η * 0.02 * δ)) 0 with hn | hp
  · have : 1 / 2 ^ (s + 3) * min (0.0005 * δ) (1 / 4 * η * 0.02 * δ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
    nlinarith
  · have h1 : (1:ℝ) / 2 ^ (s + 3) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h8
    have : 1 / 2 ^ (s + 3) * min (0.0005 * δ) (1 / 4 * η * 0.02 * δ) ≤
        1 / 8 * (0.0005 * δ) := mul_le_mul h1 hm hp.le (by norm_num)
    nlinarith

/-! ## §6: Digital Chen and corollaries -/

/-- Paper: D11 §6, l.465–466: `ε = 10^{-4}`, `δ = ε/36`: `1/2 + 152δ < 0.5005 < 0.501` (and
`1/2 + 153δ < 0.501`, so `TI(0.501)` gives `TI(1/2 + 153δ)`); `z₁z₂⁴ = N^{1.11 − 80δ} > N`; the
switching factors have `min(r, k) ≥ z₂ = N^{1/4 − 20δ} ≥ N^{94δ}`; and `P < z₂ ≤ X^{1/4 − 20δ}`
fits the extension clause. -/
theorem chen_params :
    let δ : ℝ := 1e-4 / 36
    1 / 2 + 152 * δ < 0.5005 ∧ (0.5005 : ℝ) < 0.501 ∧ 1 / 2 + 153 * δ < 0.501 ∧
      1 < 0.11 + 4 * (1 / 4 - 20 * δ) ∧ 0.11 + 4 * (1 / 4 - 20 * δ) = 1.11 - 80 * δ ∧
      94 * δ ≤ 1 / 4 - 20 * δ := by
  intro δ
  refine ⟨by norm_num [δ], by norm_num, by norm_num [δ], by norm_num [δ], by ring,
    by norm_num [δ]⟩

/-- Paper: D11 §6, l.466: a squarefree `n < N` coprime to `P(z₁)` with `Ω(n) ≥ 5` and at most
one prime factor in `[z₁, z₂)` has `n ≥ z₁z₂⁴ > N` (exponents `x_i = log_N p_i`). -/
theorem chen_omega5 {δ x₁ x₂ x₃ x₄ x₅ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 36000)
    (h1 : 0.11 ≤ x₁) (h2 : 1 / 4 - 20 * δ ≤ x₂) (h3 : 1 / 4 - 20 * δ ≤ x₃)
    (h4 : 1 / 4 - 20 * δ ≤ x₄) (h5 : 1 / 4 - 20 * δ ≤ x₅) : 1 < x₁ + x₂ + x₃ + x₄ + x₅ := by
  linarith

/-- Paper: D11 §6, l.484–486 (the recomputed net constant).  With the main terms exactly as
printed (`T₁ = 5.0751`, `T₂ = 2.5561`, `½T_{3a} = 1.6569`, `T_{3b} = 0.5898`,
`½T_{4a} = 0.0471`, `T_{4b} = 8·10^{-11}`), the net constant is `0.2252 − 8·10^{-11}`, so the
paper's `+0.2251` is a correct (rounded-down) lower bound. -/
theorem chen_net_exact :
    (5.0751 : ℝ) - 2.5561 - 1.6569 - 0.5898 - 0.0471 - 8e-11 = 0.2252 - 8e-11 ∧
      (0.2251 : ℝ) < 0.2252 - 8e-11 ∧ (0.2252 : ℝ) - 8e-11 < 0.2252 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Paper: D11 §6, l.484–486, with the sieve-function values taken as hypotheses (they are
integrals of the linear-sieve functions `f, F`, not evaluated in Lean).  If each printed
4-decimal value is correct to `±5·10^{-5}` (rounding) and `T_{4b} ≤ 10^{-10}`, the net constant
is `≥ 0.2249 > 0.22`; so "`≥ 0.22/b · 𝔖₂(N)N/(log N)²`" (l.486) follows, while the exact
figure `+0.2251` needs the values to more digits than printed. -/
theorem chen_net_pos {T₁ T₂ hT3a T3b hT4a T4b : ℝ} (h1 : 5.07505 ≤ T₁) (h2 : T₂ ≤ 2.55615)
    (h3 : hT3a ≤ 1.65695) (h4 : T3b ≤ 0.58985) (h5 : hT4a ≤ 0.04715) (h6 : T4b ≤ 1e-10) :
    0.2249 ≤ T₁ - T₂ - hT3a - T3b - hT4a - T4b ∧ 0.22 < T₁ - T₂ - hT3a - T3b - hT4a - T4b := by
  constructor <;> linarith

/-- Paper: D11 Cor. `cor:linear_chen` proof, l.531: without sifting `p ∣ c₁` the switching terms
double and the constant becomes `5.0751 − 2.5561 − 2·2.2938 = −2.07 < 0`; `2.2938` is the sum
`1.6569 + 0.5898 + 0.0471 (+ 8·10^{-11})`. -/
theorem linear_chen_negative :
    (1.6569 : ℝ) + 0.5898 + 0.0471 = 2.2938 ∧
      (5.0751 : ℝ) - 2.5561 - 2 * (2.2938 + 8e-11) < -2.06 ∧
      (5.0751 : ℝ) - 2.5561 - 2 * 2.2938 = -2.0686 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Paper: D11 Cor. `cor:smooth_shifted` proof, l.551: with `ε' = ε/2 ∈ (0, 1/2000)`,
`r ≥ 2/ε'`, `α₁ = (½ − ε')/r`, `α₂ = (½ − ε'/2)/r`: `α₂ ≤ ε'/4`, the support
`[X^{rα₁}, X^{rα₂}] = [X^{½−ε'}, X^{½−ε'/2}]`, and `p + a ≤ 2X` has at most
`⌊1/α₁⌋ + 1 ≤ 3r` prime factors in `𝒫` (for `X` large: `1/α₁ + 1 ≤ 3r`). -/
theorem smooth_params {ε' r : ℝ} (he : 0 < ε') (he' : ε' < 1 / 2000) (hr : 2 / ε' ≤ r) :
    (1 / 2 - ε' / 2) / r ≤ ε' / 4 ∧ r * ((1 / 2 - ε') / r) = 1 / 2 - ε' ∧
      r * ((1 / 2 - ε' / 2) / r) = 1 / 2 - ε' / 2 ∧ 1 / ((1 / 2 - ε') / r) + 1 ≤ 3 * r := by
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hr1 : 2 ≤ r * ε' := by rwa [div_le_iff₀ he] at hr
  have hr4000 : 4000 ≤ r := by
    by_contra h; push Not at h; nlinarith
  refine ⟨?_, by field_simp, by field_simp, ?_⟩
  · rw [div_le_iff₀ hr0]; nlinarith
  · rw [one_div_div, div_add_one (by linarith), div_le_iff₀ (by linarith)]; nlinarith

/-- Paper: D11 Cor. `cor:smooth_shifted` proof, l.551: the `r`-fold convolution is
well-factorable at level `D_eff = X^{½ − ε'/4}`: with `d₁ = log_X D₁ ≥ 0`,
`r₁ = ⌊d₁/α₂⌋ < r` (the case `r₁ = r` is trivial) and `r₂ = r − r₁`, both factors fit:
`r₁α₂ ≤ d₁` and `r₂α₂ ≤ (½ − ε'/4) − d₁` (here `rα₂ = ½ − ε'/2` and `α₂ ≤ ε'/4`). -/
theorem smooth_wf_split {ε' α₂ d₁ r r₁ : ℝ} (hα : 0 < α₂) (hα4 : α₂ ≤ ε' / 4)
    (hrα : r * α₂ = 1 / 2 - ε' / 2) (hr₁ : r₁ ≤ d₁ / α₂) (hr₁' : d₁ / α₂ - 1 < r₁) :
    r₁ * α₂ ≤ d₁ ∧ (r - r₁) * α₂ ≤ (1 / 2 - ε' / 4) - d₁ := by
  have e1 : d₁ / α₂ * α₂ = d₁ := by field_simp
  have a1 : r₁ * α₂ ≤ d₁ / α₂ * α₂ := mul_le_mul_of_nonneg_right hr₁ hα.le
  have a2 : (d₁ / α₂ - 1) * α₂ < r₁ * α₂ := mul_lt_mul_of_pos_right hr₁' hα
  have e2 : (d₁ / α₂ - 1) * α₂ = d₁ - α₂ := by rw [sub_mul, e1, one_mul]
  constructor
  · linarith
  · have : (r - r₁) * α₂ = r * α₂ - r₁ * α₂ := by ring
    rw [this, hrα]; linarith

/-- Paper: D11 Cor. `cor:smooth_shifted` proof, l.553: Mertens gives
`∑_{p ∈ 𝒫} 1/(p−1) = log(α₂/α₁) + o(1) ≥ ε'`, which needs `log(α₂/α₁) > ε'` strictly:
`α₂/α₁ = (1 − ε')/(1 − 2ε')` and `log((1 − ε')/(1 − 2ε')) ≥ ε'/(1 − ε') > ε'`. -/
theorem smooth_mertens {ε' : ℝ} (he : 0 < ε') (he' : ε' < 1 / 4) :
    ε' < Real.log ((1 / 2 - ε' / 2) / (1 / 2 - ε')) := by
  have hx : 0 < (1 / 2 - ε' / 2) / (1 / 2 - ε') := by
    apply div_pos <;> linarith
  have h := Real.one_sub_inv_le_log_of_pos hx
  have n1 : (1 / 2 - ε' / 2) ≠ 0 := by intro h; linarith
  have n2 : (1 / 2 - ε') ≠ 0 := by intro h; linarith
  have n3 : (1 - ε') ≠ 0 := by intro h; linarith
  have e : 1 - ((1 / 2 - ε' / 2) / (1 / 2 - ε'))⁻¹ = ε' / (1 - ε') := by
    rw [inv_div, eq_div_iff n3]
    field_simp
    ring
  rw [e] at h
  have : ε' < ε' / (1 - ε') := by
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  linarith

/-- Paper: D11 Remark `rem:polymath_gap`(2), l.559: `s = ⌈72/ε⌉ + 2 = ⌈2/δ⌉ + 2`, and for
`ε < 10^{-3}`, `s ≥ 72,000` (l.455). -/
theorem s_formula {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 1000) :
    2 / (ε / 36) = 72 / ε ∧ 72000 < ⌈72 / ε⌉ + 2 := by
  refine ⟨by field_simp; ring, ?_⟩
  have : (72000 : ℝ) < 72 / ε := by rw [lt_div_iff₀ h0]; linarith
  have h2 : (72 / ε : ℝ) ≤ ⌈72 / ε⌉ := Int.le_ceil _
  have h3 : (72000 : ℝ) < (⌈72 / ε⌉ : ℝ) := lt_of_lt_of_le this h2
  have : (72000 : ℤ) < ⌈72 / ε⌉ := by exact_mod_cast h3
  omega

/-- Paper: D11 Remark `rem:polymath_gap`(2), l.559: `s·2^{s+1} ≤ X^{0.01δ}` forces
`log X ≥ 100(s+1) log 2/δ`; at `ε = 10^{-4}`: `δ = 10^{-4}/36`, `2/δ = 720000`, `s = 720002`,
and `log₂ X ≥ 100(s+1)/δ = 25 920 108 000 000 ≈ 2.592·10^{13}`.  The paper's
"`X₀ ≥ 2^{2.6·10^{13}}`" slightly overstates what this constraint forces (`2^{2.592·10^{13}}`);
cosmetic. -/
theorem threshold_numbers :
    ⌈(2 : ℝ) / (1e-4 / 36)⌉ = 720000 ∧
      (100 : ℝ) * (720002 + 1) / (1e-4 / 36) = 25920108000000 ∧
      (25920108000000 : ℝ) < 2.6e13 := by
  refine ⟨by rw [Int.ceil_eq_iff]; norm_num, by norm_num, by norm_num⟩

/-- `log X ≥ 100(s+1)log 2/δ` from `2^{s+1} ≤ s·2^{s+1} ≤ X^{0.01δ}` (logs: `lX = log X`). -/
theorem threshold_forced {δ lX s l2 : ℝ} (h0 : 0 < δ) (h : (s + 1) * l2 ≤ 0.01 * δ * lX) :
    100 * (s + 1) * l2 / δ ≤ lX := by
  rw [div_le_iff₀ h0]; linarith

/-! ## §7.5: numerical values for bounded gaps -/

/-- Paper: D11 §7.5, l.746: `η_* = 0.14`, `θ = 0.4999/1.14 = 0.438509…`, `2/θ = 4.560912…`;
also `θ < 1/2` (used in Lemma `lem:gp_main`) and `θ(1 + η_*) = ½ − 10^{-4}` (Lemma
`lem:gp_dense`). -/
theorem theta_values :
    let θ : ℝ := 0.4999 / 1.14
    0.438508 < θ ∧ θ < 0.438509 ∧ 4.560912 < 2 / θ ∧ 2 / θ < 4.560913 ∧ θ < 1 / 2 ∧
      θ * (1 + 0.14) = 1 / 2 - 1e-4 := by
  intro θ
  refine ⟨by norm_num [θ], by norm_num [θ], by norm_num [θ], by norm_num [θ], by norm_num [θ],
    by norm_num [θ]⟩

/-- Polymath8b-type input, taken as a hypothesis: the numerical value
`M_{154}^{[0.14]} ≥ 4.56616` (D11 §7.5: certified by directed-rounding exact-integer convolutions and exact rationals, scripts/verify-GPC-D11/; earlier FFT evaluation of `k J₁(F)/I(F)` for
`F = ∏ (1 + 538 t_i)^{-1}` on `𝒯_{154}(0.14)`, Richardson-extrapolated; not interval-certified
in the paper). -/
def M154Bound (M : ℝ) : Prop := 4.56616 ≤ M

/-- Paper: D11 §7.5, l.748 and Cor. `cor:gp_numbers`(1),(2), l.764: given `M_{154}^{[0.14]} ≥
4.56616` (hypothesis), the criterion eq:gp_crit `M_k^{[η_*]} > 2(m−1)/θ` holds for `k = 154`,
`m = 2`, `η_* = 0.14`; the margin is `> 0.0052`. -/
theorem gp_crit_154 {M : ℝ} (hM : M154Bound M) :
    let θ : ℝ := (1 / 2 - 1e-4) / (1 + 0.14)
    2 * ((2 : ℝ) - 1) / θ < M ∧ 0.0052 < M - 2 * ((2 : ℝ) - 1) / θ := by
  intro θ
  unfold M154Bound at hM
  have : 2 * ((2 : ℝ) - 1) / θ < 4.56092 := by norm_num [θ]
  constructor <;> linarith

/-- Paper: D11 §7.5, l.746–750: the grid values `4.566111, 4.566315, 4.566366` (meshes `10^{-4}`,
`5·10^{-5}`, `2.5·10^{-5}`) have successive differences in ratio `4` (second order), Richardson
gives `4.566366 + (4.566366 − 4.566315)/3 = 4.566383 ≈ 4.56638`, and the margin over `2/θ` is
`≈ 0.0055`; `k = 153` gives `4.5594 < 2/θ` (criterion fails); Cor. `cor:gp_numbers`(3) uses
`4.5610 > 2/θ`. -/
theorem richardson_check :
    let θ : ℝ := 0.4999 / 1.14
    ((4.566315 : ℝ) - 4.566111) / (4.566366 - 4.566315) = 4 ∧
      (4.566366 : ℝ) + (4.566366 - 4.566315) / 3 = 4.566383 ∧
      0.00546 < (4.56638 : ℝ) - 2 / θ ∧ (4.56638 : ℝ) - 2 / θ < 0.00547 ∧
      (4.5594 : ℝ) < 2 / θ ∧ 2 / θ < (4.5610 : ℝ) ∧ (4.5609 : ℝ) < 2 / θ := by
  intro θ
  refine ⟨by norm_num, by norm_num, by norm_num [θ], by norm_num [θ], by norm_num [θ],
    by norm_num [θ], by norm_num [θ]⟩

/-- Paper: D11 Cor. `cor:gp_numbers`(1),(2), Remark `rem:gp_parity`: the diameters
`2729 − 207 = 2522`, `9261 − 783 = 8478`, `2061 − 729 = 1332`. -/
theorem diameters : 2729 - 207 = 2522 ∧ 9261 - 783 = 8478 ∧ 2061 - 729 = 1332 := by decide


/-! ## Summary -/

/-- **Summary (D11 parameter bookkeeping).**  Paper: D11 §1.1 (eq:params_split–eq:params_E),
§§2–6, eq:explicit_eta, §7.5.  Collects the main exponent facts: the split `(D₁, D₂)` for every
admissible box; exhaustiveness of the four quadrants and the margins of each; the Type I level;
the regime conditions of Lemmas `lem:quadA`–`lem:quadC`; the `0.10δL` buffer; the Gowers closure
`g^{2ρ₁ − η₀(ρ+ρ₁)} ≤ g^{−14ρ₁}`; positivity and the active branch of `η_II`; the Chen constant
from its six inputs (hypotheses); and the bounded-gaps criterion from `M_{154} ≥ 4.56616`
(hypothesis).  Not covered: the analytic estimates producing these exponents. -/
theorem d11_params_summary :
    (∀ δ m k : ℝ, Box δ m k →
      k - 62 * δ ≤ eD1 δ m ∧ eD1 δ m ≤ k - 61.99 * δ ∧ eD1 δ m + 2 * eD2 δ m = m - 10 * δ ∧
        25.995 * δ ≤ eD2 δ m) ∧
    (∀ δ a₁ a₂ : ℝ, (11 * δ ≤ a₁ ∧ 24 * δ ≤ a₂) ∨
      ((a₂ < 24 * δ ∧ 24 * δ ≤ a₁ + a₂) ∨ (a₁ < 11 * δ ∧ 24 * δ ≤ a₁ + a₂ ∧ a₁ + a₂ < 50 * δ)) ∨
      (a₁ < 11 * δ ∧ 50 * δ ≤ a₁ + a₂) ∨ (a₁ + a₂ < 24 * δ)) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 / 36000 → 1 / 2 + 153 * δ < 0.5043) ∧
    (∀ δ a₁ t μ c : ℝ, 0 < δ → 11 * δ ≤ a₁ → 23.9995 * δ ≤ t → c ≤ 40 * δ → 0 ≤ μ →
      μ ≤ 59 * δ - c ∨ (18.001 * δ ≤ μ ∧ μ ≤ a₁ + 2 * t - 10 * δ) ∨
      (a₁ + t + 13.001 * δ ≤ μ ∧ μ ≤ 2 * a₁ + 2 * t - 5 * δ) ∨ 2 * a₁ + 2 * t - 5 * δ ≤ μ) ∧
    (∀ x : ℝ, ⌊0.4 * x⌋ + ⌊0.5 * x⌋ + ⌊0.1 * x⌋ ≤ ⌊x⌋) ∧
    (∀ ρ ρ₁ η₀ P : ℝ, 0 ≤ ρ → 0 ≤ ρ₁ → 0 < η₀ → 4 ≤ P → ρ₁ ≤ η₀ / P * ρ / 4 →
      2 * ρ₁ - P * (η₀ / P) * (ρ + ρ₁) ≤ -14 * ρ₁) ∧
    (∀ (q b s K : ℕ), 2 ≤ q → 2 ≤ b → 1 ≤ s → ∀ δ : ℝ, 0 < δ →
      0 < etaII δ (etaGow q b s K) s ∧
        etaII δ (etaGow q b s K) s = 0.005 * etaGow q b s K * δ / 2 ^ (s + 3)) ∧
    (∀ T₁ T₂ hT3a T3b hT4a T4b : ℝ, 5.07505 ≤ T₁ → T₂ ≤ 2.55615 → hT3a ≤ 1.65695 →
      T3b ≤ 0.58985 → hT4a ≤ 0.04715 → T4b ≤ 1e-10 →
      0.22 < T₁ - T₂ - hT3a - T3b - hT4a - T4b) ∧
    (∀ M : ℝ, M154Bound M → 2 * ((2 : ℝ) - 1) / ((1 / 2 - 1e-4) / (1 + 0.14)) < M) := by
  refine ⟨fun δ m k h => ?_, quadrants_exhaustive, fun δ h0 h1 => (typeI_FM h0 h1).1,
    fun δ a₁ t μ c h0 ha ht hc hμ => quadA_cover h0 ha ht hc hμ, buffer_floor,
    fun ρ ρ₁ η₀ P h1 h2 h3 h4 h5 => gowers_closure h1 h2 h3 h4 h5, ?_,
    fun T₁ T₂ hT3a T3b hT4a T4b h1 h2 h3 h4 h5 h6 => (chen_net_pos h1 h2 h3 h4 h5 h6).2,
    fun M hM => (gp_crit_154 hM).1⟩
  · have h1 := split_D1_range h
    have h2 := split_positive h
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h2.1⟩
  · intro q b s K hq hb hs δ h0
    have he := etaGow_lt (K := K) hq hb hs
    exact etaII_pos_and_branch s h0 he.1 (by linarith [he.2])

end

end D11Params
end DigitSums

#print axioms DigitSums.D11Params.d11_params_summary
#print axioms DigitSums.D11Params.split_D1_range
#print axioms DigitSums.D11Params.split_positive
#print axioms DigitSums.D11Params.M_ge_sqrtX_fails
#print axioms DigitSums.D11Params.typeI_level
#print axioms DigitSums.D11Params.typeI_FM
#print axioms DigitSums.D11Params.trivial_boxes
#print axioms DigitSums.D11Params.extension_clause
#print axioms DigitSums.D11Params.diag_terms
#print axioms DigitSums.D11Params.offdiag_term
#print axioms DigitSums.D11Params.large_g0_tail
#print axioms DigitSums.D11Params.quadrants_exhaustive
#print axioms DigitSums.D11Params.quadA_consequences
#print axioms DigitSums.D11Params.quadB_consequences
#print axioms DigitSums.D11Params.quadC_consequences
#print axioms DigitSums.D11Params.quadD_consequences
#print axioms DigitSums.D11Params.A_bound
#print axioms DigitSums.D11Params.quadA_R1
#print axioms DigitSums.D11Params.quadA_R2
#print axioms DigitSums.D11Params.quadA_R3
#print axioms DigitSums.D11Params.quadA_R4
#print axioms DigitSums.D11Params.quadA_overlaps
#print axioms DigitSums.D11Params.quadA_cover
#print axioms DigitSums.D11Params.quadB_R2
#print axioms DigitSums.D11Params.quadB_R3
#print axioms DigitSums.D11Params.quadB_R3_stated_exponent_fails
#print axioms DigitSums.D11Params.quadB_overlaps
#print axioms DigitSums.D11Params.quadC_R2
#print axioms DigitSums.D11Params.quadC_R3
#print axioms DigitSums.D11Params.quadC_overlaps
#print axioms DigitSums.D11Params.E_all_exponent
#print axioms DigitSums.D11Params.k2_ET_margins
#print axioms DigitSums.D11Params.k2_quadD
#print axioms DigitSums.D11Params.k2_step
#print axioms DigitSums.D11Params.b2_identity
#print axioms DigitSums.D11Params.windows_count
#print axioms DigitSums.D11Params.j3_gap_lower
#print axioms DigitSums.D11Params.j3_gap_upper
#print axioms DigitSums.D11Params.j3_separation_fails
#print axioms DigitSums.D11Params.j3_separation_true
#print axioms DigitSums.D11Params.j3_exponents
#print axioms DigitSums.D11Params.j2_interval
#print axioms DigitSums.D11Params.j2_second_term
#print axioms DigitSums.D11Params.twobad_vs_etaII_holds
#print axioms DigitSums.D11Params.twobad_vs_etaII_fails
#print axioms DigitSums.D11Params.twobad_vs_etaII_witness
#print axioms DigitSums.D11Params.eta0_pos
#print axioms DigitSums.D11Params.eta0_lt
#print axioms DigitSums.D11Params.etaGow_lt
#print axioms DigitSums.D11Params.vdC_exponents
#print axioms DigitSums.D11Params.buffer_floor
#print axioms DigitSums.D11Params.Rhalf_le
#print axioms DigitSums.D11Params.Rhalf_identity_fails
#print axioms DigitSums.D11Params.top_boundary_count
#print axioms DigitSums.D11Params.top_boundary_arc
#print axioms DigitSums.D11Params.carry_bad_exponents
#print axioms DigitSums.D11Params.carry_period_fails
#print axioms DigitSums.D11Params.carry_period_true
#print axioms DigitSums.D11Params.torus_measure
#print axioms DigitSums.D11Params.torus_exponents
#print axioms DigitSums.D11Params.torus_cases
#print axioms DigitSums.D11Params.j0_exponents
#print axioms DigitSums.D11Params.j0_periods_fails
#print axioms DigitSums.D11Params.KH_exponent
#print axioms DigitSums.D11Params.rho1_small
#print axioms DigitSums.D11Params.gowers_closure
#print axioms DigitSums.D11Params.error_dominance
#print axioms DigitSums.D11Params.etaII_pos_and_branch
#print axioms DigitSums.D11Params.rho1_lower
#print axioms DigitSums.D11Params.bad_sets_vs_etaII
#print axioms DigitSums.D11Params.chen_params
#print axioms DigitSums.D11Params.chen_omega5
#print axioms DigitSums.D11Params.chen_net_exact
#print axioms DigitSums.D11Params.chen_net_pos
#print axioms DigitSums.D11Params.linear_chen_negative
#print axioms DigitSums.D11Params.smooth_params
#print axioms DigitSums.D11Params.smooth_wf_split
#print axioms DigitSums.D11Params.smooth_mertens
#print axioms DigitSums.D11Params.s_formula
#print axioms DigitSums.D11Params.threshold_numbers
#print axioms DigitSums.D11Params.threshold_forced
#print axioms DigitSums.D11Params.theta_values
#print axioms DigitSums.D11Params.gp_crit_154
#print axioms DigitSums.D11Params.richardson_check
#print axioms DigitSums.D11Params.diameters
#print axioms DigitSums.D11Params.split_product
#print axioms DigitSums.D11Params.split_exact
#print axioms DigitSums.D11Params.quadA_R2_nonempty
#print axioms DigitSums.D11Params.quadA_R3_nonempty

