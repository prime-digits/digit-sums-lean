import Mathlib
import DigitSums.H1.JointRecurrence

set_option maxRecDepth 100000

/-!
# Paper 1 v4.3, Section 5: the joint-recurrence steps of `prop:high-full` and `prop:term-full`

Both full-level propositions finish their Type II dispersion with the same move: a tuple
`(d, e, e', h)` is *bad* if a linear form `x_{d,e,e'} + h d² g² e e' β` is within `E` of an
integer, and `lem:joint` (PROVED in the tree: `DigitSums.H1.joint_recurrence`) shows that a
large bad set forces a small multiple `kβ` to be very close to an integer.  This file proves the
two contrapositives exactly as the paper uses them:

* `joint_bad_lt` : abstract contrapositive of `lem:joint`.
* `highFull_step3_bad_lt` : `prop:high-full`, Step 3.  With `T₀ = B^{5R₀W_s}`, `β = Wγ'`,
  `ε* = B^{KW_s}/B*` and `L_h B* D₁² (D₂/g)² ≍ N/g²`, the two mode bounds
  `B^{-n_B+ΓW_s} ≤ |γ'| ≤ B^{-(Γ-H₁-3)W_s}` make the bad tuple count `< DR²H/T₀`
  ("the bad tuple fraction is `O(T₀^{-1})`").
* `termFull_subcaseB_bad_lt` : `prop:term-full`, Step 4, Subcase B.  With `T = T₁`,
  `ε_v = T₁/L_v*`, `H₀ L_v* D₁² (D₂/g)² ≍ N/(b^{4l} g²)` and the Subcase B hypothesis
  `‖q₃α₂‖ > b^{4l}T₁^{600}/N` for `q₃ ≤ T₁^{600}`, the bad count is `< DR²H/T₁`.
* `subcase_dichotomy` : Subcases A and B of `prop:term-full` Step 4 are exhaustive.
* `subcaseA_denominator`, `subcaseA_gap_dvd` : the structural claim of Subcase A
  ("a gap free of `S` ... forces `v₂ ∣ r₀ b^{u-2l}`").

The constants of `prop:sampler` used by `prop:high-full` are those of Paper 1 v4.3 eq. before
`(eq:Ws-bound)`: `H₁ = 20(D+1)`, `K = 100(D+1)²`, `J = 400(D+1)²`, `Γ = 10⁵(D+1)³`,
`R₀ = 41D(D+1)`.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace DigitSums.H1.FullLevel

open DigitSums.H1

/-! ## Constants of `prop:sampler` (as used in Section 5) -/

/-- `H₁ = 20(D+1)`. -/
def cH1 (D : ℕ) : ℕ := 20 * (D + 1)
/-- `K = 100(D+1)²`. -/
def cK (D : ℕ) : ℕ := 100 * (D + 1) ^ 2
/-- `J = 400(D+1)²`. -/
def cJ (D : ℕ) : ℕ := 400 * (D + 1) ^ 2
/-- `Γ = 10⁵(D+1)³`. -/
def cΓ (D : ℕ) : ℕ := 100000 * (D + 1) ^ 3
/-- `R₀ = 41D(D+1)`. -/
def cR0 (D : ℕ) : ℕ := 41 * D * (D + 1)

/-- The constant inequalities that Section 5 quotes: `Γ/R₀ > 2400`, `Γ - K > 810R₀`, and
`Γ - H₁ - 3 > 2250R₀` (which gives `B^{(Γ-H₁-3)W_s} > T₀^{450}`), for every `D ≥ 1`;
the last conjunct is the integer form of `Γ - K > 810R₀` with one unit of slack. -/
theorem sampler_constants (D : ℕ) (hD : 1 ≤ D) :
    2400 * cR0 D < cΓ D ∧ 810 * cR0 D + cK D < cΓ D ∧
      2250 * cR0 D + cH1 D + 3 < cΓ D ∧ 810 * cR0 D + cK D + 2 ≤ cΓ D := by
  unfold cR0 cΓ cK cH1
  have h1 : (1 : ℕ) ≤ D := hD
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_pos (show 0 < D by omega) (show 0 < D by omega),
    mul_pos (mul_pos (show 0 < D by omega) (show 0 < D by omega)) (show 0 < D by omega)]

/-! ## Distance to the nearest integer -/

lemma abs_le_dnint_of_abs_le_half {y : ℝ} (hy : |y| ≤ 1 / 2) : |y| ≤ Spec.dnint y := by
  unfold Spec.dnint
  set z := round y
  by_cases hz : z = 0
  · simp [hz]
  · have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
      have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
      exact_mod_cast this
    have : |(z : ℝ)| - |y| ≤ |y - z| := by
      have := abs_sub_abs_le_abs_sub (z : ℝ) y
      rwa [abs_sub_comm] at this
    linarith

/-! ## The contrapositive of `lem:joint` -/

/-- The bad-tuple hypothesis of `lem:joint` (a tuple `(d,e,e',h)` with `d ∈ (D,2D]`,
`e,e' ∈ (R,2R]`, `h` in an interval `[h₀(d,e,e'), h₀(d,e,e') + H]`, and
`‖x_{d,e,e'} + h d² g² e e' β‖ ≤ E`). -/
def BadSet (D R H E β : ℝ) (g : ℕ) (x h0 : ℕ → ℕ → ℕ → ℝ) (S : Finset (ℕ × ℕ × ℕ × ℤ)) :
    Prop :=
  ∀ t ∈ S, t.1 ∈ Spec.dy D ∧ t.2.1 ∈ Spec.dy R ∧ t.2.2.1 ∈ Spec.dy R ∧
    h0 t.1 t.2.1 t.2.2.1 ≤ (t.2.2.2 : ℝ) ∧ (t.2.2.2 : ℝ) ≤ h0 t.1 t.2.1 t.2.2.1 + H ∧
    Spec.dnint (x t.1 t.2.1 t.2.2.1 +
      (t.2.2.2 : ℝ) * (t.1 : ℝ) ^ 2 * (g : ℝ) ^ 2 * t.2.1 * t.2.2.1 * β) ≤ E

/-- **Contrapositive of `lem:joint`.**  If no `1 ≤ k ≤ T^{160}` has
`‖kβ‖ ≤ T^{160}E/(HD²R²)`, then fewer than `DR²H/T` tuples are bad. -/
theorem joint_bad_lt : ∃ Tstar : ℝ, 1 ≤ Tstar ∧ ∀ T : ℝ, Tstar ≤ T → ∀ g : ℕ, 1 ≤ g →
    (g : ℝ) ≤ T → ∀ (H E D R β : ℝ), T ^ 200 ≤ H → 0 < E → T ^ 200 ≤ E⁻¹ → 1 ≤ D → 1 ≤ R →
    (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ T ^ 160 →
      T ^ 160 * E / (H * D ^ 2 * R ^ 2) < Spec.dnint (k * β)) →
    ∀ (x h0 : ℕ → ℕ → ℕ → ℝ) (S : Finset (ℕ × ℕ × ℕ × ℤ)),
      BadSet D R H E β g x h0 S → (S.card : ℝ) < D * R ^ 2 * H / T := by
  obtain ⟨T0, hT0⟩ := joint_recurrence
  refine ⟨max T0 1, le_max_right _ _, ?_⟩
  intro T hT g hg hgT H E D R β hH hE hEi hD hR hsep x h0 S hS
  by_contra hc
  push Not at hc
  obtain ⟨k, hk1, hkT, hk⟩ := hT0 T (le_trans (le_max_left _ _) hT) g hg hgT H E D R β hH hE
    hEi hD hR x h0 S hS hc
  exact absurd hk (not_le.mpr (hsep k hk1 hkT))

/-! ## `prop:high-full`, Step 3 -/

/-- Exponent bookkeeping for Step 3 (pure arithmetic on exponents). -/
lemma step3_exponents (Dd Ws : ℕ) (hDd : 1 ≤ Dd) (hWs : 1 ≤ Ws) :
    (800 * cR0 Dd + 1) * Ws ≤ (cΓ Dd - cH1 Dd - 3) * Ws ∧
    800 * cR0 Dd * Ws + 10 * cR0 Dd * Ws + cK Dd * Ws + Ws < cΓ Dd * Ws := by
  obtain ⟨_, _, c3, c4⟩ := sampler_constants Dd hDd
  refine ⟨Nat.mul_le_mul_right _ (by omega), ?_⟩
  have h := Nat.mul_le_mul_right Ws c4
  have e : 800 * cR0 Dd * Ws + 10 * cR0 Dd * Ws + cK Dd * Ws + Ws
      = (810 * cR0 Dd + cK Dd + 1) * Ws := by ring
  rw [e]
  calc (810 * cR0 Dd + cK Dd + 1) * Ws < (810 * cR0 Dd + cK Dd + 2) * Ws :=
        Nat.mul_lt_mul_of_pos_right (by omega) hWs
    _ ≤ cΓ Dd * Ws := h

set_option maxHeartbeats 1000000 in
/-- **`prop:high-full`, Step 3 (Paper 1 v4.3): the bad tuple fraction is `O(T₀^{-1})`.**
Paper: "a tuple is bad if `‖WM_mod(u₁γ+u₂γ')‖ < ε* := B^{KW_s}/B*` ... Apply
Lemma `lem:joint` with `(D,R,H) = (D₁, D₂/g, L_h)`, `T = T₀`, `β = Wγ'` ... A large bad
fraction would give `‖kWγ'‖ ≪ T₀^{162}B^{KW_s}/N`, `k ≤ T₀^{160}`, since
`L_h B* D₁²(D₂/g)² ≍ N/g²`.  The upper mode bound gives `|kWγ'| < 1/2`, and the lower gives
`N|kWγ'| ≥ B^{ΓW_s}`, impossible since `Γ - K > 810R₀`."

Encoding: `Bg = B` (grouped radix), `Ws = W_s`, `Wm = W`, `T = T₀ = B^{5R₀W_s}`;
the lower mode bound `B^{-n_B+ΓW_s} ≤ |γ'|` is `B^{ΓW_s} ≤ N|γ'|` (`N = B^{n_B}`); the upper
mode bound is `|γ'| B^{(Γ-H₁-3)W_s} ≤ 1`; `E·N ≤ c₀ B^{KW_s} g² (H D² R²)` encodes
`E = ε* = B^{KW_s}/B*` with `H B* D² R² ≥ N/(c₀ g²)` (the `≍` with its constant `c₀`).
The two size conditions `c₀ ≤ B^{W_s}`, `2W ≤ B^{W_s}` hold for large `n` since `W_s ≍ n`. -/
theorem highFull_step3_bad_lt : ∃ Tstar : ℝ, ∀ (Dd Ws Wm g : ℕ) (Bg N γ' H E D R c0 : ℝ),
    1 ≤ Dd → 2 ≤ Bg → 1 ≤ Wm → 0 < N →
    Tstar ≤ Bg ^ (5 * cR0 Dd * Ws) → 1 ≤ g → (g : ℝ) ≤ Bg ^ (5 * cR0 Dd * Ws) →
    (Bg ^ (5 * cR0 Dd * Ws)) ^ 200 ≤ H → 0 < E → (Bg ^ (5 * cR0 Dd * Ws)) ^ 200 ≤ E⁻¹ →
    1 ≤ D → 1 ≤ R →
    Bg ^ (cΓ Dd * Ws) ≤ N * |γ'| →
    |γ'| * Bg ^ ((cΓ Dd - cH1 Dd - 3) * Ws) ≤ 1 →
    E * N ≤ c0 * Bg ^ (cK Dd * Ws) * (g : ℝ) ^ 2 * (H * D ^ 2 * R ^ 2) →
    c0 ≤ Bg ^ Ws → 2 * (Wm : ℝ) ≤ Bg ^ Ws →
    ∀ (x h0 : ℕ → ℕ → ℕ → ℝ) (S : Finset (ℕ × ℕ × ℕ × ℤ)),
      BadSet D R H E ((Wm : ℝ) * γ') g x h0 S →
      (S.card : ℝ) < D * R ^ 2 * H / Bg ^ (5 * cR0 Dd * Ws) := by
  obtain ⟨Tstar, hT1, hjb⟩ := joint_bad_lt
  refine ⟨Tstar, ?_⟩
  intro Dd Ws Wm g Bg N γ' H E D R c0 hDd hB hWm hN hT hg hgT hH hE hEi hD hR hlow hup hEN
    hc0 hW2 x h0 S hS
  set T := Bg ^ (5 * cR0 Dd * Ws) with hTdef
  have hB1 : (1 : ℝ) ≤ Bg := by linarith
  have hB0 : (0 : ℝ) < Bg := by linarith
  have hTge1 : (1 : ℝ) ≤ T := le_trans hT1 hT
  have hHpos : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hDR : 0 < H * D ^ 2 * R ^ 2 := by positivity
  have hWs : (1 : ℝ) ≤ Bg ^ Ws := one_le_pow₀ hB1
  -- Ws ≥ 1 (otherwise 2W ≤ 1 is impossible)
  have hWs1 : 1 ≤ Ws := by
    rcases Nat.eq_zero_or_pos Ws with h | h
    · subst h; simp at hW2
      have : (1 : ℝ) ≤ Wm := by exact_mod_cast hWm
      linarith
    · exact h
  obtain ⟨heU0, hexp⟩ := step3_exponents Dd Ws hDd hWs1
  have hT160 : T ^ 160 = Bg ^ (800 * cR0 Dd * Ws) := by
    rw [hTdef, ← pow_mul]; congr 1; ring
  apply hjb T hT g hg hgT H E D R ((Wm : ℝ) * γ') hH hE hEi hD hR _ x h0 S hS
  intro k hk1 hkT
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  -- upper mode bound: |k W γ'| ≤ 1/2
  set eU := (cΓ Dd - cH1 Dd - 3) * Ws
  have heU : (800 * cR0 Dd + 1) * Ws ≤ eU := heU0
  have hγup : |γ'| * Bg ^ ((800 * cR0 Dd) * Ws) * Bg ^ Ws ≤ 1 := by
    have : Bg ^ ((800 * cR0 Dd) * Ws) * Bg ^ Ws ≤ Bg ^ eU := by
      rw [← pow_add]; apply pow_le_pow_right₀ hB1
      calc 800 * cR0 Dd * Ws + Ws = (800 * cR0 Dd + 1) * Ws := by ring
        _ ≤ eU := heU
    calc |γ'| * Bg ^ ((800 * cR0 Dd) * Ws) * Bg ^ Ws
        = |γ'| * (Bg ^ ((800 * cR0 Dd) * Ws) * Bg ^ Ws) := by ring
      _ ≤ |γ'| * Bg ^ eU := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ ≤ 1 := hup
  have hWpos : (0 : ℝ) < Wm := by exact_mod_cast hWm
  have hhalf : |(k : ℝ) * ((Wm : ℝ) * γ')| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hkpos, abs_of_pos hWpos]
    have hk' : (k : ℝ) ≤ Bg ^ (800 * cR0 Dd * Ws) := by rw [← hT160]; exact hkT
    have h1 : (k : ℝ) * |γ'| ≤ Bg ^ (800 * cR0 Dd * Ws) * |γ'| :=
      mul_le_mul_of_nonneg_right hk' (abs_nonneg _)
    have h2 : Bg ^ (800 * cR0 Dd * Ws) * |γ'| * Bg ^ Ws ≤ 1 := by linarith
    have h3 : (k : ℝ) * |γ'| * (2 * Wm) ≤ 1 := by
      calc (k : ℝ) * |γ'| * (2 * Wm) ≤ Bg ^ (800 * cR0 Dd * Ws) * |γ'| * Bg ^ Ws :=
            mul_le_mul h1 hW2 (by positivity) (by positivity)
        _ ≤ 1 := h2
    nlinarith
  have hdn := abs_le_dnint_of_abs_le_half hhalf
  -- lower bound on the distance
  have hlowk : Bg ^ (cΓ Dd * Ws) / N ≤ Spec.dnint ((k : ℝ) * ((Wm : ℝ) * γ')) := by
    refine le_trans ?_ hdn
    rw [abs_mul, abs_mul, abs_of_pos hkpos, abs_of_pos hWpos, div_le_iff₀ hN]
    have hkW : (1 : ℝ) ≤ k * Wm := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have h2 : (1 : ℝ) ≤ (Wm : ℝ) := by exact_mod_cast hWm
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ k * Wm := mul_le_mul h1 h2 zero_le_one (by linarith)
    have hNg : 0 ≤ N * |γ'| := by positivity
    have e : (k : ℝ) * ((Wm : ℝ) * |γ'|) * N = ((k : ℝ) * Wm) * (N * |γ'|) := by ring
    rw [e]
    calc Bg ^ (cΓ Dd * Ws) ≤ N * |γ'| := hlow
      _ = 1 * (N * |γ'|) := by ring
      _ ≤ ((k : ℝ) * Wm) * (N * |γ'|) := mul_le_mul_of_nonneg_right hkW hNg
  -- upper bound on the threshold
  have hthr : T ^ 160 * E / (H * D ^ 2 * R ^ 2) < Bg ^ (cΓ Dd * Ws) / N := by
    rw [div_lt_div_iff₀ hDR hN]
    have hg2 : (g : ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg g) hgT 2
    have hT2 : T ^ 2 = Bg ^ (10 * cR0 Dd * Ws) := by
      rw [hTdef, ← pow_mul]; congr 1; ring
    have hpow : Bg ^ (800 * cR0 Dd * Ws) * Bg ^ (10 * cR0 Dd * Ws) * Bg ^ (cK Dd * Ws)
        * Bg ^ Ws < Bg ^ (cΓ Dd * Ws) := by
      rw [← pow_add, ← pow_add, ← pow_add]
      exact pow_lt_pow_right₀ (by linarith) hexp
    calc T ^ 160 * E * N = T ^ 160 * (E * N) := by ring
      _ ≤ T ^ 160 * (c0 * Bg ^ (cK Dd * Ws) * (g : ℝ) ^ 2 * (H * D ^ 2 * R ^ 2)) :=
          mul_le_mul_of_nonneg_left hEN (by positivity)
      _ ≤ T ^ 160 * (Bg ^ Ws * Bg ^ (cK Dd * Ws) * T ^ 2 * (H * D ^ 2 * R ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hDR.le
          apply mul_le_mul _ hg2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hc0 (by positivity)
      _ = (Bg ^ (800 * cR0 Dd * Ws) * Bg ^ (10 * cR0 Dd * Ws) * Bg ^ (cK Dd * Ws) * Bg ^ Ws)
            * (H * D ^ 2 * R ^ 2) := by rw [hT160, hT2]; ring
      _ < Bg ^ (cΓ Dd * Ws) * (H * D ^ 2 * R ^ 2) :=
          mul_lt_mul_of_pos_right hpow hDR
  linarith

/-! ## `prop:term-full`, Step 4 -/

/-- **`prop:term-full`, Step 4, Subcases A and B are exhaustive.**  Paper:
"Subcase A: `|α₂ - a₂/v₂| ≤ 1/(v₂Y₂)` for some `1 ≤ v₂ ≤ Q_small`, `(a₂,v₂) = 1`.
Subcase B: `‖q₃α₂‖ > b^{4l}T₁^{600}/N` for all `1 ≤ q₃ ≤ Q_small`", with
`Y₂ = N b^{-4l} Q_small^{-1}` and `Q_small = T₁^{600}`, so `b^{4l}T₁^{600}/N = 1/Y₂`. -/
theorem subcase_dichotomy (α Y Q : ℝ) (hY : 0 < Y) :
    (∃ v : ℕ, 1 ≤ v ∧ (v : ℝ) ≤ Q ∧ ∃ a : ℤ, Int.gcd a v = 1 ∧ |α - a / v| ≤ 1 / (v * Y)) ∨
    (∀ q3 : ℕ, 1 ≤ q3 → (q3 : ℝ) ≤ Q → 1 / Y < Spec.dnint (q3 * α)) := by
  by_cases hA : ∃ v : ℕ, 1 ≤ v ∧ (v : ℝ) ≤ Q ∧ ∃ a : ℤ, Int.gcd a v = 1 ∧
      |α - a / v| ≤ 1 / (v * Y)
  · exact Or.inl hA
  · right
    intro q3 hq1 hqQ
    push Not at hA
    set z := round ((q3 : ℝ) * α)
    set r : ℚ := (z : ℚ) / (q3 : ℚ)
    have hq0 : (0 : ℝ) < q3 := by exact_mod_cast hq1
    have hden_pos : 0 < r.den := r.den_pos
    have hden_le : r.den ≤ q3 := by
      have h := Rat.den_dvd z (q3 : ℤ)
      have hr : r = Rat.divInt z (q3 : ℤ) := by
        simp [r, Rat.divInt_eq_div]
      rw [← hr] at h
      have : (r.den : ℤ) ≤ (q3 : ℤ) := Int.le_of_dvd (by exact_mod_cast hq1) h
      exact_mod_cast this
    have hcop : Int.gcd r.num r.den = 1 := by
      have := r.reduced
      simpa [Int.gcd] using this
    have hrR : ((r.num : ℝ) / (r.den : ℝ)) = (z : ℝ) / (q3 : ℝ) := by
      have h1 : ((r : ℚ) : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
        rw [Rat.cast_def]
      have h2 : ((r : ℚ) : ℝ) = (z : ℝ) / (q3 : ℝ) := by
        simp [r]
      rw [← h1, h2]
    have hbig := hA r.den (by omega) (le_trans (by exact_mod_cast hden_le) hqQ) r.num hcop
    rw [hrR] at hbig
    have hdn : Spec.dnint ((q3 : ℝ) * α) = (q3 : ℝ) * |α - (z : ℝ) / q3| := by
      have e : (q3 : ℝ) * (α - (z : ℝ) / q3) = (q3 : ℝ) * α - z := by
        field_simp
      unfold Spec.dnint
      rw [show round ((q3 : ℝ) * α) = z from rfl, ← e, abs_mul, abs_of_pos hq0]
    rw [hdn]
    have hdpos : (0 : ℝ) < r.den := by exact_mod_cast hden_pos
    have h1 : 1 / Y ≤ (q3 : ℝ) * (1 / (r.den * Y)) := by
      rw [show (q3 : ℝ) * (1 / (r.den * Y)) = ((q3 : ℝ) / r.den) * (1 / Y) by
        field_simp]
      have : (1 : ℝ) ≤ (q3 : ℝ) / r.den := by
        rw [le_div_iff₀ hdpos]; simpa using (show (r.den : ℝ) ≤ q3 by exact_mod_cast hden_le)
      have hY1 : 0 < 1 / Y := by positivity
      nlinarith
    have h2 : (q3 : ℝ) * (1 / (r.den * Y)) < (q3 : ℝ) * |α - (z : ℝ) / q3| :=
      mul_lt_mul_of_pos_left hbig hq0
    linarith

/-- **`prop:term-full`, Step 4, Subcase A: the approximating denominator divides the
denominator of the head of `α₂`.**  Abstract form: if `α = P/M + y` (`M = r₀b^{u-2l}`) and
`|α - a/v| ≤ 1/(vY)` with `(a,v) = 1`, `2M ≤ Y` and `2vM|y| < 1`, then `v ∣ M`. -/
theorem subcaseA_denominator (M : ℕ) (P a : ℤ) (v : ℕ) (y α Y : ℝ)
    (hM : 0 < M) (hv : 1 ≤ v) (hcop : Int.gcd a v = 1)
    (hα : α = (P : ℝ) / M + y) (happ : |α - (a : ℝ) / v| ≤ 1 / (v * Y))
    (hY : 2 * (M : ℝ) ≤ Y) (hy : 2 * (v : ℝ) * M * |y| < 1) : v ∣ M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  have hYp : 0 < Y := by linarith
  have heq : a * (M : ℤ) = P * (v : ℤ) := by
    by_contra hne
    have hne' : a * (M : ℤ) - P * (v : ℤ) ≠ 0 := sub_ne_zero.mpr hne
    have h1 : (1 : ℝ) ≤ |((a * (M : ℤ) - P * (v : ℤ) : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |a * (M : ℤ) - P * (v : ℤ)| := Int.one_le_abs hne'
      exact_mod_cast this
    -- |a/v - P/M| = |aM - Pv|/(vM)
    have hdiff : (a : ℝ) / v - (P : ℝ) / M =
        ((a * (M : ℤ) - P * (v : ℤ) : ℤ) : ℝ) / ((v : ℝ) * M) := by
      push_cast; field_simp
    have h2 : |(a : ℝ) / v - (P : ℝ) / M| ≤ 1 / (v * Y) + |y| := by
      have : (a : ℝ) / v - (P : ℝ) / M = -(α - (a : ℝ) / v) + y := by rw [hα]; ring
      rw [this]
      calc |-(α - (a : ℝ) / v) + y| ≤ |-(α - (a : ℝ) / v)| + |y| := abs_add_le _ _
        _ = |α - (a : ℝ) / v| + |y| := by rw [abs_neg]
        _ ≤ 1 / (v * Y) + |y| := by linarith
    rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < v * M)] at h2
    have h3 : 1 / ((v : ℝ) * M) ≤ 1 / (v * Y) + |y| := by
      refine le_trans ?_ h2
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have h4 : (1 : ℝ) ≤ M / Y + v * M * |y| := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ v * M)
      rw [show (v : ℝ) * M * (1 / (v * M)) = 1 by field_simp,
        show (v : ℝ) * M * (1 / (v * Y) + |y|) = M / Y + v * M * |y| by field_simp] at this
      exact this
    have h5 : (M : ℝ) / Y ≤ 1 / 2 := by rw [div_le_iff₀ hYp]; linarith
    linarith
  have hdvd : (v : ℤ) ∣ a * (M : ℤ) := ⟨P, by rw [heq]; ring⟩
  have hgcd : Int.gcd (v : ℤ) a = 1 := by rw [Int.gcd_comm]; exact hcop
  have : (v : ℤ) ∣ (M : ℤ) := Int.dvd_of_dvd_mul_right_of_gcd_one hdvd hgcd
  exact_mod_cast this

/-- **`prop:term-full`, Step 4, Subcase A structural claim (Paper 1 v4.3):** "A gap
`(u,w) ⊂ [2l, n-8l]` free of `S` of length `≫_b n/(k' log n)` forces `v₂ ∣ r₀b^{u-2l}`
and `rad(v₂) ∣ W`."  Here `θ = ∑_{j∈S} c_j/(r₀b^j)`, `α₂ = b^{2l}θ`, the gap `(u,w)` contains
no element of `S`, and the two size conditions are the ones the paper's parameter choice
gives: `2r₀b^{u-2l} ≤ Y₂` (since `u ≤ n-8l` and `Y₂ = Nb^{-4l}Q_small^{-1}`), and
`2 Q r₀ b^{u-2l} · b^{2l} (∑|c_j|)/(r₀ b^w) < 1` (the gap is longer than
`log_b(Q_small · poly(n))`).  Conclusion: `v₂ ∣ r₀ b^{u-2l}`; every prime factor of `v₂`
divides `r₀ b` (hence `W`, as `rad(br₀) ∣ W`). -/
theorem subcaseA_gap_dvd (b r0 l u w : ℕ) (S : Finset ℕ) (c : ℕ → ℤ) (Q Y : ℝ)
    (v : ℕ) (a : ℤ) (hb : 2 ≤ b) (hr0 : 1 ≤ r0) (hul : 2 * l ≤ u)
    (hgap : ∀ j ∈ S, j ≤ u ∨ w ≤ j)
    (hv : 1 ≤ v) (hvQ : (v : ℝ) ≤ Q) (hcop : Int.gcd a v = 1)
    (happ : |(b : ℝ) ^ (2 * l) * (∑ j ∈ S, (c j : ℝ) / (r0 * (b : ℝ) ^ j)) - a / v|
      ≤ 1 / (v * Y))
    (hY : 2 * ((r0 : ℝ) * (b : ℝ) ^ (u - 2 * l)) ≤ Y)
    (hsmall : 2 * Q * ((r0 : ℝ) * (b : ℝ) ^ (u - 2 * l)) *
      ((b : ℝ) ^ (2 * l) * (∑ j ∈ S, |(c j : ℝ)|) / (r0 * (b : ℝ) ^ w)) < 1) :
    v ∣ r0 * b ^ (u - 2 * l) ∧ ∀ p : ℕ, p.Prime → p ∣ v → p ∣ r0 * b := by
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hr0R : (0 : ℝ) < r0 := by exact_mod_cast hr0
  set M : ℕ := r0 * b ^ (u - 2 * l) with hMdef
  have hM : 0 < M := Nat.mul_pos hr0 (pow_pos (by omega) _)
  set Sh := S.filter (fun j => j ≤ u)
  set St := S.filter (fun j => ¬ j ≤ u)
  set P : ℤ := ∑ j ∈ Sh, c j * (b : ℤ) ^ (u - j)
  set y : ℝ := (b : ℝ) ^ (2 * l) * ∑ j ∈ St, (c j : ℝ) / (r0 * (b : ℝ) ^ j)
  have hsplit : (b : ℝ) ^ (2 * l) * (∑ j ∈ S, (c j : ℝ) / (r0 * (b : ℝ) ^ j)) =
      (P : ℝ) / M + y := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun j => j ≤ u), mul_add]
    congr 1
    rw [Finset.mul_sum]
    simp only [P, M, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul,
      Nat.cast_pow, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hju : j ≤ u := (Finset.mem_filter.mp hj).2
    have e1 : (b : ℝ) ^ u = (b : ℝ) ^ (u - j) * (b : ℝ) ^ j := by
      rw [← pow_add]; congr 1; omega
    have e2 : (b : ℝ) ^ u = (b : ℝ) ^ (u - 2 * l) * (b : ℝ) ^ (2 * l) := by
      rw [← pow_add]; congr 1; omega
    have hbj : (0 : ℝ) < (b : ℝ) ^ j := pow_pos hb0 _
    have hbu : (0 : ℝ) < (b : ℝ) ^ (u - 2 * l) := pow_pos hb0 _
    field_simp
    have : (b : ℝ) ^ (2 * l) * (b : ℝ) ^ (u - 2 * l) = (b : ℝ) ^ (u - j) * (b : ℝ) ^ j := by
      rw [← e1, mul_comm, ← e2]
    linear_combination (c j : ℝ) * this
  -- size of the tail
  have hy : |y| ≤ (b : ℝ) ^ (2 * l) * (∑ j ∈ S, |(c j : ℝ)|) / (r0 * (b : ℝ) ^ w) := by
    simp only [y]
    rw [abs_mul, abs_of_pos (pow_pos hb0 _), mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_pos hb0 _).le
    calc |∑ j ∈ St, (c j : ℝ) / (r0 * (b : ℝ) ^ j)|
        ≤ ∑ j ∈ St, |(c j : ℝ) / (r0 * (b : ℝ) ^ j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ St, |(c j : ℝ)| / (r0 * (b : ℝ) ^ w) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hjw : w ≤ j := by
            have := (Finset.mem_filter.mp hj)
            rcases hgap j this.1 with h | h
            · exact absurd h this.2
            · exact h
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < r0 * (b : ℝ) ^ j)]
          apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          apply mul_le_mul_of_nonneg_left _ hr0R.le
          exact pow_le_pow_right₀ hbR.le hjw
      _ ≤ ∑ j ∈ S, |(c j : ℝ)| / (r0 * (b : ℝ) ^ w) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro j _ _; positivity
      _ = (∑ j ∈ S, |(c j : ℝ)|) / (r0 * (b : ℝ) ^ w) := by rw [Finset.sum_div]
  have hMR : (M : ℝ) = (r0 : ℝ) * (b : ℝ) ^ (u - 2 * l) := by simp [M]
  have hdv : v ∣ M := by
    refine subcaseA_denominator M P a v y _ Y hM hv hcop hsplit happ ?_ ?_
    · rw [hMR]; exact hY
    · have hv' : (v : ℝ) * M * |y| ≤ Q * M * ((b : ℝ) ^ (2 * l) * (∑ j ∈ S, |(c j : ℝ)|) /
          (r0 * (b : ℝ) ^ w)) := by
        have hMp : (0 : ℝ) ≤ M := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_right hvQ hMp) hy (abs_nonneg _)
          (by nlinarith [show (0:ℝ) ≤ v from by positivity])
      rw [hMR] at hv' ⊢
      linarith
  refine ⟨hdv, fun p hp hpv => ?_⟩
  have h1 : p ∣ r0 * b ^ (u - 2 * l) := dvd_trans hpv hdv
  rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
  · exact dvd_mul_of_dvd_left h _
  · exact dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) _

/-- **`prop:term-full`, Step 4, Subcase B (Paper 1 v4.3): bad fraction `O(T₁^{-1})`.**
Paper: "With `ε_v := T₁/L_v*`, good tuples save `T₁^{-1}`, and the bad fraction
(`‖x₀ + h d₁²g²e₂e₂'α₂‖ < ε_v`) is `O(T₁^{-1})` by Lemma `lem:joint` ... Since
`H₀ L_v* D₁² (D₂/g)² ≍ N/(b^{4l}g²)`, excess density would force
`‖kα₂‖ ≪ T₁^{163}b^{4l}/N` with `k ≤ T₁^{160}`, contrary to Subcase B."

Encoding: `T = T₁`, `X = b^{4l}/N`, Subcase B is `‖q₃α₂‖ > X T^{600}` for `1 ≤ q₃ ≤ T^{600}`
(`Q_small = T₁^{600}`); `E ≤ c₀ T g² X (H D² R²)` encodes `E = ε_v = T₁/L_v*` with
`H L_v* D² R² ≥ N/(c₀ b^{4l} g²)`; and `c₀ ≤ T^{437}` (true for large `n`). -/
theorem termFull_subcaseB_bad_lt : ∃ Tstar : ℝ, 1 ≤ Tstar ∧ ∀ T : ℝ, Tstar ≤ T →
    ∀ g : ℕ, 1 ≤ g → (g : ℝ) ≤ T → ∀ (H E D R α X c0 : ℝ),
    T ^ 200 ≤ H → 0 < E → T ^ 200 ≤ E⁻¹ → 1 ≤ D → 1 ≤ R → 0 < X →
    (∀ q3 : ℕ, 1 ≤ q3 → (q3 : ℝ) ≤ T ^ 600 → X * T ^ 600 < Spec.dnint (q3 * α)) →
    E ≤ c0 * T * (g : ℝ) ^ 2 * X * (H * D ^ 2 * R ^ 2) → c0 ≤ T ^ 437 →
    ∀ (x h0 : ℕ → ℕ → ℕ → ℝ) (S : Finset (ℕ × ℕ × ℕ × ℤ)),
      BadSet D R H E α g x h0 S → (S.card : ℝ) < D * R ^ 2 * H / T := by
  obtain ⟨Tstar, hT1, hjb⟩ := joint_bad_lt
  refine ⟨Tstar, hT1, ?_⟩
  intro T hT g hg hgT H E D R α X c0 hH hE hEi hD hR hX hB hEle hc0 x h0 S hS
  have hT1' : (1 : ℝ) ≤ T := le_trans hT1 hT
  have hHpos : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hDR : 0 < H * D ^ 2 * R ^ 2 := by positivity
  apply hjb T hT g hg hgT H E D R α hH hE hEi hD hR _ x h0 S hS
  intro k hk1 hkT
  have hk600 : (k : ℝ) ≤ T ^ 600 :=
    le_trans hkT (pow_le_pow_right₀ hT1' (by norm_num))
  have hBk := hB k hk1 hk600
  refine lt_of_le_of_lt ?_ hBk
  rw [div_le_iff₀ hDR]
  have hg2 : (g : ℝ) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg g) hgT 2
  have hc0' : 0 ≤ c0 := by
    by_contra hneg
    push Not at hneg
    have : c0 * T * (g : ℝ) ^ 2 * X * (H * D ^ 2 * R ^ 2) < 0 := by
      have : 0 < T * (g : ℝ) ^ 2 * X * (H * D ^ 2 * R ^ 2) := by positivity
      nlinarith
    linarith
  calc T ^ 160 * E ≤ T ^ 160 * (c0 * T * (g : ℝ) ^ 2 * X * (H * D ^ 2 * R ^ 2)) :=
        mul_le_mul_of_nonneg_left hEle (by positivity)
    _ ≤ T ^ 160 * (T ^ 437 * T * T ^ 2 * X * (H * D ^ 2 * R ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hDR.le
        apply mul_le_mul_of_nonneg_right _ hX.le
        apply mul_le_mul (mul_le_mul_of_nonneg_right hc0 (by positivity)) hg2 (by positivity)
          (by positivity)
    _ = X * T ^ 600 * (H * D ^ 2 * R ^ 2) := by ring

end DigitSums.H1.FullLevel

end
