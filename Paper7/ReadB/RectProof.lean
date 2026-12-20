/-
  ReadB/RectProof.lean — **thm:rect** (`RectStatement`), with explicit constants.

  Given L ≥ 1: δ = 1/Dδ with Dδ = 18000⌈L⌉; γ = 1/Q⁴ with Q = Dδ·G large; k = Q⁴T with
  T large (so γk = T and δk = Dδ³G⁴T are integers); r, α = γr³, ω = √γ r³ as in the paper;
  σ, η, εT, ε₁ small; c = ε₁ e^{-Λ}/4 with Λ = 2^k log 2/εT.  For n ≥ n₀ the scale window
  (a_n, n] with a_n = ⌈M₀ + (2cn + k log(8(n+1)) + 2)/ε₁⌉ has log(n/a_n) ≥ Λ, so `scale` gives a
  size m with Σ_J T̄_J(m)/m ≤ εT, and `rect_at_length` gives a rectangle of leg size ⌈e^{cn}⌉.
  This replaces the paper's reduction to a sequence of counterexamples by a direct choice of c.
-/
import Mathlib
import ReadB.RectLength
import ReadB.RectConst
import ReadB.Thin

open Finset Real

namespace ReadB

theorem HasRect.mono_le {n : ℕ} {S : Set (Word n)} {D D' : ℝ} (h : HasRect S D') (hD : D ≤ D') :
    HasRect S D := by
  obtain ⟨A, B, ξ, Y, Z, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨A, B, ξ, Y, Z, h1, h2, h3, hD.trans h4, hD.trans h5, h6⟩

/-- The scale window is wide: `a_n e^Λ ≤ n` for `n ≥ n₀`. -/
theorem window_bound {ε₁ Λ M₀ c : ℝ} (hε : 0 < ε₁) (hΛ : 0 ≤ Λ) (hM₀ : 0 ≤ M₀)
    (hc : c = ε₁ * Real.exp (-Λ) / 4) {k n : ℕ} (hn1 : 1 ≤ n)
    (hn : (32 * k * Real.exp Λ / ε₁) ^ 2 + 4 * (M₀ + 1 + 2 / ε₁) * Real.exp Λ ≤ n) :
    (M₀ + (2 * c * n + k * Real.log (8 * (n + 1)) + 2) / ε₁ + 1) * Real.exp Λ ≤ n := by
  subst hc
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have heΛ : 0 < Real.exp Λ := Real.exp_pos Λ
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : 0 ≤ (32 * k * Real.exp Λ / ε₁) ^ 2 := sq_nonneg _
  have h4 : 0 ≤ 4 * (M₀ + 1 + 2 / ε₁) * Real.exp Λ := by positivity
  -- log(8(n+1)) ≤ 8 √n
  have hlog : Real.log (8 * (n + 1)) ≤ 8 * Real.sqrt n := by
    have h1 := log_le_two_sqrt (show (0 : ℝ) < 8 * (n + 1) by positivity)
    have h2 : Real.sqrt (8 * (n + 1)) ≤ Real.sqrt (16 * n) := Real.sqrt_le_sqrt (by linarith)
    have h3 : Real.sqrt (16 * n) = 4 * Real.sqrt n := by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith
  have hsqrt : 32 * k * Real.exp Λ / ε₁ ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le; linarith
  have e1 : 2 * (ε₁ * Real.exp (-Λ) / 4) * n / ε₁ * Real.exp Λ = n / 2 := by
    rw [Real.exp_neg]; field_simp; ring
  have e2 : (M₀ + (2 * (ε₁ * Real.exp (-Λ) / 4) * n + k * Real.log (8 * (n + 1)) + 2) / ε₁ + 1)
      * Real.exp Λ = (M₀ + 1 + 2 / ε₁) * Real.exp Λ
        + 2 * (ε₁ * Real.exp (-Λ) / 4) * n / ε₁ * Real.exp Λ
        + k * Real.exp Λ / ε₁ * Real.log (8 * (n + 1)) := by
    field_simp; ring
  rw [e2, e1]
  have h5 : k * Real.exp Λ / ε₁ * Real.log (8 * (n + 1)) ≤ k * Real.exp Λ / ε₁ * (8 * Real.sqrt n) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have h6 : k * Real.exp Λ / ε₁ * (8 * Real.sqrt n) ≤ n / 4 := by
    have hs0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
    have : k * Real.exp Λ / ε₁ * 8 * Real.sqrt n ≤ Real.sqrt n / 4 * Real.sqrt n := by
      apply mul_le_mul_of_nonneg_right _ hs0
      have : 32 * k * Real.exp Λ / ε₁ = 32 * (k * Real.exp Λ / ε₁) := by ring
      linarith
    nlinarith
  linarith

/-- `log |E| ≥ n log 2 - cn - k log(8(n+1))`. -/
theorem logE_bound {n k : ℕ} {c : ℝ} {E I : ℝ} (hE : ((8 * (n + 1) : ℝ) ^ k)⁻¹ * I ≤ E)
    (hI : (2 : ℝ) ^ n * Real.exp (-(c * n)) ≤ I) :
    n * Real.log 2 - c * n - k * Real.log (8 * (n + 1)) ≤ Real.log E := by
  have h8 : (0 : ℝ) < 8 * (n + 1) := by positivity
  have hpos : 0 < ((8 * (n + 1) : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ n * Real.exp (-(c * n))) := by positivity
  have hle : ((8 * (n + 1) : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ n * Real.exp (-(c * n))) ≤ E :=
    le_trans (mul_le_mul_of_nonneg_left hI (by positivity)) hE
  have := Real.log_le_log hpos hle
  have e : Real.log (((8 * (n + 1) : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ n * Real.exp (-(c * n))))
      = -(k * Real.log (8 * (n + 1))) + (n * Real.log 2 + -(c * n)) := by
    rw [Real.log_mul (x := ((8 * (n + 1) : ℝ) ^ k)⁻¹) (by positivity) (by positivity),
      Real.log_inv, Real.log_pow,
      Real.log_mul (x := (2 : ℝ) ^ n) (y := Real.exp (-(c * n))) (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
  rw [e] at this
  linarith

set_option maxHeartbeats 8000000 in
/-- **thm:rect for one n**, from a package of constants. -/
theorem rect_n {L : ℝ} {k ka kb : ℕ} (hb1 : 1 ≤ kb) (hba : kb < ka) (hak : ka ≤ k)
    {xδ xγ : ℝ} (hxδe : ((k - ka : ℕ) : ℝ) * L = xδ * k) (hxγe : (kb : ℝ) * L = xγ * k)
    (hxγδ : xγ ≤ xδ) (hxγ0 : 0 ≤ xγ) (hxδ1 : 3 * xδ ≤ 1 / 2)
    (hδh : 3 * xδ * Real.log 2 + binEntropy (3 * xδ) ≤ 1 / 25)
    {K₀ σ η εT ε₁ r α ω : ℝ} (hKe : Real.exp 1 ≤ K₀)
    (hK : 4 * Real.sqrt 8 / (Real.exp 1 * (Real.log k - Real.log ka)) ≤ K₀)
    (hσ : 0 < σ) (hση : σ < η / 2) (hη : η / 2 < 1 / 4)
    (herr : k * εT + k * binEntropy η + k * εT / σ + 4 * k * σ / η ^ 2
      ≤ Real.exp (-(Real.log k * k / 4)))
    (hk1 : (3 + 8 * ((Real.log (2 * (2 * (K₀ + 1))) + 6) / (Real.log k - Real.log ka) ^ 24
      * (1 + (Real.log k - Real.log kb)) ^ 32) / (Real.log k - Real.log ka)) / kb < 1 / 2)
    (hk2 : 1 / (kb : ℝ) ≤ (Real.log k - Real.log ka) / 2)
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hr : r ≤ (K₀ + 1) * Real.exp (-((Real.log (2 * (2 * (K₀ + 1))) + 6)
        / (Real.log k - Real.log ka) ^ 24 * (1 + (Real.log k - Real.log kb)) ^ 32)))
    (hα0 : 0 < α) (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hα1 : 3 * α ≤ 1 / 2)
    (hε₁0 : 0 < ε₁) (hεT0 : 0 < εT)
    (hK1 : 3 * α * Real.log 2 + binEntropy (3 * α) + ε₁ ≤ ω / 64)
    (hK2 : 3 * ω * binEntropy (3 * xγ) + ε₁ ≤ α * Real.log 2 / 8)
    (hK3 : α / 2 + 3 * ω / 2 ≤ r ^ 2 / 32)
    (hεT1 : 64 * εT / ω ≤ r / 26) (hεT2 : 10 * εT / α ≤ r / 26) (hε₁ : 100 * ε₁ ≤ r / 26)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hmc : ∀ m : ℕ, M₀ ≤ m → 1 ≤ α * m ∧ 1 ≤ ω * m ∧
      Real.exp (-((Real.log 3 - 1) * (3 * (xδ * m)))) + 2 * Real.exp (-(m / 10)) ≤ r / 26 ∧
      Real.exp (-((Real.log 3 - 1) * (3 * (xγ * m)))) ≤ r / 13 ∧
      Real.exp (-(ω * m * (3 * Real.log 2 - 1))) ≤ r / 13 ∧
      Real.exp (-(3 * (xγ * m) * ω * (2 * Real.log 2 - 1))) ≤ r / 13 ∧
      64 * Real.log 2 / (ω * m) ≤ r / 26 ∧ 10 * Real.log 2 / (α * m) ≤ r / 26 ∧
      Real.log 3 ≤ α * m / 20)
    {Λ c : ℝ} (hΛ : Λ = 2 ^ k * Real.log 2 / εT) (hc : c = ε₁ * Real.exp (-Λ) / 4)
    {n : ℕ} (hn1 : 1 ≤ n)
    (hn : (32 * k * Real.exp Λ / ε₁) ^ 2 + 4 * (M₀ + 1 + 2 / ε₁) * Real.exp Λ ≤ n)
    (F : Fin k → DNF n) (hF : ∀ j, ∀ t ∈ F j, t.Consistent ∧ (t.width : ℝ) ≤ L * n / k)
    (hcard : (2 : ℝ) ^ n * Real.exp (-(c * n)) ≤ (inter F).card) :
    HasRect {x | x ∈ inter F} (Real.exp (c * n)) := by
  classical
  have hk0 : 0 < k := by omega
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨E, t, hEF, hEcard, hsat, hpr⟩ := thin F
  have hEpos : (0 : ℝ) < E.card := lt_of_lt_of_le (by positivity)
    (le_trans (mul_le_mul_of_nonneg_left hcard (by positivity)) hEcard)
  have hEne : E.Nonempty := card_pos.1 (by exact_mod_cast hEpos)
  have hlogE := logE_bound hEcard hcard
  have hw : ∀ x ∈ E, ∀ j, ((t j x).tested.card : ℝ) ≤ L * n / k :=
    fun x hx j => (hF j (t j x) (hsat x hx j).1).2
  -- the scale window
  set an : ℕ := ⌈M₀ + (2 * c * n + k * Real.log (8 * (n + 1)) + 2) / ε₁⌉₊ with han
  have hwin := window_bound hε₁0 hΛ0.le hM₀ hc hn1 hn
  have hlog8 : 0 ≤ Real.log (8 * (n + 1)) := Real.log_nonneg (by linarith)
  have hfrac0 : 0 ≤ (2 * c * n + k * Real.log (8 * (n + 1)) + 2) / ε₁ := by positivity
  have han_le : (an : ℝ) ≤ M₀ + (2 * c * n + k * Real.log (8 * (n + 1)) + 2) / ε₁ + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have han_ge : M₀ + (2 * c * n + k * Real.log (8 * (n + 1)) + 2) / ε₁ ≤ an := Nat.le_ceil _
  have han0 : (0 : ℝ) < an := by
    have : 0 < (2 * c * n + k * Real.log (8 * (n + 1)) + 2) / ε₁ := by positivity
    linarith
  have han1 : 1 ≤ an := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (by
    intro h; rw [h] at han0; simp at han0))
  have hexpΛ : 1 < Real.exp Λ := by have := Real.add_one_le_exp Λ; linarith
  have hanE : (an : ℝ) * Real.exp Λ ≤ n :=
    le_trans (mul_le_mul_of_nonneg_right han_le (Real.exp_pos _).le) hwin
  have hann : an < n := by
    have : (an : ℝ) < n := lt_of_lt_of_le (by nlinarith) hanE
    exact_mod_cast this
  obtain ⟨m, ham, hmn, hscale⟩ := scale E hEne (fun J : Finset (Fin k) => tJ t J) han1 hann le_rfl
  have hm0 : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hamr : (an : ℝ) < m := by exact_mod_cast ham
  -- the scale bound
  have hlogwin : Λ ≤ Real.log ((n : ℝ) / an) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ han0]; linarith
  have hT : ∑ J : Finset (Fin k), Tbar E (tJ t J) m ≤ εT * m := by
    have hcardι : (Fintype.card (Finset (Fin k)) : ℝ) = 2 ^ k := by
      rw [Fintype.card_finset, Fintype.card_fin]; push_cast; ring
    rw [hcardι] at hscale
    have h1 : (2 : ℝ) ^ k * Real.log 2 / Real.log ((n : ℝ) / an) ≤ εT := by
      rw [div_le_iff₀ (lt_of_lt_of_le hΛ0 hlogwin)]
      have : 2 ^ k * Real.log 2 = εT * Λ := by rw [hΛ]; field_simp
      rw [this]; exact mul_le_mul_of_nonneg_left hlogwin hεT0.le
    have h2 := hscale.trans h1
    rw [← sum_div, div_le_iff₀ hmr] at h2
    exact h2
  -- m is large
  have hmM : M₀ ≤ m := by linarith
  obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9⟩ := hmc m hmM
  have hε₁m : 2 * c * n + k * Real.log (8 * (n + 1)) + 2 ≤ ε₁ * m := by
    have : (2 * c * n + k * Real.log (8 * (n + 1)) + 2) / ε₁ ≤ m := by linarith
    rw [div_le_iff₀ hε₁0] at this; linarith
  have hΔ : n * Real.log 2 - Real.log E.card ≤ ε₁ * m := by
    have : 0 ≤ c * n := by positivity
    linarith
  -- D
  set D : ℕ := ⌈Real.exp (c * n)⌉₊ with hDdef
  have hD : 2 ≤ D := by
    have : 1 < D := Nat.lt_ceil.2 (by
      push_cast
      have := Real.add_one_le_exp (c * n)
      have : 0 < c * n := by positivity
      linarith)
    omega
  have hlogD : Real.log D ≤ ε₁ * m := by
    have hD0 : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have h1 : (D : ℝ) ≤ 2 * Real.exp (c * n) := by
      have h0 := Nat.ceil_lt_add_one (Real.exp_pos (c * n)).le
      rw [← hDdef] at h0
      have := Real.one_le_exp (show 0 ≤ c * n by positivity)
      linarith
    have h2 := Real.log_le_log hD0 h1
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
    have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have : 0 ≤ c * n := by positivity
    have : 0 ≤ (k : ℝ) * Real.log (8 * (n + 1)) := mul_nonneg (Nat.cast_nonneg k) hlog8
    linarith
  -- widths
  have hxδ : ((k - ka : ℕ) : ℝ) * (L * n / k) ≤ xδ * n := by
    apply le_of_eq
    rw [show ((k - ka : ℕ) : ℝ) * (L * n / k) = (((k - ka : ℕ) : ℝ) * L) * n / k by ring, hxδe]
    field_simp
  have hxγ : (kb : ℝ) * (L * n / k) ≤ xγ * n := by
    apply le_of_eq
    rw [show (kb : ℝ) * (L * n / k) = ((kb : ℝ) * L) * n / k by ring, hxγe]
    field_simp
  have hrect := rect_at_length F E hEne t hsat hpr hw hb1 hba hak hxδ hxγ hxγδ hxγ0 hxδ1 hδh hmn
    hm0 (by omega) hKe hK hσ hση hη hT herr hk1 hk2 hr0 hr1 hr hα0 hω0 hω1 hα1 hε₁0.le hK1 hK2 hK3
    hεT1 hεT2 hε₁ hm1 hm2 hm3 hm4 hm5 hm6 hm7 hm8 hm9 hΔ D hD hlogD
  exact HasRect.mono_le hrect (Nat.le_ceil _)

end ReadB
