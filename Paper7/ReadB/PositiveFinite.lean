/-
  ReadB/PositiveFinite.lean — the limit passages of §6, done at one length.

  Instead of passing to a subsequence along which Ḡ_l/μ converges, we feed the finite-length
  quantities g_l = 2Ḡ_l/m directly into `positive_of_tail`:
  * `tail_robust`: the error terms of `tail_K` (2B T̃/m + l(h(η) + T̃/(mσ) + 4σ/η²)) are absorbed
    by raising K₀ to K₀ + 1 once they are below e^{-k log k/4}; for 2B ≥ l the tail inequality
    holds trivially (Ḡ_{l-1} ≥ 0), so only finitely many B matter.
  * `Phi_ge_of_bad`: lem:few in mean, Φ_u(m) ≥ (m/2)(1 - P(log|Fib| < m/2)).
  * `positive_finite`: g_{γk} ≥ r at one length.
-/
import Mathlib
import ReadB.Tail
import ReadB.Positive
import ReadB.FewProb

open Finset Real

namespace ReadB

variable {n k : ℕ} {τ : Type*} [DecidableEq τ]

theorem Gbar_nonneg (E : Finset (Fin n → Bool)) (t : Fin k → (Fin n → Bool) → τ) (m l : ℕ) :
    0 ≤ Gbar E t m l :=
  mul_nonneg (by positivity) (sum_nonneg fun J _ => Phi_nonneg E _ m)

theorem Gbar_le (E : Finset (Fin n → Bool)) (hE : E.Nonempty) (t : Fin k → (Fin n → Bool) → τ)
    {m : ℕ} (hm : m ≤ n) {l : ℕ} (hl : l ≤ k) : Gbar E t m l ≤ m * Real.log 2 := by
  unfold Gbar
  have hC : (0 : ℝ) < ((k.choose (k - l) : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [inv_mul_le_iff₀ hC]
  calc ∑ J ∈ powersetCard (k - l) (univ : Finset (Fin k)), Phi E (tJ t J) m
      ≤ ∑ J ∈ powersetCard (k - l) (univ : Finset (Fin k)), (m : ℝ) * Real.log 2 :=
        sum_le_sum fun J _ => Phi_le E hE _ hm
    _ = _ := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem Ttil_le_sum (E : Finset (Fin n → Bool)) (t : Fin k → (Fin n → Bool) → τ) (m : ℕ) {l : ℕ}
    (hl : l ≤ k) : Ttil E t m l ≤ ∑ J : Finset (Fin k), Tbar E (tJ t J) m := by
  unfold Ttil
  have hC : (1 : ℝ) ≤ ((k.choose (k - l) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hs0 : 0 ≤ ∑ J ∈ powersetCard (k - l) (univ : Finset (Fin k)), Tbar E (tJ t J) m :=
    sum_nonneg fun J _ => Tbar_nonneg E _ m
  calc ((k.choose (k - l) : ℕ) : ℝ)⁻¹ * ∑ J ∈ powersetCard (k - l) (univ : Finset (Fin k)),
        Tbar E (tJ t J) m ≤ 1 * ∑ J ∈ powersetCard (k - l) (univ : Finset (Fin k)),
        Tbar E (tJ t J) m := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hC) hs0
    _ ≤ _ := by
        rw [one_mul]
        exact sum_le_univ_sum_of_nonneg fun J => Tbar_nonneg E _ m

set_option maxHeartbeats 1000000 in
/-- **lem:tail with its error terms absorbed** (at one length). -/
theorem tail_robust (E : Finset (Fin n → Bool)) (t : Fin k → (Fin n → Bool) → τ)
    (S : τ → Finset (Fin n)) (hE : E.Nonempty)
    (hdet : ∀ j, ∀ x ∈ E, ∀ y ∈ E, t j y = t j x → ∀ i ∈ S (t j x), y i = x i)
    (hpriv : ∀ j, ∀ x ∈ E, ∀ y ∈ E, (∀ i ∈ S (t j x), y i = x i) → t j y = t j x)
    {m : ℕ} (hm : m ≤ n) (hm0 : 0 < m) {l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k) {zs : ℝ}
    (hzs : 0 < zs) (hz : zs ≤ Real.log k - Real.log l) {K₀ : ℝ}
    (hK : 4 * Real.sqrt 8 / (Real.exp 1 * zs) ≤ K₀) {σ η : ℝ} (hσ : 0 < σ) (hση : σ < η / 2)
    (hη : η / 2 < 1 / 4) {εT : ℝ} (hT : Ttil E t m l ≤ εT * m)
    (herr : k * εT + k * binEntropy η + k * εT / σ + 4 * k * σ / η ^ 2
      ≤ Real.exp (-(Real.log k * k / 4)))
    (B : ℕ) (hB : 1 ≤ B) :
    (l : ℝ) * (Gbar E t m l / m - Gbar E t m (l - 1) / m)
      ≤ 2 * B * (Gbar E t m l / m) + (K₀ + 1) * Real.exp (-((Real.log k - Real.log l) * B / 4)) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hG0 := Gbar_nonneg E t m (l - 1)
  have hGl := Gbar_nonneg E t m l
  have hK0 : 0 < K₀ := lt_of_lt_of_le (by positivity) hK
  have hexp0 : 0 < Real.exp (-((Real.log k - Real.log l) * B / 4)) := Real.exp_pos _
  have hlr : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hkr : (l : ℝ) ≤ k := by exact_mod_cast hlk
  by_cases hBl : (l : ℝ) ≤ 2 * B
  · have h1 : (l : ℝ) * (Gbar E t m l / m - Gbar E t m (l - 1) / m) ≤ l * (Gbar E t m l / m) := by
      have : 0 ≤ Gbar E t m (l - 1) / m := div_nonneg hG0 hmr.le
      have h0 : (0 : ℝ) ≤ l := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) h0
    have h2 : (l : ℝ) * (Gbar E t m l / m) ≤ 2 * B * (Gbar E t m l / m) :=
      mul_le_mul_of_nonneg_right hBl (div_nonneg hGl hmr.le)
    have h3 : 0 ≤ (K₀ + 1) * Real.exp (-((Real.log k - Real.log l) * B / 4)) := by positivity
    linarith
  push_neg at hBl
  have hη0 : 0 < η := by linarith
  have hη1 : η ≤ 1 := by linarith
  have hh0 : 0 ≤ binEntropy η := binEntropy_nonneg hη0.le hη1
  have htk := tail_K E t S hE hdet hpriv hm hl1 hlk B hzs hz hK hσ hση hη
  have hT0 : 0 ≤ Ttil E t m l := mul_nonneg (by positivity) (sum_nonneg fun J _ => Tbar_nonneg E _ m)
  have hεT0 : 0 ≤ εT := by
    by_contra h; push_neg at h
    have := mul_neg_of_neg_of_pos h hmr; linarith
  -- the error, divided by m
  set err := (2 * B * Ttil E t m l + l * (m * binEntropy η + Ttil E t m l / σ
    + 4 * m * σ / η ^ 2)) / m with herrdef
  have hmain : (l : ℝ) * (Gbar E t m l / m - Gbar E t m (l - 1) / m)
      ≤ 2 * B * (Gbar E t m l / m) + K₀ * Real.exp (-((Real.log k - Real.log l) * B / 4)) + err := by
    rw [herrdef]
    have e : (l : ℝ) * (Gbar E t m l / m - Gbar E t m (l - 1) / m)
        = (l * (Gbar E t m l - Gbar E t m (l - 1))) / m := by field_simp
    rw [e, div_le_iff₀ hmr]
    have e2 : (2 * B * (Gbar E t m l / m) + K₀ * Real.exp (-((Real.log k - Real.log l) * B / 4))
        + (2 * B * Ttil E t m l + l * (m * binEntropy η + Ttil E t m l / σ + 4 * m * σ / η ^ 2))
          / m) * m
        = 2 * B * (Gbar E t m l + Ttil E t m l) + m * (K₀ * Real.exp
          (-((Real.log k - Real.log l) * B / 4)))
          + l * (m * binEntropy η + Ttil E t m l / σ + 4 * m * σ / η ^ 2) := by
      field_simp; ring
    rw [e2]; exact htk
  have herr_le : err ≤ Real.exp (-(Real.log k * k / 4)) := by
    have hTm : Ttil E t m l / m ≤ εT := by rw [div_le_iff₀ hmr]; exact hT
    have e3 : err = 2 * B * (Ttil E t m l / m) + l * binEntropy η + l * (Ttil E t m l / m) / σ
        + 4 * l * σ / η ^ 2 := by
      rw [herrdef]; field_simp; ring
    rw [e3]
    have hTm0 : 0 ≤ Ttil E t m l / m := div_nonneg hT0 hmr.le
    have hBr : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    have a1 : 2 * B * (Ttil E t m l / m) ≤ k * εT :=
      calc 2 * B * (Ttil E t m l / m) ≤ 2 * B * εT := mul_le_mul_of_nonneg_left hTm (by positivity)
        _ ≤ k * εT := mul_le_mul_of_nonneg_right (by linarith) hεT0
    have a2 : (l : ℝ) * binEntropy η ≤ k * binEntropy η := mul_le_mul_of_nonneg_right hkr hh0
    have a3 : (l : ℝ) * (Ttil E t m l / m) / σ ≤ k * εT / σ := by
      apply div_le_div_of_nonneg_right _ hσ.le
      exact mul_le_mul hkr hTm hTm0 (by linarith)
    have a4 : 4 * (l : ℝ) * σ / η ^ 2 ≤ 4 * k * σ / η ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) hσ.le
    linarith
  have hmono : Real.exp (-(Real.log k * k / 4)) ≤ Real.exp (-((Real.log k - Real.log l) * B / 4)) := by
    apply Real.exp_le_exp.2
    have hlogl : 0 ≤ Real.log l := Real.log_nonneg hlr
    have hlogk : Real.log l ≤ Real.log k := Real.log_le_log (by linarith) hkr
    have hBk : (B : ℝ) ≤ k := by linarith
    have hlk0 : 0 ≤ Real.log k - Real.log l := by linarith
    have : (Real.log k - Real.log l) * B ≤ Real.log k * k := by
      calc (Real.log k - Real.log l) * B ≤ Real.log k * B :=
            mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg B)
        _ ≤ Real.log k * k := mul_le_mul_of_nonneg_left hBk (by linarith)
    linarith
  linarith

/-- lem:few in mean: `Φ_u(m) ≥ (m/2)(1 - p_bad)`. -/
theorem Phi_ge_of_bad {τ' : Type*} [DecidableEq τ'] (E : Finset (Fin n → Bool)) (hE : E.Nonempty)
    (u : (Fin n → Bool) → τ') {m : ℕ} (hm : m ≤ n) :
    (m : ℝ) / 2 * (1 - (((powersetCard m (univ : Finset (Fin n)) ×ˢ E).filter
        (fun Vx => Real.log (fib E u Vx.1 Vx.2).card < m / 2)).card : ℝ)
        / ((n.choose m : ℕ) * E.card)) ≤ Phi E u m := by
  classical
  set PV := powersetCard m (univ : Finset (Fin n)) with hPV
  have hC : (0 : ℝ) < (n.choose m : ℕ) := by exact_mod_cast Nat.choose_pos hm
  have hc : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have hPVc : (PV.card : ℝ) = (n.choose m : ℕ) := by
    rw [hPV, card_powersetCard, card_univ, Fintype.card_fin]
  set bad := (PV ×ˢ E).filter (fun Vx => Real.log (fib E u Vx.1 Vx.2).card < m / 2) with hbad
  have hsum : (m : ℝ) / 2 * ((PV ×ˢ E).card - bad.card)
      ≤ ∑ Vx ∈ PV ×ˢ E, Real.log (fib E u Vx.1 Vx.2).card := by
    rw [← sum_filter_add_sum_filter_not (PV ×ˢ E)
      (fun Vx => Real.log (fib E u Vx.1 Vx.2).card < m / 2)]
    have h1 : 0 ≤ ∑ Vx ∈ bad, Real.log (fib E u Vx.1 Vx.2).card := sum_nonneg fun Vx hVx => by
      have hx := (mem_product.1 (mem_filter.1 hVx).1).2
      exact Real.log_nonneg (by exact_mod_cast (fib_nonempty hx).card_pos)
    have h2 : (m : ℝ) / 2 * ((PV ×ˢ E).filter (fun Vx =>
        ¬ Real.log (fib E u Vx.1 Vx.2).card < m / 2)).card
        ≤ ∑ Vx ∈ (PV ×ˢ E).filter (fun Vx => ¬ Real.log (fib E u Vx.1 Vx.2).card < m / 2),
          Real.log (fib E u Vx.1 Vx.2).card := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun Vx hVx => by have := (mem_filter.1 hVx).2; push_neg at this; exact this
    have h3 : ((PV ×ˢ E).card : ℝ) = bad.card + ((PV ×ˢ E).filter (fun Vx =>
        ¬ Real.log (fib E u Vx.1 Vx.2).card < m / 2)).card := by
      rw [hbad]; exact_mod_cast (card_filter_add_card_filter_not _).symm
    rw [h3]; linarith
  have hcard : ((PV ×ˢ E).card : ℝ) = (n.choose m : ℕ) * E.card := by
    rw [card_product]; push_cast; rw [hPVc]
  unfold Phi phi
  rw [← hPV]
  have e : ((n.choose m : ℕ) : ℝ)⁻¹ * ∑ V ∈ PV, (E.card : ℝ)⁻¹ * ∑ x ∈ E,
      Real.log (fib E u V x).card = (((n.choose m : ℕ) : ℝ) * E.card)⁻¹ *
        ∑ Vx ∈ PV ×ˢ E, Real.log (fib E u Vx.1 Vx.2).card := by
    rw [sum_product, ← mul_sum, mul_inv, mul_assoc]
  rw [e, le_inv_mul_iff₀ (by positivity), ← hcard]
  have : (m : ℝ) / 2 * (1 - bad.card / ((PV ×ˢ E).card : ℝ)) * (PV ×ˢ E).card
      = (m : ℝ) / 2 * ((PV ×ˢ E).card - bad.card) := by
    have : ((PV ×ˢ E).card : ℝ) ≠ 0 := by rw [hcard]; positivity
    field_simp
  rw [hcard] at this hsum ⊢
  linarith

/-- **lem:positive at one length.**  With `g'_l = 2 Ḡ_l/m` and `K = 2(K₀+1)`: if the tail errors
are small and every revealed set of size `k - a` has few bad fibers (`p_bad ≤ 1/2`), then
`K e^{-M (1+z_b)^32} ≤ 2 Ḡ_b/m`, `M = (log(2K)+6)/z_a^24`. -/
theorem positive_finite (E : Finset (Fin n → Bool)) (t : Fin k → (Fin n → Bool) → τ)
    (S : τ → Finset (Fin n)) (hE : E.Nonempty)
    (hdet : ∀ j, ∀ x ∈ E, ∀ y ∈ E, t j y = t j x → ∀ i ∈ S (t j x), y i = x i)
    (hpriv : ∀ j, ∀ x ∈ E, ∀ y ∈ E, (∀ i ∈ S (t j x), y i = x i) → t j y = t j x)
    {m : ℕ} (hm : m ≤ n) (hm0 : 0 < m) {a b : ℕ} (hb1 : 1 ≤ b) (hba : b < a) (hak : a ≤ k)
    {K₀ : ℝ} (hKe : Real.exp 1 ≤ K₀)
    (hK : 4 * Real.sqrt 8 / (Real.exp 1 * (Real.log k - Real.log a)) ≤ K₀)
    {σ η : ℝ} (hσ : 0 < σ) (hση : σ < η / 2) (hη : η / 2 < 1 / 4) {εT : ℝ}
    (hT : ∑ J : Finset (Fin k), Tbar E (tJ t J) m ≤ εT * m)
    (herr : k * εT + k * binEntropy η + k * εT / σ + 4 * k * σ / η ^ 2
      ≤ Real.exp (-(Real.log k * k / 4)))
    (hfew : ∀ J ∈ powersetCard (k - a) (univ : Finset (Fin k)),
      (((powersetCard m (univ : Finset (Fin n)) ×ˢ E).filter
        (fun Vx => Real.log (fib E (tJ t J) Vx.1 Vx.2).card < m / 2)).card : ℝ)
        / ((n.choose m : ℕ) * E.card) ≤ 1 / 2)
    (hk1 : (3 + 8 * ((Real.log (2 * (2 * (K₀ + 1))) + 6) / (Real.log k - Real.log a) ^ 24
      * (1 + (Real.log k - Real.log b)) ^ 32) / (Real.log k - Real.log a)) / b < 1 / 2)
    (hk2 : 1 / (b : ℝ) ≤ (Real.log k - Real.log a) / 2) :
    2 * (K₀ + 1) * Real.exp (-((Real.log (2 * (2 * (K₀ + 1))) + 6)
        / (Real.log k - Real.log a) ^ 24 * (1 + (Real.log k - Real.log b)) ^ 32))
      ≤ 2 * Gbar E t m b / m := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  set z : ℕ → ℝ := fun l => Real.log k - Real.log l with hzdef
  have hzs : 0 < Real.log k - Real.log a := by
    have : 0 < 1 / (b : ℝ) := by
      have : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
      positivity
    linarith
  set g : ℕ → ℝ := fun l => 2 * Gbar E t m l / m with hg
  have hlog2e : Real.log 2 * Real.exp 1 ≤ Real.exp 1 := by
    have := Real.log_two_lt_d9
    have := Real.exp_pos 1
    nlinarith
  have := positive_of_tail (k := k) hb1 hba hak z (fun l _ => rfl)
    (K := 2 * (K₀ + 1)) (by linarith [Real.exp_pos 1]) g
    (fun l _ hla => by
      simp only [hg]
      have h1 := Gbar_le E hE t hm (l := l) (by omega)
      have h2 : 2 * Gbar E t m l / m ≤ 2 * Real.log 2 := by
        rw [div_le_iff₀ hmr]; linarith
      have h3 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith)
    (by
      simp only [hg]
      -- Ḡ_a ≥ (m/2)(1/2)
      have hge : ∀ J ∈ powersetCard (k - a) (univ : Finset (Fin k)),
          (m : ℝ) / 4 ≤ Phi E (tJ t J) m := by
        intro J hJ
        have h := Phi_ge_of_bad E hE (tJ t J) hm
        have h' := hfew J hJ
        nlinarith
      have hC : (0 : ℝ) < ((k.choose (k - a) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have hGa : (m : ℝ) / 4 ≤ Gbar E t m a := by
        unfold Gbar
        rw [le_inv_mul_iff₀ hC]
        calc ((k.choose (k - a) : ℕ) : ℝ) * (m / 4)
            = ∑ J ∈ powersetCard (k - a) (univ : Finset (Fin k)), (m : ℝ) / 4 := by
              rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ _ := sum_le_sum hge
      rw [le_div_iff₀ hmr]; linarith)
    (fun l hbl hla B hB => by
      simp only [hg, hzdef]
      have hl1 : 1 ≤ l := by omega
      have hzl : Real.log k - Real.log a ≤ Real.log k - Real.log l := by
        have : Real.log l ≤ Real.log a :=
          Real.log_le_log (by exact_mod_cast (show 0 < l by omega)) (by exact_mod_cast hla)
        linarith
      have hT' : Ttil E t m l ≤ εT * m := (Ttil_le_sum E t m (by omega)).trans hT
      have h := tail_robust E t S hE hdet hpriv hm hm0 hl1 (by omega) hzs hzl hK hσ hση hη hT'
        herr B hB
      have e1 : (l : ℝ) * (2 * Gbar E t m l / m - 2 * Gbar E t m (l - 1) / m)
          = 2 * ((l : ℝ) * (Gbar E t m l / m - Gbar E t m (l - 1) / m)) := by ring
      rw [e1]
      have e2 : 2 * (B : ℝ) * (2 * Gbar E t m l / m) = 2 * (2 * B * (Gbar E t m l / m)) := by ring
      rw [e2]
      nlinarith)
    hk1 hk2
  simpa [hg] using this

end ReadB
