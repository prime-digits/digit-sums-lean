/-
  ReadB/RectLength.lean — thm:rect at one length from explicit constants: positivity (lem:positive
  at one length), the choice of the red set, and the one-length assembly, with every loss bound
  checked from the stated inequalities on the constants and on m.
-/
import Mathlib
import ReadB.RectBridge

open Finset Real

namespace ReadB

variable {n k : ℕ}

theorem half_pow_eq (N : ℕ) : ((1 : ℝ) / 2) ^ N = Real.exp (-(N * Real.log 2)) := by
  rw [one_div, inv_pow, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_nat_mul,
    Real.exp_log (by norm_num), ← Real.exp_neg]

set_option maxHeartbeats 8000000 in
/-- **thm:rect at one length, from explicit constants.** -/
theorem rect_at_length (F : Fin k → DNF n) (E : Finset (Word n)) (hE : E.Nonempty)
    (t : Fin k → Word n → Term n)
    (hsat : ∀ x ∈ E, ∀ j, t j x ∈ F j ∧ (t j x).Sat x)
    (hpr : ∀ x ∈ E, ∀ y ∈ E, ∀ j, (t j x).Sat y → t j y = t j x)
    {w : ℝ} (hw : ∀ x ∈ E, ∀ j, ((t j x).tested.card : ℝ) ≤ w)
    {ka kb : ℕ} (hb1 : 1 ≤ kb) (hba : kb < ka) (hak : ka ≤ k)
    {xδ xγ : ℝ} (hxδ : ((k - ka : ℕ) : ℝ) * w ≤ xδ * n) (hxγ : (kb : ℝ) * w ≤ xγ * n)
    (hxγδ : xγ ≤ xδ) (hxγ0 : 0 ≤ xγ) (hxδ1 : 3 * xδ ≤ 1 / 2)
    (hδh : 3 * xδ * Real.log 2 + binEntropy (3 * xδ) ≤ 1 / 25)
    {m : ℕ} (hm : m ≤ n) (hm0 : 0 < m) (hn : 0 < n)
    {K₀ σ η εT ε₁ r α ω : ℝ} (hKe : Real.exp 1 ≤ K₀)
    (hK : 4 * Real.sqrt 8 / (Real.exp 1 * (Real.log k - Real.log ka)) ≤ K₀)
    (hσ : 0 < σ) (hση : σ < η / 2) (hη : η / 2 < 1 / 4)
    (hT : ∑ J : Finset (Fin k), Tbar E (tJ t J) m ≤ εT * m)
    (herr : k * εT + k * binEntropy η + k * εT / σ + 4 * k * σ / η ^ 2
      ≤ Real.exp (-(Real.log k * k / 4)))
    (hk1 : (3 + 8 * ((Real.log (2 * (2 * (K₀ + 1))) + 6) / (Real.log k - Real.log ka) ^ 24
      * (1 + (Real.log k - Real.log kb)) ^ 32) / (Real.log k - Real.log ka)) / kb < 1 / 2)
    (hk2 : 1 / (kb : ℝ) ≤ (Real.log k - Real.log ka) / 2)
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hr : r ≤ (K₀ + 1) * Real.exp (-((Real.log (2 * (2 * (K₀ + 1))) + 6)
        / (Real.log k - Real.log ka) ^ 24 * (1 + (Real.log k - Real.log kb)) ^ 32)))
    (hα0 : 0 < α) (hω0 : 0 < ω) (hω1 : ω ≤ 1) (hα1 : 3 * α ≤ 1 / 2)
    (hε₁0 : 0 ≤ ε₁)
    (hK1 : 3 * α * Real.log 2 + binEntropy (3 * α) + ε₁ ≤ ω / 64)
    (hK2 : 3 * ω * binEntropy (3 * xγ) + ε₁ ≤ α * Real.log 2 / 8)
    (hK3 : α / 2 + 3 * ω / 2 ≤ r ^ 2 / 32)
    (hεT1 : 64 * εT / ω ≤ r / 26) (hεT2 : 10 * εT / α ≤ r / 26) (hε₁ : 100 * ε₁ ≤ r / 26)
    (hm1 : 1 ≤ α * m) (hm2 : 1 ≤ ω * m)
    (hm3 : Real.exp (-((Real.log 3 - 1) * (3 * (xδ * m)))) + 2 * Real.exp (-(m / 10)) ≤ r / 26)
    (hm4 : Real.exp (-((Real.log 3 - 1) * (3 * (xγ * m)))) ≤ r / 13)
    (hm5 : Real.exp (-(ω * m * (3 * Real.log 2 - 1))) ≤ r / 13)
    (hm6 : Real.exp (-(3 * (xγ * m) * ω * (2 * Real.log 2 - 1))) ≤ r / 13)
    (hm7 : 64 * Real.log 2 / (ω * m) ≤ r / 26)
    (hm8 : 10 * Real.log 2 / (α * m) ≤ r / 26)
    (hm9 : Real.log 3 ≤ α * m / 20)
    (hΔ : n * Real.log 2 - Real.log E.card ≤ ε₁ * m)
    (D : ℕ) (hD : 2 ≤ D) (hlogD : Real.log D ≤ ε₁ * m) :
    HasRect {v | v ∈ inter F} D := by
  classical
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog2 := log_two_gt
  have hlog2' : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
  have hlog3 := one_lt_log_three
  have hC : (0 : ℝ) < (n.choose m : ℕ) := by exact_mod_cast Nat.choose_pos hm
  have hc : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have hN0 : (0 : ℝ) < (n.choose m : ℕ) * E.card := by positivity
  -- privacy in the forms used
  have hpriv : ∀ j, ∀ x ∈ E, ∀ y ∈ E, (∀ i ∈ Term.tested (t j x), y i = x i) →
      t j y = t j x := by
    intro j x hx y hy hag
    apply hpr x hx y hy j
    intro l hl
    show y l.var = l.val
    rw [hag l.var (mem_tested hl)]; exact (hsat x hx j).2 l hl
  have hdet : ∀ j, ∀ x ∈ E, ∀ y ∈ E, t j y = t j x → ∀ i ∈ Term.tested (t j x), y i = x i := by
    intro j x hx y hy heq i hi
    have hy' : (t j x).Sat y := by rw [← heq]; exact (hsat y hy j).2
    exact agree_of_sat (hsat x hx j).2 hy' hi
  -- lem:few, both uses
  have hfew_gen : ∀ J : Finset (Fin k), ((J.card : ℝ) * w ≤ xδ * n) →
      (((powersetCard m (univ : Finset (Fin n)) ×ˢ E).filter
        (fun Vx => Real.log (fib E (tJ t J) Vx.1 Vx.2).card < m / 2)).card : ℝ)
        / ((n.choose m : ℕ) * E.card) ≤ r / 13 := by
    intro J hJw
    have hp : ∀ y ∈ E, ((PJ t Term.tested J y).card : ℝ) ≤ xδ * n := fun y hy =>
      (card_PJ_le t Term.tested J y (w := w) (fun j => hw y hy j)).trans hJw
    have hxδ0 : 0 ≤ xδ := le_trans hxγ0 hxγδ
    have hb := few_bound E hE t Term.tested hpriv J hm hn hm0 hxδ0 hxδ1 hδh hp hΔ
    linarith
  -- positivity
  have hfewpos : ∀ J ∈ powersetCard (k - ka) (univ : Finset (Fin k)),
      (((powersetCard m (univ : Finset (Fin n)) ×ˢ E).filter
        (fun Vx => Real.log (fib E (tJ t J) Vx.1 Vx.2).card < m / 2)).card : ℝ)
        / ((n.choose m : ℕ) * E.card) ≤ 1 / 2 := by
    intro J hJ
    have h := hfew_gen J (by rw [(mem_powersetCard.1 hJ).2]; exact hxδ)
    linarith
  have hpos := positive_finite E t Term.tested hE hdet hpriv hm hm0 hb1 hba hak hKe hK hσ hση hη
    hT herr hfewpos hk1 hk2
  have hG : r * m ≤ Gbar E t m kb := by
    rw [le_div_iff₀ hmr] at hpos
    have h3 := mul_le_mul_of_nonneg_right hr hmr.le
    linarith
  obtain ⟨J, hJ, hJΦ⟩ := exists_J_of_Gbar E t m kb (by omega) hG
  set R := Jᶜ with hR
  have hRc : Rᶜ = J := compl_compl J
  have hRcard : R.card = kb := by
    rw [hR, card_compl, (mem_powersetCard.1 hJ).2, Fintype.card_fin]; omega
  -- the parameters
  set s1 := ⌊3 * (xγ * m)⌋₊ with hs1
  set b0 := ⌊3 * (ω * m)⌋₊ with hb0
  set s := ⌊6 * xγ * ω * m⌋₊ with hs
  set a := ⌈2 * (α * m)⌉₊ with ha
  have hs1le : (s1 : ℝ) ≤ 3 * (xγ * m) := Nat.floor_le (by positivity)
  have hb0le : (b0 : ℝ) ≤ 3 * (ω * m) := Nat.floor_le (by positivity)
  have hb0ge : 3 * (ω * m) - 1 ≤ (b0 : ℝ) := by
    have := Nat.lt_floor_add_one (3 * (ω * m)); rw [← hb0] at this; linarith
  have hsle : (s : ℝ) ≤ 6 * xγ * ω * m := Nat.floor_le (by positivity)
  have hsge : 6 * xγ * ω * m ≤ (s : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hale : (a : ℝ) ≤ 3 * α * m := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * (α * m) by positivity); rw [← ha] at this; linarith
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hT1 : ∀ J' : Finset (Fin k), Tbar E (tJ t J') m ≤ εT * m := fun J' =>
    le_trans (single_le_sum (f := fun J => Tbar E (tJ t J) m) (fun J _ => Tbar_nonneg E _ m)
      (mem_univ J')) hT
  have hQle : Qred α m (∑ i ∈ range (s + 1), b0.choose i) D ≤ Real.exp (-(α * m / 10)) := by
    have hxγ1 : 3 * xγ ≤ 1 / 2 := by linarith
    have hh0 : 0 ≤ binEntropy (3 * xγ) := binEntropy_nonneg (by positivity) (by linarith)
    have hsρ : (s : ℝ) ≤ 3 * xγ * b0 := by
      have : 2 * (ω * m) ≤ (b0 : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 3 * xγ by positivity)
      nlinarith
    have hCρ := sum_range_choose_le (N := b0) (s := s) (ρ := 3 * xγ) (by positivity) hxγ1 hsρ
    have hCρ' : ((∑ i ∈ range (s + 1), b0.choose i : ℕ) : ℝ) ≤ Real.exp (b0 * binEntropy (3 * xγ)) := by
      push_cast; exact hCρ
    have hDle : (D : ℝ) ≤ Real.exp (ε₁ * m) := by
      rw [← Real.exp_log hDpos]; exact Real.exp_le_exp.2 hlogD
    have hK2m := mul_le_mul_of_nonneg_right hK2 hmr.le
    have hb0h : (b0 : ℝ) * binEntropy (3 * xγ) ≤ 3 * (ω * m) * binEntropy (3 * xγ) :=
      mul_le_mul_of_nonneg_right hb0le hh0
    have t3 : ((∑ i ∈ range (s + 1), b0.choose i : ℕ) : ℝ) * D * Real.exp (-(α * m / 2 * Real.log 2))
        ≤ Real.exp (-(3 / 20 * (α * m))) := by
      calc ((∑ i ∈ range (s + 1), b0.choose i : ℕ) : ℝ) * D * Real.exp (-(α * m / 2 * Real.log 2))
          ≤ Real.exp (b0 * binEntropy (3 * xγ)) * Real.exp (ε₁ * m)
            * Real.exp (-(α * m / 2 * Real.log 2)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact mul_le_mul hCρ' hDle hDpos.le (Real.exp_pos _).le
        _ = Real.exp (b0 * binEntropy (3 * xγ) + ε₁ * m - α * m / 2 * Real.log 2) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    have t1 : Real.exp (α * m * (1 - 2 * Real.log 2)) ≤ Real.exp (-(3 / 20 * (α * m))) :=
      Real.exp_le_exp.2 (by nlinarith)
    have t2 : Real.exp (-(α * m * (1 - Real.log 2) / 2)) ≤ Real.exp (-(3 / 20 * (α * m))) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hsum3 : Qred α m (∑ i ∈ range (s + 1), b0.choose i) D ≤ 3 * Real.exp (-(3 / 20 * (α * m))) := by
      unfold Qred; linarith
    calc _ ≤ 3 * Real.exp (-(3 / 20 * (α * m))) := hsum3
      _ = Real.exp (Real.log 3 - 3 / 20 * (α * m)) := by
          rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_neg]; ring
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hQpos : 0 < Qred α m (∑ i ∈ range (s + 1), b0.choose i) D := by unfold Qred; positivity
  apply rect_one_length F E hE t hsat R hm hm0 (r := r) (α := α) (ω := ω) (pf := r / 13)
    (ph := r / 13) (pb := r / 13) (pr := r / 13) (pB := r / 13) (ps := r / 13) hr0 hα0 hω0.le hω1
    a b0 s s1 D hD (Nat.le_ceil _)
  · -- hred
    rw [hRc]; exact hJΦ
  · -- hmin
    have := mul_le_mul_of_nonneg_right hK3 hmr.le
    nlinarith
  · -- hfew (blue)
    have h := hfew_gen R (by rw [hRcard]; nlinarith)
    rwa [div_le_iff₀ hN0] at h
  · -- hhyp
    have hp : ∀ x ∈ E, ((PJ t Term.tested R x).card : ℝ) ≤ xγ * n := fun x hx => by
      have := card_PJ_le t Term.tested R x (w := w) (fun j => hw x hx j)
      rw [hRcard] at this; linarith
    have h := hyper_pairs (τ := Term n) E (PJ t Term.tested R) hm hn (s1 + 1) hp
    have e : xγ * n * m / n = xγ * m := by field_simp
    rw [e] at h
    have ht := tail_term_le hxγ0 m
    rw [← hs1] at ht
    calc _ ≤ _ := h
      _ ≤ ((n.choose m : ℕ) * E.card) * (r / 13) := by
          apply mul_le_mul_of_nonneg_left (ht.trans hm4) hN0.le
      _ = _ := by ring
  · -- hQb
    have hC0 := sum_range_choose_two_pow_le (N := m) (s := a) (ρ := 3 * α) (by positivity) hα1
      (by linarith)
    have hlogC0 : Real.log (((∑ i ∈ range (a + 1), m.choose i * 2 ^ i : ℕ) : ℝ) * D)
        ≤ ω * m / 64 := by
      have hpos0 : (0 : ℝ) < ((∑ i ∈ range (a + 1), m.choose i * 2 ^ i : ℕ) : ℝ) := by
        exact_mod_cast (sum_pos' (fun i _ => Nat.zero_le _) ⟨0, by simp, by simp⟩ :
          0 < ∑ i ∈ range (a + 1), m.choose i * 2 ^ i)
      rw [Real.log_mul hpos0.ne' hDpos.ne']
      have h1 : Real.log ((∑ i ∈ range (a + 1), m.choose i * 2 ^ i : ℕ) : ℝ)
          ≤ a * Real.log 2 + m * binEntropy (3 * α) := by
        calc _ ≤ Real.log (Real.exp (a * Real.log 2) * Real.exp (m * binEntropy (3 * α))) :=
              Real.log_le_log hpos0 hC0
          _ = _ := by rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp,
              Real.log_exp]
      have h2 : (a : ℝ) * Real.log 2 ≤ 3 * α * m * Real.log 2 :=
        mul_le_mul_of_nonneg_right hale (Real.log_nonneg (by norm_num))
      have h3 := mul_le_mul_of_nonneg_right hK1 hmr.le
      nlinarith
    have : 0 < ω * m := by positivity
    linarith [hlogC0]
  · -- hblue
    have hlogC0 : Real.log (((∑ i ∈ range (a + 1), m.choose i * 2 ^ i : ℕ) : ℝ) * D)
        ≤ ω * m / 64 := by
      have hC0 := sum_range_choose_two_pow_le (N := m) (s := a) (ρ := 3 * α) (by positivity) hα1
        (by linarith)
      have hpos0 : (0 : ℝ) < ((∑ i ∈ range (a + 1), m.choose i * 2 ^ i : ℕ) : ℝ) := by
        exact_mod_cast (sum_pos' (fun i _ => Nat.zero_le _) ⟨0, by simp, by simp⟩ :
          0 < ∑ i ∈ range (a + 1), m.choose i * 2 ^ i)
      rw [Real.log_mul hpos0.ne' hDpos.ne']
      have h1 : Real.log ((∑ i ∈ range (a + 1), m.choose i * 2 ^ i : ℕ) : ℝ)
          ≤ a * Real.log 2 + m * binEntropy (3 * α) := by
        calc _ ≤ Real.log (Real.exp (a * Real.log 2) * Real.exp (m * binEntropy (3 * α))) :=
              Real.log_le_log hpos0 hC0
          _ = _ := by rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp,
              Real.log_exp]
      have h2 : (a : ℝ) * Real.log 2 ≤ 3 * α * m * Real.log 2 :=
        mul_le_mul_of_nonneg_right hale (Real.log_nonneg (by norm_num))
      have h3 := mul_le_mul_of_nonneg_right hK1 hmr.le
      nlinarith
    have hωm : 0 < ω * m := by positivity
    have e1 : εT * m ≤ r / 26 * (ω * m / 64) := by
      rw [div_le_iff₀ hω0] at hεT1; nlinarith
    have e2 : Real.log 2 ≤ r / 26 * (ω * m / 64) := by
      rw [div_le_iff₀ hωm] at hm7; nlinarith
    have hX : ω * m / 64 ≤ ω * m / 32 - Real.log (((∑ i ∈ range (a + 1), m.choose i * 2 ^ i : ℕ)
        : ℝ) * D) := by linarith
    have := mul_le_mul_of_nonneg_left hX (show 0 ≤ r / 13 by positivity)
    linarith [hT1 R]
  · -- hQr
    refine lt_of_le_of_lt hQle ?_
    have : 0 < α * m := by positivity
    calc Real.exp (-(α * m / 10)) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
      _ = 1 := Real.exp_zero
  · -- hredT
    have hlog : α * m / 10 ≤ Real.log (1 / Qred α m (∑ i ∈ range (s + 1), b0.choose i) D) := by
      rw [one_div, Real.log_inv]
      have := Real.log_le_log hQpos hQle
      rw [Real.log_exp] at this; linarith
    have hαm : 0 < α * m := by positivity
    have e1 : εT * m ≤ r / 26 * (α * m / 10) := by
      rw [div_le_iff₀ hα0] at hεT2; nlinarith
    have e2 : Real.log 2 ≤ r / 26 * (α * m / 10) := by
      rw [div_le_iff₀ hαm] at hm8; nlinarith
    have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ r / 13 by positivity)
    have hTR := hT1 Rᶜ
    linarith
  · -- hpB
    rw [half_pow_eq, ← Real.exp_add]
    refine le_trans (Real.exp_le_exp.2 ?_) hm5
    have : 3 * (ω * m) ≤ ((b0 + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  · -- hps
    rw [half_pow_eq, ← Real.exp_add]
    refine le_trans (Real.exp_le_exp.2 ?_) hm6
    have h1 : ω * (s1 : ℝ) ≤ ω * (3 * (xγ * m)) := mul_le_mul_of_nonneg_left hs1le hω0.le
    have h2 : 6 * xγ * ω * m ≤ ((s + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  · -- hsum
    linarith

end ReadB
