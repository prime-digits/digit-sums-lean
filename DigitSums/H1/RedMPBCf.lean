import Mathlib
import DigitSums.H1.RedMPBCe

/-!
# `prop:both`, B-17: the explicit bound of the sample sum for one `g`
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.RedM

namespace B17C

open B17 B16

lemma masses9 {g : ℕ} (hg : 0 < g) {D Q : ℝ} (hQ : 0 < Q) (hP : 1 / 2 ≤ Q / g) :
    ((psSet g (goodQ D Q)).card : ℝ) ≤ 3 * (Q / g) ∧
      ∑ ω ∈ shiftSamples g (pvSet g (goodQ D Q)) bezU bezW, shiftWeight g (Q / g) bezU bezW ω
        ≤ 9 := by
  have hm := masses_le (Q / g) hP (psSet g (goodQ D Q)) (pvSet g (goodQ D Q))
    (fun p hp => pv_window hg hQ.le hp)
    (fun pv hpv => by
      obtain ⟨a1, a2, -⟩ := (mem_pvSet hg).1 hpv
      exact ⟨(mem_psSet hg).2 a1, pv_window hg hQ.le ((mem_psSet hg).2 a2)⟩)
  have hP0 : 0 < Q / g := by linarith
  refine ⟨by rw [div_le_iff₀ hP0] at hm; linarith [hm.1], ?_⟩
  have := shift_mass g hg (Q / g) (pvSet g (goodQ D Q)) bezU bezW
    (fun pv hpv => bez_eq _ _ ((mem_pvSet hg).1 hpv).2.2) (fun _ => 1)
  simp only [mul_one] at this
  rw [this, sum_const, nsmul_eq_mul]
  have h2 := hm.2
  rw [div_eq_mul_one_div] at h2
  linarith

lemma gcdX_one {g : ℕ} (hg : 0 < g) {D Q : ℝ} (hQ : 0 < Q) (b : ℕ → ℕ)
    (hb : ∀ q, Nat.Coprime (b q) q) {ω : ShiftIdx}
    (hω : ω ∈ shiftSamples g (pvSet g (goodQ D Q)) bezU bezW) :
    Nat.gcd (((shiftU bezU ω * (b (g * ω.1.1) : ℤ) : ℤ) : ZMod (qk1 g ω.1.1))).val
      (qk1 g ω.1.1) ∈ ({1} : Finset ℕ) := by
  obtain ⟨h1, -, -, h4⟩ := sample_mem hg hω
  have hk0 : 0 < ω.1.1 := pos_of_one_le_mul (gp_facts hg hQ.le h1).1
  have hv0 : 0 < ω.1.2 := pos_of_one_le_mul (gp_facts hg hQ.le (sample_mem hg hω).2.1).1
  have r := (retained_props g ω.1.1 ω.1.2 hg hv0 _ _ ω.2 h4).2.2.1
  simp only [mem_singleton]
  rw [gcd_val_intCast, qk1_eq g _ hg hk0]
  rw [int_gcd_mul_coprime _ _ _ (gcd_b_one b hb (g * ω.1.1))]
  unfold shiftU
  push_cast
  exact r

lemma gcdY_two {g : ℕ} (hg : 0 < g) {D Q : ℝ} (hQ : 0 < Q) (b : ℕ → ℕ)
    (hb : ∀ q, Nat.Coprime (b q) q) {ω : ShiftIdx}
    (hω : ω ∈ shiftSamples g (pvSet g (goodQ D Q)) bezU bezW) :
    Nat.gcd (((shiftW bezW ω * (b (g * ω.1.2) : ℤ) : ℤ) : ZMod (qk1 g ω.1.2))).val
      (qk1 g ω.1.2) ∈ twoG (qk1 g ω.1.2) := by
  obtain ⟨h1, h2, -, h4⟩ := sample_mem hg hω
  have hv0 : 0 < ω.1.2 := pos_of_one_le_mul (gp_facts hg hQ.le h2).1
  obtain ⟨e, he⟩ := (retained_props g ω.1.1 ω.1.2 hg hv0 _ _ ω.2 h4).2.2.2.1
  rw [gcd_val_intCast, qk1_eq g _ hg hv0]
  rw [int_gcd_mul_coprime _ _ _ (gcd_b_one b hb (g * ω.1.2))]
  have e2 : Int.gcd (shiftW bezW ω) ((g * ω.1.2 : ℕ) : ℤ) = 2 ^ e := by
    unfold shiftW; push_cast; exact he
  rw [e2]
  refine mem_twoG _ _ (by positivity) ?_
  rw [← e2]
  exact Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right _ _)

lemma BX_bound {g : ℕ} (hg : 0 < g) {D Q : ℝ} (hQ : 0 < Q) {A : ℝ} (hA : 0 ≤ A) (α : ℝ)
    (b : ℕ → ℕ) (hb : ∀ q, Nat.Coprime (b q) q) {ω : ShiftIdx}
    (hω : ω ∈ shiftSamples g (pvSet g (goodQ D Q)) bezU bezW) (n : ℤ) :
    |FXf g (Spec.dy A) α b bezU ω (0, n, 0)| ≤ muA A D Q * (A + 1) := by
  obtain ⟨h1, -, -, -⟩ := sample_mem hg hω
  have hk0 : 0 < ω.1.1 := pos_of_one_le_mul (gp_facts hg hQ.le h1).1
  have hqe := qk1_eq g _ hg hk0
  have hgk : g * ω.1.1 ∈ goodQ D Q := (mem_psSet hg).1 h1
  unfold FXf
  rw [abs_norm]
  have hU : ∀ y ∈ unitsZ (Spec.dy A) (g * ω.1.1), IsUnit (y : ZMod (qk1 g ω.1.1)) := by
    rw [hqe]; exact unitsZ_unit _ _
  have h := sxg_zero_class_le (qk1 g ω.1.1) {1} (by simp) (by simp) _ hU
    (b11cX (fun _ => (1 : ℝ)) α (ω.1.1 : ℤ) n)
    (fun y y' => norm_b11cX_le _ (fun _ => ⟨zero_le_one, le_rfl⟩) α _ n y y') (muA A D Q)
    (by
      intro e he q' hq' r
      rw [mem_singleton] at he
      rw [hqe] at hq'
      exact mu_bound hA hQ hgk 0 (by rw [he]; rfl) hq' r) _ (gcdX_one hg hQ b hb hω) 0
  refine h.trans ?_
  have hY : ((unitsZ (Spec.dy A) (g * ω.1.1)).card : ℝ) ≤ A + 1 :=
    (by exact_mod_cast card_unitsZ_le _ _ : ((unitsZ (Spec.dy A) (g * ω.1.1)).card : ℝ) ≤ (Spec.dy A).card).trans
      (card_dy_le A hA)
  gcongr

lemma BY_bound {g : ℕ} (hg : 0 < g) {D Q : ℝ} (hQ : 0 < Q) {A : ℝ} (hA : 0 ≤ A) (α : ℝ)
    (b : ℕ → ℕ) (hb : ∀ q, Nat.Coprime (b q) q) {ω : ShiftIdx}
    (hω : ω ∈ shiftSamples g (pvSet g (goodQ D Q)) bezU bezW) (z : ℤ) :
    |FYf g (Spec.dy A) α b bezW ω (z, 0, 0)| ≤ muA A D Q * (A + 1) := by
  obtain ⟨-, h2, -, -⟩ := sample_mem hg hω
  have hk0 : 0 < ω.1.2 := pos_of_one_le_mul (gp_facts hg hQ.le h2).1
  have hqe := qk1_eq g _ hg hk0
  have hgk : g * ω.1.2 ∈ goodQ D Q := (mem_psSet hg).1 h2
  unfold FYf
  rw [abs_norm]
  have hU : ∀ y ∈ unitsZ (Spec.dy A) (g * ω.1.2), IsUnit (y : ZMod (qk1 g ω.1.2)) := by
    rw [hqe]; exact unitsZ_unit _ _
  have h := sxg_zero_class_le (qk1 g ω.1.2) (twoG (qk1 g ω.1.2)) (twoG_dvd _) (twoG_pos _) _ hU
    (b11cY (fun _ => (1 : ℝ)) α (ω.1.2 : ℤ) z)
    (fun y y' => norm_b11cY_le _ (fun _ => ⟨zero_le_one, le_rfl⟩) α _ z y y') (muA A D Q)
    (by
      intro e he q' hq' r
      obtain ⟨j, hj⟩ := twoG_pow _ _ he
      rw [hqe] at hq'
      exact mu_bound hA hQ hgk j hj.symm hq' r) _ (gcdY_two hg hQ b hb hω) 0
  refine h.trans ?_
  have hY : ((unitsZ (Spec.dy A) (g * ω.1.2)).card : ℝ) ≤ A + 1 :=
    (by exact_mod_cast card_unitsZ_le _ _ : ((unitsZ (Spec.dy A) (g * ω.1.2)).card : ℝ) ≤ (Spec.dy A).card).trans
      (card_dy_le A hA)
  gcongr

/-- `L = gP²/B`. -/
def Ls (N Q A : ℝ) (g : ℕ) : ℝ := g * (Q / g) ^ 2 / (N / A)

/-- `W₀ = ⌊5B/P⌋`. -/
def W0s (N Q A : ℝ) (g : ℕ) : ℕ := ⌊5 * (N / A) / (Q / g)⌋₊

/-- The transfer constant `c = (C/L)(2τ₀²/P)/Q`. -/
def cs (C N Q A τ0 : ℝ) (g : ℕ) : ℝ := C / Ls N Q A g * (2 * τ0 ^ 2 * (1 / (Q / g)) / Q)

/-- **The explicit bound for one `g`.** -/
def sbound (C : ℝ) (J : ℕ) (N Q A η : ℝ) (g J0 : ℕ) (τ0 a Xr : ℝ) (D0 : ℕ) : ℝ :=
  C / (J0 : ℝ) ^ J * (9 * ((4 * Ls N Q A g) ^ (J + 1) * ((A + 1) ^ 2 * (A + 1) ^ 2)))
  + (Real.sqrt (cs C N Q A τ0 g * (3 * (Q / g) *
        (τ0 * RJk A Q τ0 (muA A (N ^ η) Q) (W0s N Q A g) J0 ⌊2 * τ0⌋₊))) *
      Real.sqrt (cs C N Q A τ0 g * (3 * (Q / g) *
        (τ0 * RJk A Q τ0 (muA A (N ^ η) Q) (W0s N Q A g) J0 ⌊2 * τ0⌋₊)))
    + (muA A (N ^ η) Q * (A + 1)) * (muA A (N ^ η) Q * (A + 1)) * (C / Ls N Q A g * 9)
    + (muA A (N ^ η) Q * (A + 1)) * Real.sqrt (2 * (W0s N Q A g) * (C / Ls N Q A g * 9)) *
        Real.sqrt (cs C N Q A τ0 g * (3 * (Q / g) *
          (τ0 * RZk A Q (N ^ η) τ0 (muA A (N ^ η) Q) (W0s N Q A g))))
    + (muA A (N ^ η) Q * (A + 1)) * Real.sqrt (2 * (W0s N Q A g) * (C / Ls N Q A g * 9)) *
        Real.sqrt (cs C N Q A τ0 g * (3 * (Q / g) *
          (τ0 * RZk A Q (N ^ η) τ0 (muA A (N ^ η) Q) (W0s N Q A g))))
    + Real.sqrt (cs C N Q A τ0 g *
        RB A Q (N ^ η) τ0 a Xr (3 * (Q / g)) (muA A (N ^ η) Q) (W0s N Q A g) D0 ⌊2 * τ0⌋₊) *
      Real.sqrt (cs C N Q A τ0 g * ((3 + 2 * Real.log (2 * Q)) *
        RB A Q (N ^ η) τ0 a Xr (3 * (Q / g)) (muA A (N ^ η) Q) (W0s N Q A g) D0 ⌊2 * τ0⌋₊)))

lemma RJk_nonneg (A Q τ0 : ℝ) (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hτ : 0 ≤ τ0) (μ W0 J0 T : ℕ) :
    0 ≤ RJk A Q τ0 μ W0 J0 T := by unfold RJk; positivity

lemma RZk_nonneg (A Q D τ0 : ℝ) (hA : 0 ≤ A) (hQ : 1 ≤ Q) (hτ : 0 ≤ τ0) (μ W0 : ℕ) :
    0 ≤ RZk A Q D τ0 μ W0 := by
  have hl : 0 ≤ 3 + 2 * Real.log (2 * Q) := by
    linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ 2 * Q)]
  unfold RZk; positivity

set_option maxRecDepth 10000 in
lemma RB_mono (A Q D τ0 a Xr K1 K2 : ℝ) (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hτ : 0 ≤ τ0) (hK1 : 0 ≤ K1)
    (hK : K1 ≤ K2) (hl : 0 ≤ 3 + 2 * Real.log (2 * Q)) (ha : 0 ≤ a) (hX : 0 ≤ Xr)
    (μ W0 D0 T0 : ℕ) :
    0 ≤ RB A Q D τ0 a Xr K1 μ W0 D0 T0 ∧
      RB A Q D τ0 a Xr K1 μ W0 D0 T0 ≤ RB A Q D τ0 a Xr K2 μ W0 D0 T0 := by
  unfold RB
  constructor
  · positivity
  · gcongr

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- **The sample sum for one `g` is bounded by `sbound`.** -/
theorem sample_bound (hW : WeilKloosterman) (J : ℕ) : ∃ C A0 : ℝ, 0 ≤ C ∧
    ∀ (N Q A α η : ℝ) (b : ℕ → ℕ), (∀ q, Nat.Coprime (b q) q) → ∀ (g J0 : ℕ) (τ0 Nτ a Xr : ℝ)
      (D0 : ℕ), 2 ≤ N → 1 ≤ Q → 1 ≤ A → 0 < g → 1 / 2 ≤ Q / g → 10 < Ls N Q A g → 1 ≤ J0 →
      1 ≤ τ0 → (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Nτ → (n.divisors.card : ℝ) ≤ τ0) →
      2 * Q ≤ Nτ → ((J0 * W0s N Q A g : ℕ) : ℝ) ≤ Nτ → Xr ≤ Nτ → 10 * (N / A) ≤ Xr →
      A0 ≤ a → Spec.heightAtLeast N α (a ^ 32) → a ^ 100 ≤ A → a ^ 100 ≤ Xr →
      N ≤ a * (A * Xr) → 1 ≤ D0 → (D0 : ℝ) ^ 5 ≤ a ^ 5 →
      sampleSum N Q A α η b g ≤ sbound C J N Q A η g J0 τ0 a Xr D0 := by
  obtain ⟨C, hC0, hC⟩ := b11_apply J
  obtain ⟨A0X, hA0X⟩ := sumB_X hW
  obtain ⟨A0Y, hA0Y⟩ := sumB_Y hW
  refine ⟨C, max A0X A0Y, hC0, ?_⟩
  intro N Q A α η b hb g J0 τ0 Nτ a Xr D0 hN hQ hA hg hP hL hJ0 h1τ hτ hNτQ hNτJ hXN hXr ha hH
    haA haX hAX hD01 hD0a
  have hQ0 : 0 < Q := by linarith
  have hA0 : 0 < A := by linarith
  have hN0 : 0 < N := by linarith
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hB : 0 < N / A := div_pos hN0 hA0
  have hP0 : 0 < Q / g := div_pos hQ0 hg'
  set P := Q / g with hPdef
  set B := N / A with hBdef
  set D := N ^ η with hDdef
  have hD0 : 0 < D := Real.rpow_pos_of_pos hN0 η
  set L := Ls N Q A g with hLdef
  set W0 := W0s N Q A g with hW0def
  set PV := pvSet g (goodQ D Q) with hPVdef
  set Ω := shiftSamples g PV bezU bezW with hΩ
  have hLB : L * (B / P) = Q := by
    rw [hLdef]; unfold Ls; rw [← hBdef, ← hPdef]
    field_simp
    rw [hPdef]; field_simp
  have hW0le : (W0 : ℝ) ≤ 5 * (B / P) := by
    rw [hW0def]; unfold W0s; rw [← hBdef, ← hPdef, mul_div_assoc]
    exact Nat.floor_le (by positivity)
  have hBP : 10 * (B / P) < Q := by
    have : 0 < B / P := div_pos hB hP0
    nlinarith
  have hWQ : (W0 : ℝ) < Q := by
    have : 0 < B / P := div_pos hB hP0
    linarith
  have hPVw : ∀ pv ∈ PV, (P < pv.1 ∧ (pv.1 : ℝ) ≤ 2 * P) ∧ (P < pv.2 ∧ (pv.2 : ℝ) ≤ 2 * P) := by
    intro pv hpv
    obtain ⟨a1, a2, -⟩ := (mem_pvSet hg).1 hpv
    exact ⟨pv_window hg hQ0.le ((mem_psSet hg).2 a1), pv_window hg hQ0.le ((mem_psSet hg).2 a2)⟩
  have hgQ : ∀ pv ∈ PV, Q < ((g * pv.1 : ℕ) : ℝ) ∧ Q < ((g * pv.2 : ℕ) : ℝ) := by
    intro pv hpv
    obtain ⟨a1, a2, -⟩ := (mem_pvSet hg).1 hpv
    exact ⟨(gp_facts hg hQ0.le ((mem_psSet hg).2 a1)).2.2,
      (gp_facts hg hQ0.le ((mem_psSet hg).2 a2)).2.2⟩
  -- B-11
  have h11 := hC g P PV bezU bezW (Spec.dy A) B α b W0 J0 hg hB hP0
    (fun pv hpv => ⟨(hPVw pv hpv).1.1, (hPVw pv hpv).2.1⟩)
    (by
      intro pv hpv
      have w := hPVw pv hpv
      have : L < ((g * pv.1 * pv.2 : ℕ) : ℝ) / B := by
        rw [hLdef]; unfold Ls; rw [← hBdef, ← hPdef]
        rw [div_lt_div_iff_of_pos_right hB]
        push_cast
        rw [sq, ← mul_assoc]
        exact mul_lt_mul (mul_lt_mul_of_pos_left w.1.1 hg') w.2.1.le hP0 (by positivity)
      linarith)
    le_rfl
    (by
      intro pv hpv
      have h := hgQ pv hpv
      have e1 : ((2 * W0 : ℕ) : ℝ) < Q := by push_cast; linarith
      constructor
      · exact_mod_cast e1.trans h.1
      · exact_mod_cast e1.trans h.2)
    hJ0
  have hS : sampleSum N Q A α η b g = ∑ ω ∈ Ω, shiftWeight g P bezU bezW ω *
        ∑ x ∈ unitsZ (Spec.dy A) (g * ω.1.1), ∑ x' ∈ unitsZ (Spec.dy A) (g * ω.1.1),
          ‖b8T (unitsZ (Spec.dy A) (g * ω.1.2)) (fun _ => (1 : ℝ))
            (kerB8 V0 B α b g bezU bezW ω) x x'‖ ^ 2 := rfl
  rw [hS]
  refine h11.trans ?_
  unfold sbound
  rw [← hLdef, ← hW0def, ← hDdef, ← hPdef]
  obtain ⟨hKs, hMw⟩ := masses9 (D := D) hg hQ0 hP
  -- the tail
  have htail : C / (J0 : ℝ) ^ J * ∑ ω ∈ Ω, shiftWeight g P bezU bezW ω *
        (sW g B ω ^ (J + 1) * (((Spec.dy A).card : ℝ) ^ 2 * ((Spec.dy A).card : ℝ) ^ 2))
      ≤ C / (J0 : ℝ) ^ J * (9 * ((4 * L) ^ (J + 1) * ((A + 1) ^ 2 * (A + 1) ^ 2))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdy := card_dy_le A hA0.le
    calc ∑ ω ∈ Ω, shiftWeight g P bezU bezW ω *
          (sW g B ω ^ (J + 1) * (((Spec.dy A).card : ℝ) ^ 2 * ((Spec.dy A).card : ℝ) ^ 2))
        ≤ ∑ ω ∈ Ω, shiftWeight g P bezU bezW ω *
          ((4 * L) ^ (J + 1) * ((A + 1) ^ 2 * (A + 1) ^ 2)) := by
          refine sum_le_sum fun ω hω => ?_
          have hw : 0 ≤ shiftWeight g P bezU bezW ω := by unfold shiftWeight; positivity
          refine mul_le_mul_of_nonneg_left ?_ hw
          have h1 := sW_ge hg hQ0.le hB hω
          have h2 := sW_le hg hQ0.le hB hω
          have hL0 : 0 ≤ g * (Q / g) ^ 2 / B := by positivity
          gcongr
          · linarith
          · rw [hLdef]; unfold Ls; exact h2
      _ = (∑ ω ∈ Ω, shiftWeight g P bezU bezW ω) * ((4 * L) ^ (J + 1) * ((A + 1) ^ 2 * (A + 1) ^ 2)) := by
          rw [sum_mul]
      _ ≤ 9 * ((4 * L) ^ (J + 1) * ((A + 1) ^ 2 * (A + 1) ^ 2)) := by
          refine mul_le_mul_of_nonneg_right hMw ?_
          have : 0 < L := by linarith
          positivity
  rw [add_comm]
  refine add_le_add htail ?_
  -- constants
  have hL0 : 0 < L := by linarith
  have hgτ : ((g.divisors.card : ℕ) : ℝ) ≤ τ0 := hτ g hg (by
    have : (g : ℝ) ≤ 2 * Q := by
      rw [hPdef, le_div_iff₀ hg'] at hP; linarith
    linarith)
  have h3τ : (3 : ℝ) ^ g.primeFactors.card ≤ τ0 ^ 2 := by
    have := three_pow_omega_le g hg
    have h' : ((3 ^ g.primeFactors.card : ℕ) : ℝ) ≤ ((g.divisors.card ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'
    exact h'.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hgτ 2)
  set c := cs C N Q A τ0 g with hcdef
  have hc0 : C / (g * (Q / g) ^ 2 / B) * (2 * 3 ^ g.primeFactors.card * (1 / (Q / g)) / Q) ≤ c := by
    rw [hcdef]; unfold cs; rw [← hLdef]
    have : g * (Q / g) ^ 2 / B = L := rfl
    rw [this]
    gcongr
  have hcnn : 0 ≤ c := by rw [hcdef]; unfold cs; rw [← hLdef]; positivity
  have step : ∀ X c0 B1 B2 : ℝ, X ≤ c0 * B1 → c0 ≤ c → 0 ≤ B1 → B1 ≤ B2 → X ≤ c * B2 :=
    fun X c0 B1 B2 h1 h2 h3 h4 => h1.trans (mul_le_mul h2 h4 h3 hcnn)
  have hτ0 : 0 ≤ τ0 := by linarith
  have hl : 0 ≤ 3 + 2 * Real.log (2 * Q) := by
    linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ 2 * Q)]
  have hKs0 : (0 : ℝ) ≤ (psSet g (goodQ D Q)).card := Nat.cast_nonneg _
  have hJn := RJk_nonneg A Q τ0 hA0.le hQ0.le hτ0 (muA A D Q) W0 J0 ⌊2 * τ0⌋₊
  have hZn := RZk_nonneg A Q D τ0 hA0.le hQ hτ0 (muA A D Q) W0
  have hXr0 : 0 ≤ Xr := le_trans (by positivity) hXr
  have ha0 : 0 ≤ a := by
    have h5 : (1 : ℝ) ≤ a ^ 5 := le_trans (by exact_mod_cast Nat.one_le_pow 5 D0 hD01) hD0a
    by_contra hneg; push_neg at hneg
    have : a ^ 5 < 0 := Odd.pow_neg (by decide) hneg
    linarith
  have hRB := RB_mono A Q D τ0 a Xr _ (3 * P) hA0.le hQ0.le hτ0 hKs0 hKs hl ha0 hXr0
    (muA A D Q) W0 D0 ⌊2 * τ0⌋₊
  have hpX : ∀ pn ∈ psSet g (goodQ D Q) ×ˢ nz W0, ((pn.1 * pn.2.natAbs : ℕ) : ℝ) ≤ Xr := by
    intro pn hpn
    obtain ⟨h1, h2⟩ := mem_product.1 hpn
    have w := pv_window hg hQ0.le h1
    have hn := (mem_nz.1 h2).2
    have hn' : (pn.2.natAbs : ℝ) ≤ W0 := by
      have : (pn.2.natAbs : ℤ) ≤ W0 := by rw [Int.natCast_natAbs]; exact hn
      exact_mod_cast this
    push_cast
    calc (pn.1 : ℝ) * pn.2.natAbs ≤ (2 * P) * (5 * (B / P)) :=
          mul_le_mul w.2 (hn'.trans hW0le) (Nat.cast_nonneg _) (by positivity)
      _ = 10 * B := by field_simp; ring
      _ ≤ Xr := hXr
  have hD05 : (D0 : ℝ) ^ 5 ≤ a ^ 5 := hD0a
  have hmain := chain Ω (shiftWeight g P bezU bezW)
    (fun ω _ => by unfold shiftWeight; positivity) (sW g B) L C hL0 hC0
    (fun ω hω => sW_ge hg hQ0.le hB hω) 9 hMw W0 J0 (FXf g (Spec.dy A) α b bezU)
    (FYf g (Spec.dy A) α b bezW) (muA A D Q * (A + 1)) (muA A D Q * (A + 1)) (by positivity)
    (by positivity) (fun ω hω n => BX_bound hg hQ0 hA0.le α b hb hω n)
    (fun ω hω z => BY_bound hg hQ0 hA0.le α b hb hω z) c
    (3 * P * (τ0 * RJk A Q τ0 (muA A D Q) W0 J0 ⌊2 * τ0⌋₊))
    (3 * P * (τ0 * RJk A Q τ0 (muA A D Q) W0 J0 ⌊2 * τ0⌋₊))
    (3 * P * (τ0 * RZk A Q D τ0 (muA A D Q) W0))
    (3 * P * (τ0 * RZk A Q D τ0 (muA A D Q) W0))
    (RB A Q D τ0 a Xr (3 * P) (muA A D Q) W0 D0 ⌊2 * τ0⌋₊)
    ((3 + 2 * Real.log (2 * Q)) * RB A Q D τ0 a Xr (3 * P) (muA A D Q) W0 D0 ⌊2 * τ0⌋₊)
    (step _ _ _ _ (sideX hg D Q hQ0 b hb C B hC0 hB (Spec.dy A) α _ _
        (sumJ_X hg hQ0 hA0.le α W0 J0 hWQ τ0 Nτ h1τ hτ hNτQ hNτJ)) hc0
      (by positivity) (by gcongr))
    (step _ _ _ _ (sideY hg D Q hQ0 b hb C B hC0 hB (Spec.dy A) α _ _
        (sumJ_Y hg hQ0 hA0.le α W0 J0 hWQ τ0 Nτ h1τ hτ hNτQ hNτJ)) hc0
      (by positivity) (by gcongr))
    (step _ _ _ _ (sideY hg D Q hQ0 b hb C B hC0 hB (Spec.dy A) α _ _
        (sumZ_Y hW hg hQ hA0.le α W0 τ0 Nτ h1τ hτ hNτQ hD0)) hc0
      (by positivity) (by gcongr))
    (step _ _ _ _ (sideX hg D Q hQ0 b hb C B hC0 hB (Spec.dy A) α _ _
        (sumZ_X hW hg hQ hA0.le α W0 τ0 Nτ h1τ hτ hNτQ hD0)) hc0
      (by positivity) (by gcongr))
    (step _ _ _ _ (sideX hg D Q hQ0 b hb C B hC0 hB (Spec.dy A) α _ _
        (hA0X N α A Xr a hN (le_trans (le_max_left _ _) ha) hH haA haX hAX hg hQ hA0.le hD0
          W0 τ0 Nτ h1τ hτ hNτQ hXN hpX D0 hD01 hD05)) hc0
      hRB.1 hRB.2)
    (step _ _ _ _ (sideY hg D Q hQ0 b hb C B hC0 hB (Spec.dy A) α _ _
        (hA0Y N α A Xr a hN (le_trans (le_max_right _ _) ha) hH haA haX hAX hg hQ hA0.le hD0
          W0 τ0 Nτ h1τ hτ hNτQ hXN hpX D0 hD01 hD05)) hc0
      (by have := hRB.1; positivity) (by gcongr; exact hRB.2))
  exact hmain

end B17C

end DigitSums.H1.RedM
#print axioms DigitSums.H1.RedM.B17C.sample_bound
