import Mathlib
import DigitSums.H1.RedMPBCa
import DigitSums.H1.P2Subpower

/-!
# `prop:both`, B-17: the core from the shift-weighted sample bound

`core_of_sample : sampleCore → B17.propBothCore`. The statement `sampleCore` is the bound
`Σ_ω w(ω) Σ_{x,x'} |T_ω(x,x')|² ≤ K (A⁴/L³) N^{-δ}` (ll. 2164–2254) for the samples of
`b678_units`, with `L = AQ²/(Ng)`, for `N` beyond a threshold. This file does: the reindexing by
`(p, v)`, `b678_units` with `X = dy A`, `V₀`, `c_V = 5/2`, `κ = 5`, the masses, the divisor
bounds `3^{ω(g)} ≤ τ(g)²`, `τ(gp) ≤ C N^ε`, the fourth root, and small `N` (trivial bound).
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.RedM

namespace B17C

open B17

/-- The shift-weighted sample sum of `b678_units` for `prop:both` (`u₀, w₀` Bézout,
`X = dy A`, `B = N/A`, `P = Q/g`, moduli pairs `pvSet g (goodQ (N^η) Q)`). -/
def sampleSum (N Q A α η : ℝ) (b : ℕ → ℕ) (g : ℕ) : ℝ :=
  ∑ ω ∈ shiftSamples g (pvSet g (goodQ (N ^ η) Q)) bezU bezW,
    shiftWeight g (Q / g) bezU bezW ω *
      ∑ x ∈ unitsZ (Spec.dy A) (g * ω.1.1), ∑ x' ∈ unitsZ (Spec.dy A) (g * ω.1.1),
        ‖b8T (unitsZ (Spec.dy A) (g * ω.1.2)) (fun _ => (1 : ℝ))
          (kerB8 V0 (N / A) α b g bezU bezW ω) x x'‖ ^ 2

/-- **The sample bound** (`prop:both`, ll. 2164–2254, for `N ≥ N₁`): the shift-weighted
`b8T` square sum is `≤ K (A⁴/L³) N^{-δ}`, `L = AQ²/(Ng)`. -/
def sampleCore : Prop :=
  ∀ (θ σ μ : ℝ), 43 / 100 ≤ θ → θ < 1 / 2 → 0 < σ → 0 < μ → ∀ (κ : ℝ), 1 ≤ κ →
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℝ, ∃ N1 : ℝ,
    ∀ (a : ℝ), 1 / 3 ≤ a → a ≤ θ + ε0 → 3 * θ + μ ≤ 1 + a →
    ∀ (N Q A α : ℝ), N1 ≤ N → 2 ≤ N →
      N ^ θ ≤ κ * Q → Q ≤ κ * N ^ θ → N ^ a ≤ κ * A → A ≤ κ * N ^ a →
      Spec.heightAtLeast N α (N ^ σ) →
    ∀ (b : ℕ → ℕ), (∀ q, Nat.Coprime (b q) q) →
    ∀ g : ℕ, 1 ≤ g → (g : ℝ) ≤ gcdWindow N η A Q →
      sampleSum N Q A α η b g ≤ K * (A ^ 4 / (A * Q ^ 2 / (N * g)) ^ 3) * N ^ (-δ)

lemma dyadic_bounds {Q : ℝ} (hQ : 0 ≤ Q) {q : ℕ} (hq : q ∈ Spec.dyadic Q) :
    Q < q ∧ (q : ℝ) ≤ 2 * Q := by
  unfold Spec.dyadic at hq
  rw [mem_Ioc] at hq
  exact ⟨(Nat.floor_lt hQ).1 hq.1, (Nat.le_floor_iff (by linarith)).1 hq.2⟩

lemma pv_window {g : ℕ} (hg : 0 < g) {D Q : ℝ} (hQ : 0 ≤ Q) {p : ℕ}
    (hp : p ∈ psSet g (goodQ D Q)) : Q / g < p ∧ (p : ℝ) ≤ 2 * (Q / g) := by
  rw [mem_psSet hg] at hp
  have h := dyadic_bounds hQ (goodQ_sub D Q hp)
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  push_cast at h
  constructor
  · rw [div_lt_iff₀ hg']; linarith
  · rw [mul_div_assoc', le_div_iff₀ hg']; linarith

lemma gp_facts {g : ℕ} (hg : 0 < g) {D Q : ℝ} (hQ : 0 ≤ Q) {p : ℕ}
    (hp : p ∈ psSet g (goodQ D Q)) :
    1 ≤ g * p ∧ ((g * p : ℕ) : ℝ) ≤ 2 * Q ∧ Q < ((g * p : ℕ) : ℝ) := by
  rw [mem_psSet hg] at hp
  have h := dyadic_bounds hQ (goodQ_sub D Q hp)
  refine ⟨?_, h.2, h.1⟩
  have : (0 : ℝ) < ((g * p : ℕ) : ℝ) := lt_of_le_of_lt hQ h.1
  exact_mod_cast this

/-- The trivial bound for one `G`, in the small range. -/
lemma gpair_small (N A α κ : ℝ) (hN : 2 ≤ N) (hκ : 1 ≤ κ) (hA0 : 0 < A) (hA : A ≤ κ * N)
    (hB : N / A ≤ κ * N) (c : ℕ → ℂ) (hc : ∀ m, ‖c m‖ ≤ 1) (b : ℕ → ℕ)
    (hb : ∀ q, Nat.Coprime (b q) q) (q1 q2 : ℕ) (hq1 : 0 < q1) (hq2 : 0 < q2) :
    ‖Gpair N A α c b q1 q2‖ ≤ 24 * κ ^ 3 * N ^ 3 := by
  have h := norm_cauchyG_le A α hA0.le (Ybig (N / A)) ⌊3 * (N / A)⌋₊
    (fun y hy => Nat.lt_succ_iff.1 (mem_range.1 hy)) (fun n => V0 (n / (N / A))) 1
    (fun y _ => ⟨V0_nonneg _, V0_le_one _⟩) c 1 (fun m _ => hc m) b hb q1 q2 hq1 hq2
    zero_le_one zero_le_one
  unfold Gpair
  refine h.trans ?_
  have hg1 : (1 : ℝ) ≤ Nat.gcd q1 q2 := by exact_mod_cast Nat.gcd_pos_of_pos_left _ hq1
  have hl1 : (1 : ℝ) ≤ Nat.lcm q1 q2 := by exact_mod_cast Nat.lcm_pos hq1 hq2
  have hYm : (⌊3 * (N / A)⌋₊ : ℝ) ≤ 3 * (κ * N) :=
    (Nat.floor_le (by positivity)).trans (by linarith)
  have e1 : A / Nat.gcd q1 q2 ≤ κ * N := (div_le_self hA0.le hg1).trans hA
  have e2 : (⌊3 * (N / A)⌋₊ : ℝ) / Nat.lcm q1 q2 ≤ 3 * (κ * N) :=
    (div_le_self (Nat.cast_nonneg _) hl1).trans hYm
  have hκN : 2 ≤ κ * N := by nlinarith
  have f1 : A + 1 ≤ 2 * (κ * N) := by linarith
  have f2 : A / Nat.gcd q1 q2 + 2 ≤ 2 * (κ * N) := by linarith
  have f3 : (⌊3 * (N / A)⌋₊ : ℝ) / Nat.lcm q1 q2 + 2 ≤ 6 * (κ * N) := by linarith
  have h0 : 0 ≤ A / Nat.gcd q1 q2 + 2 := by positivity
  have h0' : 0 ≤ (⌊3 * (N / A)⌋₊ : ℝ) / Nat.lcm q1 q2 + 2 := by positivity
  calc (1 : ℝ) ^ 2 * 1 * ((A + 1) * ((A / Nat.gcd q1 q2 + 2) *
        ((⌊3 * (N / A)⌋₊ : ℝ) / Nat.lcm q1 q2 + 2)))
      ≤ (2 * (κ * N)) * ((2 * (κ * N)) * (6 * (κ * N))) := by
        rw [one_pow, one_mul, one_mul]
        exact mul_le_mul f1 (mul_le_mul f2 f3 h0' (by positivity)) (by positivity)
          (by positivity)
    _ = 24 * κ ^ 3 * N ^ 3 := by ring

lemma tau_le_M (Cτ ε κ N : ℝ) (hCτ : 0 < Cτ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : 1 ≤ κ)
    (hN0 : 0 < N) (hτ : ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℕ) : ℝ) ≤ Cτ * (n : ℝ) ^ ε) :
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * κ * N → (n.divisors.card : ℝ) ≤ 2 * Cτ * κ * N ^ ε := by
  intro n hn hnN
  have h1 := hτ n hn
  have h2 : (n : ℝ) ^ ε ≤ (2 * κ * N) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) hnN hε.le
  have h3 : (2 * κ * N) ^ ε = (2 * κ) ^ ε * N ^ ε := Real.mul_rpow (by positivity) hN0.le
  have h2k : 1 ≤ 2 * κ := by linarith
  have h4 : (2 * κ) ^ ε ≤ 2 * κ := by
    calc (2 * κ) ^ ε ≤ (2 * κ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2k hε1
      _ = 2 * κ := Real.rpow_one _
  have h5 : (n : ℝ) ^ ε ≤ (2 * κ) * N ^ ε := by
    rw [h3] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  calc (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ ε := h1
    _ ≤ Cτ * ((2 * κ) * N ^ ε) := mul_le_mul_of_nonneg_left h5 hCτ.le
    _ = 2 * Cτ * κ * N ^ ε := by ring

set_option maxHeartbeats 2000000 in
/-- **B-17, the reduction to the sample bound.** -/
theorem core_of_sample (hS : sampleCore) : propBothCore := by
  intro θ σ μ hθ1 hθ2 hσ hμ κ hκ
  obtain ⟨ε0, hε0, η, hη, δ, hδ, K, N1, hK⟩ := hS θ σ μ hθ1 hθ2 hσ hμ κ hκ
  set ε := min (δ / 16) 1 with hεdef
  have hε : 0 < ε := lt_min (by positivity) one_pos
  have hεδ : ε ≤ δ / 16 := min_le_left _ _
  have hε1 : ε ≤ 1 := min_le_right _ _
  obtain ⟨Cτ, hCτ, hτ⟩ := P2SubpowerAux.tau_bound ε hε
  obtain ⟨γ0, hγ0⟩ : ∃ γ0 : ℝ, γ0 = 3 * (1 - 2 * θ) / 4 := ⟨_, rfl⟩
  have hγ0p : 0 < γ0 := by rw [hγ0]; linarith
  set ε0' := min ε0 ((1 - 2 * θ) / 4) with hε0'
  have hε0'p : 0 < ε0' := lt_min hε0 (by linarith)
  set N2 := max (κ ^ (2 / γ0)) (κ ^ (3 : ℝ)) with hN2
  set N3 := max (max N1 N2) 2 with hN3
  have hN3_2 : 2 ≤ N3 := le_max_right _ _
  set K0 := max K 0 with hK0
  have hK00 : 0 ≤ K0 := le_max_right _ _
  set M := 2 * Cτ * κ with hMdef
  have hM0 : 0 < M := by positivity
  set C1 := 1944 * M ^ 2 * (46 + 4 * M) * K0 with hC1
  have hC10 : 0 ≤ C1 := by positivity
  set Klarge := C1 ^ ((1 : ℝ) / 4) with hKl
  set Ksmall := 2 * κ ^ 2 * (216 * κ ^ 5 * N3 ^ 5) * N3 ^ (δ / 8) with hKs
  refine ⟨ε0', hε0'p, η, hη, δ / 8, by positivity, max Klarge Ksmall, ?_⟩
  intro a ha1 ha2 ha3 N Q A α hN hQ1 hQ2 hA1 hA2 hH c hc b hb g hg1 hgW
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hg0 : 0 < g := hg1
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  have ha_le : a ≤ θ + ε0 := ha2.trans (by linarith [min_le_left ε0 ((1 - 2 * θ) / 4)])
  have ha_le' : a ≤ θ + (1 - 2 * θ) / 4 := ha2.trans (by linarith [min_le_right ε0 ((1 - 2 * θ) / 4)])
  have ha1' : a ≤ 1 := by linarith
  obtain ⟨hA0, hAle, hBle, hQle⟩ :=
    general_facts N Q A κ a θ hN1 (by linarith) ha1' (by linarith) hκ hQ2 hA1 hA2
  have hQ0 : 0 < Q := by
    have h1 : 0 < N ^ θ := Real.rpow_pos_of_pos hN0 θ
    by_contra h; push_neg at h; nlinarith
  set S := goodQ (N ^ η) Q with hS
  rw [sum_gcd_eq_pv g hg0 S (fun q1 q2 => ‖Gpair N A α c b q1 q2‖)]
  have hR0 : 0 ≤ max Klarge Ksmall * (A * N / g) * N ^ (-(δ / 8)) := by
    have : 0 ≤ Klarge := by positivity
    have : 0 ≤ max Klarge Ksmall := le_trans this (le_max_left _ _)
    positivity
  by_cases hPV : pvSet g S = ∅
  · rw [hPV, sum_empty]; exact hR0
  obtain ⟨pv0, hpv0⟩ := nonempty_iff_ne_empty.2 hPV
  have hPs : ∀ p ∈ psSet g S, Q / g < p ∧ (p : ℝ) ≤ 2 * (Q / g) :=
    fun p hp => pv_window hg0 hQ0.le hp
  have hPVw : ∀ pv ∈ pvSet g S, pv.1 ∈ psSet g S ∧ Q / g < pv.2 ∧ (pv.2 : ℝ) ≤ 2 * (Q / g) := by
    intro pv hpv
    have h := mem_filter.1 hpv
    exact ⟨(mem_product.1 h.1).1, hPs _ (mem_product.1 h.1).2⟩
  -- `g ≤ 2Q`, so `P ≥ 1/2`
  have hP12 : 1 / 2 ≤ Q / g := by
    obtain ⟨h1, h2⟩ := hPs pv0.1 (hPVw pv0 hpv0).1
    have : (1 : ℝ) ≤ pv0.1 := by
      have : (0 : ℝ) < pv0.1 := lt_of_le_of_lt (by positivity) h1
      have : 0 < pv0.1 := by exact_mod_cast this
      exact_mod_cast this
    linarith
  have hP0 : 0 < Q / g := by linarith
  have hg2Q : (g : ℝ) ≤ 2 * Q := by
    rw [le_div_iff₀ hgr] at hP12; linarith
  obtain ⟨hPsm, hPVm⟩ := masses_le (Q / g) hP12 (psSet g S) (pvSet g S) hPs hPVw
  have hpos_pv : ∀ pv ∈ pvSet g S, 0 < pv.1 ∧ 0 < pv.2 := by
    intro pv hpv
    obtain ⟨h1, h2, _⟩ := hPVw pv hpv
    have a1 := (hPs _ h1).1
    constructor
    · have : (0 : ℝ) < pv.1 := lt_trans hP0 a1
      exact_mod_cast this
    · have : (0 : ℝ) < pv.2 := lt_trans hP0 h2
      exact_mod_cast this
  by_cases hNs : N < N3
  · -- small `N`: the trivial bound
    have hb1 : ∀ pv ∈ pvSet g S, ‖Gpair N A α c b (g * pv.1) (g * pv.2)‖ ≤ 24 * κ ^ 3 * N3 ^ 3 := by
      intro pv hpv
      refine (gpair_small N A α κ hN hκ hA0 hAle hBle c hc b hb _ _
        (Nat.mul_pos hg0 (hpos_pv pv hpv).1) (Nat.mul_pos hg0 (hpos_pv pv hpv).2)).trans ?_
      have : N ^ 3 ≤ N3 ^ 3 := pow_le_pow_left₀ hN0.le hNs.le 3
      gcongr
    have hcard : ((pvSet g S).card : ℝ) ≤ 9 * (κ * N3) ^ 2 := by
      have h1 : ((pvSet g S).card : ℝ) ≤ 9 * (Q / g) ^ 2 := by
        rw [div_le_iff₀ (by positivity)] at hPVm; linarith
      have h2 : Q / g ≤ κ * N3 := by
        calc Q / g ≤ Q := div_le_self hQ0.le (by exact_mod_cast hg1)
          _ ≤ κ * N := hQle
          _ ≤ κ * N3 := by gcongr
      nlinarith
    have hL1 : ∑ pv ∈ pvSet g S, ‖Gpair N A α c b (g * pv.1) (g * pv.2)‖
        ≤ 216 * κ ^ 5 * N3 ^ 5 := by
      calc _ ≤ ∑ pv ∈ pvSet g S, 24 * κ ^ 3 * N3 ^ 3 := sum_le_sum hb1
        _ = ((pvSet g S).card : ℝ) * (24 * κ ^ 3 * N3 ^ 3) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ 9 * (κ * N3) ^ 2 * (24 * κ ^ 3 * N3 ^ 3) := by gcongr
        _ = 216 * κ ^ 5 * N3 ^ 5 := by ring
    -- lower bound of the right side
    have hAN : 1 / (2 * κ ^ 2) ≤ A * N / g := by
      have hA' : 1 / κ ≤ A := by
        rw [div_le_iff₀ (by positivity)]
        have : 1 ≤ N ^ a := Real.one_le_rpow hN1 (by linarith)
        linarith
      have hgN : (g : ℝ) ≤ 2 * κ * N := by linarith
      rw [div_le_div_iff₀ (by positivity) hgr]
      calc 1 * (g : ℝ) ≤ 2 * κ * N := by linarith
        _ = 2 * κ ^ 2 * (1 / κ) * N := by field_simp
        _ ≤ 2 * κ ^ 2 * A * N := by gcongr
        _ = A * N * (2 * κ ^ 2) := by ring
    have hNd : N3 ^ (-(δ / 8)) ≤ N ^ (-(δ / 8)) :=
      Real.rpow_le_rpow_of_nonpos hN0 hNs.le (by linarith)
    have hN3d : N3 ^ (δ / 8) * N3 ^ (-(δ / 8)) = 1 := by
      rw [← Real.rpow_add (by linarith)]; simp
    have hKs0 : 0 ≤ Ksmall := by positivity
    calc _ ≤ 216 * κ ^ 5 * N3 ^ 5 := hL1
      _ = Ksmall * (1 / (2 * κ ^ 2)) * N3 ^ (-(δ / 8)) := by
          have hk : 2 * κ ^ 2 ≠ 0 := by positivity
          rw [hKs, show 2 * κ ^ 2 * (216 * κ ^ 5 * N3 ^ 5) * N3 ^ (δ / 8) * (1 / (2 * κ ^ 2))
              * N3 ^ (-(δ / 8)) = (216 * κ ^ 5 * N3 ^ 5) * (N3 ^ (δ / 8) * N3 ^ (-(δ / 8)))
              * ((2 * κ ^ 2) * (1 / (2 * κ ^ 2))) by ring, hN3d, mul_one_div_cancel hk,
            mul_one, mul_one]
      _ ≤ max Klarge Ksmall * (A * N / g) * N ^ (-(δ / 8)) := by
          gcongr
          · exact le_max_right _ _
  · -- large `N`
    push_neg at hNs
    have hN1le : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNs
    have hN2le : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNs
    have hκγ : κ ^ 2 ≤ N ^ γ0 := by
      have h1 : κ ^ (2 / γ0) ≤ N := le_trans (le_max_left _ _) hN2le
      have h2 := Real.rpow_le_rpow (by positivity) h1 hγ0p.le
      rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hγ0p.ne'] at h2
      exact_mod_cast h2
    have hκ3 : κ ≤ N ^ ((1 : ℝ) / 3) := by
      have h1 : κ ^ (3 : ℝ) ≤ N := le_trans (le_max_right _ _) hN2le
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_mul (by positivity)] at h2
      norm_num at h2
      exact h2
    have hA1' : 1 ≤ A := by
      have : N ^ ((1 : ℝ) / 3) ≤ N ^ a := rp_mono hN1 ha1
      have : κ * 1 ≤ κ * A := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    -- `AQ ≤ N` and `Q² ≤ N`
    have hAQ : A * Q ≤ N := by
      have h1 : A * Q ≤ κ ^ 2 * N ^ (a + θ) := by
        rw [Real.rpow_add hN0]
        calc A * Q ≤ (κ * N ^ a) * (κ * N ^ θ) :=
              mul_le_mul hA2 hQ2 hQ0.le (by positivity)
          _ = κ ^ 2 * (N ^ a * N ^ θ) := by ring
      have hsum : a + θ + γ0 ≤ 1 := by rw [hγ0]; linarith
      have h2 : N ^ (a + θ) * N ^ γ0 ≤ N := by
        rw [← Real.rpow_add hN0]
        calc N ^ (a + θ + γ0) ≤ N ^ (1 : ℝ) := rp_mono hN1 hsum
          _ = N := Real.rpow_one N
      calc A * Q ≤ κ ^ 2 * N ^ (a + θ) := h1
        _ ≤ N ^ γ0 * N ^ (a + θ) := by gcongr
        _ ≤ N := by linarith
    have hQQ : Q ^ 2 ≤ N := by
      have h1 : Q ^ 2 ≤ κ ^ 2 * N ^ (2 * θ) := by
        rw [← rp_sq hN0]
        calc Q ^ 2 ≤ (κ * N ^ θ) ^ 2 := pow_le_pow_left₀ hQ0.le hQ2 2
          _ = κ ^ 2 * (N ^ θ) ^ 2 := by ring
      have hsum : 2 * θ + γ0 ≤ 1 := by rw [hγ0]; linarith
      have h2 : N ^ (2 * θ) * N ^ γ0 ≤ N := by
        rw [← Real.rpow_add hN0]
        calc N ^ (2 * θ + γ0) ≤ N ^ (1 : ℝ) := rp_mono hN1 hsum
          _ = N := Real.rpow_one N
      calc Q ^ 2 ≤ κ ^ 2 * N ^ (2 * θ) := h1
        _ ≤ N ^ γ0 * N ^ (2 * θ) := by gcongr
        _ ≤ N := by linarith
    set P := Q / g with hPdef
    set L := A * Q ^ 2 / (N * g) with hLdef
    set B := N / A with hBdef
    have hB0 : 0 < B := by positivity
    have hL0 : 0 < L := by positivity
    have hLA : L ≤ A := by
      rw [hLdef, div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ g := by exact_mod_cast hg1
      calc A * Q ^ 2 ≤ A * N := mul_le_mul_of_nonneg_left hQQ hA0.le
        _ ≤ A * (N * g) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hN0.le this) hA0.le
    have hLq : ∀ p ∈ psSet g S, L ≤ ((g * p : ℕ) : ℝ) := by
      intro p hp
      have h1 := (hPs p hp).1
      have hgp : Q < (g : ℝ) * p := by rw [hPdef, div_lt_iff₀ hgr] at h1; linarith
      push_cast
      have hL' : L ≤ Q := by
        rw [hLdef, div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ g := by exact_mod_cast hg1
        calc A * Q ^ 2 = (A * Q) * Q := by ring
          _ ≤ N * Q := mul_le_mul_of_nonneg_right hAQ hQ0.le
          _ ≤ (N * g) * Q := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hN0.le this) hQ0.le
          _ = Q * (N * g) := by ring
      linarith
    have hRL : ∀ p ∈ psSet g S, 2 * (5 / 2) * B / P * L ≤ 5 * ((g * p : ℕ) : ℝ) := by
      intro p hp
      have h1 := (hPs p hp).1
      have hgp : Q < (g : ℝ) * p := by rw [hPdef, div_lt_iff₀ hgr] at h1; linarith
      have e : 2 * (5 / 2) * B / P * L = 5 * Q := by
        rw [hBdef, hPdef, hLdef]; field_simp
      rw [e]; push_cast; linarith
    -- the divisor bounds
    have hτN : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * κ * N → (n.divisors.card : ℝ) ≤ M * N ^ ε :=
      tau_le_M Cτ ε κ N hCτ hε hε1 hκ hN0 hτ
    have hT : ∀ p ∈ psSet g S, (((g * p).divisors.card : ℕ) : ℝ) ≤ M * N ^ ε := by
      intro p hp
      obtain ⟨h1, h2, _⟩ := gp_facts hg0 hQ0.le hp
      exact hτN _ h1 (h2.trans (by linarith))
    have hτg : ((g.divisors.card : ℕ) : ℝ) ≤ M * N ^ ε := hτN g hg1 (by linarith)
    have hNε : 1 ≤ N ^ ε := Real.one_le_rpow hN1 hε.le
    -- the interval data of `dy A`
    set a0 : ℤ := ((⌊A⌋₊ + 1 : ℕ) : ℤ) with ha0
    set H : ℕ := ⌊2 * A⌋₊ - (⌊A⌋₊ + 1) with hHdef
    have hXint : ∀ x ∈ Spec.dy A, a0 ≤ (x : ℤ) ∧ (x : ℤ) ≤ a0 + H := by
      intro x hx
      unfold Spec.dy at hx
      rw [mem_filter, mem_range] at hx
      have h1 : ⌊A⌋₊ < x := (Nat.floor_lt hA0.le).2 hx.2
      have h2 : x ≤ ⌊2 * A⌋₊ := Nat.lt_succ_iff.1 hx.1
      rw [ha0, hHdef]
      constructor <;> omega
    have hHA : (H : ℝ) ≤ A := by
      have hc : H + (⌊A⌋₊ + 1) ≤ ⌊2 * A⌋₊ ∨ H = 0 := by omega
      rcases hc with hc | hc
      · have h1 : ((H + (⌊A⌋₊ + 1) : ℕ) : ℝ) ≤ ⌊2 * A⌋₊ := by exact_mod_cast hc
        have h2 : (⌊2 * A⌋₊ : ℝ) ≤ 2 * A := Nat.floor_le (by positivity)
        have h3 : A - 1 < (⌊A⌋₊ : ℝ) := Nat.sub_one_lt_floor A
        push_cast at h1
        linarith
      · rw [hc]; simpa using hA0.le
    have hXc : ((Spec.dy A).card : ℝ) ≤ 2 * A := by
      have := card_dy_le A hA0.le
      linarith
    have huw : ∀ pv ∈ pvSet g S, bezU pv.1 pv.2 * pv.2 + bezW pv.1 pv.2 * pv.1 = 1 :=
      fun pv hpv => bez_eq pv.1 pv.2 (mem_filter.1 hpv).2
    have hNset : ∀ n : ℕ, V0 (n / B) ≠ 0 → n ∈ Ybig B := by
      intro n hn
      have h := (V0_support _ hn).2
      rw [div_lt_iff₀ hB0] at h
      unfold Ybig
      rw [mem_range, Nat.lt_succ_iff]
      exact Nat.le_floor (by linarith)
    have h678 := b678_units g hg0 P hP0 (pvSet g S) (psSet g S) hPVw hPs bezU bezW huw
      (Spec.dy A) (Ybig B) V0 B α hB0 V0_zero_of_le hNset (5 / 2) (by norm_num)
      V0_zero_of_abs c hc b (fun p _ => hb _) (fun pv _ => hb _) a0 H hXint A L 5 (M * N ^ ε)
      hA0 hL0 hLA (by norm_num) hXc hHA hLq hRL (by positivity) hT
    have hsamp := hK a ha1 ha_le ha3 N Q A α hN1le hN hQ1 hQ2 hA1 hA2 hH b hb g hg1 hgW
    -- the sample bound with `K₀ = max K 0`
    have hsamp' : sampleSum N Q A α η b g ≤ K0 * (A ^ 4 / L ^ 3) * N ^ (-δ) := by
      refine hsamp.trans ?_
      have : 0 ≤ A ^ 4 / L ^ 3 * N ^ (-δ) := by positivity
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
    have hS0 : 0 ≤ sampleSum N Q A α η b g := by
      unfold sampleSum
      refine sum_nonneg fun ω _ => mul_nonneg ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        sq_nonneg _)
      unfold shiftWeight; positivity
    -- 3^{ω(g)} ≤ τ(g)²
    have h3ω : ((3 ^ g.primeFactors.card : ℕ) : ℝ) ≤ (M * N ^ ε) ^ 2 := by
      have := three_pow_omega_le g hg0
      calc ((3 ^ g.primeFactors.card : ℕ) : ℝ) ≤ ((g.divisors.card ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast this
        _ = ((g.divisors.card : ℕ) : ℝ) ^ 2 := by push_cast; ring
        _ ≤ (M * N ^ ε) ^ 2 := by gcongr
    set Y := C1 * N ^ (3 * ε - δ) with hYdef
    have hbound : (((1 / P ^ 2) * ∑ pv ∈ pvSet g S, ‖Gpair N A α c b (g * pv.1) (g * pv.2)‖)
        / (A ^ 2 / L)) ^ 4 ≤ Y := by
      refine le_trans (by unfold Gpair; exact h678) ?_
      have e1 : ((pvSet g S).card : ℝ) / P ^ 2 ≤ 9 := hPVm
      have e1' : 0 ≤ ((pvSet g S).card : ℝ) / P ^ 2 := by positivity
      have e2 : ((psSet g S).card : ℝ) / P ≤ 3 := hPsm
      have e2' : 0 ≤ ((psSet g S).card : ℝ) / P := by positivity
      have e3 : (2 : ℝ) * 3 ^ g.primeFactors.card ≤ 2 * (M * N ^ ε) ^ 2 := by
        have : ((3 ^ g.primeFactors.card : ℕ) : ℝ) = (3 : ℝ) ^ g.primeFactors.card := by
          push_cast; ring
        rw [← this]; linarith
      have e4 : 8 * (5 : ℝ) + 4 * (M * N ^ ε) + 6 ≤ (46 + 4 * M) * N ^ ε := by nlinarith
      have e5 : (L ^ 3 / A ^ 4) * sampleSum N Q A α η b g ≤ K0 * N ^ (-δ) := by
        have : (L ^ 3 / A ^ 4) * (K0 * (A ^ 4 / L ^ 3) * N ^ (-δ)) = K0 * N ^ (-δ) := by
          field_simp
        rw [← this]
        exact mul_le_mul_of_nonneg_left hsamp' (by positivity)
      have hS' : ∑ ω ∈ shiftSamples g (pvSet g S) bezU bezW, shiftWeight g P bezU bezW ω *
            ∑ x ∈ unitsZ (Spec.dy A) (g * ω.1.1), ∑ x' ∈ unitsZ (Spec.dy A) (g * ω.1.1),
              ‖b8T (unitsZ (Spec.dy A) (g * ω.1.2)) (fun _ => (1 : ℝ))
                (kerB8 V0 B α b g bezU bezW ω) x x'‖ ^ 2 = sampleSum N Q A α η b g := rfl
      rw [hS']
      have hNe : N ^ ε * N ^ ε * N ^ ε * N ^ (-δ) = N ^ (3 * ε - δ) := by
        rw [← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; ring_nf
      calc 4 * (((pvSet g S).card : ℝ) / P ^ 2) ^ 2 * (2 * 3 ^ g.primeFactors.card)
            * (((psSet g S).card : ℝ) / P) * (8 * 5 + 4 * (M * N ^ ε) + 6) * (L ^ 3 / A ^ 4)
            * sampleSum N Q A α η b g
          = 4 * (((pvSet g S).card : ℝ) / P ^ 2) ^ 2 * (2 * 3 ^ g.primeFactors.card)
            * (((psSet g S).card : ℝ) / P) * (8 * 5 + 4 * (M * N ^ ε) + 6)
            * ((L ^ 3 / A ^ 4) * sampleSum N Q A α η b g) := by ring
        _ ≤ 4 * 9 ^ 2 * (2 * (M * N ^ ε) ^ 2) * 3 * ((46 + 4 * M) * N ^ ε) * (K0 * N ^ (-δ)) := by
            gcongr
        _ = C1 * (N ^ ε * N ^ ε * N ^ ε * N ^ (-δ)) := by rw [hC1]; ring
        _ = Y := by rw [hNe]
    -- the fourth root
    set r := ((1 / P ^ 2) * ∑ pv ∈ pvSet g S, ‖Gpair N A α c b (g * pv.1) (g * pv.2)‖) / (A ^ 2 / L)
      with hr
    have hr0 : 0 ≤ r := by
      rw [hr]
      have : 0 ≤ ∑ pv ∈ pvSet g S, ‖Gpair N A α c b (g * pv.1) (g * pv.2)‖ :=
        sum_nonneg fun _ _ => norm_nonneg _
      positivity
    have hroot : r ≤ Y ^ ((1 : ℝ) / 4) := by
      have h1 : (r ^ 4) ^ ((1 : ℝ) / 4) = r := by
        rw [show ((1 : ℝ) / 4) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast hr0 (by norm_num)
      rw [← h1]
      exact Real.rpow_le_rpow (by positivity) hbound (by norm_num)
    have hY : Y ^ ((1 : ℝ) / 4) ≤ Klarge * N ^ (-(δ / 8)) := by
      rw [hYdef, Real.mul_rpow hC10 (by positivity), ← Real.rpow_mul hN0.le]
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 ?_) (by positivity)
      linarith
    have hsum_eq : ∑ pv ∈ pvSet g S, ‖Gpair N A α c b (g * pv.1) (g * pv.2)‖
        = (A * N / g) * r := by
      rw [hr, hPdef, hLdef]
      field_simp
    rw [hsum_eq]
    have hAN0 : 0 ≤ A * N / g := by positivity
    calc A * N / g * r ≤ A * N / g * (Klarge * N ^ (-(δ / 8))) :=
          mul_le_mul_of_nonneg_left (hroot.trans hY) hAN0
      _ ≤ A * N / g * (max Klarge Ksmall * N ^ (-(δ / 8))) := by
          gcongr; exact le_max_left _ _
      _ = max Klarge Ksmall * (A * N / g) * N ^ (-(δ / 8)) := by ring

end B17C

end DigitSums.H1.RedM

#print axioms DigitSums.H1.RedM.B17C.core_of_sample
