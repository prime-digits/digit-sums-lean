import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.PrimesAssembly
import DigitSums.H4.SingleLinear

open Finset

namespace H4
namespace PA

/-- abstract single estimate at one fixed degree `D`, for the given `u₀` -/
def SED (Φ : ℕ → ℝ) (D : ℕ) (u : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (X : ℝ) ^ u →
    ∀ a a' : ℕ, X ≤ a → a' ≤ 2 * X → ∀ R : Polynomial ℝ, R.natDegree ≤ D →
      ‖∑ x ∈ Ico a a', Spec.e (Φ (k * x) + R.eval (x : ℝ))‖ ≤ C * (X : ℝ) ^ (1 - c)

set_option maxHeartbeats 2000000 in
theorem goal_of_dec_D (Φ : ℕ → ℝ) (D : ℕ) (u₀ : ℝ) (hu₀ : 0 < u₀) (hS : SED Φ D u₀)
    (hP : ∀ u : ℝ, 0 < u → PE Φ u) (W : ℕ → ℂ) (hW : HasDec W) :
    Goal Φ W D := by
  obtain ⟨c₁₀, hc₁₀, C₁₀, X₁, H1₀⟩ := hS
  set c₁ := min c₁₀ (1 / 2) with hc₁def
  set C₁ := max C₁₀ 0 with hC₁def
  have hc₁0 : 0 < c₁ := lt_min hc₁₀ (by norm_num)
  have hc₁h : c₁ ≤ 1 / 2 := min_le_right _ _
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have H1 : SEdata Φ u₀ c₁ C₁ X₁ D := by
    intro X hX k hk hku a a' ha ha' R hR
    have h := H1₀ X hX k hk hku a a' ha ha' R hR
    have hX1 : 1 ≤ X := by
      by_contra hX0; push_neg at hX0
      have : X = 0 := by omega
      subst this
      rw [Nat.cast_zero, Real.zero_rpow hu₀.ne'] at hku
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    refine h.trans ?_
    calc C₁₀ * (X : ℝ) ^ (1 - c₁₀) ≤ C₁ * (X : ℝ) ^ (1 - c₁₀) := by
          gcongr; exact le_max_left _ _
      _ ≤ C₁ * (X : ℝ) ^ (1 - c₁) := by
          gcongr
          · exact_mod_cast hX1
          · exact min_le_left _ _
  set θ := min u₀ c₁ / 100 with hθdef
  have hθ : 0 < θ := by positivity
  have hθu : θ ≤ u₀ / 100 := by rw [hθdef]; gcongr; exact min_le_left _ _
  have hθc : θ ≤ c₁ / 100 := by rw [hθdef]; gcongr; exact min_le_right _ _
  have hθ1 : θ ≤ 1 / 200 := by linarith
  set u' := θ / 4 with hu'def
  obtain ⟨c₂₀, hc₂₀, C₂₀, X₂, H2₀⟩ := hP u' (by positivity) D
  set c₂ := min c₂₀ (1 / 2) with hc₂def
  set C₂ := max C₂₀ 0 with hC₂def
  have hc₂0 : 0 < c₂ := lt_min hc₂₀ (by norm_num)
  have hc₂h : c₂ ≤ 1 / 2 := min_le_right _ _
  have hC₂ : 0 ≤ C₂ := le_max_right _ _
  have H2 : PEdata Φ u' c₂ C₂ X₂ D := by
    intro X hX K hKu hKX a a' haa R hR
    rcases Nat.eq_zero_or_pos X with h0 | hX1
    · subst h0
      have : K = 0 := by omega
      subst this
      simp
    · refine (H2₀ X hX K hKu hKX a a' haa R hR).trans ?_
      have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
      calc C₂₀ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂₀) ≤ C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂₀) := by
            gcongr; exact le_max_left _ _
        _ ≤ C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂) := by
            gcongr
            · exact min_le_left _ _
  set ε := c₂ / 32 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨Cε₀, N₁, hdec⟩ := hW θ hθ (by linarith) ε hε
  set Cε := max Cε₀ 0 with hCεdef
  have hCε : 0 ≤ Cε := le_max_right _ _
  obtain ⟨CL, hCL, hlogc⟩ := log_count (c₂ / 32) (by positivity) (by linarith)
  obtain ⟨Na, hNa⟩ := eventually_rpow_ge ((1 : ℝ) / 2) (by norm_num) (X₁ : ℝ)
  obtain ⟨Nb, hNb⟩ := eventually_rpow_ge ((1 : ℝ) / 2) (by norm_num) (2 * (X₂ : ℝ))
  obtain ⟨Nc, hNc⟩ := eventually_rpow_ge (3 * θ / 4) (by positivity) 4
  set c := min (c₁ / 2) (min (c₂ / 16) (θ / 2)) with hcdef
  have hc0 : 0 < c := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hcc₁ : c ≤ c₁ / 2 := min_le_left _ _
  have hcc₂ : c ≤ c₂ / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hcθ : c ≤ θ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc0, 3 * C₁ * (1 + 2 / θ) + CL * (4 * Cε ^ 2 * Real.sqrt C₂) + Cε,
    max (max N₁ 2) (max Na (max Nb Nc)), fun N hN a a' ha ha' R hR => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNa' := hNa N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hNb' := hNb N (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hN)
  have hNc' := hNc N (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hN)
  have hNn : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hNn
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨T₁, T₂, α, β, E, hTs, hTb, h0, hb, hE, hid⟩ := hdec N hN1
  -- split the sum
  set ph : ℕ → ℂ := fun n => Spec.e (Φ n + R.eval (n : ℝ)) with hph
  have hsplit : ∑ n ∈ Ico a a', W n * Spec.e (Φ n + R.eval (n : ℝ))
      = ∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal, T₁ p.1 * (((fun _ : ℕ => (1 : ℝ)) p.2 : ℝ) : ℂ)) * ph n
        + ∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal,
            T₂ p.1 * (((fun x : ℕ => Real.log (x : ℝ)) p.2 : ℝ) : ℂ)) * ph n
        + ∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal, α p.1 * β p.2) * ph n
        + ∑ n ∈ Ico a a', E n * ph n := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [mem_Ico] at hn
    rw [hid n (by omega) (by omega), Finset.sum_add_distrib]
    simp only [hph, Complex.ofReal_one, mul_one]
    ring
  rw [hsplit]
  -- Type I pieces
  have hS1 := typeI_part Φ u₀ c₁ C₁ θ X₁ D H1 hC₁ hc₁h hu₀ hθ hθu hθ1 N hNn hNa' T₁
    (fun k hk => hTs k (Or.inl hk)) (fun k => (hTb k).1) (fun _ => (1 : ℝ)) monotone_const 1
    zero_le_one (fun x _ => by simp) a a' ha ha' R hR
  have hlog2N : Real.log (2 * N) ≤ 2 * (N : ℝ) ^ θ / θ := by
    calc Real.log (2 * N) ≤ (2 * (N : ℝ)) ^ θ / θ := Real.log_le_rpow_div (by positivity) hθ
      _ ≤ 2 * (N : ℝ) ^ θ / θ := by
          gcongr
          rw [Real.mul_rpow (by norm_num) hNpos.le]
          have : (2 : ℝ) ^ θ ≤ 2 := by
            calc (2 : ℝ) ^ θ ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2 := by simp
          gcongr
  have hS2 := typeI_part Φ u₀ c₁ C₁ θ X₁ D H1 hC₁ hc₁h hu₀ hθ hθu hθ1 N hNn hNa' T₂
    (fun k hk => hTs k (Or.inr hk)) (fun k => (hTb k).2) (fun x : ℕ => Real.log (x : ℝ))
    log_monotone (Real.log (2 * N)) (Real.log_nonneg (by linarith))
    (fun x hx => by
      rw [abs_of_nonneg (Real.log_natCast_nonneg x)]
      have := log_monotone hx
      simpa using this) a a' ha ha' R hR
  -- Type II piece
  have hα0 : α 0 = 0 := (h0 0 (by simp; positivity)).1
  have hβ0 : β 0 = 0 := (h0 0 (by simp; positivity)).2
  set A := Cε * (N : ℝ) ^ ε with hAdef
  have hA : 0 ≤ A := by positivity
  have hb' : ∀ x : ℕ, x ≤ 4 * N → ‖α x‖ ≤ A ∧ ‖β x‖ ≤ A := by
    intro x hx
    have := hb x hx
    have hm : Cε₀ * (N : ℝ) ^ ε ≤ A := by
      rw [hAdef]; gcongr; exact le_max_left _ _
    exact ⟨this.1.trans hm, this.2.trans hm⟩
  have hNX : ∀ X : ℕ, (N : ℝ) ≤ 4 * (X : ℝ) ^ 2 → X₂ ≤ X := by
    intro X hX
    have hsq : ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
    have h1 : ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 ≤ (2 * (X : ℝ)) ^ 2 := by
      rw [hsq]; nlinarith
    have h2 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * (X : ℝ) :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h1
    have : (X₂ : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have hNu : ∀ K X : ℕ, (N : ℝ) ^ θ < 2 * K → X < 2 * N → (X : ℝ) ^ u' ≤ K := by
    intro K X hK hX
    have hXr : (X : ℝ) ≤ 2 * N := by exact_mod_cast hX.le
    have h1 : (X : ℝ) ^ u' ≤ (2 * (N : ℝ)) ^ u' :=
      Real.rpow_le_rpow (by positivity) hXr (by positivity)
    have h2 : (2 * (N : ℝ)) ^ u' ≤ 2 * (N : ℝ) ^ (θ / 4) := by
      rw [Real.mul_rpow (by norm_num) hNpos.le]
      have : (2 : ℝ) ^ u' ≤ 2 := by
        calc (2 : ℝ) ^ u' ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hu'def]; linarith)
          _ = 2 := by simp
      gcongr
    have h3 : (N : ℝ) ^ θ = (N : ℝ) ^ (θ / 4) * (N : ℝ) ^ (3 * θ / 4) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    have h4 : 4 * (N : ℝ) ^ (θ / 4) ≤ (N : ℝ) ^ θ := by
      rw [h3]; have : 0 ≤ (N : ℝ) ^ (θ / 4) := by positivity
      nlinarith
    linarith
  have hS3 := typeII_total Φ α β hα0 hβ0 N a a' (by omega) ha' R
    (4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4))
    (fun i j => box_bound Φ u' c₂ C₂ X₂ D H2 hC₂ hc₂0 (by linarith) θ N α β A hA h0 hb' hNX hNu
      a a' ha ha' R hR (2 ^ i) (2 ^ j) (Nat.one_le_two_pow) (Nat.one_le_two_pow))
  -- error piece
  have hS4 : ‖∑ n ∈ Ico a a', E n * ph n‖ ≤ Cε * (N : ℝ) ^ (1 - θ / 2) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ n ∈ Ico a a', ‖E n * ph n‖ = ‖E n‖ := by
      intro n _; rw [norm_mul, hph]; simp [e_norm]
    rw [Finset.sum_congr rfl this]
    refine (hE a a' ha ha').trans ?_
    gcongr; exact le_max_left _ _
  -- combine
  have hpowc₁ : (N : ℝ) ^ (1 - c₁ + 12 * θ) ≤ (N : ℝ) ^ (1 - c) :=
    rpow_mono_exp N hNn (by linarith)
  have hpowc₁' : (N : ℝ) ^ θ * (N : ℝ) ^ (1 - c₁ + 12 * θ) ≤ (N : ℝ) ^ (1 - c) := by
    rw [← Real.rpow_add hNpos]; exact rpow_mono_exp N hNn (by linarith)
  have hL := hlogc N hNn
  have hII : (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * (4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4))
      ≤ CL * (4 * Cε ^ 2 * Real.sqrt C₂) * (N : ℝ) ^ (1 - c) := by
    have e1 : A ^ 2 = Cε ^ 2 * (N : ℝ) ^ (2 * ε) := by
      rw [hAdef, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ε), ← Real.rpow_mul hNpos.le]
      push_cast; ring_nf
    have e2 : (N : ℝ) ^ (2 * (c₂ / 32)) * ((N : ℝ) ^ (2 * ε) * (N : ℝ) ^ (1 - c₂ / 4))
        = (N : ℝ) ^ (1 - c₂ / 8) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, hεdef]; ring_nf
    have h5 : (N : ℝ) ^ (1 - c₂ / 8) ≤ (N : ℝ) ^ (1 - c) := rpow_mono_exp N hNn (by linarith)
    have h6 : 0 ≤ 4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4) := by positivity
    calc (((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * (4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4))
        ≤ CL * (N : ℝ) ^ (2 * (c₂ / 32)) * (4 * A ^ 2 * Real.sqrt C₂ * (N : ℝ) ^ (1 - c₂ / 4)) :=
          mul_le_mul_of_nonneg_right hL h6
      _ = CL * (4 * Cε ^ 2 * Real.sqrt C₂) *
            ((N : ℝ) ^ (2 * (c₂ / 32)) * ((N : ℝ) ^ (2 * ε) * (N : ℝ) ^ (1 - c₂ / 4))) := by
          rw [e1]; ring
      _ = CL * (4 * Cε ^ 2 * Real.sqrt C₂) * (N : ℝ) ^ (1 - c₂ / 8) := by rw [e2]
      _ ≤ CL * (4 * Cε ^ 2 * Real.sqrt C₂) * (N : ℝ) ^ (1 - c) := by gcongr
  have hIV : Cε * (N : ℝ) ^ (1 - θ / 2) ≤ Cε * (N : ℝ) ^ (1 - c) := by
    exact mul_le_mul_of_nonneg_left (rpow_mono_exp N hNn (by linarith)) hCε
  have hI : 3 * 1 * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ)
      + 3 * Real.log (2 * N) * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ)
      ≤ 3 * C₁ * (1 + 2 / θ) * (N : ℝ) ^ (1 - c) := by
    have h7 : 3 * Real.log (2 * N) * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ)
        ≤ 3 * (2 * (N : ℝ) ^ θ / θ) * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ) := by gcongr
    have h8 : 3 * (2 * (N : ℝ) ^ θ / θ) * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ)
        = 3 * C₁ * (2 / θ) * ((N : ℝ) ^ θ * (N : ℝ) ^ (1 - c₁ + 12 * θ)) := by ring
    have h9 : 3 * C₁ * (2 / θ) * ((N : ℝ) ^ θ * (N : ℝ) ^ (1 - c₁ + 12 * θ))
        ≤ 3 * C₁ * (2 / θ) * (N : ℝ) ^ (1 - c) := by gcongr
    have h10 : 3 * 1 * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ) ≤ 3 * C₁ * (N : ℝ) ^ (1 - c) := by
      have : 3 * 1 * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ) = 3 * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ) := by ring
      rw [this]; gcongr
    have h11 := (h7.trans (le_of_eq h8)).trans h9
    have e : 3 * C₁ * (1 + 2 / θ) * (N : ℝ) ^ (1 - c)
        = 3 * C₁ * (N : ℝ) ^ (1 - c) + 3 * C₁ * (2 / θ) * (N : ℝ) ^ (1 - c) := by ring
    linarith
  calc ‖_ + _ + _ + _‖
      ≤ ‖∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal, T₁ p.1 * (((fun _ : ℕ => (1 : ℝ)) p.2 : ℝ) : ℂ)) * ph n‖
        + ‖∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal,
            T₂ p.1 * (((fun x : ℕ => Real.log (x : ℝ)) p.2 : ℝ) : ℂ)) * ph n‖
        + ‖∑ n ∈ Ico a a', (∑ p ∈ n.divisorsAntidiagonal, α p.1 * β p.2) * ph n‖
        + ‖∑ n ∈ Ico a a', E n * ph n‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 3 * 1 * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ)
        + 3 * Real.log (2 * N) * C₁ * (N : ℝ) ^ (1 - c₁ + 12 * θ)
        + CL * (4 * Cε ^ 2 * Real.sqrt C₂) * (N : ℝ) ^ (1 - c)
        + Cε * (N : ℝ) ^ (1 - c) := by
        exact add_le_add (add_le_add (add_le_add hS1 hS2) (hS3.trans hII)) (hS4.trans hIV)
    _ ≤ (3 * C₁ * (1 + 2 / θ) + CL * (4 * Cε ^ 2 * Real.sqrt C₂) + Cε) * (N : ℝ) ^ (1 - c) := by
        rw [add_mul, add_mul]; linarith [hI]

theorem goal_one_D (Φ : ℕ → ℝ) (D : ℕ) (u₀ : ℝ) (hu₀ : 0 < u₀) (hS : SED Φ D u₀) :
    Goal Φ (fun _ => 1) D := by
  obtain ⟨c, hc, C, X₀, h⟩ := hS
  refine ⟨c, hc, C, max X₀ 1, fun N hN a a' ha ha' R hR => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have h1 : ((1 : ℕ) : ℝ) ≤ (N : ℝ) ^ u₀ := by
    simpa using Real.one_le_rpow (by exact_mod_cast hN1) hu₀.le
  have := h N (le_trans (le_max_left _ _) hN) 1 le_rfl h1 a a' ha ha' R hR
  simpa using this


end PA

/-- the faithful quantifier order of PR: `R` has a fixed degree `D`, and the single-case
exponent `u₀` may depend on `D` ("the constants ... can first be chosen for the single case
..., then u chosen small enough"). -/
theorem primes_of_single_pair_D (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (D : ℕ)
    (hS : ∃ u₀ : ℝ, 0 < u₀ ∧ SingleEstD b P γ u₀ D) (hP : ∀ u : ℝ, 0 < u → PairEst b P γ u)
    (w : Spec.Weight) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : Polynomial ℝ, R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', (w.f n : ℂ) * Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) := by
  obtain ⟨u₀, hu₀, hS0⟩ := hS
  set Φ : ℕ → ℝ := fun n => γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) with hΦ
  have hS' : PA.SED Φ D u₀ := hS0
  have hP' : ∀ u : ℝ, 0 < u → PA.PE Φ u := hP
  have key : PA.Goal Φ (fun n => (w.f n : ℂ)) D := by
    cases w with
    | one =>
      have := PA.goal_one_D Φ D u₀ hu₀ hS'
      simpa [PA.Goal, Spec.Weight.f] using this
    | vonMangoldt =>
      exact PA.goal_of_dec_D Φ D u₀ hu₀ hS' hP' _ PA.dec_vonMangoldt
    | primeInd =>
      exact PA.goal_primeInd Φ D (PA.goal_of_dec_D Φ D u₀ hu₀ hS' hP' _ PA.dec_vonMangoldt)
    | moebius =>
      exact PA.goal_of_dec_D Φ D u₀ hu₀ hS' hP' _ PA.dec_moebius
    | liouville =>
      exact PA.goal_of_dec_D Φ D u₀ hu₀ hS' hP' _ PA.dec_liouville
  exact key

end H4
