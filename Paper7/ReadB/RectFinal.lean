/-
  ReadB/RectFinal.lean — **thm:rect** (`RectStatement`), and with it thm:main and cor:readb.
-/
import Mathlib
import ReadB.RectParams
import ReadB.Final

open Finset Real

namespace ReadB

set_option maxHeartbeats 16000000 in
/-- **thm:rect.** -/
theorem rect_proved : RectStatement := by
  intro L hL
  have hL0 : 0 < L := by linarith
  -- δ = 1/Dδ
  obtain ⟨Dδ, hDδ⟩ : ∃ Dδ : ℕ, Dδ = 18000 * ⌈L⌉₊ := ⟨_, rfl⟩
  have hLc : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
  have hDδr : 18000 * L ≤ (Dδ : ℝ) := by rw [hDδ]; push_cast; linarith
  have hDδ2 : 2 ≤ Dδ := by
    have : (2 : ℝ) ≤ Dδ := by linarith
    exact_mod_cast this
  have hDδ0 : (0 : ℝ) < Dδ := by linarith
  obtain ⟨hxδ0, hxδ1, hδh⟩ := const_delta hL hDδr
  -- z_a, K₀, M
  obtain ⟨za, hza⟩ : ∃ za : ℝ, za = Real.log Dδ - Real.log ((Dδ - 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hDm1 : (0 : ℝ) < ((Dδ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < Dδ - 1 by omega)
  have hza0 : 0 < za := by
    have h2 : ((Dδ - 1 : ℕ) : ℝ) < Dδ := by exact_mod_cast (show Dδ - 1 < Dδ by omega)
    have := Real.log_lt_log hDm1 h2; rw [hza]; linarith
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = Real.exp 1 + 4 * Real.sqrt 8 / (Real.exp 1 * za) := ⟨_, rfl⟩
  have hKz : 0 ≤ 4 * Real.sqrt 8 / (Real.exp 1 * za) := by positivity
  have hKe : Real.exp 1 ≤ K₀ := by rw [hK₀]; linarith
  have hK₀0 : 0 ≤ K₀ := le_trans (Real.exp_pos 1).le hKe
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (Real.log (2 * (2 * (K₀ + 1))) + 6) / za ^ 24 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    have : 0 ≤ Real.log (2 * (2 * (K₀ + 1))) := Real.log_nonneg (by linarith)
    rw [hM]; positivity
  -- γ = 1/Q⁴
  have hCpos : 0 ≤ 384 * (3 * M + 3) * (5 ^ 32 * (Nat.factorial 32 : ℝ)) := by positivity
  obtain ⟨G, hG⟩ := exists_nat_gt
    (384 * (3 * M + 3) * (5 ^ 32 * (Nat.factorial 32 : ℝ)) + 1044 * L + 8)
  have hG1r : (1 : ℝ) ≤ G := by linarith
  have hG1 : 1 ≤ G := by exact_mod_cast hG1r
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = Dδ * G := ⟨_, rfl⟩
  have hQr : (Q : ℝ) = Dδ * G := by rw [hQ]; push_cast; ring
  have hGQ : (G : ℝ) ≤ Q := by rw [hQr]; nlinarith
  have hDQ : (Dδ : ℝ) ≤ Q := by rw [hQr]; nlinarith
  have hQK1 : 384 * (3 * M + 3) * (5 ^ 32 * (Nat.factorial 32 : ℝ)) ≤ Q := by linarith
  have hQK2 : 1044 * L ≤ Q := by linarith
  have hQ8 : (8 : ℝ) ≤ Q := by linarith
  have hQ1 : (1 : ℝ) ≤ Q := by linarith
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hlQ : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le hQ0]; have := Real.exp_one_lt_d9; linarith
  have hQ4 : (Q : ℝ) ≤ (Q : ℝ) ^ 4 := by
    calc (Q : ℝ) = (Q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Q : ℝ) ^ 4 := pow_le_pow_right₀ hQ1 (by norm_num)
  have hQ24 : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 4 := pow_le_pow_right₀ hQ1 (by norm_num)
  have hQ2 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := one_le_pow₀ hQ1
  -- r, α, ω
  have hP0 : 0 ≤ (1 + 4 * Real.log Q) ^ 32 := by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min 1 ((K₀ + 1) * Real.exp (-(M * (1 + 4 * Real.log Q) ^ 32))) :=
    ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact lt_of_lt_of_le (Real.exp_pos _) (r_ge hK₀0 hM0 hP0)
  have hr1 : r ≤ 1 := by rw [hr]; exact min_le_left _ _
  have hr3 : r ^ 3 ≤ 1 := pow_le_one₀ hr0.le hr1
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = r ^ 3 / (Q : ℝ) ^ 4 := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = r ^ 3 / (Q : ℝ) ^ 2 := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  have hω0 : 0 < ω := by rw [hω]; positivity
  have hαω : α ≤ ω := by
    rw [hα, hω]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hQ24
  have hω1 : ω ≤ 1 := by
    rw [hω, div_le_one (by positivity)]; linarith
  have hα1 : α ≤ 1 := hαω.trans hω1
  have hα8 : α ≤ 1 / 8 := by
    rw [hα, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  -- k = Q⁴ T
  obtain ⟨T, hT⟩ := exists_nat_gt (2 * (3 + 8 * (M * (1 + 4 * Real.log Q) ^ 32) / za) + 2 / za + 2)
  have hTpos : (0 : ℝ) ≤ 2 * (3 + 8 * (M * (1 + 4 * Real.log Q) ^ 32) / za) + 2 / za := by
    positivity
  have hT1r : (1 : ℝ) ≤ T := by linarith
  have hT1 : 1 ≤ T := by exact_mod_cast hT1r
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ, N1 = Dδ ^ 3 * G ^ 4 * T := ⟨_, rfl⟩
  have hN1pos : 0 < N1 := by rw [hN1]; positivity
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = Dδ * N1 := ⟨_, rfl⟩
  obtain ⟨ka, hka⟩ : ∃ ka : ℕ, ka = (Dδ - 1) * N1 := ⟨_, rfl⟩
  have hkr : (k : ℝ) = (Q : ℝ) ^ 4 * T := by rw [hk, hN1, hQr]; push_cast; ring
  have hkar : (ka : ℝ) = ((Dδ - 1 : ℕ) : ℝ) * N1 := by rw [hka]; push_cast; ring
  have hN1r : (0 : ℝ) < N1 := by exact_mod_cast hN1pos
  have hkpos : (0 : ℝ) < k := by rw [hkr]; positivity
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by rw [hkr]; nlinarith [one_le_pow₀ hQ1 (n := 4)]
    exact_mod_cast this
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) ≤ k := by rw [hkr]; nlinarith [one_le_pow₀ hQ1 (n := 4)]
    exact_mod_cast this
  have hkka : k - ka = N1 := by
    have h1 : ka = Dδ * N1 - N1 := by rw [hka, Nat.sub_one_mul]
    have h2 : N1 ≤ Dδ * N1 := Nat.le_mul_of_pos_left _ (by omega)
    rw [hk, h1]; generalize Dδ * N1 = X at h2 ⊢; omega
  have hak : ka ≤ k := by rw [hk, hka]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hba : T < ka := by
    have a1 : (1 : ℝ) ≤ ((Dδ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ Dδ - 1 by omega)
    have a2 : (8 : ℝ) ≤ (Dδ : ℝ) ^ 3 := by
      have h2 : (2 : ℝ) ≤ Dδ := by exact_mod_cast hDδ2
      have := pow_le_pow_left₀ (by norm_num) h2 3
      norm_num at this; linarith
    have a3 : (1 : ℝ) ≤ (G : ℝ) ^ 4 := one_le_pow₀ hG1r
    have : (T : ℝ) < ka := by
      rw [hkar, hN1]; push_cast
      calc (T : ℝ) < 1 * (8 * 1 * T) := by linarith
        _ ≤ ((Dδ - 1 : ℕ) : ℝ) * ((Dδ : ℝ) ^ 3 * (G : ℝ) ^ 4 * T) := by gcongr
    exact_mod_cast this
  have hzaeq : Real.log k - Real.log ka = za := by
    rw [hza, show (k : ℝ) = Dδ * N1 by rw [hk]; push_cast; ring, hkar,
      Real.log_mul hDδ0.ne' hN1r.ne', Real.log_mul hDm1.ne' hN1r.ne']
    ring
  have hzbeq : Real.log k - Real.log T = 4 * Real.log Q := by
    rw [hkr, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
  -- tail parameters
  obtain ⟨σ, η, εT, hσ, hση, hη, hεT0, herr, hεT1, hεT2⟩ :=
    tail_params hk1 hr0 hr1 hα0 hα1 hω0 hω1
  -- ε₁
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = r * α / 2600 := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
  have hlog2 := log_two_gt
  have hε₁a : ε₁ ≤ ω / 128 := by
    rw [hε₁]
    have : r * α ≤ ω := by nlinarith
    linarith
  have hε₁b : ε₁ ≤ α * Real.log 2 / 16 := by
    rw [hε₁]
    have : r * α ≤ α := by nlinarith
    nlinarith
  have hε₁c : 100 * ε₁ ≤ r / 26 := by
    rw [hε₁]; have : r * α ≤ r := by nlinarith
    linarith
  -- the three eq:gamma conditions
  have hK1 : 3 * α * Real.log 2 + binEntropy (3 * α) + ε₁ ≤ ω / 64 := by
    have h := const_K1 hM0 hK₀0 hQ1 hlQ hQK1
    simp only at h
    rw [← hr, ← hα, ← hω] at h
    linarith
  have hK2 : 3 * ω * binEntropy (3 * (L / (Q : ℝ) ^ 4)) + ε₁ ≤ α * Real.log 2 / 8 := by
    have h := const_K2 hL hQ1 hQK2 hr0
    rw [← hα, ← hω] at h
    linarith
  have hK3 : α / 2 + 3 * ω / 2 ≤ r ^ 2 / 32 := by
    have h := const_K3 hQ8 hr0 hr1
    rw [← hα, ← hω] at h
    exact h
  -- m thresholds
  have hxγ0 : 0 < L / (Q : ℝ) ^ 4 := by positivity
  have hxδpos : 0 < L / (Dδ : ℝ) := by positivity
  obtain ⟨M₀, hM₀, hmc⟩ := m_thresholds hr0 hr1 hα0 hω0 hxδpos hxγ0
  -- c, n₀
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 2 ^ k * Real.log 2 / εT := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ε₁ * Real.exp (-Λ) / 4 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  refine ⟨k, hk2, c, hc0,
    ⌈(32 * k * Real.exp Λ / ε₁) ^ 2 + 4 * (M₀ + 1 + 2 / ε₁) * Real.exp Λ⌉₊ + 1, ?_⟩
  intro n hn F hF hcard
  have hn1 : 1 ≤ n := by omega
  have hn' : (32 * k * Real.exp Λ / ε₁) ^ 2 + 4 * (M₀ + 1 + 2 / ε₁) * Real.exp Λ ≤ n := by
    have h1 := Nat.le_ceil ((32 * k * Real.exp Λ / ε₁) ^ 2 + 4 * (M₀ + 1 + 2 / ε₁) * Real.exp Λ)
    have h2 : ((⌈(32 * k * Real.exp Λ / ε₁) ^ 2 + 4 * (M₀ + 1 + 2 / ε₁) * Real.exp Λ⌉₊ : ℕ) : ℝ)
        ≤ n := by exact_mod_cast (show ⌈(32 * k * Real.exp Λ / ε₁) ^ 2
          + 4 * (M₀ + 1 + 2 / ε₁) * Real.exp Λ⌉₊ ≤ n by omega)
    linarith
  -- the remaining hypotheses of rect_n
  have hxδe : ((k - ka : ℕ) : ℝ) * L = L / Dδ * k := by
    rw [hkka, show (k : ℝ) = Dδ * N1 by rw [hk]; push_cast; ring]; field_simp
  have hxγe : (T : ℝ) * L = L / (Q : ℝ) ^ 4 * k := by rw [hkr]; field_simp
  have hxγδ : L / (Q : ℝ) ^ 4 ≤ L / Dδ :=
    div_le_div_of_nonneg_left hL0.le hDδ0 (hDQ.trans hQ4)
  have hK : 4 * Real.sqrt 8 / (Real.exp 1 * (Real.log k - Real.log ka)) ≤ K₀ := by
    rw [hzaeq, hK₀]; linarith [Real.exp_pos 1]
  have hk1' : (3 + 8 * ((Real.log (2 * (2 * (K₀ + 1))) + 6) / (Real.log k - Real.log ka) ^ 24
      * (1 + (Real.log k - Real.log T)) ^ 32) / (Real.log k - Real.log ka)) / T < 1 / 2 := by
    rw [hzaeq, hzbeq, ← hM, div_lt_iff₀ (by linarith)]
    have : 0 ≤ 2 / za := by positivity
    linarith
  have hk2' : 1 / (T : ℝ) ≤ (Real.log k - Real.log ka) / 2 := by
    rw [hzaeq, div_le_iff₀ (by linarith)]
    have h1 : 2 / za < T := by
      have : 0 ≤ 2 * (3 + 8 * (M * (1 + 4 * Real.log Q) ^ 32) / za) := by positivity
      linarith
    rw [div_lt_iff₀ hza0] at h1
    nlinarith
  have hr' : r ≤ (K₀ + 1) * Real.exp (-((Real.log (2 * (2 * (K₀ + 1))) + 6)
      / (Real.log k - Real.log ka) ^ 24 * (1 + (Real.log k - Real.log T)) ^ 32)) := by
    rw [hzaeq, hzbeq, ← hM, hr]; exact min_le_right _ _
  exact rect_n (L := L) hT1 hba hak hxδe hxγe hxγδ hxγ0.le hxδ1 hδh hKe hK hσ hση hη herr hk1'
    hk2' hr0 hr1 hr' hα0 hω0 hω1 (by linarith) hε₁0 hεT0 hK1 hK2 hK3 hεT1 hεT2 hε₁c hM₀ hmc
    hΛ hc hn1 hn' F hF hcard

/-- **thm:main and cor:readb for the explicit language 𝒫, unconditionally.** -/
theorem main_and_readb : MainStatement InP ∧ ReadBStatement InP :=
  main_and_readb_of_rect rect_proved

/-- **thm:density** (branching-program half). -/
theorem density_proved : DensityStatementBP := density_of_rect rect_proved

/-- All four targets of lane P7. -/
theorem p7_targets : P7Targets :=
  ⟨main_and_readb.1, main_and_readb.2, rect_proved, density_proved⟩

end ReadB
