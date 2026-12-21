import DigitSums.H4P.SpecD5.LMS_Carry
import DigitSums.H4P.HL.UR.CubeBox.IntMCQD2_Q12275

/-!
# N3.4 `lem:supdecay` (Paper 4, App. `app:lms`)

For `b ≥ 2` and `(b-1)γ ∉ ℤ` there are `κ, C > 0` with
`‖∏_{i=i₀}^{i₀+k-1} φ_b(γ - b^i x)‖ ≤ C b^{-κ k}` for all `i₀, k, x`.

Proof: `φ(θ) := |φ_b(γ-θ)|` is continuous, `1`-periodic, `≤ 1`, and `= 1` iff `γ-θ ∈ ℤ`
(`Q12275.phi_*`). Two consecutive factors `φ(θ), φ(bθ)` cannot both be `1`
(else `(1-b)γ ∈ ℤ`), so `G(θ) = φ(θ)φ(bθ) < 1` on the compact `[0,1]`, hence `G ≤ ρ < 1`
(compactness); pair up consecutive factors.
-/

open Finset

namespace H4P.SpecD5.LMS

open H4P.SpecHL H4P.SpecD5
open H4P.HL.UR.DC.IntMCQD2.Q12275 (phi phi_le_one phi_nonneg phi_periodic phi_eq_one_iff continuous_phi)

/-- `‖φ_b(γ-θ)‖ = Q12275.phi b γ θ`. -/
lemma norm_phiB (b : ℕ) (γ θ : ℝ) : ‖phiB b (γ - θ)‖ = phi b γ θ := by
  unfold phiB H4P.HL.UR.DC.IntMCQD2.Q12275.phi
  rw [one_div]
  rfl

/-- Pair bound: `φ(θ) φ(bθ) ≤ ρ < 1` uniformly in `θ`. -/
lemma pair_bound (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : NonRes b γ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ θ : ℝ, phi b γ θ * phi b γ ((b : ℝ) * θ) ≤ ρ := by
  set G : ℝ → ℝ := fun θ => phi b γ θ * phi b γ ((b : ℝ) * θ) with hG
  have hGc : Continuous G :=
    (continuous_phi b γ).mul ((continuous_phi b γ).comp (continuous_const.mul continuous_id))
  -- periodicity of `G`
  have hper : ∀ θ : ℝ, ∀ k : ℤ, G (θ + k) = G θ := by
    intro θ k
    simp only [hG]
    rw [phi_periodic]
    have : (b : ℝ) * (θ + k) = (b : ℝ) * θ + ((b * k : ℤ) : ℝ) := by push_cast; ring
    rw [this, phi_periodic]
  -- G < 1 everywhere
  have hlt : ∀ θ : ℝ, G θ < 1 := by
    intro θ
    by_contra hge
    push Not at hge
    have h1 := phi_le_one b hb γ θ
    have h2 := phi_le_one b hb γ ((b : ℝ) * θ)
    have h1' := phi_nonneg b γ θ
    have h2' := phi_nonneg b γ ((b : ℝ) * θ)
    have e1 : phi b γ θ = 1 := by simp only [hG] at hge; nlinarith
    have e2 : phi b γ ((b : ℝ) * θ) = 1 := by simp only [hG] at hge; nlinarith
    obtain ⟨n, hn⟩ := (phi_eq_one_iff b hb γ θ).1 e1
    obtain ⟨m, hm⟩ := (phi_eq_one_iff b hb γ _).1 e2
    refine hγ (b * n - m) ?_
    push_cast
    nlinarith
  -- max over [0,1]
  obtain ⟨θ₀, -, hθ₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one)
    hGc.continuousOn
  set ρ₀ := G θ₀ with hρ₀
  have hbound : ∀ θ : ℝ, G θ ≤ ρ₀ := by
    intro θ
    have : G (θ - ⌊θ⌋) = G θ := by
      have := hper (θ - ⌊θ⌋) ⌊θ⌋
      simpa using this.symm
    rw [← this]
    exact hθ₀ ⟨Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩
  refine ⟨max ρ₀ (1 / 2), by positivity, max_lt (hlt θ₀) (by norm_num), fun θ => ?_⟩
  exact (hbound θ).trans (le_max_left _ _)

/-- Even-length products: `∏_{i<2m} φ(b^i θ) ≤ ρ^m`. -/
lemma prod_pairs (b : ℕ) (_hb : 2 ≤ b) (γ : ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hG : ∀ θ : ℝ, phi b γ θ * phi b γ ((b : ℝ) * θ) ≤ ρ) :
    ∀ (m i₀ : ℕ) (x : ℝ),
      ∏ i ∈ Finset.Ico i₀ (i₀ + 2 * m), phi b γ ((b : ℝ) ^ i * x) ≤ ρ ^ m := by
  intro m
  induction m with
  | zero => intro i₀ x; simp
  | succ m ih =>
    intro i₀ x
    have hsplit : Finset.Ico i₀ (i₀ + 2 * (m + 1)) =
        Finset.Ico i₀ (i₀ + 2 * m) ∪ {i₀ + 2 * m, i₀ + 2 * m + 1} := by
      ext j; simp only [mem_Ico, mem_union, mem_insert, mem_singleton]; omega
    have hdisj : Disjoint (Finset.Ico i₀ (i₀ + 2 * m)) ({i₀ + 2 * m, i₀ + 2 * m + 1} : Finset ℕ) := by
      rw [Finset.disjoint_left]; intro j hj; simp only [mem_Ico, mem_insert, mem_singleton] at hj ⊢; omega
    rw [hsplit, Finset.prod_union hdisj, Finset.prod_pair (by omega), pow_succ]
    have hA := ih i₀ x
    have hB : phi b γ ((b : ℝ) ^ (i₀ + 2 * m) * x) * phi b γ ((b : ℝ) ^ (i₀ + 2 * m + 1) * x) ≤ ρ := by
      have := hG ((b : ℝ) ^ (i₀ + 2 * m) * x)
      have e : (b : ℝ) * ((b : ℝ) ^ (i₀ + 2 * m) * x) = (b : ℝ) ^ (i₀ + 2 * m + 1) * x := by ring
      rwa [e] at this
    have hprod_nn : 0 ≤ ∏ i ∈ Finset.Ico i₀ (i₀ + 2 * m), phi b γ ((b : ℝ) ^ i * x) :=
      Finset.prod_nonneg fun i _ => phi_nonneg b γ _
    calc _ ≤ ρ ^ m * ρ := mul_le_mul hA hB (mul_nonneg (phi_nonneg _ _ _) (phi_nonneg _ _ _))
          (pow_nonneg hρ.le _)
      _ = _ := by ring

/-- **N3.4 `lem:supdecay`.** -/
theorem supdecay (b : ℕ) (hb : 2 ≤ b) (γ : ℝ) (hγ : NonRes b γ) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (i₀ k : ℕ) (x : ℝ),
      ‖∏ i ∈ Finset.Ico i₀ (i₀ + k), phiB b (γ - (b : ℝ) ^ i * x)‖ ≤
        C * (b : ℝ) ^ (-(κ * k)) := by
  obtain ⟨ρ, hρ0, hρ1, hG⟩ := pair_bound b hb γ hγ
  have hb0 : (0 : ℝ) < b := by positivity
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  set κ : ℝ := -Real.log ρ / (2 * Real.log b) with hκ
  have hlogb : 0 < Real.log b := Real.log_pos hb1
  have hκpos : 0 < κ := div_pos (by linarith [Real.log_neg hρ0 hρ1]) (by positivity)
  -- b^(-κ) = sqrt ρ
  have hbκ : (b : ℝ) ^ (-κ) = Real.sqrt ρ := by
    rw [Real.rpow_def_of_pos hb0, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hρ0]
    congr 1
    rw [hκ]; field_simp
  refine ⟨κ, 1 / Real.sqrt ρ, hκpos, by positivity, fun i₀ k x => ?_⟩
  -- rewrite the norm as a product of `phi`
  have hnorm : ‖∏ i ∈ Finset.Ico i₀ (i₀ + k), phiB b (γ - (b : ℝ) ^ i * x)‖ =
      ∏ i ∈ Finset.Ico i₀ (i₀ + k), phi b γ ((b : ℝ) ^ i * x) := by
    rw [norm_prod]; exact Finset.prod_congr rfl fun i _ => norm_phiB b γ _
  rw [hnorm]
  have hsq : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ0
  have hsq1 : Real.sqrt ρ ≤ 1 := Real.sqrt_le_one.2 hρ1.le
  -- k = 2m or 2m+1
  obtain ⟨m, hm⟩ : ∃ m, k = 2 * m ∨ k = 2 * m + 1 := ⟨k / 2, by omega⟩
  have hexp : (b : ℝ) ^ (-(κ * k)) = (Real.sqrt ρ) ^ k := by
    rw [← hbκ, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]; congr 1; ring
  rw [hexp]
  have hpow : (Real.sqrt ρ) ^ (2 * m) = ρ ^ m := by
    rw [pow_mul, Real.sq_sqrt hρ0.le]
  rcases hm with rfl | rfl
  · have := prod_pairs b hb γ ρ hρ0 hG m i₀ x
    rw [hpow, show (1 / Real.sqrt ρ) * ρ ^ m = (1 / Real.sqrt ρ) * ρ ^ m from rfl]
    have : ρ ^ m ≤ 1 / Real.sqrt ρ * ρ ^ m := by
      have h1 : 1 ≤ 1 / Real.sqrt ρ := by rw [le_div_iff₀ hsq]; linarith
      nlinarith [pow_pos hρ0 m]
    linarith [prod_pairs b hb γ ρ hρ0 hG m i₀ x]
  · -- drop the last factor (≤ 1) and use the even bound
    have hsplit : Finset.Ico i₀ (i₀ + (2 * m + 1)) =
        Finset.Ico i₀ (i₀ + 2 * m) ∪ {i₀ + 2 * m} := by
      ext j; simp only [mem_Ico, mem_union, mem_singleton]; omega
    have hdisj : Disjoint (Finset.Ico i₀ (i₀ + 2 * m)) ({i₀ + 2 * m} : Finset ℕ) := by
      rw [Finset.disjoint_left]; intro j hj; simp only [mem_Ico, mem_singleton] at hj ⊢; omega
    rw [hsplit, Finset.prod_union hdisj, Finset.prod_singleton]
    have hA := prod_pairs b hb γ ρ hρ0 hG m i₀ x
    have hlast := phi_le_one b hb γ ((b : ℝ) ^ (i₀ + 2 * m) * x)
    have hAnn : 0 ≤ ∏ i ∈ Finset.Ico i₀ (i₀ + 2 * m), phi b γ ((b : ℝ) ^ i * x) :=
      Finset.prod_nonneg fun i _ => phi_nonneg b γ _
    have hle : (∏ i ∈ Finset.Ico i₀ (i₀ + 2 * m), phi b γ ((b : ℝ) ^ i * x)) *
        phi b γ ((b : ℝ) ^ (i₀ + 2 * m) * x) ≤ ρ ^ m := by nlinarith
    have hpow2 : (Real.sqrt ρ) ^ (2 * m + 1) = ρ ^ m * Real.sqrt ρ := by
      rw [pow_succ, hpow]
    rw [hpow2]
    have : ρ ^ m * Real.sqrt ρ * (1 / Real.sqrt ρ) = ρ ^ m := by
      rw [mul_assoc, mul_one_div_cancel hsq.ne', mul_one]
    calc _ ≤ ρ ^ m := hle
      _ = (1 / Real.sqrt ρ) * (ρ ^ m * Real.sqrt ρ) := this.symm.trans (mul_comm _ _)

end H4P.SpecD5.LMS

#print axioms H4P.SpecD5.LMS.supdecay
