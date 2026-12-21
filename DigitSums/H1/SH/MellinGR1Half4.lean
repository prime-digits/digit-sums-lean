import DigitSums.H1.SH.MellinGR1Half1
import DigitSums.H1.SH.MellinGR1Half3

/-!
# Q13277, part 4: multiplicative large sieve (pointwise, from C1) and the Type II shell bound

`mult_ls`: `∑_{r ∈ Rs} (r/φ r) ∑*_{χ mod r} |∑_{M<n≤2M} v_n χ(n)|² ≤ (2M + R²) ∑ |v_n|²`
for `Rs ⊆ [1, R]` (C1 + Gauss sums, `FixedTwist.gauss_step`).
`typeII_shell`: Step 1–3 of the Type II theorem: for the dyadic `t`-shell `S = {T ≤ |t| ≤ 2T}`,
`Σ(R,T) ≤ √(X-factor) · √W · √(Y-factor)` with the sup-factor from `mult_ls` (pointwise in `(ψ,t)`),
the `L²`-weight factor `W ≥ ∫_S F²` and `∑ c_ψ² ≤ 1`, and the `Y`-factor from `fixed_twist_ls`
(cost `s`, not `s²`).
-/
open Finset MeasureTheory Complex
noncomputable section
namespace DigitSums.H1.SH.R1Half

open DigitSums.H1.Spec (e)

open Classical in
theorem mult_ls (h1 : C1_LargeSieve) (R M : ℕ) (Rs : Finset ℕ) (hRs : ∀ r ∈ Rs, 1 ≤ r ∧ r ≤ R)
    (v : ℕ → ℂ) :
    ∑ r ∈ Rs, ((r : ℝ) / (Nat.totient r : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ Ioc M (2 * M), v n * χ (n : ZMod r)‖ ^ 2
      ≤ ((2 * M : ℝ) + (R : ℝ) ^ 2) * ∑ n ∈ Ioc M (2 * M), ‖v n‖ ^ 2 := by
  set c : ℕ → ℂ := fun n => if n ∈ Ioc M (2 * M) then v n else 0 with hc
  have hsub : Ioc M (2 * M) ⊆ Icc 1 (2 * M) := fun n hn => by
    rw [mem_Ioc] at hn; rw [mem_Icc]; omega
  have hsum : ∀ (g : ℕ → ℂ), ∑ n ∈ Icc 1 (2 * M), c n * g n = ∑ n ∈ Ioc M (2 * M), v n * g n := by
    intro g
    rw [← Finset.sum_subset hsub (fun n _ hn => by simp only [hc, if_neg hn, zero_mul])]
    exact Finset.sum_congr rfl fun n hn => by simp only [hc, if_pos hn]
  have hsq : ∑ n ∈ Icc 1 (2 * M), ‖c n‖ ^ 2 = ∑ n ∈ Ioc M (2 * M), ‖v n‖ ^ 2 := by
    rw [← Finset.sum_subset hsub (fun n _ hn => by simp only [hc, if_neg hn, norm_zero]; norm_num)]
    exact Finset.sum_congr rfl fun n hn => by simp only [hc, if_pos hn]
  calc _ ≤ ∑ r ∈ Rs, ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
          ‖∑ n ∈ Ioc M (2 * M), v n * e ((a : ℝ) * n / r)‖ ^ 2 := by
        refine Finset.sum_le_sum fun r hr => ?_
        haveI : NeZero r := ⟨by have := (hRs r hr).1; omega⟩
        exact FixedTwist.gauss_step r _ v
    _ ≤ ∑ r ∈ Icc 1 R, ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
          ‖∑ n ∈ Ioc M (2 * M), v n * e ((a : ℝ) * n / r)‖ ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun _ _ _ => by positivity)
        have := hRs r hr; rw [mem_Icc]; exact this
    _ = ∑ r ∈ Icc 1 R, ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
          ‖∑ n ∈ Icc 1 (2 * M), c n * e ((a : ℝ) * n / r)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
        rw [hsum (fun n => e ((a : ℝ) * n / r))]
    _ ≤ (((2 * M : ℕ) : ℝ) + (R : ℝ) ^ 2) * ∑ n ∈ Icc 1 (2 * M), ‖c n‖ ^ 2 := h1 (2 * M) R c
    _ = _ := by rw [hsq]; push_cast; ring

/-- The twisted Dirichlet polynomial `∑_{M<n≤2M} a_n χ(n) ψ(n) n^{-it}`. -/
def dpoly (a : ℕ → ℂ) (M : ℕ) {r s : ℕ} (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ s)
    (t : ℝ) : ℂ :=
  ∑ n ∈ Ioc M (2 * M), a n * χ (n : ZMod r) * ψ (n : ZMod s) * ((n : ℂ) ^ (-((t : ℂ) * Complex.I)))

lemma norm_nat_cpow_it {n : ℕ} (hn : 1 ≤ n) (t : ℝ) : ‖(n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ = 1 := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have := Complex.norm_cpow_eq_rpow_re_of_pos hpos (-((t : ℂ) * Complex.I))
  simpa using this

lemma continuous_dpoly (a : ℕ → ℂ) (M : ℕ) {r s : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) : Continuous (dpoly a M χ ψ) := by
  unfold dpoly
  refine continuous_finsetSum _ fun n hn => ?_
  have hn1 : n ≠ 0 := by have := (mem_Ioc.1 hn).1; omega
  refine continuous_const.mul ?_
  exact Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hn1))

lemma norm_dpoly_cont (a : ℕ → ℂ) (M : ℕ) {r s : ℕ} (χ : DirichletCharacter ℂ r)
    (ψ : DirichletCharacter ℂ s) : Continuous (fun t => ‖dpoly a M χ ψ t‖) :=
  (continuous_dpoly a M χ ψ).norm

lemma one_div_phi_le {R r : ℕ} (hR : 1 ≤ R) (hr : R < r) :
    (1 : ℝ) / (Nat.totient r : ℝ) ≤ (1 / (R : ℝ)) * ((r : ℝ) / (Nat.totient r : ℝ)) := by
  have hr0 : 0 < r := by omega
  have hφ : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.2 hr0
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hrR : (R : ℝ) ≤ r := by exact_mod_cast hr.le
  calc (1 : ℝ) / (Nat.totient r : ℝ) = (1 / (R : ℝ)) * ((R : ℝ) / (Nat.totient r : ℝ)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrR hφ.le) (by positivity)

open Classical in
/-- **X-factor** (pointwise multiplicative large sieve, uniformly in `ψ` and `t`). -/
theorem X_bound (h1 : C1_LargeSieve) (s R M : ℕ) (hR : 1 ≤ R) (Rs : Finset ℕ)
    (hRs : ∀ r ∈ Rs, R < r ∧ r ≤ 2 * R) (a : ℕ → ℂ) (α : ℝ)
    (hα : ∑ n ∈ Ioc M (2 * M), ‖a n‖ ^ 2 ≤ α) (ψ : DirichletCharacter ℂ s) (t : ℝ) :
    ∑ i ∈ Rs.sigma (fun r => (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive)),
        (1 / (Nat.totient i.1 : ℝ)) * ‖dpoly a M i.2 ψ t‖ ^ 2
      ≤ (2 * M + 4 * (R : ℝ) ^ 2) * α / R := by
  set v : ℕ → ℂ := fun n => a n * ψ (n : ZMod s) * ((n : ℂ) ^ (-((t : ℂ) * Complex.I))) with hv
  rw [Finset.sum_sigma]
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  calc _ ≤ ∑ r ∈ Rs, (1 / (R : ℝ)) * (((r : ℝ) / (Nat.totient r : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ Ioc M (2 * M), v n * χ (n : ZMod r)‖ ^ 2) := by
        refine Finset.sum_le_sum fun r hr => ?_
        dsimp only
        rw [← Finset.mul_sum]
        have := one_div_phi_le hR (hRs r hr).1
        have e : ∀ χ : DirichletCharacter ℂ r, ‖dpoly a M χ ψ t‖ = ‖∑ n ∈ Ioc M (2 * M), v n * χ (n : ZMod r)‖ :=
          fun χ => by
            unfold dpoly; congr 1
            exact Finset.sum_congr rfl fun n _ => by simp only [hv]; ring
        simp_rw [e]
        calc (1 / (Nat.totient r : ℝ)) * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ Ioc M (2 * M), v n * χ (n : ZMod r)‖ ^ 2
            ≤ ((1 / (R : ℝ)) * ((r : ℝ) / (Nat.totient r : ℝ))) * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ Ioc M (2 * M), v n * χ (n : ZMod r)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right this (Finset.sum_nonneg fun _ _ => by positivity)
          _ = _ := by ring
    _ = (1 / (R : ℝ)) * ∑ r ∈ Rs, ((r : ℝ) / (Nat.totient r : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ Ioc M (2 * M), v n * χ (n : ZMod r)‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (1 / (R : ℝ)) * (((2 * M : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2) * ∑ n ∈ Ioc M (2 * M), ‖v n‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mult_ls h1 (2 * R) M Rs (fun r hr => ⟨by have := (hRs r hr).1; omega, (hRs r hr).2⟩) v
    _ ≤ (1 / (R : ℝ)) * (((2 * M : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2) * α) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun n hn => ?_).trans hα) (by positivity)) (by positivity)
        have hn1 : 1 ≤ n := by have := (mem_Ioc.1 hn).1; omega
        simp only [hv, norm_mul, norm_nat_cpow_it hn1, mul_one]
        have h2 : ‖ψ (n : ZMod s)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
        calc (‖a n‖ * ‖ψ (n : ZMod s)‖) ^ 2 = ‖a n‖ ^ 2 * ‖ψ (n : ZMod s)‖ ^ 2 := by ring
          _ ≤ ‖a n‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) h2) (sq_nonneg _)
          _ = _ := mul_one _
    _ = _ := by push_cast; field_simp; ring

open Classical in
/-- **Y-factor** (`lem:fixed-twist-ls`, cost `s`): the `t`-shell `S ⊆ [-2T, 2T]`. -/
theorem Y_bound (CLS : ℝ) (hLS : CoreLam.LSHyp CLS) (s R K : ℕ) (T : ℝ) (hs : 1 ≤ s) (hR : 1 ≤ R)
    (hK : 1 ≤ K) (hT : 1 ≤ T) (Rs : Finset ℕ)
    (hRs : ∀ r ∈ Rs, R < r ∧ r ≤ 2 * R ∧ Nat.Coprime r s) (b : ℕ → ℂ) (β : ℝ)
    (hβ : ∑ n ∈ Ioc K (2 * K), ‖b n‖ ^ 2 ≤ β) (hCLS : 0 ≤ CLS) {S : Set ℝ}
    (hS : S ⊆ Set.Icc (-(2 * T)) (2 * T)) (hSm : MeasurableSet S) :
    ∑ ψ : DirichletCharacter ℂ s, ∫ t in S,
        ∑ i ∈ Rs.sigma (fun r => (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive)),
          (1 / (Nat.totient i.1 : ℝ)) * ‖dpoly b K i.2 ψ t‖ ^ 2
      ≤ (1 / (R : ℝ)) * (CLS * ((K : ℝ) + s * ((2 * R : ℕ) : ℝ) ^ 2 * (2 * T)) * β) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hT2 : -(2 * T) ≤ 2 * T := by linarith
  -- continuity / integrability
  have hcont : ∀ ψ : DirichletCharacter ℂ s, ∀ i : (Σ r : ℕ, DirichletCharacter ℂ r),
      Continuous (fun t => (1 / (Nat.totient i.1 : ℝ)) * ‖dpoly b K i.2 ψ t‖ ^ 2) := fun ψ i =>
    continuous_const.mul ((norm_dpoly_cont b K i.2 ψ).pow 2)
  have hnn : ∀ ψ : DirichletCharacter ℂ s, ∀ t,
      0 ≤ ∑ i ∈ Rs.sigma (fun r => (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive)),
          (1 / (Nat.totient i.1 : ℝ)) * ‖dpoly b K i.2 ψ t‖ ^ 2 := fun ψ t =>
    Finset.sum_nonneg fun i _ => by positivity
  have hcs : ∀ ψ : DirichletCharacter ℂ s, Continuous (fun t =>
      ∑ i ∈ Rs.sigma (fun r => (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive)),
          (1 / (Nat.totient i.1 : ℝ)) * ‖dpoly b K i.2 ψ t‖ ^ 2) := fun ψ =>
    continuous_finsetSum _ fun i _ => hcont ψ i
  -- step 1: shell ⊆ [-2T, 2T]
  have h1 : ∀ ψ : DirichletCharacter ℂ s, ∫ t in S,
        ∑ i ∈ Rs.sigma (fun r => (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive)),
          (1 / (Nat.totient i.1 : ℝ)) * ‖dpoly b K i.2 ψ t‖ ^ 2
      ≤ ∫ t in (-(2 * T))..(2 * T),
        ∑ i ∈ Rs.sigma (fun r => (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive)),
          (1 / (Nat.totient i.1 : ℝ)) * ‖dpoly b K i.2 ψ t‖ ^ 2 := by
    intro ψ
    rw [intervalIntegral.integral_of_le hT2, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set (intOn_of_cont (B := 2 * T) (Set.Subset.refl _) (hcs ψ))
      (Filter.Eventually.of_forall fun t => hnn ψ t) (Filter.Eventually.of_forall fun t ht => hS ht)
  have hint1 : ∀ (ψ : DirichletCharacter ℂ s) (i : (Σ r : ℕ, DirichletCharacter ℂ r)),
      IntervalIntegrable (fun t => (1 / (Nat.totient i.1 : ℝ)) * ‖dpoly b K i.2 ψ t‖ ^ 2) volume
        (-(2 * T)) (2 * T) := fun ψ i => (hcont ψ i).intervalIntegrable _ _
  have hnn2 : ∀ (ψ : DirichletCharacter ℂ s) (i : (Σ r : ℕ, DirichletCharacter ℂ r)),
      0 ≤ ∫ t in (-(2 * T))..(2 * T), ‖dpoly b K i.2 ψ t‖ ^ 2 := fun ψ i =>
    intervalIntegral.integral_nonneg hT2 fun t _ => by positivity
  set σ := Rs.sigma (fun r => (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive))
    with hσ
  have h2 : ∑ ψ : DirichletCharacter ℂ s, ∫ t in (-(2 * T))..(2 * T),
        ∑ i ∈ σ, (1 / (Nat.totient i.1 : ℝ)) * ‖dpoly b K i.2 ψ t‖ ^ 2
      = ∑ r ∈ Rs, (1 / (Nat.totient r : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
            ∑ ψ : DirichletCharacter ℂ s, ∫ t in (-(2 * T))..(2 * T), ‖dpoly b K χ ψ t‖ ^ 2 := by
    have e1 : ∀ ψ : DirichletCharacter ℂ s, ∫ t in (-(2 * T))..(2 * T),
        ∑ i ∈ σ, (1 / (Nat.totient i.1 : ℝ)) * ‖dpoly b K i.2 ψ t‖ ^ 2
        = ∑ i ∈ σ, (1 / (Nat.totient i.1 : ℝ)) * ∫ t in (-(2 * T))..(2 * T), ‖dpoly b K i.2 ψ t‖ ^ 2 := by
      intro ψ
      rw [intervalIntegral.integral_finsetSum fun i _ => hint1 ψ i]
      exact Finset.sum_congr rfl fun i _ => by rw [intervalIntegral.integral_const_mul]
    simp_rw [e1]
    rw [Finset.sum_comm, hσ, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.mul_sum]
  have hmain := hLS s (2 * R) K (2 * T) hs (by omega) hK (by linarith) b
  have hsb : 0 ≤ CLS * ((K : ℝ) + s * ((2 * R : ℕ) : ℝ) ^ 2 * (2 * T)) := by positivity
  calc ∑ ψ : DirichletCharacter ℂ s, ∫ t in S, ∑ i ∈ σ, (1 / (Nat.totient i.1 : ℝ)) * ‖dpoly b K i.2 ψ t‖ ^ 2
      ≤ ∑ ψ : DirichletCharacter ℂ s, ∫ t in (-(2 * T))..(2 * T),
          ∑ i ∈ σ, (1 / (Nat.totient i.1 : ℝ)) * ‖dpoly b K i.2 ψ t‖ ^ 2 := Finset.sum_le_sum fun ψ _ => h1 ψ
    _ = _ := h2
    _ ≤ ∑ r ∈ Rs, (1 / (R : ℝ)) * (((r : ℝ) / (Nat.totient r : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
            ∑ ψ : DirichletCharacter ℂ s, ∫ t in (-(2 * T))..(2 * T), ‖dpoly b K χ ψ t‖ ^ 2) := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hw := one_div_phi_le hR (hRs r hr).1
        have hnn3 : 0 ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
            ∑ ψ : DirichletCharacter ℂ s, ∫ t in (-(2 * T))..(2 * T), ‖dpoly b K χ ψ t‖ ^ 2 :=
          Finset.sum_nonneg fun χ _ => Finset.sum_nonneg fun ψ _ => hnn2 ψ ⟨r, χ⟩
        calc _ ≤ ((1 / (R : ℝ)) * ((r : ℝ) / (Nat.totient r : ℝ))) * _ := mul_le_mul_of_nonneg_right hw hnn3
          _ = _ := by ring
    _ = (1 / (R : ℝ)) * ∑ r ∈ Rs, ((r : ℝ) / (Nat.totient r : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
            ∑ ψ : DirichletCharacter ℂ s, ∫ t in (-(2 * T))..(2 * T), ‖dpoly b K χ ψ t‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (1 / (R : ℝ)) * ∑ r ∈ (Finset.Icc 1 (2 * R)).filter (fun r => Nat.Coprime r s), ((r : ℝ) / (Nat.totient r : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
            ∑ ψ : DirichletCharacter ℂ s, ∫ t in (-(2 * T))..(2 * T), ‖dpoly b K χ ψ t‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun r _ _ => ?_)) (by positivity)
        · have := hRs r hr
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, this.2.1⟩, this.2.2⟩
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun χ _ => Finset.sum_nonneg fun ψ _ => hnn2 ψ ⟨r, χ⟩)
    _ ≤ (1 / (R : ℝ)) * (CLS * ((K : ℝ) + s * ((2 * R : ℕ) : ℝ) ^ 2 * (2 * T)) * ∑ n ∈ Ioc K (2 * K), ‖b n‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [dpoly] using hmain
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ hsb) (by positivity)

open Classical in
/-- **The Type II shell bound** (Steps 1–3 of the Type II theorem, Q13265 Thm 1). -/
theorem typeII_shell (CLS : ℝ) (hCLS : 0 < CLS) (hLS : CoreLam.LSHyp CLS) (h1 : C1_LargeSieve)
    (s R M K : ℕ) (T : ℝ) (hs : 1 ≤ s) (hR : 1 ≤ R) (hK : 1 ≤ K) (hT : 1 ≤ T) (Rs : Finset ℕ)
    (hRs : ∀ r ∈ Rs, R < r ∧ r ≤ 2 * R ∧ Nat.Coprime r s) (a b : ℕ → ℂ) (α β : ℝ)
    (hα : ∑ n ∈ Ioc M (2 * M), ‖a n‖ ^ 2 ≤ α) (hβ : ∑ n ∈ Ioc K (2 * K), ‖b n‖ ^ 2 ≤ β)
    (c : DirichletCharacter ℂ s → ℝ) (hc0 : ∀ ψ, 0 ≤ c ψ) (hc1 : ∑ ψ, c ψ ^ 2 ≤ 1)
    {S : Set ℝ} (hSm : MeasurableSet S) (hSsub : S ⊆ Set.Icc (-(2 * T)) (2 * T))
    (Fw : ℝ → ℝ) (hFc : Continuous Fw) (hF0 : ∀ t, 0 ≤ Fw t) (W : ℝ)
    (hW : ∫ t in S, Fw t ^ 2 ≤ W) :
    ∑ r ∈ Rs, (1 / (Nat.totient r : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ s, c ψ * ∫ t in S,
            Fw t * ‖dpoly a M χ ψ t‖ * ‖dpoly b K χ ψ t‖
      ≤ Real.sqrt ((2 * M + 4 * (R : ℝ) ^ 2) * α / R) * Real.sqrt W *
        Real.sqrt ((1 / (R : ℝ)) * (CLS * ((K : ℝ) + s * ((2 * R : ℕ) : ℝ) ^ 2 * (2 * T)) * β)) := by
  set σ := Rs.sigma (fun r => (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive))
    with hσ
  have hcs := cs_chain (ι := Σ r : ℕ, DirichletCharacter ℂ r) (κ := DirichletCharacter ℂ s) σ Finset.univ
    (fun i => 1 / (Nat.totient i.1 : ℝ)) (fun i => by positivity) c hc0 hSm hSsub Fw hFc hF0
    (fun i ψ t => ‖dpoly a M i.2 ψ t‖) (fun i ψ t => ‖dpoly b K i.2 ψ t‖)
    (fun i ψ => norm_dpoly_cont a M i.2 ψ) (fun i ψ => norm_dpoly_cont b K i.2 ψ)
    (fun i ψ t => norm_nonneg _) (fun i ψ t => norm_nonneg _)
    ((2 * M + 4 * (R : ℝ) ^ 2) * α / R)
    (fun ψ _ t _ => X_bound h1 s R M hR Rs (fun r hr => ⟨(hRs r hr).1, (hRs r hr).2.1⟩) a α hα ψ t)
  have hY := Y_bound CLS hLS s R K T hs hR hK hT Rs hRs b β hβ hCLS.le hSsub hSm
  have eL : ∑ i ∈ σ, (1 / (Nat.totient i.1 : ℝ)) * ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ s)),
        c ψ * ∫ t in S, Fw t * ‖dpoly a M i.2 ψ t‖ * ‖dpoly b K i.2 ψ t‖
      = ∑ r ∈ Rs, (1 / (Nat.totient r : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
          ∑ ψ : DirichletCharacter ℂ s, c ψ * ∫ t in S, Fw t * ‖dpoly a M χ ψ t‖ * ‖dpoly b K χ ψ t‖ := by
    rw [hσ, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
  rw [← eL]
  refine hcs.trans ?_
  have hFW0 : 0 ≤ ∫ t in S, Fw t ^ 2 := setIntegral_nonneg hSm fun t _ => sq_nonneg _
  have hc : ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ s)), c ψ ^ 2 * ∫ t in S, Fw t ^ 2 ≤ W := by
    rw [← Finset.sum_mul]
    calc (∑ ψ : DirichletCharacter ℂ s, c ψ ^ 2) * ∫ t in S, Fw t ^ 2 ≤ 1 * ∫ t in S, Fw t ^ 2 :=
          mul_le_mul_of_nonneg_right hc1 hFW0
      _ ≤ W := by rw [one_mul]; exact hW
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (Real.sqrt_nonneg _))
    (Real.sqrt_le_sqrt hY) (Real.sqrt_nonneg _) (by positivity)

end DigitSums.H1.SH.R1Half

#print axioms DigitSums.H1.SH.R1Half.mult_ls
#print axioms DigitSums.H1.SH.R1Half.X_bound
#print axioms DigitSums.H1.SH.R1Half.Y_bound
#print axioms DigitSums.H1.SH.R1Half.typeII_shell
