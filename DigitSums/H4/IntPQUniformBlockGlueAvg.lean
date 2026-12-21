import Mathlib
import DigitSums.H4.Defs
import DigitSums.H4.Spec

/-!
# Averaged glued corners: sigma-average almost orthogonality (Q12983, continuing Q12957/Q12889)

Per fixed `σ` the `r` extra `y`-shift directions of the extended cube are glued to the zero corner,
so the identity-line clause of `T9` fails and the resonant terms are not small.  What the `σ`-average
can give is the following GENERIC (corner-independent) statement.

* `PhaseAvg W S δ ε`: nonnegative weights of mass 1 on `S ⊂ ℤ` whose phase average is `≤ ε` as soon
  as the frequency is `δ`-away from `ℤ` (instance: Fejér weights, `ε = 1/(4 J² δ²)`,
  `DualIns4_Fejer.fejer_phase_le_of_dist`).
* `cs_sigma`: `(Σ_σ W σ ‖A σ‖)² ≤ Σ_σ W σ ‖A σ‖²` (Cauchy–Schwarz in `σ`).
* `avg_norm_sq_exp_sum_le`: for `A σ = Σ_i c_i e(θ_i σ)` with pairwise `δ`-separated frequencies,
  `Σ_σ W σ ‖A σ‖² ≤ Σ_i ‖c_i‖² + ε Σ_{i ≠ j} ‖c_i‖ ‖c_j‖`
  (the resonant, glued terms interact only through the diagonal).
* `cube_avg_norm_sq_exp_sum_le`: the same for `σ ∈ S^r` with product weights, frequencies
  `θ_i : Fin r → ℝ` separated in some coordinate.

Nothing here replaces `BCorePQU`; see REPORT.md for the exact residual.
-/

open Finset
open scoped Classical

namespace H4.IntPQU.GlueAvg

noncomputable section

/-- Weights on a finite set of shifts with a phase-average bound away from integer frequencies. -/
structure PhaseAvg (W : ℤ → ℝ) (S : Finset ℤ) (δ ε : ℝ) : Prop where
  nonneg : ∀ s ∈ S, 0 ≤ W s
  mass : ∑ s ∈ S, W s = 1
  phase : ∀ θ : ℝ, δ ≤ H4.dist1 θ → ‖∑ s ∈ S, (W s : ℂ) * H4.Spec.e (θ * s)‖ ≤ ε

theorem norm_e (t : ℝ) : ‖H4.Spec.e t‖ = 1 := by
  unfold H4.Spec.e
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem e_add (a b : ℝ) : H4.Spec.e (a + b) = H4.Spec.e a * H4.Spec.e b := by
  unfold H4.Spec.e
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem conj_e (a : ℝ) : starRingEnd ℂ (H4.Spec.e a) = H4.Spec.e (-a) := by
  unfold H4.Spec.e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

theorem e_zero : H4.Spec.e 0 = 1 := by simp [H4.Spec.e]

/-- Cauchy–Schwarz in `σ` for a probability weight. -/
theorem cs_sigma {ι : Type*} (S : Finset ι) (W : ι → ℝ) (hW : ∀ s ∈ S, 0 ≤ W s)
    (hm : ∑ s ∈ S, W s = 1) (a : ι → ℝ) :
    (∑ s ∈ S, W s * a s) ^ 2 ≤ ∑ s ∈ S, W s * a s ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun s => Real.sqrt (W s))
    (fun s => Real.sqrt (W s) * a s)
  have e1 : ∀ s ∈ S, Real.sqrt (W s) * (Real.sqrt (W s) * a s) = W s * a s := fun s hs => by
    rw [← mul_assoc, Real.mul_self_sqrt (hW s hs)]
  have e2 : ∀ s ∈ S, Real.sqrt (W s) ^ 2 = W s := fun s hs => Real.sq_sqrt (hW s hs)
  have e3 : ∀ s ∈ S, (Real.sqrt (W s) * a s) ^ 2 = W s * a s ^ 2 := fun s hs => by
    rw [mul_pow, e2 s hs]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3, hm,
    one_mul] at h
  exact h

/-- `‖Σ_i c_i e(θ_i s)‖²` as a double sum (complex-valued). -/
theorem norm_sq_exp_sum {I : Type*} (T : Finset I) (c : I → ℂ) (θ : I → ℝ) (s : ℤ) :
    (((‖∑ i ∈ T, c i * H4.Spec.e (θ i * s)‖ ^ 2 : ℝ)) : ℂ)
      = ∑ i ∈ T, ∑ j ∈ T, c i * starRingEnd ℂ (c j) * H4.Spec.e ((θ i - θ j) * s) := by
  push_cast
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, conj_e, show (θ i - θ j) * (s : ℝ) = θ i * s + -(θ j * s) by ring, e_add]
  ring

/-- **Almost orthogonality of the glued resonant terms under the `σ`-average** (one direction). -/
theorem avg_norm_sq_exp_sum_le {I : Type*} (T : Finset I) (c : I → ℂ) (θ : I → ℝ)
    {W : ℤ → ℝ} {S : Finset ℤ} {δ ε : ℝ} (hW : PhaseAvg W S δ ε)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → δ ≤ H4.dist1 (θ i - θ j)) :
    ∑ s ∈ S, W s * ‖∑ i ∈ T, c i * H4.Spec.e (θ i * s)‖ ^ 2
      ≤ ∑ i ∈ T, ‖c i‖ ^ 2 + ε * ∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else ‖c i‖ * ‖c j‖ := by
  set LHS := ∑ s ∈ S, W s * ‖∑ i ∈ T, c i * H4.Spec.e (θ i * s)‖ ^ 2 with hL
  have hc : (LHS : ℂ) = ∑ i ∈ T, ∑ j ∈ T, c i * starRingEnd ℂ (c j) *
      ∑ s ∈ S, (W s : ℂ) * H4.Spec.e ((θ i - θ j) * s) := by
    rw [hL]; push_cast
    have : ∀ s ∈ S, (W s : ℂ) * ((‖∑ i ∈ T, c i * H4.Spec.e (θ i * s)‖ : ℝ) : ℂ) ^ 2
        = ∑ i ∈ T, ∑ j ∈ T, c i * starRingEnd ℂ (c j) *
            ((W s : ℂ) * H4.Spec.e ((θ i - θ j) * s)) := by
      intro s hs
      have h := norm_sq_exp_sum T c θ s
      push_cast at h
      rw [h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have hnorm : LHS = ‖(LHS : ℂ)‖ := by
    have h0 : 0 ≤ LHS := Finset.sum_nonneg fun s hs => mul_nonneg (hW.nonneg s hs) (by positivity)
    rw [Complex.norm_real, Real.norm_of_nonneg h0]
  rw [hnorm, hc]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.add_sum_erase T (fun j => ‖c i * starRingEnd ℂ (c j) *
      ∑ s ∈ S, (W s : ℂ) * H4.Spec.e ((θ i - θ j) * s)‖) hi]
  have hdiag : ‖c i * starRingEnd ℂ (c i) *
      ∑ s ∈ S, (W s : ℂ) * H4.Spec.e ((θ i - θ i) * s)‖ = ‖c i‖ ^ 2 := by
    have : ∑ s ∈ S, (W s : ℂ) * H4.Spec.e ((θ i - θ i) * s) = 1 := by
      simp only [sub_self, zero_mul, e_zero, mul_one]
      rw [← Complex.ofReal_sum, hW.mass]; simp
    rw [this, mul_one, Complex.mul_conj', norm_pow, Complex.norm_real, norm_norm]
  have hoff : ∑ j ∈ T.erase i, ‖c i * starRingEnd ℂ (c j) *
      ∑ s ∈ S, (W s : ℂ) * H4.Spec.e ((θ i - θ j) * s)‖
      ≤ ε * ∑ j ∈ T, if i = j then 0 else ‖c i‖ * ‖c j‖ := by
    have h1 : ∑ j ∈ T, (if i = j then 0 else ‖c i‖ * ‖c j‖)
        = ∑ j ∈ T.erase i, ‖c i‖ * ‖c j‖ := by
      rw [← Finset.add_sum_erase T _ hi]
      simp only [ite_true]
      rw [zero_add]
      exact Finset.sum_congr rfl fun j hj => by
        rw [if_neg (Finset.ne_of_mem_erase hj).symm]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hjT : j ∈ T := Finset.mem_of_mem_erase hj
    have hp := hW.phase (θ i - θ j) (hsep i hi j hjT hij)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    calc ‖c i‖ * ‖c j‖ * ‖∑ s ∈ S, (W s : ℂ) * H4.Spec.e ((θ i - θ j) * s)‖
        ≤ ‖c i‖ * ‖c j‖ * ε := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = ε * (‖c i‖ * ‖c j‖) := by ring
  rw [hdiag]
  linarith

/-- General form: shifts in any finite set `S`, phases `ψ i σ`; only the pairwise averaged phases
`Σ_σ W σ e(ψ i σ - ψ j σ)` enter. -/
theorem avg_norm_sq_gen {I κ : Type*} (T : Finset I) (c : I → ℂ) (S : Finset κ) (W : κ → ℝ)
    (ψ : I → κ → ℝ) (ε : ℝ) (hWn : ∀ s ∈ S, 0 ≤ W s) (hWm : ∑ s ∈ S, W s = 1)
    (hoff : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      ‖∑ s ∈ S, (W s : ℂ) * H4.Spec.e (ψ i s - ψ j s)‖ ≤ ε) :
    ∑ s ∈ S, W s * ‖∑ i ∈ T, c i * H4.Spec.e (ψ i s)‖ ^ 2
      ≤ ∑ i ∈ T, ‖c i‖ ^ 2 + ε * ∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else ‖c i‖ * ‖c j‖ := by
  set LHS := ∑ s ∈ S, W s * ‖∑ i ∈ T, c i * H4.Spec.e (ψ i s)‖ ^ 2 with hL
  have hsq : ∀ s : κ, (((‖∑ i ∈ T, c i * H4.Spec.e (ψ i s)‖ ^ 2 : ℝ)) : ℂ)
      = ∑ i ∈ T, ∑ j ∈ T, c i * starRingEnd ℂ (c j) * H4.Spec.e (ψ i s - ψ j s) := by
    intro s
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, conj_e, show ψ i s - ψ j s = ψ i s + -(ψ j s) by ring, e_add]
    ring
  have hc : (LHS : ℂ) = ∑ i ∈ T, ∑ j ∈ T, c i * starRingEnd ℂ (c j) *
      ∑ s ∈ S, (W s : ℂ) * H4.Spec.e (ψ i s - ψ j s) := by
    rw [hL]; push_cast
    have : ∀ s ∈ S, (W s : ℂ) * ((‖∑ i ∈ T, c i * H4.Spec.e (ψ i s)‖ : ℝ) : ℂ) ^ 2
        = ∑ i ∈ T, ∑ j ∈ T, c i * starRingEnd ℂ (c j) *
            ((W s : ℂ) * H4.Spec.e (ψ i s - ψ j s)) := by
      intro s hs
      have h := hsq s
      push_cast at h
      rw [h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  have hnorm : LHS = ‖(LHS : ℂ)‖ := by
    have h0 : 0 ≤ LHS := Finset.sum_nonneg fun s hs => mul_nonneg (hWn s hs) (by positivity)
    rw [Complex.norm_real, Real.norm_of_nonneg h0]
  rw [hnorm, hc]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.add_sum_erase T (fun j => ‖c i * starRingEnd ℂ (c j) *
      ∑ s ∈ S, (W s : ℂ) * H4.Spec.e (ψ i s - ψ j s)‖) hi]
  have hdiag : ‖c i * starRingEnd ℂ (c i) *
      ∑ s ∈ S, (W s : ℂ) * H4.Spec.e (ψ i s - ψ i s)‖ = ‖c i‖ ^ 2 := by
    have : ∑ s ∈ S, (W s : ℂ) * H4.Spec.e (ψ i s - ψ i s) = 1 := by
      simp only [sub_self, e_zero, mul_one]
      rw [← Complex.ofReal_sum, hWm]; simp
    rw [this, mul_one, Complex.mul_conj', norm_pow, Complex.norm_real, norm_norm]
  have hoff' : ∑ j ∈ T.erase i, ‖c i * starRingEnd ℂ (c j) *
      ∑ s ∈ S, (W s : ℂ) * H4.Spec.e (ψ i s - ψ j s)‖
      ≤ ε * ∑ j ∈ T, if i = j then 0 else ‖c i‖ * ‖c j‖ := by
    have h1 : ∑ j ∈ T, (if i = j then 0 else ‖c i‖ * ‖c j‖)
        = ∑ j ∈ T.erase i, ‖c i‖ * ‖c j‖ := by
      rw [← Finset.add_sum_erase T _ hi]
      simp only [ite_true]
      rw [zero_add]
      exact Finset.sum_congr rfl fun j hj => by
        rw [if_neg (Finset.ne_of_mem_erase hj).symm]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hjT : j ∈ T := Finset.mem_of_mem_erase hj
    have hp := hoff i hi j hjT hij
    rw [norm_mul, norm_mul, Complex.norm_conj]
    calc ‖c i‖ * ‖c j‖ * ‖∑ s ∈ S, (W s : ℂ) * H4.Spec.e (ψ i s - ψ j s)‖
        ≤ ‖c i‖ * ‖c j‖ * ε := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = ε * (‖c i‖ * ‖c j‖) := by ring
  rw [hdiag]
  linarith

theorem e_sum {n : ℕ} (f : Fin n → ℝ) : H4.Spec.e (∑ j, f j) = ∏ j, H4.Spec.e (f j) := by
  unfold H4.Spec.e
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

/-- One-direction phase factor has norm at most `1`. -/
theorem norm_phase_le_one {W : ℤ → ℝ} {S : Finset ℤ} {δ ε : ℝ} (hW : PhaseAvg W S δ ε)
    (θ : ℝ) : ‖∑ s ∈ S, (W s : ℂ) * H4.Spec.e (θ * s)‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ s ∈ S, ‖(W s : ℂ) * H4.Spec.e (θ * s)‖ = W s := fun s hs => by
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (hW.nonneg s hs)]
  rw [Finset.sum_congr rfl this, hW.mass]

/-- The `r`-direction cube phase average: product weights; one `δ`-separated coordinate gives `ε`. -/
theorem cube_phase_le {r : ℕ} {W : ℤ → ℝ} {S : Finset ℤ} {δ ε : ℝ} (hW : PhaseAvg W S δ ε)
    (θ : Fin r → ℝ) (k : Fin r) (hk : δ ≤ H4.dist1 (θ k)) :
    ‖∑ σ ∈ Fintype.piFinset (fun _ : Fin r => S),
        ((∏ j : Fin r, W (σ j) : ℝ) : ℂ) * H4.Spec.e (∑ j, θ j * (σ j : ℝ))‖ ≤ ε := by
  have hfac : ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => S),
      ((∏ j : Fin r, W (σ j) : ℝ) : ℂ) * H4.Spec.e (∑ j, θ j * (σ j : ℝ))
      = ∏ j : Fin r, ∑ s ∈ S, (W s : ℂ) * H4.Spec.e (θ j * s) := by
    rw [Finset.prod_univ_sum (fun _ : Fin r => S) (fun j s => (W s : ℂ) * H4.Spec.e (θ j * s))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [e_sum, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [hfac, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have h1 : ∏ j ∈ Finset.univ.erase k, ‖∑ s ∈ S, (W s : ℂ) * H4.Spec.e (θ j * s)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => norm_phase_le_one hW (θ j)
  have h2 := hW.phase (θ k) hk
  have h0 : 0 ≤ ∏ j ∈ Finset.univ.erase k, ‖∑ s ∈ S, (W s : ℂ) * H4.Spec.e (θ j * s)‖ :=
    Finset.prod_nonneg fun _ _ => norm_nonneg _
  calc _ ≤ ε * 1 := mul_le_mul h2 h1 h0 ((norm_nonneg _).trans h2)
    _ = ε := mul_one ε

/-- **Glued corners, `r` shift directions**: for `A σ = Σ_i c_i e(Σ_j θ_ij σ_j)` with frequency
vectors separated in some coordinate, the `σ`-average of `‖A σ‖²` is the diagonal plus an `ε`-small
off-diagonal. -/
theorem cube_avg_norm_sq_le {I : Type*} {r : ℕ} (T : Finset I) (c : I → ℂ)
    (θ : I → Fin r → ℝ) {W : ℤ → ℝ} {S : Finset ℤ} {δ ε : ℝ} (hW : PhaseAvg W S δ ε)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ k, δ ≤ H4.dist1 (θ i k - θ j k)) :
    ∑ σ ∈ Fintype.piFinset (fun _ : Fin r => S), (∏ j : Fin r, W (σ j)) *
        ‖∑ i ∈ T, c i * H4.Spec.e (∑ j, θ i j * (σ j : ℝ))‖ ^ 2
      ≤ ∑ i ∈ T, ‖c i‖ ^ 2 + ε * ∑ i ∈ T, ∑ j ∈ T, if i = j then 0 else ‖c i‖ * ‖c j‖ := by
  refine avg_norm_sq_gen T c (Fintype.piFinset (fun _ : Fin r => S))
    (fun σ => ∏ j : Fin r, W (σ j)) (fun i σ => ∑ j, θ i j * (σ j : ℝ)) ε ?_ ?_ ?_
  · intro σ hσ
    exact Finset.prod_nonneg fun j _ => hW.nonneg _ ((Fintype.mem_piFinset.1 hσ) j)
  · rw [← Finset.prod_univ_sum (fun _ : Fin r => S) (fun _ s => W s)]
    exact Finset.prod_eq_one fun j _ => hW.mass
  · intro i hi j hj hij
    obtain ⟨k, hk⟩ := hsep i hi j hj hij
    have := cube_phase_le hW (fun m => θ i m - θ j m) k hk
    simpa [sub_mul, Finset.sum_sub_distrib] using this

end

end H4.IntPQU.GlueAvg

#print axioms H4.IntPQU.GlueAvg.cs_sigma
#print axioms H4.IntPQU.GlueAvg.avg_norm_sq_exp_sum_le
#print axioms H4.IntPQU.GlueAvg.avg_norm_sq_gen
#print axioms H4.IntPQU.GlueAvg.cube_phase_le
#print axioms H4.IntPQU.GlueAvg.cube_avg_norm_sq_le
