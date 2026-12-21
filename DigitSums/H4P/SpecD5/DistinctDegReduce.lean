import DigitSums.H4P.SpecD5.DistinctDegAux

/-!
# H4P.SpecD5.DistinctDegReduce — digit reduction for `thm:distinct-deg-uncond`

**Proved here (Q13205):** `Spec_thm_distinct_deg_uncond` follows from two named analytic statements,
* `Node_distinct_prime`  — the prime-only case `m_j ≡ 1` (the printed proof's "`𝐭 = 𝟎`, prime-only sum" step:
  Theorem `six-start` / `six-mass` / `six-select` on `(X/2,4X]` at level `θ = 2/15`);
* `Node_distinct_twisted` — the bound for every nonzero twist `𝐭` (the printed proof's "`𝐭 ≠ 𝟎`" step:
  Theorem `thm:unified-covering`, Lemma `six-slot`, with the character `e(t_j s_{b_j}(P_j(n))/m_j)`),
by the finite Fourier expansion of the congruence indicators, the triangle inequality, the supremum
over the (finite) selector set, and Minkowski's inequality in `L^s(h ≤ H, Δ_𝐃(h) ≠ 0)`.

Neither node is proved here (neither `thm:unified-covering` nor `six-map` is in this Lean tree; only
`Spec_thm_lms_all_scales` and the frozen `Spec_six_start` for the monomial pattern `x + h^j`).
-/

open Finset Filter Polynomial

namespace H4P.SpecD5.DD

open H4P.SpecHL

/-- The hypotheses of the Spec on `(m, 𝐃, d, s, η, c_𝐃)`. -/
def Setup (m : ℕ) (D : ℕ → ℤ[X]) (d : ℕ) (s η cD : ℝ) : Prop :=
  1 ≤ m ∧ (∀ j ∈ Icc 1 m, (D j).eval 0 = 0) ∧
  (∀ j ∈ Icc 1 m, ∀ k ∈ Icc 1 m, j < k → (D j).natDegree < (D k).natDegree) ∧
  2 ≤ (D 1).natDegree ∧ (D m).natDegree = d ∧ 1 ≤ s ∧ 0 < η ∧ η ≤ 1 / (d : ℝ) ∧
  2 / 15 < ((D 1).natDegree : ℝ) * η ∧ 0 < cD ∧
  (∀ᶠ X : ℝ in atTop, ∀ j ∈ Icc 1 m, ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ cD * X ^ (1 / (d : ℝ)) →
        |(((D j).eval (h : ℤ) : ℤ) : ℝ)| ≤ X / 2)

/-- The twisted sum `∑_{x∈(u,v], x≡a (r)} ∏_j e(t_j s_{b_j}(P_j(x+D_j(h)))/m_j) ∏_j Λ(x+D_j(h))`. -/
noncomputable def Wt (D : ℕ → ℤ[X]) (m : ℕ) (P : ℕ → ℤ[X]) (b mm : ℕ → ℕ) (t : Fin (m + 1) → ℕ)
    (h r a u v : ℕ) : ℂ :=
  ∑ x ∈ (Ioc u v).filter (fun x => x % r = a % r),
    (∏ j : Fin (m + 1),
      e ((t j : ℝ) * ((sb (b j) ((P j).eval ((x : ℤ) + Dv D j h)) : ℝ) / (mm j : ℝ)))) *
    ∏ j ∈ range (m + 1), (vMZ ((x : ℤ) + Dv D j h) : ℂ)

/-- `sup_{r,a,I} X⁻¹ |W_t|` as a function of `h`. -/
noncomputable def twSup (D : ℕ → ℤ[X]) (m : ℕ) (P : ℕ → ℤ[X]) (b mm : ℕ → ℕ)
    (t : Fin (m + 1) → ℕ) (X C : ℝ) (h : ℕ) : ℝ :=
  ⨆ σ : Six.Sel X C, ‖Wt D m P b mm t h σ.1.1 σ.1.2.1 σ.1.2.2.1 σ.1.2.2.2‖ / X

/-- The prime-only case of the Spec (`m_j = 1` for all `j`): the printed proof's `𝐭 = 𝟎` step. -/
def Node_distinct_prime : Prop :=
  ∀ (m : ℕ) (D : ℕ → ℤ[X]) (d : ℕ) (s η cD : ℝ), Setup m D d s η cD →
    ∀ (P : ℕ → ℤ[X]) (b ad : ℕ → ℕ), DigitData (range (m + 1)) P b (fun _ => 1) →
    ∀ A : ℝ, 0 < A → ∀ C : ℝ, 0 ≤ C →
      ∃ K X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ H : ℕ,
        cD * X ^ η ≤ (H : ℝ) → (H : ℝ) ≤ cD * X ^ (1 / (d : ℝ)) →
          ddNorm D m H s (ddSup D m P b (fun _ => 1) ad X C) ≤ K * Real.log X ^ (-A)

/-- The twisted case: for every nonzero `𝐭 ∈ ∏_j [0, m_j)`, the `L^s` norm of
`sup_{r,a,I} X⁻¹ |W_𝐭|` is `≪ L^{-A}` (`K`, `X₀` uniform in the finitely many `𝐭`). -/
def Node_distinct_twisted : Prop :=
  ∀ (m : ℕ) (D : ℕ → ℤ[X]) (d : ℕ) (s η cD : ℝ), Setup m D d s η cD →
    ∀ (P : ℕ → ℤ[X]) (b mm : ℕ → ℕ), DigitData (range (m + 1)) P b mm →
    ∀ A : ℝ, 0 < A → ∀ C : ℝ, 0 ≤ C →
      ∃ K X₀ : ℝ, ∀ t ∈ Fintype.piFinset (fun j : Fin (m + 1) => range (mm j)), t ≠ 0 →
        ∀ X : ℝ, X₀ ≤ X → ∀ H : ℕ,
          cD * X ^ η ≤ (H : ℝ) → (H : ℝ) ≤ cD * X ^ (1 / (d : ℝ)) →
            ddNorm D m H s (twSup D m P b mm t X C) ≤ K * Real.log X ^ (-A)

/-! ### The expansion -/

theorem e_add' (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- the phase `∏_j e(-t_j a_j / m_j)`. -/
noncomputable def phase (m : ℕ) (mm ad : ℕ → ℕ) (t : Fin (m + 1) → ℕ) : ℂ :=
  ∏ j : Fin (m + 1), e ((t j : ℝ) * (-(ad j : ℝ) / (mm j : ℝ)))

theorem phase_norm (m : ℕ) (mm ad : ℕ → ℕ) (t : Fin (m + 1) → ℕ) : ‖phase m mm ad t‖ = 1 := by
  unfold phase
  rw [norm_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  unfold e
  rw [Complex.norm_exp]
  simp

theorem phase_zero (m : ℕ) (mm ad : ℕ → ℕ) : phase m mm ad 0 = 1 := by
  simp [phase, e]

theorem Wt_zero (D : ℕ → ℤ[X]) (m : ℕ) (P : ℕ → ℤ[X]) (b mm ad : ℕ → ℕ) (h r a u v : ℕ) :
    Wt D m P b mm 0 h r a u v = ((ZD D m P b (fun _ => 1) ad h r a u v : ℝ) : ℂ) := by
  unfold Wt ZD
  push_cast
  refine sum_congr rfl fun x _ => ?_
  simp [e, Nat.mod_one]

/-- Per-`x` expansion of the product of the congruence indicators. -/
theorem ind_prod (m : ℕ) (mm ad : ℕ → ℕ) (sv : ℕ → ℕ) (hmm : ∀ j ∈ range (m + 1), 1 ≤ mm j) :
    ((∏ j ∈ range (m + 1), (if sv j % mm j = ad j % mm j then (1 : ℝ) else 0) : ℝ) : ℂ) =
      (∏ j : Fin (m + 1), (1 / (mm j : ℂ))) *
        ∑ t ∈ Fintype.piFinset (fun j : Fin (m + 1) => range (mm j)),
          phase m mm ad t * ∏ j : Fin (m + 1), e ((t j : ℝ) * ((sv j : ℝ) / (mm j : ℝ))) := by
  rw [Complex.ofReal_prod]
  have h1 : ∀ j ∈ range (m + 1),
      (((if sv j % mm j = ad j % mm j then (1 : ℝ) else 0 : ℝ)) : ℂ) =
        (1 / (mm j : ℂ)) * ∑ t ∈ range (mm j), e ((t : ℝ) * (((sv j : ℝ) - ad j) / (mm j : ℝ))) := by
    intro j hj
    rw [← ind_expand (sv j) (ad j) (mm j) (hmm j hj)]
    split_ifs <;> simp
  rw [prod_congr rfl h1, ← Fin.prod_univ_eq_prod_range
    (fun j => (1 / (mm j : ℂ)) * ∑ t ∈ range (mm j), e ((t : ℝ) * (((sv j : ℝ) - ad j) / (mm j : ℝ))))
    (m + 1)]
  rw [prod_mul_distrib, prod_univ_sum]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  unfold phase
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← e_add']
  congr 1
  ring

/-- The Fourier expansion of `Z`. -/
theorem ZD_expand (D : ℕ → ℤ[X]) (m : ℕ) (P : ℕ → ℤ[X]) (b mm ad : ℕ → ℕ)
    (hmm : ∀ j ∈ range (m + 1), 1 ≤ mm j) (h r a u v : ℕ) :
    ((ZD D m P b mm ad h r a u v : ℝ) : ℂ) =
      (∏ j : Fin (m + 1), (1 / (mm j : ℂ))) *
        ∑ t ∈ Fintype.piFinset (fun j : Fin (m + 1) => range (mm j)),
          phase m mm ad t * Wt D m P b mm t h r a u v := by
  unfold ZD Wt
  rw [Complex.ofReal_sum]
  have hx : ∀ x ∈ (Ioc u v).filter (fun x => x % r = a % r),
      (((∏ j ∈ range (m + 1),
          (if sb (b j) ((P j).eval ((x : ℤ) + Dv D j h)) % mm j = ad j % mm j then (1 : ℝ) else 0)) *
        ∏ j ∈ range (m + 1), vMZ ((x : ℤ) + Dv D j h) : ℝ) : ℂ) =
      (∏ j : Fin (m + 1), (1 / (mm j : ℂ))) *
        ∑ t ∈ Fintype.piFinset (fun j : Fin (m + 1) => range (mm j)),
          phase m mm ad t *
          ((∏ j : Fin (m + 1),
            e ((t j : ℝ) * ((sb (b j) ((P j).eval ((x : ℤ) + Dv D j h)) : ℝ) / (mm j : ℝ)))) *
            ∏ j ∈ range (m + 1), (vMZ ((x : ℤ) + Dv D j h) : ℂ)) := by
    intro x _
    rw [Complex.ofReal_mul, ind_prod m mm ad (fun j => sb (b j) ((P j).eval ((x : ℤ) + Dv D j h))) hmm,
      Complex.ofReal_prod, mul_assoc, sum_mul]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    ring
  rw [sum_congr rfl hx, ← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]


/-! ### Pointwise bound at one selector -/

/-- `∏_j m_j⁻¹` (real). -/
noncomputable def Pr (m : ℕ) (mm : ℕ → ℕ) : ℝ := ∏ j ∈ range (m + 1), (1 / (mm j : ℝ))

theorem Pr_nonneg (m : ℕ) (mm : ℕ → ℕ) : 0 ≤ Pr m mm :=
  prod_nonneg fun _ _ => by positivity

theorem Pr_cast (m : ℕ) (mm : ℕ → ℕ) :
    (∏ j : Fin (m + 1), (1 / (mm j : ℂ))) = ((Pr m mm : ℝ) : ℂ) := by
  unfold Pr
  rw [Complex.ofReal_prod]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  exact Fin.prod_univ_eq_prod_range (fun j => 1 / (mm j : ℂ)) (m + 1)

theorem ddNum_le (D : ℕ → ℤ[X]) (m : ℕ) (P : ℕ → ℤ[X]) (b mm ad : ℕ → ℕ)
    (hmm : ∀ j ∈ range (m + 1), 1 ≤ mm j) {X : ℝ} (hX : 0 < X) (σ : ℕ × ℕ × ℕ × ℕ) (h : ℕ) :
    ddNum D m P b mm ad X σ h ≤
      Pr m mm * ddNum D m P b (fun _ => 1) ad X σ h +
      ∑ t ∈ (Fintype.piFinset (fun j : Fin (m + 1) => range (mm j))).erase 0,
        Pr m mm * (‖Wt D m P b mm t h σ.1 σ.2.1 σ.2.2.1 σ.2.2.2‖ / X) := by
  obtain ⟨r, a, u, v⟩ := σ
  dsimp only
  set T := Fintype.piFinset (fun j : Fin (m + 1) => range (mm j)) with hTdef
  have hT0 : (0 : Fin (m + 1) → ℕ) ∈ T := by
    rw [hTdef, Fintype.mem_piFinset]
    intro j
    have := hmm j (mem_range.mpr j.isLt)
    simp only [Pi.zero_apply, mem_range]
    omega
  have hZ := ZD_expand D m P b mm ad hmm h r a u v
  rw [← Finset.add_sum_erase T _ hT0, phase_zero, Wt_zero, one_mul, Pr_cast] at hZ
  set ZP := ZD D m P b (fun _ => 1) ad h r a u v with hZP
  set Zr := ZD D m P b mm ad h r a u v with hZr
  set sg := sigD D m h r a
  set Wd : ℝ := (v : ℝ) - u
  have hnum : (((Zr - Wd * sg * Pr m mm : ℝ)) : ℂ) =
      (Pr m mm : ℂ) * ((ZP : ℂ) - ((Wd * sg : ℝ) : ℂ)) +
        (Pr m mm : ℂ) * ∑ t ∈ T.erase 0, phase m mm ad t * Wt D m P b mm t h r a u v := by
    push_cast
    rw [hZ]
    push_cast
    ring
  have hnorm : |Zr - Wd * sg * Pr m mm| ≤
      Pr m mm * |ZP - Wd * sg| + ∑ t ∈ T.erase 0, Pr m mm * ‖Wt D m P b mm t h r a u v‖ := by
    have h1 : |Zr - Wd * sg * Pr m mm| = ‖(((Zr - Wd * sg * Pr m mm : ℝ)) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1, hnum]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Pr_nonneg m mm)]
      have : ((ZP : ℂ) - ((Wd * sg : ℝ) : ℂ)) = (((ZP - Wd * sg : ℝ)) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Pr_nonneg m mm)]
      refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Pr_nonneg m mm)) ?_
      rw [mul_sum]
      refine sum_le_sum fun t _ => ?_
      rw [norm_mul, phase_norm, one_mul]
  have hnum1 : ddNum D m P b (fun _ => 1) ad X (r, a, u, v) h = |ZP - Wd * sg| / X := by
    unfold ddNum
    simp [hZP, Wd, sg]
  have hnumm : ddNum D m P b mm ad X (r, a, u, v) h = |Zr - Wd * sg * Pr m mm| / X := by
    unfold ddNum Pr
    simp [hZr, Wd, sg, mul_assoc]
  rw [hnum1, hnumm, div_le_iff₀ hX]
  have e1 : (Pr m mm * (|ZP - Wd * sg| / X) +
      ∑ t ∈ T.erase 0, Pr m mm * (‖Wt D m P b mm t h r a u v‖ / X)) * X =
      Pr m mm * |ZP - Wd * sg| + ∑ t ∈ T.erase 0, Pr m mm * ‖Wt D m P b mm t h r a u v‖ := by
    rw [add_mul, sum_mul]
    congr 1
    · field_simp
    · exact sum_congr rfl fun t _ => by field_simp
  rw [e1]
  exact hnorm

/-! ### Supremum over selectors -/

theorem ddSup_nonneg (D : ℕ → ℤ[X]) (m : ℕ) (P : ℕ → ℤ[X]) (b mm ad : ℕ → ℕ) {X : ℝ}
    (hX : 0 < X) (C : ℝ) (h : ℕ) : 0 ≤ ddSup D m P b mm ad X C h :=
  Real.iSup_nonneg fun σ => by unfold ddNum; positivity

theorem twSup_nonneg (D : ℕ → ℤ[X]) (m : ℕ) (P : ℕ → ℤ[X]) (b mm : ℕ → ℕ)
    (t : Fin (m + 1) → ℕ) {X : ℝ} (hX : 0 < X) (C : ℝ) (h : ℕ) :
    0 ≤ twSup D m P b mm t X C h :=
  Real.iSup_nonneg fun σ => by positivity

theorem ddSup_le (D : ℕ → ℤ[X]) (m : ℕ) (P : ℕ → ℤ[X]) (b mm ad : ℕ → ℕ)
    (hmm : ∀ j ∈ range (m + 1), 1 ≤ mm j) {X : ℝ} (hX : 0 < X) (C : ℝ) (h : ℕ) :
    ddSup D m P b mm ad X C h ≤
      Pr m mm * ddSup D m P b (fun _ => 1) ad X C h +
      ∑ t ∈ (Fintype.piFinset (fun j : Fin (m + 1) => range (mm j))).erase 0,
        Pr m mm * twSup D m P b mm t X C h := by
  have hnn : 0 ≤ Pr m mm * ddSup D m P b (fun _ => 1) ad X C h +
      ∑ t ∈ (Fintype.piFinset (fun j : Fin (m + 1) => range (mm j))).erase 0,
        Pr m mm * twSup D m P b mm t X C h :=
    add_nonneg (mul_nonneg (Pr_nonneg m mm) (ddSup_nonneg D m P b _ ad hX C h))
      (sum_nonneg fun t _ => mul_nonneg (Pr_nonneg m mm) (twSup_nonneg D m P b mm t hX C h))
  refine Real.iSup_le (fun σ => ?_) hnn
  refine le_trans (ddNum_le D m P b mm ad hmm hX σ.1 h) (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left
      (le_ciSup (f := fun σ : Six.Sel X C => ddNum D m P b (fun _ => 1) ad X σ.1 h)
        (Set.finite_range _).bddAbove σ) (Pr_nonneg m mm)
  · refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (Pr_nonneg m mm)
    exact le_ciSup (f := fun σ : Six.Sel X C =>
      ‖Wt D m P b mm t h σ.1.1 σ.1.2.1 σ.1.2.2.1 σ.1.2.2.2‖ / X)
      (Set.finite_range _).bddAbove σ

/-! ### Norm -/

theorem ddNorm_eq (D : ℕ → ℤ[X]) (m H : ℕ) (s : ℝ) (g : ℕ → ℝ) :
    ddNorm D m H s g =
      (1 / (H : ℝ)) ^ (1 / s) * lp ((Icc 1 H).filter (fun h => Disc D m h ≠ 0)) s g := by
  unfold ddNorm lp
  rw [Real.mul_rpow (by positivity) (sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]

theorem ddNorm_le_sum (D : ℕ → ℤ[X]) (m : ℕ) (P : ℕ → ℤ[X]) (b mm ad : ℕ → ℕ)
    (hmm : ∀ j ∈ range (m + 1), 1 ≤ mm j) {X : ℝ} (hX : 0 < X) (C : ℝ) (H : ℕ) {s : ℝ}
    (hs : 1 ≤ s) :
    ddNorm D m H s (ddSup D m P b mm ad X C) ≤
      Pr m mm * ddNorm D m H s (ddSup D m P b (fun _ => 1) ad X C) +
      ∑ t ∈ (Fintype.piFinset (fun j : Fin (m + 1) => range (mm j))).erase 0,
        Pr m mm * ddNorm D m H s (twSup D m P b mm t X C) := by
  set S := (Icc 1 H).filter (fun h => Disc D m h ≠ 0)
  set c : ℝ := (1 / (H : ℝ)) ^ (1 / s)
  have hc : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  set T := (Fintype.piFinset (fun j : Fin (m + 1) => range (mm j))).erase 0
  have h1 : lp S s (ddSup D m P b mm ad X C) ≤
      lp S s (fun h => Pr m mm * ddSup D m P b (fun _ => 1) ad X C h +
        ∑ t ∈ T, Pr m mm * twSup D m P b mm t X C h) :=
    lp_mono S hs (fun h => ddSup_nonneg D m P b mm ad hX C h) (fun h => ddSup_le D m P b mm ad hmm hX C h)
  have h2 := lp_add S hs (fun h => Pr m mm * ddSup D m P b (fun _ => 1) ad X C h)
    (fun h => ∑ t ∈ T, Pr m mm * twSup D m P b mm t X C h)
  have h3 := lp_sum_le T S hs (fun t h => Pr m mm * twSup D m P b mm t X C h)
    (fun t h => mul_nonneg (Pr_nonneg m mm) (twSup_nonneg D m P b mm t hX C h))
  rw [lp_smul S hs (Pr_nonneg m mm)] at h2
  have h4 : ∑ t ∈ T, lp S s (fun h => Pr m mm * twSup D m P b mm t X C h) =
      ∑ t ∈ T, Pr m mm * lp S s (twSup D m P b mm t X C) :=
    sum_congr rfl fun t _ => lp_smul S hs (Pr_nonneg m mm) _
  rw [h4] at h3
  have h5 : lp S s (ddSup D m P b mm ad X C) ≤
      Pr m mm * lp S s (ddSup D m P b (fun _ => 1) ad X C) +
        ∑ t ∈ T, Pr m mm * lp S s (twSup D m P b mm t X C) :=
    le_trans h1 (le_trans h2 (add_le_add le_rfl h3))
  have h6 := mul_le_mul_of_nonneg_left h5 hc
  have e0 : ∀ g, ddNorm D m H s g = c * lp S s g := fun g => ddNorm_eq D m H s g
  simp only [e0]
  refine le_trans h6 (le_of_eq ?_)
  rw [mul_add, mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun t _ => by ring

/-! ### The reduction -/

theorem spec_of_nodes (hP : Node_distinct_prime) (hT : Node_distinct_twisted) :
    Spec_thm_distinct_deg_uncond := by
  intro m hm D d h0 hdeg he1 hd s hs η hη hηd hηe cD hcD hev P b mm ad hdig A hA C hC
  have hSet : Setup m D d s η cD := ⟨hm, h0, hdeg, he1, hd, hs, hη, hηd, hηe, hcD, hev⟩
  have hmm : ∀ j ∈ range (m + 1), 1 ≤ mm j := fun j hj => (hdig j hj).2.2.2.1
  have hdig1 : DigitData (range (m + 1)) P b (fun _ => 1) := fun j hj =>
    ⟨(hdig j hj).1, (hdig j hj).2.1, (hdig j hj).2.2.1, le_rfl, Nat.coprime_one_left _⟩
  obtain ⟨KP, XP, hKP⟩ := hP m D d s η cD hSet P b ad hdig1 A hA C hC
  obtain ⟨KT, XT, hKT⟩ := hT m D d s η cD hSet P b mm hdig A hA C hC
  refine ⟨Pr m mm * (KP + ((Fintype.piFinset (fun j : Fin (m + 1) => range (mm j))).erase 0).card
      * KT), max (max XP XT) 1, ?_⟩
  intro X hX H hH1 hH2
  have hXP : XP ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXT : XT ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX0 : 0 < X := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hX)
  refine le_trans (ddNorm_le_sum D m P b mm ad hmm hX0 C H hs) ?_
  have hp := hKP X hXP H hH1 hH2
  have ht : ∀ t ∈ (Fintype.piFinset (fun j : Fin (m + 1) => range (mm j))).erase 0,
      Pr m mm * ddNorm D m H s (twSup D m P b mm t X C) ≤ Pr m mm * (KT * Real.log X ^ (-A)) :=
    fun t ht => mul_le_mul_of_nonneg_left
      (hKT t (mem_of_mem_erase ht) (ne_of_mem_erase ht) X hXT H hH1 hH2) (Pr_nonneg m mm)
  calc _ ≤ Pr m mm * (KP * Real.log X ^ (-A)) +
        ∑ t ∈ (Fintype.piFinset (fun j : Fin (m + 1) => range (mm j))).erase 0,
          Pr m mm * (KT * Real.log X ^ (-A)) :=
        add_le_add (mul_le_mul_of_nonneg_left hp (Pr_nonneg m mm)) (sum_le_sum ht)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end H4P.SpecD5.DD
