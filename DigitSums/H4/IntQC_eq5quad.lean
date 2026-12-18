import Mathlib
import DigitSums.H4.IntQuadSkeleton

/-!
# Q8010b node `claimQ_eq5quad` (PR "Quadratics", the replacement of INT (5) at `d = 2`)

Proof route (simpler than PR l.66–70, and fully elementary in the single case `k = 1`):
* at `d = 2` every slot has `r = 2`, `j = 0`, `D = p_h - 2a_h ≥ 2A - 6λν > .1ν`, so NO slot is
  active (`C2.active = ∅`); hence `W ≡ 1`, `Z = 1`, and the `W/Z`-law is uniform on
  `[0,4X) × Mset` (the Fourier expansion of `W` in PR l.68 is trivial);
* the phase is `β M + f(x, M)` with `β = 2cv b^{a_h}/b^B`, `2X^{-.03} ≤ |β| ≤ 1/4`, and the tent
  terms `f = ∑ n_α f_α` are `O(X^{-.73})` uniformly (`p ≥ 2A ≥ 1.79ν`, `|α| ≤ 1`);
* the geometric sum over `M ∈ [X^{.05}, 2X^{.05}]` gives `≤ 1/(2|β|) ≤ X^{.03}/4`, against
  `#Mset ≥ X^{.05}/2`; the perturbation `f` costs `2π sup|f|`.
Saving: `X^{-.02}` (so `c1 = 1/50`, fixed before the regime; `C = 1`).
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntQ

open H4.Int (Prm Bands lam Aex Dl lmax HaightOK CPOK BandsOK Ctx Sched ForBands)

noncomputable section

/-- `‖e(s+t) - e(s)‖ ≤ 2π|t|`. -/
theorem eq5quad_e_lip (s t : ℝ) : ‖Spec.e (s + t) - Spec.e s‖ ≤ 2 * Real.pi * |t| := by
  have h1 : Spec.e (s + t) - Spec.e s = Spec.e s * (Spec.e t - 1) := by
    rw [H4.e_add]; ring
  rw [h1, norm_mul, H4.norm_e_eq_one, one_mul]
  have hz : Spec.e t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    unfold Spec.e; congr 1; push_cast; ring
  rw [hz, Complex.norm_exp_I_mul_ofReal_sub_one]
  have h2 : ‖(2 : ℝ) * Real.sin (2 * Real.pi * t / 2)‖
      = 2 * |Real.sin (2 * Real.pi * t / 2)| := by
    rw [Real.norm_eq_abs, abs_mul]; norm_num
  have h3 := Real.abs_sin_le_abs (x := 2 * Real.pi * t / 2)
  have h4 : |2 * Real.pi * t / 2| = Real.pi * |t| := by
    rw [show 2 * Real.pi * t / 2 = Real.pi * t by ring, abs_mul, abs_of_pos Real.pi_pos]
  calc ‖(2 : ℝ) * Real.sin (2 * Real.pi * t / 2)‖
      = 2 * |Real.sin (2 * Real.pi * t / 2)| := h2
    _ ≤ 2 * (Real.pi * |t|) := by rw [← h4]; linarith
    _ = 2 * Real.pi * |t| := by ring

/-- evaluation bound for a polynomial of degree `≤ 1`. -/
theorem eq5quad_eval1 (Q : ℤ[X]) (hQ : Q.natDegree ≤ 1) (c : ℤ) :
    |((Q.eval c : ℤ) : ℝ)| ≤ (|(Q.coeff 0 : ℝ)| + |(Q.coeff 1 : ℝ)|) * (1 + |(c : ℝ)|) := by
  have h : Q.eval c = Q.coeff 0 + Q.coeff 1 * c := by
    rw [Polynomial.eval_eq_sum_range' (n := 2) (by omega)]
    simp [Finset.sum_range_succ]
  rw [h]; push_cast
  have h0 := abs_nonneg ((Q.coeff 0 : ℝ))
  have h1 := abs_nonneg ((Q.coeff 1 : ℝ))
  have hc := abs_nonneg (c : ℝ)
  calc |(Q.coeff 0 : ℝ) + Q.coeff 1 * c| ≤ |(Q.coeff 0 : ℝ)| + |(Q.coeff 1 : ℝ) * c| :=
        abs_add_le _ _
    _ = |(Q.coeff 0 : ℝ)| + |(Q.coeff 1 : ℝ)| * |(c : ℝ)| := by rw [abs_mul]
    _ ≤ _ := by nlinarith

/-- the constant bounding the coefficients of `P'` and `P''`. -/
def eq5quad_K (P : ℤ[X]) : ℝ :=
  |((derivative P).coeff 0 : ℝ)| + |((derivative P).coeff 1 : ℝ)| +
    |((derivative (derivative P)).coeff 0 : ℝ)|

theorem eq5quad_K_nonneg (P : ℤ[X]) : 0 ≤ eq5quad_K P := by
  unfold eq5quad_K; positivity

theorem eq5quad_monos_mem (ct : Ctx) (hd : ct.d = 2) (hb : Fin ct.H)
    (α : (Fin ct.H → ℕ) × ℕ) (hα : α ∈ ct.monos hb) :
    (∑ h : Fin ct.H, α.1 h) + α.2 ≤ 1 := by
  unfold Ctx.monos at hα
  have := (Finset.mem_filter.1 hα).2
  rw [hd] at this
  simpa using this

theorem eq5quad_monos_card (ct : Ctx) (hd : ct.d = 2) (hb : Fin ct.H) :
    (ct.monos hb).card ≤ (ct.H + 1) * 2 := by
  have hsub : ct.monos hb ⊆ (insert (0 : Fin ct.H → ℕ)
      (Finset.univ.image fun j : Fin ct.H => (Pi.single j 1 : Fin ct.H → ℕ))) ×ˢ
      Finset.range 2 := by
    intro α hα
    have hs := eq5quad_monos_mem ct hd hb α hα
    rw [Finset.mem_product]
    refine ⟨?_, Finset.mem_range.2 (by omega)⟩
    by_cases h0 : ∀ j, α.1 j = 0
    · exact Finset.mem_insert.2 (Or.inl (funext h0))
    · push_neg at h0
      obtain ⟨j, hj⟩ := h0
      refine Finset.mem_insert.2 (Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_univ _, ?_⟩))
      have hle : ∀ j', α.1 j' ≤ ∑ h : Fin ct.H, α.1 h := fun j' =>
        Finset.single_le_sum (f := α.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j')
      funext j'
      by_cases hjj : j' = j
      · subst hjj
        simp only [Pi.single_eq_same]
        have := hle j'
        omega
      · rw [Pi.single_apply, if_neg hjj]
        have h2 : α.1 j + α.1 j' ≤ ∑ h : Fin ct.H, α.1 h := by
          have := Finset.sum_le_sum_of_subset (f := α.1)
            (Finset.subset_univ ({j, j'} : Finset (Fin ct.H)))
          rw [Finset.sum_pair (Ne.symm hjj)] at this
          exact this
        omega
  calc (ct.monos hb).card ≤ _ := Finset.card_le_card hsub
    _ = _ := Finset.card_product _ _
    _ ≤ (ct.H + 1) * 2 := by
      rw [Finset.card_range]
      apply Nat.mul_le_mul_right
      calc _ ≤ (Finset.univ.image fun j : Fin ct.H => (Pi.single j 1 : Fin ct.H → ℕ)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.univ : Finset (Fin ct.H)).card + 1 := by
            gcongr; exact Finset.card_image_le
        _ = ct.H + 1 := by simp

theorem eq5quad_q_nonneg (ct : Ctx) (i M : ℕ) : (0 : ℝ) ≤ (ct.q i M : ℝ) := by
  unfold Ctx.q; push_cast; positivity

/-- the tent coefficient `f_α` at `d = 2`: `|f_α| ≤ q_h K (1 + |c| + Qm) / b^p`. -/
theorem eq5quad_fco_le (ct : Ctx) (hd : ct.d = 2) (hb2 : 1 ≤ ct.b) (hh : Fin ct.H) (M p : ℕ)
    (c : ℤ) (α : (Fin ct.H → ℕ) × ℕ) (hα : α ∈ ct.monos hh) (Qm : ℝ) (hQm1 : 1 ≤ Qm)
    (hq : ∀ i : Fin ct.H, (ct.q i M : ℝ) ≤ Qm) (hQ : (ct.Q : ℝ) ≤ Qm) :
    |ct.fco hh M p c α| ≤ (ct.q hh M : ℝ) * (eq5quad_K ct.P * (1 + |(c : ℝ)|)
      + eq5quad_K ct.P * Qm) / (ct.b : ℝ) ^ p := by
  have hs := eq5quad_monos_mem ct hd hh α hα
  have hP : ct.P.natDegree = 2 := hd
  have hbp : (0 : ℝ) < (ct.b : ℝ) ^ p := by
    have : (0 : ℝ) < ct.b := by exact_mod_cast hb2
    positivity
  unfold Ctx.fco
  simp only
  set n := (∑ h : Fin ct.H, α.1 h) + α.2 with hn
  have hden : (1 : ℝ) ≤ (∏ h : Fin ct.H, ((α.1 h).factorial : ℝ)) * (α.2.factorial : ℝ) := by
    have h1 : 0 < ∏ h : Fin ct.H, (α.1 h).factorial :=
      Finset.prod_pos (fun i _ => Nat.factorial_pos _)
    have h2 : 0 < α.2.factorial := Nat.factorial_pos _
    have : (1 : ℕ) ≤ (∏ h : Fin ct.H, (α.1 h).factorial) * α.2.factorial :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero h1.ne' h2.ne')
    exact_mod_cast this
  have hmult : ((n.factorial : ℝ) / ((∏ h : Fin ct.H, ((α.1 h).factorial : ℝ)) *
      (α.2.factorial : ℝ))) ≤ 1 := by
    have hnf : n.factorial = 1 := by
      rcases (by omega : n = 0 ∨ n = 1) with h | h <;> rw [h] <;> rfl
    rw [hnf, Nat.cast_one, div_le_one (by linarith)]
    exact hden
  have hmult0 : 0 ≤ ((n.factorial : ℝ) / ((∏ h : Fin ct.H, ((α.1 h).factorial : ℝ)) *
      (α.2.factorial : ℝ))) := by positivity
  have hQ0 : (0 : ℝ) ≤ (ct.Q : ℝ) := Nat.cast_nonneg _
  have hpow : (∏ h : Fin ct.H, (ct.q h M : ℝ) ^ (α.1 h)) * (ct.Q : ℝ) ^ α.2 ≤ Qm ^ n := by
    calc (∏ h : Fin ct.H, (ct.q h M : ℝ) ^ (α.1 h)) * (ct.Q : ℝ) ^ α.2
        ≤ (∏ h : Fin ct.H, Qm ^ (α.1 h)) * Qm ^ α.2 := by
          apply mul_le_mul _ (pow_le_pow_left₀ hQ0 hQ _) (by positivity)
            (Finset.prod_nonneg fun i _ => by positivity)
          exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (eq5quad_q_nonneg ct i M) _)
            (fun i _ => pow_le_pow_left₀ (eq5quad_q_nonneg ct i M) (hq i) _)
      _ = Qm ^ n := by rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
  have hpow0 : 0 ≤ (∏ h : Fin ct.H, (ct.q h M : ℝ) ^ (α.1 h)) * (ct.Q : ℝ) ^ α.2 :=
    mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (eq5quad_q_nonneg ct i M) _)
      (pow_nonneg hQ0 _)
  have hK := eq5quad_K_nonneg ct.P
  have hhd : |(((hasseDeriv n (derivative ct.P)).eval c : ℤ) : ℝ)| * Qm ^ n
      ≤ eq5quad_K ct.P * (1 + |(c : ℝ)|) + eq5quad_K ct.P * Qm := by
    have hc0 := abs_nonneg (c : ℝ)
    have hQm0 : 0 ≤ Qm := by linarith
    rcases (by omega : n = 0 ∨ n = 1) with h0 | h1
    · rw [h0, hasseDeriv_zero', pow_zero, mul_one]
      have hdeg : (derivative ct.P).natDegree ≤ 1 :=
        (natDegree_derivative_le _).trans (by rw [hP])
      have := eq5quad_eval1 (derivative ct.P) hdeg c
      have hK1 : |((derivative ct.P).coeff 0 : ℝ)| + |((derivative ct.P).coeff 1 : ℝ)|
          ≤ eq5quad_K ct.P := by
        unfold eq5quad_K; have := abs_nonneg ((derivative (derivative ct.P)).coeff 0 : ℝ); linarith
      have : |(((derivative ct.P).eval c : ℤ) : ℝ)| ≤ eq5quad_K ct.P * (1 + |(c : ℝ)|) :=
        this.trans (mul_le_mul_of_nonneg_right hK1 (by positivity))
      nlinarith
    · rw [h1, hasseDeriv_one', pow_one]
      have hdeg : (derivative (derivative ct.P)).natDegree ≤ 0 := by
        have h1 := natDegree_derivative_le (derivative ct.P)
        have h2 : (derivative ct.P).natDegree ≤ 1 :=
          (natDegree_derivative_le _).trans (by rw [hP])
        omega
      rw [eq_C_of_natDegree_le_zero hdeg, eval_C]
      have hK1 : |((derivative (derivative ct.P)).coeff 0 : ℝ)| ≤ eq5quad_K ct.P := by
        unfold eq5quad_K
        have := abs_nonneg ((derivative ct.P).coeff 0 : ℝ)
        have := abs_nonneg ((derivative ct.P).coeff 1 : ℝ)
        linarith
      have : 0 ≤ eq5quad_K ct.P * (1 + |(c : ℝ)|) := by positivity
      nlinarith
  rw [abs_div, abs_of_pos hbp]
  apply div_le_div_of_nonneg_right _ hbp.le
  have hq0 := eq5quad_q_nonneg ct hh M
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hmult0,
    abs_of_nonneg (Finset.prod_nonneg fun (i : Fin ct.H) _ => pow_nonneg (eq5quad_q_nonneg ct i M) _),
    abs_of_nonneg (pow_nonneg hQ0 _)]
  have hA0 := abs_nonneg (((hasseDeriv n (derivative ct.P)).eval c : ℤ) : ℝ)
  calc (ct.q hh M : ℝ) * |(((hasseDeriv n (derivative ct.P)).eval c : ℤ) : ℝ)| *
        ((n.factorial : ℝ) / ((∏ h : Fin ct.H, ((α.1 h).factorial : ℝ)) * (α.2.factorial : ℝ))) *
        (∏ h : Fin ct.H, (ct.q h M : ℝ) ^ (α.1 h)) * (ct.Q : ℝ) ^ α.2
      = (ct.q hh M : ℝ) * (|(((hasseDeriv n (derivative ct.P)).eval c : ℤ) : ℝ)| *
        ((n.factorial : ℝ) / ((∏ h : Fin ct.H, ((α.1 h).factorial : ℝ)) * (α.2.factorial : ℝ))) *
        ((∏ h : Fin ct.H, (ct.q h M : ℝ) ^ (α.1 h)) * (ct.Q : ℝ) ^ α.2)) := by ring
    _ ≤ (ct.q hh M : ℝ) * (|(((hasseDeriv n (derivative ct.P)).eval c : ℤ) : ℝ)| * 1 * Qm ^ n) := by
        apply mul_le_mul_of_nonneg_left _ hq0
        exact mul_le_mul (mul_le_mul_of_nonneg_left hmult hA0) hpow hpow0 (by positivity)
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hq0
        rw [mul_one]; exact hhd

/-- at `d = 2` no slot is active: `D = p_h - 2a_h ≥ 2A - 6λν > .1ν`. -/
theorem eq5quad_active_empty (ct : Ctx) (hd : ct.d = 2)
    (hE : HaightOK ct.P.natDegree ct.pr.m ct.pr.E) (ha1 : lam ct.P.natDegree ≤ ct.pr.a0)
    (ha2 : ct.pr.a0 ≤ 2 * lam ct.P.natDegree) (hB : BandsOK ct.P ct.pr ct.ν ct.bd)
    (hν : 10 ≤ ct.ν) : ∀ τ ∈ C2.active ct, False := by
  intro τ hτ
  have hP : ct.P.natDegree = 2 := hd
  unfold C2.active Ctx.slots at hτ
  obtain ⟨hs, hpos, hlt⟩ := Finset.mem_filter.1 hτ
  obtain ⟨rj, -, hrj⟩ := Finset.mem_biUnion.1 hs
  split_ifs at hrj with hc
  · obtain ⟨h', hh', hh⟩ := Finset.mem_biUnion.1 hrj
    obtain ⟨is, -, rfl⟩ := Finset.mem_image.1 hh
    have hd' : ct.d = 2 := hd
    have hr : rj.1 = 2 := by omega
    have hj : rj.2 = 0 := by omega
    haveI : IsEmpty (Fin (rj.1 - 2)) := ⟨fun i => by have := i.2; omega⟩
    have hsum : ∑ i : Fin (rj.1 - 2), (ct.bd.a (is i) : ℤ) = 0 := by simp
    simp only at hlt
    rw [hsum, hj, hr, hd'] at hlt
    have hpge := H4.Int.claim_eq5_p_ge ct.P ct.pr ct.ν ct.bd hB h' (Finset.mem_range.1 hh')
    have hale := H4.Int.claim_eq5_a_le ct.P ct.pr ct.ν ct.bd hE ha1 ha2 hB h'
      (Finset.mem_range.1 hh')
    rw [hP] at hale
    have hlam : lam 2 = 1 / 2000 := by unfold lam; norm_num
    rw [hlam] at hale
    have hA : (0.9 : ℝ) * ct.ν < (Aex ct.ν : ℝ) + 1 := by
      unfold Aex; exact Nat.lt_floor_add_one _
    have hpge' : (2 * (Aex ct.ν : ℝ)) ≤ ct.bd.p h' := by exact_mod_cast hpge
    have hνr : (10 : ℝ) ≤ ct.ν := by exact_mod_cast hν
    push_cast at hlt
    unfold muQ at hlt
    linarith
  · simp at hrj

theorem eq5quad_Z (ct : Ctx) (hempty : ∀ τ ∈ C2.active ct, False) : C2.Z ct 1 = 1 := by
  haveI : IsEmpty (C2.active ct) := ⟨fun τ => hempty τ.1 τ.2⟩
  unfold C2.Z
  let n0 : C2.active ct → ℤ := fun τ => isEmptyElim τ
  have hu : ∀ n : C2.active ct → ℤ, n = n0 := fun n => _root_.funext fun τ => isEmptyElim τ
  rw [tsum_eq_single n0 (fun n hn => absurd (hu n) hn)]
  have hz : C2.zeroMode ct n0 := by intro r j; simp
  rw [if_pos hz]
  simp

theorem eq5quad_jw (ct : Ctx) (hempty : ∀ τ ∈ C2.active ct, False) (x : ℕ)
    (hx : x < 4 * ct.Xn) (M : ℕ) :
    C2.jw ct x M = 1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) := by
  unfold C2.jw
  rw [eq5quad_Z ct hempty]
  unfold C2.Wext
  rw [if_pos ⟨by positivity, by exact_mod_cast hx⟩]
  unfold C2.W
  rw [Finset.prod_eq_one (fun τ hτ => (hempty τ hτ).elim)]
  simp

/-- geometric sum over an interval with a small nonzero frequency. -/
theorem eq5quad_geom (β : ℝ) (hβ0 : 0 < |β|) (hβ1 : |β| ≤ 1 / 4) (lo hi : ℕ) :
    ‖∑ M ∈ Finset.Icc lo hi, Spec.e (β * M)‖ ≤ 1 / (2 * |β|) := by
  have hb := abs_le.1 hβ1
  have hd : H4.dist1 β = |β| := by
    unfold H4.dist1
    have : round β = 0 := by
      rw [round_eq, Int.floor_eq_zero_iff]
      constructor <;> linarith
    rw [this]; simp
  have hnz : ∀ z : ℤ, β ≠ z := by
    intro z hz
    have hz1 : |(z : ℝ)| ≤ 1 / 4 := hz ▸ hβ1
    have hz2 : |(z : ℝ)| < 1 := by linarith
    have hz3 : |z| < 1 := by exact_mod_cast hz2
    have hz0 : z = 0 := Int.abs_lt_one_iff.1 hz3
    rw [hz, hz0] at hβ0
    simp at hβ0
  rcases Nat.lt_or_ge hi lo with h | h
  · rw [Finset.Icc_eq_empty_of_lt h]; simp
  · have : Finset.Icc lo hi = Finset.Ico lo (lo + (hi + 1 - lo)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [this, ← hd]
    exact H4.norm_sum_e_le_inv β hnz lo _

/-- the averaging step: uniform weights, main frequency `β`, perturbation `f`. -/
theorem eq5quad_avg (S T : Finset ℕ) (w β ε G : ℝ) (f : ℕ → ℕ → ℝ) (hw : 0 ≤ w)
    (hG : ‖∑ M ∈ T, Spec.e (β * M)‖ ≤ G) (hf : ∀ x ∈ S, ∀ M ∈ T, |f x M| ≤ ε) :
    ‖∑ x ∈ S, ∑ M ∈ T, (w : ℂ) * Spec.e (β * M + f x M)‖
      ≤ w * S.card * (G + T.card * (2 * Real.pi * ε)) := by
  have hx : ∀ x ∈ S, ‖∑ M ∈ T, Spec.e (β * M + f x M)‖ ≤ G + T.card * (2 * Real.pi * ε) := by
    intro x hx
    have : ∑ M ∈ T, Spec.e (β * M + f x M) = ∑ M ∈ T, Spec.e (β * M)
        + ∑ M ∈ T, (Spec.e (β * M + f x M) - Spec.e (β * M)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun M _ => by ring
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add hG ?_)
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ (fun M hM => (eq5quad_e_lip _ _).trans ?_)
    exact mul_le_mul_of_nonneg_left (hf x hx M hM) (by positivity)
  calc ‖∑ x ∈ S, ∑ M ∈ T, (w : ℂ) * Spec.e (β * M + f x M)‖
      = ‖(w : ℂ) * ∑ x ∈ S, ∑ M ∈ T, Spec.e (β * M + f x M)‖ := by
        simp_rw [Finset.mul_sum]
    _ = w * ‖∑ x ∈ S, ∑ M ∈ T, Spec.e (β * M + f x M)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
    _ ≤ w * ∑ x ∈ S, ‖∑ M ∈ T, Spec.e (β * M + f x M)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw
    _ ≤ w * (S.card • (G + T.card * (2 * Real.pi * ε))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ hx) hw
    _ = _ := by rw [nsmul_eq_mul]; ring

set_option maxHeartbeats 2000000 in
/-- the core estimate at one scale, all "ν large" conditions as hypotheses. -/
theorem eq5quad_core (ct : Ctx) (hb : 2 ≤ ct.b) (hd : ct.d = 2) (hc : 0 < ct.P.leadingCoeff)
    (hE : HaightOK ct.P.natDegree ct.pr.m ct.pr.E) (ha1 : lam ct.P.natDegree ≤ ct.pr.a0)
    (ha2 : ct.pr.a0 ≤ 2 * lam ct.P.natDegree) (hB : BandsOK ct.P ct.pr ct.ν ct.bd)
    (hR : ∀ i : ℕ, (ct.R i : ℝ) ≤ ct.Xr ^ (0.01 : ℝ))
    (Hm : ℕ) (hH : ct.H ≤ Hm) (hν : 1000 ≤ ct.ν)
    (hX1 : 2 ≤ ct.Xr ^ (0.05 : ℝ))
    (hX2 : 8 * (ct.P.leadingCoeff : ℝ) ≤ ct.Xr ^ (0.0255 : ℝ))
    (hX3 : 13 * (4 * ((Hm : ℝ) + 1) * eq5quad_K ct.P * (6 + 2 * (Hm : ℝ))) ≤ ct.Xr ^ (0.7 : ℝ))
    (h : Fin ct.H) (p : ℕ) (hp : 2 * ct.A ≤ p) (v : ℤ) (hv : v ≠ 0)
    (hv' : (|v| : ℝ) ≤ ct.Xr ^ (0.002 : ℝ))
    (n : (Fin ct.H → ℕ) × ℕ → ℤ) (hn : ∀ α, (|n α| : ℝ) ≤ ct.Xr ^ (0.002 : ℝ))
    (u : Fin ct.H → ℕ) (hu : ∀ i, u i < ct.R i) :
    ‖∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, (C2.jw ct x M : ℂ) *
        Spec.e ((v : ℝ) * 2 * (ct.P.leadingCoeff : ℝ) * (ct.q h M : ℝ) / (ct.b : ℝ) ^ C2.B ct
          + ∑ α ∈ ct.monos h, (n α : ℝ) * ct.fco h M p
              ((x : ℤ) + ∑ i : Fin ct.H, (if i < h then ct.q i M * (u i : ℤ) else 0)) α)‖
      ≤ ct.Xr ^ (-(0.02 : ℝ)) := by
  have hempty := eq5quad_active_empty ct hd hE ha1 ha2 hB (by omega)
  have hMset : C2.Mset ct = Finset.Icc ⌈ct.Xr ^ (0.05 : ℝ)⌉₊ ⌊2 * ct.Xr ^ (0.05 : ℝ)⌋₊ := rfl
  have hXn : ((ct.Xn : ℕ) : ℝ) = ct.Xr := by simp [Ctx.Xn, Ctx.Xr]
  set X := ct.Xr with hXdef
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hb0 : (0 : ℝ) < ct.b := by linarith
  have hX1' : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hP : ct.P.natDegree = 2 := hd
  have hνr : (1000 : ℝ) ≤ ct.ν := by exact_mod_cast hν
  have hmono : ∀ a b' : ℝ, a ≤ b' → X ^ a ≤ X ^ b' := fun a b' hab =>
    Real.rpow_le_rpow_of_exponent_le hX1' hab
  have hlam : lam ct.P.natDegree = 1 / 2000 := by rw [hP]; unfold lam; norm_num
  have ha_le : ∀ i : ℕ, i < ct.H → (ct.bd.a i : ℝ) ≤ 0.0015 * ct.ν := by
    intro i hi
    have := H4.Int.claim_eq5_a_le ct.P ct.pr ct.ν ct.bd hE ha1 ha2 hB i hi
    rw [hlam] at this; linarith
  have hba : ∀ i : ℕ, i < ct.H → (ct.b : ℝ) ^ (ct.bd.a i) ≤ X ^ (0.0015 : ℝ) := fun i hi =>
    H4.Int.claim_eq5_powle ct.b ct.ν _ (by omega) _ (by linarith [ha_le i hi])
  have hB_le : (C2.B ct : ℝ) ≤ 0.03 * ct.ν := by
    unfold C2.B BexQ; exact Nat.floor_le (by positivity)
  have hB_ge : 0.029 * (ct.ν : ℝ) ≤ C2.B ct := by
    have : (0.03 : ℝ) * ct.ν < (C2.B ct : ℝ) + 1 := by
      unfold C2.B BexQ; exact Nat.lt_floor_add_one _
    linarith
  have hbB_le : (ct.b : ℝ) ^ (C2.B ct) ≤ X ^ (0.03 : ℝ) :=
    H4.Int.claim_eq5_powle ct.b ct.ν _ (by omega) _ (by linarith)
  have hbB_ge : X ^ (0.029 : ℝ) ≤ (ct.b : ℝ) ^ (C2.B ct) :=
    H4.Int.claim_eq5_powge ct.b ct.ν _ (by omega) _ hB_ge
  have hA_le : (ct.A : ℝ) ≤ 0.9 * ct.ν := by
    unfold Ctx.A Aex; exact Nat.floor_le (by positivity)
  have hA_ge : 0.9 * (ct.ν : ℝ) < ct.A + 1 := by
    unfold Ctx.A Aex; exact Nat.lt_floor_add_one _
  have hbp : X ^ (1.79 : ℝ) ≤ (ct.b : ℝ) ^ p := by
    apply H4.Int.claim_eq5_powge ct.b ct.ν _ (by omega)
    have : (2 * ct.A : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hQ : ((ct.Q : ℕ) : ℝ) ≤ X ^ (0.9 : ℝ) := by
    have : ((ct.Q : ℕ) : ℝ) = (ct.b : ℝ) ^ ct.A := by simp [Ctx.Q]
    rw [this]; exact H4.Int.claim_eq5_powle ct.b ct.ν _ (by omega) _ hA_le
  set Y := X ^ (0.05 : ℝ) with hY
  have hY0 : 0 < Y := by linarith
  have hMle : ∀ M ∈ C2.Mset ct, (M : ℝ) ≤ 2 * Y := fun M hM => by
    rw [hMset, Finset.mem_Icc] at hM
    exact (Nat.cast_le.2 hM.2).trans (Nat.floor_le (by positivity))
  have hcard : Y / 2 ≤ ((C2.Mset ct).card : ℝ) := by
    rw [hMset, Nat.card_Icc]
    have h1 : 2 * Y - 1 < (⌊2 * Y⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (⌈Y⌉₊ : ℝ) < Y + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : ⌈Y⌉₊ ≤ ⌊2 * Y⌋₊ + 1 := by
      have : (⌈Y⌉₊ : ℝ) ≤ ⌊2 * Y⌋₊ + 1 := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub h3]; push_cast; linarith
  have hcard0 : 0 < ((C2.Mset ct).card : ℝ) := by linarith
  have hqle : ∀ i : Fin ct.H, ∀ M ∈ C2.Mset ct, (ct.q i M : ℝ) ≤ 2 * X ^ (0.0515 : ℝ) := by
    intro i M hM
    have e1 : (ct.q i M : ℝ) = (ct.b : ℝ) ^ (ct.bd.a i) * M := by simp [Ctx.q]
    rw [e1]
    have e2 : X ^ (0.0515 : ℝ) = X ^ (0.0015 : ℝ) * Y := by
      rw [hY, ← Real.rpow_add hX0]; norm_num
    rw [e2]
    have h1 := mul_le_mul (hba i i.2) (hMle M hM) (Nat.cast_nonneg _) (by positivity)
    linarith
  have h2X : 2 * X ^ (0.0515 : ℝ) ≤ X ^ (0.9 : ℝ) := by
    calc 2 * X ^ (0.0515 : ℝ) ≤ Y * X ^ (0.0515 : ℝ) :=
          mul_le_mul_of_nonneg_right hX1 (by positivity)
      _ = X ^ (0.1015 : ℝ) := by rw [hY, ← Real.rpow_add hX0]; norm_num
      _ ≤ X ^ (0.9 : ℝ) := hmono _ _ (by norm_num)
  have hQm1 : (1 : ℝ) ≤ X ^ (0.9 : ℝ) := Real.one_le_rpow hX1' (by norm_num)
  have hX09 : X ^ (0.9 : ℝ) ≤ X := by simpa using hmono 0.9 1 (by norm_num)
  have hcor : ∀ x ∈ Finset.range (4 * ct.Xn), ∀ M ∈ C2.Mset ct,
      |((((x : ℤ) + ∑ i : Fin ct.H, (if i < h then ct.q i M * (u i : ℤ) else 0) : ℤ)) : ℝ)|
        ≤ (4 + Hm) * X := by
    intro x hx M hM
    have hx' : (x : ℝ) ≤ 4 * X := by
      have : x < 4 * ct.Xn := Finset.mem_range.1 hx
      have : (x : ℝ) < 4 * (ct.Xn : ℝ) := by exact_mod_cast this
      rw [hXn] at this; linarith
    have hterm : ∀ i : Fin ct.H,
        |(((if i < h then ct.q i M * (u i : ℤ) else 0 : ℤ)) : ℝ)| ≤ X := by
      intro i
      split_ifs
      · have hq0 := eq5quad_q_nonneg ct i M
        push_cast
        rw [abs_of_nonneg (by positivity)]
        have h1 := (hqle i M hM).trans h2X
        have h2 : (u i : ℝ) ≤ X ^ (0.01 : ℝ) := (Nat.cast_le.2 (hu i).le).trans (hR i)
        calc (ct.q i M : ℝ) * (u i : ℝ) ≤ X ^ (0.9 : ℝ) * X ^ (0.01 : ℝ) :=
              mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
          _ = X ^ (0.91 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
          _ ≤ X := by simpa using hmono 0.91 1 (by norm_num)
      · simp; linarith
    rw [Int.cast_add, Int.cast_sum]
    calc |(((x : ℤ) : ℝ)) + ∑ i : Fin ct.H, (((if i < h then ct.q i M * (u i : ℤ) else 0 : ℤ)) : ℝ)|
        ≤ |(((x : ℤ) : ℝ))| + ∑ i : Fin ct.H,
            |(((if i < h then ct.q i M * (u i : ℤ) else 0 : ℤ)) : ℝ)| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ 4 * X + ∑ _i : Fin ct.H, X := by
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
          exact add_le_add hx' (Finset.sum_le_sum fun i _ => hterm i)
      _ ≤ (4 + Hm) * X := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : (ct.H : ℝ) ≤ Hm := by exact_mod_cast hH
          nlinarith
  have hK0 : 0 ≤ eq5quad_K ct.P := eq5quad_K_nonneg _
  have hHm0 : (0 : ℝ) ≤ Hm := Nat.cast_nonneg _
  have hfb : ∀ x ∈ Finset.range (4 * ct.Xn), ∀ M ∈ C2.Mset ct,
      |∑ α ∈ ct.monos h, (n α : ℝ) * ct.fco h M p
              ((x : ℤ) + ∑ i : Fin ct.H, (if i < h then ct.q i M * (u i : ℤ) else 0)) α|
        ≤ X ^ (-(0.02 : ℝ)) / 13 := by
    intro x hx M hM
    have hc := hcor x hx M hM
    set cor : ℤ := (x : ℤ) + ∑ i : Fin ct.H, (if i < h then ct.q i M * (u i : ℤ) else 0)
      with hcor_def
    have hT : ∀ α ∈ ct.monos h, |(n α : ℝ) * ct.fco h M p cor α|
        ≤ X ^ (0.002 : ℝ) * (2 * X ^ (0.0515 : ℝ) * (eq5quad_K ct.P * ((6 + 2 * Hm) * X))
            / X ^ (1.79 : ℝ)) := by
      intro α hα
      rw [abs_mul]
      apply mul_le_mul (hn α) _ (abs_nonneg _) (by positivity)
      refine (eq5quad_fco_le ct hd (by omega) h M p cor α hα (X ^ (0.9 : ℝ)) hQm1
        (fun i => (hqle i M hM).trans h2X) hQ).trans ?_
      have hq0 := eq5quad_q_nonneg ct h M
      apply div_le_div₀ (by positivity) _ (by positivity) hbp
      apply mul_le_mul (hqle h M hM) _ (by positivity) (by positivity)
      have : (1 : ℝ) + |(cor : ℝ)| + X ^ (0.9 : ℝ) ≤ (6 + 2 * Hm) * X := by nlinarith
      nlinarith
    have hcardm : ((ct.monos h).card : ℝ) ≤ 2 * ((Hm : ℝ) + 1) := by
      have h1 := eq5quad_monos_card ct hd h
      have h2 : ((ct.monos h).card : ℝ) ≤ (ct.H + 1) * 2 := by exact_mod_cast h1
      have h3 : (ct.H : ℝ) ≤ Hm := by exact_mod_cast hH
      linarith
    have e : X ^ (0.002 : ℝ) * X ^ (0.0515 : ℝ) * X / X ^ (1.79 : ℝ) = X ^ (-(0.7365 : ℝ)) := by
      rw [← Real.rpow_add hX0, ← Real.rpow_add_one hX0.ne', ← Real.rpow_sub hX0]; norm_num
    calc |∑ α ∈ ct.monos h, (n α : ℝ) * ct.fco h M p cor α|
        ≤ ∑ α ∈ ct.monos h, |(n α : ℝ) * ct.fco h M p cor α| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _α ∈ ct.monos h, X ^ (0.002 : ℝ) * (2 * X ^ (0.0515 : ℝ) *
            (eq5quad_K ct.P * ((6 + 2 * Hm) * X)) / X ^ (1.79 : ℝ)) := Finset.sum_le_sum hT
      _ = ((ct.monos h).card : ℝ) * (X ^ (0.002 : ℝ) * (2 * X ^ (0.0515 : ℝ) *
            (eq5quad_K ct.P * ((6 + 2 * Hm) * X)) / X ^ (1.79 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * ((Hm : ℝ) + 1)) * (X ^ (0.002 : ℝ) * (2 * X ^ (0.0515 : ℝ) *
            (eq5quad_K ct.P * ((6 + 2 * Hm) * X)) / X ^ (1.79 : ℝ))) :=
          mul_le_mul_of_nonneg_right hcardm (by positivity)
      _ = (4 * ((Hm : ℝ) + 1) * eq5quad_K ct.P * (6 + 2 * (Hm : ℝ))) * X ^ (-(0.7365 : ℝ)) := by
          rw [← e]; ring
      _ ≤ (X ^ (0.7 : ℝ) / 13) * X ^ (-(0.7365 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      _ = X ^ (-(0.0365 : ℝ)) / 13 := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hX0]; norm_num
      _ ≤ X ^ (-(0.02 : ℝ)) / 13 := by
          have := hmono (-(0.0365 : ℝ)) (-(0.02 : ℝ)) (by norm_num); linarith
  -- the main frequency
  have hc1 : (1 : ℝ) ≤ (ct.P.leadingCoeff : ℝ) := by
    have : (1 : ℤ) ≤ ct.P.leadingCoeff := hc
    exact_mod_cast this
  set c : ℝ := (ct.P.leadingCoeff : ℝ) with hcdef
  have hc0 : 0 ≤ c := by linarith
  set β : ℝ := (v : ℝ) * 2 * c * (ct.b : ℝ) ^ (ct.bd.a h) / (ct.b : ℝ) ^ C2.B ct with hβ
  have hbB0 : 0 < (ct.b : ℝ) ^ C2.B ct := by positivity
  have hba1 : 1 ≤ (ct.b : ℝ) ^ (ct.bd.a h) := one_le_pow₀ hb1
  have hv1 : (1 : ℝ) ≤ |(v : ℝ)| := by
    have := Int.one_le_abs hv
    rw [← Int.cast_abs]; exact_mod_cast this
  have habsβ : |β| = |(v : ℝ)| * 2 * c * (ct.b : ℝ) ^ (ct.bd.a h) / (ct.b : ℝ) ^ C2.B ct := by
    rw [hβ, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hbB0,
      abs_of_pos (by positivity : (0 : ℝ) < (ct.b : ℝ) ^ (ct.bd.a h)),
      abs_of_nonneg hc0]
    norm_num
  have hnum_ge : 2 ≤ |(v : ℝ)| * 2 * c * (ct.b : ℝ) ^ (ct.bd.a h) := by
    have h3 : 1 ≤ |(v : ℝ)| * c := one_le_mul_of_one_le_of_one_le hv1 hc1
    have h4 : 1 ≤ (|(v : ℝ)| * c) * (ct.b : ℝ) ^ (ct.bd.a h) :=
      one_le_mul_of_one_le_of_one_le h3 hba1
    have h5 : |(v : ℝ)| * 2 * c * (ct.b : ℝ) ^ (ct.bd.a h)
        = 2 * ((|(v : ℝ)| * c) * (ct.b : ℝ) ^ (ct.bd.a h)) := by ring
    rw [h5]; linarith
  have hβ_ge : 2 / X ^ (0.03 : ℝ) ≤ |β| := by
    rw [habsβ]; exact div_le_div₀ (by positivity) hnum_ge hbB0 hbB_le
  have hβ0 : 0 < |β| := lt_of_lt_of_le (by positivity) hβ_ge
  have hβ_le : |β| ≤ 1 / 4 := by
    rw [habsβ]
    have hnum : |(v : ℝ)| * 2 * c * (ct.b : ℝ) ^ (ct.bd.a h)
        ≤ X ^ (0.002 : ℝ) * 2 * c * X ^ (0.0015 : ℝ) := by
      have s1 : |(v : ℝ)| * 2 * c ≤ X ^ (0.002 : ℝ) * 2 * c := by
        have := mul_le_mul_of_nonneg_right hv' (by norm_num : (0 : ℝ) ≤ 2)
        exact mul_le_mul_of_nonneg_right this hc0
      exact mul_le_mul s1 (hba h h.2) (by positivity)
        (mul_nonneg (mul_nonneg (by positivity) (by norm_num)) hc0)
    calc |(v : ℝ)| * 2 * c * (ct.b : ℝ) ^ (ct.bd.a h) / (ct.b : ℝ) ^ C2.B ct
        ≤ X ^ (0.002 : ℝ) * 2 * c * X ^ (0.0015 : ℝ) / X ^ (0.029 : ℝ) :=
          div_le_div₀ (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by norm_num)) hc0)
            (by positivity)) hnum (by positivity) hbB_ge
      _ = 2 * c * X ^ (-(0.0255 : ℝ)) := by
          have e3 : X ^ (0.002 : ℝ) * X ^ (0.0015 : ℝ) / X ^ (0.029 : ℝ)
              = X ^ (-(0.0255 : ℝ)) := by
            rw [← Real.rpow_add hX0, ← Real.rpow_sub hX0]; norm_num
          rw [← e3]; ring
      _ ≤ 1 / 4 := by
          have h1 : X ^ (0.0255 : ℝ) * X ^ (-(0.0255 : ℝ)) = 1 := by
            rw [← Real.rpow_add hX0]; norm_num
          have h2 : 0 < X ^ (-(0.0255 : ℝ)) := by positivity
          nlinarith
  have hG : ‖∑ M ∈ C2.Mset ct, Spec.e (β * M)‖ ≤ X ^ (0.03 : ℝ) / 4 := by
    rw [hMset]
    refine (eq5quad_geom β hβ0 hβ_le _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 2 ≤ |β| * X ^ (0.03 : ℝ) := by
      have := hβ_ge
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    linarith
  -- rewrite the sum
  have hrw : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, (C2.jw ct x M : ℂ) *
        Spec.e ((v : ℝ) * 2 * c * (ct.q h M : ℝ) / (ct.b : ℝ) ^ C2.B ct
          + ∑ α ∈ ct.monos h, (n α : ℝ) * ct.fco h M p
              ((x : ℤ) + ∑ i : Fin ct.H, (if i < h then ct.q i M * (u i : ℤ) else 0)) α)
      = ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ C2.Mset ct,
          (((1 / (4 * (ct.Xn : ℝ) * (C2.Mset ct).card)) : ℝ) : ℂ) *
          Spec.e (β * M + ∑ α ∈ ct.monos h, (n α : ℝ) * ct.fco h M p
              ((x : ℤ) + ∑ i : Fin ct.H, (if i < h then ct.q i M * (u i : ℤ) else 0)) α) := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun M _ => ?_
    rw [eq5quad_jw ct hempty x (Finset.mem_range.1 hx) M]
    congr 2
    have e1 : ((ct.q h M : ℤ) : ℝ) = (ct.b : ℝ) ^ (ct.bd.a h) * M := by simp [Ctx.q]
    rw [e1, hβ]; ring
  rw [hrw]
  refine (eq5quad_avg _ _ _ β (X ^ (-(0.02 : ℝ)) / 13) (X ^ (0.03 : ℝ) / 4)
    (fun x M => ∑ α ∈ ct.monos h, (n α : ℝ) * ct.fco h M p
              ((x : ℤ) + ∑ i : Fin ct.H, (if i < h then ct.q i M * (u i : ℤ) else 0)) α)
    (by positivity) hG hfb).trans ?_
  rw [Finset.card_range, hXn]
  push_cast
  rw [hXn]
  set N := ((C2.Mset ct).card : ℝ) with hN
  have e1 : 1 / (4 * X * N) * (4 * X) * (X ^ (0.03 : ℝ) / 4
      + N * (2 * Real.pi * (X ^ (-(0.02 : ℝ)) / 13)))
      = X ^ (0.03 : ℝ) / (4 * N) + 2 * Real.pi * (X ^ (-(0.02 : ℝ)) / 13) := by
    field_simp
  rw [e1]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hXc : X ^ (0.03 : ℝ) = X ^ (-(0.02 : ℝ)) * Y := by
    rw [hY, ← Real.rpow_add hX0]; norm_num
  have hXm : 0 < X ^ (-(0.02 : ℝ)) := by positivity
  have h1 : X ^ (0.03 : ℝ) / (4 * N) ≤ X ^ (-(0.02 : ℝ)) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), hXc]
    nlinarith
  have h2 : 2 * Real.pi * (X ^ (-(0.02 : ℝ)) / 13) ≤ X ^ (-(0.02 : ℝ)) / 2 := by
    nlinarith
  linarith

theorem claimQ_eq5quad_holds : claimQ_eq5quad := by
  intro b hb P hd hc
  refine ⟨1 / 50, by norm_num, ?_⟩
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨0, fun k _ _ => ⟨1 / 100, by norm_num, fun η1 hη1 hη1' =>
    ⟨1, one_pos, fun χ hχ hχ' => ?_⟩⟩⟩
  intro ν1 bands hbands
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  -- the number of bands is bounded (copy of the argument in `claimQ_L_growth_holds`)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  have hΔ : 0 < Dl P.natDegree pr := by
    unfold Dl lam; simp only [hpr]; positivity
  set Hmax : ℕ := ⌈4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr⌉₊ with hHmax
  have hHb : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax := by
    intro ν hν hCPν hν1
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν
    have tele : ∀ n, n < (bands ν).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν).top h : ℝ) - (bands ν).bot h) = (bands ν).top n - (bands ν).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν).H - 1) (by omega)
    rw [show (bands ν).H - 1 + 1 = (bands ν).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν).H,
        Dl P.natDegree pr * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
    have hCPr : (CP : ℝ) ≤ ν := by exact_mod_cast hCPν
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    push_cast at hcn hA
    have key : ((bands ν).H : ℝ) * (Dl P.natDegree pr * ν) ≤
        4 * (((P.natDegree : ℝ) + 1) * ν) := by
      nlinarith
    have hle : ((bands ν).H : ℝ) ≤ 4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  obtain ⟨νa, hνa⟩ := H4.Int.claim_eq5_large b hb 0.05 (by norm_num) 2
  obtain ⟨νb, hνb⟩ := H4.Int.claim_eq5_large b hb 0.0255 (by norm_num)
    (8 * (P.leadingCoeff : ℝ))
  obtain ⟨νc, hνc⟩ := H4.Int.claim_eq5_large b hb 0.7 (by norm_num)
    (13 * (4 * ((Hmax : ℝ) + 1) * eq5quad_K P * (6 + 2 * (Hmax : ℝ))))
  refine ⟨1, zero_le_one, max (max ν1 (max CP 1000)) (max νa (max νb νc)), ?_⟩
  intro ν hν h p hp _ v hv hv' n hn u hu
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hν1000 : 1000 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνb' : νb ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνc' : νc ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hR : ∀ i : ℕ, ((⟨b, P, pr, ν, bands ν⟩ : Ctx).R i : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) := by
    intro i
    show ((⌊((b : ℝ) ^ ν) ^ (χ ^ (2 * i) * η1)⌋₊ : ℕ) : ℝ) ≤ _
    refine (Nat.floor_le (by positivity)).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hb1)
    have : χ ^ (2 * i) ≤ 1 := pow_le_one₀ hχ.le hχ'.le
    nlinarith
  have key := eq5quad_core ⟨b, P, pr, ν, bands ν⟩ hb hd hc hE ha1 ha2 (hbands ν hν1) hR Hmax
    (hHb ν hν1 hνCP (by omega)) hν1000 (hνa ν hνa') (hνb ν hνb') (hνc ν hνc') h p hp v hv hv'
    n hn u hu
  refine le_of_le_of_eq key ?_
  show ((b : ℝ) ^ ν) ^ (-(0.02 : ℝ)) = 1 * ((b : ℝ) ^ ν) ^ (-(1 / 50 : ℝ))
  rw [one_mul]; norm_num

end

end H4.IntQ
