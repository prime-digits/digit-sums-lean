import DigitSums.H4P.HL.UR.CubeBox.IntMCMode
import DigitSums.H4P.HL.UR.CubeBox.IntMCD_Eq5Mode

/-!
# Duet D (20 Dec): `Eq5MCP`, part 2 — the coefficient of `x^{d-3} M^2` for the family

For the `S⁺` weight and `P̂ = P(m · + ρ₀)` (G3-CORNERS §4, "(5): for `P̂`"):
* `comp_lin_coeff_le` (PROVED): `|coeff_k p(m x + c)| ≤ Σ_t |p_t| (|m| + |c|)^t`;
* `Qh_coeff_le` (PROVED): `|coeff_k Q̂_i| ≤ m^i ‖P^{[i]}‖₁ (m + |ρ₀|)^d` (`ρ₀` enters the lower
  coefficients of `Q̂_i`, hence the offset exponent `η` of `Eq5MCP` is used, unlike `ModeMC`);
* `activeP_D2` (PROVED): an active `S⁺` slot `(2, j, j', D)` with `j' ≤ 1` has `D ≥ .898ν − 1`
  (its INT projection `(2, j, D)`, `j ≤ j'`, is INT-active, so `claim_eq5_slot2` applies);
* `psiP_coeff` (PROVED): `(P̂')^{[2]}` has `x^{d-3}`-coefficient `C(d-1, 2)(d-1+1) a_d m^d`
  (`ρ₀`-free, non-zero);
* `phaseP_poly` (PROVED): the phase `Φ_n + ψ̂` of a mode plus INT (5)'s quadratic term is the
  polynomial `Σ cfP i l x^i M^l`, `cfP (d-3) 2 = AP n 2 (d-3) + v b^{2a_h} c'/b^B`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMCD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4 H4.Int H4.IntU
open scoped Classical

noncomputable section

/-- multiplying by a linear polynomial multiplies a uniform coefficient bound by `|m| + |c|`. -/
theorem lin_mul_coeff_le (m c : ℤ) (r : ℤ[X]) (B : ℝ) (hr : ∀ k, |((r.coeff k : ℤ) : ℝ)| ≤ B)
    (k : ℕ) :
    |((((Polynomial.C m * X + Polynomial.C c) * r).coeff k : ℤ) : ℝ)|
      ≤ (|(m : ℝ)| + |(c : ℝ)|) * B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hr 0)
  have e : ((Polynomial.C m * X + Polynomial.C c) * r).coeff k
      = m * (X * r).coeff k + c * r.coeff k := by
    rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_C_mul]
  have hX : |((((X * r).coeff k : ℤ)) : ℝ)| ≤ B := by
    cases k with
    | zero => rw [coeff_X_mul_zero]; simpa using hB0
    | succ k => rw [coeff_X_mul]; exact hr k
  rw [e, Int.cast_add, Int.cast_mul, Int.cast_mul]
  have h1 := abs_add_le ((m : ℝ) * (((X * r).coeff k : ℤ) : ℝ)) ((c : ℝ) * ((r.coeff k : ℤ) : ℝ))
  rw [abs_mul, abs_mul] at h1
  have h2 : |(m : ℝ)| * |(((X * r).coeff k : ℤ) : ℝ)| ≤ |(m : ℝ)| * B :=
    mul_le_mul_of_nonneg_left hX (abs_nonneg _)
  have h3 : |(c : ℝ)| * |((r.coeff k : ℤ) : ℝ)| ≤ |(c : ℝ)| * B :=
    mul_le_mul_of_nonneg_left (hr k) (abs_nonneg _)
  linarith

theorem lin_pow_coeff_le (m c : ℤ) (t k : ℕ) :
    |((((Polynomial.C m * X + Polynomial.C c) ^ t).coeff k : ℤ) : ℝ)|
      ≤ (|(m : ℝ)| + |(c : ℝ)|) ^ t := by
  induction t generalizing k with
  | zero =>
      rw [pow_zero, coeff_one]
      split_ifs <;> simp
  | succ t ih =>
      rw [pow_succ', pow_succ']
      exact lin_mul_coeff_le m c _ _ (fun k => ih k) k

/-- `|coeff_k p(m x + c)| ≤ Σ_t |p_t| (|m| + |c|)^t`. -/
theorem comp_lin_coeff_le (p : ℤ[X]) (m c : ℤ) (k : ℕ) :
    |((((p.comp (Polynomial.C m * X + Polynomial.C c)).coeff k : ℤ)) : ℝ)|
      ≤ ∑ t ∈ range (p.natDegree + 1), |((p.coeff t : ℤ) : ℝ)| * (|(m : ℝ)| + |(c : ℝ)|) ^ t := by
  have e : p.comp (Polynomial.C m * X + Polynomial.C c)
      = ∑ t ∈ range (p.natDegree + 1),
          Polynomial.C (p.coeff t) * (Polynomial.C m * X + Polynomial.C c) ^ t := by
    rw [comp, eval₂_eq_sum_range]
  rw [e, finsetSum_coeff]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [coeff_C_mul]
  push_cast
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (lin_pow_coeff_le m c t k) (abs_nonneg _)

/-- the `ℓ¹` norm of the coefficients. -/
def l1 (p : ℤ[X]) : ℝ := ∑ t ∈ range (p.natDegree + 1), |((p.coeff t : ℤ) : ℝ)|

theorem l1_nonneg (p : ℤ[X]) : 0 ≤ l1 p := Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- the same with one power `R^d`, `R = |m| + |c| ≥ 1`, `deg p ≤ d`. -/
theorem comp_lin_coeff_le' (p : ℤ[X]) (m c : ℤ) (d : ℕ) (hp : p.natDegree ≤ d)
    (hR : 1 ≤ |(m : ℝ)| + |(c : ℝ)|) (k : ℕ) :
    |((((p.comp (Polynomial.C m * X + Polynomial.C c)).coeff k : ℤ)) : ℝ)|
      ≤ l1 p * (|(m : ℝ)| + |(c : ℝ)|) ^ d := by
  refine (comp_lin_coeff_le p m c k).trans ?_
  unfold l1
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t ht => ?_
  have ht' : t ≤ d := by have := Finset.mem_range.mp ht; omega
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR ht') (abs_nonneg _)

namespace MC

variable (ct : Ctx) (mf : ℕ)

/-- coefficients of `Q̂_i(x) = m^i P^{[i]}(m x + c)`. -/
theorem Qh_coeff_le (c : ℤ) (i k : ℕ) (hmf : 1 ≤ mf) :
    |((((IntMC.MC.Qh ct mf c i).coeff k : ℤ)) : ℝ)|
      ≤ (mf : ℝ) ^ i * (l1 (hasseDeriv i ct.P) * ((mf : ℝ) + |(c : ℝ)|) ^ ct.d) := by
  unfold IntMC.MC.Qh
  rw [coeff_C_mul]
  push_cast
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (mf : ℝ) ^ i)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hR : 1 ≤ |((mf : ℤ) : ℝ)| + |(c : ℝ)| := by
    have : (1 : ℝ) ≤ mf := by exact_mod_cast hmf
    push_cast
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ mf)]
    linarith [abs_nonneg (c : ℝ)]
  have := comp_lin_coeff_le' (hasseDeriv i ct.P) (mf : ℤ) c ct.d
    ((natDegree_hasseDeriv_le _ _).trans (by unfold Ctx.d; omega)) hR k
  push_cast at this
  rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ mf)] at this

/-- an active `S⁺` slot `(2, j, j', D)` with `j' ≤ 1` has `D ≥ .898 ν − 1` (as INT's `(2, j, D)`). -/
theorem activeP_D2 (hb : 1 ≤ ct.b) (hE : HaightOK ct.P.natDegree ct.pr.m ct.pr.E)
    (ha1 : lam ct.P.natDegree ≤ ct.pr.a0) (ha2 : ct.pr.a0 ≤ 2 * lam ct.P.natDegree)
    (hB : BandsOK ct.P ct.pr ct.ν ct.bd) (hlam : lam ct.P.natDegree ≤ 1 / 3000)
    (τ : ℕ × ℕ × ℕ × ℤ) (hτ : τ ∈ IntMC.MC.activeP ct) (hr : τ.1 = 2) (hj : τ.2.2.1 ≤ 1) :
    (898 / 1000 : ℝ) * ct.ν ≤ (τ.2.2.2 : ℝ) + 1 := by
  obtain ⟨hs, hjj, _⟩ := IntMC.MC.mem_slotsP ct (Finset.mem_filter.mp hτ).1
  have hact := (Finset.mem_filter.mp hτ).2
  have hjR : ((τ.2.1 : ℕ) : ℝ) ≤ ((τ.2.2.1 : ℕ) : ℝ) := by exact_mod_cast hjj
  have hνR : (0 : ℝ) ≤ ct.ν := Nat.cast_nonneg _
  have hmem : (τ.1, τ.2.1, τ.2.2.2) ∈ ct.active := by
    unfold Ctx.active
    refine Finset.mem_filter.mpr ⟨hs, hact.1, ?_⟩
    refine lt_of_lt_of_le hact.2 ?_
    apply mul_le_mul_of_nonneg_right _ hνR
    simp only
    linarith
  obtain ⟨h', hh', hD⟩ := claim_eq5_slot2 ct (τ.1, τ.2.1, τ.2.2.2) hmem hr
  have hj1 : τ.2.1 ≤ 1 := le_trans hjj hj
  have hpge : 2 * Aex ct.ν ≤ ct.bd.p h' := claim_eq5_p_ge ct.P ct.pr ct.ν ct.bd hB h' hh'
  have hale := claim_eq5_a_le ct.P ct.pr ct.ν ct.bd hE ha1 ha2 hB h' hh'
  have hA1 : (0.9 : ℝ) * ct.ν < Aex ct.ν + 1 := Nat.lt_floor_add_one _
  have hA : ct.A = Aex ct.ν := rfl
  simp only at hD
  rw [hD, hA]; push_cast
  have hj1' : ((τ.2.1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hj1
  have h0A : (0 : ℝ) ≤ Aex ct.ν := Nat.cast_nonneg _
  have : ((τ.2.1 : ℕ) : ℝ) * (Aex ct.ν : ℝ) ≤ Aex ct.ν := by nlinarith
  have hp' : (2 : ℝ) * Aex ct.ν ≤ ct.bd.p h' := by exact_mod_cast hpge
  have hl3 : 3 * lam ct.P.natDegree * ct.ν ≤ 1 / 1000 * ct.ν := by nlinarith
  linarith

/-- the `x^{d-3}` coefficient of `(P̂')^{[2]}`, `P̂ = P(m x + c)`: `C(d-1,2) a_d m^d (d-1+1)`. -/
theorem psiP_coeff (hmf : mf ≠ 0) (hd : 3 ≤ ct.d) (c : ℤ) :
    (hasseDeriv 2 (derivative (ct.P.comp (Polynomial.C (mf : ℤ) * X + Polynomial.C c)))).coeff
        (ct.d - 3) =
      ((ct.d - 3 + 2).choose 2 : ℤ) * (ct.P.leadingCoeff * (mf : ℤ) ^ ct.d) *
        (((ct.d - 3 + 2 : ℕ) : ℤ) + 1) := by
  have hm0 : (mf : ℤ) ≠ 0 := by exact_mod_cast hmf
  have hlin : (Polynomial.C (mf : ℤ) * X + Polynomial.C c).natDegree = 1 := natDegree_linear hm0
  have key := coeff_comp_degree_mul_degree (p := ct.P)
    (q := Polynomial.C (mf : ℤ) * X + Polynomial.C c) (by rw [hlin]; norm_num)
  rw [hlin, mul_one, leadingCoeff_linear hm0] at key
  unfold Ctx.d at hd ⊢
  rw [hasseDeriv_coeff, coeff_derivative, show ct.P.natDegree - 3 + 2 + 1 = ct.P.natDegree by
    omega, key]
  ring

end MC

/-- the coefficients of the phase `Φ_n + ψ̂` (mode `n` of `W⁺` plus INT (5)'s quadratic term). -/
def cfP (ct : Ctx) (mf : ℕ) (c : ℤ) (n : IntMC.MC.activeP ct → ℤ) (h : ℕ) (v : ℤ)
    (i l : ℕ) : ℝ :=
  IntMC.MC.AP ct mf c n l i + (if l = 2 then (v : ℝ) * (ct.b : ℝ) ^ (2 * ct.bd.a h) /
    (ct.b : ℝ) ^ ct.B *
    (((hasseDeriv 2 (derivative (ct.P.comp (Polynomial.C (mf : ℤ) * X + Polynomial.C c)))).coeff i
      : ℤ) : ℝ) else 0)

theorem phaseP_poly (ct : Ctx) (mf : ℕ) (hmf : mf ≠ 0) (hd2 : 2 ≤ ct.d) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)
    (n : IntMC.MC.activeP ct → ℤ) (h : ℕ) (v : ℤ) (x : ℤ) (M : ℕ) :
    IntMC.MC.PhiM ct mf ρ n x M +
      v * (ct.q h M : ℝ) ^ 2 *
        (((hasseDeriv 2 (derivative (IntMC.MC.labCtx ct mf ρ (lab0 q)).P)).eval x : ℤ) : ℝ) /
          (ct.b : ℝ) ^ ct.B
      = ∑ i ∈ range (ct.d + 1), ∑ l ∈ range (ct.d + 1),
          cfP ct mf (ρ (lab0 q)) n h v i l * (x : ℝ) ^ i * (M : ℝ) ^ l := by
  have hP := IntMC.MC.PhiM_poly ct mf ρ hmf n x M
  rw [hP]
  set Ph := ct.P.comp (Polynomial.C (mf : ℤ) * X + Polynomial.C (ρ (lab0 q))) with hPh
  have hlab : (IntMC.MC.labCtx ct mf ρ (lab0 q)).P = Ph := rfl
  rw [hlab]
  have hdeg : (hasseDeriv 2 (derivative Ph)).natDegree < ct.d + 1 := by
    have h1 := natDegree_hasseDeriv_le (derivative Ph) 2
    have h2 := natDegree_derivative_le Ph
    have h3 : Ph.natDegree ≤ ct.d := by
      rw [hPh]
      refine natDegree_comp_le.trans ?_
      have : (Polynomial.C (mf : ℤ) * X + Polynomial.C (ρ (lab0 q))).natDegree ≤ 1 :=
        natDegree_linear_le
      calc ct.P.natDegree * (Polynomial.C (mf : ℤ) * X + Polynomial.C (ρ (lab0 q))).natDegree
          ≤ ct.P.natDegree * 1 := Nat.mul_le_mul_left _ this
        _ = ct.d := by rw [mul_one]; rfl
    omega
  have hev : ((((hasseDeriv 2 (derivative Ph)).eval x : ℤ)) : ℝ)
      = ∑ i ∈ range (ct.d + 1), ((((hasseDeriv 2 (derivative Ph)).coeff i : ℤ)) : ℝ) * (x : ℝ) ^ i := by
    rw [eval_eq_sum_range' hdeg x]
    push_cast
    rfl
  have hq : (ct.q h M : ℝ) ^ 2 = (ct.b : ℝ) ^ (2 * ct.bd.a h) * (M : ℝ) ^ 2 := by
    unfold Ctx.q; push_cast; ring
  rw [hev, hq]
  have h2 : (2 : ℕ) ∈ range (ct.d + 1) := Finset.mem_range.mpr (by omega)
  set g : ℕ → ℝ := fun i => (v : ℝ) * (ct.b : ℝ) ^ (2 * ct.bd.a h) / (ct.b : ℝ) ^ ct.B *
    ((((hasseDeriv 2 (derivative Ph)).coeff i : ℤ)) : ℝ) with hg
  have e0 : ∀ i l, cfP ct mf (ρ (lab0 q)) n h v i l * (x : ℝ) ^ i * (M : ℝ) ^ l
      = IntMC.MC.AP ct mf (ρ (lab0 q)) n l i * (x : ℝ) ^ i * (M : ℝ) ^ l +
        (if l = 2 then g i else 0) * (x : ℝ) ^ i * (M : ℝ) ^ l := by
    intro i l
    unfold cfP
    rw [← hPh]
    ring
  simp_rw [e0, Finset.sum_add_distrib]
  have e1 : ∑ i ∈ range (ct.d + 1), ∑ l ∈ range (ct.d + 1),
      IntMC.MC.AP ct mf (ρ (lab0 q)) n l i * (x : ℝ) ^ i * (M : ℝ) ^ l
      = ∑ l ∈ range (ct.d + 1), ∑ i ∈ range (ct.d + 1),
      IntMC.MC.AP ct mf (ρ (lab0 q)) n l i * (x : ℝ) ^ i * (M : ℝ) ^ l := Finset.sum_comm
  have e2 : ∀ i, ∑ l ∈ range (ct.d + 1), (if l = 2 then g i else 0) * (x : ℝ) ^ i * (M : ℝ) ^ l
      = g i * (x : ℝ) ^ i * (M : ℝ) ^ 2 := by
    intro i
    rw [Finset.sum_eq_single_of_mem 2 h2]
    · rw [if_pos rfl]
    · intro l _ hl; rw [if_neg hl]; ring
  rw [e1, Finset.sum_congr rfl fun i _ => e2 i]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hg]
  ring

end

end H4P.HL.UR.DC.IntMCD
