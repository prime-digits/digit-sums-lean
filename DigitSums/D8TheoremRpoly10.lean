import DigitSums.D8TheoremRpoly9

/-!
# D8 §4: Theorem R^poly — the conductor of the Siegel character (work package D8-R9)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
Section `sec:few` ("by the Landau–Page theorem, as Matthiesen, Teräväinen and Wang note after
their Def. 4.3, such a character is unique and real"; "The conductor of `χ̃` is `2^e q_o` with
`q_o ≥ 3` odd, since no real character of conductor `1`, `4` or `8` has a real zero in `(0,1)`").

* `LandauPageComplex`: the published input (McCurley 1984, Theorem 1, at real `s`).
* `siegel_real`: with `LandauPageComplex`, the character of a Siegel zero of level `w ≥ 2` is real.
* `sq_mod_two_pow`: every `a ≡ 1 (mod 8)` is a square modulo `2^e` (`e ≥ 3`).
* `not_isPrimitive_real_two_pow`: no real primitive character modulo `2^e`, `e ≥ 4`;
  `not_isPrimitive_two`: no primitive character modulo `2`.
* `siegel_conductor`: with `LandauPageComplex` and `NoRealZeroSmallConductor`, the conductor `q` of
  a Siegel zero of level `w ≥ 2` is `2^e q_o` with `q_o` odd and `q_o ≥ 3`.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8TheoremRpoly10

open Finset Real

/-! ## The published input -/

/-- **McCurley's zero-free region, at real `s`** (K. S. McCurley, *Explicit zero-free regions for
Dirichlet L-functions*, J. Number Theory 19 (1984), 7–32, Theorem 1; as restated in H. Kadiri,
*Explicit zero-free regions for Dirichlet L-functions*, arXiv:math/0510570, Theorem 2.2):
"Let `L_q(s)` be the product of the `φ(q)` Dirichlet L-functions formed with characters modulo `q`.
Let `M = max{q, q|Im s|, 10}` and `R = 9.645908801`. Then `L_q(s)` has at most a single zero in the
region `{s : Re s ≥ 1 - 1/(R log M)}`. The only possible zero in this region is a simple real zero
arising from an L-function formed with a real non-principal character modulo `q`."
(Classical, non-explicit form: Davenport, *Multiplicative Number Theory*, Ch. 14.)

Used here only at real `s = σ < 1` (so `M = max{q, 10}`) and for a non-real character: then
`L(σ, χ) ≠ 0` for `1 - 1/(R log max(q, 10)) ≤ σ < 1`. Mathlib's `LFunction χ` is the analytic
continuation of `Σ χ(n) n^{-s}` for `χ` modulo `q`, which is McCurley's `L(s, χ)`. -/
def LandauPageComplex : Prop :=
  ∀ q : ℕ, [NeZero q] → ∀ χ : DirichletCharacter ℂ q, (∃ a, (χ a).im ≠ 0) →
    ∀ σ : ℝ, 1 - 1 / (9.645908801 * Real.log (max q 10)) ≤ σ → σ < 1 →
      DirichletCharacter.LFunction χ (σ : ℂ) ≠ 0

/-- `R log max(q, 10) ≤ 1000 log w` for `q ≤ w`, `w ≥ 2`. -/
lemma region_compare {q : ℕ} {w : ℝ} (hw : 2 ≤ w) (hq : (q : ℝ) ≤ w) :
    9.645908801 * Real.log (max q 10) ≤ 1000 * Real.log w := by
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlw : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw
  have hM : Real.log ((max q 10 : ℕ) : ℝ) ≤ max (Real.log w) 9 := by
    rcases le_total q 10 with h | h
    · rw [max_eq_right h]
      have : Real.log ((10 : ℕ) : ℝ) ≤ (10 : ℝ) - 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (10 : ℕ) by norm_num)
        simpa using this
      exact le_max_of_le_right (by linarith)
    · rw [max_eq_left h]
      have hq0 : (0 : ℝ) < q := by have : (10 : ℕ) ≤ q := h; exact_mod_cast (by omega : 0 < q)
      exact le_max_of_le_left (Real.log_le_log hq0 hq)
  push_cast at hM ⊢
  rcases le_total (Real.log w) 9 with h | h
  · rw [max_eq_right h] at hM; nlinarith
  · rw [max_eq_left h] at hM; nlinarith

/-- **The Siegel character is real** (D8 §4: "by the Landau–Page theorem … such a character is
unique and real"), from `LandauPageComplex`, for `w ≥ 2`. -/
theorem siegel_real (hLP : LandauPageComplex) {w : ℝ} (hw : 2 ≤ w) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} {β : ℝ} (hS : D8TheoremRpoly.IsSiegelZero w q χ β) :
    ∀ a, (χ a).im = 0 := by
  obtain ⟨-, hqw, -, hβ, hβ1, hL⟩ := hS
  by_contra h
  push Not at h
  refine hLP q χ h β ?_ hβ1 hL
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hc := region_compare hw hqw
  have hpos : 0 < 9.645908801 * Real.log (max q 10) := by
    have : (1 : ℝ) < ((max q 10 : ℕ) : ℝ) := by
      have : 10 ≤ max q 10 := le_max_right _ _
      exact_mod_cast (by omega : 1 < max q 10)
    have := Real.log_pos this
    push_cast at this
    positivity
  have : 1 / (1000 * Real.log w) ≤ 1 / (9.645908801 * Real.log (max q 10)) :=
    one_div_le_one_div_of_le hpos hc
  linarith

/-! ## Squares modulo `2^e` -/

/-- **Every `a ≡ 1 (mod 8)` is a square modulo `2^e`** for `e ≥ 3`. -/
theorem sq_mod_two_pow (f : ℕ) : ∀ a : ℤ, a % 8 = 1 → ∃ v : ℤ, (2 ^ (f + 3) : ℤ) ∣ v ^ 2 - a := by
  induction f with
  | zero => intro a ha; exact ⟨1, by rw [show (2 : ℤ) ^ (0 + 3) = 8 by norm_num]; omega⟩
  | succ f ih =>
    intro a ha
    obtain ⟨v, k, hk⟩ := ih a ha
    have hv : v % 2 = 1 := by
      have h8 : (8 : ℤ) ∣ v ^ 2 - a := by
        refine dvd_trans ⟨2 ^ f, ?_⟩ ⟨k, hk⟩; rw [pow_add]; ring
      obtain ⟨c, hc⟩ := h8
      rcases Int.even_or_odd v with ⟨u, hu⟩ | ⟨u, hu⟩
      · exfalso
        have : v ^ 2 = 4 * (u * u) := by rw [hu]; ring
        omega
      · omega
    rcases Int.emod_two_eq_zero_or_one k with hk2 | hk2
    · obtain ⟨j, rfl⟩ : (2 : ℤ) ∣ k := Int.dvd_of_emod_eq_zero hk2
      exact ⟨v, j, by rw [hk, pow_succ]; ring⟩
    · refine ⟨v + 2 ^ (f + 2), ?_⟩
      obtain ⟨vk, hvk⟩ : (2 : ℤ) ∣ k + v := by omega
      refine ⟨vk + 2 ^ f, ?_⟩
      have : (v + 2 ^ (f + 2)) ^ 2 - a = (v ^ 2 - a) + 2 ^ (f + 3) * v + 2 ^ (2 * f + 4) := by ring
      rw [this, hk]
      have e1 : (2 : ℤ) ^ (f + 3) * k + 2 ^ (f + 3) * v = 2 ^ (f + 3) * (k + v) := by ring
      rw [e1, hvk]
      ring

/-! ## No real primitive character modulo `2^e`, `e ≥ 4`; none modulo `2` -/

lemma unit_real_sq_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hreal : ∀ a, (χ a).im = 0)
    (x : (ZMod N)ˣ) : χ (x : ZMod N) ^ 2 = 1 := by
  have h1 : χ (x : ZMod N) * χ ((x⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have n1 := DirichletCharacter.norm_le_one χ (x : ZMod N)
  have n2 := DirichletCharacter.norm_le_one χ ((x⁻¹ : (ZMod N)ˣ) : ZMod N)
  have hn : ‖χ (x : ZMod N)‖ = 1 := by
    have : ‖χ (x : ZMod N)‖ * ‖χ ((x⁻¹ : (ZMod N)ˣ) : ZMod N)‖ = 1 := by
      rw [← norm_mul, h1, norm_one]
    nlinarith [norm_nonneg (χ (x : ZMod N)), norm_nonneg (χ ((x⁻¹ : (ZMod N)ˣ) : ZMod N))]
  set z := χ (x : ZMod N)
  have hz : z = (z.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; exact hreal _)
  have hre : |z.re| = 1 := by
    rw [hz, Complex.norm_real, Real.norm_eq_abs] at hn; exact hn
  rw [hz]
  have : z.re ^ 2 = 1 := by rw [← sq_abs, hre]; norm_num
  exact_mod_cast this

/-- **No real primitive character modulo `2^e` for `e ≥ 4`**: such a character factors through `8`. -/
theorem not_isPrimitive_real_two_pow (f : ℕ) (χ : DirichletCharacter ℂ (2 ^ (f + 4)))
    (hreal : ∀ a, (χ a).im = 0) : ¬ χ.IsPrimitive := by
  intro hprim
  have h8 : 8 ∣ 2 ^ (f + 4) := ⟨2 ^ (f + 1), by rw [show f + 4 = 3 + (f + 1) by ring, pow_add]; norm_num⟩
  have hft : χ.FactorsThrough 8 := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := χ) h8]
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    -- `u ≡ 1 (mod 8)`
    have hu8 : ((u : ZMod (2 ^ (f + 4))).val : ℤ) % 8 = 1 := by
      have h := congrArg (fun x : (ZMod 8)ˣ => (x : ZMod 8)) hu
      simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one] at h
      rw [ZMod.castHom_apply] at h
      have h' : ((((u : ZMod (2 ^ (f + 4))).val : ℕ) : ZMod 8)) = 1 := by
        rw [← ZMod.cast_eq_val]; exact h
      have h3 := congrArg ZMod.val h'
      rw [ZMod.val_natCast] at h3
      have : (u : ZMod (2 ^ (f + 4))).val % 8 = 1 := by rw [h3]; rfl
      exact_mod_cast this
    obtain ⟨v, k, hk⟩ := sq_mod_two_pow (f + 1) _ hu8
    have hsq : ((v : ZMod (2 ^ (f + 4)))) ^ 2 = (u : ZMod (2 ^ (f + 4))) := by
      have : ((v ^ 2 - ((u : ZMod (2 ^ (f + 4))).val : ℤ) : ℤ) : ZMod (2 ^ (f + 4))) = 0 := by
        rw [hk, show f + 1 + 3 = f + 4 by ring]; push_cast
        rw [show ((2 : ZMod (2 ^ (f + 4))) ^ (f + 4)) = ((2 ^ (f + 4) : ℕ) : ZMod (2 ^ (f + 4))) by
          push_cast; rfl, ZMod.natCast_self, zero_mul]
      push_cast at this
      rw [ZMod.natCast_zmod_val] at this
      exact sub_eq_zero.1 this
    have hvu : IsUnit (v : ZMod (2 ^ (f + 4))) := by
      have : IsUnit ((v : ZMod (2 ^ (f + 4))) ^ 2) := by rw [hsq]; exact u.isUnit
      exact (isUnit_pow_iff (by norm_num)).1 this
    apply Units.ext
    rw [MulChar.coe_toUnitHom, Units.val_one, ← hsq, map_pow]
    have := unit_real_sq_one χ hreal hvu.unit
    rwa [IsUnit.unit_spec] at this
  have hle : χ.conductor ≤ 8 := Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).mpr hft)
  rw [hprim] at hle
  have : 2 ^ 4 ≤ 2 ^ (f + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **No primitive character modulo `2`.** -/
theorem not_isPrimitive_two (χ : DirichletCharacter ℂ 2) : ¬ χ.IsPrimitive := by
  intro hprim
  have hft : χ.FactorsThrough 1 := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := χ) (one_dvd 2)]
    intro u _
    have hu : u = 1 := by
      have : ∀ x : (ZMod 2)ˣ, x = 1 := by decide
      exact this u
    rw [MonoidHom.mem_ker, hu, map_one]
  have hle : χ.conductor ≤ 1 := Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).mpr hft)
  rw [hprim] at hle
  omega

/-! ## The conductor of the Siegel character -/

/-- **The conductor of the Siegel character** (D8 §4, proof of `thm:wg14-poly`: "The conductor of
`χ̃` is `2^e q_o` with `q_o ≥ 3` odd, since no real character of conductor `1`, `4` or `8` has a
real zero in `(0, 1)`"), from `LandauPageComplex` (realness) and `NoRealZeroSmallConductor`. -/
theorem siegel_conductor (hLP : LandauPageComplex)
    (hNR : D8TheoremRpoly3.NoRealZeroSmallConductor) {w : ℝ} (hw : 2 ≤ w) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} {β : ℝ} (hS : D8TheoremRpoly.IsSiegelZero w q χ β) :
    ∃ e qo : ℕ, q = 2 ^ e * qo ∧ Odd qo ∧ 3 ≤ qo := by
  have hreal := siegel_real hLP hw hS
  obtain ⟨-, -, hprim, hβ, hβ1, hL⟩ := hS
  have hβ0 : 0 < β := by
    have hlw : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw
    have := Real.log_two_gt_d9
    have hpos : (0 : ℝ) < 1000 * Real.log w := by linarith
    have : 1 / (1000 * Real.log w) < 1 := by
      rw [div_lt_one hpos]; linarith
    linarith
  obtain ⟨e, m, hm, hq⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne q)
  by_cases hm1 : m = 1
  · exfalso
    subst hm1
    rw [mul_one] at hq
    rcases e with _ | _ | _ | _ | f
    · exact hNR q (Or.inl (by simpa using hq)) χ hprim hreal β hβ0 hβ1 hL
    · subst hq; exact not_isPrimitive_two χ hprim
    · exact hNR q (Or.inr (Or.inl (by simpa using hq))) χ hprim hreal β hβ0 hβ1 hL
    · exact hNR q (Or.inr (Or.inr (by simpa using hq))) χ hprim hreal β hβ0 hβ1 hL
    · subst hq; exact not_isPrimitive_real_two_pow f χ hreal hprim
  · refine ⟨e, m, hq, hm, ?_⟩
    have := hm.pos
    rcases hm with ⟨k, hk⟩
    omega

end DigitSums.D8TheoremRpoly10

#print axioms DigitSums.D8TheoremRpoly10.siegel_real
#print axioms DigitSums.D8TheoremRpoly10.sq_mod_two_pow
#print axioms DigitSums.D8TheoremRpoly10.not_isPrimitive_real_two_pow
#print axioms DigitSums.D8TheoremRpoly10.not_isPrimitive_two
#print axioms DigitSums.D8TheoremRpoly10.siegel_conductor
