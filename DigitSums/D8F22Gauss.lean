/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L025 (revision addressing R078 F2):
- Paper D8 §6.6, Lemma `lem:f22-gauss` (Imprimitive Gauss-sum vanishing):
  Both part (a) (`q₁ ∣ q` ⇒ `‖τ(χ; a, q)‖ ≤ |μ(q / q₁)| √q₁`, and `τ(χ; a, q) = 0` unless
  `gcd(q₁, q / q₁) = 1` and `q / q₁` is squarefree) and part (b) (`q₁ ∤ q` ⇒
  `∑_{c ∈ (ℤ/q'ℤ)ˣ} χ(c) e(a c / q) = 0` for `q' = lcm(q, q₁)`), proved unconditionally
  with standard axioms only.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/
import Mathlib
import DigitSums.D8TheoremRpoly10

set_option autoImplicit false

namespace DigitSums.D8F22Gauss

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- `e(t) = exp(2πi t)`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℤ) * (2 * Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]

private lemma e_nat (k : ℕ) : e (k : ℝ) = 1 := by
  simpa using e_int (k : ℤ)

private lemma e_mod_eq {a b : ℤ} {q : ℕ} (hq : 0 < q) (h : (q : ℤ) ∣ a - b) :
    e ((a : ℝ) / q) = e ((b : ℝ) / q) := by
  rcases h with ⟨k, hk⟩
  have h1 : (a : ℝ) / q = (b : ℝ) / q + (k : ℝ) := by
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hk' : (a : ℝ) - (b : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
    field_simp [hq']; linarith
  rw [h1, e_add, e_int, mul_one]

private lemma e_zmod_eq {q : ℕ} [NeZero q] (a : ℤ) (x y : ZMod q) (h : x = y) :
    e ((a : ℝ) * (x.val : ℝ) / q) = e ((a : ℝ) * (y.val : ℝ) / q) := by
  subst h; rfl

private lemma e_zmod_add {q : ℕ} [NeZero q] (a : ℤ) (x y : ZMod q) :
    e ((a : ℝ) * ((x + y).val : ℝ) / q) =
      e ((a : ℝ) * (x.val : ℝ) / q) * e ((a : ℝ) * (y.val : ℝ) / q) := by
  rw [← e_add]
  have hq : 0 < q := NeZero.pos q
  have hdvd : (q : ℤ) ∣ (a * ((x + y).val : ℤ) - a * ((x.val : ℤ) + (y.val : ℤ))) := by
    have hmod : (x + y).val = (x.val + y.val) % q := ZMod.val_add x y
    have hq' : (q : ℤ) ∣ (((x + y).val : ℤ) - ((x.val : ℤ) + (y.val : ℤ))) := by
      have hdiv : (((x.val + y.val) % q : ℕ) : ℤ) + (q : ℤ) * (((x.val + y.val) / q : ℕ) : ℤ) =
          (x.val : ℤ) + (y.val : ℤ) := by exact_mod_cast Nat.mod_add_div (x.val + y.val) q
      rw [hmod]
      refine ⟨-(((x.val + y.val) / q : ℕ) : ℤ), ?_⟩
      linarith
    rw [← mul_sub]; exact dvd_mul_of_dvd_right hq' a
  have h := e_mod_eq hq hdvd
  have h1 : ((a * ((x + y).val : ℤ) : ℤ) : ℝ) / q = (a : ℝ) * ((x + y).val : ℝ) / q := by
    push_cast; ring
  have h2 : ((a * ((x.val : ℤ) + (y.val : ℤ)) : ℤ) : ℝ) / q =
      (a : ℝ) * (x.val : ℝ) / q + (a : ℝ) * (y.val : ℝ) / q := by
    push_cast; ring
  rwa [h1, h2] at h

private lemma e_zmod_natCast {q : ℕ} [NeZero q] (a : ℤ) (n : ℕ) :
    e ((a : ℝ) * (((n : ZMod q).val : ℝ)) / q) = e ((a : ℝ) * (n : ℝ) / q) := by
  have hq : 0 < q := NeZero.pos q
  have hdvd : (q : ℤ) ∣ (a * ((n : ZMod q).val : ℤ) - a * (n : ℤ)) := by
    rw [ZMod.val_natCast, ← mul_sub]
    refine dvd_mul_of_dvd_right ⟨-((n / q : ℕ) : ℤ), ?_⟩ a
    have hdiv : ((n % q : ℕ) : ℤ) + (q : ℤ) * ((n / q : ℕ) : ℤ) = (n : ℤ) := by
      exact_mod_cast Nat.mod_add_div n q
    linarith
  have h := e_mod_eq hq hdvd
  have h1 : ((a * ((n : ZMod q).val : ℤ) : ℤ) : ℝ) / q = (a : ℝ) * ((n : ZMod q).val : ℝ) / q := by
    push_cast; ring
  have h2 : ((a * (n : ℤ) : ℤ) : ℝ) / q = (a : ℝ) * (n : ℝ) / q := by push_cast; ring
  rwa [h1, h2] at h

private lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma e_div_ne_one {a : ℤ} {p : ℕ} (hp : 1 < p) (hndvd : ¬ (p : ℤ) ∣ a) :
    e ((a : ℝ) / p) ≠ 1 := by
  intro h1
  unfold e at h1
  rw [Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨k, hk⟩
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hk' : (((a : ℝ) / p : ℝ) : ℂ) = (k : ℂ) := by
    have : (2 * (Real.pi : ℂ) * Complex.I) * (((a : ℝ) / p : ℝ) : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
      rw [mul_comm _ (k : ℂ)]; exact_mod_cast hk
    exact mul_left_cancel₀ hpi this
  have hkr : (a : ℝ) / p = (k : ℝ) := by exact_mod_cast hk'
  have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have ha : (a : ℝ) = (p : ℝ) * (k : ℝ) := by rw [← hkr, mul_div_cancel₀ _ hpne]
  have haZ : a = (p : ℤ) * k := by exact_mod_cast ha
  exact hndvd ⟨k, haZ⟩

/-- Abstract shift-invariance vanishing on a finite type: if `σ : α ≃ α` satisfies
`f (σ x) = ω * f x` for all `x` with `ω ≠ 1`, then `∑ x, f x = 0`. -/
private lemma sum_eq_zero_of_equiv_mul {α : Type*} [Fintype α] (σ : α ≃ α) (f : α → ℂ)
    (ω : ℂ) (hω : ω ≠ 1) (hshift : ∀ x, f (σ x) = ω * f x) :
    ∑ x : α, f x = 0 := by
  have h1 : ∑ x : α, f (σ x) = ∑ x : α, f x := Equiv.sum_comp σ f
  have h2 : ∑ x : α, f (σ x) = ω * ∑ x : α, f x := by
    simp_rw [hshift, ← Finset.mul_sum]
  have h3 : (ω - 1) * ∑ x : α, f x = 0 := by linear_combination h2.symm.trans h1
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hω)

/-! ## Definitions -/

/-- Imprimitive Gauss sum `τ(χ; a, q) = ∑_{c ∈ (ℤ/qℤ)ˣ} χ(c) e(a c / q)` for `q₁ ∣ q`. -/
noncomputable def tau {q₁ q : ℕ} [NeZero q₁] [NeZero q] (χ : DirichletCharacter ℂ q₁)
    (a : ℤ) (hq1 : q₁ ∣ q) : ℂ :=
  ∑ c : (ZMod q)ˣ, χ (ZMod.castHom hq1 (ZMod q₁) (c : ZMod q)) *
    e ((a : ℝ) * ((c : ZMod q).val : ℝ) / q)

/-- General character sum over `(ℤ/q'ℤ)ˣ` for `q' = lcm(q, q₁)`:
`∑_{c ∈ (ℤ/q'ℤ)ˣ} χ(c) e(a c / q)`. -/
noncomputable def imprimitiveSum {q₁ : ℕ} (q : ℕ) [NeZero q₁] [NeZero q]
    (χ : DirichletCharacter ℂ q₁) (a : ℤ) : ℂ :=
  letI : NeZero (Nat.lcm q q₁) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (NeZero.ne q₁)⟩
  ∑ c : (ZMod (Nat.lcm q q₁))ˣ,
    χ (ZMod.castHom (Nat.dvd_lcm_right q q₁) (ZMod q₁) (c : ZMod (Nat.lcm q q₁))) *
    e ((a : ℝ) * ((c : ZMod (Nat.lcm q q₁)).val : ℝ) / q)

/-- Ramanujan sum `c_m(a) = ∑_{c ∈ (ℤ/mℤ)ˣ} e(a c / m)`. -/
noncomputable def ramanujanSum (m : ℕ) [NeZero m] (a : ℤ) : ℂ :=
  ∑ c : (ZMod m)ˣ, e ((a : ℝ) * ((c : ZMod m).val : ℝ) / m)

/-! ## Helper 1: Ramanujan sum equals Möbius `μ(m)` when `gcd(a, m) = 1` -/

private lemma ramanujanSum_mul {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hcop : Nat.Coprime m₁ m₂) (a : ℤ) :
    haveI : NeZero (m₁ * m₂) := ⟨mul_ne_zero (NeZero.ne m₁) (NeZero.ne m₂)⟩
    ∃ a₁ a₂ : ℤ, Nat.Coprime a₁.natAbs m₁ ∧ Nat.Coprime a₂.natAbs m₂ ∧
      (Nat.Coprime a.natAbs (m₁ * m₂) →
        ramanujanSum (m₁ * m₂) a = ramanujanSum m₁ a₁ * ramanujanSum m₂ a₂) := by
  have : NeZero (m₁ * m₂) := ⟨mul_ne_zero (NeZero.ne m₁) (NeZero.ne m₂)⟩
  -- Pick `b₁, b₂ : ℤ` with `b₁ * m₂ + b₂ * m₁ = 1` by Bézout (`Nat.gcd_eq_gcd_ab`).
  let b₁ : ℤ := Nat.gcdB m₁ m₂
  let b₂ : ℤ := Nat.gcdA m₁ m₂
  have hbez : (m₁ : ℤ) * b₂ + (m₂ : ℤ) * b₁ = 1 := by
    have h := Nat.gcd_eq_gcd_ab m₁ m₂
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    linarith
  have hcop_b1 : Nat.Coprime b₁.natAbs m₁ := by
    have : IsCoprime b₁ (m₁ : ℤ) := ⟨(m₂ : ℤ), b₂, by linarith⟩
    exact Int.isCoprime_iff_nat_coprime.1 this
  have hcop_b2 : Nat.Coprime b₂.natAbs m₂ := by
    have : IsCoprime b₂ (m₂ : ℤ) := ⟨(m₁ : ℤ), b₁, by linarith⟩
    exact Int.isCoprime_iff_nat_coprime.1 this
  by_cases ha : Nat.Coprime a.natAbs (m₁ * m₂)
  · refine ⟨a * b₁, a * b₂, ?_, ?_, fun _ => ?_⟩
    · rw [Int.natAbs_mul]; exact (ha.coprime_mul_right_right).mul_left hcop_b1
    · rw [Int.natAbs_mul]; exact (ha.coprime_mul_left_right).mul_left hcop_b2
    · -- Use `Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv`
      let eCRT : (ZMod (m₁ * m₂))ˣ ≃ (ZMod m₁)ˣ × (ZMod m₂)ˣ :=
        (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).toEquiv.trans MulEquiv.prodUnits.toEquiv
      unfold ramanujanSum
      rw [← Equiv.sum_comp eCRT.symm, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ _ => ?_
      set c : (ZMod (m₁ * m₂))ˣ := eCRT.symm (c₁, c₂)
      have hc_pair : ZMod.chineseRemainder hcop (c : ZMod (m₁ * m₂)) = ((c₁ : ZMod m₁), (c₂ : ZMod m₂)) := by
        have h := Equiv.apply_symm_apply eCRT (c₁, c₂)
        have h1 : (ZMod.chineseRemainder hcop (c : ZMod (m₁ * m₂))).1 = (c₁ : ZMod m₁) :=
          congrArg (fun p : (ZMod m₁)ˣ × (ZMod m₂)ˣ => (p.1 : ZMod m₁)) h
        have h2 : (ZMod.chineseRemainder hcop (c : ZMod (m₁ * m₂))).2 = (c₂ : ZMod m₂) :=
          congrArg (fun p : (ZMod m₁)ˣ × (ZMod m₂)ˣ => (p.2 : ZMod m₂)) h
        exact Prod.ext h1 h2
      have hc1 : (((c : ZMod (m₁ * m₂)).val : ℕ) : ZMod m₁) = (c₁ : ZMod m₁) := by
        have := congrArg Prod.fst hc_pair
        rw [← ZMod.natCast_zmod_val (c : ZMod (m₁ * m₂)), map_natCast] at this
        exact this
      have hc2 : (((c : ZMod (m₁ * m₂)).val : ℕ) : ZMod m₂) = (c₂ : ZMod m₂) := by
        have := congrArg Prod.snd hc_pair
        rw [← ZMod.natCast_zmod_val (c : ZMod (m₁ * m₂)), map_natCast] at this
        exact this
      -- Key congruence: `c ≡ c₁ * (m₂ * b₁) + c₂ * (m₁ * b₂) (mod m₁ * m₂)`
      have hcong : ((m₁ * m₂ : ℕ) : ℤ) ∣
          (((c : ZMod (m₁ * m₂)).val : ℤ) -
            (((c₁ : ZMod m₁).val : ℤ) * (m₂ * b₁) + ((c₂ : ZMod m₂).val : ℤ) * (m₁ * b₂))) := by
        have hm1 : (m₁ : ℤ) ∣ (((c : ZMod (m₁ * m₂)).val : ℤ) -
            (((c₁ : ZMod m₁).val : ℤ) * (m₂ * b₁) + ((c₂ : ZMod m₂).val : ℤ) * (m₁ * b₂))) := by
          have hd1 : (m₁ : ℤ) ∣ (((c : ZMod (m₁ * m₂)).val : ℤ) - ((c₁ : ZMod m₁).val : ℤ)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            rw [hc1, ZMod.natCast_zmod_val, sub_self]
          have h2 : (((c : ZMod (m₁ * m₂)).val : ℤ) -
              (((c₁ : ZMod m₁).val : ℤ) * (m₂ * b₁) + ((c₂ : ZMod m₂).val : ℤ) * (m₁ * b₂))) =
              (((c : ZMod (m₁ * m₂)).val : ℤ) - ((c₁ : ZMod m₁).val : ℤ)) +
              (m₁ : ℤ) * (((c₁ : ZMod m₁).val : ℤ) * b₂ - ((c₂ : ZMod m₂).val : ℤ) * b₂) := by
            linear_combination -((c₁ : ZMod m₁).val : ℤ) * hbez
          rw [h2]; exact dvd_add hd1 (dvd_mul_right _ _)
        have hm2 : (m₂ : ℤ) ∣ (((c : ZMod (m₁ * m₂)).val : ℤ) -
            (((c₁ : ZMod m₁).val : ℤ) * (m₂ * b₁) + ((c₂ : ZMod m₂).val : ℤ) * (m₁ * b₂))) := by
          have hd2 : (m₂ : ℤ) ∣ (((c : ZMod (m₁ * m₂)).val : ℤ) - ((c₂ : ZMod m₂).val : ℤ)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            rw [hc2, ZMod.natCast_zmod_val, sub_self]
          have h2 : (((c : ZMod (m₁ * m₂)).val : ℤ) -
              (((c₁ : ZMod m₁).val : ℤ) * (m₂ * b₁) + ((c₂ : ZMod m₂).val : ℤ) * (m₁ * b₂))) =
              (((c : ZMod (m₁ * m₂)).val : ℤ) - ((c₂ : ZMod m₂).val : ℤ)) +
              (m₂ : ℤ) * (((c₂ : ZMod m₂).val : ℤ) * b₁ - ((c₁ : ZMod m₁).val : ℤ) * b₁) := by
            linear_combination -((c₂ : ZMod m₂).val : ℤ) * hbez
          rw [h2]; exact dvd_add hd2 (dvd_mul_right _ _)
        exact (hcop.isCoprime).mul_dvd hm1 hm2
      have hcong_a : ((m₁ * m₂ : ℕ) : ℤ) ∣
          (a * ((c : ZMod (m₁ * m₂)).val : ℤ) -
            a * (((c₁ : ZMod m₁).val : ℤ) * (m₂ * b₁) + ((c₂ : ZMod m₂).val : ℤ) * (m₁ * b₂))) := by
        rw [← mul_sub]; exact dvd_mul_of_dvd_right hcong a
      have heq := e_mod_eq (NeZero.pos (m₁ * m₂)) hcong_a
      rw [← e_add]
      have hm1ne : (m₁ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m₁
      have hm2ne : (m₂ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m₂
      have h1 : ((a * ((c : ZMod (m₁ * m₂)).val : ℤ) : ℤ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ) =
          (a : ℝ) * ((c : ZMod (m₁ * m₂)).val : ℝ) / ((m₁ * m₂ : ℕ) : ℝ) := by push_cast; ring
      have h2 : ((a * (((c₁ : ZMod m₁).val : ℤ) * (m₂ * b₁) + ((c₂ : ZMod m₂).val : ℤ) * (m₁ * b₂)) : ℤ) : ℝ) /
            ((m₁ * m₂ : ℕ) : ℝ) =
          ((a * b₁ : ℤ) : ℝ) * ((c₁ : ZMod m₁).val : ℝ) / m₁ +
          ((a * b₂ : ℤ) : ℝ) * ((c₂ : ZMod m₂).val : ℝ) / m₂ := by
        push_cast; field_simp [hm1ne, hm2ne]
      rwa [h1, h2] at heq
  · exact ⟨1, 1, Nat.coprime_one_left _, Nat.coprime_one_left _, fun h => absurd h ha⟩

private lemma ramanujanSum_prime {p : ℕ} (hp : p.Prime) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs p) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    ramanujanSum p a = -1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hndvd : ¬ (p : ℤ) ∣ a := by
    intro hdvd
    have : p ∣ a.natAbs := Int.natCast_dvd.mp hdvd
    have := Nat.dvd_gcd this dvd_rfl
    rw [hcop.gcd_eq_one] at this
    exact absurd (Nat.le_of_dvd one_pos this) (by have := hp.two_le; omega)
  have hsum_all : ∑ x : ZMod p, e ((a : ℝ) * (x.val : ℝ) / p) = 0 := by
    refine sum_eq_zero_of_equiv_mul (Equiv.addRight (1 : ZMod p))
      (fun x => e ((a : ℝ) * (x.val : ℝ) / p)) (e ((a : ℝ) / p))
      (e_div_ne_one hp.one_lt hndvd) fun x => ?_
    change e ((a : ℝ) * ((x + 1 : ZMod p).val : ℝ) / p) =
      e ((a : ℝ) / p) * e ((a : ℝ) * (x.val : ℝ) / p)
    rw [e_zmod_add, mul_comm]
    congr 1
    have h1 : ((1 : ZMod p).val : ℝ) = 1 := by
      haveI : Fact p.Prime := ⟨hp⟩
      simp [ZMod.val_one]
    rw [h1, mul_one]
  have hsum_split : ∑ x : ZMod p, e ((a : ℝ) * (x.val : ℝ) / p) =
      1 + ramanujanSum p a := by
    haveI : Fact p.Prime := ⟨hp⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    congr 1
    · simp [e]
    · unfold ramanujanSum
      symm
      refine Finset.sum_bij (fun (c : (ZMod p)ˣ) _ => (c : ZMod p)) ?_ ?_ ?_ ?_
      · intro c _; exact Finset.mem_erase.2 ⟨Units.ne_zero c, Finset.mem_univ _⟩
      · intro c₁ _ c₂ _ h; exact Units.ext h
      · intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.1 hx).1
        exact ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
  linear_combination hsum_all - hsum_split

private lemma ramanujanSum_prime_pow {p k : ℕ} (hp : p.Prime) {a : ℤ}
    (hcop : Nat.Coprime a.natAbs (p ^ k)) :
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    ramanujanSum (p ^ k) a = (μ (p ^ k) : ℂ) := by
  rcases k with _ | _ | k
  · -- `k = 0`: `p^0 = 1`
    simp only [pow_zero, ArithmeticFunction.moebius_apply_one, Int.cast_one]
    unfold ramanujanSum
    have h1 : (Finset.univ : Finset (ZMod 1)ˣ) = {1} := by
      ext x; simp only [mem_univ, mem_singleton, true_iff]; exact Subsingleton.elim x 1
    rw [h1, Finset.sum_singleton]
    have hz : ((1 : (ZMod 1)ˣ) : ZMod 1).val = 0 := (ZMod.val_eq_zero _).2 (Subsingleton.elim _ 0)
    rw [hz]; simp [e]
  · -- `k = 1`: `p^1 = p`, `∑_{c=1}^{p-1} e(a c / p) = -1`
    have hpow : p ^ 1 = p := pow_one p
    have hcop' : Nat.Coprime a.natAbs p := by rwa [hpow] at hcop
    have hres := ramanujanSum_prime hp hcop'
    have hmu : (μ (p ^ 1) : ℂ) = -1 := by rw [hpow, ArithmeticFunction.moebius_apply_prime hp]; push_cast; rfl
    rw [hmu]
    have heq : ∀ (m : ℕ) (hm : m = p), haveI : NeZero m := ⟨by rw [hm]; exact hp.ne_zero⟩;
        ramanujanSum m a = -1 := by
      intro m hm; subst hm; exact hres
    exact heq (p ^ 1) hpow
  · -- `k + 2 ≥ 2`: shift `c ↦ c + p^(k+1)` permutes `(ZMod (p^(k+2)))ˣ` and multiplies by `e(a / p) ≠ 1`
    have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero (k + 2) hp.ne_zero⟩
    have hndvd : ¬ (p : ℤ) ∣ a := by
      intro hdvd
      have : p ∣ a.natAbs := Int.natCast_dvd.mp hdvd
      have hpk : p ∣ p ^ (k + 2) := dvd_pow_self p (by omega)
      have := Nat.dvd_gcd this hpk
      rw [hcop.gcd_eq_one] at this
      exact absurd (Nat.le_of_dvd one_pos this) (by have := hp.two_le; omega)
    have hnsq : ¬ Squarefree (p ^ (k + 2)) := fun h =>
      hp.not_isUnit (h p ⟨p ^ k, by rw [pow_add]; ring⟩)
    have hmu0 : μ (p ^ (k + 2)) = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
    rw [hmu0]; simp only [Int.cast_zero]
    set s : ZMod (p ^ (k + 2)) := ((p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2)))
    -- Adding `s` preserves being a unit in `ZMod (p^(k+2))`
    have hunit : ∀ c : (ZMod (p ^ (k + 2)))ˣ, IsUnit ((c : ZMod (p ^ (k + 2))) + s) := by
      intro c
      rw [← ZMod.natCast_zmod_val ((c : ZMod (p ^ (k + 2))) + s), ZMod.isUnit_iff_coprime]
      have hc : Nat.Coprime (c : ZMod (p ^ (k + 2))).val (p ^ (k + 2)) := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact c.isUnit
      refine Nat.Coprime.pow_right (k + 2) ?_
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hp_dvd
      have hmod : ((c : ZMod (p ^ (k + 2))) + s).val % p = (c : ZMod (p ^ (k + 2))).val % p := by
        rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero _)), Nat.add_mod]
        have hs0 : s.val % p = 0 := by
          simp only [s, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero _))]
          exact Nat.mod_eq_zero_of_dvd (dvd_pow_self p (Nat.succ_ne_zero _))
        rw [hs0, add_zero, Nat.mod_mod]
      have hpc : p ∣ (c : ZMod (p ^ (k + 2))).val := Nat.dvd_of_mod_eq_zero (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd hp_dvd)
      have hcp : Nat.Coprime p (c : ZMod (p ^ (k + 2))).val :=
        (hc.coprime_dvd_right (dvd_pow_self p (Nat.succ_ne_zero _))).symm
      exact (hp.coprime_iff_not_dvd.1 hcp) hpc
    let f : (ZMod (p ^ (k + 2)))ˣ → (ZMod (p ^ (k + 2)))ˣ := fun c => (hunit c).unit
    have hfinj : Function.Injective f := by
      intro c₁ c₂ h
      have h1 : (c₁ : ZMod (p ^ (k + 2))) + s = (c₂ : ZMod (p ^ (k + 2))) + s := by
        simpa [f] using congrArg Units.val h
      exact Units.ext (add_right_cancel h1)
    let σ : (ZMod (p ^ (k + 2)))ˣ ≃ (ZMod (p ^ (k + 2)))ˣ :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
    refine sum_eq_zero_of_equiv_mul σ _ (e ((a : ℝ) / p)) (e_div_ne_one hp.one_lt hndvd) fun c => ?_
    change e ((a : ℝ) * (((c : ZMod (p ^ (k + 2))) + s).val : ℝ) / ((p ^ (k + 2) : ℕ) : ℝ)) =
      e ((a : ℝ) / p) * e ((a : ℝ) * ((c : ZMod (p ^ (k + 2))).val : ℝ) / ((p ^ (k + 2) : ℕ) : ℝ))
    rw [e_zmod_add, mul_comm]
    congr 1
    simp only [s]
    rw [e_zmod_natCast]
    congr 1
    have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    push_cast; field_simp [hpne]; ring

private lemma ramanujanSum_eq_moebius_aux (m : ℕ) (hm : m ≠ 0) {a : ℤ} (hcop : Nat.Coprime a.natAbs m) :
    haveI : NeZero m := ⟨hm⟩
    ramanujanSum m a = (μ m : ℂ) := by
  induction m using Nat.recOnPosPrimePosCoprime generalizing a with
  | zero => exact absurd rfl hm
  | one =>
    simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one]
    unfold ramanujanSum
    have h1 : (Finset.univ : Finset (ZMod 1)ˣ) = {1} := by
      ext x; simp only [mem_univ, mem_singleton, true_iff]; exact Subsingleton.elim x 1
    rw [h1, Finset.sum_singleton]
    have hz : ((1 : (ZMod 1)ˣ) : ZMod 1).val = 0 := (ZMod.val_eq_zero _).2 (Subsingleton.elim _ 0)
    rw [hz]; simp [e]
  | prime_pow p k hp hk => exact ramanujanSum_prime_pow hp hcop
  | coprime m₁ m₂ hm1 hm2 hcop12 ih1 ih2 =>
    haveI : NeZero m₁ := ⟨by omega⟩
    haveI : NeZero m₂ := ⟨by omega⟩
    obtain ⟨a₁, a₂, h1, h2, hmul⟩ := ramanujanSum_mul hcop12 a
    rw [hmul hcop, ih1 (by omega) h1, ih2 (by omega) h2,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop12]
    push_cast; rfl

/-- **Ramanujan sum = Möbius `μ(m)`** whenever `gcd(a, m) = 1`. -/
theorem ramanujanSum_eq_moebius (m : ℕ) [NeZero m] {a : ℤ} (hcop : Nat.Coprime a.natAbs m) :
    ramanujanSum m a = (μ m : ℂ) :=
  ramanujanSum_eq_moebius_aux m (NeZero.ne m) hcop

/-! ## Helper 2: Norm bound `‖τ(χ; a, q₁)‖ ≤ √q₁` via Parseval on `ZMod q₁` -/

set_option maxHeartbeats 400000 in
/-- For any Dirichlet character `χ` mod `q₁` (`q₁ ≥ 1`) and `gcd(a, q₁) = 1`,
`‖τ(χ; a, q₁)‖ ≤ √q₁` (via Parseval on `ZMod q₁`). -/
theorem norm_tau_self_le_sqrt {q₁ : ℕ} [NeZero q₁] (χ : DirichletCharacter ℂ q₁)
    {a : ℤ} (hcop : Nat.Coprime a.natAbs q₁) :
    ‖tau χ a dvd_rfl‖ ≤ Real.sqrt q₁ := by
  have hq1_pos : 0 < q₁ := NeZero.pos q₁
  -- First show `‖∑ c : (ZMod q₁)ˣ, χ c * e(b c / q₁)‖` is constant over `b : (ZMod q₁)ˣ`
  set G : ZMod q₁ → ℂ := fun b => ∑ c : (ZMod q₁)ˣ, χ c * e ((b.val : ℝ) * ((c : ZMod q₁).val : ℝ) / q₁)
  have hnorm_eq : ∀ b : (ZMod q₁)ˣ, ‖G b‖ = ‖G 1‖ := by
    intro b
    have hGb : G b = χ (b⁻¹ : (ZMod q₁)ˣ) * G 1 := by
      unfold G
      rw [Finset.mul_sum]
      rw [← Equiv.sum_comp (Equiv.mulLeft b⁻¹)]
      refine Finset.sum_congr rfl fun c _ => ?_
      change χ ((b⁻¹ * c : (ZMod q₁)ˣ) : ZMod q₁) *
          e (((b : ZMod q₁).val : ℝ) * (((b⁻¹ * c : (ZMod q₁)ˣ) : ZMod q₁).val : ℝ) / q₁) =
        χ (b⁻¹ : (ZMod q₁)ˣ) * (χ c * e (((1 : ZMod q₁).val : ℝ) * ((c : ZMod q₁).val : ℝ) / q₁))
      rw [Units.val_mul, map_mul, mul_assoc]
      congr 1
      have h1 : ((((b : ZMod q₁).val : ℤ) * (((b⁻¹ : (ZMod q₁)ˣ) * c : ZMod q₁).val : ℤ) : ℤ) : ℝ) / q₁ =
          ((b : ZMod q₁).val : ℝ) * (((b⁻¹ : (ZMod q₁)ˣ) * c : ZMod q₁).val : ℝ) / q₁ := by
        push_cast; ring
      have h2 : ((((1 : ZMod q₁).val : ℤ) * ((c : ZMod q₁).val : ℤ) : ℤ) : ℝ) / q₁ =
          ((1 : ZMod q₁).val : ℝ) * ((c : ZMod q₁).val : ℝ) / q₁ := by
        push_cast; ring
      have hcong : (q₁ : ℤ) ∣ (((b : ZMod q₁).val : ℤ) * (((b⁻¹ : (ZMod q₁)ˣ) * c : ZMod q₁).val : ℤ) -
          ((1 : ZMod q₁).val : ℤ) * ((c : ZMod q₁).val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp only [ZMod.natCast_zmod_val, one_mul, ← mul_assoc, Units.mul_inv, one_mul, sub_self]
      congr 1
      have he := e_mod_eq hq1_pos hcong
      rwa [h1, h2] at he
    rw [hGb, norm_mul]
    have hunit_norm : ‖χ (b⁻¹ : (ZMod q₁)ˣ)‖ = 1 := by
      have h1 := DirichletCharacter.norm_le_one χ (b⁻¹ : (ZMod q₁)ˣ)
      have h2 := DirichletCharacter.norm_le_one χ (b : (ZMod q₁)ˣ)
      have hm : ‖χ (b⁻¹ : (ZMod q₁)ˣ)‖ * ‖χ (b : (ZMod q₁)ˣ)‖ = 1 := by
        rw [← norm_mul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, norm_one]
      nlinarith [norm_nonneg (χ (b⁻¹ : (ZMod q₁)ˣ)), norm_nonneg (χ (b : (ZMod q₁)ˣ))]
    rw [hunit_norm, one_mul]
  -- Parseval on `ZMod q₁`: `∑ b : ZMod q₁, ‖G b‖^2 = q₁ * (card (ZMod q₁)ˣ)`
  have hparseval : ∑ b : ZMod q₁, ‖G b‖ ^ 2 = (q₁ : ℝ) * (Fintype.card (ZMod q₁)ˣ : ℝ) := by
    have hC : (∑ b : ZMod q₁, G b * starRingEnd ℂ (G b)) =
        ((q₁ : ℂ) * (Fintype.card (ZMod q₁)ˣ : ℂ)) := by
      have hexp : ∀ b : ZMod q₁, G b * starRingEnd ℂ (G b) =
          ∑ c₁ : (ZMod q₁)ˣ, ∑ c₂ : (ZMod q₁)ˣ,
            χ c₁ * starRingEnd ℂ (χ c₂) *
            e ((b.val : ℝ) * (((c₁ : ZMod q₁).val : ℝ) - ((c₂ : ZMod q₁).val : ℝ)) / q₁) := by
        intro b
        unfold G
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₂ _ => ?_
        rw [map_mul]
        have hconj : starRingEnd ℂ (e ((b.val : ℝ) * ((c₂ : ZMod q₁).val : ℝ) / q₁)) =
            e (-((b.val : ℝ) * ((c₂ : ZMod q₁).val : ℝ) / q₁)) := by
          unfold e
          rw [← Complex.exp_conj]
          congr 1; simp [Complex.conj_ofReal, map_ofNat]
        rw [hconj]
        have hmul : e ((b.val : ℝ) * ((c₁ : ZMod q₁).val : ℝ) / q₁) *
            e (-((b.val : ℝ) * ((c₂ : ZMod q₁).val : ℝ) / q₁)) =
            e ((b.val : ℝ) * (((c₁ : ZMod q₁).val : ℝ) - ((c₂ : ZMod q₁).val : ℝ)) / q₁) := by
          rw [← e_add]; congr 1; ring
        linear_combination (χ c₁ * starRingEnd ℂ (χ c₂)) * hmul
      simp_rw [hexp]
      rw [Finset.sum_comm]
      calc ∑ c₁ : (ZMod q₁)ˣ, ∑ b : ZMod q₁, ∑ c₂ : (ZMod q₁)ˣ,
              χ c₁ * starRingEnd ℂ (χ c₂) *
              e ((b.val : ℝ) * (((c₁ : ZMod q₁).val : ℝ) - ((c₂ : ZMod q₁).val : ℝ)) / q₁)
          = ∑ c₁ : (ZMod q₁)ˣ, ∑ c₂ : (ZMod q₁)ˣ, (χ c₁ * starRingEnd ℂ (χ c₂)) *
              ∑ b : ZMod q₁, e ((b.val : ℝ) * (((c₁ : ZMod q₁).val : ℝ) - ((c₂ : ZMod q₁).val : ℝ)) / q₁) := by
            refine Finset.sum_congr rfl fun c₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c₂ _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ c₁ : (ZMod q₁)ˣ, ∑ c₂ : (ZMod q₁)ˣ,
              if c₁ = c₂ then (q₁ : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
            by_cases h12 : c₁ = c₂
            · subst h12
              simp only [sub_self, mul_zero, zero_div, e, Complex.ofReal_zero, mul_zero,
                Complex.exp_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
                mul_one, ↓reduceIte]
              have hunit_norm : χ c₁ * starRingEnd ℂ (χ c₁) = 1 := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
                have h1 := DirichletCharacter.norm_le_one χ c₁
                have h2 := DirichletCharacter.norm_le_one χ (c₁⁻¹ : (ZMod q₁)ˣ)
                have hm : ‖χ c₁‖ * ‖χ (c₁⁻¹ : (ZMod q₁)ˣ)‖ = 1 := by
                  rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, norm_one]
                have hn : ‖χ c₁‖ = 1 := by nlinarith [norm_nonneg (χ c₁), norm_nonneg (χ (c₁⁻¹ : (ZMod q₁)ˣ))]
                rw [hn]; norm_num
              rw [hunit_norm, one_mul]
            · rw [if_neg h12]
              have hsum0 : ∑ b : ZMod q₁,
                  e ((b.val : ℝ) * (((c₁ : ZMod q₁).val : ℝ) - ((c₂ : ZMod q₁).val : ℝ)) / q₁) = 0 := by
                have hndvd : ¬ (q₁ : ℤ) ∣ (((c₁ : ZMod q₁).val : ℤ) - ((c₂ : ZMod q₁).val : ℤ)) := by
                  intro hdvd
                  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
                  push_cast at hdvd
                  simp only [ZMod.natCast_zmod_val, sub_eq_zero] at hdvd
                  exact h12 (Units.ext hdvd)
                have hq1_gt : 1 < q₁ := by
                  by_contra hle; push Not at hle
                  have hq1_1 : q₁ = 1 := by omega
                  subst hq1_1
                  exact h12 (Subsingleton.elim c₁ c₂)
                refine sum_eq_zero_of_equiv_mul (Equiv.addRight (1 : ZMod q₁)) _
                  (e ((((c₁ : ZMod q₁).val : ℝ) - ((c₂ : ZMod q₁).val : ℝ)) / q₁))
                  (by
                    have := e_div_ne_one hq1_gt hndvd
                    simpa using this) fun b => ?_
                dsimp only [Equiv.addRight, Equiv.coe_fn_mk]
                have hdvd : (q₁ : ℤ) ∣ (((b + 1).val : ℤ) * (((c₁ : ZMod q₁).val : ℤ) - ((c₂ : ZMod q₁).val : ℤ)) -
                    ((b.val : ℤ) + 1) * (((c₁ : ZMod q₁).val : ℤ) - ((c₂ : ZMod q₁).val : ℤ))) := by
                  rw [← sub_mul]
                  refine dvd_mul_of_dvd_left ?_ _
                  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
                  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
                have h := e_mod_eq hq1_pos hdvd
                rw [← e_add]
                have h1 : (((b + 1).val : ℤ) * (((c₁ : ZMod q₁).val : ℤ) - ((c₂ : ZMod q₁).val : ℤ)) : ℤ) / (q₁ : ℝ) =
                    ((b + 1).val : ℝ) * (((c₁ : ZMod q₁).val : ℝ) - ((c₂ : ZMod q₁).val : ℝ)) / q₁ := by
                  push_cast; ring
                have h2 : (((b.val : ℤ) + 1) * (((c₁ : ZMod q₁).val : ℤ) - ((c₂ : ZMod q₁).val : ℤ)) : ℤ) / (q₁ : ℝ) =
                    (((c₁ : ZMod q₁).val : ℝ) - ((c₂ : ZMod q₁).val : ℝ)) / q₁ +
                    (b.val : ℝ) * (((c₁ : ZMod q₁).val : ℝ) - ((c₂ : ZMod q₁).val : ℝ)) / q₁ := by
                  push_cast; ring
                rwa [h1, h2] at h
              rw [hsum0, mul_zero]
        _ = (q₁ : ℂ) * (Fintype.card (ZMod q₁)ˣ : ℂ) := by
            simp [Finset.sum_ite_eq, mul_comm]
    have hre := congrArg Complex.re hC
    have h1 : (∑ b : ZMod q₁, G b * starRingEnd ℂ (G b)).re = ∑ b : ZMod q₁, ‖G b‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [h1] at hre
    simpa using hre
  -- Now `card (ZMod q₁)ˣ * ‖G 1‖^2 ≤ ∑ b : ZMod q₁, ‖G b‖^2 = q₁ * card (ZMod q₁)ˣ`
  have hsub : (Finset.univ.image (fun b : (ZMod q₁)ˣ => (b : ZMod q₁))) ⊆ Finset.univ := Finset.subset_univ _
  have hle : (Fintype.card (ZMod q₁)ˣ : ℝ) * ‖G 1‖ ^ 2 ≤ (q₁ : ℝ) * (Fintype.card (ZMod q₁)ˣ : ℝ) := by
    calc (Fintype.card (ZMod q₁)ˣ : ℝ) * ‖G 1‖ ^ 2
        = ∑ b : (ZMod q₁)ˣ, ‖G (b : ZMod q₁)‖ ^ 2 := by
          simp_rw [hnorm_eq]; simp
      _ = ∑ x ∈ Finset.univ.image (fun b : (ZMod q₁)ˣ => (b : ZMod q₁)), ‖G x‖ ^ 2 := by
          rw [Finset.sum_image (fun x _ y _ h => Units.ext h)]
      _ ≤ ∑ x : ZMod q₁, ‖G x‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ = (q₁ : ℝ) * (Fintype.card (ZMod q₁)ˣ : ℝ) := hparseval
  have hcard_pos : (0 : ℝ) < (Fintype.card (ZMod q₁)ˣ : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨1⟩
  have hsq : ‖G 1‖ ^ 2 ≤ (q₁ : ℝ) := by nlinarith
  have hG1 : ‖G 1‖ ≤ Real.sqrt q₁ := (Real.le_sqrt (norm_nonneg _) (by positivity)).2 hsq
  -- Finally, `tau χ a dvd_rfl = G (a : ZMod q₁)` and `a` is a unit mod `q₁`
  have ha_unit : IsUnit (a : ZMod q₁) := by
    have hcopZ : IsCoprime a (q₁ : ℤ) := Int.isCoprime_iff_nat_coprime.2 (by simpa using hcop)
    rcases hcopZ with ⟨u, v, huv⟩
    refine isUnit_iff_exists_inv.2 ⟨(u : ZMod q₁), ?_⟩
    have h1 : ((u * a + v * (q₁ : ℤ) : ℤ) : ZMod q₁) = (1 : ZMod q₁) := by
      rw [huv, Int.cast_one]
    push_cast at h1
    simp only [ZMod.natCast_self, mul_zero, add_zero] at h1
    rwa [mul_comm] at h1
  have htau_eq : tau χ a dvd_rfl = G ha_unit.unit := by
    unfold tau G
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [ZMod.castHom_self, RingHom.id_apply, IsUnit.unit_spec]
    congr 1
    have hdvd : (q₁ : ℤ) ∣ (a * ((c : ZMod q₁).val : ℤ) - ((a : ZMod q₁).val : ℤ) * ((c : ZMod q₁).val : ℤ)) := by
      rw [← sub_mul]
      refine dvd_mul_of_dvd_left ?_ _
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, sub_self]
    have h := e_mod_eq hq1_pos hdvd
    have h1 : ((a * ((c : ZMod q₁).val : ℤ) : ℤ) : ℝ) / q₁ = (a : ℝ) * ((c : ZMod q₁).val : ℝ) / q₁ := by push_cast; ring
    have h2 : ((((a : ZMod q₁).val : ℤ) * ((c : ZMod q₁).val : ℤ) : ℤ) : ℝ) / q₁ = ((a : ZMod q₁).val : ℝ) * ((c : ZMod q₁).val : ℝ) / q₁ := by push_cast; ring
    rwa [h1, h2] at h
  rw [htau_eq, hnorm_eq ha_unit.unit]
  exact hG1

/-! ## Part (a) of Lemma `lem:f22-gauss` -/

/-- **Paper: D8 §6.6, Lemma `lem:f22-gauss` (a)**:
If `q₁ ∣ q` (`q₁, q ≥ 1`), `gcd(a, q) = 1`, and `χ` is a Dirichlet character mod `q₁`, then:
- `‖τ(χ; a, q)‖ ≤ |μ(q / q₁)| √q₁`, and
- `τ(χ; a, q) = 0` unless `gcd(q₁, q / q₁) = 1` and `Squarefree (q / q₁)`. -/
theorem lem_f22_gauss_a {q₁ q : ℕ} [NeZero q₁] [NeZero q]
    (χ : DirichletCharacter ℂ q₁) {a : ℤ} (hcop : Nat.Coprime a.natAbs q) (hq1 : q₁ ∣ q) :
    ‖tau χ a hq1‖ ≤ |(μ (q / q₁) : ℝ)| * Real.sqrt q₁ ∧
    (¬ (Nat.Coprime q₁ (q / q₁) ∧ Squarefree (q / q₁)) → tau χ a hq1 = 0) := by
  set q₂ := q / q₁
  have hq_eq : q = q₁ * q₂ := (Nat.mul_div_cancel' hq1).symm
  have hq₂_ne : q₂ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq_eq; exact NeZero.ne q hq_eq
  haveI : NeZero q₂ := ⟨hq₂_ne⟩
  by_cases hcop12 : Nat.Coprime q₁ q₂
  · -- `gcd(q₁, q₂) = 1`: CRT factorization into `τ(χ; a₁, q₁) * c_{q₂}(a₂)`!
    let b₁ : ℤ := Nat.gcdB q₁ q₂
    let b₂ : ℤ := Nat.gcdA q₁ q₂
    have hbez : (q₁ : ℤ) * b₂ + (q₂ : ℤ) * b₁ = 1 := by
      have := Nat.gcd_eq_gcd_ab q₁ q₂
      rw [hcop12.gcd_eq_one, Nat.cast_one] at this; linarith
    have hcop_b1 : Nat.Coprime b₁.natAbs q₁ := by
      have : IsCoprime b₁ (q₁ : ℤ) := ⟨(q₂ : ℤ), b₂, by linarith⟩
      exact Int.isCoprime_iff_nat_coprime.1 this
    have hcop_b2 : Nat.Coprime b₂.natAbs q₂ := by
      have : IsCoprime b₂ (q₂ : ℤ) := ⟨(q₁ : ℤ), b₁, by linarith⟩
      exact Int.isCoprime_iff_nat_coprime.1 this
    have hcop_a : Nat.Coprime a.natAbs (q₁ * q₂) := hq_eq ▸ hcop
    have ha1 : Nat.Coprime (a * b₁).natAbs q₁ := by
      rw [Int.natAbs_mul]; exact (hcop_a.coprime_mul_right_right).mul_left hcop_b1
    have ha2 : Nat.Coprime (a * b₂).natAbs q₂ := by
      rw [Int.natAbs_mul]; exact (hcop_a.coprime_mul_left_right).mul_left hcop_b2
    -- Factor `tau χ a hq1 = tau χ (a * b₁) dvd_rfl * ramanujanSum q₂ (a * b₂)`
    have hfac : tau χ a hq1 = tau χ (a * b₁) dvd_rfl * ramanujanSum q₂ (a * b₂) := by
      have hq2_dvd : q₂ ∣ q := by rw [hq_eq]; exact dvd_mul_left q₂ q₁
      let eCRT_ring : ZMod q ≃+* ZMod q₁ × ZMod q₂ :=
        (ZMod.ringEquivCongr hq_eq).trans (ZMod.chineseRemainder hcop12)
      have heCRT_apply : ∀ x : ZMod q,
          eCRT_ring x = (ZMod.castHom hq1 (ZMod q₁) x, ZMod.castHom hq2_dvd (ZMod q₂) x) := by
        intro x
        rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]
        rfl
      let eCRT : (ZMod q)ˣ ≃ (ZMod q₁)ˣ × (ZMod q₂)ˣ :=
        (Units.mapEquiv eCRT_ring.toMulEquiv).toEquiv.trans MulEquiv.prodUnits.toEquiv
      unfold tau ramanujanSum
      rw [← Equiv.sum_comp eCRT.symm, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c₂ _ => ?_
      set c : (ZMod q)ˣ := eCRT.symm (c₁, c₂)
      have hc_pair : eCRT_ring (c : ZMod q) = ((c₁ : ZMod q₁), (c₂ : ZMod q₂)) := by
        have h := Equiv.apply_symm_apply eCRT (c₁, c₂)
        have h1 : (eCRT_ring (c : ZMod q)).1 = (c₁ : ZMod q₁) :=
          congrArg (fun p : (ZMod q₁)ˣ × (ZMod q₂)ˣ => (p.1 : ZMod q₁)) h
        have h2 : (eCRT_ring (c : ZMod q)).2 = (c₂ : ZMod q₂) :=
          congrArg (fun p : (ZMod q₁)ˣ × (ZMod q₂)ˣ => (p.2 : ZMod q₂)) h
        exact Prod.ext h1 h2
      have hc1 : ZMod.castHom hq1 (ZMod q₁) (c : ZMod q) = (c₁ : ZMod q₁) := by
        have := congrArg Prod.fst hc_pair; rwa [heCRT_apply] at this
      have hc2 : ZMod.castHom hq2_dvd (ZMod q₂) (c : ZMod q) = (c₂ : ZMod q₂) := by
        have := congrArg Prod.snd hc_pair; rwa [heCRT_apply] at this
      simp only [hc1, ZMod.castHom_self, RingHom.id_apply]
      rw [mul_assoc]; congr 1
      have hcong : (q : ℤ) ∣
          (((c : ZMod q).val : ℤ) -
            (((c₁ : ZMod q₁).val : ℤ) * (q₂ * b₁) + ((c₂ : ZMod q₂).val : ℤ) * (q₁ * b₂))) := by
        have hm1 : (q₁ : ℤ) ∣ (((c : ZMod q).val : ℤ) -
            (((c₁ : ZMod q₁).val : ℤ) * (q₂ * b₁) + ((c₂ : ZMod q₂).val : ℤ) * (q₁ * b₂))) := by
          have h1 : (((c : ZMod q).val : ℕ) : ZMod q₁) = (c₁ : ZMod q₁) := by
            have := congrArg Prod.fst hc_pair
            rw [← ZMod.natCast_zmod_val (c : ZMod q), map_natCast] at this
            exact this
          have hd1 : (q₁ : ℤ) ∣ (((c : ZMod q).val : ℤ) - ((c₁ : ZMod q₁).val : ℤ)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            rw [h1, ZMod.natCast_zmod_val, sub_self]
          have h2 : (((c : ZMod q).val : ℤ) -
              (((c₁ : ZMod q₁).val : ℤ) * (q₂ * b₁) + ((c₂ : ZMod q₂).val : ℤ) * (q₁ * b₂))) =
              (((c : ZMod q).val : ℤ) - ((c₁ : ZMod q₁).val : ℤ)) +
              (q₁ : ℤ) * (((c₁ : ZMod q₁).val : ℤ) * b₂ - ((c₂ : ZMod q₂).val : ℤ) * b₂) := by
            linear_combination -((c₁ : ZMod q₁).val : ℤ) * hbez
          rw [h2]; exact dvd_add hd1 (dvd_mul_right _ _)
        have hm2 : (q₂ : ℤ) ∣ (((c : ZMod q).val : ℤ) -
            (((c₁ : ZMod q₁).val : ℤ) * (q₂ * b₁) + ((c₂ : ZMod q₂).val : ℤ) * (q₁ * b₂))) := by
          have h1 : (((c : ZMod q).val : ℕ) : ZMod q₂) = (c₂ : ZMod q₂) := by
            have := congrArg Prod.snd hc_pair
            rw [← ZMod.natCast_zmod_val (c : ZMod q), map_natCast] at this
            exact this
          have hd2 : (q₂ : ℤ) ∣ (((c : ZMod q).val : ℤ) - ((c₂ : ZMod q₂).val : ℤ)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
            rw [h1, ZMod.natCast_zmod_val, sub_self]
          have h2 : (((c : ZMod q).val : ℤ) -
              (((c₁ : ZMod q₁).val : ℤ) * (q₂ * b₁) + ((c₂ : ZMod q₂).val : ℤ) * (q₁ * b₂))) =
              (((c : ZMod q).val : ℤ) - ((c₂ : ZMod q₂).val : ℤ)) +
              (q₂ : ℤ) * (((c₂ : ZMod q₂).val : ℤ) * b₁ - ((c₁ : ZMod q₁).val : ℤ) * b₁) := by
            linear_combination -((c₂ : ZMod q₂).val : ℤ) * hbez
          rw [h2]; exact dvd_add hd2 (dvd_mul_right _ _)
        have hq_cast : (q : ℤ) = (q₁ : ℤ) * (q₂ : ℤ) := by exact_mod_cast hq_eq
        rw [hq_cast]
        exact (hcop12.isCoprime).mul_dvd hm1 hm2
      have hcong_a : (q : ℤ) ∣
          (a * ((c : ZMod q).val : ℤ) -
            a * (((c₁ : ZMod q₁).val : ℤ) * (q₂ * b₁) + ((c₂ : ZMod q₂).val : ℤ) * (q₁ * b₂))) := by
        rw [← mul_sub]; exact dvd_mul_of_dvd_right hcong a
      have heq := e_mod_eq (NeZero.pos q) hcong_a
      rw [← e_add]
      have hq1ne : (q₁ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q₁
      have hq2ne : (q₂ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q₂
      have h1 : ((a * ((c : ZMod q).val : ℤ) : ℤ) : ℝ) / (q : ℝ) =
          (a : ℝ) * ((c : ZMod q).val : ℝ) / (q : ℝ) := by push_cast; ring
      have h2 : ((a * (((c₁ : ZMod q₁).val : ℤ) * (q₂ * b₁) + ((c₂ : ZMod q₂).val : ℤ) * (q₁ * b₂)) : ℤ) : ℝ) /
            (q : ℝ) =
          ((a * b₁ : ℤ) : ℝ) * ((c₁ : ZMod q₁).val : ℝ) / q₁ +
          ((a * b₂ : ℤ) : ℝ) * ((c₂ : ZMod q₂).val : ℝ) / q₂ := by
        rw [hq_eq]; push_cast; field_simp [hq1ne, hq2ne]
      rwa [h1, h2] at heq
    rw [hfac, ramanujanSum_eq_moebius q₂ ha2]
    refine ⟨?_, fun hnot => ?_⟩
    · rw [norm_mul, Complex.norm_intCast, mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_tau_self_le_sqrt χ ha1) (abs_nonneg _)
    · have hnsq : ¬ Squarefree q₂ := fun hsq => hnot ⟨hcop12, hsq⟩
      have hmu0 : μ q₂ = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
      simp [hmu0]
  · -- `¬ Nat.Coprime q₁ q₂`: pick a prime `p ∣ gcd(q₁, q₂)` and shift `c ↦ c + q / p`!
    have hzero : tau χ a hq1 = 0 := by
      have hgcd_ne : Nat.gcd q₁ q₂ ≠ 1 := hcop12
      obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hgcd_ne
      have hp1 : p ∣ q₁ := dvd_trans hpgcd (Nat.gcd_dvd_left q₁ q₂)
      have hp2 : p ∣ q₂ := dvd_trans hpgcd (Nat.gcd_dvd_right q₁ q₂)
      have hpq : p ∣ q := dvd_trans hp1 hq1
      set s_nat := q / p
      have hqs : q = p * s_nat := (Nat.mul_div_cancel' hpq).symm
      have hq1_dvd_s : q₁ ∣ s_nat := by
        rcases hp2 with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have : p * s_nat = p * (q₁ * k) := by rw [← hqs, hq_eq, hk]; ring
        exact Nat.eq_of_mul_eq_mul_left hp.pos this
      have hndvd : ¬ (p : ℤ) ∣ a := by
        intro hdvd
        have : p ∣ a.natAbs := Int.natCast_dvd.mp hdvd
        have := Nat.dvd_gcd this hpq
        rw [hcop.gcd_eq_one] at this
        exact absurd (Nat.le_of_dvd one_pos this) (by have := hp.two_le; omega)
      set s : ZMod q := (s_nat : ZMod q)
      have hunit : ∀ c : (ZMod q)ˣ, IsUnit ((c : ZMod q) + s) := by
        intro c
        rw [← ZMod.natCast_zmod_val ((c : ZMod q) + s), ZMod.isUnit_iff_coprime]
        have hc : Nat.Coprime (c : ZMod q).val q := by
          rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact c.isUnit
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd hne
        have hr1 : r ∣ ((c : ZMod q) + s).val := dvd_trans hrg (Nat.gcd_dvd_left _ _)
        have hrq : r ∣ q := dvd_trans hrg (Nat.gcd_dvd_right _ _)
        have hrs : r ∣ s_nat := by
          by_cases hrp : r = p
          · subst hrp; exact dvd_trans hp1 hq1_dvd_s
          · rw [hqs] at hrq
            exact (hr.dvd_mul.1 hrq).resolve_left (fun h => hrp ((Nat.prime_dvd_prime_iff_eq hr hp).1 h))
        have hmod : ((c : ZMod q) + s).val % r = (c : ZMod q).val % r := by
          rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hrq, Nat.add_mod]
          have hs0 : s.val % r = 0 := by
            simp only [s, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hrq]
            exact Nat.mod_eq_zero_of_dvd hrs
          rw [hs0, add_zero, Nat.mod_mod]
        have hrc : r ∣ (c : ZMod q).val := Nat.dvd_of_mod_eq_zero (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd hr1)
        have := Nat.dvd_gcd hrc hrq
        rw [hc.gcd_eq_one] at this
        exact absurd (Nat.le_of_dvd one_pos this) (by have := hr.two_le; omega)
      let f : (ZMod q)ˣ → (ZMod q)ˣ := fun c => (hunit c).unit
      have hfinj : Function.Injective f := by
        intro c₁ c₂ h
        have h1 : (c₁ : ZMod q) + s = (c₂ : ZMod q) + s := by
          simpa [f] using congrArg Units.val h
        exact Units.ext (add_right_cancel h1)
      let σ : (ZMod q)ˣ ≃ (ZMod q)ˣ :=
        Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
      refine sum_eq_zero_of_equiv_mul σ _ (e ((a : ℝ) / p)) (e_div_ne_one hp.one_lt hndvd) fun c => ?_
      change χ (ZMod.castHom hq1 (ZMod q₁) ((c : ZMod q) + s)) *
          e ((a : ℝ) * (((c : ZMod q) + s).val : ℝ) / q) =
        e ((a : ℝ) / p) * (χ (ZMod.castHom hq1 (ZMod q₁) (c : ZMod q)) *
          e ((a : ℝ) * ((c : ZMod q).val : ℝ) / q))
      have hs_cast : ZMod.castHom hq1 (ZMod q₁) s = 0 := by
        simp only [s, map_natCast, ZMod.natCast_eq_zero_iff]; exact hq1_dvd_s
      rw [map_add, hs_cast, add_zero, e_zmod_add]
      have hes : e ((a : ℝ) * (s.val : ℝ) / q) = e ((a : ℝ) / p) := by
        simp only [s]; rw [e_zmod_natCast]; congr 1
        have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hsne : (s_nat : ℝ) ≠ 0 := by
          have : s_nat ≠ 0 := by intro h0; rw [h0, mul_zero] at hqs; exact NeZero.ne q hqs
          exact_mod_cast this
        rw [hqs]; push_cast; field_simp [hpne, hsne]
      rw [hes]; ring
    rw [hzero, norm_zero]
    exact ⟨mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _), fun _ => rfl⟩

/-! ## Part (b) of Lemma `lem:f22-gauss` -/

set_option maxHeartbeats 400000 in
/-- **Paper: D8 §6.6, Lemma `lem:f22-gauss` (b)**:
If `χ` is a primitive Dirichlet character of conductor `q₁ ≥ 1` (in particular, any real
primitive character), `q ≥ 1`, and `¬ (q₁ ∣ q)`, then `∑_{c ∈ (ℤ/q'ℤ)ˣ} χ(c) e(a c / q) = 0`,
where `q' = lcm(q, q₁)`. -/
theorem lem_f22_gauss_b {q₁ q : ℕ} [NeZero q₁] [NeZero q]
    (χ : DirichletCharacter ℂ q₁) (hprim : χ.IsPrimitive)
    (a : ℤ) (hndvd : ¬ q₁ ∣ q) :
    imprimitiveSum q χ a = 0 := by
  haveI : NeZero (Nat.lcm q q₁) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (NeZero.ne q₁)⟩
  -- Pick a prime `p` with `f := q.factorization p < q₁.factorization p =: e`.
  have hex : ∃ p : ℕ, p.Prime ∧ q.factorization p < q₁.factorization p := by
    by_contra hall; push Not at hall
    apply hndvd
    rw [← Nat.factorization_le_iff_dvd (NeZero.ne q₁) (NeZero.ne q)]
    intro p
    by_cases hp : p.Prime
    · exact hall p hp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rcases hex with ⟨p, hp, hfe⟩
  set e := q₁.factorization p
  set f := q.factorization p
  have he1 : 1 ≤ e := by omega
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  haveI : NeZero (p ^ f) := ⟨pow_ne_zero f hp.ne_zero⟩
  -- Factor `q₁ = p^e * m₁`, `q = p^f * m`, `q' = p^e * m'` with `p` coprime to `m₁, m, m'`.
  set q' := Nat.lcm q q₁
  have hpe_q1 : p ^ e ∣ q₁ := Nat.ordProj_dvd q₁ p
  have hpf_q : p ^ f ∣ q := Nat.ordProj_dvd q p
  have hpe_q' : p ^ e ∣ q' := dvd_trans hpe_q1 (Nat.dvd_lcm_right q q₁)
  set m₁ := q₁ / p ^ e
  set m := q / p ^ f
  set m' := q' / p ^ e
  have hq1_eq : q₁ = p ^ e * m₁ := (Nat.mul_div_cancel' hpe_q1).symm
  have hq_eq : q = p ^ f * m := (Nat.mul_div_cancel' hpf_q).symm
  have hq'_eq : q' = p ^ e * m' := (Nat.mul_div_cancel' hpe_q').symm
  have hm1_ne : m₁ ≠ 0 := by intro h0; rw [h0, mul_zero] at hq1_eq; exact NeZero.ne q₁ hq1_eq
  have hm_ne : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hq_eq; exact NeZero.ne q hq_eq
  have hm'_ne : m' ≠ 0 := by intro h0; rw [h0, mul_zero] at hq'_eq; exact NeZero.ne q' hq'_eq
  haveI : NeZero m₁ := ⟨hm1_ne⟩
  haveI : NeZero m := ⟨hm_ne⟩
  haveI : NeZero m' := ⟨hm'_ne⟩
  have hcop_pm1 : Nat.Coprime (p ^ e) m₁ := (Nat.coprime_ordCompl hp (NeZero.ne q₁)).pow_left e
  have hcop_pm : Nat.Coprime (p ^ f) m := (Nat.coprime_ordCompl hp (NeZero.ne q)).pow_left f
  have hq'_fac : q'.factorization p = e := by
    rw [Nat.factorization_lcm (NeZero.ne q) (NeZero.ne q₁), Finsupp.sup_apply]
    exact max_eq_right hfe.le
  have hcop_pm' : Nat.Coprime (p ^ e) m' := by
    have := Nat.coprime_ordCompl hp (NeZero.ne q')
    rw [hq'_fac] at this
    exact this.pow_left e
  have hpe_m_cop : Nat.Coprime (p ^ e) m := by
    have hpm : Nat.Coprime p m := by
      have h1 : q.factorization p = f := rfl
      rw [hp.coprime_iff_not_dvd]
      intro hpm
      have : p ^ (f + 1) ∣ q := by
        rw [hq_eq, pow_succ]; exact Nat.mul_dvd_mul_left (p ^ f) hpm
      have := (hp.pow_dvd_iff_le_factorization (NeZero.ne q)).1 this
      omega
    exact hpm.pow_left e
  -- Extract the `p`-part `χ_p : DirichletCharacter ℂ (p^e)` of `χ` via CRT on `q₁ = p^e * m₁`!
  have hm1_q1 : m₁ ∣ q₁ := by rw [hq1_eq]; exact dvd_mul_left m₁ (p ^ e)
  have hm'_q' : m' ∣ q' := by rw [hq'_eq]; exact dvd_mul_left m' (p ^ e)
  let eCRT1 : ZMod q₁ ≃+* ZMod (p ^ e) × ZMod m₁ :=
    (ZMod.ringEquivCongr hq1_eq).trans (ZMod.chineseRemainder hcop_pm1)
  have heCRT1_apply : ∀ x : ZMod q₁,
      eCRT1 x = (ZMod.castHom hpe_q1 (ZMod (p ^ e)) x, ZMod.castHom hm1_q1 (ZMod m₁) x) := by
    intro x
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]
    rfl
  let ι_p : ZMod (p ^ e) →* ZMod q₁ :=
    { toFun := fun x => eCRT1.symm (x, 1)
      map_one' := map_one eCRT1.symm
      map_mul' := fun x y => by simp only [← map_mul, Prod.mk_mul_mk, mul_one] }
  let χ_p : DirichletCharacter ℂ (p ^ e) :=
    { toFun := fun x => χ (ι_p x)
      map_one' := by simp
      map_mul' := fun x y => by simp
      map_nonunit' := fun x hx => by
        apply χ.map_nonunit
        intro hunit
        apply hx
        have h1 : IsUnit (eCRT1 (ι_p x)) := hunit.map eCRT1.toMonoidHom
        have h2 : eCRT1 (ι_p x) = (x, 1) := eCRT1.apply_symm_apply (x, 1)
        rw [h2] at h1
        exact (isUnit_iff_exists_inv.1 h1).elim fun inv hinv =>
          isUnit_iff_exists_inv.2 ⟨inv.1, congrArg Prod.fst hinv⟩ }
  -- `χ_p` is primitive of conductor `p^e`: if `χ_p` factored through `d ∣ p^e` with `d < p^e`,
  -- then `χ` would factor through `d * m₁ < q₁`, contradicting `hprim`!
  have hχp_prim : χ_p.IsPrimitive := by
    by_contra hnot
    have hd_dvd : χ_p.conductor ∣ p ^ e := DirichletCharacter.conductor_dvd_level χ_p
    have hd_lt : χ_p.conductor < p ^ e :=
      lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos _) hd_dvd) hnot
    have hft_p : χ_p.FactorsThrough χ_p.conductor := DirichletCharacter.factorsThrough_conductor χ_p
    have hdm1_dvd : χ_p.conductor * m₁ ∣ q₁ := by rw [hq1_eq]; exact Nat.mul_dvd_mul_right hd_dvd m₁
    have hft_q1 : χ.FactorsThrough (χ_p.conductor * m₁) := by
      rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := χ) hdm1_dvd]
      intro u hu
      rw [MonoidHom.mem_ker] at hu ⊢
      have hu_m1 : ZMod.castHom hm1_q1 (ZMod m₁) (u : ZMod q₁) = 1 := by
        have h1 := congrArg (fun x : (ZMod (χ_p.conductor * m₁))ˣ =>
          ZMod.castHom (dvd_mul_left m₁ χ_p.conductor) (ZMod m₁) (x : ZMod (χ_p.conductor * m₁))) hu
        simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one, map_one] at h1
        rw [← RingHom.comp_apply, ZMod.castHom_comp] at h1
        exact h1
      have hu_d : ZMod.castHom (dvd_trans hd_dvd hpe_q1) (ZMod χ_p.conductor) (u : ZMod q₁) = 1 := by
        have h1 := congrArg (fun x : (ZMod (χ_p.conductor * m₁))ˣ =>
          ZMod.castHom (dvd_mul_right χ_p.conductor m₁) (ZMod χ_p.conductor) (x : ZMod (χ_p.conductor * m₁))) hu
        simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_one, map_one] at h1
        rw [← RingHom.comp_apply, ZMod.castHom_comp] at h1
        exact h1
      let u_p : (ZMod (p ^ e))ˣ := Units.map (ZMod.castHom hpe_q1 (ZMod (p ^ e))).toMonoidHom u
      have hu_eq : (u : ZMod q₁) = ι_p (u_p : ZMod (p ^ e)) := by
        apply eCRT1.injective
        simp only [ι_p, MonoidHom.coe_mk, OneHom.coe_mk, eCRT1.apply_symm_apply]
        rw [heCRT1_apply, hu_m1]
        rfl
      have hup_ker : u_p ∈ (ZMod.unitsMap hd_dvd).ker := by
        rw [MonoidHom.mem_ker]
        apply Units.ext
        change ZMod.castHom hd_dvd (ZMod χ_p.conductor) (ZMod.castHom hpe_q1 (ZMod (p ^ e)) (u : ZMod q₁)) = 1
        rw [← RingHom.comp_apply, ZMod.castHom_comp]
        exact hu_d
      have hker := (DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := χ_p) hd_dvd).1 hft_p hup_ker
      rw [MonoidHom.mem_ker] at hker
      apply Units.ext
      rw [MulChar.coe_toUnitHom, Units.val_one, hu_eq]
      exact congrArg Units.val hker
    have hle : χ.conductor ≤ χ_p.conductor * m₁ :=
      Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).mpr hft_q1)
    rw [hprim, hq1_eq] at hle
    exact absurd hle (not_le.mpr (Nat.mul_lt_mul_of_pos_right hd_lt (NeZero.pos m₁)))
  -- Since `0 ≤ f < e` and `χ_p` is primitive of conductor `p^e`, `χ_p` does not factor through `p^f`.
  -- Hence there exists `u₀ ∈ (ZMod (p^e))ˣ` with `u₀ ≡ 1 (mod p^f)` and `χ_p(u₀) ≠ 1`.
  have hpf_dvd_pe : p ^ f ∣ p ^ e := Nat.pow_dvd_pow p hfe.le
  have hpf_lt_pe : p ^ f < p ^ e := Nat.pow_lt_pow_right hp.one_lt hfe
  have hnot_ft : ¬ χ_p.FactorsThrough (p ^ f) := by
    intro hft
    have hle : χ_p.conductor ≤ p ^ f :=
      Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ_p).mpr hft)
    rw [hχp_prim] at hle
    omega
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := χ_p) hpf_dvd_pe] at hnot_ft
  have hu0_ex : ∃ u₀ : (ZMod (p ^ e))ˣ,
      ZMod.castHom hpf_dvd_pe (ZMod (p ^ f)) (u₀ : ZMod (p ^ e)) = 1 ∧ χ_p (u₀ : ZMod (p ^ e)) ≠ 1 := by
    by_contra hall; push Not at hall
    apply hnot_ft
    intro u₀ hu₀
    rw [MonoidHom.mem_ker] at hu₀ ⊢
    have hcast : ZMod.castHom hpf_dvd_pe (ZMod (p ^ f)) (u₀ : ZMod (p ^ e)) = 1 := by
      have := congrArg Units.val hu₀
      simpa [ZMod.unitsMap_def] using this
    exact Units.ext (hall u₀ hcast)
  rcases hu0_ex with ⟨u₀, hu0_mod, hu0_ne⟩
  -- Lift `(u₀, 1) ∈ (ZMod (p^e))ˣ × (ZMod m')ˣ` to `u ∈ (ZMod q')ˣ` via CRT on `q' = p^e * m'`!
  let eCRT'_ring : ZMod q' ≃+* ZMod (p ^ e) × ZMod m' :=
    (ZMod.ringEquivCongr hq'_eq).trans (ZMod.chineseRemainder hcop_pm')
  have heCRT'_apply : ∀ x : ZMod q',
      eCRT'_ring x = (ZMod.castHom hpe_q' (ZMod (p ^ e)) x, ZMod.castHom hm'_q' (ZMod m') x) := by
    intro x
    rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]
    rfl
  let eCRT' : (ZMod q')ˣ ≃ (ZMod (p ^ e))ˣ × (ZMod m')ˣ :=
    (Units.mapEquiv eCRT'_ring.toMulEquiv).toEquiv.trans MulEquiv.prodUnits.toEquiv
  let u : (ZMod q')ˣ := eCRT'.symm (u₀, 1)
  have hu_pair : eCRT'_ring (u : ZMod q') = ((u₀ : ZMod (p ^ e)), (1 : ZMod m')) := by
    have h := Equiv.apply_symm_apply eCRT' (u₀, 1)
    have h1 : (eCRT'_ring (u : ZMod q')).1 = (u₀ : ZMod (p ^ e)) :=
      congrArg (fun x : (ZMod (p ^ e))ˣ × (ZMod m')ˣ => (x.1 : ZMod (p ^ e))) h
    have h2 : (eCRT'_ring (u : ZMod q')).2 = (1 : ZMod m') :=
      congrArg (fun x : (ZMod (p ^ e))ˣ × (ZMod m')ˣ => (x.2 : ZMod m')) h
    exact Prod.ext h1 h2
  have hu_pe : ZMod.castHom hpe_q' (ZMod (p ^ e)) (u : ZMod q') = (u₀ : ZMod (p ^ e)) := by
    have := congrArg Prod.fst hu_pair
    rwa [heCRT'_apply] at this
  have hu_m' : ZMod.castHom hm'_q' (ZMod m') (u : ZMod q') = 1 := by
    have := congrArg Prod.snd hu_pair
    rwa [heCRT'_apply] at this
  -- Show `u ≡ 1 (mod q)` (since `m ∣ m'` and `u ≡ 1 (mod p^f)` and `u ≡ 1 (mod m')`)
  have hm_dvd_m' : m ∣ m' := by
    have hm_dvd_q' : m ∣ p ^ e * m' := by
      rw [← hq'_eq]; exact dvd_trans (by rw [hq_eq]; exact dvd_mul_left m (p ^ f)) (Nat.dvd_lcm_left q q₁)
    exact hpe_m_cop.symm.dvd_of_dvd_mul_left hm_dvd_q'
  have hu_mod_q : (q : ℤ) ∣ (((u : ZMod q').val : ℤ) - 1) := by
    have h1 : ((p ^ f : ℕ) : ℤ) ∣ (((u : ZMod q').val : ℤ) - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      have hcast : ZMod.castHom (dvd_trans hpf_dvd_pe hpe_q') (ZMod (p ^ f)) (u : ZMod q') = 1 := by
        rw [← ZMod.castHom_comp hpf_dvd_pe hpe_q', RingHom.comp_apply, hu_pe, hu0_mod]
      rw [← ZMod.natCast_zmod_val (u : ZMod q'), map_natCast] at hcast
      simp [hcast]
    have h2 : (m : ℤ) ∣ (((u : ZMod q').val : ℤ) - 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      have hcast : ZMod.castHom (dvd_trans hm_dvd_m' hm'_q') (ZMod m) (u : ZMod q') = 1 := by
        rw [← ZMod.castHom_comp hm_dvd_m' hm'_q', RingHom.comp_apply, hu_m', map_one]
      rw [← ZMod.natCast_zmod_val (u : ZMod q'), map_natCast] at hcast
      simp [hcast]
    rw [hq_eq, Nat.cast_mul]
    exact hcop_pm.isCoprime.mul_dvd h1 h2
  -- Show `χ(u mod q₁) = χ_p(u₀)` (since `m₁ ∣ m'`, so `u ≡ 1 (mod m₁)` and `u ≡ u₀ (mod p^e)`)
  have hm1_dvd_m' : m₁ ∣ m' := by
    have hm1_dvd_q' : m₁ ∣ p ^ e * m' := by
      rw [← hq'_eq]; exact dvd_trans hm1_q1 (Nat.dvd_lcm_right q q₁)
    exact hcop_pm1.symm.dvd_of_dvd_mul_left hm1_dvd_q'
  have hu_chi : χ (ZMod.castHom (Nat.dvd_lcm_right q q₁) (ZMod q₁) (u : ZMod q')) = χ_p (u₀ : ZMod (p ^ e)) := by
    have hu_q1 : ZMod.castHom (Nat.dvd_lcm_right q q₁) (ZMod q₁) (u : ZMod q') = ι_p (u₀ : ZMod (p ^ e)) := by
      apply eCRT1.injective
      simp only [ι_p, MonoidHom.coe_mk, OneHom.coe_mk, eCRT1.apply_symm_apply]
      rw [heCRT1_apply]
      ext
      · change ZMod.castHom hpe_q1 (ZMod (p ^ e))
            (ZMod.castHom (Nat.dvd_lcm_right q q₁) (ZMod q₁) (u : ZMod q')) = (u₀ : ZMod (p ^ e))
        rw [← RingHom.comp_apply, ZMod.castHom_comp]
        exact hu_pe
      · change ZMod.castHom hm1_q1 (ZMod m₁)
            (ZMod.castHom (Nat.dvd_lcm_right q q₁) (ZMod q₁) (u : ZMod q')) = 1
        rw [← RingHom.comp_apply, ZMod.castHom_comp]
        rw [← ZMod.castHom_comp hm1_dvd_m' hm'_q', RingHom.comp_apply, hu_m', map_one]
    rw [hu_q1]; rfl
  -- Apply `sum_eq_zero_of_equiv_mul (Equiv.mulLeft u)` with `ω = χ_p(u₀) ≠ 1`!
  unfold imprimitiveSum
  refine sum_eq_zero_of_equiv_mul (Equiv.mulLeft u) _ (χ_p (u₀ : ZMod (p ^ e))) hu0_ne fun c => ?_
  change χ (ZMod.castHom (Nat.dvd_lcm_right q q₁) (ZMod q₁) ((u * c : (ZMod q')ˣ) : ZMod q')) *
      D8F22Gauss.e ((a : ℝ) * (((u * c : (ZMod q')ˣ) : ZMod q').val : ℝ) / q) =
    χ_p (u₀ : ZMod (p ^ e)) *
      (χ (ZMod.castHom (Nat.dvd_lcm_right q q₁) (ZMod q₁) (c : ZMod q')) *
        D8F22Gauss.e ((a : ℝ) * ((c : ZMod q').val : ℝ) / q))
  rw [Units.val_mul, map_mul, map_mul, hu_chi, mul_assoc]
  congr 1; congr 1
  -- `e(a * (u * c).val / q) = e(a * c.val / q)` since `q ∣ q'` and `q ∣ u.val - 1`!
  have hdvd_q : (q : ℤ) ∣ (a * (((u : ZMod q') * (c : ZMod q')).val : ℤ) - a * ((c : ZMod q').val : ℤ)) := by
    rw [← mul_sub]
    refine dvd_mul_of_dvd_right ?_ a
    have huc : (q : ℤ) ∣ ((((u : ZMod q') * (c : ZMod q')).val : ℤ) - ((u : ZMod q').val : ℤ) * ((c : ZMod q').val : ℤ)) := by
      have h1 : (q' : ℤ) ∣ ((((u : ZMod q') * (c : ZMod q')).val : ℤ) - ((u : ZMod q').val : ℤ) * ((c : ZMod q').val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
      exact dvd_trans (by exact_mod_cast Nat.dvd_lcm_left q q₁) h1
    have h2 : (((u : ZMod q') * (c : ZMod q')).val : ℤ) - ((c : ZMod q').val : ℤ) =
        ((((u : ZMod q') * (c : ZMod q')).val : ℤ) - ((u : ZMod q').val : ℤ) * ((c : ZMod q').val : ℤ)) +
        (((u : ZMod q').val : ℤ) - 1) * ((c : ZMod q').val : ℤ) := by ring
    rw [h2]; exact dvd_add huc (dvd_mul_of_dvd_left hu_mod_q _)
  have he := e_mod_eq (NeZero.pos q) hdvd_q
  simpa [mul_div_assoc] using he

#print axioms ramanujanSum_eq_moebius
#print axioms norm_tau_self_le_sqrt
#print axioms lem_f22_gauss_a
#print axioms lem_f22_gauss_b

end DigitSums.D8F22Gauss
