import Mathlib
import DigitSums.H1.P1B1.TermFullAddExp

/-!
# prop:term-full Step 2: the Type I discrepancy for one `(u, q)` in reduced denominators
(Duet E, thread b1poly, 20 Dec 2026)

For `u ∣ m` and `m ≡ a (mod q)` (`(u,q) = 1`, `(a,q) = 1`) the Type I discrepancy
`D = ∑_{x ∈ S, u ∣ x, x ≡ a (q)} f(x) − φ(q)⁻¹ ∑_{x ∈ S, u ∣ x, (x,q) = 1} f(x)`
is expanded additively (`TermFullAddExp.progression_discrepancy_le`) into reduced denominators
`1 < w ∣ uq`:

* `sum_moebius_div`: `∑_{d ∣ q} μ(d)/d = φ(q)/q`.
* `coprime_moebius`: `∑_{u ∣ x, (x,q)=1} f = ∑_{d ∣ q} μ(d) ∑_{du ∣ x} f` for `(u,q) = 1`.
* `crt_class`: `{u ∣ x, x ≡ a (q)}` is one class mod `uq`.
* `typeI_denominators`: `‖D‖ ≤ (uq)⁻¹ ∑_{1<w∣uq} R(w) + φ(q)⁻¹ ∑_{d∣q} (du)⁻¹ ∑_{1<w∣du} R(w)`,
  `R(w) = ∑*_{c mod w} |∑_{x∈S} f(x) e(xc/w)|`; the main terms cancel exactly.
* `typeI_denominators_tau`: `‖D‖ ≤ (1 + τ(q)) / (u φ(q)) · ∑_{1<w∣uq} R(w)`.
* `typeI_denominators_cyl`: for a twisted cylinder, `R(w) = #Z · redSum(w)`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullTypeIDen

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open DigitSums.H1.EndBlock DigitSums.H1.P1B1.TermFullAddExp

/-- `R(w) = ∑*_{c mod w} |∑_{x ∈ S} f(x) e(xc/w)|`. -/
noncomputable def R (S : Finset ℕ) (f : ℕ → ℂ) (w : ℕ) : ℝ :=
  ∑ c ∈ (range w).filter (fun c => Nat.Coprime c w), ‖∑ x ∈ S, f x * ee ((x : ℝ) * ((c : ℝ) / w))‖

lemma R_nonneg (S : Finset ℕ) (f : ℕ → ℂ) (w : ℕ) : 0 ≤ R S f w :=
  sum_nonneg fun _ _ => norm_nonneg _

/-- `x ↦ 1/x` as a multiplicative arithmetic function. -/
noncomputable def invF : ArithmeticFunction ℝ := ⟨fun d => (d : ℝ)⁻¹, by simp⟩

lemma invF_apply (d : ℕ) : invF d = (d : ℝ)⁻¹ := rfl

lemma invF_mult : invF.IsMultiplicative :=
  ⟨by simp [invF_apply], fun {m n} _ => by rw [invF_apply, invF_apply, invF_apply, Nat.cast_mul, mul_inv]⟩

/-- `∑_{d ∣ q} μ(d)/d = φ(q)/q`. -/
theorem sum_moebius_div {q : ℕ} (hq : 1 ≤ q) :
    ∑ d ∈ q.divisors, (μ d : ℝ) / d = (q.totient : ℝ) / q := by
  have h1 := invF_mult.prodPrimeFactors_one_sub invF (n := q) (by omega)
  have h2 := Nat.totient_eq_mul_prod_factors q
  have h2' : (q.totient : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (Rat.cast : ℚ → ℝ) h2
    push_cast at this
    exact this
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [h2', mul_div_cancel_left₀ _ hq0]
  simp only [invF_apply] at h1
  rw [h1]
  refine sum_congr rfl fun d _ => ?_
  rw [div_eq_mul_inv]

/-- `∑_{d ∣ n} μ(d) = [n = 1]`. -/
lemma sum_moebius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℝ) = if n = 1 then 1 else 0 := by
  have := congrArg (fun F : ArithmeticFunction ℝ => F n) (coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [coe_mul_zeta_apply, intCoe_apply, ArithmeticFunction.one_apply] at this
  exact this

/-- Möbius over the coprimality condition, for `(u,q) = 1`. -/
theorem coprime_moebius (S : Finset ℕ) (f : ℕ → ℂ) {u q : ℕ} (hq : 1 ≤ q)
    (huq : Nat.Coprime u q) :
    ∑ x ∈ S.filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q), f x =
      ∑ d ∈ q.divisors, (μ d : ℂ) * ∑ x ∈ S.filter (fun x => x % (d * u) = 0 % (d * u)), f x := by
  -- `[(x,q) = 1] = ∑_{d ∣ q, d ∣ x} μ(d)`
  have hind : ∀ x : ℕ, (if Nat.Coprime x q then (1 : ℂ) else 0) =
      ∑ d ∈ q.divisors.filter (fun d => d ∣ x), (μ d : ℂ) := by
    intro x
    have hg0 : Nat.gcd x q ≠ 0 := (Nat.gcd_pos_of_pos_right _ (by omega)).ne'
    have hset : q.divisors.filter (fun d => d ∣ x) = (Nat.gcd x q).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, h1⟩, hg0⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, by omega⟩, h1⟩
    rw [hset]
    have := sum_moebius_divisors (Nat.gcd x q)
    have hc : ∑ d ∈ (Nat.gcd x q).divisors, (μ d : ℂ) =
        ((∑ d ∈ (Nat.gcd x q).divisors, (μ d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, this]
    by_cases h : Nat.Coprime x q
    · have : Nat.gcd x q = 1 := h
      simp [h, this]
    · have : Nat.gcd x q ≠ 1 := h
      simp [h, this]
  rw [sum_filter]
  have hstep : ∀ x ∈ S, (if x % u = 0 % u ∧ Nat.Coprime x q then f x else 0) =
      ∑ d ∈ q.divisors, (μ d : ℂ) * (if x % (d * u) = 0 % (d * u) then f x else 0) := by
    intro x _
    have hR : ∑ d ∈ q.divisors, (μ d : ℂ) * (if x % (d * u) = 0 % (d * u) then f x else 0) =
        (if x % u = 0 % u then f x else 0) *
          ∑ d ∈ q.divisors.filter (fun d => d ∣ x), (μ d : ℂ) := by
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun d hd => ?_
      have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
      have hdu : Nat.Coprime d u := (Nat.Coprime.coprime_dvd_left hdq huq.symm)
      have hiff : x % (d * u) = 0 % (d * u) ↔ (x % u = 0 % u ∧ d ∣ x) := by
        simp only [Nat.zero_mod, ← Nat.dvd_iff_mod_eq_zero]
        constructor
        · intro h; exact ⟨(Dvd.intro_left d rfl).trans h, (Dvd.intro u rfl).trans h⟩
        · rintro ⟨h1, h2⟩; exact hdu.mul_dvd_of_dvd_of_dvd h2 h1
      by_cases hc : x % (d * u) = 0 % (d * u)
      · obtain ⟨h1, h2⟩ := hiff.1 hc
        rw [if_pos hc, if_pos h1, if_pos h2]; ring
      · rw [if_neg hc]
        by_cases h1 : x % u = 0 % u
        · have h2 : ¬ d ∣ x := fun h2 => hc (hiff.2 ⟨h1, h2⟩)
          rw [if_pos h1, if_neg h2]; ring
        · rw [if_neg h1]; ring
    rw [hR, ← hind]
    by_cases h1 : x % u = 0 % u <;> by_cases h2 : Nat.Coprime x q
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, mul_one]
    · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]
    · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]
  rw [sum_congr rfl hstep, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sum, sum_filter]

/-- `{u ∣ x, x ≡ a (q)}` is one class mod `uq` when `(u,q) = 1`. -/
theorem crt_class {u q : ℕ} (huq : Nat.Coprime u q) (a : ℕ) :
    ∃ c1 : ℕ, ∀ x : ℕ, (x % u = 0 % u ∧ x % q = a % q) ↔ x % (u * q) = c1 % (u * q) := by
  obtain ⟨c1, hc1, hc2⟩ := Nat.chineseRemainder huq 0 a
  refine ⟨c1, fun x => ?_⟩
  have key := Nat.modEq_and_modEq_iff_modEq_mul (a := x) (b := c1) huq
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : x ≡ 0 [MOD u] := h1
    have h2' : x ≡ a [MOD q] := h2
    exact key.1 ⟨h1'.trans hc1.symm, h2'.trans hc2.symm⟩
  · intro h
    have h' : x ≡ c1 [MOD u * q] := h
    obtain ⟨k1, k2⟩ := key.2 h'
    exact ⟨k1.trans hc1, k2.trans hc2⟩

/-- **Type I discrepancy for one `(u, q)` in reduced denominators.** -/
theorem typeI_denominators (S : Finset ℕ) (f : ℕ → ℂ) {u q a : ℕ} (hu : 1 ≤ u) (hq : 1 ≤ q)
    (huq : Nat.Coprime u q) :
    ‖∑ x ∈ S.filter (fun x => x % u = 0 % u ∧ x % q = a % q), f x -
        ((q.totient : ℂ))⁻¹ * ∑ x ∈ S.filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q), f x‖ ≤
      1 / ((u * q : ℕ) : ℝ) * ∑ w ∈ (u * q).divisors.erase 1, R S f w +
        ((q.totient : ℝ))⁻¹ * ∑ d ∈ q.divisors,
          1 / ((d * u : ℕ) : ℝ) * ∑ w ∈ (d * u).divisors.erase 1, R S f w := by
  obtain ⟨c1, hc1⟩ := crt_class huq a
  have hset : S.filter (fun x => x % u = 0 % u ∧ x % q = a % q) =
      S.filter (fun x => x % (u * q) = c1 % (u * q)) := by
    ext x; simp only [mem_filter]; rw [hc1]
  rw [hset, coprime_moebius S f hq huq]
  set A := ∑ x ∈ S, f x
  have huq1 : 1 ≤ u * q := Nat.mul_pos hu hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  -- error terms
  set E1 := ∑ x ∈ S.filter (fun x => x % (u * q) = c1 % (u * q)), f x - (1 / ((u * q : ℕ) : ℂ)) * A
  set Ed : ℕ → ℂ := fun d =>
    ∑ x ∈ S.filter (fun x => x % (d * u) = 0 % (d * u)), f x - (1 / ((d * u : ℕ) : ℂ)) * A
  have hE1 : ‖E1‖ ≤ 1 / ((u * q : ℕ) : ℝ) * ∑ w ∈ (u * q).divisors.erase 1, R S f w :=
    progression_discrepancy_le huq1 S f c1
  have hEd : ∀ d ∈ q.divisors, ‖Ed d‖ ≤
      1 / ((d * u : ℕ) : ℝ) * ∑ w ∈ (d * u).divisors.erase 1, R S f w := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    exact progression_discrepancy_le (Nat.mul_pos hd1 hu) S f 0
  -- main terms cancel
  have hmain : ∑ d ∈ q.divisors, (μ d : ℂ) * (1 / ((d * u : ℕ) : ℂ)) =
      (q.totient : ℂ) * (1 / ((u * q : ℕ) : ℂ)) := by
    have h := sum_moebius_div hq
    have hu0 : (u : ℝ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hR : ∑ d ∈ q.divisors, (μ d : ℝ) * (1 / ((d * u : ℕ) : ℝ)) =
        (q.totient : ℝ) * (1 / ((u * q : ℕ) : ℝ)) := by
      have : ∑ d ∈ q.divisors, (μ d : ℝ) * (1 / ((d * u : ℕ) : ℝ)) =
          (∑ d ∈ q.divisors, (μ d : ℝ) / d) * (1 / (u : ℝ)) := by
        rw [sum_mul]; refine sum_congr rfl fun d _ => ?_; push_cast; field_simp
      rw [this, h]; push_cast; field_simp
    have := congrArg (fun r : ℝ => (r : ℂ)) hR
    push_cast at this ⊢
    exact this
  have hdecomp : ∑ x ∈ S.filter (fun x => x % (u * q) = c1 % (u * q)), f x -
      ((q.totient : ℂ))⁻¹ * ∑ d ∈ q.divisors, (μ d : ℂ) *
        ∑ x ∈ S.filter (fun x => x % (d * u) = 0 % (d * u)), f x =
      E1 - ((q.totient : ℂ))⁻¹ * ∑ d ∈ q.divisors, (μ d : ℂ) * Ed d := by
    have hφc : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
    have hEdsum : ∑ d ∈ q.divisors, (μ d : ℂ) * Ed d =
        ∑ d ∈ q.divisors, (μ d : ℂ) * ∑ x ∈ S.filter (fun x => x % (d * u) = 0 % (d * u)), f x -
          (∑ d ∈ q.divisors, (μ d : ℂ) * (1 / ((d * u : ℕ) : ℂ))) * A := by
      rw [sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun d _ => ?_
      simp only [Ed]; ring
    rw [hEdsum, hmain]
    simp only [E1]
    field_simp
    ring
  rw [hdecomp]
  refine (norm_sub_le _ _).trans (add_le_add hE1 ?_)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hφ.le)
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  rw [norm_mul]
  have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast abs_moebius_le_one
  calc ‖(μ d : ℂ)‖ * ‖Ed d‖ ≤ 1 * ‖Ed d‖ := mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact hEd d hd

/-- **Compact form.** All denominators divide `uq`:
`‖D‖ ≤ (1 + τ(q)) / (u φ(q)) · ∑_{1 < w ∣ uq} R(w)`. -/
theorem typeI_denominators_tau (S : Finset ℕ) (f : ℕ → ℂ) {u q a : ℕ} (hu : 1 ≤ u) (hq : 1 ≤ q)
    (huq : Nat.Coprime u q) :
    ‖∑ x ∈ S.filter (fun x => x % u = 0 % u ∧ x % q = a % q), f x -
        ((q.totient : ℂ))⁻¹ * ∑ x ∈ S.filter (fun x => x % u = 0 % u ∧ Nat.Coprime x q), f x‖ ≤
      (1 + (q.divisors.card : ℝ)) / ((u : ℝ) * q.totient) *
        ∑ w ∈ (u * q).divisors.erase 1, R S f w := by
  refine (typeI_denominators S f hu hq huq).trans ?_
  set Rt := ∑ w ∈ (u * q).divisors.erase 1, R S f w
  have hRt : 0 ≤ Rt := sum_nonneg fun w _ => R_nonneg S f w
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
  have hsub : ∀ d ∈ q.divisors, ∑ w ∈ (d * u).divisors.erase 1, R S f w ≤ Rt := by
    intro d hd
    apply sum_le_sum_of_subset_of_nonneg _ fun w _ _ => R_nonneg S f w
    apply erase_subset_erase
    apply Nat.divisors_subset_of_dvd (Nat.mul_pos hu hq).ne'
    rw [mul_comm u q]; exact Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd) u
  have h1 : 1 / ((u * q : ℕ) : ℝ) * Rt ≤ 1 / ((u : ℝ) * q.totient) * Rt := by
    apply mul_le_mul_of_nonneg_right _ hRt
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.totient_le q) hu0.le
  have h2 : ((q.totient : ℝ))⁻¹ * ∑ d ∈ q.divisors,
      1 / ((d * u : ℕ) : ℝ) * ∑ w ∈ (d * u).divisors.erase 1, R S f w ≤
      (q.divisors.card : ℝ) / ((u : ℝ) * q.totient) * Rt := by
    have : ∑ d ∈ q.divisors, 1 / ((d * u : ℕ) : ℝ) * ∑ w ∈ (d * u).divisors.erase 1, R S f w ≤
        ∑ d ∈ q.divisors, 1 / (u : ℝ) * Rt := by
      refine sum_le_sum fun d hd => ?_
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors hd
      apply mul_le_mul _ (hsub d hd) (sum_nonneg fun w _ => R_nonneg S f w) (by positivity)
      apply one_div_le_one_div_of_le hu0
      push_cast; nlinarith
    rw [sum_const, nsmul_eq_mul] at this
    calc ((q.totient : ℝ))⁻¹ * ∑ d ∈ q.divisors,
          1 / ((d * u : ℕ) : ℝ) * ∑ w ∈ (d * u).divisors.erase 1, R S f w
        ≤ ((q.totient : ℝ))⁻¹ * ((q.divisors.card : ℝ) * (1 / (u : ℝ) * Rt)) :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.2 hφ.le)
      _ = (q.divisors.card : ℝ) / ((u : ℝ) * q.totient) * Rt := by field_simp
  calc _ ≤ 1 / ((u : ℝ) * q.totient) * Rt + (q.divisors.card : ℝ) / ((u : ℝ) * q.totient) * Rt :=
        add_le_add h1 h2
    _ = _ := by ring

/-- **Cylinder form.** For a twisted cylinder on `[0, b^m)`, `R(w) = #Z · redSum(w)`. -/
theorem R_cyl (C : TwCyl) {b m : ℕ} (hZ : (cardZ b m C.Z C.dv : ℝ) ≠ 0) (w : ℕ) :
    R (range (b ^ m)) (C.g b) w = (cardZ b m C.Z C.dv : ℝ) * TermFullDigital.redSum C b m w := by
  have hZc : ((cardZ b m C.Z C.dv : ℂ)) ≠ 0 := by exact_mod_cast hZ
  rw [R, TermFullDigital.redSum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have hV : C.V b m ((c : ℝ) / w) = ((cardZ b m C.Z C.dv : ℂ))⁻¹ *
      ∑ x ∈ range (b ^ m), C.g b x * ee ((x : ℝ) * ((c : ℝ) / w)) := rfl
  have : ∑ x ∈ range (b ^ m), C.g b x * ee ((x : ℝ) * ((c : ℝ) / w)) =
      (cardZ b m C.Z C.dv : ℂ) * C.V b m ((c : ℝ) / w) := by
    rw [hV, ← mul_assoc, mul_inv_cancel₀ hZc, one_mul]
  rw [this, norm_mul, Complex.norm_natCast]

end DigitSums.H1.P1B1.TermFullTypeIDen

#print axioms DigitSums.H1.P1B1.TermFullTypeIDen.sum_moebius_div
#print axioms DigitSums.H1.P1B1.TermFullTypeIDen.coprime_moebius
#print axioms DigitSums.H1.P1B1.TermFullTypeIDen.crt_class
#print axioms DigitSums.H1.P1B1.TermFullTypeIDen.typeI_denominators
#print axioms DigitSums.H1.P1B1.TermFullTypeIDen.typeI_denominators_tau
#print axioms DigitSums.H1.P1B1.TermFullTypeIDen.R_cyl
