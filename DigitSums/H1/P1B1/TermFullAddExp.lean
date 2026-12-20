import Mathlib
import DigitSums.H1.SH.Outer
import DigitSums.H1.P1B1.TermFullDigital

/-!
# prop:term-full Step 2: the additive expansion producing the reduced denominators
(Duet E, thread b1poly, 20 Dec 2026)

Paper 1 (v4.2, prop:term-full, Step 2): "Expanding the progression and `1_{u ∣ m}` additively in
`Δ_f^I` … produces reduced denominators `1 < w ≤ 4QA` with `(w,b) = 1`, `w ∤ r₀`".

* `sum_range_regroup`: `∑_{h < M} G(h/M) = ∑_{w ∣ M} ∑*_{c mod w} G(c/w)` (every `h/M` in lowest
  terms, `w = M/(h,M)`).
* `progression_expansion`: `∑_{x ∈ S, x ≡ c₀ (M)} f(x) = M⁻¹ ∑_{w ∣ M} ∑*_c e(-c c₀/w) ∑_{x∈S} f(x) e(xc/w)`.
* `progression_discrepancy_le`: `|∑_{x ≡ c₀ (M)} f − M⁻¹ ∑ f| ≤ M⁻¹ ∑_{1 < w ∣ M} ∑*_c |∑ f e(xc/w)|`.
* `cyl_progression_discrepancy_le`: for a twisted cylinder `g` on `[0, b^m)`, the right side is
  `(#Z/M) ∑_{1 < w ∣ M} redSum(w)` with `redSum(w) = ∑*_c |V_g(c/w)|` (the quantity bounded by
  `TermFullDigital` / `WindowClip.digital_savings_explicit`).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.TermFullAddExp

open Finset
open scoped BigOperators
open DigitSums.H1.EndBlock

lemma norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  rw [show (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Orthogonality modulo `M`, in `ee` form. -/
lemma orth_ee {M : ℕ} (hM : 1 ≤ M) (x c : ℕ) :
    (if x % M = c % M then (1 : ℂ) else 0) =
      (1 / (M : ℂ)) * ∑ h ∈ range M, ee ((h : ℝ) / M * ((x : ℝ) - c)) := by
  have h0 := DigitSums.H1.SH.OuterAux.orth hM x c
  have h2 : ∀ h : ℕ, ee ((h : ℝ) / M * ((x : ℝ) - c)) =
      DigitSums.H1.Spec.e ((h : ℝ) * ((x : ℝ) - c) / M) := by
    intro h; show ee _ = ee _; congr 1; ring
  simp_rw [h2, ← h0]
  by_cases hx : x % M = c % M
  · have : x ≡ c [MOD M] := hx
    simp [hx, this]
  · have : ¬ x ≡ c [MOD M] := hx
    simp [hx, this]

/-- **Reduced fractions.** `∑_{h < M} G(h/M) = ∑_{w ∣ M} ∑_{c < w, (c,w) = 1} G(c/w)`. -/
theorem sum_range_regroup {M : ℕ} (hM : 1 ≤ M) (G : ℝ → ℂ) :
    ∑ h ∈ range M, G ((h : ℝ) / M) =
      ∑ w ∈ M.divisors, ∑ c ∈ (range w).filter (fun c => Nat.Coprime c w), G ((c : ℝ) / w) := by
  rw [Finset.sum_sigma']
  have hM0 : M ≠ 0 := by omega
  refine Finset.sum_bij' (fun h _ => (⟨M / Nat.gcd h M, h / Nat.gcd h M⟩ : Σ _ : ℕ, ℕ))
    (fun p _ => p.2 * (M / p.1)) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    have hhM : h < M := mem_range.mp hh
    have hg : 0 < Nat.gcd h M := Nat.gcd_pos_of_pos_right _ (by omega)
    simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_range]
    refine ⟨⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right h M), hM0⟩,
      Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_right h M) hhM, Nat.coprime_div_gcd_div_gcd hg⟩
  · intro p hp
    simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_range] at hp
    obtain ⟨⟨hw, _⟩, hc, _⟩ := hp
    have hw0 : 0 < p.1 := Nat.pos_of_dvd_of_pos hw (by omega)
    have hd : 0 < M / p.1 := Nat.div_pos (Nat.le_of_dvd (by omega) hw) hw0
    rw [mem_range]
    calc p.2 * (M / p.1) < p.1 * (M / p.1) := Nat.mul_lt_mul_of_pos_right hc hd
      _ = M := Nat.mul_div_cancel' hw
  · intro h hh
    simp only
    rw [Nat.div_div_self (Nat.gcd_dvd_right h M) hM0]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left h M)
  · intro p hp
    simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_range] at hp
    obtain ⟨⟨hw, _⟩, hc, hcop⟩ := hp
    have hw0 : 0 < p.1 := Nat.pos_of_dvd_of_pos hw (by omega)
    set d := M / p.1 with hd
    have hdpos : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) hw) hw0
    have hMeq : M = p.1 * d := (Nat.mul_div_cancel' hw).symm
    have hgcd : Nat.gcd (p.2 * d) M = d := by
      rw [hMeq, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
    simp only [hgcd]
    have h1 : M / d = p.1 := by rw [hMeq, Nat.mul_div_cancel _ hdpos]
    have h2 : p.2 * d / d = p.2 := Nat.mul_div_cancel _ hdpos
    rw [h1, h2]
  · intro h hh
    have hg : 0 < Nat.gcd h M := Nat.gcd_pos_of_pos_right _ (by omega)
    have hg' : (Nat.gcd h M : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    simp only
    congr 1
    rw [Nat.cast_div (Nat.gcd_dvd_right h M) hg', Nat.cast_div (Nat.gcd_dvd_left h M) hg']
    have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM0
    field_simp

/-- **Additive expansion of a progression.** -/
theorem progression_expansion {M : ℕ} (hM : 1 ≤ M) (S : Finset ℕ) (f : ℕ → ℂ) (c0 : ℕ) :
    ∑ x ∈ S.filter (fun x => x % M = c0 % M), f x =
      (1 / (M : ℂ)) * ∑ w ∈ M.divisors, ∑ c ∈ (range w).filter (fun c => Nat.Coprime c w),
        ee (-((c : ℝ) / w * c0)) * ∑ x ∈ S, f x * ee ((x : ℝ) * ((c : ℝ) / w)) := by
  set G : ℝ → ℂ := fun t => ee (-(t * c0)) * ∑ x ∈ S, f x * ee ((x : ℝ) * t) with hG
  have hGeq : ∀ t : ℝ, G t = ∑ x ∈ S, f x * ee (t * ((x : ℝ) - c0)) := by
    intro t
    simp only [hG, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [show t * ((x : ℝ) - c0) = -(t * c0) + (x : ℝ) * t by ring, ee_add]
    ring
  rw [show (∑ w ∈ M.divisors, ∑ c ∈ (range w).filter (fun c => Nat.Coprime c w),
        ee (-((c : ℝ) / w * c0)) * ∑ x ∈ S, f x * ee ((x : ℝ) * ((c : ℝ) / w))) =
      ∑ w ∈ M.divisors, ∑ c ∈ (range w).filter (fun c => Nat.Coprime c w), G ((c : ℝ) / w) from rfl,
    ← sum_range_regroup hM G]
  simp_rw [hGeq]
  rw [sum_filter, sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have := orth_ee hM x c0
  calc (if x % M = c0 % M then f x else 0)
      = f x * (if x % M = c0 % M then (1 : ℂ) else 0) := by split_ifs <;> simp
    _ = f x * ((1 / (M : ℂ)) * ∑ h ∈ range M, ee ((h : ℝ) / M * ((x : ℝ) - c0))) := by rw [this]
    _ = 1 / (M : ℂ) * ∑ h ∈ range M, f x * ee ((h : ℝ) / M * ((x : ℝ) - c0)) := by
        rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun h _ => ?_; ring

/-- The `w = 1` term is the mean. -/
lemma w_one_term (S : Finset ℕ) (f : ℕ → ℂ) (c0 : ℕ) :
    ∑ c ∈ (range 1).filter (fun c => Nat.Coprime c 1),
        ee (-((c : ℝ) / (1 : ℕ) * c0)) * ∑ x ∈ S, f x * ee ((x : ℝ) * ((c : ℝ) / (1 : ℕ))) =
      ∑ x ∈ S, f x := by
  have : (range 1).filter (fun c => Nat.Coprime c 1) = {0} := by decide
  rw [this, sum_singleton]
  simp [ee_zero]

/-- **Discrepancy of a progression in reduced denominators.** -/
theorem progression_discrepancy_le {M : ℕ} (hM : 1 ≤ M) (S : Finset ℕ) (f : ℕ → ℂ) (c0 : ℕ) :
    ‖∑ x ∈ S.filter (fun x => x % M = c0 % M), f x - (1 / (M : ℂ)) * ∑ x ∈ S, f x‖ ≤
      (1 / (M : ℝ)) * ∑ w ∈ M.divisors.erase 1, ∑ c ∈ (range w).filter (fun c => Nat.Coprime c w),
        ‖∑ x ∈ S, f x * ee ((x : ℝ) * ((c : ℝ) / w))‖ := by
  rw [progression_expansion hM, ← add_sum_erase _ _ (Nat.one_mem_divisors.2 (by omega)),
    w_one_term, mul_add, add_sub_cancel_left, norm_mul]
  have hMn : ‖(1 / (M : ℂ))‖ = 1 / (M : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hMn]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => (norm_sum_le _ _).trans
    (sum_le_sum fun c _ => ?_))
  rw [norm_mul, norm_ee, one_mul]

/-- **Cylinder form.** For a twisted cylinder `g` on `[0, b^m)` with `#Z ≠ 0`, the progression
discrepancy is at most `(#Z/M) ∑_{1 < w ∣ M} redSum(w)`. -/
theorem cyl_progression_discrepancy_le (C : TwCyl) {b m M : ℕ} (hM : 1 ≤ M)
    (hZ : (cardZ b m C.Z C.dv : ℝ) ≠ 0) (c0 : ℕ) :
    ‖∑ x ∈ (range (b ^ m)).filter (fun x => x % M = c0 % M), C.g b x -
        (1 / (M : ℂ)) * ∑ x ∈ range (b ^ m), C.g b x‖ ≤
      (cardZ b m C.Z C.dv : ℝ) / M *
        ∑ w ∈ M.divisors.erase 1, TermFullDigital.redSum C b m w := by
  refine (progression_discrepancy_le hM _ _ c0).trans (le_of_eq ?_)
  have hZc : ((cardZ b m C.Z C.dv : ℂ)) ≠ 0 := by exact_mod_cast hZ
  have hin : ∀ w c : ℕ, ‖∑ x ∈ range (b ^ m), C.g b x * ee ((x : ℝ) * ((c : ℝ) / w))‖ =
      (cardZ b m C.Z C.dv : ℝ) * ‖C.V b m ((c : ℝ) / w)‖ := by
    intro w c
    have hV : C.V b m ((c : ℝ) / w) = ((cardZ b m C.Z C.dv : ℂ))⁻¹ *
        ∑ x ∈ range (b ^ m), C.g b x * ee ((x : ℝ) * ((c : ℝ) / w)) := rfl
    have : ∑ x ∈ range (b ^ m), C.g b x * ee ((x : ℝ) * ((c : ℝ) / w)) =
        (cardZ b m C.Z C.dv : ℂ) * C.V b m ((c : ℝ) / w) := by
      rw [hV, ← mul_assoc, mul_inv_cancel₀ hZc, one_mul]
    rw [this, norm_mul, Complex.norm_natCast]
  simp_rw [hin]
  simp only [← mul_sum, TermFullDigital.redSum]
  ring

end DigitSums.H1.P1B1.TermFullAddExp

#print axioms DigitSums.H1.P1B1.TermFullAddExp.orth_ee
#print axioms DigitSums.H1.P1B1.TermFullAddExp.sum_range_regroup
#print axioms DigitSums.H1.P1B1.TermFullAddExp.progression_expansion
#print axioms DigitSums.H1.P1B1.TermFullAddExp.progression_discrepancy_le
#print axioms DigitSums.H1.P1B1.TermFullAddExp.cyl_progression_discrepancy_le
