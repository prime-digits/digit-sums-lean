import Mathlib
import DigitSums.H1.RedMParseval
import DigitSums.H1.RedMTrivialG
import DigitSums.H1.RedMDivSum

/-!
# The zero lift in (B4) (`prop:both`, l. 2176)

Source: `/tmp/final/P1.tex`, proof of `prop:both`, l. 2176: "At zero lift, working with
the reduced modulus `q'` and unit multiplier just described, `x' - x` is a multiple of `q'` with
`≺ 1` choices. The remaining sum in `x` has coefficients independent of the multiplier. At fixed
`j ≠ 0` marginal domination and orthogonality bound its mean square by `≺ A(1 + A(j,q')/q')`.
Averaging over `0 < |j| ≺ L` and paying the single lift weight `1/W` gives `≺ A/W ≤ A²/Q`."

For `T_b = Σ_{x∈X} a_x e_q(j b x̄)` with all `x ∈ X` units mod `q` (the uniform average over all
residues `b`, which dominates the shift average by marginal domination):
* `zero_lift_orth`: `Σ_{b mod q} |T_b|² ≤ q Σ_{x₁,x₂ ∈ X, j(x̄₁ - x̄₂) ≡ 0} |a_{x₁}||a_{x₂}|`;
* `zero_lift_mean_square`: if `X ⊆ [lo, lo + H]` and `|a| ≤ 1`, then
  `Σ_{b mod q} |T_b|² ≤ q |X| (H/d + 2)`, `d = q/(j, q)`, i.e. the text's
  `q⁻¹ Σ_b |T_b|² ≤ A(A(j,q)/q + 2)`;
* `sum_j_inv_cond_le`: `Σ_{0<j≤J} (H/d_j + 2) ≤ H J τ(q)/q + 2J` (the average over `j`).

Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.RedM

/-- `T_b = Σ_{x∈X} a_x ψ(b · j x̄)` on `ZMod q`. -/
def zeroLiftSum (q : ℕ) [NeZero q] (X : Finset ℤ) (a : ℤ → ℂ) (j : ℤ) (b : ZMod q) : ℂ :=
  ∑ x ∈ X, a x * psi q (b * ((j : ZMod q) * ((x : ZMod q))⁻¹))

/-- **Orthogonality** (`prop:both`, l. 2176).
Rigor: proved in Lean (standard axioms). -/
theorem zero_lift_orth (q : ℕ) [NeZero q] (X : Finset ℤ) (a : ℤ → ℂ) (j : ℤ) :
    ∑ b : ZMod q, ‖zeroLiftSum q X a j b‖ ^ 2
      ≤ (q : ℝ) * ∑ x1 ∈ X, ∑ x2 ∈ X,
          (if (j : ZMod q) * (((x1 : ZMod q))⁻¹ - ((x2 : ZMod q))⁻¹) = 0
            then ‖a x1‖ * ‖a x2‖ else 0) := by
  classical
  set r : ℤ → ZMod q := fun x => (j : ZMod q) * ((x : ZMod q))⁻¹ with hr
  have hsq : ∀ b, ((‖zeroLiftSum q X a j b‖ ^ 2 : ℝ) : ℂ)
      = ∑ x1 ∈ X, ∑ x2 ∈ X, a x1 * conj (a x2) * psi q (b * (r x1 - r x2)) := by
    intro b
    have h : ((‖zeroLiftSum q X a j b‖ ^ 2 : ℝ) : ℂ)
        = zeroLiftSum q X a j b * conj (zeroLiftSum q X a j b) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h, zeroLiftSum, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x1 _ => Finset.sum_congr rfl (fun x2 _ => ?_))
    rw [map_mul (starRingEnd ℂ), ← psi_mul_conj]
    ring
  have htot : ((∑ b : ZMod q, ‖zeroLiftSum q X a j b‖ ^ 2 : ℝ) : ℂ)
      = ∑ x1 ∈ X, ∑ x2 ∈ X, a x1 * conj (a x2) * (if r x1 - r x2 = 0 then (q : ℂ) else 0) := by
    rw [Complex.ofReal_sum]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x1 _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x2 _ => ?_)
    rw [← Finset.mul_sum, sum_psi]
  have h0 : 0 ≤ ∑ b : ZMod q, ‖zeroLiftSum q X a j b‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn := congrArg (fun z : ℂ => ‖z‖) htot
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] at hn
  rw [hn]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x1 _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x2 _ => ?_)
  have e : r x1 - r x2 = (j : ZMod q) * (((x1 : ZMod q))⁻¹ - ((x2 : ZMod q))⁻¹) := by
    simp only [hr]; ring
  rw [e]
  split_ifs
  · rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast]; ring_nf; rfl
  · simp

/-- Integers in `[lo, lo + H]`, pairwise congruent mod `d ≥ 1`: at most `H/d + 2`. -/
lemma card_int_congr_le (S : Finset ℤ) (lo : ℤ) (H d : ℕ) (hd : 0 < d)
    (hS : ∀ x ∈ S, lo ≤ x ∧ x ≤ lo + H) (hc : ∀ x ∈ S, ∀ x' ∈ S, (d : ℤ) ∣ x - x') :
    (S.card : ℝ) ≤ (H : ℝ) / d + 2 := by
  classical
  set φ : ℤ → ℕ := fun x => (x - lo).toNat with hφ
  have hφv : ∀ x ∈ S, ((φ x : ℕ) : ℤ) = x - lo := fun x hx => by
    simp only [hφ]; rw [Int.toNat_of_nonneg (by linarith [(hS x hx).1])]
  have hinj : Set.InjOn φ S := by
    intro x hx x' hx' h
    have := congrArg (fun n : ℕ => (n : ℤ)) h
    rw [hφv x hx, hφv x' hx'] at this
    linarith
  have hcard : (S.image φ).card = S.card := Finset.card_image_of_injOn hinj
  have h := card_congr_le (S.image φ) 0 H d hd (by omega) (fun y hy => ?_) (fun y hy y' hy' => ?_)
  · rw [hcard] at h; simpa using h
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    refine ⟨Nat.zero_le _, ?_⟩
    have := hφv x hx
    have h2 := (hS x hx).2
    omega
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy'
    apply Nat.ModEq.symm
    apply Nat.modEq_of_dvd
    rw [hφv x hx, hφv x' hx']
    have := hc x' hx' x hx
    have e : x - lo - (x' - lo) = -(x' - x) := by ring
    rw [e]
    exact (Int.dvd_neg).2 this

/-- `j (x̄₁ - x̄₂) ≡ 0 (mod q)` for units forces `q/(j, q) ∣ x₁ - x₂`. -/
lemma dvd_of_inv_sub (q : ℕ) [NeZero q] (j x1 x2 : ℤ) (h1 : IsUnit (x1 : ZMod q))
    (h2 : IsUnit (x2 : ZMod q))
    (h : (j : ZMod q) * (((x1 : ZMod q))⁻¹ - ((x2 : ZMod q))⁻¹) = 0) :
    ((q / Int.gcd j q : ℕ) : ℤ) ∣ x1 - x2 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have e1 := ZMod.mul_inv_of_unit _ h1
  have e2 := ZMod.mul_inv_of_unit _ h2
  have hz : ((j * (x2 - x1) : ℤ) : ZMod q) = 0 := by
    push_cast
    linear_combination (x1 : ZMod q) * (x2 : ZMod q) * h - (j : ZMod q) * (x2 : ZMod q) * e1
      + (j : ZMod q) * (x1 : ZMod q) * e2
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  set g := Int.gcd j q with hg
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hq.ne')
  have hgq : (g : ℤ) ∣ (q : ℤ) := Int.gcd_dvd_right j q
  have hgj : (g : ℤ) ∣ j := Int.gcd_dvd_left j q
  have hcast : ((q / g : ℕ) : ℤ) = (q : ℤ) / g := by
    rw [Int.natCast_div]
  rw [hcast]
  have hcop : Int.gcd ((q : ℤ) / g) (j / g) = 1 := by
    rw [Int.gcd_comm]
    exact Int.gcd_ediv_gcd_ediv_gcd hg0
  apply Int.dvd_of_dvd_mul_right_of_gcd_one (b := j / g) _ hcop
  obtain ⟨k, hk⟩ := hz
  obtain ⟨q', hq'⟩ := hgq
  obtain ⟨j', hj'⟩ := hgj
  have hgz : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
  rw [hq', Int.mul_ediv_cancel_left _ hgz]
  rw [hj', Int.mul_ediv_cancel_left _ hgz]
  refine ⟨-k, ?_⟩
  rw [hq', hj'] at hk
  have : (g : ℤ) * (j' * (x2 - x1)) = (g : ℤ) * (q' * k) := by linear_combination hk
  have h3 := mul_left_cancel₀ hgz this
  linear_combination -h3

/-- **Mean square at the zero lift** (`prop:both`, l. 2176): for `X ⊆ [lo, lo + H]` of units
mod `q` and `|a| ≤ 1`, `Σ_{b mod q} |T_b|² ≤ q |X| (H/d + 2)` with `d = q/(j, q)`.
Rigor: proved in Lean (standard axioms). -/
theorem zero_lift_mean_square (q : ℕ) [NeZero q] (X : Finset ℤ) (lo : ℤ) (H : ℕ)
    (hX : ∀ x ∈ X, lo ≤ x ∧ x ≤ lo + H) (hU : ∀ x ∈ X, IsUnit (x : ZMod q)) (a : ℤ → ℂ)
    (ha : ∀ x, ‖a x‖ ≤ 1) (j : ℤ) :
    ∑ b : ZMod q, ‖zeroLiftSum q X a j b‖ ^ 2
      ≤ (q : ℝ) * (X.card * ((H : ℝ) / (q / Int.gcd j q : ℕ) + 2)) := by
  classical
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hd : 0 < q / Int.gcd j q := by
    have hdv : (Int.gcd j q : ℤ) ∣ ((q : ℕ) : ℤ) := Int.gcd_dvd_right j q
    apply Nat.div_pos (Nat.le_of_dvd hq (Int.natCast_dvd_natCast.mp hdv))
    exact Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hq.ne')
  refine (zero_lift_orth q X a j).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hrow : ∀ x1 ∈ X, ∑ x2 ∈ X,
      (if (j : ZMod q) * (((x1 : ZMod q))⁻¹ - ((x2 : ZMod q))⁻¹) = 0
        then ‖a x1‖ * ‖a x2‖ else 0) ≤ (H : ℝ) / (q / Int.gcd j q : ℕ) + 2 := by
    intro x1 hx1
    calc _ ≤ ∑ x2 ∈ X, (if (j : ZMod q) * (((x1 : ZMod q))⁻¹ - ((x2 : ZMod q))⁻¹) = 0
            then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun x2 _ => ?_
          split_ifs
          · calc ‖a x1‖ * ‖a x2‖ ≤ 1 * 1 := mul_le_mul (ha _) (ha _) (norm_nonneg _) zero_le_one
              _ = 1 := by ring
          · exact le_refl _
      _ = ((X.filter (fun x2 : ℤ => (j : ZMod q) *
            (((x1 : ZMod q))⁻¹ - ((x2 : ZMod q))⁻¹) = 0)).card : ℝ) := by
          rw [Finset.sum_boole]
      _ ≤ _ := by
          refine card_int_congr_le _ lo H (q / Int.gcd j q) hd (fun x hx => hX x (mem_filter.1 hx).1) ?_
          intro x hx x' hx'
          have c1 := dvd_of_inv_sub q j x1 x (hU x1 hx1) (hU x (mem_filter.1 hx).1)
            (mem_filter.1 hx).2
          have c2 := dvd_of_inv_sub q j x1 x' (hU x1 hx1) (hU x' (mem_filter.1 hx').1)
            (mem_filter.1 hx').2
          have := dvd_sub c2 c1
          have e : x1 - x' - (x1 - x) = x - x' := by ring
          rwa [e] at this
  calc _ ≤ ∑ _x1 ∈ X, ((H : ℝ) / (q / Int.gcd j q : ℕ) + 2) := Finset.sum_le_sum hrow
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Average over `j`** (`prop:both`, l. 2176): `Σ_{0<j≤J} (H/(q/(j,q)) + 2) ≤ H J τ(q)/q + 2J`.
Rigor: proved in Lean (standard axioms). -/
theorem sum_j_inv_cond_le (q H J : ℕ) (hq : 0 < q) :
    ∑ j ∈ Ioc 0 J, ((H : ℝ) / (q / Int.gcd (j : ℤ) q : ℕ) + 2)
      ≤ (H : ℝ) * J * q.divisors.card / q + 2 * J := by
  have hterm : ∀ j ∈ Ioc 0 J, (H : ℝ) / (q / Int.gcd (j : ℤ) q : ℕ)
      = (H : ℝ) * (Nat.gcd j q : ℕ) / q := by
    intro j _
    have hg : Int.gcd (j : ℤ) q = Nat.gcd j q := Int.gcd_natCast_natCast j q
    rw [hg]
    have hdvd : Nat.gcd j q ∣ q := Nat.gcd_dvd_right j q
    have hgpos : 0 < Nat.gcd j q := Nat.gcd_pos_of_pos_right _ hq
    rw [Nat.cast_div hdvd (by exact_mod_cast hgpos.ne')]
    have : (0 : ℝ) < q := by exact_mod_cast hq
    have : (0 : ℝ) < (Nat.gcd j q : ℕ) := by exact_mod_cast hgpos
    field_simp
  rw [Finset.sum_add_distrib, Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ioc,
    Nat.sub_zero, nsmul_eq_mul]
  have hs := sum_gcd_le q J hq
  have hs' : (∑ j ∈ Ioc 0 J, (Nat.gcd j q : ℝ)) ≤ (J : ℝ) * q.divisors.card := by
    exact_mod_cast hs
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have : ∑ j ∈ Ioc 0 J, (H : ℝ) * (Nat.gcd j q : ℕ) / q
      = (H : ℝ) / q * ∑ j ∈ Ioc 0 J, (Nat.gcd j q : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [this]
  have hH : (0 : ℝ) ≤ H / q := by positivity
  have := mul_le_mul_of_nonneg_left hs' hH
  have e : (H : ℝ) / q * ((J : ℝ) * q.divisors.card) = (H : ℝ) * J * q.divisors.card / q := by
    ring
  linarith

end DigitSums.H1.RedM
