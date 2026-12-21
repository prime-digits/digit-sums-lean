import DigitSums.H4P.SpecD5.N35_Minkowski
import DigitSums.H4P.SpecD5.N35_RieszAlg

namespace H4P.SpecD5.N35
noncomputable section
open Finset MeasureTheory Real

lemma ee_add' (s t : ℝ) : ee (s + t) = ee s * ee t := by
  unfold ee; rw [← Complex.exp_add]; push_cast; ring_nf

lemma ee_natpow (t : ℝ) (k : ℕ) : ee t ^ k = ee ((k : ℝ) * t) := by
  unfold ee; rw [← Complex.exp_natCast_mul]; push_cast; ring_nf

lemma ee_intpow (t : ℝ) (k : ℤ) : ee t ^ k = ee ((k : ℝ) * t) := by
  unfold ee; rw [← Complex.exp_intCast_mul]; push_cast; ring_nf

lemma ee_ne_zero (t : ℝ) : ee t ≠ 0 := by unfold ee; exact Complex.exp_ne_zero _

lemma ee_eq_one_iff (t : ℝ) : ee t = 1 ↔ ∃ m : ℤ, t = m := by
  unfold ee
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h2 : (2 * (π : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : (t : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ h2; rw [hm]; ring
    exact_mod_cast this
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [hm]; push_cast; ring⟩

/-- the roots `w_j = e((2j+1)/(4n))` of `z^{2n} = -1`. -/
def wr (n j : ℕ) : ℂ := ee ((2 * (j : ℝ) + 1) / (4 * n))

lemma wr_pow_N (n j : ℕ) (hn : 1 ≤ n) : wr n j ^ (2 * n) = -1 := by
  unfold wr
  rw [ee_natpow]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have : ((2 * n : ℕ) : ℝ) * ((2 * (j : ℝ) + 1) / (4 * n)) = (j : ℝ) + 1 / 2 := by
    push_cast; field_simp; ring
  rw [this]
  unfold ee
  have : 2 * (π : ℂ) * Complex.I * (((j : ℝ) + 1 / 2 : ℝ) : ℂ) =
      (j : ℂ) * (2 * π * Complex.I) + π * Complex.I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
  ring

lemma wr_powsum (n : ℕ) (hn : 1 ≤ n) (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < 2 * n) :
    ∑ j ∈ range (2 * n), wr n j ^ r = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  set x : ℂ := ee ((r : ℝ) / (2 * n)) with hx
  have hterm : ∀ j : ℕ, wr n j ^ r = ee ((r : ℝ) / (4 * n)) * x ^ j := by
    intro j
    unfold wr
    rw [ee_natpow, hx, ee_natpow, ← ee_add']
    congr 1
    field_simp; ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]
  have hx1 : x ≠ 1 := by
    rw [hx, Ne, ee_eq_one_iff]
    rintro ⟨m, hm⟩
    have h1 : (r : ℝ) = 2 * n * m := by
      field_simp at hm; linarith
    have h2 : (r : ℤ) = 2 * n * m := by exact_mod_cast h1
    have hm0 : m ≠ 0 := by rintro rfl; simp at h2; omega
    rcases lt_or_gt_of_ne hm0 with h | h
    · nlinarith
    · nlinarith
  have hxN : x ^ (2 * n) = 1 := by
    rw [hx, ee_natpow, ee_eq_one_iff]
    exact ⟨r, by push_cast; field_simp⟩
  have := geom_sum_eq hx1 (2 * n)
  rw [hxN, sub_self, zero_div] at this
  rw [this, mul_zero]

/-- the key identity: `∑_j w_j^m/(1-w_j)^2 = (N/4)(2m-N-2)` for the roots of `z^{2n} = -1`. -/
lemma wr_rootsum (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 * n + 1) :
    ∑ j ∈ range (2 * n), wr n j ^ m / (1 - wr n j) ^ 2 =
      ((2 * n : ℕ) : ℂ) / 4 * (2 * m - ((2 * n : ℕ) : ℂ) - 2) :=
  rootsum_double (2 * n) (by omega) (wr n) (fun j _ => wr_pow_N n j hn)
    (fun r h1 h2 => wr_powsum n hn r h1 h2) m hm1 hm2


lemma wr_ne_zero (n j : ℕ) : wr n j ≠ 0 := ee_ne_zero _

lemma wr_one_sub_ne (n j : ℕ) (hn : 1 ≤ n) : 1 - wr n j ≠ 0 := by
  intro h
  have h1 : wr n j = 1 := by linear_combination -h
  have := wr_pow_N n j hn
  rw [h1] at this; norm_num at this

/-- `(1-w)^2 = -4 w sin^2(s)` for `w = e^{2is}`. -/
lemma one_sub_sq (n j : ℕ) (hn : 1 ≤ n) :
    (1 - wr n j) ^ 2 = -4 * wr n j * ((Real.sin ((2 * j + 1) * π / (4 * n)) : ℝ) : ℂ) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  set s : ℝ := (2 * j + 1) * π / (4 * n) with hs
  have hw : wr n j = Complex.exp (s * Complex.I) ^ 2 := by
    unfold wr ee
    rw [← Complex.exp_natCast_mul]
    congr 1
    rw [hs]; push_cast; field_simp
  have h2 := Complex.two_sin (s : ℂ)
  rw [Complex.ofReal_sin]
  have hE : Complex.exp (-(s : ℂ) * Complex.I) * Complex.exp (s * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  set E := Complex.exp ((s : ℂ) * Complex.I)
  have hE' : Complex.exp (-(s : ℂ) * Complex.I) = E⁻¹ := by
    exact eq_inv_of_mul_eq_one_left hE
  rw [hE'] at h2
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have : Complex.sin (s : ℂ) = (E⁻¹ - E) * Complex.I / 2 := by linear_combination h2 / 2
  rw [this, hw]
  field_simp
  ring_nf
  rw [Complex.I_sq]; ring

lemma term_eq (n j : ℕ) (hn : 1 ≤ n) (hj : j < 2 * n) (k : ℤ) (hk : -(n : ℤ) ≤ k) (hk2 : k ≤ n) :
    ((2 * π * (-1) ^ j / (4 * n * Real.sin ((2 * j + 1) * π / (4 * n)) ^ 2) : ℝ) : ℂ) *
        ee ((k : ℝ) * ((2 * j + 1) / (4 * n))) =
      (2 * π * Complex.I / n) * (wr n j ^ (n + k + 1).toNat / (1 - wr n j) ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn'
  have hsin : (Real.sin ((2 * j + 1) * π / (4 * n)) : ℝ) ≠ 0 := (sin_quarter_pos j n hn hj).ne'
  have ha : ((Real.sin ((2 * j + 1) * π / (4 * n)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsin
  have hw0 := wr_ne_zero n j
  have h1 := wr_one_sub_ne n j hn
  have hsq := one_sub_sq n j hn
  have hk1 : ee ((k : ℝ) * ((2 * j + 1) / (4 * n))) = wr n j ^ k := by
    unfold wr; rw [ee_intpow]
  have hq : (-1 : ℂ) ^ j = -Complex.I * wr n j ^ n := by
    have := ee_quarter j n hn
    have e2 : wr n j ^ n = ee ((n : ℝ) * ((2 * j + 1) / (4 * n))) := by
      unfold wr; rw [ee_natpow]
    rw [e2, this]
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((-1 : ℂ) ^ j) * this
  have hm : (((n + k + 1).toNat : ℕ) : ℤ) = n + k + 1 := Int.toNat_of_nonneg (by omega)
  have hpow : wr n j ^ (n + k + 1).toNat = wr n j ^ n * wr n j ^ k * wr n j := by
    rw [← zpow_natCast, hm, zpow_add₀ hw0, zpow_add₀ hw0, zpow_natCast, zpow_one]
  rw [hk1, hpow]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  rw [hq, hsq]
  field_simp


lemma riesz_node (n : ℕ) (hn : 1 ≤ n) (k : ℤ) (hk : -(n : ℤ) ≤ k) (hk2 : k ≤ n) :
    ∑ j ∈ range (2 * n),
      ((2 * π * (-1) ^ j / (4 * n * Real.sin ((2 * j + 1) * π / (4 * n)) ^ 2) : ℝ) : ℂ) *
        ee ((k : ℝ) * ((2 * j + 1) / (4 * n))) = 2 * π * Complex.I * k := by
  rw [Finset.sum_congr rfl (fun j hj => term_eq n j hn (Finset.mem_range.1 hj) k hk hk2),
    ← Finset.mul_sum]
  have hm : (((n + k + 1).toNat : ℕ) : ℤ) = n + k + 1 := Int.toNat_of_nonneg (by omega)
  have h := wr_rootsum n hn (n + k + 1).toNat (by omega) (by omega)
  have hmC : (((n + k + 1).toNat : ℕ) : ℂ) = n + k + 1 := by exact_mod_cast hm
  rw [h, hmC]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  push_cast
  field_simp
  ring

/-- **Riesz interpolation formula** (Q13108): the input `RieszFormula` of `bernstein_of_riesz`,
now a theorem. -/
theorem riesz_formula : RieszFormula := by
  intro n hn c x
  have hT : ∀ j ∈ range (2 * n), trig n c (x + (2 * j + 1) / (4 * n)) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * ee ((k : ℝ) * x) *
        ee ((k : ℝ) * ((2 * j + 1) / (4 * n))) := by
    intro j _
    unfold trig
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_add, ee_add']; ring
  rw [Finset.sum_congr rfl (fun j hj => by rw [hT j hj])]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold trigD
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  have := riesz_node n hn k hk.1 hk.2
  calc c k * (2 * (π : ℂ) * Complex.I * (k : ℂ)) * ee ((k : ℝ) * x)
      = c k * ee ((k : ℝ) * x) * (2 * π * Complex.I * k) := by ring
    _ = c k * ee ((k : ℝ) * x) * ∑ j ∈ range (2 * n),
      ((2 * π * (-1) ^ j / (4 * n * Real.sin ((2 * j + 1) * π / (4 * n)) ^ 2) : ℝ) : ℂ) *
        ee ((k : ℝ) * ((2 * j + 1) / (4 * n))) := by rw [this]
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

theorem lit_bernstein : Lit_Zyg02_LpBernstein :=
  bernstein_of_riesz riesz_formula (mass_of_formula riesz_formula)

/-- **N3.5 `lem:sampling`, unconditional** (sup form): no literature input. -/
theorem lem_sampling_uncond {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (c : ℤ → ℂ) {p : ℝ} (hp : 1 ≤ p) (y : ι → ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ i j, i ≠ j → ∀ m : ℤ, δ ≤ |y i - y j - m|) :
    ∑ i, sSup ((fun x => ‖trig n c x‖ ^ p) '' Set.Icc (y i - δ / 2) (y i + δ / 2)) ≤
      (δ⁻¹ + 2 * π * p * n) * ∫ s in (0 : ℝ)..1, ‖trig n c s‖ ^ p :=
  lem_sampling lit_bernstein n c hp y hδ0 hδ1 hsep

/-- Bridge to the Gate D8 / Spec `e`: `ee t = exp(2π i t)` literally (`GateD8.LMSTruncWindow.e`). -/
lemma ee_eq_gate_e (t : ℝ) : ee t = Complex.exp (2 * Real.pi * Complex.I * t) := rfl

end
end H4P.SpecD5.N35
