import Mathlib
import DigitSums.H1A.ColumnFinalVaughan

/-!
# Collecting the bound (`ColumnFinalBound`, step G9e)

The output of `vaughan_bound` is put in the form `C (n+2)^e (M √u + (M + M₀) ε₁)` with
`ε₁ = 2^{-W₀ / 2^{K+1}}`, `K = S + 2D`.
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler H1ADivisor H1AVaughan
open scoped BigOperators ComplexConjugate

noncomputable section

/-- The decay unit. -/
def eps1 (W₀ K : ℕ) : ℝ := (2 : ℝ) ^ (-(W₀ : ℝ) / 2 ^ (K + 2))

lemma eps1_pos (W₀ K : ℕ) : 0 < eps1 W₀ K := by unfold eps1; positivity

lemma inv_two_pow_eq (W₀ : ℕ) : (1 : ℝ) / 2 ^ W₀ = (2 : ℝ) ^ (-(W₀ : ℝ)) := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]

lemma two_rpow_le_eps1 {W₀ K : ℕ} {r : ℝ} (hr : 1 / 2 ^ (K + 2) ≤ r) :
    (2 : ℝ) ^ (-(W₀ : ℝ) * r) ≤ eps1 W₀ K := by
  unfold eps1
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hW : (0 : ℝ) ≤ W₀ := by positivity
  have : (W₀ : ℝ) / 2 ^ (K + 2) ≤ W₀ * r := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hr hW
  have e1 : -(W₀ : ℝ) / 2 ^ (K + 2) = -((W₀ : ℝ) / 2 ^ (K + 2)) := neg_div _ _
  have e2 : -(W₀ : ℝ) * r = -((W₀ : ℝ) * r) := by ring
  rw [e1, e2]; linarith

lemma pow_bound_le_eps1 (W₀ K : ℕ) (r : ℝ) (hr : 1 / 2 ^ (K + 2) ≤ r) :
    ((1 : ℝ) / 2 ^ W₀) ^ r ≤ eps1 W₀ K := by
  rw [inv_two_pow_eq, ← Real.rpow_mul (by norm_num)]
  exact two_rpow_le_eps1 hr

lemma half_le (K : ℕ) : (1 : ℝ) / 2 ^ (K + 2) ≤ 1 / 4 := by
  apply one_div_le_one_div_of_le (by norm_num)
  calc (4 : ℝ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (K + 2) := pow_le_pow_right₀ (by norm_num) (by omega)

lemma inv_pow_le_eps1 (W₀ K : ℕ) : (1 : ℝ) / 2 ^ W₀ ≤ eps1 W₀ K := by
  have := pow_bound_le_eps1 W₀ K 1 (by linarith [half_le K]); simpa using this

lemma sqrt_inv_pow_le_eps1 (W₀ K : ℕ) : Real.sqrt ((1 : ℝ) / 2 ^ W₀) ≤ eps1 W₀ K := by
  rw [Real.sqrt_eq_rpow]; exact pow_bound_le_eps1 W₀ K _ (by linarith [half_le K])

lemma sqrt_sqrt_inv_pow_le_eps1 (W₀ K : ℕ) :
    Real.sqrt (Real.sqrt ((1 : ℝ) / 2 ^ W₀)) ≤ eps1 W₀ K := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  exact pow_bound_le_eps1 W₀ K _ (by linarith [half_le K])

lemma sqrt_mul_le_of_one_le {c y : ℝ} (hc : 1 ≤ c) (hy : 0 ≤ y) :
    Real.sqrt (c * y) ≤ c * Real.sqrt y := by
  rw [Real.sqrt_mul (by linarith)]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc Real.sqrt c ≤ Real.sqrt c * Real.sqrt c := by
        have : 1 ≤ Real.sqrt c := by rw [Real.one_le_sqrt]; exact hc
        nlinarith
    _ = c := Real.mul_self_sqrt (by linarith)

/-- The distribution term `δ' = (2 K opDelta)^{1/2^K}`: `δ' ≤ √δ' ≤ Cδ ε₁`. -/
lemma delta_bounds (W₀ K c : ℕ) (hc : 1 ≤ c)
    (h1 : (c : ℝ) * (1 / 2 ^ W₀) ≤ 1) :
    ((c : ℝ) * (1 / 2 ^ W₀)) ^ ((1 : ℝ) / (2 : ℝ) ^ K) ≤
        Real.sqrt (((c : ℝ) * (1 / 2 ^ W₀)) ^ ((1 : ℝ) / (2 : ℝ) ^ K)) ∧
      Real.sqrt (((c : ℝ) * (1 / 2 ^ W₀)) ^ ((1 : ℝ) / (2 : ℝ) ^ K)) ≤ c * eps1 W₀ K := by
  have hx0 : 0 ≤ (c : ℝ) * (1 / 2 ^ W₀) := by positivity
  set y := ((c : ℝ) * (1 / 2 ^ W₀)) ^ ((1 : ℝ) / (2 : ℝ) ^ K) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := Real.rpow_le_one hx0 h1 (by positivity)
  constructor
  · have hs : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy0
    have hs1 : Real.sqrt y ≤ 1 := by rw [Real.sqrt_le_one]; exact hy1
    have hs0 := Real.sqrt_nonneg y
    nlinarith
  · rw [hy, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0, Real.mul_rpow (by positivity) (by positivity)]
    have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
    have hr0 : (0 : ℝ) ≤ 1 / 2 ^ K * (1 / 2) := by positivity
    have hr1 : 1 / 2 ^ K * (1 / 2) ≤ (1 : ℝ) := by
      have : (1 : ℝ) / 2 ^ K ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      nlinarith
    have k1 : (c : ℝ) ^ (1 / 2 ^ K * (1 / 2) : ℝ) ≤ c := by
      calc (c : ℝ) ^ (1 / 2 ^ K * (1 / 2) : ℝ) ≤ (c : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hcR hr1
        _ = c := Real.rpow_one _
    have k2 : ((1 : ℝ) / 2 ^ W₀) ^ (1 / 2 ^ K * (1 / 2) : ℝ) ≤ eps1 W₀ K := by
      apply pow_bound_le_eps1
      rw [show K + 2 = K + 1 + 1 by ring, pow_succ, pow_succ,
        show (1 : ℝ) / 2 ^ K * (1 / 2) = 1 / (2 ^ K * 2) by field_simp]
      apply one_div_le_one_div_of_le (by positivity)
      have : (0 : ℝ) < 2 ^ K := by positivity
      nlinarith
    exact mul_le_mul k1 k2 (by positivity) (by positivity)

lemma log_mul_two_pow_le (x : ℝ) (hx : 1 ≤ x) (n : ℕ) : 2 + Real.log (x * 2 ^ n) ≤ x + 2 + n := by
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x)
  have := Real.log_two_lt_d9
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith

lemma colMass_le (b n Km : ℕ) (hn : 1 ≤ n) (hKm : 1 ≤ Km) :
    colMass b n Km ≤ ((Km : ℝ) + 4) ^ (4 * b + 2) * (n : ℝ) ^ (2 * b + 1) := by
  unfold colMass
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hKR : (1 : ℝ) ≤ Km := by exact_mod_cast hKm
  have a1 : 2 + Real.log ((Km : ℝ) * 2 ^ n) ≤ ((Km : ℝ) + 4) * n := by
    have := log_mul_two_pow_le Km hKR n; nlinarith
  have a2 : 2 + Real.log (((Km : ℝ) + 1) * 2 ^ n) ≤ ((Km : ℝ) + 4) * n := by
    have := log_mul_two_pow_le ((Km : ℝ) + 1) (by linarith) n; nlinarith
  have a0 : (((Km * (Km + 1) ^ (2 * b) : ℕ)) : ℝ) ≤ ((Km : ℝ) + 4) ^ (2 * b + 1) := by
    push_cast
    rw [pow_succ']
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (by positivity) (by positivity)
  have l1 : 0 ≤ 2 + Real.log ((Km : ℝ) * 2 ^ n) := two_add_log_nonneg (by
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num); nlinarith)
  have l2 : 0 ≤ 2 + Real.log (((Km : ℝ) + 1) * 2 ^ n) := two_add_log_nonneg (by
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num); nlinarith)
  calc (((Km * (Km + 1) ^ (2 * b) : ℕ)) : ℝ) * ((2 + Real.log ((Km : ℝ) * 2 ^ n)) *
        (2 + Real.log (((Km : ℝ) + 1) * 2 ^ n)) ^ (2 * b))
      ≤ ((Km : ℝ) + 4) ^ (2 * b + 1) * ((((Km : ℝ) + 4) * n) * (((Km : ℝ) + 4) * n) ^ (2 * b)) := by
        apply mul_le_mul a0 _ (by positivity) (by positivity)
        exact mul_le_mul a1 (pow_le_pow_left₀ l2 a2 _) (by positivity) (by positivity)
    _ = ((Km : ℝ) + 4) ^ (4 * b + 2) * (n : ℝ) ^ (2 * b + 1) := by rw [mul_pow]; ring

lemma one_le_colMass (b n Km : ℕ) (hKm : 1 ≤ Km) : 1 ≤ colMass b n Km := by
  unfold colMass
  have hKR : (1 : ℝ) ≤ Km := by exact_mod_cast hKm
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have l1 : 2 ≤ 2 + Real.log ((Km : ℝ) * 2 ^ n) := by
    have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ Km * 2 ^ n); linarith
  have l2 : 1 ≤ (2 + Real.log (((Km : ℝ) + 1) * 2 ^ n)) ^ (2 * b) := by
    apply one_le_pow₀
    have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ (Km + 1) * 2 ^ n); linarith
  have a0 : (1 : ℝ) ≤ (((Km * (Km + 1) ^ (2 * b) : ℕ)) : ℝ) := by
    have : 1 ≤ Km * (Km + 1) ^ (2 * b) := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this
  have : (1 : ℝ) ≤ (2 + Real.log ((Km : ℝ) * 2 ^ n)) * (2 + Real.log (((Km : ℝ) + 1) * 2 ^ n)) ^ (2 * b) := by
    nlinarith
  nlinarith

lemma sqrt_add_le' (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_left]
  · have h1 := Real.sq_sqrt hx
    have h2 := Real.sq_sqrt hy
    have h3 : 0 ≤ Real.sqrt x * Real.sqrt y := by positivity
    nlinarith
  · positivity

lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  have h := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ x)
  have h1 : 1 ≤ Real.sqrt x := by rw [Real.one_le_sqrt]; exact hx
  nlinarith

namespace ColSetting

variable (Q : ColSetting)

/-- `Km = S + 2D`. -/
def Km : ℕ := Q.S + 2 * Q.D

/-- The constant of the distribution term. -/
def cδ : ℕ := 2 * Q.Km * 2 ^ (3 * Q.P.No + 20)

/-- `C1` as a natural number. -/
def C1n : ℕ := (Q.P.No + 4) * 2 ^ (Q.P.F + 3) + 3

lemma C1_eq : Q.C1 = (Q.C1n : ℝ) := by unfold C1 C1n; push_cast; ring

/-- The decay unit of the instance. -/
def ε : ℝ := eps1 Q.P.W₀ Q.Km

/-- The target quantity. -/
def Zq : ℝ := Q.M * Real.sqrt Q.u + (Q.M + Q.M0) * Q.ε

lemma Zq_nonneg : 0 ≤ Q.Zq := by
  unfold Zq; have := Q.hM; have := Q.hM0; have := eps1_pos Q.P.W₀ Q.Km; unfold ε; positivity

lemma delta_eq : 2 * (((Q.S + 2 * Q.D : ℕ) : ℝ) * opDelta Q.P) = (Q.cδ : ℝ) * (1 / 2 ^ Q.P.W₀) := by
  unfold cδ Km opDelta; push_cast; ring

lemma cδ_pos : 1 ≤ Q.cδ := by
  unfold cδ Km; have := Q.hD; exact Nat.one_le_iff_ne_zero.2 (by positivity)

lemma piece_delta :
    (2 * (((Q.S + 2 * Q.D : ℕ) : ℝ) * opDelta Q.P)) ^ ((1 : ℝ) / (2 : ℝ) ^ (Q.S + 2 * Q.D)) ≤
        Real.sqrt ((2 * (((Q.S + 2 * Q.D : ℕ) : ℝ) * opDelta Q.P)) ^
          ((1 : ℝ) / (2 : ℝ) ^ (Q.S + 2 * Q.D))) ∧
      Real.sqrt ((2 * (((Q.S + 2 * Q.D : ℕ) : ℝ) * opDelta Q.P)) ^
          ((1 : ℝ) / (2 : ℝ) ^ (Q.S + 2 * Q.D))) ≤ Q.cδ * Q.ε := by
  rw [Q.delta_eq]
  have h1 : (Q.cδ : ℝ) * (1 / 2 ^ Q.P.W₀) ≤ 1 := by rw [← Q.delta_eq]; exact Q.hδ
  exact delta_bounds Q.P.W₀ Q.Km Q.cδ Q.cδ_pos h1

/-- The collected bound. -/
theorem collected (L U : ℕ) (hL : 1 ≤ L) (uE vE : ℕ)
    (hu : (Q.P.E + 1) * Q.P.Wmax + Q.P.F ≤ uE)
    (hv : 3 * Q.P.l + Q.Lam0 + Q.P.W₀ + Q.P.l + 1 ≤ vE)
    (hI : uE + vE + 3 * Q.P.l + Q.Lam0 + Q.P.W₀ + Q.P.l ≤ Q.P.n)
    (hu1 : Q.u ≤ 1) (hUW : uE + Q.P.W₀ ≤ Q.P.n) :
    ‖∑ m ∈ oddSet Q.P.n L U, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * Q.E m‖ ≤
      2 ^ Q.P.n * ((Q.P.n : ℝ) +
        2 * (((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n * (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) +
          (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1)))) +
        ((Q.P.n : ℝ) + 1) * (((Q.P.n : ℝ) + 2) ^ 3 *
          (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1)))) *
        Q.Zq := by
  have hV := Q.vaughan_bound L U hL uE vE hu hv hI
  refine hV.trans ?_
  have hM := Q.hM
  have hM0 := Q.hM0
  have hu0 := Q.hu0
  have hε := eps1_pos Q.P.W₀ Q.Km
  have hZ := Q.Zq_nonneg
  have hC1 := Q.C1_nonneg
  set Cm := colMass Q.P.b Q.P.n Q.Km with hCm
  have hCm1 : 1 ≤ Cm := one_le_colMass _ _ _ (by unfold Km; have := Q.hD; omega)
  set δ' := (2 * (((Q.S + 2 * Q.D : ℕ) : ℝ) * opDelta Q.P)) ^ ((1 : ℝ) / (2 : ℝ) ^ (Q.S + 2 * Q.D))
    with hδ'
  obtain ⟨hd1, hd2⟩ := Q.piece_delta
  have hδ'0 : 0 ≤ δ' := by rw [hδ']; have : 0 < opDelta Q.P := by unfold opDelta; positivity
                           positivity
  have hcδ : (1 : ℝ) ≤ Q.cδ := by exact_mod_cast Q.cδ_pos
  have hBp : Q.Bp = Cm * (Q.u + δ') := by unfold Bp; rw [hCm]; rfl
  have hsu : Q.u ≤ Real.sqrt Q.u := by
    have h := Real.mul_self_sqrt hu0
    have h1 : Real.sqrt Q.u ≤ 1 := by rw [Real.sqrt_le_one]; exact hu1
    have := Real.sqrt_nonneg Q.u
    nlinarith
  have hZ1 : Q.M * Real.sqrt Q.u + Q.M * Q.ε ≤ Q.Zq := by
    unfold Zq; have := mul_nonneg hM0 hε.le; unfold ε at *; nlinarith
  have hZ2 : Q.M0 * Q.ε ≤ Q.Zq := by
    unfold Zq; have := mul_nonneg hM (Real.sqrt_nonneg Q.u); have := mul_nonneg hM hε.le
    unfold ε at *; nlinarith
  -- (i)
  have k1 : Q.M * Q.Bp ≤ Cm * (1 + Q.cδ) * Q.Zq := by
    rw [hBp]
    have : Q.M * (Q.u + δ') ≤ (1 + Q.cδ) * Q.Zq := by
      have a1 : Q.M * Q.u ≤ Q.M * Real.sqrt Q.u := mul_le_mul_of_nonneg_left hsu hM
      have a2 : Q.M * δ' ≤ Q.cδ * (Q.M * Q.ε) := by
        have := mul_le_mul_of_nonneg_left (hd1.trans hd2) hM; linarith
      have a3 : 0 ≤ Q.M * Real.sqrt Q.u := by positivity
      have a4 : 0 ≤ Q.M * Q.ε := by unfold ε; positivity
      nlinarith
    have hCm0 : 0 ≤ Cm := by linarith
    calc Q.M * (Cm * (Q.u + δ')) = Cm * (Q.M * (Q.u + δ')) := by ring
      _ ≤ Cm * ((1 + Q.cδ) * Q.Zq) := mul_le_mul_of_nonneg_left this hCm0
      _ = _ := by ring
  -- (ii)
  have k2 : Q.Brest * Q.M0 ≤ (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1) * Q.Zq := by
    have e : Q.Brest = (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1) * (1 / 2 ^ Q.P.W₀) := by
      unfold Brest; ring
    rw [e]
    have h1 := inv_pow_le_eps1 Q.P.W₀ Q.Km
    have : (0 : ℝ) ≤ 2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1 := by positivity
    calc (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1) * (1 / 2 ^ Q.P.W₀) * Q.M0
        ≤ (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1) * Q.ε * Q.M0 := by
          unfold ε; gcongr
      _ = (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1) * (Q.M0 * Q.ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ2 this
  -- (iii)
  have k3 : Q.M * Real.sqrt (2 * Q.Bp) ≤ 2 * (Cm * (1 + Q.cδ)) * Q.Zq := by
    rw [hBp, show 2 * (Cm * (Q.u + δ')) = (2 * Cm) * (Q.u + δ') by ring,
      Real.sqrt_mul (by linarith)]
    have s1 : Real.sqrt (2 * Cm) ≤ 2 * Cm := sqrt_le_self_of_one_le (by linarith)
    have s2 : Real.sqrt (Q.u + δ') ≤ Real.sqrt Q.u + Q.cδ * Q.ε :=
      (sqrt_add_le' _ _ hu0 hδ'0).trans (by linarith)
    have s3 : Q.M * (Real.sqrt Q.u + Q.cδ * Q.ε) ≤ (1 + Q.cδ) * Q.Zq := by
      have a4 : 0 ≤ Q.M * Q.ε := by unfold ε; positivity
      have a3 : 0 ≤ Q.M * Real.sqrt Q.u := by positivity
      nlinarith
    have hs0 : 0 ≤ Real.sqrt (Q.u + δ') := Real.sqrt_nonneg _
    calc Q.M * (Real.sqrt (2 * Cm) * Real.sqrt (Q.u + δ'))
        ≤ Q.M * ((2 * Cm) * (Real.sqrt Q.u + Q.cδ * Q.ε)) := by
          apply mul_le_mul_of_nonneg_left _ hM
          exact mul_le_mul s1 s2 hs0 (by linarith)
      _ = 2 * Cm * (Q.M * (Real.sqrt Q.u + Q.cδ * Q.ε)) := by ring
      _ ≤ 2 * Cm * ((1 + Q.cδ) * Q.Zq) := mul_le_mul_of_nonneg_left s3 (by linarith)
      _ = _ := by ring
  -- (iv)
  have k4 : Q.M0 * Real.sqrt Q.Trest ≤ (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1) * Q.Zq := by
    have hc1 : (1 : ℝ) ≤ 2 ^ (Q.P.F + 1) := one_le_pow₀ (by norm_num)
    have hc2 : (1 : ℝ) ≤ 4 ^ Q.P.b * 6 * Q.C1 := by
      rw [Q.C1_eq]
      have : (3 : ℝ) ≤ Q.C1n := by unfold C1n; push_cast; nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) (Q.P.F + 3)]
      have : (1 : ℝ) ≤ 4 ^ Q.P.b := one_le_pow₀ (by norm_num)
      nlinarith
    have hy0 : (0 : ℝ) ≤ 1 / 2 ^ Q.P.W₀ := by positivity
    have t1 : Real.sqrt (2 ^ (Q.P.F + 1) / 2 ^ Q.P.W₀) ≤ 2 ^ (Q.P.F + 1) * Q.ε := by
      rw [div_eq_mul_one_div]
      refine (sqrt_mul_le_of_one_le hc1 hy0).trans ?_
      exact mul_le_mul_of_nonneg_left (sqrt_inv_pow_le_eps1 _ _) (by positivity)
    have t2 : Real.sqrt (Real.sqrt (4 ^ Q.P.b * 6 * Q.C1 / 2 ^ Q.P.W₀)) ≤
        4 ^ Q.P.b * 6 * Q.C1 * Q.ε := by
      rw [div_eq_mul_one_div]
      have u1 := sqrt_mul_le_of_one_le hc2 hy0
      have u2 : Real.sqrt (Real.sqrt (4 ^ Q.P.b * 6 * Q.C1 * (1 / 2 ^ Q.P.W₀))) ≤
          Real.sqrt (4 ^ Q.P.b * 6 * Q.C1 * Real.sqrt (1 / 2 ^ Q.P.W₀)) := Real.sqrt_le_sqrt u1
      refine u2.trans ((sqrt_mul_le_of_one_le hc2 (Real.sqrt_nonneg _)).trans ?_)
      exact mul_le_mul_of_nonneg_left (sqrt_sqrt_inv_pow_le_eps1 _ _) (by positivity)
    have hT : Real.sqrt Q.Trest ≤ (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1) * Q.ε := by
      unfold Trest
      refine (sqrt_add_le' _ _ (by positivity) (by positivity)).trans ?_
      have := add_le_add t1 t2; linarith
    calc Q.M0 * Real.sqrt Q.Trest ≤ Q.M0 * ((2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1) * Q.ε) :=
          mul_le_mul_of_nonneg_left hT hM0
      _ = (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1) * (Q.M0 * Q.ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ2 (by positivity)
  -- (v)
  have k5 : (2 : ℝ) ^ uE * Q.P.n * Q.M0 ≤ 2 ^ Q.P.n * Q.P.n * Q.Zq := by
    have h1 : (2 : ℝ) ^ uE ≤ 2 ^ Q.P.n * Q.ε := by
      have := inv_pow_le_eps1 Q.P.W₀ Q.Km
      have h2 : (2 : ℝ) ^ uE * 2 ^ Q.P.W₀ ≤ 2 ^ Q.P.n := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hUW
      have h3 : (2 : ℝ) ^ uE = 2 ^ Q.P.n * (2 ^ uE / 2 ^ Q.P.n) := by field_simp
      rw [h3]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ this
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hn0 : (0 : ℝ) ≤ Q.P.n := by positivity
    calc (2 : ℝ) ^ uE * Q.P.n * Q.M0 ≤ 2 ^ Q.P.n * Q.ε * Q.P.n * Q.M0 := by gcongr
      _ = 2 ^ Q.P.n * Q.P.n * (Q.M0 * Q.ε) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ2 (by positivity)
  -- combine
  have hn0 : (0 : ℝ) ≤ Q.P.n := by positivity
  have hp : (0 : ℝ) ≤ 2 ^ Q.P.n := by positivity
  have B1 : 2 * (Q.M * Q.Bp) + Q.Brest * Q.M0 ≤
      (2 * (Cm * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1)) * Q.Zq := by
    have e : (2 * (Cm * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1)) * Q.Zq =
        2 * (Cm * (1 + Q.cδ) * Q.Zq) + (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1) * Q.Zq := by ring
    rw [e]; linarith
  have B2 : Q.M * Real.sqrt (2 * Q.Bp) + Q.M0 * Real.sqrt Q.Trest ≤
      (2 * (Cm * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1)) * Q.Zq := by
    have e : (2 * (Cm * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1)) * Q.Zq =
        2 * (Cm * (1 + Q.cδ)) * Q.Zq + (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1) * Q.Zq := by ring
    rw [e]; linarith
  have T2 := mul_le_mul_of_nonneg_left B1
    (by positivity : (0 : ℝ) ≤ 2 * (((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n * 2 ^ Q.P.n)))
  have T3 := mul_le_mul_of_nonneg_left B2
    (by positivity : (0 : ℝ) ≤ ((Q.P.n : ℝ) + 1) * (((Q.P.n : ℝ) + 2) ^ 3 * 2 ^ Q.P.n))
  have e2 : 2 * (((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n * 2 ^ Q.P.n * (2 * (Q.M * Q.Bp) +
      Q.Brest * Q.M0))) = 2 * (((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n * 2 ^ Q.P.n)) *
      (2 * (Q.M * Q.Bp) + Q.Brest * Q.M0) := by ring
  have e3 : ((Q.P.n : ℝ) + 1) * (((Q.P.n : ℝ) + 2) ^ 3 * 2 ^ Q.P.n *
      (Q.M * Real.sqrt (2 * Q.Bp) + Q.M0 * Real.sqrt Q.Trest)) =
      ((Q.P.n : ℝ) + 1) * (((Q.P.n : ℝ) + 2) ^ 3 * 2 ^ Q.P.n) *
      (Q.M * Real.sqrt (2 * Q.Bp) + Q.M0 * Real.sqrt Q.Trest) := by ring
  rw [e2, e3]
  have := add_le_add (add_le_add k5 T2) T3
  refine this.trans (le_of_eq ?_)
  ring

end ColSetting

end

end ColumnCS
