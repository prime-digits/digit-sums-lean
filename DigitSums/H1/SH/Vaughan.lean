import Mathlib

/-!
# Vaughan's identity for `Λ` and `μ` against a completely multiplicative twist

Exact combinatorial identities (Iwaniec–Kowalski, Prop. 13.4, and its `μ` analogue) used by the
small-height argument: for `G` supported on `n > U` and `lam` completely multiplicative,
the sums `∑_{n ≤ X} Λ(n) lam(n) G(n)` and `∑_{n ≤ X} μ(n) lam(n) G(n)` split into Type I and
Type II sums with explicit coefficients `cI`, `mmI`, `aII`, `bIILam`, `bIIMu`.
-/

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt ArithmeticFunction.zeta

noncomputable section

namespace DigitSums.H1.SH

/-- Type I coefficient for Λ: c_U(ℓ) = ∑_{bc = ℓ, b ≤ U, c ≤ U} μ(b) Λ(c). -/
def cI (U ℓ : ℕ) : ℝ :=
  ∑ p ∈ ℓ.divisorsAntidiagonal with p.1 ≤ U ∧ p.2 ≤ U, (μ p.1 : ℝ) * Λ p.2
/-- Type I coefficient for μ: (M*M)(ℓ), M = μ·1_{≤U}. -/
def mmI (U ℓ : ℕ) : ℝ :=
  ∑ p ∈ ℓ.divisorsAntidiagonal with p.1 ≤ U ∧ p.2 ≤ U, (μ p.1 : ℝ) * μ p.2
/-- Type II first coefficient: a_U(m) = ∑_{d ∣ m, d > U} μ(d). -/
def aII (U m : ℕ) : ℝ := ∑ d ∈ m.divisors with U < d, (μ d : ℝ)
/-- Type II second coefficient for Λ: `Λ(k) 1_{k > U}`. -/
def bIILam (U k : ℕ) : ℝ := if U < k then Λ k else 0
/-- Type II second coefficient for μ: `μ(k) 1_{k > U}`. -/
def bIIMu (U k : ℕ) : ℝ := if U < k then (μ k : ℝ) else 0

namespace VaughanAux

open ArithmeticFunction (log vonMangoldt_mul_zeta coe_moebius_mul_coe_zeta)

/-- `M = μ · 1_{≤ U}` as an arithmetic function. -/
def Mt (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then (μ n : ℝ) else 0, by simp⟩

/-- `Λ · 1_{≤ U}` as an arithmetic function. -/
def Lt (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then Λ n else 0, by simp⟩

@[simp] lemma Mt_apply (U n : ℕ) : Mt U n = if n ≤ U then (μ n : ℝ) else 0 := rfl
@[simp] lemma Lt_apply (U n : ℕ) : Lt U n = if n ≤ U then Λ n else 0 := rfl

lemma ring_lam (U : ℕ) :
    (Λ : ArithmeticFunction ℝ) = Mt U * log + Lt U - Mt U * Lt U * (ζ : ArithmeticFunction ℝ)
      + ((μ : ArithmeticFunction ℝ) - Mt U) * (ζ : ArithmeticFunction ℝ) * (Λ - Lt U) := by
  have hz : (Λ : ArithmeticFunction ℝ) * ζ = log := vonMangoldt_mul_zeta
  have hmz : ((μ : ArithmeticFunction ℝ) * ζ : ArithmeticFunction ℝ) = 1 :=
    coe_moebius_mul_coe_zeta
  linear_combination (-(Λ - Lt U)) * hmz + Mt U * hz

lemma ring_mu (U : ℕ) :
    (μ : ArithmeticFunction ℝ) = Mt U + Mt U - Mt U * Mt U * (ζ : ArithmeticFunction ℝ)
      + ((μ : ArithmeticFunction ℝ) - Mt U) * (ζ : ArithmeticFunction ℝ)
        * ((μ : ArithmeticFunction ℝ) - Mt U) := by
  have hmz : ((μ : ArithmeticFunction ℝ) * ζ : ArithmeticFunction ℝ) = 1 :=
    coe_moebius_mul_coe_zeta
  linear_combination (-((μ : ArithmeticFunction ℝ) - 2 * Mt U)) * hmz

lemma Mt_mul_Lt (U ℓ : ℕ) : (Mt U * Lt U) ℓ = cI U ℓ := by
  rw [ArithmeticFunction.mul_apply, cI, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Mt_apply, Lt_apply]
  split_ifs <;> simp_all

lemma Mt_mul_Mt (U ℓ : ℕ) : (Mt U * Mt U) ℓ = mmI U ℓ := by
  rw [ArithmeticFunction.mul_apply, mmI, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Mt_apply]
  split_ifs <;> simp_all

lemma sub_Mt_mul_zeta (U m : ℕ) :
    (((μ : ArithmeticFunction ℝ) - Mt U) * (ζ : ArithmeticFunction ℝ)) m = aII U m := by
  rw [ArithmeticFunction.coe_mul_zeta_apply, aII, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [sub_apply, Mt_apply, ArithmeticFunction.intCoe_apply]
  split_ifs <;> first | (exfalso; omega) | ring

lemma sub_Lt_apply (U k : ℕ) : ((Λ : ArithmeticFunction ℝ) - Lt U) k = bIILam U k := by
  simp only [sub_apply, Lt_apply, bIILam]
  split_ifs <;> first | (exfalso; omega) | ring

lemma sub_Mt_apply (U k : ℕ) : ((μ : ArithmeticFunction ℝ) - Mt U) k = bIIMu U k := by
  simp only [sub_apply, Mt_apply, bIIMu, ArithmeticFunction.intCoe_apply]
  split_ifs <;> first | (exfalso; omega) | ring

lemma conv_zeta_eq (f : ArithmeticFunction ℝ) (n : ℕ) :
    (f * (ζ : ArithmeticFunction ℝ)) n = ∑ p ∈ n.divisorsAntidiagonal, f p.1 * 1 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h2 : p.2 ≠ 0 := by
    rw [Nat.mem_divisorsAntidiagonal] at hp
    exact right_ne_zero_of_mul (hp.1 ▸ hp.2 : p.1 * p.2 ≠ 0)
  simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, h2]

/-- Pointwise Vaughan identity for `Λ` at `n > U`. -/
lemma pointwise_lam (U n : ℕ) (hn : U < n) :
    Λ n = ∑ p ∈ n.divisorsAntidiagonal, Mt U p.1 * Real.log p.2
      - ∑ p ∈ n.divisorsAntidiagonal, cI U p.1 * 1
      + ∑ p ∈ n.divisorsAntidiagonal, aII U p.1 * bIILam U p.2 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (ring_lam U)
  simp only [add_apply, sub_apply] at h
  rw [h, conv_zeta_eq, ArithmeticFunction.mul_apply (f := Mt U), ArithmeticFunction.mul_apply
    (f := ((μ : ArithmeticFunction ℝ) - Mt U) * (ζ : ArithmeticFunction ℝ))]
  simp only [Lt_apply, show ¬ n ≤ U from not_le.mpr hn, ↓reduceIte, add_zero, ArithmeticFunction.log_apply,
    Mt_mul_Lt, sub_Mt_mul_zeta, sub_Lt_apply]

/-- Pointwise Vaughan identity for `μ` at `n > U`. -/
lemma pointwise_mu (U n : ℕ) (hn : U < n) :
    (μ n : ℝ) = - ∑ p ∈ n.divisorsAntidiagonal, mmI U p.1 * 1
      + ∑ p ∈ n.divisorsAntidiagonal, aII U p.1 * bIIMu U p.2 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (ring_mu U)
  simp only [add_apply, sub_apply,
    ArithmeticFunction.intCoe_apply] at h
  rw [h, conv_zeta_eq, ArithmeticFunction.mul_apply
    (f := ((μ : ArithmeticFunction ℝ) - Mt U) * (ζ : ArithmeticFunction ℝ))]
  simp only [Mt_apply, show ¬ n ≤ U from not_le.mpr hn, ↓reduceIte, Mt_mul_Mt, sub_Mt_mul_zeta, sub_Mt_apply]
  ring

/-- Hyperbola reindexing: `∑_{n ≤ X} ∑_{ak = n} F(a,k) = ∑_{a ≤ X} ∑_{k ≤ X/a} F(a,k)`. -/
lemma sum_antidiag_reindex (X : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ n ∈ Icc 1 X, ∑ p ∈ n.divisorsAntidiagonal, F p.1 p.2
      = ∑ a ∈ Icc 1 X, ∑ k ∈ Icc 1 (X / a), F a k := by
  set r : Finset (ℕ × ℕ) := (Icc 1 X ×ˢ Icc 1 X).filter (fun p => p.1 * p.2 ≤ X) with hr
  have hR : ∑ p ∈ r, F p.1 p.2 = ∑ a ∈ Icc 1 X, ∑ k ∈ Icc 1 (X / a), F a k := by
    apply Finset.sum_finset_product' r
    rintro ⟨a, k⟩
    simp only [hr, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨ha1, ha2⟩, hk1, _⟩, hak⟩
      exact ⟨⟨ha1, ha2⟩, hk1, (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [mul_comm a k])⟩
    · rintro ⟨⟨ha1, ha2⟩, hk1, hk2⟩
      have hak : k * a ≤ X := (Nat.le_div_iff_mul_le (by omega)).1 hk2
      have : k ≤ k * a := Nat.le_mul_of_pos_right k (by omega)
      refine ⟨⟨⟨ha1, ha2⟩, hk1, by omega⟩, by linarith [mul_comm a k]⟩
  rw [← hR, ← Finset.sum_fiberwise_of_maps_to (s := r) (t := Icc 1 X) (g := fun p => p.1 * p.2)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ⟨a, k⟩
    simp only [hr, mem_filter, mem_product, mem_Icc, Nat.mem_divisorsAntidiagonal] at hn ⊢
    constructor
    · rintro ⟨rfl, -⟩
      have ha : a ≠ 0 := left_ne_zero_of_mul (by omega : a * k ≠ 0)
      have hk : k ≠ 0 := right_ne_zero_of_mul (by omega : a * k ≠ 0)
      have h1 : a ≤ a * k := Nat.le_mul_of_pos_right a (by omega)
      have h2 : k ≤ a * k := Nat.le_mul_of_pos_left k (by omega)
      exact ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, hn.2⟩, rfl⟩
    · rintro ⟨_, h⟩
      exact ⟨h, by omega⟩
  · rintro ⟨a, k⟩ hp
    simp only [hr, mem_filter, mem_product, mem_Icc] at hp ⊢
    have : 1 ≤ a * k := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (by omega))
    exact ⟨this, hp.2⟩

/-- Summing a Dirichlet convolution against a completely multiplicative twist. -/
lemma sum_conv (X : ℕ) (A B : ℕ → ℝ) (lam : ℕ → ℂ) (hlam : ∀ m n, lam (m * n) = lam m * lam n)
    (G : ℕ → ℂ) :
    ∑ n ∈ Icc 1 X, ((∑ p ∈ n.divisorsAntidiagonal, A p.1 * B p.2 : ℝ) : ℂ) * lam n * G n
      = ∑ a ∈ Icc 1 X, ∑ k ∈ Icc 1 (X / a),
          (A a : ℂ) * (B k : ℂ) * lam a * lam k * G (a * k) := by
  rw [← sum_antidiag_reindex]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hp
  rw [← hp.1, hlam]
  ring

/-- Restricting the outer variable to the support of the summand. -/
lemma sum_restrict (X R : ℕ) (F : ℕ → ℕ → ℂ) (hF : ∀ a, R < a → ∀ k, F a k = 0) :
    ∑ a ∈ Icc 1 X, ∑ k ∈ Icc 1 (X / a), F a k
      = ∑ a ∈ Icc 1 R, ∑ k ∈ Icc 1 (X / a), F a k := by
  have h1 : ∑ a ∈ Icc 1 X, ∑ k ∈ Icc 1 (X / a), F a k
      = ∑ a ∈ Icc 1 (max X R), ∑ k ∈ Icc 1 (X / a), F a k := by
    apply Finset.sum_subset
    · intro a ha; simp only [mem_Icc] at ha ⊢; omega
    · intro a ha hna
      simp only [mem_Icc] at ha hna
      have : X / a = 0 := Nat.div_eq_of_lt (by omega)
      simp [this]
  have h2 : ∑ a ∈ Icc 1 R, ∑ k ∈ Icc 1 (X / a), F a k
      = ∑ a ∈ Icc 1 (max X R), ∑ k ∈ Icc 1 (X / a), F a k := by
    apply Finset.sum_subset
    · intro a ha; simp only [mem_Icc] at ha ⊢; omega
    · intro a ha hna
      simp only [mem_Icc] at ha hna
      exact Finset.sum_eq_zero fun k _ => hF a (by omega) k
  rw [h1, h2]

end VaughanAux

open VaughanAux

/-! ### Coefficient facts -/

theorem cI_eq_zero_of_gt (U ℓ : ℕ) (h : U ^ 2 < ℓ) : cI U ℓ = 0 := by
  refine Finset.sum_eq_zero fun p hp => ?_
  simp only [mem_filter, Nat.mem_divisorsAntidiagonal] at hp
  exfalso
  have := Nat.mul_le_mul hp.2.1 hp.2.2
  rw [hp.1.1, ← sq] at this
  omega

theorem mmI_eq_zero_of_gt (U ℓ : ℕ) (h : U ^ 2 < ℓ) : mmI U ℓ = 0 := by
  refine Finset.sum_eq_zero fun p hp => ?_
  simp only [mem_filter, Nat.mem_divisorsAntidiagonal] at hp
  exfalso
  have := Nat.mul_le_mul hp.2.1 hp.2.2
  rw [hp.1.1, ← sq] at this
  omega

lemma abs_moebius_real_le_one (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  have := ArithmeticFunction.abs_moebius_le_one (n := n)
  exact_mod_cast this

theorem abs_cI_le (U ℓ : ℕ) : |cI U ℓ| ≤ Real.log ℓ := by
  calc |cI U ℓ|
      ≤ ∑ p ∈ ℓ.divisorsAntidiagonal with p.1 ≤ U ∧ p.2 ≤ U, |(μ p.1 : ℝ) * Λ p.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ ℓ.divisorsAntidiagonal with p.1 ≤ U ∧ p.2 ≤ U, Λ p.2 := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
          (abs_moebius_real_le_one _)
    _ ≤ ∑ p ∈ ℓ.divisorsAntidiagonal, Λ p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    _ = Real.log ℓ := by
        rw [Nat.sum_divisorsAntidiagonal' (fun _ c => Λ c), ArithmeticFunction.vonMangoldt_sum]

theorem abs_mmI_le (U ℓ : ℕ) : |mmI U ℓ| ≤ (ℓ.divisors.card : ℝ) := by
  calc |mmI U ℓ|
      ≤ ∑ p ∈ ℓ.divisorsAntidiagonal with p.1 ≤ U ∧ p.2 ≤ U, |(μ p.1 : ℝ) * μ p.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ ℓ.divisorsAntidiagonal with p.1 ≤ U ∧ p.2 ≤ U, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [abs_mul]
        calc |(μ p.1 : ℝ)| * |(μ p.2 : ℝ)| ≤ 1 * 1 :=
              mul_le_mul (abs_moebius_real_le_one _) (abs_moebius_real_le_one _)
                (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ ≤ ∑ p ∈ ℓ.divisorsAntidiagonal, (1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => zero_le_one
    _ = (ℓ.divisors.card : ℝ) := by
        rw [Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ℝ))]
        simp

theorem abs_aII_le (U m : ℕ) : |aII U m| ≤ (m.divisors.card : ℝ) := by
  calc |aII U m|
      ≤ ∑ d ∈ m.divisors with U < d, |(μ d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ m.divisors with U < d, (1 : ℝ) :=
        Finset.sum_le_sum fun d _ => abs_moebius_real_le_one d
    _ ≤ ∑ d ∈ m.divisors, (1 : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => zero_le_one
    _ = (m.divisors.card : ℝ) := by simp

theorem aII_eq_zero_of_le (U m : ℕ) (h : m ≤ U) : aII U m = 0 := by
  refine Finset.sum_eq_zero fun d hd => ?_
  simp only [mem_filter] at hd
  have := Nat.divisor_le hd.1
  omega

theorem abs_bIILam_le (U k : ℕ) : |bIILam U k| ≤ Real.log k := by
  unfold bIILam
  split_ifs
  · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log
  · simpa using Real.log_natCast_nonneg k

theorem abs_bIIMu_le (U k : ℕ) : |bIIMu U k| ≤ 1 := by
  unfold bIIMu
  split_ifs
  · exact abs_moebius_real_le_one k
  · simp

theorem bIILam_eq_zero_of_le (U k : ℕ) (h : k ≤ U) : bIILam U k = 0 := by
  simp [bIILam, not_lt.mpr h]

theorem bIIMu_eq_zero_of_le (U k : ℕ) (h : k ≤ U) : bIIMu U k = 0 := by
  simp [bIIMu, not_lt.mpr h]


/-! ### The two identities -/

/-- **Vaughan's identity for `Λ`** (Iwaniec–Kowalski, Prop. 13.4), twisted by a completely
multiplicative `lam` and tested against `G` supported on `n > U`. -/
theorem vaughan_lambda (U X : ℕ) (_hU : 1 ≤ U) (lam : ℕ → ℂ)
    (hlam : ∀ m n, lam (m * n) = lam m * lam n) (G : ℕ → ℂ) (hG : ∀ n, n ≤ U → G n = 0) :
    ∑ n ∈ Icc 1 X, (Λ n : ℂ) * lam n * G n
      = ∑ b ∈ Icc 1 U, (μ b : ℂ) * lam b *
          ∑ k ∈ Icc 1 (X / b), lam k * (Real.log k : ℂ) * G (b * k)
        - ∑ ℓ ∈ Icc 1 (U ^ 2), (cI U ℓ : ℂ) * lam ℓ * ∑ k ∈ Icc 1 (X / ℓ), lam k * G (ℓ * k)
        + ∑ m ∈ Icc 1 X, ∑ k ∈ Icc 1 (X / m),
            (aII U m : ℂ) * (bIILam U k : ℂ) * lam m * lam k * G (m * k) := by
  have step : ∑ n ∈ Icc 1 X, (Λ n : ℂ) * lam n * G n
      = ∑ n ∈ Icc 1 X,
          ((∑ p ∈ n.divisorsAntidiagonal, Mt U p.1 * Real.log p.2 : ℝ) : ℂ) * lam n * G n
        - ∑ n ∈ Icc 1 X, ((∑ p ∈ n.divisorsAntidiagonal, cI U p.1 * 1 : ℝ) : ℂ) * lam n * G n
        + ∑ n ∈ Icc 1 X,
            ((∑ p ∈ n.divisorsAntidiagonal, aII U p.1 * bIILam U p.2 : ℝ) : ℂ) * lam n * G n := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : n ≤ U
    · simp [hG n hn]
    · rw [pointwise_lam U n (not_le.mp hn)]
      push_cast
      ring
  have e1 := sum_conv X (Mt U) (fun k => Real.log k) lam hlam G
  have e2 := sum_conv X (cI U) (fun _ => 1) lam hlam G
  have e3 := sum_conv X (aII U) (bIILam U) lam hlam G
  rw [step, e1, e2, e3]
  congr 2
  · rw [sum_restrict X U]
    · refine sum_congr rfl fun b hb => ?_
      have hbU : b ≤ U := (mem_Icc.mp hb).2
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [Mt_apply, hbU, ↓reduceIte]
      push_cast
      ring
    · intro a ha k
      simp [Mt_apply, not_le.mpr ha]
  · rw [sum_restrict X (U ^ 2)]
    · refine sum_congr rfl fun ℓ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      push_cast
      ring
    · intro a ha k
      simp [cI_eq_zero_of_gt U a ha]

/-- **Vaughan's identity for `μ`**, from `μ = 2M - M*M*1 + ((μ - M)*1)*(μ - M)` with
`M = μ·1_{≤U}`, twisted by a completely multiplicative `lam` and tested against `G` supported on
`n > U`. -/
theorem vaughan_moebius (U X : ℕ) (_hU : 1 ≤ U) (lam : ℕ → ℂ)
    (hlam : ∀ m n, lam (m * n) = lam m * lam n) (G : ℕ → ℂ) (hG : ∀ n, n ≤ U → G n = 0) :
    ∑ n ∈ Icc 1 X, (μ n : ℂ) * lam n * G n
      = - ∑ ℓ ∈ Icc 1 (U ^ 2), (mmI U ℓ : ℂ) * lam ℓ * ∑ k ∈ Icc 1 (X / ℓ), lam k * G (ℓ * k)
        + ∑ m ∈ Icc 1 X, ∑ k ∈ Icc 1 (X / m),
            (aII U m : ℂ) * (bIIMu U k : ℂ) * lam m * lam k * G (m * k) := by
  have step : ∑ n ∈ Icc 1 X, (μ n : ℂ) * lam n * G n
      = - ∑ n ∈ Icc 1 X, ((∑ p ∈ n.divisorsAntidiagonal, mmI U p.1 * 1 : ℝ) : ℂ) * lam n * G n
        + ∑ n ∈ Icc 1 X,
            ((∑ p ∈ n.divisorsAntidiagonal, aII U p.1 * bIIMu U p.2 : ℝ) : ℂ) * lam n * G n := by
    rw [← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : n ≤ U
    · simp [hG n hn]
    · have h := pointwise_mu U n (not_le.mp hn)
      have h' : ((μ n : ℤ) : ℂ) = (((μ n : ℤ) : ℝ) : ℂ) := by push_cast; rfl
      rw [h', h]
      push_cast
      ring
  have e2 := sum_conv X (mmI U) (fun _ => 1) lam hlam G
  have e3 := sum_conv X (aII U) (bIIMu U) lam hlam G
  rw [step, e2, e3]
  congr 2
  rw [sum_restrict X (U ^ 2)]
  · refine sum_congr rfl fun ℓ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    push_cast
    ring
  · intro a ha k
    simp [mmI_eq_zero_of_gt U a ha]

end DigitSums.H1.SH


#print axioms DigitSums.H1.SH.vaughan_lambda
#print axioms DigitSums.H1.SH.vaughan_moebius
#print axioms DigitSums.H1.SH.abs_cI_le
#print axioms DigitSums.H1.SH.abs_mmI_le
#print axioms DigitSums.H1.SH.abs_aII_le
#print axioms DigitSums.H1.SH.aII_eq_zero_of_le
#print axioms DigitSums.H1.SH.abs_bIILam_le
#print axioms DigitSums.H1.SH.abs_bIIMu_le
#print axioms DigitSums.H1.SH.bIILam_eq_zero_of_le
#print axioms DigitSums.H1.SH.bIIMu_eq_zero_of_le
#print axioms DigitSums.H1.SH.cI_eq_zero_of_gt
#print axioms DigitSums.H1.SH.mmI_eq_zero_of_gt
