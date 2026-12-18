import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.PrimesAssembly
import DigitSums.H4.LinearDigit

open Finset

namespace H4

/-- core estimate: arithmetic progression `a₁ n + a₀` with a digit phase. -/
lemma sl_core (b : ℕ) (γ : ℝ) (D : ℕ) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (C₀ : ℝ)
    (hC₀ : ∀ A A' : ℕ, ∀ Q : Polynomial ℝ, Q.natDegree ≤ D + 1 →
      ‖∑ v ∈ Ico A A', Spec.e (γ * ((Nat.digits b v).sum : ℝ) + Q.eval (v : ℝ))‖
        ≤ C₀ * ((A' : ℝ) + 1) ^ (1 - c))
    (a₁ : ℕ) (ha₁pos : 1 ≤ a₁) (a₀ : ℤ) (N : ℕ) (hN : a₀.natAbs + 1 ≤ N)
    (a a' : ℕ) (haN : N ≤ a) (ha'N : a' ≤ 2 * N) (R : Polynomial ℝ) (hR : R.natDegree ≤ D) :
    ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b ((a₁ : ℤ) * n + a₀) : ℝ) + R.eval (n : ℝ))‖
      ≤ max C₀ 0 * (2 * a₁ + 1) * (N : ℝ) ^ (1 - c) := by
  set C₁ := max C₀ 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  have ha₁R : (1:ℝ) ≤ a₁ := by exact_mod_cast ha₁pos
  have hNR : (0:ℝ) ≤ (N : ℝ) ^ (1 - c) := by positivity
  by_cases haa : a' ≤ a
  · rw [Finset.Ico_eq_empty (by omega)]
    simp only [Finset.sum_empty, norm_zero]
    positivity
  replace haa := not_le.mp haa
  have ha1z : (0:ℤ) < a₁ := by exact_mod_cast ha₁pos
  have haz : (a : ℤ) ≤ (a₁ : ℤ) * a := by nlinarith [(by exact_mod_cast ha₁pos : (1:ℤ) ≤ a₁)]
  have h0 : 0 ≤ (a₁ : ℤ) * a + a₀ := by omega
  set Q₀ : Polynomial ℝ := R.comp (Polynomial.C (1 / (a₁ : ℝ)) *
    (Polynomial.X - Polynomial.C (a₀ : ℝ))) with hQ₀
  set G : ℕ → ℂ := fun v => Spec.e (γ * ((Nat.digits b v).sum : ℝ) + Q₀.eval (v : ℝ)) with hG
  have hsum1 : ∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b ((a₁ : ℤ) * n + a₀) : ℝ) + R.eval (n : ℝ))
      = ∑ n ∈ Ico a a', G (((a₁ : ℤ) * n + a₀).toNat) := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn0 := (mem_Ico.1 hn).1
    have hm0 : (a₁ : ℤ) * a ≤ (a₁ : ℤ) * n :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hn0) ha1z.le
    have hnn : 0 ≤ (a₁ : ℤ) * n + a₀ := by omega
    have hcast : ((((a₁ : ℤ) * n + a₀).toNat : ℕ) : ℝ) = (a₁ : ℝ) * n + a₀ := by
      have : ((((a₁ : ℤ) * n + a₀).toNat : ℕ) : ℤ) = (a₁ : ℤ) * n + a₀ := Int.toNat_of_nonneg hnn
      have h2 := congrArg (Int.cast (R := ℝ)) this
      push_cast at h2
      exact h2
    simp only [hG, hQ₀, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, hcast, Spec.sb]
    have : 1 / (a₁ : ℝ) * ((a₁ : ℝ) * n + a₀ - a₀) = n := by field_simp; ring
    rw [this]
  rw [hsum1, ld_reindex2 a₁ ha₁pos a₀ a a' haa.le h0 G, ld_expand a₁ ha₁pos a₀ _ _ G]
  set V0 := ((a₁ : ℤ) * a + a₀).toNat
  set V1 := ((a₁ : ℤ) * a' + a₀).toNat
  have hterm : ∀ j ∈ range a₁, ‖∑ v ∈ Ico V0 V1,
      Spec.e ((j : ℝ) * (((v : ℤ) - a₀ : ℤ) : ℝ) / a₁) * G v‖ ≤ C₀ * ((V1 : ℝ) + 1) ^ (1 - c) := by
    intro j _
    have := hC₀ V0 V1 (Q₀ + (Polynomial.C ((j : ℝ) / a₁) * Polynomial.X
      - Polynomial.C ((j : ℝ) * a₀ / a₁))) (ld_polyQ_deg a₁ a₀ D R hR j)
    refine le_trans (le_of_eq ?_) this
    congr 1
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [hG]
    simp only
    rw [← e_add]
    congr 1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_sub]
    push_cast
    field_simp
    ring
  have hV1 : ((V1 : ℤ)) = (a₁ : ℤ) * a' + a₀ := by
    have : 0 ≤ (a₁ : ℤ) * a' + a₀ := by
      have : (a₁ : ℤ) * a ≤ (a₁ : ℤ) * a' :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast haa.le) ha1z.le
      omega
    exact Int.toNat_of_nonneg this
  have hV1le : (V1 : ℝ) + 1 ≤ ((2 * a₁ + 1 : ℕ) : ℝ) * N := by
    have h1 : (a₁ : ℤ) * a' ≤ (a₁ : ℤ) * (2 * N) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast ha'N) ha1z.le
    have h2 : (V1 : ℤ) + 1 ≤ ((2 * a₁ + 1 : ℕ) : ℤ) * N := by
      have h3 : a₀ + 1 ≤ (N : ℤ) := by omega
      rw [hV1]; push_cast; nlinarith [h1, h3]
    exact_mod_cast h2
  have hx0 : (0:ℝ) ≤ (V1 : ℝ) + 1 := by positivity
  have hce : 0 ≤ 1 - c := by linarith
  have hM : (1:ℝ) ≤ ((2 * a₁ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * a₁ + 1)
  calc _ ≤ ‖(1 / (a₁ : ℂ))‖ * ‖∑ j ∈ range a₁, ∑ v ∈ Ico V0 V1,
          Spec.e ((j : ℝ) * (((v : ℤ) - a₀ : ℤ) : ℝ) / a₁) * G v‖ := norm_mul_le _ _ |>.trans_eq' rfl
    _ ≤ ‖(1 / (a₁ : ℂ))‖ * (a₁ * (C₀ * ((V1 : ℝ) + 1) ^ (1 - c))) := by
        gcongr
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum hterm).trans ?_
        simp
    _ = C₀ * ((V1 : ℝ) + 1) ^ (1 - c) := by
        rw [norm_div, norm_one, Complex.norm_natCast]
        field_simp
    _ ≤ C₁ * ((V1 : ℝ) + 1) ^ (1 - c) := by gcongr; exact le_max_left _ _
    _ ≤ C₁ * ((((2 * a₁ + 1 : ℕ) : ℝ) * N) ^ (1 - c)) := by
        gcongr
    _ = C₁ * ((((2 * a₁ + 1 : ℕ) : ℝ)) ^ (1 - c) * (N : ℝ) ^ (1 - c)) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ C₁ * (((2 * a₁ + 1 : ℕ) : ℝ) * (N : ℝ) ^ (1 - c)) := by
        gcongr
        calc (((2 * a₁ + 1 : ℕ) : ℝ)) ^ (1 - c) ≤ (((2 * a₁ + 1 : ℕ) : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hM (by linarith)
          _ = _ := Real.rpow_one _
    _ = _ := by push_cast; ring

/-- the per-`D` single estimate (`SingleEst` with the quantifier on `D` moved inside `u₀`). -/
def SingleEstD (b : ℕ) (P : Polynomial ℤ) (γ : ℝ) (u : ℝ) (D : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (X : ℝ) ^ u →
    ∀ a a' : ℕ, X ≤ a → a' ≤ 2 * X → ∀ R : Polynomial ℝ, R.natDegree ≤ D →
      ‖∑ x ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval ((k * x : ℕ) : ℤ)) : ℝ) + R.eval (x : ℝ))‖
        ≤ C * (X : ℝ) ^ (1 - c)

theorem single_linear_D (b : ℕ) (hb : 2 ≤ b) (P : Polynomial ℤ) (hd : P.natDegree = 1)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ SingleEstD b P γ u₀ D := by
  have hP := Polynomial.eq_X_add_C_of_natDegree_le_one hd.le
  have hlc : P.leadingCoeff = P.coeff 1 := by rw [Polynomial.leadingCoeff, hd]
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : ℕ, (a₁ : ℤ) = P.coeff 1 :=
    ⟨(P.coeff 1).toNat, Int.toNat_of_nonneg (by omega)⟩
  set a₀ : ℤ := P.coeff 0 with ha₀
  have ha₁pos : 1 ≤ a₁ := by omega
  have hev : ∀ n : ℕ, P.eval (n : ℤ) = (a₁ : ℤ) * n + a₀ := by
    intro n
    have := congrArg (Polynomial.eval (n : ℤ)) hP
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_C] at this
    rw [ha₁]; exact this
  obtain ⟨c, hc, hc1, C₀, hC₀⟩ := digit_poly_interval_aux b hb γ hγ (D + 1)
  set C₁ := max C₀ 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  have ha₁R : (1:ℝ) ≤ a₁ := by exact_mod_cast ha₁pos
  refine ⟨c / 2, by positivity, c / 2, by positivity, 3 * a₁ * C₁, a₀.natAbs + 1, ?_⟩
  intro X hX k hk hkX a a' haX ha'X R hR
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hk1 : 1 ≤ a₁ * k := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hcore := sl_core b γ D c hc hc1 C₀ hC₀ (a₁ * k) hk1 a₀ X (by omega) a a' haX ha'X R hR
  have heq : ∀ x : ℕ, Spec.sb b (P.eval ((k * x : ℕ) : ℤ))
      = Spec.sb b (((a₁ * k : ℕ) : ℤ) * x + a₀) := by
    intro x
    rw [hev]
    congr 1
    push_cast; ring
  simp only [heq]
  refine hcore.trans ?_
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hXc : (0:ℝ) ≤ (X : ℝ) ^ (1 - c) := by positivity
  have hm : ((2 * (a₁ * k) + 1 : ℕ) : ℝ) ≤ 3 * a₁ * k := by push_cast; nlinarith
  have hrpow : (X : ℝ) ^ (c / 2) * (X : ℝ) ^ (1 - c) = (X : ℝ) ^ (1 - c / 2) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  push_cast at hm ⊢
  calc C₁ * (2 * ((a₁ : ℝ) * k) + 1) * (X : ℝ) ^ (1 - c)
      ≤ C₁ * (3 * a₁ * k) * (X : ℝ) ^ (1 - c) := by gcongr
    _ ≤ C₁ * (3 * a₁ * (X : ℝ) ^ (c / 2)) * (X : ℝ) ^ (1 - c) := by gcongr
    _ = 3 * a₁ * C₁ * ((X : ℝ) ^ (c / 2) * (X : ℝ) ^ (1 - c)) := by ring
    _ = _ := by rw [hrpow]

end H4
