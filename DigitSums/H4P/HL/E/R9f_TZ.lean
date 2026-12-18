import Mathlib

/-!
# Corrected Tuple-Valued `TZ18_Thm2_6T` and Zero-Polynomial Bug Proof (`H4P.HL.E.R9f`)

Two findings on `H4P.HL.E.R9.Requested.TZ18_Thm2_6`:
1. **Zero-polynomial bug at `d₀ = 1`**: In Mathlib, `(0 : MvPolynomial (Fin r) ℤ).totalDegree = 0`,
   whereas in mathematics `deg(0) = -∞`. Thus `d₀ - 1 ≤ (P j).totalDegree ≤ d - 1` at `d₀ = 1`
   inadvertently admits `P j = 0`, which collapses `dual` to `x ↦ (f x) ^ (2 ^ D - 1)` independent
   of `h` and `M` (`zero_poly_admitted_and_collapses_dual`, PROVED).
2. **Tuple-valued duals**: In Tao–Ziegler 2018 Proposition 3.4 (tex l.820–823), Theorem 2.6 is
   applied to tuple-valued duals `dualT` where each vertex `ω ∈ {0,1}^D \ {0}` carries its own
   `1`-bounded function `f ω : ZMod N → [-1, 1]`.

`TZ18_Thm2_6T` fixes both: it requires `∀ j, P j ≠ 0` and takes `f : (Fin D → Bool) → ZMod N → ℝ`.
-/

open Finset

namespace H4P.HL.E.R9f

/-- Average over a finset (`0` on the empty set). -/
noncomputable def avg {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x

/-- `[A, B] = {n ∈ ℤ : A ≤ n ≤ B}`. -/
noncomputable def dI (A B : ℝ) : Finset ℤ := Icc ⌈A⌉ ⌊B⌋

/-- `[M] = {n ∈ ℕ : 1 ≤ n ≤ M}`, as integers. -/
noncomputable def nI (M : ℝ) : Finset ℤ := Icc 1 ⌊M⌋

/-- Difference-multiset average `E_{h_i ∈ a_i S_i - a_i S_i} Φ(h)`. -/
noncomputable def diffAvg {m : ℕ} (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (Φ : (Fin m → ℤ) → ℝ) : ℝ :=
  avg (Fintype.piFinset fun i => S i ×ˢ S i) fun p => Φ fun i => a i * ((p i).1 - (p i).2)

/-- Cube vertex `x + ∑_i ω_i h_i` in `ZMod N`. -/
def cubePt {N m : ℕ} (x : ZMod N) (h : Fin m → ℤ) (ω : Fin m → Bool) : ZMod N :=
  x + ((∑ i, if ω i then h i else 0 : ℤ) : ZMod N)

/-- Single-function dual `𝒟^m_{a_1 S_1, …, a_m S_m}(f)(x)`. -/
noncomputable def dual {N m : ℕ} (a : Fin m → ℤ) (S : Fin m → Finset ℤ) (f : ZMod N → ℝ)
    (x : ZMod N) : ℝ :=
  diffAvg a S fun h => ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false),
    f (cubePt x h ω)

/-- Tuple-valued dual `𝒟^m_{a_1 S_1, …, a_m S_m}((f_ω)_{ω ≠ 0})(x)` (TZ18 Prop 3.4, l.820–823). -/
noncomputable def dualT {N m : ℕ} (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (f : (Fin m → Bool) → ZMod N → ℝ) (x : ZMod N) : ℝ :=
  diffAvg a S fun h => ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false),
    f ω (cubePt x h ω)

/-- Normalised `L²(ZMod N)` norm. -/
noncomputable def L2 {N : ℕ} [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  Real.sqrt (avg univ fun x => f x ^ 2)

/-- `dualT` specializes to `dual` when all tuple entries are equal. -/
theorem dualT_const {N m : ℕ} (a : Fin m → ℤ) (S : Fin m → Finset ℤ) (f : ZMod N → ℝ)
    (x : ZMod N) : dualT a S (fun _ => f) x = dual a S f x := rfl

/-- Average of a constant over a nonempty finset equals the constant. -/
theorem avg_const {α : Type*} {S : Finset α} (hS : S.Nonempty) (c : ℝ) :
    avg S (fun _ => c) = c := by
  unfold avg
  rw [sum_const, nsmul_eq_mul, inv_mul_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)

/-- `|dualT a S f x| ≤ 1` when `|f ω y| ≤ 1` for all `ω, y`. -/
theorem abs_dualT_le_one {N m : ℕ} (a : Fin m → ℤ) (S : Fin m → Finset ℤ)
    (f : (Fin m → Bool) → ZMod N → ℝ) (hf : ∀ ω y, |f ω y| ≤ 1) (x : ZMod N) :
    |dualT a S f x| ≤ 1 := by
  unfold dualT diffAvg avg
  set T := Fintype.piFinset fun i : Fin m => S i ×ˢ S i
  by_cases hT : T.card = 0
  · simp [hT]
  · have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    rw [abs_mul, abs_inv, abs_of_pos hTpos]
    have hsum : |∑ p ∈ T, ∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false),
        f ω (cubePt x (fun i => a i * ((p i).1 - (p i).2)) ω)| ≤ (T.card : ℝ) := by
      calc |∑ p ∈ T, _|
          ≤ ∑ p ∈ T, |∏ ω ∈ (univ : Finset (Fin m → Bool)).erase (fun _ => false),
              f ω (cubePt x (fun i => a i * ((p i).1 - (p i).2)) ω)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ T, (1 : ℝ) := by
            refine sum_le_sum fun p _ => ?_
            rw [abs_prod]
            refine Finset.induction_on ((univ : Finset (Fin m → Bool)).erase (fun _ => false))
              (by simp) (fun ω s hω ih => ?_)
            rw [Finset.prod_insert hω]
            have h1 : |f ω (cubePt x (fun i => a i * ((p i).1 - (p i).2)) ω)| ≤ 1 := hf ω _
            have h2 : 0 ≤ ∏ x_1 ∈ s, |f x_1 (cubePt x (fun i => a i * ((p i).1 - (p i).2)) x_1)| :=
              Finset.prod_nonneg fun _ _ => abs_nonneg _
            calc |f ω _| * ∏ x_1 ∈ s, |f x_1 _|
                ≤ 1 * 1 := mul_le_mul h1 ih h2 (by norm_num)
              _ = 1 := one_mul 1
        _ = (T.card : ℝ) := by simp
    calc (T.card : ℝ)⁻¹ * |∑ p ∈ T, _|
        ≤ (T.card : ℝ)⁻¹ * (T.card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTpos.le)
      _ = 1 := inv_mul_cancel₀ hTpos.ne'

/-- **Rule 25 Falsification of `R9_Requested.TZ18_Thm2_6` at `d₀ = 1`:**
Because Mathlib assigns `(0 : MvPolynomial (Fin r) ℤ).totalDegree = 0`, the zero polynomial
tuple `P := fun _ => 0` satisfies the degree and coefficient bounds of `R9_Requested.TZ18_Thm2_6`
whenever `d₀ = 1` and `A ≥ 0`, yet collapses `dual` to the pointwise power `(f x) ^ (2 ^ D - 1)`
with zero dependence on `h` or `M`. -/
theorem zero_poly_admitted_and_collapses_dual {r D d N : ℕ} {A : ℝ} (hA : 0 ≤ A)
    {S : Fin D → Finset ℤ} (hS : ∀ j, (S j).Nonempty) (f : ZMod N → ℝ) :
    let P : Fin D → MvPolynomial (Fin r) ℤ := fun _ => 0
    (∀ j, 1 - 1 ≤ (P j).totalDegree ∧ (P j).totalDegree ≤ d - 1) ∧
    (∀ j s, |((P j).coeff s : ℝ)| ≤ A) ∧
    ∀ (h : Fin r → ℤ) (x : ZMod N),
      dual (m := D) (fun j => MvPolynomial.eval h (P j)) S f x = (f x) ^ (2 ^ D - 1) := by
  refine ⟨fun j => by simp, fun j s => by simpa using hA, fun h x => ?_⟩
  have hne : (Fintype.piFinset fun i : Fin D => S i ×ˢ S i).Nonempty := by
    rw [Fintype.piFinset_nonempty]
    intro i
    exact (hS i).product (hS i)
  unfold dual diffAvg
  have hpt : ∀ p : Fin D → ℤ × ℤ,
      (∏ ω ∈ (univ : Finset (Fin D → Bool)).erase (fun _ => false),
        f (cubePt x (fun i => MvPolynomial.eval h (0 : MvPolynomial (Fin r) ℤ) * ((p i).1 - (p i).2)) ω))
      = (f x) ^ (2 ^ D - 1) := by
    intro p
    have hcube : ∀ ω : Fin D → Bool,
        cubePt x (fun i => MvPolynomial.eval h (0 : MvPolynomial (Fin r) ℤ) * ((p i).1 - (p i).2)) ω = x := by
      intro ω
      simp [cubePt]
    simp_rw [hcube, prod_const]
    congr 1
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  simp_rw [hpt]
  exact avg_const hne _

/-- **Corrected Input Request `TZ18_Thm2_6T`**: Tao–Ziegler [TZ18, Theorem 2.6] in tuple-valued
form (as applied in [TZ18, Prop 3.4], tex l.820–823) with the mandatory nonzero-polynomial
hypothesis `∀ j, P j ≠ 0`. -/
def TZ18_Thm2_6T : Prop :=
  ∀ d r D : ℕ, 1 ≤ d → 1 ≤ r → 1 ≤ D → ∀ d₀ : ℕ, 1 ≤ d₀ → d₀ ≤ d →
  ∃ Dthr : ℕ, ∀ Dstar : ℕ, Dthr ≤ Dstar → 1 ≤ Dstar →
  ∀ ε : ℝ, 0 < ε →
  ∃ Kthr : ℝ, ∀ K : ℝ, Kthr ≤ K →
  ∃ Athr : ℝ, ∀ A : ℝ, Athr ≤ A →
  ∀ P : Fin D → MvPolynomial (Fin r) ℤ,
    (∀ j, P j ≠ 0) →
    (∀ j, d₀ - 1 ≤ (P j).totalDegree ∧ (P j).totalDegree ≤ d - 1) →
    (∀ j s, |((P j).coeff s : ℝ)| ≤ A) →
  ∃ Mthr : ℝ, ∀ M : ℝ, Mthr ≤ M → ∀ M₀ : ℝ, A⁻¹ * M ≤ M₀ → M₀ ≤ A * M →
  ∀ (N : ℕ) [NeZero N], A⁻¹ * M ^ d ≤ (N : ℝ) →
  ∀ f : (Fin D → Bool) → ZMod N → ℝ, (∀ ω x, |f ω x| ≤ 1) →
    ∃ (k : ℕ) (c : Fin k → ℝ) (kk : Fin k → ℕ) (q : (i : Fin k) → Fin (kk i) → ℕ)
      (g : (i : Fin k) → Fin (kk i) → ZMod N → ℝ),
      (k : ℝ) ≤ K ∧ (∀ i, |c i| ≤ 1) ∧ (∀ i, (kk i : ℝ) ≤ K) ∧
      (∀ i j, 1 ≤ q i j ∧ (q i j : ℝ) ≤ A ^ Dstar) ∧ (∀ i j x, |g i j x| ≤ 1) ∧
      (let Ft : ZMod N → ℝ := fun x => ∑ i, c i * ∏ j, dual (m := Dstar)
          (fun _ => (q i j : ℤ)) (fun _ => nI (A ^ (-(2 * (Dstar : ℝ))) * M ^ d₀)) (g i j) x
      let F : ZMod N → ℝ := fun x =>
        avg (Fintype.piFinset fun _ : Fin r => nI M₀) fun h =>
          dualT (m := D) (fun j => MvPolynomial.eval h (P j)) (fun _ => dI (-M) M) f x
      (∀ x, |Ft x| ≤ 2) ∧ L2 (fun x => F x - Ft x) ≤ ε)

end H4P.HL.E.R9f
