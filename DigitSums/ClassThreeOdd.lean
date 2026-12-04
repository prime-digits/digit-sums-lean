import DigitSums.PaperILemma51
import DigitSums.BothParities

/-!
# Class (3) in the finite model: odd coefficients, and the two-summand contrast

ROADMAP 12.3 ("One equation", work package U1): the stretch goals (a) and (c) set by the handoff
session (12.3 states that for odd coefficients the bound `min_i |sin π β_i|` holds). The core
(`u₁ + u₂ + u₃ ≡ n (mod 2^λ)`) is `class3_finite` in `FiniteClass3.lean`.

* `class3_odd` (a): for `a₁ u₁ + a₂ u₂ + a₃ u₃ ≡ n (mod 2^λ)` with odd `a_i` (the setting of
  `FiniteSystems.lean` with `d = 1`), the average `E` of `e(Σ_i β_i s(u_i))` over the solutions
  satisfies `|E - P| ≤ min_i |sin π β_i|`, `P = ∏_i ((1 + e(β_i))/2)^λ`. Multiplication by an odd
  `a` permutes `ℤ/2^λ` (`mul_odd_bijective`), so `K = {0}`, every `h ≠ 0` has all three `a_i h ≠ 0`,
  and Parseval holds for `h ↦ c_β(a h)`. (With an even coefficient the min bound fails in general:
  `a h ≡ 0` for some `h ≠ 0`; for `a = (2, 1, 1)`, `λ = 1`, `n = 0`, `β = (0, 1/2, 1/2)`: `E = 1`,
  `P = 0`, while the minimum is `0`.)
* `two_summands_contrast` (c): for `u₁ + u₂ = 2^λ - 1` and `β₁ = β₂ = β` the analogue of `|E - P|`
  is exactly `1 - cos(π β)^{2λ}`, which tends to `1` as `λ → ∞` for every `β ∉ ℤ`: with two
  summands there is no bound `C |sin π β|` uniform in `λ`.
-/

namespace DigitSums

open Finset

/-! ### (a) odd coefficients -/

theorem mul_odd_eq_zero {lam : ℕ} {a : ℤ} (ha : Odd a) {x : ZMod (2 ^ lam)}
    (h : (a : ZMod (2 ^ lam)) * x = 0) : x = 0 := by
  have hcop : IsCoprime ((2 : ℤ) ^ lam) a := by
    apply IsCoprime.pow_left
    rcases ha with ⟨k, rfl⟩
    exact ⟨-k, 1, by ring⟩
  have hx : ((a * (x.val : ℤ) : ℤ) : ZMod (2 ^ lam)) = 0 := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  push_cast at hx
  have hd : ((2 : ℤ) ^ lam) ∣ (x.val : ℤ) := hcop.dvd_of_dvd_mul_left hx
  have : (x.val : ZMod (2 ^ lam)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact_mod_cast hd
  rwa [ZMod.natCast_zmod_val] at this

theorem mul_odd_bijective {lam : ℕ} {a : ℤ} (ha : Odd a) :
    Function.Bijective (fun x : ZMod (2 ^ lam) => (a : ZMod (2 ^ lam)) * x) := by
  rw [← Finite.injective_iff_bijective]
  intro x y h
  have : (a : ZMod (2 ^ lam)) * (x - y) = 0 := by
    simp only at h
    rw [mul_sub, h, sub_self]
  exact sub_eq_zero.1 (mul_odd_eq_zero ha this)

/-- Cauchy–Schwarz with Parseval, over a finite type, off one point. -/
theorem tri_bound_fin {α : Type*} [Fintype α] [DecidableEq α] (x₀ : α) (a b c : α → ℝ) {A : ℝ}
    (hA : 0 ≤ A) (ha : ∀ x, x ≠ x₀ → a x ≤ A) (hb : ∀ x, 0 ≤ b x) (hc : ∀ x, 0 ≤ c x)
    (hb2 : ∑ x, b x ^ 2 = 1) (hc2 : ∑ x, c x ^ 2 = 1) :
    ∑ x ∈ univ.erase x₀, a x * b x * c x ≤ A := by
  have hbc : ∑ x, b x * c x ≤ 1 := by
    have cs := sum_mul_sq_le_sq_mul_sq univ b c
    rw [hb2, hc2, one_mul] at cs
    have h0 : 0 ≤ ∑ x, b x * c x := sum_nonneg (fun x _ => mul_nonneg (hb x) (hc x))
    nlinarith
  calc ∑ x ∈ univ.erase x₀, a x * b x * c x ≤ ∑ x ∈ univ.erase x₀, A * (b x * c x) := by
        apply sum_le_sum; intro x hx
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (ha x (ne_of_mem_erase hx)) (mul_nonneg (hb x) (hc x))
    _ = A * ∑ x ∈ univ.erase x₀, b x * c x := by rw [mul_sum]
    _ ≤ A * ∑ x, b x * c x := by
        apply mul_le_mul_of_nonneg_left _ hA
        exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          (fun x _ _ => mul_nonneg (hb x) (hc x))
    _ ≤ A * 1 := mul_le_mul_of_nonneg_left hbc hA
    _ = A := mul_one A

/-- **Stretch goal (a)**: odd coefficients, `|E - P| ≤ min_i |sin π β_i|`. -/
theorem class3_odd {lam : ℕ} (a : Fin 3 → ℤ) (ha : ∀ i, Odd (a i)) (n : ZMod (2 ^ lam))
    (β : Fin 3 → ℝ) :
    ‖Esys (fun (_ : Fin 1) i => a i) (fun _ => n) β - Psys lam β‖ ≤
      min (min |Real.sin (Real.pi * β 0)| |Real.sin (Real.pi * β 1)|)
        |Real.sin (Real.pi * β 2)| := by
  classical
  set A : Fin 1 → Fin 3 → ℤ := fun _ i => a i with hA
  have hbij : ∀ i, Function.Bijective (fun x : ZMod (2 ^ lam) => (a i : ZMod (2 ^ lam)) * x) :=
    fun i => mul_odd_bijective (ha i)
  -- solvability
  obtain ⟨x₀, hx₀⟩ := (hbij 0).2 n
  have hsolv : ∃ u₀, Amul A u₀ = fun _ => n := by
    refine ⟨fun i => if i = 0 then x₀ else 0, ?_⟩
    funext k
    simp only [Amul, hA, Fin.sum_univ_three]
    simpa using hx₀
  -- `K = {0}`
  have hwcol : ∀ (h : Fin 1 → ZMod (2 ^ lam)) i, wcol A h i = (a i : ZMod (2 ^ lam)) * h 0 := by
    intro h i; simp [wcol, hA]
  have hK : Kset (2 ^ lam) A = {0} := by
    ext h
    simp only [Kset, mem_filter, mem_univ, true_and, mem_singleton, hwcol]
    constructor
    · intro hh; funext k; fin_cases k; exact mul_odd_eq_zero (ha 0) (hh 0)
    · rintro rfl i; simp
  rw [Esys_eq A _ hsolv β, hK, card_singleton, Nat.cast_one, inv_one, one_mul]
  -- the sum over `h : Fin 1 → ℤ/N` as a sum over `ℤ/N`
  have hsum : ∑ h : Fin 1 → ZMod (2 ^ lam), psiN (2 ^ lam) (∑ k, h k * (fun _ => n) k) *
      ∏ i, cZ (2 ^ lam) (β i) (wcol A h i) = ∑ x : ZMod (2 ^ lam), psiN (2 ^ lam) (x * n) *
      ∏ i, cZ (2 ^ lam) (β i) ((a i : ZMod (2 ^ lam)) * x) := by
    rw [← (Equiv.funUnique (Fin 1) (ZMod (2 ^ lam))).symm.sum_comp]
    apply sum_congr rfl; intro x _
    simp [hwcol]
  rw [hsum, ← add_sum_erase _ _ (mem_univ (0 : ZMod (2 ^ lam)))]
  have h0 : psiN (2 ^ lam) (0 * n) * ∏ i, cZ (2 ^ lam) (β i) ((a i : ZMod (2 ^ lam)) * 0) =
      Psys lam β := by
    simp only [zero_mul, mul_zero, psiN_zero, one_mul, Psys]
    exact prod_congr rfl (fun i _ => cZ_zero lam (β i))
  rw [h0, add_sub_cancel_left]
  set f : Fin 3 → ZMod (2 ^ lam) → ℝ :=
    fun i x => ‖cZ (2 ^ lam) (β i) ((a i : ZMod (2 ^ lam)) * x)‖ with hf
  have hmain : ‖∑ x ∈ univ.erase (0 : ZMod (2 ^ lam)), psiN (2 ^ lam) (x * n) *
      ∏ i, cZ (2 ^ lam) (β i) ((a i : ZMod (2 ^ lam)) * x)‖ ≤
      ∑ x ∈ univ.erase (0 : ZMod (2 ^ lam)), f 0 x * f 1 x * f 2 x := by
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
    rw [norm_mul, norm_psiN, one_mul, norm_prod, Fin.prod_univ_three]
  have hpar : ∀ i, ∑ x, f i x ^ 2 = 1 := by
    intro i
    rw [← sum_norm_cZ_sq lam (β i)]
    exact Fintype.sum_bijective _ (hbij i) _ _ (fun x => rfl)
  have hsup : ∀ i, ∀ x, x ≠ 0 → f i x ≤ |Real.sin (Real.pi * β i)| := by
    intro i x hx
    exact norm_cZ_le_sin lam (β i) (fun h => hx (mul_odd_eq_zero (ha i) h))
  have hnn : ∀ i x, 0 ≤ f i x := fun i x => norm_nonneg _
  have b0 := tri_bound_fin 0 (f 0) (f 1) (f 2) (abs_nonneg _) (hsup 0) (hnn 1) (hnn 2)
    (hpar 1) (hpar 2)
  have b1 := tri_bound_fin 0 (f 1) (f 0) (f 2) (abs_nonneg _) (hsup 1) (hnn 0) (hnn 2)
    (hpar 0) (hpar 2)
  have b2 := tri_bound_fin 0 (f 2) (f 0) (f 1) (abs_nonneg _) (hsup 2) (hnn 0) (hnn 1)
    (hpar 0) (hpar 1)
  have e1 : ∑ x ∈ univ.erase (0 : ZMod (2 ^ lam)), f 0 x * f 1 x * f 2 x =
      ∑ x ∈ univ.erase (0 : ZMod (2 ^ lam)), f 1 x * f 0 x * f 2 x :=
    sum_congr rfl (fun _ _ => by ring)
  have e2 : ∑ x ∈ univ.erase (0 : ZMod (2 ^ lam)), f 0 x * f 1 x * f 2 x =
      ∑ x ∈ univ.erase (0 : ZMod (2 ^ lam)), f 2 x * f 0 x * f 1 x :=
    sum_congr rfl (fun _ _ => by ring)
  exact le_min (le_min (hmain.trans b0) (hmain.trans (e1.trans_le b1)))
    (hmain.trans (e2.trans_le b2))

/-! ### (c) the two-summand contrast -/

/-- **Stretch goal (c)**: for `u₂ = 2^λ - 1 - u₁` and `β₁ = β₂ = β`,
`|E - P| = 1 - cos(π β)^{2λ}`. -/
theorem two_summands_contrast (lam : ℕ) (β : ℝ) :
    ‖((2 : ℂ) ^ lam)⁻¹ * ∑ u ∈ range (2 ^ lam), ee (β * s u + β * s (2 ^ lam - 1 - u)) -
      ((1 + ee β) / 2) ^ (2 * lam)‖ = 1 - Real.cos (Real.pi * β) ^ (2 * lam) := by
  have hterm : ∀ u ∈ range (2 ^ lam), ee (β * s u + β * s (2 ^ lam - 1 - u)) = ee (β * lam) := by
    intro u hu
    refine congrArg ee ?_
    rw [← mul_add, ← Nat.cast_add, s_complement (mem_range.1 hu)]
  have hE : ((2 : ℂ) ^ lam)⁻¹ * ∑ u ∈ range (2 ^ lam), ee (β * s u + β * s (2 ^ lam - 1 - u)) =
      ee (β * lam) := by
    rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  have hc : (1 + ee β) / 2 = ee (β / 2) * ((Real.cos (Real.pi * β) : ℝ) : ℂ) := by
    have h := ee_neg_add_ee_cos' (β / 2)
    rw [show 2 * Real.pi * (β / 2) = Real.pi * β by ring] at h
    have h2 : ee (β / 2) * (ee (-(β / 2)) + ee (β / 2)) = 1 + ee β := by
      rw [mul_add, ← ee_add, ← ee_add]
      rw [show β / 2 + -(β / 2) = 0 by ring, show β / 2 + β / 2 = β by ring, ee_zero]
    rw [← h2, h]
    push_cast
    ring
  have hP : ((1 + ee β) / 2) ^ (2 * lam) =
      ee (β * lam) * ((Real.cos (Real.pi * β) ^ (2 * lam) : ℝ) : ℂ) := by
    rw [hc, mul_pow, ← ee_mul_nat]
    push_cast
    congr 2
    ring
  rw [hE, hP, ← mul_one_sub, norm_mul, norm_ee, one_mul,
    show (1 : ℂ) - ((Real.cos (Real.pi * β) ^ (2 * lam) : ℝ) : ℂ) =
      ((1 - Real.cos (Real.pi * β) ^ (2 * lam) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs]
  apply abs_of_nonneg
  rw [pow_mul]
  have h1 : Real.cos (Real.pi * β) ^ 2 ≤ 1 := by
    rw [sq]; nlinarith [Real.abs_cos_le_one (Real.pi * β), abs_nonneg (Real.cos (Real.pi * β)),
      sq_abs (Real.cos (Real.pi * β))]
  have := pow_le_one₀ (sq_nonneg (Real.cos (Real.pi * β))) h1 (n := lam)
  linarith

end DigitSums

#print axioms DigitSums.mul_odd_bijective
#print axioms DigitSums.class3_odd
#print axioms DigitSums.two_summands_contrast
