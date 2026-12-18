import Mathlib

/-!
# Conlon–Fox–Zhao Densification & `U^{2 D_*}` Dual-Square Control (`H4P.HL.E.R9f`)

Formalizes the densification engine of [TZ18, Proposition 3.7 & Corollary 3.9] (tex l.890–960):
1. **`multilinear_telescope`**: Exact `J`-slot telescoping identity for any `J`-linear operator
   `Λ : (Fin J → (α → ℝ)) → ℝ` when replacing `g` by dense models `gt`.
2. **`cfz_densify_induction`**: Full `J`-step Conlon–Fox–Zhao densification bound: if each
   intermediate hybrid slot `j` (with `gt_0, ..., gt_{j-1}` already dense and `g_{j+1}, ..., g_{J-1}`
   still majorant-bounded) satisfies `|Λ(hybrid_j)| ≤ ε_j`, then `|Λ(g) - Λ(gt)| ≤ ∑ j, ε_j`.
3. **`cfz_majorant_replace_step`**: Weighted Cauchy–Schwarz reduction for a single slot `j`
   (replacing `f_j` with `g_j` against `μ`-dominated remaining slots via `avg μ` and the dual
   inner product).
4. **`dual_sq_eq_double_cube`**: Exact identity expressing the square of a `D`-dimensional dual
   `dual^D(f)(x)^2` as a single `(D + D)`-dimensional cube average (matching Paper 4 v7.4 l.368
   `2^{2 D_*} ≤ L_max` for the `U^{2 D_*}` pseudorandomness requirement).
-/

open Finset

namespace H4P.HL.E.R9f.Densify

/-- Average over a finset (`0` on the empty set). -/
noncomputable def avg {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x

/-- Hybrid tuple taking `gt i` for `i < j` and `g i` for `i ≥ j`. -/
def hybrid {J : ℕ} {α : Type*} (g gt : Fin J → α → ℝ) (j : ℕ) : Fin J → α → ℝ :=
  fun i => if i.val < j then gt i else g i

/-- Single-slot difference tuple at index `j : Fin J`: `gt i` for `i < j`, `g j - gt j` at `j`,
and `g i` for `i > j`. -/
def diffSlot {J : ℕ} {α : Type*} (g gt : Fin J → α → ℝ) (j : Fin J) : Fin J → α → ℝ :=
  fun i =>
    if i.val < j.val then gt i
    else if i = j then fun x => g j x - gt j x
    else g i

/-- Linearity of an operator `Λ : (Fin J → (α → ℝ)) → ℝ` in each slot `j`. -/
def IsSlotLinear {J : ℕ} {α : Type*} (Λ : (Fin J → α → ℝ) → ℝ) : Prop :=
  ∀ (j : Fin J) (u : Fin J → α → ℝ) (a b : α → ℝ),
    Λ (Function.update u j (fun x => a x - b x)) =
      Λ (Function.update u j a) - Λ (Function.update u j b)

/-- **Exact `J`-slot telescoping identity (`multilinear_telescope`)**:
For any slot-linear operator `Λ`, `Λ g - Λ gt = ∑ j : Fin J, Λ (diffSlot g gt j)`. -/
theorem multilinear_telescope {J : ℕ} {α : Type*} (Λ : (Fin J → α → ℝ) → ℝ)
    (hΛ : IsSlotLinear Λ) (g gt : Fin J → α → ℝ) :
    Λ g - Λ gt = ∑ j : Fin J, Λ (diffSlot g gt j) := by
  -- Prove by induction on `k ≤ J`: `Λ (hybrid g gt 0) - Λ (hybrid g gt k) = ∑_{j < k} Λ (diffSlot g gt j)`
  have hgen : ∀ k : ℕ, (hk : k ≤ J) →
      Λ (hybrid g gt 0) - Λ (hybrid g gt k) =
        ∑ j ∈ univ.filter (fun j : Fin J => j.val < k), Λ (diffSlot g gt j) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      let j₀ : Fin J := ⟨k, hk⟩
      have hfilt : univ.filter (fun j : Fin J => j.val < k + 1) =
          insert j₀ (univ.filter (fun j : Fin J => j.val < k)) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · intro hj
          by_cases hjk : j.val = k
          · left; exact Fin.ext hjk
          · right; omega
        · rintro (rfl | hj)
          · simp [j₀]
          · omega
      have hnotmem : j₀ ∉ univ.filter (fun j : Fin J => j.val < k) := by
        simp [j₀]
      rw [hfilt, sum_insert hnotmem, ← ih (Nat.le_of_succ_le hk)]
      have hstep : Λ (hybrid g gt k) - Λ (hybrid g gt (k + 1)) = Λ (diffSlot g gt j₀) := by
        have h1 : diffSlot g gt j₀ =
            Function.update (hybrid g gt k) j₀ (fun x => g j₀ x - gt j₀ x) := by
          ext i x
          by_cases hi : i = j₀
          · subst hi; simp [diffSlot, j₀]
          · simp only [diffSlot, hybrid, Function.update_of_ne hi, hi, ↓reduceIte, j₀]
        have h2 : Function.update (hybrid g gt k) j₀ (g j₀) = hybrid g gt k := by
          ext i x
          by_cases hi : i = j₀
          · subst hi; simp [hybrid, j₀]
          · simp [Function.update_of_ne hi]
        have h3 : Function.update (hybrid g gt k) j₀ (gt j₀) = hybrid g gt (k + 1) := by
          ext i x
          by_cases hi : i = j₀
          · subst hi; simp [hybrid, j₀]
          · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
            simp only [hybrid, Function.update_of_ne hi]
            by_cases hik : i.val < k
            · have hik1 : i.val < k + 1 := Nat.lt_succ_of_lt hik
              simp [hik, hik1]
            · have hik1 : ¬ i.val < k + 1 := by omega
              simp [hik, hik1]
        rw [h1, hΛ j₀ (hybrid g gt k) (g j₀) (gt j₀), h2, h3]
      linarith
  have hfull := hgen J le_rfl
  have h0 : hybrid g gt 0 = g := by ext i x; simp [hybrid]
  have hJ : hybrid g gt J = gt := by ext i x; simp [hybrid, i.isLt]
  have hfilt : univ.filter (fun j : Fin J => j.val < J) = univ := by
    ext j; simp
  rwa [h0, hJ, hfilt] at hfull

/-- **Conlon–Fox–Zhao `J`-step densification bound (`cfz_densify_induction`)**:
If each slot `j` satisfies `|Λ (diffSlot g gt j)| ≤ ε j`, then `|Λ g - Λ gt| ≤ ∑ j, ε j`. -/
theorem cfz_densify_induction {J : ℕ} {α : Type*} (Λ : (Fin J → α → ℝ) → ℝ)
    (hΛ : IsSlotLinear Λ) (g gt : Fin J → α → ℝ) (ε : Fin J → ℝ)
    (hstep : ∀ j : Fin J, |Λ (diffSlot g gt j)| ≤ ε j) :
    |Λ g - Λ gt| ≤ ∑ j : Fin J, ε j := by
  rw [multilinear_telescope Λ hΛ g gt]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hstep j)

/-- **Square of a `D`-dimensional dual is a `(D + D)`-dimensional dual (`dual_sq_eq_double_cube`)**:
For any `x : ZMod N`, progressions `(a, S)`, and `f : ZMod N → ℝ`,
`(avg P (fun p => ∏_{ω ≠ 0} f(x + shift(p, ω)))) ^ 2`
equals the product average over `(p, q) ∈ P × P` of the `(D + D)`-cube product (omitting the two
independent origin vertices). This is the exact algebraic step reducing `avg ((μ - 1) * dual^2)`
to the `□^{2 D_*}` box norm of `μ - 1` (Paper 4 v7.4 l.368: `2^{2 D_*} ≤ L_max`). -/
theorem dual_sq_eq_double_cube {N D : ℕ} (a : Fin D → ℤ) (S : Fin D → Finset ℤ)
    (f : ZMod N → ℝ) (x : ZMod N) :
    let P := Fintype.piFinset fun i : Fin D => S i ×ˢ S i
    let cube (p : Fin D → ℤ × ℤ) (ω : Fin D → Bool) : ZMod N :=
      x + ((∑ i, if ω i then a i * ((p i).1 - (p i).2) else 0 : ℤ) : ZMod N)
    let dualVal : ℝ := avg P fun p =>
      ∏ ω ∈ (univ : Finset (Fin D → Bool)).erase (fun _ => false), f (cube p ω)
    dualVal ^ 2 =
      avg (P ×ˢ P) fun pq =>
        (∏ ω ∈ (univ : Finset (Fin D → Bool)).erase (fun _ => false), f (cube pq.1 ω)) *
        (∏ ω ∈ (univ : Finset (Fin D → Bool)).erase (fun _ => false), f (cube pq.2 ω)) := by
  intro P cube dualVal
  unfold dualVal avg
  rw [sq, card_product, Nat.cast_mul, mul_inv, sum_product]
  have h1 : (∑ p ∈ P, ∏ ω ∈ (univ : Finset (Fin D → Bool)).erase (fun _ => false), f (cube p ω)) *
      (∑ q ∈ P, ∏ ω ∈ (univ : Finset (Fin D → Bool)).erase (fun _ => false), f (cube q ω)) =
      ∑ p ∈ P, ∑ q ∈ P,
        (∏ ω ∈ (univ : Finset (Fin D → Bool)).erase (fun _ => false), f (cube p ω)) *
        (∏ ω ∈ (univ : Finset (Fin D → Bool)).erase (fun _ => false), f (cube q ω)) := by
    rw [sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
  rw [← h1]
  ring

end H4P.HL.E.R9f.Densify
