import Mathlib

/-!
# H4Quad_CW_ZeroOracleEngine — Universal Zero-Oracle Lean 4 Collatz-Wielandt Engine

Eliminates `ND-H4-12647A` completely inside Lean 4 with zero external oracles,
zero `sorry`, zero `decide`, zero `native_decide`, and zero custom axioms.

Mathematical ingredients (all proved from Mathlib foundations):
1. Alternating Taylor bounds for `sin` (degree 9/11) and `cos` (degree 10/12) on `[0, ∞)`.
2. Concavity linear-interpolation bounds for `sin` on `[0, π/2]`:
   for `0 ≤ a ≤ θ ≤ b ≤ π/2`,
   `secant(θ) ≤ sin(θ) ≤ secant(θ) + (b - a)^2 / 8`.
3. Universal `G = 1024` sine table `sinTab` on `[0, π/2]` at scale `D_s = 10^8`,
   certified inside Lean by `rfl`, plus small-angle `sinc(θ) = sin(θ)/θ` Taylor bounds.
4. Exact Fejér kernel identity for all bases `b ≥ 1`:
   `b^2 * sin(π x)^2 * ruelleWShift b γ r t = sin(π b x)^2`
   where `x = (t - b*γ + r) / b`, together with the sharp Lipschitz constant
   `L_b = 2π(b^2 - 1)/(3 b^2)` and 8-subinterval midpoint envelope.
5. Binary-exponentiation outward-rounded upper bound `powUpper` + weighted AM-GM
   (`Real.geom_mean_le_arith_mean2_weighted`) certifying piecewise-linear upper
   envelopes of `g_ε(w) = w^(1 - 1/N) - w` for `N = 2/ε ∈ {100, 200, 400, 1000}`.
6. Unconditional continuous Ruelle operator iteration bound
   `(ruelleOp b w_eps)^[m] 1 t ≤ ρ^m * (V_max / V_min)` AND `β_Sh < target`
   with NO unproved `henv` hypothesis.
-/

namespace H4Quad.CWZeroOracle

open scoped BigOperators

/-! ## Section 1: Balanced Binary Tree (`BinTree`) -/

inductive BinTree (α : Type) where
  | leaf : α → BinTree α
  | node : ℕ → BinTree α → BinTree α → BinTree α

namespace BinTree

def size {α : Type} : BinTree α → ℕ
  | leaf _ => 1
  | node sz _ _ => sz

def wf {α : Type} : BinTree α → Prop
  | leaf _ => True
  | node sz l r => sz = l.size + r.size ∧ l.wf ∧ r.wf

theorem wf_node {α : Type} {l r : BinTree α} {sz : ℕ}
    (hsz : sz = l.size + r.size) (hl : l.wf) (hr : r.wf) :
    (node sz l r).wf := ⟨hsz, hl, hr⟩

theorem size_node {α : Type} {l r : BinTree α} {sz : ℕ} :
    (node sz l r).size = sz := rfl

def get {α : Type} [Inhabited α] : BinTree α → ℕ → α
  | leaf a, _ => a
  | node _ l r, i =>
    if i < l.size then l.get i else r.get (i - l.size)

def allIdx {α : Type} (p : ℕ → α → Bool) : BinTree α → ℕ → Bool
  | leaf a, base => p base a
  | node _ l r, base => l.allIdx p base && r.allIdx p (base + l.size)

theorem allIdx_node {α : Type} {p : ℕ → α → Bool} {sz : ℕ} {l r : BinTree α} {base : ℕ}
    (hl : l.allIdx p base = true) (hr : r.allIdx p (base + l.size) = true) :
    (node sz l r).allIdx p base = true := by
  simp [allIdx, hl, hr]

theorem allIdx_sound {α : Type} [Inhabited α] {p : ℕ → α → Bool} :
    ∀ (t : BinTree α) (base : ℕ), t.wf → t.allIdx p base = true →
      ∀ i < t.size, p (base + i) (t.get i) = true
  | leaf a, base, _, h, i, hi => by
    have hi0 : i = 0 := by simp [size] at hi; omega
    subst hi0
    simpa [get, allIdx] using h
  | node sz l r, base, ⟨hsz, hlw, hrw⟩, h, i, hi => by
    simp only [allIdx, Bool.and_eq_true] at h
    simp only [get]
    by_cases hlt : i < l.size
    · simp only [hlt, ↓reduceIte]
      exact allIdx_sound l base hlw h.1 i hlt
    · simp only [hlt, ↓reduceIte]
      have hir : i - l.size < r.size := by simp [size] at hi; omega
      have hrec := allIdx_sound r (base + l.size) hrw h.2 (i - l.size) hir
      have hidx : base + l.size + (i - l.size) = base + i := by omega
      rwa [hidx] at hrec

end BinTree

/-! ## Section 2: Alternating Taylor Bounds for `sin` and `cos` on `[0, ∞)` -/

private theorem nonneg_of_deriv_nonneg {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h0 : 0 ≤ f 0) (hd : ∀ x, 0 ≤ x → 0 ≤ deriv f x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hf.continuous.continuousOn
      hf.differentiableOn (fun y hy => hd y (le_of_lt (by simpa [interior_Ici] using hy)))
  exact le_trans h0 (hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx)

theorem sin_le_T1 (t : ℝ) (ht : 0 ≤ t) : Real.sin t ≤ t := by
  have h := nonneg_of_deriv_nonneg (f := fun x => x - Real.sin x)
    (by fun_prop) (by simp) (fun x _ => by
      have : deriv (fun x => x - Real.sin x) x = 1 - Real.cos x := by
        simp
      rw [this]; linarith [Real.cos_le_one x]) t ht
  linarith

theorem cos_ge_T2 (t : ℝ) (ht : 0 ≤ t) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  have h := nonneg_of_deriv_nonneg (f := fun x => Real.cos x - (1 - x ^ 2 / 2))
    (by fun_prop) (by simp) (fun x hx => by
      have hd : HasDerivAt (fun x => Real.cos x - (1 - x ^ 2 / 2)) (-Real.sin x + x) x := by
        convert (Real.hasDerivAt_cos x).sub ((hasDerivAt_const x (1 : ℝ)).sub
          (((hasDerivAt_pow 2 x).div_const 2))) using 1; norm_num
      rw [hd.deriv]; linarith [sin_le_T1 x hx]) t ht
  linarith

theorem sin_ge_T3 (t : ℝ) (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  have h := nonneg_of_deriv_nonneg (f := fun x => Real.sin x - (x - x ^ 3 / 6))
    (by fun_prop) (by simp) (fun x hx => by
      have hd : HasDerivAt (fun x => Real.sin x - (x - x ^ 3 / 6)) (Real.cos x - (1 - x ^ 2 / 2)) x := by
        convert (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).sub
          (((hasDerivAt_pow 3 x).div_const 6))) using 1; norm_num; ring
      rw [hd.deriv]; linarith [cos_ge_T2 x hx]) t ht
  linarith

theorem cos_le_T4 (t : ℝ) (ht : 0 ≤ t) : Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have h := nonneg_of_deriv_nonneg (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
    (by fun_prop) (by simp) (fun x hx => by
      have hd : HasDerivAt (fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
          (Real.sin x - (x - x ^ 3 / 6)) x := by
        convert (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x) using 1; norm_num; ring
      rw [hd.deriv]; linarith [sin_ge_T3 x hx]) t ht
  linarith

theorem sin_le_T5 (t : ℝ) (ht : 0 ≤ t) : Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have h := nonneg_of_deriv_nonneg (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
    (by fun_prop) (by simp) (fun x hx => by
      have hd : HasDerivAt (fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
          (1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x) x := by
        convert (((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x) using 1; norm_num; ring
      rw [hd.deriv]; linarith [cos_le_T4 x hx]) t ht
  linarith

theorem cos_ge_T6 (t : ℝ) (ht : 0 ≤ t) : 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
    (by fun_prop) (by simp) (fun x hx => by
      have hd : HasDerivAt (fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
          (x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x) x := by
        convert (Real.hasDerivAt_cos x).sub
          ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
            ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)) using 1; norm_num; ring
      rw [hd.deriv]; linarith [sin_le_T5 x hx]) t ht
  linarith

theorem sin_ge_T7 (t : ℝ) (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
    (by fun_prop) (by simp) (fun x hx => by
      have hd : HasDerivAt (fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
          (Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720)) x := by
        convert (Real.hasDerivAt_sin x).sub
          ((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
            ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)) using 1; norm_num; ring
      rw [hd.deriv]; linarith [cos_ge_T6 x hx]) t ht
  linarith

theorem cos_le_T8 (t : ℝ) (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - Real.cos x)
    (by fun_prop) (by simp) (fun x hx => by
      have hd : HasDerivAt
          (fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - Real.cos x)
          (Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)) x := by
        convert (((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
          ((hasDerivAt_pow 8 x).div_const 40320)).sub (Real.hasDerivAt_cos x) using 1; norm_num; ring
      rw [hd.deriv]; linarith [sin_ge_T7 x hx]) t ht
  linarith

theorem sin_le_T9 (t : ℝ) (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - Real.sin x)
    (by fun_prop) (by simp) (fun x hx => by
      have hd : HasDerivAt
          (fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - Real.sin x)
          (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - Real.cos x) x := by
        convert (((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add
          ((hasDerivAt_pow 9 x).div_const 362880)).sub (Real.hasDerivAt_sin x) using 1; norm_num; ring
      rw [hd.deriv]; linarith [cos_le_T8 x hx]) t ht
  linarith

theorem cos_ge_T10 (t : ℝ) (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 ≤ Real.cos t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => Real.cos x -
      (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800))
    (by fun_prop) (by simp) (fun x hx => by
      have hd : HasDerivAt
          (fun x => Real.cos x -
            (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800))
          (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - Real.sin x) x := by
        convert (Real.hasDerivAt_cos x).sub
          ((((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
            ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
            ((hasDerivAt_pow 8 x).div_const 40320)).sub
            ((hasDerivAt_pow 10 x).div_const 3628800)) using 1; norm_num; ring
      rw [hd.deriv]; linarith [sin_le_T9 x hx]) t ht
  linarith

theorem sin_ge_T11 (t : ℝ) (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 ≤
      Real.sin t := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => Real.sin x -
      (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800))
    (by fun_prop) (by simp) (fun x hx => by
      have hd : HasDerivAt
          (fun x => Real.sin x -
            (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800))
          (Real.cos x -
            (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800)) x := by
        convert (Real.hasDerivAt_sin x).sub
          ((((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
            ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add
            ((hasDerivAt_pow 9 x).div_const 362880)).sub
            ((hasDerivAt_pow 11 x).div_const 39916800)) using 1; norm_num; ring
      rw [hd.deriv]; linarith [cos_ge_T10 x hx]) t ht
  linarith

theorem cos_le_T12 (t : ℝ) (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
      t ^ 10 / 3628800 + t ^ 12 / 479001600 := by
  have h := nonneg_of_deriv_nonneg
    (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800 + x ^ 12 / 479001600 - Real.cos x)
    (by fun_prop) (by simp) (fun x hx => by
      have hd : HasDerivAt
          (fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
            x ^ 10 / 3628800 + x ^ 12 / 479001600 - Real.cos x)
          (Real.sin x -
            (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800)) x := by
        convert (((((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
          ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800)).add
          ((hasDerivAt_pow 12 x).div_const 479001600)).sub (Real.hasDerivAt_cos x) using 1; norm_num; ring
      rw [hd.deriv]; linarith [sin_ge_T11 x hx]) t ht
  linarith

/-! ## Section 3: Concavity Linear Interpolation Bounds for `sin` on `[0, π/2]` -/

theorem sin_secant_ge {a b θ : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi / 2)
    (hθa : a ≤ θ) (hθb : θ ≤ b) :
    ((b - θ) * Real.sin a + (θ - a) * Real.sin b) / (b - a) ≤ Real.sin θ := by
  have hconv : ConvexOn ℝ (Set.Icc a b) (fun x => -Real.sin x) := by
    apply convexOn_of_deriv2_nonneg (convex_Icc a b)
    · exact Real.continuous_sin.neg.continuousOn
    · exact (Real.differentiable_sin.neg).differentiableOn
    · have : deriv (fun x => -Real.sin x) = fun x => -Real.cos x := by
        funext x; exact (Real.hasDerivAt_sin x).neg.deriv
      rw [this]; exact (Real.differentiable_cos.neg).differentiableOn
    · intro x hx
      rw [interior_Icc] at hx
      have h1 : deriv (fun y => -Real.sin y) = fun y => -Real.cos y := by
        funext y; exact (Real.hasDerivAt_sin y).neg.deriv
      have h2 : deriv (deriv (fun y => -Real.sin y)) x = Real.sin x := by
        rw [h1]
        have h := (Real.hasDerivAt_cos x).neg.deriv
        simp only [neg_neg] at h
        exact h
      change 0 ≤ deriv (deriv (fun y => -Real.sin y)) x
      rw [h2]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
  set w1 : ℝ := (b - θ) / (b - a)
  set w2 : ℝ := (θ - a) / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hw1 : 0 ≤ w1 := div_nonneg (sub_nonneg.mpr hθb) hba.le
  have hw2 : 0 ≤ w2 := div_nonneg (sub_nonneg.mpr hθa) hba.le
  have hwsum : w1 + w2 = 1 := by simp only [w1, w2]; field_simp; ring
  have hcomb : w1 * a + w2 * b = θ := by simp only [w1, w2]; field_simp; ring
  have hineq := hconv.2 ⟨le_refl a, hab.le⟩ ⟨hab.le, le_refl b⟩ hw1 hw2 hwsum
  simp only [smul_eq_mul] at hineq
  rw [hcomb] at hineq
  have hrew : w1 * (-Real.sin a) + w2 * (-Real.sin b) =
      -(((b - θ) * Real.sin a + (θ - a) * Real.sin b) / (b - a)) := by
    simp only [w1, w2]; field_simp; ring
  linarith

theorem sin_secant_le {a b θ : ℝ} (hab : a < b) (hθa : a ≤ θ) (hθb : θ ≤ b) :
    Real.sin θ ≤ ((b - θ) * Real.sin a + (θ - a) * Real.sin b) / (b - a) + (b - a) ^ 2 / 8 := by
  let g : ℝ → ℝ := fun x =>
    Real.sin x - ((b - x) * Real.sin a + (x - a) * Real.sin b) / (b - a) -
      (1 / 2 : ℝ) * (x - a) * (b - x)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hga : g a = 0 := by
    simp only [g, sub_self, zero_mul, add_zero, mul_zero, sub_zero]
    rw [mul_div_cancel_left₀ _ hba.ne']; ring
  have hgb : g b = 0 := by
    simp only [g, sub_self, zero_mul, zero_add, mul_zero, sub_zero]
    rw [mul_div_cancel_left₀ _ hba.ne']; ring
  have hg_d1 : ∀ x, HasDerivAt g
      (Real.cos x - (Real.sin b - Real.sin a) / (b - a) - (a + b) / 2 + x) x := by
    intro x
    have h1 := Real.hasDerivAt_sin x
    have h2 : HasDerivAt (fun x => ((b - x) * Real.sin a + (x - a) * Real.sin b) / (b - a))
        ((Real.sin b - Real.sin a) / (b - a)) x := by
      have ha' : HasDerivAt (fun x => (b - x) * Real.sin a) (-Real.sin a) x := by
        simpa using ((hasDerivAt_const x b).sub (hasDerivAt_id' x)).mul_const (Real.sin a)
      have hb' : HasDerivAt (fun x => (x - a) * Real.sin b) (Real.sin b) x := by
        simpa using ((hasDerivAt_id' x).sub (hasDerivAt_const x a)).mul_const (Real.sin b)
      convert (ha'.add hb').div_const (b - a) using 1; ring
    have h3 : HasDerivAt (fun x => (1 / 2 : ℝ) * (x - a) * (b - x)) ((a + b) / 2 - x) x := by
      have p1 : HasDerivAt (fun x => (1 / 2 : ℝ) * (x - a)) (1 / 2) x := by
        simpa using ((hasDerivAt_id' x).sub (hasDerivAt_const x a)).const_mul (1 / 2 : ℝ)
      have p2 : HasDerivAt (fun x => b - x) (-1) x := by
        convert (hasDerivAt_const x b).sub (hasDerivAt_id' x) using 1; norm_num
      convert p1.mul p2 using 1; ring
    convert (h1.sub h2).sub h3 using 1; ring
  have hconv : ConvexOn ℝ (Set.Icc a b) g := by
    apply convexOn_of_deriv2_nonneg (convex_Icc a b)
    · exact (Differentiable.continuous (fun x => (hg_d1 x).differentiableAt)).continuousOn
    · exact fun x _ => (hg_d1 x).differentiableAt.differentiableWithinAt
    · have : deriv g = fun x => Real.cos x - (Real.sin b - Real.sin a) / (b - a) - (a + b) / 2 + x := by
        funext x; exact (hg_d1 x).deriv
      rw [this]; fun_prop
    · intro x _
      have h1 : deriv g = fun y => Real.cos y - (Real.sin b - Real.sin a) / (b - a) - (a + b) / 2 + y := by
        funext y; exact (hg_d1 y).deriv
      have h2 : deriv (deriv g) x = -Real.sin x + 1 := by
        rw [h1]
        have hd : HasDerivAt
            (fun y => Real.cos y - (Real.sin b - Real.sin a) / (b - a) - (a + b) / 2 + y)
            (-Real.sin x + 1) x := by
          have h0 := (((Real.hasDerivAt_cos x).sub (hasDerivAt_const x ((Real.sin b - Real.sin a) / (b - a)))).sub
            (hasDerivAt_const x ((a + b) / 2))).add (hasDerivAt_id' x)
          convert h0 using 1
          ring
        exact hd.deriv
      change 0 ≤ deriv (deriv g) x
      rw [h2]; linarith [Real.sin_le_one x]
  set w1 : ℝ := (b - θ) / (b - a)
  set w2 : ℝ := (θ - a) / (b - a)
  have hw1 : 0 ≤ w1 := div_nonneg (sub_nonneg.mpr hθb) hba.le
  have hw2 : 0 ≤ w2 := div_nonneg (sub_nonneg.mpr hθa) hba.le
  have hwsum : w1 + w2 = 1 := by simp only [w1, w2]; field_simp; ring
  have hcomb : w1 * a + w2 * b = θ := by simp only [w1, w2]; field_simp; ring
  have hgθ : g θ ≤ 0 := by
    have := hconv.2 ⟨le_refl a, hab.le⟩ ⟨hab.le, le_refl b⟩ hw1 hw2 hwsum
    simp only [smul_eq_mul, hcomb, hga, hgb, mul_zero, add_zero] at this
    exact this
  have hquad : (1 / 2 : ℝ) * (θ - a) * (b - θ) ≤ (b - a) ^ 2 / 8 := by
    nlinarith [sq_nonneg ((θ - a) - (b - θ))]
  dsimp only [g] at hgθ
  linarith

/-! ## Section 4: Pure `Nat` Power Bounds and `sinTab` Verification -/

def powLo (t D : ℕ) : ℕ → ℕ
  | 0 => D
  | n + 1 => (powLo t D n * t) / D

def powHi (t D : ℕ) : ℕ → ℕ
  | 0 => D
  | n + 1 => (powHi t D n * t + D - 1) / D

theorem powLo_sound {t D : ℕ} (hD : 0 < D) (x : ℝ) (hx : (t : ℝ) / (D : ℝ) ≤ x) :
    ∀ n : ℕ, ((powLo t D n : ℝ) / (D : ℝ)) ≤ x ^ n
  | 0 => by
    have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    simp [powLo, div_self hDR.ne']
  | n + 1 => by
    have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have ih := powLo_sound hD x hx n
    have h0 : 0 ≤ (t : ℝ) / (D : ℝ) := div_nonneg (Nat.cast_nonneg _) hDR.le
    have hx0 : 0 ≤ x := le_trans h0 hx
    have hdiv : ((powLo t D n * t / D : ℕ) : ℝ) ≤ ((powLo t D n * t : ℕ) : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ hDR]
      exact_mod_cast Nat.div_mul_le_self (powLo t D n * t) D
    have h1 : ((powLo t D (n + 1) : ℝ) / (D : ℝ)) ≤
        ((powLo t D n : ℝ) / (D : ℝ)) * ((t : ℝ) / (D : ℝ)) := by
      simp only [powLo]
      rw [div_le_iff₀ hDR]
      calc ((powLo t D n * t / D : ℕ) : ℝ)
          ≤ ((powLo t D n * t : ℕ) : ℝ) / (D : ℝ) := hdiv
        _ = ((powLo t D n : ℝ) / (D : ℝ)) * ((t : ℝ) / (D : ℝ)) * (D : ℝ) := by
            push_cast; field_simp
    calc ((powLo t D (n + 1) : ℝ) / (D : ℝ))
        ≤ ((powLo t D n : ℝ) / (D : ℝ)) * ((t : ℝ) / (D : ℝ)) := h1
      _ ≤ x ^ n * x := mul_le_mul ih hx h0 (pow_nonneg hx0 n)
      _ = x ^ (n + 1) := (pow_succ x n).symm

theorem powHi_sound {t D : ℕ} (hD : 0 < D) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ (t : ℝ) / (D : ℝ)) :
    ∀ n : ℕ, x ^ n ≤ ((powHi t D n : ℝ) / (D : ℝ))
  | 0 => by
    have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    simp [powHi, div_self hDR.ne']
  | n + 1 => by
    have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have ih := powHi_sound hD x hx0 hx n
    have hceil : ∀ a : ℕ, (a : ℝ) / (D : ℝ) ≤ (((a + D - 1) / D : ℕ) : ℝ) := by
      intro a
      rw [div_le_iff₀ hDR]
      have hnat : a ≤ (a + D - 1) / D * D := by
        have hrem := Nat.div_add_mod (a + D - 1) D
        have hlt := Nat.mod_lt (a + D - 1) hD
        rw [Nat.mul_comm]; omega
      exact_mod_cast hnat
    have h1 : ((powHi t D n : ℝ) / (D : ℝ)) * ((t : ℝ) / (D : ℝ)) ≤
        ((powHi t D (n + 1) : ℝ) / (D : ℝ)) := by
      simp only [powHi]
      rw [le_div_iff₀ hDR]
      calc ((powHi t D n : ℝ) / (D : ℝ)) * ((t : ℝ) / (D : ℝ)) * (D : ℝ)
          = ((powHi t D n * t : ℕ) : ℝ) / (D : ℝ) := by push_cast; field_simp
        _ ≤ (((powHi t D n * t + D - 1) / D : ℕ) : ℝ) := hceil _
    calc x ^ (n + 1) = x ^ n * x := pow_succ x n
      _ ≤ ((powHi t D n : ℝ) / (D : ℝ)) * ((t : ℝ) / (D : ℝ)) :=
          mul_le_mul ih hx hx0 (div_nonneg (Nat.cast_nonneg _) hDR.le)
      _ ≤ ((powHi t D (n + 1) : ℝ) / (D : ℝ)) := h1

/-- Structurally recursive fast binary exponentiation outward-rounded upper bound
    (reduces definitionally by `rfl` in Lean's kernel for any `k < 2^fuel`). -/
def powUpperAux (x D : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => D
  | fuel + 1, k =>
    if k == 0 then D
    else
      let half := powUpperAux x D fuel (k / 2)
      let sq := (half * half + D - 1) / D
      if k % 2 == 0 then sq else (sq * x + D - 1) / D

def powUpper (x D k : ℕ) : ℕ := powUpperAux x D 20 k

theorem powUpperAux_sound {x D : ℕ} (hD : 0 < D) :
    ∀ (fuel k : ℕ), k < 2 ^ fuel →
      ((x : ℝ) / (D : ℝ)) ^ k ≤ (powUpperAux x D fuel k : ℝ) / (D : ℝ) := by
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hceil : ∀ a : ℕ, (a : ℝ) / (D : ℝ) ≤ (((a + D - 1) / D : ℕ) : ℝ) := by
    intro a
    rw [div_le_iff₀ hDR]
    have hnat : a ≤ (a + D - 1) / D * D := by
      have hrem := Nat.div_add_mod (a + D - 1) D
      have hlt := Nat.mod_lt (a + D - 1) hD
      rw [Nat.mul_comm]; omega
    exact_mod_cast hnat
  have hmul : ∀ (u v : ℕ), ((u : ℝ) / (D : ℝ)) * ((v : ℝ) / (D : ℝ)) ≤
      ((((u * v + D - 1) / D : ℕ) : ℝ) / (D : ℝ)) := by
    intro u v
    rw [le_div_iff₀ hDR]
    calc ((u : ℝ) / (D : ℝ)) * ((v : ℝ) / (D : ℝ)) * (D : ℝ)
        = ((u * v : ℕ) : ℝ) / (D : ℝ) := by push_cast; field_simp
      _ ≤ (((u * v + D - 1) / D : ℕ) : ℝ) := hceil _
  intro fuel
  induction fuel with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp [powUpperAux, div_self hDR.ne']
  | succ f ih =>
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp [powUpperAux, div_self hDR.ne']
    · have hbeq0 : (k == 0) = false := beq_false_of_ne hk0
      have hdiv_lt : k / 2 < 2 ^ f := by
        rw [pow_succ] at hk; omega
      have hih := ih (k / 2) hdiv_lt
      set half := powUpperAux x D f (k / 2)
      set sq := (half * half + D - 1) / D
      have hsq : ((x : ℝ) / (D : ℝ)) ^ (2 * (k / 2)) ≤ (sq : ℝ) / (D : ℝ) := by
        rw [two_mul, pow_add]
        have hnn : 0 ≤ ((x : ℝ) / (D : ℝ)) ^ (k / 2) :=
          pow_nonneg (div_nonneg (Nat.cast_nonneg _) hDR.le) _
        calc ((x : ℝ) / (D : ℝ)) ^ (k / 2) * ((x : ℝ) / (D : ℝ)) ^ (k / 2)
            ≤ ((half : ℝ) / (D : ℝ)) * ((half : ℝ) / (D : ℝ)) :=
              mul_le_mul hih hih hnn (div_nonneg (Nat.cast_nonneg _) hDR.le)
          _ ≤ (sq : ℝ) / (D : ℝ) := hmul half half
      simp only [powUpperAux, hbeq0, Bool.false_eq_true, ↓reduceIte]
      by_cases heven : k % 2 = 0
      · have hbeq : (k % 2 == 0) = true := beq_iff_eq.mpr heven
        simp only [hbeq, ↓reduceIte]
        have hk_eq : 2 * (k / 2) = k := by omega
        rwa [hk_eq] at hsq
      · have hbeq : (k % 2 == 0) = false := beq_false_of_ne heven
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hk_eq : k = 2 * (k / 2) + 1 := by omega
        have hnn : 0 ≤ (x : ℝ) / (D : ℝ) := div_nonneg (Nat.cast_nonneg _) hDR.le
        calc ((x : ℝ) / (D : ℝ)) ^ k
            = ((x : ℝ) / (D : ℝ)) ^ (2 * (k / 2)) * ((x : ℝ) / (D : ℝ)) := by
              conv_lhs => rw [hk_eq, pow_succ]
          _ ≤ ((sq : ℝ) / (D : ℝ)) * ((x : ℝ) / (D : ℝ)) :=
              mul_le_mul hsq (le_refl _) hnn (div_nonneg (Nat.cast_nonneg _) hDR.le)
          _ ≤ ((((sq * x + D - 1) / D : ℕ) : ℝ) / (D : ℝ)) := hmul sq x

theorem powUpper_sound {x D k : ℕ} (hD : 0 < D) (hk : k < 1048576) :
    ((x : ℝ) / (D : ℝ)) ^ k ≤ (powUpper x D k : ℝ) / (D : ℝ) :=
  powUpperAux_sound hD 20 k (by norm_num; exact hk)

/-! ## Section 5: Pi Constants & Universal `G = 1024` Sine Table -/

def D_s : ℕ := 100000000
def D_t : ℕ := 10000000000
def G_sin : ℕ := 1024
def PI_LO10 : ℕ := 31415926535
def PI_HI10 : ℕ := 31415926536
def PI_LO8 : ℕ := 314159265
def PI_HI8 : ℕ := 314159266

theorem pi_lo10_lt : (PI_LO10 : ℝ) / (D_t : ℝ) < Real.pi := by
  have h := Real.pi_gt_d20
  norm_num [PI_LO10, D_t] at *; linarith

theorem pi_lt_hi10 : Real.pi < (PI_HI10 : ℝ) / (D_t : ℝ) := by
  have h := Real.pi_lt_d20
  norm_num [PI_HI10, D_t] at *; linarith

theorem pi_lo8_lt : (PI_LO8 : ℝ) / (D_s : ℝ) < Real.pi := by
  have h := Real.pi_gt_d20
  norm_num [PI_LO8, D_s] at *; linarith

theorem pi_lt_hi8 : Real.pi < (PI_HI8 : ℝ) / (D_s : ℝ) := by
  have h := Real.pi_lt_d20
  norm_num [PI_HI8, D_s] at *; linarith

/-- Pure `Nat` check that `s_val / 10^8 ≤ sin(π * k / 2048) ≤ (s_val + 2) / 10^8`
    and `s_val ≤ 10^8`. -/
def checkSinEntry (k s_val : ℕ) : Bool :=
  Nat.ble s_val D_s &&
  if k == 0 then Nat.beq s_val 0
  else if k == G_sin then Nat.beq s_val D_s
  else if k ≤ 512 then
    let t_lo := (PI_LO10 * k) / (2 * G_sin)
    let t_hi := (PI_HI10 * k + 2 * G_sin - 1) / (2 * G_sin)
    let lo_pos := t_lo + powLo t_lo D_t 5 / 120 + powLo t_lo D_t 9 / 362880
    let lo_neg := (powHi t_lo D_t 3 + 5) / 6 + (powHi t_lo D_t 7 + 5039) / 5040 +
                  (powHi t_lo D_t 11 + 39916799) / 39916800
    let hi_pos := t_hi + (powHi t_hi D_t 5 + 119) / 120 + (powHi t_hi D_t 9 + 362879) / 362880
    let hi_neg := powLo t_hi D_t 3 / 6 + powLo t_hi D_t 7 / 5040
    Nat.ble (s_val * 100 + lo_neg) lo_pos && Nat.ble hi_pos ((s_val + 2) * 100 + hi_neg)
  else if k < G_sin then
    let m := G_sin - k
    let t_lo := (PI_LO10 * m) / (2 * G_sin)
    let t_hi := (PI_HI10 * m + 2 * G_sin - 1) / (2 * G_sin)
    let lo_pos := D_t + powLo t_hi D_t 4 / 24 + powLo t_hi D_t 8 / 40320
    let lo_neg := (powHi t_hi D_t 2 + 1) / 2 + (powHi t_hi D_t 6 + 719) / 720 +
                  (powHi t_hi D_t 10 + 3628799) / 3628800
    let hi_pos := D_t + (powHi t_lo D_t 4 + 23) / 24 + (powHi t_lo D_t 8 + 40319) / 40320 +
                  (powHi t_lo D_t 12 + 479001599) / 479001600
    let hi_neg := powLo t_lo D_t 2 / 2 + powLo t_lo D_t 6 / 720 + powLo t_lo D_t 10 / 3628800
    Nat.ble (s_val * 100 + lo_neg) lo_pos && Nat.ble hi_pos ((s_val + 2) * 100 + hi_neg)
  else false

private theorem nat_div_le_real (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem real_le_nat_ceil (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + (b - 1)) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have hnat : a ≤ (a + (b - 1)) / b * b := by
    have hrem := Nat.div_add_mod (a + (b - 1)) b
    have hlt := Nat.mod_lt (a + (b - 1)) hb
    rw [Nat.mul_comm]
    omega
  exact_mod_cast hnat

theorem checkSinEntry_sound {k s_val : ℕ} (hk : k ≤ G_sin) (h : checkSinEntry k s_val = true) :
    s_val ≤ D_s ∧
    (s_val : ℝ) / (D_s : ℝ) ≤ Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ∧
    Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ≤ ((s_val : ℝ) + 2) / (D_s : ℝ) := by
  simp only [checkSinEntry, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨hs_le, hbody⟩
  refine ⟨hs_le, ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    simp only [beq_self_eq_true, ↓reduceIte, Nat.beq_eq] at hbody
    subst hbody
    norm_num [D_s, G_sin]
  · have hneq0 : (k == 0) = false := beq_false_of_ne hk0
    simp only [hneq0, Bool.false_eq_true, ↓reduceIte] at hbody
    by_cases hkG : k = G_sin
    · subst hkG
      simp only [beq_self_eq_true, ↓reduceIte, Nat.beq_eq] at hbody
      subst hbody
      have harg : Real.pi * (G_sin : ℝ) / (2 * (G_sin : ℝ)) = Real.pi / 2 := by
        norm_num [G_sin]; ring
      rw [harg, Real.sin_pi_div_two]
      norm_num [D_s]
    · have hneqG : (k == G_sin) = false := beq_false_of_ne hkG
      simp only [hneqG, Bool.false_eq_true, ↓reduceIte] at hbody
      have hDt_pos : 0 < D_t := by norm_num [D_t]
      have hDtR : (0 : ℝ) < (D_t : ℝ) := by norm_num [D_t]
      have hDsR : (0 : ℝ) < (D_s : ℝ) := by norm_num [D_s]
      have h2G : 0 < 2 * G_sin := by norm_num [G_sin]
      by_cases hk512 : k ≤ 512
      · simp only [hk512, ↓reduceIte] at hbody
        simp only [Bool.and_eq_true, Nat.ble_eq] at hbody
        rcases hbody with ⟨hlo_nat, hhi_nat⟩
        set t_lo := (PI_LO10 * k) / (2 * G_sin)
        set t_hi := (PI_HI10 * k + 2 * G_sin - 1) / (2 * G_sin)
        set θ := Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))
        have ht_lo_le : (t_lo : ℝ) / (D_t : ℝ) ≤ θ := by
          have h1 : (t_lo : ℝ) ≤ (PI_LO10 * k : ℕ) / ((2 * G_sin : ℕ) : ℝ) :=
            nat_div_le_real (PI_LO10 * k) (2 * G_sin) h2G
          have h2 : (PI_LO10 : ℝ) / (D_t : ℝ) ≤ Real.pi := pi_lo10_lt.le
          have hk0R : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have h2GR : (0 : ℝ) < (2 * (G_sin : ℝ)) := by norm_num [G_sin]
          calc (t_lo : ℝ) / (D_t : ℝ)
              ≤ ((PI_LO10 * k : ℕ) / ((2 * G_sin : ℕ) : ℝ)) / (D_t : ℝ) :=
                div_le_div_of_nonneg_right h1 hDtR.le
            _ = ((PI_LO10 : ℝ) / (D_t : ℝ)) * (k : ℝ) / (2 * (G_sin : ℝ)) := by
                push_cast; ring
            _ ≤ Real.pi * (k : ℝ) / (2 * (G_sin : ℝ)) := by
                apply div_le_div_of_nonneg_right _ h2GR.le
                exact mul_le_mul_of_nonneg_right h2 hk0R
        have hθ_le_hi : θ ≤ (t_hi : ℝ) / (D_t : ℝ) := by
          have h1 : ((PI_HI10 * k : ℕ) : ℝ) / ((2 * G_sin : ℕ) : ℝ) ≤ (t_hi : ℝ) := by
            have h := real_le_nat_ceil (PI_HI10 * k) (2 * G_sin) h2G
            have heq : PI_HI10 * k + (2 * G_sin - 1) = PI_HI10 * k + 2 * G_sin - 1 := by
              have : 1 ≤ 2 * G_sin := by norm_num [G_sin]
              omega
            simpa only [t_hi, heq] using h
          have h2 : Real.pi ≤ (PI_HI10 : ℝ) / (D_t : ℝ) := pi_lt_hi10.le
          have hk0R : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have h2GR : (0 : ℝ) < (2 * (G_sin : ℝ)) := by norm_num [G_sin]
          calc θ = Real.pi * (k : ℝ) / (2 * (G_sin : ℝ)) := rfl
            _ ≤ ((PI_HI10 : ℝ) / (D_t : ℝ)) * (k : ℝ) / (2 * (G_sin : ℝ)) := by
                apply div_le_div_of_nonneg_right _ h2GR.le
                exact mul_le_mul_of_nonneg_right h2 hk0R
            _ = (((PI_HI10 * k : ℕ) : ℝ) / ((2 * G_sin : ℕ) : ℝ)) / (D_t : ℝ) := by
                push_cast; ring
            _ ≤ (t_hi : ℝ) / (D_t : ℝ) := div_le_div_of_nonneg_right h1 hDtR.le
        have ht_hi_le_pi2 : (t_hi : ℝ) / (D_t : ℝ) ≤ Real.pi / 2 := by
          have hk_le : k ≤ 512 := hk512
          have hthi_nat : t_hi ≤ (PI_HI10 * 512 + 2 * G_sin - 1) / (2 * G_sin) := by
            apply Nat.div_le_div_right
            have := Nat.mul_le_mul_left PI_HI10 hk_le
            omega
          have hthi_num : (t_hi : ℝ) ≤ 7853981635 := by
            have : (PI_HI10 * 512 + 2 * G_sin - 1) / (2 * G_sin) ≤ 7853981635 := by
              norm_num [PI_HI10, G_sin]
            exact_mod_cast le_trans hthi_nat this
          have hpi := pi_lo10_lt
          norm_num [PI_LO10, D_t] at hpi ⊢
          linarith
        have hsin_mono_lo : Real.sin ((t_lo : ℝ) / (D_t : ℝ)) ≤ Real.sin θ := by
          apply Real.sin_le_sin_of_le_of_le_pi_div_two _ _ ht_lo_le
          · linarith [div_nonneg (Nat.cast_nonneg t_lo) hDtR.le, Real.pi_pos]
          · linarith
        have hsin_mono_hi : Real.sin θ ≤ Real.sin ((t_hi : ℝ) / (D_t : ℝ)) := by
          apply Real.sin_le_sin_of_le_of_le_pi_div_two _ ht_hi_le_pi2 hθ_le_hi
          linarith [div_nonneg (Nat.cast_nonneg t_lo) hDtR.le, Real.pi_pos]
        constructor
        · -- lower bound
          set x := (t_lo : ℝ) / (D_t : ℝ)
          have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg t_lo) hDtR.le
          have hT := sin_ge_T11 x hx0
          have hp5 := powLo_sound hDt_pos x (le_refl x) 5
          have hp9 := powLo_sound hDt_pos x (le_refl x) 9
          have hp3 := powHi_sound hDt_pos x hx0 (le_refl x) 3
          have hp7 := powHi_sound hDt_pos x hx0 (le_refl x) 7
          have hp11 := powHi_sound hDt_pos x hx0 (le_refl x) 11
          have hloR : ((s_val * 100 : ℕ) : ℝ) +
              (((powHi t_lo D_t 3 + 5) / 6 : ℕ) : ℝ) +
              (((powHi t_lo D_t 7 + 5039) / 5040 : ℕ) : ℝ) +
              (((powHi t_lo D_t 11 + 39916799) / 39916800 : ℕ) : ℝ) ≤
              (t_lo : ℝ) + ((powLo t_lo D_t 5 / 120 : ℕ) : ℝ) +
              ((powLo t_lo D_t 9 / 362880 : ℕ) : ℝ) := by
            have : s_val * 100 + ((powHi t_lo D_t 3 + 5) / 6 + (powHi t_lo D_t 7 + 5039) / 5040 +
                (powHi t_lo D_t 11 + 39916799) / 39916800) ≤
                t_lo + powLo t_lo D_t 5 / 120 + powLo t_lo D_t 9 / 362880 := hlo_nat
            exact_mod_cast (by omega : s_val * 100 + (powHi t_lo D_t 3 + 5) / 6 +
              (powHi t_lo D_t 7 + 5039) / 5040 + (powHi t_lo D_t 11 + 39916799) / 39916800 ≤
              t_lo + powLo t_lo D_t 5 / 120 + powLo t_lo D_t 9 / 362880)
          have hd5 := nat_div_le_real (powLo t_lo D_t 5) 120 (by norm_num)
          have hd9 := nat_div_le_real (powLo t_lo D_t 9) 362880 (by norm_num)
          have hc3 := real_le_nat_ceil (powHi t_lo D_t 3) 6 (by norm_num)
          have hc7 := real_le_nat_ceil (powHi t_lo D_t 7) 5040 (by norm_num)
          have hc11 := real_le_nat_ceil (powHi t_lo D_t 11) 39916800 (by norm_num)
          have hscale : (s_val : ℝ) / (D_s : ℝ) = ((s_val * 100 : ℕ) : ℝ) / (D_t : ℝ) := by
            push_cast; norm_num [D_s, D_t]; ring
          rw [hscale]
          have hstep : ((s_val * 100 : ℕ) : ℝ) / (D_t : ℝ) ≤
              x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800 := by
            have hDpos : (D_t : ℝ) = 10000000000 := by norm_num [D_t]
            have hx_eq : x = (t_lo : ℝ) / 10000000000 := by simp [x, hDpos]
            rw [hDpos] at hp5 hp9 hp3 hp7 hp11 ⊢
            norm_num at hd5 hd9 hc3 hc7 hc11
            linarith
          linarith
        · -- upper bound
          set x := (t_hi : ℝ) / (D_t : ℝ)
          have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg t_hi) hDtR.le
          have hT := sin_le_T9 x hx0
          have hp5 := powHi_sound hDt_pos x hx0 (le_refl x) 5
          have hp9 := powHi_sound hDt_pos x hx0 (le_refl x) 9
          have hp3 := powLo_sound hDt_pos x (le_refl x) 3
          have hp7 := powLo_sound hDt_pos x (le_refl x) 7
          have hhiR : (t_hi : ℝ) + (((powHi t_hi D_t 5 + 119) / 120 : ℕ) : ℝ) +
              (((powHi t_hi D_t 9 + 362879) / 362880 : ℕ) : ℝ) ≤
              (((s_val + 2) * 100 : ℕ) : ℝ) + ((powLo t_hi D_t 3 / 6 : ℕ) : ℝ) +
              ((powLo t_hi D_t 7 / 5040 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : t_hi + (powHi t_hi D_t 5 + 119) / 120 +
              (powHi t_hi D_t 9 + 362879) / 362880 ≤
              (s_val + 2) * 100 + powLo t_hi D_t 3 / 6 + powLo t_hi D_t 7 / 5040)
          have hc5 := real_le_nat_ceil (powHi t_hi D_t 5) 120 (by norm_num)
          have hc9 := real_le_nat_ceil (powHi t_hi D_t 9) 362880 (by norm_num)
          have hd3 := nat_div_le_real (powLo t_hi D_t 3) 6 (by norm_num)
          have hd7 := nat_div_le_real (powLo t_hi D_t 7) 5040 (by norm_num)
          have hscale : ((s_val : ℝ) + 2) / (D_s : ℝ) = (((s_val + 2) * 100 : ℕ) : ℝ) / (D_t : ℝ) := by
            push_cast; norm_num [D_s, D_t]; ring
          rw [hscale]
          have hstep : x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 ≤
              (((s_val + 2) * 100 : ℕ) : ℝ) / (D_t : ℝ) := by
            have hDpos : (D_t : ℝ) = 10000000000 := by norm_num [D_t]
            have hx_eq : x = (t_hi : ℝ) / 10000000000 := by simp [x, hDpos]
            rw [hDpos] at hp5 hp9 hp3 hp7 ⊢
            norm_num at hd3 hd7 hc5 hc9
            linarith
          linarith
      · simp only [hk512, ↓reduceIte] at hbody
        have hklt : k < G_sin := by omega
        simp only [hklt, ↓reduceIte] at hbody
        simp only [Bool.and_eq_true, Nat.ble_eq] at hbody
        rcases hbody with ⟨hlo_nat, hhi_nat⟩
        set m := G_sin - k
        have hm_le : m ≤ 512 := by simp [m, G_sin]; omega
        set t_lo := (PI_LO10 * m) / (2 * G_sin)
        set t_hi := (PI_HI10 * m + 2 * G_sin - 1) / (2 * G_sin)
        set θ' := Real.pi * (m : ℝ) / (2 * (G_sin : ℝ))
        have hsin_eq_cos : Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) = Real.cos θ' := by
          have harg : Real.pi * (k : ℝ) / (2 * (G_sin : ℝ)) = Real.pi / 2 - θ' := by
            simp only [θ', m]
            have hkm : ((G_sin - k : ℕ) : ℝ) = (G_sin : ℝ) - (k : ℝ) := Nat.cast_sub hklt.le
            have hGne : (G_sin : ℝ) ≠ 0 := by norm_num [G_sin]
            rw [hkm]; field_simp [hGne]; ring
          rw [harg, Real.sin_pi_div_two_sub]
        rw [hsin_eq_cos]
        have ht_lo_le : (t_lo : ℝ) / (D_t : ℝ) ≤ θ' := by
          have h1 := nat_div_le_real (PI_LO10 * m) (2 * G_sin) h2G
          have h2 := pi_lo10_lt.le
          have hm0R : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have h2GR : (0 : ℝ) < (2 * (G_sin : ℝ)) := by norm_num [G_sin]
          calc (t_lo : ℝ) / (D_t : ℝ)
              ≤ ((PI_LO10 * m : ℕ) / ((2 * G_sin : ℕ) : ℝ)) / (D_t : ℝ) :=
                div_le_div_of_nonneg_right h1 hDtR.le
            _ = ((PI_LO10 : ℝ) / (D_t : ℝ)) * (m : ℝ) / (2 * (G_sin : ℝ)) := by push_cast; ring
            _ ≤ Real.pi * (m : ℝ) / (2 * (G_sin : ℝ)) := by
                apply div_le_div_of_nonneg_right _ h2GR.le
                exact mul_le_mul_of_nonneg_right h2 hm0R
        have hθ_le_hi : θ' ≤ (t_hi : ℝ) / (D_t : ℝ) := by
          have h1 : ((PI_HI10 * m : ℕ) : ℝ) / ((2 * G_sin : ℕ) : ℝ) ≤ (t_hi : ℝ) := by
            have h := real_le_nat_ceil (PI_HI10 * m) (2 * G_sin) h2G
            have heq : PI_HI10 * m + (2 * G_sin - 1) = PI_HI10 * m + 2 * G_sin - 1 := by
              have : 1 ≤ 2 * G_sin := by norm_num [G_sin]
              omega
            simpa only [t_hi, heq] using h
          have h2 := pi_lt_hi10.le
          have hm0R : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have h2GR : (0 : ℝ) < (2 * (G_sin : ℝ)) := by norm_num [G_sin]
          calc θ' = Real.pi * (m : ℝ) / (2 * (G_sin : ℝ)) := rfl
            _ ≤ ((PI_HI10 : ℝ) / (D_t : ℝ)) * (m : ℝ) / (2 * (G_sin : ℝ)) := by
                apply div_le_div_of_nonneg_right _ h2GR.le
                exact mul_le_mul_of_nonneg_right h2 hm0R
            _ = (((PI_HI10 * m : ℕ) : ℝ) / ((2 * G_sin : ℕ) : ℝ)) / (D_t : ℝ) := by push_cast; ring
            _ ≤ (t_hi : ℝ) / (D_t : ℝ) := div_le_div_of_nonneg_right h1 hDtR.le
        have ht_hi_le_pi : (t_hi : ℝ) / (D_t : ℝ) ≤ Real.pi := by
          have hthi_nat : t_hi ≤ (PI_HI10 * 512 + 2 * G_sin - 1) / (2 * G_sin) := by
            apply Nat.div_le_div_right
            have := Nat.mul_le_mul_left PI_HI10 hm_le
            omega
          have hthi_num : (t_hi : ℝ) ≤ 7853981635 := by
            have : (PI_HI10 * 512 + 2 * G_sin - 1) / (2 * G_sin) ≤ 7853981635 := by
              norm_num [PI_HI10, G_sin]
            exact_mod_cast le_trans hthi_nat this
          have hpi := pi_lo10_lt
          norm_num [PI_LO10, D_t] at hpi ⊢
          linarith
        have hcos_anti_lo : Real.cos ((t_hi : ℝ) / (D_t : ℝ)) ≤ Real.cos θ' :=
          Real.cos_le_cos_of_nonneg_of_le_pi (le_trans (div_nonneg (Nat.cast_nonneg t_lo) hDtR.le) ht_lo_le)
            ht_hi_le_pi hθ_le_hi
        have hcos_anti_hi : Real.cos θ' ≤ Real.cos ((t_lo : ℝ) / (D_t : ℝ)) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg (Nat.cast_nonneg t_lo) hDtR.le)
            (le_trans hθ_le_hi ht_hi_le_pi) ht_lo_le
        constructor
        · -- lower bound via cos_ge_T10 at t_hi
          set x := (t_hi : ℝ) / (D_t : ℝ)
          have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg t_hi) hDtR.le
          have hT := cos_ge_T10 x hx0
          have hp4 := powLo_sound hDt_pos x (le_refl x) 4
          have hp8 := powLo_sound hDt_pos x (le_refl x) 8
          have hp2 := powHi_sound hDt_pos x hx0 (le_refl x) 2
          have hp6 := powHi_sound hDt_pos x hx0 (le_refl x) 6
          have hp10 := powHi_sound hDt_pos x hx0 (le_refl x) 10
          have hloR : ((s_val * 100 : ℕ) : ℝ) +
              (((powHi t_hi D_t 2 + 1) / 2 : ℕ) : ℝ) +
              (((powHi t_hi D_t 6 + 719) / 720 : ℕ) : ℝ) +
              (((powHi t_hi D_t 10 + 3628799) / 3628800 : ℕ) : ℝ) ≤
              (D_t : ℝ) + ((powLo t_hi D_t 4 / 24 : ℕ) : ℝ) +
              ((powLo t_hi D_t 8 / 40320 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : s_val * 100 + (powHi t_hi D_t 2 + 1) / 2 +
              (powHi t_hi D_t 6 + 719) / 720 + (powHi t_hi D_t 10 + 3628799) / 3628800 ≤
              D_t + powLo t_hi D_t 4 / 24 + powLo t_hi D_t 8 / 40320)
          have hd4 := nat_div_le_real (powLo t_hi D_t 4) 24 (by norm_num)
          have hd8 := nat_div_le_real (powLo t_hi D_t 8) 40320 (by norm_num)
          have hc2 := real_le_nat_ceil (powHi t_hi D_t 2) 2 (by norm_num)
          have hc6 := real_le_nat_ceil (powHi t_hi D_t 6) 720 (by norm_num)
          have hc10 := real_le_nat_ceil (powHi t_hi D_t 10) 3628800 (by norm_num)
          have hscale : (s_val : ℝ) / (D_s : ℝ) = ((s_val * 100 : ℕ) : ℝ) / (D_t : ℝ) := by
            push_cast; norm_num [D_s, D_t]; ring
          rw [hscale]
          have hstep : ((s_val * 100 : ℕ) : ℝ) / (D_t : ℝ) ≤
              1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 := by
            have hDpos : (D_t : ℝ) = 10000000000 := by norm_num [D_t]
            rw [hDpos] at hp4 hp8 hp2 hp6 hp10 hloR ⊢
            norm_num at hd4 hd8 hc2 hc6 hc10
            linarith
          linarith
        · -- upper bound via cos_le_T12 at t_lo
          set x := (t_lo : ℝ) / (D_t : ℝ)
          have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg t_lo) hDtR.le
          have hT := cos_le_T12 x hx0
          have hp4 := powHi_sound hDt_pos x hx0 (le_refl x) 4
          have hp8 := powHi_sound hDt_pos x hx0 (le_refl x) 8
          have hp12 := powHi_sound hDt_pos x hx0 (le_refl x) 12
          have hp2 := powLo_sound hDt_pos x (le_refl x) 2
          have hp6 := powLo_sound hDt_pos x (le_refl x) 6
          have hp10 := powLo_sound hDt_pos x (le_refl x) 10
          have hhiR : (D_t : ℝ) +
              (((powHi t_lo D_t 4 + 23) / 24 : ℕ) : ℝ) +
              (((powHi t_lo D_t 8 + 40319) / 40320 : ℕ) : ℝ) +
              (((powHi t_lo D_t 12 + 479001599) / 479001600 : ℕ) : ℝ) ≤
              (((s_val + 2) * 100 : ℕ) : ℝ) +
              ((powLo t_lo D_t 2 / 2 : ℕ) : ℝ) +
              ((powLo t_lo D_t 6 / 720 : ℕ) : ℝ) +
              ((powLo t_lo D_t 10 / 3628800 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : D_t + (powHi t_lo D_t 4 + 23) / 24 +
              (powHi t_lo D_t 8 + 40319) / 40320 + (powHi t_lo D_t 12 + 479001599) / 479001600 ≤
              (s_val + 2) * 100 + powLo t_lo D_t 2 / 2 + powLo t_lo D_t 6 / 720 +
              powLo t_lo D_t 10 / 3628800)
          have hc4 := real_le_nat_ceil (powHi t_lo D_t 4) 24 (by norm_num)
          have hc8 := real_le_nat_ceil (powHi t_lo D_t 8) 40320 (by norm_num)
          have hc12 := real_le_nat_ceil (powHi t_lo D_t 12) 479001600 (by norm_num)
          have hd2 := nat_div_le_real (powLo t_lo D_t 2) 2 (by norm_num)
          have hd6 := nat_div_le_real (powLo t_lo D_t 6) 720 (by norm_num)
          have hd10 := nat_div_le_real (powLo t_lo D_t 10) 3628800 (by norm_num)
          have hscale : ((s_val : ℝ) + 2) / (D_s : ℝ) = (((s_val + 2) * 100 : ℕ) : ℝ) / (D_t : ℝ) := by
            push_cast; norm_num [D_s, D_t]; ring
          rw [hscale]
          have hstep : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
              x ^ 10 / 3628800 + x ^ 12 / 479001600 ≤
              (((s_val + 2) * 100 : ℕ) : ℝ) / (D_t : ℝ) := by
            have hDpos : (D_t : ℝ) = 10000000000 := by norm_num [D_t]
            rw [hDpos] at hp4 hp8 hp12 hp2 hp6 hp10 hhiR ⊢
            norm_num at hd2 hd6 hd10 hc4 hc8 hc12
            linarith
          linarith

/-! ## Section 6: `sinBoundsUnit` and `sincBounds` -/

def sinBoundsUnit (sinTab : BinTree ℕ) (num den : ℕ) : ℕ × ℕ :=
  let m0 := num % den
  let m := if 2 * m0 ≤ den then m0 else den - m0
  let pos := 2 * G_sin * m
  let k := pos / den
  let rem := pos % den
  if G_sin ≤ k then (D_s, D_s)
  else
    let s0 := sinTab.get k
    let s1 := sinTab.get (k + 1)
    if s0 ≤ s1 then
      let interp := s0 + ((s1 - s0) * rem) / den
      (interp, min D_s (interp + 33))
    else (0, D_s)

theorem abs_sin_pi_rat_reduce (num den : ℕ) (hden : 0 < den) :
    let m0 := num % den
    let m := if 2 * m0 ≤ den then m0 else den - m0
    |Real.sin (Real.pi * (num : ℝ) / (den : ℝ))| =
      Real.sin (Real.pi * (m : ℝ) / (den : ℝ)) := by
  intro m0 m
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hq : num = den * (num / den) + m0 := (Nat.div_add_mod num den).symm
  have harg : Real.pi * (num : ℝ) / (den : ℝ) =
      Real.pi * (m0 : ℝ) / (den : ℝ) + ((num / den : ℕ) : ℝ) * Real.pi := by
    have hqR : (num : ℝ) = (den : ℝ) * ((num / den : ℕ) : ℝ) + (m0 : ℝ) := by exact_mod_cast hq
    rw [hqR]; field_simp; ring
  rw [harg]
  have habs_shift : ∀ (z : ℕ) (y : ℝ), |Real.sin (y + (z : ℝ) * Real.pi)| = |Real.sin y| := by
    intro z y
    induction z with
    | zero => simp
    | succ n ih =>
      have : y + ((n + 1 : ℕ) : ℝ) * Real.pi = (y + (n : ℝ) * Real.pi) + Real.pi := by
        push_cast; ring
      rw [this, Real.sin_add_pi, abs_neg, ih]
  rw [habs_shift]
  have hm0_lt : m0 < den := Nat.mod_lt num hden
  have hm0_nn : 0 ≤ Real.sin (Real.pi * (m0 : ℝ) / (den : ℝ)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)) hdenR.le
    · rw [div_le_iff₀ hdenR]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm0_lt.le) Real.pi_pos.le
  rw [abs_of_nonneg hm0_nn]
  simp only [m]
  split_ifs with hle
  · rfl
  · have hsub : ((den - m0 : ℕ) : ℝ) = (den : ℝ) - (m0 : ℝ) := Nat.cast_sub hm0_lt.le
    have hpi : Real.pi * ((den - m0 : ℕ) : ℝ) / (den : ℝ) =
        Real.pi - Real.pi * (m0 : ℝ) / (den : ℝ) := by
      rw [hsub]; field_simp
    rw [hpi, Real.sin_pi_sub]

private theorem sinBoundsUnit_err_bound :
    (Real.pi / (2 * (G_sin : ℝ))) ^ 2 / 8 ≤ (30 : ℝ) / (D_s : ℝ) := by
  have hpi := pi_lt_hi8
  norm_num [G_sin, D_s, PI_HI8] at hpi ⊢
  nlinarith [Real.pi_pos]

theorem sinBoundsUnit_sound {sinTab : BinTree ℕ}
    (hTab : ∀ k ≤ G_sin,
      (sinTab.get k : ℝ) / (D_s : ℝ) ≤ Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ∧
      Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ≤ ((sinTab.get k : ℝ) + 2) / (D_s : ℝ))
    (num den : ℕ) (hden : 0 < den) :
    let res := sinBoundsUnit sinTab num den
    (res.1 : ℝ) / (D_s : ℝ) ≤ |Real.sin (Real.pi * (num : ℝ) / (den : ℝ))| ∧
    |Real.sin (Real.pi * (num : ℝ) / (den : ℝ))| ≤ (res.2 : ℝ) / (D_s : ℝ) := by
  have hred := abs_sin_pi_rat_reduce num den hden
  dsimp only at hred
  rw [hred]
  unfold sinBoundsUnit; dsimp only
  set m0 := num % den
  set m := if 2 * m0 ≤ den then m0 else den - m0
  have hm_le : 2 * m ≤ den := by
    have hm0_lt : m0 < den := Nat.mod_lt num hden
    simp only [m]; split_ifs <;> omega
  set pos := 2 * G_sin * m
  set k := pos / den
  set rem := pos % den
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hDsR : (0 : ℝ) < (D_s : ℝ) := by norm_num [D_s]
  have hpos_le : pos ≤ G_sin * den := by
    simp only [pos]; nlinarith
  have hk_le : k ≤ G_sin := by
    exact Nat.div_le_of_le_mul (by linarith)
  by_cases hkG : G_sin ≤ k
  · simp only [hkG, ↓reduceIte]
    have hk_eq : k = G_sin := by omega
    have hpos_ge : G_sin * den ≤ pos := by
      have h2 : den * k ≤ pos := Nat.mul_div_le pos den
      rw [hk_eq] at h2
      linarith
    have h2m_eq : 2 * m = den := by
      have hGpos : 0 < G_sin := by norm_num [G_sin]
      simp only [pos] at hpos_ge
      nlinarith
    have harg : Real.pi * (m : ℝ) / (den : ℝ) = Real.pi / 2 := by
      have hm_ne : (m : ℝ) ≠ 0 := by
        have : 0 < m := by omega
        exact Nat.cast_ne_zero.mpr (by omega)
      have : (2 : ℝ) * (m : ℝ) = (den : ℝ) := by exact_mod_cast h2m_eq
      rw [← this]; field_simp [hm_ne]
    rw [harg, Real.sin_pi_div_two]
    norm_num [D_s]
  · simp only [hkG, ↓reduceIte]
    have hk_lt : k < G_sin := by omega
    have hTab0 := hTab k hk_lt.le
    have hTab1 := hTab (k + 1) hk_lt
    set s0 := sinTab.get k
    set s1 := sinTab.get (k + 1)
    set a := Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))
    set b := Real.pi * ((k + 1 : ℕ) : ℝ) / (2 * (G_sin : ℝ))
    set θ := Real.pi * (m : ℝ) / (den : ℝ)
    have ha0 : 0 ≤ a := by positivity
    have hab : a < b := by
      simp only [a, b]
      apply div_lt_div_of_pos_right _ (by norm_num [G_sin])
      have : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
      exact mul_lt_mul_of_pos_left this Real.pi_pos
    have hb_le : b ≤ Real.pi / 2 := by
      simp only [b]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (G_sin : ℝ) := by exact_mod_cast hk_lt
      have hG : (0 : ℝ) < (G_sin : ℝ) := by norm_num [G_sin]
      calc Real.pi * ((k + 1 : ℕ) : ℝ) / (2 * (G_sin : ℝ))
          ≤ Real.pi * (G_sin : ℝ) / (2 * (G_sin : ℝ)) := by
            apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk1 Real.pi_pos.le) (by positivity)
        _ = Real.pi / 2 := by field_simp
    have hpos_eq : (den : ℝ) * (k : ℝ) + (rem : ℝ) = 2 * (G_sin : ℝ) * (m : ℝ) := by
      have : den * k + rem = pos := Nat.div_add_mod pos den
      exact_mod_cast this
    have hrem_lt : (rem : ℝ) < (den : ℝ) := by exact_mod_cast Nat.mod_lt pos hden
    have hθa : a ≤ θ := by
      simp only [a, θ]
      rw [div_le_div_iff₀ (by norm_num [G_sin]) hdenR]
      have : (k : ℝ) * (den : ℝ) ≤ 2 * (G_sin : ℝ) * (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) rem]
      nlinarith [Real.pi_pos]
    have hθb : θ ≤ b := by
      simp only [b, θ]
      rw [div_le_div_iff₀ hdenR (by norm_num [G_sin])]
      have : 2 * (G_sin : ℝ) * (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (den : ℝ) := by push_cast; linarith
      nlinarith [Real.pi_pos]
    have hsec_lo := sin_secant_ge ha0 hab hb_le hθa hθb
    have hsec_hi := sin_secant_le hab hθa hθb
    have hba_eq : b - a = Real.pi / (2 * (G_sin : ℝ)) := by
      simp only [a, b]; push_cast; ring
    have hθ_sub_a : (θ - a) / (b - a) = (rem : ℝ) / (den : ℝ) := by
      rw [hba_eq]
      have hGpos : (0 : ℝ) < (G_sin : ℝ) := by norm_num [G_sin]
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      simp only [a, θ]
      field_simp
      nlinarith [hpos_eq]
    have hb_sub_θ : (b - θ) / (b - a) = ((den : ℝ) - (rem : ℝ)) / (den : ℝ) := by
      have hsum : (b - θ) / (b - a) + (θ - a) / (b - a) = 1 := by
        have hne := (sub_pos.mpr hab).ne'
        field_simp; ring
      rw [hθ_sub_a] at hsum
      have : 1 - (rem : ℝ) / (den : ℝ) = ((den : ℝ) - (rem : ℝ)) / (den : ℝ) := by
        field_simp
      linarith
    have hsec_rew : ((b - θ) * Real.sin a + (θ - a) * Real.sin b) / (b - a) =
        (((den : ℝ) - (rem : ℝ)) / (den : ℝ)) * Real.sin a + ((rem : ℝ) / (den : ℝ)) * Real.sin b := by
      rw [← hb_sub_θ, ← hθ_sub_a]; ring
    rw [hsec_rew] at hsec_lo hsec_hi
    have hrem_nn : 0 ≤ (rem : ℝ) / (den : ℝ) := div_nonneg (Nat.cast_nonneg _) hdenR.le
    have h1rem_nn : 0 ≤ ((den : ℝ) - (rem : ℝ)) / (den : ℝ) :=
      div_nonneg (by linarith) hdenR.le
    split_ifs with hs01
    · dsimp only
      set interp := s0 + ((s1 - s0) * rem) / den
      have hsubR : ((s1 - s0 : ℕ) : ℝ) = (s1 : ℝ) - (s0 : ℝ) := Nat.cast_sub hs01
      have hdiv_le := nat_div_le_real ((s1 - s0) * rem) den hden
      have hdiv_ge : (((s1 - s0) * rem : ℕ) : ℝ) / (den : ℝ) - 1 ≤
          ((((s1 - s0) * rem) / den : ℕ) : ℝ) := by
        have hnat := Nat.div_add_mod ((s1 - s0) * rem) den
        have hmod := Nat.mod_lt ((s1 - s0) * rem) hden
        have hR : ((den : ℝ) * ((((s1 - s0) * rem) / den : ℕ) : ℝ) +
            ((((s1 - s0) * rem) % den : ℕ) : ℝ)) = (((s1 - s0) * rem : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have hmodR : ((((s1 - s0) * rem) % den : ℕ) : ℝ) < (den : ℝ) := by exact_mod_cast hmod
        rw [sub_le_iff_le_add]
        rw [div_le_iff₀ hdenR]
        nlinarith
      constructor
      · -- lower bound: interp / D_s <= sin θ
        have hinterp_le : (interp : ℝ) / (D_s : ℝ) ≤
            (((den : ℝ) - (rem : ℝ)) / (den : ℝ)) * ((s0 : ℝ) / (D_s : ℝ)) +
            ((rem : ℝ) / (den : ℝ)) * ((s1 : ℝ) / (D_s : ℝ)) := by
          have h1 : (interp : ℝ) ≤ (s0 : ℝ) + ((s1 : ℝ) - (s0 : ℝ)) * (rem : ℝ) / (den : ℝ) := by
            simp only [interp]; push_cast
            have h2 : ((((s1 - s0) * rem : ℕ) : ℝ)) / (den : ℝ) =
                ((s1 : ℝ) - (s0 : ℝ)) * (rem : ℝ) / (den : ℝ) := by
              push_cast; rw [hsubR]
            linarith
          have h2 : (((den : ℝ) - (rem : ℝ)) / (den : ℝ)) * ((s0 : ℝ) / (D_s : ℝ)) +
              ((rem : ℝ) / (den : ℝ)) * ((s1 : ℝ) / (D_s : ℝ)) =
              ((s0 : ℝ) + ((s1 : ℝ) - (s0 : ℝ)) * (rem : ℝ) / (den : ℝ)) / (D_s : ℝ) := by
            field_simp; ring
          rw [h2]
          exact div_le_div_of_nonneg_right h1 hDsR.le
        have hcomb_le :
            (((den : ℝ) - (rem : ℝ)) / (den : ℝ)) * ((s0 : ℝ) / (D_s : ℝ)) +
            ((rem : ℝ) / (den : ℝ)) * ((s1 : ℝ) / (D_s : ℝ)) ≤
            (((den : ℝ) - (rem : ℝ)) / (den : ℝ)) * Real.sin a +
            ((rem : ℝ) / (den : ℝ)) * Real.sin b :=
          add_le_add (mul_le_mul_of_nonneg_left hTab0.1 h1rem_nn)
            (mul_le_mul_of_nonneg_left hTab1.1 hrem_nn)
        linarith
      · -- upper bound: sin θ <= min D_s (interp + 33) / D_s
        have hrem_bound : (b - a) ^ 2 / 8 ≤ (30 : ℝ) / (D_s : ℝ) := by
          rw [hba_eq]; exact sinBoundsUnit_err_bound
        have hsec_upper :
            (((den : ℝ) - (rem : ℝ)) / (den : ℝ)) * Real.sin a +
            ((rem : ℝ) / (den : ℝ)) * Real.sin b ≤
            ((interp : ℝ) + 3) / (D_s : ℝ) := by
          have h1 : (((den : ℝ) - (rem : ℝ)) / (den : ℝ)) * Real.sin a +
              ((rem : ℝ) / (den : ℝ)) * Real.sin b ≤
              (((den : ℝ) - (rem : ℝ)) / (den : ℝ)) * (((s0 : ℝ) + 2) / (D_s : ℝ)) +
              ((rem : ℝ) / (den : ℝ)) * (((s1 : ℝ) + 2) / (D_s : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hTab0.2 h1rem_nn)
              (mul_le_mul_of_nonneg_left hTab1.2 hrem_nn)
          have h2 : (((den : ℝ) - (rem : ℝ)) / (den : ℝ)) * (((s0 : ℝ) + 2) / (D_s : ℝ)) +
              ((rem : ℝ) / (den : ℝ)) * (((s1 : ℝ) + 2) / (D_s : ℝ)) =
              ((s0 : ℝ) + ((s1 : ℝ) - (s0 : ℝ)) * (rem : ℝ) / (den : ℝ) + 2) / (D_s : ℝ) := by
            field_simp; ring
          have h3 : (s0 : ℝ) + ((s1 : ℝ) - (s0 : ℝ)) * (rem : ℝ) / (den : ℝ) + 2 ≤
              (interp : ℝ) + 3 := by
            simp only [interp]; push_cast
            have h4 : ((((s1 - s0) * rem : ℕ) : ℝ)) / (den : ℝ) =
                ((s1 : ℝ) - (s0 : ℝ)) * (rem : ℝ) / (den : ℝ) := by
              push_cast; rw [hsubR]
            linarith
          calc (((den : ℝ) - (rem : ℝ)) / (den : ℝ)) * Real.sin a +
              ((rem : ℝ) / (den : ℝ)) * Real.sin b
              ≤ ((s0 : ℝ) + ((s1 : ℝ) - (s0 : ℝ)) * (rem : ℝ) / (den : ℝ) + 2) / (D_s : ℝ) := by
                linarith
            _ ≤ ((interp : ℝ) + 3) / (D_s : ℝ) := div_le_div_of_nonneg_right h3 hDsR.le
        have hsin_le_interp : Real.sin θ ≤ ((interp : ℝ) + 33) / (D_s : ℝ) := by
          have : ((interp : ℝ) + 3) / (D_s : ℝ) + (30 : ℝ) / (D_s : ℝ) =
              ((interp : ℝ) + 33) / (D_s : ℝ) := by ring
          linarith
        have hsin_le_one : Real.sin θ ≤ (D_s : ℝ) / (D_s : ℝ) := by
          rw [div_self hDsR.ne']; exact Real.sin_le_one θ
        rcases le_total D_s (interp + 33) with hle | hle
        · rw [Nat.min_eq_left hle]; exact hsin_le_one
        · rw [Nat.min_eq_right hle, Nat.cast_add, Nat.cast_ofNat]; exact hsin_le_interp
    · dsimp only
      constructor
      · simp only [Nat.cast_zero, zero_div]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (le_trans ha0 hθa)
          (le_trans (le_trans hθb hb_le) (half_le_self Real.pi_pos.le))
      · rw [div_self hDsR.ne']
        exact Real.sin_le_one θ



/-! ## Section 7: Small-Angle `sincBounds` -/

def sincBounds (num den : ℕ) : ℕ × ℕ :=
  let t_lo := (PI_LO8 * num) / den
  let t_hi := (PI_HI8 * num + den - 1) / den
  let u2_hi := (t_hi * t_hi + D_s - 1) / D_s
  let u2_lo := (t_lo * t_lo) / D_s
  let u4_hi := (u2_hi * u2_hi + D_s - 1) / D_s
  let u4_lo := (u2_lo * u2_lo) / D_s
  let u6_hi := (u4_hi * u2_hi + D_s - 1) / D_s
  let lo_pos := D_s + u4_lo / 120
  let lo_neg := (u2_hi + 5) / 6 + (u6_hi + 5039) / 5040
  let lo := if lo_neg ≤ lo_pos then lo_pos - lo_neg else 0
  let hi_pos := D_s + (u4_hi + 119) / 120
  let hi_neg := u2_lo / 6
  let hi := if hi_neg ≤ hi_pos then min D_s (hi_pos - hi_neg) else 0
  (lo, hi)

theorem sincBounds_sound {num den : ℕ} (hden : 0 < den) (hnum : 0 < num)
    (hsmall : 4 * num ≤ den) :
    let res := sincBounds num den
    let θ := Real.pi * (num : ℝ) / (den : ℝ)
    (res.1 : ℝ) / (D_s : ℝ) ≤ Real.sin θ / θ ∧
    Real.sin θ / θ ≤ (res.2 : ℝ) / (D_s : ℝ) := by
  intro res θ
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hnumR : (0 : ℝ) < (num : ℝ) := Nat.cast_pos.mpr hnum
  have hDs_pos : 0 < D_s := by norm_num [D_s]
  have hDsR : (0 : ℝ) < (D_s : ℝ) := by norm_num [D_s]
  have hθ_pos : 0 < θ := by positivity
  have hθ_le_pi4 : θ ≤ Real.pi / 4 := by
    simp only [θ]
    rw [div_le_div_iff₀ hdenR (by norm_num)]
    have h4 : (4 : ℝ) * (num : ℝ) ≤ (den : ℝ) := by exact_mod_cast hsmall
    nlinarith [Real.pi_pos]
  have hθ_le_pi : θ ≤ Real.pi := by linarith [Real.pi_pos]
  have hsin_nn : 0 ≤ Real.sin θ / θ :=
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ_pos.le hθ_le_pi) hθ_pos.le
  have hsin_le_one : Real.sin θ / θ ≤ 1 := by
    rw [div_le_one hθ_pos]; exact sin_le_T1 θ hθ_pos.le
  set t_lo := (PI_LO8 * num) / den
  set t_hi := (PI_HI8 * num + den - 1) / den
  have ht_lo_le : (t_lo : ℝ) / (D_s : ℝ) ≤ θ := by
    have h1 := nat_div_le_real (PI_LO8 * num) den hden
    have h2 := pi_lo8_lt.le
    calc (t_lo : ℝ) / (D_s : ℝ)
        ≤ (((PI_LO8 * num : ℕ) : ℝ) / (den : ℝ)) / (D_s : ℝ) :=
          div_le_div_of_nonneg_right h1 hDsR.le
      _ = ((PI_LO8 : ℝ) / (D_s : ℝ)) * (num : ℝ) / (den : ℝ) := by push_cast; ring
      _ ≤ Real.pi * (num : ℝ) / (den : ℝ) := by
          apply div_le_div_of_nonneg_right _ hdenR.le
          exact mul_le_mul_of_nonneg_right h2 hnumR.le
  have hθ_le_hi : θ ≤ (t_hi : ℝ) / (D_s : ℝ) := by
    have h1 : ((PI_HI8 * num : ℕ) : ℝ) / (den : ℝ) ≤ (t_hi : ℝ) := by
      have h := real_le_nat_ceil (PI_HI8 * num) den hden
      have heq : PI_HI8 * num + (den - 1) = PI_HI8 * num + den - 1 := by omega
      simpa only [t_hi, heq] using h
    have h2 := pi_lt_hi8.le
    calc θ = Real.pi * (num : ℝ) / (den : ℝ) := rfl
      _ ≤ ((PI_HI8 : ℝ) / (D_s : ℝ)) * (num : ℝ) / (den : ℝ) := by
          apply div_le_div_of_nonneg_right _ hdenR.le
          exact mul_le_mul_of_nonneg_right h2 hnumR.le
      _ = (((PI_HI8 * num : ℕ) : ℝ) / (den : ℝ)) / (D_s : ℝ) := by push_cast; ring
      _ ≤ (t_hi : ℝ) / (D_s : ℝ) := div_le_div_of_nonneg_right h1 hDsR.le
  set u2_hi := (t_hi * t_hi + D_s - 1) / D_s
  set u2_lo := (t_lo * t_lo) / D_s
  set u4_hi := (u2_hi * u2_hi + D_s - 1) / D_s
  set u4_lo := (u2_lo * u2_lo) / D_s
  set u6_hi := (u4_hi * u2_hi + D_s - 1) / D_s
  have hceil_Ds : ∀ a : ℕ, (a : ℝ) / (D_s : ℝ) ≤ (((a + D_s - 1) / D_s : ℕ) : ℝ) := by
    intro a
    have h := real_le_nat_ceil a D_s hDs_pos
    have heq : a + (D_s - 1) = a + D_s - 1 := by omega
    simpa only [heq] using h
  have hdiv_Ds : ∀ a : ℕ, ((a / D_s : ℕ) : ℝ) ≤ (a : ℝ) / (D_s : ℝ) :=
    fun a => nat_div_le_real a D_s hDs_pos
  have hu2_lo : (u2_lo : ℝ) / (D_s : ℝ) ≤ θ ^ 2 := by
    have h1 : (u2_lo : ℝ) / (D_s : ℝ) ≤ ((t_lo : ℝ) / (D_s : ℝ)) ^ 2 := by
      rw [div_le_iff₀ hDsR]
      calc (u2_lo : ℝ) ≤ ((t_lo * t_lo : ℕ) : ℝ) / (D_s : ℝ) := hdiv_Ds _
        _ = ((t_lo : ℝ) / (D_s : ℝ)) ^ 2 * (D_s : ℝ) := by push_cast; field_simp
    have hnn : 0 ≤ (t_lo : ℝ) / (D_s : ℝ) := div_nonneg (Nat.cast_nonneg _) hDsR.le
    nlinarith
  have hu2_hi : θ ^ 2 ≤ (u2_hi : ℝ) / (D_s : ℝ) := by
    have h1 : ((t_hi : ℝ) / (D_s : ℝ)) ^ 2 ≤ (u2_hi : ℝ) / (D_s : ℝ) := by
      rw [le_div_iff₀ hDsR]
      calc ((t_hi : ℝ) / (D_s : ℝ)) ^ 2 * (D_s : ℝ)
          = ((t_hi * t_hi : ℕ) : ℝ) / (D_s : ℝ) := by push_cast; field_simp
        _ ≤ (u2_hi : ℝ) := hceil_Ds _
    nlinarith
  have hu4_lo : (u4_lo : ℝ) / (D_s : ℝ) ≤ θ ^ 4 := by
    have h1 : (u4_lo : ℝ) / (D_s : ℝ) ≤ ((u2_lo : ℝ) / (D_s : ℝ)) ^ 2 := by
      rw [div_le_iff₀ hDsR]
      calc (u4_lo : ℝ) ≤ ((u2_lo * u2_lo : ℕ) : ℝ) / (D_s : ℝ) := hdiv_Ds _
        _ = ((u2_lo : ℝ) / (D_s : ℝ)) ^ 2 * (D_s : ℝ) := by push_cast; field_simp
    have hnn : 0 ≤ (u2_lo : ℝ) / (D_s : ℝ) := div_nonneg (Nat.cast_nonneg _) hDsR.le
    have hsq : ((u2_lo : ℝ) / (D_s : ℝ)) ^ 2 ≤ (θ ^ 2) ^ 2 := by nlinarith
    have h4 : (θ ^ 2) ^ 2 = θ ^ 4 := by ring
    linarith
  have hu4_hi : θ ^ 4 ≤ (u4_hi : ℝ) / (D_s : ℝ) := by
    have h1 : ((u2_hi : ℝ) / (D_s : ℝ)) ^ 2 ≤ (u4_hi : ℝ) / (D_s : ℝ) := by
      rw [le_div_iff₀ hDsR]
      calc ((u2_hi : ℝ) / (D_s : ℝ)) ^ 2 * (D_s : ℝ)
          = ((u2_hi * u2_hi : ℕ) : ℝ) / (D_s : ℝ) := by push_cast; field_simp
        _ ≤ (u4_hi : ℝ) := hceil_Ds _
    have hsq : (θ ^ 2) ^ 2 ≤ ((u2_hi : ℝ) / (D_s : ℝ)) ^ 2 := by nlinarith [sq_nonneg θ]
    have h4 : (θ ^ 2) ^ 2 = θ ^ 4 := by ring
    linarith
  have hu6_hi : θ ^ 6 ≤ (u6_hi : ℝ) / (D_s : ℝ) := by
    have h1 : ((u4_hi : ℝ) / (D_s : ℝ)) * ((u2_hi : ℝ) / (D_s : ℝ)) ≤ (u6_hi : ℝ) / (D_s : ℝ) := by
      rw [le_div_iff₀ hDsR]
      calc ((u4_hi : ℝ) / (D_s : ℝ)) * ((u2_hi : ℝ) / (D_s : ℝ)) * (D_s : ℝ)
          = ((u4_hi * u2_hi : ℕ) : ℝ) / (D_s : ℝ) := by push_cast; field_simp
        _ ≤ (u6_hi : ℝ) := hceil_Ds _
    have hmul : θ ^ 4 * θ ^ 2 ≤ ((u4_hi : ℝ) / (D_s : ℝ)) * ((u2_hi : ℝ) / (D_s : ℝ)) :=
      mul_le_mul hu4_hi hu2_hi (sq_nonneg θ) (div_nonneg (Nat.cast_nonneg _) hDsR.le)
    have h6 : θ ^ 4 * θ ^ 2 = θ ^ 6 := by ring
    linarith
  have hsinc_lo : 1 - θ ^ 2 / 6 + θ ^ 4 / 120 - θ ^ 6 / 5040 ≤ Real.sin θ / θ := by
    rw [le_div_iff₀ hθ_pos]
    have hT := sin_ge_T7 θ hθ_pos.le
    have : (1 - θ ^ 2 / 6 + θ ^ 4 / 120 - θ ^ 6 / 5040) * θ =
        θ - θ ^ 3 / 6 + θ ^ 5 / 120 - θ ^ 7 / 5040 := by ring
    linarith
  have hsinc_hi : Real.sin θ / θ ≤ 1 - θ ^ 2 / 6 + θ ^ 4 / 120 := by
    rw [div_le_iff₀ hθ_pos]
    have hT := sin_le_T5 θ hθ_pos.le
    have : (1 - θ ^ 2 / 6 + θ ^ 4 / 120) * θ = θ - θ ^ 3 / 6 + θ ^ 5 / 120 := by ring
    linarith
  dsimp only [res, sincBounds]
  constructor
  · split_ifs with hle
    · rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_add]
      have hd120 := nat_div_le_real u4_lo 120 (by norm_num)
      have hc6 := real_le_nat_ceil u2_hi 6 (by norm_num)
      have hc5040 := real_le_nat_ceil u6_hi 5040 (by norm_num)
      have hD : (D_s : ℝ) = 100000000 := by norm_num [D_s]
      rw [hD] at hu4_lo hu2_hi hu6_hi ⊢
      norm_num at hd120 hc6 hc5040
      linarith
    · simp only [Nat.cast_zero, zero_div]; exact hsin_nn
  · split_ifs with hle
    · rcases le_total D_s (D_s + (u4_hi + 119) / 120 - u2_lo / 6) with hm | hm
      · rw [Nat.min_eq_left hm, div_self hDsR.ne']; exact hsin_le_one
      · rw [Nat.min_eq_right hm, Nat.cast_sub hle, Nat.cast_add]
        have hc120 := real_le_nat_ceil u4_hi 120 (by norm_num)
        have hd6 := nat_div_le_real u2_lo 6 (by norm_num)
        have hD : (D_s : ℝ) = 100000000 := by norm_num [D_s]
        rw [hD] at hu4_hi hu2_lo ⊢
        norm_num at hc120 hd6
        linarith
    · exfalso
      have htlo_lt : t_lo < D_s := by
        have h1 : PI_LO8 * num ≤ PI_LO8 * (den / 4 + 1) := by
          apply Nat.mul_le_mul_left; omega
        have h2 : t_lo ≤ PI_LO8 / 4 + 1 := by
          have : 4 * (PI_LO8 * num) ≤ PI_LO8 * den := by
            have := Nat.mul_le_mul_left PI_LO8 hsmall; linarith
          have : 4 * t_lo ≤ PI_LO8 := by
            have hmul : den * t_lo ≤ PI_LO8 * num := Nat.mul_div_le (PI_LO8 * num) den
            exact Nat.le_of_mul_le_mul_left (by nlinarith : den * (4 * t_lo) ≤ den * PI_LO8) hden
          omega
        norm_num [PI_LO8, D_s] at h2 ⊢; omega
      have hu2_lt : u2_lo < D_s := by
        have : t_lo * t_lo < D_s * D_s := Nat.mul_lt_mul'' htlo_lt htlo_lt
        exact Nat.div_lt_of_lt_mul this
      exact hle (le_trans (Nat.div_le_self _ _) (le_trans hu2_lt.le (Nat.le_add_right _ _)))

/-! ## Section 8: Ruelle Kernel, Fejér Identity, Lipschitz Bound & Cell Envelope -/

noncomputable def ruelleW (b : ℕ) (x : ℝ) : ℝ :=
  (1 / (b : ℝ) ^ 2) *
    ((∑ d ∈ Finset.range b, Real.cos (2 * Real.pi * (d : ℝ) * x)) ^ 2 +
     (∑ d ∈ Finset.range b, Real.sin (2 * Real.pi * (d : ℝ) * x)) ^ 2)

noncomputable def ruelleWShift (b : ℕ) (γ : ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  ruelleW b ((t - (b : ℝ) * γ + (r : ℝ)) / (b : ℝ))

noncomputable def ruelleOp (b : ℕ) (w : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ r ∈ Finset.range b, w r t * f ((t + (r : ℝ)) / (b : ℝ))

theorem ruelleW_nonneg (b : ℕ) (x : ℝ) : 0 ≤ ruelleW b x := by
  unfold ruelleW
  positivity

theorem ruelleW_zero {b : ℕ} (hb : 0 < b) : ruelleW b 0 = 1 := by
  unfold ruelleW
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, zero_pow (by norm_num : 2 ≠ 0), add_zero]
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  field_simp [hbR]

theorem ruelleW_even (b : ℕ) (x : ℝ) : ruelleW b (-x) = ruelleW b x := by
  unfold ruelleW
  have hcos : ∑ d ∈ Finset.range b, Real.cos (2 * Real.pi * (d : ℝ) * (-x)) =
      ∑ d ∈ Finset.range b, Real.cos (2 * Real.pi * (d : ℝ) * x) := by
    apply Finset.sum_congr rfl; intro d _
    rw [mul_neg, Real.cos_neg]
  have hsin : ∑ d ∈ Finset.range b, Real.sin (2 * Real.pi * (d : ℝ) * (-x)) =
      -(∑ d ∈ Finset.range b, Real.sin (2 * Real.pi * (d : ℝ) * x)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro d _
    rw [mul_neg, Real.sin_neg]
  rw [hcos, hsin, neg_sq]

theorem ruelleW_periodic_int (b : ℕ) (x : ℝ) (k : ℤ) : ruelleW b (x + (k : ℝ)) = ruelleW b x := by
  unfold ruelleW
  have hcos : ∑ d ∈ Finset.range b, Real.cos (2 * Real.pi * (d : ℝ) * (x + (k : ℝ))) =
      ∑ d ∈ Finset.range b, Real.cos (2 * Real.pi * (d : ℝ) * x) := by
    apply Finset.sum_congr rfl; intro d _
    have : 2 * Real.pi * (d : ℝ) * (x + (k : ℝ)) =
        2 * Real.pi * (d : ℝ) * x + (((d : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have hsin : ∑ d ∈ Finset.range b, Real.sin (2 * Real.pi * (d : ℝ) * (x + (k : ℝ))) =
      ∑ d ∈ Finset.range b, Real.sin (2 * Real.pi * (d : ℝ) * x) := by
    apply Finset.sum_congr rfl; intro d _
    have : 2 * Real.pi * (d : ℝ) * (x + (k : ℝ)) =
        2 * Real.pi * (d : ℝ) * x + (((d : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [this, Real.sin_add_int_mul_two_pi]
  rw [hcos, hsin]

theorem ruelleW_eq_double_cos (b : ℕ) (x : ℝ) :
    ruelleW b x = (1 / (b : ℝ) ^ 2) *
      ∑ d1 ∈ Finset.range b, ∑ d2 ∈ Finset.range b,
        Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * x) := by
  unfold ruelleW
  congr 1
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro d1 _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro d2 _
  have : 2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * x =
      2 * Real.pi * (d1 : ℝ) * x - 2 * Real.pi * (d2 : ℝ) * x := by ring
  rw [this, Real.cos_sub]

theorem ruelleW_le_one {b : ℕ} (hb : 0 < b) (x : ℝ) : ruelleW b x ≤ 1 := by
  rw [ruelleW_eq_double_cos]
  have hsum : ∑ d1 ∈ Finset.range b, ∑ d2 ∈ Finset.range b,
      Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * x) ≤ (b : ℝ) ^ 2 := by
    calc ∑ d1 ∈ Finset.range b, ∑ d2 ∈ Finset.range b,
          Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * x)
        ≤ ∑ _d1 ∈ Finset.range b, ∑ _d2 ∈ Finset.range b, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro d1 _
          apply Finset.sum_le_sum; intro d2 _
          exact Real.cos_le_one _
      _ = (b : ℝ) ^ 2 := by simp [sq]
  have hb2 : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
  calc (1 / (b : ℝ) ^ 2) *
        ∑ d1 ∈ Finset.range b, ∑ d2 ∈ Finset.range b,
          Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * x)
      ≤ (1 / (b : ℝ) ^ 2) * (b : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := one_div_mul_cancel hb2.ne'

/-- Exact Fejér kernel identity:
    `b^2 * sin(π x)^2 * ruelleW b x = sin(π b x)^2`. -/
theorem fejer_sin_sq_identity (b : ℕ) (x : ℝ) :
    (b : ℝ) ^ 2 * Real.sin (Real.pi * x) ^ 2 * ruelleW b x =
      Real.sin (Real.pi * (b : ℝ) * x) ^ 2 := by
  by_cases hb0 : b = 0
  · subst hb0; simp [ruelleW]
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  unfold ruelleW
  have hcancel : (b : ℝ) ^ 2 * Real.sin (Real.pi * x) ^ 2 *
      ((1 / (b : ℝ) ^ 2) *
        ((∑ d ∈ Finset.range b, Real.cos (2 * Real.pi * (d : ℝ) * x)) ^ 2 +
         (∑ d ∈ Finset.range b, Real.sin (2 * Real.pi * (d : ℝ) * x)) ^ 2)) =
      Real.sin (Real.pi * x) ^ 2 *
        ((∑ d ∈ Finset.range b, Real.cos (2 * Real.pi * (d : ℝ) * x)) ^ 2 +
         (∑ d ∈ Finset.range b, Real.sin (2 * Real.pi * (d : ℝ) * x)) ^ 2) := by
    field_simp [hbR]
  rw [hcancel]
  let z : ℂ := Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))
  have hnorm_sum :
      Complex.normSq (∑ d ∈ Finset.range b, z ^ d) =
        (∑ d ∈ Finset.range b, Real.cos (2 * Real.pi * (d : ℝ) * x)) ^ 2 +
        (∑ d ∈ Finset.range b, Real.sin (2 * Real.pi * (d : ℝ) * x)) ^ 2 := by
    have hzpow : ∀ d : ℕ, z ^ d = Complex.exp (Complex.I * (2 * Real.pi * (d : ℝ) * x : ℝ)) := by
      intro d; simp only [z, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    have hre : (∑ d ∈ Finset.range b, z ^ d).re =
        ∑ d ∈ Finset.range b, Real.cos (2 * Real.pi * (d : ℝ) * x) := by
      rw [Complex.re_sum]
      apply Finset.sum_congr rfl; intro d _
      rw [hzpow d, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have him : (∑ d ∈ Finset.range b, z ^ d).im =
        ∑ d ∈ Finset.range b, Real.sin (2 * Real.pi * (d : ℝ) * x) := by
      rw [Complex.im_sum]
      apply Finset.sum_congr rfl; intro d _
      rw [hzpow d, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [Complex.normSq_apply, hre, him, sq, sq]
  have hnorm_diff : ∀ θ : ℝ,
      Complex.normSq (Complex.exp (Complex.I * (2 * θ : ℝ)) - 1) = 4 * Real.sin θ ^ 2 := by
    intro θ
    have hexp : Complex.exp (Complex.I * (2 * θ : ℝ)) =
        Complex.cos (2 * θ : ℝ) + Complex.sin (2 * θ : ℝ) * Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_mul_I]
    rw [hexp, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.one_im, add_zero, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    have h2 := Real.cos_two_mul' θ
    have h1 := Real.sin_sq_add_cos_sq θ
    have hpyth := Real.sin_sq_add_cos_sq (2 * θ)
    nlinarith
  have hgeom : (∑ d ∈ Finset.range b, z ^ d) * (z - 1) = z ^ b - 1 := geom_sum_mul z b
  have hnsq := congr_arg Complex.normSq hgeom
  rw [Complex.normSq_mul, hnorm_sum] at hnsq
  have hz1 : Complex.normSq (z - 1) = 4 * Real.sin (Real.pi * x) ^ 2 := by
    have : (2 * Real.pi * x : ℝ) = 2 * (Real.pi * x) := by ring
    simpa only [z, this] using hnorm_diff (Real.pi * x)
  have hzb : Complex.normSq (z ^ b - 1) = 4 * Real.sin (Real.pi * (b : ℝ) * x) ^ 2 := by
    have hpow : z ^ b = Complex.exp (Complex.I * (2 * (Real.pi * (b : ℝ) * x) : ℝ)) := by
      simp only [z, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hpow]; exact hnorm_diff (Real.pi * (b : ℝ) * x)
  rw [hz1, hzb] at hnsq
  linarith

/-- Sum of `|d1 - d2|` over `0 ≤ d1, d2 < b` equals `b * (b^2 - 1) / 3`. -/
private theorem sum_abs_sub_range (b : ℕ) :
    (∑ d1 ∈ Finset.range b, ∑ d2 ∈ Finset.range b, |(d1 : ℝ) - (d2 : ℝ)|) =
      (b : ℝ) * ((b : ℝ) ^ 2 - 1) / 3 := by
  induction b with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∀ d1 ∈ Finset.range n,
        (∑ d2 ∈ Finset.range (n + 1), |(d1 : ℝ) - (d2 : ℝ)|) =
          (∑ d2 ∈ Finset.range n, |(d1 : ℝ) - (d2 : ℝ)|) + ((n : ℝ) - (d1 : ℝ)) := by
      intro d1 hd1
      rw [Finset.sum_range_succ]
      congr 1
      have hle : (d1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hd1).le
      rw [abs_of_nonpos (by linarith)]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ih]
    have h2 : (∑ d2 ∈ Finset.range (n + 1), |((n : ℕ) : ℝ) - (d2 : ℝ)|) =
        ∑ d2 ∈ Finset.range n, ((n : ℝ) - (d2 : ℝ)) := by
      rw [Finset.sum_range_succ, sub_self, abs_zero, add_zero]
      apply Finset.sum_congr rfl; intro d2 hd2
      have hle : (d2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hd2).le
      exact abs_of_nonneg (by linarith)
    rw [h2]
    have hsum_lin : (∑ d ∈ Finset.range n, ((n : ℝ) - (d : ℝ))) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hnat : (∑ d ∈ Finset.range n, (d : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        have hR : (∑ d ∈ Finset.range n, (d : ℝ)) = ((n * (n - 1) / 2 : ℕ) : ℝ) := by
          have hcast : (∑ d ∈ Finset.range n, (d : ℝ)) = ((∑ d ∈ Finset.range n, d : ℕ) : ℝ) := by
            push_cast; rfl
          rw [hcast, Finset.sum_range_id]
        rw [hR]
        cases n with
        | zero => simp
        | succ m =>
          have heven : 2 ∣ (m + 1) * m := by
            rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
            · exact ⟨(m + 1) * k, by rw [hk]; ring⟩
            · exact ⟨(k + 1) * m, by rw [hk]; ring⟩
          have hmul : ((m + 1) * m / 2 : ℕ) * 2 = (m + 1) * m := Nat.div_mul_cancel heven
          have hmulR : (((m + 1) * m / 2 : ℕ) : ℝ) * 2 = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
            exact_mod_cast hmul
          simp only [Nat.add_sub_cancel]
          push_cast at hmulR ⊢
          linarith
      rw [hnat]; ring
    rw [hsum_lin]
    push_cast; ring

theorem ruelleW_lipschitz {b : ℕ} (hb : 0 < b) (x y : ℝ) :
    |ruelleW b x - ruelleW b y| ≤
      (2 * Real.pi * ((b : ℝ) ^ 2 - 1) / (3 * (b : ℝ))) * |x - y| := by
  rw [ruelleW_eq_double_cos, ruelleW_eq_double_cos, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ) ^ 2)]
  rw [← Finset.sum_sub_distrib]
  have htri : |∑ d1 ∈ Finset.range b,
      ((∑ d2 ∈ Finset.range b, Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * x)) -
       (∑ d2 ∈ Finset.range b, Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * y)))| ≤
      ∑ d1 ∈ Finset.range b, ∑ d2 ∈ Finset.range b,
        (2 * Real.pi * |(d1 : ℝ) - (d2 : ℝ)| * |x - y|) := by
    calc |∑ d1 ∈ Finset.range b,
            ((∑ d2 ∈ Finset.range b, Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * x)) -
             (∑ d2 ∈ Finset.range b, Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * y)))|
        ≤ ∑ d1 ∈ Finset.range b,
            |(∑ d2 ∈ Finset.range b, Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * x)) -
             (∑ d2 ∈ Finset.range b, Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * y))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d1 ∈ Finset.range b, ∑ d2 ∈ Finset.range b,
            (2 * Real.pi * |(d1 : ℝ) - (d2 : ℝ)| * |x - y|) := by
          apply Finset.sum_le_sum; intro d1 _
          rw [← Finset.sum_sub_distrib]
          calc |∑ d2 ∈ Finset.range b,
                  (Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * x) -
                   Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * y))|
              ≤ ∑ d2 ∈ Finset.range b,
                  |Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * x) -
                   Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * y)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ d2 ∈ Finset.range b, (2 * Real.pi * |(d1 : ℝ) - (d2 : ℝ)| * |x - y|) := by
                apply Finset.sum_le_sum; intro d2 _
                have hlip := Real.abs_cos_sub_cos_le
                  (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * x)
                  (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * y)
                have hfac : |2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * x -
                    2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * y| =
                    2 * Real.pi * |(d1 : ℝ) - (d2 : ℝ)| * |x - y| := by
                  rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
                linarith
  have hsum_eval : (∑ d1 ∈ Finset.range b, ∑ d2 ∈ Finset.range b,
      (2 * Real.pi * |(d1 : ℝ) - (d2 : ℝ)| * |x - y|)) =
      2 * Real.pi * |x - y| * ((b : ℝ) * ((b : ℝ) ^ 2 - 1) / 3) := by
    have hrew : ∀ d1 ∈ Finset.range b,
        (∑ d2 ∈ Finset.range b, (2 * Real.pi * |(d1 : ℝ) - (d2 : ℝ)| * |x - y|)) =
          (2 * Real.pi * |x - y|) * (∑ d2 ∈ Finset.range b, |(d1 : ℝ) - (d2 : ℝ)|) := by
      intro d1 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d2 _; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, sum_abs_sub_range]
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  calc (1 / (b : ℝ) ^ 2) * |∑ d1 ∈ Finset.range b,
        ((∑ d2 ∈ Finset.range b, Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * x)) -
         (∑ d2 ∈ Finset.range b, Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * y)))|
      ≤ (1 / (b : ℝ) ^ 2) * (2 * Real.pi * |x - y| * ((b : ℝ) * ((b : ℝ) ^ 2 - 1) / 3)) := by
        apply mul_le_mul_of_nonneg_left (le_trans htri (le_of_eq hsum_eval)) (by positivity)
    _ = (2 * Real.pi * ((b : ℝ) ^ 2 - 1) / (3 * (b : ℝ))) * |x - y| := by
        field_simp [hbR]

theorem ruelleWShift_lipschitz {b : ℕ} (hb : 0 < b) (γ : ℝ) (r : ℕ) (t1 t2 : ℝ) :
    |ruelleWShift b γ r t1 - ruelleWShift b γ r t2| ≤
      (2 * Real.pi * ((b : ℝ) ^ 2 - 1) / (3 * (b : ℝ) ^ 2)) * |t1 - t2| := by
  unfold ruelleWShift
  have h := ruelleW_lipschitz hb ((t1 - (b : ℝ) * γ + (r : ℝ)) / (b : ℝ))
    ((t2 - (b : ℝ) * γ + (r : ℝ)) / (b : ℝ))
  have hsub : |(t1 - (b : ℝ) * γ + (r : ℝ)) / (b : ℝ) -
      (t2 - (b : ℝ) * γ + (r : ℝ)) / (b : ℝ)| = |t1 - t2| / (b : ℝ) := by
    have : (t1 - (b : ℝ) * γ + (r : ℝ)) / (b : ℝ) -
        (t2 - (b : ℝ) * γ + (r : ℝ)) / (b : ℝ) = (t1 - t2) / (b : ℝ) := by ring
    rw [this, abs_div, abs_of_pos (Nat.cast_pos (α := ℝ).mpr hb)]
  rw [hsub] at h
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  calc |ruelleW b ((t1 - (b : ℝ) * γ + (r : ℝ)) / (b : ℝ)) -
        ruelleW b ((t2 - (b : ℝ) * γ + (r : ℝ)) / (b : ℝ))|
      ≤ 2 * Real.pi * ((b : ℝ) ^ 2 - 1) / (3 * (b : ℝ)) * (|t1 - t2| / (b : ℝ)) := h
    _ = (2 * Real.pi * ((b : ℝ) ^ 2 - 1) / (3 * (b : ℝ) ^ 2)) * |t1 - t2| := by
        field_simp [hbR]

/-- Discrete Parseval identity: `∑_{r < b} ruelleWShift b γ r t = 1`. -/
theorem sum_ruelleWShift_eq_one {b : ℕ} (hb : 0 < b) (γ t : ℝ) :
    ∑ r ∈ Finset.range b, ruelleWShift b γ r t = 1 := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  simp only [ruelleWShift, ruelleW_eq_double_cos, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ d1 ∈ Finset.range b,
      ∑ r ∈ Finset.range b, ∑ d2 ∈ Finset.range b,
        Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) * ((t - (b : ℝ) * γ + (r : ℝ)) / (b : ℝ))) =
      (b : ℝ) := by
    intro d1 hd1
    rw [Finset.sum_comm]
    have hdiag : ∀ d2 ∈ Finset.range b,
        ∑ r ∈ Finset.range b,
          Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) *
            ((t - (b : ℝ) * γ + (r : ℝ)) / (b : ℝ))) =
        if d2 = d1 then (b : ℝ) else 0 := by
      intro d2 hd2
      split_ifs with heq
      · subst heq
        simp [sub_self, Real.cos_zero]
      · -- Complex geometric sum of b-th roots of unity
        let k : ℤ := (d1 : ℤ) - (d2 : ℤ)
        let α : ℝ := 2 * Real.pi * (k : ℝ) * ((t - (b : ℝ) * γ) / (b : ℝ))
        let ω : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) / (b : ℝ) : ℝ))
        have hsum_re : (∑ r ∈ Finset.range b,
            Real.cos (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) *
              ((t - (b : ℝ) * γ + (r : ℝ)) / (b : ℝ)))) =
            (Complex.exp (Complex.I * (α : ℝ)) * ∑ r ∈ Finset.range b, ω ^ r).re := by
          rw [Finset.mul_sum, Complex.re_sum]
          apply Finset.sum_congr rfl; intro r _
          have harg : Complex.exp (Complex.I * (α : ℝ)) * ω ^ r =
              Complex.exp (Complex.I * (2 * Real.pi * ((d1 : ℝ) - (d2 : ℝ)) *
                ((t - (b : ℝ) * γ + (r : ℝ)) / (b : ℝ)) : ℝ)) := by
            simp only [ω, ← Complex.exp_natCast_mul, ← Complex.exp_add]
            congr 1
            simp only [α, k]; push_cast; field_simp [hbC]
          rw [harg, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im]
          ring
        rw [hsum_re]
        have hωb : ω ^ b = 1 := by
          simp only [ω, ← Complex.exp_natCast_mul]
          have : (b : ℂ) * (Complex.I * (2 * Real.pi * (k : ℝ) / (b : ℝ) : ℝ)) =
              (k : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast; field_simp [hbC]
          rw [this, Complex.exp_int_mul_two_pi_mul_I]
        have hωne : ω ≠ 1 := by
          intro h1
          rw [Complex.exp_eq_one_iff] at h1
          rcases h1 with ⟨n, hn⟩
          have him := congr_arg Complex.im hn
          simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
            zero_mul, one_mul, add_zero, mul_zero,
            Complex.intCast_re, Complex.intCast_im] at him
          have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
          have hk_eq : (k : ℝ) = (n : ℝ) * (b : ℝ) := by
            have : 2 * Real.pi * ((k : ℝ) / (b : ℝ)) = 2 * Real.pi * (n : ℝ) := by rw [mul_div_assoc] at him; linarith
            have : (k : ℝ) / (b : ℝ) = (n : ℝ) := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) this
            exact (div_eq_iff hbR).mp this
          have hk_int : k = n * (b : ℤ) := by exact_mod_cast hk_eq
          have hd1_lt : d1 < b := Finset.mem_range.mp hd1
          have hd2_lt : d2 < b := Finset.mem_range.mp hd2
          have hkne : k ≠ 0 := by simp [k]; omega
          have habs : |k| < (b : ℤ) := by
            simp only [k]; rw [abs_lt]; omega
          have : |(n : ℤ)| * (b : ℤ) = |k| := by
            have hbZ : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
            rw [hk_int, abs_mul, abs_of_pos hbZ]
          have hn0 : n = 0 := by
            by_contra hne
            have h1n : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
            nlinarith
          subst hn0; simp at hk_int; exact hkne hk_int
        have hgeom := geom_sum_mul ω b
        rw [hωb, sub_self] at hgeom
        have hsum0 : ∑ r ∈ Finset.range b, ω ^ r = 0 :=
          (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hωne)
        rw [hsum0, mul_zero, Complex.zero_re]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq' (Finset.range b) d1]
    simp [hd1]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← sq]
  field_simp [hbR]

/-- Pure `Nat` bounds on `ruelleW b (num / den)` at scale `D_s = 10^8`. -/
def wMidpointBounds (sinTab : BinTree ℕ) (b num den : ℕ) : ℕ × ℕ :=
  let m0 := num % den
  let m := if 2 * m0 ≤ den then m0 else den - m0
  if m == 0 then (D_s, D_s)
  else if 4 * b * m ≤ den then
    let rn := sincBounds (b * m) den
    let rd := sincBounds m den
    if 0 < rd.1 && 0 < rd.2 then
      let w_lo := (rn.1 * rn.1 * D_s) / (rd.2 * rd.2)
      let w_hi := min D_s ((rn.2 * rn.2 * D_s + rd.1 * rd.1 - 1) / (rd.1 * rd.1))
      (w_lo, w_hi)
    else (0, D_s)
  else
    let sn := sinBoundsUnit sinTab (b * m) den
    let sd := sinBoundsUnit sinTab m den
    if 0 < sd.1 && 0 < sd.2 then
      let b2 := b * b
      let w_lo := (sn.1 * sn.1 * D_s) / (b2 * sd.2 * sd.2)
      let w_hi := min D_s ((sn.2 * sn.2 * D_s + b2 * sd.1 * sd.1 - 1) / (b2 * sd.1 * sd.1))
      (w_lo, w_hi)
    else (0, D_s)

private theorem ruelleW_rat_reduce (b num den : ℕ) (hden : 0 < den) :
    let m0 := num % den
    let m := if 2 * m0 ≤ den then m0 else den - m0
    ruelleW b ((num : ℝ) / (den : ℝ)) = ruelleW b ((m : ℝ) / (den : ℝ)) := by
  intro m0 m
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hq : num = den * (num / den) + m0 := (Nat.div_add_mod num den).symm
  have harg : (num : ℝ) / (den : ℝ) = (m0 : ℝ) / (den : ℝ) + ((num / den : ℕ) : ℝ) := by
    have hqR : (num : ℝ) = (den : ℝ) * ((num / den : ℕ) : ℝ) + (m0 : ℝ) := by exact_mod_cast hq
    rw [hqR]; field_simp; ring
  rw [harg]
  have hper := ruelleW_periodic_int b ((m0 : ℝ) / (den : ℝ)) ((num / den : ℕ) : ℤ)
  have hcast : (((num / den : ℕ) : ℤ) : ℝ) = ((num / den : ℕ) : ℝ) := by push_cast; rfl
  rw [← hcast, hper]
  simp only [m]
  split_ifs with hle
  · rfl
  · have hm0_lt : m0 < den := Nat.mod_lt num hden
    have hsub : ((den - m0 : ℕ) : ℝ) = (den : ℝ) - (m0 : ℝ) := Nat.cast_sub hm0_lt.le
    have h1 : ((den - m0 : ℕ) : ℝ) / (den : ℝ) = -((m0 : ℝ) / (den : ℝ)) + (1 : ℤ) := by
      rw [hsub]; push_cast; field_simp; ring
    rw [h1, ruelleW_periodic_int, ruelleW_even]

theorem wMidpointBounds_sound {sinTab : BinTree ℕ}
    (hTab : ∀ k ≤ G_sin,
      (sinTab.get k : ℝ) / (D_s : ℝ) ≤ Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ∧
      Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ≤ ((sinTab.get k : ℝ) + 2) / (D_s : ℝ))
    {b num den : ℕ} (hb : 0 < b) (hden : 0 < den) :
    let res := wMidpointBounds sinTab b num den
    (res.1 : ℝ) / (D_s : ℝ) ≤ ruelleW b ((num : ℝ) / (den : ℝ)) ∧
    ruelleW b ((num : ℝ) / (den : ℝ)) ≤ (res.2 : ℝ) / (D_s : ℝ) := by
  have hred := ruelleW_rat_reduce b num den hden
  dsimp only at hred
  rw [hred]
  unfold wMidpointBounds; dsimp only
  set m0 := num % den
  set m := if 2 * m0 ≤ den then m0 else den - m0
  have hDsR : (0 : ℝ) < (D_s : ℝ) := by norm_num [D_s]
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  by_cases hm0 : m = 0
  · have hbeq : (m == 0) = true := beq_iff_eq.mpr hm0
    simp only [hbeq, ↓reduceIte]
    rw [hm0, Nat.cast_zero, zero_div, ruelleW_zero hb, div_self hDsR.ne']
    exact ⟨le_refl _, le_refl _⟩
  · have hbeq : (m == 0) = false := beq_false_of_ne hm0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hm_le : 2 * m ≤ den := by
      have hm0_lt : m0 < den := Nat.mod_lt num hden
      simp only [m]; split_ifs <;> omega
    have hsin_pos : 0 < Real.sin (Real.pi * (m : ℝ) / (den : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · rw [div_lt_iff₀ hdenR]
        have : (2 : ℝ) * (m : ℝ) ≤ (den : ℝ) := by exact_mod_cast hm_le
        nlinarith [Real.pi_pos]
    have hfejer := fejer_sin_sq_identity b ((m : ℝ) / (den : ℝ))
    have harg1 : Real.pi * ((m : ℝ) / (den : ℝ)) = Real.pi * (m : ℝ) / (den : ℝ) := by ring
    have harg2 : Real.pi * (b : ℝ) * ((m : ℝ) / (den : ℝ)) = Real.pi * ((b * m : ℕ) : ℝ) / (den : ℝ) := by
      push_cast; ring
    rw [harg1, harg2] at hfejer
    have hw_eq : ruelleW b ((m : ℝ) / (den : ℝ)) =
        Real.sin (Real.pi * ((b * m : ℕ) : ℝ) / (den : ℝ)) ^ 2 /
        ((b : ℝ) ^ 2 * Real.sin (Real.pi * (m : ℝ) / (den : ℝ)) ^ 2) := by
      have hne : (b : ℝ) ^ 2 * Real.sin (Real.pi * (m : ℝ) / (den : ℝ)) ^ 2 ≠ 0 := by positivity
      exact eq_div_of_mul_eq hne (by linarith)
    have htriv : (0 : ℝ) / (D_s : ℝ) ≤ ruelleW b ((m : ℝ) / (den : ℝ)) ∧
        ruelleW b ((m : ℝ) / (den : ℝ)) ≤ (D_s : ℝ) / (D_s : ℝ) := by
      rw [zero_div, div_self hDsR.ne']
      exact ⟨ruelleW_nonneg b _, ruelleW_le_one hb _⟩
    split_ifs with hsmall hcond1 hcond2
    · -- sinc branch
      dsimp only
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond1
      rcases hcond1 with ⟨hd1, hd2⟩
      have hbm_pos : 0 < b * m := Nat.mul_pos hb hm_pos
      have hm_small : 4 * m ≤ den := by nlinarith
      have hrn := sincBounds_sound hden hbm_pos (by linarith : 4 * (b * m) ≤ den)
      have hrd := sincBounds_sound hden hm_pos hm_small
      set rn := sincBounds (b * m) den
      set rd := sincBounds m den
      have hθm_pos : 0 < Real.pi * (m : ℝ) / (den : ℝ) := by positivity
      have hθbm_eq : Real.pi * ((b * m : ℕ) : ℝ) / (den : ℝ) =
          (b : ℝ) * (Real.pi * (m : ℝ) / (den : ℝ)) := by push_cast; ring
      have hw_sinc : ruelleW b ((m : ℝ) / (den : ℝ)) =
          (Real.sin (Real.pi * ((b * m : ℕ) : ℝ) / (den : ℝ)) /
            (Real.pi * ((b * m : ℕ) : ℝ) / (den : ℝ))) ^ 2 /
          (Real.sin (Real.pi * (m : ℝ) / (den : ℝ)) /
            (Real.pi * (m : ℝ) / (den : ℝ))) ^ 2 := by
        rw [hw_eq, hθbm_eq]
        have h1 : (b : ℝ) ≠ 0 := hbR.ne'
        have h2 : Real.pi * (m : ℝ) / (den : ℝ) ≠ 0 := hθm_pos.ne'
        have h3 : Real.sin (Real.pi * (m : ℝ) / (den : ℝ)) ≠ 0 := hsin_pos.ne'
        field_simp [h1, h2, h3]
      rw [hw_sinc]
      have hd1R : (0 : ℝ) < (rd.1 : ℝ) := Nat.cast_pos.mpr hd1
      have hd2R : (0 : ℝ) < (rd.2 : ℝ) := Nat.cast_pos.mpr hd2
      have hsn_nn : 0 ≤ Real.sin (Real.pi * ((b * m : ℕ) : ℝ) / (den : ℝ)) /
          (Real.pi * ((b * m : ℕ) : ℝ) / (den : ℝ)) := by
        have h0 : 0 ≤ (rn.1 : ℝ) / (D_s : ℝ) := by positivity
        exact le_trans h0 hrn.1
      have hsd_pos : 0 < Real.sin (Real.pi * (m : ℝ) / (den : ℝ)) /
          (Real.pi * (m : ℝ) / (den : ℝ)) := by positivity
      constructor
      · have hdiv := nat_div_le_real (rn.1 * rn.1 * D_s) (rd.2 * rd.2) (Nat.mul_pos hd2 hd2)
        have h1 : (((rn.1 * rn.1 * D_s) / (rd.2 * rd.2) : ℕ) : ℝ) / (D_s : ℝ) ≤
            ((rn.1 : ℝ) / (D_s : ℝ)) ^ 2 / ((rd.2 : ℝ) / (D_s : ℝ)) ^ 2 := by
          have : (((rn.1 * rn.1 * D_s : ℕ) : ℝ) / ((rd.2 * rd.2 : ℕ) : ℝ)) / (D_s : ℝ) =
              ((rn.1 : ℝ) / (D_s : ℝ)) ^ 2 / ((rd.2 : ℝ) / (D_s : ℝ)) ^ 2 := by
            push_cast; field_simp [hDsR.ne', hd2R.ne']
          rw [← this]; exact div_le_div_of_nonneg_right hdiv hDsR.le
        have h2 : ((rn.1 : ℝ) / (D_s : ℝ)) ^ 2 / ((rd.2 : ℝ) / (D_s : ℝ)) ^ 2 ≤
            (Real.sin (Real.pi * ((b * m : ℕ) : ℝ) / (den : ℝ)) /
              (Real.pi * ((b * m : ℕ) : ℝ) / (den : ℝ))) ^ 2 /
            (Real.sin (Real.pi * (m : ℝ) / (den : ℝ)) /
              (Real.pi * (m : ℝ) / (den : ℝ))) ^ 2 := by
          apply div_le_div₀ (by positivity)
            (pow_le_pow_left₀ (by positivity) hrn.1 2)
            (by positivity)
            (pow_le_pow_left₀ hsd_pos.le hrd.2 2)
        linarith
      · rcases le_total D_s ((rn.2 * rn.2 * D_s + rd.1 * rd.1 - 1) / (rd.1 * rd.1)) with hm' | hm'
        · rw [Nat.min_eq_left hm', div_self hDsR.ne', ← hw_sinc]; exact ruelleW_le_one hb _
        · rw [Nat.min_eq_right hm']
          have hceil := real_le_nat_ceil (rn.2 * rn.2 * D_s) (rd.1 * rd.1) (Nat.mul_pos hd1 hd1)
          have heq : rn.2 * rn.2 * D_s + (rd.1 * rd.1 - 1) =
              rn.2 * rn.2 * D_s + rd.1 * rd.1 - 1 := by
            have : 1 ≤ rd.1 * rd.1 := Nat.mul_pos hd1 hd1
            omega
          rw [heq] at hceil
          have h1 : ((rn.2 : ℝ) / (D_s : ℝ)) ^ 2 / ((rd.1 : ℝ) / (D_s : ℝ)) ^ 2 ≤
              (((rn.2 * rn.2 * D_s + rd.1 * rd.1 - 1) / (rd.1 * rd.1) : ℕ) : ℝ) / (D_s : ℝ) := by
            have : ((rn.2 : ℝ) / (D_s : ℝ)) ^ 2 / ((rd.1 : ℝ) / (D_s : ℝ)) ^ 2 =
                (((rn.2 * rn.2 * D_s : ℕ) : ℝ) / ((rd.1 * rd.1 : ℕ) : ℝ)) / (D_s : ℝ) := by
              push_cast; field_simp [hDsR.ne', hd1R.ne']
            rw [this]; exact div_le_div_of_nonneg_right hceil hDsR.le
          have h2 : (Real.sin (Real.pi * ((b * m : ℕ) : ℝ) / (den : ℝ)) /
              (Real.pi * ((b * m : ℕ) : ℝ) / (den : ℝ))) ^ 2 /
            (Real.sin (Real.pi * (m : ℝ) / (den : ℝ)) /
              (Real.pi * (m : ℝ) / (den : ℝ))) ^ 2 ≤
            ((rn.2 : ℝ) / (D_s : ℝ)) ^ 2 / ((rd.1 : ℝ) / (D_s : ℝ)) ^ 2 := by
            apply div_le_div₀ (by positivity)
              (pow_le_pow_left₀ hsn_nn hrn.2 2)
              (by positivity)
              (pow_le_pow_left₀ (by positivity) hrd.1 2)
          linarith
    · exact htriv
    · -- sinBoundsUnit branch
      dsimp only
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond2
      rcases hcond2 with ⟨hd1, hd2⟩
      have hsn := sinBoundsUnit_sound hTab (b * m) den hden
      have hsd := sinBoundsUnit_sound hTab m den hden
      set sn := sinBoundsUnit sinTab (b * m) den
      set sd := sinBoundsUnit sinTab m den
      have hd1R : (0 : ℝ) < (sd.1 : ℝ) := Nat.cast_pos.mpr hd1
      have hd2R : (0 : ℝ) < (sd.2 : ℝ) := Nat.cast_pos.mpr hd2
      have hden_abs : |Real.sin (Real.pi * (m : ℝ) / (den : ℝ))| =
          Real.sin (Real.pi * (m : ℝ) / (den : ℝ)) := abs_of_pos hsin_pos
      rw [hden_abs] at hsd
      rw [hw_eq, ← sq_abs (Real.sin (Real.pi * ((b * m : ℕ) : ℝ) / (den : ℝ)))]
      constructor
      · have hpos_d : 0 < b * b * sd.2 * sd.2 := by positivity
        have hdiv := nat_div_le_real (sn.1 * sn.1 * D_s) (b * b * sd.2 * sd.2) hpos_d
        have h1 : (((sn.1 * sn.1 * D_s) / (b * b * sd.2 * sd.2) : ℕ) : ℝ) / (D_s : ℝ) ≤
            ((sn.1 : ℝ) / (D_s : ℝ)) ^ 2 / ((b : ℝ) ^ 2 * ((sd.2 : ℝ) / (D_s : ℝ)) ^ 2) := by
          have : (((sn.1 * sn.1 * D_s : ℕ) : ℝ) / ((b * b * sd.2 * sd.2 : ℕ) : ℝ)) / (D_s : ℝ) =
              ((sn.1 : ℝ) / (D_s : ℝ)) ^ 2 / ((b : ℝ) ^ 2 * ((sd.2 : ℝ) / (D_s : ℝ)) ^ 2) := by
            push_cast; field_simp [hDsR.ne', hbR.ne', hd2R.ne']
          rw [← this]; exact div_le_div_of_nonneg_right hdiv hDsR.le
        have h2 : ((sn.1 : ℝ) / (D_s : ℝ)) ^ 2 / ((b : ℝ) ^ 2 * ((sd.2 : ℝ) / (D_s : ℝ)) ^ 2) ≤
            |Real.sin (Real.pi * ((b * m : ℕ) : ℝ) / (den : ℝ))| ^ 2 /
            ((b : ℝ) ^ 2 * Real.sin (Real.pi * (m : ℝ) / (den : ℝ)) ^ 2) := by
          apply div_le_div₀ (by positivity)
            (pow_le_pow_left₀ (by positivity) hsn.1 2)
            (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin_pos.le hsd.2 2) (by positivity))
        linarith
      · rcases le_total D_s ((sn.2 * sn.2 * D_s + b * b * sd.1 * sd.1 - 1) / (b * b * sd.1 * sd.1)) with hm' | hm'
        · rw [Nat.min_eq_left hm', div_self hDsR.ne', sq_abs, ← hw_eq]; exact ruelleW_le_one hb _
        · rw [Nat.min_eq_right hm']
          have hpos_d : 0 < b * b * sd.1 * sd.1 := by positivity
          have hceil := real_le_nat_ceil (sn.2 * sn.2 * D_s) (b * b * sd.1 * sd.1) hpos_d
          have heq : sn.2 * sn.2 * D_s + (b * b * sd.1 * sd.1 - 1) =
              sn.2 * sn.2 * D_s + b * b * sd.1 * sd.1 - 1 := by omega
          rw [heq] at hceil
          have h1 : ((sn.2 : ℝ) / (D_s : ℝ)) ^ 2 / ((b : ℝ) ^ 2 * ((sd.1 : ℝ) / (D_s : ℝ)) ^ 2) ≤
              (((sn.2 * sn.2 * D_s + b * b * sd.1 * sd.1 - 1) / (b * b * sd.1 * sd.1) : ℕ) : ℝ) / (D_s : ℝ) := by
            have : ((sn.2 : ℝ) / (D_s : ℝ)) ^ 2 / ((b : ℝ) ^ 2 * ((sd.1 : ℝ) / (D_s : ℝ)) ^ 2) =
                (((sn.2 * sn.2 * D_s : ℕ) : ℝ) / ((b * b * sd.1 * sd.1 : ℕ) : ℝ)) / (D_s : ℝ) := by
              push_cast; field_simp [hDsR.ne', hbR.ne', hd1R.ne']
            rw [this]; exact div_le_div_of_nonneg_right hceil hDsR.le
          have h2 : |Real.sin (Real.pi * ((b * m : ℕ) : ℝ) / (den : ℝ))| ^ 2 /
              ((b : ℝ) ^ 2 * Real.sin (Real.pi * (m : ℝ) / (den : ℝ)) ^ 2) ≤
              ((sn.2 : ℝ) / (D_s : ℝ)) ^ 2 / ((b : ℝ) ^ 2 * ((sd.1 : ℝ) / (D_s : ℝ)) ^ 2) := by
            apply div_le_div₀ (by positivity)
              (pow_le_pow_left₀ (abs_nonneg _) hsn.2 2)
              (by positivity)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsd.1 2) (by positivity))
          linarith
    · exact htriv

/-- 8-subinterval midpoint + Lipschitz cell envelope for `ruelleWShift b (gn/gd) r t`
    over `t ∈ [i/M, (i+1)/M]` at scale `D_s = 10^8`. -/
def wSubBounds (sinTab : BinTree ℕ) (b gn gd M i r s : ℕ) : ℕ × ℕ :=
  let den_s := 16 * M * b * gd
  let lip_pad := (PI_HI8 * (b * b - 1) + 24 * M * b * b - 1) / (24 * M * b * b)
  let num_s := gd * (2 * (8 * i + s) + 1 + 16 * M * r) + 16 * M * b * (gd - gn)
  let mb := wMidpointBounds sinTab b num_s den_s
  let lo := if lip_pad ≤ mb.1 then mb.1 - lip_pad else 0
  let hi := min D_s (mb.2 + lip_pad)
  (lo, hi)

def wCellBoundsAux (sinTab : BinTree ℕ) (b gn gd M i r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (D_s, 0)
  | s + 1 =>
    let prev := wCellBoundsAux sinTab b gn gd M i r s
    let cur := wSubBounds sinTab b gn gd M i r s
    (min prev.1 cur.1, max prev.2 cur.2)

def wCellBounds (sinTab : BinTree ℕ) (b gn gd M i r : ℕ) : ℕ × ℕ :=
  wCellBoundsAux sinTab b gn gd M i r 8

theorem wSubBounds_sound {sinTab : BinTree ℕ}
    (hTab : ∀ k ≤ G_sin,
      (sinTab.get k : ℝ) / (D_s : ℝ) ≤ Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ∧
      Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ≤ ((sinTab.get k : ℝ) + 2) / (D_s : ℝ))
    {b gn gd M i r s : ℕ} (hb : 0 < b) (hgd : 0 < gd) (hgn : gn ≤ gd) (hM : 0 < M)
    {t : ℝ} (ht_lo : ((8 * i + s : ℕ) : ℝ) / (8 * (M : ℝ)) ≤ t)
    (ht_hi : t ≤ ((8 * i + s + 1 : ℕ) : ℝ) / (8 * (M : ℝ))) :
    let res := wSubBounds sinTab b gn gd M i r s
    (res.1 : ℝ) / (D_s : ℝ) ≤ ruelleWShift b ((gn : ℝ) / (gd : ℝ)) r t ∧
    ruelleWShift b ((gn : ℝ) / (gd : ℝ)) r t ≤ (res.2 : ℝ) / (D_s : ℝ) := by
  have hDsR : (0 : ℝ) < (D_s : ℝ) := by norm_num [D_s]
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hgdR : (0 : ℝ) < (gd : ℝ) := Nat.cast_pos.mpr hgd
  set den_s := 16 * M * b * gd
  set lip_pad := (PI_HI8 * (b * b - 1) + 24 * M * b * b - 1) / (24 * M * b * b)
  set num_s := gd * (2 * (8 * i + s) + 1 + 16 * M * r) + 16 * M * b * (gd - gn)
  set t_mid : ℝ := ((2 * (8 * i + s) + 1 : ℕ) : ℝ) / (16 * (M : ℝ))
  have hden_pos : 0 < den_s := by positivity
  have hmb := wMidpointBounds_sound hTab hb hden_pos (num := num_s)
  have hmid_eq : ruelleW b ((num_s : ℝ) / (den_s : ℝ)) =
      ruelleWShift b ((gn : ℝ) / (gd : ℝ)) r t_mid := by
    unfold ruelleWShift
    have hsub : ((gd - gn : ℕ) : ℝ) = (gd : ℝ) - (gn : ℝ) := Nat.cast_sub hgn
    have harg : (num_s : ℝ) / (den_s : ℝ) =
        ((t_mid - (b : ℝ) * ((gn : ℝ) / (gd : ℝ)) + (r : ℝ)) / (b : ℝ)) + (1 : ℤ) := by
      simp only [num_s, den_s, t_mid]
      push_cast; rw [hsub]
      field_simp [hbR.ne', hMR.ne', hgdR.ne']; ring
    rw [harg, ruelleW_periodic_int]
  rw [hmid_eq] at hmb
  have hdist : |t - t_mid| ≤ 1 / (16 * (M : ℝ)) := by
    rw [abs_le]
    have h1 : t_mid - 1 / (16 * (M : ℝ)) = ((8 * i + s : ℕ) : ℝ) / (8 * (M : ℝ)) := by
      simp only [t_mid]; push_cast; field_simp [hMR.ne']; ring
    have h2 : t_mid + 1 / (16 * (M : ℝ)) = ((8 * i + s + 1 : ℕ) : ℝ) / (8 * (M : ℝ)) := by
      simp only [t_mid]; push_cast; field_simp [hMR.ne']; ring
    constructor <;> linarith
  have hlip := ruelleWShift_lipschitz hb ((gn : ℝ) / (gd : ℝ)) r t t_mid
  have hlip_le : (2 * Real.pi * ((b : ℝ) ^ 2 - 1) / (3 * (b : ℝ) ^ 2)) * |t - t_mid| ≤
      (lip_pad : ℝ) / (D_s : ℝ) := by
    have hb2_ge : 1 ≤ b * b := Nat.mul_pos hb hb
    have hb2_sub : ((b * b - 1 : ℕ) : ℝ) = (b : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub hb2_ge]; push_cast; ring
    have h24 : 0 < 24 * M * b * b := by positivity
    have hceil := real_le_nat_ceil (PI_HI8 * (b * b - 1)) (24 * M * b * b) h24
    have heq : PI_HI8 * (b * b - 1) + (24 * M * b * b - 1) =
        PI_HI8 * (b * b - 1) + 24 * M * b * b - 1 := by omega
    rw [heq] at hceil
    have hpi := pi_lt_hi8.le
    have hbb_nn : (0 : ℝ) ≤ (b : ℝ) ^ 2 - 1 := by rw [← hb2_sub]; positivity
    calc (2 * Real.pi * ((b : ℝ) ^ 2 - 1) / (3 * (b : ℝ) ^ 2)) * |t - t_mid|
        ≤ (2 * Real.pi * ((b : ℝ) ^ 2 - 1) / (3 * (b : ℝ) ^ 2)) * (1 / (16 * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = Real.pi * ((b : ℝ) ^ 2 - 1) / (24 * (M : ℝ) * (b : ℝ) ^ 2) := by ring
      _ ≤ ((PI_HI8 : ℝ) / (D_s : ℝ)) * ((b : ℝ) ^ 2 - 1) / (24 * (M : ℝ) * (b : ℝ) ^ 2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hpi hbb_nn
      _ = (((PI_HI8 * (b * b - 1) : ℕ) : ℝ) / ((24 * M * b * b : ℕ) : ℝ)) / (D_s : ℝ) := by
          push_cast; rw [hb2_sub]; ring
      _ ≤ (lip_pad : ℝ) / (D_s : ℝ) := div_le_div_of_nonneg_right hceil hDsR.le
  have habs_le := abs_le.mp (le_trans hlip hlip_le)
  unfold wSubBounds; dsimp only
  constructor
  · split_ifs with hle
    · rw [Nat.cast_sub hle, sub_div]; linarith [hmb.1, habs_le.1]
    · simp only [Nat.cast_zero, zero_div]; exact ruelleW_nonneg b _
  · rcases le_total D_s ((wMidpointBounds sinTab b num_s den_s).2 + lip_pad) with hm' | hm'
    · rw [Nat.min_eq_left hm', div_self hDsR.ne']; exact ruelleW_le_one hb _
    · rw [Nat.min_eq_right hm', Nat.cast_add, add_div]; linarith [hmb.2, habs_le.2]

private theorem wCellBoundsAux_sound {sinTab : BinTree ℕ}
    (hTab : ∀ k ≤ G_sin,
      (sinTab.get k : ℝ) / (D_s : ℝ) ≤ Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ∧
      Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ≤ ((sinTab.get k : ℝ) + 2) / (D_s : ℝ))
    {b gn gd M i r : ℕ} (hb : 0 < b) (hgd : 0 < gd) (hgn : gn ≤ gd) (hM : 0 < M) :
    ∀ n : ℕ, ∀ s < n, ∀ t : ℝ,
      ((8 * i + s : ℕ) : ℝ) / (8 * (M : ℝ)) ≤ t →
      t ≤ ((8 * i + s + 1 : ℕ) : ℝ) / (8 * (M : ℝ)) →
      let res := wCellBoundsAux sinTab b gn gd M i r n
      (res.1 : ℝ) / (D_s : ℝ) ≤ ruelleWShift b ((gn : ℝ) / (gd : ℝ)) r t ∧
      ruelleWShift b ((gn : ℝ) / (gd : ℝ)) r t ≤ (res.2 : ℝ) / (D_s : ℝ)
  | 0, _, hs, _, _, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, s, hs, t, hlo, hhi => by
    dsimp only [wCellBoundsAux]
    have hDsR : (0 : ℝ) < (D_s : ℝ) := by norm_num [D_s]
    have hmin_le : ∀ a c : ℕ, ((min a c : ℕ) : ℝ) / (D_s : ℝ) ≤ (a : ℝ) / (D_s : ℝ) ∧
        ((min a c : ℕ) : ℝ) / (D_s : ℝ) ≤ (c : ℝ) / (D_s : ℝ) := by
      intro a c
      exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_left a c) hDsR.le,
             div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_right a c) hDsR.le⟩
    have hmax_ge : ∀ a c : ℕ, (a : ℝ) / (D_s : ℝ) ≤ ((max a c : ℕ) : ℝ) / (D_s : ℝ) ∧
        (c : ℝ) / (D_s : ℝ) ≤ ((max a c : ℕ) : ℝ) / (D_s : ℝ) := by
      intro a c
      exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_max_left a c) hDsR.le,
             div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_max_right a c) hDsR.le⟩
    by_cases hsn : s = n
    · subst hsn
      have hcur := wSubBounds_sound hTab hb hgd hgn hM (r := r) hlo hhi
      exact ⟨le_trans (hmin_le _ _).2 hcur.1, le_trans hcur.2 (hmax_ge _ _).2⟩
    · have hlt : s < n := by omega
      have hprev := wCellBoundsAux_sound hTab hb hgd hgn hM (r := r) n s hlt t hlo hhi
      exact ⟨le_trans (hmin_le _ _).1 hprev.1, le_trans hprev.2 (hmax_ge _ _).1⟩

theorem wCellBounds_sound {sinTab : BinTree ℕ}
    (hTab : ∀ k ≤ G_sin,
      (sinTab.get k : ℝ) / (D_s : ℝ) ≤ Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ∧
      Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ≤ ((sinTab.get k : ℝ) + 2) / (D_s : ℝ))
    {b gn gd M i r : ℕ} (hb : 0 < b) (hgd : 0 < gd) (hgn : gn ≤ gd) (hM : 0 < M)
    {t : ℝ} (ht_lo : (i : ℝ) / (M : ℝ) ≤ t) (ht_hi : t < ((i + 1 : ℕ) : ℝ) / (M : ℝ)) :
    let res := wCellBounds sinTab b gn gd M i r
    (res.1 : ℝ) / (D_s : ℝ) ≤ ruelleWShift b ((gn : ℝ) / (gd : ℝ)) r t ∧
    ruelleWShift b ((gn : ℝ) / (gd : ℝ)) r t ≤ (res.2 : ℝ) / (D_s : ℝ) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h8MR : (0 : ℝ) < 8 * (M : ℝ) := by positivity
  set s : ℕ := Nat.floor (8 * (M : ℝ) * t) - 8 * i
  have h8i_le : (8 * i : ℝ) ≤ 8 * (M : ℝ) * t := by
    have : (i : ℝ) ≤ t * (M : ℝ) := (div_le_iff₀ hMR).mp ht_lo
    linarith
  have h8i_lt : 8 * (M : ℝ) * t < ((8 * i + 8 : ℕ) : ℝ) := by
    have : t * (M : ℝ) < ((i + 1 : ℕ) : ℝ) := (lt_div_iff₀ hMR).mp ht_hi
    push_cast at this ⊢; linarith
  have h8Mt_nn : (0 : ℝ) ≤ 8 * (M : ℝ) * t := by
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hfl_ge : 8 * i ≤ Nat.floor (8 * (M : ℝ) * t) :=
    Nat.le_floor (by exact_mod_cast h8i_le)
  have hfl_lt : Nat.floor (8 * (M : ℝ) * t) < 8 * i + 8 :=
    (Nat.floor_lt h8Mt_nn).mpr h8i_lt
  have hs_lt : s < 8 := by omega
  have hfl_eq : 8 * i + s = Nat.floor (8 * (M : ℝ) * t) := by omega
  have ht_sub_lo : ((8 * i + s : ℕ) : ℝ) / (8 * (M : ℝ)) ≤ t := by
    rw [div_le_iff₀ h8MR, hfl_eq]
    have := Nat.floor_le h8Mt_nn
    linarith
  have ht_sub_hi : t ≤ ((8 * i + s + 1 : ℕ) : ℝ) / (8 * (M : ℝ)) := by
    rw [le_div_iff₀ h8MR, hfl_eq]
    have := Nat.lt_floor_add_one (8 * (M : ℝ) * t)
    push_cast; linarith
  exact wCellBoundsAux_sound hTab hb hgd hgn hM 8 s hs_lt t ht_sub_lo ht_sub_hi

/-! ## Section 9: Tangent-Line Upper Envelope for `g_ε(w) = w^(1 - 1/N) - w` -/

def D_a : ℕ := 1000000000000

/-- Pure `Nat` check that `(a_num, m_plus)` at scale `D_a = 10^12` satisfies
    `((N - 1) / N) * (a_num / D_a)^(-1/N) ≤ m_plus / D_a`. -/
def checkTangentEntry (N : ℕ) (entry : ℕ × ℕ) : Bool :=
  let a_num := entry.1
  let m_plus := entry.2
  if 0 < a_num && a_num ≤ D_a && 0 < m_plus && 2 ≤ N && N < 1048576 then
    let q_m := ((N - 1) * D_a * D_a + N * m_plus - 1) / (N * m_plus)
    Nat.ble (powUpper q_m D_a N) a_num
  else false

theorem checkTangentEntry_sound {N : ℕ} {entry : ℕ × ℕ}
    (h : checkTangentEntry N entry = true) :
    let a_num := entry.1
    let m_plus := entry.2
    let c_num := (a_num * m_plus + (N - 1) * D_a - 1) / ((N - 1) * D_a)
    ∀ w : ℝ, 0 ≤ w →
      w ^ (1 - 1 / (N : ℝ)) ≤ ((m_plus : ℝ) / (D_a : ℝ)) * w + (c_num : ℝ) / (D_a : ℝ) := by
  intro a_num m_plus c_num w hw
  unfold checkTangentEntry at h
  dsimp only at h
  split_ifs at h with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨ha_pos, ha_le⟩, hm_pos⟩, hN2⟩, hNlt⟩
    simp only [Nat.ble_eq] at h
    have hDa_pos : 0 < D_a := by norm_num [D_a]
    have hDaR : (0 : ℝ) < (D_a : ℝ) := by norm_num [D_a]
    have haR : (0 : ℝ) < (a_num : ℝ) := Nat.cast_pos.mpr ha_pos
    have hmR : (0 : ℝ) < (m_plus : ℝ) := Nat.cast_pos.mpr hm_pos
    have hN_pos : 0 < N := by omega
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hNm1_pos : 0 < N - 1 := by omega
    have hNm1R : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hNm1_pos
    have hNm1_eq : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := Nat.cast_sub (by omega)
    set q_m := ((N - 1) * D_a * D_a + N * m_plus - 1) / (N * m_plus)
    have hqm_ge : (((N - 1 : ℕ) : ℝ) * (D_a : ℝ)) / ((N : ℝ) * (m_plus : ℝ)) ≤
        (q_m : ℝ) / (D_a : ℝ) := by
      have hceil := real_le_nat_ceil ((N - 1) * D_a * D_a) (N * m_plus) (Nat.mul_pos hN_pos hm_pos)
      have heq : (N - 1) * D_a * D_a + (N * m_plus - 1) =
          (N - 1) * D_a * D_a + N * m_plus - 1 := by
        have : 1 ≤ N * m_plus := Nat.mul_pos hN_pos hm_pos
        omega
      rw [heq] at hceil
      rw [le_div_iff₀ hDaR]
      calc (((N - 1 : ℕ) : ℝ) * (D_a : ℝ)) / ((N : ℝ) * (m_plus : ℝ)) * (D_a : ℝ)
          = ((((N - 1) * D_a * D_a : ℕ) : ℝ)) / (((N * m_plus : ℕ) : ℝ)) := by
            push_cast; field_simp [hNR.ne', hmR.ne']
        _ ≤ (q_m : ℝ) := hceil
    have hpow : ((((N - 1 : ℕ) : ℝ) * (D_a : ℝ)) / ((N : ℝ) * (m_plus : ℝ))) ^ N ≤
        (a_num : ℝ) / (D_a : ℝ) := by
      calc ((((N - 1 : ℕ) : ℝ) * (D_a : ℝ)) / ((N : ℝ) * (m_plus : ℝ))) ^ N
          ≤ ((q_m : ℝ) / (D_a : ℝ)) ^ N := pow_le_pow_left₀ (by positivity) hqm_ge N
        _ ≤ (powUpper q_m D_a N : ℝ) / (D_a : ℝ) := powUpper_sound hDa_pos hNlt
        _ ≤ (a_num : ℝ) / (D_a : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast h) hDaR.le
    set a : ℝ := (a_num : ℝ) / (D_a : ℝ)
    have ha_posR : 0 < a := by positivity
    -- Extract the N-th root bound: ((N-1)/N) * a^(-1/N) ≤ m_plus / D_a
    have hslope : (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * a ^ (-(1 / (N : ℝ))) ≤
        (m_plus : ℝ) / (D_a : ℝ) := by
      have hrhs_pos : 0 < (m_plus : ℝ) / (D_a : ℝ) := by positivity
      have hratio_pos : 0 < (((N - 1 : ℕ) : ℝ) * (D_a : ℝ)) / ((N : ℝ) * (m_plus : ℝ)) := by
        positivity
      have hroot : ((((N - 1 : ℕ) : ℝ) * (D_a : ℝ)) / ((N : ℝ) * (m_plus : ℝ))) ≤
          a ^ (1 / (N : ℝ)) := by
        have h1 : (((((N - 1 : ℕ) : ℝ) * (D_a : ℝ)) / ((N : ℝ) * (m_plus : ℝ))) ^ N) ^ (1 / (N : ℝ)) ≤
            a ^ (1 / (N : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hpow (by positivity)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le,
          mul_one_div_cancel hNR.ne', Real.rpow_one] at h1
        exact h1
      have hneg : a ^ (-(1 / (N : ℝ))) = (a ^ (1 / (N : ℝ)))⁻¹ := Real.rpow_neg ha_posR.le _
      rw [hneg]
      have ha1N_pos : 0 < a ^ (1 / (N : ℝ)) := Real.rpow_pos_of_pos ha_posR _
      have hmul := mul_le_mul_of_nonneg_left hroot (le_of_lt (by positivity : 0 < (m_plus : ℝ) / (D_a : ℝ)))
      have hlhs : ((m_plus : ℝ) / (D_a : ℝ)) *
          ((((N - 1 : ℕ) : ℝ) * (D_a : ℝ)) / ((N : ℝ) * (m_plus : ℝ))) =
          ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by
        field_simp [hDaR.ne', hmR.ne', hNR.ne']
      rw [hlhs] at hmul
      calc (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (a ^ (1 / (N : ℝ)))⁻¹
          ≤ (((m_plus : ℝ) / (D_a : ℝ)) * a ^ (1 / (N : ℝ))) * (a ^ (1 / (N : ℝ)))⁻¹ :=
            mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr ha1N_pos.le)
        _ = (m_plus : ℝ) / (D_a : ℝ) := by field_simp [ha1N_pos.ne']
    -- Intercept bound: (1/N) * a^(1 - 1/N) ≤ c_num / D_a
    have hintercept : (1 / (N : ℝ)) * a ^ (1 - 1 / (N : ℝ)) ≤ (c_num : ℝ) / (D_a : ℝ) := by
      have ha_split : a ^ (1 - 1 / (N : ℝ)) = a * a ^ (-(1 / (N : ℝ))) := by
        rw [sub_eq_add_neg, Real.rpow_add ha_posR, Real.rpow_one]
      have hid : (1 / (N : ℝ)) * a ^ (1 - 1 / (N : ℝ)) =
          (a / ((N - 1 : ℕ) : ℝ)) * ((((N - 1 : ℕ) : ℝ) / (N : ℝ)) * a ^ (-(1 / (N : ℝ)))) := by
        rw [ha_split]; field_simp [hNm1R.ne', hNR.ne']
      rw [hid]
      have hceil := real_le_nat_ceil (a_num * m_plus) ((N - 1) * D_a) (Nat.mul_pos hNm1_pos hDa_pos)
      have heq : a_num * m_plus + ((N - 1) * D_a - 1) =
          a_num * m_plus + (N - 1) * D_a - 1 := by
        have : 1 ≤ (N - 1) * D_a := Nat.mul_pos hNm1_pos hDa_pos
        omega
      rw [heq] at hceil
      calc (a / ((N - 1 : ℕ) : ℝ)) * ((((N - 1 : ℕ) : ℝ) / (N : ℝ)) * a ^ (-(1 / (N : ℝ))))
          ≤ (a / ((N - 1 : ℕ) : ℝ)) * ((m_plus : ℝ) / (D_a : ℝ)) :=
            mul_le_mul_of_nonneg_left hslope (by positivity)
        _ = (((a_num * m_plus : ℕ) : ℝ) / (((N - 1) * D_a : ℕ) : ℝ)) / (D_a : ℝ) := by
            simp only [a]; push_cast; field_simp [hDaR.ne', hNm1R.ne']
        _ ≤ (c_num : ℝ) / (D_a : ℝ) := div_le_div_of_nonneg_right hceil hDaR.le
    -- Weighted AM-GM: (w / a)^(1 - 1/N) * 1^(1/N) ≤ (1 - 1/N) * (w / a) + (1/N) * 1
    have hw1 : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
    have hw2 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have hwsum : ((N - 1 : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ) = 1 := by
      rw [hNm1_eq]; field_simp [hNR.ne']; ring
    have hexp_eq : ((N - 1 : ℕ) : ℝ) / (N : ℝ) = 1 - 1 / (N : ℝ) := by
      rw [hNm1_eq]; field_simp [hNR.ne']
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (div_nonneg hw ha_posR.le) (by norm_num : (0 : ℝ) ≤ 1) hwsum
    rw [Real.one_rpow, mul_one, mul_one, hexp_eq] at hamgm
    have hmul_a := mul_le_mul_of_nonneg_left hamgm (Real.rpow_nonneg ha_posR.le (1 - 1 / (N : ℝ)))
    have hlhs_w : a ^ (1 - 1 / (N : ℝ)) * (w / a) ^ (1 - 1 / (N : ℝ)) = w ^ (1 - 1 / (N : ℝ)) := by
      rw [← Real.mul_rpow ha_posR.le (div_nonneg hw ha_posR.le), mul_div_cancel₀ _ ha_posR.ne']
    rw [hlhs_w] at hmul_a
    have hrhs_split : a ^ (1 - 1 / (N : ℝ)) * ((1 - 1 / (N : ℝ)) * (w / a) + 1 / (N : ℝ)) =
        ((((N - 1 : ℕ) : ℝ) / (N : ℝ)) * a ^ (-(1 / (N : ℝ)))) * w +
        (1 / (N : ℝ)) * a ^ (1 - 1 / (N : ℝ)) := by
      have ha_pow : a ^ (1 - 1 / (N : ℝ)) * (w / a) = a ^ (-(1 / (N : ℝ))) * w := by
        have h1 : a ^ (1 - 1 / (N : ℝ)) = a * a ^ (-(1 / (N : ℝ))) := by
          rw [sub_eq_add_neg, Real.rpow_add ha_posR, Real.rpow_one]
        rw [h1]; field_simp [ha_posR.ne']
      have hterm1 : a ^ (1 - 1 / (N : ℝ)) * ((1 - 1 / (N : ℝ)) * (w / a)) =
          (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * a ^ (-(1 / (N : ℝ))) * w := by
        calc a ^ (1 - 1 / (N : ℝ)) * ((1 - 1 / (N : ℝ)) * (w / a))
            = (1 - 1 / (N : ℝ)) * (a ^ (1 - 1 / (N : ℝ)) * (w / a)) := by ring
          _ = (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (a ^ (-(1 / (N : ℝ))) * w) := by rw [ha_pow, ← hexp_eq]
          _ = (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * a ^ (-(1 / (N : ℝ))) * w := by ring
      rw [mul_add, hterm1]; ring
    rw [hrhs_split] at hmul_a
    have hlin : ((((N - 1 : ℕ) : ℝ) / (N : ℝ)) * a ^ (-(1 / (N : ℝ)))) * w +
        (1 / (N : ℝ)) * a ^ (1 - 1 / (N : ℝ)) ≤
        ((m_plus : ℝ) / (D_a : ℝ)) * w + (c_num : ℝ) / (D_a : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_right hslope hw) hintercept
    exact le_trans hmul_a hlin

/-- Pure `Nat` upper bound on `w^(1 - 1/N) - w` for `w ∈ [w_lo/D_s, w_hi/D_s]`
    at scale `D_s = 10^8`, using a certified 258-entry tangent table `tanTab`. -/
def gEpsUpperBound (tanTab : BinTree (ℕ × ℕ)) (N w_lo w_hi : ℕ) : ℕ :=
  let w_mid := (w_lo + w_hi) / 2
  let idx :=
    if w_mid < 1000000 then min 127 ((w_mid * 128) / 1000000)
    else min 257 (128 + ((w_mid - 1000000) * 129) / 99000000)
  let entry := tanTab.get idx
  let a_num := entry.1
  let m_plus := entry.2
  let c_num := (a_num * m_plus + (N - 1) * D_a - 1) / ((N - 1) * D_a)
  if D_a ≤ m_plus then
    ((m_plus - D_a) * w_hi + c_num * D_s + D_a - 1) / D_a
  else
    let sub_term := (D_a - m_plus) * w_lo
    let base_term := c_num * D_s
    if sub_term ≤ base_term then
      (base_term - sub_term + D_a - 1) / D_a
    else 0

theorem gEpsUpperBound_sound {tanTab : BinTree (ℕ × ℕ)} {N : ℕ}
    (hSize : 258 ≤ tanTab.size)
    (hTab : ∀ idx < tanTab.size, checkTangentEntry N (tanTab.get idx) = true)
    {w_lo w_hi : ℕ} {w : ℝ} (hw0 : 0 ≤ w)
    (hw_lo : (w_lo : ℝ) / (D_s : ℝ) ≤ w) (hw_hi : w ≤ (w_hi : ℝ) / (D_s : ℝ)) :
    w ^ (1 - 1 / (N : ℝ)) - w ≤ (gEpsUpperBound tanTab N w_lo w_hi : ℝ) / (D_s : ℝ) := by
  unfold gEpsUpperBound; dsimp only
  set w_mid := (w_lo + w_hi) / 2
  set idx :=
    if w_mid < 1000000 then min 127 ((w_mid * 128) / 1000000)
    else min 257 (128 + ((w_mid - 1000000) * 129) / 99000000)
  have hidx_lt : idx < tanTab.size := by
    have hle : idx ≤ 257 := by
      simp only [idx]; split_ifs
      · exact le_trans (Nat.min_le_left _ _) (by omega)
      · exact Nat.min_le_left _ _
    omega
  have hentry := checkTangentEntry_sound (hTab idx hidx_lt) w hw0
  set entry := tanTab.get idx
  set a_num := entry.1
  set m_plus := entry.2
  set c_num := (a_num * m_plus + (N - 1) * D_a - 1) / ((N - 1) * D_a)
  have hDa_pos : 0 < D_a := by norm_num [D_a]
  have hDaR : (0 : ℝ) < (D_a : ℝ) := by norm_num [D_a]
  have hDsR : (0 : ℝ) < (D_s : ℝ) := by norm_num [D_s]
  have hceil_Da : ∀ a : ℕ, (a : ℝ) / (D_a : ℝ) ≤ (((a + D_a - 1) / D_a : ℕ) : ℝ) := by
    intro a
    have h := real_le_nat_ceil a D_a hDa_pos
    have heq : a + (D_a - 1) = a + D_a - 1 := by omega
    simpa only [heq] using h
  have hsub_w : w ^ (1 - 1 / (N : ℝ)) - w ≤
      (((m_plus : ℝ) / (D_a : ℝ)) - 1) * w + (c_num : ℝ) / (D_a : ℝ) := by
    linarith
  split_ifs with hmp hsub
  · have hslope_nn : 0 ≤ (m_plus : ℝ) / (D_a : ℝ) - 1 := by
      have : (D_a : ℝ) ≤ (m_plus : ℝ) := by exact_mod_cast hmp
      rw [sub_nonneg, one_le_div hDaR]; exact this
    have hstep1 : (((m_plus : ℝ) / (D_a : ℝ)) - 1) * w + (c_num : ℝ) / (D_a : ℝ) ≤
        (((m_plus : ℝ) / (D_a : ℝ)) - 1) * ((w_hi : ℝ) / (D_s : ℝ)) + (c_num : ℝ) / (D_a : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hw_hi hslope_nn) (le_refl _)
    have hmp_sub : ((m_plus - D_a : ℕ) : ℝ) = (m_plus : ℝ) - (D_a : ℝ) := Nat.cast_sub hmp
    have hrew : (((m_plus : ℝ) / (D_a : ℝ)) - 1) * ((w_hi : ℝ) / (D_s : ℝ)) + (c_num : ℝ) / (D_a : ℝ) =
        ((((m_plus - D_a) * w_hi + c_num * D_s : ℕ) : ℝ) / (D_a : ℝ)) / (D_s : ℝ) := by
      push_cast; rw [hmp_sub]; field_simp [hDaR.ne', hDsR.ne']
    calc w ^ (1 - 1 / (N : ℝ)) - w
        ≤ ((((m_plus - D_a) * w_hi + c_num * D_s : ℕ) : ℝ) / (D_a : ℝ)) / (D_s : ℝ) := by
          linarith
      _ ≤ ((((m_plus - D_a) * w_hi + c_num * D_s + D_a - 1) / D_a : ℕ) : ℝ) / (D_s : ℝ) :=
          div_le_div_of_nonneg_right (hceil_Da _) hDsR.le
  · have hmp_lt : m_plus ≤ D_a := by omega
    have hslope_np : (m_plus : ℝ) / (D_a : ℝ) - 1 ≤ 0 := by
      have : (m_plus : ℝ) ≤ (D_a : ℝ) := by exact_mod_cast hmp_lt
      rw [sub_nonpos, div_le_one hDaR]; exact this
    have hstep1 : (((m_plus : ℝ) / (D_a : ℝ)) - 1) * w + (c_num : ℝ) / (D_a : ℝ) ≤
        (((m_plus : ℝ) / (D_a : ℝ)) - 1) * ((w_lo : ℝ) / (D_s : ℝ)) + (c_num : ℝ) / (D_a : ℝ) := by
      have hneg : 0 ≤ -( ((m_plus : ℝ) / (D_a : ℝ)) - 1 ) := by linarith
      have := mul_le_mul_of_nonneg_left hw_lo hneg
      linarith
    have hmp_sub : ((D_a - m_plus : ℕ) : ℝ) = (D_a : ℝ) - (m_plus : ℝ) := Nat.cast_sub hmp_lt
    have hterm_sub : ((c_num * D_s - (D_a - m_plus) * w_lo : ℕ) : ℝ) =
        (c_num : ℝ) * (D_s : ℝ) - ((D_a : ℝ) - (m_plus : ℝ)) * (w_lo : ℝ) := by
      rw [Nat.cast_sub hsub]; push_cast; rw [hmp_sub]
    have hrew : (((m_plus : ℝ) / (D_a : ℝ)) - 1) * ((w_lo : ℝ) / (D_s : ℝ)) + (c_num : ℝ) / (D_a : ℝ) =
        (((c_num * D_s - (D_a - m_plus) * w_lo : ℕ) : ℝ) / (D_a : ℝ)) / (D_s : ℝ) := by
      rw [hterm_sub]; field_simp [hDaR.ne', hDsR.ne']; ring
    calc w ^ (1 - 1 / (N : ℝ)) - w
        ≤ (((c_num * D_s - (D_a - m_plus) * w_lo : ℕ) : ℝ) / (D_a : ℝ)) / (D_s : ℝ) := by
          linarith
      _ ≤ ((((c_num * D_s - (D_a - m_plus) * w_lo + D_a - 1) / D_a : ℕ) : ℝ)) / (D_s : ℝ) :=
          div_le_div_of_nonneg_right (hceil_Da _) hDsR.le
  · have hmp_lt : m_plus ≤ D_a := by omega
    have hslope_np : (m_plus : ℝ) / (D_a : ℝ) - 1 ≤ 0 := by
      have : (m_plus : ℝ) ≤ (D_a : ℝ) := by exact_mod_cast hmp_lt
      rw [sub_nonpos, div_le_one hDaR]; exact this
    have hstep1 : (((m_plus : ℝ) / (D_a : ℝ)) - 1) * w + (c_num : ℝ) / (D_a : ℝ) ≤
        (((m_plus : ℝ) / (D_a : ℝ)) - 1) * ((w_lo : ℝ) / (D_s : ℝ)) + (c_num : ℝ) / (D_a : ℝ) := by
      have hneg : 0 ≤ -( ((m_plus : ℝ) / (D_a : ℝ)) - 1 ) := by linarith
      have := mul_le_mul_of_nonneg_left hw_lo hneg
      linarith
    have hmp_sub : ((D_a - m_plus : ℕ) : ℝ) = (D_a : ℝ) - (m_plus : ℝ) := Nat.cast_sub hmp_lt
    have hltR : (c_num : ℝ) * (D_s : ℝ) ≤ ((D_a : ℝ) - (m_plus : ℝ)) * (w_lo : ℝ) := by
      have hnat : c_num * D_s ≤ (D_a - m_plus) * w_lo := by omega
      have : ((c_num * D_s : ℕ) : ℝ) ≤ (((D_a - m_plus) * w_lo : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at this; rwa [hmp_sub] at this
    have hnonpos : (((m_plus : ℝ) / (D_a : ℝ)) - 1) * ((w_lo : ℝ) / (D_s : ℝ)) +
        (c_num : ℝ) / (D_a : ℝ) ≤ 0 := by
      have hrew : (((m_plus : ℝ) / (D_a : ℝ)) - 1) * ((w_lo : ℝ) / (D_s : ℝ)) + (c_num : ℝ) / (D_a : ℝ) =
          ((c_num : ℝ) * (D_s : ℝ) - ((D_a : ℝ) - (m_plus : ℝ)) * (w_lo : ℝ)) / ((D_a : ℝ) * (D_s : ℝ)) := by
        field_simp [hDaR.ne', hDsR.ne']; ring
      rw [hrew]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    simp only [Nat.cast_zero, zero_div]
    linarith

/-! ## Section 10: Unconditional Zero-Oracle Collatz-Wielandt Certification & Crossing -/

structure ZeroOracleCert where
  b : ℕ
  gn : ℕ
  gd : ℕ
  M : ℕ
  N : ℕ
  tn : ℕ
  td : ℕ
  D_v : ℕ
  V_min : ℕ
  V_max : ℕ
  rho_num : ℕ
  rho_den : ℕ
  V : BinTree ℕ

def sumChildVAux (b M : ℕ) (V : BinTree ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => sumChildVAux b M V i r + V.get ((i + r * M) / b)

def rowPosNegAux (sinTab : BinTree ℕ) (tanTab : BinTree (ℕ × ℕ))
    (c : ZeroOracleCert) (i v_base : ℕ) : ℕ → ℕ × ℕ
  | 0 => (v_base * D_s, 0)
  | r + 1 =>
    let prev := rowPosNegAux sinTab tanTab c i v_base r
    let j := (i + r * c.M) / c.b
    let v_r := c.V.get j
    let wb := wCellBounds sinTab c.b c.gn c.gd c.M i r
    let p_ub := gEpsUpperBound tanTab c.N wb.1 wb.2
    let p_add := p_ub * v_r
    if v_base ≤ v_r then
      (prev.1 + p_add + wb.2 * (v_r - v_base), prev.2)
    else
      (prev.1 + p_add, prev.2 + wb.1 * (v_base - v_r))

def checkZeroOracleRow (sinTab : BinTree ℕ) (tanTab : BinTree (ℕ × ℕ))
    (c : ZeroOracleCert) (i v_i : ℕ) : Bool :=
  Nat.ble c.V_min v_i &&
  Nat.ble v_i c.V_max &&
  let v_base := sumChildVAux c.b c.M c.V i c.b / c.b
  let pn := rowPosNegAux sinTab tanTab c i v_base c.b
  Nat.ble (pn.1 * c.rho_den) (c.rho_num * D_s * v_i + pn.2 * c.rho_den)

def checkZeroOracleCrossing (c : ZeroOracleCert) : Bool :=
  let rho_D := (c.rho_num * D_a + c.rho_den - 1) / c.rho_den
  Nat.blt (c.N * c.tn) 1048576 &&
  Nat.blt (powUpper rho_D D_a (c.N * c.tn)) (D_a * c.b ^ (3 * c.tn - c.td))

noncomputable def vStep (c : ZeroOracleCert) (t : ℝ) : ℝ :=
  (c.V.get (Nat.floor ((c.M : ℝ) * t)) : ℝ) / (c.D_v : ℝ)

noncomputable def wEps (b : ℕ) (γ : ℝ) (N : ℕ) (r : ℕ) (t : ℝ) : ℝ :=
  (ruelleWShift b γ r t) ^ (1 - 1 / (N : ℝ))

private theorem rowPosNegAux_sound {sinTab : BinTree ℕ} {tanTab : BinTree (ℕ × ℕ)}
    (hSin : ∀ k ≤ G_sin,
      (sinTab.get k : ℝ) / (D_s : ℝ) ≤ Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ∧
      Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ≤ ((sinTab.get k : ℝ) + 2) / (D_s : ℝ))
    (hTanSz : 258 ≤ tanTab.size)
    (hTan : ∀ idx < tanTab.size, checkTangentEntry c.N (tanTab.get idx) = true)
    (hb : 0 < c.b) (hgd : 0 < c.gd) (hgn : c.gn ≤ c.gd) (hM : 0 < c.M)
    {i v_base : ℕ} {t : ℝ}
    (ht_lo : (i : ℝ) / (c.M : ℝ) ≤ t) (ht_hi : t < ((i + 1 : ℕ) : ℝ) / (c.M : ℝ)) :
    ∀ n : ℕ,
      let pn := rowPosNegAux sinTab tanTab c i v_base n
      (v_base : ℝ) +
        ∑ r ∈ Finset.range n,
          (ruelleWShift c.b ((c.gn : ℝ) / (c.gd : ℝ)) r t *
            ((c.V.get ((i + r * c.M) / c.b) : ℝ) - (v_base : ℝ)) +
           (wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N r t -
             ruelleWShift c.b ((c.gn : ℝ) / (c.gd : ℝ)) r t) *
            (c.V.get ((i + r * c.M) / c.b) : ℝ)) ≤
        ((pn.1 : ℝ) - (pn.2 : ℝ)) / (D_s : ℝ)
  | 0 => by
    have hDsR : (0 : ℝ) < (D_s : ℝ) := by norm_num [D_s]
    simp only [rowPosNegAux, Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero,
      sub_zero, Nat.cast_mul, mul_div_cancel_right₀ _ hDsR.ne', le_refl]
  | n + 1 => by
    have ih := rowPosNegAux_sound hSin hTanSz hTan hb hgd hgn hM (v_base := v_base) ht_lo ht_hi n
    dsimp only at ih
    rw [Finset.sum_range_succ]
    have hDsR : (0 : ℝ) < (D_s : ℝ) := by norm_num [D_s]
    set wb := wCellBounds sinTab c.b c.gn c.gd c.M i n
    have hwb := wCellBounds_sound hSin hb hgd hgn hM (r := n) ht_lo ht_hi
    dsimp only at hwb
    set wval := ruelleWShift c.b ((c.gn : ℝ) / (c.gd : ℝ)) n t
    have hw_nn : 0 ≤ wval := ruelleW_nonneg c.b _
    have hge := gEpsUpperBound_sound hTanSz hTan hw_nn hwb.1 hwb.2
    set p_ub := gEpsUpperBound tanTab c.N wb.1 wb.2
    set v_n := c.V.get ((i + n * c.M) / c.b)
    have hp_term : (wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N n t - wval) * (v_n : ℝ) ≤
        ((p_ub * v_n : ℕ) : ℝ) / (D_s : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hge (Nat.cast_nonneg v_n)
      have hrew : ((p_ub : ℝ) / (D_s : ℝ)) * (v_n : ℝ) = ((p_ub * v_n : ℕ) : ℝ) / (D_s : ℝ) := by
        push_cast; ring
      simpa only [wEps, wval, hrew] using h1
    dsimp only [rowPosNegAux]
    split_ifs with hle
    · have hsub : ((v_n - v_base : ℕ) : ℝ) = (v_n : ℝ) - (v_base : ℝ) := Nat.cast_sub hle
      have hw_term : wval * ((v_n : ℝ) - (v_base : ℝ)) ≤
          ((wb.2 * (v_n - v_base) : ℕ) : ℝ) / (D_s : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hwb.2 (by linarith [Nat.cast_nonneg (α := ℝ) (v_n - v_base), hsub] : (0 : ℝ) ≤ (v_n : ℝ) - (v_base : ℝ))
        have hrew : ((wb.2 : ℝ) / (D_s : ℝ)) * ((v_n : ℝ) - (v_base : ℝ)) =
            ((wb.2 * (v_n - v_base) : ℕ) : ℝ) / (D_s : ℝ) := by
          push_cast; rw [hsub]; ring
        linarith
      push_cast
      have hadd : (((rowPosNegAux sinTab tanTab c i v_base n).1 : ℝ) +
          (p_ub : ℝ) * (v_n : ℝ) + (wb.2 : ℝ) * ((v_n : ℝ) - (v_base : ℝ)) -
          ((rowPosNegAux sinTab tanTab c i v_base n).2 : ℝ)) / (D_s : ℝ) =
          (((rowPosNegAux sinTab tanTab c i v_base n).1 : ℝ) -
            ((rowPosNegAux sinTab tanTab c i v_base n).2 : ℝ)) / (D_s : ℝ) +
          ((p_ub * v_n : ℕ) : ℝ) / (D_s : ℝ) +
          ((wb.2 * (v_n - v_base) : ℕ) : ℝ) / (D_s : ℝ) := by
        push_cast; rw [hsub]; ring
      rw [hsub]
      linarith
    · have hle' : v_n ≤ v_base := by omega
      have hsub : ((v_base - v_n : ℕ) : ℝ) = (v_base : ℝ) - (v_n : ℝ) := Nat.cast_sub hle'
      have hw_term : wval * ((v_n : ℝ) - (v_base : ℝ)) ≤
          -(((wb.1 * (v_base - v_n) : ℕ) : ℝ) / (D_s : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right hwb.1 (by linarith [Nat.cast_nonneg (α := ℝ) (v_base - v_n), hsub] : (0 : ℝ) ≤ (v_base : ℝ) - (v_n : ℝ))
        have hrew : ((wb.1 : ℝ) / (D_s : ℝ)) * ((v_base : ℝ) - (v_n : ℝ)) =
            ((wb.1 * (v_base - v_n) : ℕ) : ℝ) / (D_s : ℝ) := by
          push_cast; rw [hsub]; ring
        linarith
      push_cast
      have hadd : (((rowPosNegAux sinTab tanTab c i v_base n).1 : ℝ) +
          (p_ub : ℝ) * (v_n : ℝ) -
          (((rowPosNegAux sinTab tanTab c i v_base n).2 : ℝ) +
            (wb.1 : ℝ) * ((v_base : ℝ) - (v_n : ℝ)))) / (D_s : ℝ) =
          (((rowPosNegAux sinTab tanTab c i v_base n).1 : ℝ) -
            ((rowPosNegAux sinTab tanTab c i v_base n).2 : ℝ)) / (D_s : ℝ) +
          ((p_ub * v_n : ℕ) : ℝ) / (D_s : ℝ) -
          ((wb.1 * (v_base - v_n) : ℕ) : ℝ) / (D_s : ℝ) := by
        push_cast; rw [hsub]; ring
      rw [hsub]
      linarith

theorem zeroOracle_ruelleOp_step {sinTab : BinTree ℕ} {tanTab : BinTree (ℕ × ℕ)}
    {c : ZeroOracleCert}
    (hSin : ∀ k ≤ G_sin,
      (sinTab.get k : ℝ) / (D_s : ℝ) ≤ Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ∧
      Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ≤ ((sinTab.get k : ℝ) + 2) / (D_s : ℝ))
    (hTanSz : 258 ≤ tanTab.size)
    (hTan : ∀ idx < tanTab.size, checkTangentEntry c.N (tanTab.get idx) = true)
    (hb : 0 < c.b) (hgd : 0 < c.gd) (hgn : c.gn ≤ c.gd) (hM : 0 < c.M)
    (hDv : 0 < c.D_v) (hRhoDen : 0 < c.rho_den)
    (hVwf : c.V.wf) (hVsz : c.V.size = c.M)
    (hAll : c.V.allIdx (checkZeroOracleRow sinTab tanTab c) 0 = true) :
    (∀ t : ℝ, 0 ≤ t → t < 1 →
      (c.V_min : ℝ) / (c.D_v : ℝ) ≤ vStep c t ∧
      vStep c t ≤ (c.V_max : ℝ) / (c.D_v : ℝ)) ∧
    (∀ t : ℝ, 0 ≤ t → t < 1 →
      ruelleOp c.b (wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N) (vStep c) t ≤
        ((c.rho_num : ℝ) / (c.rho_den : ℝ)) * vStep c t) := by
  have hMR : (0 : ℝ) < (c.M : ℝ) := Nat.cast_pos.mpr hM
  have hDvR : (0 : ℝ) < (c.D_v : ℝ) := Nat.cast_pos.mpr hDv
  have hbR : (0 : ℝ) < (c.b : ℝ) := Nat.cast_pos.mpr hb
  have hDsR : (0 : ℝ) < (D_s : ℝ) := by norm_num [D_s]
  have hRhoDenR : (0 : ℝ) < (c.rho_den : ℝ) := Nat.cast_pos.mpr hRhoDen
  have hrow : ∀ i < c.M, checkZeroOracleRow sinTab tanTab c i (c.V.get i) = true := by
    intro i hi
    have := BinTree.allIdx_sound c.V 0 hVwf hAll i (by omega)
    simpa using this
  constructor
  · intro t ht0 ht1
    set i := Nat.floor ((c.M : ℝ) * t)
    have hi_lt : i < c.M := (Nat.floor_lt (by positivity)).mpr (by nlinarith)
    have hr := hrow i hi_lt
    unfold checkZeroOracleRow at hr
    simp only [Bool.and_eq_true, Nat.ble_eq] at hr
    unfold vStep
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hr.1.1) hDvR.le,
           div_le_div_of_nonneg_right (by exact_mod_cast hr.1.2) hDvR.le⟩
  · intro t ht0 ht1
    set i := Nat.floor ((c.M : ℝ) * t)
    have hi_lt : i < c.M := (Nat.floor_lt (by positivity)).mpr (by nlinarith)
    have ht_lo : (i : ℝ) / (c.M : ℝ) ≤ t := by
      rw [div_le_iff₀ hMR]; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (c.M : ℝ) * t)]
    have ht_hi : t < ((i + 1 : ℕ) : ℝ) / (c.M : ℝ) := by
      rw [lt_div_iff₀ hMR]; push_cast; linarith [Nat.lt_floor_add_one ((c.M : ℝ) * t)]
    have hr := hrow i hi_lt
    unfold checkZeroOracleRow at hr
    simp only [Bool.and_eq_true, Nat.ble_eq] at hr
    rcases hr with ⟨_, hcheck⟩
    set v_base := sumChildVAux c.b c.M c.V i c.b / c.b
    set pn := rowPosNegAux sinTab tanTab c i v_base c.b
    have hcell_child : ∀ r ∈ Finset.range c.b,
        Nat.floor ((c.M : ℝ) * ((t + (r : ℝ)) / (c.b : ℝ))) = (i + r * c.M) / c.b := by
      intro r _
      set j := (i + r * c.M) / c.b
      have hq := Nat.div_add_mod (i + r * c.M) c.b
      have hmod := Nat.mod_lt (i + r * c.M) hb
      have hlo_j : (j : ℝ) ≤ (c.M : ℝ) * ((t + (r : ℝ)) / (c.b : ℝ)) := by
        have h1 : (j : ℝ) ≤ ((i : ℝ) + (r : ℝ) * (c.M : ℝ)) / (c.b : ℝ) := by
          rw [le_div_iff₀ hbR]
          have : c.b * j ≤ i + r * c.M := Nat.mul_div_le (i + r * c.M) c.b
          have hR : (c.b : ℝ) * (j : ℝ) ≤ (i : ℝ) + (r : ℝ) * (c.M : ℝ) := by exact_mod_cast this
          linarith
        have h2 : (i : ℝ) ≤ (c.M : ℝ) * t := by
          have := (div_le_iff₀ hMR).mp ht_lo; linarith
        have h3 : ((i : ℝ) + (r : ℝ) * (c.M : ℝ)) / (c.b : ℝ) ≤
            (c.M : ℝ) * ((t + (r : ℝ)) / (c.b : ℝ)) := by
          have : (c.M : ℝ) * ((t + (r : ℝ)) / (c.b : ℝ)) =
              ((c.M : ℝ) * t + (r : ℝ) * (c.M : ℝ)) / (c.b : ℝ) := by ring
          rw [this]; exact div_le_div_of_nonneg_right (by linarith) hbR.le
        linarith
      have hhi_j : (c.M : ℝ) * ((t + (r : ℝ)) / (c.b : ℝ)) < ((j + 1 : ℕ) : ℝ) := by
        have h1 : (i + 1 + r * c.M : ℕ) ≤ c.b * (j + 1) := by
          change c.b * j + (i + r * c.M) % c.b = i + r * c.M at hq
          rw [Nat.mul_add, mul_one]; omega
        have h1R : (i : ℝ) + 1 + (r : ℝ) * (c.M : ℝ) ≤ (c.b : ℝ) * ((j + 1 : ℕ) : ℝ) := by
          exact_mod_cast h1
        have h2 : (c.M : ℝ) * t < (i : ℝ) + 1 := by
          have := (lt_div_iff₀ hMR).mp ht_hi; push_cast at this; linarith
        have h3 : (c.M : ℝ) * ((t + (r : ℝ)) / (c.b : ℝ)) =
            ((c.M : ℝ) * t + (r : ℝ) * (c.M : ℝ)) / (c.b : ℝ) := by ring
        rw [h3, div_lt_iff₀ hbR]
        linarith
      exact (Nat.floor_eq_iff (by positivity)).mpr ⟨hlo_j, by push_cast at hhi_j ⊢; exact hhi_j⟩
    -- Rewrite ruelleOp using Parseval identity
    unfold ruelleOp
    have hsum_step :
        ∑ r ∈ Finset.range c.b,
          wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N r t * vStep c ((t + (r : ℝ)) / (c.b : ℝ)) =
        ((v_base : ℝ) +
          ∑ r ∈ Finset.range c.b,
            (ruelleWShift c.b ((c.gn : ℝ) / (c.gd : ℝ)) r t *
              ((c.V.get ((i + r * c.M) / c.b) : ℝ) - (v_base : ℝ)) +
             (wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N r t -
               ruelleWShift c.b ((c.gn : ℝ) / (c.gd : ℝ)) r t) *
              (c.V.get ((i + r * c.M) / c.b) : ℝ))) / (c.D_v : ℝ) := by
      have hparseval := sum_ruelleWShift_eq_one hb ((c.gn : ℝ) / (c.gd : ℝ)) t
      have hnum :
          ∑ r ∈ Finset.range c.b,
            wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N r t *
              (c.V.get ((i + r * c.M) / c.b) : ℝ) =
          (v_base : ℝ) +
            ∑ r ∈ Finset.range c.b,
              (ruelleWShift c.b ((c.gn : ℝ) / (c.gd : ℝ)) r t *
                ((c.V.get ((i + r * c.M) / c.b) : ℝ) - (v_base : ℝ)) +
               (wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N r t -
                 ruelleWShift c.b ((c.gn : ℝ) / (c.gd : ℝ)) r t) *
                (c.V.get ((i + r * c.M) / c.b) : ℝ)) := by
        have hsplit : ∀ r ∈ Finset.range c.b,
            ruelleWShift c.b ((c.gn : ℝ) / (c.gd : ℝ)) r t *
              ((c.V.get ((i + r * c.M) / c.b) : ℝ) - (v_base : ℝ)) +
            (wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N r t -
              ruelleWShift c.b ((c.gn : ℝ) / (c.gd : ℝ)) r t) *
              (c.V.get ((i + r * c.M) / c.b) : ℝ) =
            wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N r t *
              (c.V.get ((i + r * c.M) / c.b) : ℝ) -
            ruelleWShift c.b ((c.gn : ℝ) / (c.gd : ℝ)) r t * (v_base : ℝ) := by
          intro r _; ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, hparseval, one_mul]
        ring
      rw [← hnum, Finset.sum_div]
      apply Finset.sum_congr rfl; intro r hr
      unfold vStep
      rw [hcell_child r hr]; ring
    rw [hsum_step]
    have hpn_le := rowPosNegAux_sound hSin hTanSz hTan hb hgd hgn hM (v_base := v_base) ht_lo ht_hi c.b
    dsimp only at hpn_le
    have hcheckR : ((pn.1 : ℝ) - (pn.2 : ℝ)) / (D_s : ℝ) ≤
        ((c.rho_num : ℝ) / (c.rho_den : ℝ)) * (c.V.get i : ℝ) := by
      have hnatR : (pn.1 : ℝ) * (c.rho_den : ℝ) ≤
          (c.rho_num : ℝ) * (D_s : ℝ) * (c.V.get i : ℝ) + (pn.2 : ℝ) * (c.rho_den : ℝ) := by
        exact_mod_cast hcheck
      rw [div_le_iff₀ hDsR]
      have h1 : ((pn.1 : ℝ) - (pn.2 : ℝ)) * (c.rho_den : ℝ) ≤
          (c.rho_num : ℝ) * (c.V.get i : ℝ) * (D_s : ℝ) := by linarith
      have h2 := (le_div_iff₀ hRhoDenR).mpr h1
      have hrew : (c.rho_num : ℝ) * (c.V.get i : ℝ) * (D_s : ℝ) / (c.rho_den : ℝ) =
          (c.rho_num : ℝ) / (c.rho_den : ℝ) * (c.V.get i : ℝ) * (D_s : ℝ) := by ring
      linarith
    unfold vStep
    have hcomb := le_trans hpn_le hcheckR
    have hdiv := div_le_div_of_nonneg_right hcomb hDvR.le
    have hrew : ((c.rho_num : ℝ) / (c.rho_den : ℝ)) * (c.V.get i : ℝ) / (c.D_v : ℝ) =
        ((c.rho_num : ℝ) / (c.rho_den : ℝ)) * ((c.V.get i : ℝ) / (c.D_v : ℝ)) := by ring
    linarith

/-- Unconditional continuous Ruelle operator iteration bound with ZERO `henv` hypothesis. -/
theorem zeroOracle_continuous_ruelleOp_iter {sinTab : BinTree ℕ} {tanTab : BinTree (ℕ × ℕ)}
    {c : ZeroOracleCert}
    (hSin : ∀ k ≤ G_sin,
      (sinTab.get k : ℝ) / (D_s : ℝ) ≤ Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ∧
      Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ≤ ((sinTab.get k : ℝ) + 2) / (D_s : ℝ))
    (hTanSz : 258 ≤ tanTab.size)
    (hTan : ∀ idx < tanTab.size, checkTangentEntry c.N (tanTab.get idx) = true)
    (hb : 0 < c.b) (hgd : 0 < c.gd) (hgn : c.gn ≤ c.gd) (hM : 0 < c.M)
    (hDv : 0 < c.D_v) (hVmin : 0 < c.V_min) (hRhoDen : 0 < c.rho_den)
    (hVwf : c.V.wf) (hVsz : c.V.size = c.M)
    (hAll : c.V.allIdx (checkZeroOracleRow sinTab tanTab c) 0 = true) :
    ∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (ruelleOp c.b (wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N))^[m] (fun _ => 1) t ≤
        ((c.rho_num : ℝ) / (c.rho_den : ℝ)) ^ m * ((c.V_max : ℝ) / (c.V_min : ℝ)) := by
  have ⟨hbounds, hstep⟩ :=
    zeroOracle_ruelleOp_step hSin hTanSz hTan hb hgd hgn hM hDv hRhoDen hVwf hVsz hAll
  have hDvR : (0 : ℝ) < (c.D_v : ℝ) := Nat.cast_pos.mpr hDv
  have hVminR : (0 : ℝ) < (c.V_min : ℝ) := Nat.cast_pos.mpr hVmin
  have hbR : (0 : ℝ) < (c.b : ℝ) := Nat.cast_pos.mpr hb
  have hmono : ∀ (f g : ℝ → ℝ), (∀ t, 0 ≤ t → t < 1 → f t ≤ g t) →
      ∀ t, 0 ≤ t → t < 1 →
        ruelleOp c.b (wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N) f t ≤
        ruelleOp c.b (wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N) g t := by
    intro f g hfg t ht0 ht1
    unfold ruelleOp
    apply Finset.sum_le_sum; intro r hr
    have hr_lt : r < c.b := Finset.mem_range.mp hr
    have ht'_nn : 0 ≤ (t + (r : ℝ)) / (c.b : ℝ) := by positivity
    have ht'_lt : (t + (r : ℝ)) / (c.b : ℝ) < 1 := by
      rw [div_lt_one hbR]
      have : (r : ℝ) + 1 ≤ (c.b : ℝ) := by exact_mod_cast hr_lt
      linarith
    have hw_nn : 0 ≤ wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N r t :=
      Real.rpow_nonneg (ruelleW_nonneg c.b _) _
    exact mul_le_mul_of_nonneg_left (hfg _ ht'_nn ht'_lt) hw_nn
  have hscale : ∀ (α : ℝ) (f : ℝ → ℝ) (t : ℝ),
      ruelleOp c.b (wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N) (fun x => α * f x) t =
      α * ruelleOp c.b (wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N) f t := by
    intro α f t
    unfold ruelleOp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _; ring
  have hiter_v : ∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (ruelleOp c.b (wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N))^[m] (vStep c) t ≤
        ((c.rho_num : ℝ) / (c.rho_den : ℝ)) ^ m * vStep c t := by
    intro m
    induction m with
    | zero => intro t _ _; simp
    | succ k ih =>
      intro t ht0 ht1
      rw [Function.iterate_succ_apply']
      have h1 := hmono _ _ ih t ht0 ht1
      rw [hscale] at h1
      have h2 := mul_le_mul_of_nonneg_left (hstep t ht0 ht1) (by positivity : (0 : ℝ) ≤ ((c.rho_num : ℝ) / (c.rho_den : ℝ)) ^ k)
      have hpow : ((c.rho_num : ℝ) / (c.rho_den : ℝ)) ^ (k + 1) * vStep c t =
          ((c.rho_num : ℝ) / (c.rho_den : ℝ)) ^ k * (((c.rho_num : ℝ) / (c.rho_den : ℝ)) * vStep c t) := by
        rw [pow_succ]; ring
      linarith
  have hiter_mono : ∀ m : ℕ, ∀ (f g : ℝ → ℝ), (∀ t, 0 ≤ t → t < 1 → f t ≤ g t) →
      ∀ t, 0 ≤ t → t < 1 →
        (ruelleOp c.b (wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N))^[m] f t ≤
        (ruelleOp c.b (wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N))^[m] g t := by
    intro m
    induction m with
    | zero => intro f g hfg t ht0 ht1; exact hfg t ht0 ht1
    | succ k ih =>
      intro f g hfg t ht0 ht1
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hmono _ _ (ih f g hfg) t ht0 ht1
  have hiter_scale : ∀ m : ℕ, ∀ (α : ℝ) (f : ℝ → ℝ) (t : ℝ),
      (ruelleOp c.b (wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N))^[m] (fun x => α * f x) t =
      α * (ruelleOp c.b (wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N))^[m] f t := by
    intro m
    induction m with
    | zero => intro α f t; rfl
    | succ k ih =>
      intro α f t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hfun : (ruelleOp c.b (wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N))^[k] (fun x => α * f x) =
          fun x => α * (ruelleOp c.b (wEps c.b ((c.gn : ℝ) / (c.gd : ℝ)) c.N))^[k] f x := by
        funext x; exact ih α f x
      rw [hfun, hscale]
  intro m t ht0 ht1
  have h1_le : ∀ x, 0 ≤ x → x < 1 → (1 : ℝ) ≤ ((c.D_v : ℝ) / (c.V_min : ℝ)) * vStep c x := by
    intro x hx0 hx1
    have hlb := (hbounds x hx0 hx1).1
    have hmul := mul_le_mul_of_nonneg_left hlb (by positivity : (0 : ℝ) ≤ (c.D_v : ℝ) / (c.V_min : ℝ))
    have hcancel : ((c.D_v : ℝ) / (c.V_min : ℝ)) * ((c.V_min : ℝ) / (c.D_v : ℝ)) = 1 := by
      field_simp [hDvR.ne', hVminR.ne']
    linarith
  have hm1 := hiter_mono m (fun _ => 1) (fun x => ((c.D_v : ℝ) / (c.V_min : ℝ)) * vStep c x) h1_le t ht0 ht1
  rw [hiter_scale] at hm1
  have hm2 := mul_le_mul_of_nonneg_left (hiter_v m t ht0 ht1) (by positivity : (0 : ℝ) ≤ (c.D_v : ℝ) / (c.V_min : ℝ))
  have hm3 := mul_le_mul_of_nonneg_left (hbounds t ht0 ht1).2
    (by positivity : (0 : ℝ) ≤ ((c.D_v : ℝ) / (c.V_min : ℝ)) * ((c.rho_num : ℝ) / (c.rho_den : ℝ)) ^ m)
  have hrew : ((c.D_v : ℝ) / (c.V_min : ℝ)) * ((c.rho_num : ℝ) / (c.rho_den : ℝ)) ^ m *
      ((c.V_max : ℝ) / (c.D_v : ℝ)) =
      ((c.rho_num : ℝ) / (c.rho_den : ℝ)) ^ m * ((c.V_max : ℝ) / (c.V_min : ℝ)) := by
    field_simp [hDvR.ne', hVminR.ne']
  linarith

/-- Crossing theorem: `checkZeroOracleCrossing c = true` implies
    `∀ h ≤ N * (log ρ / log b), 1 / (3 - h) < tn / td`. -/
theorem zeroOracle_crossing {c : ZeroOracleCert}
    (hb2 : 2 ≤ c.b) (hN : 0 < c.N) (htn : 0 < c.tn) (htd : 0 < c.td)
    (htd3 : c.td < 3 * c.tn) (hRhoNum : 0 < c.rho_num) (hRhoDen : 0 < c.rho_den)
    (hCross : checkZeroOracleCrossing c = true) :
    ∀ h : ℝ, h ≤ (c.N : ℝ) * (Real.log ((c.rho_num : ℝ) / (c.rho_den : ℝ)) / Real.log (c.b : ℝ)) →
      1 / (3 - h) < (c.tn : ℝ) / (c.td : ℝ) := by
  unfold checkZeroOracleCrossing at hCross
  simp only [Bool.and_eq_true, Nat.blt_eq] at hCross
  rcases hCross with ⟨hNtn_lt, hCross⟩
  have hDa_pos : 0 < D_a := by norm_num [D_a]
  have hDaR : (0 : ℝ) < (D_a : ℝ) := by norm_num [D_a]
  have hRhoDenR : (0 : ℝ) < (c.rho_den : ℝ) := Nat.cast_pos.mpr hRhoDen
  have hRhoPos : (0 : ℝ) < (c.rho_num : ℝ) / (c.rho_den : ℝ) := by positivity
  have hb_gt1 : (1 : ℝ) < (c.b : ℝ) := by exact_mod_cast (by omega : 1 < c.b)
  have hlogb_pos : 0 < Real.log (c.b : ℝ) := Real.log_pos hb_gt1
  set rho_D := (c.rho_num * D_a + c.rho_den - 1) / c.rho_den
  have hrho_le : (c.rho_num : ℝ) / (c.rho_den : ℝ) ≤ (rho_D : ℝ) / (D_a : ℝ) := by
    have hceil := real_le_nat_ceil (c.rho_num * D_a) c.rho_den hRhoDen
    have heq : c.rho_num * D_a + (c.rho_den - 1) = c.rho_num * D_a + c.rho_den - 1 := by omega
    rw [heq] at hceil
    rw [le_div_iff₀ hDaR]
    calc (c.rho_num : ℝ) / (c.rho_den : ℝ) * (D_a : ℝ)
        = ((c.rho_num * D_a : ℕ) : ℝ) / (c.rho_den : ℝ) := by push_cast; ring
      _ ≤ (rho_D : ℝ) := hceil
  have hpow_lt : ((c.rho_num : ℝ) / (c.rho_den : ℝ)) ^ (c.N * c.tn) <
      (c.b : ℝ) ^ (3 * c.tn - c.td) := by
    have h1 : ((c.rho_num : ℝ) / (c.rho_den : ℝ)) ^ (c.N * c.tn) ≤
        ((rho_D : ℝ) / (D_a : ℝ)) ^ (c.N * c.tn) :=
      pow_le_pow_left₀ hRhoPos.le hrho_le _
    have h2 : ((rho_D : ℝ) / (D_a : ℝ)) ^ (c.N * c.tn) ≤
        (powUpper rho_D D_a (c.N * c.tn) : ℝ) / (D_a : ℝ) :=
      powUpper_sound hDa_pos hNtn_lt
    have h3 : (powUpper rho_D D_a (c.N * c.tn) : ℝ) / (D_a : ℝ) <
        (c.b : ℝ) ^ (3 * c.tn - c.td) := by
      rw [div_lt_iff₀ hDaR]
      have hnatR : (powUpper rho_D D_a (c.N * c.tn) : ℝ) <
          (D_a : ℝ) * (c.b : ℝ) ^ (3 * c.tn - c.td) := by exact_mod_cast hCross
      linarith
    linarith
  have hlog_lt := Real.log_lt_log (pow_pos hRhoPos _) hpow_lt
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  have hsub_cast : ((3 * c.tn - c.td : ℕ) : ℝ) = 3 * (c.tn : ℝ) - (c.td : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hsub_cast, Nat.cast_mul] at hlog_lt
  have htnR : (0 : ℝ) < (c.tn : ℝ) := Nat.cast_pos.mpr htn
  have htdR : (0 : ℝ) < (c.td : ℝ) := Nat.cast_pos.mpr htd
  have hbound : (c.N : ℝ) * (Real.log ((c.rho_num : ℝ) / (c.rho_den : ℝ)) / Real.log (c.b : ℝ)) <
      3 - (c.td : ℝ) / (c.tn : ℝ) := by
    have hdiv : ((c.N : ℝ) * (c.tn : ℝ) * Real.log ((c.rho_num : ℝ) / (c.rho_den : ℝ))) /
        ((c.tn : ℝ) * Real.log (c.b : ℝ)) <
        ((3 * (c.tn : ℝ) - (c.td : ℝ)) * Real.log (c.b : ℝ)) / ((c.tn : ℝ) * Real.log (c.b : ℝ)) :=
      div_lt_div_of_pos_right hlog_lt (mul_pos htnR hlogb_pos)
    have hlhs : ((c.N : ℝ) * (c.tn : ℝ) * Real.log ((c.rho_num : ℝ) / (c.rho_den : ℝ))) /
        ((c.tn : ℝ) * Real.log (c.b : ℝ)) =
        (c.N : ℝ) * (Real.log ((c.rho_num : ℝ) / (c.rho_den : ℝ)) / Real.log (c.b : ℝ)) := by
      field_simp [htnR.ne', hlogb_pos.ne']
    have hrhs : ((3 * (c.tn : ℝ) - (c.td : ℝ)) * Real.log (c.b : ℝ)) / ((c.tn : ℝ) * Real.log (c.b : ℝ)) =
        3 - (c.td : ℝ) / (c.tn : ℝ) := by
      field_simp [htnR.ne', hlogb_pos.ne']
    linarith
  intro h hh
  have h3h_gt : (c.td : ℝ) / (c.tn : ℝ) < 3 - h := by linarith
  have h3h_pos : 0 < 3 - h := lt_trans (by positivity) h3h_gt
  rw [div_lt_div_iff₀ h3h_pos htdR]
  have := (div_lt_iff₀ htnR).mp h3h_gt
  linarith

end H4Quad.CWZeroOracle

namespace H4Quad.CW17ZeroOracle.Part1a
open H4Quad.CWZeroOracle

/-! ## Universal Certified Sine Table (`G = 1024`, `D_s = 10^8`) -/
private def sinTab_ch0 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 0) (BinTree.leaf 153397)) (BinTree.node 2 (BinTree.leaf 306795) (BinTree.leaf 460192))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 613588) (BinTree.leaf 766982)) (BinTree.node 2 (BinTree.leaf 920375) (BinTree.leaf 1073765)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1227153) (BinTree.leaf 1380538)) (BinTree.node 2 (BinTree.leaf 1533920) (BinTree.leaf 1687298))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1840672) (BinTree.leaf 1994042)) (BinTree.node 2 (BinTree.leaf 2147408) (BinTree.leaf 2300768))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 2454122) (BinTree.leaf 2607471)) (BinTree.node 2 (BinTree.leaf 2760814) (BinTree.leaf 2914150))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 3067480) (BinTree.leaf 3220802)) (BinTree.node 2 (BinTree.leaf 3374117) (BinTree.leaf 3527423)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 3680722) (BinTree.leaf 3834011)) (BinTree.node 2 (BinTree.leaf 3987292) (BinTree.leaf 4140564))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 4293825) (BinTree.leaf 4447077)) (BinTree.node 2 (BinTree.leaf 4600318) (BinTree.leaf 4753548)))))

private def sinTab_ch1 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 4906767) (BinTree.leaf 5059974)) (BinTree.node 2 (BinTree.leaf 5213170) (BinTree.leaf 5366353))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 5519524) (BinTree.leaf 5672682)) (BinTree.node 2 (BinTree.leaf 5825826) (BinTree.leaf 5978957)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 6132073) (BinTree.leaf 6285175)) (BinTree.node 2 (BinTree.leaf 6438263) (BinTree.leaf 6591335))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 6744391) (BinTree.leaf 6897432)) (BinTree.node 2 (BinTree.leaf 7050457) (BinTree.leaf 7203465))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 7356456) (BinTree.leaf 7509430)) (BinTree.node 2 (BinTree.leaf 7662386) (BinTree.leaf 7815324))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 7968243) (BinTree.leaf 8121144)) (BinTree.node 2 (BinTree.leaf 8274026) (BinTree.leaf 8426888)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 8579731) (BinTree.leaf 8732553)) (BinTree.node 2 (BinTree.leaf 8885355) (BinTree.leaf 9038136))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 9190895) (BinTree.leaf 9343633)) (BinTree.node 2 (BinTree.leaf 9496349) (BinTree.leaf 9649043)))))

private def sinTab_ch2 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 9801714) (BinTree.leaf 9954361)) (BinTree.node 2 (BinTree.leaf 10106986) (BinTree.leaf 10259586))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 10412163) (BinTree.leaf 10564715)) (BinTree.node 2 (BinTree.leaf 10717242) (BinTree.leaf 10869744)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 11022220) (BinTree.leaf 11174671)) (BinTree.node 2 (BinTree.leaf 11327095) (BinTree.leaf 11479492))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 11631863) (BinTree.leaf 11784206)) (BinTree.node 2 (BinTree.leaf 11936521) (BinTree.leaf 12088808))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 12241067) (BinTree.leaf 12393297)) (BinTree.node 2 (BinTree.leaf 12545498) (BinTree.leaf 12697669))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 12849811) (BinTree.leaf 13001922)) (BinTree.node 2 (BinTree.leaf 13154002) (BinTree.leaf 13306052)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 13458070) (BinTree.leaf 13610057)) (BinTree.node 2 (BinTree.leaf 13762012) (BinTree.leaf 13913934))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 14065823) (BinTree.leaf 14217680)) (BinTree.node 2 (BinTree.leaf 14369503) (BinTree.leaf 14521292)))))

private def sinTab_ch3 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 14673047) (BinTree.leaf 14824767)) (BinTree.node 2 (BinTree.leaf 14976453) (BinTree.leaf 15128103))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 15279718) (BinTree.leaf 15431297)) (BinTree.node 2 (BinTree.leaf 15582839) (BinTree.leaf 15734345)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 15885814) (BinTree.leaf 16037245)) (BinTree.node 2 (BinTree.leaf 16188639) (BinTree.leaf 16339994))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 16491312) (BinTree.leaf 16642590)) (BinTree.node 2 (BinTree.leaf 16793829) (BinTree.leaf 16945029))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 17096188) (BinTree.leaf 17247308)) (BinTree.node 2 (BinTree.leaf 17398387) (BinTree.leaf 17549425))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 17700422) (BinTree.leaf 17851377)) (BinTree.node 2 (BinTree.leaf 18002290) (BinTree.leaf 18153160)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 18303988) (BinTree.leaf 18454773)) (BinTree.node 2 (BinTree.leaf 18605515) (BinTree.leaf 18756212))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 18906866) (BinTree.leaf 19057475)) (BinTree.node 2 (BinTree.leaf 19208039) (BinTree.leaf 19358558)))))

private def sinTab_ch4 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 19509032) (BinTree.leaf 19659459)) (BinTree.node 2 (BinTree.leaf 19809841) (BinTree.leaf 19960175))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 20110463) (BinTree.leaf 20260703)) (BinTree.node 2 (BinTree.leaf 20410896) (BinTree.leaf 20561041)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 20711137) (BinTree.leaf 20861185)) (BinTree.node 2 (BinTree.leaf 21011183) (BinTree.leaf 21161132))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 21311031) (BinTree.leaf 21460881)) (BinTree.node 2 (BinTree.leaf 21610679) (BinTree.leaf 21760427))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 21910123) (BinTree.leaf 22059768)) (BinTree.node 2 (BinTree.leaf 22209362) (BinTree.leaf 22358902))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 22508391) (BinTree.leaf 22657826)) (BinTree.node 2 (BinTree.leaf 22807208) (BinTree.leaf 22956536)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 23105810) (BinTree.leaf 23255030)) (BinTree.node 2 (BinTree.leaf 23404195) (BinTree.leaf 23553305))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 23702360) (BinTree.leaf 23851359)) (BinTree.node 2 (BinTree.leaf 24000302) (BinTree.leaf 24149188)))))

private def sinTab_ch5 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 24298017) (BinTree.leaf 24446790)) (BinTree.node 2 (BinTree.leaf 24595505) (BinTree.leaf 24744161))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 24892760) (BinTree.leaf 25041300)) (BinTree.node 2 (BinTree.leaf 25189781) (BinTree.leaf 25338203)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 25486565) (BinTree.leaf 25634868)) (BinTree.node 2 (BinTree.leaf 25783110) (BinTree.leaf 25931291))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 26079411) (BinTree.leaf 26227470)) (BinTree.node 2 (BinTree.leaf 26375467) (BinTree.leaf 26523402))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 26671275) (BinTree.leaf 26819085)) (BinTree.node 2 (BinTree.leaf 26966832) (BinTree.leaf 27114515))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 27262135) (BinTree.leaf 27409690)) (BinTree.node 2 (BinTree.leaf 27557181) (BinTree.leaf 27704608)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 27851968) (BinTree.leaf 27999264)) (BinTree.node 2 (BinTree.leaf 28146493) (BinTree.leaf 28293657))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 28440753) (BinTree.leaf 28587783)) (BinTree.node 2 (BinTree.leaf 28734745) (BinTree.leaf 28881640)))))

private def sinTab_ch6 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 29028467) (BinTree.leaf 29175226)) (BinTree.node 2 (BinTree.leaf 29321916) (BinTree.leaf 29468537))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 29615088) (BinTree.leaf 29761570)) (BinTree.node 2 (BinTree.leaf 29907982) (BinTree.leaf 30054324)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 30200594) (BinTree.leaf 30346794)) (BinTree.node 2 (BinTree.leaf 30492922) (BinTree.leaf 30638979))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 30784963) (BinTree.leaf 30930876)) (BinTree.node 2 (BinTree.leaf 31076715) (BinTree.leaf 31222481))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 31368174) (BinTree.leaf 31513792)) (BinTree.node 2 (BinTree.leaf 31659337) (BinTree.leaf 31804807))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 31950203) (BinTree.leaf 32095523)) (BinTree.node 2 (BinTree.leaf 32240767) (BinTree.leaf 32385936)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 32531029) (BinTree.leaf 32676045)) (BinTree.node 2 (BinTree.leaf 32820984) (BinTree.leaf 32965846))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 33110630) (BinTree.leaf 33255336)) (BinTree.node 2 (BinTree.leaf 33399965) (BinTree.leaf 33544514)))))

private def sinTab_ch7 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 33688985) (BinTree.leaf 33833376)) (BinTree.node 2 (BinTree.leaf 33977688) (BinTree.leaf 34121920))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 34266071) (BinTree.leaf 34410142)) (BinTree.node 2 (BinTree.leaf 34554132) (BinTree.leaf 34698041)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 34841867) (BinTree.leaf 34985612)) (BinTree.node 2 (BinTree.leaf 35129275) (BinTree.leaf 35272855))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 35416352) (BinTree.leaf 35559766)) (BinTree.node 2 (BinTree.leaf 35703096) (BinTree.leaf 35846342))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 35989503) (BinTree.leaf 36132580)) (BinTree.node 2 (BinTree.leaf 36275572) (BinTree.leaf 36418478))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 36561299) (BinTree.leaf 36704034)) (BinTree.node 2 (BinTree.leaf 36846682) (BinTree.leaf 36989244)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 37131719) (BinTree.leaf 37274106)) (BinTree.node 2 (BinTree.leaf 37416406) (BinTree.leaf 37558617))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 37700740) (BinTree.leaf 37842775)) (BinTree.node 2 (BinTree.leaf 37984720) (BinTree.leaf 38126576)))))

private def sinTab_ch8 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 38268343) (BinTree.leaf 38410019)) (BinTree.node 2 (BinTree.leaf 38551605) (BinTree.leaf 38693100))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 38834504) (BinTree.leaf 38975817)) (BinTree.node 2 (BinTree.leaf 39117038) (BinTree.leaf 39258167)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 39399203) (BinTree.leaf 39540147)) (BinTree.node 2 (BinTree.leaf 39680998) (BinTree.leaf 39821756))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 39962419) (BinTree.leaf 40102989)) (BinTree.node 2 (BinTree.leaf 40243465) (BinTree.leaf 40383845))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 40524131) (BinTree.leaf 40664321)) (BinTree.node 2 (BinTree.leaf 40804416) (BinTree.leaf 40944414))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 41084317) (BinTree.leaf 41224122)) (BinTree.node 2 (BinTree.leaf 41363831) (BinTree.leaf 41503442)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 41642955) (BinTree.leaf 41782371)) (BinTree.node 2 (BinTree.leaf 41921688) (BinTree.leaf 42060907))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 42200027) (BinTree.leaf 42339047)) (BinTree.node 2 (BinTree.leaf 42477968) (BinTree.leaf 42616788)))))

private def sinTab_ch9 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 42755509) (BinTree.leaf 42894129)) (BinTree.node 2 (BinTree.leaf 43032648) (BinTree.leaf 43171065))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 43309381) (BinTree.leaf 43447596)) (BinTree.node 2 (BinTree.leaf 43585707) (BinTree.leaf 43723717)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 43861623) (BinTree.leaf 43999427)) (BinTree.node 2 (BinTree.leaf 44137126) (BinTree.leaf 44274722))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 44412214) (BinTree.leaf 44549601)) (BinTree.node 2 (BinTree.leaf 44686883) (BinTree.leaf 44824061))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 44961132) (BinTree.leaf 45098098)) (BinTree.node 2 (BinTree.leaf 45234958) (BinTree.leaf 45371712))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 45508358) (BinTree.leaf 45644898)) (BinTree.node 2 (BinTree.leaf 45781330) (BinTree.leaf 45917654)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 46053871) (BinTree.leaf 46189979)) (BinTree.node 2 (BinTree.leaf 46325978) (BinTree.leaf 46461868))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 46597649) (BinTree.leaf 46733320)) (BinTree.node 2 (BinTree.leaf 46868882) (BinTree.leaf 47004333)))))

private def sinTab_ch10 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 47139673) (BinTree.leaf 47274903)) (BinTree.node 2 (BinTree.leaf 47410021) (BinTree.leaf 47545028))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 47679922) (BinTree.leaf 47814705)) (BinTree.node 2 (BinTree.leaf 47949375) (BinTree.leaf 48083933)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 48218377) (BinTree.leaf 48352707)) (BinTree.node 2 (BinTree.leaf 48486924) (BinTree.leaf 48621027))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 48755015) (BinTree.leaf 48888889)) (BinTree.node 2 (BinTree.leaf 49022648) (BinTree.leaf 49156291))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 49289819) (BinTree.leaf 49423230)) (BinTree.node 2 (BinTree.leaf 49556526) (BinTree.leaf 49689704))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 49822766) (BinTree.leaf 49955711)) (BinTree.node 2 (BinTree.leaf 50088538) (BinTree.leaf 50221247)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 50353838) (BinTree.leaf 50486310)) (BinTree.node 2 (BinTree.leaf 50618664) (BinTree.leaf 50750899))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 50883014) (BinTree.leaf 51015009)) (BinTree.node 2 (BinTree.leaf 51146885) (BinTree.leaf 51278640)))))

private def sinTab_ch11 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 51410274) (BinTree.leaf 51541787)) (BinTree.node 2 (BinTree.leaf 51673179) (BinTree.leaf 51804450))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 51935598) (BinTree.leaf 52066625)) (BinTree.node 2 (BinTree.leaf 52197529) (BinTree.leaf 52328310)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 52458968) (BinTree.leaf 52589502)) (BinTree.node 2 (BinTree.leaf 52719913) (BinTree.leaf 52850200))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 52980362) (BinTree.leaf 53110400)) (BinTree.node 2 (BinTree.leaf 53240312) (BinTree.leaf 53370100))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 53499761) (BinTree.leaf 53629297)) (BinTree.node 2 (BinTree.leaf 53758707) (BinTree.leaf 53887990))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 54017147) (BinTree.leaf 54146176)) (BinTree.node 2 (BinTree.leaf 54275078) (BinTree.leaf 54403852)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 54532498) (BinTree.leaf 54661016)) (BinTree.node 2 (BinTree.leaf 54789405) (BinTree.leaf 54917666))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 55045797) (BinTree.leaf 55173798)) (BinTree.node 2 (BinTree.leaf 55301670) (BinTree.leaf 55429412)))))

private def sinTab_ch12 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 55557023) (BinTree.leaf 55684503)) (BinTree.node 2 (BinTree.leaf 55811853) (BinTree.leaf 55939071))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 56066157) (BinTree.leaf 56193112)) (BinTree.node 2 (BinTree.leaf 56319934) (BinTree.leaf 56446624)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 56573181) (BinTree.leaf 56699604)) (BinTree.node 2 (BinTree.leaf 56825895) (BinTree.leaf 56952051))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 57078074) (BinTree.leaf 57203962)) (BinTree.node 2 (BinTree.leaf 57329716) (BinTree.leaf 57455335))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 57580819) (BinTree.leaf 57706167)) (BinTree.node 2 (BinTree.leaf 57831379) (BinTree.leaf 57956455))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 58081395) (BinTree.leaf 58206198)) (BinTree.node 2 (BinTree.leaf 58330865) (BinTree.leaf 58455394)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 58579785) (BinTree.leaf 58704039)) (BinTree.node 2 (BinTree.leaf 58828154) (BinTree.leaf 58952131))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 59075970) (BinTree.leaf 59199669)) (BinTree.node 2 (BinTree.leaf 59323229) (BinTree.leaf 59446649)))))

private def sinTab_ch13 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 59569930) (BinTree.leaf 59693070)) (BinTree.node 2 (BinTree.leaf 59816070) (BinTree.leaf 59938929))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 60061647) (BinTree.leaf 60184224)) (BinTree.node 2 (BinTree.leaf 60306659) (BinTree.leaf 60428953)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 60551104) (BinTree.leaf 60673112)) (BinTree.node 2 (BinTree.leaf 60794978) (BinTree.leaf 60916701))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 61038280) (BinTree.leaf 61159716)) (BinTree.node 2 (BinTree.leaf 61281008) (BinTree.leaf 61402155))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 61523159) (BinTree.leaf 61644017)) (BinTree.node 2 (BinTree.leaf 61764730) (BinTree.leaf 61885298))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 62005721) (BinTree.leaf 62125997)) (BinTree.node 2 (BinTree.leaf 62246127) (BinTree.leaf 62366111)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 62485948) (BinTree.leaf 62605638)) (BinTree.node 2 (BinTree.leaf 62725181) (BinTree.leaf 62844576))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 62963823) (BinTree.leaf 63082922)) (BinTree.node 2 (BinTree.leaf 63201873) (BinTree.leaf 63320675)))))

private def sinTab_ch14 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 63439328) (BinTree.leaf 63557832)) (BinTree.node 2 (BinTree.leaf 63676186) (BinTree.leaf 63794390))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 63912444) (BinTree.leaf 64030348)) (BinTree.node 2 (BinTree.leaf 64148101) (BinTree.leaf 64265703)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 64383154) (BinTree.leaf 64500453)) (BinTree.node 2 (BinTree.leaf 64617601) (BinTree.leaf 64734596))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 64851440) (BinTree.leaf 64968130)) (BinTree.node 2 (BinTree.leaf 65084668) (BinTree.leaf 65201053))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 65317284) (BinTree.leaf 65433361)) (BinTree.node 2 (BinTree.leaf 65549285) (BinTree.leaf 65665054))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 65780669) (BinTree.leaf 65896129)) (BinTree.node 2 (BinTree.leaf 66011434) (BinTree.leaf 66126583)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 66241577) (BinTree.leaf 66356415)) (BinTree.node 2 (BinTree.leaf 66471097) (BinTree.leaf 66585623))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 66699992) (BinTree.leaf 66814204)) (BinTree.node 2 (BinTree.leaf 66928258) (BinTree.leaf 67042156)))))

private def sinTab_ch15 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 67155895) (BinTree.leaf 67269476)) (BinTree.node 2 (BinTree.leaf 67382900) (BinTree.leaf 67496164))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 67609270) (BinTree.leaf 67722216)) (BinTree.node 2 (BinTree.leaf 67835004) (BinTree.leaf 67947631)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 68060099) (BinTree.leaf 68172407)) (BinTree.node 2 (BinTree.leaf 68284554) (BinTree.leaf 68396541))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 68508366) (BinTree.leaf 68620031)) (BinTree.node 2 (BinTree.leaf 68731534) (BinTree.leaf 68842875))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 68954054) (BinTree.leaf 69065071)) (BinTree.node 2 (BinTree.leaf 69175925) (BinTree.leaf 69286617))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 69397146) (BinTree.leaf 69507511)) (BinTree.node 2 (BinTree.leaf 69617713) (BinTree.leaf 69727751)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 69837624) (BinTree.leaf 69947334)) (BinTree.node 2 (BinTree.leaf 70056879) (BinTree.leaf 70166259))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 70275474) (BinTree.leaf 70384524)) (BinTree.node 2 (BinTree.leaf 70493408) (BinTree.leaf 70602126)))))

private def sinTab_ch16 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 70710678) (BinTree.leaf 70819063)) (BinTree.node 2 (BinTree.leaf 70927282) (BinTree.leaf 71035334))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 71143219) (BinTree.leaf 71250937)) (BinTree.node 2 (BinTree.leaf 71358486) (BinTree.leaf 71465868)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 71573082) (BinTree.leaf 71680127)) (BinTree.node 2 (BinTree.leaf 71787004) (BinTree.leaf 71893712))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 72000250) (BinTree.leaf 72106619)) (BinTree.node 2 (BinTree.leaf 72212819) (BinTree.leaf 72318848))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 72424708) (BinTree.leaf 72530397)) (BinTree.node 2 (BinTree.leaf 72635915) (BinTree.leaf 72741262))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 72846439) (BinTree.leaf 72951443)) (BinTree.node 2 (BinTree.leaf 73056276) (BinTree.leaf 73160938)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 73265427) (BinTree.leaf 73369743)) (BinTree.node 2 (BinTree.leaf 73473887) (BinTree.leaf 73577858))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 73681656) (BinTree.leaf 73785281)) (BinTree.node 2 (BinTree.leaf 73888732) (BinTree.leaf 73992009)))))

private def sinTab_ch17 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 74095112) (BinTree.leaf 74198041)) (BinTree.node 2 (BinTree.leaf 74300795) (BinTree.leaf 74403374))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 74505778) (BinTree.leaf 74608007)) (BinTree.node 2 (BinTree.leaf 74710060) (BinTree.leaf 74811938)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 74913639) (BinTree.leaf 75015164)) (BinTree.node 2 (BinTree.leaf 75116513) (BinTree.leaf 75217685))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 75318679) (BinTree.leaf 75419497)) (BinTree.node 2 (BinTree.leaf 75520137) (BinTree.leaf 75620600))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 75720884) (BinTree.leaf 75820990)) (BinTree.node 2 (BinTree.leaf 75920918) (BinTree.leaf 76020668))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 76120238) (BinTree.leaf 76219629)) (BinTree.node 2 (BinTree.leaf 76318841) (BinTree.leaf 76417874)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 76516726) (BinTree.leaf 76615398)) (BinTree.node 2 (BinTree.leaf 76713891) (BinTree.leaf 76812202))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 76910333) (BinTree.leaf 77008283)) (BinTree.node 2 (BinTree.leaf 77106052) (BinTree.leaf 77203639)))))

private def sinTab_ch18 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 77301045) (BinTree.leaf 77398269)) (BinTree.node 2 (BinTree.leaf 77495310) (BinTree.leaf 77592169))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 77688846) (BinTree.leaf 77785340)) (BinTree.node 2 (BinTree.leaf 77881651) (BinTree.leaf 77977778)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 78073722) (BinTree.leaf 78169483)) (BinTree.node 2 (BinTree.leaf 78265059) (BinTree.leaf 78360451))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 78455659) (BinTree.leaf 78550682)) (BinTree.node 2 (BinTree.leaf 78645521) (BinTree.leaf 78740174))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 78834642) (BinTree.leaf 78928925)) (BinTree.node 2 (BinTree.leaf 79023022) (BinTree.leaf 79116932))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 79210657) (BinTree.leaf 79304196)) (BinTree.node 2 (BinTree.leaf 79397547) (BinTree.leaf 79490712)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 79583690) (BinTree.leaf 79676480)) (BinTree.node 2 (BinTree.leaf 79769084) (BinTree.leaf 79861499))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 79953726) (BinTree.leaf 80045766)) (BinTree.node 2 (BinTree.leaf 80137617) (BinTree.leaf 80229279)))))

private def sinTab_ch19 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 80320753) (BinTree.leaf 80412037)) (BinTree.node 2 (BinTree.leaf 80503133) (BinTree.leaf 80594039))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 80684755) (BinTree.leaf 80775281)) (BinTree.node 2 (BinTree.leaf 80865618) (BinTree.leaf 80955764)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 81045719) (BinTree.leaf 81135484)) (BinTree.node 2 (BinTree.leaf 81225058) (BinTree.leaf 81314441))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 81403632) (BinTree.leaf 81492632)) (BinTree.node 2 (BinTree.leaf 81581441) (BinTree.leaf 81670057))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 81758481) (BinTree.leaf 81846712)) (BinTree.node 2 (BinTree.leaf 81934751) (BinTree.leaf 82022598))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 82110251) (BinTree.leaf 82197711)) (BinTree.node 2 (BinTree.leaf 82284978) (BinTree.leaf 82372051)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 82458930) (BinTree.leaf 82545615)) (BinTree.node 2 (BinTree.leaf 82632106) (BinTree.leaf 82718402))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 82804504) (BinTree.leaf 82890411)) (BinTree.node 2 (BinTree.leaf 82976123) (BinTree.leaf 83061639)))))

private def sinTab_ch20 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 83146961) (BinTree.leaf 83232086)) (BinTree.node 2 (BinTree.leaf 83317016) (BinTree.leaf 83401750))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 83486287) (BinTree.leaf 83570628)) (BinTree.node 2 (BinTree.leaf 83654772) (BinTree.leaf 83738720)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 83822470) (BinTree.leaf 83906023)) (BinTree.node 2 (BinTree.leaf 83989379) (BinTree.leaf 84072537))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 84155497) (BinTree.leaf 84238259)) (BinTree.node 2 (BinTree.leaf 84320823) (BinTree.leaf 84403189))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 84485356) (BinTree.leaf 84567324)) (BinTree.node 2 (BinTree.leaf 84649093) (BinTree.leaf 84730663))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 84812034) (BinTree.leaf 84893205)) (BinTree.node 2 (BinTree.leaf 84974176) (BinTree.leaf 85054948)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 85135519) (BinTree.leaf 85215890)) (BinTree.node 2 (BinTree.leaf 85296060) (BinTree.leaf 85376030))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 85455798) (BinTree.leaf 85535366)) (BinTree.node 2 (BinTree.leaf 85614732) (BinTree.leaf 85693897)))))

private def sinTab_ch21 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 85772860) (BinTree.leaf 85851622)) (BinTree.node 2 (BinTree.leaf 85930181) (BinTree.leaf 86008539))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 86086693) (BinTree.leaf 86164646)) (BinTree.node 2 (BinTree.leaf 86242395) (BinTree.leaf 86319942)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 86397285) (BinTree.leaf 86474425)) (BinTree.node 2 (BinTree.leaf 86551362) (BinTree.leaf 86628095))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 86704624) (BinTree.leaf 86780949)) (BinTree.node 2 (BinTree.leaf 86857070) (BinTree.leaf 86932987))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 87008699) (BinTree.leaf 87084206)) (BinTree.node 2 (BinTree.leaf 87159508) (BinTree.leaf 87234605))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 87309497) (BinTree.leaf 87384184)) (BinTree.node 2 (BinTree.leaf 87458665) (BinTree.leaf 87532940)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 87607009) (BinTree.leaf 87680872)) (BinTree.node 2 (BinTree.leaf 87754529) (BinTree.leaf 87827979))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 87901222) (BinTree.leaf 87974259)) (BinTree.node 2 (BinTree.leaf 88047088) (BinTree.leaf 88119711)))))

private def sinTab_ch22 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 88192126) (BinTree.leaf 88264333)) (BinTree.node 2 (BinTree.leaf 88336333) (BinTree.leaf 88408125))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 88479709) (BinTree.leaf 88551085)) (BinTree.node 2 (BinTree.leaf 88622252) (BinTree.leaf 88693211)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 88763962) (BinTree.leaf 88834503)) (BinTree.node 2 (BinTree.leaf 88904835) (BinTree.leaf 88974958))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 89044872) (BinTree.leaf 89114576)) (BinTree.node 2 (BinTree.leaf 89184070) (BinTree.leaf 89253355))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 89322430) (BinTree.leaf 89391294)) (BinTree.node 2 (BinTree.leaf 89459948) (BinTree.leaf 89528392))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 89596624) (BinTree.leaf 89664646)) (BinTree.node 2 (BinTree.leaf 89732458) (BinTree.leaf 89800057)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 89867446) (BinTree.leaf 89934623)) (BinTree.node 2 (BinTree.leaf 90001589) (BinTree.leaf 90068342))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 90134884) (BinTree.leaf 90201214)) (BinTree.node 2 (BinTree.leaf 90267331) (BinTree.leaf 90333236)))))

private def sinTab_ch23 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 90398929) (BinTree.leaf 90464409)) (BinTree.node 2 (BinTree.leaf 90529675) (BinTree.leaf 90594729))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 90659570) (BinTree.leaf 90724197)) (BinTree.node 2 (BinTree.leaf 90788611) (BinTree.leaf 90852811)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 90916798) (BinTree.leaf 90980570)) (BinTree.node 2 (BinTree.leaf 91044129) (BinTree.leaf 91107473))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 91170603) (BinTree.leaf 91233518)) (BinTree.node 2 (BinTree.leaf 91296219) (BinTree.leaf 91358704))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 91420975) (BinTree.leaf 91483031)) (BinTree.node 2 (BinTree.leaf 91544871) (BinTree.leaf 91606496))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 91667905) (BinTree.leaf 91729099)) (BinTree.node 2 (BinTree.leaf 91790077) (BinTree.leaf 91850839)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 91911385) (BinTree.leaf 91971714)) (BinTree.node 2 (BinTree.leaf 92031827) (BinTree.leaf 92091724))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 92151403) (BinTree.leaf 92210866)) (BinTree.node 2 (BinTree.leaf 92270112) (BinTree.leaf 92329141)))))

private def sinTab_ch24 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 92387953) (BinTree.leaf 92446547)) (BinTree.node 2 (BinTree.leaf 92504924) (BinTree.leaf 92563083))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 92621024) (BinTree.leaf 92678747)) (BinTree.node 2 (BinTree.leaf 92736252) (BinTree.leaf 92793539)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 92850608) (BinTree.leaf 92907458)) (BinTree.node 2 (BinTree.leaf 92964089) (BinTree.leaf 93020502))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 93076696) (BinTree.leaf 93132670)) (BinTree.node 2 (BinTree.leaf 93188426) (BinTree.leaf 93243962))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 93299279) (BinTree.leaf 93354377)) (BinTree.node 2 (BinTree.leaf 93409255) (BinTree.leaf 93463912))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 93518350) (BinTree.leaf 93572568)) (BinTree.node 2 (BinTree.leaf 93626566) (BinTree.leaf 93680344)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 93733901) (BinTree.leaf 93787237)) (BinTree.node 2 (BinTree.leaf 93840353) (BinTree.leaf 93893248))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 93945922) (BinTree.leaf 93998375)) (BinTree.node 2 (BinTree.leaf 94050607) (BinTree.leaf 94102617)))))

private def sinTab_ch25 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 94154406) (BinTree.leaf 94205973)) (BinTree.node 2 (BinTree.leaf 94257319) (BinTree.leaf 94308443))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 94359345) (BinTree.leaf 94410025)) (BinTree.node 2 (BinTree.leaf 94460483) (BinTree.leaf 94510719)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 94560732) (BinTree.leaf 94610523)) (BinTree.node 2 (BinTree.leaf 94660091) (BinTree.leaf 94709436))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 94758559) (BinTree.leaf 94807458)) (BinTree.node 2 (BinTree.leaf 94856134) (BinTree.leaf 94904588))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 94952818) (BinTree.leaf 95000824)) (BinTree.node 2 (BinTree.leaf 95048607) (BinTree.leaf 95096166))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 95143502) (BinTree.leaf 95190613)) (BinTree.node 2 (BinTree.leaf 95237501) (BinTree.leaf 95284164)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 95330604) (BinTree.leaf 95376818)) (BinTree.node 2 (BinTree.leaf 95422809) (BinTree.leaf 95468575))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 95514116) (BinTree.leaf 95559433)) (BinTree.node 2 (BinTree.leaf 95604525) (BinTree.leaf 95649391)))))

private def sinTab_ch26 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 95694033) (BinTree.leaf 95738450)) (BinTree.node 2 (BinTree.leaf 95782641) (BinTree.leaf 95826607))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 95870347) (BinTree.leaf 95913862)) (BinTree.node 2 (BinTree.leaf 95957151) (BinTree.leaf 96000214)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 96043051) (BinTree.leaf 96085663)) (BinTree.node 2 (BinTree.leaf 96128048) (BinTree.leaf 96170207))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 96212140) (BinTree.leaf 96253846)) (BinTree.node 2 (BinTree.leaf 96295326) (BinTree.leaf 96336579))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 96377606) (BinTree.leaf 96418406)) (BinTree.node 2 (BinTree.leaf 96458979) (BinTree.leaf 96499325))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 96539444) (BinTree.leaf 96579335)) (BinTree.node 2 (BinTree.leaf 96619000) (BinTree.leaf 96658437)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 96697647) (BinTree.leaf 96736629)) (BinTree.node 2 (BinTree.leaf 96775383) (BinTree.leaf 96813910))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 96852209) (BinTree.leaf 96890280)) (BinTree.node 2 (BinTree.leaf 96928123) (BinTree.leaf 96965738)))))

private def sinTab_ch27 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 97003125) (BinTree.leaf 97040283)) (BinTree.node 2 (BinTree.leaf 97077214) (BinTree.leaf 97113915))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 97150389) (BinTree.leaf 97186633)) (BinTree.node 2 (BinTree.leaf 97222649) (BinTree.leaf 97258436)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 97293995) (BinTree.leaf 97329324)) (BinTree.node 2 (BinTree.leaf 97364424) (BinTree.leaf 97399296))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 97433938) (BinTree.leaf 97468351)) (BinTree.node 2 (BinTree.leaf 97502534) (BinTree.leaf 97536488))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 97570212) (BinTree.leaf 97603707)) (BinTree.node 2 (BinTree.leaf 97636973) (BinTree.leaf 97670008))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 97702814) (BinTree.leaf 97735389)) (BinTree.node 2 (BinTree.leaf 97767735) (BinTree.leaf 97799851)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 97831737) (BinTree.leaf 97863392)) (BinTree.node 2 (BinTree.leaf 97894817) (BinTree.leaf 97926012))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 97956976) (BinTree.leaf 97987710)) (BinTree.node 2 (BinTree.leaf 98018213) (BinTree.leaf 98048486)))))

private def sinTab_ch28 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 98078528) (BinTree.leaf 98108339)) (BinTree.node 2 (BinTree.leaf 98137919) (BinTree.leaf 98167268))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 98196386) (BinTree.leaf 98225274)) (BinTree.node 2 (BinTree.leaf 98253930) (BinTree.leaf 98282355)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 98310548) (BinTree.leaf 98338511)) (BinTree.node 2 (BinTree.leaf 98366241) (BinTree.leaf 98393741))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 98421009) (BinTree.leaf 98448045)) (BinTree.node 2 (BinTree.leaf 98474850) (BinTree.leaf 98501423))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 98527764) (BinTree.leaf 98553873)) (BinTree.node 2 (BinTree.leaf 98579750) (BinTree.leaf 98605396))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 98630809) (BinTree.leaf 98655991)) (BinTree.node 2 (BinTree.leaf 98680940) (BinTree.leaf 98705657)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 98730141) (BinTree.leaf 98754394)) (BinTree.node 2 (BinTree.leaf 98778414) (BinTree.leaf 98802201))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 98825756) (BinTree.leaf 98849079)) (BinTree.node 2 (BinTree.leaf 98872169) (BinTree.leaf 98895026)))))

private def sinTab_ch29 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 98917650) (BinTree.leaf 98940042)) (BinTree.node 2 (BinTree.leaf 98962201) (BinTree.leaf 98984127))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99005821) (BinTree.leaf 99027281)) (BinTree.node 2 (BinTree.leaf 99048508) (BinTree.leaf 99069502)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99090263) (BinTree.leaf 99110791)) (BinTree.node 2 (BinTree.leaf 99131085) (BinTree.leaf 99151147))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99170975) (BinTree.leaf 99190570)) (BinTree.node 2 (BinTree.leaf 99209931) (BinTree.leaf 99229059))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99247953) (BinTree.leaf 99266614)) (BinTree.node 2 (BinTree.leaf 99285041) (BinTree.leaf 99303234))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99321194) (BinTree.leaf 99338921)) (BinTree.node 2 (BinTree.leaf 99356413) (BinTree.leaf 99373672)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99390696) (BinTree.leaf 99407487)) (BinTree.node 2 (BinTree.leaf 99424044) (BinTree.leaf 99440367))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99456457) (BinTree.leaf 99472312)) (BinTree.node 2 (BinTree.leaf 99487933) (BinTree.leaf 99503319)))))

private def sinTab_ch30 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99518472) (BinTree.leaf 99533391)) (BinTree.node 2 (BinTree.leaf 99548075) (BinTree.leaf 99562525))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99576741) (BinTree.leaf 99590722)) (BinTree.node 2 (BinTree.leaf 99604470) (BinTree.leaf 99617982)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99631261) (BinTree.leaf 99644305)) (BinTree.node 2 (BinTree.leaf 99657114) (BinTree.leaf 99669689))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99682029) (BinTree.leaf 99694135)) (BinTree.node 2 (BinTree.leaf 99706007) (BinTree.leaf 99717643))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99729045) (BinTree.leaf 99740212)) (BinTree.node 2 (BinTree.leaf 99751145) (BinTree.leaf 99761843))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99772306) (BinTree.leaf 99782535)) (BinTree.node 2 (BinTree.leaf 99792528) (BinTree.leaf 99802287)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99811811) (BinTree.leaf 99821100)) (BinTree.node 2 (BinTree.leaf 99830154) (BinTree.leaf 99838973))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99847558) (BinTree.leaf 99855907)) (BinTree.node 2 (BinTree.leaf 99864021) (BinTree.leaf 99871901)))))

private def sinTab_ch31 : BinTree ℕ :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99879545) (BinTree.leaf 99886954)) (BinTree.node 2 (BinTree.leaf 99894129) (BinTree.leaf 99901068))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99907772) (BinTree.leaf 99914241)) (BinTree.node 2 (BinTree.leaf 99920475) (BinTree.leaf 99926474)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99932238) (BinTree.leaf 99937767)) (BinTree.node 2 (BinTree.leaf 99943060) (BinTree.leaf 99948118))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99952941) (BinTree.leaf 99957529)) (BinTree.node 2 (BinTree.leaf 99961882) (BinTree.leaf 99965999))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99969881) (BinTree.leaf 99973528)) (BinTree.node 2 (BinTree.leaf 99976940) (BinTree.leaf 99980116))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99983058) (BinTree.leaf 99985764)) (BinTree.node 2 (BinTree.leaf 99988234) (BinTree.leaf 99990470)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99992470) (BinTree.leaf 99994234)) (BinTree.node 2 (BinTree.leaf 99995764) (BinTree.leaf 99997058))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 99998117) (BinTree.leaf 99998941)) (BinTree.node 2 (BinTree.leaf 99999529) (BinTree.leaf 99999882)))))

private def sinTab_ch32 : BinTree ℕ :=
  BinTree.leaf 100000000

private theorem sinTab_ch0_wf : sinTab_ch0.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch0_all : sinTab_ch0.allIdx (checkSinEntry) 0 = true := rfl
private theorem sinTab_ch1_wf : sinTab_ch1.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch1_all : sinTab_ch1.allIdx (checkSinEntry) 32 = true := rfl
private theorem sinTab_ch2_wf : sinTab_ch2.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch2_all : sinTab_ch2.allIdx (checkSinEntry) 64 = true := rfl
private theorem sinTab_ch3_wf : sinTab_ch3.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch3_all : sinTab_ch3.allIdx (checkSinEntry) 96 = true := rfl
private theorem sinTab_ch4_wf : sinTab_ch4.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch4_all : sinTab_ch4.allIdx (checkSinEntry) 128 = true := rfl
private theorem sinTab_ch5_wf : sinTab_ch5.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch5_all : sinTab_ch5.allIdx (checkSinEntry) 160 = true := rfl
private theorem sinTab_ch6_wf : sinTab_ch6.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch6_all : sinTab_ch6.allIdx (checkSinEntry) 192 = true := rfl
private theorem sinTab_ch7_wf : sinTab_ch7.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch7_all : sinTab_ch7.allIdx (checkSinEntry) 224 = true := rfl
private theorem sinTab_ch8_wf : sinTab_ch8.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch8_all : sinTab_ch8.allIdx (checkSinEntry) 256 = true := rfl
private theorem sinTab_ch9_wf : sinTab_ch9.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch9_all : sinTab_ch9.allIdx (checkSinEntry) 288 = true := rfl
private theorem sinTab_ch10_wf : sinTab_ch10.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch10_all : sinTab_ch10.allIdx (checkSinEntry) 320 = true := rfl
private theorem sinTab_ch11_wf : sinTab_ch11.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch11_all : sinTab_ch11.allIdx (checkSinEntry) 352 = true := rfl
private theorem sinTab_ch12_wf : sinTab_ch12.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch12_all : sinTab_ch12.allIdx (checkSinEntry) 384 = true := rfl
private theorem sinTab_ch13_wf : sinTab_ch13.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch13_all : sinTab_ch13.allIdx (checkSinEntry) 416 = true := rfl
private theorem sinTab_ch14_wf : sinTab_ch14.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch14_all : sinTab_ch14.allIdx (checkSinEntry) 448 = true := rfl
private theorem sinTab_ch15_wf : sinTab_ch15.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch15_all : sinTab_ch15.allIdx (checkSinEntry) 480 = true := rfl
private theorem sinTab_ch16_wf : sinTab_ch16.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch16_all : sinTab_ch16.allIdx (checkSinEntry) 512 = true := rfl
private theorem sinTab_ch17_wf : sinTab_ch17.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch17_all : sinTab_ch17.allIdx (checkSinEntry) 544 = true := rfl
private theorem sinTab_ch18_wf : sinTab_ch18.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch18_all : sinTab_ch18.allIdx (checkSinEntry) 576 = true := rfl
private theorem sinTab_ch19_wf : sinTab_ch19.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch19_all : sinTab_ch19.allIdx (checkSinEntry) 608 = true := rfl
private theorem sinTab_ch20_wf : sinTab_ch20.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch20_all : sinTab_ch20.allIdx (checkSinEntry) 640 = true := rfl
private theorem sinTab_ch21_wf : sinTab_ch21.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch21_all : sinTab_ch21.allIdx (checkSinEntry) 672 = true := rfl
private theorem sinTab_ch22_wf : sinTab_ch22.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch22_all : sinTab_ch22.allIdx (checkSinEntry) 704 = true := rfl
private theorem sinTab_ch23_wf : sinTab_ch23.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch23_all : sinTab_ch23.allIdx (checkSinEntry) 736 = true := rfl
private theorem sinTab_ch24_wf : sinTab_ch24.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch24_all : sinTab_ch24.allIdx (checkSinEntry) 768 = true := rfl
private theorem sinTab_ch25_wf : sinTab_ch25.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch25_all : sinTab_ch25.allIdx (checkSinEntry) 800 = true := rfl
private theorem sinTab_ch26_wf : sinTab_ch26.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch26_all : sinTab_ch26.allIdx (checkSinEntry) 832 = true := rfl
private theorem sinTab_ch27_wf : sinTab_ch27.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch27_all : sinTab_ch27.allIdx (checkSinEntry) 864 = true := rfl
private theorem sinTab_ch28_wf : sinTab_ch28.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch28_all : sinTab_ch28.allIdx (checkSinEntry) 896 = true := rfl
private theorem sinTab_ch29_wf : sinTab_ch29.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch29_all : sinTab_ch29.allIdx (checkSinEntry) 928 = true := rfl
private theorem sinTab_ch30_wf : sinTab_ch30.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch30_all : sinTab_ch30.allIdx (checkSinEntry) 960 = true := rfl
private theorem sinTab_ch31_wf : sinTab_ch31.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem sinTab_ch31_all : sinTab_ch31.allIdx (checkSinEntry) 992 = true := rfl
private theorem sinTab_ch32_wf : sinTab_ch32.wf := trivial
private theorem sinTab_ch32_all : sinTab_ch32.allIdx (checkSinEntry) 1024 = true := rfl

private def sinTab_nd0 : BinTree ℕ := BinTree.node 64 sinTab_ch0 sinTab_ch1
private theorem sinTab_nd0_wf : sinTab_nd0.wf := BinTree.wf_node rfl sinTab_ch0_wf sinTab_ch1_wf
private theorem sinTab_nd0_all : sinTab_nd0.allIdx (checkSinEntry) 0 = true :=
  BinTree.allIdx_node sinTab_ch0_all sinTab_ch1_all

private def sinTab_nd1 : BinTree ℕ := BinTree.node 64 sinTab_ch2 sinTab_ch3
private theorem sinTab_nd1_wf : sinTab_nd1.wf := BinTree.wf_node rfl sinTab_ch2_wf sinTab_ch3_wf
private theorem sinTab_nd1_all : sinTab_nd1.allIdx (checkSinEntry) 64 = true :=
  BinTree.allIdx_node sinTab_ch2_all sinTab_ch3_all

private def sinTab_nd2 : BinTree ℕ := BinTree.node 128 sinTab_nd0 sinTab_nd1
private theorem sinTab_nd2_wf : sinTab_nd2.wf := BinTree.wf_node rfl sinTab_nd0_wf sinTab_nd1_wf
private theorem sinTab_nd2_all : sinTab_nd2.allIdx (checkSinEntry) 0 = true :=
  BinTree.allIdx_node sinTab_nd0_all sinTab_nd1_all

private def sinTab_nd3 : BinTree ℕ := BinTree.node 64 sinTab_ch4 sinTab_ch5
private theorem sinTab_nd3_wf : sinTab_nd3.wf := BinTree.wf_node rfl sinTab_ch4_wf sinTab_ch5_wf
private theorem sinTab_nd3_all : sinTab_nd3.allIdx (checkSinEntry) 128 = true :=
  BinTree.allIdx_node sinTab_ch4_all sinTab_ch5_all

private def sinTab_nd4 : BinTree ℕ := BinTree.node 64 sinTab_ch6 sinTab_ch7
private theorem sinTab_nd4_wf : sinTab_nd4.wf := BinTree.wf_node rfl sinTab_ch6_wf sinTab_ch7_wf
private theorem sinTab_nd4_all : sinTab_nd4.allIdx (checkSinEntry) 192 = true :=
  BinTree.allIdx_node sinTab_ch6_all sinTab_ch7_all

private def sinTab_nd5 : BinTree ℕ := BinTree.node 128 sinTab_nd3 sinTab_nd4
private theorem sinTab_nd5_wf : sinTab_nd5.wf := BinTree.wf_node rfl sinTab_nd3_wf sinTab_nd4_wf
private theorem sinTab_nd5_all : sinTab_nd5.allIdx (checkSinEntry) 128 = true :=
  BinTree.allIdx_node sinTab_nd3_all sinTab_nd4_all

private def sinTab_nd6 : BinTree ℕ := BinTree.node 256 sinTab_nd2 sinTab_nd5
private theorem sinTab_nd6_wf : sinTab_nd6.wf := BinTree.wf_node rfl sinTab_nd2_wf sinTab_nd5_wf
private theorem sinTab_nd6_all : sinTab_nd6.allIdx (checkSinEntry) 0 = true :=
  BinTree.allIdx_node sinTab_nd2_all sinTab_nd5_all

private def sinTab_nd7 : BinTree ℕ := BinTree.node 64 sinTab_ch8 sinTab_ch9
private theorem sinTab_nd7_wf : sinTab_nd7.wf := BinTree.wf_node rfl sinTab_ch8_wf sinTab_ch9_wf
private theorem sinTab_nd7_all : sinTab_nd7.allIdx (checkSinEntry) 256 = true :=
  BinTree.allIdx_node sinTab_ch8_all sinTab_ch9_all

private def sinTab_nd8 : BinTree ℕ := BinTree.node 64 sinTab_ch10 sinTab_ch11
private theorem sinTab_nd8_wf : sinTab_nd8.wf := BinTree.wf_node rfl sinTab_ch10_wf sinTab_ch11_wf
private theorem sinTab_nd8_all : sinTab_nd8.allIdx (checkSinEntry) 320 = true :=
  BinTree.allIdx_node sinTab_ch10_all sinTab_ch11_all

private def sinTab_nd9 : BinTree ℕ := BinTree.node 128 sinTab_nd7 sinTab_nd8
private theorem sinTab_nd9_wf : sinTab_nd9.wf := BinTree.wf_node rfl sinTab_nd7_wf sinTab_nd8_wf
private theorem sinTab_nd9_all : sinTab_nd9.allIdx (checkSinEntry) 256 = true :=
  BinTree.allIdx_node sinTab_nd7_all sinTab_nd8_all

private def sinTab_nd10 : BinTree ℕ := BinTree.node 64 sinTab_ch12 sinTab_ch13
private theorem sinTab_nd10_wf : sinTab_nd10.wf := BinTree.wf_node rfl sinTab_ch12_wf sinTab_ch13_wf
private theorem sinTab_nd10_all : sinTab_nd10.allIdx (checkSinEntry) 384 = true :=
  BinTree.allIdx_node sinTab_ch12_all sinTab_ch13_all

private def sinTab_nd11 : BinTree ℕ := BinTree.node 64 sinTab_ch14 sinTab_ch15
private theorem sinTab_nd11_wf : sinTab_nd11.wf := BinTree.wf_node rfl sinTab_ch14_wf sinTab_ch15_wf
private theorem sinTab_nd11_all : sinTab_nd11.allIdx (checkSinEntry) 448 = true :=
  BinTree.allIdx_node sinTab_ch14_all sinTab_ch15_all

private def sinTab_nd12 : BinTree ℕ := BinTree.node 128 sinTab_nd10 sinTab_nd11
private theorem sinTab_nd12_wf : sinTab_nd12.wf := BinTree.wf_node rfl sinTab_nd10_wf sinTab_nd11_wf
private theorem sinTab_nd12_all : sinTab_nd12.allIdx (checkSinEntry) 384 = true :=
  BinTree.allIdx_node sinTab_nd10_all sinTab_nd11_all

private def sinTab_nd13 : BinTree ℕ := BinTree.node 256 sinTab_nd9 sinTab_nd12
private theorem sinTab_nd13_wf : sinTab_nd13.wf := BinTree.wf_node rfl sinTab_nd9_wf sinTab_nd12_wf
private theorem sinTab_nd13_all : sinTab_nd13.allIdx (checkSinEntry) 256 = true :=
  BinTree.allIdx_node sinTab_nd9_all sinTab_nd12_all

private def sinTab_nd14 : BinTree ℕ := BinTree.node 512 sinTab_nd6 sinTab_nd13
private theorem sinTab_nd14_wf : sinTab_nd14.wf := BinTree.wf_node rfl sinTab_nd6_wf sinTab_nd13_wf
private theorem sinTab_nd14_all : sinTab_nd14.allIdx (checkSinEntry) 0 = true :=
  BinTree.allIdx_node sinTab_nd6_all sinTab_nd13_all

private def sinTab_nd15 : BinTree ℕ := BinTree.node 64 sinTab_ch16 sinTab_ch17
private theorem sinTab_nd15_wf : sinTab_nd15.wf := BinTree.wf_node rfl sinTab_ch16_wf sinTab_ch17_wf
private theorem sinTab_nd15_all : sinTab_nd15.allIdx (checkSinEntry) 512 = true :=
  BinTree.allIdx_node sinTab_ch16_all sinTab_ch17_all

private def sinTab_nd16 : BinTree ℕ := BinTree.node 64 sinTab_ch18 sinTab_ch19
private theorem sinTab_nd16_wf : sinTab_nd16.wf := BinTree.wf_node rfl sinTab_ch18_wf sinTab_ch19_wf
private theorem sinTab_nd16_all : sinTab_nd16.allIdx (checkSinEntry) 576 = true :=
  BinTree.allIdx_node sinTab_ch18_all sinTab_ch19_all

private def sinTab_nd17 : BinTree ℕ := BinTree.node 128 sinTab_nd15 sinTab_nd16
private theorem sinTab_nd17_wf : sinTab_nd17.wf := BinTree.wf_node rfl sinTab_nd15_wf sinTab_nd16_wf
private theorem sinTab_nd17_all : sinTab_nd17.allIdx (checkSinEntry) 512 = true :=
  BinTree.allIdx_node sinTab_nd15_all sinTab_nd16_all

private def sinTab_nd18 : BinTree ℕ := BinTree.node 64 sinTab_ch20 sinTab_ch21
private theorem sinTab_nd18_wf : sinTab_nd18.wf := BinTree.wf_node rfl sinTab_ch20_wf sinTab_ch21_wf
private theorem sinTab_nd18_all : sinTab_nd18.allIdx (checkSinEntry) 640 = true :=
  BinTree.allIdx_node sinTab_ch20_all sinTab_ch21_all

private def sinTab_nd19 : BinTree ℕ := BinTree.node 64 sinTab_ch22 sinTab_ch23
private theorem sinTab_nd19_wf : sinTab_nd19.wf := BinTree.wf_node rfl sinTab_ch22_wf sinTab_ch23_wf
private theorem sinTab_nd19_all : sinTab_nd19.allIdx (checkSinEntry) 704 = true :=
  BinTree.allIdx_node sinTab_ch22_all sinTab_ch23_all

private def sinTab_nd20 : BinTree ℕ := BinTree.node 128 sinTab_nd18 sinTab_nd19
private theorem sinTab_nd20_wf : sinTab_nd20.wf := BinTree.wf_node rfl sinTab_nd18_wf sinTab_nd19_wf
private theorem sinTab_nd20_all : sinTab_nd20.allIdx (checkSinEntry) 640 = true :=
  BinTree.allIdx_node sinTab_nd18_all sinTab_nd19_all

private def sinTab_nd21 : BinTree ℕ := BinTree.node 256 sinTab_nd17 sinTab_nd20
private theorem sinTab_nd21_wf : sinTab_nd21.wf := BinTree.wf_node rfl sinTab_nd17_wf sinTab_nd20_wf
private theorem sinTab_nd21_all : sinTab_nd21.allIdx (checkSinEntry) 512 = true :=
  BinTree.allIdx_node sinTab_nd17_all sinTab_nd20_all

private def sinTab_nd22 : BinTree ℕ := BinTree.node 64 sinTab_ch24 sinTab_ch25
private theorem sinTab_nd22_wf : sinTab_nd22.wf := BinTree.wf_node rfl sinTab_ch24_wf sinTab_ch25_wf
private theorem sinTab_nd22_all : sinTab_nd22.allIdx (checkSinEntry) 768 = true :=
  BinTree.allIdx_node sinTab_ch24_all sinTab_ch25_all

private def sinTab_nd23 : BinTree ℕ := BinTree.node 64 sinTab_ch26 sinTab_ch27
private theorem sinTab_nd23_wf : sinTab_nd23.wf := BinTree.wf_node rfl sinTab_ch26_wf sinTab_ch27_wf
private theorem sinTab_nd23_all : sinTab_nd23.allIdx (checkSinEntry) 832 = true :=
  BinTree.allIdx_node sinTab_ch26_all sinTab_ch27_all

private def sinTab_nd24 : BinTree ℕ := BinTree.node 128 sinTab_nd22 sinTab_nd23
private theorem sinTab_nd24_wf : sinTab_nd24.wf := BinTree.wf_node rfl sinTab_nd22_wf sinTab_nd23_wf
private theorem sinTab_nd24_all : sinTab_nd24.allIdx (checkSinEntry) 768 = true :=
  BinTree.allIdx_node sinTab_nd22_all sinTab_nd23_all

private def sinTab_nd25 : BinTree ℕ := BinTree.node 64 sinTab_ch28 sinTab_ch29
private theorem sinTab_nd25_wf : sinTab_nd25.wf := BinTree.wf_node rfl sinTab_ch28_wf sinTab_ch29_wf
private theorem sinTab_nd25_all : sinTab_nd25.allIdx (checkSinEntry) 896 = true :=
  BinTree.allIdx_node sinTab_ch28_all sinTab_ch29_all

private def sinTab_nd26 : BinTree ℕ := BinTree.node 33 sinTab_ch31 sinTab_ch32
private theorem sinTab_nd26_wf : sinTab_nd26.wf := BinTree.wf_node rfl sinTab_ch31_wf sinTab_ch32_wf
private theorem sinTab_nd26_all : sinTab_nd26.allIdx (checkSinEntry) 992 = true :=
  BinTree.allIdx_node sinTab_ch31_all sinTab_ch32_all

private def sinTab_nd27 : BinTree ℕ := BinTree.node 65 sinTab_ch30 sinTab_nd26
private theorem sinTab_nd27_wf : sinTab_nd27.wf := BinTree.wf_node rfl sinTab_ch30_wf sinTab_nd26_wf
private theorem sinTab_nd27_all : sinTab_nd27.allIdx (checkSinEntry) 960 = true :=
  BinTree.allIdx_node sinTab_ch30_all sinTab_nd26_all

private def sinTab_nd28 : BinTree ℕ := BinTree.node 129 sinTab_nd25 sinTab_nd27
private theorem sinTab_nd28_wf : sinTab_nd28.wf := BinTree.wf_node rfl sinTab_nd25_wf sinTab_nd27_wf
private theorem sinTab_nd28_all : sinTab_nd28.allIdx (checkSinEntry) 896 = true :=
  BinTree.allIdx_node sinTab_nd25_all sinTab_nd27_all

private def sinTab_nd29 : BinTree ℕ := BinTree.node 257 sinTab_nd24 sinTab_nd28
private theorem sinTab_nd29_wf : sinTab_nd29.wf := BinTree.wf_node rfl sinTab_nd24_wf sinTab_nd28_wf
private theorem sinTab_nd29_all : sinTab_nd29.allIdx (checkSinEntry) 768 = true :=
  BinTree.allIdx_node sinTab_nd24_all sinTab_nd28_all

private def sinTab_nd30 : BinTree ℕ := BinTree.node 513 sinTab_nd21 sinTab_nd29
private theorem sinTab_nd30_wf : sinTab_nd30.wf := BinTree.wf_node rfl sinTab_nd21_wf sinTab_nd29_wf
private theorem sinTab_nd30_all : sinTab_nd30.allIdx (checkSinEntry) 512 = true :=
  BinTree.allIdx_node sinTab_nd21_all sinTab_nd29_all

def sinTab : BinTree ℕ := BinTree.node 1025 sinTab_nd14 sinTab_nd30
theorem sinTab_wf : sinTab.wf := BinTree.wf_node rfl sinTab_nd14_wf sinTab_nd30_wf
theorem sinTab_all : sinTab.allIdx (checkSinEntry) 0 = true :=
  BinTree.allIdx_node sinTab_nd14_all sinTab_nd30_all

theorem sinTab_size : sinTab.size = 1025 := rfl

theorem sinTab_sound : ∀ k ≤ G_sin,
    (sinTab.get k : ℝ) / (D_s : ℝ) ≤ Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ∧
    Real.sin (Real.pi * (k : ℝ) / (2 * (G_sin : ℝ))) ≤ ((sinTab.get k : ℝ) + 2) / (D_s : ℝ) := by
  intro k hk
  have hlt : k < sinTab.size := by rw [sinTab_size]; norm_num [G_sin] at hk ⊢; omega
  have hck := BinTree.allIdx_sound sinTab 0 sinTab_wf sinTab_all k hlt
  simpa using (checkSinEntry_sound hk (by simpa using hck)).2

/-! ## Certified 258-Entry Tangent Table for `N = 100` -/
private def tanTab_100_ch0 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (39062500, 1095765428419)) (BinTree.leaf (117187500, 1083793099920))) (BinTree.node 2 (BinTree.leaf (195312500, 1078270923411)) (BinTree.leaf (273437500, 1074648938022)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (351562500, 1071951581031)) (BinTree.leaf (429687500, 1069802645202))) (BinTree.node 2 (BinTree.leaf (507812500, 1068016988107)) (BinTree.leaf (585937500, 1066489739800))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (664062500, 1065155722746)) (BinTree.leaf (742187500, 1063971655143))) (BinTree.node 2 (BinTree.leaf (820312500, 1062907328209)) (BinTree.leaf (898437500, 1061940822203)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (976562500, 1061055727913)) (BinTree.leaf (1054687500, 1060239442530))) (BinTree.node 2 (BinTree.leaf (1132812500, 1059482077043)) (BinTree.leaf (1210937500, 1058775729445)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (1289062500, 1058113985964)) (BinTree.leaf (1367187500, 1057491569538))) (BinTree.node 2 (BinTree.leaf (1445312500, 1056904086293)) (BinTree.leaf (1523437500, 1056347838951)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (1601562500, 1055819687031)) (BinTree.leaf (1679687500, 1055316940446))) (BinTree.node 2 (BinTree.leaf (1757812500, 1054837277352)) (BinTree.leaf (1835937500, 1054378679900))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (1914062500, 1053939383413)) (BinTree.leaf (1992187500, 1053517835763))) (BinTree.node 2 (BinTree.leaf (2070312500, 1053112664565)) (BinTree.leaf (2148437500, 1052722650480)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (2226562500, 1052346705279)) (BinTree.leaf (2304687500, 1051983853711))) (BinTree.node 2 (BinTree.leaf (2382812500, 1051633218400)) (BinTree.leaf (2460937500, 1051294007176))))))

private def tanTab_100_ch1 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (2539062500, 1050965502394)) (BinTree.leaf (2617187500, 1050647051882))) (BinTree.node 2 (BinTree.leaf (2695312500, 1050338061210)) (BinTree.leaf (2773437500, 1050037987076)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (2851562500, 1049746331613)) (BinTree.leaf (2929687500, 1049462637457))) (BinTree.node 2 (BinTree.leaf (3007812500, 1049186483479)) (BinTree.leaf (3085937500, 1048917481053))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (3164062500, 1048655270804)) (BinTree.leaf (3242187500, 1048399519737))) (BinTree.node 2 (BinTree.leaf (3320312500, 1048149918728)) (BinTree.leaf (3398437500, 1047906180289)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (3476562500, 1047668036606)) (BinTree.leaf (3554687500, 1047435237773))) (BinTree.node 2 (BinTree.leaf (3632812500, 1047207550243)) (BinTree.leaf (3710937500, 1046984755423)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (3789062500, 1046766648431)) (BinTree.leaf (3867187500, 1046553036967))) (BinTree.node 2 (BinTree.leaf (3945312500, 1046343740314)) (BinTree.leaf (4023437500, 1046138588415)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (4101562500, 1045937421061)) (BinTree.leaf (4179687500, 1045740087140))) (BinTree.node 2 (BinTree.leaf (4257812500, 1045546443965)) (BinTree.leaf (4335937500, 1045356356656))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (4414062500, 1045169697585)) (BinTree.leaf (4492187500, 1044986345861))) (BinTree.node 2 (BinTree.leaf (4570312500, 1044806186870)) (BinTree.leaf (4648437500, 1044629111843)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (4726562500, 1044455017469)) (BinTree.leaf (4804687500, 1044283805535))) (BinTree.node 2 (BinTree.leaf (4882812500, 1044115382595)) (BinTree.leaf (4960937500, 1043949659668))))))

private def tanTab_100_ch2 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (5039062500, 1043786551958)) (BinTree.leaf (5117187500, 1043625978596))) (BinTree.node 2 (BinTree.leaf (5195312500, 1043467862402)) (BinTree.leaf (5273437500, 1043312129661)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (5351562500, 1043158709923)) (BinTree.leaf (5429687500, 1043007535810))) (BinTree.node 2 (BinTree.leaf (5507812500, 1042858542842)) (BinTree.leaf (5585937500, 1042711669272))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (5664062500, 1042566855937)) (BinTree.leaf (5742187500, 1042424046107))) (BinTree.node 2 (BinTree.leaf (5820312500, 1042283185367)) (BinTree.leaf (5898437500, 1042144221481)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (5976562500, 1042007104285)) (BinTree.leaf (6054687500, 1041871785572))) (BinTree.node 2 (BinTree.leaf (6132812500, 1041738218998)) (BinTree.leaf (6210937500, 1041606359986)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (6289062500, 1041476165633)) (BinTree.leaf (6367187500, 1041347594633))) (BinTree.node 2 (BinTree.leaf (6445312500, 1041220607193)) (BinTree.leaf (6523437500, 1041095164966)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (6601562500, 1040971230980)) (BinTree.leaf (6679687500, 1040848769567))) (BinTree.node 2 (BinTree.leaf (6757812500, 1040727746313)) (BinTree.leaf (6835937500, 1040608127992))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (6914062500, 1040489882514)) (BinTree.leaf (6992187500, 1040372978876))) (BinTree.node 2 (BinTree.leaf (7070312500, 1040257387111)) (BinTree.leaf (7148437500, 1040143078243)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (7226562500, 1040030024245)) (BinTree.leaf (7304687500, 1039918197994))) (BinTree.node 2 (BinTree.leaf (7382812500, 1039807573239)) (BinTree.leaf (7460937500, 1039698124561))))))

private def tanTab_100_ch3 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (7539062500, 1039589827334)) (BinTree.leaf (7617187500, 1039482657700))) (BinTree.node 2 (BinTree.leaf (7695312500, 1039376592533)) (BinTree.leaf (7773437500, 1039271609407)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (7851562500, 1039167686577)) (BinTree.leaf (7929687500, 1039064802940))) (BinTree.node 2 (BinTree.leaf (8007812500, 1038962938019)) (BinTree.leaf (8085937500, 1038862071935))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (8164062500, 1038762185384)) (BinTree.leaf (8242187500, 1038663259615))) (BinTree.node 2 (BinTree.leaf (8320312500, 1038565276410)) (BinTree.leaf (8398437500, 1038468218064)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (8476562500, 1038372067364)) (BinTree.leaf (8554687500, 1038276807573))) (BinTree.node 2 (BinTree.leaf (8632812500, 1038182422413)) (BinTree.leaf (8710937500, 1038088896045)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (8789062500, 1037996213058)) (BinTree.leaf (8867187500, 1037904358451))) (BinTree.node 2 (BinTree.leaf (8945312500, 1037813317619)) (BinTree.leaf (9023437500, 1037723076337)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (9101562500, 1037633620753)) (BinTree.leaf (9179687500, 1037544937369))) (BinTree.node 2 (BinTree.leaf (9257812500, 1037457013032)) (BinTree.leaf (9335937500, 1037369834920))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (9414062500, 1037283390536)) (BinTree.leaf (9492187500, 1037197667690))) (BinTree.node 2 (BinTree.leaf (9570312500, 1037112654496)) (BinTree.leaf (9648437500, 1037028339357)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (9726562500, 1036944710958)) (BinTree.leaf (9804687500, 1036861758257))) (BinTree.node 2 (BinTree.leaf (9882812500, 1036779470475)) (BinTree.leaf (9960937500, 1036697837088))))))

private def tanTab_100_ch4 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (13837209302, 1033295907935)) (BinTree.leaf (21511627907, 1028746715938))) (BinTree.node 2 (BinTree.leaf (29186046512, 1025612822537)) (BinTree.leaf (36860465116, 1023221333891)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (44534883721, 1021287911431)) (BinTree.leaf (52209302326, 1019665477321))) (BinTree.node 2 (BinTree.leaf (59883720930, 1018268025647)) (BinTree.leaf (67558139535, 1017040898802))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (75232558140, 1015947196672)) (BinTree.leaf (82906976744, 1014960834213))) (BinTree.node 2 (BinTree.leaf (90581395349, 1014062690808)) (BinTree.leaf (98255813953, 1013238333680)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (105930232558, 1012476601395)) (BinTree.leaf (113604651163, 1011768684844))) (BinTree.node 2 (BinTree.leaf (121279069767, 1011107509777)) (BinTree.leaf (128953488372, 1010487309449)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (136627906977, 1009903321218)) (BinTree.leaf (144302325581, 1009351566309))) (BinTree.node 2 (BinTree.leaf (151976744186, 1008828686812)) (BinTree.leaf (159651162791, 1008331822950)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (167325581395, 1007858519241)) (BinTree.leaf (175000000000, 1007406651753))) (BinTree.node 2 (BinTree.leaf (182674418605, 1006974371020)) (BinTree.leaf (190348837209, 1006560056727))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (198023255814, 1006162281377)) (BinTree.leaf (205697674419, 1005779780881))) (BinTree.node 2 (BinTree.leaf (213372093023, 1005411430548)) (BinTree.leaf (221046511628, 1005056225328)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (228720930233, 1004713263435)) (BinTree.leaf (236395348837, 1004381732675))) (BinTree.node 2 (BinTree.leaf (244069767442, 1004060898968)) (BinTree.leaf (251744186047, 1003750096649))))))

private def tanTab_100_ch5 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (259418604651, 1003448720225)) (BinTree.leaf (267093023256, 1003156217342))) (BinTree.node 2 (BinTree.leaf (274767441860, 1002872082749)) (BinTree.leaf (282441860465, 1002595853088)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (290116279070, 1002327102398)) (BinTree.leaf (297790697674, 1002065438194))) (BinTree.node 2 (BinTree.leaf (305465116279, 1001810498050)) (BinTree.leaf (313139534884, 1001561946613))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (320813953488, 1001319472968)) (BinTree.leaf (328488372093, 1001082788328))) (BinTree.node 2 (BinTree.leaf (336162790698, 1000851623977)) (BinTree.leaf (343837209302, 1000625729459)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (351511627907, 1000404870961)) (BinTree.leaf (359186046512, 1000188829868))) (BinTree.node 2 (BinTree.leaf (366860465116, 999977401477)) (BinTree.leaf (374534883721, 999770393841)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (382209302326, 999567626735)) (BinTree.leaf (389883720930, 999368930714))) (BinTree.node 2 (BinTree.leaf (397558139535, 999174146280)) (BinTree.leaf (405232558140, 998983123109)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (412906976744, 998795719370)) (BinTree.leaf (420581395349, 998611801092))) (BinTree.node 2 (BinTree.leaf (428255813953, 998431241596)) (BinTree.leaf (435930232558, 998253920976))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (443604651163, 998079725624)) (BinTree.leaf (451279069767, 997908547798))) (BinTree.node 2 (BinTree.leaf (458953488372, 997740285223)) (BinTree.leaf (466627906977, 997574840730)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (474302325581, 997412121923)) (BinTree.leaf (481976744186, 997252040866))) (BinTree.node 2 (BinTree.leaf (489651162791, 997094513808)) (BinTree.leaf (497325581395, 996939460916))))))

private def tanTab_100_ch6 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (505000000000, 996786806038)) (BinTree.leaf (512674418605, 996636476479))) (BinTree.node 2 (BinTree.leaf (520348837209, 996488402794)) (BinTree.leaf (528023255814, 996342518599)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (535697674419, 996198760394)) (BinTree.leaf (543372093023, 996057067397))) (BinTree.node 2 (BinTree.leaf (551046511628, 995917381391)) (BinTree.leaf (558720930233, 995779646585))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (566395348837, 995643809476)) (BinTree.leaf (574069767442, 995509818731))) (BinTree.node 2 (BinTree.leaf (581744186047, 995377625067)) (BinTree.leaf (589418604651, 995247181145)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (597093023256, 995118441472)) (BinTree.leaf (604767441860, 994991362300))) (BinTree.node 2 (BinTree.leaf (612441860465, 994865901544)) (BinTree.leaf (620116279070, 994742018695)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (627790697674, 994619674745)) (BinTree.leaf (635465116279, 994498832113))) (BinTree.node 2 (BinTree.leaf (643139534884, 994379454572)) (BinTree.leaf (650813953488, 994261507194)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (658488372093, 994144956280)) (BinTree.leaf (666162790698, 994029769307))) (BinTree.node 2 (BinTree.leaf (673837209302, 993915914873)) (BinTree.leaf (681511627907, 993803362647))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (689186046512, 993692083321)) (BinTree.leaf (696860465116, 993582048562))) (BinTree.node 2 (BinTree.leaf (704534883721, 993473230972)) (BinTree.leaf (712209302326, 993365604047)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (719883720930, 993259142137)) (BinTree.leaf (727558139535, 993153820411))) (BinTree.node 2 (BinTree.leaf (735232558140, 993049614823)) (BinTree.leaf (742906976744, 992946502079))))))

private def tanTab_100_ch7 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (750581395349, 992844459602)) (BinTree.leaf (758255813953, 992743465510))) (BinTree.node 2 (BinTree.leaf (765930232558, 992643498584)) (BinTree.leaf (773604651163, 992544538240)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (781279069767, 992446564507)) (BinTree.leaf (788953488372, 992349558000))) (BinTree.node 2 (BinTree.leaf (796627906977, 992253499900)) (BinTree.leaf (804302325581, 992158371932))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (811976744186, 992064156341)) (BinTree.leaf (819651162791, 991970835877))) (BinTree.node 2 (BinTree.leaf (827325581395, 991878393773)) (BinTree.leaf (835000000000, 991786813727)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (842674418605, 991696079887)) (BinTree.leaf (850348837209, 991606176834))) (BinTree.node 2 (BinTree.leaf (858023255814, 991517089565)) (BinTree.leaf (865697674419, 991428803479)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (873372093023, 991341304364)) (BinTree.leaf (881046511628, 991254578381))) (BinTree.node 2 (BinTree.leaf (888720930233, 991168612053)) (BinTree.leaf (896395348837, 991083392252)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (904069767442, 990998906187)) (BinTree.leaf (911744186047, 990915141391))) (BinTree.node 2 (BinTree.leaf (919418604651, 990832085712)) (BinTree.leaf (927093023256, 990749727304))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (934767441860, 990668054612)) (BinTree.leaf (942441860465, 990587056367))) (BinTree.node 2 (BinTree.leaf (950116279070, 990506721576)) (BinTree.leaf (957790697674, 990427039511)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (965465116279, 990347999700)) (BinTree.leaf (973139534884, 990269591924))) (BinTree.node 2 (BinTree.leaf (980813953488, 990191806204)) (BinTree.leaf (988488372093, 990114632794))))))

private def tanTab_100_ch8 : BinTree (ℕ × ℕ) :=
  BinTree.node 2 (BinTree.leaf (996162790698, 990038062177)) (BinTree.leaf (1000000000000, 990000000002))

private theorem tanTab_100_ch0_wf : tanTab_100_ch0.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_100_ch0_all : tanTab_100_ch0.allIdx (fun _ e => checkTangentEntry 100 e) 0 = true := rfl
private theorem tanTab_100_ch1_wf : tanTab_100_ch1.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_100_ch1_all : tanTab_100_ch1.allIdx (fun _ e => checkTangentEntry 100 e) 32 = true := rfl
private theorem tanTab_100_ch2_wf : tanTab_100_ch2.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_100_ch2_all : tanTab_100_ch2.allIdx (fun _ e => checkTangentEntry 100 e) 64 = true := rfl
private theorem tanTab_100_ch3_wf : tanTab_100_ch3.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_100_ch3_all : tanTab_100_ch3.allIdx (fun _ e => checkTangentEntry 100 e) 96 = true := rfl
private theorem tanTab_100_ch4_wf : tanTab_100_ch4.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_100_ch4_all : tanTab_100_ch4.allIdx (fun _ e => checkTangentEntry 100 e) 128 = true := rfl
private theorem tanTab_100_ch5_wf : tanTab_100_ch5.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_100_ch5_all : tanTab_100_ch5.allIdx (fun _ e => checkTangentEntry 100 e) 160 = true := rfl
private theorem tanTab_100_ch6_wf : tanTab_100_ch6.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_100_ch6_all : tanTab_100_ch6.allIdx (fun _ e => checkTangentEntry 100 e) 192 = true := rfl
private theorem tanTab_100_ch7_wf : tanTab_100_ch7.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_100_ch7_all : tanTab_100_ch7.allIdx (fun _ e => checkTangentEntry 100 e) 224 = true := rfl
private theorem tanTab_100_ch8_wf : tanTab_100_ch8.wf := BinTree.wf_node rfl (trivial) (trivial)
private theorem tanTab_100_ch8_all : tanTab_100_ch8.allIdx (fun _ e => checkTangentEntry 100 e) 256 = true := rfl

private def tanTab_100_nd0 : BinTree (ℕ × ℕ) := BinTree.node 64 tanTab_100_ch0 tanTab_100_ch1
private theorem tanTab_100_nd0_wf : tanTab_100_nd0.wf := BinTree.wf_node rfl tanTab_100_ch0_wf tanTab_100_ch1_wf
private theorem tanTab_100_nd0_all : tanTab_100_nd0.allIdx (fun _ e => checkTangentEntry 100 e) 0 = true :=
  BinTree.allIdx_node tanTab_100_ch0_all tanTab_100_ch1_all

private def tanTab_100_nd1 : BinTree (ℕ × ℕ) := BinTree.node 64 tanTab_100_ch2 tanTab_100_ch3
private theorem tanTab_100_nd1_wf : tanTab_100_nd1.wf := BinTree.wf_node rfl tanTab_100_ch2_wf tanTab_100_ch3_wf
private theorem tanTab_100_nd1_all : tanTab_100_nd1.allIdx (fun _ e => checkTangentEntry 100 e) 64 = true :=
  BinTree.allIdx_node tanTab_100_ch2_all tanTab_100_ch3_all

private def tanTab_100_nd2 : BinTree (ℕ × ℕ) := BinTree.node 128 tanTab_100_nd0 tanTab_100_nd1
private theorem tanTab_100_nd2_wf : tanTab_100_nd2.wf := BinTree.wf_node rfl tanTab_100_nd0_wf tanTab_100_nd1_wf
private theorem tanTab_100_nd2_all : tanTab_100_nd2.allIdx (fun _ e => checkTangentEntry 100 e) 0 = true :=
  BinTree.allIdx_node tanTab_100_nd0_all tanTab_100_nd1_all

private def tanTab_100_nd3 : BinTree (ℕ × ℕ) := BinTree.node 64 tanTab_100_ch4 tanTab_100_ch5
private theorem tanTab_100_nd3_wf : tanTab_100_nd3.wf := BinTree.wf_node rfl tanTab_100_ch4_wf tanTab_100_ch5_wf
private theorem tanTab_100_nd3_all : tanTab_100_nd3.allIdx (fun _ e => checkTangentEntry 100 e) 128 = true :=
  BinTree.allIdx_node tanTab_100_ch4_all tanTab_100_ch5_all

private def tanTab_100_nd4 : BinTree (ℕ × ℕ) := BinTree.node 34 tanTab_100_ch7 tanTab_100_ch8
private theorem tanTab_100_nd4_wf : tanTab_100_nd4.wf := BinTree.wf_node rfl tanTab_100_ch7_wf tanTab_100_ch8_wf
private theorem tanTab_100_nd4_all : tanTab_100_nd4.allIdx (fun _ e => checkTangentEntry 100 e) 224 = true :=
  BinTree.allIdx_node tanTab_100_ch7_all tanTab_100_ch8_all

private def tanTab_100_nd5 : BinTree (ℕ × ℕ) := BinTree.node 66 tanTab_100_ch6 tanTab_100_nd4
private theorem tanTab_100_nd5_wf : tanTab_100_nd5.wf := BinTree.wf_node rfl tanTab_100_ch6_wf tanTab_100_nd4_wf
private theorem tanTab_100_nd5_all : tanTab_100_nd5.allIdx (fun _ e => checkTangentEntry 100 e) 192 = true :=
  BinTree.allIdx_node tanTab_100_ch6_all tanTab_100_nd4_all

private def tanTab_100_nd6 : BinTree (ℕ × ℕ) := BinTree.node 130 tanTab_100_nd3 tanTab_100_nd5
private theorem tanTab_100_nd6_wf : tanTab_100_nd6.wf := BinTree.wf_node rfl tanTab_100_nd3_wf tanTab_100_nd5_wf
private theorem tanTab_100_nd6_all : tanTab_100_nd6.allIdx (fun _ e => checkTangentEntry 100 e) 128 = true :=
  BinTree.allIdx_node tanTab_100_nd3_all tanTab_100_nd5_all

def tanTab_100 : BinTree (ℕ × ℕ) := BinTree.node 258 tanTab_100_nd2 tanTab_100_nd6
theorem tanTab_100_wf : tanTab_100.wf := BinTree.wf_node rfl tanTab_100_nd2_wf tanTab_100_nd6_wf
theorem tanTab_100_all : tanTab_100.allIdx (fun _ e => checkTangentEntry 100 e) 0 = true :=
  BinTree.allIdx_node tanTab_100_nd2_all tanTab_100_nd6_all

theorem tanTab_100_size : tanTab_100.size = 258 := rfl

theorem tanTab_100_sound : ∀ idx < tanTab_100.size, checkTangentEntry 100 (tanTab_100.get idx) = true := by
  intro idx hidx
  simpa using BinTree.allIdx_sound tanTab_100 0 tanTab_100_wf tanTab_100_all idx hidx

/-! ## Certified 258-Entry Tangent Table for `N = 200` -/
private def tanTab_200_ch0 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (39062500, 1046801365716)) (BinTree.leaf (117187500, 1041066985565))) (BinTree.node 2 (BinTree.leaf (195312500, 1038411359952)) (BinTree.leaf (273437500, 1036665845692)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (351562500, 1035364018361)) (BinTree.leaf (429687500, 1034325703259))) (BinTree.node 2 (BinTree.leaf (507812500, 1033462122303)) (BinTree.leaf (585937500, 1032722940270))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (664062500, 1032076848214)) (BinTree.leaf (742187500, 1031503040769))) (BinTree.node 2 (BinTree.leaf (820312500, 1030986987942)) (BinTree.leaf (898437500, 1030518140982)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (976562500, 1030088599224)) (BinTree.leaf (1054687500, 1029692292024))) (BinTree.node 2 (BinTree.leaf (1132812500, 1029324454020)) (BinTree.leaf (1210937500, 1028981275927)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (1289062500, 1028659664814)) (BinTree.leaf (1367187500, 1028357075083))) (BinTree.node 2 (BinTree.leaf (1445312500, 1028071386526)) (BinTree.leaf (1523437500, 1027800814557)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (1601562500, 1027543842931)) (BinTree.leaf (1679687500, 1027299172523))) (BinTree.node 2 (BinTree.leaf (1757812500, 1027065681765)) (BinTree.leaf (1835937500, 1026842395709))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (1914062500, 1026628461541)) (BinTree.leaf (1992187500, 1026423129002))) (BinTree.node 2 (BinTree.leaf (2070312500, 1026225734584)) (BinTree.leaf (2148437500, 1026035688652)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (2226562500, 1025852464876)) (BinTree.leaf (2304687500, 1025675591482))) (BinTree.node 2 (BinTree.leaf (2382812500, 1025504643966)) (BinTree.leaf (2460937500, 1025339238987))))))

private def tanTab_200_ch1 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (2539062500, 1025179029209)) (BinTree.leaf (2617187500, 1025023698933))) (BinTree.node 2 (BinTree.leaf (2695312500, 1024872960371)) (BinTree.leaf (2773437500, 1024726550446)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (2851562500, 1024584228046)) (BinTree.leaf (2929687500, 1024445771645))) (BinTree.node 2 (BinTree.leaf (3007812500, 1024310977237)) (BinTree.leaf (3085937500, 1024179656540))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (3164062500, 1024051635416)) (BinTree.leaf (3242187500, 1023926752494))) (BinTree.node 2 (BinTree.leaf (3320312500, 1023804857950)) (BinTree.leaf (3398437500, 1023685812429)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (3476562500, 1023569486098)) (BinTree.leaf (3554687500, 1023455757793))) (BinTree.node 2 (BinTree.leaf (3632812500, 1023344514267)) (BinTree.leaf (3710937500, 1023235649513)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (3789062500, 1023129064162)) (BinTree.leaf (3867187500, 1023024664940))) (BinTree.node 2 (BinTree.leaf (3945312500, 1022922364179)) (BinTree.leaf (4023437500, 1022822079376)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (4101562500, 1022723732796)) (BinTree.leaf (4179687500, 1022627251114))) (BinTree.node 2 (BinTree.leaf (4257812500, 1022532565083)) (BinTree.leaf (4335937500, 1022439609242))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (4414062500, 1022348321640)) (BinTree.leaf (4492187500, 1022258643596))) (BinTree.node 2 (BinTree.leaf (4570312500, 1022170519466)) (BinTree.leaf (4648437500, 1022083896443)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (4726562500, 1021998724362)) (BinTree.leaf (4804687500, 1021914955532))) (BinTree.node 2 (BinTree.leaf (4882812500, 1021832544572)) (BinTree.leaf (4960937500, 1021751448266))))))

private def tanTab_200_ch2 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (5039062500, 1021671625429)) (BinTree.leaf (5117187500, 1021593036776))) (BinTree.node 2 (BinTree.leaf (5195312500, 1021515644815)) (BinTree.leaf (5273437500, 1021439413734)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (5351562500, 1021364309302)) (BinTree.leaf (5429687500, 1021290298782))) (BinTree.node 2 (BinTree.leaf (5507812500, 1021217350840)) (BinTree.leaf (5585937500, 1021145435468))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (5664062500, 1021074523913)) (BinTree.leaf (5742187500, 1021004588603))) (BinTree.node 2 (BinTree.leaf (5820312500, 1020935603087)) (BinTree.leaf (5898437500, 1020867541974)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (5976562500, 1020800380876)) (BinTree.leaf (6054687500, 1020734096358))) (BinTree.node 2 (BinTree.leaf (6132812500, 1020668665886)) (BinTree.leaf (6210937500, 1020604067785)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (6289062500, 1020540281193)) (BinTree.leaf (6367187500, 1020477286024))) (BinTree.node 2 (BinTree.leaf (6445312500, 1020415062925)) (BinTree.leaf (6523437500, 1020353593247)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (6601562500, 1020292859003)) (BinTree.leaf (6679687500, 1020232842850))) (BinTree.node 2 (BinTree.leaf (6757812500, 1020173528042)) (BinTree.leaf (6835937500, 1020114898419))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (6914062500, 1020056938368)) (BinTree.leaf (6992187500, 1019999632806))) (BinTree.node 2 (BinTree.leaf (7070312500, 1019942967150)) (BinTree.leaf (7148437500, 1019886927304)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (7226562500, 1019831499627)) (BinTree.leaf (7304687500, 1019776670922))) (BinTree.node 2 (BinTree.leaf (7382812500, 1019722428413)) (BinTree.leaf (7460937500, 1019668759728))))))

private def tanTab_200_ch3 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (7539062500, 1019615652883)) (BinTree.leaf (7617187500, 1019563096264))) (BinTree.node 2 (BinTree.leaf (7695312500, 1019511078615)) (BinTree.leaf (7773437500, 1019459589019)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (7851562500, 1019408616889)) (BinTree.leaf (7929687500, 1019358151952))) (BinTree.node 2 (BinTree.leaf (8007812500, 1019308184240)) (BinTree.leaf (8085937500, 1019258704073))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (8164062500, 1019209702051)) (BinTree.leaf (8242187500, 1019161169044))) (BinTree.node 2 (BinTree.leaf (8320312500, 1019113096181)) (BinTree.leaf (8398437500, 1019065474840)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (8476562500, 1019018296638)) (BinTree.leaf (8554687500, 1018971553424))) (BinTree.node 2 (BinTree.leaf (8632812500, 1018925237268)) (BinTree.leaf (8710937500, 1018879340458)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (8789062500, 1018833855487)) (BinTree.leaf (8867187500, 1018788775046))) (BinTree.node 2 (BinTree.leaf (8945312500, 1018744092021)) (BinTree.leaf (9023437500, 1018699799484)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (9101562500, 1018655890684)) (BinTree.leaf (9179687500, 1018612359046))) (BinTree.node 2 (BinTree.leaf (9257812500, 1018569198162)) (BinTree.leaf (9335937500, 1018526401783))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (9414062500, 1018483963822)) (BinTree.leaf (9492187500, 1018441878338))) (BinTree.node 2 (BinTree.leaf (9570312500, 1018400139538)) (BinTree.leaf (9648437500, 1018358741772)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (9726562500, 1018317679525)) (BinTree.leaf (9804687500, 1018276947415))) (BinTree.node 2 (BinTree.leaf (9882812500, 1018236540189)) (BinTree.leaf (9960937500, 1018196452718))))))

private def tanTab_200_ch4 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (13837209302, 1016524471554)) (BinTree.leaf (21511627907, 1014284326209))) (BinTree.node 2 (BinTree.leaf (29186046512, 1012738229679)) (BinTree.leaf (36860465116, 1011556806519)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (44534883721, 1010600663730)) (BinTree.leaf (52209302326, 1009797616580))) (BinTree.node 2 (BinTree.leaf (59883720930, 1009105415449)) (BinTree.leaf (67558139535, 1008497189711))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (75232558140, 1007954786638)) (BinTree.leaf (82906976744, 1007465366422))) (BinTree.node 2 (BinTree.leaf (90581395349, 1007019512449)) (BinTree.leaf (98255813953, 1006610113454)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (105930232558, 1006231667653)) (BinTree.leaf (113604651163, 1005879831074))) (BinTree.node 2 (BinTree.leaf (121279069767, 1005551113965)) (BinTree.leaf (128953488372, 1005242670606)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (136627906977, 1004952150020)) (BinTree.leaf (144302325581, 1004677587581))) (BinTree.node 2 (BinTree.leaf (151976744186, 1004417324764)) (BinTree.leaf (159651162791, 1004169948703)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (167325581395, 1003934245962)) (BinTree.leaf (175000000000, 1003709166700))) (BinTree.node 2 (BinTree.leaf (182674418605, 1003493796527)) (BinTree.leaf (190348837209, 1003287334173))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (198023255814, 1003089073571)) (BinTree.leaf (205697674419, 1002898389351))) (BinTree.node 2 (BinTree.leaf (213372093023, 1002714724998)) (BinTree.leaf (221046511628, 1002537583105)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (228720930233, 1002366517290)) (BinTree.leaf (236395348837, 1002201125449))) (BinTree.node 2 (BinTree.leaf (244069767442, 1002041044091)) (BinTree.leaf (251744186047, 1001885943546))))))

private def tanTab_200_ch5 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (259418604651, 1001735523899)) (BinTree.leaf (267093023256, 1001589511513))) (BinTree.node 2 (BinTree.leaf (274767441860, 1001447656048)) (BinTree.leaf (282441860465, 1001309727890)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (290116279070, 1001175515927)) (BinTree.leaf (297790697674, 1001044825609))) (BinTree.node 2 (BinTree.leaf (305465116279, 1000917477266)) (BinTree.leaf (313139534884, 1000793304625))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (320813953488, 1000672153513)) (BinTree.leaf (328488372093, 1000553880707))) (BinTree.node 2 (BinTree.leaf (336162790698, 1000438352928)) (BinTree.leaf (343837209302, 1000325445936)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (351511627907, 1000215043734)) (BinTree.leaf (359186046512, 1000107037853))) (BinTree.node 2 (BinTree.leaf (366860465116, 1000001326716)) (BinTree.leaf (374534883721, 999897815064)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (382209302326, 999796413448)) (BinTree.leaf (389883720930, 999697037760))) (BinTree.node 2 (BinTree.leaf (397558139535, 999599608819)) (BinTree.leaf (405232558140, 999504051997)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (412906976744, 999410296868)) (BinTree.leaf (420581395349, 999318276909))) (BinTree.node 2 (BinTree.leaf (428255813953, 999227929208)) (BinTree.leaf (435930232558, 999139194212))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (443604651163, 999052015493)) (BinTree.leaf (451279069767, 998966339528))) (BinTree.node 2 (BinTree.leaf (458953488372, 998882115510)) (BinTree.leaf (466627906977, 998799295162)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (474302325581, 998717832573)) (BinTree.leaf (481976744186, 998637684048))) (BinTree.node 2 (BinTree.leaf (489651162791, 998558807965)) (BinTree.leaf (497325581395, 998481164648))))))

private def tanTab_200_ch6 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (505000000000, 998404716247)) (BinTree.leaf (512674418605, 998329426627))) (BinTree.node 2 (BinTree.leaf (520348837209, 998255261265)) (BinTree.leaf (528023255814, 998182187161)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (535697674419, 998110172742)) (BinTree.leaf (543372093023, 998039187785))) (BinTree.node 2 (BinTree.leaf (551046511628, 997969203343)) (BinTree.leaf (558720930233, 997900191671))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (566395348837, 997832126161)) (BinTree.leaf (574069767442, 997764981280))) (BinTree.node 2 (BinTree.leaf (581744186047, 997698732518)) (BinTree.leaf (589418604651, 997633356325)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (597093023256, 997568830070)) (BinTree.leaf (604767441860, 997505131990))) (BinTree.node 2 (BinTree.leaf (612441860465, 997442241146)) (BinTree.leaf (620116279070, 997380137382)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (627790697674, 997318801290)) (BinTree.leaf (635465116279, 997258214166))) (BinTree.node 2 (BinTree.leaf (643139534884, 997198357984)) (BinTree.leaf (650813953488, 997139215361)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (658488372093, 997080769523)) (BinTree.leaf (666162790698, 997023004284))) (BinTree.node 2 (BinTree.leaf (673837209302, 996965904012)) (BinTree.leaf (681511627907, 996909453608))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (689186046512, 996853638483)) (BinTree.leaf (696860465116, 996798444531))) (BinTree.node 2 (BinTree.leaf (704534883721, 996743858111)) (BinTree.leaf (712209302326, 996689866026)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (719883720930, 996636455504)) (BinTree.leaf (727558139535, 996583614182))) (BinTree.node 2 (BinTree.leaf (735232558140, 996531330082)) (BinTree.leaf (742906976744, 996479591606))))))

private def tanTab_200_ch7 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (750581395349, 996428387509)) (BinTree.leaf (758255813953, 996377706892))) (BinTree.node 2 (BinTree.leaf (765930232558, 996327539186)) (BinTree.leaf (773604651163, 996277874139)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (781279069767, 996228701800)) (BinTree.leaf (788953488372, 996180012515))) (BinTree.node 2 (BinTree.leaf (796627906977, 996131796907)) (BinTree.leaf (804302325581, 996084045871))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (811976744186, 996036750561)) (BinTree.leaf (819651162791, 995989902382))) (BinTree.node 2 (BinTree.leaf (827325581395, 995943492980)) (BinTree.leaf (835000000000, 995897514230)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (842674418605, 995851958234)) (BinTree.leaf (850348837209, 995806817307))) (BinTree.node 2 (BinTree.leaf (858023255814, 995762083972)) (BinTree.leaf (865697674419, 995717750952)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (873372093023, 995673811164)) (BinTree.leaf (881046511628, 995630257708))) (BinTree.node 2 (BinTree.leaf (888720930233, 995587083868)) (BinTree.leaf (896395348837, 995544283100)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (904069767442, 995501849026)) (BinTree.leaf (911744186047, 995459775432))) (BinTree.node 2 (BinTree.leaf (919418604651, 995418056259)) (BinTree.leaf (927093023256, 995376685601))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (934767441860, 995335657697)) (BinTree.leaf (942441860465, 995294966929))) (BinTree.node 2 (BinTree.leaf (950116279070, 995254607814)) (BinTree.leaf (957790697674, 995214575002)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (965465116279, 995174863273)) (BinTree.leaf (973139534884, 995135467529))) (BinTree.node 2 (BinTree.leaf (980813953488, 995096382794)) (BinTree.leaf (988488372093, 995057604208))))))

private def tanTab_200_ch8 : BinTree (ℕ × ℕ) :=
  BinTree.node 2 (BinTree.leaf (996162790698, 995019127022)) (BinTree.leaf (1000000000000, 995000000002))

private theorem tanTab_200_ch0_wf : tanTab_200_ch0.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_200_ch0_all : tanTab_200_ch0.allIdx (fun _ e => checkTangentEntry 200 e) 0 = true := rfl
private theorem tanTab_200_ch1_wf : tanTab_200_ch1.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_200_ch1_all : tanTab_200_ch1.allIdx (fun _ e => checkTangentEntry 200 e) 32 = true := rfl
private theorem tanTab_200_ch2_wf : tanTab_200_ch2.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_200_ch2_all : tanTab_200_ch2.allIdx (fun _ e => checkTangentEntry 200 e) 64 = true := rfl
private theorem tanTab_200_ch3_wf : tanTab_200_ch3.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_200_ch3_all : tanTab_200_ch3.allIdx (fun _ e => checkTangentEntry 200 e) 96 = true := rfl
private theorem tanTab_200_ch4_wf : tanTab_200_ch4.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_200_ch4_all : tanTab_200_ch4.allIdx (fun _ e => checkTangentEntry 200 e) 128 = true := rfl
private theorem tanTab_200_ch5_wf : tanTab_200_ch5.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_200_ch5_all : tanTab_200_ch5.allIdx (fun _ e => checkTangentEntry 200 e) 160 = true := rfl
private theorem tanTab_200_ch6_wf : tanTab_200_ch6.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_200_ch6_all : tanTab_200_ch6.allIdx (fun _ e => checkTangentEntry 200 e) 192 = true := rfl
private theorem tanTab_200_ch7_wf : tanTab_200_ch7.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_200_ch7_all : tanTab_200_ch7.allIdx (fun _ e => checkTangentEntry 200 e) 224 = true := rfl
private theorem tanTab_200_ch8_wf : tanTab_200_ch8.wf := BinTree.wf_node rfl (trivial) (trivial)
private theorem tanTab_200_ch8_all : tanTab_200_ch8.allIdx (fun _ e => checkTangentEntry 200 e) 256 = true := rfl

private def tanTab_200_nd0 : BinTree (ℕ × ℕ) := BinTree.node 64 tanTab_200_ch0 tanTab_200_ch1
private theorem tanTab_200_nd0_wf : tanTab_200_nd0.wf := BinTree.wf_node rfl tanTab_200_ch0_wf tanTab_200_ch1_wf
private theorem tanTab_200_nd0_all : tanTab_200_nd0.allIdx (fun _ e => checkTangentEntry 200 e) 0 = true :=
  BinTree.allIdx_node tanTab_200_ch0_all tanTab_200_ch1_all

private def tanTab_200_nd1 : BinTree (ℕ × ℕ) := BinTree.node 64 tanTab_200_ch2 tanTab_200_ch3
private theorem tanTab_200_nd1_wf : tanTab_200_nd1.wf := BinTree.wf_node rfl tanTab_200_ch2_wf tanTab_200_ch3_wf
private theorem tanTab_200_nd1_all : tanTab_200_nd1.allIdx (fun _ e => checkTangentEntry 200 e) 64 = true :=
  BinTree.allIdx_node tanTab_200_ch2_all tanTab_200_ch3_all

private def tanTab_200_nd2 : BinTree (ℕ × ℕ) := BinTree.node 128 tanTab_200_nd0 tanTab_200_nd1
private theorem tanTab_200_nd2_wf : tanTab_200_nd2.wf := BinTree.wf_node rfl tanTab_200_nd0_wf tanTab_200_nd1_wf
private theorem tanTab_200_nd2_all : tanTab_200_nd2.allIdx (fun _ e => checkTangentEntry 200 e) 0 = true :=
  BinTree.allIdx_node tanTab_200_nd0_all tanTab_200_nd1_all

private def tanTab_200_nd3 : BinTree (ℕ × ℕ) := BinTree.node 64 tanTab_200_ch4 tanTab_200_ch5
private theorem tanTab_200_nd3_wf : tanTab_200_nd3.wf := BinTree.wf_node rfl tanTab_200_ch4_wf tanTab_200_ch5_wf
private theorem tanTab_200_nd3_all : tanTab_200_nd3.allIdx (fun _ e => checkTangentEntry 200 e) 128 = true :=
  BinTree.allIdx_node tanTab_200_ch4_all tanTab_200_ch5_all

private def tanTab_200_nd4 : BinTree (ℕ × ℕ) := BinTree.node 34 tanTab_200_ch7 tanTab_200_ch8
private theorem tanTab_200_nd4_wf : tanTab_200_nd4.wf := BinTree.wf_node rfl tanTab_200_ch7_wf tanTab_200_ch8_wf
private theorem tanTab_200_nd4_all : tanTab_200_nd4.allIdx (fun _ e => checkTangentEntry 200 e) 224 = true :=
  BinTree.allIdx_node tanTab_200_ch7_all tanTab_200_ch8_all

private def tanTab_200_nd5 : BinTree (ℕ × ℕ) := BinTree.node 66 tanTab_200_ch6 tanTab_200_nd4
private theorem tanTab_200_nd5_wf : tanTab_200_nd5.wf := BinTree.wf_node rfl tanTab_200_ch6_wf tanTab_200_nd4_wf
private theorem tanTab_200_nd5_all : tanTab_200_nd5.allIdx (fun _ e => checkTangentEntry 200 e) 192 = true :=
  BinTree.allIdx_node tanTab_200_ch6_all tanTab_200_nd4_all

private def tanTab_200_nd6 : BinTree (ℕ × ℕ) := BinTree.node 130 tanTab_200_nd3 tanTab_200_nd5
private theorem tanTab_200_nd6_wf : tanTab_200_nd6.wf := BinTree.wf_node rfl tanTab_200_nd3_wf tanTab_200_nd5_wf
private theorem tanTab_200_nd6_all : tanTab_200_nd6.allIdx (fun _ e => checkTangentEntry 200 e) 128 = true :=
  BinTree.allIdx_node tanTab_200_nd3_all tanTab_200_nd5_all

def tanTab_200 : BinTree (ℕ × ℕ) := BinTree.node 258 tanTab_200_nd2 tanTab_200_nd6
theorem tanTab_200_wf : tanTab_200.wf := BinTree.wf_node rfl tanTab_200_nd2_wf tanTab_200_nd6_wf
theorem tanTab_200_all : tanTab_200.allIdx (fun _ e => checkTangentEntry 200 e) 0 = true :=
  BinTree.allIdx_node tanTab_200_nd2_all tanTab_200_nd6_all

theorem tanTab_200_size : tanTab_200.size = 258 := rfl

theorem tanTab_200_sound : ∀ idx < tanTab_200.size, checkTangentEntry 200 (tanTab_200.get idx) = true := by
  intro idx hidx
  simpa using BinTree.allIdx_sound tanTab_200 0 tanTab_200_wf tanTab_200_all idx hidx

/-! ## Certified 258-Entry Tangent Table for `N = 400` -/
private def tanTab_400_ch0 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (39062500, 1023136325767)) (BinTree.leaf (117187500, 1020330105864))) (BinTree.node 2 (BinTree.leaf (195312500, 1019027910628)) (BinTree.leaf (273437500, 1018171084550)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (351562500, 1017531582756)) (BinTree.leaf (429687500, 1017021238855))) (BinTree.node 2 (BinTree.leaf (507812500, 1016596583656)) (BinTree.leaf (585937500, 1016232959132))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (664062500, 1015915021599)) (BinTree.leaf (742187500, 1015632571387))) (BinTree.node 2 (BinTree.leaf (820312500, 1015378483125)) (BinTree.leaf (898437500, 1015147582417)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (976562500, 1014935992874)) (BinTree.leaf (1054687500, 1014740735332))) (BinTree.node 2 (BinTree.leaf (1132812500, 1014559470720)) (BinTree.leaf (1210937500, 1014390328907)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (1289062500, 1014231791183)) (BinTree.leaf (1367187500, 1014082607392))) (BinTree.node 2 (BinTree.leaf (1445312500, 1013941736128)) (BinTree.leaf (1523437500, 1013808300713)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (1601562500, 1013681556187)) (BinTree.leaf (1679687500, 1013560864186))) (BinTree.node 2 (BinTree.leaf (1757812500, 1013445673524)) (BinTree.leaf (1835937500, 1013335505016))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (1914062500, 1013229939458)) (BinTree.leaf (1992187500, 1013128608019))) (BinTree.node 2 (BinTree.leaf (2070312500, 1013031184479)) (BinTree.leaf (2148437500, 1012937378914)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (2226562500, 1012846932500)) (BinTree.leaf (2304687500, 1012759613220))) (BinTree.node 2 (BinTree.leaf (2382812500, 1012675212287)) (BinTree.leaf (2460937500, 1012593541142))))))

private def tanTab_400_ch1 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (2539062500, 1012514428923)) (BinTree.leaf (2617187500, 1012437720320))) (BinTree.node 2 (BinTree.leaf (2695312500, 1012363273740)) (BinTree.leaf (2773437500, 1012290959741)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (2851562500, 1012220659678)) (BinTree.leaf (2929687500, 1012152264537))) (BinTree.node 2 (BinTree.leaf (3007812500, 1012085673920)) (BinTree.leaf (3085937500, 1012020795158))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (3164062500, 1011957542540)) (BinTree.leaf (3242187500, 1011895836634))) (BinTree.node 2 (BinTree.leaf (3320312500, 1011835603686)) (BinTree.leaf (3398437500, 1011776775093)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (3476562500, 1011719286935)) (BinTree.leaf (3554687500, 1011663079557))) (BinTree.node 2 (BinTree.leaf (3632812500, 1011608097196)) (BinTree.leaf (3710937500, 1011554287656)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (3789062500, 1011501602003)) (BinTree.leaf (3867187500, 1011449994304))) (BinTree.node 2 (BinTree.leaf (3945312500, 1011399421383)) (BinTree.leaf (4023437500, 1011349842606)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (4101562500, 1011301219688)) (BinTree.leaf (4179687500, 1011253516510))) (BinTree.node 2 (BinTree.leaf (4257812500, 1011206698963)) (BinTree.leaf (4335937500, 1011160734801))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (4414062500, 1011115593505)) (BinTree.leaf (4492187500, 1011071246165))) (BinTree.node 2 (BinTree.leaf (4570312500, 1011027665367)) (BinTree.leaf (4648437500, 1010984825094)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (4726562500, 1010942700629)) (BinTree.leaf (4804687500, 1010901268472))) (BinTree.node 2 (BinTree.leaf (4882812500, 1010860506262)) (BinTree.leaf (4960937500, 1010820392703))))))

private def tanTab_400_ch2 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (5039062500, 1010780907500)) (BinTree.leaf (5117187500, 1010742031292))) (BinTree.node 2 (BinTree.leaf (5195312500, 1010703745602)) (BinTree.leaf (5273437500, 1010666032779)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (5351562500, 1010628875953)) (BinTree.leaf (5429687500, 1010592258987))) (BinTree.node 2 (BinTree.leaf (5507812500, 1010556166437)) (BinTree.leaf (5585937500, 1010520583511))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (5664062500, 1010485496036)) (BinTree.leaf (5742187500, 1010450890420))) (BinTree.node 2 (BinTree.leaf (5820312500, 1010416753623)) (BinTree.leaf (5898437500, 1010383073127)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (5976562500, 1010349836908)) (BinTree.leaf (6054687500, 1010317033414))) (BinTree.node 2 (BinTree.leaf (6132812500, 1010284651533)) (BinTree.leaf (6210937500, 1010252680579)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (6289062500, 1010221110265)) (BinTree.leaf (6367187500, 1010189930686))) (BinTree.node 2 (BinTree.leaf (6445312500, 1010159132300)) (BinTree.leaf (6523437500, 1010128705910)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (6601562500, 1010098642648)) (BinTree.leaf (6679687500, 1010068933959))) (BinTree.node 2 (BinTree.leaf (6757812500, 1010039571586)) (BinTree.leaf (6835937500, 1010010547558))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (6914062500, 1009981854175)) (BinTree.leaf (6992187500, 1009953483998))) (BinTree.node 2 (BinTree.leaf (7070312500, 1009925429836)) (BinTree.leaf (7148437500, 1009897684734)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (7226562500, 1009870241965)) (BinTree.leaf (7304687500, 1009843095018))) (BinTree.node 2 (BinTree.leaf (7382812500, 1009816237593)) (BinTree.leaf (7460937500, 1009789663586))))))

private def tanTab_400_ch3 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (7539062500, 1009763367085)) (BinTree.leaf (7617187500, 1009737342360))) (BinTree.node 2 (BinTree.leaf (7695312500, 1009711583860)) (BinTree.leaf (7773437500, 1009686086198)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (7851562500, 1009660844151)) (BinTree.leaf (7929687500, 1009635852651))) (BinTree.node 2 (BinTree.leaf (8007812500, 1009611106779)) (BinTree.leaf (8085937500, 1009586601760))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (8164062500, 1009562332956)) (BinTree.leaf (8242187500, 1009538295862))) (BinTree.node 2 (BinTree.leaf (8320312500, 1009514486101)) (BinTree.leaf (8398437500, 1009490899418)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (8476562500, 1009467531676)) (BinTree.leaf (8554687500, 1009444378854))) (BinTree.node 2 (BinTree.leaf (8632812500, 1009421437039)) (BinTree.leaf (8710937500, 1009398702425)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (8789062500, 1009376171305)) (BinTree.leaf (8867187500, 1009353840075))) (BinTree.node 2 (BinTree.leaf (8945312500, 1009331705224)) (BinTree.leaf (9023437500, 1009309763330)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (9101562500, 1009288011064)) (BinTree.leaf (9179687500, 1009266445180))) (BinTree.node 2 (BinTree.leaf (9257812500, 1009245062515)) (BinTree.leaf (9335937500, 1009223859986))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (9414062500, 1009202834586)) (BinTree.leaf (9492187500, 1009181983385))) (BinTree.node 2 (BinTree.leaf (9570312500, 1009161303522)) (BinTree.leaf (9648437500, 1009140792209)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (9726562500, 1009120446723)) (BinTree.leaf (9804687500, 1009100264408))) (BinTree.node 2 (BinTree.leaf (9882812500, 1009080242671)) (BinTree.leaf (9960937500, 1009060378980))))))

private def tanTab_400_ch4 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (13837209302, 1008231549179)) (BinTree.leaf (21511627907, 1007120001461))) (BinTree.node 2 (BinTree.leaf (29186046512, 1006352120831)) (BinTree.leaf (36860465116, 1005764962862)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (44534883721, 1005289516371)) (BinTree.leaf (52209302326, 1004890023601))) (BinTree.node 2 (BinTree.leaf (59883720930, 1004545546032)) (BinTree.leaf (67558139535, 1004242761734))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (75232558140, 1003972667962)) (BinTree.leaf (82906976744, 1003728895033))) (BinTree.node 2 (BinTree.leaf (90581395349, 1003506770257)) (BinTree.leaf (98255813953, 1003302764067)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (105930232558, 1003114145153)) (BinTree.leaf (113604651163, 1002938756563))) (BinTree.node 2 (BinTree.leaf (121279069767, 1002774865183)) (BinTree.leaf (128953488372, 1002621057502)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (136627906977, 1002476165570)) (BinTree.leaf (144302325581, 1002339213227))) (BinTree.node 2 (BinTree.leaf (151976744186, 1002209376288)) (BinTree.leaf (159651162791, 1002085952553)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (167325581395, 1001968338863)) (BinTree.leaf (175000000000, 1001856013311))) (BinTree.node 2 (BinTree.leaf (182674418605, 1001748521278)) (BinTree.leaf (190348837209, 1001645464339))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (198023255814, 1001546491374)) (BinTree.leaf (205697674419, 1001451291360))) (BinTree.node 2 (BinTree.leaf (213372093023, 1001359587491)) (BinTree.leaf (221046511628, 1001271132338)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (228720930233, 1001185703835)) (BinTree.leaf (236395348837, 1001103101925))) (BinTree.node 2 (BinTree.leaf (244069767442, 1001023145747)) (BinTree.leaf (251744186047, 1000945671254))))))

private def tanTab_400_ch5 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (259418604651, 1000870529194)) (BinTree.leaf (267093023256, 1000797583383))) (BinTree.node 2 (BinTree.leaf (274767441860, 1000726709222)) (BinTree.leaf (282441860465, 1000657792418)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (290116279070, 1000590727880)) (BinTree.leaf (297790697674, 1000525418758))) (BinTree.node 2 (BinTree.leaf (305465116279, 1000461775601)) (BinTree.leaf (313139534884, 1000399715622))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (320813953488, 1000339162056)) (BinTree.leaf (328488372093, 1000280043585))) (BinTree.node 2 (BinTree.leaf (336162790698, 1000222293838)) (BinTree.leaf (343837209302, 1000165850942)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (351511627907, 1000110657125)) (BinTree.leaf (359186046512, 1000056658362))) (BinTree.node 2 (BinTree.leaf (366860465116, 1000003804059)) (BinTree.leaf (374534883721, 999952046766)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (382209302326, 999901341922)) (BinTree.leaf (389883720930, 999851647629))) (BinTree.node 2 (BinTree.leaf (397558139535, 999802924437)) (BinTree.leaf (405232558140, 999755135166)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (412906976744, 999708244726)) (BinTree.leaf (420581395349, 999662219970))) (BinTree.node 2 (BinTree.leaf (428255813953, 999617029550)) (BinTree.leaf (435930232558, 999572643790))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (443604651163, 999529034569)) (BinTree.leaf (451279069767, 999486175214))) (BinTree.node 2 (BinTree.leaf (458953488372, 999444040403)) (BinTree.leaf (466627906977, 999402606075)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (474302325581, 999361849346)) (BinTree.leaf (481976744186, 999321748437))) (BinTree.node 2 (BinTree.leaf (489651162791, 999282282602)) (BinTree.leaf (497325581395, 999243432061))))))

private def tanTab_400_ch6 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (505000000000, 999205177947)) (BinTree.leaf (512674418605, 999167502245))) (BinTree.node 2 (BinTree.leaf (520348837209, 999130387745)) (BinTree.leaf (528023255814, 999093817993)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (535697674419, 999057777248)) (BinTree.leaf (543372093023, 999022250442))) (BinTree.node 2 (BinTree.leaf (551046511628, 998987223140)) (BinTree.leaf (558720930233, 998952681507))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (566395348837, 998918612277)) (BinTree.leaf (574069767442, 998885002716))) (BinTree.node 2 (BinTree.leaf (581744186047, 998851840601)) (BinTree.leaf (589418604651, 998819114188)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (597093023256, 998786812192)) (BinTree.leaf (604767441860, 998754923756))) (BinTree.node 2 (BinTree.leaf (612441860465, 998723438440)) (BinTree.leaf (620116279070, 998692346188)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (627790697674, 998661637321)) (BinTree.leaf (635465116279, 998631302510))) (BinTree.node 2 (BinTree.leaf (643139534884, 998601332763)) (BinTree.leaf (650813953488, 998571719407)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (658488372093, 998542454078)) (BinTree.leaf (666162790698, 998513528698))) (BinTree.node 2 (BinTree.leaf (673837209302, 998484935471)) (BinTree.leaf (681511627907, 998456666864))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (689186046512, 998428715597)) (BinTree.leaf (696860465116, 998401074634))) (BinTree.node 2 (BinTree.leaf (704534883721, 998373737168)) (BinTree.leaf (712209302326, 998346696615)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (719883720930, 998319946603)) (BinTree.leaf (727558139535, 998293480962))) (BinTree.node 2 (BinTree.leaf (735232558140, 998267293716)) (BinTree.leaf (742906976744, 998241379077))))))

private def tanTab_400_ch7 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (750581395349, 998215731434)) (BinTree.leaf (758255813953, 998190345349))) (BinTree.node 2 (BinTree.leaf (765930232558, 998165215547)) (BinTree.leaf (773604651163, 998140336910)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (781279069767, 998115704475)) (BinTree.leaf (788953488372, 998091313422))) (BinTree.node 2 (BinTree.leaf (796627906977, 998067159072)) (BinTree.leaf (804302325581, 998043236880))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (811976744186, 998019542432)) (BinTree.leaf (819651162791, 997996071436))) (BinTree.node 2 (BinTree.leaf (827325581395, 997972819724)) (BinTree.leaf (835000000000, 997949783241)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (842674418605, 997926958042)) (BinTree.leaf (850348837209, 997904340294))) (BinTree.node 2 (BinTree.leaf (858023255814, 997881926262)) (BinTree.leaf (865697674419, 997859712316)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (873372093023, 997837694917)) (BinTree.leaf (881046511628, 997815870624))) (BinTree.node 2 (BinTree.leaf (888720930233, 997794236082)) (BinTree.leaf (896395348837, 997772788024)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (904069767442, 997751523266)) (BinTree.leaf (911744186047, 997730438707))) (BinTree.node 2 (BinTree.leaf (919418604651, 997709531320)) (BinTree.leaf (927093023256, 997688798158))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (934767441860, 997668236343)) (BinTree.leaf (942441860465, 997647843071))) (BinTree.node 2 (BinTree.leaf (950116279070, 997627615604)) (BinTree.leaf (957790697674, 997607551270)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (965465116279, 997587647464)) (BinTree.leaf (973139534884, 997567901640))) (BinTree.node 2 (BinTree.leaf (980813953488, 997548311312)) (BinTree.leaf (988488372093, 997528874054))))))

private def tanTab_400_ch8 : BinTree (ℕ × ℕ) :=
  BinTree.node 2 (BinTree.leaf (996162790698, 997509587495)) (BinTree.leaf (1000000000000, 997500000002))

private theorem tanTab_400_ch0_wf : tanTab_400_ch0.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_400_ch0_all : tanTab_400_ch0.allIdx (fun _ e => checkTangentEntry 400 e) 0 = true := rfl
private theorem tanTab_400_ch1_wf : tanTab_400_ch1.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_400_ch1_all : tanTab_400_ch1.allIdx (fun _ e => checkTangentEntry 400 e) 32 = true := rfl
private theorem tanTab_400_ch2_wf : tanTab_400_ch2.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_400_ch2_all : tanTab_400_ch2.allIdx (fun _ e => checkTangentEntry 400 e) 64 = true := rfl
private theorem tanTab_400_ch3_wf : tanTab_400_ch3.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_400_ch3_all : tanTab_400_ch3.allIdx (fun _ e => checkTangentEntry 400 e) 96 = true := rfl
private theorem tanTab_400_ch4_wf : tanTab_400_ch4.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_400_ch4_all : tanTab_400_ch4.allIdx (fun _ e => checkTangentEntry 400 e) 128 = true := rfl
private theorem tanTab_400_ch5_wf : tanTab_400_ch5.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_400_ch5_all : tanTab_400_ch5.allIdx (fun _ e => checkTangentEntry 400 e) 160 = true := rfl
private theorem tanTab_400_ch6_wf : tanTab_400_ch6.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_400_ch6_all : tanTab_400_ch6.allIdx (fun _ e => checkTangentEntry 400 e) 192 = true := rfl
private theorem tanTab_400_ch7_wf : tanTab_400_ch7.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_400_ch7_all : tanTab_400_ch7.allIdx (fun _ e => checkTangentEntry 400 e) 224 = true := rfl
private theorem tanTab_400_ch8_wf : tanTab_400_ch8.wf := BinTree.wf_node rfl (trivial) (trivial)
private theorem tanTab_400_ch8_all : tanTab_400_ch8.allIdx (fun _ e => checkTangentEntry 400 e) 256 = true := rfl

private def tanTab_400_nd0 : BinTree (ℕ × ℕ) := BinTree.node 64 tanTab_400_ch0 tanTab_400_ch1
private theorem tanTab_400_nd0_wf : tanTab_400_nd0.wf := BinTree.wf_node rfl tanTab_400_ch0_wf tanTab_400_ch1_wf
private theorem tanTab_400_nd0_all : tanTab_400_nd0.allIdx (fun _ e => checkTangentEntry 400 e) 0 = true :=
  BinTree.allIdx_node tanTab_400_ch0_all tanTab_400_ch1_all

private def tanTab_400_nd1 : BinTree (ℕ × ℕ) := BinTree.node 64 tanTab_400_ch2 tanTab_400_ch3
private theorem tanTab_400_nd1_wf : tanTab_400_nd1.wf := BinTree.wf_node rfl tanTab_400_ch2_wf tanTab_400_ch3_wf
private theorem tanTab_400_nd1_all : tanTab_400_nd1.allIdx (fun _ e => checkTangentEntry 400 e) 64 = true :=
  BinTree.allIdx_node tanTab_400_ch2_all tanTab_400_ch3_all

private def tanTab_400_nd2 : BinTree (ℕ × ℕ) := BinTree.node 128 tanTab_400_nd0 tanTab_400_nd1
private theorem tanTab_400_nd2_wf : tanTab_400_nd2.wf := BinTree.wf_node rfl tanTab_400_nd0_wf tanTab_400_nd1_wf
private theorem tanTab_400_nd2_all : tanTab_400_nd2.allIdx (fun _ e => checkTangentEntry 400 e) 0 = true :=
  BinTree.allIdx_node tanTab_400_nd0_all tanTab_400_nd1_all

private def tanTab_400_nd3 : BinTree (ℕ × ℕ) := BinTree.node 64 tanTab_400_ch4 tanTab_400_ch5
private theorem tanTab_400_nd3_wf : tanTab_400_nd3.wf := BinTree.wf_node rfl tanTab_400_ch4_wf tanTab_400_ch5_wf
private theorem tanTab_400_nd3_all : tanTab_400_nd3.allIdx (fun _ e => checkTangentEntry 400 e) 128 = true :=
  BinTree.allIdx_node tanTab_400_ch4_all tanTab_400_ch5_all

private def tanTab_400_nd4 : BinTree (ℕ × ℕ) := BinTree.node 34 tanTab_400_ch7 tanTab_400_ch8
private theorem tanTab_400_nd4_wf : tanTab_400_nd4.wf := BinTree.wf_node rfl tanTab_400_ch7_wf tanTab_400_ch8_wf
private theorem tanTab_400_nd4_all : tanTab_400_nd4.allIdx (fun _ e => checkTangentEntry 400 e) 224 = true :=
  BinTree.allIdx_node tanTab_400_ch7_all tanTab_400_ch8_all

private def tanTab_400_nd5 : BinTree (ℕ × ℕ) := BinTree.node 66 tanTab_400_ch6 tanTab_400_nd4
private theorem tanTab_400_nd5_wf : tanTab_400_nd5.wf := BinTree.wf_node rfl tanTab_400_ch6_wf tanTab_400_nd4_wf
private theorem tanTab_400_nd5_all : tanTab_400_nd5.allIdx (fun _ e => checkTangentEntry 400 e) 192 = true :=
  BinTree.allIdx_node tanTab_400_ch6_all tanTab_400_nd4_all

private def tanTab_400_nd6 : BinTree (ℕ × ℕ) := BinTree.node 130 tanTab_400_nd3 tanTab_400_nd5
private theorem tanTab_400_nd6_wf : tanTab_400_nd6.wf := BinTree.wf_node rfl tanTab_400_nd3_wf tanTab_400_nd5_wf
private theorem tanTab_400_nd6_all : tanTab_400_nd6.allIdx (fun _ e => checkTangentEntry 400 e) 128 = true :=
  BinTree.allIdx_node tanTab_400_nd3_all tanTab_400_nd5_all

def tanTab_400 : BinTree (ℕ × ℕ) := BinTree.node 258 tanTab_400_nd2 tanTab_400_nd6
theorem tanTab_400_wf : tanTab_400.wf := BinTree.wf_node rfl tanTab_400_nd2_wf tanTab_400_nd6_wf
theorem tanTab_400_all : tanTab_400.allIdx (fun _ e => checkTangentEntry 400 e) 0 = true :=
  BinTree.allIdx_node tanTab_400_nd2_all tanTab_400_nd6_all

theorem tanTab_400_size : tanTab_400.size = 258 := rfl

theorem tanTab_400_sound : ∀ idx < tanTab_400.size, checkTangentEntry 400 (tanTab_400.get idx) = true := by
  intro idx hidx
  simpa using BinTree.allIdx_sound tanTab_400 0 tanTab_400_wf tanTab_400_all idx hidx

/-! ## Certified 258-Entry Tangent Table for `N = 1000` -/
private def tanTab_1000_ch0 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (39062500, 1009191835115)) (BinTree.leaf (117187500, 1008083733362))) (BinTree.node 2 (BinTree.leaf (195312500, 1007568909863)) (BinTree.leaf (273437500, 1007229947928)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (351562500, 1006976848314)) (BinTree.leaf (429687500, 1006774797843))) (BinTree.node 2 (BinTree.leaf (507812500, 1006606626048)) (BinTree.leaf (585937500, 1006462590097))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (664062500, 1006336625959)) (BinTree.leaf (742187500, 1006224701753))) (BinTree.node 2 (BinTree.leaf (820312500, 1006124000344)) (BinTree.leaf (898437500, 1006032475618)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (976562500, 1005948594509)) (BinTree.leaf (1054687500, 1005871178637))) (BinTree.node 2 (BinTree.leaf (1132812500, 1005799302692)) (BinTree.leaf (1210937500, 1005732226791)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (1289062500, 1005669350019)) (BinTree.leaf (1367187500, 1005610177672))) (BinTree.node 2 (BinTree.leaf (1445312500, 1005554297617)) (BinTree.leaf (1523437500, 1005501362878)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (1601562500, 1005451078589)) (BinTree.leaf (1679687500, 1005403192056))) (BinTree.node 2 (BinTree.leaf (1757812500, 1005357485079)) (BinTree.leaf (1835937500, 1005313767947))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (1914062500, 1005271874685)) (BinTree.leaf (1992187500, 1005231659251))) (BinTree.node 2 (BinTree.leaf (2070312500, 1005192992472)) (BinTree.leaf (2148437500, 1005155759535)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (2226562500, 1005119857939)) (BinTree.leaf (2304687500, 1005085195797))) (BinTree.node 2 (BinTree.leaf (2382812500, 1005051690413)) (BinTree.leaf (2460937500, 1005019267101))))))

private def tanTab_1000_ch1 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (2539062500, 1004987858184)) (BinTree.leaf (2617187500, 1004957402137))) (BinTree.node 2 (BinTree.leaf (2695312500, 1004927842870)) (BinTree.leaf (2773437500, 1004899129103)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (2851562500, 1004871213831)) (BinTree.leaf (2929687500, 1004844053863))) (BinTree.node 2 (BinTree.leaf (3007812500, 1004817609420)) (BinTree.leaf (3085937500, 1004791843785))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (3164062500, 1004766722994)) (BinTree.leaf (3242187500, 1004742215573))) (BinTree.node 2 (BinTree.leaf (3320312500, 1004718292294)) (BinTree.leaf (3398437500, 1004694925970)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (3476562500, 1004672091271)) (BinTree.leaf (3554687500, 1004649764554))) (BinTree.node 2 (BinTree.leaf (3632812500, 1004627923719)) (BinTree.leaf (3710937500, 1004606548078)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (3789062500, 1004585618236)) (BinTree.leaf (3867187500, 1004565115986))) (BinTree.node 2 (BinTree.leaf (3945312500, 1004545024215)) (BinTree.leaf (4023437500, 1004525326816)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (4101562500, 1004506008611)) (BinTree.leaf (4179687500, 1004487055284))) (BinTree.node 2 (BinTree.leaf (4257812500, 1004468453313)) (BinTree.leaf (4335937500, 1004450189913))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (4414062500, 1004432252986)) (BinTree.leaf (4492187500, 1004414631070))) (BinTree.node 2 (BinTree.leaf (4570312500, 1004397313297)) (BinTree.leaf (4648437500, 1004380289350)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (4726562500, 1004363549431)) (BinTree.leaf (4804687500, 1004347084221))) (BinTree.node 2 (BinTree.leaf (4882812500, 1004330884854)) (BinTree.leaf (4960937500, 1004314942885))))))

private def tanTab_1000_ch2 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (5039062500, 1004299250268)) (BinTree.leaf (5117187500, 1004283799324))) (BinTree.node 2 (BinTree.leaf (5195312500, 1004268582727)) (BinTree.leaf (5273437500, 1004253593477)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (5351562500, 1004238824884)) (BinTree.leaf (5429687500, 1004224270549))) (BinTree.node 2 (BinTree.leaf (5507812500, 1004209924347)) (BinTree.leaf (5585937500, 1004195780411))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (5664062500, 1004181833120)) (BinTree.leaf (5742187500, 1004168077083))) (BinTree.node 2 (BinTree.leaf (5820312500, 1004154507130)) (BinTree.leaf (5898437500, 1004141118294)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (5976562500, 1004127905807)) (BinTree.leaf (6054687500, 1004114865086))) (BinTree.node 2 (BinTree.leaf (6132812500, 1004101991725)) (BinTree.leaf (6210937500, 1004089281484)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (6289062500, 1004076730283)) (BinTree.leaf (6367187500, 1004064334193))) (BinTree.node 2 (BinTree.leaf (6445312500, 1004052089429)) (BinTree.leaf (6523437500, 1004039992342)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (6601562500, 1004028039415)) (BinTree.leaf (6679687500, 1004016227254))) (BinTree.node 2 (BinTree.leaf (6757812500, 1004004552583)) (BinTree.leaf (6835937500, 1003993012240))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (6914062500, 1003981603171)) (BinTree.leaf (6992187500, 1003970322423))) (BinTree.node 2 (BinTree.leaf (7070312500, 1003959167144)) (BinTree.leaf (7148437500, 1003948134576)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (7226562500, 1003937222048)) (BinTree.leaf (7304687500, 1003926426978))) (BinTree.node 2 (BinTree.leaf (7382812500, 1003915746866)) (BinTree.leaf (7460937500, 1003905179290))))))

private def tanTab_1000_ch3 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (7539062500, 1003894721904)) (BinTree.leaf (7617187500, 1003884372435))) (BinTree.node 2 (BinTree.leaf (7695312500, 1003874128681)) (BinTree.leaf (7773437500, 1003863988503)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (7851562500, 1003853949830)) (BinTree.leaf (7929687500, 1003844010650))) (BinTree.node 2 (BinTree.leaf (8007812500, 1003834169011)) (BinTree.leaf (8085937500, 1003824423019))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (8164062500, 1003814770833)) (BinTree.leaf (8242187500, 1003805210666))) (BinTree.node 2 (BinTree.leaf (8320312500, 1003795740780)) (BinTree.leaf (8398437500, 1003786359487)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (8476562500, 1003777065145)) (BinTree.leaf (8554687500, 1003767856159))) (BinTree.node 2 (BinTree.leaf (8632812500, 1003758730975)) (BinTree.leaf (8710937500, 1003749688083)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (8789062500, 1003740726013)) (BinTree.leaf (8867187500, 1003731843333))) (BinTree.node 2 (BinTree.leaf (8945312500, 1003723038650)) (BinTree.leaf (9023437500, 1003714310606)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (9101562500, 1003705657881)) (BinTree.leaf (9179687500, 1003697079184))) (BinTree.node 2 (BinTree.leaf (9257812500, 1003688573262)) (BinTree.leaf (9335937500, 1003680138890))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (9414062500, 1003671774875)) (BinTree.leaf (9492187500, 1003663480054))) (BinTree.node 2 (BinTree.leaf (9570312500, 1003655253292)) (BinTree.leaf (9648437500, 1003647093481)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (9726562500, 1003638999542)) (BinTree.leaf (9804687500, 1003630970419))) (BinTree.node 2 (BinTree.leaf (9882812500, 1003623005084)) (BinTree.leaf (9960937500, 1003615102531))))))

private def tanTab_1000_ch4 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (13837209302, 1003285278394)) (BinTree.leaf (21511627907, 1002842694140))) (BinTree.node 2 (BinTree.leaf (29186046512, 1002536776398)) (BinTree.leaf (36860465116, 1002302762671)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (44534883721, 1002113211853)) (BinTree.leaf (52209302326, 1001953900644))) (BinTree.node 2 (BinTree.leaf (59883720930, 1001816498087)) (BinTree.leaf (67558139535, 1001695702474))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (75232558140, 1001587930284)) (BinTree.leaf (82906976744, 1001490645640))) (BinTree.node 2 (BinTree.leaf (90581395349, 1001401987972)) (BinTree.leaf (98255813953, 1001320551685)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (105930232558, 1001245248933)) (BinTree.leaf (113604651163, 1001175220530))) (BinTree.node 2 (BinTree.leaf (121279069767, 1001109776042)) (BinTree.leaf (128953488372, 1001048352301)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (136627906977, 1000990483930)) (BinTree.leaf (144302325581, 1000935781936))) (BinTree.node 2 (BinTree.leaf (151976744186, 1000883917862)) (BinTree.leaf (159651162791, 1000834611840)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (167325581395, 1000787623456)) (BinTree.leaf (175000000000, 1000742744672))) (BinTree.node 2 (BinTree.leaf (182674418605, 1000699794254)) (BinTree.leaf (190348837209, 1000658613364))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (198023255814, 1000619062010)) (BinTree.leaf (205697674419, 1000581016181))) (BinTree.node 2 (BinTree.leaf (213372093023, 1000544365503)) (BinTree.leaf (221046511628, 1000509011310)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (228720930233, 1000474865045)) (BinTree.leaf (236395348837, 1000441846923))) (BinTree.node 2 (BinTree.leaf (244069767442, 1000409884811)) (BinTree.leaf (251744186047, 1000378913280))))))

private def tanTab_1000_ch5 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (259418604651, 1000348872798)) (BinTree.leaf (267093023256, 1000319709044))) (BinTree.node 2 (BinTree.leaf (274767441860, 1000291372314)) (BinTree.leaf (282441860465, 1000263817015)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (290116279070, 1000237001223)) (BinTree.leaf (297790697674, 1000210886298))) (BinTree.node 2 (BinTree.leaf (305465116279, 1000185436552)) (BinTree.leaf (313139534884, 1000160618956))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (320813953488, 1000136402878)) (BinTree.leaf (328488372093, 1000112759864))) (BinTree.node 2 (BinTree.leaf (336162790698, 1000089663428)) (BinTree.leaf (343837209302, 1000067088881)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (351511627907, 1000045013169)) (BinTree.leaf (359186046512, 1000023414732))) (BinTree.node 2 (BinTree.leaf (366860465116, 1000002273378)) (BinTree.leaf (374534883721, 999981570171)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (382209302326, 999961287326)) (BinTree.leaf (389883720930, 999941408121))) (BinTree.node 2 (BinTree.leaf (397558139535, 999921916810)) (BinTree.leaf (405232558140, 999902798552)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (412906976744, 999884039342)) (BinTree.leaf (420581395349, 999865625948))) (BinTree.node 2 (BinTree.leaf (428255813953, 999847545857)) (BinTree.leaf (435930232558, 999829787222))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (443604651163, 999812338818)) (BinTree.leaf (451279069767, 999795189996))) (BinTree.node 2 (BinTree.leaf (458953488372, 999778330647)) (BinTree.leaf (466627906977, 999761751166)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (474302325581, 999745442417)) (BinTree.leaf (481976744186, 999729395703))) (BinTree.node 2 (BinTree.leaf (489651162791, 999713602742)) (BinTree.leaf (497325581395, 999698055637))))))

private def tanTab_1000_ch6 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (505000000000, 999682746854)) (BinTree.leaf (512674418605, 999667669199))) (BinTree.node 2 (BinTree.leaf (520348837209, 999652815802)) (BinTree.leaf (528023255814, 999638180092)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (535697674419, 999623755783)) (BinTree.leaf (543372093023, 999609536859))) (BinTree.node 2 (BinTree.leaf (551046511628, 999595517554)) (BinTree.leaf (558720930233, 999581692344))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (566395348837, 999568055932)) (BinTree.leaf (574069767442, 999554603231))) (BinTree.node 2 (BinTree.leaf (581744186047, 999541329361)) (BinTree.leaf (589418604651, 999528229631)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (597093023256, 999515299534)) (BinTree.leaf (604767441860, 999502534734))) (BinTree.node 2 (BinTree.leaf (612441860465, 999489931061)) (BinTree.leaf (620116279070, 999477484499)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (627790697674, 999465191182)) (BinTree.leaf (635465116279, 999453047383))) (BinTree.node 2 (BinTree.leaf (643139534884, 999441049512)) (BinTree.leaf (650813953488, 999429194103)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (658488372093, 999417477817)) (BinTree.leaf (666162790698, 999405897425))) (BinTree.node 2 (BinTree.leaf (673837209302, 999394449815)) (BinTree.leaf (681511627907, 999383131976))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (689186046512, 999371941001)) (BinTree.leaf (696860465116, 999360874078))) (BinTree.node 2 (BinTree.leaf (704534883721, 999349928490)) (BinTree.leaf (712209302326, 999339101605)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (719883720930, 999328390878)) (BinTree.leaf (727558139535, 999317793843))) (BinTree.node 2 (BinTree.leaf (735232558140, 999307308114)) (BinTree.leaf (742906976744, 999296931379))))))

private def tanTab_1000_ch7 : BinTree (ℕ × ℕ) :=
  BinTree.node 32 (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (750581395349, 999286661394)) (BinTree.leaf (758255813953, 999276495989))) (BinTree.node 2 (BinTree.leaf (765930232558, 999266433054)) (BinTree.leaf (773604651163, 999256470546)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (781279069767, 999246606481)) (BinTree.leaf (788953488372, 999236838934))) (BinTree.node 2 (BinTree.leaf (796627906977, 999227166035)) (BinTree.leaf (804302325581, 999217585968))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (811976744186, 999208096969)) (BinTree.leaf (819651162791, 999198697323))) (BinTree.node 2 (BinTree.leaf (827325581395, 999189385366)) (BinTree.leaf (835000000000, 999180159476)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (842674418605, 999171018077)) (BinTree.leaf (850348837209, 999161959638))) (BinTree.node 2 (BinTree.leaf (858023255814, 999152982665)) (BinTree.leaf (865697674419, 999144085709)))))) (BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (873372093023, 999135267356)) (BinTree.leaf (881046511628, 999126526229))) (BinTree.node 2 (BinTree.leaf (888720930233, 999117860989)) (BinTree.leaf (896395348837, 999109270330)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (904069767442, 999100752979)) (BinTree.leaf (911744186047, 999092307697))) (BinTree.node 2 (BinTree.leaf (919418604651, 999083933274)) (BinTree.leaf (927093023256, 999075628533))))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (934767441860, 999067392323)) (BinTree.leaf (942441860465, 999059223524))) (BinTree.node 2 (BinTree.leaf (950116279070, 999051121042)) (BinTree.leaf (957790697674, 999043083808)))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf (965465116279, 999035110782)) (BinTree.leaf (973139534884, 999027200945))) (BinTree.node 2 (BinTree.leaf (980813953488, 999019353304)) (BinTree.leaf (988488372093, 999011566890))))))

private def tanTab_1000_ch8 : BinTree (ℕ × ℕ) :=
  BinTree.node 2 (BinTree.leaf (996162790698, 999003840755)) (BinTree.leaf (1000000000000, 999000000002))

private theorem tanTab_1000_ch0_wf : tanTab_1000_ch0.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_1000_ch0_all : tanTab_1000_ch0.allIdx (fun _ e => checkTangentEntry 1000 e) 0 = true := rfl
private theorem tanTab_1000_ch1_wf : tanTab_1000_ch1.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_1000_ch1_all : tanTab_1000_ch1.allIdx (fun _ e => checkTangentEntry 1000 e) 32 = true := rfl
private theorem tanTab_1000_ch2_wf : tanTab_1000_ch2.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_1000_ch2_all : tanTab_1000_ch2.allIdx (fun _ e => checkTangentEntry 1000 e) 64 = true := rfl
private theorem tanTab_1000_ch3_wf : tanTab_1000_ch3.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_1000_ch3_all : tanTab_1000_ch3.allIdx (fun _ e => checkTangentEntry 1000 e) 96 = true := rfl
private theorem tanTab_1000_ch4_wf : tanTab_1000_ch4.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_1000_ch4_all : tanTab_1000_ch4.allIdx (fun _ e => checkTangentEntry 1000 e) 128 = true := rfl
private theorem tanTab_1000_ch5_wf : tanTab_1000_ch5.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_1000_ch5_all : tanTab_1000_ch5.allIdx (fun _ e => checkTangentEntry 1000 e) 160 = true := rfl
private theorem tanTab_1000_ch6_wf : tanTab_1000_ch6.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_1000_ch6_all : tanTab_1000_ch6.allIdx (fun _ e => checkTangentEntry 1000 e) 192 = true := rfl
private theorem tanTab_1000_ch7_wf : tanTab_1000_ch7.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))))
private theorem tanTab_1000_ch7_all : tanTab_1000_ch7.allIdx (fun _ e => checkTangentEntry 1000 e) 224 = true := rfl
private theorem tanTab_1000_ch8_wf : tanTab_1000_ch8.wf := BinTree.wf_node rfl (trivial) (trivial)
private theorem tanTab_1000_ch8_all : tanTab_1000_ch8.allIdx (fun _ e => checkTangentEntry 1000 e) 256 = true := rfl

private def tanTab_1000_nd0 : BinTree (ℕ × ℕ) := BinTree.node 64 tanTab_1000_ch0 tanTab_1000_ch1
private theorem tanTab_1000_nd0_wf : tanTab_1000_nd0.wf := BinTree.wf_node rfl tanTab_1000_ch0_wf tanTab_1000_ch1_wf
private theorem tanTab_1000_nd0_all : tanTab_1000_nd0.allIdx (fun _ e => checkTangentEntry 1000 e) 0 = true :=
  BinTree.allIdx_node tanTab_1000_ch0_all tanTab_1000_ch1_all

private def tanTab_1000_nd1 : BinTree (ℕ × ℕ) := BinTree.node 64 tanTab_1000_ch2 tanTab_1000_ch3
private theorem tanTab_1000_nd1_wf : tanTab_1000_nd1.wf := BinTree.wf_node rfl tanTab_1000_ch2_wf tanTab_1000_ch3_wf
private theorem tanTab_1000_nd1_all : tanTab_1000_nd1.allIdx (fun _ e => checkTangentEntry 1000 e) 64 = true :=
  BinTree.allIdx_node tanTab_1000_ch2_all tanTab_1000_ch3_all

private def tanTab_1000_nd2 : BinTree (ℕ × ℕ) := BinTree.node 128 tanTab_1000_nd0 tanTab_1000_nd1
private theorem tanTab_1000_nd2_wf : tanTab_1000_nd2.wf := BinTree.wf_node rfl tanTab_1000_nd0_wf tanTab_1000_nd1_wf
private theorem tanTab_1000_nd2_all : tanTab_1000_nd2.allIdx (fun _ e => checkTangentEntry 1000 e) 0 = true :=
  BinTree.allIdx_node tanTab_1000_nd0_all tanTab_1000_nd1_all

private def tanTab_1000_nd3 : BinTree (ℕ × ℕ) := BinTree.node 64 tanTab_1000_ch4 tanTab_1000_ch5
private theorem tanTab_1000_nd3_wf : tanTab_1000_nd3.wf := BinTree.wf_node rfl tanTab_1000_ch4_wf tanTab_1000_ch5_wf
private theorem tanTab_1000_nd3_all : tanTab_1000_nd3.allIdx (fun _ e => checkTangentEntry 1000 e) 128 = true :=
  BinTree.allIdx_node tanTab_1000_ch4_all tanTab_1000_ch5_all

private def tanTab_1000_nd4 : BinTree (ℕ × ℕ) := BinTree.node 34 tanTab_1000_ch7 tanTab_1000_ch8
private theorem tanTab_1000_nd4_wf : tanTab_1000_nd4.wf := BinTree.wf_node rfl tanTab_1000_ch7_wf tanTab_1000_ch8_wf
private theorem tanTab_1000_nd4_all : tanTab_1000_nd4.allIdx (fun _ e => checkTangentEntry 1000 e) 224 = true :=
  BinTree.allIdx_node tanTab_1000_ch7_all tanTab_1000_ch8_all

private def tanTab_1000_nd5 : BinTree (ℕ × ℕ) := BinTree.node 66 tanTab_1000_ch6 tanTab_1000_nd4
private theorem tanTab_1000_nd5_wf : tanTab_1000_nd5.wf := BinTree.wf_node rfl tanTab_1000_ch6_wf tanTab_1000_nd4_wf
private theorem tanTab_1000_nd5_all : tanTab_1000_nd5.allIdx (fun _ e => checkTangentEntry 1000 e) 192 = true :=
  BinTree.allIdx_node tanTab_1000_ch6_all tanTab_1000_nd4_all

private def tanTab_1000_nd6 : BinTree (ℕ × ℕ) := BinTree.node 130 tanTab_1000_nd3 tanTab_1000_nd5
private theorem tanTab_1000_nd6_wf : tanTab_1000_nd6.wf := BinTree.wf_node rfl tanTab_1000_nd3_wf tanTab_1000_nd5_wf
private theorem tanTab_1000_nd6_all : tanTab_1000_nd6.allIdx (fun _ e => checkTangentEntry 1000 e) 128 = true :=
  BinTree.allIdx_node tanTab_1000_nd3_all tanTab_1000_nd5_all

def tanTab_1000 : BinTree (ℕ × ℕ) := BinTree.node 258 tanTab_1000_nd2 tanTab_1000_nd6
theorem tanTab_1000_wf : tanTab_1000.wf := BinTree.wf_node rfl tanTab_1000_nd2_wf tanTab_1000_nd6_wf
theorem tanTab_1000_all : tanTab_1000.allIdx (fun _ e => checkTangentEntry 1000 e) 0 = true :=
  BinTree.allIdx_node tanTab_1000_nd2_all tanTab_1000_nd6_all

theorem tanTab_1000_size : tanTab_1000.size = 258 := rfl

theorem tanTab_1000_sound : ∀ idx < tanTab_1000.size, checkTangentEntry 1000 (tanTab_1000.get idx) = true := by
  intro idx hidx
  simpa using BinTree.allIdx_sound tanTab_1000 0 tanTab_1000_wf tanTab_1000_all idx hidx

/-! ## Zero-Oracle Certificate `c01_b2_g1_2` (`b=2, γ=1/2, M=128, N=200`) -/
private def c01_b2_g1_2_V_ch0 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998541) (BinTree.leaf 998553)) (BinTree.node 2 (BinTree.leaf 998572) (BinTree.leaf 998600))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998631) (BinTree.leaf 998669)) (BinTree.node 2 (BinTree.leaf 998705) (BinTree.leaf 998752)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998795) (BinTree.leaf 998848)) (BinTree.node 2 (BinTree.leaf 998892) (BinTree.leaf 998950))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999003) (BinTree.leaf 999064)) (BinTree.node 2 (BinTree.leaf 999113) (BinTree.leaf 999178))))
private def c01_b2_g1_2_V_ch1 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999233) (BinTree.leaf 999299)) (BinTree.node 2 (BinTree.leaf 999349) (BinTree.leaf 999416))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999474) (BinTree.leaf 999543)) (BinTree.node 2 (BinTree.leaf 999592) (BinTree.leaf 999660)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999712) (BinTree.leaf 999780)) (BinTree.node 2 (BinTree.leaf 999827) (BinTree.leaf 999894))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999948) (BinTree.leaf 1000013)) (BinTree.node 2 (BinTree.leaf 1000057) (BinTree.leaf 1000120))))
private def c01_b2_g1_2_V_ch2 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000168) (BinTree.leaf 1000229)) (BinTree.node 2 (BinTree.leaf 1000268) (BinTree.leaf 1000327))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000373) (BinTree.leaf 1000429)) (BinTree.node 2 (BinTree.leaf 1000463) (BinTree.leaf 1000516)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000553) (BinTree.leaf 1000602)) (BinTree.node 2 (BinTree.leaf 1000632) (BinTree.leaf 1000678))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000713) (BinTree.leaf 1000755)) (BinTree.node 2 (BinTree.leaf 1000779) (BinTree.leaf 1000817))))
private def c01_b2_g1_2_V_ch3 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000844) (BinTree.leaf 1000878)) (BinTree.node 2 (BinTree.leaf 1000897) (BinTree.leaf 1000927))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000949) (BinTree.leaf 1000974)) (BinTree.node 2 (BinTree.leaf 1000988) (BinTree.leaf 1001008)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001021) (BinTree.leaf 1001038)) (BinTree.node 2 (BinTree.leaf 1001046) (BinTree.leaf 1001058))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001065) (BinTree.leaf 1001072)) (BinTree.node 2 (BinTree.leaf 1001075) (BinTree.leaf 1001077))))
private def c01_b2_g1_2_V_ch4 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001077) (BinTree.leaf 1001075)) (BinTree.node 2 (BinTree.leaf 1001072) (BinTree.leaf 1001065))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001058) (BinTree.leaf 1001046)) (BinTree.node 2 (BinTree.leaf 1001038) (BinTree.leaf 1001021)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001008) (BinTree.leaf 1000988)) (BinTree.node 2 (BinTree.leaf 1000974) (BinTree.leaf 1000949))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000927) (BinTree.leaf 1000897)) (BinTree.node 2 (BinTree.leaf 1000878) (BinTree.leaf 1000844))))
private def c01_b2_g1_2_V_ch5 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000817) (BinTree.leaf 1000779)) (BinTree.node 2 (BinTree.leaf 1000755) (BinTree.leaf 1000713))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000678) (BinTree.leaf 1000632)) (BinTree.node 2 (BinTree.leaf 1000602) (BinTree.leaf 1000553)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000516) (BinTree.leaf 1000463)) (BinTree.node 2 (BinTree.leaf 1000429) (BinTree.leaf 1000373))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000327) (BinTree.leaf 1000268)) (BinTree.node 2 (BinTree.leaf 1000229) (BinTree.leaf 1000168))))
private def c01_b2_g1_2_V_ch6 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000120) (BinTree.leaf 1000057)) (BinTree.node 2 (BinTree.leaf 1000013) (BinTree.leaf 999948))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999894) (BinTree.leaf 999827)) (BinTree.node 2 (BinTree.leaf 999780) (BinTree.leaf 999712)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999660) (BinTree.leaf 999592)) (BinTree.node 2 (BinTree.leaf 999543) (BinTree.leaf 999474))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999416) (BinTree.leaf 999349)) (BinTree.node 2 (BinTree.leaf 999299) (BinTree.leaf 999233))))
private def c01_b2_g1_2_V_ch7 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999178) (BinTree.leaf 999113)) (BinTree.node 2 (BinTree.leaf 999064) (BinTree.leaf 999003))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998950) (BinTree.leaf 998892)) (BinTree.node 2 (BinTree.leaf 998848) (BinTree.leaf 998795)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998752) (BinTree.leaf 998705)) (BinTree.node 2 (BinTree.leaf 998669) (BinTree.leaf 998631))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998600) (BinTree.leaf 998572)) (BinTree.node 2 (BinTree.leaf 998553) (BinTree.leaf 998541))))
private theorem c01_b2_g1_2_V_ch0_wf : c01_b2_g1_2_V_ch0.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c01_b2_g1_2_V_ch1_wf : c01_b2_g1_2_V_ch1.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c01_b2_g1_2_V_ch2_wf : c01_b2_g1_2_V_ch2.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c01_b2_g1_2_V_ch3_wf : c01_b2_g1_2_V_ch3.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c01_b2_g1_2_V_ch4_wf : c01_b2_g1_2_V_ch4.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c01_b2_g1_2_V_ch5_wf : c01_b2_g1_2_V_ch5.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c01_b2_g1_2_V_ch6_wf : c01_b2_g1_2_V_ch6.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c01_b2_g1_2_V_ch7_wf : c01_b2_g1_2_V_ch7.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private def c01_b2_g1_2_V_nd0 : BinTree ℕ := BinTree.node 32 c01_b2_g1_2_V_ch0 c01_b2_g1_2_V_ch1
private theorem c01_b2_g1_2_V_nd0_wf : c01_b2_g1_2_V_nd0.wf := BinTree.wf_node rfl c01_b2_g1_2_V_ch0_wf c01_b2_g1_2_V_ch1_wf
private def c01_b2_g1_2_V_nd1 : BinTree ℕ := BinTree.node 32 c01_b2_g1_2_V_ch2 c01_b2_g1_2_V_ch3
private theorem c01_b2_g1_2_V_nd1_wf : c01_b2_g1_2_V_nd1.wf := BinTree.wf_node rfl c01_b2_g1_2_V_ch2_wf c01_b2_g1_2_V_ch3_wf
private def c01_b2_g1_2_V_nd2 : BinTree ℕ := BinTree.node 64 c01_b2_g1_2_V_nd0 c01_b2_g1_2_V_nd1
private theorem c01_b2_g1_2_V_nd2_wf : c01_b2_g1_2_V_nd2.wf := BinTree.wf_node rfl c01_b2_g1_2_V_nd0_wf c01_b2_g1_2_V_nd1_wf
private def c01_b2_g1_2_V_nd3 : BinTree ℕ := BinTree.node 32 c01_b2_g1_2_V_ch4 c01_b2_g1_2_V_ch5
private theorem c01_b2_g1_2_V_nd3_wf : c01_b2_g1_2_V_nd3.wf := BinTree.wf_node rfl c01_b2_g1_2_V_ch4_wf c01_b2_g1_2_V_ch5_wf
private def c01_b2_g1_2_V_nd4 : BinTree ℕ := BinTree.node 32 c01_b2_g1_2_V_ch6 c01_b2_g1_2_V_ch7
private theorem c01_b2_g1_2_V_nd4_wf : c01_b2_g1_2_V_nd4.wf := BinTree.wf_node rfl c01_b2_g1_2_V_ch6_wf c01_b2_g1_2_V_ch7_wf
private def c01_b2_g1_2_V_nd5 : BinTree ℕ := BinTree.node 64 c01_b2_g1_2_V_nd3 c01_b2_g1_2_V_nd4
private theorem c01_b2_g1_2_V_nd5_wf : c01_b2_g1_2_V_nd5.wf := BinTree.wf_node rfl c01_b2_g1_2_V_nd3_wf c01_b2_g1_2_V_nd4_wf
def c01_b2_g1_2_V : BinTree ℕ := BinTree.node 128 c01_b2_g1_2_V_nd2 c01_b2_g1_2_V_nd5
theorem c01_b2_g1_2_V_wf : c01_b2_g1_2_V.wf := BinTree.wf_node rfl c01_b2_g1_2_V_nd2_wf c01_b2_g1_2_V_nd5_wf
theorem c01_b2_g1_2_V_size : c01_b2_g1_2_V.size = 128 := rfl

def c01_b2_g1_2_cert : ZeroOracleCert where
  b := 2
  gn := 1
  gd := 2
  M := 128
  N := 200
  tn := 4
  td := 9
  D_v := 1000000
  V_min := 998541
  V_max := 1001077
  rho_num := 1002594019
  rho_den := 1000000000
  V := c01_b2_g1_2_V

private theorem c01_b2_g1_2_V_ch0_all : c01_b2_g1_2_V_ch0.allIdx (checkZeroOracleRow sinTab tanTab_200 c01_b2_g1_2_cert) 0 = true := rfl
private theorem c01_b2_g1_2_V_ch1_all : c01_b2_g1_2_V_ch1.allIdx (checkZeroOracleRow sinTab tanTab_200 c01_b2_g1_2_cert) 16 = true := rfl
private theorem c01_b2_g1_2_V_ch2_all : c01_b2_g1_2_V_ch2.allIdx (checkZeroOracleRow sinTab tanTab_200 c01_b2_g1_2_cert) 32 = true := rfl
private theorem c01_b2_g1_2_V_ch3_all : c01_b2_g1_2_V_ch3.allIdx (checkZeroOracleRow sinTab tanTab_200 c01_b2_g1_2_cert) 48 = true := rfl
private theorem c01_b2_g1_2_V_ch4_all : c01_b2_g1_2_V_ch4.allIdx (checkZeroOracleRow sinTab tanTab_200 c01_b2_g1_2_cert) 64 = true := rfl
private theorem c01_b2_g1_2_V_ch5_all : c01_b2_g1_2_V_ch5.allIdx (checkZeroOracleRow sinTab tanTab_200 c01_b2_g1_2_cert) 80 = true := rfl
private theorem c01_b2_g1_2_V_ch6_all : c01_b2_g1_2_V_ch6.allIdx (checkZeroOracleRow sinTab tanTab_200 c01_b2_g1_2_cert) 96 = true := rfl
private theorem c01_b2_g1_2_V_ch7_all : c01_b2_g1_2_V_ch7.allIdx (checkZeroOracleRow sinTab tanTab_200 c01_b2_g1_2_cert) 112 = true := rfl
private theorem c01_b2_g1_2_V_nd0_all : c01_b2_g1_2_V_nd0.allIdx (checkZeroOracleRow sinTab tanTab_200 c01_b2_g1_2_cert) 0 = true := BinTree.allIdx_node c01_b2_g1_2_V_ch0_all c01_b2_g1_2_V_ch1_all
private theorem c01_b2_g1_2_V_nd1_all : c01_b2_g1_2_V_nd1.allIdx (checkZeroOracleRow sinTab tanTab_200 c01_b2_g1_2_cert) 32 = true := BinTree.allIdx_node c01_b2_g1_2_V_ch2_all c01_b2_g1_2_V_ch3_all
private theorem c01_b2_g1_2_V_nd2_all : c01_b2_g1_2_V_nd2.allIdx (checkZeroOracleRow sinTab tanTab_200 c01_b2_g1_2_cert) 0 = true := BinTree.allIdx_node c01_b2_g1_2_V_nd0_all c01_b2_g1_2_V_nd1_all
private theorem c01_b2_g1_2_V_nd3_all : c01_b2_g1_2_V_nd3.allIdx (checkZeroOracleRow sinTab tanTab_200 c01_b2_g1_2_cert) 64 = true := BinTree.allIdx_node c01_b2_g1_2_V_ch4_all c01_b2_g1_2_V_ch5_all
private theorem c01_b2_g1_2_V_nd4_all : c01_b2_g1_2_V_nd4.allIdx (checkZeroOracleRow sinTab tanTab_200 c01_b2_g1_2_cert) 96 = true := BinTree.allIdx_node c01_b2_g1_2_V_ch6_all c01_b2_g1_2_V_ch7_all
private theorem c01_b2_g1_2_V_nd5_all : c01_b2_g1_2_V_nd5.allIdx (checkZeroOracleRow sinTab tanTab_200 c01_b2_g1_2_cert) 64 = true := BinTree.allIdx_node c01_b2_g1_2_V_nd3_all c01_b2_g1_2_V_nd4_all
theorem c01_b2_g1_2_V_all : c01_b2_g1_2_V.allIdx (checkZeroOracleRow sinTab tanTab_200 c01_b2_g1_2_cert) 0 = true := BinTree.allIdx_node c01_b2_g1_2_V_nd2_all c01_b2_g1_2_V_nd5_all

theorem c01_b2_g1_2_crossing_check : checkZeroOracleCrossing c01_b2_g1_2_cert = true := rfl

theorem c01_b2_g1_2_zero_oracle :
    (∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (ruelleOp 2 (wEps 2 ((1 : ℝ) / (2 : ℝ)) 200))^[m] (fun _ => 1) t ≤
        ((1002594019 : ℝ) / (1000000000 : ℝ)) ^ m * ((1001077 : ℝ) / (998541 : ℝ))) ∧
    (∀ h : ℝ, h ≤ (200 : ℝ) * (Real.log ((1002594019 : ℝ) / (1000000000 : ℝ)) / Real.log (2 : ℝ)) →
      1 / (3 - h) < (4 : ℝ) / (9 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · exact zeroOracle_continuous_ruelleOp_iter (c := c01_b2_g1_2_cert) sinTab_sound
      (by rw [tanTab_200_size]) tanTab_200_sound
      (show 0 < 2 by norm_num) (show 0 < 2 by norm_num)
      (show 1 ≤ 2 by norm_num) (show 0 < 128 by norm_num)
      (show 0 < 1000000 by norm_num) (show 0 < 998541 by norm_num)
      (show 0 < 1000000000 by norm_num) c01_b2_g1_2_V_wf c01_b2_g1_2_V_size c01_b2_g1_2_V_all
  · exact zeroOracle_crossing (c := c01_b2_g1_2_cert)
      (show 2 ≤ 2 by norm_num) (show 0 < 200 by norm_num)
      (show 0 < 4 by norm_num) (show 0 < 9 by norm_num)
      (show 9 < 3 * 4 by norm_num) (show 0 < 1002594019 by norm_num)
      (show 0 < 1000000000 by norm_num) c01_b2_g1_2_crossing_check

/-! ## Zero-Oracle Certificate `c02_b2_g1_3` (`b=2, γ=1/3, M=40, N=100`) -/
private def c02_b2_g1_3_V_ch0 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000882) (BinTree.leaf 1001261)) (BinTree.node 2 (BinTree.leaf 1001436) (BinTree.leaf 1001742))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001782) (BinTree.leaf 1002000)) (BinTree.node 2 (BinTree.leaf 1002111) (BinTree.leaf 1002235)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1002110) (BinTree.leaf 1002130)) (BinTree.node 2 (BinTree.leaf 1002138) (BinTree.leaf 1002054))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001903) (BinTree.leaf 1001722)) (BinTree.node 2 (BinTree.leaf 1001603) (BinTree.leaf 1001324))))
private def c02_b2_g1_3_V_ch1 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000914) (BinTree.leaf 1000550)) (BinTree.node 2 (BinTree.leaf 1000209) (BinTree.leaf 999790))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999376) (BinTree.leaf 998947)) (BinTree.node 2 (BinTree.leaf 998464) (BinTree.leaf 998074)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 997586) (BinTree.leaf 997322)) (BinTree.node 2 (BinTree.leaf 996999) (BinTree.leaf 997078))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 997192) (BinTree.leaf 997518)) (BinTree.node 2 (BinTree.leaf 997644) (BinTree.leaf 998084))))
private def c02_b2_g1_3_V_ch2 : BinTree ℕ := BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998173) (BinTree.leaf 998664)) (BinTree.node 2 (BinTree.leaf 998871) (BinTree.leaf 999377))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999605) (BinTree.leaf 1000088)) (BinTree.node 2 (BinTree.leaf 1000297) (BinTree.leaf 1000743)))
private theorem c02_b2_g1_3_V_ch0_wf : c02_b2_g1_3_V_ch0.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c02_b2_g1_3_V_ch1_wf : c02_b2_g1_3_V_ch1.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c02_b2_g1_3_V_ch2_wf : c02_b2_g1_3_V_ch2.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))
private def c02_b2_g1_3_V_nd0 : BinTree ℕ := BinTree.node 24 c02_b2_g1_3_V_ch1 c02_b2_g1_3_V_ch2
private theorem c02_b2_g1_3_V_nd0_wf : c02_b2_g1_3_V_nd0.wf := BinTree.wf_node rfl c02_b2_g1_3_V_ch1_wf c02_b2_g1_3_V_ch2_wf
def c02_b2_g1_3_V : BinTree ℕ := BinTree.node 40 c02_b2_g1_3_V_ch0 c02_b2_g1_3_V_nd0
theorem c02_b2_g1_3_V_wf : c02_b2_g1_3_V.wf := BinTree.wf_node rfl c02_b2_g1_3_V_ch0_wf c02_b2_g1_3_V_nd0_wf
theorem c02_b2_g1_3_V_size : c02_b2_g1_3_V.size = 40 := rfl

def c02_b2_g1_3_cert : ZeroOracleCert where
  b := 2
  gn := 1
  gd := 3
  M := 40
  N := 100
  tn := 4
  td := 9
  D_v := 1000000
  V_min := 996999
  V_max := 1002235
  rho_num := 1005075609
  rho_den := 1000000000
  V := c02_b2_g1_3_V

private theorem c02_b2_g1_3_V_ch0_all : c02_b2_g1_3_V_ch0.allIdx (checkZeroOracleRow sinTab tanTab_100 c02_b2_g1_3_cert) 0 = true := rfl
private theorem c02_b2_g1_3_V_ch1_all : c02_b2_g1_3_V_ch1.allIdx (checkZeroOracleRow sinTab tanTab_100 c02_b2_g1_3_cert) 16 = true := rfl
private theorem c02_b2_g1_3_V_ch2_all : c02_b2_g1_3_V_ch2.allIdx (checkZeroOracleRow sinTab tanTab_100 c02_b2_g1_3_cert) 32 = true := rfl
private theorem c02_b2_g1_3_V_nd0_all : c02_b2_g1_3_V_nd0.allIdx (checkZeroOracleRow sinTab tanTab_100 c02_b2_g1_3_cert) 16 = true := BinTree.allIdx_node c02_b2_g1_3_V_ch1_all c02_b2_g1_3_V_ch2_all
theorem c02_b2_g1_3_V_all : c02_b2_g1_3_V.allIdx (checkZeroOracleRow sinTab tanTab_100 c02_b2_g1_3_cert) 0 = true := BinTree.allIdx_node c02_b2_g1_3_V_ch0_all c02_b2_g1_3_V_nd0_all

theorem c02_b2_g1_3_crossing_check : checkZeroOracleCrossing c02_b2_g1_3_cert = true := rfl

theorem c02_b2_g1_3_zero_oracle :
    (∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (ruelleOp 2 (wEps 2 ((1 : ℝ) / (3 : ℝ)) 100))^[m] (fun _ => 1) t ≤
        ((1005075609 : ℝ) / (1000000000 : ℝ)) ^ m * ((1002235 : ℝ) / (996999 : ℝ))) ∧
    (∀ h : ℝ, h ≤ (100 : ℝ) * (Real.log ((1005075609 : ℝ) / (1000000000 : ℝ)) / Real.log (2 : ℝ)) →
      1 / (3 - h) < (4 : ℝ) / (9 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · exact zeroOracle_continuous_ruelleOp_iter (c := c02_b2_g1_3_cert) sinTab_sound
      (by rw [tanTab_100_size]) tanTab_100_sound
      (show 0 < 2 by norm_num) (show 0 < 3 by norm_num)
      (show 1 ≤ 3 by norm_num) (show 0 < 40 by norm_num)
      (show 0 < 1000000 by norm_num) (show 0 < 996999 by norm_num)
      (show 0 < 1000000000 by norm_num) c02_b2_g1_3_V_wf c02_b2_g1_3_V_size c02_b2_g1_3_V_all
  · exact zeroOracle_crossing (c := c02_b2_g1_3_cert)
      (show 2 ≤ 2 by norm_num) (show 0 < 100 by norm_num)
      (show 0 < 4 by norm_num) (show 0 < 9 by norm_num)
      (show 9 < 3 * 4 by norm_num) (show 0 < 1005075609 by norm_num)
      (show 0 < 1000000000 by norm_num) c02_b2_g1_3_crossing_check

/-! ## Zero-Oracle Certificate `c03_b3_g1_3` (`b=3, γ=1/3, M=135, N=200`) -/
private def c03_b3_g1_3_V_ch0 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 997820) (BinTree.leaf 997835)) (BinTree.node 2 (BinTree.leaf 997860) (BinTree.leaf 997938))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 997978) (BinTree.leaf 998024)) (BinTree.node 2 (BinTree.leaf 998118) (BinTree.leaf 998175)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998236) (BinTree.leaf 998347)) (BinTree.node 2 (BinTree.leaf 998416) (BinTree.leaf 998488))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998597) (BinTree.leaf 998674)) (BinTree.node 2 (BinTree.leaf 998754) (BinTree.leaf 998866))))
private def c03_b3_g1_3_V_ch1 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998948) (BinTree.leaf 999032)) (BinTree.node 2 (BinTree.leaf 999153) (BinTree.leaf 999239))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999326) (BinTree.leaf 999437)) (BinTree.node 2 (BinTree.leaf 999524) (BinTree.leaf 999611)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999718) (BinTree.leaf 999804)) (BinTree.node 2 (BinTree.leaf 999890) (BinTree.leaf 1000041))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000125) (BinTree.leaf 1000207)) (BinTree.node 2 (BinTree.leaf 1000304) (BinTree.leaf 1000384))))
private def c03_b3_g1_3_V_ch2 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000462) (BinTree.leaf 1000551)) (BinTree.node 2 (BinTree.leaf 1000625) (BinTree.leaf 1000698))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000794) (BinTree.leaf 1000863)) (BinTree.node 2 (BinTree.leaf 1000929) (BinTree.leaf 1001002)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001064) (BinTree.leaf 1001123)) (BinTree.node 2 (BinTree.leaf 1001186) (BinTree.leaf 1001240))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001290) (BinTree.leaf 1001363)) (BinTree.node 2 (BinTree.leaf 1001408) (BinTree.leaf 1001450))))
private def c03_b3_g1_3_V_ch3 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001495) (BinTree.leaf 1001531)) (BinTree.node 2 (BinTree.leaf 1001563) (BinTree.leaf 1001599))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001625) (BinTree.leaf 1001648)) (BinTree.node 2 (BinTree.leaf 1001715) (BinTree.leaf 1001731)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001744) (BinTree.leaf 1001762)) (BinTree.node 2 (BinTree.leaf 1001768) (BinTree.leaf 1001770))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001779) (BinTree.leaf 1001775)) (BinTree.node 2 (BinTree.leaf 1001767) (BinTree.leaf 1001791))))
private def c03_b3_g1_3_V_ch4 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001776) (BinTree.leaf 1001758)) (BinTree.node 2 (BinTree.leaf 1001752) (BinTree.leaf 1001727))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001699) (BinTree.leaf 1001685)) (BinTree.node 2 (BinTree.leaf 1001651) (BinTree.leaf 1001613)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001615) (BinTree.leaf 1001571)) (BinTree.node 2 (BinTree.leaf 1001524) (BinTree.leaf 1001498))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001445) (BinTree.leaf 1001388)) (BinTree.node 2 (BinTree.leaf 1001356) (BinTree.leaf 1001295))))
private def c03_b3_g1_3_V_ch5 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001230) (BinTree.leaf 1001253)) (BinTree.node 2 (BinTree.leaf 1001184) (BinTree.leaf 1001112))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001071) (BinTree.leaf 1000995)) (BinTree.node 2 (BinTree.leaf 1000916) (BinTree.leaf 1000872)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000789) (BinTree.leaf 1000703)) (BinTree.node 2 (BinTree.leaf 1000677) (BinTree.leaf 1000588))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000497) (BinTree.leaf 1000448)) (BinTree.node 2 (BinTree.leaf 1000354) (BinTree.leaf 1000259))))
private def c03_b3_g1_3_V_ch6 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000208) (BinTree.leaf 1000111)) (BinTree.node 2 (BinTree.leaf 1000012) (BinTree.leaf 999978))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999877) (BinTree.leaf 999775)) (BinTree.node 2 (BinTree.leaf 999725) (BinTree.leaf 999622)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999519) (BinTree.leaf 999469)) (BinTree.node 2 (BinTree.leaf 999366) (BinTree.leaf 999263))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999246) (BinTree.leaf 999143)) (BinTree.node 2 (BinTree.leaf 999041) (BinTree.leaf 998996))))
private def c03_b3_g1_3_V_ch7 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998895) (BinTree.leaf 998795)) (BinTree.node 2 (BinTree.leaf 998754) (BinTree.leaf 998656))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998561) (BinTree.leaf 998534)) (BinTree.node 2 (BinTree.leaf 998442) (BinTree.leaf 998352)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998322) (BinTree.leaf 998237)) (BinTree.node 2 (BinTree.leaf 998155) (BinTree.leaf 998132))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998057) (BinTree.leaf 997985)) (BinTree.node 2 (BinTree.leaf 997980) (BinTree.leaf 997917))))
private def c03_b3_g1_3_V_ch8 : BinTree ℕ := BinTree.node 7 (BinTree.node 3 (BinTree.leaf 997858) (BinTree.node 2 (BinTree.leaf 997858) (BinTree.leaf 997811))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 997770) (BinTree.leaf 997787)) (BinTree.node 2 (BinTree.leaf 997762) (BinTree.leaf 997748)))
private theorem c03_b3_g1_3_V_ch0_wf : c03_b3_g1_3_V_ch0.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c03_b3_g1_3_V_ch1_wf : c03_b3_g1_3_V_ch1.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c03_b3_g1_3_V_ch2_wf : c03_b3_g1_3_V_ch2.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c03_b3_g1_3_V_ch3_wf : c03_b3_g1_3_V_ch3.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c03_b3_g1_3_V_ch4_wf : c03_b3_g1_3_V_ch4.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c03_b3_g1_3_V_ch5_wf : c03_b3_g1_3_V_ch5.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c03_b3_g1_3_V_ch6_wf : c03_b3_g1_3_V_ch6.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c03_b3_g1_3_V_ch7_wf : c03_b3_g1_3_V_ch7.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c03_b3_g1_3_V_ch8_wf : c03_b3_g1_3_V_ch8.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))
private def c03_b3_g1_3_V_nd0 : BinTree ℕ := BinTree.node 32 c03_b3_g1_3_V_ch0 c03_b3_g1_3_V_ch1
private theorem c03_b3_g1_3_V_nd0_wf : c03_b3_g1_3_V_nd0.wf := BinTree.wf_node rfl c03_b3_g1_3_V_ch0_wf c03_b3_g1_3_V_ch1_wf
private def c03_b3_g1_3_V_nd1 : BinTree ℕ := BinTree.node 32 c03_b3_g1_3_V_ch2 c03_b3_g1_3_V_ch3
private theorem c03_b3_g1_3_V_nd1_wf : c03_b3_g1_3_V_nd1.wf := BinTree.wf_node rfl c03_b3_g1_3_V_ch2_wf c03_b3_g1_3_V_ch3_wf
private def c03_b3_g1_3_V_nd2 : BinTree ℕ := BinTree.node 64 c03_b3_g1_3_V_nd0 c03_b3_g1_3_V_nd1
private theorem c03_b3_g1_3_V_nd2_wf : c03_b3_g1_3_V_nd2.wf := BinTree.wf_node rfl c03_b3_g1_3_V_nd0_wf c03_b3_g1_3_V_nd1_wf
private def c03_b3_g1_3_V_nd3 : BinTree ℕ := BinTree.node 32 c03_b3_g1_3_V_ch4 c03_b3_g1_3_V_ch5
private theorem c03_b3_g1_3_V_nd3_wf : c03_b3_g1_3_V_nd3.wf := BinTree.wf_node rfl c03_b3_g1_3_V_ch4_wf c03_b3_g1_3_V_ch5_wf
private def c03_b3_g1_3_V_nd4 : BinTree ℕ := BinTree.node 23 c03_b3_g1_3_V_ch7 c03_b3_g1_3_V_ch8
private theorem c03_b3_g1_3_V_nd4_wf : c03_b3_g1_3_V_nd4.wf := BinTree.wf_node rfl c03_b3_g1_3_V_ch7_wf c03_b3_g1_3_V_ch8_wf
private def c03_b3_g1_3_V_nd5 : BinTree ℕ := BinTree.node 39 c03_b3_g1_3_V_ch6 c03_b3_g1_3_V_nd4
private theorem c03_b3_g1_3_V_nd5_wf : c03_b3_g1_3_V_nd5.wf := BinTree.wf_node rfl c03_b3_g1_3_V_ch6_wf c03_b3_g1_3_V_nd4_wf
private def c03_b3_g1_3_V_nd6 : BinTree ℕ := BinTree.node 71 c03_b3_g1_3_V_nd3 c03_b3_g1_3_V_nd5
private theorem c03_b3_g1_3_V_nd6_wf : c03_b3_g1_3_V_nd6.wf := BinTree.wf_node rfl c03_b3_g1_3_V_nd3_wf c03_b3_g1_3_V_nd5_wf
def c03_b3_g1_3_V : BinTree ℕ := BinTree.node 135 c03_b3_g1_3_V_nd2 c03_b3_g1_3_V_nd6
theorem c03_b3_g1_3_V_wf : c03_b3_g1_3_V.wf := BinTree.wf_node rfl c03_b3_g1_3_V_nd2_wf c03_b3_g1_3_V_nd6_wf
theorem c03_b3_g1_3_V_size : c03_b3_g1_3_V.size = 135 := rfl

def c03_b3_g1_3_cert : ZeroOracleCert where
  b := 3
  gn := 1
  gd := 3
  M := 135
  N := 200
  tn := 3
  td := 7
  D_v := 1000000
  V_min := 997748
  V_max := 1001791
  rho_num := 1003634554
  rho_den := 1000000000
  V := c03_b3_g1_3_V

private theorem c03_b3_g1_3_V_ch0_all : c03_b3_g1_3_V_ch0.allIdx (checkZeroOracleRow sinTab tanTab_200 c03_b3_g1_3_cert) 0 = true := rfl
private theorem c03_b3_g1_3_V_ch1_all : c03_b3_g1_3_V_ch1.allIdx (checkZeroOracleRow sinTab tanTab_200 c03_b3_g1_3_cert) 16 = true := rfl
private theorem c03_b3_g1_3_V_ch2_all : c03_b3_g1_3_V_ch2.allIdx (checkZeroOracleRow sinTab tanTab_200 c03_b3_g1_3_cert) 32 = true := rfl
private theorem c03_b3_g1_3_V_ch3_all : c03_b3_g1_3_V_ch3.allIdx (checkZeroOracleRow sinTab tanTab_200 c03_b3_g1_3_cert) 48 = true := rfl
private theorem c03_b3_g1_3_V_ch4_all : c03_b3_g1_3_V_ch4.allIdx (checkZeroOracleRow sinTab tanTab_200 c03_b3_g1_3_cert) 64 = true := rfl
private theorem c03_b3_g1_3_V_ch5_all : c03_b3_g1_3_V_ch5.allIdx (checkZeroOracleRow sinTab tanTab_200 c03_b3_g1_3_cert) 80 = true := rfl
private theorem c03_b3_g1_3_V_ch6_all : c03_b3_g1_3_V_ch6.allIdx (checkZeroOracleRow sinTab tanTab_200 c03_b3_g1_3_cert) 96 = true := rfl
private theorem c03_b3_g1_3_V_ch7_all : c03_b3_g1_3_V_ch7.allIdx (checkZeroOracleRow sinTab tanTab_200 c03_b3_g1_3_cert) 112 = true := rfl
private theorem c03_b3_g1_3_V_ch8_all : c03_b3_g1_3_V_ch8.allIdx (checkZeroOracleRow sinTab tanTab_200 c03_b3_g1_3_cert) 128 = true := rfl
private theorem c03_b3_g1_3_V_nd0_all : c03_b3_g1_3_V_nd0.allIdx (checkZeroOracleRow sinTab tanTab_200 c03_b3_g1_3_cert) 0 = true := BinTree.allIdx_node c03_b3_g1_3_V_ch0_all c03_b3_g1_3_V_ch1_all
private theorem c03_b3_g1_3_V_nd1_all : c03_b3_g1_3_V_nd1.allIdx (checkZeroOracleRow sinTab tanTab_200 c03_b3_g1_3_cert) 32 = true := BinTree.allIdx_node c03_b3_g1_3_V_ch2_all c03_b3_g1_3_V_ch3_all
private theorem c03_b3_g1_3_V_nd2_all : c03_b3_g1_3_V_nd2.allIdx (checkZeroOracleRow sinTab tanTab_200 c03_b3_g1_3_cert) 0 = true := BinTree.allIdx_node c03_b3_g1_3_V_nd0_all c03_b3_g1_3_V_nd1_all
private theorem c03_b3_g1_3_V_nd3_all : c03_b3_g1_3_V_nd3.allIdx (checkZeroOracleRow sinTab tanTab_200 c03_b3_g1_3_cert) 64 = true := BinTree.allIdx_node c03_b3_g1_3_V_ch4_all c03_b3_g1_3_V_ch5_all
private theorem c03_b3_g1_3_V_nd4_all : c03_b3_g1_3_V_nd4.allIdx (checkZeroOracleRow sinTab tanTab_200 c03_b3_g1_3_cert) 112 = true := BinTree.allIdx_node c03_b3_g1_3_V_ch7_all c03_b3_g1_3_V_ch8_all
private theorem c03_b3_g1_3_V_nd5_all : c03_b3_g1_3_V_nd5.allIdx (checkZeroOracleRow sinTab tanTab_200 c03_b3_g1_3_cert) 96 = true := BinTree.allIdx_node c03_b3_g1_3_V_ch6_all c03_b3_g1_3_V_nd4_all
private theorem c03_b3_g1_3_V_nd6_all : c03_b3_g1_3_V_nd6.allIdx (checkZeroOracleRow sinTab tanTab_200 c03_b3_g1_3_cert) 64 = true := BinTree.allIdx_node c03_b3_g1_3_V_nd3_all c03_b3_g1_3_V_nd5_all
theorem c03_b3_g1_3_V_all : c03_b3_g1_3_V.allIdx (checkZeroOracleRow sinTab tanTab_200 c03_b3_g1_3_cert) 0 = true := BinTree.allIdx_node c03_b3_g1_3_V_nd2_all c03_b3_g1_3_V_nd6_all

theorem c03_b3_g1_3_crossing_check : checkZeroOracleCrossing c03_b3_g1_3_cert = true := rfl

theorem c03_b3_g1_3_zero_oracle :
    (∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (ruelleOp 3 (wEps 3 ((1 : ℝ) / (3 : ℝ)) 200))^[m] (fun _ => 1) t ≤
        ((1003634554 : ℝ) / (1000000000 : ℝ)) ^ m * ((1001791 : ℝ) / (997748 : ℝ))) ∧
    (∀ h : ℝ, h ≤ (200 : ℝ) * (Real.log ((1003634554 : ℝ) / (1000000000 : ℝ)) / Real.log (3 : ℝ)) →
      1 / (3 - h) < (3 : ℝ) / (7 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · exact zeroOracle_continuous_ruelleOp_iter (c := c03_b3_g1_3_cert) sinTab_sound
      (by rw [tanTab_200_size]) tanTab_200_sound
      (show 0 < 3 by norm_num) (show 0 < 3 by norm_num)
      (show 1 ≤ 3 by norm_num) (show 0 < 135 by norm_num)
      (show 0 < 1000000 by norm_num) (show 0 < 997748 by norm_num)
      (show 0 < 1000000000 by norm_num) c03_b3_g1_3_V_wf c03_b3_g1_3_V_size c03_b3_g1_3_V_all
  · exact zeroOracle_crossing (c := c03_b3_g1_3_cert)
      (show 2 ≤ 3 by norm_num) (show 0 < 200 by norm_num)
      (show 0 < 3 by norm_num) (show 0 < 7 by norm_num)
      (show 7 < 3 * 3 by norm_num) (show 0 < 1003634554 by norm_num)
      (show 0 < 1000000000 by norm_num) c03_b3_g1_3_crossing_check

/-! ## Zero-Oracle Certificate `c04_b4_g1_2` (`b=4, γ=1/2, M=40, N=100`) -/
private def c04_b4_g1_2_V_ch0 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 994881) (BinTree.leaf 995147)) (BinTree.node 2 (BinTree.leaf 995571) (BinTree.leaf 996105))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 996647) (BinTree.leaf 997319)) (BinTree.node 2 (BinTree.leaf 998024) (BinTree.leaf 998745)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999337) (BinTree.leaf 1000053)) (BinTree.node 2 (BinTree.leaf 1000739) (BinTree.leaf 1001384))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001856) (BinTree.leaf 1002411)) (BinTree.node 2 (BinTree.leaf 1002896) (BinTree.leaf 1003304))))
private def c04_b4_g1_2_V_ch1 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1003590) (BinTree.leaf 1003855)) (BinTree.node 2 (BinTree.leaf 1004028) (BinTree.leaf 1004107))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1004107) (BinTree.leaf 1004028)) (BinTree.node 2 (BinTree.leaf 1003855) (BinTree.leaf 1003590)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1003304) (BinTree.leaf 1002896)) (BinTree.node 2 (BinTree.leaf 1002411) (BinTree.leaf 1001856))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001384) (BinTree.leaf 1000739)) (BinTree.node 2 (BinTree.leaf 1000053) (BinTree.leaf 999337))))
private def c04_b4_g1_2_V_ch2 : BinTree ℕ := BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998745) (BinTree.leaf 998024)) (BinTree.node 2 (BinTree.leaf 997319) (BinTree.leaf 996647))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 996105) (BinTree.leaf 995571)) (BinTree.node 2 (BinTree.leaf 995147) (BinTree.leaf 994881)))
private theorem c04_b4_g1_2_V_ch0_wf : c04_b4_g1_2_V_ch0.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c04_b4_g1_2_V_ch1_wf : c04_b4_g1_2_V_ch1.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c04_b4_g1_2_V_ch2_wf : c04_b4_g1_2_V_ch2.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))
private def c04_b4_g1_2_V_nd0 : BinTree ℕ := BinTree.node 24 c04_b4_g1_2_V_ch1 c04_b4_g1_2_V_ch2
private theorem c04_b4_g1_2_V_nd0_wf : c04_b4_g1_2_V_nd0.wf := BinTree.wf_node rfl c04_b4_g1_2_V_ch1_wf c04_b4_g1_2_V_ch2_wf
def c04_b4_g1_2_V : BinTree ℕ := BinTree.node 40 c04_b4_g1_2_V_ch0 c04_b4_g1_2_V_nd0
theorem c04_b4_g1_2_V_wf : c04_b4_g1_2_V.wf := BinTree.wf_node rfl c04_b4_g1_2_V_ch0_wf c04_b4_g1_2_V_nd0_wf
theorem c04_b4_g1_2_V_size : c04_b4_g1_2_V.size = 40 := rfl

def c04_b4_g1_2_cert : ZeroOracleCert where
  b := 4
  gn := 1
  gd := 2
  M := 40
  N := 100
  tn := 4
  td := 9
  D_v := 1000000
  V_min := 994881
  V_max := 1004107
  rho_num := 1010060678
  rho_den := 1000000000
  V := c04_b4_g1_2_V

private theorem c04_b4_g1_2_V_ch0_all : c04_b4_g1_2_V_ch0.allIdx (checkZeroOracleRow sinTab tanTab_100 c04_b4_g1_2_cert) 0 = true := rfl
private theorem c04_b4_g1_2_V_ch1_all : c04_b4_g1_2_V_ch1.allIdx (checkZeroOracleRow sinTab tanTab_100 c04_b4_g1_2_cert) 16 = true := rfl
private theorem c04_b4_g1_2_V_ch2_all : c04_b4_g1_2_V_ch2.allIdx (checkZeroOracleRow sinTab tanTab_100 c04_b4_g1_2_cert) 32 = true := rfl
private theorem c04_b4_g1_2_V_nd0_all : c04_b4_g1_2_V_nd0.allIdx (checkZeroOracleRow sinTab tanTab_100 c04_b4_g1_2_cert) 16 = true := BinTree.allIdx_node c04_b4_g1_2_V_ch1_all c04_b4_g1_2_V_ch2_all
theorem c04_b4_g1_2_V_all : c04_b4_g1_2_V.allIdx (checkZeroOracleRow sinTab tanTab_100 c04_b4_g1_2_cert) 0 = true := BinTree.allIdx_node c04_b4_g1_2_V_ch0_all c04_b4_g1_2_V_nd0_all

theorem c04_b4_g1_2_crossing_check : checkZeroOracleCrossing c04_b4_g1_2_cert = true := rfl

theorem c04_b4_g1_2_zero_oracle :
    (∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (ruelleOp 4 (wEps 4 ((1 : ℝ) / (2 : ℝ)) 100))^[m] (fun _ => 1) t ≤
        ((1010060678 : ℝ) / (1000000000 : ℝ)) ^ m * ((1004107 : ℝ) / (994881 : ℝ))) ∧
    (∀ h : ℝ, h ≤ (100 : ℝ) * (Real.log ((1010060678 : ℝ) / (1000000000 : ℝ)) / Real.log (4 : ℝ)) →
      1 / (3 - h) < (4 : ℝ) / (9 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · exact zeroOracle_continuous_ruelleOp_iter (c := c04_b4_g1_2_cert) sinTab_sound
      (by rw [tanTab_100_size]) tanTab_100_sound
      (show 0 < 4 by norm_num) (show 0 < 2 by norm_num)
      (show 1 ≤ 2 by norm_num) (show 0 < 40 by norm_num)
      (show 0 < 1000000 by norm_num) (show 0 < 994881 by norm_num)
      (show 0 < 1000000000 by norm_num) c04_b4_g1_2_V_wf c04_b4_g1_2_V_size c04_b4_g1_2_V_all
  · exact zeroOracle_crossing (c := c04_b4_g1_2_cert)
      (show 2 ≤ 4 by norm_num) (show 0 < 100 by norm_num)
      (show 0 < 4 by norm_num) (show 0 < 9 by norm_num)
      (show 9 < 3 * 4 by norm_num) (show 0 < 1010060678 by norm_num)
      (show 0 < 1000000000 by norm_num) c04_b4_g1_2_crossing_check

/-! ## Zero-Oracle Certificate `c05_b5_g1_3` (`b=5, γ=1/3, M=100, N=400`) -/
private def c05_b5_g1_3_V_ch0 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000536) (BinTree.leaf 1000610)) (BinTree.node 2 (BinTree.leaf 1000680) (BinTree.leaf 1000748))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000812) (BinTree.leaf 1000835)) (BinTree.node 2 (BinTree.leaf 1000894) (BinTree.leaf 1000950)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001002) (BinTree.leaf 1001050)) (BinTree.node 2 (BinTree.leaf 1001060) (BinTree.leaf 1001102))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001139) (BinTree.leaf 1001173)) (BinTree.node 2 (BinTree.leaf 1001202) (BinTree.leaf 1001197))))
private def c05_b5_g1_3_V_ch1 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001219) (BinTree.leaf 1001236)) (BinTree.node 2 (BinTree.leaf 1001249) (BinTree.leaf 1001258))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001236) (BinTree.leaf 1001237)) (BinTree.node 2 (BinTree.leaf 1001234) (BinTree.leaf 1001226)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001214) (BinTree.leaf 1001106)) (BinTree.node 2 (BinTree.leaf 1001086) (BinTree.leaf 1001061))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001032) (BinTree.leaf 1000999)) (BinTree.node 2 (BinTree.leaf 1000939) (BinTree.leaf 1000899))))
private def c05_b5_g1_3_V_ch2 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000855) (BinTree.leaf 1000808)) (BinTree.node 2 (BinTree.leaf 1000758) (BinTree.leaf 1000680))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000623) (BinTree.leaf 1000564)) (BinTree.node 2 (BinTree.leaf 1000502) (BinTree.leaf 1000438)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000344) (BinTree.leaf 1000276)) (BinTree.node 2 (BinTree.leaf 1000205) (BinTree.leaf 1000133))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000059) (BinTree.leaf 999954)) (BinTree.node 2 (BinTree.leaf 999879) (BinTree.leaf 999802))))
private def c05_b5_g1_3_V_ch3 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999726) (BinTree.leaf 999649)) (BinTree.node 2 (BinTree.leaf 999512) (BinTree.leaf 999436))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999362) (BinTree.leaf 999288)) (BinTree.node 2 (BinTree.leaf 999216) (BinTree.leaf 999108)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999040) (BinTree.leaf 998975)) (BinTree.node 2 (BinTree.leaf 998914) (BinTree.leaf 998856))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998759) (BinTree.leaf 998710)) (BinTree.node 2 (BinTree.leaf 998667) (BinTree.leaf 998630))))
private def c05_b5_g1_3_V_ch4 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998601) (BinTree.leaf 998533)) (BinTree.node 2 (BinTree.leaf 998522) (BinTree.leaf 998528))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998546) (BinTree.leaf 998573)) (BinTree.node 2 (BinTree.leaf 998558) (BinTree.leaf 998600)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998648) (BinTree.leaf 998701)) (BinTree.node 2 (BinTree.leaf 998760) (BinTree.leaf 998746))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998813) (BinTree.leaf 998883)) (BinTree.node 2 (BinTree.leaf 998957) (BinTree.leaf 999033))))
private def c05_b5_g1_3_V_ch5 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999060) (BinTree.leaf 999141)) (BinTree.node 2 (BinTree.leaf 999225) (BinTree.leaf 999309))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999395) (BinTree.leaf 999431)) (BinTree.node 2 (BinTree.leaf 999519) (BinTree.leaf 999608)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999697) (BinTree.leaf 999786)) (BinTree.node 2 (BinTree.leaf 999825) (BinTree.leaf 999914))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000002) (BinTree.leaf 1000089)) (BinTree.node 2 (BinTree.leaf 1000174) (BinTree.leaf 1000212))))
private def c05_b5_g1_3_V_ch6 : BinTree ℕ := BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000296) (BinTree.leaf 1000377)) (BinTree.node 2 (BinTree.leaf 1000457) (BinTree.leaf 1000534))
private theorem c05_b5_g1_3_V_ch0_wf : c05_b5_g1_3_V_ch0.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c05_b5_g1_3_V_ch1_wf : c05_b5_g1_3_V_ch1.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c05_b5_g1_3_V_ch2_wf : c05_b5_g1_3_V_ch2.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c05_b5_g1_3_V_ch3_wf : c05_b5_g1_3_V_ch3.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c05_b5_g1_3_V_ch4_wf : c05_b5_g1_3_V_ch4.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c05_b5_g1_3_V_ch5_wf : c05_b5_g1_3_V_ch5.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c05_b5_g1_3_V_ch6_wf : c05_b5_g1_3_V_ch6.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))
private def c05_b5_g1_3_V_nd0 : BinTree ℕ := BinTree.node 32 c05_b5_g1_3_V_ch1 c05_b5_g1_3_V_ch2
private theorem c05_b5_g1_3_V_nd0_wf : c05_b5_g1_3_V_nd0.wf := BinTree.wf_node rfl c05_b5_g1_3_V_ch1_wf c05_b5_g1_3_V_ch2_wf
private def c05_b5_g1_3_V_nd1 : BinTree ℕ := BinTree.node 48 c05_b5_g1_3_V_ch0 c05_b5_g1_3_V_nd0
private theorem c05_b5_g1_3_V_nd1_wf : c05_b5_g1_3_V_nd1.wf := BinTree.wf_node rfl c05_b5_g1_3_V_ch0_wf c05_b5_g1_3_V_nd0_wf
private def c05_b5_g1_3_V_nd2 : BinTree ℕ := BinTree.node 32 c05_b5_g1_3_V_ch3 c05_b5_g1_3_V_ch4
private theorem c05_b5_g1_3_V_nd2_wf : c05_b5_g1_3_V_nd2.wf := BinTree.wf_node rfl c05_b5_g1_3_V_ch3_wf c05_b5_g1_3_V_ch4_wf
private def c05_b5_g1_3_V_nd3 : BinTree ℕ := BinTree.node 20 c05_b5_g1_3_V_ch5 c05_b5_g1_3_V_ch6
private theorem c05_b5_g1_3_V_nd3_wf : c05_b5_g1_3_V_nd3.wf := BinTree.wf_node rfl c05_b5_g1_3_V_ch5_wf c05_b5_g1_3_V_ch6_wf
private def c05_b5_g1_3_V_nd4 : BinTree ℕ := BinTree.node 52 c05_b5_g1_3_V_nd2 c05_b5_g1_3_V_nd3
private theorem c05_b5_g1_3_V_nd4_wf : c05_b5_g1_3_V_nd4.wf := BinTree.wf_node rfl c05_b5_g1_3_V_nd2_wf c05_b5_g1_3_V_nd3_wf
def c05_b5_g1_3_V : BinTree ℕ := BinTree.node 100 c05_b5_g1_3_V_nd1 c05_b5_g1_3_V_nd4
theorem c05_b5_g1_3_V_wf : c05_b5_g1_3_V.wf := BinTree.wf_node rfl c05_b5_g1_3_V_nd1_wf c05_b5_g1_3_V_nd4_wf
theorem c05_b5_g1_3_V_size : c05_b5_g1_3_V.size = 100 := rfl

def c05_b5_g1_3_cert : ZeroOracleCert where
  b := 5
  gn := 1
  gd := 3
  M := 100
  N := 400
  tn := 5
  td := 12
  D_v := 1000000
  V_min := 998522
  V_max := 1001258
  rho_num := 1002388260
  rho_den := 1000000000
  V := c05_b5_g1_3_V

private theorem c05_b5_g1_3_V_ch0_all : c05_b5_g1_3_V_ch0.allIdx (checkZeroOracleRow sinTab tanTab_400 c05_b5_g1_3_cert) 0 = true := rfl
private theorem c05_b5_g1_3_V_ch1_all : c05_b5_g1_3_V_ch1.allIdx (checkZeroOracleRow sinTab tanTab_400 c05_b5_g1_3_cert) 16 = true := rfl
private theorem c05_b5_g1_3_V_ch2_all : c05_b5_g1_3_V_ch2.allIdx (checkZeroOracleRow sinTab tanTab_400 c05_b5_g1_3_cert) 32 = true := rfl
private theorem c05_b5_g1_3_V_ch3_all : c05_b5_g1_3_V_ch3.allIdx (checkZeroOracleRow sinTab tanTab_400 c05_b5_g1_3_cert) 48 = true := rfl
private theorem c05_b5_g1_3_V_ch4_all : c05_b5_g1_3_V_ch4.allIdx (checkZeroOracleRow sinTab tanTab_400 c05_b5_g1_3_cert) 64 = true := rfl
private theorem c05_b5_g1_3_V_ch5_all : c05_b5_g1_3_V_ch5.allIdx (checkZeroOracleRow sinTab tanTab_400 c05_b5_g1_3_cert) 80 = true := rfl
private theorem c05_b5_g1_3_V_ch6_all : c05_b5_g1_3_V_ch6.allIdx (checkZeroOracleRow sinTab tanTab_400 c05_b5_g1_3_cert) 96 = true := rfl
private theorem c05_b5_g1_3_V_nd0_all : c05_b5_g1_3_V_nd0.allIdx (checkZeroOracleRow sinTab tanTab_400 c05_b5_g1_3_cert) 16 = true := BinTree.allIdx_node c05_b5_g1_3_V_ch1_all c05_b5_g1_3_V_ch2_all
private theorem c05_b5_g1_3_V_nd1_all : c05_b5_g1_3_V_nd1.allIdx (checkZeroOracleRow sinTab tanTab_400 c05_b5_g1_3_cert) 0 = true := BinTree.allIdx_node c05_b5_g1_3_V_ch0_all c05_b5_g1_3_V_nd0_all
private theorem c05_b5_g1_3_V_nd2_all : c05_b5_g1_3_V_nd2.allIdx (checkZeroOracleRow sinTab tanTab_400 c05_b5_g1_3_cert) 48 = true := BinTree.allIdx_node c05_b5_g1_3_V_ch3_all c05_b5_g1_3_V_ch4_all
private theorem c05_b5_g1_3_V_nd3_all : c05_b5_g1_3_V_nd3.allIdx (checkZeroOracleRow sinTab tanTab_400 c05_b5_g1_3_cert) 80 = true := BinTree.allIdx_node c05_b5_g1_3_V_ch5_all c05_b5_g1_3_V_ch6_all
private theorem c05_b5_g1_3_V_nd4_all : c05_b5_g1_3_V_nd4.allIdx (checkZeroOracleRow sinTab tanTab_400 c05_b5_g1_3_cert) 48 = true := BinTree.allIdx_node c05_b5_g1_3_V_nd2_all c05_b5_g1_3_V_nd3_all
theorem c05_b5_g1_3_V_all : c05_b5_g1_3_V.allIdx (checkZeroOracleRow sinTab tanTab_400 c05_b5_g1_3_cert) 0 = true := BinTree.allIdx_node c05_b5_g1_3_V_nd1_all c05_b5_g1_3_V_nd4_all

theorem c05_b5_g1_3_crossing_check : checkZeroOracleCrossing c05_b5_g1_3_cert = true := rfl

theorem c05_b5_g1_3_zero_oracle :
    (∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (ruelleOp 5 (wEps 5 ((1 : ℝ) / (3 : ℝ)) 400))^[m] (fun _ => 1) t ≤
        ((1002388260 : ℝ) / (1000000000 : ℝ)) ^ m * ((1001258 : ℝ) / (998522 : ℝ))) ∧
    (∀ h : ℝ, h ≤ (400 : ℝ) * (Real.log ((1002388260 : ℝ) / (1000000000 : ℝ)) / Real.log (5 : ℝ)) →
      1 / (3 - h) < (5 : ℝ) / (12 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · exact zeroOracle_continuous_ruelleOp_iter (c := c05_b5_g1_3_cert) sinTab_sound
      (by rw [tanTab_400_size]) tanTab_400_sound
      (show 0 < 5 by norm_num) (show 0 < 3 by norm_num)
      (show 1 ≤ 3 by norm_num) (show 0 < 100 by norm_num)
      (show 0 < 1000000 by norm_num) (show 0 < 998522 by norm_num)
      (show 0 < 1000000000 by norm_num) c05_b5_g1_3_V_wf c05_b5_g1_3_V_size c05_b5_g1_3_V_all
  · exact zeroOracle_crossing (c := c05_b5_g1_3_cert)
      (show 2 ≤ 5 by norm_num) (show 0 < 400 by norm_num)
      (show 0 < 5 by norm_num) (show 0 < 12 by norm_num)
      (show 12 < 3 * 5 by norm_num) (show 0 < 1002388260 by norm_num)
      (show 0 < 1000000000 by norm_num) c05_b5_g1_3_crossing_check

/-! ## Zero-Oracle Certificate `c06_b8_g1_2` (`b=8, γ=1/2, M=240, N=1000`) -/
private def c06_b8_g1_2_V_ch0 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999341) (BinTree.leaf 999342)) (BinTree.node 2 (BinTree.leaf 999344) (BinTree.leaf 999347))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999351) (BinTree.leaf 999356)) (BinTree.node 2 (BinTree.leaf 999361) (BinTree.leaf 999366)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999372) (BinTree.leaf 999379)) (BinTree.node 2 (BinTree.leaf 999386) (BinTree.leaf 999394))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999402) (BinTree.leaf 999411)) (BinTree.node 2 (BinTree.leaf 999420) (BinTree.leaf 999429))))
private def c06_b8_g1_2_V_ch1 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999439) (BinTree.leaf 999449)) (BinTree.node 2 (BinTree.leaf 999459) (BinTree.leaf 999470))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999481) (BinTree.leaf 999493)) (BinTree.node 2 (BinTree.leaf 999505) (BinTree.leaf 999517)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999528) (BinTree.leaf 999541)) (BinTree.node 2 (BinTree.leaf 999553) (BinTree.leaf 999567))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999580) (BinTree.leaf 999593)) (BinTree.node 2 (BinTree.leaf 999607) (BinTree.leaf 999621))))
private def c06_b8_g1_2_V_ch2 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999633) (BinTree.leaf 999648)) (BinTree.node 2 (BinTree.leaf 999662) (BinTree.leaf 999676))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999691) (BinTree.leaf 999706)) (BinTree.node 2 (BinTree.leaf 999720) (BinTree.leaf 999735)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999749) (BinTree.leaf 999764)) (BinTree.node 2 (BinTree.leaf 999779) (BinTree.leaf 999794))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999809) (BinTree.leaf 999825)) (BinTree.node 2 (BinTree.leaf 999840) (BinTree.leaf 999855))))
private def c06_b8_g1_2_V_ch3 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999869) (BinTree.leaf 999884)) (BinTree.node 2 (BinTree.leaf 999899) (BinTree.leaf 999915))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999930) (BinTree.leaf 999945)) (BinTree.node 2 (BinTree.leaf 999960) (BinTree.leaf 999976)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999989) (BinTree.leaf 1000004)) (BinTree.node 2 (BinTree.leaf 1000019) (BinTree.leaf 1000034))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000049) (BinTree.leaf 1000063)) (BinTree.node 2 (BinTree.leaf 1000078) (BinTree.leaf 1000093))))
private def c06_b8_g1_2_V_ch4 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000106) (BinTree.leaf 1000120)) (BinTree.node 2 (BinTree.leaf 1000134) (BinTree.leaf 1000148))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000162) (BinTree.leaf 1000176)) (BinTree.node 2 (BinTree.leaf 1000189) (BinTree.leaf 1000203)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000214) (BinTree.leaf 1000227)) (BinTree.node 2 (BinTree.leaf 1000240) (BinTree.leaf 1000253))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000265) (BinTree.leaf 1000278)) (BinTree.node 2 (BinTree.leaf 1000290) (BinTree.leaf 1000302))))
private def c06_b8_g1_2_V_ch5 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000312) (BinTree.leaf 1000323)) (BinTree.node 2 (BinTree.leaf 1000335) (BinTree.leaf 1000346))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000356) (BinTree.leaf 1000367)) (BinTree.node 2 (BinTree.leaf 1000377) (BinTree.leaf 1000387)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000396) (BinTree.leaf 1000405)) (BinTree.node 2 (BinTree.leaf 1000414) (BinTree.leaf 1000423))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000432) (BinTree.leaf 1000440)) (BinTree.node 2 (BinTree.leaf 1000448) (BinTree.leaf 1000456))))
private def c06_b8_g1_2_V_ch6 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000463) (BinTree.leaf 1000470)) (BinTree.node 2 (BinTree.leaf 1000477) (BinTree.leaf 1000484))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000490) (BinTree.leaf 1000496)) (BinTree.node 2 (BinTree.leaf 1000502) (BinTree.leaf 1000507)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000512) (BinTree.leaf 1000517)) (BinTree.node 2 (BinTree.leaf 1000521) (BinTree.leaf 1000525))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000529) (BinTree.leaf 1000533)) (BinTree.node 2 (BinTree.leaf 1000536) (BinTree.leaf 1000539))))
private def c06_b8_g1_2_V_ch7 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000541) (BinTree.leaf 1000543)) (BinTree.node 2 (BinTree.leaf 1000545) (BinTree.leaf 1000547))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000548) (BinTree.leaf 1000549)) (BinTree.node 2 (BinTree.leaf 1000550) (BinTree.leaf 1000550)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000550) (BinTree.leaf 1000550)) (BinTree.node 2 (BinTree.leaf 1000549) (BinTree.leaf 1000548))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000547) (BinTree.leaf 1000545)) (BinTree.node 2 (BinTree.leaf 1000543) (BinTree.leaf 1000541))))
private def c06_b8_g1_2_V_ch8 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000539) (BinTree.leaf 1000536)) (BinTree.node 2 (BinTree.leaf 1000533) (BinTree.leaf 1000529))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000525) (BinTree.leaf 1000521)) (BinTree.node 2 (BinTree.leaf 1000517) (BinTree.leaf 1000512)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000507) (BinTree.leaf 1000502)) (BinTree.node 2 (BinTree.leaf 1000496) (BinTree.leaf 1000490))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000484) (BinTree.leaf 1000477)) (BinTree.node 2 (BinTree.leaf 1000470) (BinTree.leaf 1000463))))
private def c06_b8_g1_2_V_ch9 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000456) (BinTree.leaf 1000448)) (BinTree.node 2 (BinTree.leaf 1000440) (BinTree.leaf 1000432))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000423) (BinTree.leaf 1000414)) (BinTree.node 2 (BinTree.leaf 1000405) (BinTree.leaf 1000396)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000387) (BinTree.leaf 1000377)) (BinTree.node 2 (BinTree.leaf 1000367) (BinTree.leaf 1000356))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000346) (BinTree.leaf 1000335)) (BinTree.node 2 (BinTree.leaf 1000323) (BinTree.leaf 1000312))))
private def c06_b8_g1_2_V_ch10 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000302) (BinTree.leaf 1000290)) (BinTree.node 2 (BinTree.leaf 1000278) (BinTree.leaf 1000265))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000253) (BinTree.leaf 1000240)) (BinTree.node 2 (BinTree.leaf 1000227) (BinTree.leaf 1000214)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000203) (BinTree.leaf 1000189)) (BinTree.node 2 (BinTree.leaf 1000176) (BinTree.leaf 1000162))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000148) (BinTree.leaf 1000134)) (BinTree.node 2 (BinTree.leaf 1000120) (BinTree.leaf 1000106))))
private def c06_b8_g1_2_V_ch11 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000093) (BinTree.leaf 1000078)) (BinTree.node 2 (BinTree.leaf 1000063) (BinTree.leaf 1000049))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000034) (BinTree.leaf 1000019)) (BinTree.node 2 (BinTree.leaf 1000004) (BinTree.leaf 999989)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999976) (BinTree.leaf 999960)) (BinTree.node 2 (BinTree.leaf 999945) (BinTree.leaf 999930))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999915) (BinTree.leaf 999899)) (BinTree.node 2 (BinTree.leaf 999884) (BinTree.leaf 999869))))
private def c06_b8_g1_2_V_ch12 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999855) (BinTree.leaf 999840)) (BinTree.node 2 (BinTree.leaf 999825) (BinTree.leaf 999809))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999794) (BinTree.leaf 999779)) (BinTree.node 2 (BinTree.leaf 999764) (BinTree.leaf 999749)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999735) (BinTree.leaf 999720)) (BinTree.node 2 (BinTree.leaf 999706) (BinTree.leaf 999691))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999676) (BinTree.leaf 999662)) (BinTree.node 2 (BinTree.leaf 999648) (BinTree.leaf 999633))))
private def c06_b8_g1_2_V_ch13 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999621) (BinTree.leaf 999607)) (BinTree.node 2 (BinTree.leaf 999593) (BinTree.leaf 999580))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999567) (BinTree.leaf 999553)) (BinTree.node 2 (BinTree.leaf 999541) (BinTree.leaf 999528)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999517) (BinTree.leaf 999505)) (BinTree.node 2 (BinTree.leaf 999493) (BinTree.leaf 999481))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999470) (BinTree.leaf 999459)) (BinTree.node 2 (BinTree.leaf 999449) (BinTree.leaf 999439))))
private def c06_b8_g1_2_V_ch14 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999429) (BinTree.leaf 999420)) (BinTree.node 2 (BinTree.leaf 999411) (BinTree.leaf 999402))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999394) (BinTree.leaf 999386)) (BinTree.node 2 (BinTree.leaf 999379) (BinTree.leaf 999372)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999366) (BinTree.leaf 999361)) (BinTree.node 2 (BinTree.leaf 999356) (BinTree.leaf 999351))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999347) (BinTree.leaf 999344)) (BinTree.node 2 (BinTree.leaf 999342) (BinTree.leaf 999341))))
private theorem c06_b8_g1_2_V_ch0_wf : c06_b8_g1_2_V_ch0.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c06_b8_g1_2_V_ch1_wf : c06_b8_g1_2_V_ch1.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c06_b8_g1_2_V_ch2_wf : c06_b8_g1_2_V_ch2.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c06_b8_g1_2_V_ch3_wf : c06_b8_g1_2_V_ch3.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c06_b8_g1_2_V_ch4_wf : c06_b8_g1_2_V_ch4.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c06_b8_g1_2_V_ch5_wf : c06_b8_g1_2_V_ch5.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c06_b8_g1_2_V_ch6_wf : c06_b8_g1_2_V_ch6.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c06_b8_g1_2_V_ch7_wf : c06_b8_g1_2_V_ch7.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c06_b8_g1_2_V_ch8_wf : c06_b8_g1_2_V_ch8.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c06_b8_g1_2_V_ch9_wf : c06_b8_g1_2_V_ch9.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c06_b8_g1_2_V_ch10_wf : c06_b8_g1_2_V_ch10.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c06_b8_g1_2_V_ch11_wf : c06_b8_g1_2_V_ch11.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c06_b8_g1_2_V_ch12_wf : c06_b8_g1_2_V_ch12.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c06_b8_g1_2_V_ch13_wf : c06_b8_g1_2_V_ch13.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c06_b8_g1_2_V_ch14_wf : c06_b8_g1_2_V_ch14.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private def c06_b8_g1_2_V_nd0 : BinTree ℕ := BinTree.node 32 c06_b8_g1_2_V_ch1 c06_b8_g1_2_V_ch2
private theorem c06_b8_g1_2_V_nd0_wf : c06_b8_g1_2_V_nd0.wf := BinTree.wf_node rfl c06_b8_g1_2_V_ch1_wf c06_b8_g1_2_V_ch2_wf
private def c06_b8_g1_2_V_nd1 : BinTree ℕ := BinTree.node 48 c06_b8_g1_2_V_ch0 c06_b8_g1_2_V_nd0
private theorem c06_b8_g1_2_V_nd1_wf : c06_b8_g1_2_V_nd1.wf := BinTree.wf_node rfl c06_b8_g1_2_V_ch0_wf c06_b8_g1_2_V_nd0_wf
private def c06_b8_g1_2_V_nd2 : BinTree ℕ := BinTree.node 32 c06_b8_g1_2_V_ch3 c06_b8_g1_2_V_ch4
private theorem c06_b8_g1_2_V_nd2_wf : c06_b8_g1_2_V_nd2.wf := BinTree.wf_node rfl c06_b8_g1_2_V_ch3_wf c06_b8_g1_2_V_ch4_wf
private def c06_b8_g1_2_V_nd3 : BinTree ℕ := BinTree.node 32 c06_b8_g1_2_V_ch5 c06_b8_g1_2_V_ch6
private theorem c06_b8_g1_2_V_nd3_wf : c06_b8_g1_2_V_nd3.wf := BinTree.wf_node rfl c06_b8_g1_2_V_ch5_wf c06_b8_g1_2_V_ch6_wf
private def c06_b8_g1_2_V_nd4 : BinTree ℕ := BinTree.node 64 c06_b8_g1_2_V_nd2 c06_b8_g1_2_V_nd3
private theorem c06_b8_g1_2_V_nd4_wf : c06_b8_g1_2_V_nd4.wf := BinTree.wf_node rfl c06_b8_g1_2_V_nd2_wf c06_b8_g1_2_V_nd3_wf
private def c06_b8_g1_2_V_nd5 : BinTree ℕ := BinTree.node 112 c06_b8_g1_2_V_nd1 c06_b8_g1_2_V_nd4
private theorem c06_b8_g1_2_V_nd5_wf : c06_b8_g1_2_V_nd5.wf := BinTree.wf_node rfl c06_b8_g1_2_V_nd1_wf c06_b8_g1_2_V_nd4_wf
private def c06_b8_g1_2_V_nd6 : BinTree ℕ := BinTree.node 32 c06_b8_g1_2_V_ch7 c06_b8_g1_2_V_ch8
private theorem c06_b8_g1_2_V_nd6_wf : c06_b8_g1_2_V_nd6.wf := BinTree.wf_node rfl c06_b8_g1_2_V_ch7_wf c06_b8_g1_2_V_ch8_wf
private def c06_b8_g1_2_V_nd7 : BinTree ℕ := BinTree.node 32 c06_b8_g1_2_V_ch9 c06_b8_g1_2_V_ch10
private theorem c06_b8_g1_2_V_nd7_wf : c06_b8_g1_2_V_nd7.wf := BinTree.wf_node rfl c06_b8_g1_2_V_ch9_wf c06_b8_g1_2_V_ch10_wf
private def c06_b8_g1_2_V_nd8 : BinTree ℕ := BinTree.node 64 c06_b8_g1_2_V_nd6 c06_b8_g1_2_V_nd7
private theorem c06_b8_g1_2_V_nd8_wf : c06_b8_g1_2_V_nd8.wf := BinTree.wf_node rfl c06_b8_g1_2_V_nd6_wf c06_b8_g1_2_V_nd7_wf
private def c06_b8_g1_2_V_nd9 : BinTree ℕ := BinTree.node 32 c06_b8_g1_2_V_ch11 c06_b8_g1_2_V_ch12
private theorem c06_b8_g1_2_V_nd9_wf : c06_b8_g1_2_V_nd9.wf := BinTree.wf_node rfl c06_b8_g1_2_V_ch11_wf c06_b8_g1_2_V_ch12_wf
private def c06_b8_g1_2_V_nd10 : BinTree ℕ := BinTree.node 32 c06_b8_g1_2_V_ch13 c06_b8_g1_2_V_ch14
private theorem c06_b8_g1_2_V_nd10_wf : c06_b8_g1_2_V_nd10.wf := BinTree.wf_node rfl c06_b8_g1_2_V_ch13_wf c06_b8_g1_2_V_ch14_wf
private def c06_b8_g1_2_V_nd11 : BinTree ℕ := BinTree.node 64 c06_b8_g1_2_V_nd9 c06_b8_g1_2_V_nd10
private theorem c06_b8_g1_2_V_nd11_wf : c06_b8_g1_2_V_nd11.wf := BinTree.wf_node rfl c06_b8_g1_2_V_nd9_wf c06_b8_g1_2_V_nd10_wf
private def c06_b8_g1_2_V_nd12 : BinTree ℕ := BinTree.node 128 c06_b8_g1_2_V_nd8 c06_b8_g1_2_V_nd11
private theorem c06_b8_g1_2_V_nd12_wf : c06_b8_g1_2_V_nd12.wf := BinTree.wf_node rfl c06_b8_g1_2_V_nd8_wf c06_b8_g1_2_V_nd11_wf
def c06_b8_g1_2_V : BinTree ℕ := BinTree.node 240 c06_b8_g1_2_V_nd5 c06_b8_g1_2_V_nd12
theorem c06_b8_g1_2_V_wf : c06_b8_g1_2_V.wf := BinTree.wf_node rfl c06_b8_g1_2_V_nd5_wf c06_b8_g1_2_V_nd12_wf
theorem c06_b8_g1_2_V_size : c06_b8_g1_2_V.size = 240 := rfl

def c06_b8_g1_2_cert : ZeroOracleCert where
  b := 8
  gn := 1
  gd := 2
  M := 240
  N := 1000
  tn := 5
  td := 12
  D_v := 1000000
  V_min := 999341
  V_max := 1000550
  rho_num := 1001240968
  rho_den := 1000000000
  V := c06_b8_g1_2_V

private theorem c06_b8_g1_2_V_ch0_all : c06_b8_g1_2_V_ch0.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 0 = true := rfl
private theorem c06_b8_g1_2_V_ch1_all : c06_b8_g1_2_V_ch1.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 16 = true := rfl
private theorem c06_b8_g1_2_V_ch2_all : c06_b8_g1_2_V_ch2.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 32 = true := rfl
private theorem c06_b8_g1_2_V_ch3_all : c06_b8_g1_2_V_ch3.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 48 = true := rfl
private theorem c06_b8_g1_2_V_ch4_all : c06_b8_g1_2_V_ch4.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 64 = true := rfl
private theorem c06_b8_g1_2_V_ch5_all : c06_b8_g1_2_V_ch5.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 80 = true := rfl
private theorem c06_b8_g1_2_V_ch6_all : c06_b8_g1_2_V_ch6.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 96 = true := rfl
private theorem c06_b8_g1_2_V_ch7_all : c06_b8_g1_2_V_ch7.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 112 = true := rfl
private theorem c06_b8_g1_2_V_ch8_all : c06_b8_g1_2_V_ch8.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 128 = true := rfl
private theorem c06_b8_g1_2_V_ch9_all : c06_b8_g1_2_V_ch9.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 144 = true := rfl
private theorem c06_b8_g1_2_V_ch10_all : c06_b8_g1_2_V_ch10.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 160 = true := rfl
private theorem c06_b8_g1_2_V_ch11_all : c06_b8_g1_2_V_ch11.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 176 = true := rfl
private theorem c06_b8_g1_2_V_ch12_all : c06_b8_g1_2_V_ch12.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 192 = true := rfl
private theorem c06_b8_g1_2_V_ch13_all : c06_b8_g1_2_V_ch13.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 208 = true := rfl
private theorem c06_b8_g1_2_V_ch14_all : c06_b8_g1_2_V_ch14.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 224 = true := rfl
private theorem c06_b8_g1_2_V_nd0_all : c06_b8_g1_2_V_nd0.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 16 = true := BinTree.allIdx_node c06_b8_g1_2_V_ch1_all c06_b8_g1_2_V_ch2_all
private theorem c06_b8_g1_2_V_nd1_all : c06_b8_g1_2_V_nd1.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 0 = true := BinTree.allIdx_node c06_b8_g1_2_V_ch0_all c06_b8_g1_2_V_nd0_all
private theorem c06_b8_g1_2_V_nd2_all : c06_b8_g1_2_V_nd2.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 48 = true := BinTree.allIdx_node c06_b8_g1_2_V_ch3_all c06_b8_g1_2_V_ch4_all
private theorem c06_b8_g1_2_V_nd3_all : c06_b8_g1_2_V_nd3.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 80 = true := BinTree.allIdx_node c06_b8_g1_2_V_ch5_all c06_b8_g1_2_V_ch6_all
private theorem c06_b8_g1_2_V_nd4_all : c06_b8_g1_2_V_nd4.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 48 = true := BinTree.allIdx_node c06_b8_g1_2_V_nd2_all c06_b8_g1_2_V_nd3_all
private theorem c06_b8_g1_2_V_nd5_all : c06_b8_g1_2_V_nd5.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 0 = true := BinTree.allIdx_node c06_b8_g1_2_V_nd1_all c06_b8_g1_2_V_nd4_all
private theorem c06_b8_g1_2_V_nd6_all : c06_b8_g1_2_V_nd6.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 112 = true := BinTree.allIdx_node c06_b8_g1_2_V_ch7_all c06_b8_g1_2_V_ch8_all
private theorem c06_b8_g1_2_V_nd7_all : c06_b8_g1_2_V_nd7.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 144 = true := BinTree.allIdx_node c06_b8_g1_2_V_ch9_all c06_b8_g1_2_V_ch10_all
private theorem c06_b8_g1_2_V_nd8_all : c06_b8_g1_2_V_nd8.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 112 = true := BinTree.allIdx_node c06_b8_g1_2_V_nd6_all c06_b8_g1_2_V_nd7_all
private theorem c06_b8_g1_2_V_nd9_all : c06_b8_g1_2_V_nd9.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 176 = true := BinTree.allIdx_node c06_b8_g1_2_V_ch11_all c06_b8_g1_2_V_ch12_all
private theorem c06_b8_g1_2_V_nd10_all : c06_b8_g1_2_V_nd10.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 208 = true := BinTree.allIdx_node c06_b8_g1_2_V_ch13_all c06_b8_g1_2_V_ch14_all
private theorem c06_b8_g1_2_V_nd11_all : c06_b8_g1_2_V_nd11.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 176 = true := BinTree.allIdx_node c06_b8_g1_2_V_nd9_all c06_b8_g1_2_V_nd10_all
private theorem c06_b8_g1_2_V_nd12_all : c06_b8_g1_2_V_nd12.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 112 = true := BinTree.allIdx_node c06_b8_g1_2_V_nd8_all c06_b8_g1_2_V_nd11_all
theorem c06_b8_g1_2_V_all : c06_b8_g1_2_V.allIdx (checkZeroOracleRow sinTab tanTab_1000 c06_b8_g1_2_cert) 0 = true := BinTree.allIdx_node c06_b8_g1_2_V_nd5_all c06_b8_g1_2_V_nd12_all

theorem c06_b8_g1_2_crossing_check : checkZeroOracleCrossing c06_b8_g1_2_cert = true := rfl

theorem c06_b8_g1_2_zero_oracle :
    (∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (ruelleOp 8 (wEps 8 ((1 : ℝ) / (2 : ℝ)) 1000))^[m] (fun _ => 1) t ≤
        ((1001240968 : ℝ) / (1000000000 : ℝ)) ^ m * ((1000550 : ℝ) / (999341 : ℝ))) ∧
    (∀ h : ℝ, h ≤ (1000 : ℝ) * (Real.log ((1001240968 : ℝ) / (1000000000 : ℝ)) / Real.log (8 : ℝ)) →
      1 / (3 - h) < (5 : ℝ) / (12 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · exact zeroOracle_continuous_ruelleOp_iter (c := c06_b8_g1_2_cert) sinTab_sound
      (by rw [tanTab_1000_size]) tanTab_1000_sound
      (show 0 < 8 by norm_num) (show 0 < 2 by norm_num)
      (show 1 ≤ 2 by norm_num) (show 0 < 240 by norm_num)
      (show 0 < 1000000 by norm_num) (show 0 < 999341 by norm_num)
      (show 0 < 1000000000 by norm_num) c06_b8_g1_2_V_wf c06_b8_g1_2_V_size c06_b8_g1_2_V_all
  · exact zeroOracle_crossing (c := c06_b8_g1_2_cert)
      (show 2 ≤ 8 by norm_num) (show 0 < 1000 by norm_num)
      (show 0 < 5 by norm_num) (show 0 < 12 by norm_num)
      (show 12 < 3 * 5 by norm_num) (show 0 < 1001240968 by norm_num)
      (show 0 < 1000000000 by norm_num) c06_b8_g1_2_crossing_check

/-! ## Zero-Oracle Certificate `c07_b10_g1_2` (`b=10, γ=1/2, M=120, N=200`) -/
private def c07_b10_g1_2_V_ch0 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 996519) (BinTree.leaf 996542)) (BinTree.node 2 (BinTree.leaf 996581) (BinTree.leaf 996633))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 996698) (BinTree.leaf 996774)) (BinTree.node 2 (BinTree.leaf 996859) (BinTree.leaf 996954)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 997056) (BinTree.leaf 997167)) (BinTree.node 2 (BinTree.leaf 997277) (BinTree.leaf 997401))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 997530) (BinTree.leaf 997664)) (BinTree.node 2 (BinTree.leaf 997803) (BinTree.leaf 997946))))
private def c07_b10_g1_2_V_ch1 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998093) (BinTree.leaf 998243)) (BinTree.node 2 (BinTree.leaf 998396) (BinTree.leaf 998552))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998698) (BinTree.leaf 998857)) (BinTree.node 2 (BinTree.leaf 999017) (BinTree.leaf 999178)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999340) (BinTree.leaf 999501)) (BinTree.node 2 (BinTree.leaf 999663) (BinTree.leaf 999823))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999983) (BinTree.leaf 1000140)) (BinTree.node 2 (BinTree.leaf 1000284) (BinTree.leaf 1000439))))
private def c07_b10_g1_2_V_ch2 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000591) (BinTree.leaf 1000741)) (BinTree.node 2 (BinTree.leaf 1000888) (BinTree.leaf 1001031))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001171) (BinTree.leaf 1001308)) (BinTree.node 2 (BinTree.leaf 1001440) (BinTree.leaf 1001567)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001679) (BinTree.leaf 1001799)) (BinTree.node 2 (BinTree.leaf 1001913) (BinTree.leaf 1002022))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1002126) (BinTree.leaf 1002224)) (BinTree.node 2 (BinTree.leaf 1002316) (BinTree.leaf 1002402))))
private def c07_b10_g1_2_V_ch3 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1002482) (BinTree.leaf 1002555)) (BinTree.node 2 (BinTree.leaf 1002617) (BinTree.leaf 1002678))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1002734) (BinTree.leaf 1002782)) (BinTree.node 2 (BinTree.leaf 1002824) (BinTree.leaf 1002858)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1002886) (BinTree.leaf 1002907)) (BinTree.node 2 (BinTree.leaf 1002920) (BinTree.leaf 1002927))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1002927) (BinTree.leaf 1002920)) (BinTree.node 2 (BinTree.leaf 1002907) (BinTree.leaf 1002886))))
private def c07_b10_g1_2_V_ch4 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1002858) (BinTree.leaf 1002824)) (BinTree.node 2 (BinTree.leaf 1002782) (BinTree.leaf 1002734))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1002678) (BinTree.leaf 1002617)) (BinTree.node 2 (BinTree.leaf 1002555) (BinTree.leaf 1002482)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1002402) (BinTree.leaf 1002316)) (BinTree.node 2 (BinTree.leaf 1002224) (BinTree.leaf 1002126))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1002022) (BinTree.leaf 1001913)) (BinTree.node 2 (BinTree.leaf 1001799) (BinTree.leaf 1001679))))
private def c07_b10_g1_2_V_ch5 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001567) (BinTree.leaf 1001440)) (BinTree.node 2 (BinTree.leaf 1001308) (BinTree.leaf 1001171))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1001031) (BinTree.leaf 1000888)) (BinTree.node 2 (BinTree.leaf 1000741) (BinTree.leaf 1000591)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 1000439) (BinTree.leaf 1000284)) (BinTree.node 2 (BinTree.leaf 1000140) (BinTree.leaf 999983))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999823) (BinTree.leaf 999663)) (BinTree.node 2 (BinTree.leaf 999501) (BinTree.leaf 999340))))
private def c07_b10_g1_2_V_ch6 : BinTree ℕ := BinTree.node 16 (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 999178) (BinTree.leaf 999017)) (BinTree.node 2 (BinTree.leaf 998857) (BinTree.leaf 998698))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 998552) (BinTree.leaf 998396)) (BinTree.node 2 (BinTree.leaf 998243) (BinTree.leaf 998093)))) (BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 997946) (BinTree.leaf 997803)) (BinTree.node 2 (BinTree.leaf 997664) (BinTree.leaf 997530))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 997401) (BinTree.leaf 997277)) (BinTree.node 2 (BinTree.leaf 997167) (BinTree.leaf 997056))))
private def c07_b10_g1_2_V_ch7 : BinTree ℕ := BinTree.node 8 (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 996954) (BinTree.leaf 996859)) (BinTree.node 2 (BinTree.leaf 996774) (BinTree.leaf 996698))) (BinTree.node 4 (BinTree.node 2 (BinTree.leaf 996633) (BinTree.leaf 996581)) (BinTree.node 2 (BinTree.leaf 996542) (BinTree.leaf 996519)))
private theorem c07_b10_g1_2_V_ch0_wf : c07_b10_g1_2_V_ch0.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c07_b10_g1_2_V_ch1_wf : c07_b10_g1_2_V_ch1.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c07_b10_g1_2_V_ch2_wf : c07_b10_g1_2_V_ch2.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c07_b10_g1_2_V_ch3_wf : c07_b10_g1_2_V_ch3.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c07_b10_g1_2_V_ch4_wf : c07_b10_g1_2_V_ch4.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c07_b10_g1_2_V_ch5_wf : c07_b10_g1_2_V_ch5.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c07_b10_g1_2_V_ch6_wf : c07_b10_g1_2_V_ch6.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c07_b10_g1_2_V_ch7_wf : c07_b10_g1_2_V_ch7.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (trivial)))
private def c07_b10_g1_2_V_nd0 : BinTree ℕ := BinTree.node 32 c07_b10_g1_2_V_ch0 c07_b10_g1_2_V_ch1
private theorem c07_b10_g1_2_V_nd0_wf : c07_b10_g1_2_V_nd0.wf := BinTree.wf_node rfl c07_b10_g1_2_V_ch0_wf c07_b10_g1_2_V_ch1_wf
private def c07_b10_g1_2_V_nd1 : BinTree ℕ := BinTree.node 32 c07_b10_g1_2_V_ch2 c07_b10_g1_2_V_ch3
private theorem c07_b10_g1_2_V_nd1_wf : c07_b10_g1_2_V_nd1.wf := BinTree.wf_node rfl c07_b10_g1_2_V_ch2_wf c07_b10_g1_2_V_ch3_wf
private def c07_b10_g1_2_V_nd2 : BinTree ℕ := BinTree.node 64 c07_b10_g1_2_V_nd0 c07_b10_g1_2_V_nd1
private theorem c07_b10_g1_2_V_nd2_wf : c07_b10_g1_2_V_nd2.wf := BinTree.wf_node rfl c07_b10_g1_2_V_nd0_wf c07_b10_g1_2_V_nd1_wf
private def c07_b10_g1_2_V_nd3 : BinTree ℕ := BinTree.node 32 c07_b10_g1_2_V_ch4 c07_b10_g1_2_V_ch5
private theorem c07_b10_g1_2_V_nd3_wf : c07_b10_g1_2_V_nd3.wf := BinTree.wf_node rfl c07_b10_g1_2_V_ch4_wf c07_b10_g1_2_V_ch5_wf
private def c07_b10_g1_2_V_nd4 : BinTree ℕ := BinTree.node 24 c07_b10_g1_2_V_ch6 c07_b10_g1_2_V_ch7
private theorem c07_b10_g1_2_V_nd4_wf : c07_b10_g1_2_V_nd4.wf := BinTree.wf_node rfl c07_b10_g1_2_V_ch6_wf c07_b10_g1_2_V_ch7_wf
private def c07_b10_g1_2_V_nd5 : BinTree ℕ := BinTree.node 56 c07_b10_g1_2_V_nd3 c07_b10_g1_2_V_nd4
private theorem c07_b10_g1_2_V_nd5_wf : c07_b10_g1_2_V_nd5.wf := BinTree.wf_node rfl c07_b10_g1_2_V_nd3_wf c07_b10_g1_2_V_nd4_wf
def c07_b10_g1_2_V : BinTree ℕ := BinTree.node 120 c07_b10_g1_2_V_nd2 c07_b10_g1_2_V_nd5
theorem c07_b10_g1_2_V_wf : c07_b10_g1_2_V.wf := BinTree.wf_node rfl c07_b10_g1_2_V_nd2_wf c07_b10_g1_2_V_nd5_wf
theorem c07_b10_g1_2_V_size : c07_b10_g1_2_V.size = 120 := rfl

def c07_b10_g1_2_cert : ZeroOracleCert where
  b := 10
  gn := 1
  gd := 2
  M := 120
  N := 200
  tn := 5
  td := 12
  D_v := 1000000
  V_min := 996519
  V_max := 1002927
  rho_num := 1006800768
  rho_den := 1000000000
  V := c07_b10_g1_2_V

private theorem c07_b10_g1_2_V_ch0_all : c07_b10_g1_2_V_ch0.allIdx (checkZeroOracleRow sinTab tanTab_200 c07_b10_g1_2_cert) 0 = true := rfl
private theorem c07_b10_g1_2_V_ch1_all : c07_b10_g1_2_V_ch1.allIdx (checkZeroOracleRow sinTab tanTab_200 c07_b10_g1_2_cert) 16 = true := rfl
private theorem c07_b10_g1_2_V_ch2_all : c07_b10_g1_2_V_ch2.allIdx (checkZeroOracleRow sinTab tanTab_200 c07_b10_g1_2_cert) 32 = true := rfl
private theorem c07_b10_g1_2_V_ch3_all : c07_b10_g1_2_V_ch3.allIdx (checkZeroOracleRow sinTab tanTab_200 c07_b10_g1_2_cert) 48 = true := rfl
private theorem c07_b10_g1_2_V_ch4_all : c07_b10_g1_2_V_ch4.allIdx (checkZeroOracleRow sinTab tanTab_200 c07_b10_g1_2_cert) 64 = true := rfl
private theorem c07_b10_g1_2_V_ch5_all : c07_b10_g1_2_V_ch5.allIdx (checkZeroOracleRow sinTab tanTab_200 c07_b10_g1_2_cert) 80 = true := rfl
private theorem c07_b10_g1_2_V_ch6_all : c07_b10_g1_2_V_ch6.allIdx (checkZeroOracleRow sinTab tanTab_200 c07_b10_g1_2_cert) 96 = true := rfl
private theorem c07_b10_g1_2_V_ch7_all : c07_b10_g1_2_V_ch7.allIdx (checkZeroOracleRow sinTab tanTab_200 c07_b10_g1_2_cert) 112 = true := rfl
private theorem c07_b10_g1_2_V_nd0_all : c07_b10_g1_2_V_nd0.allIdx (checkZeroOracleRow sinTab tanTab_200 c07_b10_g1_2_cert) 0 = true := BinTree.allIdx_node c07_b10_g1_2_V_ch0_all c07_b10_g1_2_V_ch1_all
private theorem c07_b10_g1_2_V_nd1_all : c07_b10_g1_2_V_nd1.allIdx (checkZeroOracleRow sinTab tanTab_200 c07_b10_g1_2_cert) 32 = true := BinTree.allIdx_node c07_b10_g1_2_V_ch2_all c07_b10_g1_2_V_ch3_all
private theorem c07_b10_g1_2_V_nd2_all : c07_b10_g1_2_V_nd2.allIdx (checkZeroOracleRow sinTab tanTab_200 c07_b10_g1_2_cert) 0 = true := BinTree.allIdx_node c07_b10_g1_2_V_nd0_all c07_b10_g1_2_V_nd1_all
private theorem c07_b10_g1_2_V_nd3_all : c07_b10_g1_2_V_nd3.allIdx (checkZeroOracleRow sinTab tanTab_200 c07_b10_g1_2_cert) 64 = true := BinTree.allIdx_node c07_b10_g1_2_V_ch4_all c07_b10_g1_2_V_ch5_all
private theorem c07_b10_g1_2_V_nd4_all : c07_b10_g1_2_V_nd4.allIdx (checkZeroOracleRow sinTab tanTab_200 c07_b10_g1_2_cert) 96 = true := BinTree.allIdx_node c07_b10_g1_2_V_ch6_all c07_b10_g1_2_V_ch7_all
private theorem c07_b10_g1_2_V_nd5_all : c07_b10_g1_2_V_nd5.allIdx (checkZeroOracleRow sinTab tanTab_200 c07_b10_g1_2_cert) 64 = true := BinTree.allIdx_node c07_b10_g1_2_V_nd3_all c07_b10_g1_2_V_nd4_all
theorem c07_b10_g1_2_V_all : c07_b10_g1_2_V.allIdx (checkZeroOracleRow sinTab tanTab_200 c07_b10_g1_2_cert) 0 = true := BinTree.allIdx_node c07_b10_g1_2_V_nd2_all c07_b10_g1_2_V_nd5_all

theorem c07_b10_g1_2_crossing_check : checkZeroOracleCrossing c07_b10_g1_2_cert = true := rfl

theorem c07_b10_g1_2_zero_oracle :
    (∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (ruelleOp 10 (wEps 10 ((1 : ℝ) / (2 : ℝ)) 200))^[m] (fun _ => 1) t ≤
        ((1006800768 : ℝ) / (1000000000 : ℝ)) ^ m * ((1002927 : ℝ) / (996519 : ℝ))) ∧
    (∀ h : ℝ, h ≤ (200 : ℝ) * (Real.log ((1006800768 : ℝ) / (1000000000 : ℝ)) / Real.log (10 : ℝ)) →
      1 / (3 - h) < (5 : ℝ) / (12 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · exact zeroOracle_continuous_ruelleOp_iter (c := c07_b10_g1_2_cert) sinTab_sound
      (by rw [tanTab_200_size]) tanTab_200_sound
      (show 0 < 10 by norm_num) (show 0 < 2 by norm_num)
      (show 1 ≤ 2 by norm_num) (show 0 < 120 by norm_num)
      (show 0 < 1000000 by norm_num) (show 0 < 996519 by norm_num)
      (show 0 < 1000000000 by norm_num) c07_b10_g1_2_V_wf c07_b10_g1_2_V_size c07_b10_g1_2_V_all
  · exact zeroOracle_crossing (c := c07_b10_g1_2_cert)
      (show 2 ≤ 10 by norm_num) (show 0 < 200 by norm_num)
      (show 0 < 5 by norm_num) (show 0 < 12 by norm_num)
      (show 12 < 3 * 5 by norm_num) (show 0 < 1006800768 by norm_num)
      (show 0 < 1000000000 by norm_num) c07_b10_g1_2_crossing_check

/-! ## Zero-Oracle Certificate `c08_b16_g1_2` (`b=16, γ=1/2, M=96, N=200`) -/
private def c08_b16_g1_2_V_ch0 : BinTree ℕ := BinTree.node 10 (BinTree.node 5 (BinTree.node 2 (BinTree.leaf 996247) (BinTree.leaf 996282)) (BinTree.node 3 (BinTree.leaf 996342) (BinTree.node 2 (BinTree.leaf 996422) (BinTree.leaf 996522)))) (BinTree.node 5 (BinTree.node 2 (BinTree.leaf 996637) (BinTree.leaf 996767)) (BinTree.node 3 (BinTree.leaf 996910) (BinTree.node 2 (BinTree.leaf 997065) (BinTree.leaf 997231))))
private def c08_b16_g1_2_V_ch1 : BinTree ℕ := BinTree.node 10 (BinTree.node 5 (BinTree.node 2 (BinTree.leaf 997406) (BinTree.leaf 997590)) (BinTree.node 3 (BinTree.leaf 997781) (BinTree.node 2 (BinTree.leaf 997979) (BinTree.leaf 998182)))) (BinTree.node 5 (BinTree.node 2 (BinTree.leaf 998389) (BinTree.leaf 998591)) (BinTree.node 3 (BinTree.leaf 998806) (BinTree.node 2 (BinTree.leaf 999023) (BinTree.leaf 999240))))
private def c08_b16_g1_2_V_ch2 : BinTree ℕ := BinTree.node 10 (BinTree.node 5 (BinTree.node 2 (BinTree.leaf 999459) (BinTree.leaf 999677)) (BinTree.node 3 (BinTree.leaf 999893) (BinTree.node 2 (BinTree.leaf 1000108) (BinTree.leaf 1000321)))) (BinTree.node 5 (BinTree.node 2 (BinTree.leaf 1000530) (BinTree.leaf 1000735)) (BinTree.node 3 (BinTree.leaf 1000936) (BinTree.node 2 (BinTree.leaf 1001131) (BinTree.leaf 1001320))))
private def c08_b16_g1_2_V_ch3 : BinTree ℕ := BinTree.node 10 (BinTree.node 5 (BinTree.node 2 (BinTree.leaf 1001503) (BinTree.leaf 1001679)) (BinTree.node 3 (BinTree.leaf 1001838) (BinTree.node 2 (BinTree.leaf 1002000) (BinTree.leaf 1002153)))) (BinTree.node 5 (BinTree.node 2 (BinTree.leaf 1002296) (BinTree.leaf 1002431)) (BinTree.node 3 (BinTree.leaf 1002555) (BinTree.node 2 (BinTree.leaf 1002670) (BinTree.leaf 1002774))))
private def c08_b16_g1_2_V_ch4 : BinTree ℕ := BinTree.node 10 (BinTree.node 5 (BinTree.node 2 (BinTree.leaf 1002867) (BinTree.leaf 1002948)) (BinTree.node 3 (BinTree.leaf 1003019) (BinTree.node 2 (BinTree.leaf 1003078) (BinTree.leaf 1003125)))) (BinTree.node 5 (BinTree.node 2 (BinTree.leaf 1003161) (BinTree.leaf 1003184)) (BinTree.node 3 (BinTree.leaf 1003195) (BinTree.node 2 (BinTree.leaf 1003195) (BinTree.leaf 1003184))))
private def c08_b16_g1_2_V_ch5 : BinTree ℕ := BinTree.node 10 (BinTree.node 5 (BinTree.node 2 (BinTree.leaf 1003161) (BinTree.leaf 1003125)) (BinTree.node 3 (BinTree.leaf 1003078) (BinTree.node 2 (BinTree.leaf 1003019) (BinTree.leaf 1002948)))) (BinTree.node 5 (BinTree.node 2 (BinTree.leaf 1002867) (BinTree.leaf 1002774)) (BinTree.node 3 (BinTree.leaf 1002670) (BinTree.node 2 (BinTree.leaf 1002555) (BinTree.leaf 1002431))))
private def c08_b16_g1_2_V_ch6 : BinTree ℕ := BinTree.node 10 (BinTree.node 5 (BinTree.node 2 (BinTree.leaf 1002296) (BinTree.leaf 1002153)) (BinTree.node 3 (BinTree.leaf 1002000) (BinTree.node 2 (BinTree.leaf 1001838) (BinTree.leaf 1001679)))) (BinTree.node 5 (BinTree.node 2 (BinTree.leaf 1001503) (BinTree.leaf 1001320)) (BinTree.node 3 (BinTree.leaf 1001131) (BinTree.node 2 (BinTree.leaf 1000936) (BinTree.leaf 1000735))))
private def c08_b16_g1_2_V_ch7 : BinTree ℕ := BinTree.node 10 (BinTree.node 5 (BinTree.node 2 (BinTree.leaf 1000530) (BinTree.leaf 1000321)) (BinTree.node 3 (BinTree.leaf 1000108) (BinTree.node 2 (BinTree.leaf 999893) (BinTree.leaf 999677)))) (BinTree.node 5 (BinTree.node 2 (BinTree.leaf 999459) (BinTree.leaf 999240)) (BinTree.node 3 (BinTree.leaf 999023) (BinTree.node 2 (BinTree.leaf 998806) (BinTree.leaf 998591))))
private def c08_b16_g1_2_V_ch8 : BinTree ℕ := BinTree.node 10 (BinTree.node 5 (BinTree.node 2 (BinTree.leaf 998389) (BinTree.leaf 998182)) (BinTree.node 3 (BinTree.leaf 997979) (BinTree.node 2 (BinTree.leaf 997781) (BinTree.leaf 997590)))) (BinTree.node 5 (BinTree.node 2 (BinTree.leaf 997406) (BinTree.leaf 997231)) (BinTree.node 3 (BinTree.leaf 997065) (BinTree.node 2 (BinTree.leaf 996910) (BinTree.leaf 996767))))
private def c08_b16_g1_2_V_ch9 : BinTree ℕ := BinTree.node 6 (BinTree.node 3 (BinTree.leaf 996637) (BinTree.node 2 (BinTree.leaf 996522) (BinTree.leaf 996422))) (BinTree.node 3 (BinTree.leaf 996342) (BinTree.node 2 (BinTree.leaf 996282) (BinTree.leaf 996247)))
private theorem c08_b16_g1_2_V_ch0_wf : c08_b16_g1_2_V_ch0.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c08_b16_g1_2_V_ch1_wf : c08_b16_g1_2_V_ch1.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c08_b16_g1_2_V_ch2_wf : c08_b16_g1_2_V_ch2.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c08_b16_g1_2_V_ch3_wf : c08_b16_g1_2_V_ch3.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c08_b16_g1_2_V_ch4_wf : c08_b16_g1_2_V_ch4.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c08_b16_g1_2_V_ch5_wf : c08_b16_g1_2_V_ch5.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c08_b16_g1_2_V_ch6_wf : c08_b16_g1_2_V_ch6.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c08_b16_g1_2_V_ch7_wf : c08_b16_g1_2_V_ch7.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c08_b16_g1_2_V_ch8_wf : c08_b16_g1_2_V_ch8.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial)))) (BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (trivial)) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial))))
private theorem c08_b16_g1_2_V_ch9_wf : c08_b16_g1_2_V_ch9.wf := BinTree.wf_node rfl (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial))) (BinTree.wf_node rfl (trivial) (BinTree.wf_node rfl (trivial) (trivial)))
private def c08_b16_g1_2_V_nd0 : BinTree ℕ := BinTree.node 20 c08_b16_g1_2_V_ch0 c08_b16_g1_2_V_ch1
private theorem c08_b16_g1_2_V_nd0_wf : c08_b16_g1_2_V_nd0.wf := BinTree.wf_node rfl c08_b16_g1_2_V_ch0_wf c08_b16_g1_2_V_ch1_wf
private def c08_b16_g1_2_V_nd1 : BinTree ℕ := BinTree.node 20 c08_b16_g1_2_V_ch3 c08_b16_g1_2_V_ch4
private theorem c08_b16_g1_2_V_nd1_wf : c08_b16_g1_2_V_nd1.wf := BinTree.wf_node rfl c08_b16_g1_2_V_ch3_wf c08_b16_g1_2_V_ch4_wf
private def c08_b16_g1_2_V_nd2 : BinTree ℕ := BinTree.node 30 c08_b16_g1_2_V_ch2 c08_b16_g1_2_V_nd1
private theorem c08_b16_g1_2_V_nd2_wf : c08_b16_g1_2_V_nd2.wf := BinTree.wf_node rfl c08_b16_g1_2_V_ch2_wf c08_b16_g1_2_V_nd1_wf
private def c08_b16_g1_2_V_nd3 : BinTree ℕ := BinTree.node 50 c08_b16_g1_2_V_nd0 c08_b16_g1_2_V_nd2
private theorem c08_b16_g1_2_V_nd3_wf : c08_b16_g1_2_V_nd3.wf := BinTree.wf_node rfl c08_b16_g1_2_V_nd0_wf c08_b16_g1_2_V_nd2_wf
private def c08_b16_g1_2_V_nd4 : BinTree ℕ := BinTree.node 20 c08_b16_g1_2_V_ch5 c08_b16_g1_2_V_ch6
private theorem c08_b16_g1_2_V_nd4_wf : c08_b16_g1_2_V_nd4.wf := BinTree.wf_node rfl c08_b16_g1_2_V_ch5_wf c08_b16_g1_2_V_ch6_wf
private def c08_b16_g1_2_V_nd5 : BinTree ℕ := BinTree.node 16 c08_b16_g1_2_V_ch8 c08_b16_g1_2_V_ch9
private theorem c08_b16_g1_2_V_nd5_wf : c08_b16_g1_2_V_nd5.wf := BinTree.wf_node rfl c08_b16_g1_2_V_ch8_wf c08_b16_g1_2_V_ch9_wf
private def c08_b16_g1_2_V_nd6 : BinTree ℕ := BinTree.node 26 c08_b16_g1_2_V_ch7 c08_b16_g1_2_V_nd5
private theorem c08_b16_g1_2_V_nd6_wf : c08_b16_g1_2_V_nd6.wf := BinTree.wf_node rfl c08_b16_g1_2_V_ch7_wf c08_b16_g1_2_V_nd5_wf
private def c08_b16_g1_2_V_nd7 : BinTree ℕ := BinTree.node 46 c08_b16_g1_2_V_nd4 c08_b16_g1_2_V_nd6
private theorem c08_b16_g1_2_V_nd7_wf : c08_b16_g1_2_V_nd7.wf := BinTree.wf_node rfl c08_b16_g1_2_V_nd4_wf c08_b16_g1_2_V_nd6_wf
def c08_b16_g1_2_V : BinTree ℕ := BinTree.node 96 c08_b16_g1_2_V_nd3 c08_b16_g1_2_V_nd7
theorem c08_b16_g1_2_V_wf : c08_b16_g1_2_V.wf := BinTree.wf_node rfl c08_b16_g1_2_V_nd3_wf c08_b16_g1_2_V_nd7_wf
theorem c08_b16_g1_2_V_size : c08_b16_g1_2_V.size = 96 := rfl

def c08_b16_g1_2_cert : ZeroOracleCert where
  b := 16
  gn := 1
  gd := 2
  M := 96
  N := 200
  tn := 5
  td := 12
  D_v := 1000000
  V_min := 996247
  V_max := 1003195
  rho_num := 1007720457
  rho_den := 1000000000
  V := c08_b16_g1_2_V

private theorem c08_b16_g1_2_V_ch0_all : c08_b16_g1_2_V_ch0.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 0 = true := rfl
private theorem c08_b16_g1_2_V_ch1_all : c08_b16_g1_2_V_ch1.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 10 = true := rfl
private theorem c08_b16_g1_2_V_ch2_all : c08_b16_g1_2_V_ch2.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 20 = true := rfl
private theorem c08_b16_g1_2_V_ch3_all : c08_b16_g1_2_V_ch3.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 30 = true := rfl
private theorem c08_b16_g1_2_V_ch4_all : c08_b16_g1_2_V_ch4.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 40 = true := rfl
private theorem c08_b16_g1_2_V_ch5_all : c08_b16_g1_2_V_ch5.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 50 = true := rfl
private theorem c08_b16_g1_2_V_ch6_all : c08_b16_g1_2_V_ch6.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 60 = true := rfl
private theorem c08_b16_g1_2_V_ch7_all : c08_b16_g1_2_V_ch7.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 70 = true := rfl
private theorem c08_b16_g1_2_V_ch8_all : c08_b16_g1_2_V_ch8.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 80 = true := rfl
private theorem c08_b16_g1_2_V_ch9_all : c08_b16_g1_2_V_ch9.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 90 = true := rfl
private theorem c08_b16_g1_2_V_nd0_all : c08_b16_g1_2_V_nd0.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 0 = true := BinTree.allIdx_node c08_b16_g1_2_V_ch0_all c08_b16_g1_2_V_ch1_all
private theorem c08_b16_g1_2_V_nd1_all : c08_b16_g1_2_V_nd1.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 30 = true := BinTree.allIdx_node c08_b16_g1_2_V_ch3_all c08_b16_g1_2_V_ch4_all
private theorem c08_b16_g1_2_V_nd2_all : c08_b16_g1_2_V_nd2.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 20 = true := BinTree.allIdx_node c08_b16_g1_2_V_ch2_all c08_b16_g1_2_V_nd1_all
private theorem c08_b16_g1_2_V_nd3_all : c08_b16_g1_2_V_nd3.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 0 = true := BinTree.allIdx_node c08_b16_g1_2_V_nd0_all c08_b16_g1_2_V_nd2_all
private theorem c08_b16_g1_2_V_nd4_all : c08_b16_g1_2_V_nd4.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 50 = true := BinTree.allIdx_node c08_b16_g1_2_V_ch5_all c08_b16_g1_2_V_ch6_all
private theorem c08_b16_g1_2_V_nd5_all : c08_b16_g1_2_V_nd5.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 80 = true := BinTree.allIdx_node c08_b16_g1_2_V_ch8_all c08_b16_g1_2_V_ch9_all
private theorem c08_b16_g1_2_V_nd6_all : c08_b16_g1_2_V_nd6.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 70 = true := BinTree.allIdx_node c08_b16_g1_2_V_ch7_all c08_b16_g1_2_V_nd5_all
private theorem c08_b16_g1_2_V_nd7_all : c08_b16_g1_2_V_nd7.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 50 = true := BinTree.allIdx_node c08_b16_g1_2_V_nd4_all c08_b16_g1_2_V_nd6_all
theorem c08_b16_g1_2_V_all : c08_b16_g1_2_V.allIdx (checkZeroOracleRow sinTab tanTab_200 c08_b16_g1_2_cert) 0 = true := BinTree.allIdx_node c08_b16_g1_2_V_nd3_all c08_b16_g1_2_V_nd7_all

theorem c08_b16_g1_2_crossing_check : checkZeroOracleCrossing c08_b16_g1_2_cert = true := rfl

theorem c08_b16_g1_2_zero_oracle :
    (∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (ruelleOp 16 (wEps 16 ((1 : ℝ) / (2 : ℝ)) 200))^[m] (fun _ => 1) t ≤
        ((1007720457 : ℝ) / (1000000000 : ℝ)) ^ m * ((1003195 : ℝ) / (996247 : ℝ))) ∧
    (∀ h : ℝ, h ≤ (200 : ℝ) * (Real.log ((1007720457 : ℝ) / (1000000000 : ℝ)) / Real.log (16 : ℝ)) →
      1 / (3 - h) < (5 : ℝ) / (12 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · exact zeroOracle_continuous_ruelleOp_iter (c := c08_b16_g1_2_cert) sinTab_sound
      (by rw [tanTab_200_size]) tanTab_200_sound
      (show 0 < 16 by norm_num) (show 0 < 2 by norm_num)
      (show 1 ≤ 2 by norm_num) (show 0 < 96 by norm_num)
      (show 0 < 1000000 by norm_num) (show 0 < 996247 by norm_num)
      (show 0 < 1000000000 by norm_num) c08_b16_g1_2_V_wf c08_b16_g1_2_V_size c08_b16_g1_2_V_all
  · exact zeroOracle_crossing (c := c08_b16_g1_2_cert)
      (show 2 ≤ 16 by norm_num) (show 0 < 200 by norm_num)
      (show 0 < 5 by norm_num) (show 0 < 12 by norm_num)
      (show 12 < 3 * 5 by norm_num) (show 0 < 1007720457 by norm_num)
      (show 0 < 1000000000 by norm_num) c08_b16_g1_2_crossing_check

theorem pt_h4_2290C_group1a_zero_oracle :
    ((∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (ruelleOp 2 (wEps 2 ((1 : ℝ) / (2 : ℝ)) 200))^[m] (fun _ => 1) t ≤
        ((1002594019 : ℝ) / (1000000000 : ℝ)) ^ m * ((1001077 : ℝ) / (998541 : ℝ))) ∧
    (∀ h : ℝ, h ≤ (200 : ℝ) * (Real.log ((1002594019 : ℝ) / (1000000000 : ℝ)) / Real.log (2 : ℝ)) →
      1 / (3 - h) < (4 : ℝ) / (9 : ℝ))) ∧
    ((∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (ruelleOp 2 (wEps 2 ((1 : ℝ) / (3 : ℝ)) 100))^[m] (fun _ => 1) t ≤
        ((1005075609 : ℝ) / (1000000000 : ℝ)) ^ m * ((1002235 : ℝ) / (996999 : ℝ))) ∧
    (∀ h : ℝ, h ≤ (100 : ℝ) * (Real.log ((1005075609 : ℝ) / (1000000000 : ℝ)) / Real.log (2 : ℝ)) →
      1 / (3 - h) < (4 : ℝ) / (9 : ℝ))) ∧
    ((∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (ruelleOp 3 (wEps 3 ((1 : ℝ) / (3 : ℝ)) 200))^[m] (fun _ => 1) t ≤
        ((1003634554 : ℝ) / (1000000000 : ℝ)) ^ m * ((1001791 : ℝ) / (997748 : ℝ))) ∧
    (∀ h : ℝ, h ≤ (200 : ℝ) * (Real.log ((1003634554 : ℝ) / (1000000000 : ℝ)) / Real.log (3 : ℝ)) →
      1 / (3 - h) < (3 : ℝ) / (7 : ℝ))) ∧
    ((∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (ruelleOp 4 (wEps 4 ((1 : ℝ) / (2 : ℝ)) 100))^[m] (fun _ => 1) t ≤
        ((1010060678 : ℝ) / (1000000000 : ℝ)) ^ m * ((1004107 : ℝ) / (994881 : ℝ))) ∧
    (∀ h : ℝ, h ≤ (100 : ℝ) * (Real.log ((1010060678 : ℝ) / (1000000000 : ℝ)) / Real.log (4 : ℝ)) →
      1 / (3 - h) < (4 : ℝ) / (9 : ℝ))) ∧
    ((∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (ruelleOp 5 (wEps 5 ((1 : ℝ) / (3 : ℝ)) 400))^[m] (fun _ => 1) t ≤
        ((1002388260 : ℝ) / (1000000000 : ℝ)) ^ m * ((1001258 : ℝ) / (998522 : ℝ))) ∧
    (∀ h : ℝ, h ≤ (400 : ℝ) * (Real.log ((1002388260 : ℝ) / (1000000000 : ℝ)) / Real.log (5 : ℝ)) →
      1 / (3 - h) < (5 : ℝ) / (12 : ℝ))) ∧
    ((∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (ruelleOp 8 (wEps 8 ((1 : ℝ) / (2 : ℝ)) 1000))^[m] (fun _ => 1) t ≤
        ((1001240968 : ℝ) / (1000000000 : ℝ)) ^ m * ((1000550 : ℝ) / (999341 : ℝ))) ∧
    (∀ h : ℝ, h ≤ (1000 : ℝ) * (Real.log ((1001240968 : ℝ) / (1000000000 : ℝ)) / Real.log (8 : ℝ)) →
      1 / (3 - h) < (5 : ℝ) / (12 : ℝ))) ∧
    ((∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (ruelleOp 10 (wEps 10 ((1 : ℝ) / (2 : ℝ)) 200))^[m] (fun _ => 1) t ≤
        ((1006800768 : ℝ) / (1000000000 : ℝ)) ^ m * ((1002927 : ℝ) / (996519 : ℝ))) ∧
    (∀ h : ℝ, h ≤ (200 : ℝ) * (Real.log ((1006800768 : ℝ) / (1000000000 : ℝ)) / Real.log (10 : ℝ)) →
      1 / (3 - h) < (5 : ℝ) / (12 : ℝ))) ∧
    ((∀ m : ℕ, ∀ t : ℝ, 0 ≤ t → t < 1 →
      (ruelleOp 16 (wEps 16 ((1 : ℝ) / (2 : ℝ)) 200))^[m] (fun _ => 1) t ≤
        ((1007720457 : ℝ) / (1000000000 : ℝ)) ^ m * ((1003195 : ℝ) / (996247 : ℝ))) ∧
    (∀ h : ℝ, h ≤ (200 : ℝ) * (Real.log ((1007720457 : ℝ) / (1000000000 : ℝ)) / Real.log (16 : ℝ)) →
      1 / (3 - h) < (5 : ℝ) / (12 : ℝ))) :=
  ⟨c01_b2_g1_2_zero_oracle, c02_b2_g1_3_zero_oracle, c03_b3_g1_3_zero_oracle, c04_b4_g1_2_zero_oracle, c05_b5_g1_3_zero_oracle, c06_b8_g1_2_zero_oracle, c07_b10_g1_2_zero_oracle, c08_b16_g1_2_zero_oracle⟩

end H4Quad.CW17ZeroOracle.Part1a
