import DigitSums.H4P.HL.UR.DCLocal
import DigitSums.H4P.HL.UR.DCAssembly
import DigitSums.H4P.HL.UR.H4P_PrimeTuples

/-!
# DCFinal — `CoreDualCorrInput` from the dual-inserted Proposition `box`, and that from cube boxes

Paper 4 v7.6, Section 4: `thm:ur-uniform` (l.102–111), `cor:prime-tuples` (l.113–120),
`lem:dual-insert` (l.426–452) and the joint proof (l.454–462).

Chain proved here (no `sorry`, standard axioms only):

1. `CubeBoxInput` (dual-free, `M`-free: Proposition `box` for Fejér-weighted local `r`-cubes of the
   digit phase `x ↦ e(γ s_b(P(kx)) + R(x))`, single dilate and pairs of dilates)
     ⟹ `DualBoxInput` (`dualBox_of_cubeBox`): Proposition `box` with `1`-bounded `U^r` dual
     functions `D(kx)`, resp. `D₁(k₁x) conj D₂(k₂x)`, inserted, constants independent of `M` and
     `g` — this is the conclusion of `lem:dual-insert`.  Proof: `DCLocal.elim_single/elim_pair`
     (the audited `dual_insert_simultaneous_elim`) and a power-mean inequality over the pairs.
2. `DualBoxInput` ⟹ `CoreDualCorrInput` (`coreDualCorr_of_dualBox`): the Heath-Brown Type I/II
   assembly with the dual factor inserted (`DCAssembly.goalG`), uniform in `M`, `g`, with the saving
   chosen before `P` as `thm:ur-uniform` requires.
3. Hence `thm:ur-uniform` (`ur_uniform_of_cubeBox`, `ur_uniform_of_dualBox`) and
   `cor:prime-tuples` (`prime_tuples_of_cubeBox_and_KKL26`) via the existing audited reductions.

`CubeBoxInput` and `DualBoxInput` are NOT literature inputs: `DualBoxInput` is the conclusion of
Paper 4's `lem:dual-insert`, and `CubeBoxInput` is the dual-free statement that the paper's proof
of `lem:dual-insert` reduces to (the `(K'+r)`-dimensional cube of the difference basis).  They are
the precisely isolated open node.
-/

open Finset BigOperators Polynomial

namespace H4P.HL.UR.DC

open H4P.SpecHL H4P.HL.UR

/-! ### Small helpers -/

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := eH_norm t

lemma norm_dualFn_le_one (r M : ℕ) [NeZero M] (g : ZMod M → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
    (n : ZMod M) : ‖dualFn r M g n‖ ≤ 1 := by
  unfold dualFn
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  calc ((M : ℝ) ^ r)⁻¹ *
        ‖∑ h : Fin r → ZMod M,
          ∏ ω ∈ Finset.univ.filter (fun ω : Fin r → Bool => ω ≠ fun _ => false),
            conjPow (cubeWeight ω) (g (n + dotZ ω h))‖
      ≤ ((M : ℝ) ^ r)⁻¹ * ∑ h : Fin r → ZMod M,
          ‖∏ ω ∈ Finset.univ.filter (fun ω : Fin r → Bool => ω ≠ fun _ => false),
            conjPow (cubeWeight ω) (g (n + dotZ ω h))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ((M : ℝ) ^ r)⁻¹ * ∑ _h : Fin r → ZMod M, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ =>
          prod_norm_le_one _ _ fun ω _ => by rw [norm_conjPow]; exact hg _) (by positivity)
    _ = ((M : ℝ) ^ r)⁻¹ * (M : ℝ) ^ r := by simp
    _ = 1 := inv_mul_cancel₀ (pow_ne_zero r hM0)

/-- Root extraction without `rpow`: `x^n ≤ 2^n (C y^n)` gives `x ≤ 2 max(1,C) y`. -/
lemma le_of_pow_le_two_pow (n : ℕ) (hn : 1 ≤ n) (x y C : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ n ≤ (2 : ℝ) ^ n * (C * y ^ n)) : x ≤ 2 * max 1 C * y := by
  have hm1 : (1 : ℝ) ≤ max 1 C := le_max_left _ _
  have hCm : C ≤ (max 1 C) ^ n := by
    calc C ≤ max 1 C := le_max_right _ _
      _ = (max 1 C) ^ 1 := (pow_one _).symm
      _ ≤ (max 1 C) ^ n := pow_le_pow_right₀ hm1 hn
  have h2 : (2 : ℝ) ^ n * (C * y ^ n) ≤ (2 * max 1 C * y) ^ n := by
    rw [mul_pow, mul_pow]
    have : 0 ≤ y ^ n := pow_nonneg hy n
    have h2n : (0 : ℝ) ≤ 2 ^ n := by positivity
    calc (2 : ℝ) ^ n * (C * y ^ n) ≤ (2 : ℝ) ^ n * ((max 1 C) ^ n * y ^ n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCm this) h2n
      _ = 2 ^ n * max 1 C ^ n * y ^ n := by ring
  exact (pow_le_pow_iff_left₀ hx (by positivity) (by omega)).1 (h.trans h2)

/-! ### The digit phases -/

/-- `x ↦ e(γ s_b(P(kx)) + R(x))`. -/
noncomputable def psi1 (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k : ℕ) (R : ℝ[X]) (x : ℕ) : ℂ :=
  e (γ * (sb b (P.eval ((k * x : ℕ) : ℤ)) : ℝ) + R.eval (x : ℝ))

/-- `x ↦ e(γ s_b(P(k₁x)) - γ s_b(P(k₂x)) + R(x))`. -/
noncomputable def psi2 (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k₁ k₂ : ℕ) (R : ℝ[X]) (x : ℕ) : ℂ :=
  e (γ * (sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ) - γ * (sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ)
    + R.eval (x : ℝ))

/-! ### The dual-free input: Proposition `box` for local Fejér cubes -/

/-- Single-dilate cube box at `(r, u₀, c₁, D)`: for `k ≤ X^{u₀}` and every interval
`[a, a') ⊆ [X, 2X)`, some Fejér scale `1 ≤ J ≤ Y = a' - a` gives
`Y^{2^r} · locCube_r(ψ on [a,a'), J) ≤ C X^{2^r(1 - c₁)}`. -/
def CubeSingle (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u₀ c₁ : ℝ) (D : ℕ) : Prop :=
  ∃ C₁ : ℝ, ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (X : ℝ) ^ u₀ →
    ∀ a a' : ℕ, X ≤ a → a < a' → a' ≤ 2 * X → ∀ R : ℝ[X], R.natDegree ≤ D →
      ∃ J : ℕ, 1 ≤ J ∧ J ≤ a' - a ∧
        ((a' - a : ℕ) : ℝ) ^ (2 ^ r) * locCube r (win (psi1 b P γ k R) a (a' - a)) (a' - a) J
          ≤ C₁ * ((X : ℝ) ^ (1 - c₁)) ^ (2 ^ r)

/-- Pair cube box at `(r, u, c₂, D)`: mean over `k₁, k₂ ∈ [K, 2K)`, `X^u ≤ K ≤ X`, intervals and
twists depending on the pair, of `Y^{2^r} · locCube_r(ψ₂ on [a,a'), J)`. -/
def CubePair (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u c₂ : ℝ) (D : ℕ) : Prop :=
  ∃ C₂ : ℝ, ∃ X₂ : ℕ, ∀ X : ℕ, X₂ ≤ X → ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
    ∀ a a' : ℕ → ℕ → ℕ, (∀ k₁ k₂, X ≤ a k₁ k₂ ∧ a' k₁ k₂ ≤ 2 * X) →
    ∀ R : ℕ → ℕ → ℝ[X], (∀ k₁ k₂, (R k₁ k₂).natDegree ≤ D) →
      ∃ J : ℕ → ℕ → ℕ, (∀ k₁ k₂, a k₁ k₂ < a' k₁ k₂ → 1 ≤ J k₁ k₂ ∧ J k₁ k₂ ≤ a' k₁ k₂ - a k₁ k₂) ∧
        ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
          ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) ^ (2 ^ r) *
            locCube r (win (psi2 b P γ k₁ k₂ (R k₁ k₂)) (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂))
              (a' k₁ k₂ - a k₁ k₂) (J k₁ k₂)
          ≤ C₂ * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂)) ^ (2 ^ r)

/-- **The isolated open node (dual-free, `M`-free).**  Proposition `box` (Appendix A) for local
Fejér `r`-cubes, with the savings `u₀, c₁, c₂(·)` chosen before `P` (as `thm:ur-uniform` needs). -/
def CubeBoxInput : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ d : ℕ, 1 ≤ d → ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) →
  ∀ D₀ r : ℕ, 2 ≤ r →
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
        CubeSingle b P γ r u₀ c₁ D₀ ∧ ∀ u : ℝ, 0 < u → CubePair b P γ r u (c₂ u) D₀

/-! ### The dual-inserted Proposition `box` (`lem:dual-insert`) -/

/-- Single dilate with `D(kx)` inserted, uniformly in `M ≥ 1` and `1`-bounded `g`. -/
def DualSingle (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u₀ c₁ : ℝ) (D : ℕ) : Prop :=
  ∃ C₁ : ℝ, ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (X : ℝ) ^ u₀ →
    ∀ a a' : ℕ, X ≤ a → a' ≤ 2 * X → ∀ R : ℝ[X], R.natDegree ≤ D →
      ∀ (M : ℕ) [NeZero M] (g : ZMod M → ℂ), (∀ x, ‖g x‖ ≤ 1) →
        ‖∑ x ∈ Ico a a', psi1 b P γ k R x * dualFn r M g ((k * x : ℕ) : ZMod M)‖
          ≤ C₁ * (X : ℝ) ^ (1 - c₁)

/-- Pair of dilates with `D₁(k₁x) conj D₂(k₂x)` inserted, uniformly in `M ≥ 1`, `g₁, g₂`. -/
def DualPair (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u c₂ : ℝ) (D : ℕ) : Prop :=
  ∃ C₂ : ℝ, ∃ X₂ : ℕ, ∀ X : ℕ, X₂ ≤ X → ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
    ∀ a a' : ℕ → ℕ → ℕ, (∀ k₁ k₂, X ≤ a k₁ k₂ ∧ a' k₁ k₂ ≤ 2 * X) →
    ∀ R : ℕ → ℕ → ℝ[X], (∀ k₁ k₂, (R k₁ k₂).natDegree ≤ D) →
      ∀ (M : ℕ) [NeZero M] (g₁ g₂ : ZMod M → ℂ), (∀ x, ‖g₁ x‖ ≤ 1) → (∀ x, ‖g₂ x‖ ≤ 1) →
        ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K),
          ‖∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂), psi2 b P γ k₁ k₂ (R k₁ k₂) x *
            (dualFn r M g₁ ((k₁ * x : ℕ) : ZMod M) *
              starRingEnd ℂ (dualFn r M g₂ ((k₂ * x : ℕ) : ZMod M)))‖
          ≤ C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂)

/-- **`lem:dual-insert` (conclusion), as a `Prop`.**  Proposition `box` with `1`-bounded `U^r` dual
functions inserted, with a power saving (chosen before `P`) independent of `M`. -/
def DualBoxInput : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ d : ℕ, 1 ≤ d → ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) →
  ∀ D₀ r : ℕ, 2 ≤ r →
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ → ℝ, (∀ u, 0 < u → 0 < c₂ u) ∧
      ∀ P : ℤ[X], P.natDegree = d → 0 < P.leadingCoeff →
        DualSingle b P γ r u₀ c₁ D₀ ∧ ∀ u : ℝ, 0 < u → DualPair b P γ r u (c₂ u) D₀

/-! ### Step 1: cube box ⟹ dual box (the `r`-step elimination) -/

theorem dualSingle_of_cubeSingle (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u₀ c₁ : ℝ) (D : ℕ)
    (h : CubeSingle b P γ r u₀ c₁ D) : DualSingle b P γ r u₀ c₁ D := by
  obtain ⟨C₁, X₁, hC⟩ := h
  refine ⟨2 * max 1 C₁, X₁, fun X hX k hk hku a a' ha ha' R hR M _ g hg => ?_⟩
  have hpos : 0 ≤ 2 * max 1 C₁ * (X : ℝ) ^ (1 - c₁) := by
    have : (0 : ℝ) ≤ max 1 C₁ := le_trans zero_le_one (le_max_left _ _)
    positivity
  rcases le_or_gt a' a with haa | haa
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]
    exact hpos
  obtain ⟨J, hJ1, hJY, hbd⟩ := hC X hX k hk hku a a' ha haa ha' R hR
  have hel := elim_single r M g hg k (psi1 b P γ k R) a a' haa J hJ1 hJY
  have hn : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  refine le_of_pow_le_two_pow (2 ^ r) hn _ _ C₁ (norm_nonneg _) (by positivity) ?_
  refine hel.trans ?_
  exact mul_le_mul_of_nonneg_left hbd (by positivity)

theorem dualPair_of_cubePair (b : ℕ) (P : ℤ[X]) (γ : ℝ) (r : ℕ) (u c₂ : ℝ) (D : ℕ)
    (h : CubePair b P γ r u c₂ D) : DualPair b P γ r u c₂ D := by
  obtain ⟨C₂, X₂, hC⟩ := h
  refine ⟨2 * max 1 C₂, X₂, fun X hX K hKu hKX a a' haa R hR M _ g₁ g₂ hg₁ hg₂ => ?_⟩
  obtain ⟨J, hJ, hbd⟩ := hC X hX K hKu hKX a a' haa R hR
  set n := 2 ^ r with hn
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  set S : ℕ → ℕ → ℝ := fun k₁ k₂ =>
    ‖∑ x ∈ Ico (a k₁ k₂) (a' k₁ k₂), psi2 b P γ k₁ k₂ (R k₁ k₂) x *
      (dualFn r M g₁ ((k₁ * x : ℕ) : ZMod M) *
        starRingEnd ℂ (dualFn r M g₂ ((k₂ * x : ℕ) : ZMod M)))‖ with hSdef
  set T : ℕ → ℕ → ℝ := fun k₁ k₂ =>
    ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) ^ n *
      locCube r (win (psi2 b P γ k₁ k₂ (R k₁ k₂)) (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂))
        (a' k₁ k₂ - a k₁ k₂) (J k₁ k₂) with hTdef
  have hST : ∀ k₁ k₂, S k₁ k₂ ^ n ≤ (2 : ℝ) ^ n * T k₁ k₂ := by
    intro k₁ k₂
    rcases le_or_gt (a' k₁ k₂) (a k₁ k₂) with hle | hlt
    · have : S k₁ k₂ = 0 := by
        simp only [hSdef]; rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, norm_zero]
      rw [this, zero_pow (by omega)]
      have : 0 ≤ T k₁ k₂ := mul_nonneg (by positivity) (locCube_nonneg _ _ _ _)
      positivity
    · obtain ⟨hJ1, hJY⟩ := hJ k₁ k₂ hlt
      exact elim_pair r M g₁ g₂ hg₁ hg₂ k₁ k₂ _ _ _ hlt _ hJ1 hJY
  -- power mean over the `K × K` pairs
  set s := (Ico K (2 * K)) ×ˢ (Ico K (2 * K)) with hsdef
  have hsum_eq : ∀ f : ℕ → ℕ → ℝ, ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ Ico K (2 * K), f k₁ k₂
      = ∑ p ∈ s, f p.1 p.2 := fun f => by rw [hsdef, Finset.sum_product']
  have hcard : (s.card : ℝ) = (K : ℝ) ^ 2 := by
    rw [hsdef, Finset.card_product, Nat.card_Ico]
    have : 2 * K - K = K := by omega
    rw [this]; push_cast; ring
  have hS0 : ∀ p ∈ s, 0 ≤ S p.1 p.2 := fun p _ => norm_nonneg _
  have hjen : (∑ p ∈ s, S p.1 p.2) ^ n ≤ (s.card : ℝ) ^ (n - 1) * ∑ p ∈ s, S p.1 p.2 ^ n := by
    have := pow_sum_le_card_mul_sum_pow (s := s) (f := fun p => S p.1 p.2) hS0 (n - 1)
    rwa [Nat.sub_add_cancel hn1] at this
  have hsumT : ∑ p ∈ s, S p.1 p.2 ^ n ≤ (2 : ℝ) ^ n * (C₂ * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂)) ^ n) := by
    calc ∑ p ∈ s, S p.1 p.2 ^ n ≤ ∑ p ∈ s, (2 : ℝ) ^ n * T p.1 p.2 :=
          Finset.sum_le_sum fun p _ => hST p.1 p.2
      _ = (2 : ℝ) ^ n * ∑ p ∈ s, T p.1 p.2 := by rw [Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ n * (C₂ * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂)) ^ n) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← hsum_eq]; exact hbd
  rw [hsum_eq]
  set Stot := ∑ p ∈ s, S p.1 p.2 with hStotdef
  have hStot0 : 0 ≤ Stot := Finset.sum_nonneg hS0
  have hK0 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := by positivity
  have hX0 : (0 : ℝ) ≤ (X : ℝ) ^ (1 - c₂) := by positivity
  have hm1 : (1 : ℝ) ≤ max 1 C₂ := le_max_left _ _
  have hCm : C₂ ≤ (max 1 C₂) ^ n :=
    (le_max_right _ _).trans (by
      calc max 1 C₂ = (max 1 C₂) ^ 1 := (pow_one _).symm
        _ ≤ (max 1 C₂) ^ n := pow_le_pow_right₀ hm1 hn1)
  have key : Stot ^ n ≤ (2 * max 1 C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂)) ^ n := by
    refine hjen.trans ?_
    rw [hcard]
    have hKn : ((K : ℝ) ^ 2) ^ (n - 1) * (K : ℝ) ^ 2 = ((K : ℝ) ^ 2) ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn1]
    calc ((K : ℝ) ^ 2) ^ (n - 1) * ∑ p ∈ s, S p.1 p.2 ^ n
        ≤ ((K : ℝ) ^ 2) ^ (n - 1) * ((2 : ℝ) ^ n * (C₂ * (K : ℝ) ^ 2 * ((X : ℝ) ^ (1 - c₂)) ^ n)) :=
          mul_le_mul_of_nonneg_left hsumT (by positivity)
      _ = (2 : ℝ) ^ n * C₂ * (((K : ℝ) ^ 2) ^ (n - 1) * (K : ℝ) ^ 2) * ((X : ℝ) ^ (1 - c₂)) ^ n := by
          ring
      _ = (2 : ℝ) ^ n * C₂ * ((K : ℝ) ^ 2) ^ n * ((X : ℝ) ^ (1 - c₂)) ^ n := by rw [hKn]
      _ ≤ (2 : ℝ) ^ n * (max 1 C₂) ^ n * ((K : ℝ) ^ 2) ^ n * ((X : ℝ) ^ (1 - c₂)) ^ n := by
          gcongr
      _ = (2 * max 1 C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂)) ^ n := by
          rw [mul_pow, mul_pow, mul_pow]
  have hRpos : 0 ≤ 2 * max 1 C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂) := by positivity
  have := (pow_le_pow_iff_left₀ hStot0 hRpos (by omega)).1 key
  calc Stot ≤ 2 * max 1 C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂) := this
    _ = 2 * max 1 C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (1 - c₂) := rfl

/-- **Cube box ⟹ `lem:dual-insert`** (the dual-inserted Proposition `box`). -/
theorem dualBox_of_cubeBox (h : CubeBoxInput) : DualBoxInput := by
  intro b hb d hd γ hγ D₀ r hr
  obtain ⟨u₀, hu₀, c₁, hc₁, c₂, hc₂, hP⟩ := h b hb d hd γ hγ D₀ r hr
  refine ⟨u₀, hu₀, c₁, hc₁, c₂, hc₂, fun P hPd hPl => ?_⟩
  obtain ⟨hS, hPair⟩ := hP P hPd hPl
  exact ⟨dualSingle_of_cubeSingle b P γ r u₀ c₁ D₀ hS,
    fun u hu => dualPair_of_cubePair b P γ r u (c₂ u) D₀ (hPair u hu)⟩

end H4P.HL.UR.DC

#print axioms H4P.HL.UR.DC.dualSingle_of_cubeSingle
#print axioms H4P.HL.UR.DC.dualPair_of_cubePair
#print axioms H4P.HL.UR.DC.dualBox_of_cubeBox
