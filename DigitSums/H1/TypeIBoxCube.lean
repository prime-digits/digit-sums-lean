import Mathlib
import DigitSums.H1.TypeIWalsh

/-!
# Cartesian cyclic box norms: cube monotonicity and endpoint comparison

Final text `/tmp/final/P1.tex`, Section `sec:box`, ll. 358–368 (the Cartesian cyclic box norm
and its monotonicity in the orders) and the first paragraph of the proof of `lem:EC`
(ll. 2612–2620, the *endpoint comparison*).

We work on a finite abelian group `X` with a finite set of *directions* `D`. A direction `d`
carries a map `φ d : Ω → X` (here `Ω = X`): the two offsets of the cube in direction `d` are
`φ d (c.1)` and `φ d (c.2)` for an independent uniform pair `c ∈ X × X`. For a direction with a
uniform step in a coordinate group `G_b ⊆ X` one takes `φ d = π_b`, the projection onto `G_b`
(a group homomorphism): then the pair of offsets `(π_b c.1, π_b c.2)` is, after translating the
base, the pair `(0, π_b h)` with `h` uniform (`cubeAvgS_eq_steps`). A direction with an
*endpoint law* takes for `φ d` any map whose values lie in `G_b`.

`cubeAvgS S φ F` is the raw alternating cube average over the active directions `S`:
`𝔼_{a, x} ∏_{ω} C^{|ω|} F(x + ∑_{d ∈ S} φ_d(a_d^{ω_d}))`, the product over `ω : D → Bool`
supported in `S`.

Main results (all proved, standard axioms):
* `cubeAvgS_insert`: the splitting identity in one direction `d₀ ∉ S`,
  `cubeAvgS (insert d₀ S) = 𝔼_{a,x} |𝔼_y G_a(x + φ_{d₀} y)|²`, so the average is real and
  nonnegative;
* `norm_sq_cubeAvgS_le`: adding a direction raises the average (Gowers monotonicity, the
  Cauchy–Schwarz step of P1.tex l. 366–368);
* `cubeAvgS_endpoint` / `cubeAvgS_endpoint_all`: the endpoint comparison of the proof of
  `lem:EC` (P1.tex ll. 2612–2620);
* `boxAvg` / `boxNorm`: the paper's Cartesian cyclic box norm `‖F‖_{□(s)}` (P1.tex l. 361), and
  `boxNorm_le_boxNorm`: monotonicity in the orders.
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace DigitSums.H1.TypeI

/-! ## Small facts -/

lemma cjPow_succ (n : ℕ) (z : ℂ) : cjPow (n + 1) z = conj (cjPow n z) := by
  unfold cjPow
  by_cases h : Even n
  · have : ¬ Even (n + 1) := Nat.not_even_iff_odd.2 h.add_one
    simp [h, this]
  · have : Even (n + 1) := (Nat.not_even_iff_odd.1 h).add_one
    simp [h, this]

lemma cjPow_mul (n : ℕ) (z w : ℂ) : cjPow n (z * w) = cjPow n z * cjPow n w := by
  unfold cjPow; split_ifs <;> simp

lemma norm_cjPow (n : ℕ) (z : ℂ) : ‖cjPow n z‖ = ‖z‖ := by
  unfold cjPow; split_ifs <;> simp

lemma conj_expect {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    conj (𝔼 i, f i) = 𝔼 i, conj (f i) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, map_div₀, map_sum]
  simp

lemma nexp_le {ι : Type*} {s : Finset ι} {f : ι → ℂ} : ‖𝔼 i ∈ s, f i‖ ≤ 𝔼 i ∈ s, ‖f i‖ :=
  RCLike.norm_expect_le (K := ℂ)

/-- Jensen for a real average: `(𝔼 f)² ≤ 𝔼 f²`. -/
lemma sq_expect_le {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (𝔼 i, f i) ^ 2 ≤ 𝔼 i, f i ^ 2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq (univ : Finset ι) f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Fintype.expect_const] at h
  simpa using h

/-- Translation invariance of a uniform average on a group. -/
lemma expect_add_right {X : Type*} [AddCommGroup X] [Fintype X] (g : X → ℂ) (t : X) :
    𝔼 x, g (x + t) = 𝔼 x, g x :=
  Fintype.expect_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

lemma expect_add_right_real {X : Type*} [AddCommGroup X] [Fintype X] (g : X → ℝ) (t : X) :
    𝔼 x, g (x + t) = 𝔼 x, g x :=
  Fintype.expect_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

/-- `𝔼_{(y,y')} g(y) conj g(y') = |𝔼 g|²`. -/
lemma expect_pair_conj {Y : Type*} [Fintype Y] (g : Y → ℂ) :
    𝔼 c : Y × Y, g c.1 * conj (g c.2) = ((‖𝔼 y, g y‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Finset.univ_product_univ, Finset.expect_product' univ univ
    (fun y y' => g y * conj (g y'))]
  simp_rw [← Finset.mul_expect]
  rw [← Finset.expect_mul, ← conj_expect, Complex.mul_conj, Complex.normSq_eq_norm_sq]

section Cube

variable {X : Type*} [AddCommGroup X] [Fintype X] {D : Type*} [Fintype D] [DecidableEq D]

/-- Endpoint selector: `esel c false = c.1`, `esel c true = c.2`. -/
def esel (c : X × X) (b : Bool) : X := if b then c.2 else c.1

/-- Number of `true` coordinates of a vertex `ω`. -/
def bwt (ω : D → Bool) : ℕ := (univ.filter fun d => ω d = true).card

/-- The vertices supported in the active directions `S`. -/
def cubeSet (S : Finset D) : Finset (D → Bool) :=
  univ.filter fun ω => ∀ d, ω d = true → d ∈ S

/-- The alternating cube product `∏_ω C^{|ω|} F(x + ∑_{d ∈ S} φ_d(a_d^{ω_d}))`. -/
def cubeProdS (S : Finset D) (φ : D → X → X) (F : X → ℂ) (a : D → X × X) (x : X) : ℂ :=
  ∏ ω ∈ cubeSet S, cjPow (bwt ω) (F (x + ∑ d ∈ S, φ d (esel (a d) (ω d))))

/-- The raw cube average with independent uniform base `x` and endpoint pairs `a`. -/
def cubeAvgS (S : Finset D) (φ : D → X → X) (F : X → ℂ) : ℂ :=
  𝔼 a : D → X × X, 𝔼 x : X, cubeProdS S φ F a x

lemma cubeProdS_congr {S : Finset D} {φ ψ : D → X → X} (hφ : ∀ d ∈ S, φ d = ψ d) (F : X → ℂ)
    {a a' : D → X × X} (ha : ∀ d ∈ S, a d = a' d) (x : X) :
    cubeProdS S φ F a x = cubeProdS S ψ F a' x := by
  unfold cubeProdS
  refine Finset.prod_congr rfl fun ω _ => ?_
  congr 3
  exact Finset.sum_congr rfl fun d hd => by rw [hφ d hd, ha d hd]

lemma bwt_update_true {ω : D → Bool} {d₀ : D} (h : ω d₀ = false) :
    bwt (Function.update ω d₀ true) = bwt ω + 1 := by
  unfold bwt
  have : (univ.filter fun d => Function.update ω d₀ true d = true) =
      insert d₀ (univ.filter fun d => ω d = true) := by
    ext d
    by_cases hd : d = d₀
    · subst hd; simp
    · simp [hd]
  rw [this, Finset.card_insert_of_notMem (by simp [h])]

/-- Splitting the cube product in a new direction `d₀ ∉ S`. -/
lemma cubeProdS_insert {S : Finset D} {d₀ : D} (hd₀ : d₀ ∉ S) (φ : D → X → X) (F : X → ℂ)
    (a : D → X × X) (x : X) :
    cubeProdS (insert d₀ S) φ F a x =
      cubeProdS S φ F a (x + φ d₀ (a d₀).1) * conj (cubeProdS S φ F a (x + φ d₀ (a d₀).2)) := by
  unfold cubeProdS
  rw [← Finset.prod_filter_mul_prod_filter_not (cubeSet (insert d₀ S)) (fun ω => ω d₀ = true),
    mul_comm]
  congr 1
  · -- the face `ω d₀ = false` is the `S`-cube
    have hset : (cubeSet (insert d₀ S)).filter (fun ω => ¬ ω d₀ = true) = cubeSet S := by
      ext ω
      simp only [cubeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩ d hd
        rcases h1 d hd with h | h
        · subst h; exact absurd hd h2
        · exact h
      · intro h
        refine ⟨fun d hd => Or.inr (h d hd), fun h' => hd₀ (h d₀ h')⟩
    rw [hset]
    refine Finset.prod_congr rfl fun ω hω => ?_
    have hω0 : ω d₀ = false := by
      simp only [cubeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      by_contra h; exact hd₀ (hω d₀ (by simpa using h))
    rw [Finset.sum_insert hd₀, hω0, add_assoc]
    rfl
  · -- the face `ω d₀ = true` is the image of the `S`-cube under `update · d₀ true`
    rw [map_prod]
    symm
    refine Finset.prod_nbij' (fun ω => Function.update ω d₀ true)
      (fun ω => Function.update ω d₀ false) ?_ ?_ ?_ ?_ ?_
    · intro ω hω
      simp only [cubeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hω ⊢
      refine ⟨fun d hd => ?_, by simp⟩
      by_cases h : d = d₀
      · exact Or.inl h
      · rw [Function.update_of_ne h] at hd; exact Or.inr (hω d hd)
    · intro ω hω
      simp only [cubeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hω ⊢
      intro d hd
      by_cases h : d = d₀
      · subst h; simp at hd
      · rw [Function.update_of_ne h] at hd
        rcases hω.1 d hd with h' | h'
        · exact absurd h' h
        · exact h'
    · intro ω hω
      have hω0 : ω d₀ = false := by
        simp only [cubeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        by_contra h; exact hd₀ (hω d₀ (by simpa using h))
      funext d
      by_cases h : d = d₀
      · subst h; simp [hω0]
      · simp [h]
    · intro ω hω
      simp only [Finset.mem_filter] at hω
      funext d
      by_cases h : d = d₀
      · subst h; simp [hω.2]
      · simp [h]
    · intro ω hω
      have hω0 : ω d₀ = false := by
        simp only [cubeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        by_contra h; exact hd₀ (hω d₀ (by simpa using h))
      rw [bwt_update_true hω0, cjPow_succ, Finset.sum_insert hd₀]
      simp only [Function.update_self]
      congr 3
      rw [add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun d hd => ?_
      have : d ≠ d₀ := fun h => hd₀ (h ▸ hd)
      rw [Function.update_of_ne this]

/-- Averaging over a configuration `a` equals averaging over `a` with an independently
resampled coordinate `d₀`. -/
lemma expect_update {Y : Type*} [Fintype Y] [Nonempty Y] (d₀ : D) (f : (D → Y) → ℂ) :
    𝔼 a : D → Y, f a = 𝔼 a : D → Y, 𝔼 c : Y, f (Function.update a d₀ c) := by
  let e : (D → Y) × Y ≃ (D → Y) × Y :=
    { toFun := fun p => (Function.update p.1 d₀ p.2, p.1 d₀)
      invFun := fun p => (Function.update p.1 d₀ p.2, p.1 d₀)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 : 𝔼 a : D → Y, 𝔼 c : Y, f (Function.update a d₀ c) =
      𝔼 p : (D → Y) × Y, f (Function.update p.1 d₀ p.2) := by
    rw [← Finset.univ_product_univ]
    exact (Finset.expect_product' univ univ (fun a c => f (Function.update a d₀ c))).symm
  have h2 : 𝔼 p : (D → Y) × Y, f (Function.update p.1 d₀ p.2) = 𝔼 p : (D → Y) × Y, f p.1 :=
    Fintype.expect_equiv e _ _ (fun _ => rfl)
  have h3 : 𝔼 p : (D → Y) × Y, f p.1 = 𝔼 a, f a := by
    rw [← Finset.univ_product_univ, Finset.expect_product' univ univ (fun a (_ : Y) => f a)]
    exact Finset.expect_congr rfl fun a _ => Fintype.expect_const _
  rw [h1, h2, h3]

/-- **Splitting identity.** For a new direction `d₀ ∉ S`,
`cubeAvgS (insert d₀ S) φ F = 𝔼_{a,x} |𝔼_y G_a(x + φ_{d₀} y)|²` with `G_a = cubeProdS S φ F a`.
In particular the cube average is real and nonnegative. -/
lemma cubeAvgS_insert {S : Finset D} {d₀ : D} (hd₀ : d₀ ∉ S) (φ : D → X → X) (F : X → ℂ) :
    cubeAvgS (insert d₀ S) φ F =
      ((𝔼 a : D → X × X, 𝔼 x : X, ‖𝔼 y : X, cubeProdS S φ F a (x + φ d₀ y)‖ ^ 2 : ℝ) : ℂ) := by
  unfold cubeAvgS
  have hG : ∀ (a : D → X × X) c x,
      cubeProdS S φ F (Function.update a d₀ c) x = cubeProdS S φ F a x :=
    fun a c x => cubeProdS_congr (fun _ _ => rfl) F
      (fun d hd => Function.update_of_ne (fun h : d = d₀ => hd₀ (h ▸ hd)) _ _) x
  rw [expect_update d₀, Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun a _ => ?_
  rw [Complex.ofReal_expect]
  have h1 : ∀ c : X × X, 𝔼 x : X, cubeProdS (insert d₀ S) φ F (Function.update a d₀ c) x =
      𝔼 x : X, cubeProdS S φ F a (x + φ d₀ c.1) * conj (cubeProdS S φ F a (x + φ d₀ c.2)) := by
    intro c
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [cubeProdS_insert hd₀, hG, hG, Function.update_self]
  rw [Finset.expect_congr rfl fun c _ => h1 c, Finset.expect_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  exact expect_pair_conj (fun y => cubeProdS S φ F a (x + φ d₀ y))

lemma cubeAvgS_insert_re {S : Finset D} {d₀ : D} (hd₀ : d₀ ∉ S) (φ : D → X → X) (F : X → ℂ) :
    (cubeAvgS (insert d₀ S) φ F).re =
      𝔼 a : D → X × X, 𝔼 x : X, ‖𝔼 y : X, cubeProdS S φ F a (x + φ d₀ y)‖ ^ 2 := by
  rw [cubeAvgS_insert hd₀, Complex.ofReal_re]

lemma cubeAvgS_insert_nonneg {S : Finset D} {d₀ : D} (hd₀ : d₀ ∉ S) (φ : D → X → X)
    (F : X → ℂ) : 0 ≤ (cubeAvgS (insert d₀ S) φ F).re := by
  rw [cubeAvgS_insert_re hd₀]
  exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by positivity

lemma cubeAvgS_insert_eq_re {S : Finset D} {d₀ : D} (hd₀ : d₀ ∉ S) (φ : D → X → X)
    (F : X → ℂ) : cubeAvgS (insert d₀ S) φ F = ((cubeAvgS (insert d₀ S) φ F).re : ℂ) := by
  rw [cubeAvgS_insert_re hd₀, cubeAvgS_insert hd₀]

/-- **Cube monotonicity** (P1.tex ll. 366–368): adding a direction `d₀ ∉ S` (any map `φ d₀`)
raises the cube average: `|cubeAvgS S|² ≤ cubeAvgS (insert d₀ S)`. -/
lemma norm_sq_cubeAvgS_le {S : Finset D} {d₀ : D} (hd₀ : d₀ ∉ S) (φ : D → X → X)
    (F : X → ℂ) : ‖cubeAvgS S φ F‖ ^ 2 ≤ (cubeAvgS (insert d₀ S) φ F).re := by
  rw [cubeAvgS_insert_re hd₀]
  have hX : Nonempty X := ⟨0⟩
  have h1 : cubeAvgS S φ F = 𝔼 a : D → X × X, 𝔼 x : X, 𝔼 y : X,
      cubeProdS S φ F a (x + φ d₀ y) := by
    unfold cubeAvgS
    refine Finset.expect_congr rfl fun a _ => ?_
    rw [Finset.expect_comm]
    simp_rw [expect_add_right (cubeProdS S φ F a)]
    simp
  rw [h1]
  set G := cubeProdS S φ F
  calc ‖𝔼 a : D → X × X, 𝔼 x : X, 𝔼 y : X, G a (x + φ d₀ y)‖ ^ 2
      ≤ (𝔼 a : D → X × X, 𝔼 x : X, ‖𝔼 y : X, G a (x + φ d₀ y)‖) ^ 2 := by
        gcongr
        refine nexp_le.trans (Finset.expect_le_expect fun a _ => nexp_le)
    _ ≤ 𝔼 a : D → X × X, (𝔼 x : X, ‖𝔼 y : X, G a (x + φ d₀ y)‖) ^ 2 := sq_expect_le _
    _ ≤ 𝔼 a : D → X × X, 𝔼 x : X, ‖𝔼 y : X, G a (x + φ d₀ y)‖ ^ 2 :=
        Finset.expect_le_expect fun a _ => sq_expect_le _

/-- **Endpoint comparison** (P1.tex ll. 2612–2620), one direction. If the direction `d₀ ∉ S`
has uniform offsets in the subgroup `range π` (`φ d₀ = π`), replacing them by two independent
draws `ψ d₀ y`, `ψ d₀ y'` from a law on `range π` can only increase the raw average. -/
lemma cubeAvgS_endpoint {S : Finset D} {d₀ : D} (hd₀ : d₀ ∉ S) {φ ψ : D → X → X}
    (π : X →+ X) (hφ : φ d₀ = π) (hψ : ∀ y, ∃ h, ψ d₀ y = π h) (hS : ∀ d ∈ S, φ d = ψ d)
    (F : X → ℂ) : (cubeAvgS (insert d₀ S) φ F).re ≤ (cubeAvgS (insert d₀ S) ψ F).re := by
  rw [cubeAvgS_insert_re hd₀, cubeAvgS_insert_re hd₀]
  have hX : Nonempty X := ⟨0⟩
  refine Finset.expect_le_expect fun a _ => ?_
  set G := cubeProdS S ψ F a
  have hG : cubeProdS S φ F a = G := funext fun x => cubeProdS_congr hS F (fun _ _ => rfl) x
  rw [hG, hφ]
  -- `𝔼_h G(x + π h) = 𝔼_h 𝔼_y G(x + π h + ψ y)`
  have h1 : ∀ x, 𝔼 h : X, G (x + π h) = 𝔼 h : X, 𝔼 y : X, G (x + π h + ψ d₀ y) := by
    intro x
    rw [Finset.expect_comm]
    symm
    calc 𝔼 y : X, 𝔼 h : X, G (x + π h + ψ d₀ y) = 𝔼 _y : X, 𝔼 h : X, G (x + π h) := by
          refine Finset.expect_congr rfl fun y _ => ?_
          obtain ⟨k, hk⟩ := hψ y
          rw [hk]
          have := Fintype.expect_equiv (Equiv.addRight k) (fun h => G (x + π h + π k))
            (fun h => G (x + π h)) (fun h => by simp [add_assoc])
          exact this
      _ = 𝔼 h : X, G (x + π h) := by simp
  have h2 : ∀ x, ‖𝔼 h : X, G (x + π h)‖ ^ 2 ≤ 𝔼 h : X, ‖𝔼 y : X, G (x + π h + ψ d₀ y)‖ ^ 2 := by
    intro x
    rw [h1 x]
    calc ‖𝔼 h : X, 𝔼 y : X, G (x + π h + ψ d₀ y)‖ ^ 2
        ≤ (𝔼 h : X, ‖𝔼 y : X, G (x + π h + ψ d₀ y)‖) ^ 2 := by gcongr; exact nexp_le
      _ ≤ _ := sq_expect_le _
  calc 𝔼 x : X, ‖𝔼 h : X, G (x + π h)‖ ^ 2
      ≤ 𝔼 x : X, 𝔼 h : X, ‖𝔼 y : X, G (x + π h + ψ d₀ y)‖ ^ 2 :=
        Finset.expect_le_expect fun x _ => h2 x
    _ = 𝔼 h : X, 𝔼 x : X, ‖𝔼 y : X, G (x + π h + ψ d₀ y)‖ ^ 2 := Finset.expect_comm _ _ _
    _ = 𝔼 _h : X, 𝔼 x : X, ‖𝔼 y : X, G (x + ψ d₀ y)‖ ^ 2 := by
        refine Finset.expect_congr rfl fun h _ => ?_
        exact expect_add_right_real (fun x => ‖𝔼 y : X, G (x + ψ d₀ y)‖ ^ 2) (π h)
    _ = 𝔼 x : X, ‖𝔼 y : X, G (x + ψ d₀ y)‖ ^ 2 := by simp

/-- **Endpoint comparison, all directions.** If every direction `d` has uniform offsets in
`range (π d)` (`φ d = π d`), replacing them in every direction by endpoint laws `ψ d` supported
in `range (π d)` can only increase the full cube average (P1.tex ll. 2612–2620, "iterating over
directions yields the claim"). -/
lemma cubeAvgS_endpoint_all {φ ψ : D → X → X} (π : D → X →+ X) (hφ : ∀ d, φ d = π d)
    (hψ : ∀ d y, ∃ h, ψ d y = π d h) (F : X → ℂ) :
    (cubeAvgS univ φ F).re ≤ (cubeAvgS univ ψ F).re := by
  set χ : Finset D → D → X → X := fun T d => if d ∈ T then ψ d else φ d
  have hstep : ∀ T : Finset D, ∀ d ∉ T,
      (cubeAvgS univ (χ T) F).re ≤ (cubeAvgS univ (χ (insert d T)) F).re := by
    intro T d hdT
    have hu : (univ : Finset D) = insert d (univ.erase d) := (Finset.insert_erase (mem_univ d)).symm
    rw [hu]
    refine cubeAvgS_endpoint (Finset.notMem_erase d univ) (π d) (by simp [χ, hdT, hφ d])
      (fun y => by simpa [χ] using hψ d y) (fun d' hd' => ?_) F
    have : d' ≠ d := Finset.ne_of_mem_erase hd'
    simp [χ, this]
  have hT : ∀ T : Finset D, (cubeAvgS univ φ F).re ≤ (cubeAvgS univ (χ T) F).re := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [χ]
    | insert d T hdT ih => exact ih.trans (hstep T d hdT)
  have := hT univ
  simpa [χ] using this

lemma norm_cubeProdS_le {S : Finset D} (φ : D → X → X) {F : X → ℂ} (hF : ∀ x, ‖F x‖ ≤ 1)
    (a : D → X × X) (x : X) : ‖cubeProdS S φ F a x‖ ≤ 1 := by
  unfold cubeProdS
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => by rw [norm_cjPow]; exact hF _

lemma norm_cubeAvgS_le {S : Finset D} (φ : D → X → X) {F : X → ℂ} (hF : ∀ x, ‖F x‖ ≤ 1) :
    ‖cubeAvgS S φ F‖ ≤ 1 := by
  unfold cubeAvgS
  have hX : Nonempty X := ⟨0⟩
  refine nexp_le.trans ?_
  refine (Finset.expect_le_expect (g := fun _ => (1 : ℝ)) fun a _ => ?_).trans (by simp)
  refine nexp_le.trans ?_
  refine (Finset.expect_le_expect (g := fun _ => (1 : ℝ)) fun x _ => ?_).trans (by simp)
  exact norm_cubeProdS_le φ hF a x

end Cube

end DigitSums.H1.TypeI
