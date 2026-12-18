import Mathlib

/-!
# Node R9.0 (Duet E seat R9b): Gowers box norms with multiset offsets — CSG, monotonicity,
# triangle inequality

Source: T. Tao, T. Ziegler, *Polynomial patterns in the primes*, Forum Math. Pi 6 (2018),
arXiv 1603.07817 (`notes/duet/inputs-h4-paper/cited-sources/TaoZiegler-1603.07817.tex`), §1
"Notation", the Gowers box norms (l.273–290 of that tex): for multisets
`Q_1,…,Q_d` in an abelian group and `f` on it,
`‖f‖^{2^d}_{□^d_{Q_1,…,Q_d}} = E_x E_{h_1∈Q_1-Q_1} ⋯ E_{h_d∈Q_d-Q_d} ∏_{ω∈{0,1}^d} C^{|ω|} f(x + ω·h)`,
where `Q_i - Q_i` is the multiset of differences `q - q'` (`q, q' ∈ Q_i` independent), together
with the Cauchy–Schwarz–Gowers inequality (TZ (csg), citing Green–Tao *Linear equations in
primes*, Lemma B.2), the monotonicity `‖f‖_{□^{d-1}} ≤ ‖f‖_{□^d}` (TZ (mono)) and the triangle
inequality, which TZ state without proof as standard consequences (l.283–290). TZ work with
real `f`; the complex version (with conjugations) is proved here and specialised to real `f`.

This is a **standard result proved here, not an Input**: nothing published is assumed.
Checked first: Mathlib (rev of the H4 project) has no Gowers or box norms (`grep Gowers` empty);
the H4 tree has `DigitSums/H4/GowersDefs.lean`/`GowersCS.lean` (ordinary Gowers norms on
`ZMod L`, steps over the whole group — not box norms with multiset steps); the H1 project has
`TypeIBoxCube.lean` (cube averages with active directions and monotonicity, no CSG, not
importable into H4). This file generalises H1's set-up (cube products with active directions
`S`, offsets indexed by a finite type) to **families** of functions, which is what CSG needs.

## Set-up
* `G` a finite abelian group (e.g. `ZMod N`); `D` a finite set of directions; `S ⊆ D` the active
  directions; a multiset `Q_d` is a map `e d : Ω → G` from a finite nonempty index type `Ω`
  (repetitions allowed; multisets of different sizes are realised on a common `Ω` by
  composing with surjections of equal fibre size, e.g. `Ω = ∏ Ω_d`).
* A vertex is `ω : D → Bool`, supported in `S` (`cubeSet S`); `a : D → Ω × Ω` picks the two
  endpoints `e d (a d).1, e d (a d).2` in each direction.
* `boxInner S e F = E_{a} E_{x} ∏_{ω} C^{|ω|} F_ω(x + ∑_{d∈S} e_d(a_d^{ω_d}))` — the Gowers inner
  product of a family `(F_ω)`; `boxPow S e f = |boxInner S e (f,…,f)|` is TZ's
  `‖f‖^{2^{|S|}}_{□}` (`boxInner_eq_diff`: the two forms agree; `boxInner_const_eq_boxPow`: the
  inner product is real and `≥ 0` for `S ≠ ∅`), and `boxNorm = boxPow^{1/2^{|S|}}`.
* Real-valued functions: `boxInner_ofReal` (no conjugations), `boxNormR`.

## Main results
* `csg_pow`, `csg`: **Cauchy–Schwarz–Gowers** `|⟨(F_ω)_ω⟩| ≤ ∏_ω ‖F_ω‖_{□}`.
* `boxNorm_mono`: **monotonicity** in the dimension: `‖f‖_{□_S} ≤ ‖f‖_{□_{S ∪ {d₀}}}`.
* `boxNorm_add_le`, `boxNormR_add_le`: **triangle inequality**.

Status: compiled by seat r9 on 18 Dec (rc=0, no `sorry`; see `/home/claude/gate/ol-r9`).
against the Mathlib API used by the compiled H1 file `TypeIBoxCube.lean` (same Mathlib rev).
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace H4P.HL.E.R9.Box

/-! ## Small facts -/

/-- `C^n z`: `z` for even `n`, `conj z` for odd `n`. -/
def cj (n : ℕ) (z : ℂ) : ℂ := if Even n then z else conj z

lemma cj_zero (z : ℂ) : cj 0 z = z := by simp [cj]

lemma cj_succ (n : ℕ) (z : ℂ) : cj (n + 1) z = conj (cj n z) := by
  unfold cj
  by_cases h : Even n
  · have : ¬ Even (n + 1) := Nat.not_even_iff_odd.2 h.add_one
    simp [h, this]
  · have : Even (n + 1) := (Nat.not_even_iff_odd.1 h).add_one
    simp [h, this]

lemma norm_cj (n : ℕ) (z : ℂ) : ‖cj n z‖ = ‖z‖ := by
  unfold cj; split_ifs <;> simp

lemma cj_ofReal (n : ℕ) (r : ℝ) : cj n (r : ℂ) = r := by
  unfold cj; split_ifs <;> simp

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

/-- `𝔼_{(y,y')} u(y) conj v(y') = (𝔼 u) conj(𝔼 v)`. -/
lemma expect_pair_mul_conj {Y : Type*} [Fintype Y] (u v : Y → ℂ) :
    𝔼 c : Y × Y, u c.1 * conj (v c.2) = (𝔼 y, u y) * conj (𝔼 y, v y) := by
  rw [← Finset.univ_product_univ, Finset.expect_product' univ univ
    (fun y y' => u y * conj (v y'))]
  simp_rw [← Finset.mul_expect]
  rw [← Finset.expect_mul, ← conj_expect]

/-- A double average is an average over the product. -/
lemma expect_expect_eq {A B M : Type*} [Fintype A] [Fintype B] [AddCommMonoid M]
    [Module ℚ≥0 M] (f : A → B → M) :
    𝔼 a, 𝔼 b, f a b = 𝔼 p : A × B, f p.1 p.2 := by
  rw [← Finset.univ_product_univ, Finset.expect_product' univ univ f]

/-- Cauchy–Schwarz for averages: `|𝔼 P conj Q|² ≤ 𝔼|P|² 𝔼|Q|²`. -/
lemma norm_sq_expect_mul_conj_le {ι : Type*} [Fintype ι] (P Q : ι → ℂ) :
    ‖𝔼 i, P i * conj (Q i)‖ ^ 2 ≤ (𝔼 i, ‖P i‖ ^ 2) * (𝔼 i, ‖Q i‖ ^ 2) := by
  have h1 : ‖𝔼 i, P i * conj (Q i)‖ ≤ 𝔼 i, ‖P i‖ * ‖Q i‖ := by
    refine nexp_le.trans (le_of_eq ?_)
    exact Finset.expect_congr rfl fun i _ => by rw [norm_mul, Complex.norm_conj]
  have h2 := Finset.expect_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun i => ‖P i‖)
    (fun i => ‖Q i‖)
  calc ‖𝔼 i, P i * conj (Q i)‖ ^ 2 ≤ (𝔼 i, ‖P i‖ * ‖Q i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

/-- Cauchy–Schwarz for double averages. -/
lemma cs_expect2 {A B : Type*} [Fintype A] [Fintype B] (P Q : A → B → ℂ) :
    ‖𝔼 a, 𝔼 b, P a b * conj (Q a b)‖ ^ 2 ≤
      (𝔼 a, 𝔼 b, ‖P a b‖ ^ 2) * (𝔼 a, 𝔼 b, ‖Q a b‖ ^ 2) := by
  calc ‖𝔼 a, 𝔼 b, P a b * conj (Q a b)‖ ^ 2
      = ‖𝔼 p : A × B, P p.1 p.2 * conj (Q p.1 p.2)‖ ^ 2 := by rw [expect_expect_eq]
    _ ≤ (𝔼 p : A × B, ‖P p.1 p.2‖ ^ 2) * (𝔼 p : A × B, ‖Q p.1 p.2‖ ^ 2) :=
        norm_sq_expect_mul_conj_le _ _
    _ = _ := by rw [expect_expect_eq, expect_expect_eq]

section Cube

variable {G : Type*} [AddCommGroup G] [Fintype G] {Ω : Type*} [Fintype Ω]
  {D : Type*} [Fintype D] [DecidableEq D]

/-! ## Cubes -/

/-- Endpoint selector: `esel c false = c.1`, `esel c true = c.2`. -/
def esel (c : Ω × Ω) (b : Bool) : Ω := if b then c.2 else c.1

/-- Number of `true` coordinates of a vertex `ω`. -/
def bwt (ω : D → Bool) : ℕ := (univ.filter fun d => ω d = true).card

/-- The vertices supported in the active directions `S`. -/
def cubeSet (S : Finset D) : Finset (D → Bool) :=
  univ.filter fun ω => ∀ d, ω d = true → d ∈ S

/-- Freezing coordinate `d₀` of the vertex index of a family at `b`. -/
def Dz (d₀ : D) (b : Bool) (F : (D → Bool) → G → ℂ) : (D → Bool) → G → ℂ :=
  fun ω => F (Function.update ω d₀ b)

/-- The cube product `∏_ω C^{|ω|} F_ω(x + ∑_{d ∈ S} e_d(a_d^{ω_d}))`. -/
def cubeProd (S : Finset D) (e : D → Ω → G) (F : (D → Bool) → G → ℂ) (a : D → Ω × Ω)
    (x : G) : ℂ :=
  ∏ ω ∈ cubeSet S, cj (bwt ω) (F ω (x + ∑ d ∈ S, e d (esel (a d) (ω d))))

/-- **The Gowers box inner product** of a family `(F_ω)` with steps from the multisets
`Q_d = e_d(Ω)`: `E_{a} E_{x} ∏_ω C^{|ω|} F_ω(x + ∑_{d∈S} e_d(a_d^{ω_d}))`. -/
def boxInner (S : Finset D) (e : D → Ω → G) (F : (D → Bool) → G → ℂ) : ℂ :=
  𝔼 a : D → Ω × Ω, 𝔼 x : G, cubeProd S e F a x

/-- `‖f‖^{2^{|S|}}_{□_S}` (TZ §1, l.276). -/
def boxPow (S : Finset D) (e : D → Ω → G) (f : G → ℂ) : ℝ := ‖boxInner S e (fun _ => f)‖

/-- **The Gowers box norm** `‖f‖_{□_S} = (boxPow)^{1/2^{|S|}}`. -/
def boxNorm (S : Finset D) (e : D → Ω → G) (f : G → ℂ) : ℝ :=
  boxPow S e f ^ (((2 ^ S.card : ℕ) : ℝ)⁻¹)

/-- The box norm of a real-valued function. -/
def boxNormR (S : Finset D) (e : D → Ω → G) (f : G → ℝ) : ℝ :=
  boxNorm S e (fun y => (f y : ℂ))

lemma boxPow_nonneg (S : Finset D) (e : D → Ω → G) (f : G → ℂ) : 0 ≤ boxPow S e f :=
  norm_nonneg _

lemma boxNorm_nonneg (S : Finset D) (e : D → Ω → G) (f : G → ℂ) : 0 ≤ boxNorm S e f :=
  Real.rpow_nonneg (boxPow_nonneg S e f) _

lemma boxNorm_pow (S : Finset D) (e : D → Ω → G) (f : G → ℂ) :
    boxNorm S e f ^ (2 ^ S.card) = boxPow S e f := by
  unfold boxNorm
  exact Real.rpow_inv_natCast_pow (boxPow_nonneg S e f) (by positivity)

lemma mem_cubeSet {S : Finset D} {ω : D → Bool} :
    ω ∈ cubeSet S ↔ ∀ d, ω d = true → d ∈ S := by
  simp [cubeSet]

lemma cubeSet_false {S : Finset D} {ω : D → Bool} (hω : ω ∈ cubeSet S) {d : D} (hd : d ∉ S) :
    ω d = false := by
  rw [mem_cubeSet] at hω
  by_contra h
  exact hd (hω d (by simpa using h))

lemma cubeSet_empty : cubeSet (∅ : Finset D) = {fun _ => false} := by
  ext ω
  rw [mem_cubeSet, mem_singleton]
  constructor
  · intro h
    funext d
    cases hω : ω d
    · rfl
    · exact absurd (h d hω) (by simp)
  · rintro rfl d hd
    simp at hd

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

lemma cubeSet_filter_not {T : Finset D} {d₀ : D} (hd₀ : d₀ ∉ T) :
    (cubeSet (insert d₀ T)).filter (fun ω => ¬ ω d₀ = true) = cubeSet T := by
  ext ω
  simp only [cubeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩ d hd
    rcases h1 d hd with h | h
    · subst h; exact absurd hd h2
    · exact h
  · intro h
    exact ⟨fun d hd => Or.inr (h d hd), fun h' => hd₀ (h d₀ h')⟩

lemma prod_cubeSet_filter {M : Type*} [CommMonoid M] {T : Finset D} {d₀ : D} (hd₀ : d₀ ∉ T)
    (φ : (D → Bool) → M) :
    ∏ ω ∈ (cubeSet (insert d₀ T)).filter (fun ω => ω d₀ = true), φ ω =
      ∏ ω ∈ cubeSet T, φ (Function.update ω d₀ true) := by
  symm
  refine Finset.prod_nbij' (fun ω => Function.update ω d₀ true)
    (fun ω => Function.update ω d₀ false) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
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
    have hω0 : ω d₀ = false := cubeSet_false hω hd₀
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

/-- Splitting a product over the vertices of `insert d₀ T` into the two faces. -/
lemma prod_cubeSet_insert {M : Type*} [CommMonoid M] {T : Finset D} {d₀ : D} (hd₀ : d₀ ∉ T)
    (φ : (D → Bool) → M) :
    ∏ σ ∈ cubeSet (insert d₀ T), φ σ =
      (∏ σ ∈ cubeSet T, φ σ) * ∏ σ ∈ cubeSet T, φ (Function.update σ d₀ true) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (cubeSet (insert d₀ T)) (fun ω => ω d₀ = true),
    mul_comm, cubeSet_filter_not hd₀, prod_cubeSet_filter hd₀]

lemma card_cubeSet (S : Finset D) : (cubeSet S).card = 2 ^ S.card := by
  rw [← card_powerset]
  refine card_nbij' (fun ω => univ.filter fun d => ω d = true) (fun T d => decide (d ∈ T))
    ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [Finset.mem_coe, mem_cubeSet, mem_powerset] at hω ⊢
    intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd
    exact hω d hd
  · intro T hT
    simp only [Finset.mem_coe, mem_cubeSet, mem_powerset] at hT ⊢
    intro d hd
    exact hT (by simpa using hd)
  · intro ω _
    funext d
    simp
  · intro T _
    ext d
    simp

/-- The zero vertex. -/
def zv : D → Bool := fun _ => false

lemma zv_mem (S : Finset D) : (zv : D → Bool) ∈ cubeSet S := by
  rw [mem_cubeSet]
  intro d hd
  simp [zv] at hd

lemma bwt_zv : bwt (zv : D → Bool) = 0 := by simp [bwt, zv]

/-! ## The splitting identity -/

lemma cubeProd_congr {S : Finset D} (e : D → Ω → G) {F F' : (D → Bool) → G → ℂ}
    (hF : ∀ ω ∈ cubeSet S, F ω = F' ω) {a a' : D → Ω × Ω} (ha : ∀ d ∈ S, a d = a' d)
    (x : G) : cubeProd S e F a x = cubeProd S e F' a' x := by
  unfold cubeProd
  refine Finset.prod_congr rfl fun ω hω => ?_
  have hs : ∑ d ∈ S, e d (esel (a d) (ω d)) = ∑ d ∈ S, e d (esel (a' d) (ω d)) :=
    Finset.sum_congr rfl fun d hd => by rw [ha d hd]
  rw [hF ω hω, hs]

lemma boxInner_congr {S : Finset D} (e : D → Ω → G) {F F' : (D → Bool) → G → ℂ}
    (hF : ∀ ω ∈ cubeSet S, F ω = F' ω) : boxInner S e F = boxInner S e F' := by
  unfold boxInner
  exact Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun x _ =>
    cubeProd_congr e hF (fun _ _ => rfl) x

/-- **Splitting the cube product in a new direction `d₀ ∉ S`.** The face `ω_{d₀} = 0` carries
the family frozen at `0`, the face `ω_{d₀} = 1` the family frozen at `1` (conjugated). -/
lemma cubeProd_insert {S : Finset D} {d₀ : D} (hd₀ : d₀ ∉ S) (e : D → Ω → G)
    (F : (D → Bool) → G → ℂ) (a : D → Ω × Ω) (x : G) :
    cubeProd (insert d₀ S) e F a x =
      cubeProd S e (Dz d₀ false F) a (x + e d₀ (a d₀).1) *
        conj (cubeProd S e (Dz d₀ true F) a (x + e d₀ (a d₀).2)) := by
  unfold cubeProd
  rw [prod_cubeSet_insert hd₀, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun ω hω => ?_
    have hω0 : ω d₀ = false := cubeSet_false hω hd₀
    have hupd : Function.update ω d₀ false = ω := by
      rw [← hω0]; exact Function.update_eq_self d₀ ω
    rw [Finset.sum_insert hd₀, hω0, add_assoc,
      show Dz d₀ false F ω = F ω by simp only [Dz, hupd]]
    rfl
  · refine Finset.prod_congr rfl fun ω hω => ?_
    have hω0 : ω d₀ = false := cubeSet_false hω hd₀
    have hs : ∑ d ∈ S, e d (esel (a d) (Function.update ω d₀ true d)) =
        ∑ d ∈ S, e d (esel (a d) (ω d)) :=
      Finset.sum_congr rfl fun d hd => by
        rw [Function.update_of_ne (fun h : d = d₀ => hd₀ (h ▸ hd))]
    rw [bwt_update_true hω0, cj_succ, Finset.sum_insert hd₀, Function.update_self, hs,
      add_assoc]
    rfl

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

/-- **Splitting identity for the box inner product** in a new direction `d₀ ∉ S`. -/
lemma boxInner_insert [Nonempty Ω] {S : Finset D} {d₀ : D} (hd₀ : d₀ ∉ S) (e : D → Ω → G)
    (F : (D → Bool) → G → ℂ) :
    boxInner (insert d₀ S) e F =
      𝔼 a : D → Ω × Ω, 𝔼 x : G, (𝔼 y : Ω, cubeProd S e (Dz d₀ false F) a (x + e d₀ y)) *
        conj (𝔼 y : Ω, cubeProd S e (Dz d₀ true F) a (x + e d₀ y)) := by
  unfold boxInner
  have hG : ∀ (F' : (D → Bool) → G → ℂ) (a : D → Ω × Ω) (c : Ω × Ω) (x : G),
      cubeProd S e F' (Function.update a d₀ c) x = cubeProd S e F' a x :=
    fun F' a c x => cubeProd_congr e (fun _ _ => rfl)
      (fun d hd => Function.update_of_ne (fun h : d = d₀ => hd₀ (h ▸ hd)) _ _) x
  rw [expect_update d₀]
  refine Finset.expect_congr rfl fun a _ => ?_
  have h1 : ∀ c : Ω × Ω, 𝔼 x : G, cubeProd (insert d₀ S) e F (Function.update a d₀ c) x =
      𝔼 x : G, cubeProd S e (Dz d₀ false F) a (x + e d₀ c.1) *
        conj (cubeProd S e (Dz d₀ true F) a (x + e d₀ c.2)) := by
    intro c
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [cubeProd_insert hd₀, hG, hG, Function.update_self]
  rw [Finset.expect_congr rfl fun c _ => h1 c, Finset.expect_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  exact expect_pair_mul_conj (fun y => cubeProd S e (Dz d₀ false F) a (x + e d₀ y))
    (fun y => cubeProd S e (Dz d₀ true F) a (x + e d₀ y))

lemma Dz_Dz (d₀ : D) (b b' : Bool) (F : (D → Bool) → G → ℂ) :
    Dz d₀ b' (Dz d₀ b F) = Dz d₀ b F := by
  funext ω
  simp [Dz]

/-- For a family frozen in direction `d₀`, the box inner product is a mean square. -/
lemma boxInner_Dz [Nonempty Ω] {S : Finset D} {d₀ : D} (hd₀ : d₀ ∉ S) (e : D → Ω → G)
    (b : Bool) (F : (D → Bool) → G → ℂ) :
    boxInner (insert d₀ S) e (Dz d₀ b F) =
      ((𝔼 a : D → Ω × Ω, 𝔼 x : G, ‖𝔼 y : Ω, cubeProd S e (Dz d₀ b F) a (x + e d₀ y)‖ ^ 2 :
        ℝ) : ℂ) := by
  rw [boxInner_insert hd₀, Dz_Dz, Dz_Dz, Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun a _ => ?_
  rw [Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma meanSq_nonneg [Nonempty Ω] (S : Finset D) (e : D → Ω → G) (d₀ : D)
    (F : (D → Bool) → G → ℂ) :
    0 ≤ 𝔼 a : D → Ω × Ω, 𝔼 x : G, ‖𝔼 y : Ω, cubeProd S e F a (x + e d₀ y)‖ ^ 2 :=
  Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => by positivity

/-- **The Cauchy–Schwarz step** in direction `d₀`:
`|⟨F⟩|² ≤ |⟨F frozen at 0 in d₀⟩| · |⟨F frozen at 1 in d₀⟩|`. -/
lemma norm_sq_boxInner_le [Nonempty Ω] {S : Finset D} {d₀ : D} (hd₀ : d₀ ∉ S)
    (e : D → Ω → G) (F : (D → Bool) → G → ℂ) :
    ‖boxInner (insert d₀ S) e F‖ ^ 2 ≤
      ‖boxInner (insert d₀ S) e (Dz d₀ false F)‖ *
        ‖boxInner (insert d₀ S) e (Dz d₀ true F)‖ := by
  have hL := boxInner_insert hd₀ e F
  have h0 := boxInner_Dz hd₀ e false F
  have h1 := boxInner_Dz hd₀ e true F
  rw [hL, h0, h1, Complex.norm_of_nonneg (meanSq_nonneg S e d₀ _),
    Complex.norm_of_nonneg (meanSq_nonneg S e d₀ _)]
  exact cs_expect2 _ _

/-! ## Cauchy–Schwarz–Gowers -/

/-- Overriding the coordinates in `T` of a vertex by those of `σ`. -/
def ovr (T : Finset D) (σ ω : D → Bool) : D → Bool := fun d => if d ∈ T then σ d else ω d

/-- The family `ω ↦ F_{ω with T-coordinates replaced by σ}`. -/
def Fr (T : Finset D) (σ : D → Bool) (F : (D → Bool) → G → ℂ) : (D → Bool) → G → ℂ :=
  fun ω => F (ovr T σ ω)

lemma Fr_empty (σ : D → Bool) (F : (D → Bool) → G → ℂ) : Fr ∅ σ F = F := by
  funext ω
  have h : ovr ∅ σ ω = ω := by
    funext d
    simp only [ovr, Finset.notMem_empty, if_false]
  simp only [Fr, h]

lemma Dz_Fr {T : Finset D} {d₀ : D} (hd₀ : d₀ ∉ T) (b : Bool) (σ : D → Bool)
    (F : (D → Bool) → G → ℂ) :
    Dz d₀ b (Fr T σ F) = Fr (insert d₀ T) (Function.update σ d₀ b) F := by
  funext ω
  simp only [Dz, Fr]
  congr 1
  funext d
  by_cases h : d = d₀
  · subst h; simp [ovr, hd₀]
  · simp [ovr, h, Function.update_of_ne h]

/-- CSG after Cauchy–Schwarz in the directions `T ⊆ S`. -/
theorem csg_aux [Nonempty Ω] (S : Finset D) (e : D → Ω → G) (F : (D → Bool) → G → ℂ)
    (T : Finset D) (hT : T ⊆ S) :
    ‖boxInner S e F‖ ^ (2 ^ T.card) ≤ ∏ σ ∈ cubeSet T, ‖boxInner S e (Fr T σ F)‖ := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [card_empty, pow_zero, pow_one, cubeSet_empty, prod_singleton, Fr_empty,
      le_refl]
  | @insert d₀ T hd₀ ih =>
    have hTS : T ⊆ S := (subset_insert d₀ T).trans hT
    have hd₀S : d₀ ∈ S := hT (mem_insert_self d₀ T)
    have ih' := ih hTS
    rw [card_insert_of_notMem hd₀, pow_succ, pow_mul, prod_cubeSet_insert hd₀,
      ← prod_mul_distrib]
    calc (‖boxInner S e F‖ ^ 2 ^ T.card) ^ 2
        ≤ (∏ σ ∈ cubeSet T, ‖boxInner S e (Fr T σ F)‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ih' 2
      _ = ∏ σ ∈ cubeSet T, ‖boxInner S e (Fr T σ F)‖ ^ 2 := (prod_pow _ _ _).symm
      _ ≤ ∏ σ ∈ cubeSet T, (‖boxInner S e (Fr (insert d₀ T) σ F)‖ *
            ‖boxInner S e (Fr (insert d₀ T) (Function.update σ d₀ true) F)‖) := by
          refine prod_le_prod₀ (fun σ _ => by positivity) fun σ hσ => ?_
          have hσ0 : σ d₀ = false := cubeSet_false hσ hd₀
          have hupd : Function.update σ d₀ false = σ := by
            rw [← hσ0]; exact Function.update_eq_self d₀ σ
          have hS : insert d₀ (S.erase d₀) = S := insert_erase hd₀S
          have key := norm_sq_boxInner_le (S := S.erase d₀) (notMem_erase d₀ S) e (Fr T σ F)
          rw [hS, Dz_Fr hd₀, Dz_Fr hd₀, hupd] at key
          exact key

/-- **Cauchy–Schwarz–Gowers, power form**: `|⟨(F_ω)⟩|^{2^{|S|}} ≤ ∏_ω ‖F_ω‖^{2^{|S|}}_{□_S}`. -/
theorem csg_pow [Nonempty Ω] (S : Finset D) (e : D → Ω → G) (F : (D → Bool) → G → ℂ) :
    ‖boxInner S e F‖ ^ (2 ^ S.card) ≤ ∏ σ ∈ cubeSet S, boxPow S e (F σ) := by
  refine (csg_aux S e F S subset_rfl).trans (le_of_eq ?_)
  refine prod_congr rfl fun σ hσ => ?_
  unfold boxPow
  rw [boxInner_congr e (F := Fr S σ F) (F' := fun _ => F σ) ?_]
  intro ω hω
  simp only [Fr]
  congr 1
  funext d
  simp only [ovr]
  split_ifs with h
  · rfl
  · rw [cubeSet_false hω h, cubeSet_false hσ h]

/-- **Cauchy–Schwarz–Gowers**: `|⟨(F_ω)_ω⟩| ≤ ∏_ω ‖F_ω‖_{□_S}` (TZ (csg), l.283). -/
theorem csg [Nonempty Ω] (S : Finset D) (e : D → Ω → G) (F : (D → Bool) → G → ℂ) :
    ‖boxInner S e F‖ ≤ ∏ σ ∈ cubeSet S, boxNorm S e (F σ) := by
  have hn : (2 ^ S.card : ℕ) ≠ 0 := by positivity
  have h1 := csg_pow S e F
  have h2 : ∏ σ ∈ cubeSet S, boxPow S e (F σ) =
      (∏ σ ∈ cubeSet S, boxNorm S e (F σ)) ^ 2 ^ S.card := by
    rw [← prod_pow]
    exact prod_congr rfl fun σ _ => (boxNorm_pow S e (F σ)).symm
  rw [h2] at h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (prod_nonneg fun σ _ => boxNorm_nonneg S e (F σ)) hn).1 h1

/-! ## Monotonicity in the dimension -/

/-- **Box-norm monotonicity, power form**: adding a direction `d₀ ∉ S` (any multiset `e d₀`)
raises the box average: `‖f‖^{2^{|S|+1}}_{□_S} ≤ ‖f‖^{2^{|S|+1}}_{□_{S∪{d₀}}}`. -/
lemma norm_sq_boxInner_const_le [Nonempty Ω] {S : Finset D} {d₀ : D} (hd₀ : d₀ ∉ S)
    (e : D → Ω → G) (f : G → ℂ) :
    ‖boxInner S e (fun _ => f)‖ ^ 2 ≤ ‖boxInner (insert d₀ S) e (fun _ => f)‖ := by
  haveI : Nonempty G := ⟨0⟩
  have h0 : boxInner (insert d₀ S) e (fun _ => f) =
      ((𝔼 a : D → Ω × Ω, 𝔼 x : G,
        ‖𝔼 y : Ω, cubeProd S e (fun _ => f) a (x + e d₀ y)‖ ^ 2 : ℝ) : ℂ) :=
    boxInner_Dz hd₀ e false (fun _ => f)
  rw [h0, Complex.norm_of_nonneg (meanSq_nonneg S e d₀ _)]
  have h1 : boxInner S e (fun _ => f) =
      𝔼 a : D → Ω × Ω, 𝔼 x : G, 𝔼 y : Ω, cubeProd S e (fun _ => f) a (x + e d₀ y) := by
    unfold boxInner
    refine Finset.expect_congr rfl fun a _ => ?_
    rw [Finset.expect_comm]
    simp_rw [expect_add_right (cubeProd S e (fun _ => f) a)]
    simp
  rw [h1]
  calc ‖𝔼 a : D → Ω × Ω, 𝔼 x : G, 𝔼 y : Ω, cubeProd S e (fun _ => f) a (x + e d₀ y)‖ ^ 2
      ≤ (𝔼 a : D → Ω × Ω, 𝔼 x : G, ‖𝔼 y : Ω, cubeProd S e (fun _ => f) a (x + e d₀ y)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (nexp_le.trans (Finset.expect_le_expect fun a _ => nexp_le)) 2
    _ ≤ 𝔼 a : D → Ω × Ω, (𝔼 x : G, ‖𝔼 y : Ω, cubeProd S e (fun _ => f) a (x + e d₀ y)‖) ^ 2 :=
        sq_expect_le _
    _ ≤ 𝔼 a : D → Ω × Ω, 𝔼 x : G, ‖𝔼 y : Ω, cubeProd S e (fun _ => f) a (x + e d₀ y)‖ ^ 2 :=
        Finset.expect_le_expect fun a _ => sq_expect_le _

/-- **Monotonicity in the dimension** (TZ (mono), l.287): `‖f‖_{□_S} ≤ ‖f‖_{□_{S ∪ {d₀}}}`. -/
theorem boxNorm_mono [Nonempty Ω] {S : Finset D} {d₀ : D} (hd₀ : d₀ ∉ S) (e : D → Ω → G)
    (f : G → ℂ) : boxNorm S e f ≤ boxNorm (insert d₀ S) e f := by
  have hn' : (2 ^ (insert d₀ S).card : ℕ) ≠ 0 := by positivity
  rw [← pow_le_pow_iff_left₀ (boxNorm_nonneg S e f) (boxNorm_nonneg (insert d₀ S) e f) hn',
    boxNorm_pow (insert d₀ S) e f, card_insert_of_notMem hd₀, pow_succ, pow_mul,
    boxNorm_pow S e f]
  exact norm_sq_boxInner_const_le hd₀ e f

/-! ## The triangle inequality -/

/-- The family that is `f` at the zero vertex and `h` elsewhere. -/
def Fmix (f h : G → ℂ) : (D → Bool) → G → ℂ := fun ω => if ω = zv then f else h

/-- The box inner product is linear in the zero-vertex slot (which carries no conjugation). -/
lemma cubeProd_Fmix_add (S : Finset D) (e : D → Ω → G) (f g h : G → ℂ) (a : D → Ω × Ω)
    (x : G) :
    cubeProd S e (Fmix (fun y => f y + g y) h) a x =
      cubeProd S e (Fmix f h) a x + cubeProd S e (Fmix g h) a x := by
  unfold cubeProd
  have hz := zv_mem S
  rw [← mul_prod_erase (cubeSet S) _ hz, ← mul_prod_erase (cubeSet S) _ hz,
    ← mul_prod_erase (cubeSet S) _ hz]
  have hE : ∀ F' : G → ℂ, ∏ ω ∈ (cubeSet S).erase zv,
      cj (bwt ω) (Fmix F' h ω (x + ∑ d ∈ S, e d (esel (a d) (ω d)))) =
      ∏ ω ∈ (cubeSet S).erase zv, cj (bwt ω) (h (x + ∑ d ∈ S, e d (esel (a d) (ω d)))) := by
    intro F'
    refine prod_congr rfl fun ω hω => ?_
    rw [Fmix, if_neg (ne_of_mem_erase hω)]
  have hz0 : ∀ F' : G → ℂ,
      cj (bwt (zv : D → Bool)) (Fmix F' h (zv : D → Bool)
          (x + ∑ d ∈ S, e d (esel (a d) ((zv : D → Bool) d)))) =
        F' (x + ∑ d ∈ S, e d (esel (a d) ((zv : D → Bool) d))) := by
    intro F'
    rw [bwt_zv, cj_zero]
    simp [Fmix]
  rw [hE, hE, hE, hz0, hz0, hz0]
  ring

lemma boxInner_Fmix_add (S : Finset D) (e : D → Ω → G) (f g h : G → ℂ) :
    boxInner S e (Fmix (fun y => f y + g y) h) =
      boxInner S e (Fmix f h) + boxInner S e (Fmix g h) := by
  unfold boxInner
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun a _ => ?_
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_congr rfl fun x _ => cubeProd_Fmix_add S e f g h a x

lemma prod_boxNorm_Fmix (S : Finset D) (e : D → Ω → G) (f h : G → ℂ) :
    ∏ σ ∈ cubeSet S, boxNorm S e (Fmix f h σ) =
      boxNorm S e f * boxNorm S e h ^ (2 ^ S.card - 1) := by
  rw [← mul_prod_erase (cubeSet S) _ (zv_mem S)]
  have h1 : Fmix f h (zv : D → Bool) = f := by simp only [Fmix, if_pos rfl, if_true]
  have hc : ∀ σ ∈ (cubeSet S).erase (zv : D → Bool),
      boxNorm S e (Fmix f h σ) = boxNorm S e h :=
    fun σ hσ => by simp only [Fmix, if_neg (ne_of_mem_erase hσ)]
  rw [h1, prod_congr rfl hc, prod_const, card_erase_of_mem (zv_mem S), card_cubeSet]

/-- **Triangle inequality** for the box norm (TZ l.290). -/
theorem boxNorm_add_le [Nonempty Ω] (S : Finset D) (e : D → Ω → G) (f g : G → ℂ) :
    boxNorm S e (fun y => f y + g y) ≤ boxNorm S e f + boxNorm S e g := by
  obtain ⟨h, hh⟩ : ∃ h : G → ℂ, h = fun y => f y + g y := ⟨_, rfl⟩
  rw [← hh]
  have hK1 : 1 ≤ 2 ^ S.card := Nat.one_le_two_pow
  have hNh := boxNorm_nonneg S e h
  have hNf := boxNorm_nonneg S e f
  have hNg := boxNorm_nonneg S e g
  have hfam : Fmix h h = (fun _ : D → Bool => h) := funext fun ω => by simp [Fmix]
  have hsplit : boxInner S e (fun _ => h) =
      boxInner S e (Fmix f h) + boxInner S e (Fmix g h) := by
    have := boxInner_Fmix_add S e f g h
    rw [← hh, hfam] at this
    exact this
  have h1 : boxPow S e h ≤ (boxNorm S e f + boxNorm S e g) * boxNorm S e h ^ (2 ^ S.card - 1) := by
    unfold boxPow
    rw [hsplit]
    calc ‖boxInner S e (Fmix f h) + boxInner S e (Fmix g h)‖
        ≤ ‖boxInner S e (Fmix f h)‖ + ‖boxInner S e (Fmix g h)‖ := norm_add_le _ _
      _ ≤ boxNorm S e f * boxNorm S e h ^ (2 ^ S.card - 1) +
            boxNorm S e g * boxNorm S e h ^ (2 ^ S.card - 1) :=
          add_le_add ((csg S e (Fmix f h)).trans (le_of_eq (prod_boxNorm_Fmix S e f h)))
            ((csg S e (Fmix g h)).trans (le_of_eq (prod_boxNorm_Fmix S e g h)))
      _ = _ := by ring
  rw [← boxNorm_pow S e h] at h1
  have hsucc : boxNorm S e h ^ 2 ^ S.card =
      boxNorm S e h * boxNorm S e h ^ (2 ^ S.card - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hsucc] at h1
  rcases eq_or_lt_of_le hNh with h0 | hpos
  · rw [← h0]; exact add_nonneg hNf hNg
  · exact le_of_mul_le_mul_right h1 (pow_pos hpos _)

/-! ## TZ's difference form, real-valued functions, nonnegativity -/

/-- **TZ's form** (l.276): with `h_d = q_d - q_d'` (`q_d, q_d'` independent in `Q_d`), the box
inner product is `E_a E_x ∏_ω C^{|ω|} F_ω(x + ∑_{d∈S} ω_d h_d)` (translate `x` by
`∑_d e_d(a_d^0)`). -/
theorem boxInner_eq_diff (S : Finset D) (e : D → Ω → G) (F : (D → Bool) → G → ℂ) :
    boxInner S e F = 𝔼 a : D → Ω × Ω, 𝔼 x : G, ∏ ω ∈ cubeSet S,
      cj (bwt ω) (F ω (x + ∑ d ∈ S, if ω d then e d (a d).2 - e d (a d).1 else 0)) := by
  unfold boxInner cubeProd
  refine Finset.expect_congr rfl fun a _ => ?_
  refine Fintype.expect_equiv (Equiv.addRight (∑ d ∈ S, e d (a d).1)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight]
  refine prod_congr rfl fun ω _ => ?_
  congr 2
  rw [add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  cases ω d <;> simp [esel]

/-- For a real-valued function the box inner product is real (no conjugations). -/
theorem boxInner_ofReal (S : Finset D) (e : D → Ω → G) (f : G → ℝ) :
    boxInner S e (fun _ y => (f y : ℂ)) =
      ((𝔼 a : D → Ω × Ω, 𝔼 x : G, ∏ ω ∈ cubeSet S,
        f (x + ∑ d ∈ S, e d (esel (a d) (ω d))) : ℝ) : ℂ) := by
  unfold boxInner cubeProd
  rw [Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun a _ => ?_
  rw [Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [Complex.ofReal_prod]
  exact prod_congr rfl fun ω _ => cj_ofReal _ _

/-- For `S ≠ ∅` the box inner product `⟨f,…,f⟩` is real and nonnegative, so it *is*
`‖f‖^{2^{|S|}}_{□_S}`. -/
theorem boxInner_const_eq_boxPow [Nonempty Ω] {S : Finset D} (hS : S.Nonempty)
    (e : D → Ω → G) (f : G → ℂ) : boxInner S e (fun _ => f) = (boxPow S e f : ℂ) := by
  obtain ⟨d₀, hd₀⟩ := hS
  have hSe : insert d₀ (S.erase d₀) = S := insert_erase hd₀
  have h0 := boxInner_Dz (S := S.erase d₀) (notMem_erase d₀ S) e false (fun _ => f)
  rw [hSe] at h0
  unfold boxPow
  rw [show (Dz d₀ false fun _ : D → Bool => f) = fun _ => f from rfl] at h0
  rw [h0, Complex.norm_of_nonneg (meanSq_nonneg _ e d₀ _)]

/-- **Triangle inequality for real-valued functions.** -/
theorem boxNormR_add_le [Nonempty Ω] (S : Finset D) (e : D → Ω → G) (f g : G → ℝ) :
    boxNormR S e (fun y => f y + g y) ≤ boxNormR S e f + boxNormR S e g := by
  show boxNorm S e (fun y => ((f y + g y : ℝ) : ℂ)) ≤
    boxNorm S e (fun y => (f y : ℂ)) + boxNorm S e (fun y => (g y : ℂ))
  have : (fun y => ((f y + g y : ℝ) : ℂ)) = fun y => (f y : ℂ) + (g y : ℂ) := by
    funext y; exact Complex.ofReal_add _ _
  rw [this]
  exact boxNorm_add_le S e _ _

/-- **CSG for real-valued families.** -/
theorem csgR [Nonempty Ω] (S : Finset D) (e : D → Ω → G) (F : (D → Bool) → G → ℝ) :
    |(𝔼 a : D → Ω × Ω, 𝔼 x : G, ∏ ω ∈ cubeSet S,
        F ω (x + ∑ d ∈ S, e d (esel (a d) (ω d))))| ≤
      ∏ σ ∈ cubeSet S, boxNormR S e (F σ) := by
  have h := csg S e (fun ω y => (F ω y : ℂ))
  have heq : boxInner S e (fun ω y => (F ω y : ℂ)) =
      ((𝔼 a : D → Ω × Ω, 𝔼 x : G, ∏ ω ∈ cubeSet S,
        F ω (x + ∑ d ∈ S, e d (esel (a d) (ω d))) : ℝ) : ℂ) := by
    unfold boxInner cubeProd
    rw [Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun a _ => ?_
    rw [Complex.ofReal_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [Complex.ofReal_prod]
    exact prod_congr rfl fun ω _ => cj_ofReal _ _
  rw [heq, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- **Monotonicity for real-valued functions.** -/
theorem boxNormR_mono [Nonempty Ω] {S : Finset D} {d₀ : D} (hd₀ : d₀ ∉ S) (e : D → Ω → G)
    (f : G → ℝ) : boxNormR S e f ≤ boxNormR (insert d₀ S) e f :=
  boxNorm_mono hd₀ e _

end Cube

end H4P.HL.E.R9.Box
