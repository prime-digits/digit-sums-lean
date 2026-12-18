import Mathlib
import DigitSums.H1.TypeIBoxCube

/-!
# The Cartesian cyclic box norm `‖F‖_{□(s)}` and its monotonicity in the orders

Final text `/tmp/final/P1.tex`, ll. 358–368. For consecutive words with groups `G_b` and orders
`s_b`, take independent uniform cubes `x_b(ω_b) = x_b + ∑_{ℓ ≤ s_b} ω_{b,ℓ} h_{b,ℓ}` in `G_b`;
`‖F‖_{□(s)}` is the `2^{-∑ s_b}` power of the average of `∏_ω C^{∑_b |ω_b|} F((x_b(ω_b))_b)`.

Here all words live in one finite abelian group `X`, and `π b : X →+ X` is the projection onto
the coordinate group `G_b` of word `b` (in the application `X = ∏_f ℤ/2^{m_f}` and `π b` zeroes
the fragments of the other words). The base `x ∈ X` is uniform, and the steps of word `b` are
`π b h` with `h ∈ X` uniform, i.e. uniform in `G_b`.

Main results (proved, standard axioms):
* `boxAvg_eq_cubeAvgS`: `boxAvg` is the cube average of `TypeIBoxCube` over the directions
  `Σ b, Fin (s b)` with `φ ⟨b, ℓ⟩ = π b`;
* `boxNorm_le_boxNorm`: increasing the orders increases the norm (P1.tex l. 366, "Increasing an
  order increases the norm weakly");
* `boxNorm_le_endpoint`: the norm with constant orders `H` is bounded by any endpoint moment
  (the first step of the proof of `lem:EC`, P1.tex ll. 2612–2620 and l. 2636).
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace DigitSums.H1.TypeI

section General

variable {X : Type*} [AddCommGroup X] [Fintype X]

/-! ## Steps form and embeddings of direction sets -/

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The cube average written with steps: `𝔼_{h,x} ∏_ω C^{|ω|} F(x + ∑_{d ∈ S} ω_d π_d h_d)`. -/
def stepAvgS (S : Finset D) (π : D → X →+ X) (F : X → ℂ) : ℂ :=
  𝔼 h : D → X, 𝔼 x : X, ∏ ω ∈ cubeSet S,
    cjPow (bwt ω) (F (x + ∑ d ∈ S, if ω d then π d (h d) else 0))

/-- With homomorphic offset maps, the endpoint form equals the steps form (translate the base
by `∑ π_d (a_d.1)` and put `h_d = a_d.2 - a_d.1`). -/
lemma cubeAvgS_eq_steps (S : Finset D) (π : D → X →+ X) (F : X → ℂ) :
    cubeAvgS S (fun d => π d) F = stepAvgS S π F := by
  unfold cubeAvgS stepAvgS cubeProdS
  set g : (D → X) → ℂ := fun h => 𝔼 x : X, ∏ ω ∈ cubeSet S,
    cjPow (bwt ω) (F (x + ∑ d ∈ S, if ω d then π d (h d) else 0))
  have h1 : ∀ a : D → X × X, 𝔼 x : X, ∏ ω ∈ cubeSet S,
      cjPow (bwt ω) (F (x + ∑ d ∈ S, π d (esel (a d) (ω d)))) =
      g (fun d => (a d).2 - (a d).1) := by
    intro a
    have hv : ∀ x (ω : D → Bool), x + ∑ d ∈ S, π d (esel (a d) (ω d)) =
        (x + ∑ d ∈ S, π d (a d).1) + ∑ d ∈ S, if ω d then π d ((a d).2 - (a d).1) else 0 := by
      intro x ω
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold esel
      cases ω d <;> simp
    simp_rw [hv]
    exact expect_add_right (fun x => ∏ ω ∈ cubeSet S,
      cjPow (bwt ω) (F (x + ∑ d ∈ S, if ω d then π d ((a d).2 - (a d).1) else 0))) _
  simp_rw [h1]
  let e : (D → X × X) ≃ (D → X) × (D → X) :=
    { toFun := fun a => (fun d => (a d).1, fun d => (a d).2 - (a d).1)
      invFun := fun p => fun d => (p.1 d, p.2 d + p.1 d)
      left_inv := fun a => by funext d; simp
      right_inv := fun p => by ext d <;> simp }
  have h2 : 𝔼 a : D → X × X, g (fun d => (a d).2 - (a d).1) = 𝔼 p : (D → X) × (D → X), g p.2 :=
    Fintype.expect_equiv e _ _ (fun _ => rfl)
  rw [h2, ← Finset.univ_product_univ, Finset.expect_product' univ univ (fun _ h => g h)]
  exact Fintype.expect_const _

/-- Averages of a function of a restriction `h ∘ e` along an embedding `e`. -/
lemma expect_comp_embedding {D' : Type*} [Fintype D'] [DecidableEq D'] {Y : Type*} [Fintype Y] [Nonempty Y]
    (e : D' ↪ D) (g : (D' → Y) → ℂ) :
    𝔼 h : D → Y, g (h ∘ e) = 𝔼 h' : D' → Y, g h' := by
  classical
  let E1 := Equiv.piEquivPiSubtypeProd (fun d => d ∈ Set.range e) (fun _ => Y)
  let E2 : ({d // d ∈ Set.range e} → Y) ≃ (D' → Y) :=
    Equiv.arrowCongr (Equiv.ofInjective e e.injective).symm (Equiv.refl Y)
  have h1 : 𝔼 h : D → Y, g (h ∘ e) = 𝔼 p : ({d // d ∈ Set.range e} → Y) ×
      ({d // d ∉ Set.range e} → Y), g (E2 p.1) := by
    refine Fintype.expect_equiv E1 _ _ (fun h => ?_)
    congr 1
  rw [h1, ← Finset.univ_product_univ, Finset.expect_product' univ univ (fun p _ => g (E2 p))]
  simp only [Fintype.expect_const]
  exact Fintype.expect_equiv E2 _ _ (fun _ => rfl)

/-- Restricting the active set to the image of an embedding. -/
lemma cubeAvgS_map {D' : Type*} [Fintype D'] [DecidableEq D'] (e : D' ↪ D) (φ : D → X → X)
    (F : X → ℂ) : cubeAvgS (univ.map e) φ F = cubeAvgS (univ : Finset D') (fun d => φ (e d)) F := by
  unfold cubeAvgS
  have hX : Nonempty (X × X) := ⟨(0, 0)⟩
  have hp : ∀ (a : D → X × X) x, cubeProdS (univ.map e) φ F a x =
      cubeProdS (univ : Finset D') (fun d => φ (e d)) F (a ∘ e) x := by
    intro a x
    unfold cubeProdS
    have hcs : cubeSet (univ : Finset D') = univ := by
      ext ω; simp [cubeSet]
    rw [hcs]
    refine Finset.prod_nbij' (fun ω => ω ∘ e) (fun ω' => Function.extend e ω' (fun _ => false))
      (by simp) ?_ ?_ ?_ ?_
    · intro ω' _
      simp only [cubeSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map]
      intro d hd
      by_cases h : ∃ d', e d' = d
      · obtain ⟨d', rfl⟩ := h; exact ⟨d', rfl⟩
      · rw [Function.extend_apply' _ _ _ h] at hd; simp at hd
    · intro ω hω
      simp only [cubeSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map] at hω
      funext d
      by_cases h : ∃ d', e d' = d
      · obtain ⟨d', rfl⟩ := h
        exact e.injective.extend_apply _ _ _
      · rw [Function.extend_apply' _ _ _ h]
        by_contra hne
        obtain ⟨d', hd'⟩ := hω d (by simpa using hne)
        exact h ⟨d', hd'⟩
    · intro ω' _
      funext d'
      exact e.injective.extend_apply _ _ _
    · intro ω hω
      simp only [cubeSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map] at hω
      have hb : bwt ω = bwt (ω ∘ e) := by
        unfold bwt
        have : (univ.filter fun d => ω d = true) =
            (univ.filter fun d' => (ω ∘ e) d' = true).map e := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.comp_apply]
          constructor
          · intro hd
            obtain ⟨d', rfl⟩ := hω d hd
            exact ⟨d', hd, rfl⟩
          · rintro ⟨d', hd', rfl⟩; exact hd'
        rw [this, Finset.card_map]
      rw [hb, Finset.sum_map]
      rfl
  simp_rw [hp]
  exact expect_comp_embedding e (fun a' => 𝔼 x : X,
    cubeProdS (univ : Finset D') (fun d => φ (e d)) F a' x)

/-! ## Monotonicity of the normalized cube average in the active set -/

/-- The normalized cube norm `|cubeAvgS S|^{2^{-|S|}}`. -/
def cubeNormS (S : Finset D) (φ : D → X → X) (F : X → ℂ) : ℝ :=
  ‖cubeAvgS S φ F‖ ^ ((1 : ℝ) / 2 ^ S.card)

lemma cubeNormS_le_insert {S : Finset D} {d₀ : D} (hd₀ : d₀ ∉ S) (φ : D → X → X)
    (F : X → ℂ) : cubeNormS S φ F ≤ cubeNormS (insert d₀ S) φ F := by
  unfold cubeNormS
  have h := norm_sq_cubeAvgS_le hd₀ φ F
  have hre : (cubeAvgS (insert d₀ S) φ F).re = ‖cubeAvgS (insert d₀ S) φ F‖ := by
    rw [cubeAvgS_insert_eq_re hd₀, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (cubeAvgS_insert_nonneg hd₀ φ F)]
    simp
  rw [hre] at h
  rw [Finset.card_insert_of_notMem hd₀]
  calc ‖cubeAvgS S φ F‖ ^ ((1 : ℝ) / 2 ^ S.card)
      = (‖cubeAvgS S φ F‖ ^ 2) ^ ((1 : ℝ) / 2 ^ (S.card + 1)) := by
        rw [← Real.rpow_natCast ‖cubeAvgS S φ F‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; rw [pow_succ]; push_cast; field_simp
    _ ≤ ‖cubeAvgS (insert d₀ S) φ F‖ ^ ((1 : ℝ) / 2 ^ (S.card + 1)) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)

/-- Raising the active set raises the normalized cube norm (P1.tex l. 366). -/
lemma cubeNormS_mono {S T : Finset D} (hST : S ⊆ T) (φ : D → X → X) (F : X → ℂ) :
    cubeNormS S φ F ≤ cubeNormS T φ F := by
  have key : ∀ R : Finset D, Disjoint R S → cubeNormS S φ F ≤ cubeNormS (R ∪ S) φ F := by
    intro R
    induction R using Finset.induction_on with
    | empty => intro _; simp
    | insert d R hdR ih =>
      intro hdis
      have hdis' : Disjoint R S := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hdis
      have hd : d ∉ R ∪ S := by
        rw [Finset.mem_union, not_or]
        exact ⟨hdR, Finset.disjoint_left.1 hdis (Finset.mem_insert_self _ _)⟩
      rw [Finset.insert_union]
      exact (ih hdis').trans (cubeNormS_le_insert hd φ F)
  have := key (T \ S) Finset.sdiff_disjoint
  rwa [Finset.sdiff_union_of_subset hST] at this

end General

/-! ## The paper's box norm -/

section Box

variable {X : Type*} [AddCommGroup X] [Fintype X] {u : ℕ}

/-- The average defining the Cartesian cyclic box norm (P1.tex l. 361): base `x ∈ X` uniform,
for each word `b` and `ℓ < s b` an independent uniform step `π b (h b ℓ)` in the word group
`G_b = range (π b)`, and the product over all vertices `ω` of `C^{∑_b |ω_b|} F(x + ∑_{b,ℓ}
ω_{b,ℓ} π_b h_{b,ℓ})`. -/
def boxAvg (π : Fin u → X →+ X) (s : Fin u → ℕ) (F : X → ℂ) : ℂ :=
  𝔼 x : X, 𝔼 h : (b : Fin u) → Fin (s b) → X, ∏ ω : (b : Fin u) → Fin (s b) → Bool,
    cjPow (∑ b, bwt (ω b)) (F (x + ∑ b, ∑ ℓ, if ω b ℓ then π b (h b ℓ) else 0))

/-- The Cartesian cyclic box norm `‖F‖_{□(s)}`: the `2^{-∑_b s_b}` power of `|boxAvg|`
(P1.tex l. 361; the average is real and nonnegative as soon as some `s_b ≥ 1`). -/
def boxNorm (π : Fin u → X →+ X) (s : Fin u → ℕ) (F : X → ℂ) : ℝ :=
  ‖boxAvg π s F‖ ^ ((1 : ℝ) / 2 ^ (∑ b, s b))

lemma bwt_sigma {s : Fin u → ℕ} (ω : (Σ b : Fin u, Fin (s b)) → Bool) :
    bwt ω = ∑ b, bwt (fun ℓ => ω ⟨b, ℓ⟩) := by
  unfold bwt
  have : (univ.filter fun d => ω d = true) =
      univ.sigma (fun b => univ.filter fun ℓ => ω ⟨b, ℓ⟩ = true) := by
    ext ⟨b, ℓ⟩; simp
  rw [this, Finset.card_sigma]

/-- The box average is the cube average over the directions `Σ b, Fin (s b)`. -/
lemma boxAvg_eq_cubeAvgS (π : Fin u → X →+ X) (s : Fin u → ℕ) (F : X → ℂ) :
    boxAvg π s F = cubeAvgS (D := Σ b : Fin u, Fin (s b)) univ (fun d => π d.1) F := by
  have hst := cubeAvgS_eq_steps (D := Σ b : Fin u, Fin (s b)) univ (fun d => π d.1) F
  rw [hst]
  unfold boxAvg stepAvgS
  rw [Finset.expect_comm]
  let Eh := Equiv.piCurry (fun (b : Fin u) (_ : Fin (s b)) => X)
  let Eω := Equiv.piCurry (fun (b : Fin u) (_ : Fin (s b)) => Bool)
  have hcs : cubeSet (univ : Finset (Σ b : Fin u, Fin (s b))) = univ := by
    ext ω; simp [cubeSet]
  symm
  refine Fintype.expect_equiv Eh _ _ (fun h => ?_)
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [hcs]
  refine Fintype.prod_equiv Eω _ _ (fun ω => ?_)
  rw [bwt_sigma]
  congr 2
  rw [Fintype.sum_sigma]
  rfl

/-- The embedding `Σ b, Fin (s b) ↪ Σ b, Fin H` for `s ≤ H`. -/
def sigmaEmb (s : Fin u → ℕ) (H : ℕ) (hs : ∀ b, s b ≤ H) :
    (Σ b : Fin u, Fin (s b)) ↪ (Σ _b : Fin u, Fin H) where
  toFun d := ⟨d.1, Fin.castLE (hs d.1) d.2⟩
  inj' := by
    rintro ⟨b, ℓ⟩ ⟨b', ℓ'⟩ h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    simp only [heq_eq_eq, Fin.castLE_inj] at h2
    subst h2; rfl

lemma boxNorm_eq_cubeNormS (π : Fin u → X →+ X) (s : Fin u → ℕ) (H : ℕ) (hs : ∀ b, s b ≤ H)
    (F : X → ℂ) :
    boxNorm π s F = cubeNormS ((univ : Finset (Σ b : Fin u, Fin (s b))).map (sigmaEmb s H hs))
      (fun d => π d.1) F := by
  unfold boxNorm cubeNormS
  rw [cubeAvgS_map, boxAvg_eq_cubeAvgS, Finset.card_map, Finset.card_univ, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rfl

/-- **Monotonicity in the orders** (P1.tex l. 366): if `s_b ≤ H` for every word then
`‖F‖_{□(s)} ≤ ‖F‖_{□(H, …, H)}`. Rigor: proved in Lean (standard axioms). -/
theorem boxNorm_le_boxNorm (π : Fin u → X →+ X) (s : Fin u → ℕ) (H : ℕ) (hs : ∀ b, s b ≤ H)
    (F : X → ℂ) : boxNorm π s F ≤ boxNorm π (fun _ => H) F := by
  rw [boxNorm_eq_cubeNormS π s H hs, boxNorm_eq_cubeNormS π (fun _ => H) H (fun _ => le_rfl)]
  have h : ((univ : Finset (Σ _b : Fin u, Fin H)).map (sigmaEmb (fun _ => H) H fun _ => le_rfl))
      = univ := by
    ext d; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨d, rfl⟩
  rw [h]
  exact cubeNormS_mono (Finset.subset_univ _) _ F

/-- **Endpoint comparison for the box norm** (P1.tex ll. 2612–2620): with constant orders `H`,
for any endpoint maps `ψ d` with values in the word group `range (π d.1)`,
`‖F‖_{□(H)}^{2^{uH}} ≤ Re 𝔼_{a,x} ∏_ω C^{|ω|} F(x + ∑_d ψ_d(a_d^{ω_d}))`.
Rigor: proved in Lean (standard axioms). -/
theorem boxNorm_le_endpoint (hu : 1 ≤ u) (π : Fin u → X →+ X) (H : ℕ) (hH : 1 ≤ H)
    (ψ : (Σ _b : Fin u, Fin H) → X → X) (hψ : ∀ d y, ∃ h, ψ d y = π d.1 h) (F : X → ℂ) :
    boxNorm π (fun _ => H) F ≤
      (cubeAvgS (univ : Finset (Σ _b : Fin u, Fin H)) ψ F).re ^ ((1 : ℝ) / 2 ^ (u * H)) := by
  have e1 : boxNorm π (fun _ => H) F =
      ‖cubeAvgS (univ : Finset (Σ _b : Fin u, Fin H)) (fun d => π d.1) F‖ ^
        ((1 : ℝ) / 2 ^ (u * H)) := by
    unfold boxNorm
    have hsum : (∑ _b : Fin u, H) = u * H := by simp
    rw [hsum, boxAvg_eq_cubeAvgS π (fun _ => H) F]
  rw [e1]
  have d₀ : Σ _b : Fin u, Fin H := ⟨⟨0, hu⟩, ⟨0, hH⟩⟩
  have hnot : d₀ ∉ (univ : Finset (Σ _b : Fin u, Fin H)).erase d₀ := Finset.notMem_erase d₀ univ
  have hu' : (univ : Finset (Σ _b : Fin u, Fin H)) = insert d₀ (univ.erase d₀) :=
    (Finset.insert_erase (mem_univ d₀)).symm
  have hnn : 0 ≤ (cubeAvgS (univ : Finset (Σ _b : Fin u, Fin H)) (fun d => π d.1) F).re := by
    have := cubeAvgS_insert_nonneg hnot (fun d => (π d.1 : X → X)) F
    rwa [← hu'] at this
  have hreal : cubeAvgS (univ : Finset (Σ _b : Fin u, Fin H)) (fun d => π d.1) F =
      ((cubeAvgS (univ : Finset (Σ _b : Fin u, Fin H)) (fun d => π d.1) F).re : ℂ) := by
    have := cubeAvgS_insert_eq_re hnot (fun d => (π d.1 : X → X)) F
    rwa [← hu'] at this
  have hre : ‖cubeAvgS (univ : Finset (Σ _b : Fin u, Fin H)) (fun d => π d.1) F‖ =
      (cubeAvgS (univ : Finset (Σ _b : Fin u, Fin H)) (fun d => π d.1) F).re := by
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    simp
  rw [hre]
  have key : (cubeAvgS (univ : Finset (Σ _b : Fin u, Fin H)) (fun d => π d.1) F).re ≤
      (cubeAvgS (univ : Finset (Σ _b : Fin u, Fin H)) ψ F).re :=
    cubeAvgS_endpoint_all (D := Σ _b : Fin u, Fin H) (φ := fun d => π d.1) (ψ := ψ)
      (fun d => π d.1) (fun _ => rfl) hψ F
  have hexp : (0 : ℝ) ≤ 1 / 2 ^ (u * H) := by positivity
  exact Real.rpow_le_rpow hnn key hexp

end Box

end DigitSums.H1.TypeI
