import DigitSums.H4P.HL.E.R13_MajorDiag

/-!
# R13.6a (Duet E): covering the major arcs and the double integral (`lem:parseval-sharp`)

Paper: `notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex`, l.287–288: the double integral over
`𝔐' × 𝔐'` is split into pairs of arcs `(a₁/q₁, a₂/q₂)`.

The paper speaks of disjoint arcs. We do not need disjointness: `𝔐'` is *covered* by the arcs
`arcSet ρ (a/q₀)` indexed by `arcs R` (reduced fractions in `[0,1)`, `q₀ ≤ R = ⌊L^b⌋`), and since
every integrand is `≥ 0` an over-count only enlarges the upper bound.

## Main results (DRAFT: written, not compiled — `/home/claude/gate/READY` was absent)

* `measurableSet_arcSet`.
* `majP_subset` (**R13.6a**): `majP X X' b D ⊆ ⋃_{p ∈ arcs ⌊L^b⌋} arcSet (L^D/X') (ctr p)`.
* `pt_le_of_cover`, `double_le_of_cover` (**R13.6a′**): if `M ⊆ ⋃_{i∈P} A i`, `F, K ≥ 0`, `F`
  continuous and `K(β - α) ≤ c i j` on `A i × A j`, then
  `∫₀¹∫₀¹ 1_M F(α) 1_M F(β) K(β-α) ≤ ∑_{i,j} c i j (∫₀¹ 1_{A i} F)(∫₀¹ 1_{A j} F)`.
  (No product measure is needed: the inner integral is bounded pointwise in `α` first.)
-/

open Finset MeasureTheory Filter
open scoped Classical

namespace H4P.HL.E.R13Major

open H4P.SpecHL H4P.HL H4P.HL.E.R13

/-- The arc of radius `ρ` around `c` (taken mod `1`). -/
def arcSet (ρ c : ℝ) : Set ℝ := {α | distZ (α - c) ≤ ρ}

theorem measurableSet_arcSet (ρ c : ℝ) : MeasurableSet (arcSet ρ c) :=
  measurableSet_le (measurable_distZ.comp (measurable_id.sub_const c)) measurable_const

/-- **R13.6a**: the major arcs are covered by the arcs around the reduced fractions in `[0,1)`. -/
theorem majP_subset (X X' b D : ℝ) :
    majP X X' b D ⊆ ⋃ p ∈ arcs ⌊Real.log X ^ b⌋₊, arcSet (Real.log X ^ D / X') (ctr p) := by
  intro α hα
  obtain ⟨q₀, hq₁, hqb, a, hgcd, hd⟩ := hα
  have hq0 : (0 : ℤ) < (q₀ : ℤ) := by exact_mod_cast hq₁
  have hqne : (q₀ : ℤ) ≠ 0 := ne_of_gt hq0
  have hr0 : 0 ≤ a % (q₀ : ℤ) := Int.emod_nonneg a hqne
  have hrlt : a % (q₀ : ℤ) < q₀ := Int.emod_lt_of_pos a hq0
  set a' : ℕ := (a % (q₀ : ℤ)).toNat with ha'
  have ha'c : ((a' : ℕ) : ℤ) = a % (q₀ : ℤ) := Int.toNat_of_nonneg hr0
  have ha'lt : a' < q₀ := by
    have : ((a' : ℕ) : ℤ) < (q₀ : ℤ) := ha'c ▸ hrlt
    exact_mod_cast this
  have hqR : q₀ ≤ ⌊Real.log X ^ b⌋₊ := Nat.le_floor hqb
  have hcop : Nat.Coprime a' q₀ := by
    have h1 : Int.gcd (a % (q₀ : ℤ)) q₀ = 1 := by rw [Int.gcd_emod]; exact hgcd
    rw [← ha'c, Int.gcd_natCast_natCast] at h1
    exact h1
  refine Set.mem_iUnion₂.2 ⟨(q₀, a'), ?_, ?_⟩
  · exact mem_arcs.2 ⟨⟨hq₁, hqR⟩, by omega, ha'lt, hcop⟩
  · -- `a/q₀ = a'/q₀ + ⌊a/q₀⌋`
    have hdec : a % (q₀ : ℤ) + a / (q₀ : ℤ) * (q₀ : ℤ) = a := Int.emod_add_ediv_mul a q₀
    have hqR' : (q₀ : ℝ) ≠ 0 := by
      have : (0 : ℝ) < q₀ := by exact_mod_cast hq₁
      exact ne_of_gt this
    have hreal : (a : ℝ) / q₀ = (a' : ℝ) / q₀ + ((a / (q₀ : ℤ) : ℤ) : ℝ) := by
      have h2 : ((a % (q₀ : ℤ) : ℤ) : ℝ) + ((a / (q₀ : ℤ) : ℤ) : ℝ) * (q₀ : ℝ) = (a : ℝ) := by
        exact_mod_cast hdec
      have h3 : ((a' : ℕ) : ℝ) = ((a % (q₀ : ℤ) : ℤ) : ℝ) := by
        rw [← ha'c, Int.cast_natCast]
      rw [h3, ← h2, add_div, mul_div_cancel_right₀ _ hqR']
    show distZ (α - ctr (q₀, a')) ≤ Real.log X ^ D / X'
    have e : α - ctr (q₀, a') = (α - (a : ℝ) / q₀) + ((a / (q₀ : ℤ) : ℤ) : ℝ) := by
      show α - (a' : ℝ) / (q₀ : ℝ) = _
      rw [hreal]; ring
    rw [e, distZ_add_int]
    exact hd

/-- Pointwise form of `double_le_of_cover`. -/
theorem pt_le_of_cover {ι : Type*} (P : Finset ι) (A : ι → Set ℝ) (M : Set ℝ) (F : ℝ → ℝ)
    (hF0 : ∀ x, 0 ≤ F x) (K : ℝ → ℝ) (hcov : M ⊆ ⋃ i ∈ P, A i) (c : ι → ι → ℝ)
    (hc0 : ∀ i j, 0 ≤ c i j)
    (hc : ∀ i ∈ P, ∀ j ∈ P, ∀ α ∈ A i, ∀ β ∈ A j, K (β - α) ≤ c i j) (α β : ℝ) :
    M.indicator F α * M.indicator F β * K (β - α) ≤
      ∑ i ∈ P, ∑ j ∈ P, c i j * (A i).indicator F α * (A j).indicator F β := by
  have hind : ∀ (S : Set ℝ) (x : ℝ), 0 ≤ S.indicator F x :=
    fun S x => Set.indicator_nonneg (fun y _ => hF0 y) x
  have hterm0 : ∀ i j, 0 ≤ c i j * (A i).indicator F α * (A j).indicator F β :=
    fun i j => mul_nonneg (mul_nonneg (hc0 i j) (hind _ _)) (hind _ _)
  have hRHS : 0 ≤ ∑ i ∈ P, ∑ j ∈ P, c i j * (A i).indicator F α * (A j).indicator F β :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => hterm0 i j
  by_cases hα : α ∈ M
  · by_cases hβ : β ∈ M
    · obtain ⟨i, hi, hαi⟩ := Set.mem_iUnion₂.1 (hcov hα)
      obtain ⟨j, hj, hβj⟩ := Set.mem_iUnion₂.1 (hcov hβ)
      rw [Set.indicator_of_mem hα, Set.indicator_of_mem hβ]
      have hterm : F α * F β * K (β - α) ≤
          c i j * (A i).indicator F α * (A j).indicator F β := by
        rw [Set.indicator_of_mem hαi, Set.indicator_of_mem hβj]
        have hK := hc i hi j hj α hαi β hβj
        have h0 : 0 ≤ F α * F β := mul_nonneg (hF0 α) (hF0 β)
        have := mul_le_mul_of_nonneg_left hK h0
        linarith
      calc F α * F β * K (β - α) ≤ c i j * (A i).indicator F α * (A j).indicator F β := hterm
        _ ≤ ∑ j' ∈ P, c i j' * (A i).indicator F α * (A j').indicator F β :=
            single_le_sum (f := fun j' => c i j' * (A i).indicator F α * (A j').indicator F β)
              (fun j' _ => hterm0 i j') hj
        _ ≤ ∑ i' ∈ P, ∑ j' ∈ P, c i' j' * (A i').indicator F α * (A j').indicator F β :=
            single_le_sum
              (f := fun i' => ∑ j' ∈ P, c i' j' * (A i').indicator F α * (A j').indicator F β)
              (fun i' _ => sum_nonneg fun j' _ => hterm0 i' j') hi
    · rw [Set.indicator_of_notMem hβ, mul_zero, zero_mul]; exact hRHS
  · rw [Set.indicator_of_notMem hα, zero_mul, zero_mul]; exact hRHS

/-- **R13.6a′**: the double integral over a covered set, bounded arc-pair by arc-pair. -/
theorem double_le_of_cover {ι : Type*} (P : Finset ι) (A : ι → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (M : Set ℝ) (F : ℝ → ℝ) (hF : Continuous F)
    (hF0 : ∀ x, 0 ≤ F x) (K : ℝ → ℝ) (hK0 : ∀ x, 0 ≤ K x) (hcov : M ⊆ ⋃ i ∈ P, A i)
    (c : ι → ι → ℝ) (hc0 : ∀ i j, 0 ≤ c i j)
    (hc : ∀ i ∈ P, ∀ j ∈ P, ∀ α ∈ A i, ∀ β ∈ A j, K (β - α) ≤ c i j) :
    (∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, M.indicator F α * M.indicator F β * K (β - α)) ≤
      ∑ i ∈ P, ∑ j ∈ P, c i j * (∫ α in (0 : ℝ)..1, (A i).indicator F α) *
        (∫ β in (0 : ℝ)..1, (A j).indicator F β) := by
  simp only [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  set G : ι → ℝ → ℝ := fun i => (A i).indicator F with hG
  set I : ι → ℝ := fun i => ∫ x in Set.Ioc (0 : ℝ) 1, G i x with hI
  have hind : ∀ (S : Set ℝ) (x : ℝ), 0 ≤ S.indicator F x :=
    fun S x => Set.indicator_nonneg (fun y _ => hF0 y) x
  have hGint : ∀ i, Integrable (G i) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun i => (hF.integrableOn_Ioc).indicator (hA i)
  -- inner integral, for fixed `α`
  have hinner : ∀ α : ℝ,
      (∫ β in Set.Ioc (0 : ℝ) 1, M.indicator F α * M.indicator F β * K (β - α)) ≤
        ∑ i ∈ P, ∑ j ∈ P, c i j * G i α * I j := by
    intro α
    have hint : Integrable (fun β => ∑ i ∈ P, ∑ j ∈ P, c i j * G i α * G j β)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      integrable_finsetSum P fun i _ => integrable_finsetSum P fun j _ =>
        (hGint j).const_mul (c i j * G i α)
    calc (∫ β in Set.Ioc (0 : ℝ) 1, M.indicator F α * M.indicator F β * K (β - α))
        ≤ ∫ β in Set.Ioc (0 : ℝ) 1, ∑ i ∈ P, ∑ j ∈ P, c i j * G i α * G j β :=
          integral_mono_of_nonneg
            (Eventually.of_forall fun β =>
              mul_nonneg (mul_nonneg (hind _ _) (hind _ _)) (hK0 _))
            hint
            (Eventually.of_forall fun β =>
              pt_le_of_cover P A M F hF0 K hcov c hc0 hc α β)
      _ = ∑ i ∈ P, ∑ j ∈ P, c i j * G i α * I j := by
          rw [integral_finsetSum P fun i _ => integrable_finsetSum P fun j _ =>
            (hGint j).const_mul (c i j * G i α)]
          refine sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum P fun j _ => (hGint j).const_mul (c i j * G i α)]
          refine sum_congr rfl fun j _ => ?_
          exact integral_const_mul (c i j * G i α) (G j)
  have hint2 : Integrable (fun α => ∑ i ∈ P, ∑ j ∈ P, c i j * G i α * I j)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrable_finsetSum P fun i _ => integrable_finsetSum P fun j _ =>
      ((hGint i).const_mul (c i j)).mul_const (I j)
  calc (∫ α in Set.Ioc (0 : ℝ) 1, ∫ β in Set.Ioc (0 : ℝ) 1,
        M.indicator F α * M.indicator F β * K (β - α))
      ≤ ∫ α in Set.Ioc (0 : ℝ) 1, ∑ i ∈ P, ∑ j ∈ P, c i j * G i α * I j :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun α => integral_nonneg fun β =>
            mul_nonneg (mul_nonneg (hind _ _) (hind _ _)) (hK0 _))
          hint2 (Eventually.of_forall hinner)
    _ = ∑ i ∈ P, ∑ j ∈ P, c i j * I i * I j := by
        rw [integral_finsetSum P fun i _ => integrable_finsetSum P fun j _ =>
          ((hGint i).const_mul (c i j)).mul_const (I j)]
        refine sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum P fun j _ => ((hGint i).const_mul (c i j)).mul_const (I j)]
        refine sum_congr rfl fun j _ => ?_
        rw [integral_mul_const, integral_const_mul]

end H4P.HL.E.R13Major
