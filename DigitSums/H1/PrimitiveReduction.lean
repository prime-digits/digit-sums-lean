import DigitSums.H1.UncondTwoSidedChar

/-!
# `thm:uncond-twosided`, Step 1: reduction to primitive characters (Q12960)

Paper 1 App. B Step 1: every `χ mod q` is `ψ · 1_{(n,q)=1}` for a unique primitive `ψ` of
conductor `r ∣ q`; so for rough `q` (all prime factors `> N^ρ`) the nonprincipal character sums
are dominated by sums over primitive characters of conductor `r > N^ρ`, `r ∣ q`.

* `char_eq_changeLevel_mul_coprime`: `χ_q(n) = ψ(n) · 1_{(n,q)=1}` for `χ_q = changeLevel ψ`.
* `charSum_le_primSum`: `∑_{χ ≠ 1 mod q} |S_χ(g)| ≤ ∑_{r ∣ q, r > 1} ∑*_{ψ mod r} |S_ψ(g·1_{(·,q)=1})|`.
* `conductor_gt_of_rough`: `q ∈ roughModuli b N θ ρ`, `r ∣ q`, `r > 1` ⟹ `N^ρ < r`.
* `charSum_le_primSum_rough`: the two combined.
Nothing about `f`, `F`, Vaughan or Type I/II: those are Steps 2-4.  No sorry/axiom.
-/

open Finset

noncomputable section
namespace DigitSums.H1.PrimitiveReduction

open DigitSums.H1.UncondTwoSided
open scoped Classical

/-- Sum over primitive characters mod `r` of `|∑_{n ∈ [L,U]} ψ(n) · 1_{(n,q)=1} · g(n)|`
(zero if `r = 0`). -/
def primSum (g : ℕ → ℂ) (L U q r : ℕ) : ℝ :=
  if h : r ≠ 0 then
    have : NeZero r := ⟨h⟩
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
      ‖∑ n ∈ Finset.Icc L U, ψ (n : ZMod r) * (if Nat.Coprime n q then g n else 0)‖
  else 0

lemma primSum_nonneg (g : ℕ → ℂ) (L U q r : ℕ) : 0 ≤ primSum g L U q r := by
  unfold primSum
  split_ifs
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · exact le_rfl

/-- Pointwise identity: a character mod `q` induced from `ψ` mod `r ∣ q` is `ψ · 1_{(n,q)=1}`. -/
lemma changeLevel_apply_nat {q r : ℕ} [NeZero q] [NeZero r] (hr : r ∣ q)
    (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    (DirichletCharacter.changeLevel hr ψ) (n : ZMod q) =
      ψ (n : ZMod r) * (if Nat.Coprime n q then 1 else 0) := by
  by_cases hc : Nat.Coprime n q
  · rw [if_pos hc, mul_one]  -- deprecated-name warning only
    have hcz : IsCoprime (n : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
    have := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hr hcz
    simpa using this
  · rw [if_neg hc, mul_zero]
    exact MulChar.map_nonunit _ (fun hu => hc ((ZMod.isUnit_iff_coprime n q).mp hu))

/-- Character sum of `changeLevel ψ` equals the `ψ`-sum of `g · 1_{(n,q)=1}`. -/
lemma charSum_changeLevel {q r : ℕ} [NeZero q] [NeZero r] (hr : r ∣ q)
    (ψ : DirichletCharacter ℂ r) (g : ℕ → ℂ) (L U : ℕ) :
    ∑ n ∈ Finset.Icc L U, (DirichletCharacter.changeLevel hr ψ) (n : ZMod q) * g n =
      ∑ n ∈ Finset.Icc L U, ψ (n : ZMod r) * (if Nat.Coprime n q then g n else 0) := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [changeLevel_apply_nat hr ψ n]
  by_cases hc : Nat.Coprime n q <;> simp [hc]

/-- **Step 1.** Nonprincipal character sums mod `q` are dominated by primitive-character sums of
all conductors `r ∣ q`, `r > 1`, with the coprimality indicator moved onto `g`. -/
theorem charSum_le_primSum (g : ℕ → ℂ) (L U : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ‖∑ n ∈ Finset.Icc L U, χ (n : ZMod q) * g n‖
      ≤ ∑ r ∈ q.divisors.filter (fun r => 1 < r), primSum g L U q r := by
  have : NeZero q := ⟨by omega⟩
  set F : DirichletCharacter ℂ q → ℝ := fun χ => ‖∑ n ∈ Finset.Icc L U, χ (n : ZMod q) * g n‖
    with hF
  have hmaps : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
      χ.conductor ∈ q.divisors.filter (fun r => 1 < r) := by
    intro χ hχ
    have hne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
    have hc1 : χ.conductor ≠ 1 := fun h => hne ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h)
    have hpos : 0 < χ.conductor := Nat.pos_of_ne_zero (DirichletCharacter.conductor_ne_zero χ)
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, by omega⟩, by omega⟩
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps F
  refine le_trans (le_of_eq (by convert hfib.symm)) ?_
  refine Finset.sum_le_sum fun r hr => ?_
  have hr' := Finset.mem_filter.mp hr
  have hrq : r ∣ q := (Nat.mem_divisors.mp hr'.1).1
  have hr0 : r ≠ 0 := by have := hr'.2; omega
  have : NeZero r := ⟨hr0⟩
  unfold primSum
  rw [dif_pos hr0]
  -- fibre ⊆ image of primitive characters under changeLevel
  have hsub : ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).filter
        (fun χ => χ.conductor = r) ⊆
      ((Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive)).image
        (DirichletCharacter.changeLevel hrq) := by
    intro χ hχ
    have hχ' := (Finset.mem_filter.mp hχ).2
    rw [Finset.mem_image]
    subst hχ'
    refine ⟨χ.primitiveCharacter, ?_, χ.changeLevel_primitiveCharacter⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, χ.primitiveCharacter_isPrimitive⟩
  calc ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).filter
          (fun χ => χ.conductor = r), F χ
      ≤ ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ r)).filter
            (fun ψ => ψ.IsPrimitive)).image (DirichletCharacter.changeLevel hrq), F χ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ = ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (fun ψ => ψ.IsPrimitive),
          F (DirichletCharacter.changeLevel hrq ψ) :=
        Finset.sum_image fun a _ b _ h => DirichletCharacter.changeLevel_injective hrq h
    _ = _ := by
        refine Finset.sum_congr rfl fun ψ _ => ?_
        simp only [hF]
        rw [charSum_changeLevel hrq ψ g L U]

/-- Rough moduli: every divisor `r > 1` of `q` has a prime factor `> N^ρ`, so `r > N^ρ`. -/
lemma conductor_gt_of_rough {b N q r : ℕ} {θ ρ : ℝ} (hq : q ∈ roughModuli b N θ ρ)
    (hr : r ∣ q) (hr1 : 1 < r) : (N : ℝ) ^ ρ < r := by
  obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
  have hpq : p ∣ q := hpr.trans hr
  have hpgt : (N : ℝ) ^ ρ < p := by
    unfold roughModuli at hq
    exact (Finset.mem_filter.mp hq).2.2 p hp hpq
  have hpr' : p ≤ r := Nat.le_of_dvd (by omega) hpr
  exact lt_of_lt_of_le hpgt (by exact_mod_cast hpr')

/-- Step 1 for rough moduli: the divisors `r` that occur all exceed `N^ρ`. -/
theorem charSum_le_primSum_rough {b N q : ℕ} {θ ρ : ℝ} (hq : q ∈ roughModuli b N θ ρ)
    (g : ℕ → ℂ) (L U : ℕ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ‖∑ n ∈ Finset.Icc L U, χ (n : ZMod q) * g n‖
      ≤ ∑ r ∈ q.divisors.filter (fun r : ℕ => 1 < r ∧ (N : ℝ) ^ ρ < (r : ℝ)), primSum g L U q r := by
  have hq1 : 1 ≤ q := UncondTwoSidedChar.one_le_of_mem_roughModuli hq
  refine (charSum_le_primSum g L U hq1).trans (le_of_eq ?_)
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext r
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨hd, h1⟩; exact ⟨hd, h1, conductor_gt_of_rough hq hd.1 h1⟩
  · rintro ⟨hd, h1, _⟩; exact ⟨hd, h1⟩

open DigitSums.H1.Spec DigitSums.H1.UncondTwoSidedChar in
/-- **Primitive form of the mollified statement** (the target of Steps 2-4): as
`CharSmoothedStatement φ`, but each `q` contributes the primitive-character sums of conductor
`r ∣ q`, `r > N^ρ`, `ρ = (κt+κl)/2+η`, with the coprimality indicator on `g`. -/
def PrimSmoothedStatement (φ : ℝ → ℝ) : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (α : ℝ), (∀ z : ℤ, ((b : ℝ) - 1) * α ≠ z) →
  ∀ (θ κt κl : ℝ), 0 < θ → θ < 1 / 2 → 0 ≤ κt → 0 ≤ κl → κt + κl < min (1 - 2 * θ) (1 / 3) →
  ∀ f ∈ ({vonMangoldtC, moebiusC, primeInd} : Set (ℕ → ℂ)),
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N →
    ∀ (y : ℕ → ℕ),  (∀ q, y q ≤ N) →
      ∑ q ∈ roughModuli b N θ ((κt + κl) / 2 + η),
          ((Nat.totient q : ℝ))⁻¹ *
            ∑ r ∈ q.divisors.filter (fun r : ℕ =>
                1 < r ∧ (N : ℝ) ^ ((κt + κl) / 2 + η) < (r : ℝ)),
              primSum (fun n => f n * Fsm b α (kOf b κt N) (kOf b κl N) φ N n) 1 (y q) q r
        ≤ K * (N : ℝ) ^ (1 - c)

open DigitSums.H1.UncondTwoSidedChar in
/-- **Step 1 (reduction).** The primitive form implies the character form. -/
theorem charSmoothed_of_prim {φ : ℝ → ℝ} (h : PrimSmoothedStatement φ) :
    CharSmoothedStatement φ := by
  intro b hb α hα θ κt κl hθ hθ2 hκt hκl hκ f hf
  obtain ⟨η₀, hη₀, hη⟩ := h b hb α hα θ κt κl hθ hθ2 hκt hκl hκ f hf
  refine ⟨η₀, hη₀, fun η h0 h1 => ?_⟩
  obtain ⟨c, hc, K, hK⟩ := hη η h0 h1
  refine ⟨c, hc, K, fun N hN y hy => ?_⟩
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) (hK N hN y hy)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact charSum_le_primSum_rough hq _ 1 (y q)

open DigitSums.H1.UncondTwoSidedChar in
/-- `thm:uncond-twosided` from the primitive form. -/
theorem uncondTwoSided_of_prim {φ : ℝ → ℝ} (hφ : ShellClean.AdmPhi φ)
    (h : PrimSmoothedStatement φ) : UncondTwoSidedStatement :=
  uncondTwoSided_of_char hφ (charSmoothed_of_prim h)

end DigitSums.H1.PrimitiveReduction

#print axioms DigitSums.H1.PrimitiveReduction.charSum_le_primSum
#print axioms DigitSums.H1.PrimitiveReduction.charSum_le_primSum_rough
#print axioms DigitSums.H1.PrimitiveReduction.uncondTwoSided_of_prim
