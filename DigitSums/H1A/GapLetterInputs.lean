import Mathlib
import DigitSums.H4P.HL.D.Inputs_MV1212
import DigitSums.H4P.HL.D.G8_ZeroCount
/-!
# Published analytic inputs for the one-letter estimate (Paper 1 v4.3, ll. 966–1004)

All inputs are stated about Mathlib's `DirichletCharacter.LFunction` (and `riemannZeta`), never
about abstract zero-counting functions (contrast `GapVacuity.lean`).  Multiplicities are
`H4P.HL.D.Inputs.MV07.zeroMult` (order of vanishing, `analyticOrderAt`), the same encoding used
by the accepted input `MV07.theorem_12_12`.

Reused accepted inputs (not restated here):
* `H4P.HL.D.Inputs.MV07.theorem_12_12` — [MV, Thm 12.12] truncated explicit formula, every `χ`.
* `H4P.HL.D.Case1.Inputs.RvM_LocalCount` — [MV, Cor. 14.3, 14.7] local zero count (accepted
  18 Dec 2026). v4.3 uses this tacitly ("zeros with `σ < 1/2` number `O(M₀ T n²)`", l. 978).

New inputs (each weaker than or equal to the published statement; constants that the source
gives explicitly but that we do not need are made existential, which only weakens them):
* `Montgomery69_Thm1` — H. L. Montgomery, *Zeros of L-functions*, Invent. Math. 8 (1969),
  346–354, Theorem 1 (as restated in S. Inoue, J. Théor. Nombres Bordeaux 33 (2021),
  arXiv:1805.05015, Lemma 1): for `Q ≥ 1`, `T ≥ 2`, `1/2 ≤ σ ≤ 1`,
  `Σ_{χ ∈ S(Q)} N_χ(σ, T) ≪ (Q²T)^{3(1−σ)/(2−σ)} (log QT)^{13}`, `S(Q)` the primitive characters
  of modulus `≤ Q`, `N_χ(σ,T)` the number of zeros with `Re ρ ≥ σ`, `|Im ρ| ≤ T`.
  (v4.3 cites [MontBase, Thm 1] = this paper; it uses only the weaker exponent `4(1−σ)`.)
* `Iwaniec74_Thm2` — H. Iwaniec, *On zeros of Dirichlet's L series*, Invent. Math. 23 (1974),
  97–104, Theorem 2: for `χ` primitive mod `q`, `d` the product of the distinct primes dividing
  `q`, `l = log(q(|t|+3))`, `L(s,χ) ≠ 0` for `σ > 1 − 1/(4·10⁴ {log d + (l log 2l)^{3/4}})`,
  except possibly a real zero when `χ` is real.  (Wording as quoted in arXiv:2610.19597, §2,
  item [4, Thm 2]; the constant `1/(4·10⁴)` is made existential here.)  Stated for `q ≥ 2`
  (mod `2` there is no primitive character, mod `1` it is `ζ`, which we take from Ford).
* `Ford02_Thm5` — K. Ford, *Zero-free regions for the Riemann zeta function*, Number Theory for
  the Millennium II (2002), corrected arXiv:1910.08205v5, Theorem 5: `ζ(β+it) ≠ 0` for
  `1 − β ≤ 1/(57.54 (log|t|)^{2/3} (log log|t|)^{1/3})`, `|t| ≥ 3`.  Verbatim.
* v4.3 also cites [MV, Theorem 6.6] for zeros of `ζ` with `|γ| < 3`; that is not needed as an
  input: `GapLetter.zeta_local` proves the needed statement from Mathlib (ineffective constant).
-/

namespace GapLetter

open Complex
open scoped Classical

noncomputable section

/-- Multiplicity of `ρ` as a zero of `L(s, ψ)` (the accepted MV 12.12 encoding). -/
abbrev zmult {d : ℕ} (ψ : DirichletCharacter ℂ d) (ρ : ℂ) : ℕ := H4P.HL.D.Inputs.MV07.zeroMult ψ ρ

/-- Product of the distinct primes dividing `q`. -/
def radN (q : ℕ) : ℕ := ∏ p ∈ q.primeFactors, p

/-- **[Montgomery 1969, Theorem 1]**, all-conductor zero density, in finite-family form: for any
finite family of pairwise distinct primitive characters of modulus `≤ Q` and any finite sets of
points with `σ ≤ Re ρ < 1`, `0 < Re ρ`, `|Im ρ| ≤ T`, the total multiplicity is at most
`B (Q²T)^{3(1−σ)/(2−σ)} (log QT)^C`. -/
def Montgomery69_Thm1 : Prop :=
  ∃ B C : ℝ, 0 < B ∧ ∀ (Q : ℕ) (T σ : ℝ), 1 ≤ Q → 2 ≤ T → 1 / 2 ≤ σ → σ ≤ 1 →
    ∀ (ι : Type) (s : Finset ι) (lev : ι → ℕ) (ch : (i : ι) → DirichletCharacter ℂ (lev i))
      (Z : ι → Finset ℂ),
      Set.InjOn (fun i => (⟨lev i, ch i⟩ : Σ q, DirichletCharacter ℂ q)) (s : Set ι) →
      (∀ i ∈ s, 1 ≤ lev i ∧ lev i ≤ Q ∧ (ch i).IsPrimitive) →
      (∀ i ∈ s, ∀ ρ ∈ Z i, σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
      (∑ i ∈ s, ∑ ρ ∈ Z i, (zmult (ch i) ρ : ℝ)) ≤
        B * ((Q : ℝ) ^ 2 * T) ^ (3 * (1 - σ) / (2 - σ)) * Real.log ((Q : ℝ) * T) ^ C

/-- **[Iwaniec 1974, Theorem 2]** (constant made existential): primitive `χ` mod `q ≥ 2`. -/
def Iwaniec74_Thm2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 →
      ρ.re ≤ 1 - c / (Real.log (radN q) +
        (Real.log ((q : ℝ) * (|ρ.im| + 3)) *
          Real.log (2 * Real.log ((q : ℝ) * (|ρ.im| + 3)))) ^ (3 / 4 : ℝ)) ∨
      (χ ^ 2 = 1 ∧ ρ.im = 0)

/-- **[Ford 2002, Theorem 5]** (verbatim). -/
def Ford02_Thm5 : Prop :=
  ∀ β t : ℝ, 3 ≤ |t| →
    1 - β ≤ 1 / (57.54 * Real.log |t| ^ (2 / 3 : ℝ) * Real.log (Real.log |t|) ^ (1 / 3 : ℝ)) →
    riemannZeta ((β : ℂ) + (t : ℂ) * I) ≠ 0

/-- All analytic inputs of the one-letter estimate. -/
structure Inputs : Prop where
  mv1212 : H4P.HL.D.Inputs.MV07.theorem_12_12
  rvm : H4P.HL.D.Case1.Inputs.RvM_LocalCount
  mont : Montgomery69_Thm1
  iwa : Iwaniec74_Thm2
  ford : Ford02_Thm5

/-! ## Non-vacuity checks

The inputs speak about Mathlib's `L`-functions: the multiplicity is positive at every zero of a
nontrivial `L(s,χ)`, so the counts in `Montgomery69_Thm1` are genuine zero counts, and the
zero-free inputs constrain genuine zeros (they are not satisfiable by re-choosing data). -/

theorem zmult_pos_of_zero {d : ℕ} [NeZero d] {ψ : DirichletCharacter ℂ d} (hψ : ψ ≠ 1) {ρ : ℂ}
    (hρ : DirichletCharacter.LFunction ψ ρ = 0) : 0 < zmult ψ ρ := by
  have hd : d ≠ 0 := NeZero.ne d
  have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) Set.univ := by
    intro z _
    exact (DirichletCharacter.differentiable_LFunction hψ).analyticAt z
  -- not identically zero: nonzero at `s = 2`
  have h2 : DirichletCharacter.LFunction ψ 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by norm_num)
  have hfin : analyticOrderAt (DirichletCharacter.LFunction ψ) ρ ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ ρ) htop (Set.mem_univ (2 : ℂ))
    exact h2 this
  have hne : analyticOrderAt (DirichletCharacter.LFunction ψ) ρ ≠ 0 := by
    rw [Ne, (han ρ (Set.mem_univ _)).analyticOrderAt_eq_zero]
    exact fun h => h hρ
  unfold zmult H4P.HL.D.Inputs.MV07.zeroMult
  simp only [hd, ↓reduceDIte]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hm] at hne ⊢
  simp only [ENat.toNat_natCast]
  exact Nat.pos_of_ne_zero (by exact_mod_cast hne)

/-- Conversely, positive multiplicity means a genuine zero. -/
theorem zero_of_zmult_ne {d : ℕ} [NeZero d] {ψ : DirichletCharacter ℂ d} {ρ : ℂ}
    (h : zmult ψ ρ ≠ 0) : DirichletCharacter.LFunction ψ ρ = 0 := by
  unfold zmult H4P.HL.D.Inputs.MV07.zeroMult at h
  split_ifs at h with hd
  · exact absurd rfl h
  · by_contra hne
    apply h
    by_cases han : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) ρ
    · rw [han.analyticOrderAt_eq_zero.mpr hne]; rfl
    · rw [analyticOrderAt_of_not_analyticAt han]; rfl

end

end GapLetter
