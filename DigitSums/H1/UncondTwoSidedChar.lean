import DigitSums.H1.UncondTwoSided
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# `thm:uncond-twosided`, Step 0 (characters): the mollified statement from a character-sum bound
(E, 20 Dec)

Paper 1 v4.3, Appendix B, Step 0 (v4.2 l. 2687): *expand
`Δ_{f,F}([1,y_q];q,a_q) = φ(q)^{-1} ∑_{χ ≠ χ₀ mod q} \overline{χ(a_q)} ∑_{n ≤ y_q} f(n) F(n) χ(n)`.*

* `delta_eq_charSum`: this identity for `Spec.Delta`, any `g`, any interval, `(a, q) = 1`
  (orthogonality of Dirichlet characters, Mathlib).
* `norm_delta_le_charSum`: `|Δ| ≤ φ(q)^{-1} ∑_{χ ≠ χ₀} |∑_n χ(n) g(n)|`.
* `CharSmoothedStatement φ`: the mollified bound with the progression discrepancy replaced by the
  nonprincipal character sums (no residue classes `a_q` left); `smoothed_of_char` derives
  `SmoothedStatement φ` from it and `uncondTwoSided_of_char` the theorem.
The remaining steps (primitive characters, Fourier expansion of `g_Δ` and `F_low`, Vaughan,
Type I/II) now start from the character sums, as in the paper.
No `sorry`, no `axiom`, no `native_decide`.
-/

open Finset

noncomputable section
namespace DigitSums.H1.UncondTwoSidedChar

open DigitSums.H1.Spec DigitSums.H1.UncondTwoSided
open scoped Classical

/-- **Character expansion of the centred discrepancy** (`(a, q) = 1`, `q ≥ 1`). -/
theorem delta_eq_charSum (g : ℕ → ℂ) (L U : ℕ) {q a : ℕ} (hq : 1 ≤ q) (ha : Nat.Coprime a q) :
    Delta g L U q a = ((Nat.totient q : ℂ))⁻¹ *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        χ ((a : ZMod q)⁻¹) * ∑ n ∈ Finset.Icc L U, χ (n : ZMod q) * g n := by
  have : NeZero q := ⟨by omega⟩
  have hau : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hphi : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  -- full sum over all characters
  have hfull : ∑ χ : DirichletCharacter ℂ q,
      χ ((a : ZMod q)⁻¹) * ∑ n ∈ Finset.Icc L U, χ (n : ZMod q) * g n =
      (Nat.totient q : ℂ) * ∑ n ∈ Finset.Icc L U, if n ≡ a [MOD q] then g n else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h1 : ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * (χ (n : ZMod q) * g n) =
        (∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * χ (n : ZMod q)) * g n := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun χ _ => by ring
    rw [h1, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hau]
    have hiff : (a : ZMod q) = (n : ZMod q) ↔ n ≡ a [MOD q] := by
      rw [ZMod.natCast_eq_natCast_iff]; exact ⟨fun h => h.symm, fun h => h.symm⟩
    by_cases hna : n ≡ a [MOD q]
    · rw [if_pos (hiff.mpr hna), if_pos hna]
    · rw [if_neg (fun h => hna (hiff.mp h)), if_neg hna]; simp
  -- principal character term
  have hprinc : (1 : DirichletCharacter ℂ q) ((a : ZMod q)⁻¹) *
      ∑ n ∈ Finset.Icc L U, (1 : DirichletCharacter ℂ q) (n : ZMod q) * g n =
      ∑ n ∈ Finset.Icc L U, if Nat.Coprime n q then g n else 0 := by
    have hinv : IsUnit ((a : ZMod q)⁻¹) := by
      rw [← hau.unit_spec, ZMod.inv_coe_unit]; exact Units.isUnit _
    rw [MulChar.one_apply hinv, one_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hc : Nat.Coprime n q
    · rw [if_pos hc, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hc), one_mul]
    · rw [if_neg hc, MulChar.map_nonunit _ (fun hu => hc ((ZMod.isUnit_iff_coprime n q).mp hu)),
        zero_mul]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ q))
    (fun χ : DirichletCharacter ℂ q =>
      χ ((a : ZMod q)⁻¹) * ∑ n ∈ Finset.Icc L U, χ (n : ZMod q) * g n) (Finset.mem_univ 1)
  rw [hfull, hprinc] at hsplit
  unfold Delta
  have hE : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
      χ ((a : ZMod q)⁻¹) * ∑ n ∈ Finset.Icc L U, χ (n : ZMod q) * g n =
      (Nat.totient q : ℂ) * (∑ n ∈ Finset.Icc L U, if n ≡ a [MOD q] then g n else 0) -
        ∑ n ∈ Finset.Icc L U, if Nat.Coprime n q then g n else 0 := by
    rw [← hsplit]; ring
  have hE' : ((Nat.totient q : ℂ))⁻¹ *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        χ ((a : ZMod q)⁻¹) * ∑ n ∈ Finset.Icc L U, χ (n : ZMod q) * g n =
      ((Nat.totient q : ℂ))⁻¹ * ((Nat.totient q : ℂ) *
        (∑ n ∈ Finset.Icc L U, if n ≡ a [MOD q] then g n else 0) -
        ∑ n ∈ Finset.Icc L U, if Nat.Coprime n q then g n else 0) := by
    convert congrArg (fun z => ((Nat.totient q : ℂ))⁻¹ * z) hE using 3
  convert hE'.symm using 1
  · field_simp
  · congr 2
    ext χ
    simp only [Finset.mem_erase, Finset.mem_univ]

/-- `|Δ| ≤ φ(q)^{-1} ∑_{χ ≠ χ₀} |∑_n χ(n) g(n)|`. -/
theorem norm_delta_le_charSum (g : ℕ → ℂ) (L U : ℕ) {q a : ℕ} (hq : 1 ≤ q)
    (ha : Nat.Coprime a q) :
    ‖Delta g L U q a‖ ≤ ((Nat.totient q : ℝ))⁻¹ *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ‖∑ n ∈ Finset.Icc L U, χ (n : ZMod q) * g n‖ := by
  have : NeZero q := ⟨by omega⟩
  rw [delta_eq_charSum g L U hq ha, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
  rw [norm_mul]
  calc ‖χ ((a : ZMod q)⁻¹)‖ * ‖∑ n ∈ Finset.Icc L U, χ (n : ZMod q) * g n‖
      ≤ 1 * ‖∑ n ∈ Finset.Icc L U, χ (n : ZMod q) * g n‖ :=
        mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)
    _ = _ := one_mul _

/-- **Character form of the mollified statement** (Step 0 of Appendix B after the smoothing):
the nonprincipal character sums of `f · F_Δ` over `[1, y_q]`, averaged by `φ(q)^{-1}` and summed
over `q ∈ 𝒬`, are `O(N^{1-c})`. -/
def CharSmoothedStatement (φ : ℝ → ℝ) : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (α : ℝ), (∀ z : ℤ, ((b : ℝ) - 1) * α ≠ z) →
  ∀ (θ κt κl : ℝ), 0 < θ → θ < 1 / 2 → 0 ≤ κt → 0 ≤ κl → κt + κl < min (1 - 2 * θ) (1 / 3) →
  ∀ f ∈ ({vonMangoldtC, moebiusC, primeInd} : Set (ℕ → ℂ)),
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N →
    ∀ (y : ℕ → ℕ), (∀ q, y q ≤ N) →
      ∑ q ∈ roughModuli b N θ ((κt + κl) / 2 + η),
          ((Nat.totient q : ℝ))⁻¹ *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
              ‖∑ n ∈ Finset.Icc 1 (y q),
                χ (n : ZMod q) * (f n * Fsm b α (kOf b κt N) (kOf b κl N) φ N n)‖
        ≤ K * (N : ℝ) ^ (1 - c)

lemma one_le_of_mem_roughModuli {b N q : ℕ} {θ ρ : ℝ} (hq : q ∈ roughModuli b N θ ρ) : 1 ≤ q := by
  classical
  unfold roughModuli dyadic at hq
  have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
  omega

/-- **Reduction (Step 0, characters).** -/
theorem smoothed_of_char {φ : ℝ → ℝ} (h : CharSmoothedStatement φ) : SmoothedStatement φ := by
  intro b hb α hα θ κt κl hθ hθ2 hκt hκl hκ f hf
  obtain ⟨η₀, hη₀, hη⟩ := h b hb α hα θ κt κl hθ hθ2 hκt hκl hκ f hf
  refine ⟨η₀, hη₀, fun η h0 h1 => ?_⟩
  obtain ⟨c, hc, K, hK⟩ := hη η h0 h1
  refine ⟨c, hc, K, fun N hN a ha y hy => ?_⟩
  refine le_trans (Finset.sum_le_sum fun q hq => ?_) (hK N hN y hy)
  exact norm_delta_le_charSum _ 1 (y q) (one_le_of_mem_roughModuli hq) (ha q)

/-- `thm:uncond-twosided` from the character form of the mollified statement. -/
theorem uncondTwoSided_of_char {φ : ℝ → ℝ} (hφ : ShellClean.AdmPhi φ)
    (h : CharSmoothedStatement φ) : UncondTwoSidedStatement :=
  uncondTwoSided_of_smoothed hφ (smoothed_of_char h)

end DigitSums.H1.UncondTwoSidedChar

#print axioms DigitSums.H1.UncondTwoSidedChar.delta_eq_charSum
#print axioms DigitSums.H1.UncondTwoSidedChar.smoothed_of_char
#print axioms DigitSums.H1.UncondTwoSidedChar.uncondTwoSided_of_char
