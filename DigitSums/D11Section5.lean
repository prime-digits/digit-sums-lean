import Mathlib
import DigitSums.D11Quadrants5

/-!
# D11 (level 1/2 paper), §5: the off-diagonal tuples, Lemmas torus_2d and j0_equi on them,
# and the assembly of the bad-set bounds

Paper: `papers/D11-level-half/level_half.tex`, eq:cs_outer, Lemma `lem:diag_g0`(2) (the count
`2K²/(d₁g₀)` of compatible pairs), Lemma `lem:torus_2d`, Lemma `lem:j0_equi`, and the final
assembly before eq:explicit_eta. Work package A6. Builds on `DigitSums.D11Quadrants5` (and through
it all earlier D11 modules), none edited.

`D11Quadrants5.torus_2d_tuples` and `D11Quadrants5.j0_equi_rpow` (package A1) proved the two lemmas
for an *abstract* finite tuple set, with the paper's "dividing by `K`" (resp. `L_ℓ`, resp. the
`τ₅(U)` multiplicity) taken as named comparison hypotheses with a constant `κ`. Here:

* Part 1. The concrete off-diagonal box of eq:cs_outer for one dyadic box and one value of `g₀`:
  `boxT D m K₀ n` = tuples `((d₁,d̃₂,d̃₂'), k₁, k₂)` with `(d₁,d̃₂,d̃₂') ∈ D`, `k₁, k₂ ∈ [K₀, K₀+n]`,
  `m(d) ∣ k₁ - k₂` (the paper's `k₁ ≡ k₂ (mod d₁g₀)`), `k₁ ≠ k₂`. Its trivial size
  `vol D m n = Σ_d (n+1)(2n/m(d)+1)` (the paper's `2K²/(d₁g₀)` of Lemma `lem:diag_g0`(2)) is proved to
  bound `|boxT|` (`card_boxT_le`), and the two fibre counts are proved (`fib1_card`, `fib2_card`).
* Part 2. Lemma `lem:torus_2d` on every subset of the box (the paper's tuple set, after the
  coprimality and `𝒦` restrictions): bad set `≤ 1539 X^{-9.3795δ} vol` (`torus_2d_box`), with no
  fibre-size hypothesis left; only the step sizes (the paper's ranges of `θ₁`, `θ_step`) remain.
* Part 3. Lemma `lem:j0_equi` on every subset of the box: the multiplicity of `U = q(d)k₁` is
  bounded by `τ(|U|)³(2n/m_min + 1)` (`mult_U_le`, the paper's `τ₅(U)` and the `k₂`-multiplicity),
  giving `j0_box` and, in the paper's exponents, `j0_box_rpow`; on the paper's `𝒟 = DAC`
  with `q = g₀d₁d̃₂d̃₂'`, `m = d₁g₀` (`qOf`, `mOf`) the `U`-range and the constant `λ = 432g³g₀` are
  proved (`U_range_DAC`, `lamU_DAC`).
* Part 4. The assembly: splitting the off-diagonal sum `Σ_τ |Σ(τ)|` into the bad sets and the good
  tuples (`offdiag_split`), and the comparison of each bad-set exponent with `η_II`
  (`offdiag_assembly`, via `D11Params.bad_sets_vs_etaII`; `offdiag_exponents` for the three
  Lean-checked bad sets), tuples over a bad set of triples (`box_over_triples`, how eq:E_all enters),
  the trivial size `D₁'M·T·vol ≤ 6(MK)²/g₀²` (`vol_le`, `trivial_size`), and the resulting
  off-diagonal contribution `≤ 6(ΣC_i + C₀)X^{2-2η_II}/g₀²` (`offdiag_box_total`). The good-tuple
  saving (Weyl differencing, Koksma–Hlawka, Gowers closure) and the carry-, `j`- and `2`-bad sets
  enter Part 4 as hypotheses.

No published theorem is taken as a hypothesis.
-/

namespace DigitSums
namespace D11Section5

open Finset ComplexConjugate
open DigitSums.ErdosTuran DigitSums.D11 DigitSums.D11Quadrants DigitSums.D11Quadrants2
  DigitSums.D11Quadrants3 DigitSums.D11Quadrants4 DigitSums.D11Quadrants5

/-! ## Part 1. The off-diagonal box and its fibres -/

/-- **The off-diagonal box of eq:cs_outer** (one dyadic box, one `g₀`): tuples
`τ = ((d₁, d̃₂, d̃₂'), k₁, k₂)` with the triple in `D`, `k₁, k₂ ∈ [K₀, K₀ + n]`, `m(d) ∣ k₁ - k₂`
(the paper's `k₁ ≡ k₂ (mod d₁g₀)`, `m(d) = d₁g₀`) and `k₁ ≠ k₂`. The paper's tuple set is a subset
(it adds `k_i ∈ 𝒦` and coprimality conditions). -/
def boxT (D : Finset (ℤ × ℤ × ℤ)) (m : ℤ × ℤ × ℤ → ℤ) (K₀ : ℤ) (n : ℕ) : Finset Tup :=
  (D ×ˢ (Icc K₀ (K₀ + n) ×ˢ Icc K₀ (K₀ + n))).filter fun τ =>
    m τ.1 ∣ τ.2.1 - τ.2.2 ∧ τ.2.1 ≠ τ.2.2

/-- The trivial size of the box, `Σ_d (n+1)(2n/m(d) + 1)`: the paper's count `2K²/(d₁g₀)` of
compatible pairs in Lemma `lem:diag_g0`(2), summed over the triples. -/
noncomputable def vol (D : Finset (ℤ × ℤ × ℤ)) (m : ℤ × ℤ × ℤ → ℤ) (n : ℕ) : ℝ :=
  ∑ d ∈ D, ((n : ℝ) + 1) * (2 * (n : ℝ) / (m d : ℝ) + 1)

lemma mem_boxT {D : Finset (ℤ × ℤ × ℤ)} {m : ℤ × ℤ × ℤ → ℤ} {K₀ : ℤ} {n : ℕ} {τ : Tup} :
    τ ∈ boxT D m K₀ n ↔ τ.1 ∈ D ∧ (K₀ ≤ τ.2.1 ∧ τ.2.1 ≤ K₀ + n) ∧ (K₀ ≤ τ.2.2 ∧ τ.2.2 ≤ K₀ + n) ∧
      m τ.1 ∣ τ.2.1 - τ.2.2 ∧ τ.2.1 ≠ τ.2.2 := by
  simp only [boxT, mem_filter, mem_product, mem_Icc, and_assoc]

open scoped Classical in
/-- Multiples of `m ≥ 1` in `[-n, n]`: at most `2n/m + 1`. -/
lemma card_mult_le (m : ℤ) (hm : 0 < m) (n : ℕ) :
    (((Icc (-(n : ℤ)) n).filter fun r => m ∣ r).card : ℝ) ≤ 2 * n / m + 1 := by
  set a : ℤ := (n : ℤ) / m
  have hsub : ((Icc (-(n : ℤ)) n).filter fun r => m ∣ r) ⊆ (Icc (-a) a).image (fun j => m * j) := by
    intro r hr
    rw [mem_filter, mem_Icc] at hr
    obtain ⟨⟨h1, h2⟩, j, rfl⟩ := hr
    refine mem_image.mpr ⟨j, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · have : -j ≤ a := (Int.le_ediv_iff_mul_le hm).mpr (by nlinarith)
      omega
    · exact (Int.le_ediv_iff_mul_le hm).mpr (by nlinarith)
  have ha0 : 0 ≤ a := Int.ediv_nonneg (by positivity) hm.le
  have hc : ((Icc (-a) a).image (fun j => m * j)).card ≤ (Icc (-a) a).card := card_image_le
  rw [Int.card_Icc] at hc
  have hcast : (((a + 1 - -a).toNat : ℕ) : ℝ) = 2 * (a : ℝ) + 1 := by
    rw [show a + 1 - -a = 2 * a + 1 by ring]
    have h := Int.toNat_of_nonneg (show 0 ≤ 2 * a + 1 by omega)
    rw [← Int.cast_natCast, h]; push_cast; ring
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have haR : (a : ℝ) ≤ n / m := by
    rw [le_div_iff₀ hmr]
    have := Int.ediv_mul_le (n : ℤ) hm.ne'
    exact_mod_cast this
  calc (((Icc (-(n : ℤ)) n).filter fun r => m ∣ r).card : ℝ)
      ≤ (((Icc (-a) a).image (fun j => m * j)).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ (((a + 1 - -a).toNat : ℕ) : ℝ) := by exact_mod_cast hc
    _ = 2 * (a : ℝ) + 1 := hcast
    _ ≤ 2 * (n / m) + 1 := by linarith
    _ = 2 * n / m + 1 := by ring

open scoped Classical in
/-- **Fibre count, case `h₁ + h₂ ≠ 0`.** The fibres `((d₁,d̃₂,d̃₂'), k₂ - k₁)` of any subset of the
box number at most `Σ_d (2n/m(d) + 1)`. -/
theorem fib1_card (D : Finset (ℤ × ℤ × ℤ)) (m : ℤ × ℤ × ℤ → ℤ) (K₀ : ℤ) (n : ℕ)
    (hm : ∀ d ∈ D, 0 < m d) (𝒯 : Finset Tup) (h𝒯 : 𝒯 ⊆ boxT D m K₀ n) :
    ((𝒯.image fun τ => (τ.1, τ.2.2 - τ.2.1)).card : ℝ) ≤ ∑ d ∈ D, (2 * (n : ℝ) / (m d : ℝ) + 1) := by
  have hsub : (𝒯.image fun τ => (τ.1, τ.2.2 - τ.2.1)) ⊆
      D.biUnion (fun d => ((Icc (-(n : ℤ)) n).filter fun r => m d ∣ r).image (fun r => (d, r))) := by
    intro b hb
    obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hb
    obtain ⟨hd, ⟨a1, a2⟩, ⟨b1, b2⟩, hdvd, _⟩ := mem_boxT.mp (h𝒯 hτ)
    refine mem_biUnion.mpr ⟨τ.1, hd, mem_image.mpr ⟨τ.2.2 - τ.2.1, ?_, rfl⟩⟩
    rw [mem_filter, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have : τ.2.2 - τ.2.1 = -(τ.2.1 - τ.2.2) := by ring
    rw [this]; exact (dvd_neg).mpr hdvd
  calc ((𝒯.image fun τ => (τ.1, τ.2.2 - τ.2.1)).card : ℝ)
      ≤ ((D.biUnion (fun d => ((Icc (-(n : ℤ)) n).filter fun r => m d ∣ r).image
          (fun r => (d, r)))).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ d ∈ D, ((((Icc (-(n : ℤ)) n).filter fun r => m d ∣ r).image
          (fun r => (d, r))).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ d ∈ D, (((Icc (-(n : ℤ)) n).filter fun r => m d ∣ r).card : ℝ) := by
        gcongr; exact card_image_le
    _ ≤ ∑ d ∈ D, (2 * (n : ℝ) / (m d : ℝ) + 1) := by
        gcongr with d hd; exact card_mult_le (m d) (hm d hd) n

open scoped Classical in
/-- **Fibre count, case `h₁ + h₂ = 0`.** The fibres `((d₁,d̃₂,d̃₂'), k₂)` of any subset of the box
number at most `|D|(n + 1)`. -/
theorem fib2_card (D : Finset (ℤ × ℤ × ℤ)) (m : ℤ × ℤ × ℤ → ℤ) (K₀ : ℤ) (n : ℕ)
    (𝒯 : Finset Tup) (h𝒯 : 𝒯 ⊆ boxT D m K₀ n) :
    ((𝒯.image fun τ => (τ.1, τ.2.2)).card : ℝ) ≤ D.card * ((n : ℝ) + 1) := by
  have hsub : (𝒯.image fun τ => (τ.1, τ.2.2)) ⊆ D ×ˢ Icc K₀ (K₀ + n) := by
    intro b hb
    obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hb
    obtain ⟨hd, _, ⟨b1, b2⟩, _, _⟩ := mem_boxT.mp (h𝒯 hτ)
    exact mem_product.mpr ⟨hd, mem_Icc.mpr ⟨b1, b2⟩⟩
  have hc := card_le_card hsub
  rw [card_product, Int.card_Icc, show K₀ + n + 1 - K₀ = (n : ℤ) + 1 by ring] at hc
  have : (((n : ℤ) + 1).toNat : ℝ) = n + 1 := by
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]; push_cast; ring
  calc ((𝒯.image fun τ => (τ.1, τ.2.2)).card : ℝ) ≤ ((D.card * ((n : ℤ) + 1).toNat : ℕ) : ℝ) := by
        exact_mod_cast hc
    _ = D.card * ((n : ℝ) + 1) := by push_cast; rw [this]

open scoped Classical in
/-- **The trivial size bounds the box**: `|boxT D m K₀ n| ≤ vol D m n` (each triple contributes at
most `(n+1)` values of `k₁` times `2n/m(d) + 1` admissible differences `k₂ - k₁`). -/
theorem card_boxT_le (D : Finset (ℤ × ℤ × ℤ)) (m : ℤ × ℤ × ℤ → ℤ) (K₀ : ℤ) (n : ℕ)
    (hm : ∀ d ∈ D, 0 < m d) : ((boxT D m K₀ n).card : ℝ) ≤ vol D m n := by
  set f : Tup → (ℤ × ℤ × ℤ) × ℤ × ℤ := fun τ => (τ.1, τ.2.1, τ.2.2 - τ.2.1)
  have hinj : Set.InjOn f ↑(boxT D m K₀ n) := by
    intro τ _ τ' _ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 (by omega))
  have hsub : (boxT D m K₀ n).image f ⊆ D.biUnion (fun d => ({d} : Finset (ℤ × ℤ × ℤ)) ×ˢ
      (Icc K₀ (K₀ + n) ×ˢ ((Icc (-(n : ℤ)) n).filter fun r => m d ∣ r))) := by
    intro b hb
    obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hb
    obtain ⟨hd, ⟨a1, a2⟩, ⟨b1, b2⟩, hdvd, _⟩ := mem_boxT.mp hτ
    refine mem_biUnion.mpr ⟨τ.1, hd, ?_⟩
    simp only [f, mem_product, mem_singleton, mem_Icc, mem_filter, true_and]
    refine ⟨⟨a1, a2⟩, ⟨by omega, by omega⟩, ?_⟩
    have : τ.2.2 - τ.2.1 = -(τ.2.1 - τ.2.2) := by ring
    rw [this]; exact (dvd_neg).mpr hdvd
  have hK : ((Icc K₀ (K₀ + n)).card : ℝ) = n + 1 := by
    rw [Int.card_Icc, show K₀ + n + 1 - K₀ = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]; push_cast; ring
  rw [← card_image_of_injOn hinj]
  calc (((boxT D m K₀ n).image f).card : ℝ)
      ≤ ((D.biUnion (fun d => ({d} : Finset (ℤ × ℤ × ℤ)) ×ˢ
          (Icc K₀ (K₀ + n) ×ˢ ((Icc (-(n : ℤ)) n).filter fun r => m d ∣ r)))).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ d ∈ D, ((({d} : Finset (ℤ × ℤ × ℤ)) ×ˢ
          (Icc K₀ (K₀ + n) ×ˢ ((Icc (-(n : ℤ)) n).filter fun r => m d ∣ r))).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ vol D m n := by
        unfold vol
        gcongr with d hd
        rw [card_product, card_product, card_singleton]
        push_cast
        rw [hK, one_mul]
        gcongr
        exact card_mult_le (m d) (hm d hd) n

/-! ## Part 2. Lemma `lem:torus_2d` on the off-diagonal box -/

/-- `|ℓ'| ≤ n/m_min` for `k₁ - k₂ = m ℓ'` in the box. -/
lemma box_len {D : Finset (ℤ × ℤ × ℤ)} {m : ℤ × ℤ × ℤ → ℤ} {K₀ : ℤ} {n : ℕ} {mmin : ℝ}
    (hmmin : 0 < mmin) (hm : ∀ d ∈ D, mmin ≤ m d) {τ : Tup} (hτ : τ ∈ boxT D m K₀ n) :
    |(((τ.2.1 - τ.2.2) / m τ.1 : ℤ) : ℝ)| ≤ n / mmin := by
  obtain ⟨hd, ⟨a1, a2⟩, ⟨b1, b2⟩, hdvd, _⟩ := mem_boxT.mp hτ
  have hmr : mmin ≤ (m τ.1 : ℝ) := hm _ hd
  have hm0 : (0 : ℝ) < m τ.1 := lt_of_lt_of_le hmmin hmr
  have hm0' : 0 < m τ.1 := by exact_mod_cast hm0
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, Int.mul_ediv_cancel_left _ hm0'.ne']
  have habs : |(c : ℝ)| * (m τ.1 : ℝ) ≤ n := by
    have h1 : |((τ.2.1 - τ.2.2 : ℤ) : ℝ)| ≤ n := by
      rw [abs_le]; push_cast; constructor <;> linarith [(show (K₀ : ℝ) ≤ τ.2.1 by exact_mod_cast a1),
        (show (τ.2.1 : ℝ) ≤ K₀ + n by exact_mod_cast a2), (show (K₀ : ℝ) ≤ τ.2.2 by exact_mod_cast b1),
        (show (τ.2.2 : ℝ) ≤ K₀ + n by exact_mod_cast b2)]
    rw [hc] at h1; push_cast at h1; rw [abs_mul, abs_of_pos hm0] at h1; linarith
  calc |(c : ℝ)| ≤ n / (m τ.1 : ℝ) := by rw [le_div_iff₀ hm0]; exact habs
    _ ≤ n / mmin := div_le_div_of_nonneg_left (by positivity) hmmin hmr

open scoped Classical in
/-- **Lemma `lem:torus_2d` on the paper's off-diagonal tuples, with the paper's exponent and no
fibre-size hypothesis** (Paper: D11 §5.2, Lemma `lem:torus_2d`: statement and both bullets of the
proof, "Dividing by `K`" and "Dividing by `L_ℓ`").

Setting: one dyadic box and one `g₀`; `𝒯` is any subset of `boxT D m K₀ n` (the paper's tuples, after
its `𝒦` and coprimality restrictions); `ξ_i = q(d)k_i`; `m(d) = d₁g₀ ∈ [m_min, 2m_min]`
(`d₁ ∼ D₁'`), `m_min ≥ 1`; `q_min ≤ |q| ≤ q_max`, `p_min ≤ |qm| ≤ p_max` on `D`; `B = g^{B_top}`;
`H_cut ≤ Y²`, `Y = g^ρ ≤ X^{0.02δ}`, `G₁ = g^{ρ₁} ≤ X^{0.0005δ}`, `Δ_eq = X^{-9.5δ}`; the fibre length
in the case `h₁ + h₂ = 0` is `L_ℓ = n/m_min ≥ X^{9.5δ}` (paper: `L_ℓ ≥ X^{38δ}`). Remaining hypotheses
are the paper's step-size ranges (`hθ₁`, `hθ₁'`: `|θ₁| ∈ [¼K^{-1}g^{-1.25ρ-ρ₁}, 8K^{-1}g^{0.75ρ}]`, arc
`≤ 16g^{0.75ρ}`; `hθ₂`, `hθ₂'`: the same for `θ_step` with `L_ℓ`).

Conclusion: outside a set of at most `1539 X^{-9.3795δ}·vol D m n` tuples (`vol` = the trivial size of
the box, `≥ |boxT|` by `card_boxT_le`; paper: `O_g(X^{-9δ})` of all off-diagonal tuples),
eq:torus_2d holds for every pair of step functions, uniformly. The normalisation is by the trivial
size `vol` (the quantity the off-diagonal sum is compared with in eq:cs_outer), not by `|𝒯|`. -/
theorem torus_2d_box (D : Finset (ℤ × ℤ × ℤ)) (q m : ℤ × ℤ × ℤ → ℤ) (K₀ : ℤ) (n : ℕ)
    (mmin : ℝ) (hmmin : 1 ≤ mmin) (hm : ∀ d ∈ D, mmin ≤ m d ∧ (m d : ℝ) ≤ 2 * mmin)
    (𝒯 : Finset Tup) (h𝒯 : 𝒯 ⊆ boxT D m K₀ n) (A₁ A₂ : Tup → ℝ) (T : ℕ) (hT : 1 ≤ T)
    (qmin qmax pmin pmax B : ℝ) (hqmin : 0 < qmin) (hpmin : 0 < pmin) (hB : 0 < B)
    (hq : ∀ d ∈ D, qmin ≤ |(q d : ℝ)| ∧ |(q d : ℝ)| ≤ qmax)
    (hp : ∀ d ∈ D, pmin ≤ |((q d * m d : ℤ) : ℝ)| ∧ |((q d * m d : ℤ) : ℝ)| ≤ pmax)
    (Hc : ℕ) (hHc : 1 ≤ Hc) {X δ Y G₁ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) (hY1 : 1 ≤ Y)
    (hY : Y ≤ X ^ (0.02 * δ)) (hHY : (Hc : ℝ) ≤ Y ^ 2) (hG : 0 ≤ G₁)
    (hG1 : G₁ ≤ X ^ (0.0005 * δ)) (hLX : X ^ (9.5 * δ) ≤ n / mmin)
    (hθ₁ : n * (2 * Hc * qmax / B) ≤ 16 * Y ^ (0.75 : ℝ))
    (hθ₁' : B / qmin ≤ 4 * ((n : ℝ) + 1) * Y ^ (1.25 : ℝ) * G₁)
    (hθ₂ : 2 * (n / mmin) * (Hc * pmax / B) ≤ 16 * Y ^ (0.75 : ℝ))
    (hθ₂' : B / pmin ≤ 4 * (n / mmin) * Y ^ (1.25 : ℝ) * G₁)
    (ηsm : ℝ) (hη : 0 < ηsm) (hη2 : ηsm ≤ 1 / 2) :
    ∃ Bad ⊆ 𝒯, (Bad.card : ℝ) ≤ 1539 * X ^ (-9.3795 * δ) * vol D m n ∧
      ∀ τ ∈ 𝒯, τ ∉ Bad → ∀ (F₁ F₂ : ℝ → ℂ) (cs₁ cs₂ : Finset ℝ), StepFn F₁ cs₁ → StepFn F₂ cs₂ →
        ‖(1 / (T : ℂ)) * ∑ t ∈ Ico (0 : ℤ) T,
            F₁ ((A₁ τ + xi1 q τ * t) / B) * conj (F₂ ((A₂ τ + xi2 q τ * t) / B)) -
            (∫ u in (0 : ℝ)..1, F₁ u) * ∫ u in (0 : ℝ)..1, conj (F₂ u)‖ ≤
          2 / ((Hc + 1) * ηsm) +
            2 * ((cs₁.card + cs₂.card) * (2 * ηsm + 8 / (Hc + 1) +
              (1 + Real.log Hc) / (T * X ^ (-9.5 * δ)))) +
            (2 * Hc + 1) / (2 * T * X ^ (-9.5 * δ)) := by
  rcases 𝒯.eq_empty_or_nonempty with h0 | hne
  · refine ⟨∅, empty_subset _, ?_, fun τ hτ => by rw [h0] at hτ; simp at hτ⟩
    simp only [card_empty, Nat.cast_zero]
    have : 0 ≤ vol D m n := by
      unfold vol
      refine sum_nonneg fun d hd => ?_
      have : (0 : ℝ) < m d := lt_of_lt_of_le (by linarith) (hm d hd).1
      positivity
    positivity
  have hmmin0 : 0 < mmin := by linarith
  have hmpos : ∀ d ∈ D, (0 : ℝ) < m d := fun d hd => lt_of_lt_of_le hmmin0 (hm d hd).1
  have hcard : (0 : ℝ) < 𝒯.card := by exact_mod_cast hne.card_pos
  set κ := vol D m n / 𝒯.card with hκdef
  have hκT : κ * 𝒯.card = vol D m n := by rw [hκdef]; field_simp
  have hvol0 : 0 ≤ vol D m n := by
    unfold vol; refine sum_nonneg fun d hd => ?_; have := hmpos d hd; positivity
  have hκ : 0 ≤ κ := by positivity
  have hX0 : 0 < X := by linarith
  have hnm : (n : ℝ) / mmin ≤ n + 1 := by
    calc (n : ℝ) / mmin ≤ n / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hmmin
      _ ≤ n + 1 := by rw [div_one]; linarith
  have hK : X ^ (9.5 * δ) ≤ (n : ℝ) + 1 := le_trans hLX hnm
  have hfib₁ : ((𝒯.image fun τ => (τ.1, τ.2.2 - τ.2.1)).card : ℝ) * ((n : ℝ) + 1) ≤
      κ * 𝒯.card := by
    rw [hκT]
    calc ((𝒯.image fun τ => (τ.1, τ.2.2 - τ.2.1)).card : ℝ) * ((n : ℝ) + 1)
        ≤ (∑ d ∈ D, (2 * (n : ℝ) / (m d : ℝ) + 1)) * ((n : ℝ) + 1) := by
          gcongr; exact fib1_card D m K₀ n (fun d hd => by exact_mod_cast hmpos d hd) 𝒯 h𝒯
      _ = vol D m n := by unfold vol; rw [sum_mul]; refine sum_congr rfl fun d _ => by ring
  have hfib₂ : ((𝒯.image fun τ => (τ.1, τ.2.2)).card : ℝ) * (n / mmin) ≤ κ * 𝒯.card := by
    rw [hκT]
    calc ((𝒯.image fun τ => (τ.1, τ.2.2)).card : ℝ) * (n / mmin)
        ≤ (D.card * ((n : ℝ) + 1)) * (n / mmin) := by
          gcongr; exact fib2_card D m K₀ n 𝒯 h𝒯
      _ = ∑ d ∈ D, ((n : ℝ) + 1) * (n / mmin) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ vol D m n := by
          unfold vol
          gcongr with d hd
          have h2 : (n : ℝ) / mmin ≤ 2 * n / m d := by
            rw [div_le_div_iff₀ hmmin0 (hmpos d hd)]
            have := (hm d hd).2
            nlinarith [(show (0 : ℝ) ≤ n by positivity)]
          linarith
  have hk : ∀ τ ∈ 𝒯, ((K₀ : ℤ) : ℝ) ≤ τ.2.1 ∧ (τ.2.1 : ℝ) ≤ (K₀ : ℝ) + n := by
    intro τ hτ
    obtain ⟨_, ⟨a1, a2⟩, _, _, _⟩ := mem_boxT.mp (h𝒯 hτ)
    exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
  obtain ⟨Bad, hsub, hBad, hgood⟩ := torus_2d_tuples 𝒯 q m A₁ A₂ T hT (K₀ : ℝ) n (n / mmin)
    ((n : ℝ) + 1) (by positivity) (by positivity) hk
    (fun τ hτ => (mem_boxT.mp (h𝒯 hτ)).2.2.2.1)
    (fun τ hτ => box_len hmmin0 (fun d hd => (hm d hd).1) (h𝒯 hτ))
    qmin qmax pmin pmax B hqmin hpmin hB (fun τ hτ => hq _ (mem_boxT.mp (h𝒯 hτ)).1)
    (fun τ hτ => hp _ (mem_boxT.mp (h𝒯 hτ)).1) Hc hHc hX hδ hY1 hY hHY hG hG1 hκ hK hLX
    hθ₁ hθ₁' hθ₂ hθ₂' hfib₁ hfib₂ ηsm hη hη2
  refine ⟨Bad, hsub, ?_, hgood⟩
  calc (Bad.card : ℝ) ≤ 1539 * κ * X ^ (-9.3795 * δ) * 𝒯.card := hBad
    _ = 1539 * X ^ (-9.3795 * δ) * (κ * 𝒯.card) := by ring
    _ = 1539 * X ^ (-9.3795 * δ) * vol D m n := by rw [hκT]

/-! ## Part 3. Lemma `lem:j0_equi` on the off-diagonal box -/

open scoped Classical in
/-- Triples of positive integers each dividing `u ≠ 0`: at most `τ(|u|)³`. -/
lemma card_divtriples (D : Finset (ℤ × ℤ × ℤ))
    (hD : ∀ d ∈ D, 1 ≤ d.1 ∧ 1 ≤ d.2.1 ∧ 1 ≤ d.2.2) (u : ℤ) (hu : u ≠ 0) :
    ((D.filter fun d => d.1 ∣ u ∧ d.2.1 ∣ u ∧ d.2.2 ∣ u).card : ℝ) ≤
      (u.natAbs.divisors.card : ℝ) ^ 3 := by
  set E := D.filter fun d => d.1 ∣ u ∧ d.2.1 ∣ u ∧ d.2.2 ∣ u
  set f : ℤ × ℤ × ℤ → ℕ × ℕ × ℕ := fun d => (d.1.natAbs, d.2.1.natAbs, d.2.2.natAbs)
  have hinj : Set.InjOn f ↑E := by
    intro d hd d' hd' h
    simp only [E, coe_filter, Set.mem_ofPred_eq] at hd hd'
    obtain ⟨a1, a2, a3⟩ := hD d hd.1
    obtain ⟨b1, b2, b3⟩ := hD d' hd'.1
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  have hsub : E.image f ⊆ u.natAbs.divisors ×ˢ (u.natAbs.divisors ×ˢ u.natAbs.divisors) := by
    intro b hb
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hb
    simp only [E, mem_filter] at hd
    obtain ⟨_, h1, h2, h3⟩ := hd
    have hu' : u.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hu
    simp only [f, mem_product, Nat.mem_divisors]
    exact ⟨⟨Int.natAbs_dvd_natAbs.mpr h1, hu'⟩, ⟨Int.natAbs_dvd_natAbs.mpr h2, hu'⟩,
      ⟨Int.natAbs_dvd_natAbs.mpr h3, hu'⟩⟩
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj, card_product, card_product] at hc
  calc (E.card : ℝ) ≤ ((u.natAbs.divisors.card * (u.natAbs.divisors.card *
        u.natAbs.divisors.card) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = (u.natAbs.divisors.card : ℝ) ^ 3 := by push_cast; ring

open scoped Classical in
/-- **The multiplicity of `U = ξ₁ = q(d)k₁` on the box** (the paper's "each `U` comes from at most
`τ₅(U)` tuples", completed by the `k₂`-multiplicity, cf. A1's remark): if every triple has positive
entries, each dividing `q(d) ≠ 0`, `k₁ ≥ K₀ ≥ 1` and `m(d) ≥ m_min > 0`, then for every `u`,
`#{τ ∈ 𝒯 : q(d)k₁ = u} ≤ τ(|u|)³(2n/m_min + 1)`. -/
theorem mult_U_le (D : Finset (ℤ × ℤ × ℤ)) (q m : ℤ × ℤ × ℤ → ℤ) (K₀ : ℤ) (n : ℕ)
    (hK₀ : 1 ≤ K₀) (mmin : ℝ) (hmmin : 0 < mmin) (hm : ∀ d ∈ D, mmin ≤ m d)
    (hD : ∀ d ∈ D, 1 ≤ d.1 ∧ 1 ≤ d.2.1 ∧ 1 ≤ d.2.2) (hq0 : ∀ d ∈ D, q d ≠ 0)
    (hqdvd : ∀ d ∈ D, d.1 ∣ q d ∧ d.2.1 ∣ q d ∧ d.2.2 ∣ q d)
    (𝒯 : Finset Tup) (h𝒯 : 𝒯 ⊆ boxT D m K₀ n) (u : ℤ) :
    ((𝒯.filter fun τ => q τ.1 * τ.2.1 = u).card : ℝ) ≤
      (u.natAbs.divisors.card : ℝ) ^ 3 * (2 * n / mmin + 1) := by
  set F := 𝒯.filter fun τ => q τ.1 * τ.2.1 = u
  rcases F.eq_empty_or_nonempty with hF | ⟨τ₀, hτ₀⟩
  · rw [hF, card_empty, Nat.cast_zero]; positivity
  -- `u ≠ 0`
  have hu : u ≠ 0 := by
    rw [mem_filter] at hτ₀
    obtain ⟨hd, ⟨a1, _⟩, _, _, _⟩ := mem_boxT.mp (h𝒯 hτ₀.1)
    rw [← hτ₀.2]
    exact mul_ne_zero (hq0 _ hd) (by omega)
  -- per triple
  have hper : ∀ d ∈ F.image Prod.fst,
      ((F.filter fun τ => τ.1 = d).card : ℝ) ≤ 2 * n / mmin + 1 := by
    intro d hd
    obtain ⟨τ₁, hτ₁, rfl⟩ := mem_image.mp hd
    have hd1 : τ₁.1 ∈ D := (mem_boxT.mp (h𝒯 (mem_filter.mp hτ₁).1)).1
    have hmd : (0 : ℝ) < m τ₁.1 := lt_of_lt_of_le hmmin (hm _ hd1)
    have hinj : Set.InjOn (fun τ : Tup => τ.2.2 - τ.2.1) ↑(F.filter fun τ => τ.1 = τ₁.1) := by
      intro τ hτ τ' hτ' h
      simp only [F, coe_filter, mem_filter, Set.mem_ofPred_eq] at hτ hτ'
      have hk : τ.2.1 = τ'.2.1 := by
        have e : q τ₁.1 * τ.2.1 = q τ₁.1 * τ'.2.1 := by
          calc q τ₁.1 * τ.2.1 = q τ.1 * τ.2.1 := by rw [hτ.2]
            _ = u := hτ.1.2
            _ = q τ'.1 * τ'.2.1 := hτ'.1.2.symm
            _ = q τ₁.1 * τ'.2.1 := by rw [hτ'.2]
        exact mul_left_cancel₀ (hq0 _ hd1) e
      simp only at h
      exact Prod.ext (hτ.2.trans hτ'.2.symm) (Prod.ext hk (by omega))
    have hsub : (F.filter fun τ => τ.1 = τ₁.1).image (fun τ : Tup => τ.2.2 - τ.2.1) ⊆
        (Icc (-(n : ℤ)) n).filter fun r => m τ₁.1 ∣ r := by
      intro r hr
      obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hr
      simp only [F, mem_filter] at hτ
      obtain ⟨_, ⟨a1, a2⟩, ⟨b1, b2⟩, hdvd, _⟩ := mem_boxT.mp (h𝒯 hτ.1.1)
      rw [mem_filter, mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have : τ.2.2 - τ.2.1 = -(τ.2.1 - τ.2.2) := by ring
      rw [this, ← hτ.2]; exact (dvd_neg).mpr hdvd
    rw [← card_image_of_injOn hinj]
    calc (((F.filter fun τ => τ.1 = τ₁.1).image (fun τ : Tup => τ.2.2 - τ.2.1)).card : ℝ)
        ≤ (((Icc (-(n : ℤ)) n).filter fun r => m τ₁.1 ∣ r).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ 2 * n / m τ₁.1 + 1 := card_mult_le _ (by exact_mod_cast hmd) n
      _ ≤ 2 * n / mmin + 1 := by
          gcongr
          exact hm _ hd1
  -- the triples
  have himg : F.image Prod.fst ⊆ D.filter fun d => d.1 ∣ u ∧ d.2.1 ∣ u ∧ d.2.2 ∣ u := by
    intro d hd
    obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hd
    rw [mem_filter] at hτ
    have hd1 := (mem_boxT.mp (h𝒯 hτ.1)).1
    obtain ⟨c1, c2, c3⟩ := hqdvd _ hd1
    rw [mem_filter, ← hτ.2]
    exact ⟨hd1, dvd_mul_of_dvd_left c1 _, dvd_mul_of_dvd_left c2 _, dvd_mul_of_dvd_left c3 _⟩
  have hcount := card_divtriples D hD u hu
  rw [card_eq_sum_card_image Prod.fst F]
  push_cast
  calc ∑ d ∈ F.image Prod.fst, ((F.filter fun τ => τ.1 = d).card : ℝ)
      ≤ ∑ _d ∈ F.image Prod.fst, (2 * (n : ℝ) / mmin + 1) := sum_le_sum hper
    _ = ((F.image Prod.fst).card : ℝ) * (2 * n / mmin + 1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (u.natAbs.divisors.card : ℝ) ^ 3 * (2 * n / mmin + 1) := by
        gcongr
        exact le_trans (by exact_mod_cast card_le_card himg) hcount

/-- `vol D m n ≥ |D|(n+1)(n/m_min)` when `m ≤ 2m_min` on `D`. -/
lemma vol_ge (D : Finset (ℤ × ℤ × ℤ)) (m : ℤ × ℤ × ℤ → ℤ) (n : ℕ) (mmin : ℝ) (hmmin : 0 < mmin)
    (hm : ∀ d ∈ D, mmin ≤ m d ∧ (m d : ℝ) ≤ 2 * mmin) :
    D.card * ((n : ℝ) + 1) * (n / mmin) ≤ vol D m n := by
  calc D.card * ((n : ℝ) + 1) * (n / mmin) = ∑ d ∈ D, ((n : ℝ) + 1) * (n / mmin) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ vol D m n := by
        unfold vol
        gcongr with d hd
        have hmd : (0 : ℝ) < m d := lt_of_lt_of_le hmmin (hm d hd).1
        have h2 : (n : ℝ) / mmin ≤ 2 * n / m d := by
          rw [div_le_div_iff₀ hmmin hmd]
          have := (hm d hd).2
          nlinarith [(show (0 : ℝ) ≤ n by positivity)]
        linarith

open scoped Classical in
/-- **Lemma `lem:j0_equi` on the paper's off-diagonal tuples, with the multiplicity proved**
(Paper: D11 §5.2, Lemma `lem:j0_equi`). `𝒯 ⊆ boxT D m K₀ n` as in `torus_2d_box`, with triples of
positive entries dividing `q(d) ≠ 0` (the paper's `q = g₀d₁d̃₂d̃₂'`), `K₀ ≥ 1`,
`m(d) ∈ [m_min, 2m_min]`, `m_min ≤ n`. `U = ξ₁ = q(d)k₁` lies in a window `[U_lo, U_lo + ℓ_U]`;
`τ(|U|) ≤ T_m` (the divisor bound); the period window `P₀ ≤ P_h ≤ ℓ_U` for `1 ≤ h ≤ H` (as in
`D11Quadrants.j0_equi_count`); and `ℓ_U ≤ λ|D|(n+1)` (the `U`-range `16QK` against the number
`|𝒟|K` of pairs `(d, k₁)`: this is where the paper's factor `X^{0.0005δ}` from `g₀ ≤ G₀` enters, see
`lamU_DAC`). Then the tuples with `‖hNξ₁/G‖ ≤ Δ` for some `1 ≤ |h| ≤ H` number at most
`3T_m³λ·H(4Δ + 1/P₀ + 1/ℓ_U)·vol D m n`. -/
theorem j0_box (D : Finset (ℤ × ℤ × ℤ)) (q m : ℤ × ℤ × ℤ → ℤ) (K₀ : ℤ) (n : ℕ) (hK₀ : 1 ≤ K₀)
    (mmin : ℝ) (hmmin : 0 < mmin) (hm : ∀ d ∈ D, mmin ≤ m d ∧ (m d : ℝ) ≤ 2 * mmin)
    (hnm : mmin ≤ n) (hD : ∀ d ∈ D, 1 ≤ d.1 ∧ 1 ≤ d.2.1 ∧ 1 ≤ d.2.2) (hq0 : ∀ d ∈ D, q d ≠ 0)
    (hqdvd : ∀ d ∈ D, d.1 ∣ q d ∧ d.2.1 ∣ q d ∧ d.2.2 ∣ q d)
    (𝒯 : Finset Tup) (h𝒯 : 𝒯 ⊆ boxT D m K₀ n) (Ulo ℓU : ℝ) (hℓU : 0 < ℓU)
    (hU : ∀ τ ∈ 𝒯, Ulo ≤ ((q τ.1 * τ.2.1 : ℤ) : ℝ) ∧ ((q τ.1 * τ.2.1 : ℤ) : ℝ) ≤ Ulo + ℓU)
    (N G : ℤ) (hG : 0 < G) (H : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (P₀ : ℝ) (hP₀ : 0 < P₀)
    (hP : ∀ h ∈ Icc (1 : ℤ) H, P₀ ≤ ((G / (Int.gcd (h * N) G : ℤ) : ℤ) : ℝ) ∧
      ((G / (Int.gcd (h * N) G : ℤ) : ℤ) : ℝ) ≤ ℓU)
    (Tm : ℝ) (hTm0 : 0 ≤ Tm)
    (hTm : ∀ τ ∈ 𝒯, ((q τ.1 * τ.2.1).natAbs.divisors.card : ℝ) ≤ Tm)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : ℓU ≤ lam * D.card * ((n : ℝ) + 1)) :
    ((𝒯.filter fun τ => ∃ h : ℤ, h ≠ 0 ∧ |h| ≤ H ∧
        nearInt Δ (((h * N * (q τ.1 * τ.2.1) : ℤ) : ℝ) / G)).card : ℝ) ≤
      3 * Tm ^ 3 * lam * H * (4 * Δ + 1 / P₀ + 1 / ℓU) * vol D m n := by
  have hvol0 : 0 ≤ vol D m n := by
    unfold vol; refine sum_nonneg fun d hd => ?_
    have : (0 : ℝ) < m d := lt_of_lt_of_le hmmin (hm d hd).1
    positivity
  have hW0 : 0 ≤ 4 * Δ + 1 / P₀ + 1 / ℓU := by positivity
  rcases 𝒯.eq_empty_or_nonempty with h0 | hne
  · rw [h0, filter_empty, card_empty, Nat.cast_zero]; positivity
  set U : Tup → ℤ := fun τ => q τ.1 * τ.2.1
  set R := Tm ^ 3 * (2 * n / mmin + 1) with hR
  have hR0 : 0 ≤ R := by positivity
  set μ : ℕ := ⌊R⌋₊
  have hμ : ∀ u, (𝒯.filter fun τ => U τ = u).card ≤ μ := by
    intro u
    apply Nat.le_floor
    rcases (𝒯.filter fun τ => U τ = u).eq_empty_or_nonempty with he | ⟨τ, hτ⟩
    · rw [he, card_empty, Nat.cast_zero]; exact hR0
    rw [mem_filter] at hτ
    have h1 := mult_U_le D q m K₀ n hK₀ mmin hmmin (fun d hd => (hm d hd).1) hD hq0 hqdvd 𝒯 h𝒯 u
    have h2 : (u.natAbs.divisors.card : ℝ) ≤ Tm := by rw [← hτ.2]; exact hTm τ hτ.1
    calc ((𝒯.filter fun τ => U τ = u).card : ℝ)
        ≤ (u.natAbs.divisors.card : ℝ) ^ 3 * (2 * n / mmin + 1) := h1
      _ ≤ R := by rw [hR]; gcongr
  have hcard : (0 : ℝ) < 𝒯.card := by exact_mod_cast hne.card_pos
  set κ := (μ : ℝ) * ℓU / 𝒯.card
  have hκT : κ * 𝒯.card = μ * ℓU := by simp only [κ]; field_simp
  have hS : ∀ x ∈ 𝒯.image U, ∀ y ∈ 𝒯.image U, ((x - y : ℤ) : ℝ) ≤ ℓU := by
    intro x hx y hy
    obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hx
    obtain ⟨τ', hτ', rfl⟩ := mem_image.mp hy
    have a := hU τ hτ; have b := hU τ' hτ'
    simp only [U]; push_cast at a b ⊢; linarith
  have key := j0_equi_tuples 𝒯 U (𝒯.image U) (fun τ hτ => mem_image_of_mem U hτ) ℓU hℓU hS N G hG
    H Δ hΔ P₀ hP₀ hP μ hμ κ hκT.symm.le
  have hμR : (μ : ℝ) ≤ R := Nat.floor_le hR0
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hmmin hnm
  have h3 : 2 * (n : ℝ) / mmin + 1 ≤ 3 * (n / mmin) := by
    have : 1 ≤ (n : ℝ) / mmin := by rw [le_div_iff₀ hmmin]; linarith
    rw [mul_div_assoc]; linarith
  have hμℓ : (μ : ℝ) * ℓU ≤ 3 * Tm ^ 3 * lam * vol D m n := by
    have hv := vol_ge D m n mmin hmmin hm
    calc (μ : ℝ) * ℓU ≤ R * (lam * D.card * ((n : ℝ) + 1)) := by
          apply mul_le_mul hμR hlam hℓU.le hR0
      _ ≤ Tm ^ 3 * (3 * (n / mmin)) * (lam * D.card * ((n : ℝ) + 1)) := by
          rw [hR]; gcongr
      _ = 3 * Tm ^ 3 * lam * (D.card * ((n : ℝ) + 1) * (n / mmin)) := by ring
      _ ≤ 3 * Tm ^ 3 * lam * vol D m n := by gcongr
  calc ((𝒯.filter fun τ => ∃ h : ℤ, h ≠ 0 ∧ |h| ≤ H ∧
        nearInt Δ (((h * N * (q τ.1 * τ.2.1) : ℤ) : ℝ) / G)).card : ℝ)
      ≤ κ * H * (4 * Δ + 1 / P₀ + 1 / ℓU) * 𝒯.card := key
    _ = (μ * ℓU) * (H * (4 * Δ + 1 / P₀ + 1 / ℓU)) := by rw [← hκT]; ring
    _ ≤ (3 * Tm ^ 3 * lam * vol D m n) * (H * (4 * Δ + 1 / P₀ + 1 / ℓU)) := by gcongr
    _ = 3 * Tm ^ 3 * lam * H * (4 * Δ + 1 / P₀ + 1 / ℓU) * vol D m n := by ring

open scoped Classical in
/-- **Lemma `lem:j0_equi` on the box, in the paper's exponents.** `j0_box` with `T_m` supplied by
the divisor bound (`D11Quadrants5.tau_le_rpow`: `1 ≤ U ≤ X` and `C(η) ≤ X^b` give
`τ(U) ≤ X^{b+η}`), `H = g^{2ρ} ≤ X^{0.04δ}`, `Δ = g^{-⌊0.2δL⌋} ≤ X^{-0.1995δ}`,
`1/P₀ ≤ X^{-0.1995δ}`, `1/ℓ_U ≤ X^{-0.1995δ}`: the bad tuples number at most
`18λX^{3(b+η)}X^{-0.1595δ}·vol`. With `λ ≪_g G₀ = X^{0.0005δ}` (`lamU_DAC`) and `b + η` arbitrarily
small this is the paper's `O_g(X^{-0.159δ})`. -/
theorem j0_box_rpow (D : Finset (ℤ × ℤ × ℤ)) (q m : ℤ × ℤ × ℤ → ℤ) (K₀ : ℤ) (n : ℕ)
    (hK₀ : 1 ≤ K₀) (mmin : ℝ) (hmmin : 0 < mmin) (hm : ∀ d ∈ D, mmin ≤ m d ∧ (m d : ℝ) ≤ 2 * mmin)
    (hnm : mmin ≤ n) (hD : ∀ d ∈ D, 1 ≤ d.1 ∧ 1 ≤ d.2.1 ∧ 1 ≤ d.2.2) (hq0 : ∀ d ∈ D, q d ≠ 0)
    (hqdvd : ∀ d ∈ D, d.1 ∣ q d ∧ d.2.1 ∣ q d ∧ d.2.2 ∣ q d)
    (𝒯 : Finset Tup) (h𝒯 : 𝒯 ⊆ boxT D m K₀ n) (Ulo ℓU : ℝ) (hℓU : 0 < ℓU)
    (hU : ∀ τ ∈ 𝒯, Ulo ≤ ((q τ.1 * τ.2.1 : ℤ) : ℝ) ∧ ((q τ.1 * τ.2.1 : ℤ) : ℝ) ≤ Ulo + ℓU)
    (N G : ℤ) (hG : 0 < G) (H : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (P₀ : ℝ) (hP₀ : 0 < P₀)
    (hP : ∀ h ∈ Icc (1 : ℤ) H, P₀ ≤ ((G / (Int.gcd (h * N) G : ℤ) : ℤ) : ℝ) ∧
      ((G / (Int.gcd (h * N) G : ℤ) : ℤ) : ℝ) ≤ ℓU)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : ℓU ≤ lam * D.card * ((n : ℝ) + 1))
    {X δ η b : ℝ} (hX : 1 ≤ X) (hη : 0 < η) (hC : Cdiv η ≤ X ^ b)
    (hUX : ∀ τ ∈ 𝒯, |((q τ.1 * τ.2.1 : ℤ) : ℝ)| ≤ X)
    (hH : (H : ℝ) ≤ X ^ (0.04 * δ)) (hΔX : Δ ≤ X ^ (-0.1995 * δ))
    (hPX : 1 / P₀ ≤ X ^ (-0.1995 * δ)) (hℓX : 1 / ℓU ≤ X ^ (-0.1995 * δ)) :
    ((𝒯.filter fun τ => ∃ h : ℤ, h ≠ 0 ∧ |h| ≤ H ∧
        nearInt Δ (((h * N * (q τ.1 * τ.2.1) : ℤ) : ℝ) / G)).card : ℝ) ≤
      18 * lam * X ^ (3 * (b + η)) * X ^ (-0.1595 * δ) * vol D m n := by
  have hX0 : 0 < X := by linarith
  have hTm : ∀ τ ∈ 𝒯, ((q τ.1 * τ.2.1).natAbs.divisors.card : ℝ) ≤ X ^ (b + η) := by
    intro τ hτ
    obtain ⟨hd, ⟨a1, _⟩, _, _, _⟩ := mem_boxT.mp (h𝒯 hτ)
    have hne : q τ.1 * τ.2.1 ≠ 0 := mul_ne_zero (hq0 _ hd) (by omega)
    have h1 : 1 ≤ (q τ.1 * τ.2.1).natAbs := Int.natAbs_pos.mpr hne
    have h2 : (((q τ.1 * τ.2.1).natAbs : ℕ) : ℝ) ≤ X ^ (1 : ℝ) := by
      rw [Real.rpow_one, Nat.cast_natAbs, Int.cast_abs]; exact hUX τ hτ
    have := tau_le_rpow h1 hX hη zero_le_one h2 hC
    rwa [one_mul] at this
  have key := j0_box D q m K₀ n hK₀ mmin hmmin hm hnm hD hq0 hqdvd 𝒯 h𝒯 Ulo ℓU hℓU hU N G hG H Δ hΔ
    P₀ hP₀ hP (X ^ (b + η)) (by positivity) hTm lam hlam0 hlam
  refine le_trans key ?_
  have hvol0 : 0 ≤ vol D m n := by
    unfold vol; refine sum_nonneg fun d hd => ?_
    have : (0 : ℝ) < m d := lt_of_lt_of_le hmmin (hm d hd).1
    positivity
  have hw : 4 * Δ + 1 / P₀ + 1 / ℓU ≤ 6 * X ^ (-0.1995 * δ) := by linarith
  have hw0 : 0 ≤ 4 * Δ + 1 / P₀ + 1 / ℓU := by positivity
  have hcube : (X ^ (b + η)) ^ 3 = X ^ (3 * (b + η)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; push_cast; ring_nf
  calc 3 * (X ^ (b + η)) ^ 3 * lam * H * (4 * Δ + 1 / P₀ + 1 / ℓU) * vol D m n
      ≤ 3 * (X ^ (b + η)) ^ 3 * lam * X ^ (0.04 * δ) * (6 * X ^ (-0.1995 * δ)) * vol D m n := by
        gcongr
    _ = 18 * lam * X ^ (3 * (b + η)) * (X ^ (0.04 * δ) * X ^ (-0.1995 * δ)) * vol D m n := by
        rw [hcube]; ring
    _ = 18 * lam * X ^ (3 * (b + η)) * X ^ (-0.1595 * δ) * vol D m n := by
        rw [← Real.rpow_add hX0]; ring_nf

/-- The paper's `q = g₀d₁d̃₂d̃₂'` and `m = d₁g₀` on triples. -/
def qOf (g₀ : ℕ) (d : ℤ × ℤ × ℤ) : ℤ := g₀ * d.1 * d.2.1 * d.2.2
def mOf (g₀ : ℕ) (d : ℤ × ℤ × ℤ) : ℤ := d.1 * g₀

/-- On the paper's `𝒟 = DAC g D₁' D̃₂` (`∼` = `[D, 2D)`): `U = q k₁ ∈ [0, 8g₀D₁'D̃₂²(K₀ + n)]` for
`k₁ ∈ [K₀, K₀ + n]`, `K₀ ≥ 1`. -/
lemma U_range_DAC (g D₁ D₂ g₀ : ℕ) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (K₀ : ℤ) (n : ℕ)
    (hK₀ : 1 ≤ K₀) (𝒯 : Finset Tup) (h𝒯 : 𝒯 ⊆ boxT (DAC g D₁ D₂) (mOf g₀) K₀ n) :
    ∀ τ ∈ 𝒯, (0 : ℝ) ≤ ((qOf g₀ τ.1 * τ.2.1 : ℤ) : ℝ) ∧
      ((qOf g₀ τ.1 * τ.2.1 : ℤ) : ℝ) ≤ 0 + 8 * g₀ * D₁ * D₂ ^ 2 * ((K₀ : ℝ) + n) := by
  intro τ hτ
  obtain ⟨hd, ⟨a1, a2⟩, _, _, _⟩ := mem_boxT.mp (h𝒯 hτ)
  simp only [DAC, mem_product] at hd
  obtain ⟨h1, h2, h3⟩ := hd
  have b1 := DB_bounds h1; have b2 := DB_bounds h2; have b3 := DB_bounds h3
  have c1 : (0 : ℝ) ≤ τ.1.1 := by have := DB_one_le hD₁ h1; exact_mod_cast (by omega : (0:ℤ) ≤ τ.1.1)
  have c2 : (0 : ℝ) ≤ τ.1.2.1 := by
    have := DB_one_le hD₂ h2; exact_mod_cast (by omega : (0:ℤ) ≤ τ.1.2.1)
  have c3 : (0 : ℝ) ≤ τ.1.2.2 := by
    have := DB_one_le hD₂ h3; exact_mod_cast (by omega : (0:ℤ) ≤ τ.1.2.2)
  have ck : (0 : ℝ) ≤ τ.2.1 := by exact_mod_cast (by omega : (0:ℤ) ≤ τ.2.1)
  have ck2 : (τ.2.1 : ℝ) ≤ K₀ + n := by exact_mod_cast a2
  simp only [qOf]
  push_cast
  constructor
  · positivity
  · calc (g₀ : ℝ) * τ.1.1 * τ.1.2.1 * τ.1.2.2 * τ.2.1
        ≤ (g₀ : ℝ) * (2 * D₁) * (2 * D₂) * (2 * D₂) * (K₀ + n) := by
          gcongr; exacts [b1.2, b2.2, b3.2]
      _ = 0 + 8 * g₀ * D₁ * D₂ ^ 2 * ((K₀ : ℝ) + n) := by ring

/-- **The `U`-range against the pairs `(d, k₁)`** (the comparison behind the paper's
"`g₀ ≤ G₀ = X^{0.0005δ}`" in Lemma `lem:j0_equi`): on `DAC g D₁' D̃₂` with `4g ≤ D₁', D̃₂` and
`K₀ ≤ n + 1`, `8g₀D₁'D̃₂²(K₀ + n) ≤ 432g³g₀·|𝒟|(n+1)`, i.e. `λ = 432g³g₀` in `j0_box`. -/
lemma lamU_DAC (g D₁ D₂ g₀ : ℕ) (hg : 1 ≤ g) (hD₁ : 4 * g ≤ D₁) (hD₂ : 4 * g ≤ D₂) (K₀ : ℤ)
    (n : ℕ) (hK0 : 0 ≤ K₀) (hK : K₀ ≤ n + 1) :
    8 * (g₀ : ℝ) * D₁ * D₂ ^ 2 * ((K₀ : ℝ) + n) ≤
      432 * (g : ℝ) ^ 3 * g₀ * (DAC g D₁ D₂).card * ((n : ℝ) + 1) := by
  have h1 := card_DB_ge g D₁ hg hD₁
  have h2 := card_DB_ge g D₂ hg hD₂
  have hc : ((DAC g D₁ D₂).card : ℝ) = (DB g D₁).card * ((DB g D₂).card * (DB g D₂).card) := by
    simp only [DAC, card_product]; push_cast; ring
  have hK' : (K₀ : ℝ) + n ≤ 2 * ((n : ℝ) + 1) := by
    have : (K₀ : ℝ) ≤ n + 1 := by exact_mod_cast hK
    linarith
  have hD3 : (D₁ : ℝ) * D₂ ^ 2 ≤ 27 * (g : ℝ) ^ 3 * (DAC g D₁ D₂).card := by
    rw [hc]
    calc (D₁ : ℝ) * D₂ ^ 2 ≤ ((3 * g) * (DB g D₁).card) * ((3 * g) * (DB g D₂).card) ^ 2 := by
          gcongr
      _ = 27 * (g : ℝ) ^ 3 * ((DB g D₁).card * ((DB g D₂).card * (DB g D₂).card)) := by ring
  have hpos : (0 : ℝ) ≤ 8 * g₀ * (D₁ * D₂ ^ 2) := by positivity
  calc 8 * (g₀ : ℝ) * D₁ * D₂ ^ 2 * ((K₀ : ℝ) + n)
      = 8 * g₀ * (D₁ * D₂ ^ 2) * ((K₀ : ℝ) + n) := by ring
    _ ≤ 8 * g₀ * (27 * (g : ℝ) ^ 3 * (DAC g D₁ D₂).card) * (2 * ((n : ℝ) + 1)) := by
        have : (0 : ℝ) ≤ K₀ := by exact_mod_cast hK0
        gcongr
    _ = 432 * (g : ℝ) ^ 3 * g₀ * (DAC g D₁ D₂).card * ((n : ℝ) + 1) := by ring

/-! ## Part 4. Assembly of the bad-set bounds into the off-diagonal estimate -/

open scoped Classical in
/-- **Tuples over a bad set of triples** (how eq:E_all enters the tuple count): if `E' ⊆ 𝒟` has
`|E'| ≤ ε|𝒟|`, the tuples of any `𝒯 ⊆ boxT 𝒟 m K₀ n` whose triple lies in `E'` number at most
`2ε·vol 𝒟 m n` (`m ∈ [m_min, 2m_min]`). With `ε = X^{-1.99δ}` (`D11Quadrants5.E_all_quadA_wired`,
`E_all_quadC_wired`, `D11Quadrants4.E_all_quadB_smooth`) this is `2X^{-1.99δ}·vol`. -/
theorem box_over_triples (D E : Finset (ℤ × ℤ × ℤ)) (m : ℤ × ℤ × ℤ → ℤ) (K₀ : ℤ) (n : ℕ)
    (mmin : ℝ) (hmmin : 0 < mmin) (hm : ∀ d ∈ D, mmin ≤ m d ∧ (m d : ℝ) ≤ 2 * mmin)
    (𝒯 : Finset Tup) (h𝒯 : 𝒯 ⊆ boxT D m K₀ n) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hE : ((D.filter fun d => d ∈ E).card : ℝ) ≤ ε * D.card) :
    ((𝒯.filter fun τ => τ.1 ∈ E).card : ℝ) ≤ 2 * ε * vol D m n := by
  set E' := D.filter fun d => d ∈ E
  have hmpos : ∀ d ∈ D, (0 : ℝ) < m d := fun d hd => lt_of_lt_of_le hmmin (hm d hd).1
  have hvol0 : 0 ≤ vol D m n := by
    unfold vol; refine sum_nonneg fun d hd => ?_; have := hmpos d hd; positivity
  have hsub : (𝒯.filter fun τ => τ.1 ∈ E) ⊆ boxT E' m K₀ n := by
    intro τ hτ
    rw [mem_filter] at hτ
    obtain ⟨hd, a, b, c, e⟩ := mem_boxT.mp (h𝒯 hτ.1)
    exact mem_boxT.mpr ⟨mem_filter.mpr ⟨hd, hτ.2⟩, a, b, c, e⟩
  have hE'm : ∀ d ∈ E', 0 < m d := fun d hd => by
    have := hmpos d (mem_filter.mp hd).1; exact_mod_cast this
  have h1 := card_boxT_le E' m K₀ n hE'm
  have h2 : vol E' m n ≤ E'.card * (((n : ℝ) + 1) * (2 * n / mmin + 1)) := by
    unfold vol
    calc ∑ d ∈ E', ((n : ℝ) + 1) * (2 * n / m d + 1)
        ≤ ∑ _d ∈ E', ((n : ℝ) + 1) * (2 * n / mmin + 1) := by
          gcongr with d hd
          exact (hm d (mem_filter.mp hd).1).1
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have h3 : D.card * (((n : ℝ) + 1) * (2 * n / mmin + 1)) ≤ 2 * vol D m n := by
    unfold vol
    rw [mul_sum]
    calc D.card * (((n : ℝ) + 1) * (2 * n / mmin + 1))
        = ∑ _d ∈ D, ((n : ℝ) + 1) * (2 * n / mmin + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ D, 2 * (((n : ℝ) + 1) * (2 * n / m d + 1)) := by
          refine sum_le_sum fun d hd => ?_
          have hmd := hmpos d hd
          have h4 : 2 * (n : ℝ) / mmin ≤ 2 * (2 * n / m d) := by
            rw [div_le_iff₀ hmmin]
            rw [show 2 * (2 * (n : ℝ) / m d) * mmin = 4 * n * mmin / m d by ring,
              le_div_iff₀ hmd]
            have := (hm d hd).2
            nlinarith [(show (0 : ℝ) ≤ n by positivity)]
          have h5 : 2 * (n : ℝ) / mmin + 1 ≤ 2 * (2 * n / m d + 1) := by linarith
          calc ((n : ℝ) + 1) * (2 * n / mmin + 1) ≤ ((n : ℝ) + 1) * (2 * (2 * n / m d + 1)) :=
                mul_le_mul_of_nonneg_left h5 (by positivity)
            _ = 2 * (((n : ℝ) + 1) * (2 * n / m d + 1)) := by ring
  have hcnt : ((𝒯.filter fun τ => τ.1 ∈ E).card : ℝ) ≤ E'.card * (((n : ℝ) + 1) *
      (2 * n / mmin + 1)) := le_trans (by exact_mod_cast card_le_card hsub) (le_trans h1 h2)
  rcases Nat.eq_zero_or_pos D.card with hD0 | hDpos
  · have : E'.card = 0 := Nat.eq_zero_of_le_zero (hD0 ▸ card_le_card (filter_subset _ D))
    rw [this, Nat.cast_zero, zero_mul] at hcnt
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hε0) hvol0]
  have hDr : (0 : ℝ) < D.card := by exact_mod_cast hDpos
  have hW : (0 : ℝ) ≤ ((n : ℝ) + 1) * (2 * n / mmin + 1) := by positivity
  calc ((𝒯.filter fun τ => τ.1 ∈ E).card : ℝ)
      ≤ E'.card * (((n : ℝ) + 1) * (2 * n / mmin + 1)) := hcnt
    _ ≤ ε * D.card * (((n : ℝ) + 1) * (2 * n / mmin + 1)) := by gcongr
    _ = ε * (D.card * (((n : ℝ) + 1) * (2 * n / mmin + 1))) := by ring
    _ ≤ ε * (2 * vol D m n) := by gcongr
    _ = 2 * ε * vol D m n := by ring

open scoped Classical in
/-- **Splitting the off-diagonal sum into bad sets and good tuples** (the substitution of the bad-set
bounds into eq:cs_outer in the final paragraph of §5.3). Let `S(τ) ≤ T` be the inner sums
`|Σ(τ)|` (trivially `≤ T`; nonnegativity is not even needed), `|𝒯| ≤ V`, bad sets `Bad_i` (`i ∈ I`) with `|Bad_i| ≤ ε_i V`, and
`S(τ) ≤ Tη` for every tuple outside all of them. Then `Σ_τ S(τ) ≤ TV(Σ_i ε_i + η)`. -/
theorem offdiag_split {α ι : Type*} (𝒯 : Finset α) (S : α → ℝ) (T V : ℝ) (hT0 : 0 ≤ T) (hST : ∀ τ ∈ 𝒯, S τ ≤ T) (hV : (𝒯.card : ℝ) ≤ V)
    (I : Finset ι) (Bad : ι → Finset α) (ε : ι → ℝ) (hBad : ∀ i ∈ I, ((Bad i).card : ℝ) ≤ ε i * V)
    (η : ℝ) (hη0 : 0 ≤ η) (hgood : ∀ τ ∈ 𝒯, (∀ i ∈ I, τ ∉ Bad i) → S τ ≤ T * η) :
    ∑ τ ∈ 𝒯, S τ ≤ T * V * (∑ i ∈ I, ε i + η) := by
  set B := 𝒯.filter fun τ => ∃ i ∈ I, τ ∈ Bad i
  have hsplit := sum_filter_add_sum_filter_not 𝒯 (fun τ => ∃ i ∈ I, τ ∈ Bad i) S
  have hB : (B.card : ℝ) ≤ (∑ i ∈ I, ε i) * V := by
    have hsub : B ⊆ I.biUnion Bad := by
      intro τ hτ
      obtain ⟨_, i, hi, hτi⟩ := mem_filter.mp hτ
      exact mem_biUnion.mpr ⟨i, hi, hτi⟩
    calc (B.card : ℝ) ≤ ((I.biUnion Bad).card : ℝ) := by exact_mod_cast card_le_card hsub
      _ ≤ ∑ i ∈ I, ((Bad i).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ i ∈ I, ε i * V := sum_le_sum hBad
      _ = (∑ i ∈ I, ε i) * V := by rw [sum_mul]
  have h1 : ∑ τ ∈ B, S τ ≤ T * ((∑ i ∈ I, ε i) * V) := by
    calc ∑ τ ∈ B, S τ ≤ ∑ _τ ∈ B, T := sum_le_sum fun τ hτ => hST τ (mem_filter.mp hτ).1
      _ = B.card * T := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((∑ i ∈ I, ε i) * V) * T := by gcongr
      _ = T * ((∑ i ∈ I, ε i) * V) := by ring
  have h2 : ∑ τ ∈ 𝒯.filter (fun τ => ¬ ∃ i ∈ I, τ ∈ Bad i), S τ ≤ T * η * V := by
    calc ∑ τ ∈ 𝒯.filter (fun τ => ¬ ∃ i ∈ I, τ ∈ Bad i), S τ
        ≤ ∑ _τ ∈ 𝒯.filter (fun τ => ¬ ∃ i ∈ I, τ ∈ Bad i), T * η := by
          refine sum_le_sum fun τ hτ => ?_
          obtain ⟨hτ1, hτ2⟩ := mem_filter.mp hτ
          exact hgood τ hτ1 fun i hi hb => hτ2 ⟨i, hi, hb⟩
      _ = (𝒯.filter (fun τ => ¬ ∃ i ∈ I, τ ∈ Bad i)).card * (T * η) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 𝒯.card * (T * η) := by
          gcongr; exact filter_subset _ _
      _ ≤ V * (T * η) := by gcongr
      _ = T * η * V := by ring
  rw [← hsplit]
  calc ∑ τ ∈ B, S τ + ∑ τ ∈ 𝒯.filter (fun τ => ¬ ∃ i ∈ I, τ ∈ Bad i), S τ
      ≤ T * ((∑ i ∈ I, ε i) * V) + T * η * V := add_le_add h1 h2
    _ = T * V * (∑ i ∈ I, ε i + η) := by ring

/-- Every bad-set exponent `cδ` with `c ≥ 0.0005` is at least `2η_II` (from
`D11Params.bad_sets_vs_etaII`), so `X^{-cδ} ≤ X^{-2η_II}`. -/
lemma rpow_le_etaII {X δ η c : ℝ} (s : ℕ) (hX : 1 ≤ X) (hδ : 0 < δ) (hc : 0.0005 ≤ c) :
    X ^ (-(c * δ)) ≤ X ^ (-(2 * D11Params.etaII δ η s)) := by
  have h := D11Params.bad_sets_vs_etaII (η := η) s hδ hc
  exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)

open scoped Classical in
/-- **The assembly of the bad-set bounds against `η_II`** (Paper: D11 §5.3, the paragraph
"Taking the `2^{-(s+2)}`-th root, substituting into eq:cs_outer alongside Lemma `lem:diag_g0`,
eq:E_all, Propositions `prop:coupled_j3`–`prop:coupled_j2`, the carry-bad set, Lemma `lem:j0_equi`
and Lemma `lem:torus_2d`", and eq:explicit_eta). For bad sets `Bad_i` with
`|Bad_i| ≤ C_i X^{-c_iδ}·V`, `c_i ≥ 0.0005`, and the good-tuple saving
`S(τ) ≤ T·C₀X^{-2η_II}` off all bad sets, the off-diagonal sum satisfies
`Σ_τ S(τ) ≤ (Σ_i C_i + C₀)·X^{-2η_II}·T·V`.

What is and is not covered: the bad-set bounds of `lem:torus_2d` (`torus_2d_box`, `c = 9.3795`),
`lem:j0_equi` (`j0_box_rpow`, `c = 0.1595 - 3(b+η)/δ`) and eq:E_all (`box_over_triples`,
`c = 1.99`) are Lean-checked in this form (see `offdiag_exponents`); the carry-bad,
`j`-bad and `2`-bad sets and, above all, the good-tuple saving `C₀X^{-2η_II}` (Weyl differencing
eq:weyl_cube, carry buffers, Koksma–Hlawka and the Gowers closure of §5.3, together with the
`2`-bad term handled by the factor `log 2/(2 log g)`) are hypotheses here, not formalized. -/
theorem offdiag_assembly {α ι : Type*} (𝒯 : Finset α) (S : α → ℝ) (T V : ℝ) (hT0 : 0 ≤ T)
    (hST : ∀ τ ∈ 𝒯, S τ ≤ T) (hV : (𝒯.card : ℝ) ≤ V)
    (I : Finset ι) (Bad : ι → Finset α) (C c : ι → ℝ) {X δ η : ℝ} (s : ℕ) (hX : 1 ≤ X)
    (hδ : 0 < δ) (hC : ∀ i ∈ I, 0 ≤ C i) (hc : ∀ i ∈ I, 0.0005 ≤ c i)
    (hBad : ∀ i ∈ I, ((Bad i).card : ℝ) ≤ C i * X ^ (-(c i * δ)) * V)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hgood : ∀ τ ∈ 𝒯, (∀ i ∈ I, τ ∉ Bad i) →
      S τ ≤ T * (C₀ * X ^ (-(2 * D11Params.etaII δ η s)))) :
    ∑ τ ∈ 𝒯, S τ ≤ (∑ i ∈ I, C i + C₀) * X ^ (-(2 * D11Params.etaII δ η s)) * T * V := by
  set E := X ^ (-(2 * D11Params.etaII δ η s))
  have hE0 : 0 ≤ E := by positivity
  have hV0 : 0 ≤ V := le_trans (by positivity) hV
  have hBad' : ∀ i ∈ I, ((Bad i).card : ℝ) ≤ (C i * E) * V := by
    intro i hi
    refine le_trans (hBad i hi) ?_
    gcongr
    · exact hC i hi
    · exact rpow_le_etaII s hX hδ (hc i hi)
  have := offdiag_split 𝒯 S T V hT0 hST hV I Bad (fun i => C i * E) hBad' (C₀ * E)
    (by positivity) hgood
  calc ∑ τ ∈ 𝒯, S τ ≤ T * V * (∑ i ∈ I, C i * E + C₀ * E) := this
    _ = (∑ i ∈ I, C i + C₀) * E * T * V := by rw [← sum_mul]; ring

/-- **The three Lean-checked bad-set exponents of §5 clear `2η_II`**: `lem:torus_2d`
(`9.3795δ`), eq:E_all (`1.99δ`) and `lem:j0_equi` (`0.1595δ - 3(b+η)`, provided the divisor-bound
loss `3(b+η)` is at most `0.159δ`) are all `≥ 0.0005δ`, hence `≥ 2η_II`. -/
theorem offdiag_exponents {δ η b η' : ℝ} (s : ℕ) (hδ : 0 < δ) (hb : 3 * (b + η') ≤ 0.159 * δ) :
    2 * D11Params.etaII δ η s ≤ 9.3795 * δ ∧ 2 * D11Params.etaII δ η s ≤ 1.99 * δ ∧
      2 * D11Params.etaII δ η s ≤ 0.1595 * δ - 3 * (b + η') := by
  have h1 := D11Params.bad_sets_vs_etaII (η := η) s hδ (show (0.0005 : ℝ) ≤ 9.3795 by norm_num)
  have h2 := D11Params.bad_sets_vs_etaII (η := η) s hδ (show (0.0005 : ℝ) ≤ 1.99 by norm_num)
  have h3 := D11Params.bad_sets_vs_etaII (η := η) s hδ (show (0.0005 : ℝ) ≤ 0.0005 by norm_num)
  refine ⟨by linarith, by linarith, by linarith⟩

/-- `vol D m n ≤ |D|(n+1)(3n/m_min)` when `m ≥ m_min` on `D` and `m_min ≤ n`. -/
lemma vol_le (D : Finset (ℤ × ℤ × ℤ)) (m : ℤ × ℤ × ℤ → ℤ) (n : ℕ) (mmin : ℝ) (hmmin : 0 < mmin)
    (hm : ∀ d ∈ D, mmin ≤ m d) (hnm : mmin ≤ n) :
    vol D m n ≤ D.card * ((n : ℝ) + 1) * (3 * n / mmin) := by
  have h1 : 1 ≤ (n : ℝ) / mmin := by rw [le_div_iff₀ hmmin]; linarith
  unfold vol
  calc ∑ d ∈ D, ((n : ℝ) + 1) * (2 * n / m d + 1)
      ≤ ∑ _d ∈ D, ((n : ℝ) + 1) * (3 * n / mmin) := by
        refine sum_le_sum fun d hd => ?_
        have hmd : (0 : ℝ) < m d := lt_of_lt_of_le hmmin (hm d hd)
        have : 2 * (n : ℝ) / m d ≤ 2 * n / mmin := by
          gcongr; exact hm d hd
        have e : 3 * (n : ℝ) / mmin = 2 * n / mmin + n / mmin := by ring
        gcongr
        linarith
    _ = D.card * ((n : ℝ) + 1) * (3 * n / mmin) := by rw [sum_const, nsmul_eq_mul]; ring

/-- **The trivial size of the off-diagonal term** (the normalisation in eq:cs_outer and
Lemma `lem:diag_g0`(2)): with `T ≤ M/q_min`, `q_min = g₀D₁'D̃₂²`, `m_min = D₁'g₀`,
`vol ≤ |𝒟|(n+1)(3n/m_min)`, `|𝒟| ≤ D₁'D̃₂²`, `n ≤ K`, `n + 1 ≤ 2K`:
`D₁'M·T·vol ≤ 6(MK)²/g₀²`. -/
lemma trivial_size {D₁ D₂ g₀ M K T V n Dc : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hg₀ : 0 < g₀)
    (hM : 0 ≤ M) (hT0 : 0 ≤ T) (hn0 : 0 ≤ n) (hDc0 : 0 ≤ Dc)
    (hT : T ≤ M / (g₀ * D₁ * D₂ ^ 2)) (hV : V ≤ Dc * (n + 1) * (3 * n / (D₁ * g₀)))
    (hDc : Dc ≤ D₁ * D₂ ^ 2) (hn1 : n + 1 ≤ 2 * K) (hn : n ≤ K) :
    D₁ * M * T * V ≤ 6 * (M * K) ^ 2 / g₀ ^ 2 := by
  have hK0 : 0 ≤ K := le_trans hn0 hn
  calc D₁ * M * T * V ≤ D₁ * M * (M / (g₀ * D₁ * D₂ ^ 2)) * (Dc * (n + 1) * (3 * n / (D₁ * g₀))) := by
        rcases le_or_gt 0 V with hV0 | hV0
        · gcongr
        · have : D₁ * M * T * V ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hV0.le
          exact le_trans this (by positivity)
    _ ≤ D₁ * M * (M / (g₀ * D₁ * D₂ ^ 2)) * ((D₁ * D₂ ^ 2) * (2 * K) * (3 * K / (D₁ * g₀))) := by
        gcongr
    _ = 6 * (M * K) ^ 2 / g₀ ^ 2 := by field_simp; ring

open scoped Classical in
/-- **The off-diagonal contribution to `|S(D₁', D₂')|²` for one `g₀`, with the saving `X^{-2η_II}`**
(Paper: D11 §5.3, final paragraph, and eq:explicit_eta; eq:cs_outer). `offdiag_assembly` on any
subset `𝒯` of the box (`V = vol`, `|𝒯| ≤ vol` by `card_boxT_le`) combined with `trivial_size`:
if `MK ≤ X`, then `D₁'M·Σ_τ S(τ) ≤ 6(Σ_iC_i + C₀)X^{2-2η_II}/g₀²`. Summing over `g₀ ≤ G₀`
(`Σ g₀^{-2} ≤ 2`) and over the `O((log X)²)` dyadic boxes gives the off-diagonal part of
`|S|² ≪ X^{2-2η_II}(log X)^{O(1)}`. The same caveat as for `offdiag_assembly` applies: the
good-tuple saving and the carry-, `j`- and `2`-bad sets are hypotheses. -/
theorem offdiag_box_total {ι : Type*} (D : Finset (ℤ × ℤ × ℤ)) (m : ℤ × ℤ × ℤ → ℤ) (K₀ : ℤ)
    (n : ℕ) (mmin : ℝ) (hmmin : 0 < mmin) (hm : ∀ d ∈ D, mmin ≤ m d) (hnm : mmin ≤ n)
    (𝒯 : Finset Tup) (h𝒯 : 𝒯 ⊆ boxT D m K₀ n) (S : Tup → ℝ) (T : ℝ) (hT0 : 0 ≤ T)
    (hST : ∀ τ ∈ 𝒯, S τ ≤ T)
    (I : Finset ι) (Bad : ι → Finset Tup) (C c : ι → ℝ) {X δ η : ℝ} (s : ℕ) (hX : 1 ≤ X)
    (hδ : 0 < δ) (hC : ∀ i ∈ I, 0 ≤ C i) (hc : ∀ i ∈ I, 0.0005 ≤ c i)
    (hBad : ∀ i ∈ I, ((Bad i).card : ℝ) ≤ C i * X ^ (-(c i * δ)) * vol D m n)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hgood : ∀ τ ∈ 𝒯, (∀ i ∈ I, τ ∉ Bad i) →
      S τ ≤ T * (C₀ * X ^ (-(2 * D11Params.etaII δ η s))))
    {D₁ D₂ g₀ M K : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hg₀ : 0 < g₀) (hM : 0 ≤ M)
    (hT : T ≤ M / (g₀ * D₁ * D₂ ^ 2)) (hmm : mmin = D₁ * g₀) (hDc : (D.card : ℝ) ≤ D₁ * D₂ ^ 2)
    (hn1 : (n : ℝ) + 1 ≤ 2 * K) (hn : (n : ℝ) ≤ K) (hMK : M * K ≤ X) :
    D₁ * M * ∑ τ ∈ 𝒯, S τ ≤
      6 * (∑ i ∈ I, C i + C₀) * X ^ (2 - 2 * D11Params.etaII δ η s) / g₀ ^ 2 := by
  have hmpos : ∀ d ∈ D, 0 < m d := fun d hd => by
    have := lt_of_lt_of_le hmmin (hm d hd); exact_mod_cast this
  have hV : (𝒯.card : ℝ) ≤ vol D m n :=
    le_trans (by exact_mod_cast card_le_card h𝒯) (card_boxT_le D m K₀ n hmpos)
  have hA := offdiag_assembly 𝒯 S T (vol D m n) hT0 hST hV I Bad C c s hX hδ hC hc hBad C₀ hC₀
    hgood
  set Sc := ∑ i ∈ I, C i + C₀
  have hSc0 : 0 ≤ Sc := add_nonneg (sum_nonneg hC) hC₀
  set E := X ^ (-(2 * D11Params.etaII δ η s))
  have hE0 : 0 ≤ E := by positivity
  have hvl := vol_le D m n mmin hmmin hm hnm
  rw [hmm] at hvl
  have htriv := trivial_size hD₁ hD₂ hg₀ hM hT0 (by positivity) (by positivity) hT hvl hDc hn1 hn
  have hX0 : 0 < X := by linarith
  have hMK2 : (M * K) ^ 2 ≤ X ^ (2 : ℝ) := by
    rw [Real.rpow_two]; exact pow_le_pow_left₀ (mul_nonneg hM (le_trans (by positivity) hn)) hMK 2
  have hsplit : X ^ (2 - 2 * D11Params.etaII δ η s) = X ^ (2 : ℝ) * E := by
    rw [← Real.rpow_add hX0]; ring_nf
  calc D₁ * M * ∑ τ ∈ 𝒯, S τ ≤ D₁ * M * (Sc * E * T * vol D m n) := by
        gcongr
    _ = Sc * E * (D₁ * M * T * vol D m n) := by ring
    _ ≤ Sc * E * (6 * (M * K) ^ 2 / g₀ ^ 2) := by gcongr
    _ ≤ Sc * E * (6 * X ^ (2 : ℝ) / g₀ ^ 2) := by gcongr
    _ = 6 * Sc * X ^ (2 - 2 * D11Params.etaII δ η s) / g₀ ^ 2 := by rw [hsplit]; ring

end D11Section5
end DigitSums

#print axioms DigitSums.D11Section5.card_mult_le
#print axioms DigitSums.D11Section5.fib1_card
#print axioms DigitSums.D11Section5.fib2_card
#print axioms DigitSums.D11Section5.card_boxT_le
#print axioms DigitSums.D11Section5.box_len
#print axioms DigitSums.D11Section5.torus_2d_box
#print axioms DigitSums.D11Section5.card_divtriples
#print axioms DigitSums.D11Section5.mult_U_le
#print axioms DigitSums.D11Section5.vol_ge
#print axioms DigitSums.D11Section5.j0_box
#print axioms DigitSums.D11Section5.j0_box_rpow
#print axioms DigitSums.D11Section5.U_range_DAC
#print axioms DigitSums.D11Section5.lamU_DAC
#print axioms DigitSums.D11Section5.box_over_triples
#print axioms DigitSums.D11Section5.offdiag_split
#print axioms DigitSums.D11Section5.rpow_le_etaII
#print axioms DigitSums.D11Section5.offdiag_assembly
#print axioms DigitSums.D11Section5.offdiag_exponents
#print axioms DigitSums.D11Section5.vol_le
#print axioms DigitSums.D11Section5.trivial_size
#print axioms DigitSums.D11Section5.offdiag_box_total
