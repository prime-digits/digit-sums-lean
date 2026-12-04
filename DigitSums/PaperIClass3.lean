import Mathlib

/-!
# Paper I, class (3) of Proposition `prop:main`, as the proof uses it (F1)

Paper: `papers/paper-I-three-summands/digit_sums_three_primes.tex`, proof of Proposition
`prop:main` (Proposition 6.3), class (3), with Lemma `lem:one` (5.1) (f), (g) and Lemma `lem:rot`
(6.1) (i) as hypotheses; Lemma 6.1 (ii), (iii) are not used. No primes appear: `J` is any complex
function bounded by `R`.

* `class3_abstract`: for a finite set `C` of triples on which the projections to the second and to
  the third coordinate are injective, with `|c₁| ≤ δ` on the first coordinates, `Σ |c₂|² ≤ B₂`,
  `Σ |c₃|² ≤ B₃` and `|J| ≤ R` on `C`:
  `|Σ_{p ∈ C} c₁(p₁) c₂(p₂) c₃(p₃) J(p)| ≤ δ R √(B₂ B₃)`.
* `class3_paper`: the class (3) triples of the paper — nonzero triples of three finite grids `T_i`
  whose distinct points are at least `s` apart (and whose nonzero points are at least `s` from
  `0`), with `|a_j ϑ_i - a_i ϑ_j| ≤ ε` for all pairs, nonzero integer coefficients, `2ε < s` —
  satisfy `|Σ c₁ c₂ c₃ J| ≤ 4 δ R` when `Σ |c₂|² ≤ 4`, `Σ |c₃|² ≤ 4` (Lemma 5.1(f)),
  `|c₁(ϑ)| ≤ δ` for `ϑ ≠ 0` (Lemma 5.1(g)) and `|J| ≤ R` (Lemma 6.1(i)). The injectivity of the
  projections and `ϑ₁ ≠ 0` are proved from the spacing exactly as in the paper's text
  ("two of them would differ by at most `4AP/X`"); the paper's values are `ε = 2AP/X`,
  `s = 2^μ/X` (by `eq:grid`), and `2ε < s` is (C1).
* `class3_paper_const`: with `δ = π g₁ η + ε₀ ≤ 4 G η` ((C2) and `G ≥ 2`), the bound is `16 G η R`,
  the paper's.
-/

namespace DigitSums

open Finset

/-- **The class (3) inequality, abstract form.** -/
theorem class3_abstract {α₁ α₂ α₃ : Type*}
    (C : Finset (α₁ × α₂ × α₃)) (c₁ : α₁ → ℂ) (c₂ : α₂ → ℂ) (c₃ : α₃ → ℂ)
    (J : α₁ × α₂ × α₃ → ℂ) (T₂ : Finset α₂) (T₃ : Finset α₃)
    (hT₂ : ∀ p ∈ C, p.2.1 ∈ T₂) (hT₃ : ∀ p ∈ C, p.2.2 ∈ T₃)
    (hinj₂ : Set.InjOn (fun p : α₁ × α₂ × α₃ => p.2.1) C)
    (hinj₃ : Set.InjOn (fun p : α₁ × α₂ × α₃ => p.2.2) C)
    {δ R B₂ B₃ : ℝ} (hδ0 : 0 ≤ δ) (hR0 : 0 ≤ R) (hδ : ∀ p ∈ C, ‖c₁ p.1‖ ≤ δ)
    (hR : ∀ p ∈ C, ‖J p‖ ≤ R)
    (hB₂ : ∑ x ∈ T₂, ‖c₂ x‖ ^ 2 ≤ B₂) (hB₃ : ∑ x ∈ T₃, ‖c₃ x‖ ^ 2 ≤ B₃) :
    ‖∑ p ∈ C, c₁ p.1 * c₂ p.2.1 * c₃ p.2.2 * J p‖ ≤ δ * R * Real.sqrt (B₂ * B₃) := by
  classical
  -- the square sums over `C` are at most those over `T₂`, `T₃`
  have hsq₂ : ∑ p ∈ C, ‖c₂ p.2.1‖ ^ 2 ≤ B₂ := by
    rw [← sum_image (f := fun x => ‖c₂ x‖ ^ 2) hinj₂]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) hB₂
    intro x hx; obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact hT₂ p hp
  have hsq₃ : ∑ p ∈ C, ‖c₃ p.2.2‖ ^ 2 ≤ B₃ := by
    rw [← sum_image (f := fun x => ‖c₃ x‖ ^ 2) hinj₃]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) hB₃
    intro x hx; obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact hT₃ p hp
  have hB₂0 : 0 ≤ B₂ := le_trans (sum_nonneg (fun _ _ => by positivity)) hB₂
  calc ‖∑ p ∈ C, c₁ p.1 * c₂ p.2.1 * c₃ p.2.2 * J p‖
      ≤ ∑ p ∈ C, ‖c₁ p.1 * c₂ p.2.1 * c₃ p.2.2 * J p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ C, δ * R * (‖c₂ p.2.1‖ * ‖c₃ p.2.2‖) := by
        apply sum_le_sum; intro p hp
        rw [norm_mul, norm_mul, norm_mul,
          show ‖c₁ p.1‖ * ‖c₂ p.2.1‖ * ‖c₃ p.2.2‖ * ‖J p‖ =
            (‖c₁ p.1‖ * ‖J p‖) * (‖c₂ p.2.1‖ * ‖c₃ p.2.2‖) by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hδ p hp) (hR p hp) (norm_nonneg _) hδ0) (by positivity)
    _ = δ * R * ∑ p ∈ C, ‖c₂ p.2.1‖ * ‖c₃ p.2.2‖ := by rw [mul_sum]
    _ ≤ δ * R * (Real.sqrt (∑ p ∈ C, ‖c₂ p.2.1‖ ^ 2) * Real.sqrt (∑ p ∈ C, ‖c₃ p.2.2‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (by positivity)
    _ ≤ δ * R * (Real.sqrt B₂ * Real.sqrt B₃) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (Real.sqrt_le_sqrt hsq₂) (Real.sqrt_le_sqrt hsq₃) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = δ * R * Real.sqrt (B₂ * B₃) := by rw [Real.sqrt_mul hB₂0]

/-- `|a| |x - x'| ≤ 2ε < s` forces `x = x'` on a grid with spacing `s`. -/
theorem grid_eq {a : ℤ} (ha : a ≠ 0) {ε s x x' : ℝ} (hs : 2 * ε < s)
    (hsep : x ≠ x' → s ≤ |x - x'|) (h : |(a : ℝ) * (x - x')| ≤ 2 * ε) : x = x' := by
  by_contra hne
  have h1 : (1 : ℝ) ≤ |(a : ℝ)| := by
    have := Int.one_le_abs ha; exact_mod_cast this
  have h2 := hsep hne
  rw [abs_mul] at h
  nlinarith [abs_nonneg (x - x')]

/-- **Class (3) of Proposition 6.3 (Paper I)**, with Lemma 5.1(f), (g) and Lemma 6.1(i) as
hypotheses and the grid spacing `s > 2ε` ((C1) with `eq:grid`). -/
theorem class3_paper (a : Fin 3 → ℤ) (ha : ∀ i, a i ≠ 0) (T : Fin 3 → Finset ℝ)
    {s ε : ℝ} (hsε : 2 * ε < s)
    (hsep : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → s ≤ |x - y|)
    (hsep0 : ∀ i, ∀ x ∈ T i, x ≠ 0 → s ≤ |x|)
    (c : Fin 3 → ℝ → ℂ) (J : ℝ × ℝ × ℝ → ℂ) {δ R : ℝ} (hδ0 : 0 ≤ δ)
    (hg : ∀ x ∈ T 0, x ≠ 0 → ‖c 0 x‖ ≤ δ)
    (hf₂ : ∑ x ∈ T 1, ‖c 1 x‖ ^ 2 ≤ 4) (hf₃ : ∑ x ∈ T 2, ‖c 2 x‖ ^ 2 ≤ 4)
    (hJ : ∀ p, ‖J p‖ ≤ R) :
    ‖∑ p ∈ (T 0 ×ˢ T 1 ×ˢ T 2).filter (fun p => p ≠ (0, 0, 0) ∧
        |(a 1 : ℝ) * p.1 - a 0 * p.2.1| ≤ ε ∧ |(a 2 : ℝ) * p.1 - a 0 * p.2.2| ≤ ε ∧
        |(a 2 : ℝ) * p.2.1 - a 1 * p.2.2| ≤ ε),
      c 0 p.1 * c 1 p.2.1 * c 2 p.2.2 * J p‖ ≤ 4 * δ * R := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hJ 0)
  set C := (T 0 ×ˢ T 1 ×ˢ T 2).filter (fun p => p ≠ (0, 0, 0) ∧
        |(a 1 : ℝ) * p.1 - a 0 * p.2.1| ≤ ε ∧ |(a 2 : ℝ) * p.1 - a 0 * p.2.2| ≤ ε ∧
        |(a 2 : ℝ) * p.2.1 - a 1 * p.2.2| ≤ ε) with hC
  have memC : ∀ p ∈ C, (p.1 ∈ T 0 ∧ p.2.1 ∈ T 1 ∧ p.2.2 ∈ T 2) ∧ p ≠ (0, 0, 0) ∧
      |(a 1 : ℝ) * p.1 - a 0 * p.2.1| ≤ ε ∧ |(a 2 : ℝ) * p.1 - a 0 * p.2.2| ≤ ε ∧
      |(a 2 : ℝ) * p.2.1 - a 1 * p.2.2| ≤ ε := by
    intro p hp
    simp only [hC, mem_filter, mem_product] at hp
    exact hp
  -- a coordinate within `ε / |a|` of `0` is `0`
  have hsmall : ∀ i, ∀ x ∈ T i, ∀ b : ℤ, b ≠ 0 → |(b : ℝ) * x| ≤ ε → x = 0 := by
    intro i x hx b hb h
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(b : ℝ)| := by have := Int.one_le_abs hb; exact_mod_cast this
    have h2 := hsep0 i x hx hne
    rw [abs_mul] at h
    nlinarith [abs_nonneg x]
  -- the first coordinate is nonzero on class (3)
  have hne0 : ∀ p ∈ C, p.1 ≠ 0 := by
    intro p hp h0
    obtain ⟨⟨_, h1, h2⟩, hne, e01, e02, _⟩ := memC p hp
    have z1 : p.2.1 = 0 := hsmall 1 _ h1 (a 0) (ha 0) (by
      rw [h0, mul_zero, zero_sub, abs_neg] at e01; exact e01)
    have z2 : p.2.2 = 0 := hsmall 2 _ h2 (a 0) (ha 0) (by
      rw [h0, mul_zero, zero_sub, abs_neg] at e02; exact e02)
    exact hne (Prod.ext h0 (Prod.ext z1 z2))
  -- the projections to the second and third coordinates are injective
  have hinj₂ : Set.InjOn (fun p : ℝ × ℝ × ℝ => p.2.1) C := by
    intro p hp q hq hpq
    simp only at hpq
    obtain ⟨⟨p0, _, _⟩, _, ep01, _, ep12⟩ := memC p hp
    obtain ⟨⟨q0, _, _⟩, _, eq01, _, eq12⟩ := memC q hq
    have h0 : p.1 = q.1 := grid_eq (ha 1) hsε (hsep 0 _ p0 _ q0) (by
      have := abs_sub (a 1 * p.1 - a 0 * p.2.1) (a 1 * q.1 - a 0 * q.2.1)
      rw [show (a 1 : ℝ) * p.1 - a 0 * p.2.1 - (a 1 * q.1 - a 0 * q.2.1) = a 1 * (p.1 - q.1) by
        rw [hpq]; ring] at this
      linarith)
    have h2 : p.2.2 = q.2.2 := grid_eq (ha 1) hsε (hsep 2 _ (memC p hp).1.2.2 _ (memC q hq).1.2.2)
      (by
        have := abs_sub (a 2 * p.2.1 - a 1 * p.2.2) (a 2 * q.2.1 - a 1 * q.2.2)
        rw [show (a 2 : ℝ) * p.2.1 - a 1 * p.2.2 - (a 2 * q.2.1 - a 1 * q.2.2) =
          -(a 1 * (p.2.2 - q.2.2)) by rw [hpq]; ring, abs_neg] at this
        linarith)
    exact Prod.ext h0 (Prod.ext hpq h2)
  have hinj₃ : Set.InjOn (fun p : ℝ × ℝ × ℝ => p.2.2) C := by
    intro p hp q hq hpq
    simp only at hpq
    obtain ⟨⟨p0, p1, _⟩, _, _, ep02, ep12⟩ := memC p hp
    obtain ⟨⟨q0, q1, _⟩, _, _, eq02, eq12⟩ := memC q hq
    have h0 : p.1 = q.1 := grid_eq (ha 2) hsε (hsep 0 _ p0 _ q0) (by
      have := abs_sub (a 2 * p.1 - a 0 * p.2.2) (a 2 * q.1 - a 0 * q.2.2)
      rw [show (a 2 : ℝ) * p.1 - a 0 * p.2.2 - (a 2 * q.1 - a 0 * q.2.2) = a 2 * (p.1 - q.1) by
        rw [hpq]; ring] at this
      linarith)
    have h1 : p.2.1 = q.2.1 := grid_eq (ha 2) hsε (hsep 1 _ p1 _ q1) (by
      have := abs_sub (a 2 * p.2.1 - a 1 * p.2.2) (a 2 * q.2.1 - a 1 * q.2.2)
      rw [show (a 2 : ℝ) * p.2.1 - a 1 * p.2.2 - (a 2 * q.2.1 - a 1 * q.2.2) =
        a 2 * (p.2.1 - q.2.1) by rw [hpq]; ring] at this
      linarith)
    exact Prod.ext h0 (Prod.ext h1 hpq)
  have h := class3_abstract C (c 0) (c 1) (c 2) J (T 1) (T 2)
    (fun p hp => (memC p hp).1.2.1) (fun p hp => (memC p hp).1.2.2) hinj₂ hinj₃ hδ0 hR0
    (fun p hp => hg _ (memC p hp).1.1 (hne0 p hp)) (fun p _ => hJ p) hf₂ hf₃
  rw [show (4 : ℝ) * 4 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  linarith

/-- With `δ = π g₁ η + ε₀ ≤ 4 G η` ((C2) and `G ≥ 2`), class (3) contributes at most `16 G η R`. -/
theorem class3_paper_const (a : Fin 3 → ℤ) (ha : ∀ i, a i ≠ 0) (T : Fin 3 → Finset ℝ)
    {s ε : ℝ} (hsε : 2 * ε < s)
    (hsep : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≠ y → s ≤ |x - y|)
    (hsep0 : ∀ i, ∀ x ∈ T i, x ≠ 0 → s ≤ |x|)
    (c : Fin 3 → ℝ → ℂ) (J : ℝ × ℝ × ℝ → ℂ) {δ R G η : ℝ} (hδ0 : 0 ≤ δ)
    (hδG : δ ≤ 4 * G * η)
    (hg : ∀ x ∈ T 0, x ≠ 0 → ‖c 0 x‖ ≤ δ)
    (hf₂ : ∑ x ∈ T 1, ‖c 1 x‖ ^ 2 ≤ 4) (hf₃ : ∑ x ∈ T 2, ‖c 2 x‖ ^ 2 ≤ 4)
    (hJ : ∀ p, ‖J p‖ ≤ R) :
    ‖∑ p ∈ (T 0 ×ˢ T 1 ×ˢ T 2).filter (fun p => p ≠ (0, 0, 0) ∧
        |(a 1 : ℝ) * p.1 - a 0 * p.2.1| ≤ ε ∧ |(a 2 : ℝ) * p.1 - a 0 * p.2.2| ≤ ε ∧
        |(a 2 : ℝ) * p.2.1 - a 1 * p.2.2| ≤ ε),
      c 0 p.1 * c 1 p.2.1 * c 2 p.2.2 * J p‖ ≤ 16 * G * η * R := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hJ 0)
  have h := class3_paper a ha T hsε hsep hsep0 c J hδ0 hg hf₂ hf₃ hJ
  nlinarith

/-! ### Systems: the draft's Proposition 6.3′, class (3) -/

/-- `Σ_{ϑ ∈ K} ∏_{j ∈ S} |c_j(ϑ_j)|² ≤ ∏_{j ∈ S} Σ_{y ∈ Θ_j} |c_j(y)|²` when `ϑ ↦ ϑ|_S` is
injective on `K` and `ϑ_j ∈ Θ_j`. -/
theorem sum_block_sq_le {t : ℕ} {α : Type*} (K : Finset (Fin t → α))
    (c : Fin t → α → ℂ) (Θ : Fin t → Finset α) (hΘ : ∀ ϑ ∈ K, ∀ i, ϑ i ∈ Θ i)
    (S : Finset (Fin t)) (hinj : Set.InjOn (fun ϑ : Fin t → α => fun j : S => ϑ j) K) :
    ∑ ϑ ∈ K, ∏ j ∈ S, ‖c j (ϑ j)‖ ^ 2 ≤ ∏ j ∈ S, ∑ y ∈ Θ j, ‖c j y‖ ^ 2 := by
  classical
  have e1 : ∀ ϑ : Fin t → α, ∏ j ∈ S, ‖c j (ϑ j)‖ ^ 2 =
      ∏ j : S, ‖c j ((fun j : S => ϑ j) j)‖ ^ 2 := fun ϑ => (prod_coe_sort S _).symm
  simp only [e1]
  rw [← sum_image (f := fun y : S → α => ∏ j : S, ‖c j (y j)‖ ^ 2) hinj,
    ← prod_coe_sort S (fun j => ∑ y ∈ Θ j, ‖c j y‖ ^ 2), prod_univ_sum]
  apply sum_le_sum_of_subset_of_nonneg
  · intro y hy
    obtain ⟨ϑ, hϑ, rfl⟩ := mem_image.1 hy
    rw [Fintype.mem_piFinset]
    intro j; exact hΘ ϑ hϑ j
  · intro _ _ _; positivity

/-- **Class (3) for systems, abstract form** (the draft's Proposition 6.3′): for each nonzero close
vector `ϑ ∈ K` an index `i₀(ϑ) ∈ I_A` with `|c_{i₀}(ϑ_{i₀})| ≤ δ`; for each `i ∈ I_A` two disjoint
blocks `S₁(i)`, `S₂(i)` of `d` indices avoiding `i` on which `ϑ ↦ ϑ|_{S_j}` is injective on `K`;
`Σ_y |c_i(y)|² ≤ 4` for every `i`; `|J| ≤ R` on `K`. Then
`|Σ_{ϑ ∈ K} ∏_i c_i(ϑ_i) J(ϑ)| ≤ |I_A| δ 2^{t-1-2d} 4^d R`. The draft's Lemma 6.1′ (v) (the index
`i₀ ∈ I_A`) and (iv) (injectivity on the blocks) are hypotheses here, not derived; see
`PaperIPairing.lean` for (iii)–(v) from the close-vector relations. -/
theorem class3_systems_abstract {t : ℕ} {α : Type*}
    (K : Finset (Fin t → α)) (c : Fin t → α → ℂ) (J : (Fin t → α) → ℂ) (Θ : Fin t → Finset α)
    (hΘ : ∀ ϑ ∈ K, ∀ i, ϑ i ∈ Θ i) (IA : Finset (Fin t)) (i0 : (Fin t → α) → Fin t)
    (hi0 : ∀ ϑ ∈ K, i0 ϑ ∈ IA) (S₁ S₂ : Fin t → Finset (Fin t)) {d : ℕ}
    (hdisj : ∀ i ∈ IA, Disjoint (S₁ i) (S₂ i)) (hn₁ : ∀ i ∈ IA, i ∉ S₁ i)
    (hn₂ : ∀ i ∈ IA, i ∉ S₂ i) (hc₁ : ∀ i ∈ IA, (S₁ i).card = d)
    (hc₂ : ∀ i ∈ IA, (S₂ i).card = d)
    (hinj₁ : ∀ i ∈ IA, Set.InjOn (fun ϑ : Fin t → α => fun j : S₁ i => ϑ j) K)
    (hinj₂ : ∀ i ∈ IA, Set.InjOn (fun ϑ : Fin t → α => fun j : S₂ i => ϑ j) K)
    {δ R : ℝ} (hδ0 : 0 ≤ δ) (hR0 : 0 ≤ R) (hδ : ∀ ϑ ∈ K, ‖c (i0 ϑ) (ϑ (i0 ϑ))‖ ≤ δ)
    (hR : ∀ ϑ ∈ K, ‖J ϑ‖ ≤ R) (hf : ∀ i, ∑ y ∈ Θ i, ‖c i y‖ ^ 2 ≤ 4) :
    ‖∑ ϑ ∈ K, (∏ i, c i (ϑ i)) * J ϑ‖ ≤ IA.card * δ * 2 ^ (t - 1 - 2 * d) * 4 ^ d * R := by
  classical
  -- every coefficient on the grid is at most `2`
  have h2 : ∀ i, ∀ y ∈ Θ i, ‖c i y‖ ≤ 2 := by
    intro i y hy
    have h1 : ‖c i y‖ ^ 2 ≤ 4 :=
      (single_le_sum (f := fun y => ‖c i y‖ ^ 2) (fun _ _ => by positivity) hy).trans (hf i)
    nlinarith [norm_nonneg (c i y)]
  -- one fixed `i ∈ I_A`
  have hone : ∀ i ∈ IA, ∑ ϑ ∈ K.filter (fun ϑ => i0 ϑ = i), ‖∏ j, c j (ϑ j)‖ ≤
      δ * 2 ^ (t - 1 - 2 * d) * 4 ^ d := by
    intro i hi
    set P₁ : (Fin t → α) → ℝ := fun ϑ => ∏ j ∈ S₁ i, ‖c j (ϑ j)‖ with hP₁
    set P₂ : (Fin t → α) → ℝ := fun ϑ => ∏ j ∈ S₂ i, ‖c j (ϑ j)‖ with hP₂
    set T := insert i (S₁ i ∪ S₂ i) with hT
    have hTi : i ∉ S₁ i ∪ S₂ i := by rw [mem_union, not_or]; exact ⟨hn₁ i hi, hn₂ i hi⟩
    have hTcard : (univ \ T).card = t - 1 - 2 * d := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hT, card_insert_of_notMem hTi,
        card_union_of_disjoint (hdisj i hi), hc₁ i hi, hc₂ i hi]
      omega
    have hpt : ∀ ϑ ∈ K.filter (fun ϑ => i0 ϑ = i), ‖∏ j, c j (ϑ j)‖ ≤
        δ * 2 ^ (t - 1 - 2 * d) * (P₁ ϑ * P₂ ϑ) := by
      intro ϑ hϑ
      rw [mem_filter] at hϑ
      rw [norm_prod, ← prod_sdiff (subset_univ T), hT, prod_insert hTi,
        prod_union (hdisj i hi)]
      have hrest : ∏ j ∈ univ \ insert i (S₁ i ∪ S₂ i), ‖c j (ϑ j)‖ ≤ 2 ^ (t - 1 - 2 * d) := by
        rw [← hTcard, hT, ← prod_const]
        exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => h2 j _ (hΘ ϑ hϑ.1 j))
      have hci : ‖c i (ϑ i)‖ ≤ δ := by rw [← hϑ.2]; exact hδ ϑ hϑ.1
      have hP0 : 0 ≤ P₁ ϑ * P₂ ϑ := mul_nonneg (prod_nonneg (fun _ _ => norm_nonneg _))
        (prod_nonneg (fun _ _ => norm_nonneg _))
      calc (∏ j ∈ univ \ insert i (S₁ i ∪ S₂ i), ‖c j (ϑ j)‖) *
            (‖c i (ϑ i)‖ * ((∏ j ∈ S₁ i, ‖c j (ϑ j)‖) * ∏ j ∈ S₂ i, ‖c j (ϑ j)‖))
          ≤ 2 ^ (t - 1 - 2 * d) * (δ * (P₁ ϑ * P₂ ϑ)) :=
            mul_le_mul hrest (mul_le_mul_of_nonneg_right hci hP0)
              (mul_nonneg (norm_nonneg _) hP0) (by positivity)
        _ = δ * 2 ^ (t - 1 - 2 * d) * (P₁ ϑ * P₂ ϑ) := by ring
    have hsq₁ := sum_block_sq_le K c Θ hΘ (S₁ i) (hinj₁ i hi)
    have hsq₂ := sum_block_sq_le K c Θ hΘ (S₂ i) (hinj₂ i hi)
    have h4₁ : ∏ j ∈ S₁ i, ∑ y ∈ Θ j, ‖c j y‖ ^ 2 ≤ 4 ^ d := by
      rw [← hc₁ i hi, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => by positivity)) (fun j _ => hf j)
    have h4₂ : ∏ j ∈ S₂ i, ∑ y ∈ Θ j, ‖c j y‖ ^ 2 ≤ 4 ^ d := by
      rw [← hc₂ i hi, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => sum_nonneg (fun _ _ => by positivity)) (fun j _ => hf j)
    have hP₁sq : ∀ ϑ, P₁ ϑ ^ 2 = ∏ j ∈ S₁ i, ‖c j (ϑ j)‖ ^ 2 := fun ϑ => by rw [hP₁, prod_pow]
    have hP₂sq : ∀ ϑ, P₂ ϑ ^ 2 = ∏ j ∈ S₂ i, ‖c j (ϑ j)‖ ^ 2 := fun ϑ => by rw [hP₂, prod_pow]
    have hCS : ∑ ϑ ∈ K, P₁ ϑ * P₂ ϑ ≤ 4 ^ d := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      simp only [hP₁sq, hP₂sq]
      calc Real.sqrt (∑ ϑ ∈ K, ∏ j ∈ S₁ i, ‖c j (ϑ j)‖ ^ 2) *
            Real.sqrt (∑ ϑ ∈ K, ∏ j ∈ S₂ i, ‖c j (ϑ j)‖ ^ 2)
          ≤ Real.sqrt (4 ^ d) * Real.sqrt (4 ^ d) :=
            mul_le_mul (Real.sqrt_le_sqrt (hsq₁.trans h4₁)) (Real.sqrt_le_sqrt (hsq₂.trans h4₂))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 4 ^ d := Real.mul_self_sqrt (by positivity)
    calc ∑ ϑ ∈ K.filter (fun ϑ => i0 ϑ = i), ‖∏ j, c j (ϑ j)‖
        ≤ ∑ ϑ ∈ K.filter (fun ϑ => i0 ϑ = i), δ * 2 ^ (t - 1 - 2 * d) * (P₁ ϑ * P₂ ϑ) :=
          sum_le_sum hpt
      _ ≤ ∑ ϑ ∈ K, δ * 2 ^ (t - 1 - 2 * d) * (P₁ ϑ * P₂ ϑ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun ϑ _ _ => mul_nonneg
            (by positivity) (mul_nonneg (prod_nonneg (fun _ _ => norm_nonneg _))
              (prod_nonneg (fun _ _ => norm_nonneg _))))
      _ = δ * 2 ^ (t - 1 - 2 * d) * ∑ ϑ ∈ K, P₁ ϑ * P₂ ϑ := by rw [mul_sum]
      _ ≤ δ * 2 ^ (t - 1 - 2 * d) * 4 ^ d := mul_le_mul_of_nonneg_left hCS (by positivity)
  calc ‖∑ ϑ ∈ K, (∏ i, c i (ϑ i)) * J ϑ‖
      ≤ ∑ ϑ ∈ K, ‖∏ i, c i (ϑ i)‖ * R := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun ϑ hϑ => ?_)
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hR ϑ hϑ) (norm_nonneg _)
    _ = (∑ i ∈ IA, ∑ ϑ ∈ K.filter (fun ϑ => i0 ϑ = i), ‖∏ j, c j (ϑ j)‖) * R := by
        rw [← sum_mul, sum_fiberwise_of_maps_to hi0]
    _ ≤ (∑ _i ∈ IA, δ * 2 ^ (t - 1 - 2 * d) * 4 ^ d) * R :=
        mul_le_mul_of_nonneg_right (sum_le_sum hone) hR0
    _ = IA.card * δ * 2 ^ (t - 1 - 2 * d) * 4 ^ d * R := by rw [sum_const, nsmul_eq_mul]; ring

/-- With `|I_A| = d` and `δ = π g η + ε₀ ≤ 4 G η`, class (3) contributes at most
`c₃ G η R`, `c₃ = d 2^{t-1-2d} 4^{d+1}`, the draft's constant. Lemma 6.1′ (iv), (v) are
hypotheses, as in `class3_systems_abstract`. -/
theorem class3_systems_const {t : ℕ} {α : Type*}
    (K : Finset (Fin t → α)) (c : Fin t → α → ℂ) (J : (Fin t → α) → ℂ) (Θ : Fin t → Finset α)
    (hΘ : ∀ ϑ ∈ K, ∀ i, ϑ i ∈ Θ i) (IA : Finset (Fin t)) (i0 : (Fin t → α) → Fin t)
    (hi0 : ∀ ϑ ∈ K, i0 ϑ ∈ IA) (S₁ S₂ : Fin t → Finset (Fin t)) {d : ℕ} (hIA : IA.card = d)
    (hdisj : ∀ i ∈ IA, Disjoint (S₁ i) (S₂ i)) (hn₁ : ∀ i ∈ IA, i ∉ S₁ i)
    (hn₂ : ∀ i ∈ IA, i ∉ S₂ i) (hc₁ : ∀ i ∈ IA, (S₁ i).card = d)
    (hc₂ : ∀ i ∈ IA, (S₂ i).card = d)
    (hinj₁ : ∀ i ∈ IA, Set.InjOn (fun ϑ : Fin t → α => fun j : S₁ i => ϑ j) K)
    (hinj₂ : ∀ i ∈ IA, Set.InjOn (fun ϑ : Fin t → α => fun j : S₂ i => ϑ j) K)
    {δ R G η : ℝ} (hδ0 : 0 ≤ δ) (hR0 : 0 ≤ R) (hδG : δ ≤ 4 * G * η)
    (hδ : ∀ ϑ ∈ K, ‖c (i0 ϑ) (ϑ (i0 ϑ))‖ ≤ δ)
    (hR : ∀ ϑ ∈ K, ‖J ϑ‖ ≤ R) (hf : ∀ i, ∑ y ∈ Θ i, ‖c i y‖ ^ 2 ≤ 4) :
    ‖∑ ϑ ∈ K, (∏ i, c i (ϑ i)) * J ϑ‖ ≤ d * 2 ^ (t - 1 - 2 * d) * 4 ^ (d + 1) * G * η * R := by
  classical
  have h := class3_systems_abstract K c J Θ hΘ IA i0 hi0 S₁ S₂ hdisj hn₁ hn₂ hc₁ hc₂ hinj₁ hinj₂
    hδ0 hR0 hδ hR hf
  rw [hIA] at h
  have hpos : (0 : ℝ) ≤ d * 2 ^ (t - 1 - 2 * d) * 4 ^ d * R := by positivity
  calc _ ≤ (d : ℝ) * δ * 2 ^ (t - 1 - 2 * d) * 4 ^ d * R := h
    _ = δ * ((d : ℝ) * 2 ^ (t - 1 - 2 * d) * 4 ^ d * R) := by ring
    _ ≤ (4 * G * η) * ((d : ℝ) * 2 ^ (t - 1 - 2 * d) * 4 ^ d * R) :=
        mul_le_mul_of_nonneg_right hδG hpos
    _ = d * 2 ^ (t - 1 - 2 * d) * 4 ^ (d + 1) * G * η * R := by ring

end DigitSums

#print axioms DigitSums.class3_abstract
#print axioms DigitSums.grid_eq
#print axioms DigitSums.sum_block_sq_le
#print axioms DigitSums.class3_paper
#print axioms DigitSums.class3_paper_const
#print axioms DigitSums.class3_systems_abstract
#print axioms DigitSums.class3_systems_const
