import Mathlib

/-!
# Paper I, Lemma 6.1 (ii), Claim 2: the pairing (F2)

Paper: `papers/paper-I-three-summands/digit_sums_three_primes.tex`, proof of Lemma `lem:rot`
(Lemma 6.1), part (ii), Claim 2.

`𝔐'` is the set of real `φ` with `|φ - b/q| ≤ ε` for some integers `b` and `1 ≤ q ≤ D`
(`InMprime`; the paper's `ε = P/X`, `D = ⌊GP⌋`, which gives the same set; the paper's (C1)
with `1/(GP)² ≤ 1/⌊GP⌋²` gives `hC1`). If `|a_i|, |a_j| ≤ A`, `|ϑ_i|, |ϑ_j| ≤ F` and
`2AF + 2Aε < 1/D²` (condition (C1), with `F = 3KH2^{-μ}`), and `|a_j ϑ_i - a_i ϑ_j| > 2Aε`, then
for every `θ` at most one of `a_i θ + ϑ_i`, `a_j θ + ϑ_j` lies in `𝔐'` (`pairing`). The proof is
the paper's: the rational `a_j b/q - a_i b'/q'` has denominator dividing `q q' ≤ D²` and absolute
value below `1/D²`, so it is `0`.
-/

namespace DigitSums

/-- `φ ∈ 𝔐'`: within `ε` of a fraction with denominator at most `D`. -/
def InMprime (D : ℕ) (ε φ : ℝ) : Prop := ∃ b : ℤ, ∃ q : ℕ, 1 ≤ q ∧ q ≤ D ∧ |φ - b / q| ≤ ε

/-- **Lemma 6.1 (ii), Claim 2.** -/
theorem pairing {D : ℕ} {ε A F : ℝ} {ai aj : ℤ} {ϑi ϑj : ℝ} (hai : |(ai : ℝ)| ≤ A)
    (haj : |(aj : ℝ)| ≤ A) (hϑi : |ϑi| ≤ F) (hϑj : |ϑj| ≤ F)
    (hC1 : 2 * A * F + 2 * A * ε < 1 / ((D : ℝ) ^ 2))
    (hfar : 2 * A * ε < |(aj : ℝ) * ϑi - ai * ϑj|) (θ : ℝ) :
    ¬ (InMprime D ε (ai * θ + ϑi) ∧ InMprime D ε (aj * θ + ϑj)) := by
  rintro ⟨⟨b, q, hq1, hqD, hb⟩, ⟨b', q', hq1', hqD', hb'⟩⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  set e := ai * θ + ϑi - b / q with he
  set e' := aj * θ + ϑj - b' / q' with he'
  -- the integer numerator
  set m : ℤ := aj * b * q' - ai * b' * q with hm
  have hr : (aj : ℝ) * (b / q) - ai * (b' / q') = m / (q * q') := by
    rw [hm]; push_cast; field_simp
  have hid : (aj : ℝ) * ϑi - ai * ϑj = m / (q * q') + (aj * e - ai * e') := by
    rw [← hr, he, he']; ring
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hai
  have hee : |(aj : ℝ) * e - ai * e'| ≤ 2 * A * ε := by
    calc |(aj : ℝ) * e - ai * e'| ≤ |(aj : ℝ)| * |e| + |(ai : ℝ)| * |e'| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ A * ε + A * ε := add_le_add (mul_le_mul haj hb (abs_nonneg _) hA0)
          (mul_le_mul hai hb' (abs_nonneg _) hA0)
      _ = 2 * A * ε := by ring
  have hlin : |(aj : ℝ) * ϑi - ai * ϑj| ≤ 2 * A * F := by
    calc |(aj : ℝ) * ϑi - ai * ϑj| ≤ |(aj : ℝ)| * |ϑi| + |(ai : ℝ)| * |ϑj| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ A * F + A * F := add_le_add (mul_le_mul haj hϑi (abs_nonneg _) hA0)
          (mul_le_mul hai hϑj (abs_nonneg _) hA0)
      _ = 2 * A * F := by ring
  -- `|m/(q q')| < 1/D² ≤ 1/(q q')`, so `m = 0`
  have hsmall : |(m : ℝ) / (q * q')| < 1 / (q * q') := by
    have h1 : |(m : ℝ) / (q * q')| ≤ 2 * A * F + 2 * A * ε := by
      have : (m : ℝ) / (q * q') = ((aj : ℝ) * ϑi - ai * ϑj) - (aj * e - ai * e') := by
        rw [hid]; ring
      rw [this]
      exact (abs_sub _ _).trans (add_le_add hlin hee)
    have h2 : 1 / ((D : ℝ) ^ 2) ≤ 1 / (q * q') := by
      apply one_div_le_one_div_of_le (by positivity)
      have hqD'' : (q : ℝ) ≤ D := by exact_mod_cast hqD
      have hqD''' : (q' : ℝ) ≤ D := by exact_mod_cast hqD'
      nlinarith
    linarith
  have hm0 : m = 0 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * q'),
      div_lt_div_iff_of_pos_right (by positivity)] at hsmall
    have : |m| < 1 := by exact_mod_cast hsmall
    exact Int.abs_lt_one_iff.1 this
  rw [hm0, Int.cast_zero, zero_div, zero_add] at hid
  rw [hid] at hfar
  linarith

/-! ### The draft's Lemma 6.1′ (iii)–(v), from Cramer relations (F2) -/

/-- `ϑ` is *close*: `|Σ_i c_i ϑ_i| ≤ τ` for every relation `c ∈ ℜ`. -/
def IsClose {t : ℕ} (Rel : Finset (Fin t → ℤ)) (τ : ℝ) (ϑ : Fin t → ℝ) : Prop :=
  ∀ c ∈ Rel, |∑ i, (c i : ℝ) * ϑ i| ≤ τ

/-- **Lemma 6.1′ (iv)**: if for every `j ∉ S` some relation `c ∈ ℜ` has support in `S ∪ {j}` and
`|c_j| ≥ 1` (Cramer relations (R1), (R2)), and distinct points of each grid `Θ_j` are at least
`s > 2τ` apart, then two close vectors with the same coordinates on `S` are equal. -/
theorem close_injective {t : ℕ} (Rel : Finset (Fin t → ℤ)) {τ s : ℝ} (hτs : 2 * τ < s)
    (Θ : Fin t → Set ℝ) (hsep : ∀ j, ∀ x ∈ Θ j, ∀ y ∈ Θ j, x ≠ y → s ≤ |x - y|)
    (S : Finset (Fin t))
    (hrel : ∀ j ∉ S, ∃ c ∈ Rel, (∀ i, i ∉ S → i ≠ j → c i = 0) ∧ c j ≠ 0)
    {ϑ ϑ' : Fin t → ℝ} (hϑ : ∀ i, ϑ i ∈ Θ i) (hϑ' : ∀ i, ϑ' i ∈ Θ i)
    (hc : IsClose Rel τ ϑ) (hc' : IsClose Rel τ ϑ') (hS : ∀ i ∈ S, ϑ i = ϑ' i) : ϑ = ϑ' := by
  funext j
  by_cases hj : j ∈ S
  · exact hS j hj
  obtain ⟨c, hcR, hsupp, hcj⟩ := hrel j hj
  have hdiff : (c j : ℝ) * (ϑ j - ϑ' j) =
      ∑ i, (c i : ℝ) * ϑ i - ∑ i, (c i : ℝ) * ϑ' i := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    rw [Finset.sum_eq_zero (fun i hi => by
      rw [Finset.mem_erase] at hi
      by_cases his : i ∈ S
      · rw [hS i his]; ring
      · rw [hsupp i his hi.1]; simp)]
    ring
  have h1 : |(c j : ℝ)| * |ϑ j - ϑ' j| ≤ 2 * τ := by
    rw [← abs_mul, hdiff]
    have := abs_sub (∑ i, (c i : ℝ) * ϑ i) (∑ i, (c i : ℝ) * ϑ' i)
    linarith [hc c hcR, hc' c hcR]
  have hcj1 : (1 : ℝ) ≤ |(c j : ℝ)| := by have := Int.one_le_abs hcj; exact_mod_cast this
  by_contra hne
  have := hsep j _ (hϑ j) _ (hϑ' j) hne
  nlinarith [abs_nonneg (ϑ j - ϑ' j)]

/-- **Lemma 6.1′ (iii)**: a close vector vanishing on a block `S` (as in (iv)) is `0`, when
`0 ∈ Θ_j` for every `j`. -/
theorem close_zero_of_block {t : ℕ} (Rel : Finset (Fin t → ℤ)) {τ s : ℝ} (hτs : 2 * τ < s)
    (hτ0 : 0 ≤ τ) (Θ : Fin t → Set ℝ) (hsep : ∀ j, ∀ x ∈ Θ j, ∀ y ∈ Θ j, x ≠ y → s ≤ |x - y|)
    (h0 : ∀ j, (0 : ℝ) ∈ Θ j) (S : Finset (Fin t))
    (hrel : ∀ j ∉ S, ∃ c ∈ Rel, (∀ i, i ∉ S → i ≠ j → c i = 0) ∧ c j ≠ 0)
    {ϑ : Fin t → ℝ} (hϑ : ∀ i, ϑ i ∈ Θ i) (hc : IsClose Rel τ ϑ) (hS : ∀ i ∈ S, ϑ i = 0) :
    ϑ = 0 :=
  close_injective Rel hτs Θ hsep S hrel hϑ (fun i => h0 i) hc
    (fun c _ => by simp [hτ0]) (fun i hi => by rw [hS i hi]; rfl)

/-- **Lemma 6.1′ (v), the step from a relation**: if `ϑ` is close, `ϑ_j = 0` for `j < i₀`, and some
relation in `ℜ` has support in `{j ≤ i₀}` with `c_{i₀} ≠ 0`, then `ϑ_{i₀} = 0` (non-zero points of
`Θ_{i₀}` are at least `s > τ` from `0`). The relation comes from the linear algebra of the draft's
proof (`PaperICramer.lean`: `lemma61v_cramer`, `block_exists`, `lemma61v_full`). -/
theorem close_least_index {t : ℕ} (Rel : Finset (Fin t → ℤ)) {τ s : ℝ} (hτs : τ < s)
    (Θ : Fin t → Set ℝ) (hsep0 : ∀ j, ∀ x ∈ Θ j, x ≠ 0 → s ≤ |x|) {ϑ : Fin t → ℝ}
    (hϑ : ∀ i, ϑ i ∈ Θ i) (hc : IsClose Rel τ ϑ) {i₀ : Fin t} (hbelow : ∀ j, j < i₀ → ϑ j = 0)
    {c : Fin t → ℤ} (hcR : c ∈ Rel) (hsupp : ∀ i, i₀ < i → c i = 0) (hci : c i₀ ≠ 0) :
    ϑ i₀ = 0 := by
  have hsum : ∑ i, (c i : ℝ) * ϑ i = (c i₀ : ℝ) * ϑ i₀ := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
    rw [Finset.sum_eq_zero (fun i hi => by
      rw [Finset.mem_erase] at hi
      rcases lt_or_gt_of_ne hi.1 with h | h
      · rw [hbelow i h]; ring
      · rw [hsupp i h]; simp), zero_add]
  have h1 := hc c hcR
  rw [hsum, abs_mul] at h1
  have hcj1 : (1 : ℝ) ≤ |(c i₀ : ℝ)| := by have := Int.one_le_abs hci; exact_mod_cast this
  by_contra hne
  have := hsep0 i₀ _ (hϑ i₀) hne
  nlinarith [abs_nonneg (ϑ i₀)]

end DigitSums

#print axioms DigitSums.pairing
#print axioms DigitSums.close_injective
#print axioms DigitSums.close_zero_of_block
#print axioms DigitSums.close_least_index
