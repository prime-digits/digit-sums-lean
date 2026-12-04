import DigitSums.PowerFree

/-!
# Paper IIa, Section 5.1: a shape for every `n` (Lemma `lem:brunshape`)

Paper: `papers/paper-IIa-elementary/two_summands_elementary.tex`, Lemma `lem:brunshape`.

`lemma_brunshape`: for every `n ≥ 65` that is not `2^k - 1` with `k` odd there are
`e ∈ {1, 2, 3}`, `ρ₁, ρ₂ ∈ {1, …, 5}` with `ρ₁, ρ₂ < 2^e`, `d ∈ {-1, 0, 1}` and `M ≥ 1` with
`n = ρ₁ + ρ₂ + 2^e M` such that (a) every `x ≤ M` with `s(x) - s(M - x) = d` gives `a + b = n`
and `s(a) = s(b)` for `a = ρ₁ + 2^e x`, `b = ρ₂ + 2^e (M - x)`; (b) `2^i ∣ a ↔ 2^i ∣ ρ₁` and
`2^i ∣ b ↔ 2^i ∣ ρ₂` for every `i` (the exact power of `2` dividing `a` is the one dividing `ρ₁`),
so `8 ∤ a`, `8 ∤ b`; (c) `N^{(d)}(M) ≥ 2^{L(M)}/(32 √L(M))` and `L(M) ≥ L(n) - 4`.

The proof is the paper's: one of the shapes of Lemma 4 for `n` not of the form `4^j + 1`
(it has `N^{(d)}(M) ≠ 0` because `N_4(n) ≠ 0`), and `(4, 5, 3, 1, 2^{2j-3} - 1)` for `4^j + 1`.
-/

namespace DigitSums

open Finset

/-- For `1 ≤ ρ < 2^e`, `2^i ∣ ρ + 2^e x` exactly when `2^i ∣ ρ`. -/
theorem two_pow_dvd_add_iff {e ρ i : ℕ} (h1 : 1 ≤ ρ) (h2 : ρ < 2 ^ e) (x : ℕ) :
    2 ^ i ∣ ρ + 2 ^ e * x ↔ 2 ^ i ∣ ρ := by
  rcases le_or_gt i e with hi | hi
  · exact Nat.dvd_add_left (Dvd.dvd.mul_right (pow_dvd_pow 2 hi) x)
  · have hlt : ρ < 2 ^ i := h2.trans (Nat.pow_lt_pow_right (by norm_num) hi)
    constructor
    · intro h
      have h' : 2 ^ e ∣ ρ + 2 ^ e * x := (pow_dvd_pow 2 hi.le).trans h
      have := (Nat.dvd_add_left (dvd_mul_right (2 ^ e) x)).1 h'
      have := Nat.le_of_dvd (by omega) this
      omega
    · intro h
      have := Nat.le_of_dvd (by omega) h
      omega

theorem s_two : s 2 = 1 := by
  rw [show (2 : ℕ) = 2 * 1 by norm_num, s_two_mul, s_one]

theorem s_three : s 3 = 2 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 by norm_num, s_two_mul_add_one, s_one]

/-- The shapes of Lemma 4 have `ρ₁, ρ₂ ≥ 1` and `d = s(ρ₂) - s(ρ₁) ∈ {-1, 0, 1}`. -/
theorem shapes_spec' {n : ℕ} {t : ℕ × ℕ × ℕ × ℤ × ℕ} (ht : t ∈ shapes n) :
    1 ≤ t.1 ∧ t.1 ≤ 3 ∧ 1 ≤ t.2.1 ∧ t.2.1 ≤ 3 ∧
      t.2.2.2.1 = (s t.2.1 : ℤ) - s t.1 ∧ -1 ≤ t.2.2.2.1 ∧ t.2.2.2.1 ≤ 1 := by
  unfold shapes at ht
  split_ifs at ht <;>
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht <;>
  rcases ht with rfl | rfl <;>
  simp [s_one, s_two, s_three]

/-- **Lemma `lem:brunshape`**, as stated in the paper. -/
theorem lemma_brunshape {n : ℕ} (hn : 65 ≤ n) (hfam : ¬ ∃ k, Odd k ∧ n = 2 ^ k - 1) :
    ∃ e ρ₁ ρ₂ M : ℕ, ∃ d : ℤ,
      1 ≤ e ∧ e ≤ 3 ∧ 1 ≤ ρ₁ ∧ ρ₁ ≤ 5 ∧ 1 ≤ ρ₂ ∧ ρ₂ ≤ 5 ∧ ρ₁ < 2 ^ e ∧ ρ₂ < 2 ^ e ∧
      -1 ≤ d ∧ d ≤ 1 ∧ 1 ≤ M ∧ n = ρ₁ + ρ₂ + 2 ^ e * M ∧
      -- (a)
      (∀ x ≤ M, (s x : ℤ) - s (M - x) = d →
        (ρ₁ + 2 ^ e * x) + (ρ₂ + 2 ^ e * (M - x)) = n ∧
          s (ρ₁ + 2 ^ e * x) = s (ρ₂ + 2 ^ e * (M - x))) ∧
      -- (b)
      (∀ x ≤ M, (∀ i, 2 ^ i ∣ ρ₁ + 2 ^ e * x ↔ 2 ^ i ∣ ρ₁) ∧
        (∀ i, 2 ^ i ∣ ρ₂ + 2 ^ e * (M - x) ↔ 2 ^ i ∣ ρ₂) ∧
        ¬ 8 ∣ ρ₁ + 2 ^ e * x ∧ ¬ 8 ∣ ρ₂ + 2 ^ e * (M - x)) ∧
      -- (c)
      (2 : ℝ) ^ M.size / (32 * Real.sqrt (M.size : ℝ)) ≤ Nd d M ∧ n.size ≤ M.size + 4 := by
  -- the conclusions (a), (b) and the size bound from the data of a shape
  have common : ∀ e ρ₁ ρ₂ M : ℕ, ∀ d : ℤ, 1 ≤ ρ₁ → ρ₁ ≤ 5 → 1 ≤ ρ₂ → ρ₂ ≤ 5 → ρ₁ < 2 ^ e →
      ρ₂ < 2 ^ e → d = (s ρ₂ : ℤ) - s ρ₁ → n = ρ₁ + ρ₂ + 2 ^ e * M →
      (∀ x ≤ M, (s x : ℤ) - s (M - x) = d →
        (ρ₁ + 2 ^ e * x) + (ρ₂ + 2 ^ e * (M - x)) = n ∧
          s (ρ₁ + 2 ^ e * x) = s (ρ₂ + 2 ^ e * (M - x))) ∧
      (∀ x ≤ M, (∀ i, 2 ^ i ∣ ρ₁ + 2 ^ e * x ↔ 2 ^ i ∣ ρ₁) ∧
        (∀ i, 2 ^ i ∣ ρ₂ + 2 ^ e * (M - x) ↔ 2 ^ i ∣ ρ₂) ∧
        ¬ 8 ∣ ρ₁ + 2 ^ e * x ∧ ¬ 8 ∣ ρ₂ + 2 ^ e * (M - x)) := by
    intro e ρ₁ ρ₂ M d h1 h1' h2 h2' hq1 hq2 hd hnM
    refine ⟨fun x hx hdx => ⟨?_, ?_⟩, fun x _ => ⟨fun i => two_pow_dvd_add_iff h1 hq1 x,
      fun i => two_pow_dvd_add_iff h2 hq2 (M - x), ?_, ?_⟩⟩
    · rw [hnM, Nat.mul_sub]
      have : 2 ^ e * x ≤ 2 ^ e * M := Nat.mul_le_mul_left _ hx
      omega
    · rw [s_add_two_pow_mul hq1, s_add_two_pow_mul hq2]; omega
    · rw [show (8 : ℕ) = 2 ^ 3 by norm_num, two_pow_dvd_add_iff h1 hq1 x]
      intro h; have := Nat.le_of_dvd (by omega) h; omega
    · rw [show (8 : ℕ) = 2 ^ 3 by norm_num, two_pow_dvd_add_iff h2 hq2 (M - x)]
      intro h; have := Nat.le_of_dvd (by omega) h; omega
  by_cases h4 : ∃ j, 1 ≤ j ∧ n = 4 ^ j + 1
  · obtain ⟨j, hj, rfl⟩ := h4
    have hj3 : 3 ≤ j := by
      by_contra h
      interval_cases j <;> norm_num at hn
    set M := 2 ^ (2 * j - 3) - 1
    have hM7 : 7 ≤ M := by
      have : 2 ^ 3 ≤ 2 ^ (2 * j - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [M]; omega
    have hMn : 4 ^ j + 1 = 4 + 5 + 2 ^ 3 * M := by
      have h1 : 4 ^ j = 8 * 2 ^ (2 * j - 3) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, show (8 : ℕ) = 2 ^ 3 by norm_num,
          ← pow_add]
        congr 1; omega
      have h2 : 1 ≤ 2 ^ (2 * j - 3) := Nat.one_le_two_pow
      simp only [M]; omega
    obtain ⟨ha, hb⟩ := common 3 4 5 M 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [s_four, s_five]; norm_num) hMn
    have hnotmer : ¬ ∃ k' : ℕ, M = 2 ^ k' - 1 ∧ ¬ (k' : ℤ) ≡ 1 [ZMOD 2] := by
      intro h; exact Nd_four_pow_ne_zero (by omega) ((Nd_eq_zero_iff (by norm_num) M).2 h)
    refine ⟨3, 4, 5, M, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by omega, hMn, ha, hb,
      Nd_ge (by norm_num) (by omega) hnotmer, ?_⟩
    rw [Nat.size_le]
    have := Nat.lt_size_self M
    rw [pow_add]
    omega
  · -- `n` outside both families of Theorem 1: a shape of Lemma 4 with `N^{(d)}(M) ≠ 0`
    have hN4 : N4 n ≠ 0 := by
      rw [Ne, N4_eq_zero_iff (by omega)]
      rintro (h | h)
      · exact hfam h
      · exact h4 h
    have hex : ∃ t ∈ shapes n, Nd t.2.2.2.1 t.2.2.2.2 ≠ 0 := by
      by_contra h
      push Not at h
      apply hN4
      rw [← sum_shapes_Nd (by omega)]
      exact List.sum_eq_zero (fun y hy => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
        exact h t ht)
    obtain ⟨⟨ρ₁, ρ₂, q, d, M⟩, ht, hNd⟩ := hex
    obtain ⟨hq, hq1, hq2, hnM, h8M, -⟩ := shapes_spec (by omega) ht
    obtain ⟨h1, h1', h2, h2', hd, hd1, hd2⟩ := shapes_spec' ht
    simp only at hq hq1 hq2 hnM h8M h1 h1' h2 h2' hd hd1 hd2 hNd
    have hM1 : 1 ≤ M := by omega
    have hnotmer : ¬ ∃ k' : ℕ, M = 2 ^ k' - 1 ∧ ¬ (k' : ℤ) ≡ d [ZMOD 2] :=
      fun h => hNd ((Nd_eq_zero_iff ⟨hd1, hd2⟩ M).2 h)
    have hbound := Nd_ge ⟨hd1, hd2⟩ hM1 hnotmer
    have hsize : n.size ≤ M.size + 4 := by
      rw [Nat.size_le]
      have := Nat.lt_size_self M
      rw [pow_add]
      omega
    rcases hq with rfl | rfl
    · obtain ⟨ha, hb⟩ := common 1 ρ₁ ρ₂ M d h1 (by omega) h2 (by omega) (by norm_num; omega)
        (by norm_num; omega) hd (by simpa using hnM)
      exact ⟨1, ρ₁, ρ₂, M, d, le_rfl, by norm_num, h1, by omega, h2, by omega,
        by norm_num; omega, by norm_num; omega, hd1, hd2, hM1, by simpa using hnM, ha, hb,
        hbound, hsize⟩
    · obtain ⟨ha, hb⟩ := common 2 ρ₁ ρ₂ M d h1 (by omega) h2 (by omega) (by norm_num; omega)
        (by norm_num; omega) hd (by simpa using hnM)
      exact ⟨2, ρ₁, ρ₂, M, d, by norm_num, by norm_num, h1, by omega, h2, by omega,
        by norm_num; omega, by norm_num; omega, hd1, hd2, hM1, by simpa using hnM, ha, hb,
        hbound, hsize⟩

end DigitSums

#print axioms DigitSums.lemma_brunshape
