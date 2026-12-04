import Mathlib
import DigitSums.Obstructions

/-!
# The integer classification of Paper IIa (Section 2, "The chain of carries")

Paper: `papers/paper-IIa-elementary/two_summands_elementary.tex`.

* `Nd d M` is `N^{(d)}(M)`, the number of `x ∈ {0, …, M}` with `s x - s (M - x) = d`.
* `N4 n` is `N_4(n)`, the number of ordered pairs `(a, b)` of positive integers with `a + b = n`,
  `4 ∤ a`, `4 ∤ b` and `s a = s b`.

Main results in this part of the file:

* `Nd_eq_zero_iff` (Lemma 3, qualitative): for `d ∈ {-1, 0, 1}`, `N^{(d)}(M) = 0` exactly when
  `M = 2^k - 1` with `k ≢ d (mod 2)`.
* `N4_eq_shapes_*` (Lemma 4): `N_4(n)` is the sum of the `N^{(d)}(M)` of the shapes.
* `N4_eq_zero_iff` (Theorem 1(i), the "exactly when" form): for `n ≥ 1`, `N_4(n) = 0` exactly
  when `n = 2^k - 1` with `k` odd or `n = 4^j + 1` with `j ≥ 1`.
-/

namespace DigitSums

open Finset

/-! ### Digit sums of small shifts -/

theorem s_one : s 1 = 1 := by
  simpa using s_two_mul_add_one 0

theorem s_four_mul (x : ℕ) : s (4 * x) = s x := by
  rw [show 4 * x = 2 * (2 * x) by ring, s_two_mul, s_two_mul]

theorem s_four_mul_add_one (x : ℕ) : s (4 * x + 1) = s x + 1 := by
  rw [show 4 * x + 1 = 2 * (2 * x) + 1 by ring, s_two_mul_add_one, s_two_mul]

theorem s_four_mul_add_two (x : ℕ) : s (4 * x + 2) = s x + 1 := by
  rw [show 4 * x + 2 = 2 * (2 * x + 1) by ring, s_two_mul, s_two_mul_add_one]

theorem s_four_mul_add_three (x : ℕ) : s (4 * x + 3) = s x + 2 := by
  rw [show 4 * x + 3 = 2 * (2 * x + 1) + 1 by ring, s_two_mul_add_one, s_two_mul_add_one]

/-! ### `N^{(d)}(M)` -/

/-- `N^{(d)}(M)`: the number of `x ∈ {0, …, M}` with `s x - s (M - x) = d`. -/
def Nd (d : ℤ) (M : ℕ) : ℕ :=
  ((range (M + 1)).filter (fun x => (s x : ℤ) - s (M - x) = d)).card

/-- Some `x ≤ M` has `s x - s (M - x) = d`. -/
def Ach (M : ℕ) (d : ℤ) : Prop := ∃ x ≤ M, (s x : ℤ) - s (M - x) = d

theorem Nd_eq_zero_iff_not_ach (d : ℤ) (M : ℕ) : Nd d M = 0 ↔ ¬ Ach M d := by
  unfold Nd Ach
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · rintro h ⟨x, hx, hd⟩
    exact h (Finset.mem_range.2 (by omega)) hd
  · intro h x hx hd
    exact h ⟨x, by simpa [Nat.lt_succ_iff] using hx, hd⟩

/-- Lowest digit of an odd `M`: `D(2M+1) = D(M) ± 1`. -/
theorem ach_odd (M : ℕ) (d : ℤ) : Ach (2 * M + 1) d ↔ Ach M (d - 1) ∨ Ach M (d + 1) := by
  constructor
  · rintro ⟨x, hx, hd⟩
    rcases Nat.even_or_odd' x with ⟨x', rfl | rfl⟩
    · right
      refine ⟨x', by omega, ?_⟩
      rw [show 2 * M + 1 - 2 * x' = 2 * (M - x') + 1 by omega, s_two_mul,
        s_two_mul_add_one] at hd
      push_cast at hd
      omega
    · left
      refine ⟨x', by omega, ?_⟩
      rw [show 2 * M + 1 - (2 * x' + 1) = 2 * (M - x') by omega, s_two_mul,
        s_two_mul_add_one] at hd
      push_cast at hd
      omega
  · rintro (⟨x, hx, hd⟩ | ⟨x, hx, hd⟩)
    · refine ⟨2 * x + 1, by omega, ?_⟩
      rw [show 2 * M + 1 - (2 * x + 1) = 2 * (M - x) by omega, s_two_mul, s_two_mul_add_one]
      push_cast
      omega
    · refine ⟨2 * x, by omega, ?_⟩
      rw [show 2 * M + 1 - 2 * x = 2 * (M - x) + 1 by omega, s_two_mul, s_two_mul_add_one]
      push_cast
      omega

/-- Lowest digit of an even `M ≥ 2`: `D(2M)` takes the values of `D(M)` and of `D(M - 1)`. -/
theorem ach_even {M : ℕ} (hM : 1 ≤ M) (d : ℤ) :
    Ach (2 * M) d ↔ Ach M d ∨ Ach (M - 1) d := by
  constructor
  · rintro ⟨x, hx, hd⟩
    rcases Nat.even_or_odd' x with ⟨x', rfl | rfl⟩
    · left
      refine ⟨x', by omega, ?_⟩
      rwa [show 2 * M - 2 * x' = 2 * (M - x') by omega, s_two_mul, s_two_mul] at hd
    · right
      refine ⟨x', by omega, ?_⟩
      rw [show 2 * M - (2 * x' + 1) = 2 * (M - 1 - x') + 1 by omega, s_two_mul_add_one,
        s_two_mul_add_one] at hd
      push_cast at hd
      omega
  · rintro (⟨x, hx, hd⟩ | ⟨x, hx, hd⟩)
    · refine ⟨2 * x, by omega, ?_⟩
      rwa [show 2 * M - 2 * x = 2 * (M - x) by omega, s_two_mul, s_two_mul]
    · refine ⟨2 * x + 1, by omega, ?_⟩
      rw [show 2 * M - (2 * x + 1) = 2 * (M - 1 - x) + 1 by omega, s_two_mul_add_one,
        s_two_mul_add_one]
      push_cast
      omega

theorem ach_zero (d : ℤ) : Ach 0 d ↔ d = 0 := by
  constructor
  · rintro ⟨x, hx, hd⟩
    obtain rfl : x = 0 := by omega
    simpa using hd.symm
  · rintro rfl
    exact ⟨0, le_rfl, by simp⟩

/-- For `M = 2^k - 1` the values of `s x - s (M - x)` are exactly the `d` with `|d| ≤ k` and
`d ≡ k (mod 2)` (every position is stuck with carry `0`). -/
theorem ach_mersenne (k : ℕ) (d : ℤ) :
    Ach (2 ^ k - 1) d ↔ (-(k : ℤ) ≤ d ∧ d ≤ k ∧ (k : ℤ) % 2 = d % 2) := by
  induction k generalizing d with
  | zero =>
    rw [show 2 ^ 0 - 1 = 0 by norm_num, ach_zero]
    omega
  | succ k ih =>
    have hpos : 0 < 2 ^ k := by positivity
    rw [show 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 by rw [pow_succ]; omega, ach_odd, ih, ih]
    push_cast
    omega

/-- `M + 1` is a power of `2`. -/
def IsMersenne (M : ℕ) : Prop := ∃ k, M + 1 = 2 ^ k

theorem two_pow_odd {j : ℕ} (h : 2 ^ j % 2 = 1) : j = 0 := by
  rcases j with _ | j
  · rfl
  · rw [pow_succ] at h
    omega

/-- If `M` is not of the form `2^k - 1`, then `s x - s (M - x)` takes each value `-1, 0, 1`. -/
theorem ach_of_not_mersenne (M : ℕ) (hM : ¬ IsMersenne M) :
    Ach M (-1) ∧ Ach M 0 ∧ Ach M 1 := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  rcases Nat.even_or_odd' M with ⟨M', rfl | rfl⟩
  · -- `M = 2 M'`
    have hM' : 1 ≤ M' := by
      rcases Nat.eq_zero_or_pos M' with rfl | h
      · exact absurd ⟨0, by norm_num⟩ hM
      · exact h
    simp only [ach_even hM']
    by_cases hmer : IsMersenne M'
    · obtain ⟨k, hk⟩ := hmer
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · -- `M' = 1`
        have hk1 : k = 1 := by
          rcases k with _ | _ | k
          · simp at hk; omega
          · rfl
          · omega
        subst hk1
        have h1 : M' = 2 ^ 1 - 1 := by simp at hk ⊢; omega
        have h0 : M' - 1 = 0 := by omega
        rw [h0, h1]
        simp only [ach_zero, ach_mersenne]
        norm_num
      · -- `M' - 1 = 2^k - 2` is not of the form `2^j - 1`
        have hnot : ¬ IsMersenne (M' - 1) := by
          rintro ⟨j, hj⟩
          have hk' : 2 ^ k = 2 ^ (k - 2) * 2 ^ 2 := by
            rw [← pow_add]; congr 1; omega
          have : 2 ^ j % 2 = 1 := by omega
          have hj0 := two_pow_odd this
          subst hj0
          have : 0 < 2 ^ (k - 2) := by positivity
          simp at hj
          omega
        obtain ⟨h1, h2, h3⟩ := ih (M' - 1) (by omega) hnot
        exact ⟨Or.inr h1, Or.inr h2, Or.inr h3⟩
    · obtain ⟨h1, h2, h3⟩ := ih M' (by omega) hmer
      exact ⟨Or.inl h1, Or.inl h2, Or.inl h3⟩
  · -- `M = 2 M' + 1`
    have hmer : ¬ IsMersenne M' := by
      rintro ⟨k, hk⟩
      exact hM ⟨k + 1, by rw [pow_succ]; omega⟩
    obtain ⟨h1, h2, h3⟩ := ih M' (by omega) hmer
    simp only [ach_odd]
    norm_num
    exact ⟨Or.inr h2, Or.inl h1, Or.inl h2⟩

/-- **Lemma 3, qualitative form** (`lem:count`, (a) and the positivity in (b)).
For `d ∈ {-1, 0, 1}`, `N^{(d)}(M) = 0` exactly when `M = 2^k - 1` with `k ≢ d (mod 2)`. -/
theorem Nd_eq_zero_iff {d : ℤ} (hd : -1 ≤ d ∧ d ≤ 1) (M : ℕ) :
    Nd d M = 0 ↔ ∃ k : ℕ, M = 2 ^ k - 1 ∧ ¬ (k : ℤ) ≡ d [ZMOD 2] := by
  rw [Nd_eq_zero_iff_not_ach]
  constructor
  · intro h
    by_cases hmer : IsMersenne M
    · obtain ⟨k, hk⟩ := hmer
      have hM : M = 2 ^ k - 1 := by omega
      refine ⟨k, hM, ?_⟩
      rw [hM, ach_mersenne] at h
      unfold Int.ModEq
      omega
    · obtain ⟨h1, h2, h3⟩ := ach_of_not_mersenne M hmer
      exfalso
      apply h
      rcases (by omega : d = -1 ∨ d = 0 ∨ d = 1) with rfl | rfl | rfl <;> assumption
  · rintro ⟨k, rfl, hk⟩
    rw [ach_mersenne]
    unfold Int.ModEq at hk
    omega

/-- Lemma 3 (a) as stated in the paper. -/
theorem Nd_eq_zero_of_mersenne {d : ℤ} {k : ℕ} (hk : ¬ (k : ℤ) ≡ d [ZMOD 2]) :
    Nd d (2 ^ k - 1) = 0 := by
  rw [Nd_eq_zero_iff_not_ach, ach_mersenne]
  unfold Int.ModEq at hk
  omega

/-- Lemma 3 (b), positivity: in every other case `N^{(d)}(M) > 0`. -/
theorem Nd_pos {d : ℤ} (hd : -1 ≤ d ∧ d ≤ 1) {M : ℕ}
    (h : ¬ ∃ k : ℕ, M = 2 ^ k - 1 ∧ ¬ (k : ℤ) ≡ d [ZMOD 2]) : 0 < Nd d M := by
  rw [Nat.pos_iff_ne_zero]
  exact fun h0 => h ((Nd_eq_zero_iff hd M).1 h0)

/-! ### Lemma 4: the condition modulo 4 and the shapes -/

/-- `N_4(n)`: ordered pairs `(a, b)` of positive integers with `a + b = n`, `4 ∤ a`, `4 ∤ b`,
`s a = s b`. -/
def N4 (n : ℕ) : ℕ :=
  ((antidiagonal n).filter
    (fun p => 0 < p.1 ∧ 0 < p.2 ∧ ¬ 4 ∣ p.1 ∧ ¬ 4 ∣ p.2 ∧ s p.1 = s p.2)).card

/-- `T(n)`: ordered pairs `(a, b)` of squarefree positive integers with `a + b = n`, `s a = s b`. -/
def T (n : ℕ) : ℕ :=
  ((antidiagonal n).filter
    (fun p => 0 < p.1 ∧ 0 < p.2 ∧ Squarefree p.1 ∧ Squarefree p.2 ∧ s p.1 = s p.2)).card

theorem not_four_dvd_of_squarefree {a : ℕ} (h : Squarefree a) : ¬ 4 ∣ a := by
  intro h4
  have := h 2 (by simpa using h4)
  simp at this

theorem T_le_N4 (n : ℕ) : T n ≤ N4 n := by
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  obtain ⟨hp, h1, h2, h3, h4, h5⟩ := hp
  exact ⟨hp, h1, h2, not_four_dvd_of_squarefree h3, not_four_dvd_of_squarefree h4, h5⟩

/-- One shape `(ρ₁, ρ₂, e, d, M)` with `q = 2^e ∈ {2, 4}`: the pairs `(a, b)`, `a + b = n`,
`a ≡ ρ₁ (mod q)`, `s a = s b` are the pairs `(ρ₁ + q x, ρ₂ + q (M - x))` with `x ≤ M` and
`s x - s (M - x) = d`. -/
theorem card_shape (q : ℕ) (hq : q = 2 ∨ q = 4) {ρ₁ ρ₂ M n : ℕ} (d : ℤ) (h₁ : ρ₁ < q)
    (h₂ : ρ₂ < q) (hn : n = ρ₁ + ρ₂ + q * M)
    (hs : ∀ x y, s (ρ₁ + q * x) = s (ρ₂ + q * y) ↔ (s x : ℤ) - s y = d) :
    ((antidiagonal n).filter (fun p => p.1 % q = ρ₁ ∧ s p.1 = s p.2)).card = Nd d M := by
  unfold Nd
  apply Finset.card_nbij' (fun p => p.1 / q) (fun x => (ρ₁ + q * x, ρ₂ + q * (M - x)))
  · rintro ⟨a, b⟩ hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    obtain ⟨hab, hmod, hseq⟩ := hp
    have ha : a = ρ₁ + q * (a / q) := by rcases hq with rfl | rfl <;> omega
    have hle : a / q ≤ M := by rcases hq with rfl | rfl <;> omega
    have hb : b = ρ₂ + q * (M - a / q) := by rcases hq with rfl | rfl <;> omega
    refine ⟨Finset.mem_range.2 (by omega), ?_⟩
    rw [ha, hb] at hseq
    exact (hs _ _).1 hseq
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq,
      Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    obtain ⟨hx, hd⟩ := hx
    refine ⟨by rcases hq with rfl | rfl <;> omega, by rcases hq with rfl | rfl <;> omega,
      (hs _ _).2 hd⟩
  · rintro ⟨a, b⟩ hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨hab, hmod, -⟩ := hp
    ext <;> simp only <;> rcases hq with rfl | rfl <;> omega
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    simp only
    rcases hq with rfl | rfl <;> omega

theorem s_hs_one_one (x y : ℕ) : s (1 + 2 * x) = s (1 + 2 * y) ↔ (s x : ℤ) - s y = 0 := by
  rw [show 1 + 2 * x = 2 * x + 1 by ring, show 1 + 2 * y = 2 * y + 1 by ring,
    s_two_mul_add_one, s_two_mul_add_one]
  omega

theorem s_hs_two_two (x y : ℕ) : s (2 + 4 * x) = s (2 + 4 * y) ↔ (s x : ℤ) - s y = 0 := by
  rw [show 2 + 4 * x = 4 * x + 2 by ring, show 2 + 4 * y = 4 * y + 2 by ring,
    s_four_mul_add_two, s_four_mul_add_two]
  omega

theorem s_hs_one_two (x y : ℕ) : s (1 + 4 * x) = s (2 + 4 * y) ↔ (s x : ℤ) - s y = 0 := by
  rw [show 1 + 4 * x = 4 * x + 1 by ring, show 2 + 4 * y = 4 * y + 2 by ring,
    s_four_mul_add_one, s_four_mul_add_two]
  omega

theorem s_hs_two_one (x y : ℕ) : s (2 + 4 * x) = s (1 + 4 * y) ↔ (s x : ℤ) - s y = 0 := by
  rw [show 2 + 4 * x = 4 * x + 2 by ring, show 1 + 4 * y = 4 * y + 1 by ring,
    s_four_mul_add_two, s_four_mul_add_one]
  omega

theorem s_hs_three_two (x y : ℕ) : s (3 + 4 * x) = s (2 + 4 * y) ↔ (s x : ℤ) - s y = -1 := by
  rw [show 3 + 4 * x = 4 * x + 3 by ring, show 2 + 4 * y = 4 * y + 2 by ring,
    s_four_mul_add_three, s_four_mul_add_two]
  omega

theorem s_hs_two_three (x y : ℕ) : s (2 + 4 * x) = s (3 + 4 * y) ↔ (s x : ℤ) - s y = 1 := by
  rw [show 2 + 4 * x = 4 * x + 2 by ring, show 3 + 4 * y = 4 * y + 3 by ring,
    s_four_mul_add_two, s_four_mul_add_three]
  omega

/-- `N_4(n)` splits by the residue of `a` into two classes. -/
theorem N4_split {n : ℕ} (q₁ r₁ q₂ r₂ : ℕ)
    (hcover : ∀ a b, a + b = n →
      (0 < a ∧ 0 < b ∧ ¬ 4 ∣ a ∧ ¬ 4 ∣ b ↔ a % q₁ = r₁ ∨ a % q₂ = r₂))
    (hdisj : ∀ a, ¬ (a % q₁ = r₁ ∧ a % q₂ = r₂)) :
    N4 n = ((antidiagonal n).filter (fun p => p.1 % q₁ = r₁ ∧ s p.1 = s p.2)).card
      + ((antidiagonal n).filter (fun p => p.1 % q₂ = r₂ ∧ s p.1 = s p.2)).card := by
  rw [← Finset.card_union_of_disjoint]
  · unfold N4
    rw [← Finset.filter_or]
    congr 1
    apply Finset.filter_congr
    rintro ⟨a, b⟩ hp
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hc := hcover a b hp
    simp only
    constructor
    · rintro ⟨h1, h2, h3, h4, h⟩
      rcases hc.1 ⟨h1, h2, h3, h4⟩ with h' | h'
      · exact Or.inl ⟨h', h⟩
      · exact Or.inr ⟨h', h⟩
    · rintro (⟨h1, h⟩ | ⟨h1, h⟩)
      · obtain ⟨g1, g2, g3, g4⟩ := hc.2 (Or.inl h1)
        exact ⟨g1, g2, g3, g4, h⟩
      · obtain ⟨g1, g2, g3, g4⟩ := hc.2 (Or.inr h1)
        exact ⟨g1, g2, g3, g4, h⟩
  · rw [Finset.disjoint_filter]
    rintro p - ⟨h1, -⟩ ⟨h2, -⟩
    exact hdisj p.1 ⟨h1, h2⟩

/-- **Lemma 4** (`lem:shapes`), `n ≡ 2 (mod 4)`: shape `(1, 1, 1, 0, (n-2)/2)`. -/
theorem N4_eq_shapes_two {n : ℕ} (hn : n % 4 = 2) : N4 n = Nd 0 ((n - 2) / 2) := by
  rw [← card_shape 2 (Or.inl rfl) (ρ₁ := 1) (ρ₂ := 1) (M := (n - 2) / 2) (n := n) 0
    (by norm_num) (by norm_num) (by omega) s_hs_one_one]
  unfold N4
  congr 1
  apply Finset.filter_congr
  rintro ⟨a, b⟩ hp
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  simp only
  constructor
  · rintro ⟨h1, h2, h3, h4, h⟩; exact ⟨by omega, h⟩
  · rintro ⟨h1, h⟩; exact ⟨by omega, by omega, by omega, by omega, h⟩

/-- **Lemma 4**, `n ≡ 0 (mod 4)`, `n ≥ 4`: shapes `(1, 1, 1, 0, (n-2)/2)` and
`(2, 2, 2, 0, (n-4)/4)`. -/
theorem N4_eq_shapes_zero {n : ℕ} (hn : n % 4 = 0) (hn4 : 4 ≤ n) :
    N4 n = Nd 0 ((n - 2) / 2) + Nd 0 ((n - 4) / 4) := by
  rw [N4_split 2 1 4 2 (fun a b h => by omega) (fun a => by omega),
    card_shape 2 (Or.inl rfl) (ρ₁ := 1) (ρ₂ := 1) (M := (n - 2) / 2) (n := n) 0
      (by norm_num) (by norm_num) (by omega) s_hs_one_one,
    card_shape 4 (Or.inr rfl) (ρ₁ := 2) (ρ₂ := 2) (M := (n - 4) / 4) (n := n) 0
      (by norm_num) (by norm_num) (by omega) s_hs_two_two]

/-- **Lemma 4**, `n ≡ 3 (mod 4)`: shapes `(1, 2, 2, 0, (n-3)/4)` and `(2, 1, 2, 0, (n-3)/4)`. -/
theorem N4_eq_shapes_three {n : ℕ} (hn : n % 4 = 3) :
    N4 n = Nd 0 ((n - 3) / 4) + Nd 0 ((n - 3) / 4) := by
  rw [N4_split 4 1 4 2 (fun a b h => by omega) (fun a => by omega),
    card_shape 4 (Or.inr rfl) (ρ₁ := 1) (ρ₂ := 2) (M := (n - 3) / 4) (n := n) 0
      (by norm_num) (by norm_num) (by omega) s_hs_one_two,
    card_shape 4 (Or.inr rfl) (ρ₁ := 2) (ρ₂ := 1) (M := (n - 3) / 4) (n := n) 0
      (by norm_num) (by norm_num) (by omega) s_hs_two_one]

/-- **Lemma 4**, `n ≡ 1 (mod 4)`, `n ≥ 5`: shapes `(3, 2, 2, -1, (n-5)/4)` and
`(2, 3, 2, 1, (n-5)/4)`. -/
theorem N4_eq_shapes_one {n : ℕ} (hn : n % 4 = 1) (hn5 : 5 ≤ n) :
    N4 n = Nd (-1) ((n - 5) / 4) + Nd 1 ((n - 5) / 4) := by
  rw [N4_split 4 3 4 2 (fun a b h => by omega) (fun a => by omega),
    card_shape 4 (Or.inr rfl) (ρ₁ := 3) (ρ₂ := 2) (M := (n - 5) / 4) (n := n) (-1)
      (by norm_num) (by norm_num) (by omega) s_hs_three_two,
    card_shape 4 (Or.inr rfl) (ρ₁ := 2) (ρ₂ := 3) (M := (n - 5) / 4) (n := n) 1
      (by norm_num) (by norm_num) (by omega) s_hs_two_three]

theorem N4_one : N4 1 = 0 := by
  unfold N4
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b⟩ hp
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  simp only
  omega

/-! ### Theorem 1(i) -/

theorem Nd_zero_eq_zero_iff (M : ℕ) : Nd 0 M = 0 ↔ ∃ k, M + 1 = 2 ^ k ∧ k % 2 = 1 := by
  rw [Nd_eq_zero_iff (by norm_num)]
  constructor
  · rintro ⟨k, hk, hmod⟩
    have : 0 < 2 ^ k := by positivity
    unfold Int.ModEq at hmod
    exact ⟨k, by omega, by omega⟩
  · rintro ⟨k, hk, hmod⟩
    exact ⟨k, by omega, by unfold Int.ModEq; omega⟩

theorem Nd_pm_one_eq_zero_iff {d : ℤ} (hd : d = -1 ∨ d = 1) (M : ℕ) :
    Nd d M = 0 ↔ ∃ k, M + 1 = 2 ^ k ∧ k % 2 = 0 := by
  rw [Nd_eq_zero_iff (by omega)]
  constructor
  · rintro ⟨k, hk, hmod⟩
    have : 0 < 2 ^ k := by positivity
    unfold Int.ModEq at hmod
    exact ⟨k, by omega, by omega⟩
  · rintro ⟨k, hk, hmod⟩
    exact ⟨k, by omega, by unfold Int.ModEq; omega⟩

theorem four_pow_eq (j : ℕ) : 4 ^ j = 2 ^ (2 * j) := by
  rw [pow_mul]; norm_num

/-- The first family modulo 4: `2^k - 1` with `k` odd is `1` or `≡ 3 (mod 4)`. -/
theorem fam1_mod_four {k n : ℕ} (hk : Odd k) (h : n = 2 ^ k - 1) : n % 4 = 3 ∨ n = 1 := by
  obtain ⟨i, rfl⟩ := hk
  rcases i with _ | i
  · right; simpa using h
  · left
    have e1 : 2 ^ (2 * (i + 1) + 1) = 4 * 2 ^ (2 * i + 1) := by
      rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by ring, pow_add]; ring
    have e2 : 0 < 2 ^ (2 * i + 1) := by positivity
    generalize 2 ^ (2 * i + 1) = P at e1 e2
    generalize 2 ^ (2 * (i + 1) + 1) = Q at e1 h
    omega

/-- The second family modulo 4: `4^j + 1` with `j ≥ 1` is `≡ 1 (mod 4)`. -/
theorem fam2_mod_four {j n : ℕ} (hj : 1 ≤ j) (h : n = 4 ^ j + 1) : n % 4 = 1 := by
  have e : 4 ^ j = 4 * 4 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
  generalize 4 ^ (j - 1) = P at e
  generalize 4 ^ j = Q at e h
  omega

/-- **Theorem 1(i)** (`thm:F`), in the form "exactly when": for `n ≥ 1`, `N_4(n) = 0` if and only
if `n = 2^k - 1` with `k` odd or `n = 4^j + 1` with `j ≥ 1`. -/
theorem N4_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) :
    N4 n = 0 ↔ (∃ k, Odd k ∧ n = 2 ^ k - 1) ∨ (∃ j, 1 ≤ j ∧ n = 4 ^ j + 1) := by
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h4 | h4 | h4 | h4
  · -- `n ≡ 0 (mod 4)`: never zero
    have hn4 : 4 ≤ n := by omega
    rw [N4_eq_shapes_zero h4 hn4, Nat.add_eq_zero_iff, Nd_zero_eq_zero_iff, Nd_zero_eq_zero_iff]
    constructor
    · rintro ⟨⟨k, hk, hk2⟩, ⟨k', hk', hk2'⟩⟩
      exfalso
      have h1 : 2 ^ (k + 1) = 2 ^ (k' + 2) := by
        rw [pow_succ, pow_add]; omega
      have := Nat.pow_right_injective le_rfl h1
      omega
    · rintro (⟨k, hk, h⟩ | ⟨j, hj, h⟩)
      · rcases fam1_mod_four hk h with h' | h' <;> omega
      · have := fam2_mod_four hj h; omega
  · rcases (by omega : n = 1 ∨ 5 ≤ n) with rfl | hn5
    · -- `n = 1`
      simp only [N4_one, true_iff]
      exact Or.inl ⟨1, odd_one, by norm_num⟩
    · -- `n ≡ 1 (mod 4)`, `n ≥ 5`: zero exactly for `4^j + 1`
      rw [N4_eq_shapes_one h4 hn5, Nat.add_eq_zero_iff, Nd_pm_one_eq_zero_iff (Or.inl rfl),
        Nd_pm_one_eq_zero_iff (Or.inr rfl)]
      constructor
      · rintro ⟨⟨k, hk, hk2⟩, -⟩
        right
        obtain ⟨i, rfl⟩ : ∃ i, k = 2 * i := ⟨k / 2, by omega⟩
        refine ⟨i + 1, by omega, ?_⟩
        rw [four_pow_eq, show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]
        omega
      · rintro (⟨k, hk, h⟩ | ⟨j, hj, h⟩)
        · rcases fam1_mod_four hk h with h' | h' <;> omega
        · have hk : (n - 5) / 4 + 1 = 2 ^ (2 * (j - 1)) := by
            rw [← four_pow_eq]
            have e : 4 ^ j = 4 * 4 ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
            generalize 4 ^ (j - 1) = P at e ⊢
            generalize 4 ^ j = Q at e h
            omega
          exact ⟨⟨2 * (j - 1), hk, by omega⟩, ⟨2 * (j - 1), hk, by omega⟩⟩
  · -- `n ≡ 2 (mod 4)`: never zero
    rw [N4_eq_shapes_two h4, Nd_zero_eq_zero_iff]
    constructor
    · rintro ⟨k, hk, hk2⟩
      exfalso
      obtain ⟨i, rfl⟩ : ∃ i, k = 2 * i + 1 := ⟨k / 2, by omega⟩
      have e : 2 ^ (2 * i + 1) = 2 * 4 ^ i := by rw [four_pow_eq, pow_succ]; ring
      rcases i with _ | i
      · simp at hk; omega
      · have e' : 4 ^ (i + 1) = 4 * 4 ^ i := by rw [pow_succ]; ring
        generalize 4 ^ i = P at e'
        generalize 4 ^ (i + 1) = Q at e e'
        generalize 2 ^ (2 * (i + 1) + 1) = R at e hk
        omega
    · rintro (⟨k, hk, h⟩ | ⟨j, hj, h⟩)
      · rcases fam1_mod_four hk h with h' | h' <;> omega
      · have := fam2_mod_four hj h; omega
  · -- `n ≡ 3 (mod 4)`: zero exactly for `2^k - 1`, `k` odd
    rw [N4_eq_shapes_three h4, Nat.add_eq_zero_iff, and_self, Nd_zero_eq_zero_iff]
    constructor
    · rintro ⟨k, hk, hk2⟩
      left
      refine ⟨k + 2, ?_, ?_⟩
      · rw [Nat.odd_iff]; omega
      · rw [pow_add]; omega
    · rintro (⟨k, hk, h⟩ | ⟨j, hj, h⟩)
      · have hk3 : 3 ≤ k := by
          obtain ⟨i, rfl⟩ := hk
          rcases i with _ | i
          · simp at h; omega
          · omega
        refine ⟨k - 2, ?_, ?_⟩
        · have e : 2 ^ k = 2 ^ (k - 2) * 4 := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
          have e2 : 0 < 2 ^ (k - 2) := by positivity
          generalize 2 ^ (k - 2) = P at e e2 ⊢
          generalize 2 ^ k = Q at e h
          omega
        · rw [Nat.odd_iff] at hk; omega
      · have := fam2_mod_four hj h; omega

/-- Theorem 1(i), first sentence: on the two families `N_4(n) = 0`, hence `T(n) = 0`. -/
theorem N4_eq_zero_and_T_eq_zero_of_family {n : ℕ}
    (h : (∃ k, Odd k ∧ n = 2 ^ k - 1) ∨ (∃ j, 1 ≤ j ∧ n = 4 ^ j + 1)) :
    N4 n = 0 ∧ T n = 0 := by
  have hn : 1 ≤ n := by
    rcases h with ⟨k, hk, h⟩ | ⟨j, -, h⟩
    · have : 1 < 2 ^ k := Nat.one_lt_two_pow (by rintro rfl; simp at hk)
      omega
    · have : 0 < 4 ^ j := by positivity
      generalize 4 ^ j = Q at this h
      omega
  have h0 := (N4_eq_zero_iff hn).2 h
  exact ⟨h0, Nat.eq_zero_of_le_zero (h0 ▸ T_le_N4 n)⟩

/-! ### Lemma 1: the chain of carries

Fix `M` and `x`. Write `m_j = bit M j`, `ε_j = bit x j`. The carries are `c_0 = 0` and, for
each `j`: position `j` is *free* if `c_j = m_j`, and then `c_{j+1} = ε_j`, `y_j = ε_j`; it is
*stuck* otherwise, and then `c_{j+1} = c_j`, `y_j = 1 - ε_j`. `y = ∑_{j<L} y_j 2^j`, `U` is the
number of stuck positions below `L` and `W` the number of `j ∈ {1, …, L-1}` with `c_j = 1`.
-/

/-- The `j`-th binary digit of `n`. -/
def bit (n j : ℕ) : ℕ := n / 2 ^ j % 2

theorem bit_le_one (n j : ℕ) : bit n j ≤ 1 := by unfold bit; omega

/-- The carries `c_0, c_1, …` of the chain for `M` and `x`. -/
def carry (M x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if carry M x j = bit M j then bit x j else carry M x j

@[simp] theorem carry_zero (M x : ℕ) : carry M x 0 = 0 := rfl

theorem carry_le_one (M x j : ℕ) : carry M x j ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [carry]
    split_ifs
    · exact bit_le_one _ _
    · exact ih

/-- Position `j` is free (`c_j = m_j`); otherwise it is stuck. -/
def IsFree (M x j : ℕ) : Prop := carry M x j = bit M j

/-- The digit `y_j`. -/
def ybit (M x j : ℕ) : ℕ := if carry M x j = bit M j then bit x j else 1 - bit x j

theorem ybit_le_one (M x j : ℕ) : ybit M x j ≤ 1 := by
  unfold ybit; have := bit_le_one x j; split_ifs <;> omega

/-- `y = ∑_{j<L} y_j 2^j`. -/
def ychain (M x L : ℕ) : ℕ := ∑ j ∈ range L, ybit M x j * 2 ^ j

/-- `U`: the number of stuck positions `j < L`. -/
def U (M x L : ℕ) : ℕ := ((range L).filter (fun j => carry M x j ≠ bit M j)).card

/-- `W`: the number of `j ∈ {1, …, L-1}` with `c_j = 1`. -/
def W (M x L : ℕ) : ℕ := ((Ico 1 L).filter (fun j => carry M x j = 1)).card

/-- One position of the chain: `ε_j + y_j + c_j = m_j + 2 c_{j+1}`. -/
theorem chain_step (M x j : ℕ) :
    bit x j + ybit M x j + carry M x j = bit M j + 2 * carry M x (j + 1) := by
  have h1 := bit_le_one x j
  have h2 := bit_le_one M j
  have h3 := carry_le_one M x j
  simp only [ybit, carry]
  split_ifs <;> omega

theorem mod_add_ychain (M x L : ℕ) :
    x % 2 ^ L + ychain M x L = M % 2 ^ L + 2 ^ L * carry M x L := by
  induction L with
  | zero => simp [ychain, Nat.mod_one]
  | succ L ih =>
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ychain, Finset.sum_range_succ, ← ychain]
    have h := chain_step M x L
    simp only [bit] at h
    linear_combination ih + 2 ^ L * h

theorem ychain_lt (M x L : ℕ) : ychain M x L < 2 ^ L := by
  induction L with
  | zero => simp [ychain]
  | succ L ih =>
    rw [ychain, Finset.sum_range_succ, ← ychain, pow_succ]
    have h : ybit M x L * 2 ^ L ≤ 1 * 2 ^ L := Nat.mul_le_mul_right _ (ybit_le_one M x L)
    omega

/-- **Lemma 1 (a)** (`lem:chain`): `x + y = M + 2^L c_L` (for `x, M < 2^L`). -/
theorem chain_a {M x L : ℕ} (hx : x < 2 ^ L) (hM : M < 2 ^ L) :
    x + ychain M x L = M + 2 ^ L * carry M x L := by
  have := mod_add_ychain M x L
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hM] at this

/-- **Lemma 1 (a)**, second sentence: `x ≤ M` if and only if `c_L = 0`. -/
theorem chain_a_le_iff {M x L : ℕ} (hx : x < 2 ^ L) (hM : M < 2 ^ L) :
    x ≤ M ↔ carry M x L = 0 := by
  have ha := chain_a hx hM
  have hy := ychain_lt M x L
  rcases (by have := carry_le_one M x L; omega : carry M x L = 0 ∨ carry M x L = 1) with h | h <;>
    rw [h] at ha ⊢ <;> omega

/-- **Lemma 1 (a)**, third sentence: if `x ≤ M` then `y = M - x`. -/
theorem chain_a_ychain {M x L : ℕ} (hx : x < 2 ^ L) (hM : M < 2 ^ L) (hle : x ≤ M) :
    ychain M x L = M - x := by
  have ha := chain_a hx hM
  rw [(chain_a_le_iff hx hM).1 hle] at ha
  omega

/-- The digit sum of a number written with digits `f j ∈ {0, 1}`. -/
theorem s_sum_digits (L : ℕ) : ∀ f : ℕ → ℕ, (∀ j, f j ≤ 1) →
    s (∑ j ∈ range L, f j * 2 ^ j) = ∑ j ∈ range L, f j := by
  induction L with
  | zero => intro f _; simp
  | succ L ih =>
    intro f hf
    rw [Finset.sum_range_succ', Finset.sum_range_succ' f]
    have h2 : ∑ j ∈ range L, f (j + 1) * 2 ^ (j + 1) = 2 * ∑ j ∈ range L, f (j + 1) * 2 ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [h2, ← ih (fun j => f (j + 1)) (fun j => hf _)]
    rcases (by have := hf 0; omega : f 0 = 0 ∨ f 0 = 1) with h | h <;> rw [h]
    · simp [s_two_mul]
    · simp [s_two_mul_add_one]

/-- The binary digits of `x` below `L` recover `x mod 2^L`. -/
theorem mod_two_pow_eq_sum (x L : ℕ) : x % 2 ^ L = ∑ j ∈ range L, bit x j * 2 ^ j := by
  induction L with
  | zero => simp [Nat.mod_one]
  | succ L ih =>
    rw [Nat.mod_pow_succ, Finset.sum_range_succ, ← ih, bit]
    ring

theorem s_eq_sum_bit {x L : ℕ} (hx : x < 2 ^ L) : s x = ∑ j ∈ range L, bit x j := by
  conv_lhs => rw [← Nat.mod_eq_of_lt hx, mod_two_pow_eq_sum]
  exact s_sum_digits L _ (bit_le_one x)

theorem s_ychain (M x L : ℕ) : s (ychain M x L) = ∑ j ∈ range L, ybit M x j :=
  s_sum_digits L _ (ybit_le_one M x)

/-- **Lemma 1 (b)**: if `x ≤ M` then `s x - s (M - x) = ∑_{j stuck} (2 ε_j - 1)`. -/
theorem chain_b {M x L : ℕ} (hx : x < 2 ^ L) (hM : M < 2 ^ L) (hle : x ≤ M) :
    (s x : ℤ) - s (M - x) =
      ∑ j ∈ (range L).filter (fun j => carry M x j ≠ bit M j), (2 * (bit x j : ℤ) - 1) := by
  rw [← chain_a_ychain hx hM hle, s_ychain, s_eq_sum_bit hx, Finset.sum_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have := bit_le_one x j
  unfold ybit
  split_ifs <;> omega

/-- **Lemma 1 (c)**: `U ≡ s(M) + W (mod 2)`. -/
theorem chain_c {M x L : ℕ} (hM : M < 2 ^ L) :
    U M x L ≡ s M + W M x L [MOD 2] := by
  have hW : W M x L = ∑ j ∈ range L, carry M x j := by
    have e : (Ico 1 L).filter (fun j => carry M x j = 1)
        = (range L).filter (fun j => carry M x j = 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
      constructor
      · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩
        refine ⟨⟨?_, h⟩, h'⟩
        rcases j with _ | j
        · simp at h'
        · omega
    rw [W, e, Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    have := carry_le_one M x j
    split_ifs <;> omega
  have hU : U M x L = ∑ j ∈ range L, if carry M x j ≠ bit M j then 1 else 0 := by
    rw [U, Finset.card_eq_sum_ones, Finset.sum_filter]
  have key : U M x L + 2 * ∑ j ∈ range L, (if carry M x j = 1 ∧ bit M j = 1 then 1 else 0)
      = W M x L + s M := by
    rw [hU, hW, s_eq_sum_bit hM, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have := carry_le_one M x j
    have := bit_le_one M j
    split_ifs <;> omega
  unfold Nat.ModEq
  omega

/-! **Lemma 1 (d)**, in combinatorial form. Under the uniform measure on `x ∈ {0, …, 2^L - 1}`
the bits `ε_j` are independent and uniform; (d) follows from three facts about the chain:
`c_{j+1}` is a function of `c_j` and `ε_j` (`carry_succ_of_free`, `carry_succ_of_stuck`), the
carries `c_0, …, c_j` depend only on `ε_0, …, ε_{j-1}` (`carry_mod`), and changing `x` at stuck
positions does not change the carries (`carry_congr_of_free_bits`), while every choice of the stuck
bits occurs (`exists_stuck_bits`). -/

theorem carry_succ_of_free {M x j : ℕ} (h : IsFree M x j) : carry M x (j + 1) = bit x j := by
  unfold IsFree at h; simp only [carry]; simp [h]

theorem carry_succ_of_stuck {M x j : ℕ} (h : ¬ IsFree M x j) :
    carry M x (j + 1) = carry M x j := by
  unfold IsFree at h; simp only [carry]; simp [h]

/-- At a free position the bit of `x` is determined by the carries: `ε_j = c_{j+1}`. -/
theorem bit_of_free {M x j : ℕ} (h : IsFree M x j) : bit x j = carry M x (j + 1) :=
  (carry_succ_of_free h).symm

/-- The carries do not depend on the bits at stuck positions. -/
theorem carry_congr_of_free_bits {M x x' L : ℕ}
    (h : ∀ j < L, IsFree M x j → bit x' j = bit x j) :
    ∀ j ≤ L, carry M x' j = carry M x j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have ih := ih (by omega)
    by_cases hf : IsFree M x j
    · have hf' : IsFree M x' j := by unfold IsFree at hf ⊢; rw [ih]; exact hf
      rw [carry_succ_of_free hf, carry_succ_of_free hf', h j (by omega) hf]
    · have hf' : ¬ IsFree M x' j := by unfold IsFree at hf ⊢; rw [ih]; exact hf
      rw [carry_succ_of_stuck hf, carry_succ_of_stuck hf', ih]

theorem bit_mod_two_pow {x i j : ℕ} (h : i < j) : bit (x % 2 ^ j) i = bit x i := by
  have e : ∀ n, bit n i = if n.testBit i then 1 else 0 := by
    intro n
    rw [Nat.testBit_eq_decide_div_mod_eq, bit]
    have := Nat.mod_two_eq_zero_or_one (n / 2 ^ i)
    rcases this with h | h <;> simp [h]
  rw [e, e, Nat.testBit_mod_two_pow]
  simp [h]

/-- The carries `c_0, …, c_j` depend only on the bits `ε_0, …, ε_{j-1}`. -/
theorem carry_mod (M x j : ℕ) : carry M (x % 2 ^ j) j = carry M x j :=
  carry_congr_of_free_bits (L := j) (fun _i hi _ => bit_mod_two_pow hi) j le_rfl

theorem bit_sum_digits (L : ℕ) : ∀ f : ℕ → ℕ, (∀ j, f j ≤ 1) →
    ∀ i < L, bit (∑ j ∈ range L, f j * 2 ^ j) i = f i := by
  induction L with
  | zero => intro f _ i hi; omega
  | succ L ih =>
    intro f hf i hi
    rw [Finset.sum_range_succ']
    have h2 : ∑ j ∈ range L, f (j + 1) * 2 ^ (j + 1) = 2 * ∑ j ∈ range L, f (j + 1) * 2 ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [h2]
    have h0 := hf 0
    rcases i with _ | i
    · simp only [bit, pow_zero, Nat.div_one, mul_one]; omega
    · have := ih (fun j => f (j + 1)) (fun j => hf _) i (by omega)
      rw [← this]
      simp only [bit, pow_succ', ← Nat.div_div_eq_div_mul]
      congr 2
      omega

theorem sum_digits_lt (L : ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j ≤ 1) :
    ∑ j ∈ range L, f j * 2 ^ j < 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h : f L * 2 ^ L ≤ 1 * 2 ^ L := Nat.mul_le_mul_right _ (hf L)
    omega

/-- Every choice of bits at the stuck positions occurs, with the same carries: given `x` and any
`g` with values in `{0, 1}`, the number `x'` that agrees with `x` at the free positions below `L`
and has bit `g j` at each stuck position `j < L` has the same carries `c_0, …, c_L` as `x`. -/
theorem exists_stuck_bits (M x L : ℕ) (g : ℕ → ℕ) (hg : ∀ j, g j ≤ 1) :
    ∃ x' < 2 ^ L, (∀ j < L, IsFree M x j → bit x' j = bit x j) ∧
      (∀ j < L, ¬ IsFree M x j → bit x' j = g j) ∧ (∀ j ≤ L, carry M x' j = carry M x j) := by
  classical
  let f : ℕ → ℕ := fun j => if IsFree M x j then bit x j else g j
  have hf : ∀ j, f j ≤ 1 := by
    intro j; simp only [f]; split_ifs
    · exact bit_le_one _ _
    · exact hg j
  refine ⟨∑ j ∈ range L, f j * 2 ^ j, sum_digits_lt L f hf, ?_, ?_, ?_⟩
  · intro j hj hfree
    rw [bit_sum_digits L f hf j hj]; simp [f, hfree]
  · intro j hj hfree
    rw [bit_sum_digits L f hf j hj]; simp [f, hfree]
  · apply carry_congr_of_free_bits
    intro j hj hfree
    rw [bit_sum_digits L f hf j hj]; simp [f, hfree]

end DigitSums

#print axioms DigitSums.Nd_eq_zero_iff
#print axioms DigitSums.N4_eq_shapes_two
#print axioms DigitSums.N4_eq_shapes_zero
#print axioms DigitSums.N4_eq_shapes_three
#print axioms DigitSums.N4_eq_shapes_one
#print axioms DigitSums.N4_eq_zero_iff
#print axioms DigitSums.N4_eq_zero_and_T_eq_zero_of_family
#print axioms DigitSums.chain_a
#print axioms DigitSums.chain_a_le_iff
#print axioms DigitSums.chain_a_ychain
#print axioms DigitSums.chain_b
#print axioms DigitSums.chain_c
#print axioms DigitSums.carry_congr_of_free_bits
#print axioms DigitSums.carry_mod
#print axioms DigitSums.exists_stuck_bits
