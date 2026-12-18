import Mathlib
import DigitSums.H4.Spec
import DigitSums.H4.Defs
import DigitSums.H4.FiniteFourierCount
import DigitSums.H4.GelfondOfPrimes
import DigitSums.H4.GelfondLinear
import DigitSums.H4.SingleLinear
import DigitSums.H4.PrimesAssembly
import DigitSums.H4.PrimesAssemblyD
import DigitSums.H4.IntAll

/-!
# IntervalAll (Q8010b): the integer theorem on every `[N, 2N)`, every base; the single
estimate for `d ≥ 3`; Gelfond (integers) for `d ≥ 3`, every base.

Q8010 REPORT §6 item 3: INT proves (1) only for `I ⊆ [b^ν, 2b^ν)`, which does not cover
`[2b^ν, b^{ν+1})` when `b ≥ 3`. This file closes that gap WITHOUT touching INT's internals:
apply `H4.Int.integers_from_claims` (= `H4.Spec.integers`, closed) to the finitely many
polynomials `P(m x + r)`, `1 ≤ m < b`, `0 ≤ r < m` (degree `d`, positive leading coefficient
`lc(P) m^d`), whose radix shells `x ∈ [b^ν, 2b^ν)` cover the progression `n ≡ r (mod m)` in
`[m b^ν, 2 m b^ν) ⊇ [m b^ν, (m+1) b^ν)`; the twist `R(m x + r)` has the same degree.

Consequences proved here (all sorry-free):
* `glbound_deg3`: `GLBound .one b P` for every `b ≥ 2`, `d ≥ 3` (every `[N, 2N)`).
* `single_of_bound` / `single_deg3`: PR's single estimate `SingleEstD` for `d ≥ 3`, from the
  integer bound at the scale `N = kX` with the divisibility of `n = kx` detected by additive
  characters (`indicator_modEq_eq_sum`); `u₀ = c/2`. (PR re-runs INT with `P_k(x) = P(kx)`;
  this route is shorter and uses only the closed integer theorem.)
* `gelfond_integers_deg3`: the integer half of `Spec.gelfond` for `d ≥ 3`, every base.
* `primes_deg3_of_pair`: `Spec.primes` for `d ≥ 3` (every weight) from `PairEst` alone.
* `gelfond_of_gl`: `Spec.gelfond` for ONE polynomial from its own `GLBound .one` and
  `GLBound .primeInd` (per-polynomial form of `gelfond_of_primesBound`).
-/

open Finset Polynomial

namespace H4

namespace IV

/-- uniform constants over a finite family, for predicates monotone in `(c ↓, C ↑, n ↑)`. -/
lemma fin_uniform {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ → ℝ → ℕ → Prop)
    (mono : ∀ i c c' C C' n n', 0 < c' → c' ≤ c → C ≤ C' → n ≤ n' → p i c C n → p i c' C' n')
    (h : ∀ i ∈ s, ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ n : ℕ, p i c C n) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ n : ℕ, ∀ i ∈ s, p i c C n := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, 0, 0, by simp⟩
  | insert j s hj ih =>
    obtain ⟨c1, hc1, C1, n1, h1⟩ := h j (mem_insert_self _ _)
    obtain ⟨c2, hc2, C2, n2, h2⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    refine ⟨min c1 c2, lt_min hc1 hc2, max C1 C2, max n1 n2, ?_⟩
    intro i hi
    rcases mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ _ _ _ _ (lt_min hc1 hc2) (min_le_left _ _) (le_max_left _ _)
        (le_max_left _ _) h1
    · exact mono _ _ _ _ _ _ _ (lt_min hc1 hc2) (min_le_right _ _) (le_max_right _ _)
        (le_max_right _ _) (h2 i hi)

/-- blocks `[mB, (m+1)B)` for `1 ≤ m ≤ M` cover `[B, (M+1)B)`. -/
lemma split_blocks (f : ℕ → ℂ) (B M : ℕ) (E : ℝ) (hE : 0 ≤ E)
    (hpiece : ∀ m : ℕ, 1 ≤ m → m ≤ M → ∀ a a' : ℕ, m * B ≤ a → a' ≤ (m + 1) * B →
      ‖∑ n ∈ Ico a a', f n‖ ≤ E) :
    ∀ m : ℕ, 1 ≤ m → m ≤ M → ∀ a a' : ℕ, B ≤ a → a' ≤ (m + 1) * B →
      ‖∑ n ∈ Ico a a', f n‖ ≤ m * E := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro hM a a' ha ha'
    simpa using hpiece 1 le_rfl hM a a' (by simpa using ha) ha'
  | succ m hm ih =>
    intro hM a a' ha ha'
    push_cast
    have hmE : (0:ℝ) ≤ m * E := by positivity
    rcases le_or_gt a' ((m + 1) * B) with h1 | h1
    · have := ih (by omega) a a' ha h1; nlinarith
    rcases le_or_gt ((m + 1) * B) a with h2 | h2
    · have := hpiece (m + 1) (by omega) hM a a' h2 ha'
      linarith
    rw [← sum_Ico_consecutive f h2.le h1.le]
    have p1 := ih (by omega) a ((m + 1) * B) ha le_rfl
    have p2 := hpiece (m + 1) (by omega) hM ((m + 1) * B) a' le_rfl ha'
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ m * E + E := add_le_add p1 p2
      _ = (m + 1) * E := by ring

/-- two consecutive ranges. -/
lemma two_ranges (f : ℕ → ℂ) (B B' B'' : ℕ) (E0 E1 : ℝ) (hE0 : 0 ≤ E0) (hE1 : 0 ≤ E1)
    (h0 : ∀ a a' : ℕ, B ≤ a → a' ≤ B' → ‖∑ n ∈ Ico a a', f n‖ ≤ E0)
    (h1 : ∀ a a' : ℕ, B' ≤ a → a' ≤ B'' → ‖∑ n ∈ Ico a a', f n‖ ≤ E1)
    (a a' : ℕ) (ha : B ≤ a) (ha' : a' ≤ B'') :
    ‖∑ n ∈ Ico a a', f n‖ ≤ E0 + E1 := by
  rcases le_or_gt a' a with h | h
  · rw [Finset.Ico_eq_empty (by omega)]; simp; positivity
  rcases le_or_gt a' B' with h' | h'
  · have := h0 a a' ha h'; linarith
  rcases le_or_gt B' a with h'' | h''
  · have := h1 a a' h'' ha'; linarith
  rw [← Finset.sum_Ico_consecutive f (show a ≤ B' by omega) (show B' ≤ a' by omega)]
  exact (norm_add_le _ _).trans (add_le_add (h0 a B' ha le_rfl) (h1 B' a' le_rfl ha'))

/-- split a sum by residues mod `m`. -/
lemma sum_residues (f : ℕ → ℂ) (s : Finset ℕ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ n ∈ s, f n = ∑ r ∈ range m, ∑ n ∈ s.filter (fun n => n % m = r), f n :=
  (Finset.sum_fiberwise_of_maps_to (g := fun n => n % m)
    (fun n _ => mem_range.2 (Nat.mod_lt _ (by omega))) f).symm

/-- the progression `n ≡ r (mod m)` in `[a, a')` is `m x + r`, `x ∈ [⌈(a-r)/m⌉, ⌈(a'-r)/m⌉)`. -/
lemma prog_reindex (f : ℕ → ℂ) (m r a a' : ℕ) (hm : 1 ≤ m) (hr : r < m) (hra : r ≤ a) :
    ∑ n ∈ (Ico a a').filter (fun n => n % m = r), f n
      = ∑ x ∈ Ico (PA.cdiv (a - r) m) (PA.cdiv (a' - r) m), f (m * x + r) := by
  symm
  apply Finset.sum_nbij' (fun x => m * x + r) (fun n => n / m)
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have h1 := (PA.le_cdiv_iff hm).1 hx.1
    have h2 := (PA.lt_cdiv_iff hm).1 hx.2
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    simp only [Finset.mem_Ico]
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    have hdm := Nat.div_add_mod n m
    rw [h3] at hdm
    constructor
    · rw [PA.le_cdiv_iff hm]; omega
    · rw [PA.lt_cdiv_iff hm]; omega
  · intro x _
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
  · intro n hn
    simp only [Finset.mem_filter] at hn
    have hdm := Nat.div_add_mod n m
    rw [hn.2] at hdm
    omega
  · intro x _; rfl

lemma lin_natDegree (m r : ℤ) (hm : m ≠ 0) : (C m * X + C r : ℤ[X]).natDegree = 1 :=
  natDegree_linear hm

/-- the integer theorem for `P(m x + r)`, rewritten as a sum over the progression
`n ≡ r (mod m)` in a block `[m b^ν, (m+1) b^ν)`. -/
lemma prog_block (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hlead : 0 < P.leadingCoeff)
    (hInt : ∀ Q : ℤ[X], Q.natDegree = P.natDegree → 0 < Q.leadingCoeff →
      ∀ (γ : ℝ), (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ D : ℕ,
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν →
      ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (Q.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c)) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ)
    (m r : ℕ) (hm : 1 ≤ m) (hr : r < m) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ ∀ ν : ℕ, ν₀ ≤ ν →
      ∀ a a' : ℕ, m * b ^ ν ≤ a → a' ≤ (m + 1) * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ (Ico a a').filter (fun n => n % m = r),
            Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) := by
  set Q : ℤ[X] := P.comp (C (m : ℤ) * X + C (r : ℤ)) with hQ
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hlin := lin_natDegree (m : ℤ) (r : ℤ) hm0
  have hQd : Q.natDegree = P.natDegree := by
    rw [hQ, natDegree_comp, hlin, mul_one]
  have hQl : 0 < Q.leadingCoeff := by
    rw [hQ, leadingCoeff_comp (by rw [hlin]; norm_num), leadingCoeff_linear hm0]
    have : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  obtain ⟨c, hc, C₀, ν₀, hint⟩ := hInt Q hQd hQl γ hγ D
  refine ⟨c, hc, max C₀ 0, ν₀, le_max_right _ _, ?_⟩
  intro ν hν a a' ha ha' R hR
  have hbν : 1 ≤ b ^ ν := Nat.one_le_pow _ _ (by omega)
  have hra : r ≤ a := by nlinarith
  rw [prog_reindex _ m r a a' hm hr hra]
  set R' : ℝ[X] := R.comp (C (m : ℝ) * X + C (r : ℝ)) with hR'
  have hR'd : R'.natDegree ≤ D := by
    rw [hR']
    refine (natDegree_comp_le).trans ?_
    have : (C (m : ℝ) * X + C (r : ℝ)).natDegree ≤ 1 := natDegree_linear_le
    calc R.natDegree * (C (m : ℝ) * X + C (r : ℝ)).natDegree ≤ R.natDegree * 1 :=
          Nat.mul_le_mul_left _ this
      _ ≤ D := by omega
  have hA : b ^ ν ≤ PA.cdiv (a - r) m := by
    by_contra hcon
    push_neg at hcon
    have h1 := (PA.le_cdiv_iff hm).1 (show PA.cdiv (a - r) m ≤ b ^ ν - 1 by omega)
    have : m * (b ^ ν - 1) + m = m * b ^ ν := by
      rw [Nat.mul_sub, mul_one]; have : m ≤ m * b ^ ν := Nat.le_mul_of_pos_right _ hbν; omega
    omega
  have hA' : PA.cdiv (a' - r) m ≤ 2 * b ^ ν := by
    rw [PA.le_cdiv_iff hm]
    have : (m + 1) * b ^ ν ≤ m * (2 * b ^ ν) := by nlinarith
    omega
  have key := hint ν hν (PA.cdiv (a - r) m) (PA.cdiv (a' - r) m) hA hA' R' hR'd
  have heq : ∑ x ∈ Ico (PA.cdiv (a - r) m) (PA.cdiv (a' - r) m),
        Spec.e (γ * (Spec.sb b (P.eval (((m * x + r : ℕ)) : ℤ)) : ℝ) + R.eval (((m * x + r : ℕ)) : ℝ))
      = ∑ x ∈ Ico (PA.cdiv (a - r) m) (PA.cdiv (a' - r) m),
        Spec.e (γ * (Spec.sb b (Q.eval (x : ℤ)) : ℝ) + R'.eval (x : ℝ)) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [hQ, hR', eval_comp, eval_comp]
    simp
  rw [heq]
  refine key.trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end IV

open IV in
/-- `H4.Spec.integers` on EVERY interval `[a, a') ⊆ [N, 2N)` (not only radix shells), every
base `b ≥ 2`, every degree `≥ 3`: the bound `GLBound .one b P`. -/
theorem glbound_of_shells (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hlead : 0 < P.leadingCoeff)
    (hInt : ∀ Q : ℤ[X], Q.natDegree = P.natDegree → 0 < Q.leadingCoeff →
      ∀ (γ : ℝ), (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ D : ℕ,
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ ν₀ : ℕ, ∀ ν : ℕ, ν₀ ≤ ν →
      ∀ a a' : ℕ, b ^ ν ≤ a → a' ≤ 2 * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (Q.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c)) : GLBound .one b P := by
  intro γ hγ D
  -- uniform constants for the family `P(m x + r)`
  set pf : ℕ × ℕ → ℝ → ℝ → ℕ → Prop := fun i c C n => 1 ≤ i.1 → i.2 < i.1 → 0 ≤ C ∧
      ∀ ν : ℕ, n ≤ ν → ∀ a a' : ℕ, i.1 * b ^ ν ≤ a → a' ≤ (i.1 + 1) * b ^ ν →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ (Ico a a').filter (fun n => n % i.1 = i.2),
            Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) with hpf
  have hmono : ∀ i c c' C C' n n', 0 < c' → c' ≤ c → C ≤ C' → n ≤ n' → pf i c C n →
      pf i c' C' n' := by
    intro i c c' C C' n n' _ hcc hCC hnn h h1 h2
    obtain ⟨hC0, h⟩ := h h1 h2
    refine ⟨hC0.trans hCC, fun ν hν a a' ha ha' R hR => (h ν (hnn.trans hν) a a' ha ha' R hR).trans ?_⟩
    have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
    have : ((b : ℝ) ^ ν) ^ (1 - c) ≤ ((b : ℝ) ^ ν) ^ (1 - c') :=
      Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
    have h0 : 0 ≤ ((b : ℝ) ^ ν) ^ (1 - c) := by positivity
    calc C * ((b : ℝ) ^ ν) ^ (1 - c) ≤ C' * ((b : ℝ) ^ ν) ^ (1 - c) :=
          mul_le_mul_of_nonneg_right hCC h0
      _ ≤ C' * ((b : ℝ) ^ ν) ^ (1 - c') := mul_le_mul_of_nonneg_left this (hC0.trans hCC)
  have hex : ∀ i ∈ (range b ×ˢ range b), ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ n : ℕ, pf i c C n := by
    intro i _
    by_cases h : 1 ≤ i.1 ∧ i.2 < i.1
    · obtain ⟨c, hc, C, ν₀, hC0, hb'⟩ := prog_block b hb P hlead hInt γ hγ D i.1 i.2 h.1 h.2
      exact ⟨c, hc, C, ν₀, fun _ _ => ⟨hC0, hb'⟩⟩
    · exact ⟨1, one_pos, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  obtain ⟨c, hc, C, n₀, hall⟩ := fin_uniform _ pf hmono hex
  set c' : ℝ := min c 1 with hc'
  have hc'0 : 0 < c' := lt_min hc one_pos
  have hc'1 : c' ≤ 1 := min_le_right _ _
  have hcc' : c' ≤ c := min_le_left _ _
  have hC0 : 0 ≤ C := (hall (1, 0) (by simp [mem_product]; omega) le_rfl one_pos).1
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  -- decade bound: `[b^ν, b^{ν+1})`
  have hdec : ∀ ν : ℕ, n₀ ≤ ν → ∀ R : ℝ[X], R.natDegree ≤ D → ∀ a a' : ℕ, b ^ ν ≤ a →
      a' ≤ b ^ (ν + 1) →
      ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
        ≤ (b : ℝ) * ((b : ℝ) * C * ((b : ℝ) ^ ν) ^ (1 - c)) := by
    intro ν hν R hR a a' ha ha'
    have hE : 0 ≤ (b : ℝ) * C * ((b : ℝ) ^ ν) ^ (1 - c) := by positivity
    have hp : ∀ m : ℕ, 1 ≤ m → m ≤ b - 1 → ∀ a a' : ℕ, m * b ^ ν ≤ a → a' ≤ (m + 1) * b ^ ν →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ (b : ℝ) * C * ((b : ℝ) ^ ν) ^ (1 - c) := by
      intro m hm1 hm2 a a' ha ha'
      rw [sum_residues _ _ m hm1]
      refine (norm_sum_le _ _).trans ?_
      have hr : ∀ r ∈ range m, ‖∑ n ∈ (Ico a a').filter (fun n => n % m = r),
            Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
            ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) := by
        intro r hr
        have hmem : (m, r) ∈ range b ×ˢ range b := by
          simp only [mem_product, mem_range]; rw [mem_range] at hr; omega
        exact ((hall (m, r) hmem) hm1 (mem_range.1 hr)).2 ν hν a a' ha ha' R hR
      refine (sum_le_sum hr).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul]
      have : (m : ℝ) ≤ b := by exact_mod_cast (by omega : m ≤ b)
      have h0 : 0 ≤ C * ((b : ℝ) ^ ν) ^ (1 - c) := by positivity
      nlinarith
    have hb1 : 1 ≤ b - 1 := by omega
    have := split_blocks _ (b ^ ν) (b - 1) _ hE hp (b - 1) hb1 le_rfl a a' ha
      (by rw [show b - 1 + 1 = b by omega, ← pow_succ']; exact ha')
    refine this.trans ?_
    have : ((b - 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast (by omega : b - 1 ≤ b)
    exact mul_le_mul_of_nonneg_right this hE
  refine ⟨c', hc'0, 2 * (b : ℝ) ^ 3 * C, b ^ (n₀ + 1), ?_⟩
  intro N hN a a' ha ha' R hR
  have hN0 : N ≠ 0 := by
    have : 0 < b ^ (n₀ + 1) := by positivity
    omega
  set μ := Nat.log b N with hμ
  have hlo : b ^ μ ≤ N := Nat.pow_log_le_self b hN0
  have hhi : N < b ^ (μ + 1) := Nat.lt_pow_succ_log_self (by omega) N
  have hμ0 : n₀ + 1 ≤ μ := Nat.le_log_of_pow_le (by omega) hN
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNc : 0 ≤ (N : ℝ) ^ (1 - c') := by positivity
  -- bounds of the two decade constants by `N^{1-c'}`
  have hpow1 : ((b : ℝ) ^ μ) ^ (1 - c) ≤ (N : ℝ) ^ (1 - c') := by
    have h1 : (1 : ℝ) ≤ (b : ℝ) ^ μ := one_le_pow₀ hbR
    calc ((b : ℝ) ^ μ) ^ (1 - c) ≤ ((b : ℝ) ^ μ) ^ (1 - c') :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ ≤ (N : ℝ) ^ (1 - c') :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlo) (by linarith)
  have hpow2 : ((b : ℝ) ^ (μ + 1)) ^ (1 - c) ≤ (b : ℝ) * (N : ℝ) ^ (1 - c') := by
    have h1 : (1 : ℝ) ≤ (b : ℝ) ^ (μ + 1) := one_le_pow₀ hbR
    have hbN : (b : ℝ) ^ (μ + 1) ≤ (b : ℝ) * N := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlo) (by positivity)
    calc ((b : ℝ) ^ (μ + 1)) ^ (1 - c) ≤ ((b : ℝ) ^ (μ + 1)) ^ (1 - c') :=
          Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ ≤ ((b : ℝ) * N) ^ (1 - c') := Real.rpow_le_rpow (by positivity) hbN (by linarith)
      _ = (b : ℝ) ^ (1 - c') * (N : ℝ) ^ (1 - c') := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (b : ℝ) * (N : ℝ) ^ (1 - c') := by
          apply mul_le_mul_of_nonneg_right _ hNc
          calc (b : ℝ) ^ (1 - c') ≤ (b : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hbR (by linarith)
            _ = b := Real.rpow_one _
  have hsum := two_ranges
    (fun n => Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ)))
    (b ^ μ) (b ^ (μ + 1)) (b ^ (μ + 2)) _ _ (by positivity) (by positivity)
    (fun a a' h h' => hdec μ (by omega) R hR a a' h h')
    (fun a a' h h' => hdec (μ + 1) (by omega) R hR a a' h h') a a' (by omega)
    (by
      have : 2 * N ≤ b ^ (μ + 2) := by
        rw [pow_succ]; have : 2 * N < 2 * b ^ (μ + 1) := by omega
        nlinarith
      omega)
  simp only [Spec.Weight.f, Complex.ofReal_one, one_mul]
  refine hsum.trans ?_
  have hb0 : (0 : ℝ) ≤ b := by positivity
  have e1 : (b : ℝ) * ((b : ℝ) * C * ((b : ℝ) ^ μ) ^ (1 - c))
      ≤ (b : ℝ) ^ 3 * C * (N : ℝ) ^ (1 - c') := by
    have : (b : ℝ) * ((b : ℝ) * C * ((b : ℝ) ^ μ) ^ (1 - c))
        = (b : ℝ) ^ 2 * C * ((b : ℝ) ^ μ) ^ (1 - c) := by ring
    rw [this]
    have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 3 := pow_le_pow_right₀ hbR (by norm_num)
    have := mul_le_mul hb2 (le_refl C) hC0 (by positivity)
    calc (b : ℝ) ^ 2 * C * ((b : ℝ) ^ μ) ^ (1 - c) ≤ (b : ℝ) ^ 2 * C * (N : ℝ) ^ (1 - c') :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)
      _ ≤ (b : ℝ) ^ 3 * C * (N : ℝ) ^ (1 - c') := mul_le_mul_of_nonneg_right this hNc
  have e2 : (b : ℝ) * ((b : ℝ) * C * ((b : ℝ) ^ (μ + 1)) ^ (1 - c))
      ≤ (b : ℝ) ^ 3 * C * (N : ℝ) ^ (1 - c') := by
    calc (b : ℝ) * ((b : ℝ) * C * ((b : ℝ) ^ (μ + 1)) ^ (1 - c))
        ≤ (b : ℝ) * ((b : ℝ) * C * ((b : ℝ) * (N : ℝ) ^ (1 - c'))) := by gcongr
      _ = (b : ℝ) ^ 3 * C * (N : ℝ) ^ (1 - c') := by ring
  linarith

/-- `GLBound .one` for every degree `≥ 3`, every base (from the closed INT theorem). -/
theorem glbound_deg3 (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) : GLBound .one b P :=
  glbound_of_shells b hb P hlead (fun Q hQ hQl γ hγ D =>
    H4.Int.integers_from_claims b hb Q (by omega) hQl γ hγ D)

/-- the single estimate from an integer bound on every `[N, 2N)` (twists of degree `≤ D + 1`). -/
theorem single_of_bound (b : ℕ) (P : ℤ[X]) (γ : ℝ) (D : ℕ)
    (h : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : ℝ[X], R.natDegree ≤ D + 1 →
        ‖∑ n ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c)) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ SingleEstD b P γ u₀ D := by
  obtain ⟨c, hc, C₁, N₀, hB⟩ := h
  set c' : ℝ := min c 1 with hc'
  have hc'0 : 0 < c' := lt_min hc one_pos
  have hc'1 : c' ≤ 1 := min_le_right _ _
  have hcc' : c' ≤ c := min_le_left _ _
  refine ⟨c' / 2, by positivity, c' / 2, by positivity, max C₁ 0, max N₀ 1, ?_⟩
  intro X hX k hk1 hkX' a a' ha ha' R hR
  have hX1 : 1 ≤ X := le_of_max_le_right hX
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkpos : (0 : ℝ) < k := by linarith
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  -- the phase of `n` (real division by `k`)
  set F : ℕ → ℂ := fun n => Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval ((n : ℝ) / k))
    with hF
  -- step 1: `x ↦ k x`
  have s1 : ∑ x ∈ Ico a a', Spec.e (γ * (Spec.sb b (P.eval ((k * x : ℕ) : ℤ)) : ℝ) + R.eval (x : ℝ))
      = ∑ n ∈ (Ico (k * a) (k * a')).filter (fun n => k ∣ n), F n := by
    apply Finset.sum_nbij' (fun x => k * x) (fun n => n / k)
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨Nat.mul_le_mul_left _ hx.1, Nat.mul_lt_mul_of_pos_left hx.2 (by omega)⟩,
        dvd_mul_right _ _⟩
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn
      simp only [Finset.mem_Ico]
      obtain ⟨⟨h1, h2⟩, ⟨q, rfl⟩⟩ := hn
      rw [Nat.mul_div_cancel_left _ (by omega)]
      exact ⟨Nat.le_of_mul_le_mul_left h1 (by omega), Nat.lt_of_mul_lt_mul_left h2⟩
    · intro x _; rw [Nat.mul_div_cancel_left _ (by omega)]
    · intro n hn
      simp only [Finset.mem_filter] at hn
      exact Nat.mul_div_cancel' hn.2
    · intro x _
      simp only [hF]
      congr 2
      push_cast
      field_simp
  -- step 2: detect `k ∣ n` by characters
  set Rj : ℕ → ℝ[X] := fun j => R.comp (Polynomial.C (1 / (k : ℝ)) * Polynomial.X) + Polynomial.C ((j : ℝ) / k) * Polynomial.X with hRj
  have s2 : ∑ n ∈ (Ico (k * a) (k * a')).filter (fun n => k ∣ n), F n
      = (1 / (k : ℂ)) * ∑ j ∈ range k, ∑ n ∈ Ico (k * a) (k * a'),
          Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + (Rj j).eval (n : ℝ)) := by
    rw [Finset.sum_filter, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have hind := indicator_modEq_eq_sum k hk1 (n : ℤ) 0
    have hiff : ((n : ℤ) ≡ 0 [ZMOD (k : ℤ)]) ↔ k ∣ n := by
      rw [Int.modEq_zero_iff_dvd]; exact Int.natCast_dvd_natCast
    have h1 : (if k ∣ n then F n else 0) = (if (n : ℤ) ≡ 0 [ZMOD (k : ℤ)] then (1 : ℂ) else 0) * F n := by
      by_cases hk : k ∣ n <;> simp [hk, hiff]
    rw [h1, hind, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hF, hRj, eval_add, eval_comp, eval_mul, eval_C, eval_X]
    rw [← CA.e_add]
    congr 1
    push_cast
    ring
  rw [s1, s2]
  -- step 3: bound
  have hN : N₀ ≤ k * X := le_trans (le_of_max_le_left hX) (Nat.le_mul_of_pos_left _ (by omega))
  have hRjd : ∀ j, (Rj j).natDegree ≤ D + 1 := by
    intro j
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_comp_le).trans ?_
      have : (Polynomial.C (1 / (k : ℝ)) * Polynomial.X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      calc R.natDegree * (Polynomial.C (1 / (k : ℝ)) * Polynomial.X).natDegree ≤ R.natDegree * 1 :=
            Nat.mul_le_mul_left _ this
        _ ≤ D + 1 := by omega
    · exact ((natDegree_C_mul_le _ _).trans natDegree_X_le).trans (by omega)
  have hbound : ∀ j ∈ range k, ‖∑ n ∈ Ico (k * a) (k * a'),
      Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + (Rj j).eval (n : ℝ))‖
        ≤ max C₁ 0 * ((k * X : ℕ) : ℝ) ^ (1 - c) := by
    intro j _
    refine (hB (k * X) hN (k * a) (k * a') (Nat.mul_le_mul_left _ ha)
      (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ ha') (Rj j) (hRjd j)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hkX : (1 : ℝ) ≤ ((k * X : ℕ) : ℝ) := by push_cast; nlinarith
  calc ‖(1 / (k : ℂ)) * ∑ j ∈ range k, ∑ n ∈ Ico (k * a) (k * a'),
          Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + (Rj j).eval (n : ℝ))‖
      ≤ (1 / (k : ℝ)) * ∑ j ∈ range k, max C₁ 0 * ((k * X : ℕ) : ℝ) ^ (1 - c) := by
        rw [norm_mul]
        have : ‖(1 / (k : ℂ))‖ = 1 / (k : ℝ) := by simp
        rw [this]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hbound))
          (by positivity)
    _ = max C₁ 0 * ((k * X : ℕ) : ℝ) ^ (1 - c) := by
        rw [sum_const, card_range, nsmul_eq_mul]; field_simp
    _ ≤ max C₁ 0 * (X : ℝ) ^ (1 - c' / 2) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
        have h1 : ((k * X : ℕ) : ℝ) ^ (1 - c) ≤ ((k * X : ℕ) : ℝ) ^ (1 - c') :=
          Real.rpow_le_rpow_of_exponent_le hkX (by linarith)
        refine h1.trans ?_
        rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
        have h2 : (k : ℝ) ^ (1 - c') ≤ (X : ℝ) ^ (c' / 2) := by
          calc (k : ℝ) ^ (1 - c') ≤ ((X : ℝ) ^ (c' / 2)) ^ (1 - c') :=
                Real.rpow_le_rpow (by positivity) hkX' (by linarith)
            _ = (X : ℝ) ^ (c' / 2 * (1 - c')) := by rw [← Real.rpow_mul (by positivity)]
            _ ≤ (X : ℝ) ^ (c' / 2) :=
                Real.rpow_le_rpow_of_exponent_le hXR (by nlinarith)
        calc (k : ℝ) ^ (1 - c') * (X : ℝ) ^ (1 - c') ≤ (X : ℝ) ^ (c' / 2) * (X : ℝ) ^ (1 - c') :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (X : ℝ) ^ (c' / 2 + (1 - c')) := by rw [← Real.rpow_add (by positivity)]
          _ = (X : ℝ) ^ (1 - c' / 2) := by ring_nf

/-- PR's single estimate for `d ≥ 3`, every base (from the closed integer theorem). -/
theorem single_deg3 (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ SingleEstD b P γ u₀ D := by
  refine single_of_bound b P γ D ?_
  obtain ⟨c, hc, C, N₀, h⟩ := glbound_deg3 b hb P hd hlead γ hγ (D + 1)
  refine ⟨c, hc, C, N₀, fun N hN a a' ha ha' R hR => ?_⟩
  have := h N hN a a' ha ha' R hR
  simpa [Spec.Weight.f] using this

/-- the integer theorem on every `[N, 2N)`: `H4.Spec.primes` for the weight `1`, every base,
every degree `≥ 3`. -/
theorem primes_one_deg3 (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', ((Spec.Weight.one).f n : ℂ)
            * Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) :=
  glbound_deg3 b hb P hd hlead γ hγ D

/-- Gelfond's equidistribution over the integers, every base, every degree `≥ 3` (first half
of `H4.Spec.gelfond` for `natDegree P ≥ 3`), unconditionally. -/
theorem gelfond_integers_deg3 (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1)) (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / N))
      Filter.atTop (nhds (1 / (m : ℝ))) := by
  have h1 : GLBound .one b P := glbound_deg3 b hb P hd hlead
  refine gl_ratio_tendsto .one (weight_norm_le _ (Or.inl rfl)) b hb P (by omega) hlead h1 m hm
      hcop r (fun N => (N : ℝ)) (fun N => Nat.cast_nonneg N) ?_ ?_ ?_ _ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact_mod_cast hN
  · intro N; simp [Spec.Weight.f]
  · intro c hc _ C; exact int_ratio c hc C
  · intro N
    rw [Finset.card_filter]; push_cast
    apply Finset.sum_congr rfl; intro n _
    by_cases q : Spec.sb b (P.eval (n : ℤ)) % m = r % m <;> simp [Spec.Weight.f, q]

/-- per-polynomial reduction: the single and pair estimates for ONE polynomial `P` (every
admissible `γ`) give `GLBound w b P` for every weight. -/
theorem glbound_of_single_pair (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff)
    (hS : ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ D : ℕ,
      ∃ u₀ : ℝ, 0 < u₀ ∧ SingleEstD b P γ u₀ D)
    (hP : ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ u : ℝ, 0 < u → PairEst b P γ u)
    (w : Spec.Weight) : GLBound w b P :=
  fun γ hγ D => primes_of_single_pair_D b hb P hd hlead γ D (hS γ hγ D) (hP γ hγ) w

/-- per-polynomial `H4.Spec.gelfond` (both halves) from that polynomial's `GLBound .one` and
`GLBound .primeInd`. -/
theorem gelfond_of_gl (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (h1 : GLBound .one b P) (h2 : GLBound .primeInd b P)
    (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1)) (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / N))
      Filter.atTop (nhds (1 / (m : ℝ))) ∧
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => n.Prime ∧ Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ)
          / ((range N).filter Nat.Prime).card))
      Filter.atTop (nhds (1 / (m : ℝ))) := by
  constructor
  · refine gl_ratio_tendsto .one (weight_norm_le _ (Or.inl rfl)) b hb P hd hlead h1 m hm hcop r
      (fun N => (N : ℝ)) (fun N => Nat.cast_nonneg N) ?_ ?_ ?_ _ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact_mod_cast hN
    · intro N; simp [Spec.Weight.f]
    · intro c hc _ C; exact int_ratio c hc C
    · intro N
      rw [Finset.card_filter]; push_cast
      apply Finset.sum_congr rfl; intro n _
      by_cases q : Spec.sb b (P.eval (n : ℤ)) % m = r % m <;> simp [Spec.Weight.f, q]
  · refine gl_ratio_tendsto .primeInd (weight_norm_le _ (Or.inr rfl)) b hb P hd hlead h2 m hm
      hcop r (fun N => (((range N).filter Nat.Prime).card : ℝ)) (fun N => Nat.cast_nonneg _)
      ?_ ?_ ?_ _ ?_
    · filter_upwards [Filter.eventually_ge_atTop 3] with N hN
      have : 0 < ((range N).filter Nat.Prime).card :=
        Finset.card_pos.mpr ⟨2, by simp [Nat.prime_two]; omega⟩
      exact_mod_cast this
    · intro N
      rw [Finset.card_filter]; push_cast
      apply Finset.sum_congr rfl; intro n _
      by_cases p : n.Prime <;> simp [Spec.Weight.f, p]
    · intro c hc hc1 C; exact prime_ratio c hc hc1 C
    · intro N
      rw [Finset.card_filter]; push_cast
      apply Finset.sum_congr rfl; intro n _
      by_cases p : n.Prime <;> by_cases q : Spec.sb b (P.eval (n : ℤ)) % m = r % m <;>
        simp [Spec.Weight.f, p, q]

/-- `H4.Spec.primes` (every weight) for `d ≥ 3` from the pair estimate alone. -/
theorem primes_deg3_of_pair (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (γ : ℝ) (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z)
    (hP : ∀ u : ℝ, 0 < u → PairEst b P γ u) (w : Spec.Weight) (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ a a' : ℕ, N ≤ a → a' ≤ 2 * N →
      ∀ R : ℝ[X], R.natDegree ≤ D →
        ‖∑ n ∈ Ico a a', (w.f n : ℂ) * Spec.e (γ * (Spec.sb b (P.eval (n : ℤ)) : ℝ) + R.eval (n : ℝ))‖
          ≤ C * (N : ℝ) ^ (1 - c) :=
  primes_of_single_pair_D b hb P (by omega) hlead γ D (single_deg3 b hb P hd hlead γ hγ D) hP w

/-- `H4.Spec.gelfond` (both halves) for one polynomial of degree `≥ 3` from its pair estimate. -/
theorem gelfond_deg3_of_pair (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff)
    (hP : ∀ γ : ℝ, (∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) → ∀ u : ℝ, 0 < u → PairEst b P γ u)
    (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1)) (r : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ) / N))
      Filter.atTop (nhds (1 / (m : ℝ))) ∧
    Filter.Tendsto (fun N : ℕ =>
        ((((range N).filter (fun n : ℕ => n.Prime ∧ Spec.sb b (P.eval (n : ℤ)) % m = r % m)).card : ℝ)
          / ((range N).filter Nat.Prime).card))
      Filter.atTop (nhds (1 / (m : ℝ))) :=
  gelfond_of_gl b hb P (by omega) hlead (glbound_deg3 b hb P hd hlead)
    (glbound_of_single_pair b hb P (by omega) hlead (single_deg3 b hb P hd hlead) hP .primeInd)
    m hm hcop r

end H4
