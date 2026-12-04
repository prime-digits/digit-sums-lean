import DigitSums.SquarefreeFourier

/-!
# Paper IIa, Section 4: proof of the squarefree theorem (Theorem 1 (ii) and (iii))

Paper: `papers/paper-IIa-elementary/two_summands_elementary.tex`, Section `sec:sqfree`.

Main results: `theorem_F_ii`, `theorem_F_iii`, and `theorem_F` (all of Theorem 1).

The proof follows Section 4: `T(n) = ∑_{𝒜(n)} ν(a) ν(b)` (`T_eq_sum_nu`); truncation of the Möbius
sums at `D` with a tail bounded by Cauchy–Schwarz (`tail_bound`); expansion into the counts of the
pairs with `d₁² ∣ a`, `d₂² ∣ b` (`sum_nu0_expand`), each estimated shape by shape through one
residue class and Corollary 6 (`pair_estimate`); the constant `𝔖₂(n)` through a finite Euler product
(`euler_pairs`, `const_approx`). Differences from the paper's proof, none in a statement: the
truncation is `D = L^6`, not `L^4`, because the tail bounds used are cruder (`lcm_sum_full`,
`lcm_sum_tail` carry a `log D`); `W_q` is bounded by `111 √L` (`Wq_L24_le`), so the threshold beyond
which the residue-class error is small (`resid_small`) is far larger than the paper's
`L ≈ 10^8`; `𝔖₂(n) ≥ 19/36` (`S2_ge`) replaces the paper's `𝔖₂(n) > 0.645`.
-/

namespace DigitSums

open Finset ArithmeticFunction

/-! ### Arithmetic of squares -/

theorem gcd_sq_sq (a b : ℕ) : Nat.gcd (a ^ 2) (b ^ 2) = (Nat.gcd a b) ^ 2 := by
  rcases Nat.eq_zero_or_pos (Nat.gcd a b) with h | h
  · rw [Nat.gcd_eq_zero_iff] at h; obtain ⟨rfl, rfl⟩ := h; simp
  · obtain ⟨g, a', b', hg, hcop, rfl, rfl⟩ := Nat.exists_coprime' h
    rw [mul_pow, mul_pow, Nat.gcd_mul_right, Nat.gcd_mul_right,
      Nat.Coprime.gcd_eq_one (Nat.Coprime.pow 2 2 hcop), hcop.gcd_eq_one]
    ring

/-- The sum of `μ` over the divisors of `n ≥ 1` is `1` for `n = 1` and `0` otherwise. -/
theorem sum_divisors_moebius (n : ℕ) :
    ∑ d ∈ n.divisors, (moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply] at h
  exact h

/-- If `c` is squarefree, `d^2 ∣ b^2 c` exactly when `d ∣ b`. -/
theorem sq_dvd_sq_mul_squarefree {b c d : ℕ} (hb : 0 < b) (hc : Squarefree c) :
    d ^ 2 ∣ b ^ 2 * c ↔ d ∣ b := by
  constructor
  · intro h
    have hc0 : c ≠ 0 := hc.ne_zero
    have hd0 : d ≠ 0 := by
      rintro rfl; simp at h; omega
    rw [← Nat.factorization_le_iff_dvd hd0 hb.ne']
    have h' := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd0)
      (mul_ne_zero (pow_ne_zero 2 hb.ne') hc0)).2 h
    intro p
    have hp := h' p
    simp only [Nat.factorization_pow, Nat.factorization_mul (pow_ne_zero 2 hb.ne') hc0,
      Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] at hp
    have := hc.natFactorization_le_one p
    omega
  · intro h
    exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd h 2) c

/-- `ν₀(a) = ∑_{d ≤ D odd, d² ∣ a} μ(d)`; with `D ≥ a` this is `ν(a)` (`nu0_mono`). -/
noncomputable def nu0 (D a : ℕ) : ℤ :=
  ∑ d ∈ (range (D + 1)).filter (fun d => d % 2 = 1 ∧ d ^ 2 ∣ a), (moebius d : ℤ)

/-- For `a ≥ 1` with `4 ∤ a`, `ν(a) = ∑_{d odd, d^2 ∣ a} μ(d)` is `1` if `a` is squarefree and `0`
otherwise. -/
theorem nu0_eq_squarefree {a : ℕ} (ha : 1 ≤ a) (h4 : ¬ 4 ∣ a) :
    nu0 a a = if Squarefree a then 1 else 0 := by
  obtain ⟨c, b, hc0, hb0, hbc, hc⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < a)
  have hbodd : b % 2 = 1 := by
    by_contra hb2
    apply h4
    rw [← hbc]
    have : 2 ∣ b := by omega
    obtain ⟨k, rfl⟩ := this
    exact ⟨k ^ 2 * c, by ring⟩
  have hset : (range (a + 1)).filter (fun d => d % 2 = 1 ∧ d ^ 2 ∣ a) = b.divisors := by
    ext d
    simp only [mem_filter, mem_range, Nat.mem_divisors]
    rw [← hbc, sq_dvd_sq_mul_squarefree hb0 hc]
    constructor
    · rintro ⟨_, _, hd⟩; exact ⟨hd, by omega⟩
    · rintro ⟨hd, _⟩
      refine ⟨?_, ?_, hd⟩
      · have := Nat.le_of_dvd hb0 hd
        have : b ≤ b ^ 2 * c := by nlinarith
        omega
      · obtain ⟨k, rfl⟩ := hd
        by_contra hdo
        have : 2 ∣ d := by omega
        have : 2 ∣ d * k := Dvd.dvd.mul_right this k
        omega
  unfold nu0
  rw [hset, sum_divisors_moebius]
  have hsq : Squarefree a ↔ b = 1 := by
    rw [← hbc]
    constructor
    · intro h
      have := h b (by rw [show b ^ 2 * c = b * b * c by ring]; exact ⟨c, rfl⟩)
      exact Nat.isUnit_iff.1 this
    · rintro rfl; simpa using hc
  by_cases h : b = 1
  · rw [ite_eq_left h, ite_eq_left (hsq.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hsq.1 h'))]

/-! ### Lemma 4 with an extra condition on the pair -/

section shapesG

variable (G : ℕ → ℕ → Prop) [∀ a b, Decidable (G a b)]

/-- `N_4(n)` restricted to the pairs with `G a b`. -/
def N4G (n : ℕ) : ℕ :=
  ((antidiagonal n).filter
    (fun p => (0 < p.1 ∧ 0 < p.2 ∧ ¬ 4 ∣ p.1 ∧ ¬ 4 ∣ p.2 ∧ s p.1 = s p.2) ∧ G p.1 p.2)).card

/-- The count of one shape with the condition `G`. -/
def shapeCount (ρ₁ ρ₂ q : ℕ) (d : ℤ) (M : ℕ) : ℕ :=
  ((range (M + 1)).filter
    (fun x => (s x : ℤ) - s (M - x) = d ∧ G (ρ₁ + q * x) (ρ₂ + q * (M - x)))).card

theorem card_shapeG (q : ℕ) (hq : q = 2 ∨ q = 4) {ρ₁ ρ₂ M n : ℕ} (d : ℤ) (h₁ : ρ₁ < q)
    (h₂ : ρ₂ < q) (hn : n = ρ₁ + ρ₂ + q * M)
    (hs : ∀ x y, s (ρ₁ + q * x) = s (ρ₂ + q * y) ↔ (s x : ℤ) - s y = d) :
    ((antidiagonal n).filter (fun p => (p.1 % q = ρ₁ ∧ s p.1 = s p.2) ∧ G p.1 p.2)).card =
      shapeCount G ρ₁ ρ₂ q d M := by
  unfold shapeCount
  apply Finset.card_nbij' (fun p => p.1 / q) (fun x => (ρ₁ + q * x, ρ₂ + q * (M - x)))
  · rintro ⟨a, b⟩ hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    obtain ⟨hab, ⟨hmod, hseq⟩, hG⟩ := hp
    have ha : a = ρ₁ + q * (a / q) := by rcases hq with rfl | rfl <;> omega
    have hle : a / q ≤ M := by rcases hq with rfl | rfl <;> omega
    have hb : b = ρ₂ + q * (M - a / q) := by rcases hq with rfl | rfl <;> omega
    refine ⟨Finset.mem_range.2 (by omega), ?_, ?_⟩
    · rw [ha, hb] at hseq; exact (hs _ _).1 hseq
    · rw [← ha, ← hb]; exact hG
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq,
      Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    obtain ⟨hx, hd, hG⟩ := hx
    refine ⟨by rcases hq with rfl | rfl <;> omega,
      ⟨by rcases hq with rfl | rfl <;> omega, (hs _ _).2 hd⟩, hG⟩
  · rintro ⟨a, b⟩ hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq,
      Finset.HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨hab, ⟨hmod, -⟩, -⟩ := hp
    ext <;> simp only <;> rcases hq with rfl | rfl <;> omega
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx
    simp only
    rcases hq with rfl | rfl <;> omega

theorem N4G_split {n : ℕ} (q₁ r₁ q₂ r₂ : ℕ)
    (hcover : ∀ a b, a + b = n →
      (0 < a ∧ 0 < b ∧ ¬ 4 ∣ a ∧ ¬ 4 ∣ b ↔ a % q₁ = r₁ ∨ a % q₂ = r₂))
    (hdisj : ∀ a, ¬ (a % q₁ = r₁ ∧ a % q₂ = r₂)) :
    N4G G n = ((antidiagonal n).filter
        (fun p => (p.1 % q₁ = r₁ ∧ s p.1 = s p.2) ∧ G p.1 p.2)).card
      + ((antidiagonal n).filter (fun p => (p.1 % q₂ = r₂ ∧ s p.1 = s p.2) ∧ G p.1 p.2)).card := by
  rw [← Finset.card_union_of_disjoint]
  · unfold N4G
    rw [← Finset.filter_or]
    congr 1
    apply Finset.filter_congr
    rintro ⟨a, b⟩ hp
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hc := hcover a b hp
    simp only
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h⟩, hG⟩
      rcases hc.1 ⟨h1, h2, h3, h4⟩ with h' | h'
      · exact Or.inl ⟨⟨h', h⟩, hG⟩
      · exact Or.inr ⟨⟨h', h⟩, hG⟩
    · rintro (⟨⟨h1, h⟩, hG⟩ | ⟨⟨h1, h⟩, hG⟩)
      · obtain ⟨g1, g2, g3, g4⟩ := hc.2 (Or.inl h1)
        exact ⟨⟨g1, g2, g3, g4, h⟩, hG⟩
      · obtain ⟨g1, g2, g3, g4⟩ := hc.2 (Or.inr h1)
        exact ⟨⟨g1, g2, g3, g4, h⟩, hG⟩
  · rw [Finset.disjoint_filter]
    rintro p - ⟨⟨h1, -⟩, -⟩ ⟨⟨h2, -⟩, -⟩
    exact hdisj p.1 ⟨h1, h2⟩

/-- The shapes of Lemma 4, as `(ρ₁, ρ₂, 2^e, d, M)`. -/
def shapes (n : ℕ) : List (ℕ × ℕ × ℕ × ℤ × ℕ) :=
  if n % 4 = 2 then [(1, 1, 2, 0, (n - 2) / 2)]
  else if n % 4 = 0 then [(1, 1, 2, 0, (n - 2) / 2), (2, 2, 4, 0, (n - 4) / 4)]
  else if n % 4 = 3 then [(1, 2, 4, 0, (n - 3) / 4), (2, 1, 4, 0, (n - 3) / 4)]
  else [(3, 2, 4, -1, (n - 5) / 4), (2, 3, 4, 1, (n - 5) / 4)]

/-- **Lemma 4 with a condition**: for `n ≥ 5`, the pairs of `𝒜(n)` with `G a b` are counted
shape by shape. -/
theorem N4G_eq_sum_shapes {n : ℕ} (hn : 5 ≤ n) :
    N4G G n =
      ((shapes n).map (fun t => shapeCount G t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)).sum := by
  unfold shapes
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h4 | h4 | h4 | h4
  · simp only [h4, show ¬ (0 = 2) by omega, ite_true, ite_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [N4G_split G 2 1 4 2 (fun a b h => by omega) (fun a => by omega),
      card_shapeG G 2 (Or.inl rfl) (ρ₁ := 1) (ρ₂ := 1) (M := (n - 2) / 2) (n := n) 0
        (by norm_num) (by norm_num) (by omega) s_hs_one_one,
      card_shapeG G 4 (Or.inr rfl) (ρ₁ := 2) (ρ₂ := 2) (M := (n - 4) / 4) (n := n) 0
        (by norm_num) (by norm_num) (by omega) s_hs_two_two]
  · simp only [h4, show ¬ (1 = 2) by omega, show ¬ (1 = 0) by omega, show ¬ (1 = 3) by omega,
      ite_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [N4G_split G 4 3 4 2 (fun a b h => by omega) (fun a => by omega),
      card_shapeG G 4 (Or.inr rfl) (ρ₁ := 3) (ρ₂ := 2) (M := (n - 5) / 4) (n := n) (-1)
        (by norm_num) (by norm_num) (by omega) s_hs_three_two,
      card_shapeG G 4 (Or.inr rfl) (ρ₁ := 2) (ρ₂ := 3) (M := (n - 5) / 4) (n := n) 1
        (by norm_num) (by norm_num) (by omega) s_hs_two_three]
  · simp only [h4, ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [← card_shapeG G 2 (Or.inl rfl) (ρ₁ := 1) (ρ₂ := 1) (M := (n - 2) / 2) (n := n) 0
      (by norm_num) (by norm_num) (by omega) s_hs_one_one]
    unfold N4G
    congr 1
    apply Finset.filter_congr
    rintro ⟨a, b⟩ hp
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h⟩, hG⟩; exact ⟨⟨by omega, h⟩, hG⟩
    · rintro ⟨⟨h1, h⟩, hG⟩; exact ⟨⟨by omega, by omega, by omega, by omega, h⟩, hG⟩
  · simp only [h4, show ¬ (3 = 2) by omega, show ¬ (3 = 0) by omega, ite_true, ite_false,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [N4G_split G 4 1 4 2 (fun a b h => by omega) (fun a => by omega),
      card_shapeG G 4 (Or.inr rfl) (ρ₁ := 1) (ρ₂ := 2) (M := (n - 3) / 4) (n := n) 0
        (by norm_num) (by norm_num) (by omega) s_hs_one_two,
      card_shapeG G 4 (Or.inr rfl) (ρ₁ := 2) (ρ₂ := 1) (M := (n - 3) / 4) (n := n) 0
        (by norm_num) (by norm_num) (by omega) s_hs_two_one]

end shapesG

/-- Each shape of `n`: `q ∈ {2, 4}`, `ρ₁, ρ₂ < q`, `n = ρ₁ + ρ₂ + q M`, and `8 M ≥ n` for
`n ≥ 13`. -/
theorem shapes_spec {n : ℕ} (hn : 13 ≤ n) {t : ℕ × ℕ × ℕ × ℤ × ℕ} (ht : t ∈ shapes n) :
    (t.2.2.1 = 2 ∨ t.2.2.1 = 4) ∧ t.1 < t.2.2.1 ∧ t.2.1 < t.2.2.1 ∧
      n = t.1 + t.2.1 + t.2.2.1 * t.2.2.2.2 ∧ n ≤ 8 * t.2.2.2.2 ∧ 2 * t.2.2.2.2 ≤ n := by
  unfold shapes at ht
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h4 | h4 | h4 | h4 <;>
  simp only [h4, show ¬ (0 = 2) by omega, show ¬ (1 = 2) by omega, show ¬ (1 = 0) by omega,
    show ¬ (1 = 3) by omega, show ¬ (3 = 2) by omega, show ¬ (3 = 0) by omega,
    ite_true, ite_false, List.mem_cons, List.mem_nil_iff, or_false] at ht <;>
  rcases ht with rfl | rfl <;> simp <;> omega

/-- The shapes add up to `N_4(n)`. -/
theorem sum_shapes_Nd {n : ℕ} (hn : 5 ≤ n) :
    ((shapes n).map (fun t => Nd t.2.2.2.1 t.2.2.2.2)).sum = N4 n := by
  unfold shapes
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h4 | h4 | h4 | h4
  · simp only [h4, show ¬ (0 = 2) by omega, ite_true, ite_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [N4_eq_shapes_zero h4 (by omega)]
  · simp only [h4, show ¬ (1 = 2) by omega, show ¬ (1 = 0) by omega, show ¬ (1 = 3) by omega,
      ite_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [N4_eq_shapes_one h4 (by omega)]
  · simp only [h4, ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [N4_eq_shapes_two h4]
  · simp only [h4, show ¬ (3 = 2) by omega, show ¬ (3 = 0) by omega, ite_true, ite_false,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [N4_eq_shapes_three h4]

/-! ### One residue class or none -/

/-- The residues `a < lcm(A, B)` with `A ∣ a` and `B ∣ n - a`: one if `gcd(A, B) ∣ n`, none
otherwise (Chinese remainder theorem). -/
theorem card_crt {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (n : ℕ) :
    ((range (Nat.lcm A B)).filter (fun a => A ∣ a ∧ (B : ℤ) ∣ (n : ℤ) - a)).card =
      if Nat.gcd A B ∣ n then 1 else 0 := by
  have hQ : 0 < Nat.lcm A B := Nat.lcm_pos hA hB
  by_cases h : Nat.gcd A B ∣ n
  · rw [ite_eq_left h, card_eq_one]
    have h0 : 0 ≡ n [MOD Nat.gcd A B] := (Nat.modEq_zero_iff_dvd.2 h).symm
    obtain ⟨k, hkA, hkB⟩ := Nat.chineseRemainder' h0
    refine ⟨k % Nat.lcm A B, ?_⟩
    have hk0A : k % Nat.lcm A B ≡ 0 [MOD A] :=
      ((Nat.mod_modEq k _).of_dvd (Nat.dvd_lcm_left A B)).trans hkA
    have hknB : k % Nat.lcm A B ≡ n [MOD B] :=
      ((Nat.mod_modEq k _).of_dvd (Nat.dvd_lcm_right A B)).trans hkB
    ext a
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨ha, hAa, hBa⟩
      have h1 : a ≡ k % Nat.lcm A B [MOD A] := (Nat.modEq_zero_iff_dvd.2 hAa).trans hk0A.symm
      have h2 : a ≡ k % Nat.lcm A B [MOD B] :=
        (Nat.modEq_iff_dvd.2 hBa).trans hknB.symm
      have h3 := (Nat.modEq_and_modEq_iff_modEq_lcm.1 ⟨h1, h2⟩)
      unfold Nat.ModEq at h3
      rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (Nat.mod_lt _ hQ)] at h3
    · rintro rfl
      refine ⟨Nat.mod_lt _ hQ, Nat.modEq_zero_iff_dvd.1 hk0A, ?_⟩
      exact (Nat.modEq_iff_dvd.1 hknB)
  · rw [ite_eq_right h, card_eq_zero, filter_eq_empty_iff]
    rintro a - ⟨hAa, hBa⟩
    apply h
    have g1 : (Nat.gcd A B : ℤ) ∣ a := by exact_mod_cast (Nat.gcd_dvd_left A B).trans hAa
    have g2 : (Nat.gcd A B : ℤ) ∣ (n : ℤ) - a :=
      (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right A B)).trans hBa
    have := dvd_add g1 g2
    simp only [add_sub_cancel] at this
    exact_mod_cast this

/-- The same count after the affine change `a = ρ + u r` with `u` invertible modulo `lcm(A, B)`. -/
theorem card_crt_affine {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (n ρ u : ℕ)
    (hu : Nat.Coprime u (Nat.lcm A B)) :
    ((range (Nat.lcm A B)).filter
      (fun r => A ∣ ρ + u * r ∧ (B : ℤ) ∣ (n : ℤ) - ((ρ + u * r : ℕ) : ℤ))).card =
      if Nat.gcd A B ∣ n then 1 else 0 := by
  set Q := Nat.lcm A B with hQdef
  have hQ : 0 < Q := Nat.lcm_pos hA hB
  have hAQ : A ∣ Q := Nat.dvd_lcm_left A B
  have hBQ : B ∣ Q := Nat.dvd_lcm_right A B
  -- membership is invariant under reducing `ρ + u r` modulo `Q`
  have hmemA : ∀ y : ℕ, A ∣ y % Q ↔ A ∣ y := fun y => Nat.dvd_mod_iff hAQ
  have hmemB : ∀ y : ℕ, (B : ℤ) ∣ (n : ℤ) - ((y % Q : ℕ) : ℤ) ↔ (B : ℤ) ∣ (n : ℤ) - (y : ℤ) := by
    intro y
    have e : (n : ℤ) - ((y % Q : ℕ) : ℤ) = ((n : ℤ) - y) + (Q : ℤ) * ((y / Q : ℕ) : ℤ) := by
      have := Nat.mod_add_div y Q
      have : ((y % Q : ℕ) : ℤ) + (Q : ℤ) * ((y / Q : ℕ) : ℤ) = y := by exact_mod_cast this
      linarith
    rw [e]
    have hBQ' : (B : ℤ) ∣ (Q : ℤ) * ((y / Q : ℕ) : ℤ) :=
      Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 hBQ) _
    exact dvd_add_left hBQ'
  rw [← card_crt hA hB n]
  apply Finset.card_bij (fun r _ => (ρ + u * r) % Q)
  · intro r hr
    simp only [mem_filter, mem_range] at hr ⊢
    exact ⟨Nat.mod_lt _ hQ, (hmemA _).2 hr.2.1, (hmemB _).2 hr.2.2⟩
  · intro r1 hr1 r2 hr2 heq
    simp only [mem_filter, mem_range] at hr1 hr2
    have h1 : ρ + u * r1 ≡ ρ + u * r2 [MOD Q] := heq
    have h2 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hu)
      (Nat.ModEq.add_left_cancel' ρ h1)
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt hr1.1, Nat.mod_eq_of_lt hr2.1] at h2
  · intro a ha
    simp only [mem_filter, mem_range] at ha
    obtain ⟨r, hr, hur⟩ := Nat.exists_mul_mod_eq_of_coprime (a + Q * ρ - ρ) hu hQ.ne'
    have himg : (ρ + u * r) % Q = a := by
      rw [Nat.add_mod, hur, ← Nat.add_mod, show ρ + (a + Q * ρ - ρ) = a + Q * ρ by
        have : ρ ≤ Q * ρ := Nat.le_mul_of_pos_left ρ hQ
        omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha.1]
    refine ⟨r, ?_, himg⟩
    simp only [mem_filter, mem_range]
    refine ⟨hr, (hmemA _).1 (himg ▸ ha.2.1), (hmemB _).1 (himg ▸ ha.2.2)⟩

/-! ### The pairs with `d₁² ∣ a`, `d₂² ∣ b`: one shape -/

/-- The condition `d₁² ∣ a`, `d₂² ∣ b`. -/
def Gd (d₁ d₂ a b : ℕ) : Prop := d₁ ^ 2 ∣ a ∧ d₂ ^ 2 ∣ b

instance (d₁ d₂ a b : ℕ) : Decidable (Gd d₁ d₂ a b) := by unfold Gd; infer_instance

theorem one_sub_θ₀_nonneg : 0 ≤ 1 - θ₀ := by
  unfold θ₀
  have := Real.neg_one_le_cos (Real.pi / 32)
  linarith

theorem one_sub_θ₀_le_one : 1 - θ₀ ≤ 1 := by
  unfold θ₀
  have := Real.cos_le_one (Real.pi / 32)
  linarith

/-- In one shape, `d₁² ∣ a(x)` and `d₂² ∣ b(x)` depend only on `x` modulo `lcm(d₁², d₂²)`. -/
theorem Gd_shape_iff {d₁ d₂ ρ₁ ρ₂ u M n x : ℕ} (hn : n = ρ₁ + ρ₂ + u * M) (hx : x ≤ M) :
    Gd d₁ d₂ (ρ₁ + u * x) (ρ₂ + u * (M - x)) ↔
      d₁ ^ 2 ∣ ρ₁ + u * (x % Nat.lcm (d₁ ^ 2) (d₂ ^ 2)) ∧
        ((d₂ ^ 2 : ℕ) : ℤ) ∣ (n : ℤ) - ((ρ₁ + u * (x % Nat.lcm (d₁ ^ 2) (d₂ ^ 2)) : ℕ) : ℤ) := by
  set Q := Nat.lcm (d₁ ^ 2) (d₂ ^ 2)
  have hxQ := Nat.mod_add_div x Q
  have hAQ : d₁ ^ 2 ∣ Q := Nat.dvd_lcm_left _ _
  have hBQ : d₂ ^ 2 ∣ Q := Nat.dvd_lcm_right _ _
  unfold Gd
  have eA : ρ₁ + u * x = (ρ₁ + u * (x % Q)) + u * Q * (x / Q) := by
    conv_lhs => rw [← hxQ]
    ring
  have hxZ : (x : ℤ) = ((x % Q : ℕ) : ℤ) + (Q : ℤ) * ((x / Q : ℕ) : ℤ) := by
    exact_mod_cast hxQ.symm
  have eB : ((ρ₂ + u * (M - x) : ℕ) : ℤ) =
      ((n : ℤ) - ((ρ₁ + u * (x % Q) : ℕ) : ℤ)) - (u * Q * (x / Q) : ℕ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hx, hn]
    simp only [Nat.cast_add, Nat.cast_mul]
    linear_combination (-(u : ℤ)) * hxZ
  have hdA : d₁ ^ 2 ∣ u * Q * (x / Q) := Dvd.dvd.mul_right (Dvd.dvd.mul_left hAQ u) _
  have hdB : ((d₂ ^ 2 : ℕ) : ℤ) ∣ ((u * Q * (x / Q) : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.2 (Dvd.dvd.mul_right (Dvd.dvd.mul_left hBQ u) _)
  have hB : d₂ ^ 2 ∣ ρ₂ + u * (M - x) ↔
      ((d₂ ^ 2 : ℕ) : ℤ) ∣ (n : ℤ) - ((ρ₁ + u * (x % Q) : ℕ) : ℤ) := by
    rw [← Int.natCast_dvd_natCast, eB, dvd_sub_left hdB]
  rw [eA, Nat.dvd_add_left hdA, hB]

/-- In one shape, the pairs with `d₁² ∣ a`, `d₂² ∣ b` are the `x` in the residue classes `R`. -/
theorem shapeCount_Gd_eq_sum {d₁ d₂ ρ₁ ρ₂ u M n : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (d : ℤ)
    (hn : n = ρ₁ + ρ₂ + u * M) :
    shapeCount (Gd d₁ d₂) ρ₁ ρ₂ u d M =
      ∑ r ∈ (range (Nat.lcm (d₁ ^ 2) (d₂ ^ 2))).filter (fun r => d₁ ^ 2 ∣ ρ₁ + u * r ∧
          ((d₂ ^ 2 : ℕ) : ℤ) ∣ (n : ℤ) - ((ρ₁ + u * r : ℕ) : ℤ)),
        ((range (M + 1)).filter (fun x => x ≡ r [MOD Nat.lcm (d₁ ^ 2) (d₂ ^ 2)] ∧
          (s x : ℤ) - s (M - x) = d)).card := by
  set Q := Nat.lcm (d₁ ^ 2) (d₂ ^ 2)
  set R := (range Q).filter (fun r => d₁ ^ 2 ∣ ρ₁ + u * r ∧
    ((d₂ ^ 2 : ℕ) : ℤ) ∣ (n : ℤ) - ((ρ₁ + u * r : ℕ) : ℤ))
  unfold shapeCount
  have hQ0 : 0 < Q := Nat.lcm_pos (pow_pos hd₁ 2) (pow_pos hd₂ 2)
  have hfilter : (range (M + 1)).filter
      (fun x => (s x : ℤ) - s (M - x) = d ∧ Gd d₁ d₂ (ρ₁ + u * x) (ρ₂ + u * (M - x))) =
      (range (M + 1)).filter (fun x => (s x : ℤ) - s (M - x) = d ∧ x % Q ∈ R) := by
    apply filter_congr
    intro x hx
    have hxM : x ≤ M := by simp at hx; omega
    rw [Gd_shape_iff hn hxM]
    simp only [R, mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Nat.mod_lt _ hQ0, h2⟩
    · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
  rw [hfilter, card_eq_sum_card_fiberwise (f := fun x => x % Q) (t := R)]
  · apply sum_congr rfl
    intro r hr
    have hrQ : r < Q := by simp only [R, mem_filter, mem_range] at hr; exact hr.1
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro x _
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨by unfold Nat.ModEq; rw [Nat.mod_eq_of_lt hrQ]; exact h3, h1⟩
    · rintro ⟨h1, h2⟩
      have h3 : x % Q = r := by unfold Nat.ModEq at h1; rwa [Nat.mod_eq_of_lt hrQ] at h1
      exact ⟨⟨h2, h3 ▸ hr⟩, h3⟩
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq] at hx
    exact Finset.mem_coe.2 hx.2.2

/-! ### The pairs with `d₁² ∣ a`, `d₂² ∣ b`: the estimate -/

/-- The density of the pairs with `d₁² ∣ a`, `d₂² ∣ b`:
`[gcd(d₁², d₂²) ∣ n] / lcm(d₁², d₂²)`, which is the paper's `[g² ∣ n] g² / (d₁ d₂)²`. -/
noncomputable def cc (n d₁ d₂ : ℕ) : ℝ :=
  if Nat.gcd (d₁ ^ 2) (d₂ ^ 2) ∣ n then 1 / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) else 0

theorem lcm_sq_odd {d₁ d₂ : ℕ} (h₁ : d₁ % 2 = 1) (h₂ : d₂ % 2 = 1) :
    Nat.lcm (d₁ ^ 2) (d₂ ^ 2) % 2 = 1 := by
  have hdvd : Nat.lcm (d₁ ^ 2) (d₂ ^ 2) ∣ d₁ ^ 2 * d₂ ^ 2 := Nat.lcm_dvd_mul _ _
  by_contra h
  have h2 : 2 ∣ Nat.lcm (d₁ ^ 2) (d₂ ^ 2) := by omega
  have := h2.trans hdvd
  rcases (Nat.Prime.dvd_mul Nat.prime_two).1 this with h | h <;>
  · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h; omega

theorem coprime_shape_lcm {u d₁ d₂ : ℕ} (hu : u = 2 ∨ u = 4) (h₁ : d₁ % 2 = 1)
    (h₂ : d₂ % 2 = 1) : Nat.Coprime u (Nat.lcm (d₁ ^ 2) (d₂ ^ 2)) := by
  have hodd := lcm_sq_odd h₁ h₂
  have h2 : Nat.Coprime 2 (Nat.lcm (d₁ ^ 2) (d₂ ^ 2)) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
  rcases hu with rfl | rfl
  · exact h2
  · exact (show (4 : ℕ) = 2 ^ 2 by norm_num) ▸ Nat.Coprime.pow_left 2 h2

/-- One shape: `|#{x : D(x) = d, d₁² ∣ a(x), d₂² ∣ b(x)} - ε N^{(d)}(M) / Q| ≤ ε 2^L (1-θ₀)^⌊L/W_Q⌋`
with `ε = [gcd(d₁², d₂²) ∣ n]`, `Q = lcm(d₁², d₂²) ≥ 3`, `L = L(M)`. -/
theorem shape_estimate {d₁ d₂ ρ₁ ρ₂ u M n : ℕ} (hd₁ : d₁ % 2 = 1) (hd₂ : d₂ % 2 = 1)
    (hQ : 3 ≤ Nat.lcm (d₁ ^ 2) (d₂ ^ 2)) (hu : u = 2 ∨ u = 4) (d : ℤ)
    (hn : n = ρ₁ + ρ₂ + u * M) :
    |(shapeCount (Gd d₁ d₂) ρ₁ ρ₂ u d M : ℝ) -
        (if Nat.gcd (d₁ ^ 2) (d₂ ^ 2) ∣ n then 1 else 0) * (Nd d M : ℝ) /
          Nat.lcm (d₁ ^ 2) (d₂ ^ 2)| ≤
      (if Nat.gcd (d₁ ^ 2) (d₂ ^ 2) ∣ n then 1 else 0) *
        (2 ^ M.size * (1 - θ₀) ^ (M.size / Wq (Nat.lcm (d₁ ^ 2) (d₂ ^ 2)))) := by
  set Q := Nat.lcm (d₁ ^ 2) (d₂ ^ 2)
  have hpos₁ : 0 < d₁ := by omega
  have hpos₂ : 0 < d₂ := by omega
  rw [shapeCount_Gd_eq_sum hpos₁ hpos₂ d hn]
  have hcard := card_crt_affine (pow_pos hpos₁ 2) (pow_pos hpos₂ 2) n ρ₁ u
    (coprime_shape_lcm hu hd₁ hd₂)
  by_cases hg : Nat.gcd (d₁ ^ 2) (d₂ ^ 2) ∣ n
  · rw [ite_eq_left hg] at hcard ⊢
    obtain ⟨r, hr⟩ := card_eq_one.1 hcard
    rw [hr, sum_singleton, one_mul, one_mul]
    exact cor_classes M hQ (lcm_sq_odd hd₁ hd₂) d r
  · rw [ite_eq_right hg] at hcard ⊢
    rw [card_eq_zero.1 hcard, sum_empty]
    simp

theorem abs_list_sum_sub_le {α : Type*} (l : List α) (f g : α → ℝ) (b : ℝ)
    (h : ∀ t ∈ l, |f t - g t| ≤ b) : |(l.map f).sum - (l.map g).sum| ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun t ht => h t (List.mem_cons_of_mem a ht))
    calc |f a + (l.map f).sum - (g a + (l.map g).sum)|
        = |(f a - g a) + ((l.map f).sum - (l.map g).sum)| := by ring_nf
      _ ≤ |f a - g a| + |(l.map f).sum - (l.map g).sum| := abs_add_le _ _
      _ ≤ b + l.length * b := add_le_add h1 h2
      _ = ((l.length + 1 : ℕ) : ℝ) * b := by push_cast; ring

theorem shapes_length_le (n : ℕ) : (shapes n).length ≤ 2 := by
  unfold shapes; split_ifs <;> simp

/-- **Main part, one pair `(d₁, d₂)`** (Section 4, "Main part"): for `n ≥ 13` and odd `d₁, d₂`
with `Q = lcm(d₁², d₂²) ≥ 3`,
`|#{(a, b) ∈ 𝒜(n) : d₁² ∣ a, d₂² ∣ b} - c(d₁, d₂) N_4(n)| ≤ 2 n (1 - θ₀)^⌊(L(n) - 3)/W_Q⌋`. -/
theorem pair_estimate {n d₁ d₂ : ℕ} (hn : 13 ≤ n) (hd₁ : d₁ % 2 = 1) (hd₂ : d₂ % 2 = 1)
    (hQ : 3 ≤ Nat.lcm (d₁ ^ 2) (d₂ ^ 2)) :
    |(N4G (Gd d₁ d₂) n : ℝ) - cc n d₁ d₂ * N4 n| ≤
      2 * n * (1 - θ₀) ^ ((n.size - 3) / Wq (Nat.lcm (d₁ ^ 2) (d₂ ^ 2))) := by
  set Q := Nat.lcm (d₁ ^ 2) (d₂ ^ 2)
  set ε : ℝ := if Nat.gcd (d₁ ^ 2) (d₂ ^ 2) ∣ n then 1 else 0 with hε
  have hcc : cc n d₁ d₂ = ε / Q := by
    unfold cc; rw [hε]; split_ifs <;> simp [Q]
  have hε01 : 0 ≤ ε ∧ ε ≤ 1 := by rw [hε]; split_ifs <;> norm_num
  rw [N4G_eq_sum_shapes (Gd d₁ d₂) (by omega), ← sum_shapes_Nd (by omega), hcc]
  push_cast
  simp only [List.map_map, Function.comp_def]
  have hmul : ε / (Q : ℝ) * ((shapes n).map (fun t => (Nd t.2.2.2.1 t.2.2.2.2 : ℝ))).sum =
      ((shapes n).map (fun t => ε * (Nd t.2.2.2.1 t.2.2.2.2 : ℝ) / Q)).sum := by
    rw [← List.sum_map_mul_left]; congr 1; apply List.map_congr_left; intro t _; ring
  rw [hmul]
  have hρ0 := one_sub_θ₀_nonneg
  have hρ1 := one_sub_θ₀_le_one
  calc _ ≤ (shapes n).length * (n * (1 - θ₀) ^ ((n.size - 3) / Wq Q)) := by
        apply abs_list_sum_sub_le
        intro t ht
        obtain ⟨hu, h1, h2, hnM, h8, h2M⟩ := shapes_spec (by omega) ht
        have hest := shape_estimate (ρ₁ := t.1) (ρ₂ := t.2.1) (M := t.2.2.2.2) hd₁ hd₂ hQ hu
          t.2.2.2.1 hnM
        refine hest.trans ?_
        have hM1 : 1 ≤ t.2.2.2.2 := by omega
        have hsize : 0 < t.2.2.2.2.size := Nat.size_pos.2 (by omega)
        have hpow : 2 ^ t.2.2.2.2.size ≤ n := by
          have : 2 ^ (t.2.2.2.2.size - 1) ≤ t.2.2.2.2 := Nat.lt_size.1 (by omega)
          have e : 2 ^ t.2.2.2.2.size = 2 * 2 ^ (t.2.2.2.2.size - 1) := by
            rw [← pow_succ']; congr 1; omega
          omega
        have hsz : n.size ≤ t.2.2.2.2.size + 3 := by
          rw [Nat.size_le]
          have := Nat.lt_size_self t.2.2.2.2
          rw [pow_add]; omega
        have hexp : (n.size - 3) / Wq Q ≤ t.2.2.2.2.size / Wq Q :=
          Nat.div_le_div_right (by omega)
        have hρpow : (1 - θ₀) ^ (t.2.2.2.2.size / Wq Q) ≤ (1 - θ₀) ^ ((n.size - 3) / Wq Q) :=
          pow_le_pow_of_le_one hρ0 hρ1 hexp
        have hpowR : (2 : ℝ) ^ t.2.2.2.2.size ≤ n := by exact_mod_cast hpow
        calc ε * (2 ^ t.2.2.2.2.size * (1 - θ₀) ^ (t.2.2.2.2.size / Wq Q))
            ≤ 1 * (n * (1 - θ₀) ^ ((n.size - 3) / Wq Q)) := by
              apply mul_le_mul hε01.2 _ (by positivity) (by norm_num)
              exact mul_le_mul hpowR hρpow (by positivity) (by positivity)
          _ = n * (1 - θ₀) ^ ((n.size - 3) / Wq Q) := one_mul _
    _ ≤ 2 * (n * (1 - θ₀) ^ ((n.size - 3) / Wq Q)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast shapes_length_le n
    _ = 2 * n * (1 - θ₀) ^ ((n.size - 3) / Wq Q) := by ring

/-! ### The sieve identities -/

/-- `𝒜(n)`: the pairs counted by `N_4(n)`. -/
def Aset (n : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal n).filter (fun p => 0 < p.1 ∧ 0 < p.2 ∧ ¬ 4 ∣ p.1 ∧ ¬ 4 ∣ p.2 ∧ s p.1 = s p.2)

theorem N4_eq_card_Aset (n : ℕ) : N4 n = (Aset n).card := rfl

theorem N4G_eq_card (G : ℕ → ℕ → Prop) [∀ a b, Decidable (G a b)] (n : ℕ) :
    N4G G n = ((Aset n).filter (fun p => G p.1 p.2)).card := by
  unfold N4G Aset; rw [filter_filter]

theorem mem_Aset {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ Aset n) :
    p.1 + p.2 = n ∧ 0 < p.1 ∧ 0 < p.2 ∧ ¬ 4 ∣ p.1 ∧ ¬ 4 ∣ p.2 ∧ s p.1 = s p.2 := by
  simp only [Aset, mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
  exact ⟨hp.1, hp.2⟩

/-- The odd `d ≤ D`. -/
def Dodd (D : ℕ) : Finset ℕ := (range (D + 1)).filter (fun d => d % 2 = 1)

theorem nu0_eq_sum (D a : ℕ) :
    nu0 D a = ∑ d ∈ Dodd D, if d ^ 2 ∣ a then (moebius d : ℤ) else 0 := by
  unfold nu0 Dodd
  rw [← sum_filter, filter_filter]

theorem nu0_mono {a D D' : ℕ} (ha : 1 ≤ a) (hD : a ≤ D) (hD' : a ≤ D') : nu0 D a = nu0 D' a := by
  unfold nu0
  congr 1
  ext d
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨_, h1, h2⟩
    have : d ≤ a := by
      have := Nat.le_of_dvd (by omega) h2
      nlinarith
    exact ⟨by omega, h1, h2⟩
  · rintro ⟨_, h1, h2⟩
    have : d ≤ a := by
      have := Nat.le_of_dvd (by omega) h2
      nlinarith
    exact ⟨by omega, h1, h2⟩

/-- **Step 1 of Section 4**: `T(n) = ∑_{(a, b) ∈ 𝒜(n)} ν(a) ν(b)`, with `ν(a) = [a squarefree]`
written as a sum of `μ` over the odd `d` with `d² ∣ a`. -/
theorem T_eq_sum_nu (n : ℕ) : (T n : ℤ) = ∑ p ∈ Aset n, nu0 n p.1 * nu0 n p.2 := by
  have h : ∀ p ∈ Aset n, nu0 n p.1 * nu0 n p.2 =
      if Squarefree p.1 ∧ Squarefree p.2 then 1 else 0 := by
    intro p hp
    obtain ⟨hab, h1, h2, h3, h4, -⟩ := mem_Aset hp
    rw [nu0_mono h1 (by omega) le_rfl, nu0_mono h2 (by omega) le_rfl,
      nu0_eq_squarefree h1 h3, nu0_eq_squarefree h2 h4]
    split_ifs <;> simp_all
  rw [sum_congr rfl h, sum_boole]
  unfold T Aset
  rw [filter_filter]
  congr 2
  apply filter_congr
  intro p _
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2, not_four_dvd_of_squarefree h3, not_four_dvd_of_squarefree h4, h5⟩, h3, h4⟩
  · rintro ⟨⟨h1, h2, -, -, h5⟩, h3, h4⟩
    exact ⟨h1, h2, h3, h4, h5⟩

/-- **Main part of Section 4**:
`∑_{𝒜(n)} ν₀(a) ν₀(b) = ∑_{d₁, d₂ ≤ D odd} μ(d₁) μ(d₂) 𝒜(d₁, d₂)`. -/
theorem sum_nu0_expand (D n : ℕ) :
    ∑ p ∈ Aset n, nu0 D p.1 * nu0 D p.2 =
      ∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D,
        (moebius d₁ : ℤ) * moebius d₂ * (N4G (Gd d₁ d₂) n : ℤ) := by
  simp only [nu0_eq_sum, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d₁ _
  rw [sum_comm]
  apply sum_congr rfl
  intro d₂ _
  rw [N4G_eq_card, card_eq_sum_ones, sum_filter]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  unfold Gd
  split_ifs <;> simp_all

theorem N4G_one_one (n : ℕ) : N4G (Gd 1 1) n = N4 n := by
  rw [N4G_eq_card, N4_eq_card_Aset]
  congr 1
  apply filter_true_of_mem
  intro p _
  simp [Gd]

theorem cc_one_one (n : ℕ) : cc n 1 1 = 1 := by simp [cc]

/-! ### Sums of `1/e²` and of `1/lcm(d₁², d₂²)` -/

theorem inv_sq_le_telescope {a : ℝ} (ha : 1 ≤ a) :
    1 / a ^ 2 ≤ 1 / (a - 1 / 2) - 1 / (a + 1 - 1 / 2) := by
  have h1 : 0 < a - 1 / 2 := by linarith
  have h2 : 0 < a + 1 - 1 / 2 := by linarith
  have h3 : 0 < a ^ 2 := by positivity
  rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ h3 (mul_pos h1 h2)]
  nlinarith

theorem sum_inv_sq_Ico_aux (m : ℕ) (hm : 1 ≤ m) : ∀ k : ℕ,
    ∑ e ∈ Ico m (m + k), (1 : ℝ) / (e : ℝ) ^ 2 ≤
      1 / ((m : ℝ) - 1 / 2) - 1 / ((m : ℝ) + k - 1 / 2) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 by ring, sum_Ico_succ_top (by omega)]
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hkR : (0 : ℝ) ≤ k := by positivity
    have h2 := inv_sq_le_telescope (a := (m : ℝ) + k) (by linarith)
    push_cast
    have e1 : (m : ℝ) + (k + 1) - 1 / 2 = (m : ℝ) + k + 1 - 1 / 2 := by ring
    rw [e1]
    linarith

/-- `∑_{m ≤ e < X} 1/e² ≤ 2/m`. -/
theorem sum_inv_sq_Ico_le {m : ℕ} (hm : 1 ≤ m) (X : ℕ) :
    ∑ e ∈ Ico m X, (1 : ℝ) / (e : ℝ) ^ 2 ≤ 2 / m := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases le_or_gt X m with hX | hX
  · rw [Ico_eq_empty_of_le hX, sum_empty]; positivity
  · obtain ⟨k, rfl⟩ : ∃ k, X = m + k := ⟨X - m, by omega⟩
    refine (sum_inv_sq_Ico_aux m hm k).trans ?_
    have hkR : (0 : ℝ) ≤ k := by positivity
    have : 0 < 1 / ((m : ℝ) + k - 1 / 2) := by
      apply div_pos one_pos; linarith
    have h3 : 1 / ((m : ℝ) - 1 / 2) ≤ 2 / m := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    linarith

theorem sum_inv_sq_Icc_le (X : ℕ) : ∑ e ∈ Icc 1 X, (1 : ℝ) / (e : ℝ) ^ 2 ≤ 2 := by
  have := sum_inv_sq_Ico_le (le_refl 1) (X + 1)
  rw [show Icc 1 X = Ico 1 (X + 1) by ext x; simp only [mem_Icc, mem_Ico]; omega]
  simpa using this

/-- The multiples of `k` in `[1, X]` are the `k e`, `e ∈ [1, X/k]`. -/
theorem sum_multiples {k : ℕ} (hk : 1 ≤ k) (X : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ (Icc 1 X).filter (fun d => k ∣ d), f d = ∑ e ∈ Icc 1 (X / k), f (k * e) := by
  have himg : (Icc 1 X).filter (fun d => k ∣ d) = (Icc 1 (X / k)).image (fun e => k * e) := by
    ext d
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, e, rfl⟩
      have he : e ≠ 0 := by rintro rfl; simp at h1
      exact ⟨e, ⟨by omega, (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)⟩, rfl⟩
    · rintro ⟨e, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right k e⟩
      have := (Nat.le_div_iff_mul_le (by omega)).1 h2
      linarith
  rw [himg, sum_image]
  intro e1 _ e2 _ h
  exact Nat.eq_of_mul_eq_mul_left (by omega) h

theorem inv_sq_mul (k e : ℕ) :
    (1 : ℝ) / ((k * e : ℕ) : ℝ) ^ 2 = 1 / (k : ℝ) ^ 2 * (1 / (e : ℝ) ^ 2) := by
  push_cast; rw [mul_pow, one_div_mul_one_div]

theorem sum_multiples_inv_sq {k : ℕ} (hk : 1 ≤ k) (X : ℕ) :
    ∑ d ∈ (Icc 1 X).filter (fun d => k ∣ d), (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 / (k : ℝ) ^ 2 := by
  rw [sum_multiples hk]
  simp only [inv_sq_mul, ← mul_sum]
  have := sum_inv_sq_Icc_le (X / k)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  calc 1 / (k : ℝ) ^ 2 * ∑ i ∈ Icc 1 (X / k), 1 / (i : ℝ) ^ 2 ≤ 1 / (k : ℝ) ^ 2 * 2 := by
        gcongr
    _ = 2 / (k : ℝ) ^ 2 := by ring

theorem sum_multiples_inv_sq_gt {k : ℕ} (hk : 1 ≤ k) (X D : ℕ) :
    ∑ d ∈ (Icc 1 X).filter (fun d => k ∣ d ∧ D < d), (1 : ℝ) / (d : ℝ) ^ 2 ≤
      2 / ((k : ℝ) * (D + 1)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsplit : (Icc 1 X).filter (fun d => k ∣ d ∧ D < d) =
      ((Icc 1 X).filter (fun d => k ∣ d)).filter (fun d => D < d) := by
    rw [filter_filter]
  rw [hsplit, sum_filter, sum_multiples hk]
  set m := D / k + 1 with hm'
  have hm : 1 ≤ m := Nat.le_add_left 1 (D / k)
  have hmk : D + 1 ≤ k * m := Nat.lt_mul_div_succ D (by omega)
  have hle : ∑ e ∈ Icc 1 (X / k), (if D < k * e then (1 : ℝ) / ((k * e : ℕ) : ℝ) ^ 2 else 0) ≤
      ∑ e ∈ Ico m (X / k + 1), 1 / (k : ℝ) ^ 2 * (1 / (e : ℝ) ^ 2) := by
    rw [← sum_filter]
    simp only [inv_sq_mul]
    apply sum_le_sum_of_subset_of_nonneg
    · intro e he
      simp only [mem_filter, mem_Icc, mem_Ico] at he ⊢
      refine ⟨?_, by omega⟩
      by_contra h
      push Not at h
      have h1 : k * e ≤ k * (D / k) := Nat.mul_le_mul_left k (by omega)
      have h2 : k * (D / k) ≤ D := by
        have := Nat.div_mul_le_self D k; linarith [mul_comm (D / k) k]
      omega
    · intro e _ _; positivity
  refine hle.trans ?_
  rw [← mul_sum]
  have h2 := sum_inv_sq_Ico_le hm (X / k + 1)
  have hmR : ((D : ℝ) + 1) ≤ k * m := by exact_mod_cast hmk
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  calc 1 / (k : ℝ) ^ 2 * ∑ i ∈ Ico m (X / k + 1), 1 / (i : ℝ) ^ 2 ≤ 1 / (k : ℝ) ^ 2 * (2 / m) := by
        gcongr
    _ ≤ 2 / ((k : ℝ) * (D + 1)) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

theorem inv_lcm_sq {d₁ d₂ : ℕ} (h₁ : 1 ≤ d₁) (h₂ : 1 ≤ d₂) :
    (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) =
      (Nat.gcd d₁ d₂ : ℝ) ^ 2 / ((d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2) := by
  have h := Nat.gcd_mul_lcm (d₁ ^ 2) (d₂ ^ 2)
  rw [gcd_sq_sq] at h
  have hR : ((Nat.gcd d₁ d₂ : ℝ)) ^ 2 * (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) =
      (d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 := by exact_mod_cast h
  have hl : (0 : ℝ) < Nat.lcm (d₁ ^ 2) (d₂ ^ 2) := by
    exact_mod_cast Nat.lcm_pos (by positivity) (by positivity)
  have hd : (0 : ℝ) < (d₁ : ℝ) ^ 2 * (d₂ : ℝ) ^ 2 := by
    have : (0 : ℝ) < d₁ := by exact_mod_cast h₁
    have : (0 : ℝ) < d₂ := by exact_mod_cast h₂
    positivity
  rw [div_eq_div_iff hl.ne' hd.ne']
  linarith

/-- `1/lcm(d₁², d₂²) = gcd(d₁,d₂)²/(d₁ d₂)² ≤ ∑_{k ∣ d₁, k ∣ d₂} k²/(d₁ d₂)²`. -/
theorem lcm_sum_le {X : ℕ} (S₁ S₂ : Finset ℕ) (h₁ : S₁ ⊆ Icc 1 X) (h₂ : S₂ ⊆ Icc 1 X) :
    ∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂, (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) ≤
      ∑ k ∈ Icc 1 X, (k : ℝ) ^ 2 *
        ((∑ d₁ ∈ S₁.filter (fun d => k ∣ d), (1 : ℝ) / (d₁ : ℝ) ^ 2) *
          (∑ d₂ ∈ S₂.filter (fun d => k ∣ d), (1 : ℝ) / (d₂ : ℝ) ^ 2)) := by
  have step : ∀ d₁ ∈ S₁, ∀ d₂ ∈ S₂, (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) ≤
      ∑ k ∈ Icc 1 X, (if k ∣ d₁ ∧ k ∣ d₂ then (k : ℝ) ^ 2 * ((1 : ℝ) / (d₁ : ℝ) ^ 2 *
        ((1 : ℝ) / (d₂ : ℝ) ^ 2)) else 0) := by
    intro d₁ hd₁ d₂ hd₂
    have m₁ := mem_Icc.1 (h₁ hd₁)
    have m₂ := mem_Icc.1 (h₂ hd₂)
    rw [inv_lcm_sq m₁.1 m₂.1]
    have hg : Nat.gcd d₁ d₂ ∈ Icc 1 X := by
      rw [mem_Icc]
      exact ⟨Nat.gcd_pos_of_pos_left _ (by omega),
        (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d₁ d₂)).trans m₁.2⟩
    refine le_trans ?_ (single_le_sum (f := fun k => if k ∣ d₁ ∧ k ∣ d₂ then (k : ℝ) ^ 2 *
      ((1 : ℝ) / (d₁ : ℝ) ^ 2 * ((1 : ℝ) / (d₂ : ℝ) ^ 2)) else 0)
      (fun k _ => by split_ifs <;> positivity) hg)
    rw [ite_eq_left ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩]
    rw [div_eq_mul_one_div, one_div_mul_one_div]
  refine (sum_le_sum (fun d₁ hd₁ => sum_le_sum (fun d₂ hd₂ => step d₁ hd₁ d₂ hd₂))).trans
    (le_of_eq ?_)
  calc ∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂, ∑ k ∈ Icc 1 X, (if k ∣ d₁ ∧ k ∣ d₂ then (k : ℝ) ^ 2 *
        ((1 : ℝ) / (d₁ : ℝ) ^ 2 * ((1 : ℝ) / (d₂ : ℝ) ^ 2)) else 0)
      = ∑ d₁ ∈ S₁, ∑ k ∈ Icc 1 X, ∑ d₂ ∈ S₂, (if k ∣ d₁ ∧ k ∣ d₂ then (k : ℝ) ^ 2 *
        ((1 : ℝ) / (d₁ : ℝ) ^ 2 * ((1 : ℝ) / (d₂ : ℝ) ^ 2)) else 0) :=
        sum_congr rfl (fun d₁ _ => sum_comm)
    _ = ∑ k ∈ Icc 1 X, ∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂, (if k ∣ d₁ ∧ k ∣ d₂ then (k : ℝ) ^ 2 *
        ((1 : ℝ) / (d₁ : ℝ) ^ 2 * ((1 : ℝ) / (d₂ : ℝ) ^ 2)) else 0) := sum_comm
    _ = _ := by
        apply sum_congr rfl
        intro k _
        rw [sum_filter, sum_filter, sum_mul_sum]
        simp only [mul_sum]
        apply sum_congr rfl
        intro d₁ _
        apply sum_congr rfl
        intro d₂ _
        by_cases h1 : k ∣ d₁ <;> by_cases h2 : k ∣ d₂ <;> simp [h1, h2]

theorem lcm_sum_full (X : ℕ) :
    ∑ d₁ ∈ Icc 1 X, ∑ d₂ ∈ Icc 1 X, (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) ≤ 8 := by
  refine (lcm_sum_le _ _ subset_rfl subset_rfl).trans ?_
  calc ∑ k ∈ Icc 1 X, (k : ℝ) ^ 2 *
        ((∑ d₁ ∈ (Icc 1 X).filter (fun d => k ∣ d), (1 : ℝ) / (d₁ : ℝ) ^ 2) *
          (∑ d₂ ∈ (Icc 1 X).filter (fun d => k ∣ d), (1 : ℝ) / (d₂ : ℝ) ^ 2))
      ≤ ∑ k ∈ Icc 1 X, (k : ℝ) ^ 2 * ((2 / (k : ℝ) ^ 2) * (2 / (k : ℝ) ^ 2)) := by
        apply sum_le_sum
        intro k hk
        have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
        have h := sum_multiples_inv_sq hk1 X
        have h0 : 0 ≤ ∑ d ∈ (Icc 1 X).filter (fun d => k ∣ d), (1 : ℝ) / (d : ℝ) ^ 2 :=
          sum_nonneg (fun _ _ => by positivity)
        gcongr
    _ = ∑ k ∈ Icc 1 X, 4 * (1 / (k : ℝ) ^ 2) := by
        apply sum_congr rfl
        intro k hk
        have : (k : ℝ) ≠ 0 := by have := (mem_Icc.1 hk).1; positivity
        field_simp
        ring
    _ ≤ 4 * 2 := by rw [← mul_sum]; gcongr; exact sum_inv_sq_Icc_le X
    _ = 8 := by norm_num

theorem harmonic_real_le (D : ℕ) : ∑ k ∈ Icc 1 D, (1 : ℝ) / k ≤ 1 + Real.log D := by
  have h := harmonic_le_one_add_log D
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

/-- The tail: pairs with `d₁ > D`. -/
theorem lcm_sum_tail (X D : ℕ) :
    ∑ d₁ ∈ (Icc 1 X).filter (fun d => D < d), ∑ d₂ ∈ Icc 1 X,
      (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) ≤ (12 + 4 * Real.log D) / (D + 1) := by
  have hD : (0 : ℝ) < D + 1 := by positivity
  refine (lcm_sum_le _ _ (filter_subset _ _) subset_rfl).trans ?_
  have hterm : ∀ k ∈ Icc 1 X, (k : ℝ) ^ 2 *
      ((∑ d₁ ∈ ((Icc 1 X).filter (fun d => D < d)).filter (fun d => k ∣ d),
          (1 : ℝ) / (d₁ : ℝ) ^ 2) *
        (∑ d₂ ∈ (Icc 1 X).filter (fun d => k ∣ d), (1 : ℝ) / (d₂ : ℝ) ^ 2)) ≤
      (if k ≤ D then (4 : ℝ) / (((D : ℝ) + 1) * (k : ℝ)) else 4 * (1 / (k : ℝ) ^ 2)) := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
    have hset : ((Icc 1 X).filter (fun d => D < d)).filter (fun d => k ∣ d) =
        (Icc 1 X).filter (fun d => k ∣ d ∧ D < d) := by
      rw [filter_filter]; apply filter_congr; intro d _; exact And.comm
    rw [hset]
    have i1 := sum_multiples_inv_sq_gt hk1 X D
    have i1' : ∑ d ∈ (Icc 1 X).filter (fun d => k ∣ d ∧ D < d), (1 : ℝ) / (d : ℝ) ^ 2 ≤
        2 / (k : ℝ) ^ 2 := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
        (sum_multiples_inv_sq hk1 X)
      intro d hd; simp only [mem_filter] at hd ⊢; exact ⟨hd.1, hd.2.1⟩
    have i2 := sum_multiples_inv_sq hk1 X
    have h0 : 0 ≤ ∑ d ∈ (Icc 1 X).filter (fun d => k ∣ d ∧ D < d), (1 : ℝ) / (d : ℝ) ^ 2 :=
      sum_nonneg (fun _ _ => by positivity)
    have hstep : (k : ℝ) ^ 2 *
        ((∑ d ∈ (Icc 1 X).filter (fun d => k ∣ d ∧ D < d), (1 : ℝ) / (d : ℝ) ^ 2) *
          (∑ d ∈ (Icc 1 X).filter (fun d => k ∣ d), (1 : ℝ) / (d : ℝ) ^ 2)) ≤
        2 * ∑ d ∈ (Icc 1 X).filter (fun d => k ∣ d ∧ D < d), (1 : ℝ) / (d : ℝ) ^ 2 := by
      calc _ ≤ (k : ℝ) ^ 2 * ((∑ d ∈ (Icc 1 X).filter (fun d => k ∣ d ∧ D < d),
              (1 : ℝ) / (d : ℝ) ^ 2) * (2 / (k : ℝ) ^ 2)) := by gcongr
        _ = 2 * ∑ d ∈ (Icc 1 X).filter (fun d => k ∣ d ∧ D < d), (1 : ℝ) / (d : ℝ) ^ 2 := by
          field_simp
    refine hstep.trans ?_
    split_ifs with hkD
    · calc 2 * ∑ d ∈ (Icc 1 X).filter (fun d => k ∣ d ∧ D < d), (1 : ℝ) / (d : ℝ) ^ 2
          ≤ 2 * (2 / ((k : ℝ) * (D + 1))) := by gcongr
        _ = (4 : ℝ) / (((D : ℝ) + 1) * (k : ℝ)) := by ring
    · calc 2 * ∑ d ∈ (Icc 1 X).filter (fun d => k ∣ d ∧ D < d), (1 : ℝ) / (d : ℝ) ^ 2
          ≤ 2 * (2 / (k : ℝ) ^ 2) := by gcongr
        _ = 4 * (1 / (k : ℝ) ^ 2) := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [sum_ite]
  have hA : ∑ k ∈ (Icc 1 X).filter (fun k => k ≤ D), (4 : ℝ) / (((D : ℝ) + 1) * (k : ℝ)) ≤
      4 / (D + 1) * (1 + Real.log D) := by
    calc ∑ k ∈ (Icc 1 X).filter (fun k => k ≤ D), (4 : ℝ) / (((D : ℝ) + 1) * (k : ℝ))
        = 4 / (D + 1) * ∑ k ∈ (Icc 1 X).filter (fun k => k ≤ D), (1 : ℝ) / k := by
          rw [mul_sum]; apply sum_congr rfl; intro k _; field_simp
      _ ≤ 4 / (D + 1) * ∑ k ∈ Icc 1 D, (1 : ℝ) / k := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [mem_filter, mem_Icc] at hk ⊢; omega
          · intro _ _ _; positivity
      _ ≤ 4 / (D + 1) * (1 + Real.log D) := by gcongr; exact harmonic_real_le D
  have hB : ∑ k ∈ (Icc 1 X).filter (fun k => ¬ k ≤ D), 4 * (1 / (k : ℝ) ^ 2) ≤
      (4 : ℝ) * (2 / ((D : ℝ) + 1)) := by
    rw [← mul_sum]
    gcongr
    have := sum_inv_sq_Ico_le (show 1 ≤ D + 1 by omega) (X + 1)
    push_cast at this
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) this
    intro k hk; simp only [mem_filter, mem_Icc, mem_Ico] at hk ⊢; omega
  have hlog : 0 ≤ Real.log D := Real.log_natCast_nonneg D
  calc _ ≤ 4 / (D + 1) * (1 + Real.log D) + (4 : ℝ) * (2 / ((D : ℝ) + 1)) := add_le_add hA hB
    _ = (12 + 4 * Real.log D) / (D + 1) := by field_simp; ring

/-! ### The constant: a finite Euler product for the pairs `(d₁, d₂)` -/

/-- Divisors of `p Q` for a prime `p ∤ Q`. -/
theorem sum_divisors_prime_mul {p Q : ℕ} (hp : p.Prime) (hpQ : ¬ p ∣ Q) (f : ℕ → ℝ) :
    ∑ d ∈ (p * Q).divisors, f d = ∑ e ∈ Q.divisors, (f e + f (p * e)) := by
  have hset : (p * Q).divisors = Q.divisors ∪ Q.divisors.image (fun e => p * e) := by
    rw [Nat.divisors_mul, hp.divisors]
    ext d
    simp only [mem_mul, mem_insert, mem_singleton, mem_union, mem_image]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      rcases hy with rfl | rfl
      · left; simpa using hz
      · right; exact ⟨z, hz, rfl⟩
    · rintro (h | ⟨z, hz, rfl⟩)
      · exact ⟨1, Or.inl rfl, d, h, one_mul d⟩
      · exact ⟨p, Or.inr rfl, z, hz, rfl⟩
  have hdisj : Disjoint Q.divisors (Q.divisors.image (fun e => p * e)) := by
    rw [disjoint_left]
    intro d hd hd'
    obtain ⟨z, _, rfl⟩ := mem_image.1 hd'
    exact hpQ ((dvd_mul_right p z).trans (Nat.dvd_of_mem_divisors hd))
  rw [hset, sum_union hdisj, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
    sum_add_distrib]

theorem moebius_prime_mul {p e : ℕ} (hp : p.Prime) (hpe : ¬ p ∣ e) :
    (moebius (p * e) : ℝ) = - moebius e := by
  rw [isMultiplicative_moebius.map_mul_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe),
    moebius_apply_prime hp]
  push_cast; ring

theorem lcm_coprime_mul {P A B : ℕ} (hA : 0 < A) (hPB : Nat.Coprime P B) :
    Nat.lcm (P * A) B = P * Nat.lcm A B := by
  have h1 := Nat.gcd_mul_lcm (P * A) B
  have h2 := Nat.gcd_mul_lcm A B
  rw [Nat.Coprime.gcd_mul_left_cancel A hPB] at h1
  have hg : 0 < Nat.gcd A B := Nat.gcd_pos_of_pos_left _ hA
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [h1, mul_left_comm, h2]; ring

theorem cc_prime_mul_left {n p e₁ e₂ : ℕ} (hp : p.Prime) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hpe₂ : ¬ p ∣ e₂) : cc n (p * e₁) e₂ = cc n e₁ e₂ / (p : ℝ) ^ 2 := by
  have hcop : Nat.Coprime (p ^ 2) (e₂ ^ 2) :=
    Nat.Coprime.pow 2 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe₂)
  unfold cc
  rw [mul_pow, Nat.Coprime.gcd_mul_left_cancel _ hcop,
    lcm_coprime_mul (pow_pos he₁ 2) hcop]
  split_ifs
  · push_cast; field_simp
  · simp

theorem cc_comm (n d₁ d₂ : ℕ) : cc n d₁ d₂ = cc n d₂ d₁ := by
  unfold cc; rw [Nat.gcd_comm, Nat.lcm_comm]

theorem cc_prime_mul_both {n p e₁ e₂ : ℕ} (hp : p.Prime) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hpe₁ : ¬ p ∣ e₁) :
    cc n (p * e₁) (p * e₂) = (if p ^ 2 ∣ n then 1 else 0) / (p : ℝ) ^ 2 * cc n e₁ e₂ := by
  have hcop : Nat.Coprime (p ^ 2) (Nat.gcd (e₁ ^ 2) (e₂ ^ 2)) := by
    apply Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left _ _)
    exact Nat.Coprime.pow 2 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpe₁)
  unfold cc
  rw [mul_pow, mul_pow, Nat.gcd_mul_left, Nat.lcm_mul_left]
  have hiff : p ^ 2 * Nat.gcd (e₁ ^ 2) (e₂ ^ 2) ∣ n ↔
      p ^ 2 ∣ n ∧ Nat.gcd (e₁ ^ 2) (e₂ ^ 2) ∣ n := by
    constructor
    · intro h
      exact ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩
    · rintro ⟨h1, h2⟩; exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
  by_cases h1 : p ^ 2 ∣ n <;> by_cases h2 : Nat.gcd (e₁ ^ 2) (e₂ ^ 2) ∣ n
  · simp only [hiff, h1, h2, and_self, ite_true]; push_cast; field_simp
  · simp [hiff, h1, h2]
  · simp [hiff, h1, h2]
  · simp [hiff, h1, h2]

/-- The summand `μ(d₁) μ(d₂) c(d₁, d₂)`. -/
noncomputable def Fmu (n d₁ d₂ : ℕ) : ℝ := (moebius d₁ : ℝ) * (moebius d₂ : ℝ) * cc n d₁ d₂

/-- The local factor `1 - 2/p² + [p² ∣ n]/p²`. -/
noncomputable def locf (n p : ℕ) : ℝ :=
  1 - 2 / (p : ℝ) ^ 2 + (if p ^ 2 ∣ n then 1 else 0) / (p : ℝ) ^ 2

/-- **Finite Euler product**: for a finite set `P` of primes, with `Q = ∏ P`,
`∑_{d₁, d₂ ∣ Q} μ(d₁) μ(d₂) c(d₁, d₂) = ∏_{p ∈ P} (1 - 2/p² + [p² ∣ n]/p²)`. -/
theorem euler_pairs (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ d₁ ∈ (∏ p ∈ P, p).divisors, ∑ d₂ ∈ (∏ p ∈ P, p).divisors, Fmu n d₁ d₂ =
      ∏ p ∈ P, locf n p := by
  induction P using Finset.induction_on with
  | empty => simp [Fmu, cc_one_one]
  | insert p P hpP ih =>
    have hp := hP p (mem_insert_self p P)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    have hpQ : ¬ p ∣ ∏ q ∈ P, q := by
      intro h
      obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).1 h
      have := (Nat.prime_dvd_prime_iff_eq hp (hP' q hq)).1 hpq
      exact hpP (this ▸ hq)
    rw [prod_insert hpP, prod_insert hpP, ← ih hP']
    rw [sum_divisors_prime_mul hp hpQ]
    simp only [sum_divisors_prime_mul hp hpQ (fun d => Fmu n _ d)]
    rw [mul_sum]
    apply sum_congr rfl
    intro e₁ he₁
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro e₂ he₂
    have hQ0 : ∏ q ∈ P, q ≠ 0 := prod_ne_zero_iff.2 (fun q hq => (hP' q hq).ne_zero)
    have h1 : 0 < e₁ := Nat.pos_of_mem_divisors he₁
    have h2 : 0 < e₂ := Nat.pos_of_mem_divisors he₂
    have hp1 : ¬ p ∣ e₁ := fun h => hpQ (h.trans (Nat.dvd_of_mem_divisors he₁))
    have hp2 : ¬ p ∣ e₂ := fun h => hpQ (h.trans (Nat.dvd_of_mem_divisors he₂))
    unfold Fmu locf
    rw [moebius_prime_mul hp hp1, moebius_prime_mul hp hp2,
      cc_prime_mul_left hp h1 h2 hp2, cc_comm n e₁ (p * e₂),
      cc_prime_mul_left hp h2 h1 hp1, cc_comm n e₂ e₁, cc_prime_mul_both hp h1 h2 hp1]
    ring

/-! ### `𝔖₂(n)` -/

/-- The odd primes `p ≤ z`. -/
def OP (z : ℕ) : Finset ℕ := (range (z + 1)).filter (fun p => p.Prime ∧ p ≠ 2)

/-- The partial product `∏_{2 < p ≤ z} (1 - 2/p² + [p² ∣ n]/p²)`. -/
noncomputable def Pz (n z : ℕ) : ℝ := ∏ p ∈ OP z, locf n p

/-- `𝔖₂(n) = ∏_{p > 2} (1 - 2/p² + [p² ∣ n]/p²)`, the limit of the partial products. -/
noncomputable def S2 (n : ℕ) : ℝ := Filter.limUnder Filter.atTop (fun z => Pz n z)

theorem locf_bounds {n p : ℕ} (hp : p ∈ OP n ∨ (p.Prime ∧ p ≠ 2)) :
    0 ≤ locf n p ∧ locf n p ≤ 1 := by
  have hp' : p.Prime ∧ p ≠ 2 := by
    rcases hp with h | h
    · simp only [OP, mem_filter] at h; exact h.2
    · exact h
  have h3 : 3 ≤ p := by have := hp'.1.two_le; omega
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast h3
  have hsq : (9 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  have hpos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  unfold locf
  constructor
  · have : 2 / (p : ℝ) ^ 2 ≤ 2 / 9 := by gcongr
    have : 0 ≤ (if p ^ 2 ∣ n then (1 : ℝ) else 0) / (p : ℝ) ^ 2 := by split_ifs <;> positivity
    linarith
  · have : (if p ^ 2 ∣ n then (1 : ℝ) else 0) / (p : ℝ) ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
      split_ifs
      · exact le_refl _
      · exact div_le_div_of_nonneg_right (by norm_num) hpos.le
    have : 2 / (p : ℝ) ^ 2 = 2 * (1 / (p : ℝ) ^ 2) := by ring
    have : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
    linarith

theorem locf_mem_bounds {n z p : ℕ} (hp : p ∈ OP z) : 0 ≤ locf n p ∧ locf n p ≤ 1 := by
  simp only [OP, mem_filter] at hp
  exact locf_bounds (Or.inr hp.2)

theorem Pz_nonneg (n z : ℕ) : 0 ≤ Pz n z :=
  prod_nonneg (fun _ hp => (locf_mem_bounds hp).1)

theorem Pz_le_one (n z : ℕ) : Pz n z ≤ 1 :=
  prod_le_one₀ (fun _ hp => (locf_mem_bounds hp).1) (fun _ hp => (locf_mem_bounds hp).2)

theorem OP_mono {z z' : ℕ} (h : z ≤ z') : OP z ⊆ OP z' := by
  intro p hp; simp only [OP, mem_filter, mem_range] at hp ⊢; exact ⟨by omega, hp.2⟩

theorem Pz_antitone (n : ℕ) : Antitone (Pz n) := by
  intro z z' h
  unfold Pz
  rw [← prod_sdiff (OP_mono h)]
  have h1 : ∏ p ∈ OP z' \ OP z, locf n p ≤ 1 :=
    prod_le_one₀ (fun p hp => (locf_mem_bounds (mem_sdiff.1 hp).1).1)
      (fun p hp => (locf_mem_bounds (mem_sdiff.1 hp).1).2)
  have h2 := Pz_nonneg n z
  unfold Pz at h2
  nlinarith

theorem S2_tendsto (n : ℕ) : Filter.Tendsto (Pz n) Filter.atTop (nhds (S2 n)) := by
  have h := tendsto_atTop_ciInf (Pz_antitone n) ⟨0, by rintro _ ⟨z, rfl⟩; exact Pz_nonneg n z⟩
  unfold S2
  rw [h.limUnder_eq]
  exact h

theorem S2_nonneg (n : ℕ) : 0 ≤ S2 n :=
  ge_of_tendsto (S2_tendsto n) (Filter.Eventually.of_forall (fun z => Pz_nonneg n z))

theorem S2_le_one (n : ℕ) : S2 n ≤ 1 :=
  le_of_tendsto (S2_tendsto n) (Filter.Eventually.of_forall (fun z => Pz_le_one n z))

theorem abs_Fmu_le (n d₁ d₂ : ℕ) : |Fmu n d₁ d₂| ≤ 1 / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) := by
  unfold Fmu cc
  have h1 : |(moebius d₁ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have h2 : |(moebius d₂ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  rw [abs_mul, abs_mul]
  have h0 : 0 ≤ (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) := by positivity
  split_ifs
  · rw [abs_of_nonneg h0]
    calc |(moebius d₁ : ℝ)| * |(moebius d₂ : ℝ)| * (1 / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ))
        ≤ 1 * 1 * (1 / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ)) := by gcongr
      _ = _ := by ring
  · simp only [abs_zero, mul_zero]; positivity

/-- **The constant** (Section 4, "The constant"): for every `D ≥ 1`,
`|𝔖₂(n) - ∑_{d₁, d₂ ≤ D odd} μ(d₁) μ(d₂) c(d₁, d₂)| ≤ 2 (12 + 4 log D) / (D + 1)`. -/
theorem const_approx (n D : ℕ) (hD : 1 ≤ D) :
    |S2 n - ∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, Fmu n d₁ d₂| ≤
      2 * ((12 + 4 * Real.log D) / (D + 1)) := by
  set C := ∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, Fmu n d₁ d₂
  set B := (12 + 4 * Real.log D) / (D + 1)
  have hB0 : 0 ≤ B := by
    have := Real.log_natCast_nonneg D
    positivity
  have key : ∀ z, D ≤ z → |Pz n z - C| ≤ 2 * B := by
    intro z hz
    set Q := ∏ p ∈ OP z, p with hQ
    have hprimes : ∀ p ∈ OP z, p.Prime := fun p hp => (mem_filter.1 hp).2.1
    have hQ0 : Q ≠ 0 := prod_ne_zero_iff.2 (fun p hp => (hprimes p hp).ne_zero)
    have hPz : Pz n z = ∑ d₁ ∈ Q.divisors, ∑ d₂ ∈ Q.divisors, Fmu n d₁ d₂ :=
      (euler_pairs n (OP z) hprimes).symm
    set S := Q.divisors.filter (fun d => d ≤ D)
    -- odd divisors
    have hQodd : ∀ d ∈ Q.divisors, d % 2 = 1 := by
      intro d hd
      by_contra h
      have h2 : 2 ∣ Q := (show 2 ∣ d by omega).trans (Nat.dvd_of_mem_divisors hd)
      obtain ⟨p, hp, h2p⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).1 h2
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hprimes p hp)).1 h2p
      exact (mem_filter.1 hp).2.2 this.symm
    have hSsub : S ⊆ Dodd D := by
      intro d hd
      simp only [S, mem_filter] at hd
      simp only [Dodd, mem_filter, mem_range]
      exact ⟨by omega, hQodd d hd.1⟩
    have hzero : ∀ d ∈ Dodd D, d ∉ S → moebius d = 0 := by
      intro d hd hdS
      by_contra hμ
      have hsq : Squarefree d := moebius_ne_zero_iff_squarefree.1 hμ
      simp only [Dodd, mem_filter, mem_range] at hd
      apply hdS
      simp only [S, mem_filter, Nat.mem_divisors]
      refine ⟨⟨?_, hQ0⟩, by omega⟩
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      apply prod_dvd_prod_of_subset
      intro q hq
      have hq' := Nat.mem_primeFactors.1 hq
      simp only [OP, mem_filter, mem_range]
      refine ⟨?_, hq'.1, ?_⟩
      · have := Nat.le_of_dvd (by omega) hq'.2.1; omega
      · rintro rfl; have := hq'.2.1; omega
    have hC : C = ∑ d₁ ∈ S, ∑ d₂ ∈ S, Fmu n d₁ d₂ := by
      simp only [C]
      rw [← sum_subset hSsub (fun d₁ hd₁ hd₁S => by
        apply sum_eq_zero; intro d₂ _; simp [Fmu, hzero d₁ hd₁ hd₁S])]
      apply sum_congr rfl
      intro d₁ _
      rw [← sum_subset hSsub (fun d₂ hd₂ hd₂S => by simp [Fmu, hzero d₂ hd₂ hd₂S])]
    -- split the divisors at `D`
    have hsplit : ∑ d₁ ∈ Q.divisors, ∑ d₂ ∈ Q.divisors, Fmu n d₁ d₂ - C =
        ∑ d₁ ∈ S, ∑ d₂ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), Fmu n d₁ d₂ +
          ∑ d₁ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), ∑ d₂ ∈ Q.divisors, Fmu n d₁ d₂ := by
      have h1 : ∑ d₁ ∈ Q.divisors, ∑ d₂ ∈ Q.divisors, Fmu n d₁ d₂ =
          ∑ d₁ ∈ S, ∑ d₂ ∈ Q.divisors, Fmu n d₁ d₂ +
            ∑ d₁ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), ∑ d₂ ∈ Q.divisors, Fmu n d₁ d₂ :=
        (sum_filter_add_sum_filter_not Q.divisors (fun d => d ≤ D)
          (fun d₁ => ∑ d₂ ∈ Q.divisors, Fmu n d₁ d₂)).symm
      have h2 : ∑ d₁ ∈ S, ∑ d₂ ∈ Q.divisors, Fmu n d₁ d₂ =
          ∑ d₁ ∈ S, ∑ d₂ ∈ S, Fmu n d₁ d₂ +
            ∑ d₁ ∈ S, ∑ d₂ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), Fmu n d₁ d₂ := by
        rw [← sum_add_distrib]
        exact sum_congr rfl (fun d₁ _ => (sum_filter_add_sum_filter_not Q.divisors
          (fun d => d ≤ D) (fun d₂ => Fmu n d₁ d₂)).symm)
      rw [h1, h2, hC]
      ring
    have hsubI : Q.divisors ⊆ Icc 1 Q := by
      intro d hd
      exact mem_Icc.2 ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
    have hT1 : ∑ d₁ ∈ (Icc 1 Q).filter (fun d => D < d), ∑ d₂ ∈ Icc 1 Q,
        (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) ≤ B := lcm_sum_tail Q D
    have hT2 : ∑ d₁ ∈ Icc 1 Q, ∑ d₂ ∈ (Icc 1 Q).filter (fun d => D < d),
        (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) ≤ B := by
      rw [sum_comm]
      calc _ = ∑ d₁ ∈ (Icc 1 Q).filter (fun d => D < d), ∑ d₂ ∈ Icc 1 Q,
            (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) :=
            sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => by rw [Nat.lcm_comm]))
        _ ≤ B := hT1
    have hb1 : |∑ d₁ ∈ S, ∑ d₂ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), Fmu n d₁ d₂| ≤ B := by
      calc _ ≤ ∑ d₁ ∈ S, |∑ d₂ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), Fmu n d₁ d₂| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), |Fmu n d₁ d₂| :=
            sum_le_sum (fun d₁ _ => abs_sum_le_sum_abs _ _)
        _ ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ Q.divisors.filter (fun d => ¬ d ≤ D),
              (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) :=
            sum_le_sum (fun d₁ _ => sum_le_sum (fun d₂ _ => abs_Fmu_le n d₁ d₂))
        _ ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ (Icc 1 Q).filter (fun d => D < d),
              (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) := by
            apply sum_le_sum
            intro d₁ _
            apply sum_le_sum_of_subset_of_nonneg
            · intro d hd
              simp only [mem_filter] at hd ⊢
              exact ⟨hsubI hd.1, by omega⟩
            · intro _ _ _; positivity
        _ ≤ ∑ d₁ ∈ Icc 1 Q, ∑ d₂ ∈ (Icc 1 Q).filter (fun d => D < d),
              (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro d hd; exact hsubI (mem_filter.1 hd).1
            · intro _ _ _; exact sum_nonneg (fun _ _ => by positivity)
        _ ≤ B := hT2
    have hb2 :
        |∑ d₁ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), ∑ d₂ ∈ Q.divisors, Fmu n d₁ d₂| ≤ B := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (sum_le_sum (fun d₁ _ => abs_sum_le_sum_abs _ _)) ?_
      refine le_trans (sum_le_sum (fun d₁ _ => sum_le_sum (fun d₂ _ => abs_Fmu_le n d₁ d₂))) ?_
      refine le_trans ?_ hT1
      refine le_trans (sum_le_sum (fun d₁ _ => sum_le_sum_of_subset_of_nonneg hsubI
        (fun _ _ _ => by positivity))) ?_
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        simp only [mem_filter] at hd ⊢
        exact ⟨hsubI hd.1, by omega⟩
      · intro _ _ _; exact sum_nonneg (fun _ _ => by positivity)
    rw [hPz, hsplit]
    calc _ ≤ |∑ d₁ ∈ S, ∑ d₂ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), Fmu n d₁ d₂| +
          |∑ d₁ ∈ Q.divisors.filter (fun d => ¬ d ≤ D), ∑ d₂ ∈ Q.divisors, Fmu n d₁ d₂| :=
          abs_add_le _ _
      _ ≤ B + B := add_le_add hb1 hb2
      _ = 2 * B := by ring
  have ht : Filter.Tendsto (fun z => |Pz n z - C|) Filter.atTop (nhds |S2 n - C|) :=
    ((S2_tendsto n).sub_const C).abs
  exact le_of_tendsto ht (Filter.eventually_atTop.2 ⟨D, key⟩)

/-! ### The tail -/

/-- `τ_S(a) = #{d ∈ S : d² ∣ a}`. -/
def tauS (S : Finset ℕ) (a : ℕ) : ℕ := (S.filter (fun d => d ^ 2 ∣ a)).card

theorem abs_sum_moebius_le (S : Finset ℕ) :
    |∑ d ∈ S, (moebius d : ℝ)| ≤ S.card := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ S, |(moebius d : ℝ)| ≤ ∑ _d ∈ S, (1 : ℝ) :=
        sum_le_sum (fun d _ => by exact_mod_cast abs_moebius_le_one)
    _ = S.card := by simp

theorem nu0_eq_sum_filter (D a : ℕ) :
    (nu0 D a : ℝ) = ∑ d ∈ (Dodd D).filter (fun d => d ^ 2 ∣ a), (moebius d : ℝ) := by
  unfold nu0 Dodd; rw [filter_filter]; push_cast; rfl

theorem Dodd_mono {D n : ℕ} (h : D ≤ n) : Dodd D ⊆ Dodd n := by
  intro d hd; simp only [Dodd, mem_filter, mem_range] at hd ⊢; exact ⟨by omega, hd.2⟩

theorem abs_nu0_le {D n a : ℕ} (h : D ≤ n) : |(nu0 D a : ℝ)| ≤ tauS (Dodd n) a := by
  rw [nu0_eq_sum_filter]
  refine (abs_sum_moebius_le _).trans ?_
  unfold tauS
  exact_mod_cast card_le_card (fun d hd => by
    simp only [mem_filter] at hd ⊢; exact ⟨Dodd_mono h hd.1, hd.2⟩)

theorem abs_nu0_sub_le {D n a : ℕ} (h : D ≤ n) :
    |(nu0 n a : ℝ) - nu0 D a| ≤ tauS ((Dodd n).filter (fun d => D < d)) a := by
  rw [nu0_eq_sum_filter, nu0_eq_sum_filter,
    ← sum_filter_add_sum_filter_not ((Dodd n).filter (fun d => d ^ 2 ∣ a)) (fun d => d ≤ D)]
  have hlow : ((Dodd n).filter (fun d => d ^ 2 ∣ a)).filter (fun d => d ≤ D) =
      (Dodd D).filter (fun d => d ^ 2 ∣ a) := by
    ext d; simp only [Dodd, mem_filter, mem_range]; constructor
    · rintro ⟨⟨⟨_, h1⟩, h2⟩, h3⟩; exact ⟨⟨by omega, h1⟩, h2⟩
    · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨⟨⟨by omega, h1⟩, h2⟩, by omega⟩
  rw [hlow, add_sub_cancel_left]
  refine (abs_sum_moebius_le _).trans ?_
  unfold tauS
  exact_mod_cast le_of_eq (congrArg card (by
    ext d; simp only [mem_filter]; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3⟩, by omega⟩))

theorem abs_nu0_n_le_one {n a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) (h4 : ¬ 4 ∣ a) :
    |(nu0 n a : ℝ)| ≤ 1 := by
  rw [nu0_mono ha han le_rfl, nu0_eq_squarefree ha h4]
  split_ifs <;> simp

/-- `∑_{1 ≤ a ≤ n} τ_S(a)² ≤ n ∑_{d₁, d₂ ∈ S} 1/lcm(d₁², d₂²)`. -/
theorem sum_tauS_sq_le (S : Finset ℕ) (n : ℕ) :
    ∑ a ∈ Icc 1 n, ((tauS S a : ℕ) : ℝ) ^ 2 ≤
      n * ∑ d₁ ∈ S, ∑ d₂ ∈ S, (1 : ℝ) / (Nat.lcm (d₁ ^ 2) (d₂ ^ 2) : ℝ) := by
  have hτ : ∀ a, ((tauS S a : ℕ) : ℝ) ^ 2 = ∑ d₁ ∈ S, ∑ d₂ ∈ S,
      (if d₁ ^ 2 ∣ a then (1 : ℝ) else 0) * (if d₂ ^ 2 ∣ a then (1 : ℝ) else 0) := by
    intro a
    have : ((tauS S a : ℕ) : ℝ) = ∑ d ∈ S, (if d ^ 2 ∣ a then (1 : ℝ) else 0) := by
      unfold tauS; rw [card_eq_sum_ones, sum_filter]; push_cast; rfl
    rw [this, sq, sum_mul_sum]
  simp only [hτ]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro d₁ _
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro d₂ _
  have hcount : ∑ a ∈ Icc 1 n, (if d₁ ^ 2 ∣ a then (1 : ℝ) else 0) *
      (if d₂ ^ 2 ∣ a then (1 : ℝ) else 0) =
      (((Icc 1 n).filter (fun a => Nat.lcm (d₁ ^ 2) (d₂ ^ 2) ∣ a)).card : ℝ) := by
    rw [card_eq_sum_ones, sum_filter]
    push_cast
    apply sum_congr rfl
    intro a _
    by_cases h1 : d₁ ^ 2 ∣ a <;> by_cases h2 : d₂ ^ 2 ∣ a <;> simp [h1, h2, Nat.lcm_dvd_iff]
  rw [hcount]
  have hIcc : Icc 1 n = Ioc 0 n := by ext x; simp only [mem_Icc, mem_Ioc]; omega
  rw [hIcc, Nat.Ioc_filter_dvd_card_eq_div]
  rw [mul_one_div]
  exact Nat.cast_div_le

theorem Dodd_sub_Icc (n : ℕ) : Dodd n ⊆ Icc 1 n := by
  intro d hd; simp only [Dodd, mem_filter, mem_range] at hd; rw [mem_Icc]; omega

/-- The sum over `𝒜(n)` is at most the sum over `0 < a < n`. -/
theorem sum_Aset_le (n : ℕ) (g : ℕ → ℕ → ℝ) (hg : ∀ a b, 0 ≤ g a b) :
    ∑ p ∈ Aset n, g p.1 p.2 ≤ ∑ a ∈ Ioo 0 n, g a (n - a) := by
  have h1 : ∑ p ∈ Aset n, g p.1 p.2 ≤
      ∑ p ∈ (antidiagonal n).filter (fun p => 0 < p.1 ∧ 0 < p.2), g p.1 p.2 := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have := mem_Aset hp
      simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨this.1, this.2.1, this.2.2.1⟩
    · intro _ _ _; exact hg _ _
  refine h1.trans (le_of_eq ?_)
  rw [sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    if 0 < a ∧ 0 < b then g a b else 0)]
  rw [← sum_filter]
  apply sum_congr
  · ext a; simp only [mem_filter, mem_range, mem_Ioo]; omega
  · intro _ _; rfl

theorem sum_Ioo_reflect (n : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ Ioo 0 n, f (n - a) = ∑ a ∈ Ioo 0 n, f a := by
  apply sum_nbij' (fun a => n - a) (fun a => n - a)
  · intro a ha; simp only [mem_Ioo] at ha ⊢; omega
  · intro a ha; simp only [mem_Ioo] at ha ⊢; omega
  · intro a ha; simp only [mem_Ioo] at ha; omega
  · intro a ha; simp only [mem_Ioo] at ha; omega
  · intro a _; rfl

theorem sum_Ioo_le_Icc (n : ℕ) (f : ℕ → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ Ioo 0 n, f a ≤ ∑ a ∈ Icc 1 n, f a :=
  sum_le_sum_of_subset_of_nonneg (fun a ha => by simp only [mem_Ioo, mem_Icc] at ha ⊢; omega)
    (fun _ _ _ => hf _)

/-- **Tail** (Section 4, "Tail"): for `1 ≤ D ≤ n`,
`|∑_{𝒜(n)} (ν(a) ν(b) - ν₀(a) ν₀(b))| ≤ (1 + √8) n √((12 + 4 log D)/(D + 1))`. -/
theorem tail_bound {n D : ℕ} (hDn : D ≤ n) :
    |∑ p ∈ Aset n, ((nu0 n p.1 : ℝ) * nu0 n p.2 - (nu0 D p.1 : ℝ) * nu0 D p.2)| ≤
      (1 + Real.sqrt 8) * n * Real.sqrt ((12 + 4 * Real.log D) / (D + 1)) := by
  set τ2 : ℕ → ℝ := fun a => (tauS (Dodd n) a : ℝ)
  set τG : ℕ → ℝ := fun a => (tauS ((Dodd n).filter (fun d => D < d)) a : ℝ)
  set tB := (12 + 4 * Real.log D) / (D + 1)
  have htB : 0 ≤ tB := by have := Real.log_natCast_nonneg D; positivity
  have hτ2 : ∀ a, 0 ≤ τ2 a := fun a => by positivity
  have hτG : ∀ a, 0 ≤ τG a := fun a => by positivity
  -- pointwise
  have hpt : ∀ p ∈ Aset n, |(nu0 n p.1 : ℝ) * nu0 n p.2 - (nu0 D p.1 : ℝ) * nu0 D p.2| ≤
      τG p.2 + τG p.1 * τ2 p.2 := by
    intro p hp
    obtain ⟨hab, h1, h2, h3, h4, -⟩ := mem_Aset hp
    have e : (nu0 n p.1 : ℝ) * nu0 n p.2 - (nu0 D p.1 : ℝ) * nu0 D p.2 =
        (nu0 n p.1 : ℝ) * ((nu0 n p.2 : ℝ) - nu0 D p.2) +
          ((nu0 n p.1 : ℝ) - nu0 D p.1) * nu0 D p.2 := by ring
    rw [e]
    have a1 := abs_nu0_n_le_one (n := n) h1 (by omega) h3
    have a2 := abs_nu0_sub_le (a := p.2) hDn
    have a3 := abs_nu0_sub_le (a := p.1) hDn
    have a4 := abs_nu0_le (a := p.2) hDn
    calc _ ≤ |(nu0 n p.1 : ℝ) * ((nu0 n p.2 : ℝ) - nu0 D p.2)| +
          |((nu0 n p.1 : ℝ) - nu0 D p.1) * nu0 D p.2| := abs_add_le _ _
      _ = |(nu0 n p.1 : ℝ)| * |(nu0 n p.2 : ℝ) - nu0 D p.2| +
          |(nu0 n p.1 : ℝ) - nu0 D p.1| * |(nu0 D p.2 : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * τG p.2 + τG p.1 * τ2 p.2 := by
          apply add_le_add
          · exact mul_le_mul a1 a2 (abs_nonneg _) (by norm_num)
          · exact mul_le_mul a3 a4 (abs_nonneg _) (hτG p.1)
      _ = τG p.2 + τG p.1 * τ2 p.2 := by ring
  -- sums of squares
  have sq2 : ∑ a ∈ Icc 1 n, τ2 a ^ 2 ≤ n * 8 := by
    refine (sum_tauS_sq_le _ n).trans ?_
    gcongr
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Dodd_sub_Icc n)
      (fun _ _ _ => sum_nonneg (fun _ _ => by positivity))) ?_
    refine le_trans (sum_le_sum (fun d₁ _ => sum_le_sum_of_subset_of_nonneg (Dodd_sub_Icc n)
      (fun _ _ _ => by positivity))) ?_
    exact lcm_sum_full n
  have sqG : ∑ a ∈ Icc 1 n, τG a ^ 2 ≤ n * tB := by
    refine (sum_tauS_sq_le _ n).trans ?_
    gcongr
    refine le_trans (sum_le_sum (fun d₁ _ => sum_le_sum_of_subset_of_nonneg
      ((filter_subset _ _).trans (Dodd_sub_Icc n)) (fun _ _ _ => by positivity))) ?_
    refine le_trans (sum_le_sum_of_subset_of_nonneg (?_ : (Dodd n).filter (fun d => D < d) ⊆
      (Icc 1 n).filter (fun d => D < d)) (fun _ _ _ => sum_nonneg (fun _ _ => by positivity))) ?_
    · intro d hd; simp only [mem_filter] at hd ⊢; exact ⟨Dodd_sub_Icc n hd.1, hd.2⟩
    exact lcm_sum_tail n D
  have hnR : (0 : ℝ) ≤ n := by positivity
  -- Cauchy–Schwarz
  have cs1 : ∑ a ∈ Ioo 0 n, τG a ≤ Real.sqrt (n * tB) * Real.sqrt n := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Ioo 0 n) τG (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, sum_const, Nat.card_Ioo, nsmul_eq_mul, mul_one] at h
    refine h.trans ?_
    gcongr
    · exact (sum_Ioo_le_Icc n _ (fun a => sq_nonneg _)).trans sqG
    · have : n - 0 - 1 ≤ n := by omega
      exact_mod_cast this
  have cs2 : ∑ a ∈ Ioo 0 n, τG a * τ2 (n - a) ≤ Real.sqrt (n * tB) * Real.sqrt (n * 8) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt (Ioo 0 n) τG (fun a => τ2 (n - a))).trans ?_
    gcongr
    · exact (sum_Ioo_le_Icc n _ (fun a => sq_nonneg _)).trans sqG
    · rw [sum_Ioo_reflect n (fun a => τ2 a ^ 2)]
      exact (sum_Ioo_le_Icc n _ (fun a => sq_nonneg _)).trans sq2
  calc _ ≤ ∑ p ∈ Aset n, |(nu0 n p.1 : ℝ) * nu0 n p.2 - (nu0 D p.1 : ℝ) * nu0 D p.2| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Aset n, (τG p.2 + τG p.1 * τ2 p.2) := sum_le_sum hpt
    _ ≤ ∑ a ∈ Ioo 0 n, (τG (n - a) + τG a * τ2 (n - a)) :=
        sum_Aset_le n (fun a b => τG b + τG a * τ2 b)
          (fun a b => add_nonneg (hτG b) (mul_nonneg (hτG a) (hτ2 b)))
    _ = ∑ a ∈ Ioo 0 n, τG a + ∑ a ∈ Ioo 0 n, τG a * τ2 (n - a) := by
        rw [sum_add_distrib, sum_Ioo_reflect n τG]
    _ ≤ Real.sqrt (n * tB) * Real.sqrt n + Real.sqrt (n * tB) * Real.sqrt (n * 8) :=
        add_le_add cs1 cs2
    _ = (1 + Real.sqrt 8) * n * Real.sqrt tB := by
        rw [Real.sqrt_mul hnR, Real.sqrt_mul hnR]
        have hs := Real.mul_self_sqrt hnR
        calc Real.sqrt n * Real.sqrt tB * Real.sqrt n +
              Real.sqrt n * Real.sqrt tB * (Real.sqrt n * Real.sqrt 8)
            = (Real.sqrt n * Real.sqrt n) * Real.sqrt tB * (1 + Real.sqrt 8) := by ring
          _ = (1 + Real.sqrt 8) * n * Real.sqrt tB := by rw [hs]; ring

/-! ### Assembly for fixed `n` and `D` -/

theorem tail_zero {n D : ℕ} (h : n ≤ D) :
    ∑ p ∈ Aset n, ((nu0 n p.1 : ℝ) * nu0 n p.2 - (nu0 D p.1 : ℝ) * nu0 D p.2) = 0 := by
  apply sum_eq_zero
  intro p hp
  obtain ⟨hab, h1, h2, -⟩ := mem_Aset hp
  rw [nu0_mono h1 (by omega : p.1 ≤ n) (by omega : p.1 ≤ D),
    nu0_mono h2 (by omega : p.2 ≤ n) (by omega : p.2 ≤ D)]
  ring

theorem Wq_mono {q q' : ℕ} (hq : 1 ≤ q) (h : q ≤ q') : Wq q ≤ Wq q' := by
  unfold Wq
  have : Real.logb 2 (q : ℝ) ≤ Real.logb 2 (q' : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hq) (by exact_mod_cast h)
  have := Nat.ceil_mono (show (1.5 : ℝ) * Real.logb 2 q ≤ 1.5 * Real.logb 2 q' by linarith)
  omega

theorem lcm_sq_le {d₁ d₂ D : ℕ} (h₁ : 1 ≤ d₁) (h₂ : 1 ≤ d₂) (hD₁ : d₁ ≤ D) (hD₂ : d₂ ≤ D) :
    Nat.lcm (d₁ ^ 2) (d₂ ^ 2) ≤ D ^ 4 := by
  calc Nat.lcm (d₁ ^ 2) (d₂ ^ 2) ≤ d₁ ^ 2 * d₂ ^ 2 :=
        Nat.lcm_le_mul (pow_pos (by omega) 2) (pow_pos (by omega) 2)
    _ ≤ D ^ 2 * D ^ 2 := by gcongr
    _ = D ^ 4 := by ring

theorem lcm_sq_ge_three {d₁ d₂ : ℕ} (h₁ : d₁ % 2 = 1) (h₂ : d₂ % 2 = 1) (h : ¬ (d₁ = 1 ∧ d₂ = 1)) :
    3 ≤ Nat.lcm (d₁ ^ 2) (d₂ ^ 2) := by
  have hpos : 0 < Nat.lcm (d₁ ^ 2) (d₂ ^ 2) :=
    Nat.lcm_pos (pow_pos (by omega) 2) (pow_pos (by omega) 2)
  rcases (by omega : d₁ ≠ 1 ∨ d₂ ≠ 1) with h' | h'
  · have : 3 ≤ d₁ := by omega
    have := Nat.le_of_dvd hpos (Nat.dvd_lcm_left (d₁ ^ 2) (d₂ ^ 2))
    nlinarith
  · have : 3 ≤ d₂ := by omega
    have := Nat.le_of_dvd hpos (Nat.dvd_lcm_right (d₁ ^ 2) (d₂ ^ 2))
    nlinarith

theorem card_Dodd_le (D : ℕ) : (Dodd D).card ≤ D + 1 := by
  unfold Dodd; exact (card_filter_le _ _).trans (by simp)

/-- **Theorem 1 (ii) for fixed `n` and `D`**: the three errors (tail, residue classes, constant). -/
theorem main_bound {n D : ℕ} (hn : 13 ≤ n) (hD : 1 ≤ D) :
    |(T n : ℝ) - S2 n * N4 n| ≤
      (1 + Real.sqrt 8) * n * Real.sqrt ((12 + 4 * Real.log D) / (D + 1)) +
        ((D : ℝ) + 1) ^ 2 * (2 * n * (1 - θ₀) ^ ((n.size - 3) / Wq (D ^ 4))) +
          2 * ((12 + 4 * Real.log D) / (D + 1)) * N4 n := by
  set tB := (12 + 4 * Real.log D) / (D + 1)
  set E := 2 * (n : ℝ) * (1 - θ₀) ^ ((n.size - 3) / Wq (D ^ 4))
  have hT : (T n : ℝ) = ∑ p ∈ Aset n, (nu0 n p.1 : ℝ) * nu0 n p.2 := by
    exact_mod_cast T_eq_sum_nu n
  have hexp : ∑ p ∈ Aset n, (nu0 D p.1 : ℝ) * nu0 D p.2 =
      ∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, (moebius d₁ : ℝ) * moebius d₂ * (N4G (Gd d₁ d₂) n : ℝ) := by
    exact_mod_cast sum_nu0_expand D n
  -- tail
  have htail : |∑ p ∈ Aset n, ((nu0 n p.1 : ℝ) * nu0 n p.2 - (nu0 D p.1 : ℝ) * nu0 D p.2)| ≤
      (1 + Real.sqrt 8) * n * Real.sqrt tB := by
    by_cases hDn : D ≤ n
    · exact tail_bound hDn
    · rw [tail_zero (by omega), abs_zero]; positivity
  -- residue classes
  have hρ0 := one_sub_θ₀_nonneg
  have hρ1 := one_sub_θ₀_le_one
  have hE0 : 0 ≤ E := by positivity
  have hpair : ∀ d₁ ∈ Dodd D, ∀ d₂ ∈ Dodd D,
      |(moebius d₁ : ℝ) * moebius d₂ * (N4G (Gd d₁ d₂) n : ℝ) - Fmu n d₁ d₂ * N4 n| ≤ E := by
    intro d₁ hd₁ d₂ hd₂
    simp only [Dodd, mem_filter, mem_range] at hd₁ hd₂
    have e : (moebius d₁ : ℝ) * moebius d₂ * (N4G (Gd d₁ d₂) n : ℝ) - Fmu n d₁ d₂ * N4 n =
        (moebius d₁ : ℝ) * moebius d₂ * ((N4G (Gd d₁ d₂) n : ℝ) - cc n d₁ d₂ * N4 n) := by
      unfold Fmu; ring
    rw [e, abs_mul]
    have hμ : |(moebius d₁ : ℝ) * moebius d₂| ≤ 1 := by
      rw [abs_mul]
      have h1 : |(moebius d₁ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have h2 : |(moebius d₂ : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      nlinarith [abs_nonneg (moebius d₁ : ℝ), abs_nonneg (moebius d₂ : ℝ)]
    by_cases h11 : d₁ = 1 ∧ d₂ = 1
    · obtain ⟨rfl, rfl⟩ := h11
      rw [N4G_one_one, cc_one_one, one_mul, sub_self, abs_zero, mul_zero]; exact hE0
    · have hQ3 := lcm_sq_ge_three hd₁.2 hd₂.2 h11
      have hpe := pair_estimate hn hd₁.2 hd₂.2 hQ3
      have hW : Wq (Nat.lcm (d₁ ^ 2) (d₂ ^ 2)) ≤ Wq (D ^ 4) :=
        Wq_mono (by omega) (lcm_sq_le (by omega) (by omega) (by omega) (by omega))
      have hW0 : 0 < Wq (Nat.lcm (d₁ ^ 2) (d₂ ^ 2)) := by unfold Wq; omega
      have hexp' : (n.size - 3) / Wq (D ^ 4) ≤ (n.size - 3) / Wq (Nat.lcm (d₁ ^ 2) (d₂ ^ 2)) :=
        Nat.div_le_div_left hW hW0
      have hpow := pow_le_pow_of_le_one hρ0 hρ1 hexp'
      calc |(moebius d₁ : ℝ) * moebius d₂| * |(N4G (Gd d₁ d₂) n : ℝ) - cc n d₁ d₂ * N4 n|
          ≤ 1 * (2 * n * (1 - θ₀) ^ ((n.size - 3) / Wq (Nat.lcm (d₁ ^ 2) (d₂ ^ 2)))) :=
            mul_le_mul hμ hpe (abs_nonneg _) (by norm_num)
        _ ≤ E := by rw [one_mul]; simp only [E]; gcongr
  have hmain : |∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, (moebius d₁ : ℝ) * moebius d₂ *
      (N4G (Gd d₁ d₂) n : ℝ) - (∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, Fmu n d₁ d₂) * N4 n| ≤
      ((D : ℝ) + 1) ^ 2 * E := by
    rw [sum_mul]
    simp only [sum_mul]
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [← sum_sub_distrib]
    refine le_trans (sum_le_sum (fun d₁ _ => abs_sum_le_sum_abs _ _)) ?_
    refine le_trans (sum_le_sum (fun d₁ hd₁ => sum_le_sum (fun d₂ hd₂ => hpair d₁ hd₁ d₂ hd₂))) ?_
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
    have hc : ((Dodd D).card : ℝ) ≤ D + 1 := by exact_mod_cast card_Dodd_le D
    have hc0 : (0 : ℝ) ≤ (Dodd D).card := by positivity
    calc ((Dodd D).card : ℝ) * (Dodd D).card * E ≤ ((D : ℝ) + 1) * (D + 1) * E := by gcongr
      _ = ((D : ℝ) + 1) ^ 2 * E := by ring
  -- constant
  have hconst := const_approx n D hD
  have hN : (0 : ℝ) ≤ N4 n := by positivity
  have hdecomp : (T n : ℝ) - S2 n * N4 n =
      ∑ p ∈ Aset n, ((nu0 n p.1 : ℝ) * nu0 n p.2 - (nu0 D p.1 : ℝ) * nu0 D p.2) +
      (∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, (moebius d₁ : ℝ) * moebius d₂ * (N4G (Gd d₁ d₂) n : ℝ) -
        (∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, Fmu n d₁ d₂) * N4 n) +
      ((∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, Fmu n d₁ d₂) - S2 n) * N4 n := by
    rw [hT, sum_sub_distrib, hexp]; ring
  rw [hdecomp]
  have h3 : |((∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, Fmu n d₁ d₂) - S2 n) * N4 n| ≤ 2 * tB * N4 n := by
    rw [abs_mul, abs_of_nonneg hN, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hconst hN
  calc _ ≤ |∑ p ∈ Aset n, ((nu0 n p.1 : ℝ) * nu0 n p.2 - (nu0 D p.1 : ℝ) * nu0 D p.2)| +
        |∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, (moebius d₁ : ℝ) * moebius d₂ * (N4G (Gd d₁ d₂) n : ℝ) -
          (∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, Fmu n d₁ d₂) * N4 n| +
        |((∑ d₁ ∈ Dodd D, ∑ d₂ ∈ Dodd D, Fmu n d₁ d₂) - S2 n) * N4 n| :=
        abs_add_three _ _ _
    _ ≤ _ := add_le_add (add_le_add htail hmain) h3

/-! ### The asymptotics -/

theorem θ₀_pos : 0 < θ₀ := by
  unfold θ₀
  have : Real.cos (Real.pi / 32) < Real.cos 0 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) (by positivity)
  rw [Real.cos_zero] at this
  linarith

theorem one_sub_θ₀_pos : 0 < 1 - θ₀ := by
  unfold θ₀
  have := Real.neg_one_le_cos (Real.pi / 32)
  linarith

theorem one_sub_θ₀_lt_one : 1 - θ₀ < 1 := by linarith [θ₀_pos]

/-- `W_q` for `q = L^24` is at most `111 √L`. -/
theorem Wq_L24_le {L : ℕ} (hL : 1 ≤ L) : (Wq ((L ^ 6) ^ 4) : ℝ) ≤ 111 * Real.sqrt L := by
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hs1 : 1 ≤ Real.sqrt L := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hLR
  have hlog : Real.log L ≤ 2 * Real.sqrt L := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt L by linarith)
    rw [Real.log_sqrt (by linarith)] at h1
    linarith
  have hlog2 := Real.log_two_gt_d9
  have hlb : Real.logb 2 L ≤ 3 * Real.sqrt L := by
    unfold Real.logb
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlb0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hLR
  unfold Wq
  have e : Real.logb 2 (((L ^ 6) ^ 4 : ℕ) : ℝ) = 24 * Real.logb 2 L := by
    push_cast; rw [← pow_mul, Real.logb_pow]; norm_num
  rw [e]
  have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1.5 * (24 * Real.logb 2 L) by positivity)
  push_cast
  nlinarith

/-- **The residue-class error is eventually small**: for all large `L`,
`(L^6 + 1)² · 2 (1 - θ₀)^⌊(L - 3)/W⌋ ≤ 1/L²` with `W = W_{L^24}`. -/
theorem resid_small : ∃ L0 : ℕ, ∀ L : ℕ, L0 ≤ L →
    ((L : ℝ) ^ 6 + 1) ^ 2 * (2 * (1 - θ₀) ^ ((L - 3) / Wq ((L ^ 6) ^ 4))) ≤ 1 / (L : ℝ) ^ 2 := by
  set ρ := 1 - θ₀
  have hρ0 : 0 < ρ := one_sub_θ₀_pos
  have hρ1 : ρ < 1 := one_sub_θ₀_lt_one
  set lam := -Real.log ρ with hlam
  have hlam0 : 0 < lam := by rw [hlam, neg_pos]; exact Real.log_neg hρ0 hρ1
  set c := lam / 111 with hc
  have hc0 : 0 < c := by positivity
  set K := 8 * Real.exp (2 * lam) * (Nat.factorial 30 : ℝ) / c ^ 30
  refine ⟨max 4 (⌈K⌉₊ + 1), fun L hL => ?_⟩
  have hL4 : 4 ≤ L := le_of_max_le_left hL
  have hLK : K ≤ L := by
    have := le_of_max_le_right hL
    have h2 := Nat.le_ceil K
    have : (⌈K⌉₊ : ℝ) + 1 ≤ L := by exact_mod_cast this
    linarith
  have hLR : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hLpos : (0 : ℝ) < L := by linarith
  set W := Wq ((L ^ 6) ^ 4)
  have hW0 : 0 < W := by unfold W Wq; omega
  have hWle := Wq_L24_le (show 1 ≤ L by omega)
  set k := (L - 3) / W
  have hs1 : 1 ≤ Real.sqrt L := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hLpos.le
  -- `k ≥ √L/111 - 2`
  have hk : Real.sqrt L / 111 - 2 ≤ k := by
    have h1 := Nat.lt_mul_div_succ (L - 3) hW0
    have h2 : ((L : ℝ) - 3) < W * (k + 1) := by
      have : ((L - 3 : ℕ) : ℝ) < ((W * (k + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast [show 3 ≤ L by omega] at this
      exact this
    have h3 : ((L : ℝ) - 3) < 111 * Real.sqrt L * (k + 1) := by
      have : (0 : ℝ) ≤ k + 1 := by positivity
      nlinarith
    have h4 : (L : ℝ) - 3 = Real.sqrt L * Real.sqrt L - 3 := by rw [hsq]
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith
  -- `ρ^k ≤ e^{2λ} e^{-c√L}`
  have hρk : ρ ^ k ≤ Real.exp (2 * lam) * Real.exp (-(c * Real.sqrt L)) := by
    rw [← Real.exp_add]
    have : ρ ^ k = Real.exp (k * Real.log ρ) := by
      rw [← Real.exp_log (pow_pos hρ0 k), Real.log_pow]
    rw [this, Real.exp_le_exp]
    have : Real.log ρ = -lam := by rw [hlam]; ring
    rw [this, hc]
    nlinarith
  -- `e^{-c√L} ≤ 30!/(c√L)^30`
  have hexp : Real.exp (-(c * Real.sqrt L)) ≤ (Nat.factorial 30 : ℝ) / (c * Real.sqrt L) ^ 30 := by
    have h := Real.pow_div_factorial_le_exp (c * Real.sqrt L) (by positivity) 30
    have hpos : 0 < (c * Real.sqrt L) ^ 30 := by positivity
    have hf : (0 : ℝ) < Nat.factorial 30 := by exact_mod_cast Nat.factorial_pos 30
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hf] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos, one_mul]
    linarith
  have hpow30 : (c * Real.sqrt L) ^ 30 = c ^ 30 * (L : ℝ) ^ 15 := by
    rw [mul_pow, show (30 : ℕ) = 2 * 15 by norm_num, pow_mul (Real.sqrt L),
      Real.sq_sqrt hLpos.le]
  rw [hpow30] at hexp
  have hfac : (0 : ℝ) < Nat.factorial 30 := by exact_mod_cast Nat.factorial_pos 30
  have hbig : ((L : ℝ) ^ 6 + 1) ^ 2 ≤ 4 * (L : ℝ) ^ 12 := by
    have : (1 : ℝ) ≤ (L : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    nlinarith
  have hρk' : ρ ^ k ≤ Real.exp (2 * lam) * ((Nat.factorial 30 : ℝ) / (c ^ 30 * (L : ℝ) ^ 15)) :=
    hρk.trans (by gcongr)
  have hKL : 8 * Real.exp (2 * lam) * (Nat.factorial 30 : ℝ) / c ^ 30 ≤ L := hLK
  calc ((L : ℝ) ^ 6 + 1) ^ 2 * (2 * ρ ^ k)
      ≤ 4 * (L : ℝ) ^ 12 * (2 * (Real.exp (2 * lam) *
          ((Nat.factorial 30 : ℝ) / (c ^ 30 * (L : ℝ) ^ 15)))) := by gcongr
    _ = (8 * Real.exp (2 * lam) * (Nat.factorial 30 : ℝ) / c ^ 30) / (L : ℝ) ^ 3 := by
        field_simp; ring
    _ ≤ L / (L : ℝ) ^ 3 := by gcongr
    _ = 1 / (L : ℝ) ^ 2 := by field_simp

/-! ### Theorem 1 (ii) -/

theorem N4_le (n : ℕ) : N4 n ≤ n + 1 := by
  rw [N4_eq_card_Aset]
  calc (Aset n).card ≤ (antidiagonal n).card := card_le_card (filter_subset _ _)
    _ = n + 1 := Finset.Nat.card_antidiagonal n

theorem abs_T_sub_le (n : ℕ) : |(T n : ℝ) - S2 n * N4 n| ≤ N4 n := by
  have h1 : (T n : ℝ) ≤ N4 n := by exact_mod_cast T_le_N4 n
  have h2 := S2_nonneg n
  have h3 := S2_le_one n
  have hN : (0 : ℝ) ≤ N4 n := by positivity
  have hT : (0 : ℝ) ≤ T n := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- **Theorem 1 (ii)** (`thm:F`): `T(n) = 𝔖₂(n) N₄(n) + O(n / L²)` with an absolute implied
constant, `L = L(n)`. -/
theorem theorem_F_ii : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    |(T n : ℝ) - S2 n * N4 n| ≤ C * n / (n.size : ℝ) ^ 2 := by
  obtain ⟨L0, hL0⟩ := resid_small
  set L1 := max (max L0 30) 5
  refine ⟨9 + 2 * (L1 : ℝ) ^ 2, fun n hn => ?_⟩
  set L := n.size with hLdef
  have hL1 : 1 ≤ L := Nat.size_pos.2 (by omega)
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hN : (N4 n : ℝ) ≤ n + 1 := by exact_mod_cast N4_le n
  by_cases hsmall : L < L1
  · -- small `L`: the trivial bound
    have hLL : (L : ℝ) ^ 2 ≤ (L1 : ℝ) ^ 2 := by
      have : (L : ℝ) ≤ L1 := by exact_mod_cast hsmall.le
      gcongr
    refine (abs_T_sub_le n).trans ?_
    rw [le_div_iff₀ hL2]
    nlinarith
  · push Not at hsmall
    have hL30 : 30 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hsmall
    have hLL0 : L0 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hsmall
    have hn13 : 13 ≤ n := by
      have : 2 ^ (L - 1) ≤ n := Nat.lt_size.1 (by omega)
      have : 2 ^ 4 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hD : 1 ≤ L ^ 6 := Nat.one_le_pow _ _ (by omega)
    have hmb := main_bound hn13 hD
    have hL30R : (30 : ℝ) ≤ L := by exact_mod_cast hL30
    -- `tB ≤ 1/L⁴`
    set tB := (12 + 4 * Real.log ((L ^ 6 : ℕ) : ℝ)) / (((L ^ 6 : ℕ) : ℝ) + 1)
    have hlog : Real.log ((L ^ 6 : ℕ) : ℝ) = 6 * Real.log L := by
      push_cast; rw [Real.log_pow]; norm_num
    have hlogL : Real.log L ≤ L := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L by linarith); linarith
    have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hLR
    have hL4 : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
    have htB : tB ≤ 1 / (L : ℝ) ^ 4 := by
      simp only [tB, hlog]
      push_cast
      rw [div_le_div_iff₀ (by positivity) hL4]
      have : 12 + 4 * (6 * Real.log L) ≤ (L : ℝ) ^ 2 := by nlinarith
      have hL6 : (L : ℝ) ^ 6 = (L : ℝ) ^ 2 * (L : ℝ) ^ 4 := by ring
      nlinarith
    have htB0 : 0 ≤ tB := by
      simp only [tB, hlog]; push_cast; positivity
    have hsqrt : Real.sqrt tB ≤ 1 / (L : ℝ) ^ 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc tB ≤ 1 / (L : ℝ) ^ 4 := htB
        _ = (1 / (L : ℝ) ^ 2) ^ 2 := by ring
    have hs8 : Real.sqrt 8 ≤ 3 := by
      rw [Real.sqrt_le_iff]; norm_num
    -- the residue-class term
    have hres := hL0 L hLL0
    have hres' : (((L ^ 6 : ℕ) : ℝ) + 1) ^ 2 *
        (2 * n * (1 - θ₀) ^ ((n.size - 3) / Wq ((L ^ 6) ^ 4))) ≤ n * (1 / (L : ℝ) ^ 2) := by
      push_cast
      rw [← hLdef]
      calc ((L : ℝ) ^ 6 + 1) ^ 2 * (2 * n * (1 - θ₀) ^ ((L - 3) / Wq ((L ^ 6) ^ 4)))
          = n * (((L : ℝ) ^ 6 + 1) ^ 2 * (2 * (1 - θ₀) ^ ((L - 3) / Wq ((L ^ 6) ^ 4)))) := by
            ring
        _ ≤ n * (1 / (L : ℝ) ^ 2) := by gcongr
    have hL42 : 1 / (L : ℝ) ^ 4 ≤ 1 / (L : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) hL2
      exact pow_le_pow_right₀ hLR (by norm_num)
    have hNn : (N4 n : ℝ) ≤ 2 * n := by linarith
    have hN0 : (0 : ℝ) ≤ N4 n := by positivity
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hinv0 : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 2 := by positivity
    have e1 : (1 + Real.sqrt 8) * n * Real.sqrt tB ≤ 4 * (n * (1 / (L : ℝ) ^ 2)) := by
      have : (1 + Real.sqrt 8) ≤ 4 := by linarith
      calc (1 + Real.sqrt 8) * n * Real.sqrt tB ≤ 4 * n * (1 / (L : ℝ) ^ 2) := by
            gcongr
        _ = 4 * (n * (1 / (L : ℝ) ^ 2)) := by ring
    have e3 : 2 * tB * N4 n ≤ 4 * (n * (1 / (L : ℝ) ^ 2)) := by
      calc 2 * tB * N4 n ≤ 2 * (1 / (L : ℝ) ^ 2) * (2 * n) := by
            gcongr; exact htB.trans hL42
        _ = 4 * (n * (1 / (L : ℝ) ^ 2)) := by ring
    have hfinal : |(T n : ℝ) - S2 n * N4 n| ≤ 9 * (n * (1 / (L : ℝ) ^ 2)) := by
      refine hmb.trans ?_
      linarith
    refine hfinal.trans ?_
    rw [mul_one_div, mul_div_assoc]
    have : (0 : ℝ) ≤ 2 * (L1 : ℝ) ^ 2 * (n / (L : ℝ) ^ 2) := by positivity
    nlinarith

/-! ### A lower bound for `𝔖₂(n)` and Theorem 1 (iii) -/

theorem prod_one_sub_ge (s : Finset ℕ) (x : ℕ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) : 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ih := ih (fun i hi => h0 i (mem_insert_of_mem hi))
      (fun i hi => h1 i (mem_insert_of_mem hi))
    have ha0 := h0 a (mem_insert_self a s)
    have ha1 := h1 a (mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, x i := sum_nonneg (fun i hi => h0 i (mem_insert_of_mem hi))
    nlinarith

/-- `∑_{1 ≤ k < K} 1/(2k+1)² ≤ 1/9 + 1/8`. -/
theorem sum_odd_inv_sq (K : ℕ) :
    ∑ k ∈ Ico 1 K, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / 9 + 1 / 8 := by
  have aux : ∀ j : ℕ, ∑ k ∈ Ico 2 (2 + j), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 ≤
      1 / 8 - 1 / (4 * ((2 + j : ℕ) : ℝ)) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [show 2 + (j + 1) = (2 + j) + 1 by ring, sum_Ico_succ_top (by omega)]
      have hk : (2 : ℝ) ≤ ((2 + j : ℕ) : ℝ) := by push_cast; linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
      have step : (1 : ℝ) / ((2 * (2 + j) + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / (4 * ((2 + j : ℕ) : ℝ)) - 1 / (4 * ((2 + j + 1 : ℕ) : ℝ)) := by
        push_cast
        set y : ℝ := 2 + (j : ℝ)
        have hy : 2 ≤ y := by simp only [y]; linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
  rcases (by omega : K ≤ 2 ∨ 2 < K) with hK | hK
  · calc ∑ k ∈ Ico 1 K, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2
        ≤ ∑ k ∈ Ico 1 2, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hK) (fun _ _ _ => by positivity)
      _ ≤ 1 / 9 + 1 / 8 := by norm_num
  · rw [← sum_Ico_consecutive _ (show 1 ≤ 2 by norm_num) (show 2 ≤ K by omega)]
    obtain ⟨j, rfl⟩ : ∃ j, K = 2 + j := ⟨K - 2, by omega⟩
    have h := aux j
    have h0 : (0 : ℝ) ≤ 1 / (4 * ((2 + j : ℕ) : ℝ)) := by positivity
    have h1 : ∑ k ∈ Ico 1 2, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = 1 / 9 := by
      rw [Nat.Ico_succ_singleton, sum_singleton]; norm_num
    rw [h1]
    linarith

/-- `∑_{2 < p ≤ z prime} 1/p² ≤ 1/9 + 1/8`. -/
theorem sum_OP_inv_sq (z : ℕ) : ∑ p ∈ OP z, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 9 + 1 / 8 := by
  have hsub : OP z ⊆ (Ico 1 (z + 1)).image (fun k => 2 * k + 1) := by
    intro p hp
    simp only [OP, mem_filter, mem_range] at hp
    have hodd : p % 2 = 1 := by
      rcases hp.2.1.eq_two_or_odd with h | h
      · exact absurd h hp.2.2
      · exact h
    have h3 : 3 ≤ p := by have := hp.2.1.two_le; omega
    simp only [mem_image, mem_Ico]
    exact ⟨p / 2, ⟨by omega, by omega⟩, by omega⟩
  calc ∑ p ∈ OP z, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ ((Ico 1 (z + 1)).image (fun k : ℕ => 2 * k + 1) : Finset ℕ),
          (1 : ℝ) / ((p : ℕ) : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ k ∈ Ico 1 (z + 1), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
        rw [sum_image (fun a _ b _ h => by omega)]
    _ ≤ 1 / 9 + 1 / 8 := sum_odd_inv_sq (z + 1)

/-- `𝔖₂(n) ≥ 19/36 > 0.527`. (The paper states the sharper `𝔖₂(n) > 0.645`; this weaker bound is
what is formalized, and it suffices for (iii).) -/
theorem S2_ge (n : ℕ) : 19 / 36 ≤ S2 n := by
  apply ge_of_tendsto (S2_tendsto n)
  refine Filter.Eventually.of_forall (fun z => ?_)
  unfold Pz
  have hx0 : ∀ p ∈ OP z, 0 ≤ 2 / (p : ℝ) ^ 2 := fun p _ => by positivity
  have hx1 : ∀ p ∈ OP z, 2 / (p : ℝ) ^ 2 ≤ 1 := by
    intro p hp
    simp only [OP, mem_filter, mem_range] at hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.1.two_le
    rw [div_le_one (by positivity)]; nlinarith
  have hprod := prod_one_sub_ge (OP z) (fun p => 2 / (p : ℝ) ^ 2) hx0 hx1
  have hle : ∏ p ∈ OP z, (1 - 2 / (p : ℝ) ^ 2) ≤ ∏ p ∈ OP z, locf n p := by
    apply prod_le_prod₀
    · intro p hp; linarith [hx1 p hp]
    · intro p _
      unfold locf
      have : 0 ≤ (if p ^ 2 ∣ n then (1 : ℝ) else 0) / (p : ℝ) ^ 2 := by split_ifs <;> positivity
      linarith
  have hsum : ∑ p ∈ OP z, 2 / (p : ℝ) ^ 2 ≤ 2 * (1 / 9 + 1 / 8) := by
    rw [show ∑ p ∈ OP z, 2 / (p : ℝ) ^ 2 = 2 * ∑ p ∈ OP z, (1 : ℝ) / (p : ℝ) ^ 2 by
      rw [mul_sum]; apply sum_congr rfl; intro p _; ring]
    gcongr
    exact sum_OP_inv_sq z
  linarith

/-- **Theorem 1 (iii)** (`thm:F`): there is `n₀` such that `T(n) ≥ n / (250 √L)` for every
`n ≥ n₀` that is not of the form `2^k - 1` with `k` odd or `4^j + 1`. -/
theorem theorem_F_iii : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ¬ ((∃ k, Odd k ∧ n = 2 ^ k - 1) ∨ (∃ j, 1 ≤ j ∧ n = 4 ^ j + 1)) →
      (n : ℝ) / (250 * Real.sqrt (n.size : ℝ)) ≤ T n := by
  obtain ⟨C, hC⟩ := theorem_F_ii
  set δ : ℝ := 19 / 36 / 128 - 1 / 250 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; norm_num
  set K := ⌈max C 0 / δ⌉₊ with hKdef
  have hKge : max C 0 / δ ≤ (K : ℝ) := Nat.le_ceil _
  refine ⟨max 25 (2 ^ K), fun n hn hfam => ?_⟩
  have hn25 : 25 ≤ n := le_of_max_le_left hn
  have hnK : 2 ^ K ≤ n := le_of_max_le_right hn
  set L := n.size
  have hLK : K < L := Nat.lt_size.2 hnK
  have hL1 : 1 ≤ L := by omega
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hsL : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt (L : ℝ) * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt (L : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hLR
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN := N4_ge hn25 hfam
  have hS := S2_ge n
  have hT := hC n (by omega)
  -- `C/L² ≤ δ/√L`
  have hCL : max C 0 / δ ≤ L := by
    have : ((K : ℕ) : ℝ) + 1 ≤ L := by exact_mod_cast hLK
    linarith
  have hC' : C * n / (L : ℝ) ^ 2 ≤ δ * (n / Real.sqrt L) := by
    have h1 : C ≤ max C 0 := le_max_left _ _
    have h2 : max C 0 ≤ δ * L := by rwa [div_le_iff₀ hδ0, mul_comm] at hCL
    have hLsq : (L : ℝ) ^ 2 = L * (Real.sqrt L * Real.sqrt L) := by rw [hsq]; ring
    rw [div_le_iff₀ (by positivity), hLsq]
    have : n / Real.sqrt (L : ℝ) * Real.sqrt L = n := by field_simp
    have hmax0 : 0 ≤ max C 0 := le_max_right _ _
    calc C * n ≤ max C 0 * n := by gcongr
      _ ≤ δ * L * n := by gcongr
      _ ≤ δ * L * n * Real.sqrt L := by
          have : 0 ≤ δ * L * n := by positivity
          nlinarith
      _ = δ * (n / Real.sqrt L) * (L * (Real.sqrt L * Real.sqrt L)) := by
          field_simp
  -- assemble
  have hN' : (n : ℝ) / (128 * Real.sqrt L) ≤ N4 n := hN
  have h1 : 19 / 36 * ((n : ℝ) / (128 * Real.sqrt L)) ≤ S2 n * N4 n := by
    have hN0 : (0 : ℝ) ≤ N4 n := by positivity
    calc 19 / 36 * ((n : ℝ) / (128 * Real.sqrt L)) ≤ S2 n * ((n : ℝ) / (128 * Real.sqrt L)) := by
          gcongr
      _ ≤ S2 n * N4 n := by gcongr
  have h2 : S2 n * N4 n - C * n / (L : ℝ) ^ 2 ≤ T n := by
    have := (abs_le.1 hT).1
    linarith
  have e : (n : ℝ) / (250 * Real.sqrt L) =
      19 / 36 * ((n : ℝ) / (128 * Real.sqrt L)) - δ * (n / Real.sqrt L) := by
    rw [hδ]; field_simp; ring
  rw [e]
  linarith

/-- **Theorem 1** (`thm:F`) as stated in the paper, all three parts.
(i) On the two families `N_4(n) = 0` and `T(n) = 0`; for every other `n ≥ 25`,
`N_4(n) ≥ n/(128 √L)`. (ii) `T(n) = 𝔖₂(n) N_4(n) + O(n/L²)` with an absolute constant.
(iii) There is `n₀` with `T(n) ≥ n/(250 √L)` for every `n ≥ n₀` outside the two families.
Here `L = L(n)` is the number of binary digits of `n`. -/
theorem theorem_F :
    (∀ n : ℕ, ((∃ k, Odd k ∧ n = 2 ^ k - 1) ∨ (∃ j, 1 ≤ j ∧ n = 4 ^ j + 1)) →
      N4 n = 0 ∧ T n = 0) ∧
    (∀ n : ℕ, 25 ≤ n → ¬ ((∃ k, Odd k ∧ n = 2 ^ k - 1) ∨ (∃ j, 1 ≤ j ∧ n = 4 ^ j + 1)) →
      (n : ℝ) / (128 * Real.sqrt (n.size : ℝ)) ≤ N4 n) ∧
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |(T n : ℝ) - S2 n * N4 n| ≤ C * n / (n.size : ℝ) ^ 2) ∧
    (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ¬ ((∃ k, Odd k ∧ n = 2 ^ k - 1) ∨ (∃ j, 1 ≤ j ∧ n = 4 ^ j + 1)) →
        (n : ℝ) / (250 * Real.sqrt (n.size : ℝ)) ≤ T n) :=
  ⟨fun _ h => N4_eq_zero_and_T_eq_zero_of_family h, fun _ hn h => N4_ge hn h,
    theorem_F_ii, theorem_F_iii⟩

end DigitSums

#print axioms DigitSums.T_eq_sum_nu
#print axioms DigitSums.pair_estimate
#print axioms DigitSums.euler_pairs
#print axioms DigitSums.const_approx
#print axioms DigitSums.tail_bound
#print axioms DigitSums.main_bound
#print axioms DigitSums.theorem_F_ii
#print axioms DigitSums.S2_ge
#print axioms DigitSums.theorem_F_iii
#print axioms DigitSums.theorem_F
