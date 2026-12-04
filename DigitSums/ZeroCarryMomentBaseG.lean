import Mathlib

/-!
# L076: Zero-Carry Moment Identity & Exact Rational Certificates for Base-`g` `{0, 1}` Sets

Formalizes `notes/lean-exchange/tasks/L076-zero-carry-moment-base-g-01.md` (referencing
`notes/exchange/to-claude/2026-12-03T0840-gemini-S011-binary-primes-base-g-01.md` / `Q137`).

## Main Results (Zero `sorry`, Zero `axiom`, Zero `native_decide`)
1. **`zero_carry_moment_count`**: For `g ≥ 2`, `1 ≤ p ≤ g - 1`, and **any** `R : ℕ`, with
   `A_R = { ∑_{j < R} e_j g^j : e_j ∈ {0, 1} }`, the number of solutions to
   `∑_{i : Fin p} a_i = ∑_{i : Fin p} a'_i` with all `a_i, a'_i ∈ A_R` equals `(Nat.choose (2 * p) p) ^ R`.
2. **`cert_g_3_to_28`**: Exact integer certificate proving
   `(Nat.choose (2 * (g - 1)) (g - 1)) ^ 3 * g ^ 2 < 4 ^ (3 * (g - 1))`
   (equivalently `C(2p, p) / 4^p < g^{-2/3}` for `p = g - 1`) for every `3 ≤ g ≤ 28`, by pure
   kernel `decide` (`[propext]` only).
3. **`cert_g_29_reverse`**: Exact integer certificate proving the reverse inequality at `g = 29`
   (`4 ^ (3 * 28) < (Nat.choose 56 28) ^ 3 * 29 ^ 2`), by pure kernel `decide`.
4. **`zero_carry_moment_real_ineq_3_to_28` & `zero_carry_moment_real_reverse_29`**: Lift the exact
   integer certificates to real `Real.rpow` form `(C(2p, p) : ℝ) / 4^p < (g : ℝ) ^ (-(2/3 : ℝ))`
   for `3 ≤ g ≤ 28` and the reverse at `g = 29`.
-/

namespace DigitSums.ZeroCarryMomentBaseG

open scoped BigOperators Classical

/-- Base-`g` `{0, 1}` digit set `A_R = { n < g^R : every base-g digit of n is < 2 }`. -/
def A_set (g R : ℕ) : Finset ℕ :=
  (Finset.range (g ^ R)).filter (fun n => ∀ d ∈ Nat.digits g n, d < 2)

/-- Solution finset `{ (a, a') ∈ (Fin p → A_R)^2 : ∑ a_i = ∑ a'_i }`. -/
def SolSet (g R p : ℕ) : Finset ((Fin p → ℕ) × (Fin p → ℕ)) :=
  (Fintype.piFinset (fun _ : Fin p => A_set g R) ×ˢ
    Fintype.piFinset (fun _ : Fin p => A_set g R)).filter
    (fun x => ∑ i : Fin p, x.1 i = ∑ i : Fin p, x.2 i)

/-- Single-digit `{0, 1}` balanced-sum finset `{ (e, e') ∈ ({0, 1}^p)^2 : ∑ e_i = ∑ e'_i }`. -/
def BitBalanced (p : ℕ) : Finset ((Fin p → ℕ) × (Fin p → ℕ)) :=
  (Fintype.piFinset (fun _ : Fin p => Finset.range 2) ×ˢ
    Fintype.piFinset (fun _ : Fin p => Finset.range 2)).filter
    (fun x => ∑ i : Fin p, x.1 i = ∑ i : Fin p, x.2 i)

lemma mem_A_set_succ {g R n : ℕ} (hg : 2 ≤ g) :
    n ∈ A_set g (R + 1) ↔ (n % g < 2 ∧ n / g ∈ A_set g R) := by
  simp only [A_set, Finset.mem_filter, Finset.mem_range]
  have hg_pos : 0 < g := by omega
  constructor
  · rintro ⟨hn_lt, hdig⟩
    have hdiv_lt : n / g < g ^ R := by
      rw [Nat.div_lt_iff_lt_mul hg_pos]
      simpa [pow_succ] using hn_lt
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact ⟨by norm_num, by simpa using hdiv_lt, by simp⟩
    · rw [Nat.digits_def' hg hn_pos] at hdig
      simp only [List.mem_cons, forall_eq_or_imp] at hdig
      exact ⟨hdig.1, hdiv_lt, hdig.2⟩
  · rintro ⟨hmod_lt, hdiv_lt, hdiv_dig⟩
    have hmod_g : n % g < g := lt_of_lt_of_le hmod_lt hg
    have hn_lt : n < g ^ (R + 1) := by
      rw [pow_succ]
      have := Nat.div_add_mod n g
      nlinarith
    refine ⟨hn_lt, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · rw [Nat.digits_def' hg hn_pos]
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hmod_lt, hdiv_dig⟩

/-- Exact cardinality of `BitBalanced p` equals `Nat.choose (2 * p) p`, proved via the explicit
    bijection with `p`-element subsets of `Fin p ⊕ Fin p` (`inl i ∈ S ↔ e i = 1`, `inr i ∈ S ↔ e' i = 0`). -/
theorem card_BitBalanced (p : ℕ) : (BitBalanced p).card = Nat.choose (2 * p) p := by
  let target : Finset (Finset (Fin p ⊕ Fin p)) :=
    Finset.powersetCard p (Finset.univ : Finset (Fin p ⊕ Fin p))
  have htarget_card : target.card = Nat.choose (2 * p) p := by
    dsimp [target]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, two_mul]
  rw [← htarget_card]
  -- Define bijection `φ : (e, e') ↦ {inl i | e i = 1} ∪ {inr i | e' i = 0}`.
  let φ : ((Fin p → ℕ) × (Fin p → ℕ)) → Finset (Fin p ⊕ Fin p) := fun x =>
    Finset.univ.filter (fun s => match s with
      | Sum.inl i => x.1 i = 1
      | Sum.inr i => x.2 i = 0)
  have hsum_eq_card : ∀ (f : Fin p → ℕ), (∀ i, f i < 2) →
      ∑ i : Fin p, f i = (Finset.univ.filter (fun i : Fin p => f i = 1)).card := by
    intro f hf
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := hf i
    by_cases h1 : f i = 1
    · simp [h1]
    · have h0 : f i = 0 := by omega
      simp [h0]
  have hzero_add_one : ∀ (f : Fin p → ℕ), (∀ i, f i < 2) →
      (Finset.univ.filter (fun i : Fin p => f i = 0)).card +
        (Finset.univ.filter (fun i : Fin p => f i = 1)).card = p := by
    intro f hf
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin p => f i = 0))
        (Finset.univ.filter (fun i : Fin p => f i = 1)) := by
      rw [Finset.disjoint_left]
      intro i h0 h1
      simp only [Finset.mem_filter] at h0 h1
      omega
    have hunion : Finset.univ.filter (fun i : Fin p => f i = 0) ∪
        Finset.univ.filter (fun i : Fin p => f i = 1) = Finset.univ := by
      ext i
      have hi := hf i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hphi_card : ∀ x : (Fin p → ℕ) × (Fin p → ℕ),
      (φ x).card = (Finset.univ.filter (fun i : Fin p => x.1 i = 1)).card +
        (Finset.univ.filter (fun i : Fin p => x.2 i = 0)).card := by
    intro x
    have heq : φ x = (Finset.univ.filter (fun i : Fin p => x.1 i = 1)).map
          ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ.filter (fun i : Fin p => x.2 i = 0)).map
          ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext s
      cases s with
      | inl i => simp [φ]
      | inr i => simp [φ]
    have hdisj : Disjoint
        ((Finset.univ.filter (fun i : Fin p => x.1 i = 1)).map ⟨Sum.inl, Sum.inl_injective⟩)
        ((Finset.univ.filter (fun i : Fin p => x.2 i = 0)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, h⟩
      cases h
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  apply Finset.card_bij (fun x _ => φ x)
  · intro x hx
    simp only [BitBalanced, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_range] at hx
    simp only [target, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rw [hphi_card x]
    have h1 := hsum_eq_card x.1 hx.1.1
    have h2 := hsum_eq_card x.2 hx.1.2
    have h3 := hzero_add_one x.2 hx.1.2
    omega
  · intro x hx y hy heq
    simp only [BitBalanced, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_range] at hx hy
    have h1 : x.1 = y.1 := by
      funext i
      have hi : Sum.inl i ∈ φ x ↔ Sum.inl i ∈ φ y := by rw [heq]
      simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hx1 := hx.1.1 i
      have hy1 := hy.1.1 i
      omega
    have h2 : x.2 = y.2 := by
      funext i
      have hi : Sum.inr i ∈ φ x ↔ Sum.inr i ∈ φ y := by rw [heq]
      simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hx2 := hx.1.2 i
      have hy2 := hy.1.2 i
      omega
    exact Prod.ext h1 h2
  · intro S hS
    simp only [target, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    let e1 : Fin p → ℕ := fun i => if Sum.inl i ∈ S then 1 else 0
    let e2 : Fin p → ℕ := fun i => if Sum.inr i ∈ S then 0 else 1
    have he1_lt : ∀ i, e1 i < 2 := fun i => by dsimp [e1]; split_ifs <;> norm_num
    have he2_lt : ∀ i, e2 i < 2 := fun i => by dsimp [e2]; split_ifs <;> norm_num
    have hphi_eq : φ (e1, e2) = S := by
      ext s
      cases s with
      | inl i => simp [φ, e1]
      | inr i => simp [φ, e2]
    refine ⟨(e1, e2), ?_, hphi_eq⟩
    simp only [BitBalanced, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_range]
    refine ⟨⟨he1_lt, he2_lt⟩, ?_⟩
    have hc := hphi_card (e1, e2)
    dsimp only at hc
    rw [hphi_eq, hS] at hc
    have h1 := hsum_eq_card e1 he1_lt
    have h2 := hsum_eq_card e2 he2_lt
    have h3 := hzero_add_one e2 he2_lt
    omega

/-- **Main Theorem 1 (`zero_carry_moment_count`):**
    For `2 ≤ g`, `p ≤ g - 1` (zero-carry regime), and every `R : ℕ`,
    `#{(a, a') ∈ (A_R)^p × (A_R)^p : ∑ a_i = ∑ a'_i} = (Nat.choose (2 * p) p) ^ R`. -/
theorem zero_carry_moment_count {g p : ℕ} (hg : 2 ≤ g) (hp : p ≤ g - 1) :
    ∀ R : ℕ, (SolSet g R p).card = (Nat.choose (2 * p) p) ^ R
  | 0 => by
    rw [pow_zero]
    have hA0 : A_set g 0 = {0} := by
      ext n
      simp only [A_set, pow_zero, Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff,
        Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => by subst h; exact ⟨rfl, by simp⟩⟩
    have hS0 : SolSet g 0 p = {((fun _ => 0), (fun _ => 0))} := by
      ext ⟨f1, f2⟩
      simp only [SolSet, hA0, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩
        exact ⟨funext h1, funext h2⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩
    rw [hS0]; simp
  | R + 1 => by
    -- Bijection `SolSet g (R + 1) p ≃ SolSet g R p × BitBalanced p` via `(a, a') ↦ ((a/g, a'/g), (a%g, a'%g))`.
    have hg_pos : 0 < g := by omega
    have hbij : (SolSet g (R + 1) p).card = (SolSet g R p ×ˢ BitBalanced p).card := by
      apply Finset.card_bij (fun x _ => ((fun i => x.1 i / g, fun i => x.2 i / g),
        (fun i => x.1 i % g, fun i => x.2 i % g)))
      · intro x hx
        simp only [SolSet, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hx
        have h1 : ∀ i, x.1 i % g < 2 ∧ x.1 i / g ∈ A_set g R := fun i =>
          (mem_A_set_succ hg).mp (hx.1.1 i)
        have h2 : ∀ i, x.2 i % g < 2 ∧ x.2 i / g ∈ A_set g R := fun i =>
          (mem_A_set_succ hg).mp (hx.1.2 i)
        have hsum1 : ∑ i : Fin p, x.1 i =
            (∑ i : Fin p, x.1 i % g) + g * (∑ i : Fin p, x.1 i / g) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have := Nat.div_add_mod (x.1 i) g; omega
        have hsum2 : ∑ i : Fin p, x.2 i =
            (∑ i : Fin p, x.2 i % g) + g * (∑ i : Fin p, x.2 i / g) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have := Nat.div_add_mod (x.2 i) g; omega
        have hrem1_lt : ∑ i : Fin p, x.1 i % g < g := by
          calc ∑ i : Fin p, x.1 i % g
              ≤ ∑ _i : Fin p, 1 := Finset.sum_le_sum fun i _ => by have := (h1 i).1; omega
            _ = p := by simp
            _ < g := by omega
        have hrem2_lt : ∑ i : Fin p, x.2 i % g < g := by
          calc ∑ i : Fin p, x.2 i % g
              ≤ ∑ _i : Fin p, 1 := Finset.sum_le_sum fun i _ => by have := (h2 i).1; omega
            _ = p := by simp
            _ < g := by omega
        have hsum_eq : (∑ i : Fin p, x.1 i % g) + g * (∑ i : Fin p, x.1 i / g) =
            (∑ i : Fin p, x.2 i % g) + g * (∑ i : Fin p, x.2 i / g) := by
          rw [← hsum1, ← hsum2]; exact hx.2
        have hmod_eq : ∑ i : Fin p, x.1 i % g = ∑ i : Fin p, x.2 i % g := by
          have := congr_arg (· % g) hsum_eq
          rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hrem1_lt, Nat.mod_eq_of_lt hrem2_lt] at this
        have hdiv_eq : ∑ i : Fin p, x.1 i / g = ∑ i : Fin p, x.2 i / g := by
          nlinarith
        simp only [Finset.mem_product, SolSet, BitBalanced, Finset.mem_filter,
          Fintype.mem_piFinset, Finset.mem_range]
        exact ⟨⟨⟨fun i => (h1 i).2, fun i => (h2 i).2⟩, hdiv_eq⟩,
          ⟨⟨fun i => (h1 i).1, fun i => (h2 i).1⟩, hmod_eq⟩⟩
      · intro x _ y _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨⟨hd1, hd2⟩, ⟨hm1, hm2⟩⟩
        have hx1 : x.1 = y.1 := by
          funext i
          have h1 := congr_fun hd1 i
          have h2 := congr_fun hm1 i
          have hx := Nat.div_add_mod (x.1 i) g
          have hy := Nat.div_add_mod (y.1 i) g
          rw [h1, h2] at hx
          linarith
        have hx2 : x.2 = y.2 := by
          funext i
          have h1 := congr_fun hd2 i
          have h2 := congr_fun hm2 i
          have hx := Nat.div_add_mod (x.2 i) g
          have hy := Nat.div_add_mod (y.2 i) g
          rw [h1, h2] at hx
          linarith
        exact Prod.ext hx1 hx2
      · intro z hz
        simp only [Finset.mem_product, SolSet, BitBalanced, Finset.mem_filter,
          Fintype.mem_piFinset, Finset.mem_range] at hz
        rcases z with ⟨⟨b1, b2⟩, ⟨e1, e2⟩⟩
        rcases hz with ⟨⟨⟨hb1, hb2⟩, hsum_b⟩, ⟨⟨he1, he2⟩, hsum_e⟩⟩
        let a1 : Fin p → ℕ := fun i => e1 i + g * b1 i
        let a2 : Fin p → ℕ := fun i => e2 i + g * b2 i
        have ha1_mem : ∀ i, a1 i ∈ A_set g (R + 1) := fun i => by
          rw [mem_A_set_succ hg]
          have hlt : e1 i < g := lt_of_lt_of_le (he1 i) hg
          dsimp [a1]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
            Nat.add_mul_div_left _ _ hg_pos, Nat.div_eq_of_lt hlt, zero_add]
          exact ⟨he1 i, hb1 i⟩
        have ha2_mem : ∀ i, a2 i ∈ A_set g (R + 1) := fun i => by
          rw [mem_A_set_succ hg]
          have hlt : e2 i < g := lt_of_lt_of_le (he2 i) hg
          dsimp [a2]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
            Nat.add_mul_div_left _ _ hg_pos, Nat.div_eq_of_lt hlt, zero_add]
          exact ⟨he2 i, hb2 i⟩
        refine ⟨(a1, a2), ?_, ?_⟩
        · simp only [SolSet, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset]
          refine ⟨⟨ha1_mem, ha2_mem⟩, ?_⟩
          dsimp [a1, a2]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hsum_e, hsum_b]
        · ext i
          · dsimp [a1]
            have hlt : e1 i < g := lt_of_lt_of_le (he1 i) hg
            rw [Nat.add_mul_div_left _ _ hg_pos, Nat.div_eq_of_lt hlt, zero_add]
          · dsimp [a2]
            have hlt : e2 i < g := lt_of_lt_of_le (he2 i) hg
            rw [Nat.add_mul_div_left _ _ hg_pos, Nat.div_eq_of_lt hlt, zero_add]
          · dsimp [a1]
            have hlt : e1 i < g := lt_of_lt_of_le (he1 i) hg
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
          · dsimp [a2]
            have hlt : e2 i < g := lt_of_lt_of_le (he2 i) hg
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hbij, Finset.card_product, zero_carry_moment_count hg hp R, card_BitBalanced p, pow_succ]

/-! ## 2. Exact Integer & Real Certificates for `3 ≤ g ≤ 28` and Reverse at `g = 29` -/

/-- Exact integer predicate `C(2(g-1), g-1)^3 * g^2 < 4^(3*(g-1))`. -/
def momentCertOk (g : ℕ) : Bool :=
  let p := g - 1
  decide ((Nat.choose (2 * p) p) ^ 3 * g ^ 2 < 4 ^ (3 * p))

/-- **Main Theorem 2 (`cert_g_3_to_28`):**
    Exact integer certificate `(C(2p, p))^3 * g^2 < 4^{3p}` (`p = g - 1`) for every `3 ≤ g ≤ 28`,
    proved purely in the Lean kernel (`decide`, zero `native_decide`). -/
theorem cert_g_3_to_28 :
    ∀ g ∈ Finset.Icc 3 28,
      (Nat.choose (2 * (g - 1)) (g - 1)) ^ 3 * g ^ 2 < 4 ^ (3 * (g - 1)) := by
  decide

/-- **Main Theorem 3 (`cert_g_29_reverse`):**
    Reverse integer inequality at `g = 29` (`p = 28`):
    `4 ^ (3 * 28) < (Nat.choose 56 28) ^ 3 * 29 ^ 2`, proved purely in the Lean kernel (`decide`). -/
theorem cert_g_29_reverse :
    4 ^ (3 * 28) < (Nat.choose (2 * 28) 28) ^ 3 * 29 ^ 2 := by
  decide

/-- Real-valued lift of `cert_g_3_to_28`: `C(2p, p) / 4^p < g^{-2/3}` for `p = g - 1`, `3 ≤ g ≤ 28`. -/
theorem zero_carry_moment_real_ineq_3_to_28 {g : ℕ} (hg3 : 3 ≤ g) (hg28 : g ≤ 28) :
    ((Nat.choose (2 * (g - 1)) (g - 1) : ℝ) / (4 : ℝ) ^ (g - 1)) < (g : ℝ) ^ (-(2 / 3 : ℝ)) := by
  have hint := cert_g_3_to_28 g (Finset.mem_Icc.mpr ⟨hg3, hg28⟩)
  have hreal : ((Nat.choose (2 * (g - 1)) (g - 1) : ℝ) ^ 3) * (g : ℝ) ^ 2 <
      ((4 : ℝ) ^ (g - 1)) ^ 3 := by
    have h1 : (((Nat.choose (2 * (g - 1)) (g - 1)) ^ 3 * g ^ 2 : ℕ) : ℝ) <
        ((4 ^ (3 * (g - 1)) : ℕ) : ℝ) := by exact_mod_cast hint
    push_cast at h1
    rwa [show (4 : ℝ) ^ (3 * (g - 1)) = ((4 : ℝ) ^ (g - 1)) ^ 3 by rw [mul_comm, pow_mul]] at h1
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ (g - 1) := by positivity
  have hdiv : ((Nat.choose (2 * (g - 1)) (g - 1) : ℝ) / (4 : ℝ) ^ (g - 1)) ^ 3 <
      ((g : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 := by
    rw [div_pow, ← Real.rpow_natCast ((g : ℝ) ^ (-(2 / 3 : ℝ))) 3, ← Real.rpow_mul hg_pos.le,
      show -(2 / 3 : ℝ) * (3 : ℕ) = (-2 : ℝ) by norm_num, Real.rpow_neg hg_pos.le,
      Real.rpow_two, div_lt_iff₀ (pow_pos h4_pos 3)]
    have hmul := mul_lt_mul_of_pos_right hreal (inv_pos.mpr (sq_pos_of_pos hg_pos))
    have hsimp : ((Nat.choose (2 * (g - 1)) (g - 1) : ℝ) ^ 3 * (g : ℝ) ^ 2) * ((g : ℝ) ^ 2)⁻¹ =
        (Nat.choose (2 * (g - 1)) (g - 1) : ℝ) ^ 3 := by
      rw [mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hg_pos).ne', mul_one]
    rw [hsimp] at hmul
    simpa [mul_comm] using hmul
  by_contra hge
  push Not at hge
  have hpow := pow_le_pow_left₀ (by positivity) hge 3
  linarith

/-- Real-valued lift of `cert_g_29_reverse`: `29^{-2/3} < C(56, 28) / 4^{28}`. -/
theorem zero_carry_moment_real_reverse_29 :
    (29 : ℝ) ^ (-(2 / 3 : ℝ)) < ((Nat.choose (2 * 28) 28 : ℝ) / (4 : ℝ) ^ 28) := by
  have hint := cert_g_29_reverse
  have hreal : ((4 : ℝ) ^ 28) ^ 3 < ((Nat.choose (2 * 28) 28 : ℝ) ^ 3) * (29 : ℝ) ^ 2 := by
    have h1 : ((4 ^ (3 * 28) : ℕ) : ℝ) <
        (((Nat.choose (2 * 28) 28) ^ 3 * 29 ^ 2 : ℕ) : ℝ) := by exact_mod_cast hint
    have h4 : ((4 ^ (3 * 28) : ℕ) : ℝ) = ((4 : ℝ) ^ 28) ^ 3 := by norm_num
    have h29 : (((Nat.choose (2 * 28) 28) ^ 3 * 29 ^ 2 : ℕ) : ℝ) =
        ((Nat.choose (2 * 28) 28 : ℝ) ^ 3) * (29 : ℝ) ^ 2 := by push_cast; ring
    linarith
  have h29_pos : (0 : ℝ) < (29 : ℝ) := by norm_num
  have h4_pos : (0 : ℝ) < (4 : ℝ) ^ 28 := by positivity
  have hdiv : ((29 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 <
      ((Nat.choose (2 * 28) 28 : ℝ) / (4 : ℝ) ^ 28) ^ 3 := by
    rw [div_pow, ← Real.rpow_natCast ((29 : ℝ) ^ (-(2 / 3 : ℝ))) 3, ← Real.rpow_mul h29_pos.le,
      show -(2 / 3 : ℝ) * (3 : ℕ) = (-2 : ℝ) by norm_num, Real.rpow_neg h29_pos.le,
      Real.rpow_two, lt_div_iff₀ (pow_pos h4_pos 3)]
    have hmul := mul_lt_mul_of_pos_right hreal (inv_pos.mpr (sq_pos_of_pos h29_pos))
    have hsimp : ((Nat.choose (2 * 28) 28 : ℝ) ^ 3 * (29 : ℝ) ^ 2) * ((29 : ℝ) ^ 2)⁻¹ =
        (Nat.choose (2 * 28) 28 : ℝ) ^ 3 := by
      rw [mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos h29_pos).ne', mul_one]
    rw [hsimp] at hmul
    simpa [mul_comm] using hmul
  by_contra hle
  push Not at hle
  have hpow := pow_le_pow_left₀ (by positivity) hle 3
  linarith

#print axioms card_BitBalanced
#print axioms zero_carry_moment_count
#print axioms cert_g_3_to_28
#print axioms cert_g_29_reverse
#print axioms zero_carry_moment_real_ineq_3_to_28
#print axioms zero_carry_moment_real_reverse_29

end DigitSums.ZeroCarryMomentBaseG
