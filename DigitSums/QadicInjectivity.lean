import Mathlib

/-!
# L077: `Q`-Adic Injectivity Theorem (`DigitSums.QadicInjectivity`)

Formalizes the elementary `Q`-adic injectivity theorem from
`notes/exchange/to-claude/2026-12-03T0842-gemini-qadic-injectivity-7-10.md` §2
(`notes/lean-exchange/tasks/L077-qadic-injectivity.md`).

## Concrete Definitions
- `b : ℕ` prime, `1 ≤ B`, `2 * B < b`, `1 ≤ m ≤ L2`, `Q := b ^ m`.
- `C b B L := (Finset.range (b ^ L)).filter (fun n => ∀ d ∈ Nat.digits b n, d < B)`.
- `diffC b B m := (C b B m ×ˢ C b B m).image (fun p => (p.1 : ℤ) - (p.2 : ℤ))`.
- `BadQ b B m := ((diffC b B m ×ˢ diffC b B m).filter (fun p => Nat.Coprime p.1.natAbs b)).image
    (fun p => -((p.2 : ZMod (b ^ m)) * (p.1 : ZMod (b ^ m))⁻¹))`.

## Main Theorems (Zero `sorry`, Zero `axiom`, Zero `native_decide`)
1. `card_C`: `(C b B L).card = B ^ L`.
2. `card_diffC_le`: `(diffC b B m).card ≤ (2 * B - 1) ^ m`.
3. `card_BadQ_le`: `(BadQ b B m).card ≤ (2 * B - 1) ^ (2 * m)`.
4. `qadic_injectivity`: For every prime `b`, `1 ≤ B`, `2 * B < b`, `1 ≤ m ≤ L2`, `r : ℤ` with
   `Nat.Coprime r.natAbs b` and `(r : ZMod (b ^ m)) ∉ BadQ b B m`, and every `c : ℤ`,
   `((C b B L2 ×ˢ C b B L2).filter (fun p => (b ^ L2 : ℤ) ∣ r * p.1 + p.2 - c)).card ≤ B ^ (m - 1)`.
-/

namespace DigitSums.QadicInjectivity

open scoped BigOperators

/-- Concrete restricted-digit box `C_L = {n < b^L : every base-b digit of n is < B}`. -/
def C (b B L : ℕ) : Finset ℕ :=
  (Finset.range (b ^ L)).filter (fun n => ∀ d ∈ Nat.digits b n, d < B)

/-- Integer difference set `C_m - C_m`. -/
def diffC (b B m : ℕ) : Finset ℤ :=
  (C b B m ×ˢ C b B m).image (fun p => (p.1 : ℤ) - (p.2 : ℤ))

/-- Bad residues `BadQ = { (-v * u⁻¹) mod b^m : u, v ∈ C_m - C_m, gcd(u, b) = 1 }`. -/
def BadQ (b B m : ℕ) : Finset (ZMod (b ^ m)) :=
  ((diffC b B m ×ˢ diffC b B m).filter (fun p => Nat.Coprime p.1.natAbs b)).image
    (fun p => -((p.2 : ZMod (b ^ m)) * (p.1 : ZMod (b ^ m))⁻¹))

lemma mem_C_iff_mod_div {b B L n : ℕ} (hb : 2 ≤ b) (hB : 1 ≤ B) (hBb : B ≤ b) :
    n ∈ C b B (L + 1) ↔ (n % b < B ∧ n / b ∈ C b B L) := by
  simp only [C, Finset.mem_filter, Finset.mem_range]
  have hb_pos : 0 < b := by omega
  constructor
  · rintro ⟨hn_lt, hdig⟩
    have hdiv_lt : n / b < b ^ L := by
      rw [Nat.div_lt_iff_lt_mul hb_pos]
      simpa [pow_succ] using hn_lt
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine ⟨by rw [Nat.zero_mod]; omega, by simpa using hdiv_lt, by simp⟩
    · rw [Nat.digits_def' hb hn_pos] at hdig
      simp only [List.mem_cons, forall_eq_or_imp] at hdig
      exact ⟨hdig.1, hdiv_lt, hdig.2⟩
  · rintro ⟨hmod_lt, hdiv_lt, hdiv_dig⟩
    have hmod_b : n % b < b := lt_of_lt_of_le hmod_lt hBb
    have hn_lt : n < b ^ (L + 1) := by
      rw [pow_succ]
      have hdm := Nat.div_add_mod n b
      nlinarith
    refine ⟨hn_lt, ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · rw [Nat.digits_def' hb hn_pos]
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨hmod_lt, hdiv_dig⟩

lemma zero_mem_C (b B L : ℕ) (hb : 1 ≤ b) : 0 ∈ C b B L := by
  simp only [C, Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.pow_pos hb, by simp⟩

/-- Exact cardinality `(C b B L).card = B ^ L`. -/
theorem card_C {b B : ℕ} (hb : 2 ≤ b) (hB : 1 ≤ B) (hBb : B ≤ b) :
    ∀ L : ℕ, (C b B L).card = B ^ L
  | 0 => by
    rw [pow_zero]
    have h0 : C b B 0 = {0} := by
      ext x
      simp only [C, pow_zero, Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff,
        Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => by subst h; exact ⟨rfl, by simp⟩⟩
    rw [h0]; simp
  | L + 1 => by
    have hbij : C b B (L + 1) =
        (C b B L ×ˢ Finset.range B).image (fun p : ℕ × ℕ => p.1 * b + p.2) := by
      ext n
      rw [mem_C_iff_mod_div hb hB hBb]
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨hmod, hdiv⟩
        refine ⟨(n / b, n % b), ⟨hdiv, hmod⟩, ?_⟩
        have := Nat.div_add_mod n b; nlinarith
      · rintro ⟨⟨q, r⟩, ⟨hq, hr⟩, rfl⟩
        have hrb : r < b := lt_of_lt_of_le hr hBb
        have hcomm : q * b + r = r + b * q := by ring
        rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrb,
          Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrb, zero_add]
        exact ⟨hr, hq⟩
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * b + p.2) ↑(C b B L ×ˢ Finset.range B) := by
      rintro ⟨q1, r1⟩ h1 ⟨q2, r2⟩ h2 heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at h1 h2
      have hr1 : r1 < b := lt_of_lt_of_le h1.2 hBb
      have hr2 : r2 < b := lt_of_lt_of_le h2.2 hBb
      dsimp at heq
      have hmod : (q1 * b + r1) % b = (q2 * b + r2) % b := congr_arg (· % b) heq
      have hc1 : q1 * b + r1 = r1 + b * q1 := by ring
      have hc2 : q2 * b + r2 = r2 + b * q2 := by ring
      rw [hc1, hc2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hmod
      subst hmod
      have hq : q1 = q2 := by nlinarith
      subst hq; rfl
    rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_product, card_C hb hB hBb L,
      Finset.card_range, pow_succ]

/-- Splitting a box element `n ∈ C b B (k + j)` into its low `j` digits and high `k` digits. -/
lemma mem_C_add_iff {b B : ℕ} (hb : 2 ≤ b) (hB : 1 ≤ B) (hBb : B ≤ b) :
    ∀ {j k n : ℕ}, n ∈ C b B (k + j) ↔ (n % b ^ j ∈ C b B j ∧ n / b ^ j ∈ C b B k)
  | 0, k, n => by
    simp [pow_zero, Nat.mod_one, zero_mem_C b B 0 (by omega)]
  | j + 1, k, n => by
    have hb_pos : 0 < b := by omega
    have hbj_pos : 0 < b ^ j := Nat.pow_pos hb_pos
    rw [show k + (j + 1) = (k + j) + 1 by omega, mem_C_iff_mod_div hb hB hBb,
      mem_C_add_iff hb hB hBb (j := j) (k := k) (n := n / b)]
    have hmod_split : n % b ^ (j + 1) ∈ C b B (j + 1) ↔
        (n % b < B ∧ (n / b) % b ^ j ∈ C b B j) := by
      rw [mem_C_iff_mod_div hb hB hBb]
      have h1 : (n % b ^ (j + 1)) % b = n % b := by
        rw [pow_succ, Nat.mod_mul_left_mod]
      have h2 : (n % b ^ (j + 1)) / b = (n / b) % b ^ j := by
        rw [pow_succ, mul_comm (b ^ j) b, Nat.mod_mul_right_div_self]
      rw [h1, h2]
    have hdiv_eq : n / b ^ (j + 1) = (n / b) / b ^ j := by
      rw [pow_succ, mul_comm (b ^ j) b, Nat.div_div_eq_div_mul]
    rw [hmod_split, hdiv_eq]
    tauto

/-- Cardinality upper bound `(diffC b B m).card ≤ (2 * B - 1) ^ m`. -/
theorem card_diffC_le {b B : ℕ} (hb : 2 ≤ b) (hB : 1 ≤ B) (hBb : B ≤ b) :
    ∀ m : ℕ, (diffC b B m).card ≤ (2 * B - 1) ^ m
  | 0 => by
    rw [pow_zero]
    have h0 : C b B 0 = {0} := by
      ext x
      simp only [C, pow_zero, Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff,
        Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => by subst h; exact ⟨rfl, by simp⟩⟩
    unfold diffC
    rw [h0]
    simp
  | m + 1 => by
    let digitsRange : Finset ℤ := Finset.Icc (-(B : ℤ) + 1) ((B : ℤ) - 1)
    have hsub : diffC b B (m + 1) ⊆
        (diffC b B m ×ˢ digitsRange).image (fun p : ℤ × ℤ => p.1 * (b : ℤ) + p.2) := by
      intro x hx
      simp only [diffC, Finset.mem_image, Finset.mem_product] at hx
      rcases hx with ⟨⟨a1, a2⟩, ⟨ha1, ha2⟩, rfl⟩
      rw [mem_C_iff_mod_div hb hB hBb] at ha1 ha2
      simp only [Finset.mem_image, Finset.mem_product]
      refine ⟨(((a1 / b : ℕ) : ℤ) - ((a2 / b : ℕ) : ℤ), ((a1 % b : ℕ) : ℤ) - ((a2 % b : ℕ) : ℤ)),
        ⟨?_, ?_⟩, ?_⟩
      · simp only [diffC, Finset.mem_image, Finset.mem_product]
        exact ⟨(a1 / b, a2 / b), ⟨ha1.2, ha2.2⟩, rfl⟩
      · simp only [digitsRange, Finset.mem_Icc]
        have h1 : (a1 % b : ℤ) < (B : ℤ) := by exact_mod_cast ha1.1
        have h2 : (a2 % b : ℤ) < (B : ℤ) := by exact_mod_cast ha2.1
        omega
      · have hd1 : (a1 : ℤ) = (b : ℤ) * ((a1 / b : ℕ) : ℤ) + ((a1 % b : ℕ) : ℤ) := by
          exact_mod_cast (Nat.div_add_mod a1 b).symm
        have hd2 : (a2 : ℤ) = (b : ℤ) * ((a2 / b : ℕ) : ℤ) + ((a2 % b : ℕ) : ℤ) := by
          exact_mod_cast (Nat.div_add_mod a2 b).symm
        linarith
    have hcard_dr : digitsRange.card = 2 * B - 1 := by
      dsimp [digitsRange]
      rw [Int.card_Icc]
      omega
    calc (diffC b B (m + 1)).card
        ≤ ((diffC b B m ×ˢ digitsRange).image (fun p : ℤ × ℤ => p.1 * (b : ℤ) + p.2)).card :=
          Finset.card_le_card hsub
      _ ≤ (diffC b B m ×ˢ digitsRange).card := Finset.card_image_le
      _ = (diffC b B m).card * digitsRange.card := Finset.card_product _ _
      _ ≤ (2 * B - 1) ^ m * (2 * B - 1) := by
          rw [hcard_dr]
          exact Nat.mul_le_mul_right _ (card_diffC_le hb hB hBb m)
      _ = (2 * B - 1) ^ (m + 1) := (pow_succ _ _).symm

/-- **Bad-set cardinality bound (`card_BadQ_le`):**
    `(BadQ b B m).card ≤ (2 * B - 1) ^ (2 * m)`. -/
theorem card_BadQ_le {b B m : ℕ} (hb : 2 ≤ b) (hB : 1 ≤ B) (hBb : B ≤ b) :
    (BadQ b B m).card ≤ (2 * B - 1) ^ (2 * m) := by
  unfold BadQ
  calc (((diffC b B m ×ˢ diffC b B m).filter (fun p => Nat.Coprime p.1.natAbs b)).image
          (fun p => -((p.2 : ZMod (b ^ m)) * (p.1 : ZMod (b ^ m))⁻¹))).card
      ≤ ((diffC b B m ×ˢ diffC b B m).filter (fun p => Nat.Coprime p.1.natAbs b)).card :=
        Finset.card_image_le
    _ ≤ (diffC b B m ×ˢ diffC b B m).card := Finset.card_filter_le _ _
    _ = (diffC b B m).card * (diffC b B m).card := Finset.card_product _ _
    _ ≤ (2 * B - 1) ^ m * (2 * B - 1) ^ m :=
        Nat.mul_le_mul (card_diffC_le hb hB hBb m) (card_diffC_le hb hB hBb m)
    _ = (2 * B - 1) ^ (2 * m) := by rw [← pow_add, ← two_mul m]

/-- Auxiliary lemma: if `a1 ≠ a1'` are in `C b B L2` with `m ≤ L2`, `r * a1 + a2 ≡ r * a1' + a2' mod b^{L2}`,
    and `(r : ZMod (b ^ m)) ∉ BadQ b B m`, then `a1 % b ^ (L2 - (m - 1)) = a1' % b ^ (L2 - (m - 1))`. -/
lemma solutions_agree_low_digits {b B m L2 : ℕ} {r : ℤ}
    (hb : b.Prime) (hB : 1 ≤ B) (h2B : 2 * B < b) (hm1 : 1 ≤ m) (hmL : m ≤ L2)
    (hr_not_bad : (r : ZMod (b ^ m)) ∉ BadQ b B m)
    {a1 a2 a1' a2' : ℕ}
    (ha1 : a1 ∈ C b B L2) (ha2 : a2 ∈ C b B L2)
    (ha1' : a1' ∈ C b B L2) (ha2' : a2' ∈ C b B L2)
    (hcong : (b ^ L2 : ℤ) ∣ r * (a1 : ℤ) + (a2 : ℤ) - (r * (a1' : ℤ) + (a2' : ℤ))) :
    a1 % b ^ (L2 - (m - 1)) = a1' % b ^ (L2 - (m - 1)) := by
  have hb2 : 2 ≤ b := hb.two_le
  have hBb : B ≤ b := by omega
  have hb_pos : 0 < b := hb.pos
  -- Suppose for contradiction that `a1 % b^(L2 - m + 1) ≠ a1' % b^(L2 - m + 1)`.
  by_contra hne_mod
  -- Let `S = {j ≤ L2 - m | a1 % b^(j + 1) ≠ a1' % b^(j + 1) ∨ a2 % b^(j + 1) ≠ a2' % b^(j + 1)}`.
  have hex : ∃ j : ℕ, j ≤ L2 - m ∧
      (a1 % b ^ (j + 1) ≠ a1' % b ^ (j + 1) ∨ a2 % b ^ (j + 1) ≠ a2' % b ^ (j + 1)) := by
    refine ⟨L2 - m, le_refl _, Or.inl ?_⟩
    rwa [show L2 - m + 1 = L2 - (m - 1) by omega]
  classical
  let j := Nat.find hex
  have hj_spec := Nat.find_spec hex
  have hj_le : j ≤ L2 - m := hj_spec.1
  have hj_neq : a1 % b ^ (j + 1) ≠ a1' % b ^ (j + 1) ∨ a2 % b ^ (j + 1) ≠ a2' % b ^ (j + 1) :=
    hj_spec.2
  -- All digits below `j` agree for both `a1, a1'` and `a2, a2'`.
  have hj_agree : a1 % b ^ j = a1' % b ^ j ∧ a2 % b ^ j = a2' % b ^ j := by
    cases hj_eq : j with
    | zero => simp [pow_zero, Nat.mod_one]
    | succ j' =>
      have hlt : j' < Nat.find hex := by dsimp [j] at hj_eq; omega
      have hnot := Nat.find_min hex hlt
      have hj'_le : j' ≤ L2 - m := by omega
      push Not at hnot
      exact hnot hj'_le
  -- Extract shifted quotients `q1 = a1 / b^j`, `q1' = a1' / b^j`, `q2 = a2 / b^j`, `q2' = a2' / b^j`.
  have hsplit : (L2 - j) + j = L2 := by omega
  have hq1 : a1 / b ^ j ∈ C b B (L2 - j) :=
    ((mem_C_add_iff hb2 hB hBb (j := j) (k := L2 - j) (n := a1)).mp (hsplit.symm ▸ ha1)).2
  have hq2 : a2 / b ^ j ∈ C b B (L2 - j) :=
    ((mem_C_add_iff hb2 hB hBb (j := j) (k := L2 - j) (n := a2)).mp (hsplit.symm ▸ ha2)).2
  have hq1' : a1' / b ^ j ∈ C b B (L2 - j) :=
    ((mem_C_add_iff hb2 hB hBb (j := j) (k := L2 - j) (n := a1')).mp (hsplit.symm ▸ ha1')).2
  have hq2' : a2' / b ^ j ∈ C b B (L2 - j) :=
    ((mem_C_add_iff hb2 hB hBb (j := j) (k := L2 - j) (n := a2')).mp (hsplit.symm ▸ ha2')).2
  -- Truncate to the next `m` digits: `u1 = (a1 / b^j) % b^m ∈ C b B m`, etc.
  have hm_split : (L2 - j - m) + m = L2 - j := by omega
  set u1 := (a1 / b ^ j) % b ^ m
  set u1' := (a1' / b ^ j) % b ^ m
  set v1 := (a2 / b ^ j) % b ^ m
  set v1' := (a2' / b ^ j) % b ^ m
  have hu1 : u1 ∈ C b B m :=
    ((mem_C_add_iff hb2 hB hBb (j := m) (k := L2 - j - m)).mp (hm_split.symm ▸ hq1)).1
  have hu1' : u1' ∈ C b B m :=
    ((mem_C_add_iff hb2 hB hBb (j := m) (k := L2 - j - m)).mp (hm_split.symm ▸ hq1')).1
  have hv1 : v1 ∈ C b B m :=
    ((mem_C_add_iff hb2 hB hBb (j := m) (k := L2 - j - m)).mp (hm_split.symm ▸ hq2)).1
  have hv1' : v1' ∈ C b B m :=
    ((mem_C_add_iff hb2 hB hBb (j := m) (k := L2 - j - m)).mp (hm_split.symm ▸ hq2')).1
  set u : ℤ := (u1 : ℤ) - (u1' : ℤ)
  set v : ℤ := (v1 : ℤ) - (v1' : ℤ)
  have hu_mem : u ∈ diffC b B m := by
    simp only [diffC, Finset.mem_image, Finset.mem_product]
    exact ⟨(u1, u1'), ⟨hu1, hu1'⟩, rfl⟩
  have hv_mem : v ∈ diffC b B m := by
    simp only [diffC, Finset.mem_image, Finset.mem_product]
    exact ⟨(v1, v1'), ⟨hv1, hv1'⟩, rfl⟩
  -- Congruence mod `b^m`: `b^m ∣ r * u + v`.
  have hcong_m : (b ^ m : ℤ) ∣ r * u + v := by
    -- First divide `hcong` by `b^j` using `hj_agree`.
    have hda1 : (a1 : ℤ) - (a1' : ℤ) = (b ^ j : ℤ) * (((a1 / b ^ j : ℕ) : ℤ) - ((a1' / b ^ j : ℕ) : ℤ)) := by
      have h1 : (a1 : ℤ) = (b ^ j : ℤ) * ((a1 / b ^ j : ℕ) : ℤ) + ((a1 % b ^ j : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod a1 (b ^ j)).symm
      have h2 : (a1' : ℤ) = (b ^ j : ℤ) * ((a1' / b ^ j : ℕ) : ℤ) + ((a1' % b ^ j : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod a1' (b ^ j)).symm
      have h3 : ((a1 % b ^ j : ℕ) : ℤ) = ((a1' % b ^ j : ℕ) : ℤ) := by exact_mod_cast hj_agree.1
      linarith
    have hda2 : (a2 : ℤ) - (a2' : ℤ) = (b ^ j : ℤ) * (((a2 / b ^ j : ℕ) : ℤ) - ((a2' / b ^ j : ℕ) : ℤ)) := by
      have h1 : (a2 : ℤ) = (b ^ j : ℤ) * ((a2 / b ^ j : ℕ) : ℤ) + ((a2 % b ^ j : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod a2 (b ^ j)).symm
      have h2 : (a2' : ℤ) = (b ^ j : ℤ) * ((a2' / b ^ j : ℕ) : ℤ) + ((a2' % b ^ j : ℕ) : ℤ) := by
        exact_mod_cast (Nat.div_add_mod a2' (b ^ j)).symm
      have h3 : ((a2 % b ^ j : ℕ) : ℤ) = ((a2' % b ^ j : ℕ) : ℤ) := by exact_mod_cast hj_agree.2
      linarith
    have hpow_fac : (b ^ L2 : ℤ) = (b ^ j : ℤ) * (b ^ (L2 - j) : ℤ) := by
      rw [← pow_add, show j + (L2 - j) = L2 by omega]
    have hcong_diff : (b ^ L2 : ℤ) ∣
        (b ^ j : ℤ) * (r * (((a1 / b ^ j : ℕ) : ℤ) - ((a1' / b ^ j : ℕ) : ℤ)) +
          (((a2 / b ^ j : ℕ) : ℤ) - ((a2' / b ^ j : ℕ) : ℤ))) := by
      have hrew : r * (a1 : ℤ) + (a2 : ℤ) - (r * (a1' : ℤ) + (a2' : ℤ)) =
          r * ((a1 : ℤ) - (a1' : ℤ)) + ((a2 : ℤ) - (a2' : ℤ)) := by ring
      rw [hrew, hda1, hda2] at hcong
      simpa [mul_add, mul_left_comm, mul_comm] using hcong
    rw [hpow_fac] at hcong_diff
    have hbj_ne : (b ^ j : ℤ) ≠ 0 := by positivity
    have hdiv_L2j : (b ^ (L2 - j) : ℤ) ∣
        r * (((a1 / b ^ j : ℕ) : ℤ) - ((a1' / b ^ j : ℕ) : ℤ)) +
          (((a2 / b ^ j : ℕ) : ℤ) - ((a2' / b ^ j : ℕ) : ℤ)) :=
      (mul_dvd_mul_iff_left hbj_ne).mp hcong_diff
    have hbm_dvd_L2j : (b ^ m : ℤ) ∣ (b ^ (L2 - j) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow b (by omega : m ≤ L2 - j)
    have hdiv_m0 : (b ^ m : ℤ) ∣
        r * (((a1 / b ^ j : ℕ) : ℤ) - ((a1' / b ^ j : ℕ) : ℤ)) +
          (((a2 / b ^ j : ℕ) : ℤ) - ((a2' / b ^ j : ℕ) : ℤ)) :=
      dvd_trans hbm_dvd_L2j hdiv_L2j
    -- Reduce `(a1 / b^j)` to `u1 = (a1 / b^j) % b^m`, etc., modulo `b^m`.
    have hred : ∀ x : ℕ, (b ^ m : ℤ) ∣ ((x : ℤ) - ((x % b ^ m : ℕ) : ℤ)) := fun x => by
      refine ⟨((x / b ^ m : ℕ) : ℤ), ?_⟩
      have := Nat.div_add_mod x (b ^ m)
      have hcast : (b ^ m : ℤ) * ((x / b ^ m : ℕ) : ℤ) + ((x % b ^ m : ℕ) : ℤ) = (x : ℤ) := by
        exact_mod_cast this
      linarith
    have hdiff_mod : (b ^ m : ℤ) ∣
        (r * (((a1 / b ^ j : ℕ) : ℤ) - ((a1' / b ^ j : ℕ) : ℤ)) +
          (((a2 / b ^ j : ℕ) : ℤ) - ((a2' / b ^ j : ℕ) : ℤ))) - (r * u + v) := by
      have hrew : (r * (((a1 / b ^ j : ℕ) : ℤ) - ((a1' / b ^ j : ℕ) : ℤ)) +
          (((a2 / b ^ j : ℕ) : ℤ) - ((a2' / b ^ j : ℕ) : ℤ))) - (r * u + v) =
          r * ((((a1 / b ^ j : ℕ) : ℤ) - (u1 : ℤ)) - (((a1' / b ^ j : ℕ) : ℤ) - (u1' : ℤ))) +
          ((((a2 / b ^ j : ℕ) : ℤ) - (v1 : ℤ)) - (((a2' / b ^ j : ℕ) : ℤ) - (v1' : ℤ))) := by
        dsimp [u, v]; ring
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_sub (hred _) (hred _)) r)
        (dvd_sub (hred _) (hred _))
    have := dvd_sub hdiv_m0 hdiff_mod
    simpa using this
  -- Show `Nat.Coprime u.natAbs b` (since `b` is prime, suffices to show `¬ (b : ℤ) ∣ u`).
  have hu_cop : Nat.Coprime u.natAbs b := by
    rw [Nat.coprime_comm, hb.coprime_iff_not_dvd]
    intro hdvd_nat
    have hdvd_u : (b : ℤ) ∣ u := Int.natCast_dvd.mpr hdvd_nat
    have hbm_b : (b : ℤ) ∣ (b ^ m : ℤ) := by
      exact_mod_cast dvd_pow_self b (by omega : m ≠ 0)
    have hdvd_rv : (b : ℤ) ∣ r * u + v := dvd_trans hbm_b hcong_m
    have hdvd_v : (b : ℤ) ∣ v := by
      have := dvd_sub hdvd_rv (dvd_mul_of_dvd_right hdvd_u r)
      simpa using this
    -- Since `u1 % b, u1' % b, v1 % b, v1' % b < B < b/2`, divisibility by `b` forces equality!
    have hdig_lt : ∀ x : ℕ, x ∈ C b B m → x % b < B := fun x hx => by
      have hm_eq : (m - 1) + 1 = m := by omega
      exact ((mem_C_iff_mod_div hb2 hB hBb).mp (hm_eq.symm ▸ hx)).1
    have hu1_lt : u1 % b < B := hdig_lt u1 hu1
    have hu1'_lt : u1' % b < B := hdig_lt u1' hu1'
    have hv1_lt : v1 % b < B := hdig_lt v1 hv1
    have hv1'_lt : v1' % b < B := hdig_lt v1' hv1'
    have hu_eq : u1 % b = u1' % b := by
      have h1 : (b : ℤ) ∣ ((u1 % b : ℕ) : ℤ) - ((u1' % b : ℕ) : ℤ) := by
        have hre : ((u1 % b : ℕ) : ℤ) - ((u1' % b : ℕ) : ℤ) =
            u - (b : ℤ) * (((u1 / b : ℕ) : ℤ) - ((u1' / b : ℕ) : ℤ)) := by
          have ha : (u1 : ℤ) = (b : ℤ) * ((u1 / b : ℕ) : ℤ) + ((u1 % b : ℕ) : ℤ) := by
            exact_mod_cast (Nat.div_add_mod u1 b).symm
          have hb' : (u1' : ℤ) = (b : ℤ) * ((u1' / b : ℕ) : ℤ) + ((u1' % b : ℕ) : ℤ) := by
            exact_mod_cast (Nat.div_add_mod u1' b).symm
          dsimp only [u]; linarith
        rw [hre]
        exact dvd_sub hdvd_u (dvd_mul_right _ _)
      rcases h1 with ⟨k, hk⟩
      have hu1_z : ((u1 % b : ℕ) : ℤ) < (B : ℤ) := by exact_mod_cast hu1_lt
      have hu1'_z : ((u1' % b : ℕ) : ℤ) < (B : ℤ) := by exact_mod_cast hu1'_lt
      have h2B_z : 2 * (B : ℤ) < (b : ℤ) := by exact_mod_cast h2B
      have hk0 : k = 0 := by nlinarith
      subst hk0
      omega
    have hv_eq : v1 % b = v1' % b := by
      have h1 : (b : ℤ) ∣ ((v1 % b : ℕ) : ℤ) - ((v1' % b : ℕ) : ℤ) := by
        have hre : ((v1 % b : ℕ) : ℤ) - ((v1' % b : ℕ) : ℤ) =
            v - (b : ℤ) * (((v1 / b : ℕ) : ℤ) - ((v1' / b : ℕ) : ℤ)) := by
          have ha : (v1 : ℤ) = (b : ℤ) * ((v1 / b : ℕ) : ℤ) + ((v1 % b : ℕ) : ℤ) := by
            exact_mod_cast (Nat.div_add_mod v1 b).symm
          have hb' : (v1' : ℤ) = (b : ℤ) * ((v1' / b : ℕ) : ℤ) + ((v1' % b : ℕ) : ℤ) := by
            exact_mod_cast (Nat.div_add_mod v1' b).symm
          dsimp only [v]; linarith
        rw [hre]
        exact dvd_sub hdvd_v (dvd_mul_right _ _)
      rcases h1 with ⟨k, hk⟩
      have hv1_z : ((v1 % b : ℕ) : ℤ) < (B : ℤ) := by exact_mod_cast hv1_lt
      have hv1'_z : ((v1' % b : ℕ) : ℤ) < (B : ℤ) := by exact_mod_cast hv1'_lt
      have h2B_z : 2 * (B : ℤ) < (b : ℤ) := by exact_mod_cast h2B
      have hk0 : k = 0 := by nlinarith
      subst hk0
      omega
    -- Translate `u1 % b = u1' % b` and `v1 % b = v1' % b` back to `a1 % b^(j+1) = a1' % b^(j+1)` and `a2 % b^(j+1) = a2' % b^(j+1)`.
    have hmod_step : ∀ x y : ℕ, x % b ^ j = y % b ^ j → ((x / b ^ j) % b ^ m) % b = ((y / b ^ j) % b ^ m) % b →
        x % b ^ (j + 1) = y % b ^ (j + 1) := by
      intro x y hlo hhi
      have hb_dvd_bm : b ∣ b ^ m := dvd_pow_self b (by omega)
      have hhi' : (x / b ^ j) % b = (y / b ^ j) % b := by
        rwa [Nat.mod_mod_of_dvd _ hb_dvd_bm, Nat.mod_mod_of_dvd _ hb_dvd_bm] at hhi
      have hx : x % b ^ (j + 1) = x % b ^ j + b ^ j * ((x / b ^ j) % b) := by
        rw [pow_succ, Nat.mod_mul]
      have hy : y % b ^ (j + 1) = y % b ^ j + b ^ j * ((y / b ^ j) % b) := by
        rw [pow_succ, Nat.mod_mul]
      rw [hx, hy, hlo, hhi']
    rcases hj_neq with hne1 | hne2
    · exact hne1 (hmod_step a1 a1' hj_agree.1 hu_eq)
    · exact hne2 (hmod_step a2 a2' hj_agree.2 hv_eq)
  -- Finally, `u` is a unit in `ZMod (b^m)`, so `(r : ZMod (b^m)) = -(v * u⁻¹) ∈ BadQ b B m`.
  have hz0 : ((r * u + v : ℤ) : ZMod (b ^ m)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (r * u + v) (b ^ m)).mpr hcong_m
  push_cast at hz0
  have hunit : IsUnit (u : ZMod (b ^ m)) := by
    have hcop_pow : Nat.Coprime u.natAbs (b ^ m) := hu_cop.pow_right m
    have hiscop : IsCoprime u ((b ^ m : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact hcop_pow.gcd_eq_one
    rcases hiscop with ⟨x, y, hxy⟩
    have hcast : ((x * u + y * ((b ^ m : ℕ) : ℤ) : ℤ) : ZMod (b ^ m)) = 1 := by
      rw [hxy]; norm_num
    push_cast at hcast
    have hbm0 : ((b ^ m : ℕ) : ZMod (b ^ m)) = 0 := ZMod.natCast_self (b ^ m)
    rw [← Nat.cast_pow, hbm0, mul_zero, add_zero] at hcast
    exact isUnit_iff_exists_inv'.mpr ⟨(x : ZMod (b ^ m)), hcast⟩
  have hu_mul_inv : (u : ZMod (b ^ m)) * (u : ZMod (b ^ m))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hunit
  have hr_eq : (r : ZMod (b ^ m)) = -((v : ZMod (b ^ m)) * (u : ZMod (b ^ m))⁻¹) := by
    have hru : (r : ZMod (b ^ m)) * (u : ZMod (b ^ m)) = -(v : ZMod (b ^ m)) :=
      eq_neg_of_add_eq_zero_left hz0
    calc (r : ZMod (b ^ m))
        = (r : ZMod (b ^ m)) * ((u : ZMod (b ^ m)) * (u : ZMod (b ^ m))⁻¹) := by
            rw [hu_mul_inv, mul_one]
      _ = ((r : ZMod (b ^ m)) * (u : ZMod (b ^ m))) * (u : ZMod (b ^ m))⁻¹ := (mul_assoc _ _ _).symm
      _ = (-(v : ZMod (b ^ m))) * (u : ZMod (b ^ m))⁻¹ := by rw [hru]
      _ = -((v : ZMod (b ^ m)) * (u : ZMod (b ^ m))⁻¹) := neg_mul _ _
  apply hr_not_bad
  rw [hr_eq]
  unfold BadQ
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  exact ⟨(u, v), ⟨⟨hu_mem, hv_mem⟩, hu_cop⟩, rfl⟩

/-- **Main Theorem (`qadic_injectivity`):**
    For prime `b`, `1 ≤ B`, `2 * B < b`, `1 ≤ m ≤ L2`, `r : ℤ` with `Nat.Coprime r.natAbs b` and
    `(r : ZMod (b ^ m)) ∉ BadQ b B m`, and every `c : ℤ`:
    `#{(a1, a2) ∈ C_{L2}^2 : r * a1 + a2 ≡ c (mod b^{L2})} ≤ B ^ (m - 1)`. -/
theorem qadic_injectivity {b B m L2 : ℕ} {r c : ℤ}
    (hb : b.Prime) (hB : 1 ≤ B) (h2B : 2 * B < b) (hm1 : 1 ≤ m) (hmL : m ≤ L2)
    (_hr_cop : Nat.Coprime r.natAbs b) (hr_not_bad : (r : ZMod (b ^ m)) ∉ BadQ b B m) :
    ((C b B L2 ×ˢ C b B L2).filter
      (fun p => (b ^ L2 : ℤ) ∣ r * (p.1 : ℤ) + (p.2 : ℤ) - c)).card ≤ B ^ (m - 1) := by
  have hb2 : 2 ≤ b := hb.two_le
  have hBb : B ≤ b := by omega
  set S := (C b B L2 ×ˢ C b B L2).filter
    (fun p => (b ^ L2 : ℤ) ∣ r * (p.1 : ℤ) + (p.2 : ℤ) - c)
  by_cases hne : S.Nonempty
  · -- Map `p = (a1, a2) ∈ S` injectively into `C b B (m - 1)` via `p ↦ p.1 / b^(L2 - (m - 1))`.
    let k := L2 - (m - 1)
    have hk_add : (m - 1) + k = L2 := by omega
    have hmaps : ∀ p ∈ S, p.1 / b ^ k ∈ C b B (m - 1) := by
      intro p hp
      have hp1 : p.1 ∈ C b B L2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      exact ((mem_C_add_iff hb2 hB hBb (j := k) (k := m - 1) (n := p.1)).mp (hk_add.symm ▸ hp1)).2
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 / b ^ k) ↑S := by
      intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product] at hp1 hp2
      have hcong : (b ^ L2 : ℤ) ∣
          r * (p1.1 : ℤ) + (p1.2 : ℤ) - (r * (p2.1 : ℤ) + (p2.2 : ℤ)) := by
        have := dvd_sub hp1.2 hp2.2
        simpa [sub_sub_sub_cancel_right] using this
      have hmod_eq : p1.1 % b ^ k = p2.1 % b ^ k :=
        solutions_agree_low_digits hb hB h2B hm1 hmL hr_not_bad
          hp1.1.1 hp1.1.2 hp2.1.1 hp2.1.2 hcong
      have hp1_eq : p1.1 = p2.1 := by
        have h1 := Nat.div_add_mod p1.1 (b ^ k)
        have h2 := Nat.div_add_mod p2.1 (b ^ k)
        dsimp at heq
        rw [heq, hmod_eq] at h1
        linarith
      have hp2_dvd : (b ^ L2 : ℤ) ∣ (p1.2 : ℤ) - (p2.2 : ℤ) := by
        rw [hp1_eq] at hcong
        simpa using hcong
      have hp12_lt : p1.2 < b ^ L2 := (Finset.mem_range.mp (Finset.mem_filter.mp hp1.1.2).1)
      have hp22_lt : p2.2 < b ^ L2 := (Finset.mem_range.mp (Finset.mem_filter.mp hp2.1.2).1)
      have hp2_eq : p1.2 = p2.2 := by
        rcases hp2_dvd with ⟨t, ht⟩
        have ht0 : t = 0 := by nlinarith
        subst ht0
        omega
      exact Prod.ext hp1_eq hp2_eq
    calc S.card
        = (S.image (fun p : ℕ × ℕ => p.1 / b ^ k)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (C b B (m - 1)).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = B ^ (m - 1) := card_C hb2 hB hBb (m - 1)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

#print axioms card_C
#print axioms card_diffC_le
#print axioms card_BadQ_le
#print axioms qadic_injectivity

end DigitSums.QadicInjectivity
