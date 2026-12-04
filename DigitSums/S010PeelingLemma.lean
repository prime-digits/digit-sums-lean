import Mathlib

/-!
# L079: Elementary Peeling Lemma & Two-Block Carry-Splitting Inequality (`0918` §2)

Formalizes `notes/lean-exchange/tasks/L079-peeling-lemma-two-block.md` (referencing
`notes/exchange/to-claude/2026-12-03T0918-gemini-k2-peeling-golden-ratio-0691.md` §2).

## Main Theorems (Zero `sorry`, Zero `axiom`, Zero `native_decide`)
1. **`bernoulli_peeling_factor`**: For every `m ≥ 1`, `(1 - 1 / (2 * (m : ℚ))) ^ m ≥ 1 / 2`.
2. **`peeling_lemma`**: For any `m ≥ 1`, any `DecidableEq` digit alphabet `α`, and any finite set
   `S : Finset (Fin m → α)` of length-`m` digit strings with `2 ≤ S.card`, there exist a stopping
   index `j : Fin m` and a restricted subset `S_j ⊆ S` (fixing coordinates `< j` to a common prefix)
   such that:
   - `(S_j.card : ℚ) ≥ (S.card : ℚ) / 2`,
   - all elements of `S_j` agree on every coordinate `i < j`, and
   - no digit `d : α` holds more than `(1 - 1 / (2 * m)) * S_j.card` elements of `S_j` at coordinate `j`
     (so for every `x₀ ∈ S_j`, at least `|S_j| / (2m) ≥ |S| / (4m)` elements of `S_j` differ from `x₀` at `j`).
   *(Note: the hypothesis `2 ≤ S.card` is necessary and sharp: for `|S| = 1`, every coordinate has a
   digit holding `100% > 1 - 1/(2m)` of `S`, so the loop runs through all `m` coordinates without stopping.)*
3. **`two_block_carry_splitting`**: For ANY base `b ≥ 1`, block length `m : ℕ`, `Q := b ^ m`,
   box blocks `C1_0, C1_1, C2_0, C2_1 ⊆ Finset.range Q`, multiplier `r : ℤ`, and target `c : ℤ`,
   defining the product boxes `C1 := (C1_0 ×ˢ C1_1).image (fun p => p.1 + Q * p.2)` and
   `C2 := (C2_0 ×ˢ C2_1).image (fun p => p.1 + Q * p.2)`, we prove unconditionally (with carries
   handled identically via the max over target residue classes `c₁`):
   `#{(a1, a2) ∈ C1 ×ˢ C2 : (b^(2*m) : ℤ) ∣ r * a1 + a2 - c} ≤ Δ0(r) * Δ1(r)`.
-/

namespace DigitSums.S010PeelingLemma

open scoped BigOperators Classical

/-! ## Part (a): Bernoulli Factor & Exact `(1 - 1/(2m))`-Peeling Lemma -/

lemma bernoulli_aux (m : ℕ) (hm : 1 ≤ m) :
    ∀ k : ℕ, k ≤ m → (1 - 1 / (2 * (m : ℚ))) ^ k ≥ 1 - (k : ℚ) / (2 * (m : ℚ))
  | 0, _ => by simp
  | k + 1, hk => by
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    have hfac_nonneg : (0 : ℚ) ≤ 1 - 1 / (2 * (m : ℚ)) := by
      have : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
      have hdiv : 1 / (2 * (m : ℚ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have ih := bernoulli_aux m hm k (by omega)
    rw [pow_succ]
    have hmul : (1 - (k : ℚ) / (2 * (m : ℚ))) * (1 - 1 / (2 * (m : ℚ))) ≤
        (1 - 1 / (2 * (m : ℚ))) ^ k * (1 - 1 / (2 * (m : ℚ))) :=
      mul_le_mul_of_nonneg_right ih hfac_nonneg
    have hprod_nonneg : (0 : ℚ) ≤ ((k : ℚ) / (2 * (m : ℚ))) * (1 / (2 * (m : ℚ))) := by positivity
    have hexp : (1 - (k : ℚ) / (2 * (m : ℚ))) * (1 - 1 / (2 * (m : ℚ))) =
        1 - ((k + 1 : ℕ) : ℚ) / (2 * (m : ℚ)) +
          ((k : ℚ) / (2 * (m : ℚ))) * (1 / (2 * (m : ℚ))) := by
      push_cast; field_simp [hm_pos.ne']; ring
    linarith

/-- **Part (a1) (`bernoulli_peeling_factor`):** `(1 - 1 / (2m))^m ≥ 1/2` for all `m ≥ 1`. -/
theorem bernoulli_peeling_factor {m : ℕ} (hm : 1 ≤ m) :
    (1 - 1 / (2 * (m : ℚ))) ^ m ≥ 1 / 2 := by
  have h := bernoulli_aux m hm m (le_refl m)
  have hm_ne : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have heq : 1 - (m : ℚ) / (2 * (m : ℚ)) = 1 / 2 := by field_simp [hm_ne]; ring
  linarith

/-- **Part (a2) (`peeling_lemma`):**
    For any `m ≥ 1` and finite set `S : Finset (Fin m → α)` with `2 ≤ S.card`, the iterative
    `(1 - 1/(2m))`-heavy-digit peeling process terminates at some coordinate `j : Fin m` with a
    subset `S_j ⊆ S` such that:
    1. `(S_j.card : ℚ) ≥ (S.card : ℚ) / 2`;
    2. all `x, y ∈ S_j` agree on every coordinate `i < j`;
    3. for every digit `d : α`,
       `((S_j.filter (fun x => x j = d)).card : ℚ) ≤ (1 - 1 / (2 * m)) * (S_j.card : ℚ)`. -/
theorem peeling_lemma {α : Type*} [DecidableEq α] {m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin m → α)) (hS2 : 2 ≤ S.card) :
    ∃ (j : Fin m) (Sj : Finset (Fin m → α)),
      Sj ⊆ S ∧
      (Sj.card : ℚ) ≥ (S.card : ℚ) / 2 ∧
      (∀ x ∈ Sj, ∀ y ∈ Sj, ∀ i : Fin m, i < j → x i = y i) ∧
      (∀ d : α, ((Sj.filter (fun x => x j = d)).card : ℚ) ≤
        (1 - 1 / (2 * (m : ℚ))) * (Sj.card : ℚ)) := by
  -- Prove by induction on `k ≤ m`: either the process already stopped at some `j < k`,
  -- or we have a prefix-fixed subset `Sk ⊆ S` with `|Sk| > (1 - 1/(2m))^k |S|` (or `≥` at `k = 0`).
  have hstep : ∀ k : ℕ, k ≤ m →
      (∃ (j : Fin m) (Sj : Finset (Fin m → α)),
        Sj ⊆ S ∧
        (Sj.card : ℚ) ≥ (S.card : ℚ) / 2 ∧
        (∀ x ∈ Sj, ∀ y ∈ Sj, ∀ i : Fin m, i < j → x i = y i) ∧
        (∀ d : α, ((Sj.filter (fun x => x j = d)).card : ℚ) ≤
          (1 - 1 / (2 * (m : ℚ))) * (Sj.card : ℚ))) ∨
      (∃ Sk : Finset (Fin m → α),
        Sk ⊆ S ∧
        (∀ x ∈ Sk, ∀ y ∈ Sk, ∀ i : Fin m, (i : ℕ) < k → x i = y i) ∧
        ((k = 0 ∧ Sk = S) ∨ (Sk.card : ℚ) > (1 - 1 / (2 * (m : ℚ))) ^ k * (S.card : ℚ))) := by
    intro k
    induction k with
    | zero =>
      intro _
      right
      refine ⟨S, Finset.Subset.refl S, fun _ _ _ _ i hi => by omega, Or.inl ⟨rfl, rfl⟩⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with hdone | ⟨Sk, hSk_sub, hSk_agree, hSk_card⟩
      · exact Or.inl hdone
      · let j : Fin m := ⟨k, hk⟩
        have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
        have hfac_nonneg : (0 : ℚ) ≤ 1 - 1 / (2 * (m : ℚ)) := by
          have : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
          have hdiv : 1 / (2 * (m : ℚ)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have hfac_le1 : 1 - 1 / (2 * (m : ℚ)) ≤ 1 := by
          have : (0 : ℚ) ≤ 1 / (2 * (m : ℚ)) := by positivity
          linarith
        have hSk_ge_half : (Sk.card : ℚ) ≥ (S.card : ℚ) / 2 := by
          rcases hSk_card with ⟨_, hSk_eq⟩ | hgt
          · rw [hSk_eq]
            have : (0 : ℚ) ≤ (S.card : ℚ) := by positivity
            linarith
          · have hpow_ge : (1 - 1 / (2 * (m : ℚ))) ^ k ≥ 1 / 2 := by
              calc (1 - 1 / (2 * (m : ℚ))) ^ k
                  ≥ (1 - 1 / (2 * (m : ℚ))) ^ m :=
                    pow_le_pow_of_le_one hfac_nonneg hfac_le1 (by omega)
                _ ≥ 1 / 2 := bernoulli_peeling_factor hm
            have hS_pos : (0 : ℚ) ≤ (S.card : ℚ) := by positivity
            nlinarith
        by_cases hheavy : ∃ d : α,
            ((Sk.filter (fun x => x j = d)).card : ℚ) >
              (1 - 1 / (2 * (m : ℚ))) * (Sk.card : ℚ)
        · rcases hheavy with ⟨d, hd⟩
          right
          refine ⟨Sk.filter (fun x => x j = d),
            Finset.Subset.trans (Finset.filter_subset _ _) hSk_sub, ?_, Or.inr ?_⟩
          · intro x hx y hy i hi
            simp only [Finset.mem_filter] at hx hy
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · exact hSk_agree x hx.1 y hy.1 i hlt
            · have hi_eq : i = j := Fin.ext heq
              rw [hi_eq, hx.2, hy.2]
          · rcases hSk_card with ⟨hk0, rfl⟩ | hgt
            · subst hk0
              simpa [pow_one] using hd
            · rw [pow_succ']
              have hmul : (1 - 1 / (2 * (m : ℚ))) * ((1 - 1 / (2 * (m : ℚ))) ^ k * (S.card : ℚ)) ≤
                  (1 - 1 / (2 * (m : ℚ))) * (Sk.card : ℚ) :=
                mul_le_mul_of_nonneg_left hgt.le hfac_nonneg
              linarith
        · left
          push Not at hheavy
          exact ⟨j, Sk, hSk_sub, hSk_ge_half,
            fun x hx y hy i hi => hSk_agree x hx y hy i hi, hheavy⟩
  -- At `k = m`, the right branch is impossible because `|Sm| > (1 - 1/(2m))^m |S| ≥ |S|/2 ≥ 1`
  -- forces `|Sm| ≥ 2`, while all elements of `Sm` agree on every coordinate `i : Fin m`, so `|Sm| ≤ 1`.
  rcases hstep m (le_refl m) with hdone | ⟨Sm, _, hSm_agree, hSm_card⟩
  · exact hdone
  · exfalso
    have hgt : (Sm.card : ℚ) > (1 - 1 / (2 * (m : ℚ))) ^ m * (S.card : ℚ) := by
      rcases hSm_card with ⟨hm0, _⟩ | hgt
      · omega
      · exact hgt
    have hS2_q : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hS2
    have hbern := bernoulli_peeling_factor hm
    have hSm_gt1 : (1 : ℚ) < (Sm.card : ℚ) := by nlinarith
    have hSm_ge2 : 2 ≤ Sm.card := by
      have : 1 < Sm.card := by exact_mod_cast hSm_gt1
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < Sm.card)
    apply hxy
    funext i
    exact hSm_agree x hx y hy i i.isLt

/-! ## Part (b): Exact Two-Block Carry-Splitting Inequality `M2(C1, C2; r) ≤ Δ0(r) * Δ1(r)` -/

/-- Exact fiber count `#{(a1, a2) ∈ A1 ×ˢ A2 : modQ ∣ r * a1 + a2 - c}`. -/
def fiberCount (A1 A2 : Finset ℕ) (modQ : ℕ) (r c : ℤ) : ℕ :=
  ((A1 ×ˢ A2).filter (fun p => (modQ : ℤ) ∣ r * (p.1 : ℤ) + (p.2 : ℤ) - c)).card

/-- **Part (b) (`two_block_carry_splitting`):**
    For ANY `b ≥ 1`, `m : ℕ`, `Q = b ^ m`, digit-block finsets `C1_0, C1_1, C2_0, C2_1 ⊆ range Q`,
    `r, c : ℤ`, and any upper bounds `Δ0, Δ1 : ℕ` satisfying
    `∀ c0, fiberCount C1_0 C2_0 Q r c0 ≤ Δ0` and `∀ c1, fiberCount C1_1 C2_1 Q r c1 ≤ Δ1`:
    `fiberCount C1 C2 (b ^ (2 * m)) r c ≤ Δ0 * Δ1`,
    handling carries across the block boundary with zero remainder loss. -/
theorem two_block_carry_splitting {b m : ℕ} (hb : 1 ≤ b)
    (C1_0 C1_1 C2_0 C2_1 : Finset ℕ)
    (h10 : ∀ x ∈ C1_0, x < b ^ m) (h20 : ∀ y ∈ C2_0, y < b ^ m)
    (r c : ℤ) (Δ0 Δ1 : ℕ)
    (hΔ0 : ∀ c0 : ℤ, fiberCount C1_0 C2_0 (b ^ m) r c0 ≤ Δ0)
    (hΔ1 : ∀ c1 : ℤ, fiberCount C1_1 C2_1 (b ^ m) r c1 ≤ Δ1) :
    let Q := b ^ m
    let C1 := (C1_0 ×ˢ C1_1).image (fun p => p.1 + Q * p.2)
    let C2 := (C2_0 ×ˢ C2_1).image (fun p => p.1 + Q * p.2)
    fiberCount C1 C2 (b ^ (2 * m)) r c ≤ Δ0 * Δ1 := by
  intro Q C1 C2
  have hQ_pos : 0 < Q := Nat.pow_pos hb
  have hQ_ne : (Q : ℤ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
  have hQ2 : b ^ (2 * m) = Q * Q := by dsimp [Q]; rw [two_mul, pow_add]
  set S := (C1 ×ˢ C2).filter (fun p => (b ^ (2 * m) : ℤ) ∣ r * (p.1 : ℤ) + (p.2 : ℤ) - c)
  set S0 := (C1_0 ×ˢ C2_0).filter (fun p => (Q : ℤ) ∣ r * (p.1 : ℤ) + (p.2 : ℤ) - c)
  -- Project `p = (a1, a2) ∈ S` to its low-block pair `(a1 % Q, a2 % Q) ∈ S0`.
  have hmaps : ∀ p ∈ S, (p.1 % Q, p.2 % Q) ∈ S0 := by
    intro p hp
    simp only [S, C1, C2, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp
    rcases hp with ⟨⟨⟨⟨x0, x1⟩, ⟨hx0, hx1⟩, hpx1⟩, ⟨⟨y0, y1⟩, ⟨hy0, hy1⟩, hpy2⟩⟩, hdvd⟩
    have hx0_lt : x0 < Q := h10 x0 hx0
    have hy0_lt : y0 < Q := h20 y0 hy0
    have hmod1 : p.1 % Q = x0 := by
      rw [← hpx1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0_lt]
    have hmod2 : p.2 % Q = y0 := by
      rw [← hpy2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy0_lt]
    simp only [S0, Finset.mem_filter, Finset.mem_product, hmod1, hmod2]
    refine ⟨⟨hx0, hy0⟩, ?_⟩
    have hQ2_z : (b ^ (2 * m) : ℤ) = (Q : ℤ) * (Q : ℤ) := by exact_mod_cast hQ2
    have hQdvd : (Q : ℤ) ∣ (b ^ (2 * m) : ℤ) := by
      rw [hQ2_z]; exact dvd_mul_right (Q : ℤ) (Q : ℤ)
    have h1 : (Q : ℤ) ∣ r * (p.1 : ℤ) + (p.2 : ℤ) - c := dvd_trans hQdvd hdvd
    have hdiff : (r * (p.1 : ℤ) + (p.2 : ℤ) - c) - (r * (x0 : ℤ) + (y0 : ℤ) - c) =
        (Q : ℤ) * (r * (x1 : ℤ) + (y1 : ℤ)) := by
      have hp1 : (p.1 : ℤ) = (x0 : ℤ) + (Q : ℤ) * (x1 : ℤ) := by exact_mod_cast hpx1.symm
      have hp2 : (p.2 : ℤ) = (y0 : ℤ) + (Q : ℤ) * (y1 : ℤ) := by exact_mod_cast hpy2.symm
      rw [hp1, hp2]; ring
    have h2 : (Q : ℤ) ∣ (r * (p.1 : ℤ) + (p.2 : ℤ) - c) - (r * (x0 : ℤ) + (y0 : ℤ) - c) :=
      ⟨r * (x1 : ℤ) + (y1 : ℤ), hdiff⟩
    have := dvd_sub h1 h2
    simpa using this
  -- Bound each fiber over `q0 = (x0, y0) ∈ S0` by `Δ1` via the carry `κ = (r * x0 + y0 - c) / Q`.
  have hfiber : ∀ q0 ∈ S0, (S.filter (fun p => (p.1 % Q, p.2 % Q) = q0)).card ≤ Δ1 := by
    intro q0 hq0
    simp only [S0, Finset.mem_filter, Finset.mem_product] at hq0
    rcases hq0 with ⟨⟨hx0, hy0⟩, ⟨κ, hκ⟩⟩
    set F := S.filter (fun p => (p.1 % Q, p.2 % Q) = q0)
    set T := (C1_1 ×ˢ C2_1).filter (fun p => (Q : ℤ) ∣ r * (p.1 : ℤ) + (p.2 : ℤ) - (-κ))
    have hF_maps : ∀ p ∈ F, (p.1 / Q, p.2 / Q) ∈ T := by
      intro p hp
      simp only [F, S, C1, C2, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp
      rcases hp with ⟨⟨⟨⟨⟨x0', x1⟩, ⟨hx0', hx1⟩, hpx1⟩, ⟨⟨y0', y1⟩, ⟨hy0', hy1⟩, hpy2⟩⟩, hdvd⟩,
        hmod_eq⟩
      have hmod1 : p.1 % Q = q0.1 := congr_arg Prod.fst hmod_eq
      have hmod2 : p.2 % Q = q0.2 := congr_arg Prod.snd hmod_eq
      have hx0'_lt : x0' < Q := h10 x0' hx0'
      have hy0'_lt : y0' < Q := h20 y0' hy0'
      have hdiv1 : p.1 / Q = x1 := by
        rw [← hpx1, Nat.add_mul_div_left _ _ hQ_pos, Nat.div_eq_of_lt hx0'_lt, zero_add]
      have hdiv2 : p.2 / Q = y1 := by
        rw [← hpy2, Nat.add_mul_div_left _ _ hQ_pos, Nat.div_eq_of_lt hy0'_lt, zero_add]
      have hx0_eq : x0' = q0.1 := by
        rw [← hpx1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx0'_lt] at hmod1; exact hmod1
      have hy0_eq : y0' = q0.2 := by
        rw [← hpy2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy0'_lt] at hmod2; exact hmod2
      simp only [T, Finset.mem_filter, Finset.mem_product, hdiv1, hdiv2]
      refine ⟨⟨hx1, hy1⟩, ?_⟩
      have hrew : r * (p.1 : ℤ) + (p.2 : ℤ) - c =
          (Q : ℤ) * (r * (x1 : ℤ) + (y1 : ℤ) - (-κ)) := by
        have hp1 : (p.1 : ℤ) = (q0.1 : ℤ) + (Q : ℤ) * (x1 : ℤ) := by
          rw [← hx0_eq]; exact_mod_cast hpx1.symm
        have hp2 : (p.2 : ℤ) = (q0.2 : ℤ) + (Q : ℤ) * (y1 : ℤ) := by
          rw [← hy0_eq]; exact_mod_cast hpy2.symm
        rw [hp1, hp2]
        linear_combination hκ
      have hQ2_z : (b ^ (2 * m) : ℤ) = (Q : ℤ) * (Q : ℤ) := by exact_mod_cast hQ2
      rw [hQ2_z, hrew] at hdvd
      exact (mul_dvd_mul_iff_left hQ_ne).mp hdvd
    have hF_inj : Set.InjOn (fun p : ℕ × ℕ => (p.1 / Q, p.2 / Q)) ↑F := by
      intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe, F, Finset.mem_filter] at hp1 hp2
      simp only [Prod.mk.injEq] at heq
      have hmeq : (p1.1 % Q, p1.2 % Q) = (p2.1 % Q, p2.2 % Q) := hp1.2.trans hp2.2.symm
      have hm1 : p1.1 % Q = p2.1 % Q := congr_arg Prod.fst hmeq
      have hm2 : p1.2 % Q = p2.2 % Q := congr_arg Prod.snd hmeq
      have h1a := Nat.div_add_mod p1.1 Q
      have h1b := Nat.div_add_mod p2.1 Q
      have h2a := Nat.div_add_mod p1.2 Q
      have h2b := Nat.div_add_mod p2.2 Q
      have he1 : p1.1 = p2.1 := by rw [heq.1, hm1] at h1a; linarith
      have he2 : p1.2 = p2.2 := by rw [heq.2, hm2] at h2a; linarith
      exact Prod.ext he1 he2
    calc F.card
        = (F.image (fun p : ℕ × ℕ => (p.1 / Q, p.2 / Q))).card :=
          (Finset.card_image_of_injOn hF_inj).symm
      _ ≤ T.card := Finset.card_le_card (Finset.image_subset_iff.mpr hF_maps)
      _ ≤ Δ1 := hΔ1 (-κ)
  -- Sum the fibers over `S0`.
  have hsum : S.card = ∑ q0 ∈ S0, (S.filter (fun p => (p.1 % Q, p.2 % Q) = q0)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  calc S.card
      = ∑ q0 ∈ S0, (S.filter (fun p => (p.1 % Q, p.2 % Q) = q0)).card := hsum
    _ ≤ ∑ _q0 ∈ S0, Δ1 := Finset.sum_le_sum hfiber
    _ = S0.card * Δ1 := by simp
    _ ≤ Δ0 * Δ1 := Nat.mul_le_mul_right Δ1 (hΔ0 c)

#print axioms bernoulli_peeling_factor
#print axioms peeling_lemma
#print axioms two_block_carry_splitting

end DigitSums.S010PeelingLemma
